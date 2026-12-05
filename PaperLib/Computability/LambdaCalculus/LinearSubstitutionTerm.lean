module

public import PaperLib.Computability.LambdaCalculus.LinearSubstitutionSyntax
public import Mathlib.Data.Fintype.EquivFin

/-!
# α-Equivalence Classes of Linear Substitution Calculus Terms

This module lifts the nominal pre-term syntax of
`PaperLib.Computability.LambdaCalculus.LinearSubstitutionSyntax` to α-equivalence classes
`Term V := Quotient (AlphaEq.setoid V)`.

## Main Definitions & Results

* `LinearSubstitutionCalculus.Term`, `Term.mk`, `Term.var`, `Term.lam`, `Term.app`, `Term.esub`,
  `Term.perm`, `Term.swapVar`: quotient carrier, constructors, and permutation/swapping actions.
* `Term.size`, `Term.fv`, `Term.ofv`, `Term.isLambdaTerm`, `Term.IsValue`, `Term.IsClosed`:
  lifted invariants and syntactic predicates.
* Disjointness, injectivity, exact α-renaming (`Term.lam_eq_lam_iff`, `Term.esub_eq_esub_iff`),
  well-bound representatives (`Term.exists_wellBound_rep`), Barendregt nominal induction
  (`Term.induction_avoid`, `Term.casesOn_avoid`), and capture-avoiding meta-substitution
  (`Term.subst`) with its full equational and equivariance API.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

namespace LinearSubstitutionCalculus

universe u

/-- α-equivalence classes of Linear Substitution Calculus pre-terms over a variable type `V`. -/
@[expose] def Term (V : Type u) [DecidableEq V] : Type u := Quotient (AlphaEq.setoid V)

theorem Term_def (V : Type u) [DecidableEq V] : Term V = Quotient (AlphaEq.setoid V) := by rfl

namespace Term

section Basic

variable {V : Type u} [DecidableEq V]

/-! ### Quotient Projection and Constructors -/

/-- Quotient projection sending a raw pre-term to its α-equivalence class. -/
def mk (e : PreTerm V) : Term V := Quotient.mk (AlphaEq.setoid V) e

theorem mk_def : (Term.mk (V := V)) = Quotient.mk (AlphaEq.setoid V) := by rfl

/-- Two pre-terms represent the same term iff they are α-equivalent. -/
theorem mk_eq_mk_iff {e₁ e₂ : PreTerm V} : Term.mk e₁ = Term.mk e₂ ↔ AlphaEq e₁ e₂ :=
  (Quotient.eq (r := AlphaEq.setoid V)).trans (AlphaEq.setoid_r e₁ e₂)

/-- Every term is represented by some pre-term. -/
theorem mk_surjective : Function.Surjective (Term.mk (V := V)) := Quotient.exists_rep

/-- Variable term `x`. -/
def var (x : V) : Term V := Term.mk (.var x)

theorem var_def : (Term.var (V := V)) = fun x => Term.mk (.var x) := by rfl

@[simp] theorem mk_var (x : V) : Term.mk (.var x) = Term.var x := by rfl

/-- Lambda abstraction `λx. t` on α-equivalence classes. -/
def lam (x : V) : Term V → Term V :=
  Quotient.lift (fun e => Term.mk (.lam x e))
    (fun _ _ h => mk_eq_mk_iff.mpr
      (.lam ∅ fun z _ => ((AlphaEq.setoid_r _ _).mp h).swapVar_congr x z))

theorem lam_def (x : V) : (Term.lam x : Term V → Term V) =
    Quotient.lift (fun e => Term.mk (.lam x e))
      (fun _ _ h => mk_eq_mk_iff.mpr
        (.lam ∅ fun z _ => ((AlphaEq.setoid_r _ _).mp h).swapVar_congr x z)) := by rfl

@[simp] theorem mk_lam (x : V) (e : PreTerm V) :
    Term.mk (.lam x e) = Term.lam x (Term.mk e) := by rfl

/-- Function application `t u` on α-equivalence classes. -/
def app : Term V → Term V → Term V :=
  Quotient.lift₂ (fun e₁ e₂ => Term.mk (.app e₁ e₂))
    (fun _ _ _ _ h₁ h₂ =>
      mk_eq_mk_iff.mpr (.app ((AlphaEq.setoid_r _ _).mp h₁) ((AlphaEq.setoid_r _ _).mp h₂)))

theorem app_def : (Term.app (V := V)) =
    Quotient.lift₂ (fun e₁ e₂ => Term.mk (.app e₁ e₂))
      (fun _ _ _ _ h₁ h₂ => mk_eq_mk_iff.mpr
        (.app ((AlphaEq.setoid_r _ _).mp h₁) ((AlphaEq.setoid_r _ _).mp h₂))) := by rfl

@[simp] theorem mk_app (e₁ e₂ : PreTerm V) :
    Term.mk (.app e₁ e₂) = Term.app (Term.mk e₁) (Term.mk e₂) := by rfl

/-- Explicit substitution `t[x ← u]` on α-equivalence classes. -/
def esub (t : Term V) (x : V) (u : Term V) : Term V :=
  Quotient.lift₂ (fun e₁ e₂ => Term.mk (.esub e₁ x e₂))
    (fun _ _ _ _ h₁ h₂ => mk_eq_mk_iff.mpr
      (.esub ∅ (fun z _ => ((AlphaEq.setoid_r _ _).mp h₁).swapVar_congr x z)
        ((AlphaEq.setoid_r _ _).mp h₂))) t u

theorem esub_def : (Term.esub (V := V)) = fun t x u =>
    Quotient.lift₂ (fun e₁ e₂ => Term.mk (.esub e₁ x e₂))
      (fun _ _ _ _ h₁ h₂ => mk_eq_mk_iff.mpr
        (.esub ∅ (fun z _ => ((AlphaEq.setoid_r _ _).mp h₁).swapVar_congr x z)
          ((AlphaEq.setoid_r _ _).mp h₂))) t u := by rfl

@[simp] theorem mk_esub (e₁ : PreTerm V) (x : V) (e₂ : PreTerm V) :
    Term.mk (.esub e₁ x e₂) = Term.esub (Term.mk e₁) x (Term.mk e₂) := by rfl

/-! ### Structural Induction -/

/-- Structural induction on α-equivalence classes of terms. -/
@[elab_as_elim]
theorem induction {P : Term V → Prop}
    (var : ∀ x, P (.var x)) (lam : ∀ x t, P t → P (.lam x t))
    (app : ∀ t u, P t → P u → P (.app t u)) (esub : ∀ t x u, P t → P u → P (.esub t x u))
    (t : Term V) : P t := by
  obtain ⟨e, rfl⟩ := mk_surjective t
  induction e with
  | var x => exact var x | lam x _ ih => exact lam x _ ih
  | app _ _ iht ihu => exact app _ _ iht ihu | esub _ x _ iht ihu => exact esub _ x _ iht ihu

/-! ### Permutation and Swapping Equivariance -/

/-- Action of a variable permutation `π` on α-equivalence classes of terms. -/
def perm (π : Equiv.Perm V) : Term V → Term V :=
  Quotient.lift (fun e => Term.mk (e.perm π))
    (fun _ _ h => mk_eq_mk_iff.mpr (((AlphaEq.setoid_r _ _).mp h).perm π))

theorem perm_def (π : Equiv.Perm V) : (Term.perm π : Term V → Term V) =
    Quotient.lift (fun e => Term.mk (e.perm π))
      (fun _ _ h => mk_eq_mk_iff.mpr (((AlphaEq.setoid_r _ _).mp h).perm π)) := by rfl

@[simp] theorem perm_mk (π : Equiv.Perm V) (e : PreTerm V) :
    (Term.mk e).perm π = Term.mk (e.perm π) := by rfl

@[simp] theorem perm_var (π : Equiv.Perm V) (x : V) : (Term.var x).perm π = .var (π x) := by
  rw [← mk_var, perm_mk, PreTerm.perm_var, mk_var]

@[simp] theorem perm_lam (π : Equiv.Perm V) (x : V) (t : Term V) :
    (Term.lam x t).perm π = .lam (π x) (t.perm π) := by
  obtain ⟨e, rfl⟩ := mk_surjective t; rw [← mk_lam, perm_mk, PreTerm.perm_lam, mk_lam, perm_mk]

@[simp] theorem perm_app (π : Equiv.Perm V) (t u : Term V) :
    (Term.app t u).perm π = .app (t.perm π) (u.perm π) := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_app, perm_mk, PreTerm.perm_app, mk_app, perm_mk, perm_mk]

@[simp] theorem perm_esub (π : Equiv.Perm V) (t : Term V) (x : V) (u : Term V) :
    (Term.esub t x u).perm π = .esub (t.perm π) (π x) (u.perm π) := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_esub, perm_mk, PreTerm.perm_esub, mk_esub, perm_mk, perm_mk]

/-- The identity permutation acts trivially on terms. -/
@[simp] theorem perm_one (t : Term V) : t.perm 1 = t := by
  obtain ⟨e, rfl⟩ := mk_surjective t; rw [perm_mk, PreTerm.perm_one]

/-- Permutation action is compatible with composition in `Equiv.Perm V`. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (t : Term V) :
    t.perm (π₁ * π₂) = (t.perm π₂).perm π₁ := by
  obtain ⟨e, rfl⟩ := mk_surjective t; rw [perm_mk, perm_mk, perm_mk, PreTerm.perm_mul]

/-- Applying `π⁻¹` cancels `π` on a term. -/
@[simp] theorem perm_inv_perm (π : Equiv.Perm V) (t : Term V) : (t.perm π).perm π⁻¹ = t := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on a term. -/
@[simp] theorem perm_perm_inv (π : Equiv.Perm V) (t : Term V) : (t.perm π⁻¹).perm π = t := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Swap two variables `x` and `y` throughout a term. -/
def swapVar (x y : V) (t : Term V) : Term V := t.perm (Equiv.swap x y)

theorem swapVar_def : (Term.swapVar (V := V)) = fun x y t => t.perm (Equiv.swap x y) := by rfl

theorem swapVar_apply (x y : V) (t : Term V) : t.swapVar x y = t.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_mk (x y : V) (e : PreTerm V) :
    (Term.mk e).swapVar x y = Term.mk (e.swapVar x y) := by
  rw [swapVar_apply, perm_mk, ← PreTerm.swapVar_apply]

@[simp] theorem swapVar_var (x y z : V) :
    (Term.var z).swapVar x y = .var (Equiv.swap x y z) := by rw [swapVar_apply, perm_var]

@[simp] theorem swapVar_lam (x y z : V) (t : Term V) :
    (Term.lam z t).swapVar x y = .lam (Equiv.swap x y z) (t.swapVar x y) := by
  rw [swapVar_apply, perm_lam, ← swapVar_apply]

@[simp] theorem swapVar_app (x y : V) (t u : Term V) :
    (Term.app t u).swapVar x y = .app (t.swapVar x y) (u.swapVar x y) := by
  rw [swapVar_apply, perm_app, ← swapVar_apply, ← swapVar_apply]

@[simp] theorem swapVar_esub (x y : V) (t : Term V) (z : V) (u : Term V) :
    (Term.esub t z u).swapVar x y =
      .esub (t.swapVar x y) (Equiv.swap x y z) (u.swapVar x y) := by
  rw [swapVar_apply, perm_esub, ← swapVar_apply, ← swapVar_apply]

/-- Swapping a variable with itself leaves a term unchanged. -/
@[simp] theorem swapVar_self (x : V) (t : Term V) : t.swapVar x x = t := by
  rw [swapVar_apply, Equiv.swap_self]; exact perm_one t

/-- Variable swapping is symmetric in its two variable arguments. -/
theorem swapVar_comm (x y : V) (t : Term V) : t.swapVar x y = t.swapVar y x := by
  rw [swapVar_apply, swapVar_apply, Equiv.swap_comm]

/-- Swapping the same pair of variables twice is the identity. -/
@[simp] theorem swapVar_swapVar (x y : V) (t : Term V) : (t.swapVar x y).swapVar x y = t := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Permutations conjugate variable swappings on terms. -/
theorem swapVar_perm (π : Equiv.Perm V) (x y : V) (t : Term V) :
    (t.swapVar x y).perm π = (t.perm π).swapVar (π x) (π y) := by
  obtain ⟨e, rfl⟩ := mk_surjective t
  rw [swapVar_mk, perm_mk, perm_mk, swapVar_mk, PreTerm.swapVar_perm]

/-! ### Value Predicate, Disjointness, and Basic Injectivity -/

/-- A term is a value if it is a λ-abstraction. -/
def IsValue (t : Term V) : Prop := ∃ x t', t = .lam x t'

theorem isValue_def : (Term.IsValue (V := V)) = fun t => ∃ x t', t = .lam x t' := by rfl

@[simp] theorem isValue_iff (t : Term V) : t.IsValue ↔ ∃ x t', t = .lam x t' := by rfl

/-- A quotient term is a value iff its pre-term representative is a value. -/
theorem isValue_mk_iff (e : PreTerm V) : (Term.mk e).IsValue ↔ e.IsValue := by
  constructor
  · rintro ⟨x, t', h⟩; obtain ⟨e', rfl⟩ := mk_surjective t'
    rw [← mk_lam, mk_eq_mk_iff] at h; exact h.isValue_iff.mpr (by simp)
  · intro he; rcases (PreTerm.isValue_iff e).mp he with ⟨x, t, rfl⟩; exact ⟨x, Term.mk t, rfl⟩

/-- Being a value is invariant under variable permutations. -/
theorem isValue_perm (π : Equiv.Perm V) (t : Term V) : (t.perm π).IsValue ↔ t.IsValue := by
  obtain ⟨e, rfl⟩ := mk_surjective t
  rw [perm_mk, isValue_mk_iff, isValue_mk_iff, PreTerm.isValue_perm]

/-- Being a value is invariant under variable swapping. -/
theorem isValue_swapVar (x y : V) (t : Term V) : (t.swapVar x y).IsValue ↔ t.IsValue := by
  rw [swapVar_apply, isValue_perm]

@[simp] theorem var_ne_lam (x y : V) (t : Term V) : Term.var x ≠ Term.lam y t := by
  obtain ⟨e, rfl⟩ := mk_surjective t; intro h; rw [← mk_var, ← mk_lam, mk_eq_mk_iff] at h; cases h

@[simp] theorem var_ne_app (x : V) (t u : Term V) : Term.var x ≠ Term.app t u := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  intro h; rw [← mk_var, ← mk_app, mk_eq_mk_iff] at h; cases h

@[simp] theorem var_ne_esub (x : V) (t : Term V) (y : V) (u : Term V) :
    Term.var x ≠ Term.esub t y u := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  intro h; rw [← mk_var, ← mk_esub, mk_eq_mk_iff] at h; cases h

@[simp] theorem lam_ne_var (x : V) (t : Term V) (y : V) : Term.lam x t ≠ Term.var y :=
  (var_ne_lam y x t).symm

@[simp] theorem lam_ne_app (x : V) (t t₁ t₂ : Term V) : Term.lam x t ≠ Term.app t₁ t₂ := by
  obtain ⟨e, rfl⟩ := mk_surjective t; obtain ⟨e₁, rfl⟩ := mk_surjective t₁
  obtain ⟨e₂, rfl⟩ := mk_surjective t₂; intro h; rw [← mk_lam, ← mk_app, mk_eq_mk_iff] at h; cases h

@[simp] theorem lam_ne_esub (x : V) (t t₁ : Term V) (y : V) (u : Term V) :
    Term.lam x t ≠ Term.esub t₁ y u := by
  obtain ⟨e, rfl⟩ := mk_surjective t; obtain ⟨e₁, rfl⟩ := mk_surjective t₁
  obtain ⟨e₂, rfl⟩ := mk_surjective u; intro h; rw [← mk_lam, ← mk_esub, mk_eq_mk_iff] at h; cases h

@[simp] theorem app_ne_var (t u : Term V) (x : V) : Term.app t u ≠ Term.var x :=
  (var_ne_app x t u).symm

@[simp] theorem app_ne_lam (t₁ t₂ : Term V) (x : V) (t : Term V) :
    Term.app t₁ t₂ ≠ Term.lam x t := (lam_ne_app x t t₁ t₂).symm

@[simp] theorem app_ne_esub (t₁ t₂ t : Term V) (x : V) (u : Term V) :
    Term.app t₁ t₂ ≠ Term.esub t x u := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t₁; obtain ⟨e₂, rfl⟩ := mk_surjective t₂
  obtain ⟨e₃, rfl⟩ := mk_surjective t; obtain ⟨e₄, rfl⟩ := mk_surjective u
  intro h; rw [← mk_app, ← mk_esub, mk_eq_mk_iff] at h; cases h

@[simp] theorem esub_ne_var (t : Term V) (x : V) (u : Term V) (y : V) :
    Term.esub t x u ≠ Term.var y := (var_ne_esub y t x u).symm

@[simp] theorem esub_ne_lam (t₁ : Term V) (x : V) (u : Term V) (y : V) (t : Term V) :
    Term.esub t₁ x u ≠ Term.lam y t := (lam_ne_esub y t t₁ x u).symm

@[simp] theorem esub_ne_app (t : Term V) (x : V) (u t₁ t₂ : Term V) :
    Term.esub t x u ≠ Term.app t₁ t₂ := (app_ne_esub t₁ t₂ t x u).symm

@[simp] theorem var_inj {x y : V} : Term.var x = Term.var y ↔ x = y := by
  constructor
  · intro h; rw [← mk_var, ← mk_var, mk_eq_mk_iff] at h; cases h; rfl
  · rintro rfl; rfl

@[simp] theorem app_inj {t₁ t₂ u₁ u₂ : Term V} :
    Term.app t₁ u₁ = Term.app t₂ u₂ ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t₁; obtain ⟨e₂, rfl⟩ := mk_surjective t₂
  obtain ⟨f₁, rfl⟩ := mk_surjective u₁; obtain ⟨f₂, rfl⟩ := mk_surjective u₂
  constructor
  · intro h; rw [← mk_app, ← mk_app, mk_eq_mk_iff] at h
    cases h with | app ht hu => exact ⟨mk_eq_mk_iff.mpr ht, mk_eq_mk_iff.mpr hu⟩
  · rintro ⟨h₁, h₂⟩; rw [h₁, h₂]

private theorem lam_eq_of_esub_eq {t₁ t₂ u₁ u₂ : Term V} {x₁ x₂ : V}
    (h : Term.esub t₁ x₁ u₁ = Term.esub t₂ x₂ u₂) :
    Term.lam x₁ t₁ = Term.lam x₂ t₂ ∧ u₁ = u₂ := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t₁; obtain ⟨e₂, rfl⟩ := mk_surjective t₂
  obtain ⟨f₁, rfl⟩ := mk_surjective u₁; obtain ⟨f₂, rfl⟩ := mk_surjective u₂
  simp only [← mk_esub, ← mk_lam, mk_eq_mk_iff] at h ⊢
  cases h with | esub L hL hu => exact ⟨.lam L hL, hu⟩

private theorem alphaEq_swap_perm_compose {t : PreTerm V} {π : Equiv.Perm V} {y z w : V}
    (hzt : z ∉ t.fv) (hwt : w ∉ (t.perm π).fv) :
    AlphaEq ((t.swapVar y z).perm (Equiv.swap (π z) w * π)) ((t.perm π).swapVar (π y) w) := by
  rw [PreTerm.swapVar_apply, ← PreTerm.perm_mul, PreTerm.swapVar_apply, ← PreTerm.perm_mul]
  refine alphaEq_perm_of_eqOn_fv fun v hv => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hvy : v = y
  · subst hvy; simp
  · have hvz : v ≠ z := fun h => hzt (h ▸ hv)
    have hpv_w : π v ≠ w := fun h =>
      hwt (by rw [PreTerm.fv_perm]; exact Finset.mem_image.mpr ⟨v, hv, h⟩)
    rw [Equiv.swap_apply_of_ne_of_ne hvy hvz,
      Equiv.swap_apply_of_ne_of_ne (fun h => hvz (π.injective h)) hpv_w,
      Equiv.swap_apply_of_ne_of_ne (fun h => hvy (π.injective h)) hpv_w]

private theorem alphaEq_swap_swap_cancel {t : PreTerm V} {y z w : V}
    (hzt : z ∉ t.fv) (hwt : w ∉ t.fv) :
    AlphaEq ((t.swapVar y z).perm (Equiv.swap z w)) (t.swapVar y w) := by
  simpa using alphaEq_swap_perm_compose (π := (1 : Equiv.Perm V)) (y := y) hzt (by simpa using hwt)

private theorem alphaEq_u_swap_perm {u₁ u₂ : PreTerm V} {π : Equiv.Perm V} {a b : V}
    (hu : AlphaEq (u₁.perm π) u₂) (ha : a ∉ (u₁.perm π).fv) (hb : b ∉ (u₁.perm π).fv) :
    AlphaEq (u₁.perm (Equiv.swap a b * π)) u₂ := by
  rw [PreTerm.perm_mul]
  refine (alphaEq_perm_of_idOn_fv fun v hv => ?_).trans hu
  exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hv)) (fun h => hb (h ▸ hv))

end Basic

section InfiniteVars

variable {V : Type u} [DecidableEq V] [Infinite V]

/-! ### Lifted Invariants -/

/-- Structural size of a term, invariant under α-equivalence. -/
def size : Term V → ℕ :=
  Quotient.lift PreTerm.size (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).size_eq)

theorem size_def : (Term.size (V := V)) =
    Quotient.lift PreTerm.size (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).size_eq) := by rfl

@[simp] theorem size_mk (e : PreTerm V) : (Term.mk e).size = e.size := by rfl

@[simp] theorem size_var (x : V) : (Term.var x).size = 1 := by
  rw [← mk_var, size_mk, PreTerm.size_var]

@[simp] theorem size_lam (x : V) (t : Term V) : (Term.lam x t).size = 1 + t.size := by
  obtain ⟨e, rfl⟩ := mk_surjective t; rw [← mk_lam, size_mk, PreTerm.size_lam, size_mk]

@[simp] theorem size_app (t u : Term V) : (Term.app t u).size = 1 + t.size + u.size := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_app, size_mk, PreTerm.size_app, size_mk, size_mk]

@[simp] theorem size_esub (t : Term V) (x : V) (u : Term V) :
    (Term.esub t x u).size = 1 + t.size + u.size := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_esub, size_mk, PreTerm.size_esub, size_mk, size_mk]

/-- Every term has strictly positive structural size. -/
theorem size_pos (t : Term V) : 0 < t.size := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact e.size_pos

/-- Permuting variables preserves structural size. -/
@[simp] theorem size_perm (π : Equiv.Perm V) (t : Term V) : (t.perm π).size = t.size := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact PreTerm.size_perm π e

/-- Swapping variables preserves structural size. -/
@[simp] theorem size_swapVar (x y : V) (t : Term V) : (t.swapVar x y).size = t.size := by
  rw [swapVar_apply, size_perm]

/-- Free variables of a term. -/
def fv : Term V → Finset V :=
  Quotient.lift PreTerm.fv (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).fv_eq)

theorem fv_def : (Term.fv (V := V)) =
    Quotient.lift PreTerm.fv (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).fv_eq) := by rfl

@[simp] theorem fv_mk (e : PreTerm V) : (Term.mk e).fv = e.fv := by rfl

@[simp] theorem fv_var (x : V) : (Term.var x).fv = {x} := by rw [← mk_var, fv_mk, PreTerm.fv_var]

@[simp] theorem fv_lam (x : V) (t : Term V) : (Term.lam x t).fv = t.fv.erase x := by
  obtain ⟨e, rfl⟩ := mk_surjective t; rw [← mk_lam, fv_mk, PreTerm.fv_lam, fv_mk]

@[simp] theorem fv_app (t u : Term V) : (Term.app t u).fv = t.fv ∪ u.fv := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_app, fv_mk, PreTerm.fv_app, fv_mk, fv_mk]

@[simp] theorem fv_esub (t : Term V) (x : V) (u : Term V) :
    (Term.esub t x u).fv = t.fv.erase x ∪ u.fv := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_esub, fv_mk, PreTerm.fv_esub, fv_mk, fv_mk]

/-- Free variables transform equivariantly under variable permutations. -/
theorem fv_perm (π : Equiv.Perm V) (t : Term V) : (t.perm π).fv = t.fv.image π := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact PreTerm.fv_perm π e

/-- Membership of a variable in `(t.perm π).fv`. -/
@[simp] theorem mem_fv_perm_iff (π : Equiv.Perm V) (t : Term V) (x : V) :
    x ∈ (t.perm π).fv ↔ π.symm x ∈ t.fv := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact PreTerm.mem_fv_perm_iff π e x

/-- Membership of a variable in `(t.swapVar x y).fv`. -/
@[simp] theorem mem_fv_swapVar_iff (x y z : V) (t : Term V) :
    z ∈ (t.swapVar x y).fv ↔ Equiv.swap x y z ∈ t.fv := by
  rw [swapVar_apply, mem_fv_perm_iff, Equiv.symm_swap]

/-- Shallow (open) free variables of a term, occurring outside λ-abstractions. -/
def ofv : Term V → Finset V :=
  Quotient.lift PreTerm.ofv (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).ofv_eq)

theorem ofv_def : (Term.ofv (V := V)) =
    Quotient.lift PreTerm.ofv (fun _ _ h => ((AlphaEq.setoid_r _ _).mp h).ofv_eq) := by rfl

@[simp] theorem ofv_mk (e : PreTerm V) : (Term.mk e).ofv = e.ofv := by rfl

@[simp] theorem ofv_var (x : V) : (Term.var x).ofv = {x} := by
  rw [← mk_var, ofv_mk, PreTerm.ofv_var]

@[simp] theorem ofv_lam (x : V) (t : Term V) : (Term.lam x t).ofv = ∅ := by
  obtain ⟨e, rfl⟩ := mk_surjective t; rw [← mk_lam, ofv_mk, PreTerm.ofv_lam]

@[simp] theorem ofv_app (t u : Term V) : (Term.app t u).ofv = t.ofv ∪ u.ofv := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_app, ofv_mk, PreTerm.ofv_app, ofv_mk, ofv_mk]

@[simp] theorem ofv_esub (t : Term V) (x : V) (u : Term V) :
    (Term.esub t x u).ofv = t.ofv.erase x ∪ u.ofv := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_esub, ofv_mk, PreTerm.ofv_esub, ofv_mk, ofv_mk]

/-- Every shallow free variable of a term is a free variable. -/
theorem ofv_subset_fv (t : Term V) : t.ofv ⊆ t.fv := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact e.ofv_subset_fv

/-- Shallow free variables transform equivariantly under variable permutations. -/
theorem ofv_perm (π : Equiv.Perm V) (t : Term V) : (t.perm π).ofv = t.ofv.image π := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact PreTerm.ofv_perm π e

/-- Membership of a variable in `(t.perm π).ofv`. -/
@[simp] theorem mem_ofv_perm_iff (π : Equiv.Perm V) (t : Term V) (x : V) :
    x ∈ (t.perm π).ofv ↔ π.symm x ∈ t.ofv := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact PreTerm.mem_ofv_perm_iff π e x

/-- Membership of a variable in `(t.swapVar x y).ofv`. -/
@[simp] theorem mem_ofv_swapVar_iff (x y z : V) (t : Term V) :
    z ∈ (t.swapVar x y).ofv ↔ Equiv.swap x y z ∈ t.ofv := by
  rw [swapVar_apply, mem_ofv_perm_iff, Equiv.symm_swap]

/-- Every value has no shallow free variables. -/
theorem ofv_eq_empty_of_isValue {t : Term V} (ht : t.IsValue) : t.ofv = ∅ := by
  rcases ht with ⟨x, t', rfl⟩; simp

/-- A term is a pure λ-term if it contains no explicit substitutions. -/
def isLambdaTerm : Term V → Prop :=
  Quotient.lift PreTerm.isLambdaTerm
    (fun _ _ h => propext ((AlphaEq.setoid_r _ _).mp h).isLambdaTerm_iff)

theorem isLambdaTerm_def : (Term.isLambdaTerm (V := V)) =
    Quotient.lift PreTerm.isLambdaTerm
      (fun _ _ h => propext ((AlphaEq.setoid_r _ _).mp h).isLambdaTerm_iff) := by rfl

@[simp] theorem isLambdaTerm_mk (e : PreTerm V) : (Term.mk e).isLambdaTerm ↔ e.isLambdaTerm := by
  rfl

@[simp] theorem isLambdaTerm_var (x : V) : (Term.var x).isLambdaTerm ↔ True := by
  rw [← mk_var, isLambdaTerm_mk, PreTerm.isLambdaTerm_var]

@[simp] theorem isLambdaTerm_lam (x : V) (t : Term V) :
    (Term.lam x t).isLambdaTerm ↔ t.isLambdaTerm := by
  obtain ⟨e, rfl⟩ := mk_surjective t
  rw [← mk_lam, isLambdaTerm_mk, PreTerm.isLambdaTerm_lam, isLambdaTerm_mk]

@[simp] theorem isLambdaTerm_app (t u : Term V) :
    (Term.app t u).isLambdaTerm ↔ t.isLambdaTerm ∧ u.isLambdaTerm := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_app, isLambdaTerm_mk, PreTerm.isLambdaTerm_app, isLambdaTerm_mk, isLambdaTerm_mk]

@[simp] theorem isLambdaTerm_esub (t : Term V) (x : V) (u : Term V) :
    (Term.esub t x u).isLambdaTerm ↔ False := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_esub, isLambdaTerm_mk, PreTerm.isLambdaTerm_esub]

/-- Being a pure λ-term is invariant under variable permutations. -/
@[simp] theorem isLambdaTerm_perm (π : Equiv.Perm V) (t : Term V) :
    (t.perm π).isLambdaTerm ↔ t.isLambdaTerm := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact PreTerm.isLambdaTerm_perm π e

/-- Being a pure λ-term is invariant under variable swapping. -/
@[simp] theorem isLambdaTerm_swapVar (x y : V) (t : Term V) :
    (t.swapVar x y).isLambdaTerm ↔ t.isLambdaTerm := by
  rw [swapVar_apply, isLambdaTerm_perm]

/-- A term is closed if it has no free variables. -/
def IsClosed (t : Term V) : Prop := t.fv = ∅

theorem isClosed_def : (Term.IsClosed (V := V)) = fun t => t.fv = ∅ := by rfl

@[simp] theorem isClosed_iff (t : Term V) : t.IsClosed ↔ t.fv = ∅ := by rfl

/-- A quotient term is closed iff its pre-term representative is closed. -/
theorem isClosed_mk_iff (e : PreTerm V) : (Term.mk e).IsClosed ↔ e.IsClosed := by
  rw [isClosed_iff, fv_mk, PreTerm.isClosed_iff]

/-- Closedness is invariant under variable permutations. -/
theorem isClosed_perm (π : Equiv.Perm V) (t : Term V) : (t.perm π).IsClosed ↔ t.IsClosed := by
  simp [fv_perm]

/-- Every closed term has no shallow free variables. -/
theorem ofv_eq_empty_of_isClosed {t : Term V} (ht : t.IsClosed) : t.ofv = ∅ :=
  Finset.subset_empty.mp (ht ▸ t.ofv_subset_fv)

/-! ### Injectivity, Equivariance on `fv`, and Exact α-Renaming Equations -/

@[simp] theorem lam_inj_same {x : V} {t₁ t₂ : Term V} :
    Term.lam x t₁ = Term.lam x t₂ ↔ t₁ = t₂ := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t₁; obtain ⟨e₂, rfl⟩ := mk_surjective t₂
  simp only [← mk_lam, mk_eq_mk_iff]; exact AlphaEq.lam_same_iff

@[simp] theorem esub_inj_same {x : V} {t₁ t₂ u₁ u₂ : Term V} :
    Term.esub t₁ x u₁ = Term.esub t₂ x u₂ ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t₁; obtain ⟨e₂, rfl⟩ := mk_surjective t₂
  obtain ⟨f₁, rfl⟩ := mk_surjective u₁; obtain ⟨f₂, rfl⟩ := mk_surjective u₂
  simp only [← mk_esub, mk_eq_mk_iff]; exact AlphaEq.esub_same_iff

/-- Two permutations agreeing on `t.fv` act identically on `t`. -/
theorem perm_eq_of_eqOn_fv {t : Term V} {π₁ π₂ : Equiv.Perm V}
    (h : ∀ x ∈ t.fv, π₁ x = π₂ x) : t.perm π₁ = t.perm π₂ := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact mk_eq_mk_iff.mpr (alphaEq_perm_of_eqOn_fv h)

/-- A permutation fixing every free variable of `t` acts trivially on `t`. -/
theorem perm_eq_self_of_idOn_fv {t : Term V} {π : Equiv.Perm V}
    (h : ∀ x ∈ t.fv, π x = x) : t.perm π = t := by
  obtain ⟨e, rfl⟩ := mk_surjective t; exact mk_eq_mk_iff.mpr (alphaEq_perm_of_idOn_fv h)

/-- Swapping two variables not free in `t` leaves `t` unchanged. -/
theorem swapVar_eq_self_of_notMem_fv {t : Term V} {x y : V}
    (hx : x ∉ t.fv) (hy : y ∉ t.fv) : t.swapVar x y = t := by
  rw [swapVar_apply]
  exact perm_eq_self_of_idOn_fv fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz))

/-- Exact α-renaming equation for λ-abstractions. -/
theorem lam_eq_lam_swap {x y : V} {t : Term V} (hy : y = x ∨ y ∉ t.fv) :
    Term.lam x t = Term.lam y (t.swapVar x y) := by
  obtain ⟨e, rfl⟩ := mk_surjective t
  rw [swapVar_mk, ← mk_lam, ← mk_lam, mk_eq_mk_iff]; exact AlphaEq.lam_swap x y e hy

/-- Exact α-renaming equation for explicit substitutions. -/
theorem esub_eq_esub_swap {x y : V} {t u : Term V} (hy : y = x ∨ y ∉ t.fv) :
    Term.esub t x u = Term.esub (t.swapVar x y) y u := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [swapVar_mk, ← mk_esub, ← mk_esub, mk_eq_mk_iff]; exact AlphaEq.esub_swap x y e₁ e₂ hy

/-- Exact characterization of equality between two λ-abstractions. -/
theorem lam_eq_lam_iff {x₁ x₂ : V} {t₁ t₂ : Term V} :
    Term.lam x₁ t₁ = Term.lam x₂ t₂ ↔
      (x₁ = x₂ ∧ t₁ = t₂) ∨ (x₁ ≠ x₂ ∧ x₁ ∉ t₂.fv ∧ t₁ = t₂.swapVar x₂ x₁) := by
  constructor
  · intro h
    by_cases hx : x₁ = x₂
    · subst hx; exact Or.inl ⟨rfl, lam_inj_same.mp h⟩
    · have hfv : t₁.fv.erase x₁ = t₂.fv.erase x₂ := by simpa using congrArg Term.fv h
      have hx₁ : x₁ ∉ t₂.fv := fun hmem =>
        (Finset.mem_erase.mp (hfv ▸ Finset.mem_erase.mpr ⟨hx, hmem⟩)).1 rfl
      exact Or.inr ⟨hx, hx₁, lam_inj_same.mp (h.trans (lam_eq_lam_swap (Or.inr hx₁)))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨_, hx₁, rfl⟩)
    · rfl
    · exact (lam_eq_lam_swap (Or.inr hx₁)).symm

/-- Exact characterization of equality between two explicit substitutions. -/
theorem esub_eq_esub_iff {t₁ t₂ u₁ u₂ : Term V} {x₁ x₂ : V} :
    Term.esub t₁ x₁ u₁ = Term.esub t₂ x₂ u₂ ↔
      u₁ = u₂ ∧ ((x₁ = x₂ ∧ t₁ = t₂) ∨ (x₁ ≠ x₂ ∧ x₁ ∉ t₂.fv ∧ t₁ = t₂.swapVar x₂ x₁)) := by
  constructor
  · intro h; obtain ⟨hlam, hu⟩ := lam_eq_of_esub_eq h; exact ⟨hu, lam_eq_lam_iff.mp hlam⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, hx₁, rfl⟩⟩
    · rfl
    · exact (esub_eq_esub_swap (Or.inr hx₁)).symm

/-- Every term has a well-bound pre-term representative whose binders avoid any finite set `S`. -/
theorem exists_wellBound_rep (t : Term V) (S : Finset V) :
    ∃ e : PreTerm V, Term.mk e = t ∧ e.WellBound ∧ Disjoint e.bv S := by
  obtain ⟨e₀, rfl⟩ := mk_surjective t
  obtain ⟨e, he, hwb, hdisj⟩ := exists_wellBound_alphaEq e₀ S
  exact ⟨e, mk_eq_mk_iff.mpr he.symm, hwb, hdisj⟩

/-! ### Barendregt Nominal Induction and Case Splitting -/

/-- Barendregt-style nominal induction on terms, choosing binders outside any finite set `S`. -/
@[elab_as_elim]
theorem induction_avoid (S : Finset V) {P : Term V → Prop}
    (var : ∀ x, P (.var x)) (lam : ∀ x t, x ∉ S → P t → P (.lam x t))
    (app : ∀ t u, P t → P u → P (.app t u))
    (esub : ∀ t x u, x ∉ S → P t → P u → P (.esub t x u)) (t : Term V) : P t := by
  suffices h : ∀ n (t : Term V), t.size ≤ n → P t from h t.size t le_rfl
  intro n; induction n with
  | zero => intro t ht; exact absurd (lt_of_lt_of_le t.size_pos ht) (Nat.not_lt_zero _)
  | succ n ih =>
    intro t ht; obtain ⟨e, rfl⟩ := mk_surjective t
    cases e with
    | var x => exact var x
    | app e₁ e₂ =>
      simp only [size_mk, PreTerm.size_app] at ht
      exact app _ _ (ih (Term.mk e₁) (by simp; omega)) (ih (Term.mk e₂) (by simp; omega))
    | lam x e' =>
      simp only [size_mk, PreTerm.size_lam] at ht
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (S ∪ e'.fv)
      rw [mk_lam, lam_eq_lam_swap (Or.inr (fun h' => hz (Finset.mem_union_right _ h')))]
      exact lam z _ (fun h' => hz (Finset.mem_union_left _ h')) (ih _ (by simp; omega))
    | esub e₁ x e₂ =>
      simp only [size_mk, PreTerm.size_esub] at ht
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (S ∪ e₁.fv)
      rw [mk_esub, esub_eq_esub_swap (Or.inr (fun h' => hz (Finset.mem_union_right _ h')))]
      exact esub _ z _ (fun h' => hz (Finset.mem_union_left _ h'))
        (ih _ (by simp; omega)) (ih (Term.mk e₂) (by simp; omega))

/-- Barendregt-style nominal case analysis on terms, choosing binders outside any finite set `S`. -/
@[elab_as_elim]
theorem casesOn_avoid (S : Finset V) {P : Term V → Prop} (t : Term V)
    (var : ∀ x, P (.var x)) (lam : ∀ x t', x ∉ S → P (.lam x t'))
    (app : ∀ t₁ t₂, P (.app t₁ t₂)) (esub : ∀ t₁ x u, x ∉ S → P (.esub t₁ x u)) : P t :=
  induction_avoid S var (fun x t' hx _ => lam x t' hx) (fun t₁ t₂ _ _ => app t₁ t₂)
    (fun t₁ x u hx _ _ => esub t₁ x u hx) t

/-! ### Capture-Avoiding Meta-Substitution -/

omit [DecidableEq V] in
private noncomputable def freshVar (S : Finset V) : V :=
  Classical.choose (Infinite.exists_notMem_finset S)

omit [DecidableEq V] in
private theorem freshVar_notMem (S : Finset V) : freshVar S ∉ S :=
  Classical.choose_spec (Infinite.exists_notMem_finset S)

private noncomputable def preSubst (e : PreTerm V) (x : V) (u : PreTerm V) : PreTerm V :=
  match e with
  | .var y => if y = x then u else .var y
  | .app t₁ t₂ => .app (preSubst t₁ x u) (preSubst t₂ x u)
  | .lam y t =>
      let z := freshVar (t.fv ∪ u.fv ∪ {x, y})
      .lam z (preSubst (t.swapVar y z) x u)
  | .esub t y s =>
      let z := freshVar (t.fv ∪ u.fv ∪ {x, y})
      .esub (preSubst (t.swapVar y z) x u) z (preSubst s x u)
termination_by e.size
decreasing_by
  all_goals simp only [PreTerm.size_app, PreTerm.size_lam, PreTerm.size_esub, PreTerm.size_swapVar]
  all_goals omega

private theorem preSubst_binder_step {n : ℕ}
    (ih : ∀ e₁ e₂ u₁ u₂ : PreTerm V, ∀ (π : Equiv.Perm V) (x : V),
      e₁.size ≤ n → AlphaEq (e₁.perm π) e₂ → AlphaEq (u₁.perm π) u₂ →
      AlphaEq ((preSubst e₁ x u₁).perm π) (preSubst e₂ (π x) u₂))
    {t₁ t₂ u₁ u₂ : PreTerm V} {π : Equiv.Perm V} {x y₁ y₂ : V} {L₀ : Finset V}
    (hsz₁ : t₁.size ≤ n) (hsz₂ : t₂.size ≤ n)
    (hL₀ : ∀ w, w ∉ L₀ → AlphaEq ((t₁.perm π).swapVar (π y₁) w) (t₂.swapVar y₂ w))
    (hu : AlphaEq (u₁.perm π) u₂) :
    let z₁ := freshVar (t₁.fv ∪ u₁.fv ∪ {x, y₁})
    let z₂ := freshVar (t₂.fv ∪ u₂.fv ∪ {π x, y₂})
    ∃ L : Finset V, ∀ w, w ∉ L →
      AlphaEq (((preSubst (t₁.swapVar y₁ z₁) x u₁).perm π).swapVar (π z₁) w)
        ((preSubst (t₂.swapVar y₂ z₂) (π x) u₂).swapVar z₂ w) := by
  intro z₁ z₂
  have hz₁ : z₁ ∉ t₁.fv ∪ u₁.fv ∪ {x, y₁} := freshVar_notMem _
  have hz₂ : z₂ ∉ t₂.fv ∪ u₂.fv ∪ {π x, y₂} := freshVar_notMem _
  refine ⟨L₀ ∪ t₂.fv ∪ u₂.fv ∪ (t₁.perm π).fv ∪ (u₁.perm π).fv ∪ {π x}, fun w hw => ?_⟩
  have hwx : w ≠ π x := fun h => hw (by simp [h])
  have h_lhs : AlphaEq (((preSubst (t₁.swapVar y₁ z₁) x u₁).perm π).swapVar (π z₁) w)
      (preSubst (t₂.swapVar y₂ w) (π x) u₂) := by
    rw [PreTerm.swapVar_apply, ← PreTerm.perm_mul]
    have hpx : (Equiv.swap (π z₁) w * π) x = π x := by
      simp only [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => hz₁ (by simp [(π.injective h).symm])) hwx.symm
    rw [← hpx]
    exact ih (t₁.swapVar y₁ z₁) (t₂.swapVar y₂ w) u₁ u₂ (Equiv.swap (π z₁) w * π) x
      (by simpa using hsz₁)
      ((alphaEq_swap_perm_compose (fun h => hz₁ (by simp [h])) (fun h => hw (by simp [h]))).trans
        (hL₀ w (fun h => hw (by simp [h]))))
      (alphaEq_u_swap_perm hu
        (by simpa [PreTerm.mem_fv_perm_iff] using fun h => hz₁ (by simp [h]))
        (fun h => hw (by simp [h])))
  have h_rhs : AlphaEq ((preSubst (t₂.swapVar y₂ z₂) (π x) u₂).swapVar z₂ w)
      (preSubst (t₂.swapVar y₂ w) (π x) u₂) := by
    rw [PreTerm.swapVar_apply]
    have hpx : Equiv.swap z₂ w (π x) = π x :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hz₂ (by simp [h.symm])) hwx.symm
    conv_rhs => rw [← hpx]
    exact ih (t₂.swapVar y₂ z₂) (t₂.swapVar y₂ w) u₂ u₂ (Equiv.swap z₂ w) (π x)
      (by simpa using hsz₂)
      (alphaEq_swap_swap_cancel (fun h => hz₂ (by simp [h])) (fun h => hw (by simp [h])))
      (alphaEq_perm_of_idOn_fv fun v hv => Equiv.swap_apply_of_ne_of_ne
        (fun h => hz₂ (by simp [h ▸ hv])) (fun h => hw (by simp [h ▸ hv])))
  exact h_lhs.trans h_rhs.symm

private theorem preSubst_perm_alphaEq_congr :
    ∀ (n : ℕ) (e₁ e₂ u₁ u₂ : PreTerm V) (π : Equiv.Perm V) (x : V),
      e₁.size ≤ n → AlphaEq (e₁.perm π) e₂ → AlphaEq (u₁.perm π) u₂ →
      AlphaEq ((preSubst e₁ x u₁).perm π) (preSubst e₂ (π x) u₂) := by
  intro n; induction n with
  | zero =>
    intro e₁ _ _ _ _ _ he₁; exact absurd (lt_of_lt_of_le e₁.size_pos he₁) (Nat.not_lt_zero _)
  | succ n ih =>
    intro e₁ e₂ u₁ u₂ π x he₁ h_e h_u
    cases e₁ with
    | var y =>
      rw [PreTerm.perm_var] at h_e; cases h_e; unfold preSubst
      by_cases hy : y = x
      · subst hy; simpa using h_u
      · have hpy : π y ≠ π x := fun h => hy (π.injective h); simp [hy, hpy, AlphaEq.var]
    | app t₁ s₁ =>
      rw [PreTerm.perm_app] at h_e; cases h_e with
      | app ht hs =>
        simp only [PreTerm.size_app] at he₁; unfold preSubst; rw [PreTerm.perm_app]
        exact .app (ih _ _ _ _ π x (by omega) ht h_u) (ih _ _ _ _ π x (by omega) hs h_u)
    | lam y₁ t₁ =>
      rw [PreTerm.perm_lam] at h_e; have hsz_eq := h_e.size_eq; cases h_e with
      | lam L₀ hL₀ =>
        simp only [PreTerm.size_lam, PreTerm.size_perm] at he₁ hsz_eq
        unfold preSubst; dsimp only; rw [PreTerm.perm_lam]
        obtain ⟨L, hL⟩ := preSubst_binder_step ih (by omega) (by omega) hL₀ h_u
        exact .lam L hL
    | esub t₁ y₁ s₁ =>
      rw [PreTerm.perm_esub] at h_e; have hsz_eq := h_e.size_eq; cases h_e with
      | esub L₀ hL₀ hs =>
        have hs_sz := hs.size_eq; simp only [PreTerm.size_perm] at hs_sz
        simp only [PreTerm.size_esub, PreTerm.size_perm] at he₁ hsz_eq
        unfold preSubst; dsimp only; rw [PreTerm.perm_esub]
        obtain ⟨L, hL⟩ := preSubst_binder_step ih (by omega) (by omega) hL₀ h_u
        exact .esub L hL (ih _ _ _ _ π x (by omega) hs h_u)

/-- Capture-avoiding meta-substitution `t[x := u]` on α-equivalence classes of terms. -/
noncomputable def subst (t : Term V) (x : V) (u : Term V) : Term V :=
  Quotient.lift₂ (fun e₁ e₂ => Term.mk (preSubst e₁ x e₂))
    (fun e₁ e₂ f₁ f₂ he hf => by
      have h := preSubst_perm_alphaEq_congr e₁.size e₁ f₁ e₂ f₂ 1 x le_rfl
        (by simpa using (AlphaEq.setoid_r _ _).mp he)
        (by simpa using (AlphaEq.setoid_r _ _).mp hf)
      exact mk_eq_mk_iff.mpr (by simpa using h)) t u

private theorem subst_mk (e₁ : PreTerm V) (x : V) (e₂ : PreTerm V) :
    (Term.mk e₁).subst x (Term.mk e₂) = Term.mk (preSubst e₁ x e₂) := by rfl

/-- Meta-substitution is equivariant under arbitrary variable permutations. -/
theorem subst_perm (π : Equiv.Perm V) (t : Term V) (x : V) (u : Term V) :
    (t.subst x u).perm π = (t.perm π).subst (π x) (u.perm π) := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [subst_mk, perm_mk, perm_mk, perm_mk, subst_mk, mk_eq_mk_iff]
  exact preSubst_perm_alphaEq_congr e₁.size e₁ (e₁.perm π) e₂ (e₂.perm π) π x le_rfl
    (AlphaEq.refl _) (AlphaEq.refl _)

/-- Substituting `u` for `x` in the variable `x` yields `u`. -/
@[simp] theorem subst_var_self (x : V) (u : Term V) : (Term.var x).subst x u = u := by
  obtain ⟨e, rfl⟩ := mk_surjective u; rw [← mk_var, subst_mk]; unfold preSubst; simp

/-- Substituting `u` for `x` in a distinct variable `y ≠ x` leaves `y` unchanged. -/
theorem subst_var_ne {x y : V} (h : y ≠ x) (u : Term V) : (Term.var y).subst x u = .var y := by
  obtain ⟨e, rfl⟩ := mk_surjective u; rw [← mk_var, subst_mk]; unfold preSubst; simp [h]

/-- Meta-substitution distributes over function application. -/
@[simp] theorem subst_app (t₁ t₂ : Term V) (x : V) (u : Term V) :
    (Term.app t₁ t₂).subst x u = .app (t₁.subst x u) (t₂.subst x u) := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t₁; obtain ⟨e₂, rfl⟩ := mk_surjective t₂
  obtain ⟨e₃, rfl⟩ := mk_surjective u
  rw [← mk_app, subst_mk, subst_mk, subst_mk, ← mk_app]; conv_lhs => unfold preSubst

private theorem notMem_fv_subst {t u : Term V} {x z : V}
    (hzx : z ≠ x) (hzt : z ∉ t.fv) (hzu : z ∉ u.fv) : z ∉ (t.subst x u).fv := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (t.fv ∪ u.fv ∪ (t.subst x u).fv ∪ {x, z})
  have hsw : (t.subst x u).swapVar z w = t.subst x u := by
    rw [swapVar_apply, subst_perm, ← swapVar_apply, ← swapVar_apply,
      Equiv.swap_apply_of_ne_of_ne hzx.symm (fun h => hw (by simp [h.symm])),
      swapVar_eq_self_of_notMem_fv hzt (fun h => hw (by simp [h])),
      swapVar_eq_self_of_notMem_fv hzu (fun h => hw (by simp [h]))]
  intro hmem
  exact hw (by simp [show w ∈ (t.subst x u).fv by rw [← hsw, mem_fv_swapVar_iff]; simpa using hmem])

private theorem subst_fresh_swap {e₁ e₂ : PreTerm V} {x y : V} (hyx : y ≠ x) (hyu : y ∉ e₂.fv) :
    let z := freshVar (e₁.fv ∪ e₂.fv ∪ {x, y})
    z ∉ ((Term.mk e₁).subst x (Term.mk e₂)).fv ∧
      Term.mk (preSubst (e₁.swapVar y z) x e₂) =
        ((Term.mk e₁).subst x (Term.mk e₂)).swapVar y z := by
  intro z; have hz : z ∉ e₁.fv ∪ e₂.fv ∪ {x, y} := freshVar_notMem _
  have hze₁ : z ∉ e₁.fv := fun h => hz (by simp [h])
  have hze₂ : z ∉ e₂.fv := fun h => hz (by simp [h])
  have hzx : z ≠ x := fun h => hz (by simp [h])
  refine ⟨notMem_fv_subst hzx hze₁ hze₂, ?_⟩
  symm; rw [swapVar_apply, subst_perm, ← swapVar_apply, ← swapVar_apply,
    Equiv.swap_apply_of_ne_of_ne hyx.symm hzx.symm,
    swapVar_eq_self_of_notMem_fv (t := Term.mk e₂) hyu hze₂, swapVar_mk, subst_mk]

/-- Meta-substitution pushes under a λ-binder when the binder is distinct from `x` and not free
in `u`. -/
theorem subst_lam_of_notMem {y x : V} {t u : Term V} (hyx : y ≠ x) (hyu : y ∉ u.fv) :
    (Term.lam y t).subst x u = .lam y (t.subst x u) := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_lam, subst_mk]; unfold preSubst
  obtain ⟨hz_sub, hswap⟩ := subst_fresh_swap (e₁ := e₁) (e₂ := e₂) hyx hyu
  rw [mk_lam, hswap, ← lam_eq_lam_swap (Or.inr hz_sub)]

/-- Meta-substitution pushes under an explicit substitution binder when the binder is distinct
from `x` and not free in `u`. -/
theorem subst_esub_of_notMem {y x : V} {t s u : Term V} (hyx : y ≠ x) (hyu : y ∉ u.fv) :
    (Term.esub t y s).subst x u = .esub (t.subst x u) y (s.subst x u) := by
  obtain ⟨e₁, rfl⟩ := mk_surjective t; obtain ⟨e₃, rfl⟩ := mk_surjective s
  obtain ⟨e₂, rfl⟩ := mk_surjective u
  rw [← mk_esub, subst_mk]; conv_lhs => unfold preSubst
  obtain ⟨hz_sub, hswap⟩ := subst_fresh_swap (e₁ := e₁) (e₂ := e₂) hyx hyu
  rw [mk_esub, hswap, ← subst_mk, ← esub_eq_esub_swap (Or.inr hz_sub)]

private theorem notMem_fv_subst_self {t u : Term V} {x : V} (hx : x ∉ u.fv) :
    x ∉ (t.subst x u).fv := by
  refine induction_avoid (insert x u.fv) (P := fun t => x ∉ (t.subst x u).fv) ?_ ?_ ?_ ?_ t
  · intro y; by_cases h : y = x
    · rw [h, subst_var_self]; exact hx
    · rw [subst_var_ne h]; simp [Ne.symm h]
  · intro y t hy ih
    rw [subst_lam_of_notMem (fun h => hy (by simp [h])) (fun h => hy (by simp [h]))]; simp [ih]
  · intro t₁ t₂ ih₁ ih₂; rw [subst_app]; simp [ih₁, ih₂]
  · intro t y s hy iht ihs
    rw [subst_esub_of_notMem (fun h => hy (by simp [h])) (fun h => hy (by simp [h]))]
    simp [iht, ihs]

/-- Free variables of `t.subst x u` are contained in `(t.fv.erase x) ∪ u.fv`. -/
theorem fv_subst_subset (t : Term V) (x : V) (u : Term V) :
    (t.subst x u).fv ⊆ t.fv.erase x ∪ u.fv := by
  intro z hz; by_contra hnot
  by_cases hzx : z = x
  · subst hzx; exact notMem_fv_subst_self (fun h => hnot (Finset.mem_union_right _ h)) hz
  · exact notMem_fv_subst hzx
      (fun h => hnot (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, h⟩)))
      (fun h => hnot (Finset.mem_union_right _ h)) hz

/-- Substituting for a variable not free in `t` leaves `t` unchanged. -/
theorem subst_of_notMem_fv {t : Term V} {x : V} (hx : x ∉ t.fv) (u : Term V) :
    t.subst x u = t := by
  refine induction_avoid (insert x u.fv) (P := fun t => x ∉ t.fv → t.subst x u = t)
    ?_ ?_ ?_ ?_ t hx
  · intro y hy; exact subst_var_ne (fun h => hy (by simp [h])) u
  · intro y t hy ih hxt; have hyx : y ≠ x := fun h => hy (by simp [h])
    rw [subst_lam_of_notMem hyx (fun h => hy (by simp [h])),
      ih (fun h => hxt (by simp [hyx.symm, h]))]
  · intro t₁ t₂ ih₁ ih₂ hxt
    rw [subst_app, ih₁ (fun h => hxt (by simp [h])), ih₂ (fun h => hxt (by simp [h]))]
  · intro t y s hy iht ihs hxt; have hyx : y ≠ x := fun h => hy (by simp [h])
    rw [subst_esub_of_notMem hyx (fun h => hy (by simp [h])),
      iht (fun h => hxt (by simp [hyx.symm, h])), ihs (fun h => hxt (by simp [h]))]

/-- Substituting for the bound variable of a λ-abstraction has no effect. -/
@[simp] theorem subst_lam_self (x : V) (t u : Term V) : (Term.lam x t).subst x u = .lam x t :=
  subst_of_notMem_fv (by simp) u

/-- Substituting for the bound variable of an explicit substitution acts only on its argument. -/
@[simp] theorem subst_esub_self (x : V) (t s u : Term V) :
    (Term.esub t x s).subst x u = .esub t x (s.subst x u) := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (t.fv ∪ u.fv ∪ {x})
  have hzt : z ∉ t.fv := fun h => hz (by simp [h])
  rw [esub_eq_esub_swap (Or.inr hzt),
    subst_esub_of_notMem (fun h => hz (by simp [h])) (fun h => hz (by simp [h])),
    subst_of_notMem_fv (by simpa using hzt), ← esub_eq_esub_swap (Or.inr hzt)]

/-- Substituting a variable for itself is the identity. -/
theorem subst_var_id (t : Term V) (x : V) : t.subst x (.var x) = t := by
  refine induction_avoid {x} (P := fun t => t.subst x (.var x) = t) ?_ ?_ ?_ ?_ t
  · intro y; by_cases h : y = x
    · rw [h]; exact subst_var_self x (.var x)
    · exact subst_var_ne h (.var x)
  · intro y t hy ih; have hyx : y ≠ x := by simpa using hy
    rw [subst_lam_of_notMem hyx (by simp [hyx]), ih]
  · intro t₁ t₂ ih₁ ih₂; rw [subst_app, ih₁, ih₂]
  · intro t y s hy iht ihs; have hyx : y ≠ x := by simpa using hy
    rw [subst_esub_of_notMem hyx (by simp [hyx]), iht, ihs]

/-- Meta-substitution preserves the pure λ-term predicate. -/
theorem isLambdaTerm_subst {t u : Term V} (ht : t.isLambdaTerm) (hu : u.isLambdaTerm) (x : V) :
    (t.subst x u).isLambdaTerm := by
  refine induction_avoid (insert x u.fv)
    (P := fun t => t.isLambdaTerm → (t.subst x u).isLambdaTerm) ?_ ?_ ?_ ?_ t ht
  · intro y _; by_cases h : y = x
    · rw [h]; simpa using hu
    · rw [subst_var_ne h]; simp
  · intro y t hy ih hlam
    rw [subst_lam_of_notMem (fun h => hy (by simp [h])) (fun h => hy (by simp [h])),
      isLambdaTerm_lam]
    exact ih (by simpa using hlam)
  · intro t₁ t₂ ih₁ ih₂ happ; simp only [isLambdaTerm_app] at happ
    rw [subst_app, isLambdaTerm_app]; exact ⟨ih₁ happ.1, ih₂ happ.2⟩
  · intro _ _ _ _ _ _ h; simp at h

/-- Substituting a fresh variable `y ∉ t.fv` for `x` coincides with swapping `x` and `y`. -/
theorem subst_swapVar_of_notMem_fv {t : Term V} {x y : V} (hy : y ∉ t.fv) :
    t.subst x (.var y) = t.swapVar x y := by
  refine induction_avoid {x, y}
    (P := fun t => y ∉ t.fv → t.subst x (.var y) = t.swapVar x y) ?_ ?_ ?_ ?_ t hy
  · intro z hz; by_cases hzx : z = x
    · rw [hzx]; simp
    · rw [subst_var_ne hzx, swapVar_var,
        Equiv.swap_apply_of_ne_of_ne hzx (fun h => hz (by simp [h]))]
  · intro z t hz ih hyt; have hzy : z ≠ y := fun h => hz (by simp [h])
    rw [subst_lam_of_notMem (fun h => hz (by simp [h])) (by simp [hzy]), swapVar_lam,
      Equiv.swap_apply_of_ne_of_ne (fun h => hz (by simp [h])) hzy,
      ih (fun h => hyt (by simp [hzy.symm, h]))]
  · intro t₁ t₂ ih₁ ih₂ hyt
    rw [subst_app, swapVar_app, ih₁ (fun h => hyt (by simp [h])), ih₂ (fun h => hyt (by simp [h]))]
  · intro t z s hz iht ihs hyt; have hzy : z ≠ y := fun h => hz (by simp [h])
    rw [subst_esub_of_notMem (fun h => hz (by simp [h])) (by simp [hzy]), swapVar_esub,
      Equiv.swap_apply_of_ne_of_ne (fun h => hz (by simp [h])) hzy,
      iht (fun h => hyt (by simp [hzy.symm, h])), ihs (fun h => hyt (by simp [h]))]

end InfiniteVars

end Term

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Two λ-abstractions with distinct binders are equal as α-equivalence classes. -/
theorem exists_lam_alpha_eq : Term.lam (0 : ℕ) (.var 0) = Term.lam 1 (.var 1) := by
  rw [Term.lam_eq_lam_swap (y := 1) (by simp)]; simp

/-- Capture-avoiding substitution renames bound variables to prevent capture:
substituting `1` for `0` inside `λ1. 0` keeps `1` free. -/
theorem exists_subst_capture_avoiding :
    ((Term.lam (1 : ℕ) (.var 0)).subst 0 (.var 1)).fv = {1} := by
  have hlam : Term.lam (1 : ℕ) (.var 0) = Term.lam 2 (.var 0) := by
    rw [Term.lam_eq_lam_swap (y := 2) (by simp)]; simp [Equiv.swap_apply_of_ne_of_ne]
  rw [hlam, Term.subst_lam_of_notMem (by decide) (by simp), Term.subst_var_self]; simp

end Witnesses

end LinearSubstitutionCalculus
