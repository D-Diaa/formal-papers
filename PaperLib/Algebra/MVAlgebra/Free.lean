module

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Logic.ManyValued.McNaughton

/-!
# Free MV-Algebras and Standard-Completeness Evaluation Calculus

This module constructs the free Chang MV-algebra `MVAlgebra.FreeMVAlgebra α` on an arbitrary
generating type `α : Type u` as the equational quotient of syntactic terms `MVTerm α` (from
`PaperLib.Algebra.MVAlgebra.Completeness`), equips it with its canonical `MVAlgebra` structure,
universal lifting property (`FreeMVAlgebra.lift`, `FreeMVAlgebra.homEquiv`), pointwise evaluation
(`FreeMVAlgebra.eval`), and for finitely many generators `Fin n`, establishes the canonical
evaluation homomorphism `FreeMVAlgebra.toMcNaughtonFun`, unit-cube evaluation
`FreeMVAlgebra.evalCube`, and the Chang-completeness consequences
`FreeMVAlgebra.eq_iff_evalCube_eq`, `FreeMVAlgebra.toMcNaughtonFun_injective`, and
`FreeMVAlgebra.mvLe_iff_evalCube_le`.

## Main declarations

- `MVTerm.mul`, `MVTerm.sub`, `MVTerm.sup`, `MVTerm.inf`, `MVTerm.nsmul`,
  `MVTerm.eval_eq_of_forall_small`: derived syntactic MV-term combinators and small-to-arbitrary
  universe equational transfer.
- `MVAlgebra.FreeMVAlgebra`, `MVAlgebra.FreeMVAlgebra.instMVAlgebra`,
  `MVAlgebra.FreeMVAlgebra.var`, `MVAlgebra.FreeMVAlgebra.mk`,
  `MVAlgebra.FreeMVAlgebra.mk_surjective`, `MVAlgebra.FreeMVAlgebra.lift`,
  `MVAlgebra.FreeMVAlgebra.homEquiv`, `MVAlgebra.FreeMVAlgebra.eval`,
  `MVAlgebra.FreeMVAlgebra.ext_hom`, `MVAlgebra.FreeMVAlgebra.instNontrivial`,
  `MVAlgebra.FreeMVAlgebra.var_zero_ne_mvZero`: the free MV-algebra on `α`, its universal
  property, evaluation calculus, and nontriviality.
- `MVAlgebra.FreeMVAlgebra.toMcNaughtonFun`, `MVAlgebra.FreeMVAlgebra.evalCube`,
  `MVAlgebra.FreeMVAlgebra.eq_iff_evalCube_eq`,
  `MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_injective`,
  `MVAlgebra.FreeMVAlgebra.mvLe_iff_evalCube_le`: canonical evaluation homomorphism into
  `McNaughton.McNaughtonFun n`, unit-cube evaluation into `unitInterval`, and Chang's
  standard-completeness injectivity and order-reflection theorems on `FreeMVAlgebra (Fin n)`.
-/

@[expose] public section

/-! ### Section 1: Derived Syntactic `MVTerm` Combinators and Universe Transfer -/

namespace MVTerm

section DerivedOps

variable {α : Type*} {A : Type*} [MVAlgebra A]

/-- Formal Łukasiewicz conjunction `t₁ ⊙ t₂ := ¬(¬t₁ ⊕ ¬t₂)`. -/
def mul (t₁ t₂ : MVTerm α) : MVTerm α := .neg (.add (.neg t₁) (.neg t₂))

/-- Formal truncated subtraction `t₁ ⊖ t₂ := t₁ ⊙ ¬t₂`. -/
def sub (t₁ t₂ : MVTerm α) : MVTerm α := mul t₁ (.neg t₂)

/-- Formal lattice join `t₁ ∨ t₂ := ¬(¬t₁ ⊕ t₂) ⊕ t₂`. -/
def sup (t₁ t₂ : MVTerm α) : MVTerm α := .add (.neg (.add (.neg t₁) t₂)) t₂

/-- Formal lattice meet `t₁ ∧ t₂ := ¬(¬t₁ ∨ ¬t₂)`. -/
def inf (t₁ t₂ : MVTerm α) : MVTerm α := .neg (sup (.neg t₁) (.neg t₂))

/-- Formal iterated `n`-fold Łukasiewicz sum `n · t`. -/
def nsmul : ℕ → MVTerm α → MVTerm α
  | 0, _ => .zero
  | n + 1, t => .add (nsmul n t) t

@[simp, grind =] theorem eval_mul (v : α → A) (t₁ t₂ : MVTerm α) :
    (mul t₁ t₂).eval v = MVAlgebra.mvMul (t₁.eval v) (t₂.eval v) := rfl

@[simp, grind =] theorem eval_sub (v : α → A) (t₁ t₂ : MVTerm α) :
    (sub t₁ t₂).eval v = MVAlgebra.mvSub (t₁.eval v) (t₂.eval v) := rfl

@[simp, grind =] theorem eval_sup (v : α → A) (t₁ t₂ : MVTerm α) :
    (sup t₁ t₂).eval v = MVAlgebra.mvSup (t₁.eval v) (t₂.eval v) := rfl

@[simp, grind =] theorem eval_inf (v : α → A) (t₁ t₂ : MVTerm α) :
    (inf t₁ t₂).eval v = MVAlgebra.mvInf (t₁.eval v) (t₂.eval v) := rfl

@[simp, grind =] theorem nsmul_zero (t : MVTerm α) : nsmul 0 t = .zero := rfl

@[simp, grind =] theorem nsmul_succ (n : ℕ) (t : MVTerm α) :
    nsmul (n + 1) t = .add (nsmul n t) t := rfl

@[simp, grind =] theorem eval_nsmul (v : α → A) (n : ℕ) (t : MVTerm α) :
    (nsmul n t).eval v = MVAlgebra.mvNSMul n (t.eval v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsmul_succ, eval_add, ih, MVAlgebra.mvNSMul_succ]

end DerivedOps

section UniverseTransfer

universe u v

/-- Kernel equivalence relation on `MVTerm α` induced by a valuation `w : α → A` into an
MV-algebra `A` in an arbitrary universe `Type v`. -/
private def evalKernelSetoid {α : Type u} {A : Type v} [MVAlgebra A] (w : α → A) :
    Setoid (MVTerm α) where
  r t₁ t₂ := t₁.eval w = t₂.eval w
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private def EvalKernelQuotient {α : Type u} {A : Type v} [MVAlgebra A] (w : α → A) : Type u :=
  _root_.Quotient (evalKernelSetoid w)

private instance instMVAlgebraEvalKernelQuotient {α : Type u} {A : Type v} [MVAlgebra A]
    (w : α → A) : MVAlgebra (EvalKernelQuotient w) where
  mvZero := _root_.Quotient.mk (evalKernelSetoid w) .zero
  mvNeg := _root_.Quotient.map .neg fun _ _ h ↦ by
    change MVAlgebra.mvNeg _ = MVAlgebra.mvNeg _
    exact congrArg MVAlgebra.mvNeg h
  mvAdd := _root_.Quotient.map₂ .add fun _ _ h₁ _ _ h₂ ↦ by
    change MVAlgebra.mvAdd _ _ = MVAlgebra.mvAdd _ _
    exact congrArg₂ MVAlgebra.mvAdd h₁ h₂
  mvAdd_assoc x y z := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rcases _root_.Quotient.exists_rep y with ⟨ty, rfl⟩
    rcases _root_.Quotient.exists_rep z with ⟨tz, rfl⟩
    exact _root_.Quotient.sound (MVAlgebra.mvAdd_assoc (tx.eval w) (ty.eval w) (tz.eval w))
  mvAdd_comm x y := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rcases _root_.Quotient.exists_rep y with ⟨ty, rfl⟩
    exact _root_.Quotient.sound (MVAlgebra.mvAdd_comm (tx.eval w) (ty.eval w))
  mvAdd_zero x := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    exact _root_.Quotient.sound (MVAlgebra.mvAdd_zero (tx.eval w))
  mvNeg_neg x := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    exact _root_.Quotient.sound (MVAlgebra.mvNeg_neg (tx.eval w))
  mvAdd_neg_zero x := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    exact _root_.Quotient.sound (MVAlgebra.mvAdd_neg_zero (tx.eval w))
  lukasiewicz x y := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rcases _root_.Quotient.exists_rep y with ⟨ty, rfl⟩
    exact _root_.Quotient.sound (MVAlgebra.lukasiewicz (tx.eval w) (ty.eval w))

private def evalKernelMk {α : Type u} {A : Type v} [MVAlgebra A]
    (w : α → A) (t : MVTerm α) : EvalKernelQuotient w :=
  _root_.Quotient.mk (evalKernelSetoid w) t

private theorem eval_evalKernelMk_var {α : Type u} {A : Type v} [MVAlgebra A]
    (w : α → A) (t : MVTerm α) :
    t.eval (fun i ↦ evalKernelMk w (.var i)) = evalKernelMk w t := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | neg _ ih => rw [eval_neg, ih]; rfl
  | add _ _ ih₁ ih₂ => rw [eval_add, ih₁, ih₂]; rfl

/-- Universe-polymorphic equational transfer: if two terms `t₁, t₂ : MVTerm α` (with `α : Type u`)
evaluate equally in every `MVAlgebra` living in `Type u`, then they evaluate equally in every
`MVAlgebra` living in any universe `Type v`. -/
theorem eval_eq_of_forall_small {α : Type u} {A : Type v} [MVAlgebra A]
    {t₁ t₂ : MVTerm α}
    (h : ∀ (B : Type u) [MVAlgebra B] (w : α → B), t₁.eval w = t₂.eval w)
    (v : α → A) :
    t₁.eval v = t₂.eval v := by
  have hq := h (EvalKernelQuotient v) (fun i ↦ evalKernelMk v (.var i))
  rw [eval_evalKernelMk_var, eval_evalKernelMk_var] at hq
  exact _root_.Quotient.exact hq

end UniverseTransfer

end MVTerm

/-! ### Section 2: Free Chang MV-Algebra on `α` -/

namespace MVAlgebra

section FreeMVAlgebraSection

universe u v

/-- Equational validity setoid on `MVTerm α`: two terms are equivalent if they agree under every
valuation into every `MVAlgebra` in the same universe `Type u` as `α`. -/
def freeMVSetoid (α : Type u) : Setoid (MVTerm α) where
  r t₁ t₂ := ∀ (B : Type u) [MVAlgebra B] (w : α → B), t₁.eval w = t₂.eval w
  iseqv :=
    ⟨fun _ _ _ _ ↦ rfl,
     fun h B _ w ↦ (h B w).symm,
     fun h₁ h₂ B _ w ↦ (h₁ B w).trans (h₂ B w)⟩

/-- The free Chang MV-algebra on a generating type `α : Type u`, constructed as the quotient of
syntactic MV-terms `MVTerm α` by the equational theory of MV-algebras. -/
def FreeMVAlgebra (α : Type u) : Type u :=
  _root_.Quotient (freeMVSetoid α)

namespace FreeMVAlgebra

/-- Canonical Chang `MVAlgebra` structure on `FreeMVAlgebra α`. -/
instance instMVAlgebra (α : Type u) : MVAlgebra (FreeMVAlgebra α) where
  mvZero := _root_.Quotient.mk (freeMVSetoid α) .zero
  mvNeg := _root_.Quotient.map .neg fun _ _ h B _ w ↦ by
    rw [MVTerm.eval_neg, MVTerm.eval_neg, h B w]
  mvAdd := _root_.Quotient.map₂ .add fun _ _ h₁ _ _ h₂ B _ w ↦ by
    rw [MVTerm.eval_add, MVTerm.eval_add, h₁ B w, h₂ B w]
  mvAdd_assoc x y z := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rcases _root_.Quotient.exists_rep y with ⟨ty, rfl⟩
    rcases _root_.Quotient.exists_rep z with ⟨tz, rfl⟩
    exact _root_.Quotient.sound fun B _ w ↦
      MVAlgebra.mvAdd_assoc (tx.eval w) (ty.eval w) (tz.eval w)
  mvAdd_comm x y := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rcases _root_.Quotient.exists_rep y with ⟨ty, rfl⟩
    exact _root_.Quotient.sound fun B _ w ↦ MVAlgebra.mvAdd_comm (tx.eval w) (ty.eval w)
  mvAdd_zero x := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    exact _root_.Quotient.sound fun B _ w ↦ MVAlgebra.mvAdd_zero (tx.eval w)
  mvNeg_neg x := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    exact _root_.Quotient.sound fun B _ w ↦ MVAlgebra.mvNeg_neg (tx.eval w)
  mvAdd_neg_zero x := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    exact _root_.Quotient.sound fun B _ w ↦ MVAlgebra.mvAdd_neg_zero (tx.eval w)
  lukasiewicz x y := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rcases _root_.Quotient.exists_rep y with ⟨ty, rfl⟩
    exact _root_.Quotient.sound fun B _ w ↦ MVAlgebra.lukasiewicz (tx.eval w) (ty.eval w)

/-- Quotient projection sending a syntactic term `t : MVTerm α` to its equivalence class in
`FreeMVAlgebra α`. -/
def mk {α : Type u} (t : MVTerm α) : FreeMVAlgebra α :=
  _root_.Quotient.mk (freeMVSetoid α) t

/-- Free generator `var i` associated to `i : α` in `FreeMVAlgebra α`. -/
def var {α : Type u} (i : α) : FreeMVAlgebra α :=
  mk (.var i)

/-- Definitional unfolding of `FreeMVAlgebra.var`. -/
theorem var_def {α : Type u} (i : α) : var i = mk (.var i) := rfl

@[simp, grind =] theorem mk_var {α : Type u} (i : α) : mk (.var i) = var i := rfl

@[simp, grind =] theorem mk_zero {α : Type u} :
    mk (.zero : MVTerm α) = (MVAlgebra.mvZero : FreeMVAlgebra α) := rfl

@[simp, grind =] theorem mk_neg {α : Type u} (t : MVTerm α) :
    mk (.neg t) = MVAlgebra.mvNeg (mk t) := rfl

@[simp, grind =] theorem mk_add {α : Type u} (t₁ t₂ : MVTerm α) :
    mk (.add t₁ t₂) = MVAlgebra.mvAdd (mk t₁) (mk t₂) := rfl

@[simp, grind =] theorem mk_one {α : Type u} :
    mk (MVTerm.one : MVTerm α) = (MVAlgebra.mvOne : FreeMVAlgebra α) := rfl

@[simp, grind =] theorem mk_mul {α : Type u} (t₁ t₂ : MVTerm α) :
    mk (MVTerm.mul t₁ t₂) = MVAlgebra.mvMul (mk t₁) (mk t₂) := rfl

@[simp, grind =] theorem mk_sub {α : Type u} (t₁ t₂ : MVTerm α) :
    mk (MVTerm.sub t₁ t₂) = MVAlgebra.mvSub (mk t₁) (mk t₂) := rfl

@[simp, grind =] theorem mk_sup {α : Type u} (t₁ t₂ : MVTerm α) :
    mk (MVTerm.sup t₁ t₂) = MVAlgebra.mvSup (mk t₁) (mk t₂) := rfl

@[simp, grind =] theorem mk_inf {α : Type u} (t₁ t₂ : MVTerm α) :
    mk (MVTerm.inf t₁ t₂) = MVAlgebra.mvInf (mk t₁) (mk t₂) := rfl

@[simp, grind =] theorem mk_nsmul {α : Type u} (n : ℕ) (t : MVTerm α) :
    mk (MVTerm.nsmul n t) = MVAlgebra.mvNSMul n (mk t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MVTerm.nsmul_succ, mk_add, ih, MVAlgebra.mvNSMul_succ]

/-- Evaluating a syntactic term `t : MVTerm α` at the free generators `FreeMVAlgebra.var` yields
its quotient class `FreeMVAlgebra.mk t`. -/
@[simp, grind =] theorem eval_var_eq_mk {α : Type u} (t : MVTerm α) :
    t.eval (var : α → FreeMVAlgebra α) = mk t := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | neg _ ih => rw [MVTerm.eval_neg, ih, mk_neg]
  | add _ _ ih₁ ih₂ => rw [MVTerm.eval_add, ih₁, ih₂, mk_add]

/-- Every element of `FreeMVAlgebra α` is the equivalence class of some syntactic term. -/
theorem mk_surjective (α : Type u) :
    Function.Surjective (mk : MVTerm α → FreeMVAlgebra α) :=
  _root_.Quotient.exists_rep

/-- Equality of quotient classes `mk t₁ = mk t₂` holds iff `t₁` and `t₂` have identical
evaluations in every `MVAlgebra` of universe `Type u`. -/
theorem mk_eq_mk_iff {α : Type u} {t₁ t₂ : MVTerm α} :
    mk t₁ = mk t₂ ↔ ∀ (B : Type u) [MVAlgebra B] (w : α → B), t₁.eval w = t₂.eval w :=
  _root_.Quotient.eq (r := freeMVSetoid α)

/-- Two MV-homomorphisms out of `FreeMVAlgebra α` are equal iff they agree on all free
generators `var i`. -/
@[ext] theorem ext_hom {α : Type u} {A : Type v} [MVAlgebra A]
    {φ ψ : MVHom (FreeMVAlgebra α) A}
    (h : ∀ i : α, φ (var i) = ψ (var i)) : φ = ψ := by
  ext f
  rcases mk_surjective α f with ⟨t, rfl⟩
  rw [← eval_var_eq_mk, φ.map_eval, ψ.map_eval]
  congr 1
  exact funext h

/-- Universal lift of a valuation `v : α → A` (into an `MVAlgebra A` in any universe `Type v`)
to a bundled MV-homomorphism `FreeMVAlgebra α → A`. -/
def lift {α : Type u} {A : Type v} [MVAlgebra A] (v : α → A) :
    MVHom (FreeMVAlgebra α) A where
  toFun := _root_.Quotient.lift (fun t : MVTerm α ↦ t.eval v)
    fun _ _ h ↦ MVTerm.eval_eq_of_forall_small h v
  map_mvZero' := rfl
  map_mvNeg' x := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rfl
  map_mvAdd' x y := by
    rcases _root_.Quotient.exists_rep x with ⟨tx, rfl⟩
    rcases _root_.Quotient.exists_rep y with ⟨ty, rfl⟩
    rfl

@[simp, grind =] theorem lift_mk {α : Type u} {A : Type v} [MVAlgebra A]
    (v : α → A) (t : MVTerm α) : lift v (mk t) = t.eval v := rfl

@[simp, grind =] theorem lift_var {α : Type u} {A : Type v} [MVAlgebra A]
    (v : α → A) (i : α) : lift v (var i) = v i := rfl

/-- Precomposing a lifted MV-homomorphism with another MV-homomorphism `φ : MVHom A B` equals
lifting `φ ∘ v`. -/
@[simp, grind =] theorem comp_lift {α : Type u} {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (φ : MVHom A B) (v : α → A) :
    φ.comp (lift v) = lift (φ ∘ v) := by
  ext i
  simp

/-- Lifting the free generators `var` recovers the identity MV-homomorphism on `FreeMVAlgebra α`. -/
@[simp, grind =] theorem lift_var_id (α : Type u) :
    lift (var : α → FreeMVAlgebra α) = MVHom.id (FreeMVAlgebra α) := by
  ext i
  simp

/-- Universal property bijection `MVHom (FreeMVAlgebra α) A ≃ (α → A)` given by restriction to
the free generators `var i`. -/
def homEquiv (α : Type u) (A : Type v) [MVAlgebra A] :
    MVHom (FreeMVAlgebra α) A ≃ (α → A) where
  toFun φ i := φ (var i)
  invFun v := lift v
  left_inv φ := ext_hom fun i ↦ lift_var (fun j ↦ φ (var j)) i
  right_inv v := funext fun i ↦ lift_var v i

@[simp, grind =] theorem homEquiv_apply {α : Type u} {A : Type v} [MVAlgebra A]
    (φ : MVHom (FreeMVAlgebra α) A) (i : α) :
    homEquiv α A φ i = φ (var i) := rfl

@[simp, grind =] theorem homEquiv_symm_apply {α : Type u} {A : Type v} [MVAlgebra A]
    (v : α → A) : (homEquiv α A).symm v = lift v := rfl

/-- Evaluation `eval f v` of an element `f : FreeMVAlgebra α` at a valuation `v : α → A` in an
arbitrary MV-algebra `A`. -/
def eval {α : Type u} {A : Type v} [MVAlgebra A] (f : FreeMVAlgebra α) (v : α → A) : A :=
  lift v f

/-- Definitional unfolding of `FreeMVAlgebra.eval`. -/
theorem eval_def {α : Type u} {A : Type v} [MVAlgebra A] (f : FreeMVAlgebra α) (v : α → A) :
    eval f v = lift v f := rfl

section EvalAPI

variable {α : Type u} {A B : Type*} [MVAlgebra A] [MVAlgebra B]

@[simp, grind =] theorem eval_mk (t : MVTerm α) (v : α → A) :
    eval (mk t) v = t.eval v := rfl

@[simp, grind =] theorem eval_var (i : α) (v : α → A) :
    eval (var i) v = v i := rfl

@[simp, grind =] theorem eval_mvZero (v : α → A) :
    eval (MVAlgebra.mvZero : FreeMVAlgebra α) v = MVAlgebra.mvZero := rfl

@[simp, grind =] theorem eval_mvOne (v : α → A) :
    eval (MVAlgebra.mvOne : FreeMVAlgebra α) v = MVAlgebra.mvOne :=
  (lift v).map_mvOne

@[simp, grind =] theorem eval_mvNeg (f : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvNeg f) v = MVAlgebra.mvNeg (eval f v) :=
  (lift v).map_mvNeg f

@[simp, grind =] theorem eval_mvAdd (f g : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvAdd f g) v = MVAlgebra.mvAdd (eval f v) (eval g v) :=
  (lift v).map_mvAdd f g

@[simp, grind =] theorem eval_mvMul (f g : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvMul f g) v = MVAlgebra.mvMul (eval f v) (eval g v) :=
  (lift v).map_mvMul f g

@[simp, grind =] theorem eval_mvSub (f g : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvSub f g) v = MVAlgebra.mvSub (eval f v) (eval g v) :=
  (lift v).map_mvSub f g

@[simp, grind =] theorem eval_mvImp (f g : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvImp f g) v = MVAlgebra.mvImp (eval f v) (eval g v) :=
  (lift v).map_mvImp f g

@[simp, grind =] theorem eval_mvSup (f g : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvSup f g) v = MVAlgebra.mvSup (eval f v) (eval g v) :=
  (lift v).map_mvSup f g

@[simp, grind =] theorem eval_mvInf (f g : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvInf f g) v = MVAlgebra.mvInf (eval f v) (eval g v) :=
  (lift v).map_mvInf f g

@[simp, grind =] theorem eval_mvNSMul (n : ℕ) (f : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvNSMul n f) v = MVAlgebra.mvNSMul n (eval f v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MVAlgebra.mvNSMul_succ, eval_mvAdd, ih, MVAlgebra.mvNSMul_succ]

@[simp, grind =] theorem eval_mvDist (f g : FreeMVAlgebra α) (v : α → A) :
    eval (MVAlgebra.mvDist f g) v = MVAlgebra.mvDist (eval f v) (eval g v) := by
  simp only [MVAlgebra.mvDist_def, eval_mvAdd, eval_mvSub]

/-- Evaluating `f : FreeMVAlgebra α` at the free generators `var` recovers `f`. -/
@[simp, grind =] theorem eval_self_var (f : FreeMVAlgebra α) :
    eval f (var : α → FreeMVAlgebra α) = f := by
  rw [eval_def, lift_var_id, MVHom.id_apply]

/-- Naturality of `FreeMVAlgebra.eval` under MV-homomorphisms: `φ (eval f v) = eval f (φ ∘ v)`. -/
theorem map_eval (φ : MVHom A B) (f : FreeMVAlgebra α) (v : α → A) :
    φ (eval f v) = eval f (φ ∘ v) := by
  rw [eval_def, eval_def, ← MVHom.comp_apply, comp_lift]

/-- Monotonicity of evaluation with respect to `MVAlgebra.mvLe`. -/
theorem eval_mono {f g : FreeMVAlgebra α} (h : MVAlgebra.mvLe f g) (v : α → A) :
    MVAlgebra.mvLe (eval f v) (eval g v) :=
  (lift v).map_mvLe h

end EvalAPI

/-- Every free MV-algebra `FreeMVAlgebra α` is nontrivial (`mvOne ≠ mvZero`), witnessed by
evaluating at the constant-zero valuation into `unitInterval`. -/
instance instNontrivial (α : Type u) : Nontrivial (FreeMVAlgebra α) := by
  refine MVAlgebra.nontrivial_iff_mvOne_ne_mvZero.mpr fun h10 ↦ ?_
  have h := congrArg (eval · (fun _ : α ↦ (MVAlgebra.mvZero : unitInterval))) h10
  rw [eval_mvOne, eval_mvZero] at h
  have hcoe := congrArg Subtype.val h
  simp only [coe_mvOne_icc, coe_mvZero_icc] at hcoe
  exact one_ne_zero hcoe

/-- Distinctness witness on a single generator: `var 0 ≠ mvZero` in `FreeMVAlgebra (Fin 1)`. -/
theorem var_zero_ne_mvZero :
    (var (0 : Fin 1) : FreeMVAlgebra (Fin 1)) ≠ MVAlgebra.mvZero := by
  intro h
  have h1 := congrArg (eval · (fun _ : Fin 1 ↦ (MVAlgebra.mvOne : unitInterval))) h
  rw [eval_var, eval_mvZero] at h1
  have hcoe := congrArg Subtype.val h1
  simp only [coe_mvOne_icc, coe_mvZero_icc] at hcoe
  exact one_ne_zero hcoe

/-! ### Section 3: Canonical Evaluation into Bundled McNaughton Functions on `[0, 1]^n` -/

/-- Canonical MV-algebra homomorphism `FreeMVAlgebra (Fin n) → McNaughton.McNaughtonFun n`
sending each free generator `var i` to the coordinate projection `McNaughton.McNaughtonFun.proj i`.
-/
def toMcNaughtonFun (n : ℕ) :
    MVHom (FreeMVAlgebra (Fin n)) (McNaughton.McNaughtonFun n) :=
  lift McNaughton.McNaughtonFun.proj

/-- Definitional unfolding of `FreeMVAlgebra.toMcNaughtonFun`. -/
theorem toMcNaughtonFun_def (n : ℕ) :
    toMcNaughtonFun n = lift McNaughton.McNaughtonFun.proj := rfl

@[simp, grind =] theorem toMcNaughtonFun_var {n : ℕ} (i : Fin n) :
    toMcNaughtonFun n (var i) = McNaughton.McNaughtonFun.proj i := rfl

/-- Unit-cube evaluation of `f : FreeMVAlgebra (Fin n)` at `x : Fin n → unitInterval`. -/
def evalCube {n : ℕ} (f : FreeMVAlgebra (Fin n)) (x : Fin n → unitInterval) : unitInterval :=
  eval f x

/-- Definitional unfolding of `FreeMVAlgebra.evalCube`. -/
theorem evalCube_def {n : ℕ} (f : FreeMVAlgebra (Fin n)) (x : Fin n → unitInterval) :
    evalCube f x = eval f x := rfl

/-- Evaluating the bundled McNaughton function `toMcNaughtonFun n f` at `x : Fin n → unitInterval`
coincides with `evalCube f x`. -/
@[simp, grind =] theorem toMcNaughtonFun_apply {n : ℕ} (f : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    toMcNaughtonFun n f x = evalCube f x := by
  have h : (McNaughton.McNaughtonFun.evalMVHom x).comp (toMcNaughtonFun n) = lift x := by
    ext i
    simp [toMcNaughtonFun_def]
  exact DFunLike.congr_fun h f

@[simp, grind =] theorem evalCube_var {n : ℕ} (i : Fin n) (x : Fin n → unitInterval) :
    evalCube (var i) x = x i := rfl

@[simp, grind =] theorem evalCube_mk {n : ℕ} (t : MVTerm (Fin n)) (x : Fin n → unitInterval) :
    evalCube (mk t) x = t.eval x := rfl

@[simp, grind =] theorem evalCube_mvZero {n : ℕ} (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvZero : FreeMVAlgebra (Fin n)) x = MVAlgebra.mvZero := rfl

@[simp, grind =] theorem evalCube_mvOne {n : ℕ} (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvOne : FreeMVAlgebra (Fin n)) x = MVAlgebra.mvOne :=
  eval_mvOne x

@[simp, grind =] theorem evalCube_mvNeg {n : ℕ} (f : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvNeg f) x = MVAlgebra.mvNeg (evalCube f x) :=
  eval_mvNeg f x

@[simp, grind =] theorem evalCube_mvAdd {n : ℕ} (f g : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvAdd f g) x = MVAlgebra.mvAdd (evalCube f x) (evalCube g x) :=
  eval_mvAdd f g x

@[simp, grind =] theorem evalCube_mvMul {n : ℕ} (f g : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvMul f g) x = MVAlgebra.mvMul (evalCube f x) (evalCube g x) :=
  eval_mvMul f g x

@[simp, grind =] theorem evalCube_mvSub {n : ℕ} (f g : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvSub f g) x = MVAlgebra.mvSub (evalCube f x) (evalCube g x) :=
  eval_mvSub f g x

@[simp, grind =] theorem evalCube_mvSup {n : ℕ} (f g : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvSup f g) x = MVAlgebra.mvSup (evalCube f x) (evalCube g x) :=
  eval_mvSup f g x

@[simp, grind =] theorem evalCube_mvInf {n : ℕ} (f g : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvInf f g) x = MVAlgebra.mvInf (evalCube f x) (evalCube g x) :=
  eval_mvInf f g x

@[simp, grind =] theorem evalCube_mvNSMul {n : ℕ} (k : ℕ) (f : FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) :
    evalCube (MVAlgebra.mvNSMul k f) x = MVAlgebra.mvNSMul k (evalCube f x) :=
  eval_mvNSMul k f x

/-! ### Section 4: Chang's Standard Completeness on `FreeMVAlgebra (Fin n)` -/

/-- Two elements of `FreeMVAlgebra (Fin n)` are equal if and only if their evaluations on
`Fin n → unitInterval` agree everywhere (Chang's completeness theorem). -/
theorem eq_iff_evalCube_eq {n : ℕ} (f g : FreeMVAlgebra (Fin n)) :
    f = g ↔ ∀ x : Fin n → unitInterval, evalCube f x = evalCube g x := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rcases mk_surjective (Fin n) f with ⟨tf, rfl⟩
  rcases mk_surjective (Fin n) g with ⟨tg, rfl⟩
  rw [mk_eq_mk_iff]
  exact (MVTerm.forall_eval_eq_iff_realUnitInterval.{0} tf tg).mpr h

/-- The canonical evaluation homomorphism
`toMcNaughtonFun n : FreeMVAlgebra (Fin n) → McNaughtonFun n` is injective. -/
theorem toMcNaughtonFun_injective (n : ℕ) :
    Function.Injective (toMcNaughtonFun n) := by
  intro f g hfg
  rw [eq_iff_evalCube_eq]
  intro x
  have hx := DFunLike.congr_fun hfg x
  rwa [toMcNaughtonFun_apply, toMcNaughtonFun_apply] at hx

/-- The natural MV-order on `FreeMVAlgebra (Fin n)` coincides with pointwise comparison of
`evalCube` on `[0, 1]^n`. -/
theorem mvLe_iff_evalCube_le {n : ℕ} {f g : FreeMVAlgebra (Fin n)} :
    MVAlgebra.mvLe f g ↔ ∀ x : Fin n → unitInterval, evalCube f x ≤ evalCube g x := by
  rw [MVAlgebra.mvLe_iff_mvSub_eq_zero, eq_iff_evalCube_eq]
  refine forall_congr' fun x ↦ ?_
  rw [evalCube_mvSub, evalCube_mvZero, ← MVAlgebra.mvLe_iff_mvSub_eq_zero, mvLe_icc_iff]

end FreeMVAlgebra

end FreeMVAlgebraSection

end MVAlgebra
