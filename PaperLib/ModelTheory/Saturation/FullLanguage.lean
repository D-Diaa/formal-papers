module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Full Language on a Base Set and Star-Extension Calculus

This module defines the full first-order language `FirstOrder.Language.fullOn α` having a function
symbol for every finite-arity operation `(Fin n → α) → α` and a relation symbol for every
finite-arity predicate `(Fin n → α) → Prop`, equips `α` with its canonical structure, and develops
the star-extension calculus (`starFun`, `starFun₁`, `starFun₂`, `starFunVec`, `starSet`, `starPred`,
`starRel₂`, `starRel`, `starTupleSet`) along any elementary embedding `e : α ↪ₑ[fullOn α] M`.

We establish function identities, composition/associativity/commutativity transfer, and Boolean,
image, preimage, product, swap, and existential-projection laws for `starSet`, `starRel₂`, and
`starTupleSet`.

## Main declarations

- `FirstOrder.Language.fullOn`, `FirstOrder.Language.instStructureFullOn`: the full language on
  `α` and its canonical structure on `α`.
- `FirstOrder.Language.fullOn.starFun`, `FirstOrder.Language.fullOn.starFun₁`,
  `FirstOrder.Language.fullOn.starFun₂`, `FirstOrder.Language.fullOn.starFunVec`,
  `FirstOrder.Language.fullOn.starSet`, `FirstOrder.Language.fullOn.starPred`,
  `FirstOrder.Language.fullOn.starRel₂`, `FirstOrder.Language.fullOn.starRel`,
  `FirstOrder.Language.fullOn.starTupleSet`: nonstandard extensions of functions, sets, predicates,
  and relations along an elementary embedding `e : α ↪ₑ[fullOn α] M`.
- `FirstOrder.Language.fullOn.starFun₁Term`, `FirstOrder.Language.fullOn.starSetFormula`,
  `FirstOrder.Language.fullOn.starRel₂Formula`: syntactic term and formula constructors for unary
  star functions, star sets, and binary star relations.
-/

@[expose] public section

universe u w

namespace FirstOrder.Language

section FullLanguageDef

/-- The full first-order language on a base type `α`, containing a function symbol for every
`n`-ary operation `(Fin n → α) → α` and a relation symbol for every `n`-ary predicate
`(Fin n → α) → Prop`. -/
def fullOn (α : Type u) : Language.{u, u} where
  Functions n := (Fin n → α) → α
  Relations n := (Fin n → α) → Prop

/-- Definitional unfolding of the function symbols of `FirstOrder.Language.fullOn`. -/
lemma fullOn_functions_def (α : Type u) (n : ℕ) :
    (fullOn α).Functions n = ((Fin n → α) → α) := rfl

/-- Definitional unfolding of the relation symbols of `FirstOrder.Language.fullOn`. -/
lemma fullOn_relations_def (α : Type u) (n : ℕ) :
    (fullOn α).Relations n = ((Fin n → α) → Prop) := rfl

/-- The canonical `(fullOn α).Structure` instance on `α`, interpreting every function and relation
symbol by evaluation. -/
instance instStructureFullOn (α : Type u) : (fullOn α).Structure α where
  funMap f x := f x
  RelMap R x := R x

/-- Evaluation of a function symbol of `FirstOrder.Language.fullOn` in the canonical structure on
`α`. -/
@[simp, grind =]
theorem fullOn_funMap {α : Type u} {n : ℕ} (f : (fullOn α).Functions n) (x : Fin n → α) :
    Structure.funMap (L := fullOn α) f x = f x := rfl

/-- Evaluation of a relation symbol of `FirstOrder.Language.fullOn` in the canonical structure on
`α`. -/
@[simp, grind =]
theorem fullOn_relMap {α : Type u} {n : ℕ} (R : (fullOn α).Relations n) (x : Fin n → α) :
    Structure.RelMap (L := fullOn α) R x ↔ R x := Iff.rfl

end FullLanguageDef

namespace fullOn

section StarDefinitions

variable {α : Type u} {M : Type w} [(fullOn α).Structure M]

/-- Nonstandard extension of an `n`-ary operation `f : (Fin n → α) → α` along an elementary
embedding `e : α ↪ₑ[fullOn α] M`. -/
def starFun (_e : α ↪ₑ[fullOn α] M) {n : ℕ} (f : (Fin n → α) → α) (x : Fin n → M) : M :=
  Structure.funMap (L := fullOn α) f x

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starFun`. -/
lemma starFun_def (e : α ↪ₑ[fullOn α] M) {n : ℕ} (f : (Fin n → α) → α) (x : Fin n → M) :
    starFun e f x = Structure.funMap (L := fullOn α) f x := rfl

/-- Nonstandard extension of a unary function `f : α → α` along `e : α ↪ₑ[fullOn α] M`. -/
def starFun₁ (e : α ↪ₑ[fullOn α] M) (f : α → α) (x : M) : M :=
  starFun e (fun v : Fin 1 → α ↦ f (v 0)) (fun _ ↦ x)

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starFun₁`. -/
lemma starFun₁_def (e : α ↪ₑ[fullOn α] M) (f : α → α) (x : M) :
    starFun₁ e f x = starFun e (fun v : Fin 1 → α ↦ f (v 0)) (fun _ ↦ x) := rfl

/-- Matrix-tuple evaluation form of `FirstOrder.Language.fullOn.starFun₁`. -/
theorem starFun₁_eq_funMap (e : α ↪ₑ[fullOn α] M) (f : α → α) (x : M) :
    starFun₁ e f x = Structure.funMap (L := fullOn α) (fun v : Fin 1 → α ↦ f (v 0)) ![x] := by
  rw [starFun₁_def, starFun_def]
  exact congr_arg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)

/-- Nonstandard extension of a binary operation `f : α → α → α` along `e : α ↪ₑ[fullOn α] M`. -/
def starFun₂ (e : α ↪ₑ[fullOn α] M) (f : α → α → α) (x y : M) : M :=
  starFun e (fun v : Fin 2 → α ↦ f (v 0) (v 1)) ![x, y]

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starFun₂`. -/
lemma starFun₂_def (e : α ↪ₑ[fullOn α] M) (f : α → α → α) (x y : M) :
    starFun₂ e f x y = starFun e (fun v : Fin 2 → α ↦ f (v 0) (v 1)) ![x, y] := rfl

/-- Nonstandard extension of a tuple-valued map `h : α → Fin k → α` along `e : α ↪ₑ[fullOn α] M`.
-/
def starFunVec (e : α ↪ₑ[fullOn α] M) {k : ℕ} (h : α → Fin k → α) (x : M) : Fin k → M :=
  fun i ↦ starFun₁ e (fun a ↦ h a i) x

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starFunVec`. -/
lemma starFunVec_def (e : α ↪ₑ[fullOn α] M) {k : ℕ} (h : α → Fin k → α) (x : M) :
    starFunVec e h x = fun i ↦ starFun₁ e (fun a ↦ h a i) x := rfl

/-- Coordinatewise evaluation of `FirstOrder.Language.fullOn.starFunVec`. -/
@[simp, grind =]
theorem starFunVec_apply (e : α ↪ₑ[fullOn α] M) {k : ℕ} (h : α → Fin k → α) (x : M) (i : Fin k) :
    starFunVec e h x i = starFun₁ e (fun a ↦ h a i) x :=
  rfl

/-- Nonstandard extension `*A ⊆ M` of a subset `A ⊆ α` along `e : α ↪ₑ[fullOn α] M`. -/
def starSet (_e : α ↪ₑ[fullOn α] M) (A : Set α) : Set M :=
  {x | Structure.RelMap (L := fullOn α) (n := 1) (fun v ↦ v 0 ∈ A) (fun _ ↦ x)}

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starSet`. -/
lemma starSet_def (e : α ↪ₑ[fullOn α] M) (A : Set α) :
    starSet e A =
      {x | Structure.RelMap (L := fullOn α) (n := 1) (fun v ↦ v 0 ∈ A) (fun _ ↦ x)} :=
  rfl

/-- Membership characterization of `FirstOrder.Language.fullOn.starSet`. -/
@[grind =]
theorem mem_starSet_iff (e : α ↪ₑ[fullOn α] M) (A : Set α) (x : M) :
    x ∈ starSet e A ↔
      Structure.RelMap (L := fullOn α) (n := 1) (fun v ↦ v 0 ∈ A) (fun _ ↦ x) :=
  Iff.rfl

/-- Matrix-tuple evaluation form of membership in `FirstOrder.Language.fullOn.starSet`. -/
theorem mem_starSet_iff_relMap (e : α ↪ₑ[fullOn α] M) (A : Set α) (x : M) :
    x ∈ starSet e A ↔
      Structure.RelMap (L := fullOn α) (n := 1) (fun v : Fin 1 → α ↦ v 0 ∈ A) ![x] := by
  rw [mem_starSet_iff]
  refine iff_of_eq (congr_arg _ ?_)
  exact funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl

/-- Nonstandard extension of a unary predicate `P : α → Prop` along `e : α ↪ₑ[fullOn α] M`. -/
def starPred (e : α ↪ₑ[fullOn α] M) (P : α → Prop) (x : M) : Prop :=
  x ∈ starSet e {a | P a}

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starPred`. -/
lemma starPred_def (e : α ↪ₑ[fullOn α] M) (P : α → Prop) (x : M) :
    starPred e P x = (x ∈ starSet e {a | P a}) := rfl

/-- Logical equivalence unfolding `FirstOrder.Language.fullOn.starPred`. -/
@[grind =]
theorem starPred_iff (e : α ↪ₑ[fullOn α] M) (P : α → Prop) (x : M) :
    starPred e P x ↔ x ∈ starSet e {a | P a} := Iff.rfl

/-- Nonstandard extension `*S ⊆ M × M` of a binary relation set `S ⊆ α × α` along
`e : α ↪ₑ[fullOn α] M`. -/
def starRel₂ (_e : α ↪ₑ[fullOn α] M) (S : Set (α × α)) : Set (M × M) :=
  {z | Structure.RelMap (L := fullOn α) (n := 2) (fun v ↦ (v 0, v 1) ∈ S) ![z.1, z.2]}

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starRel₂`. -/
lemma starRel₂_def (e : α ↪ₑ[fullOn α] M) (S : Set (α × α)) :
    starRel₂ e S =
      {z | Structure.RelMap (L := fullOn α) (n := 2) (fun v ↦ (v 0, v 1) ∈ S) ![z.1, z.2]} := rfl

/-- Membership characterization of `FirstOrder.Language.fullOn.starRel₂`. -/
@[grind =]
theorem mem_starRel₂_iff (e : α ↪ₑ[fullOn α] M) (S : Set (α × α)) (z : M × M) :
    z ∈ starRel₂ e S ↔
      Structure.RelMap (L := fullOn α) (n := 2) (fun v ↦ (v 0, v 1) ∈ S) ![z.1, z.2] := Iff.rfl

/-- Pair-evaluation form of membership in `FirstOrder.Language.fullOn.starRel₂`. -/
theorem mem_starRel₂_iff_relMap (e : α ↪ₑ[fullOn α] M) (S : Set (α × α)) (x y : M) :
    (x, y) ∈ starRel₂ e S ↔
      Structure.RelMap (L := fullOn α) (n := 2) (fun v ↦ (v 0, v 1) ∈ S) ![x, y] := Iff.rfl

/-- Nonstandard extension of a binary relation `R : α → α → Prop` along `e : α ↪ₑ[fullOn α] M`. -/
def starRel (e : α ↪ₑ[fullOn α] M) (R : α → α → Prop) (x y : M) : Prop :=
  (x, y) ∈ starRel₂ e {z | R z.1 z.2}

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starRel`. -/
lemma starRel_def (e : α ↪ₑ[fullOn α] M) (R : α → α → Prop) (x y : M) :
    starRel e R x y = ((x, y) ∈ starRel₂ e {z | R z.1 z.2}) := rfl

/-- Logical equivalence unfolding `FirstOrder.Language.fullOn.starRel`. -/
@[grind =]
theorem starRel_iff (e : α ↪ₑ[fullOn α] M) (R : α → α → Prop) (x y : M) :
    starRel e R x y ↔ (x, y) ∈ starRel₂ e {z | R z.1 z.2} := Iff.rfl

/-- Nonstandard extension `*S ⊆ M^k` of a `k`-tuple subset `S ⊆ α^k` along
`e : α ↪ₑ[fullOn α] M`. -/
def starTupleSet (_e : α ↪ₑ[fullOn α] M) {k : ℕ} (S : Set (Fin k → α)) : Set (Fin k → M) :=
  {x | Structure.RelMap (L := fullOn α) (n := k) (fun v ↦ v ∈ S) x}

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starTupleSet`. -/
lemma starTupleSet_def (e : α ↪ₑ[fullOn α] M) {k : ℕ} (S : Set (Fin k → α)) :
    starTupleSet e S = {x | Structure.RelMap (L := fullOn α) (n := k) (fun v ↦ v ∈ S) x} := rfl

/-- Membership characterization of `FirstOrder.Language.fullOn.starTupleSet`. -/
@[grind =]
theorem mem_starTupleSet_iff (e : α ↪ₑ[fullOn α] M) {k : ℕ} (S : Set (Fin k → α))
    (x : Fin k → M) :
    x ∈ starTupleSet e S ↔ Structure.RelMap (L := fullOn α) (n := k) (fun v ↦ v ∈ S) x := Iff.rfl

end StarDefinitions

section TransferHelpers

variable {α : Type u} {M : Type w} [(fullOn α).Structure M]

private abbrev fun1Sym (f : α → α) : (fullOn α).Functions 1 := fun v ↦ f (v 0)

private abbrev fun2Sym (f : α → α → α) : (fullOn α).Functions 2 := fun v ↦ f (v 0) (v 1)

private abbrev rel1Sym (A : Set α) : (fullOn α).Relations 1 := fun v ↦ v 0 ∈ A

private abbrev rel2Sym (S : Set (α × α)) : (fullOn α).Relations 2 := fun v ↦ (v 0, v 1) ∈ S

private abbrev relKSym {k : ℕ} (S : Set (Fin k → α)) : (fullOn α).Relations k := fun v ↦ v ∈ S

/-- Term representing unary function application of `f : α → α` in `FirstOrder.Language.fullOn α`.
-/
def starFun₁Term (f : α → α) {ι : Type*} (t : (fullOn α).Term ι) : (fullOn α).Term ι :=
  Functions.apply₁ (L := fullOn α) (fun v : Fin 1 → α ↦ f (v 0)) t

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starFun₁Term`. -/
lemma starFun₁Term_def (f : α → α) {ι : Type*} (t : (fullOn α).Term ι) :
    starFun₁Term f t = Functions.apply₁ (L := fullOn α) (fun v : Fin 1 → α ↦ f (v 0)) t := rfl

/-- Realization of `FirstOrder.Language.fullOn.starFun₁Term` in any `M` along `e`. -/
theorem realize_starFun₁Term (e : α ↪ₑ[fullOn α] M) (f : α → α) {ι : Type*}
    (t : (fullOn α).Term ι) (v : ι → M) :
    (starFun₁Term f t).realize v = starFun₁ e f (t.realize v) := by
  let fSym : (fullOn α).Functions 1 := fun u ↦ f (u 0)
  change (fSym.apply₁ t).realize v = starFun₁ e f (t.realize v)
  rw [Term.realize_functions_apply₁, starFun₁_eq_funMap]

/-- Formula asserting membership in `*A` for a term in `FirstOrder.Language.fullOn α`. -/
def starSetFormula (A : Set α) {ι : Type*} (t : (fullOn α).Term ι) : (fullOn α).Formula ι :=
  Relations.formula₁ (L := fullOn α) (fun v : Fin 1 → α ↦ v 0 ∈ A) t

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starSetFormula`. -/
lemma starSetFormula_def (A : Set α) {ι : Type*} (t : (fullOn α).Term ι) :
    starSetFormula A t = Relations.formula₁ (L := fullOn α) (fun v : Fin 1 → α ↦ v 0 ∈ A) t := rfl

/-- Realization of `FirstOrder.Language.fullOn.starSetFormula` in any `M` along `e`. -/
theorem realize_starSetFormula (e : α ↪ₑ[fullOn α] M) (A : Set α) {ι : Type*}
    (t : (fullOn α).Term ι) (v : ι → M) :
    (starSetFormula A t).Realize v ↔ t.realize v ∈ starSet e A := by
  let rSym : (fullOn α).Relations 1 := fun u ↦ u 0 ∈ A
  change (rSym.formula₁ t).Realize v ↔ t.realize v ∈ starSet e A
  rw [Formula.realize_rel₁, ← mem_starSet_iff_relMap]

/-- Formula asserting membership in `*S` for two terms in `FirstOrder.Language.fullOn α`. -/
def starRel₂Formula (S : Set (α × α)) {ι : Type*} (t₁ t₂ : (fullOn α).Term ι) :
    (fullOn α).Formula ι :=
  Relations.formula₂ (L := fullOn α) (fun v : Fin 2 → α ↦ (v 0, v 1) ∈ S) t₁ t₂

/-- Definitional unfolding of `FirstOrder.Language.fullOn.starRel₂Formula`. -/
lemma starRel₂Formula_def (S : Set (α × α)) {ι : Type*} (t₁ t₂ : (fullOn α).Term ι) :
    starRel₂Formula S t₁ t₂ =
      Relations.formula₂ (L := fullOn α) (fun v : Fin 2 → α ↦ (v 0, v 1) ∈ S) t₁ t₂ := rfl

/-- Realization of `FirstOrder.Language.fullOn.starRel₂Formula` in any `M` along `e`. -/
theorem realize_starRel₂Formula (e : α ↪ₑ[fullOn α] M) (S : Set (α × α)) {ι : Type*}
    (t₁ t₂ : (fullOn α).Term ι) (v : ι → M) :
    (starRel₂Formula S t₁ t₂).Realize v ↔ (t₁.realize v, t₂.realize v) ∈ starRel₂ e S := by
  let rSym : (fullOn α).Relations 2 := fun u ↦ (u 0, u 1) ∈ S
  change (rSym.formula₂ t₁ t₂).Realize v ↔ (t₁.realize v, t₂.realize v) ∈ starRel₂ e S
  rw [Formula.realize_rel₂, ← mem_starRel₂_iff_relMap]

private lemma forall_fin_transfer (e : α ↪ₑ[fullOn α] M) {k : ℕ}
    {φ : (fullOn α).BoundedFormula Empty k}
    (h : ∀ as : Fin k → α, φ.Realize Empty.elim as) :
    ∀ xs : Fin k → M, φ.Realize Empty.elim xs := by
  have hsent : α ⊨ φ.alls := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    simpa only [Subsingleton.elim default (Empty.elim : Empty → α)] using h
  have hM : M ⊨ φ.alls := (e.map_sentence φ.alls).mp hsent
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hM
  simpa only [Subsingleton.elim (default : Empty → M) Empty.elim] using hM

private lemma realize_bvar {α : Type u} {γ : Type*} [(fullOn α).Structure γ] {k : ℕ}
    (xs : Fin k → γ) (i : Fin k) :
    (&i : (fullOn α).Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i :=
  rfl

private lemma realize_fun1_var (e : α ↪ₑ[fullOn α] M) {k : ℕ} (f : α → α) (xs : Fin k → M)
    (i : Fin k) :
    ((fun1Sym f).apply₁ (&i)).realize (Sum.elim (Empty.elim : Empty → M) xs) =
      starFun₁ e f (xs i) := by
  rw [Term.realize_functions_apply₁, realize_bvar, starFun₁_eq_funMap]

private lemma realize_fun2_vars (e : α ↪ₑ[fullOn α] M) {k : ℕ} (f : α → α → α) (xs : Fin k → M)
    (i j : Fin k) :
    ((fun2Sym f).apply₂ (&i) (&j)).realize (Sum.elim (Empty.elim : Empty → M) xs) =
      starFun₂ e f (xs i) (xs j) := by
  rw [Term.realize_functions_apply₂, realize_bvar, realize_bvar, starFun₂_def, starFun_def]

private lemma realize_rel1_var (e : α ↪ₑ[fullOn α] M) {k : ℕ} (A : Set α) (xs : Fin k → M)
    (i : Fin k) :
    ((rel1Sym A).boundedFormula₁ (&i)).Realize Empty.elim xs ↔ xs i ∈ starSet e A := by
  rw [BoundedFormula.realize_rel₁, realize_bvar, ← mem_starSet_iff_relMap]

private lemma realize_rel2_vars (e : α ↪ₑ[fullOn α] M) {k : ℕ} (S : Set (α × α))
    (xs : Fin k → M) (i j : Fin k) :
    ((rel2Sym S).boundedFormula₂ (&i) (&j)).Realize Empty.elim xs ↔
      (xs i, xs j) ∈ starRel₂ e S := by
  rw [BoundedFormula.realize_rel₂, realize_bvar, realize_bvar, ← mem_starRel₂_iff_relMap]

private lemma realize_relK_vars (e : α ↪ₑ[fullOn α] M) {k : ℕ} (S : Set (Fin k → α))
    (xs : Fin k → M) :
    ((relKSym S).boundedFormula (fun i ↦ &i)).Realize Empty.elim xs ↔ xs ∈ starTupleSet e S := by
  rw [BoundedFormula.realize_rel, mem_starTupleSet_iff]
  rfl

private lemma comp_vec2 {α₀ β₀ : Type*} (g : α₀ → β₀) (a b : α₀) :
    (![g a, g b] : Fin 2 → β₀) = g ∘ ![a, b] :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Subsingleton.elim j 0]; rfl) i

end TransferHelpers

section FunctionTransfer

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

/-- Evaluating the star extension of an `n`-ary function `f` on an embedded tuple `e ∘ a` gives
`e (f a)`. -/
@[simp]
theorem starFun_const {n : ℕ} (f : (Fin n → α) → α) (a : Fin n → α) :
    starFun e f (e ∘ a) = e (f a) := by
  let fSym : (fullOn α).Functions n := f
  rw [starFun_def, ← e.map_fun fSym a, fullOn_funMap]

/-- Evaluating the star extension of a unary function `f` at `e a` gives `e (f a)`. -/
@[simp]
theorem starFun₁_const (f : α → α) (a : α) :
    starFun₁ e f (e a) = e (f a) := by
  have hcomp : (fun _ : Fin 1 ↦ e a) = e ∘ (fun _ : Fin 1 ↦ a) := rfl
  rw [starFun₁_def, hcomp, starFun_const]

/-- Evaluating the star extension of a binary operation `f` at `(e a, e b)` gives `e (f a b)`. -/
@[simp]
theorem starFun₂_const (f : α → α → α) (a b : α) :
    starFun₂ e f (e a) (e b) = e (f a b) := by
  rw [starFun₂_def, comp_vec2 e a b, starFun_const]
  rfl

/-- Evaluating the star extension of a tuple map `h : α → Fin k → α` at `e a` gives `e ∘ h a`. -/
@[simp]
theorem starFunVec_const {k : ℕ} (h : α → Fin k → α) (a : α) :
    starFunVec e h (e a) = e ∘ h a :=
  funext fun i ↦ starFun₁_const e (fun b ↦ h b i) a

/-- If two unary functions `f, g : α → α` agree everywhere on `α`, their star extensions agree on
`M`. -/
theorem starFun₁_congr_of_forall {f g : α → α} (hfg : ∀ a : α, f a = g a) (x : M) :
    starFun₁ e f x = starFun₁ e g x := by
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((fun1Sym f).apply₁ (&0)).bdEqual ((fun1Sym g).apply₁ (&0))
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, fun1Sym, hfg]
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rwa [BoundedFormula.realize_bdEqual, realize_fun1_var, realize_fun1_var] at hM

/-- The star extension of the identity map on `α` is the identity map on `M`. -/
@[simp]
theorem starFun₁_id (x : M) : starFun₁ e id x = x := by
  let φ : (fullOn α).BoundedFormula Empty 1 := ((fun1Sym id).apply₁ (&0)).bdEqual (&0)
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, fun1Sym]
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rwa [BoundedFormula.realize_bdEqual, realize_fun1_var, realize_bvar] at hM

/-- Star extension commutes with unary function composition: `*(g ∘ f) x = *g (*f x)`. -/
theorem starFun₁_comp (g f : α → α) (x : M) :
    starFun₁ e (g ∘ f) x = starFun₁ e g (starFun₁ e f x) := by
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((fun1Sym (g ∘ f)).apply₁ (&0)).bdEqual ((fun1Sym g).apply₁ ((fun1Sym f).apply₁ (&0)))
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, fun1Sym]
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rwa [BoundedFormula.realize_bdEqual, realize_fun1_var, Term.realize_functions_apply₁,
    realize_fun1_var, ← starFun₁_eq_funMap] at hM

/-- Associativity of a binary operation transfers to its star extension. -/
theorem starFun₂_assoc {f : α → α → α} (hass : ∀ a b c : α, f (f a b) c = f a (f b c))
    (x y z : M) :
    starFun₂ e f (starFun₂ e f x y) z = starFun₂ e f x (starFun₂ e f y z) := by
  let φ : (fullOn α).BoundedFormula Empty 3 :=
    ((fun2Sym f).apply₂ ((fun2Sym f).apply₂ (&0) (&1)) (&2)).bdEqual
      ((fun2Sym f).apply₂ (&0) ((fun2Sym f).apply₂ (&1) (&2)))
  have hα : ∀ as : Fin 3 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, fun2Sym, hass]
  simpa [φ, fun2Sym, starFun₂_def, starFun_def] using forall_fin_transfer e hα ![x, y, z]

/-- Commutativity of a binary operation transfers to its star extension. -/
theorem starFun₂_comm {f : α → α → α} (hcomm : ∀ a b : α, f a b = f b a) (x y : M) :
    starFun₂ e f x y = starFun₂ e f y x := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((fun2Sym f).apply₂ (&0) (&1)).bdEqual ((fun2Sym f).apply₂ (&1) (&0))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, fun2Sym, hcomm]
  simpa [φ, fun2Sym, starFun₂_def, starFun_def] using forall_fin_transfer e hα ![x, y]

/-- Factoring a binary operation `h a b = k (f a) (g b)` transfers to `starFun₂` and `starFun₁`.
-/
theorem starFun₂_comp_left_right {h k : α → α → α} {f g : α → α}
    (heq : ∀ a b : α, h a b = k (f a) (g b)) (x y : M) :
    starFun₂ e h x y = starFun₂ e k (starFun₁ e f x) (starFun₁ e g y) := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((fun2Sym h).apply₂ (&0) (&1)).bdEqual
      ((fun2Sym k).apply₂ ((fun1Sym f).apply₁ (&0)) ((fun1Sym g).apply₁ (&1)))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, fun1Sym, fun2Sym, heq]
  have hM := forall_fin_transfer e hα ![x, y]
  rw [BoundedFormula.realize_bdEqual, realize_fun2_vars e, Term.realize_functions_apply₂,
    realize_fun1_var e, realize_fun1_var e] at hM
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, starFun₂_def, starFun_def] using hM

/-- Postcomposing a binary operation `f` with a unary function `k` transfers from
`∀ a b, k (f a b) = h a b` to `starFun₁ e k (starFun₂ e f x y) = starFun₂ e h x y`. -/
theorem starFun₁_comp_fun₂ {k : α → α} {f h : α → α → α}
    (heq : ∀ a b : α, k (f a b) = h a b) (x y : M) :
    starFun₁ e k (starFun₂ e f x y) = starFun₂ e h x y := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((fun1Sym k).apply₁ ((fun2Sym f).apply₂ (&0) (&1))).bdEqual ((fun2Sym h).apply₂ (&0) (&1))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, fun1Sym, fun2Sym, heq]
  have hM := forall_fin_transfer e hα ![x, y]
  rw [BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, realize_fun2_vars,
    realize_fun2_vars, ← starFun₁_eq_funMap] at hM
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hM

/-- Composition of unary star functions collapses whenever `g (f a) = h a` pointwise on `α`. -/
theorem starFun₁_starFun₁_eq {f g h : α → α} (heq : ∀ a : α, g (f a) = h a) (x : M) :
    starFun₁ e g (starFun₁ e f x) = starFun₁ e h x := by
  rw [← starFun₁_comp]
  exact starFun₁_congr_of_forall e heq x

/-- Diagonal application of `starFun₂` to unary star extensions reduces to `starFun₁`. -/
theorem starFun₂_diag_fun₁ (k : α → α → α) (f g : α → α) (x : M) :
    starFun₂ e k (starFun₁ e f x) (starFun₁ e g x) =
      starFun₁ e (fun a ↦ k (f a) (g a)) x := by
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((fun2Sym k).apply₂ ((fun1Sym f).apply₁ (&0)) ((fun1Sym g).apply₁ (&0))).bdEqual
      ((fun1Sym (fun a ↦ k (f a) (g a))).apply₁ (&0))
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, fun1Sym, fun2Sym]
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rw [BoundedFormula.realize_bdEqual, Term.realize_functions_apply₂, realize_fun1_var e,
    realize_fun1_var e, realize_fun1_var e] at hM
  simpa only [starFun₂_def, starFun_def] using hM

/-- A binary star operation equal everywhere to its first argument projects onto the first input.
-/
theorem starFun₂_eq_fst_of_forall {op : α → α → α} (h : ∀ a b : α, op a b = a) (x y : M) :
    starFun₂ e op x y = x := by
  let φ : (fullOn α).BoundedFormula Empty 2 := ((fun2Sym op).apply₂ (&0) (&1)).bdEqual (&0)
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, fun2Sym, h]
  have hM := forall_fin_transfer e hα ![x, y]
  rwa [BoundedFormula.realize_bdEqual, realize_fun2_vars e, realize_bvar] at hM

end FunctionTransfer

section TupleSetTransfer

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

/-- An embedded tuple `e ∘ v` belongs to `*S` if and only if `v ∈ S`. -/
@[simp]
theorem starTupleSet_const {k : ℕ} (S : Set (Fin k → α)) (v : Fin k → α) :
    e ∘ v ∈ starTupleSet e S ↔ v ∈ S := by
  let rSym : (fullOn α).Relations k := fun u ↦ u ∈ S
  rw [mem_starTupleSet_iff]
  exact (e.map_rel rSym v).trans (fullOn_relMap rSym v)

/-- The star extension of `Set.univ : Set (Fin k → α)` is `Set.univ`. -/
@[simp]
theorem starTupleSet_univ {k : ℕ} : starTupleSet e (Set.univ : Set (Fin k → α)) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  let φ : (fullOn α).BoundedFormula Empty k := (relKSym Set.univ).boundedFormula (fun i ↦ &i)
  have hα : ∀ as : Fin k → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, relKSym]
  exact (realize_relK_vars e Set.univ x).mp (forall_fin_transfer e hα x)

/-- Star extension of `k`-tuple sets commutes with complementation. -/
@[simp]
theorem starTupleSet_compl {k : ℕ} (S : Set (Fin k → α)) :
    starTupleSet e Sᶜ = (starTupleSet e S)ᶜ := by
  ext x
  let φ : (fullOn α).BoundedFormula Empty k :=
    ((relKSym Sᶜ).boundedFormula (fun i ↦ &i)).iff ((relKSym S).boundedFormula (fun i ↦ &i)).not
  have hα : ∀ as : Fin k → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, relKSym]
  have hM := forall_fin_transfer e hα x
  rwa [BoundedFormula.realize_iff, BoundedFormula.realize_not, realize_relK_vars,
    realize_relK_vars] at hM

/-- Star extension of `k`-tuple sets commutes with intersection. -/
@[simp]
theorem starTupleSet_inter {k : ℕ} (S₁ S₂ : Set (Fin k → α)) :
    starTupleSet e (S₁ ∩ S₂) = starTupleSet e S₁ ∩ starTupleSet e S₂ := by
  ext x
  let φ : (fullOn α).BoundedFormula Empty k :=
    ((relKSym (S₁ ∩ S₂)).boundedFormula (fun i ↦ &i)).iff
      (((relKSym S₁).boundedFormula (fun i ↦ &i)) ⊓ ((relKSym S₂).boundedFormula (fun i ↦ &i)))
  have hα : ∀ as : Fin k → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, relKSym]
  have hM := forall_fin_transfer e hα x
  rwa [BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_relK_vars,
    realize_relK_vars, realize_relK_vars] at hM

/-- The star extension of `∅ : Set (Fin k → α)` is `∅`. -/
@[simp]
theorem starTupleSet_empty {k : ℕ} : starTupleSet e (∅ : Set (Fin k → α)) = ∅ := by
  rw [← Set.compl_univ, starTupleSet_compl, starTupleSet_univ, Set.compl_univ]

/-- Star extension of `k`-tuple sets commutes with union. -/
@[simp]
theorem starTupleSet_union {k : ℕ} (S₁ S₂ : Set (Fin k → α)) :
    starTupleSet e (S₁ ∪ S₂) = starTupleSet e S₁ ∪ starTupleSet e S₂ := by
  rw [← compl_compl (S₁ ∪ S₂), Set.compl_union, starTupleSet_compl, starTupleSet_inter,
    starTupleSet_compl, starTupleSet_compl, Set.compl_inter, compl_compl, compl_compl]

/-- Star extension of `k`-tuple sets commutes with set difference. -/
@[simp]
theorem starTupleSet_sdiff {k : ℕ} (S₁ S₂ : Set (Fin k → α)) :
    starTupleSet e (S₁ \ S₂) = starTupleSet e S₁ \ starTupleSet e S₂ := by
  rw [Set.sdiff_eq, starTupleSet_inter, starTupleSet_compl, Set.sdiff_eq]

/-- Monotonicity of `FirstOrder.Language.fullOn.starTupleSet`. -/
theorem starTupleSet_mono {k : ℕ} {S₁ S₂ : Set (Fin k → α)} (h : S₁ ⊆ S₂) :
    starTupleSet e S₁ ⊆ starTupleSet e S₂ := by
  rw [← Set.inter_eq_left.mpr h, starTupleSet_inter]; exact Set.inter_subset_right

/-- Subset characterization for `FirstOrder.Language.fullOn.starTupleSet`. -/
@[simp]
theorem starTupleSet_subset_iff {k : ℕ} {S₁ S₂ : Set (Fin k → α)} :
    starTupleSet e S₁ ⊆ starTupleSet e S₂ ↔ S₁ ⊆ S₂ :=
  ⟨fun h v hv ↦ (starTupleSet_const e S₂ v).mp (h ((starTupleSet_const e S₁ v).mpr hv)),
    starTupleSet_mono e⟩

/-- Injectivity equivalence for `FirstOrder.Language.fullOn.starTupleSet`. -/
@[simp]
theorem starTupleSet_inj {k : ℕ} {S₁ S₂ : Set (Fin k → α)} :
    starTupleSet e S₁ = starTupleSet e S₂ ↔ S₁ = S₂ :=
  ⟨fun h ↦ Set.Subset.antisymm ((starTupleSet_subset_iff e).mp h.subset)
      ((starTupleSet_subset_iff e).mp h.symm.subset), fun h ↦ h ▸ rfl⟩

/-- Coordinatewise preimage law for `FirstOrder.Language.fullOn.starTupleSet`. -/
theorem starTupleSet_preimage {k : ℕ} (f : Fin k → α → α) (S : Set (Fin k → α))
    (x : Fin k → M) :
    (fun i ↦ starFun₁ e (f i) (x i)) ∈ starTupleSet e S ↔
      x ∈ starTupleSet e {v : Fin k → α | (fun i ↦ f i (v i)) ∈ S} := by
  let φ : (fullOn α).BoundedFormula Empty k :=
    ((relKSym S).boundedFormula (fun i ↦ (fun1Sym (f i)).apply₁ (&i))).iff
      ((relKSym {v : Fin k → α | (fun i ↦ f i (v i)) ∈ S}).boundedFormula (fun i ↦ &i))
  have hα : ∀ as : Fin k → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, relKSym, fun1Sym]
  have hM := forall_fin_transfer e hα x
  rw [BoundedFormula.realize_iff, realize_relK_vars, BoundedFormula.realize_rel] at hM
  have hM' :
      Structure.RelMap (L := fullOn α) (relKSym S) (fun i ↦ starFun₁ e (f i) (x i)) ↔
        x ∈ starTupleSet e {v : Fin k → α | (fun i ↦ f i (v i)) ∈ S} := by
    convert hM using 2
    exact funext fun i ↦ (realize_fun1_var e (f i) x i).symm
  exact hM'

/-- Membership of `starFunVec e h x` in `*S` reduces to `x ∈ *(h ⁻¹' S)`. -/
@[simp]
theorem starFunVec_mem_starTupleSet_iff {k : ℕ} (h : α → Fin k → α) (S : Set (Fin k → α))
    (x : M) :
    starFunVec e h x ∈ starTupleSet e S ↔ x ∈ starSet e (h ⁻¹' S) := by
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((relKSym S).boundedFormula (fun i ↦ (fun1Sym (fun a ↦ h a i)).apply₁ (&0))).iff
      ((rel1Sym (h ⁻¹' S)).boundedFormula₁ (&0))
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, relKSym, rel1Sym, fun1Sym]
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rw [BoundedFormula.realize_iff, realize_rel1_var, BoundedFormula.realize_rel] at hM
  have hM' :
      Structure.RelMap (L := fullOn α) (relKSym S) (starFunVec e h x) ↔
        x ∈ starSet e (h ⁻¹' S) := by
    convert hM using 2
    exact funext fun i ↦ (realize_fun1_var e (fun a ↦ h a i) (fun _ ↦ x) 0).symm
  exact hM'

end TupleSetTransfer

section SetTransfer

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

private lemma mem_starSet_iff_tuple (A : Set α) (x : M) :
    x ∈ starSet e A ↔ (fun _ : Fin 1 ↦ x) ∈ starTupleSet e {v : Fin 1 → α | v 0 ∈ A} :=
  Iff.rfl

/-- An embedded element `e a` belongs to `*A` if and only if `a ∈ A`. -/
@[simp]
theorem starSet_const (A : Set α) (a : α) : e a ∈ starSet e A ↔ a ∈ A := by
  let rSym : (fullOn α).Relations 1 := rel1Sym A
  have hcomp : (fun _ : Fin 1 ↦ e a) = e ∘ (fun _ : Fin 1 ↦ a) := rfl
  rw [mem_starSet_iff, hcomp]
  exact (e.map_rel rSym (fun _ ↦ a)).trans (fullOn_relMap rSym (fun _ ↦ a))

/-- The star extension of `Set.univ` is `Set.univ`. -/
@[simp]
theorem starSet_univ : starSet e (Set.univ : Set α) = Set.univ := by
  ext x
  have huniv : {v : Fin 1 → α | v 0 ∈ (Set.univ : Set α)} = Set.univ := by ext v; simp
  rw [mem_starSet_iff_tuple, huniv, starTupleSet_univ]; simp

/-- Star extension commutes with complementation. -/
@[simp]
theorem starSet_compl (A : Set α) : starSet e Aᶜ = (starSet e A)ᶜ := by
  ext x
  have hc : {v : Fin 1 → α | v 0 ∈ Aᶜ} = ({v : Fin 1 → α | v 0 ∈ A})ᶜ := rfl
  rw [Set.mem_compl_iff, mem_starSet_iff_tuple, hc, starTupleSet_compl]; rfl

/-- Star extension commutes with binary intersection. -/
@[simp]
theorem starSet_inter (A B : Set α) : starSet e (A ∩ B) = starSet e A ∩ starSet e B := by
  ext x
  have hi : {v : Fin 1 → α | v 0 ∈ A ∩ B} =
      {v : Fin 1 → α | v 0 ∈ A} ∩ {v : Fin 1 → α | v 0 ∈ B} := rfl
  rw [Set.mem_inter_iff, mem_starSet_iff_tuple, hi, starTupleSet_inter]; rfl

/-- The star extension of `∅` is `∅`. -/
@[simp]
theorem starSet_empty : starSet e (∅ : Set α) = ∅ := by
  rw [← Set.compl_univ, starSet_compl, starSet_univ, Set.compl_univ]

/-- Star extension commutes with binary union. -/
@[simp]
theorem starSet_union (A B : Set α) : starSet e (A ∪ B) = starSet e A ∪ starSet e B := by
  rw [← compl_compl (A ∪ B), Set.compl_union, starSet_compl, starSet_inter, starSet_compl,
    starSet_compl, Set.compl_inter, compl_compl, compl_compl]

/-- Star extension commutes with set difference. -/
@[simp]
theorem starSet_sdiff (A B : Set α) : starSet e (A \ B) = starSet e A \ starSet e B := by
  rw [Set.sdiff_eq, starSet_inter, starSet_compl, Set.sdiff_eq]

/-- The star extension of a singleton `{a}` is `{e a}`. -/
@[simp]
theorem starSet_singleton (a : α) : starSet e ({a} : Set α) = {e a} := by
  ext x
  let φ : (fullOn α).Formula (Fin 1) :=
    BoundedFormula.all
      (((rel1Sym ({a} : Set α)).boundedFormula₁ (&0)).iff
        ((&0 : (fullOn α).Term (Fin 1 ⊕ Fin 1)).bdEqual (Term.var (Sum.inl 0))))
  have hα : φ.Realize (fun _ : Fin 1 ↦ a) := by simp [φ, Formula.Realize, rel1Sym]
  have hM := (e.map_formula φ (fun _ : Fin 1 ↦ a)).mpr hα
  have hcomp : e ∘ (fun _ : Fin 1 ↦ a) = fun _ : Fin 1 ↦ e a := rfl
  rw [hcomp] at hM
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inl] at hM
  have hx := hM x
  change Structure.RelMap (L := fullOn α) (rel1Sym {a}) ![x] ↔ x = e a at hx
  rw [← mem_starSet_iff_relMap] at hx
  simpa only [Set.mem_singleton_iff] using hx

/-- Star extension commutes with `insert`. -/
@[simp]
theorem starSet_insert (a : α) (A : Set α) :
    starSet e (insert a A) = insert (e a) (starSet e A) := by
  rw [Set.insert_eq, starSet_union, starSet_singleton, Set.insert_eq]

/-- Monotonicity of `FirstOrder.Language.fullOn.starSet`. -/
theorem starSet_mono {A B : Set α} (hAB : A ⊆ B) : starSet e A ⊆ starSet e B := by
  rw [← Set.inter_eq_left.mpr hAB, starSet_inter]; exact Set.inter_subset_right

/-- Subset characterization for `FirstOrder.Language.fullOn.starSet`. -/
@[simp]
theorem starSet_subset_iff {A B : Set α} : starSet e A ⊆ starSet e B ↔ A ⊆ B :=
  ⟨fun h a ha ↦ (starSet_const e B a).mp (h ((starSet_const e A a).mpr ha)), starSet_mono e⟩

/-- Injectivity equivalence for `FirstOrder.Language.fullOn.starSet`. -/
@[simp]
theorem starSet_inj {A B : Set α} : starSet e A = starSet e B ↔ A = B :=
  ⟨fun h ↦ Set.Subset.antisymm ((starSet_subset_iff e).mp h.subset)
      ((starSet_subset_iff e).mp h.symm.subset), fun h ↦ h ▸ rfl⟩

/-- `FirstOrder.Language.fullOn.starSet e` is injective on `Set α`. -/
theorem starSet_injective : Function.Injective (starSet e) :=
  fun _ _ h ↦ (starSet_inj e).mp h

/-- For a finite subset `A ⊆ α`, `*A` coincides with the pointwise image `e '' A`. -/
theorem starSet_eq_image_of_finite {A : Set α} (hA : A.Finite) :
    starSet e A = e '' A := by
  induction A, hA using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih => simp [ih]

/-- Preimage law for `FirstOrder.Language.fullOn.starSet`: `*f x ∈ *B ↔ x ∈ *(f ⁻¹' B)`. -/
@[simp]
theorem starSet_preimage (f : α → α) (B : Set α) (x : M) :
    starFun₁ e f x ∈ starSet e B ↔ x ∈ starSet e (f ⁻¹' B) := by
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((rel1Sym B).boundedFormula₁ ((fun1Sym f).apply₁ (&0))).iff
      ((rel1Sym (f ⁻¹' B)).boundedFormula₁ (&0))
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, rel1Sym, fun1Sym]
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rwa [BoundedFormula.realize_iff, realize_rel1_var, BoundedFormula.realize_rel₁,
    realize_fun1_var, ← mem_starSet_iff_relMap] at hM

/-- If `f a = g a` for all `a ∈ A` and `x ∈ *A`, then `*f x = *g x`. -/
theorem starFun₁_eq_of_mem {A : Set α} {f g : α → α} (hfg : ∀ a ∈ A, f a = g a) {x : M}
    (hx : x ∈ starSet e A) : starFun₁ e f x = starFun₁ e g x := by
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((rel1Sym A).boundedFormula₁ (&0)).imp
      (((fun1Sym f).apply₁ (&0)).bdEqual ((fun1Sym g).apply₁ (&0)))
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as has ↦ by
    rw [BoundedFormula.realize_rel₁] at has
    rw [BoundedFormula.realize_bdEqual]
    simp only [Term.realize_functions_apply₁, fullOn_relMap, fullOn_funMap, rel1Sym, fun1Sym,
      Matrix.cons_val_zero] at has ⊢
    exact hfg _ has
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rw [BoundedFormula.realize_imp, realize_rel1_var, BoundedFormula.realize_bdEqual,
    realize_fun1_var, realize_fun1_var] at hM
  exact hM hx

/-- Membership characterization for the star extension of a direct image `f '' A`. -/
theorem mem_starSet_image_iff (f : α → α) (A : Set α) (y : M) :
    y ∈ starSet e (f '' A) ↔ ∃ x ∈ starSet e A, starFun₁ e f x = y := by
  let witness : (fullOn α).BoundedFormula Empty 2 :=
    ((rel1Sym A).boundedFormula₁ (&1)) ⊓ (((fun1Sym f).apply₁ (&1)).bdEqual (&0))
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((rel1Sym (f '' A)).boundedFormula₁ (&0)).iff witness.ex
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp only [φ, witness, BoundedFormula.realize_iff, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁,
      Term.realize_functions_apply₁, fullOn_relMap, fullOn_funMap, rel1Sym, fun1Sym,
      Matrix.cons_val_zero, Set.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  have hM := forall_fin_transfer e hα (fun _ ↦ y)
  rw [BoundedFormula.realize_iff, realize_rel1_var, BoundedFormula.realize_ex] at hM
  rw [hM]
  refine exists_congr fun x ↦ ?_
  rw [BoundedFormula.realize_inf, realize_rel1_var, BoundedFormula.realize_bdEqual,
    realize_fun1_var, realize_bvar]
  rfl

/-- The star extension of `f '' A` equals the image of `*A` under `*f`. -/
theorem starSet_image (f : α → α) (A : Set α) :
    starSet e (f '' A) = starFun₁ e f '' starSet e A :=
  Set.ext fun y ↦ mem_starSet_image_iff e f A y

/-- Rewriting `*B` as the `*f`-image of `*A` when `B = f '' A`. -/
theorem starSet_image_of_eq {f : α → α} {A B : Set α} (hB : B = f '' A) :
    starSet e B = starFun₁ e f '' starSet e A :=
  hB ▸ starSet_image e f A

end SetTransfer

section Rel2Transfer

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

private lemma mem_starRel₂_iff_tuple (S : Set (α × α)) (z : M × M) :
    z ∈ starRel₂ e S ↔ ![z.1, z.2] ∈ starTupleSet e {v : Fin 2 → α | (v 0, v 1) ∈ S} :=
  Iff.rfl

/-- An embedded pair `(e a, e b)` belongs to `*S` if and only if `(a, b) ∈ S`. -/
@[simp]
theorem starRel₂_const (S : Set (α × α)) (a b : α) :
    (e a, e b) ∈ starRel₂ e S ↔ (a, b) ∈ S := by
  let rSym : (fullOn α).Relations 2 := rel2Sym S
  rw [mem_starRel₂_iff_relMap, comp_vec2 e a b]
  exact (e.map_rel rSym ![a, b]).trans (fullOn_relMap rSym ![a, b])

/-- Left standard-coordinate specialization of `starRel₂`. -/
theorem starRel₂_const_left (S : Set (α × α)) (a : α) (y : M) :
    (e a, y) ∈ starRel₂ e S ↔ y ∈ starSet e {b : α | (a, b) ∈ S} := by
  let φ : (fullOn α).Formula (Fin 1) :=
    BoundedFormula.all
      (((rel2Sym S).boundedFormula₂ (Term.var (Sum.inl 0)) (&0)).iff
        ((rel1Sym {b | (a, b) ∈ S}).boundedFormula₁ (&0)))
  have hα : φ.Realize (fun _ : Fin 1 ↦ a) := by simp [φ, Formula.Realize, rel2Sym, rel1Sym]
  have hM := (e.map_formula φ (fun _ : Fin 1 ↦ a)).mpr hα
  have hcomp : e ∘ (fun _ : Fin 1 ↦ a) = fun _ : Fin 1 ↦ e a := rfl
  rw [hcomp] at hM
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₁, Term.realize_var,
    Sum.elim_inl] at hM
  have hy := hM y
  change Structure.RelMap (L := fullOn α) (rel2Sym S) ![e a, y] ↔
    Structure.RelMap (L := fullOn α) (rel1Sym {b | (a, b) ∈ S}) ![y] at hy
  rwa [← mem_starRel₂_iff_relMap, ← mem_starSet_iff_relMap] at hy

/-- The star extension of `Set.univ : Set (α × α)` is `Set.univ`. -/
@[simp]
theorem starRel₂_univ : starRel₂ e (Set.univ : Set (α × α)) = Set.univ := by
  ext ⟨x, y⟩
  have huniv : {v : Fin 2 → α | (v 0, v 1) ∈ (Set.univ : Set (α × α))} = Set.univ := by ext v; simp
  rw [mem_starRel₂_iff_tuple, huniv, starTupleSet_univ]; simp

/-- Star extension of binary relations commutes with complementation. -/
@[simp]
theorem starRel₂_compl (S : Set (α × α)) : starRel₂ e Sᶜ = (starRel₂ e S)ᶜ := by
  ext ⟨x, y⟩
  have hc : {v : Fin 2 → α | (v 0, v 1) ∈ Sᶜ} = ({v : Fin 2 → α | (v 0, v 1) ∈ S})ᶜ := rfl
  rw [Set.mem_compl_iff, mem_starRel₂_iff_tuple, hc, starTupleSet_compl]; rfl

/-- Star extension of binary relations commutes with intersection. -/
@[simp]
theorem starRel₂_inter (S₁ S₂ : Set (α × α)) :
    starRel₂ e (S₁ ∩ S₂) = starRel₂ e S₁ ∩ starRel₂ e S₂ := by
  ext ⟨x, y⟩
  have hi : {v : Fin 2 → α | (v 0, v 1) ∈ S₁ ∩ S₂} =
      {v : Fin 2 → α | (v 0, v 1) ∈ S₁} ∩ {v : Fin 2 → α | (v 0, v 1) ∈ S₂} := rfl
  rw [Set.mem_inter_iff, mem_starRel₂_iff_tuple, hi, starTupleSet_inter]; rfl

/-- The star extension of `∅ : Set (α × α)` is `∅`. -/
@[simp]
theorem starRel₂_empty : starRel₂ e (∅ : Set (α × α)) = ∅ := by
  rw [← Set.compl_univ, starRel₂_compl, starRel₂_univ, Set.compl_univ]

/-- Star extension of binary relations commutes with union. -/
@[simp]
theorem starRel₂_union (S₁ S₂ : Set (α × α)) :
    starRel₂ e (S₁ ∪ S₂) = starRel₂ e S₁ ∪ starRel₂ e S₂ := by
  rw [← compl_compl (S₁ ∪ S₂), Set.compl_union, starRel₂_compl, starRel₂_inter, starRel₂_compl,
    starRel₂_compl, Set.compl_inter, compl_compl, compl_compl]

/-- Star extension of binary relations commutes with set difference. -/
@[simp]
theorem starRel₂_sdiff (S₁ S₂ : Set (α × α)) :
    starRel₂ e (S₁ \ S₂) = starRel₂ e S₁ \ starRel₂ e S₂ := by
  rw [Set.sdiff_eq, starRel₂_inter, starRel₂_compl, Set.sdiff_eq]

/-- Monotonicity of `FirstOrder.Language.fullOn.starRel₂`. -/
theorem starRel₂_mono {S₁ S₂ : Set (α × α)} (h : S₁ ⊆ S₂) : starRel₂ e S₁ ⊆ starRel₂ e S₂ := by
  rw [← Set.inter_eq_left.mpr h, starRel₂_inter]; exact Set.inter_subset_right

/-- Subset characterization for `FirstOrder.Language.fullOn.starRel₂`. -/
@[simp]
theorem starRel₂_subset_iff {S₁ S₂ : Set (α × α)} :
    starRel₂ e S₁ ⊆ starRel₂ e S₂ ↔ S₁ ⊆ S₂ :=
  ⟨fun h p hp ↦ (starRel₂_const e S₂ p.1 p.2).mp (h ((starRel₂_const e S₁ p.1 p.2).mpr hp)),
    starRel₂_mono e⟩

/-- Injectivity equivalence for `FirstOrder.Language.fullOn.starRel₂`. -/
@[simp]
theorem starRel₂_inj {S₁ S₂ : Set (α × α)} : starRel₂ e S₁ = starRel₂ e S₂ ↔ S₁ = S₂ :=
  ⟨fun h ↦ Set.Subset.antisymm ((starRel₂_subset_iff e).mp h.subset)
      ((starRel₂_subset_iff e).mp h.symm.subset), fun h ↦ h ▸ rfl⟩

/-- Star extension of a Cartesian product `A ×ˢ B` equals `*A ×ˢ *B`. -/
@[simp]
theorem starRel₂_prod (A B : Set α) : starRel₂ e (A ×ˢ B) = starSet e A ×ˢ starSet e B := by
  ext ⟨x, y⟩
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((rel2Sym (A ×ˢ B)).boundedFormula₂ (&0) (&1)).iff
      (((rel1Sym A).boundedFormula₁ (&0)) ⊓ ((rel1Sym B).boundedFormula₁ (&1)))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, rel2Sym, rel1Sym, Set.mem_prod]
  have hM := forall_fin_transfer e hα ![x, y]
  rwa [BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_rel2_vars,
    realize_rel1_var, realize_rel1_var] at hM

/-- Preimage law for `FirstOrder.Language.fullOn.starRel₂` under `Prod.map f g`. -/
theorem starRel₂_preimage (f g : α → α) (S : Set (α × α)) (x y : M) :
    (starFun₁ e f x, starFun₁ e g y) ∈ starRel₂ e S ↔ (x, y) ∈ starRel₂ e (Prod.map f g ⁻¹' S) := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((rel2Sym S).boundedFormula₂ ((fun1Sym f).apply₁ (&0)) ((fun1Sym g).apply₁ (&1))).iff
      ((rel2Sym (Prod.map f g ⁻¹' S)).boundedFormula₂ (&0) (&1))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, rel2Sym, fun1Sym]
  have hM := forall_fin_transfer e hα ![x, y]
  rwa [BoundedFormula.realize_iff, BoundedFormula.realize_rel₂, realize_fun1_var,
    realize_fun1_var, realize_rel2_vars, ← mem_starRel₂_iff_relMap] at hM

/-- Left preimage law for `FirstOrder.Language.fullOn.starRel₂`. -/
theorem starRel₂_preimage_left (f : α → α) (S : Set (α × α)) (x y : M) :
    (starFun₁ e f x, y) ∈ starRel₂ e S ↔ (x, y) ∈ starRel₂ e (Prod.map f id ⁻¹' S) := by
  have h := starRel₂_preimage e f id S x y; rwa [starFun₁_id] at h

/-- Right preimage law for `FirstOrder.Language.fullOn.starRel₂`. -/
theorem starRel₂_preimage_right (g : α → α) (S : Set (α × α)) (x y : M) :
    (x, starFun₁ e g y) ∈ starRel₂ e S ↔ (x, y) ∈ starRel₂ e (Prod.map id g ⁻¹' S) := by
  have h := starRel₂_preimage e id g S x y; rwa [starFun₁_id] at h

/-- Diagonal unary-function preimage law for `FirstOrder.Language.fullOn.starRel₂`. -/
theorem starRel₂_diag_fun₁ (f g : α → α) (S : Set (α × α)) (x : M) :
    (starFun₁ e f x, starFun₁ e g x) ∈ starRel₂ e S ↔ x ∈ starSet e {a | (f a, g a) ∈ S} := by
  let φ : (fullOn α).BoundedFormula Empty 1 :=
    ((rel2Sym S).boundedFormula₂ ((fun1Sym f).apply₁ (&0)) ((fun1Sym g).apply₁ (&0))).iff
      ((rel1Sym {a | (f a, g a) ∈ S}).boundedFormula₁ (&0))
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, rel2Sym, rel1Sym, fun1Sym]
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rwa [BoundedFormula.realize_iff, BoundedFormula.realize_rel₂, realize_fun1_var,
    realize_fun1_var, realize_rel1_var, ← mem_starRel₂_iff_relMap] at hM

/-- Membership of `*f(x, y)` in `*A` reduces to `(x, y) ∈ *{(a, b) | f a b ∈ A}`. -/
@[simp]
theorem starRel₂_fun₂ (f : α → α → α) (A : Set α) (x y : M) :
    starFun₂ e f x y ∈ starSet e A ↔ (x, y) ∈ starRel₂ e {p | f p.1 p.2 ∈ A} := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((rel1Sym A).boundedFormula₁ ((fun2Sym f).apply₂ (&0) (&1))).iff
      ((rel2Sym {p : α × α | f p.1 p.2 ∈ A}).boundedFormula₂ (&0) (&1))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, rel1Sym, rel2Sym, fun2Sym]
  have hM := forall_fin_transfer e hα ![x, y]
  rwa [BoundedFormula.realize_iff, BoundedFormula.realize_rel₁, realize_fun2_vars,
    realize_rel2_vars, ← mem_starSet_iff_relMap] at hM

/-- Coordinate swap law for `FirstOrder.Language.fullOn.starRel₂`. -/
theorem starRel₂_swap (S : Set (α × α)) (x y : M) :
    (y, x) ∈ starRel₂ e S ↔ (x, y) ∈ starRel₂ e (Prod.swap ⁻¹' S) := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((rel2Sym S).boundedFormula₂ (&1) (&0)).iff
      ((rel2Sym (Prod.swap ⁻¹' S)).boundedFormula₂ (&0) (&1))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by simp [φ, rel2Sym]
  have hM := forall_fin_transfer e hα ![x, y]
  rwa [BoundedFormula.realize_iff, realize_rel2_vars, realize_rel2_vars] at hM

/-- Right standard-coordinate specialization of `starRel₂`. -/
theorem starRel₂_const_right (S : Set (α × α)) (x : M) (b : α) :
    (x, e b) ∈ starRel₂ e S ↔ x ∈ starSet e {a : α | (a, b) ∈ S} := by
  rw [starRel₂_swap, starRel₂_const_left]; rfl

/-- Existential projection transfer: if `∀ a ∈ A, ∃ b, (a, b) ∈ S`, then every `x ∈ *A` admits
`y : M` with `(x, y) ∈ *S`. -/
theorem exists_starRel₂_right_of_mem_fst {A : Set α} {S : Set (α × α)}
    (h : ∀ a ∈ A, ∃ b : α, (a, b) ∈ S) {x : M} (hx : x ∈ starSet e A) :
    ∃ y : M, (x, y) ∈ starRel₂ e S := by
  let wit : (fullOn α).BoundedFormula Empty 2 := (rel2Sym S).boundedFormula₂ (&0) (&1)
  let φ : (fullOn α).BoundedFormula Empty 1 := ((rel1Sym A).boundedFormula₁ (&0)).imp wit.ex
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as has ↦ by
    rw [BoundedFormula.realize_rel₁] at has; rw [BoundedFormula.realize_ex]
    simp only [wit, BoundedFormula.realize_rel₂, fullOn_relMap, rel1Sym, rel2Sym,
      Matrix.cons_val_zero, Matrix.cons_val_one] at has ⊢
    exact h (as 0) has
  have hM := forall_fin_transfer e hα (fun _ ↦ x)
  rw [BoundedFormula.realize_imp, realize_rel1_var, BoundedFormula.realize_ex] at hM
  obtain ⟨y, hy⟩ := hM hx
  dsimp only [wit] at hy; rw [realize_rel2_vars e] at hy
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last] at hy
  exact ⟨y, hy⟩

end Rel2Transfer

end fullOn

end FirstOrder.Language
