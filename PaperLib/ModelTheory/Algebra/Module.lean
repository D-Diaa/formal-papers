module

public import PaperLib.ModelTheory.Stability.DefinableClosure
public import PaperLib.ModelTheory.Fraisse.RamseyTransfer
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# First-Order Model Theory of Modules and Vector Spaces

This module develops the single-sorted first-order model theory of left `R`-modules and
`F`-vector spaces in the algebraic language `PaperLib.FirstOrder.Language.module R` consisting of
`{0, -, +}` together with unary scalar multiplication symbols `λ_r` for `r : R`.

## Main declarations

- `PaperLib.FirstOrder.Module.ModuleFunc`, `PaperLib.FirstOrder.Language.module`,
  `PaperLib.FirstOrder.Language.moduleSymbolsEquiv`, `PaperLib.FirstOrder.Language.card_module`,
  `PaperLib.FirstOrder.Language.card_module_le_max`: single-sorted `R`-module language and
  cardinality.
- `PaperLib.FirstOrder.Module.structureOfOps`, `PaperLib.FirstOrder.Module.instStructureModule`:
  canonical `(Language.module R).Structure M`, term operations, and evaluation lemmas.
- `PaperLib.FirstOrder.Language.moduleHomEquiv`,
  `PaperLib.FirstOrder.Language.moduleEmbeddingEquiv`,
  `PaperLib.FirstOrder.Language.moduleEquivEquiv`,
  `PaperLib.FirstOrder.Language.moduleAutMulEquiv`,
  `PaperLib.FirstOrder.Language.moduleSubstructureEquiv`,
  `PaperLib.FirstOrder.Language.coe_closure_module_eq_span`,
  `PaperLib.FirstOrder.Language.span_subset_dcl_module`: linear-map / submodule bridges and span
  in `dcl`.
- `PaperLib.FirstOrder.Module.ModuleAxiom`,
  `PaperLib.FirstOrder.Module.ModuleAxiom.toModuleSentence`,
  `PaperLib.FirstOrder.Language.Theory.module`,
  `PaperLib.FirstOrder.Language.Theory.model_module_iff`,
  `PaperLib.FirstOrder.Module.instModelModule`,
  `PaperLib.FirstOrder.Module.addCommGroupOfModelModule`,
  `PaperLib.FirstOrder.Module.moduleOfModelModule`,
  `PaperLib.FirstOrder.Module.structureModule_of_model`: equational theory of left `R`-modules
  and bidirectional model extraction.
- `PaperLib.FirstOrder.Language.forall_linearEquiv_eq_refl_iff`,
  `PaperLib.FirstOrder.Language.dcl_module_eq_univ_iff`,
  `PaperLib.FirstOrder.Language.dcl_module_eq_univ_iff_forall_aut`: vector-space stabilizer and
  definable closure criteria with witnesses on `ZMod 2`, `ℚ`, and `Fin 2 → ZMod 2`.
-/

public section

universe u w w'

open _root_.FirstOrder
open scoped PaperLib.FirstOrder.Language.AutGroup

namespace PaperLib.FirstOrder

namespace Module

/-- Function symbols for the single-sorted first-order language of left `R`-modules:
`0` (arity `0`), `-` (arity `1`), `r • ·` (`r : R`, arity `1`), and `+` (arity `2`). -/
inductive ModuleFunc (R : Type u) : ℕ → Type u
  | zero : ModuleFunc R 0
  | neg : ModuleFunc R 1
  | smul : R → ModuleFunc R 1
  | add : ModuleFunc R 2
  deriving DecidableEq

end Module

namespace Language

open PaperLib.FirstOrder.Module Cardinal

/-- The single-sorted first-order language `PaperLib.FirstOrder.Language.module R` of left
`R`-modules, consisting of `0`, `-`, `r • ·` (`r : R`), and `+`, with no relation symbols. -/
@[expose]
def module (R : Type u) : _root_.FirstOrder.Language.{u, 0} where
  Functions := ModuleFunc R
  Relations := fun _ ↦ Empty

/-- `PaperLib.FirstOrder.Language.module R` is an algebraic language (has no relation symbols). -/
instance instIsAlgebraicModule (R : Type u) : (Language.module R).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Explicit bijection between `(Language.module R).Symbols` and `R ⊕ Fin 3`. -/
def moduleSymbolsEquiv (R : Type u) : (Language.module R).Symbols ≃ R ⊕ Fin 3 where
  toFun
    | .inl ⟨_, .zero⟩ => .inr 0 | .inl ⟨_, .neg⟩ => .inr 1
    | .inl ⟨_, .add⟩ => .inr 2 | .inl ⟨_, .smul r⟩ => .inl r | .inr ⟨_, r⟩ => nomatch r
  invFun
    | .inl r => .inl ⟨1, .smul r⟩ | .inr 0 => .inl ⟨0, .zero⟩
    | .inr 1 => .inl ⟨1, .neg⟩ | .inr 2 => .inl ⟨2, .add⟩
  left_inv
    | .inl ⟨_, .zero⟩ => rfl | .inl ⟨_, .neg⟩ => rfl | .inl ⟨_, .add⟩ => rfl
    | .inl ⟨_, .smul _⟩ => rfl | .inr ⟨_, r⟩ => nomatch r
  right_inv
    | .inl _ => rfl | .inr 0 => rfl | .inr 1 => rfl | .inr 2 => rfl

/-- The language `PaperLib.FirstOrder.Language.module R` has symbol cardinality `#R + 3`. -/
@[simp, grind =]
theorem card_module (R : Type u) : (Language.module R).card = #R + 3 := by
  rw [_root_.FirstOrder.Language.card, Cardinal.mk_congr (moduleSymbolsEquiv R),
    Cardinal.mk_sum, Cardinal.mk_fin]
  simp

/-- The symbol cardinality of `PaperLib.FirstOrder.Language.module R` is at most `max #R ℵ₀`. -/
theorem card_module_le_max (R : Type u) : (Language.module R).card ≤ max #R ℵ₀ := by
  rw [card_module]
  have h3 : (3 : Cardinal.{u}) ≤ ℵ₀ := (natCast_lt_aleph0 (n := 3)).le
  exact (add_le_max #R 3).trans
    (max_le (max_le (le_max_left _ _) (h3.trans (le_max_right _ _))) (le_max_right _ _))

end Language

namespace Module

open _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
open PaperLib.FirstOrder

/-! ### 1. Module Language Symbols, Term Operations, and Canonical Structure -/

/-- The constant symbol `0` in `(Language.module R).Functions 0`. -/
abbrev zeroFunc (R : Type u) : (Language.module R).Functions 0 := ModuleFunc.zero

/-- The unary negation symbol `-` in `(Language.module R).Functions 1`. -/
abbrev negFunc (R : Type u) : (Language.module R).Functions 1 := ModuleFunc.neg

/-- The unary scalar-multiplication symbol `r • ·` in `(Language.module R).Functions 1`. -/
abbrev smulFunc {R : Type u} (r : R) : (Language.module R).Functions 1 := ModuleFunc.smul r

/-- The binary addition symbol `+` in `(Language.module R).Functions 2`. -/
abbrev addFunc (R : Type u) : (Language.module R).Functions 2 := ModuleFunc.add

/-- Term-level zero constant `0` on `(Language.module R).Term α`. -/
instance instZeroTerm (R : Type u) (α : Type*) : Zero ((Language.module R).Term α) :=
  ⟨Constants.term (zeroFunc R)⟩

/-- Term-level unary negation `-t` on `(Language.module R).Term α`. -/
instance instNegTerm (R : Type u) (α : Type*) : Neg ((Language.module R).Term α) :=
  ⟨(negFunc R).apply₁⟩

/-- Term-level scalar multiplication `r • t` on `(Language.module R).Term α`. -/
instance instSMulTerm (R : Type u) (α : Type*) : SMul R ((Language.module R).Term α) :=
  ⟨fun r t ↦ (smulFunc r).apply₁ t⟩

/-- Term-level binary addition `t₁ + t₂` on `(Language.module R).Term α`. -/
instance instAddTerm (R : Type u) (α : Type*) : Add ((Language.module R).Term α) :=
  ⟨(addFunc R).apply₂⟩

/-- Definitional equation for term-level `0` in `Language.module R`. -/
theorem zero_def (R : Type u) (α : Type*) :
    (0 : (Language.module R).Term α) = Constants.term (zeroFunc R) := rfl

/-- Definitional equation for term-level `-t` in `Language.module R`. -/
theorem neg_def {R : Type u} {α : Type*} (t : (Language.module R).Term α) :
    -t = (negFunc R).apply₁ t := rfl

/-- Definitional equation for term-level `r • t` in `Language.module R`. -/
theorem smul_def {R : Type u} {α : Type*} (r : R) (t : (Language.module R).Term α) :
    r • t = (smulFunc r).apply₁ t := rfl

/-- Definitional equation for term-level `t₁ + t₂` in `Language.module R`. -/
theorem add_def {R : Type u} {α : Type*} (t₁ t₂ : (Language.module R).Term α) :
    t₁ + t₂ = (addFunc R).apply₂ t₁ t₂ := rfl

/-- Explicit `(Language.module R).Structure M` built from `[Zero M] [Neg M] [SMul R M] [Add M]`.
This is a `@[instance_reducible]` definition rather than a global instance to avoid diamonds when
extracting algebraic structures from first-order models. -/
@[expose, instance_reducible]
def structureOfOps (R : Type u) (M : Type w) [Zero M] [Neg M] [SMul R M] [Add M] :
    (Language.module R).Structure M where
  funMap {n} f := match n, f with
    | _, .zero => fun _ ↦ 0
    | _, .neg => fun x ↦ -x 0
    | _, .smul r => fun x ↦ r • x 0
    | _, .add => fun x ↦ x 0 + x 1
  RelMap r := nomatch r

/-- Canonical `(Language.module R).Structure M` on any left `R`-module `M`. -/
instance instStructureModule (R : Type u) (M : Type w)
    [Semiring R] [AddCommGroup M] [Module R M] : (Language.module R).Structure M :=
  structureOfOps R M

section StructureSimp

variable {R : Type u} {M : Type w} [Semiring R] [AddCommGroup M] [Module R M]

/-- Definitional evaluation of `funMap` at `zeroFunc R`. -/
theorem funMap_zero_def (x : Fin 0 → M) : funMap (zeroFunc R) x = (0 : M) := rfl

/-- Definitional evaluation of `funMap` at `negFunc R`. -/
theorem funMap_neg_def (x : Fin 1 → M) : funMap (negFunc R) x = -x 0 := rfl

/-- Definitional evaluation of `funMap` at `smulFunc r`. -/
theorem funMap_smul_def (r : R) (x : Fin 1 → M) : funMap (smulFunc r) x = r • x 0 := rfl

/-- Definitional evaluation of `funMap` at `addFunc R`. -/
theorem funMap_add_def (x : Fin 2 → M) : funMap (addFunc R) x = x 0 + x 1 := rfl

/-- Evaluating `funMap` on the `0` symbol yields `(0 : M)`. -/
@[simp, grind =] theorem funMap_zero (x : Fin 0 → M) : funMap (zeroFunc R) x = (0 : M) := rfl

/-- Evaluating `funMap` on the `-` symbol yields `-x 0`. -/
@[simp, grind =] theorem funMap_neg (x : Fin 1 → M) : funMap (negFunc R) x = -x 0 := rfl

/-- Evaluating `funMap` on the `r • ·` symbol yields `r • x 0`. -/
@[simp, grind =] theorem funMap_smul (r : R) (x : Fin 1 → M) :
    funMap (smulFunc r) x = r • x 0 := rfl

/-- Evaluating `funMap` on the `+` symbol yields `x 0 + x 1`. -/
@[simp, grind =] theorem funMap_add (x : Fin 2 → M) : funMap (addFunc R) x = x 0 + x 1 := rfl

/-- Realization of the term `0` in a left `R`-module `M` is `0`. -/
@[simp, grind =] theorem realize_zero {α : Type*} (v : α → M) :
    Term.realize v (0 : (Language.module R).Term α) = 0 := rfl

/-- Realization of `-t` in a left `R`-module `M` is `-Term.realize v t`. -/
@[simp, grind =] theorem realize_neg {α : Type*} (v : α → M) (t : (Language.module R).Term α) :
    Term.realize v (-t) = -Term.realize v t := rfl

/-- Realization of `r • t` in a left `R`-module `M` is `r • Term.realize v t`. -/
@[simp, grind =] theorem realize_smul {α : Type*} (v : α → M) (r : R)
    (t : (Language.module R).Term α) :
    Term.realize v (r • t) = r • Term.realize v t := rfl

/-- Realization of `t₁ + t₂` in a left `R`-module `M` is `t₁.realize v + t₂.realize v`. -/
@[simp, grind =] theorem realize_add {α : Type*} (v : α → M)
    (t₁ t₂ : (Language.module R).Term α) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := rfl

end StructureSimp

end Module

/-! ### 2. Morphisms, Automorphism Groups, Substructures, and Linear Span -/

namespace Language

open _root_.FirstOrder.Language
open PaperLib.FirstOrder.Module

section MorphismsAndSubstructures

variable {R : Type u} {M : Type w} {N : Type w'}
  [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Canonical equivalence between `Language.module R`-homomorphisms `M →[Language.module R] N` and
`R`-linear maps `M →ₗ[R] N`. -/
def moduleHomEquiv : (M →[Language.module R] N) ≃ (M →ₗ[R] N) where
  toFun f :=
    { toFun := f
      map_add' := fun x y ↦ by simpa using f.map_fun (addFunc R) ![x, y]
      map_smul' := fun r x ↦ by simpa using f.map_fun (smulFunc r) ![x] }
  invFun f :=
    { toFun := f
      map_fun' := fun {_} fn x ↦ by cases fn <;> simp
      map_rel' := fun {_} r ↦ nomatch r }
  left_inv _ := Hom.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl

/-- Evaluation of `moduleHomEquiv f` at `x` equals `f x`. -/
@[simp, grind =] theorem moduleHomEquiv_apply (f : M →[Language.module R] N) (x : M) :
    moduleHomEquiv f x = f x := by rfl

/-- Evaluation of `moduleHomEquiv.symm f` at `x` equals `f x`. -/
@[simp, grind =] theorem moduleHomEquiv_symm_apply (f : M →ₗ[R] N) (x : M) :
    (moduleHomEquiv.symm f) x = f x := by rfl

/-- Canonical equivalence between `Language.module R`-embeddings `M ↪[Language.module R] N` and
injective `R`-linear maps `{f : M →ₗ[R] N // Function.Injective f}`. -/
def moduleEmbeddingEquiv :
    (M ↪[Language.module R] N) ≃ {f : M →ₗ[R] N // Function.Injective f} where
  toFun f := ⟨moduleHomEquiv f.toHom, f.injective⟩
  invFun f := Embedding.ofInjective (f := moduleHomEquiv.symm f.1) f.2
  left_inv _ := Embedding.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- Evaluation of `(moduleEmbeddingEquiv f).1` at `x` equals `f x`. -/
@[simp, grind =] theorem moduleEmbeddingEquiv_apply (f : M ↪[Language.module R] N) (x : M) :
    (moduleEmbeddingEquiv f).1 x = f x := by rfl

/-- Evaluation of `moduleEmbeddingEquiv.symm f` at `x` equals `f.1 x`. -/
@[simp, grind =] theorem moduleEmbeddingEquiv_symm_apply
    (f : {f : M →ₗ[R] N // Function.Injective f}) (x : M) :
    (moduleEmbeddingEquiv.symm f) x = f.1 x := by rfl

/-- Canonical equivalence between `Language.module R`-isomorphisms `M ≃[Language.module R] N` and
`R`-linear equivalences `M ≃ₗ[R] N`. -/
def moduleEquivEquiv : (M ≃[Language.module R] N) ≃ (M ≃ₗ[R] N) where
  toFun e :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := fun x y ↦ by simpa using e.map_fun (addFunc R) ![x, y]
      map_smul' := fun r x ↦ by simpa using e.map_fun (smulFunc r) ![x] }
  invFun e :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_fun' := fun {_} fn x ↦ by cases fn <;> simp
      map_rel' := fun {_} r ↦ nomatch r }
  left_inv _ := _root_.FirstOrder.Language.Equiv.ext fun _ ↦ rfl
  right_inv _ := LinearEquiv.ext fun _ ↦ rfl

/-- Evaluation of `moduleEquivEquiv e` at `x` equals `e x`. -/
@[simp, grind =] theorem moduleEquivEquiv_apply (e : M ≃[Language.module R] N) (x : M) :
    moduleEquivEquiv e x = e x := by rfl

/-- Evaluation of `moduleEquivEquiv.symm e` at `x` equals `e x`. -/
@[simp, grind =] theorem moduleEquivEquiv_symm_apply (e : M ≃ₗ[R] N) (x : M) :
    (moduleEquivEquiv.symm e) x = e x := by rfl

/-- Group isomorphism between the first-order automorphism group `M ≃[Language.module R] M` and
the `R`-linear automorphism group `M ≃ₗ[R] M`. -/
def moduleAutMulEquiv : (M ≃[Language.module R] M) ≃* (M ≃ₗ[R] M) where
  toEquiv := moduleEquivEquiv
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ rfl

/-- Evaluation of `moduleAutMulEquiv e` at `x` equals `e x`. -/
@[simp, grind =] theorem moduleAutMulEquiv_apply (e : M ≃[Language.module R] M) (x : M) :
    moduleAutMulEquiv e x = e x := by rfl

/-- Evaluation of `moduleAutMulEquiv.symm e` at `x` equals `e x`. -/
@[simp, grind =] theorem moduleAutMulEquiv_symm_apply (e : M ≃ₗ[R] M) (x : M) :
    (moduleAutMulEquiv.symm e) x = e x := by rfl

/-- Every element of `Submodule.span R A` belongs to the model-theoretic definable closure
`(Language.module R).dcl M A`. -/
theorem span_subset_dcl_module (A : Set M) :
    (Submodule.span R A : Set M) ⊆ (Language.module R).dcl M A := by
  let S : Submodule R M :=
    { carrier := Substructure.closure (Language.module R) A
      zero_mem' := by
        simpa using (Substructure.closure (Language.module R) A).fun_mem (zeroFunc R) ![]
          finZeroElim
      add_mem' := fun {x y} hx hy ↦ by
        simpa using (Substructure.closure (Language.module R) A).fun_mem (addFunc R) ![x, y]
          (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
      smul_mem' := fun r {x} hx ↦ by
        simpa using (Substructure.closure (Language.module R) A).fun_mem (smulFunc r) ![x]
          (Fin.forall_fin_one.mpr hx) }
  have hspan : Submodule.span R A ≤ S := Submodule.span_le.mpr Substructure.subset_closure
  exact fun _ hx ↦ Substructure.closure_subset_dcl A (hspan hx)

end MorphismsAndSubstructures

section RingSubstructures

variable {R : Type u} {M : Type w} [Ring R] [AddCommGroup M] [Module R M]

/-- Canonical order isomorphism between `(Language.module R).Substructure M` and `Submodule R M`
when `R` is a ring. -/
def moduleSubstructureEquiv : (Language.module R).Substructure M ≃o Submodule R M where
  toFun S :=
    { carrier := S
      zero_mem' := by simpa using S.fun_mem (zeroFunc R) ![] finZeroElim
      add_mem' := fun {x y} hx hy ↦ by
        simpa using S.fun_mem (addFunc R) ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
      smul_mem' := fun r {x} hx ↦ by
        simpa using S.fun_mem (smulFunc r) ![x] (Fin.forall_fin_one.mpr hx) }
  invFun S :=
    { carrier := S
      fun_mem := fun {_} f x hx ↦ by
        cases f with
        | zero => simp [S.zero_mem]
        | neg => simpa using S.neg_mem (hx 0)
        | smul r => simpa using S.smul_mem r (hx 0)
        | add => simpa using S.add_mem (hx 0) (hx 1) }
  left_inv _ := Substructure.ext fun _ ↦ Iff.rfl
  right_inv _ := Submodule.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Underlying carrier set of `moduleSubstructureEquiv S` equals `S`. -/
@[simp, grind =] theorem coe_moduleSubstructureEquiv_apply
    (S : (Language.module R).Substructure M) :
    (moduleSubstructureEquiv S : Set M) = S := by rfl

/-- Membership in `moduleSubstructureEquiv S` agrees with membership in `S`. -/
@[simp, grind =] theorem mem_moduleSubstructureEquiv_apply
    (S : (Language.module R).Substructure M) (x : M) :
    x ∈ moduleSubstructureEquiv S ↔ x ∈ S := Iff.rfl

/-- Underlying carrier set of `moduleSubstructureEquiv.symm S` equals `S`. -/
@[simp, grind =] theorem coe_moduleSubstructureEquiv_symm_apply (S : Submodule R M) :
    (moduleSubstructureEquiv.symm S : Set M) = S := by rfl

/-- Membership in `moduleSubstructureEquiv.symm S` agrees with membership in `S`. -/
@[simp, grind =] theorem mem_moduleSubstructureEquiv_symm_apply (S : Submodule R M) (x : M) :
    x ∈ moduleSubstructureEquiv.symm S ↔ x ∈ S := Iff.rfl

/-- The underlying set of the `Language.module R`-substructure generated by `A ⊆ M` coincides with
the `R`-linear span `Submodule.span R A` when `R` is a ring. -/
theorem coe_closure_module_eq_span (A : Set M) :
    (Substructure.closure (Language.module R) A : Set M) = (Submodule.span R A : Set M) :=
  Set.Subset.antisymm
    ((Substructure.closure_le (S := moduleSubstructureEquiv.symm (Submodule.span R A))).mpr
      Submodule.subset_span)
    ((Submodule.span_le
      (p := moduleSubstructureEquiv (Substructure.closure (Language.module R) A))).mpr
      Substructure.subset_closure)

end RingSubstructures

end Language

/-! ### 3. Equational Theory of Left `R`-Modules and Bidirectional Model Extraction -/

namespace Module

open _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
open _root_.FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder

/-- Index type for the eight equational axiom families of left `R`-modules in
`PaperLib.FirstOrder.Language.module R`. -/
inductive ModuleAxiom (R : Type u) : Type u
  | addAssoc : ModuleAxiom R
  | zeroAdd : ModuleAxiom R
  | negAddCancel : ModuleAxiom R
  | addComm : ModuleAxiom R
  | smulAdd (r : R) : ModuleAxiom R
  | addSmul (r s : R) : ModuleAxiom R
  | mulSmul (r s : R) : ModuleAxiom R
  | oneSmul : ModuleAxiom R

/-- First-order universal equational sentence in `Language.module R` for each `ModuleAxiom R`. -/
@[expose, simp]
def ModuleAxiom.toModuleSentence {R : Type u} [Add R] [Mul R] [One R] :
    ModuleAxiom R → (Language.module R).Sentence
  | .addAssoc => ∀' ∀' ∀' (((&0 + &1 : (Language.module R).Term (Empty ⊕ Fin 3)) + &2) ='
      (&0 + (&1 + &2)))
  | .zeroAdd => ∀' (((0 : (Language.module R).Term (Empty ⊕ Fin 1)) + &0) =' &0)
  | .negAddCancel => ∀' ((-(&0 : (Language.module R).Term (Empty ⊕ Fin 1)) + &0) =' 0)
  | .addComm => ∀' ∀' ((&0 + &1 : (Language.module R).Term (Empty ⊕ Fin 2)) =' (&1 + &0))
  | .smulAdd r => ∀' ∀' ((r • (&0 + &1 : (Language.module R).Term (Empty ⊕ Fin 2))) ='
      (r • &0 + r • &1))
  | .addSmul r s => ∀' (((r + s) • (&0 : (Language.module R).Term (Empty ⊕ Fin 1))) ='
      (r • &0 + s • &0))
  | .mulSmul r s => ∀' (((r * s) • (&0 : (Language.module R).Term (Empty ⊕ Fin 1))) ='
      (r • (s • &0)))
  | .oneSmul => ∀' (((1 : R) • (&0 : (Language.module R).Term (Empty ⊕ Fin 1))) =' &0)

/-- Algebraic proposition on `M` corresponding to each `ModuleAxiom R`. -/
@[expose, simp]
def ModuleAxiom.toProp {R : Type u} [Add R] [Mul R] [One R]
    (M : Type w) [Zero M] [Neg M] [SMul R M] [Add M] : ModuleAxiom R → Prop
  | .addAssoc => ∀ x y z : M, (x + y) + z = x + (y + z)
  | .zeroAdd => ∀ x : M, 0 + x = x
  | .negAddCancel => ∀ x : M, -x + x = 0
  | .addComm => ∀ x y : M, x + y = y + x
  | .smulAdd r => ∀ x y : M, r • (x + y) = r • x + r • y
  | .addSmul r s => ∀ x : M, (r + s) • x = r • x + s • x
  | .mulSmul r s => ∀ x : M, (r * s) • x = r • s • x
  | .oneSmul => ∀ x : M, (1 : R) • x = x

/-- Every equational module axiom sentence `ax.toModuleSentence` is universal (`IsUniversal`). -/
theorem ModuleAxiom.isUniversal_toModuleSentence {R : Type u} [Add R] [Mul R] [One R]
    (ax : ModuleAxiom R) : ax.toModuleSentence.IsUniversal := by
  cases ax <;>
    first
    | exact (IsAtomic.equal _ _).isUniversal.all.all.all
    | exact (IsAtomic.equal _ _).isUniversal.all.all
    | exact (IsAtomic.equal _ _).isUniversal.all

section OpsRealize

variable {R : Type u} {M : Type w} [Zero M] [Neg M] [SMul R M] [Add M]

attribute [local instance] structureOfOps

private lemma realize_zero_ofOps {α : Type*} (v : α → M) :
    Term.realize v (0 : (Language.module R).Term α) = 0 := rfl

private lemma realize_neg_ofOps {α : Type*} (v : α → M) (t : (Language.module R).Term α) :
    Term.realize v (-t) = -Term.realize v t := rfl

private lemma realize_smul_ofOps {α : Type*} (v : α → M) (r : R)
    (t : (Language.module R).Term α) :
    Term.realize v (r • t) = r • Term.realize v t := rfl

private lemma realize_add_ofOps {α : Type*} (v : α → M) (t₁ t₂ : (Language.module R).Term α) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := rfl

private lemma ModuleAxiom.realize_toModuleSentence_iff_toProp_ofOps [Add R] [Mul R] [One R]
    (ax : ModuleAxiom R) : M ⊨ ax.toModuleSentence ↔ ax.toProp M := by
  cases ax <;> simp [Sentence.Realize, Formula.Realize, Fin.snoc, realize_zero_ofOps,
    realize_neg_ofOps, realize_smul_ofOps, realize_add_ofOps]

end OpsRealize

end Module

namespace Language.Theory

open PaperLib.FirstOrder.Module

/-- The equational first-order theory of left `R`-modules in
`PaperLib.FirstOrder.Language.module R`. -/
def module (R : Type u) [Ring R] : (Language.module R).Theory :=
  Set.range ModuleAxiom.toModuleSentence

/-- Definitional equation for `PaperLib.FirstOrder.Language.Theory.module`. -/
theorem module_def (R : Type u) [Ring R] :
    Theory.module R = Set.range ModuleAxiom.toModuleSentence := by rfl

/-- Membership characterization for `PaperLib.FirstOrder.Language.Theory.module`. -/
@[grind =]
theorem mem_module_iff {R : Type u} [Ring R] {σ : (Language.module R).Sentence} :
    σ ∈ Theory.module R ↔ ∃ ax : ModuleAxiom R, ax.toModuleSentence = σ := Iff.rfl

/-- `PaperLib.FirstOrder.Language.Theory.module R` is a universal (`Π₁`) first-order theory. -/
instance instIsUniversalModule {R : Type u} [Ring R] :
    (Theory.module R).IsUniversal :=
  ⟨by rintro _ ⟨ax, rfl⟩; exact ax.isUniversal_toModuleSentence⟩

/-- A `(Language.module R).Structure M` models `Theory.module R` if and only if it satisfies
`ax.toModuleSentence` for every `ax : ModuleAxiom R`. -/
theorem model_module_iff {R : Type u} {M : Type w} [Ring R]
    [(Language.module R).Structure M] :
    M ⊨ Theory.module R ↔ ∀ ax : ModuleAxiom R, M ⊨ ax.toModuleSentence :=
  ⟨fun h ax ↦ h.realize_of_mem _ ⟨ax, rfl⟩,
    fun h ↦ ⟨by rintro _ ⟨ax, rfl⟩; exact h ax⟩⟩

end Language.Theory

namespace Module

open _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
open _root_.FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder

/-- In any left `R`-module `M`, `ax.toModuleSentence` holds iff `ax.toProp M` holds. -/
@[grind =]
theorem ModuleAxiom.realize_toModuleSentence_iff_toProp {R : Type u} {M : Type w}
    [Ring R] [AddCommGroup M] [Module R M] (ax : ModuleAxiom R) :
    M ⊨ ax.toModuleSentence ↔ ax.toProp M :=
  ModuleAxiom.realize_toModuleSentence_iff_toProp_ofOps ax

/-- Every left `R`-module equipped with its canonical structure models `Theory.module R`. -/
instance instModelModule {R : Type u} {M : Type w} [Ring R] [AddCommGroup M] [Module R M] :
    M ⊨ Language.Theory.module R where
  realize_of_mem := by
    rintro _ ⟨ax, rfl⟩
    rw [ModuleAxiom.realize_toModuleSentence_iff_toProp]
    cases ax with
    | addAssoc => exact add_assoc
    | zeroAdd => exact zero_add
    | negAddCancel => exact neg_add_cancel
    | addComm => exact add_comm
    | smulAdd r => exact smul_add r
    | addSmul r s => exact add_smul r s
    | mulSmul r s => exact mul_smul r s
    | oneSmul => exact one_smul R

/-- Addition operation extracted from a `(Language.module R).Structure M`. -/
@[expose, instance_reducible]
def addOfModuleStructure (R : Type u) (M : Type w) [(Language.module R).Structure M] : Add M :=
  ⟨fun x y ↦ funMap (addFunc R) ![x, y]⟩

/-- Zero element extracted from a `(Language.module R).Structure M`. -/
@[expose, instance_reducible]
def zeroOfModuleStructure (R : Type u) (M : Type w) [(Language.module R).Structure M] : Zero M :=
  ⟨funMap (zeroFunc R) ![]⟩

/-- Negation operation extracted from a `(Language.module R).Structure M`. -/
@[expose, instance_reducible]
def negOfModuleStructure (R : Type u) (M : Type w) [(Language.module R).Structure M] : Neg M :=
  ⟨fun x ↦ funMap (negFunc R) ![x]⟩

/-- Scalar multiplication extracted from a `(Language.module R).Structure M`. -/
@[expose, instance_reducible]
def smulOfModuleStructure (R : Type u) (M : Type w) [(Language.module R).Structure M] :
    SMul R M :=
  ⟨fun r x ↦ funMap (smulFunc r) ![x]⟩

private lemma structure_ext_of_fun {R : Type u} {M : Type w}
    (S₁ S₂ : (Language.module R).Structure M)
    (h0 : @funMap (Language.module R) M S₁ 0 (zeroFunc R) ![] =
      @funMap (Language.module R) M S₂ 0 (zeroFunc R) ![])
    (hn : ∀ x : M, @funMap (Language.module R) M S₁ 1 (negFunc R) ![x] =
      @funMap (Language.module R) M S₂ 1 (negFunc R) ![x])
    (hs : ∀ (r : R) (x : M), @funMap (Language.module R) M S₁ 1 (smulFunc r) ![x] =
      @funMap (Language.module R) M S₂ 1 (smulFunc r) ![x])
    (ha : ∀ x y : M, @funMap (Language.module R) M S₁ 2 (addFunc R) ![x, y] =
      @funMap (Language.module R) M S₂ 2 (addFunc R) ![x, y]) : S₁ = S₂ := by
  let _ : (Language.module R).Structure M := S₁
  apply _root_.FirstOrder.Language.Structure.ext
  · funext n f x
    cases f with
    | zero => rw [Subsingleton.elim x (![])]; exact h0
    | neg => rw [show x = ![x 0] from funext fun i ↦ by fin_cases i; rfl]; exact hn (x 0)
    | smul r => rw [show x = ![x 0] from funext fun i ↦ by fin_cases i; rfl]; exact hs r (x 0)
    | add =>
        rw [show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl]
        exact ha (x 0) (x 1)
  · funext _ r _; exact nomatch r

/-- Rebuilding `structureOfOps` from the operations extracted from a `(Language.module R).Structure`
recovers the original structure. -/
theorem structureOfOps_of_structure (R : Type u) (M : Type w)
    [S : (Language.module R).Structure M] :
    @structureOfOps R M (zeroOfModuleStructure R M) (negOfModuleStructure R M)
      (smulOfModuleStructure R M) (addOfModuleStructure R M) = S :=
  @structure_ext_of_fun R M
    (@structureOfOps R M (zeroOfModuleStructure R M) (negOfModuleStructure R M)
      (smulOfModuleStructure R M) (addOfModuleStructure R M)) S
    rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

section ExtractModule

/-- Every module axiom holds for the extracted operations on any model of `Theory.module R`. -/
theorem ModuleAxiom.toProp_of_model (R : Type u) (M : Type w) [Ring R]
    [S : (Language.module R).Structure M] [M ⊨ Language.Theory.module R] (ax : ModuleAxiom R) :
    @ModuleAxiom.toProp R _ _ _ M (zeroOfModuleStructure R M) (negOfModuleStructure R M)
      (smulOfModuleStructure R M) (addOfModuleStructure R M) ax := by
  let _ : Zero M := zeroOfModuleStructure R M
  let _ : Neg M := negOfModuleStructure R M
  let _ : SMul R M := smulOfModuleStructure R M
  let _ : Add M := addOfModuleStructure R M
  have h : M ⊨ ax.toModuleSentence :=
    _root_.FirstOrder.Language.Theory.realize_sentence_of_mem (Language.Theory.module R)
      (Set.mem_range_self ax)
  rw [← structureOfOps_of_structure R M] at h
  exact (ModuleAxiom.realize_toModuleSentence_iff_toProp_ofOps ax).mp h

/-- Canonical `AddCommGroup` structure extracted from any model of `Theory.module R`. -/
@[expose, instance_reducible]
def addCommGroupOfModelModule (R : Type u) (M : Type w) [Ring R]
    [(Language.module R).Structure M] [M ⊨ Language.Theory.module R] : AddCommGroup M :=
  let _ : Add M := addOfModuleStructure R M
  let _ : Zero M := zeroOfModuleStructure R M
  let _ : Neg M := negOfModuleStructure R M
  { AddGroup.ofLeftAxioms (ModuleAxiom.toProp_of_model R M .addAssoc)
      (ModuleAxiom.toProp_of_model R M .zeroAdd)
      (ModuleAxiom.toProp_of_model R M .negAddCancel) with
    add_comm := ModuleAxiom.toProp_of_model R M .addComm }

/-- Canonical `Module R M` structure extracted from any model of `Theory.module R`. -/
@[expose, instance_reducible]
def moduleOfModelModule (R : Type u) (M : Type w) [Ring R]
    [(Language.module R).Structure M] [M ⊨ Language.Theory.module R] :
    @Module R M _ (addCommGroupOfModelModule R M).toAddCommMonoid :=
  @Module.ofMinimalAxioms R M _ (addCommGroupOfModelModule R M) (smulOfModuleStructure R M)
    (fun r ↦ ModuleAxiom.toProp_of_model R M (.smulAdd r))
    (fun r s ↦ ModuleAxiom.toProp_of_model R M (.addSmul r s))
    (fun r s ↦ ModuleAxiom.toProp_of_model R M (.mulSmul r s))
    (ModuleAxiom.toProp_of_model R M .oneSmul)

end ExtractModule

/-- Re-equipping a model `M ⊨ Theory.module R` with the canonical module structure from
`addCommGroupOfModelModule` and `moduleOfModelModule` recovers the original
`(Language.module R).Structure M`. -/
theorem structureModule_of_model (R : Type u) (M : Type w) [Ring R]
    [S : (Language.module R).Structure M] [M ⊨ Language.Theory.module R] :
    @instStructureModule R M _ (addCommGroupOfModelModule R M)
      (moduleOfModelModule R M) = S :=
  @structure_ext_of_fun R M
    (@instStructureModule R M _ (addCommGroupOfModelModule R M) (moduleOfModelModule R M)) S
    rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Module

/-! ### 4. Vector-Space Pointwise Stabilizers, Definable Closure, and Separation Witnesses -/

namespace Language

open _root_.FirstOrder.Language
open PaperLib.FirstOrder.Module

section VectorSpaceDcl

variable {F : Type u} {V : Type w} [Field F] [AddCommGroup V] [Module F V]

private lemma eq_zero_or_one_of_card_eq_two (hcard : Nat.card F = 2) (c : F) :
    c = 0 ∨ c = 1 := by
  obtain ⟨y, _, hyuniq⟩ := (Nat.card_eq_two_iff' (0 : F)).mp hcard
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · exact Or.inr ((hyuniq c hc0).trans (hyuniq 1 one_ne_zero).symm)

private lemma exists_ne_zero_ne_one_of_card_ne_two (hcard : Nat.card F ≠ 2) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  by_contra hnone
  push Not at hnone
  exact hcard ((Nat.card_eq_two_iff' (0 : F)).mpr ⟨1, one_ne_zero, fun y hy ↦ hnone y hy⟩)

private lemma rank_eq_one_two_elem_of_card_eq_two (hcard : Nat.card F = 2)
    (hrank : Module.rank F V = 1) : ∃ v₀ : V, v₀ ≠ 0 ∧ ∀ v : V, v = 0 ∨ v = v₀ := by
  obtain ⟨v₀, hv₀_ne, hv₀_span⟩ := rank_eq_one_iff.mp hrank
  refine ⟨v₀, hv₀_ne, fun v ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hv₀_span v
  rcases eq_zero_or_one_of_card_eq_two hcard c with rfl | rfl
  · exact Or.inl (zero_smul F v₀)
  · exact Or.inr (one_smul F v₀)

private lemma scaleComplementEquiv_aux {W U : Submodule F V} (hWU : IsCompl W U) {c : F}
    (hc0 : c ≠ 0) :
    ∃ e : V ≃ₗ[F] V, (∀ w ∈ W, e w = w) ∧ ∀ u ∈ U, e u = c • u := by
  let φ := Submodule.prodEquivOfIsCompl W U hWU
  let scaleU : U ≃ₗ[F] U :=
    { toFun := fun u ↦ c • u
      invFun := fun u ↦ c⁻¹ • u
      left_inv := fun u ↦ by simp [inv_smul_smul₀ hc0]
      right_inv := fun u ↦ by simp [smul_inv_smul₀ hc0]
      map_add' := fun u₁ u₂ ↦ smul_add c u₁ u₂
      map_smul' := fun r u ↦ by simp [smul_smul, mul_comm] }
  refine ⟨φ.symm.trans (((LinearEquiv.refl F W).prodCongr scaleU).trans φ), fun w hw ↦ ?_,
    fun u hu ↦ ?_⟩
  · have hsymm : φ.symm w = (⟨w, hw⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU ⟨w, hw⟩
    simp [φ, hsymm]
  · have hsymm : φ.symm u = (0, ⟨u, hu⟩) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU ⟨u, hu⟩
    simp [φ, scaleU, hsymm]

private lemma swapSpanTwoEquiv_aux {W U : Submodule F V} (hWU : IsCompl W U)
    (hcard : Nat.card F = 2) {u₀ u₁ : V} (hu₀ : u₀ ∈ U) (hu₁ : u₁ ∈ U)
    (hu₀_ne : u₀ ≠ 0) (hu₁_ne : u₁ ≠ 0) (hne : u₁ ≠ u₀) :
    ∃ e : V ≃ₗ[F] V, (∀ w ∈ W, e w = w) ∧ e u₀ = u₁ := by
  let v : Fin 2 → U := ![⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • u₀ + g 1 • u₁ = 0 := by
      simpa [v, Fin.sum_univ_two] using congrArg Subtype.val hg
    rcases eq_zero_or_one_of_card_eq_two hcard (g 0) with h0 | h0 <;>
      rcases eq_zero_or_one_of_card_eq_two hcard (g 1) with h1 | h1
    · fin_cases i <;> assumption
    · simp only [h0, zero_smul, zero_add, h1, one_smul] at hg'; exact (hu₁_ne hg').elim
    · simp only [h0, one_smul, h1, zero_smul, add_zero] at hg'; exact (hu₀_ne hg').elim
    · simp only [h0, h1, one_smul] at hg'
      have hneg1 : (-1 : F) = 1 :=
        (eq_zero_or_one_of_card_eq_two hcard (-1)).resolve_left (neg_ne_zero.mpr one_ne_zero)
      have hu10 : u₁ = u₀ := by
        calc u₁ = -u₀ := eq_neg_of_add_eq_zero_right hg'
          _ = (-1 : F) • u₀ := (neg_one_smul F u₀).symm
          _ = u₀ := by rw [hneg1, one_smul]
      exact (hne hu10).elim
  let S : Submodule F U := Submodule.span F (Set.range v)
  let b : Module.Basis (Fin 2) F S := Module.Basis.span hli
  let swapFin : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun g i ↦ g (Equiv.swap 0 1 i), invFun := fun g i ↦ g (Equiv.swap 0 1 i)
      left_inv := fun g ↦ funext fun i ↦ by simp, right_inv := fun g ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eS : S ≃ₗ[F] S := b.equivFun.trans (swapFin.trans b.equivFun.symm)
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let ψ := Submodule.prodEquivOfIsCompl S T hST
  let eU : U ≃ₗ[F] U := ψ.symm.trans ((eS.prodCongr (LinearEquiv.refl F T)).trans ψ)
  let φ := Submodule.prodEquivOfIsCompl W U hWU
  refine ⟨φ.symm.trans (((LinearEquiv.refl F W).prodCongr eU).trans φ), fun w hw ↦ ?_, ?_⟩
  · have hsymm : φ.symm w = (⟨w, hw⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU ⟨w, hw⟩
    simp [φ, hsymm]
  · have hsymmV : φ.symm u₀ = (0, ⟨u₀, hu₀⟩) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU ⟨u₀, hu₀⟩
    have hb0 : (b 0 : U) = ⟨u₀, hu₀⟩ := Module.Basis.coe_span_apply hli 0
    have hb1 : (b 1 : U) = ⟨u₁, hu₁⟩ := Module.Basis.coe_span_apply hli 1
    have hsymmU : ψ.symm ⟨u₀, hu₀⟩ = (b 0, 0) := by
      rw [← hb0]; exact Submodule.prodEquivOfIsCompl_symm_apply_left S T hST (b 0)
    have heS0 : eS (b 0) = b 1 := by
      dsimp only [eS, LinearEquiv.trans_apply]
      rw [b.equivFun_symm_apply, Fin.sum_univ_two]; simp [swapFin]
    have heU0 : eU ⟨u₀, hu₀⟩ = ⟨u₁, hu₁⟩ := by
      dsimp only [eU, LinearEquiv.trans_apply]; rw [hsymmU]; simp [ψ, heS0, hb1]
    dsimp only [LinearEquiv.trans_apply]; rw [hsymmV]; simp [φ, heU0]

private lemma shearSpanSingletonEquiv_aux {W U : Submodule F V} (hWU : IsCompl W U)
    {w₀ u₀ : V} (hw₀ : w₀ ∈ W) (hu₀ : u₀ ∈ U) (hu₀_ne : u₀ ≠ 0)
    (hU_sub : ∀ u ∈ U, u = 0 ∨ u = u₀) :
    ∃ e : V ≃ₗ[F] V, (∀ w ∈ W, e w = w) ∧ e u₀ = w₀ + u₀ := by
  let fU : F →ₗ[F] U := LinearMap.toSpanSingleton F U ⟨u₀, hu₀⟩
  have hfU_bij : Function.Bijective fU := by
    refine ⟨fun r₁ r₂ hr ↦ ?_, fun u ↦ ?_⟩
    · have hsub : (r₁ - r₂) • u₀ = 0 := by
        have := congrArg Subtype.val hr
        simp only [fU, LinearMap.toSpanSingleton_apply, Submodule.coe_smul] at this
        rw [sub_smul, this, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu₀_ne)
    · rcases hU_sub u.1 u.2 with hu | hu
      · exact ⟨0, Subtype.ext (by simp [fU, hu])⟩
      · exact ⟨1, Subtype.ext (by simp [fU, hu])⟩
  let ℓ : U ≃ₗ[F] F := (LinearEquiv.ofBijective fU hfU_bij).symm
  have hℓu₀ : ℓ ⟨u₀, hu₀⟩ = 1 :=
    (LinearEquiv.ofBijective fU hfU_bij).injective (by simp [ℓ, fU])
  let shear : (W × U) ≃ₗ[F] (W × U) :=
    { toFun := fun p ↦ (p.1 + ℓ p.2 • ⟨w₀, hw₀⟩, p.2)
      invFun := fun p ↦ (p.1 - ℓ p.2 • ⟨w₀, hw₀⟩, p.2)
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp
      map_add' := fun p q ↦ by
        ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul,
            Submodule.coe_add, Submodule.coe_smul]
          abel
        · rfl
      map_smul' := fun r p ↦ by ext <;> simp [smul_add, smul_smul] }
  let φ := Submodule.prodEquivOfIsCompl W U hWU
  refine ⟨φ.symm.trans (shear.trans φ), fun w hw ↦ ?_, ?_⟩
  · have hsymm : φ.symm w = (⟨w, hw⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU ⟨w, hw⟩
    simp [φ, shear, hsymm]
  · have hsymm : φ.symm u₀ = (0, ⟨u₀, hu₀⟩) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU ⟨u₀, hu₀⟩
    dsimp only [LinearEquiv.trans_apply]; rw [hsymm]; simp [φ, shear, hℓu₀]

/-- Over an arbitrary field `F` and `F`-vector space `V`, every `F`-linear automorphism of `V`
fixing a subset `A ⊆ V` pointwise is the identity if and only if either `Submodule.span F A = ⊤`,
or `Submodule.span F A = ⊥`, `Nat.card F = 2`, and `Module.rank F V = 1`. -/
theorem forall_linearEquiv_eq_refl_iff (A : Set V) :
    (∀ e : V ≃ₗ[F] V, (∀ a ∈ A, e a = a) → e = LinearEquiv.refl F V) ↔
      Submodule.span F A = ⊤ ∨
        (Submodule.span F A = ⊥ ∧ Nat.card F = 2 ∧ Module.rank F V = 1) := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hWtop, hcase2⟩
    let W := Submodule.span F A
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    have hUne : U ≠ ⊥ := fun hUbot ↦ hWtop (by simpa [hUbot] using hWU.sup_eq_top)
    obtain ⟨u₀, hu₀, hu₀_ne⟩ := (Submodule.ne_bot_iff U).mp hUne
    by_cases hcard : Nat.card F = 2
    · by_cases hu₁_ex : ∃ u₁ ∈ U, u₁ ≠ 0 ∧ u₁ ≠ u₀
      · obtain ⟨u₁, hu₁, hu₁_ne, hne⟩ := hu₁_ex
        obtain ⟨e, heW, heu₀⟩ := swapSpanTwoEquiv_aux hWU hcard hu₀ hu₁ hu₀_ne hu₁_ne hne
        have hid := hall e fun a ha ↦ heW a (Submodule.subset_span ha)
        exact hne (by simpa [hid, LinearEquiv.refl_apply] using heu₀.symm)
      · push Not at hu₁_ex
        have hU_sub : ∀ u ∈ U, u = 0 ∨ u = u₀ := fun u hu ↦ by
          by_cases hu0 : u = 0
          · exact Or.inl hu0
          · exact Or.inr (hu₁_ex u hu hu0)
        by_cases hWbot : W = ⊥
        · have hUtop : U = ⊤ := by simpa [hWbot] using hWU.sup_eq_top
          have hrank : Module.rank F V = 1 := by
            refine rank_eq_one_iff.mpr ⟨u₀, hu₀_ne, fun v ↦ ?_⟩
            rcases hU_sub v (hUtop ▸ Submodule.mem_top) with hv0 | hvu₀
            · exact ⟨0, by rw [hv0, zero_smul]⟩
            · exact ⟨1, by rw [hvu₀, one_smul]⟩
          exact hcase2 hWbot hcard hrank
        · obtain ⟨w₀, hw₀, hw₀_ne⟩ := (Submodule.ne_bot_iff W).mp hWbot
          obtain ⟨e, heW, heu₀⟩ := shearSpanSingletonEquiv_aux hWU hw₀ hu₀ hu₀_ne hU_sub
          have hid := hall e fun a ha ↦ heW a (Submodule.subset_span ha)
          rw [hid, LinearEquiv.refl_apply] at heu₀
          exact hw₀_ne (add_eq_right.mp heu₀.symm)
    · obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one_of_card_ne_two hcard
      obtain ⟨e, heW, heuU⟩ := scaleComplementEquiv_aux hWU hc0
      have heu₀ : e u₀ = c • u₀ := heuU u₀ hu₀
      have hid := hall e fun a ha ↦ heW a (Submodule.subset_span ha)
      rw [hid, LinearEquiv.refl_apply] at heu₀
      have hsub : (c - 1) • u₀ = 0 := by rw [sub_smul, one_smul, ← heu₀, sub_self]
      exact hc1 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu₀_ne))
  · rintro (hWtop | ⟨_, hcard, hrank⟩) e heA
    · have heq : (moduleHomEquiv.symm e.toLinearMap : V →[Language.module F] V) =
          Hom.id (Language.module F) V :=
        Hom.eq_of_eqOn_dense
          (SetLike.coe_injective (by simp [coe_closure_module_eq_span, hWtop]))
          fun a ha ↦ heA a ha
      exact LinearEquiv.ext fun x ↦ congr_fun (congr_arg DFunLike.coe heq) x
    · obtain ⟨v₀, hv₀_ne, hv₀_mem⟩ := rank_eq_one_two_elem_of_card_eq_two hcard hrank
      refine LinearEquiv.ext fun v ↦ ?_
      rcases hv₀_mem v with hv0 | hvv₀
      · rw [hv0, e.map_zero, LinearEquiv.refl_apply]
      · rcases hv₀_mem (e v₀) with he0 | hev0
        · exact (hv₀_ne (e.injective (he0.trans e.map_zero.symm))).elim
        · rw [hvv₀, hev0, LinearEquiv.refl_apply]

private lemma dcl_module_eq_univ_of_card_two_rank_one (hcard : Nat.card F = 2)
    (hrank : Module.rank F V = 1) (A : Set V) :
    (Language.module F).dcl V A = Set.univ := by
  obtain ⟨v₀, hv₀_ne, hv₀_mem⟩ := rank_eq_one_two_elem_of_card_eq_two hcard hrank
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rcases hv₀_mem x with hx0 | hxv₀
  · rw [hx0]
    exact span_subset_dcl_module (R := F) A (Submodule.zero_mem _)
  · rw [hxv₀]
    refine ((Language.module F).dcl V).monotone (Set.empty_subset A) ?_
    rw [mem_dcl_iff, Set.Definable₁]
    refine Set.empty_definable_iff.mpr
      ⟨∼((Term.var (0 : Fin 1) : (Language.module F).Term (Fin 1)).equal 0), Set.ext fun v ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_not,
      Formula.realize_equal, Term.realize_var, realize_zero]
    exact ⟨fun hv ↦ hv ▸ hv₀_ne, fun hne ↦ (hv₀_mem (v 0)).resolve_left hne⟩

/-- Model-theoretic definable closure `(Language.module F).dcl V A` equals `Set.univ` if and only
if either `Submodule.span F A = ⊤`, or `Submodule.span F A = ⊥`, `Nat.card F = 2`, and
`Module.rank F V = 1`. -/
theorem dcl_module_eq_univ_iff (A : Set V) :
    (Language.module F).dcl V A = Set.univ ↔
      Submodule.span F A = ⊤ ∨
        (Submodule.span F A = ⊥ ∧ Nat.card F = 2 ∧ Module.rank F V = 1) := by
  constructor
  · intro hdcl
    refine (forall_linearEquiv_eq_refl_iff A).mp fun e heA ↦ ?_
    let f : V ≃[Language.module F] V := moduleEquivEquiv.symm e
    exact LinearEquiv.ext fun x ↦ f.dcl_pointwise_fixpoint heA (hdcl ▸ Set.mem_univ x)
  · rintro (hWtop | ⟨_, hcard, hrank⟩)
    · exact Set.eq_univ_iff_forall.mpr fun x ↦
        span_subset_dcl_module (R := F) A (hWtop ▸ Submodule.mem_top)
    · exact dcl_module_eq_univ_of_card_two_rank_one hcard hrank A

/-- Model-theoretic definable closure `(Language.module F).dcl V A` equals `Set.univ` if and only
if every `Language.module F`-automorphism of `V` fixing `A` pointwise is the identity on `V`. -/
theorem dcl_module_eq_univ_iff_forall_aut (A : Set V) :
    (Language.module F).dcl V A = Set.univ ↔
      ∀ f : V ≃[Language.module F] V, (∀ a ∈ A, f a = a) → ∀ x : V, f x = x := by
  rw [dcl_module_eq_univ_iff, ← forall_linearEquiv_eq_refl_iff]
  refine ⟨fun h f hfA x ↦ ?_, fun h e heA ↦ ?_⟩
  · have he := h (moduleEquivEquiv f) hfA
    exact congr_fun (congr_arg DFunLike.coe he) x
  · exact LinearEquiv.ext (h (moduleEquivEquiv.symm e) heA)

end VectorSpaceDcl

/-! ### 5. Concrete Separation Benchmarks: `ZMod 2`, `ℚ`, and `Fin 2 → ZMod 2` -/

section SeparationBenchmarks

/-- In the 1-dimensional `ZMod 2`-vector space `ZMod 2`, the definable closure of `∅` is the whole
space `Set.univ`, even though `Submodule.span (ZMod 2) ∅ = ⊥`. -/
theorem dcl_module_zmod_two_empty :
    (Language.module (ZMod 2)).dcl (ZMod 2) ∅ = Set.univ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (dcl_module_eq_univ_iff (F := ZMod 2) (V := ZMod 2) ∅).mpr (Or.inr ⟨?_, ?_, ?_⟩)
  · simp
  · rw [Nat.card_eq_fintype_card, ZMod.card]
  · exact CommSemiring.rank_self (ZMod 2)

/-- Strict separation on `ZMod 2`: `(Submodule.span (ZMod 2) ∅ : Set (ZMod 2)) ⊂ dcl ∅`. -/
theorem span_zmod_two_empty_ssubset_dcl :
    (Submodule.span (ZMod 2) (∅ : Set (ZMod 2)) : Set (ZMod 2)) ⊂
      (Language.module (ZMod 2)).dcl (ZMod 2) ∅ := by
  rw [dcl_module_zmod_two_empty, Submodule.span_empty]
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ ?_⟩
  have hmem : (1 : ZMod 2) ∈ ((⊥ : Submodule (ZMod 2) (ZMod 2)) : Set (ZMod 2)) :=
    hEq ▸ Set.mem_univ (1 : ZMod 2)
  simp at hmem

/-- In the 1-dimensional `ℚ`-vector space `ℚ`, `(Language.module ℚ).dcl ℚ ∅ ≠ Set.univ`, since
`|ℚ| ≠ 2` (witnessed by negation `x ↦ -x`). -/
theorem dcl_module_rat_empty_ne_univ :
    (Language.module ℚ).dcl ℚ ∅ ≠ Set.univ := by
  intro h
  rw [dcl_module_eq_univ_iff] at h
  rcases h with hWtop | ⟨_, hcard, _⟩
  · have hmem : (1 : ℚ) ∈ Submodule.span ℚ (∅ : Set ℚ) := hWtop ▸ Submodule.mem_top
    rw [Submodule.span_empty, Submodule.mem_bot] at hmem
    exact one_ne_zero hmem
  · rw [Nat.card_eq_zero_of_infinite] at hcard
    exact absurd hcard (by decide)

/-- In the 2-dimensional `ZMod 2`-vector space `Fin 2 → ZMod 2`,
`(Language.module (ZMod 2)).dcl (Fin 2 → ZMod 2) ∅ ≠ Set.univ`, since `rank = 2 ≠ 1`. -/
theorem dcl_module_fin_two_zmod_two_empty_ne_univ :
    (Language.module (ZMod 2)).dcl (Fin 2 → ZMod 2) ∅ ≠ Set.univ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  rw [dcl_module_eq_univ_iff] at h
  rcases h with hWtop | ⟨_, _, hrank⟩
  · have hmem : (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ∈
        Submodule.span (ZMod 2) (∅ : Set (Fin 2 → ZMod 2)) := hWtop ▸ Submodule.mem_top
    rw [Submodule.span_empty, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  · rw [rank_fin_fun] at hrank
    norm_num at hrank

end SeparationBenchmarks

end Language

end PaperLib.FirstOrder
