module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Setoid.Basic

import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.NatIso
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Category.Preord
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Lattice
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Preorder Antisymmetrization Reflectors and Convex Equivalence-Relation Condensations

This module develops the universal left-adjoint reflector from preorders to partial orders via
`Antisymmetrization` together with general convex equivalence-relation condensations on preorders
and posets. It pairs one-to-one with the companion LaTeX outline
(`AntisymmetrizationConvexCondensation.tex`).

## Main results

1. **Categorical reflection `Preord ⥤ PartOrd`**:
   - `Order.MacNeilleHausdorffScattered.preordReflectorFunctor` and
     `Order.MacNeilleHausdorffScattered.preordReflectorAdjunction` connect `preordToPartOrd` and
     `preordToPartOrdForgetAdjunction` to `toAntisymmetrization`.
   - `Order.MacNeilleHausdorffScattered.preordReflector_unit_apply`,
     `Order.MacNeilleHausdorffScattered.preordReflector_counit_isIso`,
     `Order.MacNeilleHausdorffScattered.preordReflectorHomEquivOrderIso`, and
     `Order.MacNeilleHausdorffScattered.antisymmetrizationIdempotentIso`.

2. **Preservation of joins, meets, Galois connections, and residual operations**:
   - `Order.MacNeilleHausdorffScattered.antisymmetrization_preserves_isLUB`,
     `Order.MacNeilleHausdorffScattered.antisymmetrization_preserves_isGLB`,
     `Order.MacNeilleHausdorffScattered.antisymmetrization_galoisConnection_iff`, and
     `Order.MacNeilleHausdorffScattered.antisymmetrizationGaloisInsertionLift`.
   - `Order.MacNeilleHausdorffScattered.IsPreorderRightResidual`,
     `Order.MacNeilleHausdorffScattered.IsPreorderLeftResidual`, and descended operations
     `antisymMul`, `antisymRDiv`, and `antisymLDiv`.
   - `Order.MacNeilleHausdorffScattered.antisymmetrization_leftAdjoint_latticeLift` constructs
     canonical `Lattice` and `HeytingAlgebra` structures on `Antisymmetrization P (· ≤ ·)`
     extending its partial order with unique `LatticeHom` lifting.

3. **Convex equivalence-relation condensations on preorders and posets**:
   - `Order.MacNeilleHausdorffScattered.QuotientStepLe`,
     `Order.MacNeilleHausdorffScattered.IsConvexEquivRelation`,
     `Order.MacNeilleHausdorffScattered.IsQuotientOrderAntisymm`, and
     `Order.MacNeilleHausdorffScattered.IsOrderQuotientSetoid`.
   - Equivalence of convexity and quotient antisymmetry (plus transitivity) on linear orders,
     comparison with `Relation.ReflTransGen (QuotientStepLe r)` and kernels `Setoid.ker f`.
   - `Order.MacNeilleHausdorffScattered.convexEquivRelation_quotientOrder_factor` characterizes
     `IsOrderQuotientSetoid r` via `quotientOrderPartialOrder`, `quotientOrderMk`, and
     `quotientOrderLift`.

4. **Concrete non-vacuity and sharpness witnesses**:
   - `TwoCycleFin3` (`≃ Fin 3`) witness for `antisymmetrization_leftAdjoint_latticeLift` and
     preorder residuation; `Fin 2 × Fin 2` projection quotient witness; and two four-element
     poset counterexamples (`Fin4CrossedPoset`, `Fin4DisjointPoset`) separating convexity,
     quotient antisymmetry, and transitivity of `QuotientStepLe`.

All proofs in this module rely only on standard Lean axioms.

## Formalization notes

None.
-/

namespace Order.MacNeilleHausdorffScattered

open CategoryTheory

universe u v w

public section

/-! ### Section 1: Categorical Reflector `Preord ⥤ PartOrd` via `Antisymmetrization` -/

/-- The reflector functor `Preord ⥤ PartOrd` sending a preorder to its antisymmetrization. -/
@[expose] def preordReflectorFunctor : Preord.{u} ⥤ PartOrd.{u} := preordToPartOrd

/-- Definitional characterization of `preordReflectorFunctor`. -/
theorem preordReflectorFunctor_def : preordReflectorFunctor.{u} = preordToPartOrd.{u} := rfl

/-- Action of `preordReflectorFunctor` on objects. -/
@[simp]
theorem preordReflectorFunctor_obj (X : Preord.{u}) :
    preordReflectorFunctor.obj X = PartOrd.of (Antisymmetrization X (· ≤ ·)) := rfl

/-- Action of `preordReflectorFunctor` on morphisms. -/
theorem preordReflectorFunctor_map {X Y : Preord.{u}} (f : X ⟶ Y) (x : X) :
    (preordReflectorFunctor.map f) (toAntisymmetrization (· ≤ ·) x) =
      toAntisymmetrization (· ≤ ·) (f x) := rfl

/-- The canonical adjunction `preordReflectorFunctor ⊣ forget₂ PartOrd Preord`. -/
@[expose] def preordReflectorAdjunction :
    preordReflectorFunctor.{u} ⊣ forget₂ PartOrd.{u} Preord.{u} :=
  preordToPartOrdForgetAdjunction

/-- Definitional characterization of `preordReflectorAdjunction`. -/
theorem preordReflectorAdjunction_def :
    preordReflectorAdjunction.{u} = preordToPartOrdForgetAdjunction.{u} := rfl

/-- The unit component at `X : Preord` evaluates as `toAntisymmetrization (· ≤ ·)`. -/
theorem preordReflector_unit_apply (X : Preord.{u}) (x : X) :
    (preordReflectorAdjunction.unit.app X) x = toAntisymmetrization (· ≤ ·) x := rfl

/-- The counit component at `Y : PartOrd` maps `toAntisymmetrization (· ≤ ·) y` back to `y`. -/
theorem preordReflector_counit_apply (Y : PartOrd.{u}) (y : Y) :
    (preordReflectorAdjunction.counit.app Y) (toAntisymmetrization (· ≤ ·) y) = y := rfl

/-- The canonical projection `P →o Antisymmetrization P (· ≤ ·)` as an `OrderHom`. -/
@[expose] def toAntisymmetrizationOrderHom (P : Type u) [Preorder P] :
    P →o Antisymmetrization P (· ≤ ·) where
  toFun := toAntisymmetrization (· ≤ ·)
  monotone' := toAntisymmetrization_mono

/-- Evaluation formula for `toAntisymmetrizationOrderHom`. -/
@[simp]
theorem toAntisymmetrizationOrderHom_apply {P : Type u} [Preorder P] (a : P) :
    toAntisymmetrizationOrderHom P a = toAntisymmetrization (· ≤ ·) a := rfl

/-- For any partial order `Q`, `Antisymmetrization Q (· ≤ ·)` is order-isomorphic to `Q`. -/
@[expose] def partialOrderAntisymmetrizationIso (Q : Type u) [PartialOrder Q] :
    Antisymmetrization Q (· ≤ ·) ≃o Q where
  toFun := Quotient.lift id (fun _ _ h ↦ le_antisymm h.1 h.2)
  invFun := toAntisymmetrization (· ≤ ·)
  left_inv := Quotient.ind (fun _ ↦ rfl)
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂ a b
    (fun _ _ ↦ toAntisymmetrization_le_toAntisymmetrization_iff.symm)

/-- Evaluation of `partialOrderAntisymmetrizationIso` on classes. -/
@[simp]
theorem partialOrderAntisymmetrizationIso_apply {Q : Type u} [PartialOrder Q] (q : Q) :
    partialOrderAntisymmetrizationIso Q (toAntisymmetrization (· ≤ ·) q) = q := rfl

/-- Evaluation of the inverse of `partialOrderAntisymmetrizationIso`. -/
@[simp]
theorem partialOrderAntisymmetrizationIso_symm_apply {Q : Type u} [PartialOrder Q] (q : Q) :
    (partialOrderAntisymmetrizationIso Q).symm q = toAntisymmetrization (· ≤ ·) q := rfl

/-- Every counit component of `preordReflectorAdjunction` is an isomorphism in `PartOrd`. -/
theorem preordReflector_counit_isIso (Y : PartOrd.{u}) :
    IsIso (preordReflectorAdjunction.counit.app Y) := by
  refine ⟨⟨PartOrd.ofHom (toAntisymmetrizationOrderHom Y), ?_, ?_⟩⟩
  · ext a
    refine Quotient.inductionOn a (fun y ↦ ?_)
    change toAntisymmetrization (· ≤ ·)
      ((preordReflectorAdjunction.counit.app Y) (toAntisymmetrization (· ≤ ·) y)) =
      toAntisymmetrization (· ≤ ·) y
    rw [preordReflector_counit_apply]
    rfl
  · ext y
    change (preordReflectorAdjunction.counit.app Y) (toAntisymmetrization (· ≤ ·) y) = y
    exact preordReflector_counit_apply Y y

/-- The counit natural transformation of `preordReflectorAdjunction` is an isomorphism. -/
theorem preordReflector_counit_isIso_natTrans :
    IsIso preordReflectorAdjunction.{u}.counit := by
  have : ∀ Y : PartOrd.{u}, IsIso (preordReflectorAdjunction.counit.app Y) :=
    preordReflector_counit_isIso
  exact NatIso.isIso_of_isIso_app preordReflectorAdjunction.counit

/-- Descent of a monotone map `f : P →o Q` into a partial order `Q` along
`toAntisymmetrization (· ≤ ·)`. -/
@[expose] def antisymmetrizationLiftOrderHom {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) : Antisymmetrization P (· ≤ ·) →o Q where
  toFun := Quotient.lift f (fun _ _ h ↦ le_antisymm (f.monotone h.1) (f.monotone h.2))
  monotone' := fun a b hab ↦ Quotient.inductionOn₂ a b (fun _ _ hxy ↦
    f.monotone ((toAntisymmetrization_le_toAntisymmetrization_iff).mp hxy)) hab

/-- Evaluation of `antisymmetrizationLiftOrderHom` on classes. -/
@[simp]
theorem antisymmetrizationLiftOrderHom_apply {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) (a : P) :
    antisymmetrizationLiftOrderHom f (toAntisymmetrization (· ≤ ·) a) = f a := rfl

/-- Uniqueness of monotone lifts along `toAntisymmetrization (· ≤ ·)`. -/
theorem antisymmetrization_orderHom_unique {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] {g₁ g₂ : Antisymmetrization P (· ≤ ·) →o Q}
    (h : ∀ a : P, g₁ (toAntisymmetrization (· ≤ ·) a) = g₂ (toAntisymmetrization (· ≤ ·) a)) :
    g₁ = g₂ := by
  ext c; exact Quotient.inductionOn c h

/-- Order-enriched hom-set isomorphism `(Antisymmetrization P (· ≤ ·) →o Q) ≃o (P →o Q)`. -/
@[expose] def preordReflectorHomEquivOrderIso (P : Type u) (Q : Type v)
    [Preorder P] [PartialOrder Q] :
    (Antisymmetrization P (· ≤ ·) →o Q) ≃o (P →o Q) where
  toFun g := g.comp (toAntisymmetrizationOrderHom P)
  invFun f := antisymmetrizationLiftOrderHom f
  left_inv _ := antisymmetrization_orderHom_unique (fun _ ↦ rfl)
  right_inv _ := by ext; rfl
  map_rel_iff' := fun {_ _} ↦
    ⟨fun h c ↦ Quotient.inductionOn c h, fun h a ↦ h (toAntisymmetrization (· ≤ ·) a)⟩

/-- Forward evaluation of `preordReflectorHomEquivOrderIso`. -/
@[simp]
theorem preordReflectorHomEquivOrderIso_apply {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (g : Antisymmetrization P (· ≤ ·) →o Q) (a : P) :
    preordReflectorHomEquivOrderIso P Q g a = g (toAntisymmetrization (· ≤ ·) a) := rfl

/-- Inverse evaluation of `preordReflectorHomEquivOrderIso`. -/
@[simp]
theorem preordReflectorHomEquivOrderIso_symm_apply {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) (a : P) :
    (preordReflectorHomEquivOrderIso P Q).symm f (toAntisymmetrization (· ≤ ·) a) = f a := rfl

/-- Left naturality of `preordReflectorHomEquivOrderIso` in `P`. -/
theorem preordReflector_homEquiv_naturality_left {P₁ : Type u} {P₂ : Type v} {Q : Type w}
    [Preorder P₁] [Preorder P₂] [PartialOrder Q]
    (h : P₁ →o P₂) (g : Antisymmetrization P₂ (· ≤ ·) →o Q) :
    preordReflectorHomEquivOrderIso P₁ Q (g.comp h.antisymmetrization) =
      (preordReflectorHomEquivOrderIso P₂ Q g).comp h := by
  ext a
  change g (h.antisymmetrization (toAntisymmetrization (· ≤ ·) a)) =
    g (toAntisymmetrization (· ≤ ·) (h a))
  rw [OrderHom.antisymmetrization_apply_mk]

/-- Right naturality of `preordReflectorHomEquivOrderIso` in `Q`. -/
theorem preordReflector_homEquiv_naturality_right {P : Type u} {Q₁ : Type v} {Q₂ : Type w}
    [Preorder P] [PartialOrder Q₁] [PartialOrder Q₂]
    (k : Q₁ →o Q₂) (g : Antisymmetrization P (· ≤ ·) →o Q₁) :
    preordReflectorHomEquivOrderIso P Q₂ (k.comp g) =
      k.comp (preordReflectorHomEquivOrderIso P Q₁ g) := by
  ext a; rfl

/-- Compatibility of `preordReflectorHomEquivOrderIso` with
`preordReflectorAdjunction.homEquiv`. -/
theorem preordReflector_homEquiv_matches_adjunction (X : Preord.{u}) (Y : PartOrd.{u})
    (g : preordReflectorFunctor.obj X ⟶ Y) (x : X) :
    (preordReflectorAdjunction.homEquiv X Y g) x =
      preordReflectorHomEquivOrderIso X Y g.hom x := rfl

/-- Idempotence of antisymmetrization as a canonical `OrderIso`. -/
@[expose] def antisymmetrizationIdempotentIso (P : Type u) [Preorder P] :
    Antisymmetrization (Antisymmetrization P (· ≤ ·)) (· ≤ ·) ≃o
      Antisymmetrization P (· ≤ ·) :=
  partialOrderAntisymmetrizationIso (Antisymmetrization P (· ≤ ·))

/-- Forward evaluation of `antisymmetrizationIdempotentIso`. -/
@[simp]
theorem antisymmetrizationIdempotentIso_apply {P : Type u} [Preorder P]
    (c : Antisymmetrization P (· ≤ ·)) :
    antisymmetrizationIdempotentIso P (toAntisymmetrization (· ≤ ·) c) = c := rfl

/-- Inverse evaluation of `antisymmetrizationIdempotentIso`. -/
@[simp]
theorem antisymmetrizationIdempotentIso_symm_apply {P : Type u} [Preorder P]
    (c : Antisymmetrization P (· ≤ ·)) :
    (antisymmetrizationIdempotentIso P).symm c = toAntisymmetrization (· ≤ ·) c := rfl

/-! ### Section 2: Preservation of Joins, Meets, Galois Connections & Residual Operations -/

/-- `toAntisymmetrization (· ≤ ·)` preserves and reflects upper bounds of subsets. -/
theorem antisymmetrization_mem_upperBounds_image_iff {P : Type u} [Preorder P]
    {s : Set P} {a : P} :
    toAntisymmetrization (α := P) (· ≤ ·) a ∈
        upperBounds (toAntisymmetrization (α := P) (· ≤ ·) '' s) ↔
      a ∈ upperBounds s := by
  refine ⟨fun ha x hx ↦ (toAntisymmetrization_le_toAntisymmetrization_iff).mp (ha ⟨x, hx, rfl⟩),
    fun ha c hc ↦ ?_⟩
  rcases hc with ⟨x, hx, rfl⟩
  exact (toAntisymmetrization_le_toAntisymmetrization_iff).mpr (ha hx)

/-- `toAntisymmetrization (· ≤ ·)` preserves and reflects lower bounds of subsets. -/
theorem antisymmetrization_mem_lowerBounds_image_iff {P : Type u} [Preorder P]
    {s : Set P} {a : P} :
    toAntisymmetrization (α := P) (· ≤ ·) a ∈
        lowerBounds (toAntisymmetrization (α := P) (· ≤ ·) '' s) ↔
      a ∈ lowerBounds s := by
  refine ⟨fun ha x hx ↦ (toAntisymmetrization_le_toAntisymmetrization_iff).mp (ha ⟨x, hx, rfl⟩),
    fun ha c hc ↦ ?_⟩
  rcases hc with ⟨x, hx, rfl⟩
  exact (toAntisymmetrization_le_toAntisymmetrization_iff).mpr (ha hx)

/-- `toAntisymmetrization (· ≤ ·)` preserves and reflects least upper bounds (`IsLUB`). -/
theorem antisymmetrization_preserves_isLUB {P : Type u} [Preorder P] {s : Set P} {a : P} :
    IsLUB (toAntisymmetrization (· ≤ ·) '' s) (toAntisymmetrization (· ≤ ·) a) ↔ IsLUB s a := by
  constructor
  · rintro ⟨h_ub, h_min⟩
    exact ⟨antisymmetrization_mem_upperBounds_image_iff.mp h_ub, fun b hb ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mp
        (h_min (antisymmetrization_mem_upperBounds_image_iff.mpr hb))⟩
  · rintro ⟨h_ub, h_min⟩
    refine ⟨antisymmetrization_mem_upperBounds_image_iff.mpr h_ub, fun c hc ↦ ?_⟩
    refine Quotient.inductionOn c (fun b hb ↦ ?_) hc
    exact (toAntisymmetrization_le_toAntisymmetrization_iff).mpr
      (h_min (antisymmetrization_mem_upperBounds_image_iff.mp hb))

/-- `toAntisymmetrization (· ≤ ·)` preserves and reflects greatest lower bounds (`IsGLB`). -/
theorem antisymmetrization_preserves_isGLB {P : Type u} [Preorder P] {s : Set P} {a : P} :
    IsGLB (toAntisymmetrization (· ≤ ·) '' s) (toAntisymmetrization (· ≤ ·) a) ↔ IsGLB s a := by
  constructor
  · rintro ⟨h_lb, h_max⟩
    exact ⟨antisymmetrization_mem_lowerBounds_image_iff.mp h_lb, fun b hb ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mp
        (h_max (antisymmetrization_mem_lowerBounds_image_iff.mpr hb))⟩
  · rintro ⟨h_lb, h_max⟩
    refine ⟨antisymmetrization_mem_lowerBounds_image_iff.mpr h_lb, fun c hc ↦ ?_⟩
    refine Quotient.inductionOn c (fun b hb ↦ ?_) hc
    exact (toAntisymmetrization_le_toAntisymmetrization_iff).mpr
      (h_max (antisymmetrization_mem_lowerBounds_image_iff.mp hb))

/-- Preimage characterization of `IsLUB` along `toAntisymmetrization (· ≤ ·)`. -/
theorem antisymmetrization_isLUB_preimage_iff {P : Type u} [Preorder P]
    {t : Set (Antisymmetrization P (· ≤ ·))} {a : P} :
    IsLUB (toAntisymmetrization (· ≤ ·) ⁻¹' t) a ↔ IsLUB t (toAntisymmetrization (· ≤ ·) a) := by
  have hsurj : Function.Surjective (toAntisymmetrization (α := P) (· ≤ ·)) :=
    fun c ↦ Quotient.inductionOn c (fun x ↦ ⟨x, rfl⟩)
  rw [← antisymmetrization_preserves_isLUB, Set.image_preimage_eq t hsurj]

/-- Preimage characterization of `IsGLB` along `toAntisymmetrization (· ≤ ·)`. -/
theorem antisymmetrization_isGLB_preimage_iff {P : Type u} [Preorder P]
    {t : Set (Antisymmetrization P (· ≤ ·))} {a : P} :
    IsGLB (toAntisymmetrization (· ≤ ·) ⁻¹' t) a ↔ IsGLB t (toAntisymmetrization (· ≤ ·) a) := by
  have hsurj : Function.Surjective (toAntisymmetrization (α := P) (· ≤ ·)) :=
    fun c ↦ Quotient.inductionOn c (fun x ↦ ⟨x, rfl⟩)
  rw [← antisymmetrization_preserves_isGLB, Set.image_preimage_eq t hsurj]

/-- Binary join preservation and reflection under antisymmetrization. -/
theorem antisymmetrization_isLUB_pair_iff {P : Type u} [Preorder P] {a b c : P} :
    IsLUB {toAntisymmetrization (· ≤ ·) a, toAntisymmetrization (· ≤ ·) b}
      (toAntisymmetrization (· ≤ ·) c) ↔ IsLUB {a, b} c := by
  have hpair : (toAntisymmetrization (α := P) (· ≤ ·)) '' ({a, b} : Set P) =
      {toAntisymmetrization (· ≤ ·) a, toAntisymmetrization (· ≤ ·) b} := by simp
  rw [← hpair, antisymmetrization_preserves_isLUB]

/-- Binary meet preservation and reflection under antisymmetrization. -/
theorem antisymmetrization_isGLB_pair_iff {P : Type u} [Preorder P] {a b c : P} :
    IsGLB {toAntisymmetrization (· ≤ ·) a, toAntisymmetrization (· ≤ ·) b}
      (toAntisymmetrization (· ≤ ·) c) ↔ IsGLB {a, b} c := by
  have hpair : (toAntisymmetrization (α := P) (· ≤ ·)) '' ({a, b} : Set P) =
      {toAntisymmetrization (· ≤ ·) a, toAntisymmetrization (· ≤ ·) b} := by simp
  rw [← hpair, antisymmetrization_preserves_isGLB]

/-- Least-element preservation and reflection under antisymmetrization. -/
theorem antisymmetrization_isLeast_univ_iff {P : Type u} [Preorder P] {b : P} :
    IsLeast Set.univ (toAntisymmetrization (· ≤ ·) b) ↔ IsLeast Set.univ b := by
  refine ⟨fun hb ↦ ⟨Set.mem_univ b, fun x _ ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mp (hb.2 (Set.mem_univ _))⟩,
    fun hb ↦ ⟨Set.mem_univ _, fun c _ ↦ Quotient.inductionOn c (fun x ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr (hb.2 (Set.mem_univ x)))⟩⟩

/-- Greatest-element preservation and reflection under antisymmetrization. -/
theorem antisymmetrization_isGreatest_univ_iff {P : Type u} [Preorder P] {t : P} :
    IsGreatest Set.univ (toAntisymmetrization (· ≤ ·) t) ↔ IsGreatest Set.univ t := by
  refine ⟨fun ht ↦ ⟨Set.mem_univ t, fun x _ ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mp (ht.2 (Set.mem_univ _))⟩,
    fun ht ↦ ⟨Set.mem_univ _, fun c _ ↦ Quotient.inductionOn c (fun x ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr (ht.2 (Set.mem_univ x)))⟩⟩

/-- Antisymmetrization preserves and reflects Galois connections between monotone maps. -/
theorem antisymmetrization_galoisConnection_iff {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] (l : P →o Q) (u : Q →o P) :
    GaloisConnection l.antisymmetrization u.antisymmetrization ↔ GaloisConnection l u := by
  constructor
  · intro hgc x y
    simpa [OrderHom.antisymmetrization_apply_mk,
      toAntisymmetrization_le_toAntisymmetrization_iff] using
        hgc (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y)
  · intro hgc c d
    refine Quotient.inductionOn₂ c d (fun x y ↦ ?_)
    change l.antisymmetrization (toAntisymmetrization (· ≤ ·) x) ≤
        toAntisymmetrization (· ≤ ·) y ↔
      toAntisymmetrization (· ≤ ·) x ≤ u.antisymmetrization (toAntisymmetrization (· ≤ ·) y)
    simpa [OrderHom.antisymmetrization_apply_mk,
      toAntisymmetrization_le_toAntisymmetrization_iff] using hgc x y

/-- Lifting a Galois connection with `AntisymmRel (· ≤ ·) (l (u y)) y` to a `GaloisInsertion`
between the antisymmetrizations. -/
def antisymmetrizationGaloisInsertionLift {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] (l : P →o Q) (u : Q →o P)
    (hgc : GaloisConnection l u)
    (hlu : ∀ y : Q, AntisymmRel (· ≤ ·) (l (u y)) y) :
    GaloisInsertion l.antisymmetrization u.antisymmetrization :=
  GaloisInsertion.monotoneIntro u.antisymmetrization.monotone l.antisymmetrization.monotone
    (fun c ↦ Quotient.inductionOn c (fun x ↦ by
      change toAntisymmetrization (· ≤ ·) x ≤
        u.antisymmetrization (l.antisymmetrization (toAntisymmetrization (· ≤ ·) x))
      simpa [OrderHom.antisymmetrization_apply_mk,
        toAntisymmetrization_le_toAntisymmetrization_iff] using hgc.le_u_l x))
    (fun d ↦ Quotient.inductionOn d (fun y ↦ by
      change l.antisymmetrization (u.antisymmetrization (toAntisymmetrization (· ≤ ·) y)) =
        toAntisymmetrization (· ≤ ·) y
      rw [OrderHom.antisymmetrization_apply_mk, OrderHom.antisymmetrization_apply_mk]
      exact Quotient.sound (hlu y)))

/-- A preorder right-residual pair `(mul, rdiv)`: `mul` is jointly monotone and
`mul x y ≤ z ↔ x ≤ rdiv z y` for all `x, y, z`. -/
@[expose] def IsPreorderRightResidual {P : Type u} [Preorder P] (mul rdiv : P → P → P) : Prop :=
  Monotone (fun p : P × P ↦ mul p.1 p.2) ∧ ∀ x y z : P, mul x y ≤ z ↔ x ≤ rdiv z y

/-- Definitional characterization of `IsPreorderRightResidual`. -/
theorem isPreorderRightResidual_def {P : Type u} [Preorder P] (mul rdiv : P → P → P) :
    IsPreorderRightResidual mul rdiv =
      (Monotone (fun p : P × P ↦ mul p.1 p.2) ∧ ∀ x y z : P, mul x y ≤ z ↔ x ≤ rdiv z y) :=
  rfl

/-- Unfolding equivalence for `IsPreorderRightResidual`. -/
@[simp]
theorem isPreorderRightResidual_iff {P : Type u} [Preorder P] {mul rdiv : P → P → P} :
    IsPreorderRightResidual mul rdiv ↔
      Monotone (fun p : P × P ↦ mul p.1 p.2) ∧ ∀ x y z : P, mul x y ≤ z ↔ x ≤ rdiv z y :=
  Iff.rfl

/-- Monotonicity of `rdiv` in its numerator argument. -/
theorem IsPreorderRightResidual.rdiv_monotone_left {P : Type u} [Preorder P]
    {mul rdiv : P → P → P} (h : IsPreorderRightResidual mul rdiv)
    {z₁ z₂ y : P} (hz : z₁ ≤ z₂) : rdiv z₁ y ≤ rdiv z₂ y :=
  (h.2 _ _ _).mp (((h.2 (rdiv z₁ y) y z₁).mpr le_rfl).trans hz)

/-- Antitonicity of `rdiv` in its denominator argument. -/
theorem IsPreorderRightResidual.rdiv_antitone_right {P : Type u} [Preorder P]
    {mul rdiv : P → P → P} (h : IsPreorderRightResidual mul rdiv)
    {z y₁ y₂ : P} (hy : y₁ ≤ y₂) : rdiv z y₂ ≤ rdiv z y₁ := by
  have hmul : mul (rdiv z y₂) y₁ ≤ mul (rdiv z y₂) y₂ :=
    h.1 (show (rdiv z y₂, y₁) ≤ (rdiv z y₂, y₂) from ⟨le_rfl, hy⟩)
  exact (h.2 _ _ _).mp (hmul.trans ((h.2 (rdiv z y₂) y₂ z).mpr le_rfl))

/-- `AntisymmRel` congruence for a jointly monotone binary operation. -/
theorem antisymmRel_mul_of_monotone {P : Type u} [Preorder P] {mul : P → P → P}
    (hmul : Monotone (fun p : P × P ↦ mul p.1 p.2))
    {x₁ x₂ y₁ y₂ : P} (hx : AntisymmRel (· ≤ ·) x₁ x₂) (hy : AntisymmRel (· ≤ ·) y₁ y₂) :
    AntisymmRel (· ≤ ·) (mul x₁ y₁) (mul x₂ y₂) :=
  ⟨hmul (show (x₁, y₁) ≤ (x₂, y₂) from ⟨hx.1, hy.1⟩),
    hmul (show (x₂, y₂) ≤ (x₁, y₁) from ⟨hx.2, hy.2⟩)⟩

/-- `AntisymmRel` congruence for a preorder right residual `rdiv`. -/
theorem IsPreorderRightResidual.antisymmRel_rdiv {P : Type u} [Preorder P]
    {mul rdiv : P → P → P} (h : IsPreorderRightResidual mul rdiv)
    {z₁ z₂ y₁ y₂ : P} (hz : AntisymmRel (· ≤ ·) z₁ z₂) (hy : AntisymmRel (· ≤ ·) y₁ y₂) :
    AntisymmRel (· ≤ ·) (rdiv z₁ y₁) (rdiv z₂ y₂) :=
  ⟨(h.rdiv_monotone_left hz.1).trans (h.rdiv_antitone_right hy.2),
    (h.rdiv_monotone_left hz.2).trans (h.rdiv_antitone_right hy.1)⟩

/-- A preorder left-residual pair `(mul, ldiv)`: `mul` is jointly monotone and
`mul x y ≤ z ↔ y ≤ ldiv x z` for all `x, y, z`. -/
@[expose] def IsPreorderLeftResidual {P : Type u} [Preorder P] (mul ldiv : P → P → P) : Prop :=
  Monotone (fun p : P × P ↦ mul p.1 p.2) ∧ ∀ x y z : P, mul x y ≤ z ↔ y ≤ ldiv x z

/-- Definitional characterization of `IsPreorderLeftResidual`. -/
theorem isPreorderLeftResidual_def {P : Type u} [Preorder P] (mul ldiv : P → P → P) :
    IsPreorderLeftResidual mul ldiv =
      (Monotone (fun p : P × P ↦ mul p.1 p.2) ∧ ∀ x y z : P, mul x y ≤ z ↔ y ≤ ldiv x z) :=
  rfl

/-- Unfolding equivalence for `IsPreorderLeftResidual`. -/
@[simp]
theorem isPreorderLeftResidual_iff {P : Type u} [Preorder P] {mul ldiv : P → P → P} :
    IsPreorderLeftResidual mul ldiv ↔
      Monotone (fun p : P × P ↦ mul p.1 p.2) ∧ ∀ x y z : P, mul x y ≤ z ↔ y ≤ ldiv x z :=
  Iff.rfl

/-- Antitonicity of `ldiv` in its left denominator argument. -/
theorem IsPreorderLeftResidual.ldiv_antitone_left {P : Type u} [Preorder P]
    {mul ldiv : P → P → P} (h : IsPreorderLeftResidual mul ldiv)
    {x₁ x₂ z : P} (hx : x₁ ≤ x₂) : ldiv x₂ z ≤ ldiv x₁ z := by
  have hmul : mul x₁ (ldiv x₂ z) ≤ mul x₂ (ldiv x₂ z) :=
    h.1 (show (x₁, ldiv x₂ z) ≤ (x₂, ldiv x₂ z) from ⟨hx, le_rfl⟩)
  exact (h.2 _ _ _).mp (hmul.trans ((h.2 x₂ (ldiv x₂ z) z).mpr le_rfl))

/-- Monotonicity of `ldiv` in its numerator argument. -/
theorem IsPreorderLeftResidual.ldiv_monotone_right {P : Type u} [Preorder P]
    {mul ldiv : P → P → P} (h : IsPreorderLeftResidual mul ldiv)
    {x z₁ z₂ : P} (hz : z₁ ≤ z₂) : ldiv x z₁ ≤ ldiv x z₂ :=
  (h.2 _ _ _).mp (((h.2 x (ldiv x z₁) z₁).mpr le_rfl).trans hz)

/-- `AntisymmRel` congruence for a preorder left residual `ldiv`. -/
theorem IsPreorderLeftResidual.antisymmRel_ldiv {P : Type u} [Preorder P]
    {mul ldiv : P → P → P} (h : IsPreorderLeftResidual mul ldiv)
    {x₁ x₂ z₁ z₂ : P} (hx : AntisymmRel (· ≤ ·) x₁ x₂) (hz : AntisymmRel (· ≤ ·) z₁ z₂) :
    AntisymmRel (· ≤ ·) (ldiv x₁ z₁) (ldiv x₂ z₂) :=
  ⟨(h.ldiv_antitone_left hx.2).trans (h.ldiv_monotone_right hz.1),
    (h.ldiv_antitone_left hx.1).trans (h.ldiv_monotone_right hz.2)⟩

/-- Descent of a jointly monotone binary operation `mul` to `Antisymmetrization P (· ≤ ·)`. -/
@[expose] def antisymMul {P : Type u} [Preorder P] (mul : P → P → P)
    (hmul : Monotone (fun p : P × P ↦ mul p.1 p.2)) :
    Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) :=
  Quotient.lift₂ (fun x y ↦ toAntisymmetrization (· ≤ ·) (mul x y))
    (fun _ _ _ _ hx hy ↦ Quotient.sound (antisymmRel_mul_of_monotone hmul hx hy))

/-- Evaluation of `antisymMul` on classes. -/
@[simp]
theorem antisymMul_mk {P : Type u} [Preorder P] (mul : P → P → P)
    (hmul : Monotone (fun p : P × P ↦ mul p.1 p.2)) (x y : P) :
    antisymMul mul hmul (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y) =
      toAntisymmetrization (· ≤ ·) (mul x y) :=
  rfl

/-- Descent of a preorder right residual `rdiv` to `Antisymmetrization P (· ≤ ·)`. -/
@[expose] def antisymRDiv {P : Type u} [Preorder P] {mul rdiv : P → P → P}
    (h : IsPreorderRightResidual mul rdiv) :
    Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) :=
  Quotient.lift₂ (fun z y ↦ toAntisymmetrization (· ≤ ·) (rdiv z y))
    (fun _ _ _ _ hz hy ↦ Quotient.sound (h.antisymmRel_rdiv hz hy))

/-- Evaluation of `antisymRDiv` on classes. -/
@[simp]
theorem antisymRDiv_mk {P : Type u} [Preorder P] {mul rdiv : P → P → P}
    (h : IsPreorderRightResidual mul rdiv) (z y : P) :
    antisymRDiv h (toAntisymmetrization (· ≤ ·) z) (toAntisymmetrization (· ≤ ·) y) =
      toAntisymmetrization (· ≤ ·) (rdiv z y) :=
  rfl

/-- Descent of a preorder left residual `ldiv` to `Antisymmetrization P (· ≤ ·)`. -/
@[expose] def antisymLDiv {P : Type u} [Preorder P] {mul ldiv : P → P → P}
    (h : IsPreorderLeftResidual mul ldiv) :
    Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) :=
  Quotient.lift₂ (fun x z ↦ toAntisymmetrization (· ≤ ·) (ldiv x z))
    (fun _ _ _ _ hx hz ↦ Quotient.sound (h.antisymmRel_ldiv hx hz))

/-- Evaluation of `antisymLDiv` on classes. -/
@[simp]
theorem antisymLDiv_mk {P : Type u} [Preorder P] {mul ldiv : P → P → P}
    (h : IsPreorderLeftResidual mul ldiv) (x z : P) :
    antisymLDiv h (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) z) =
      toAntisymmetrization (· ≤ ·) (ldiv x z) :=
  rfl

private theorem antisymMul_monotone {P : Type u} [Preorder P] {mul : P → P → P}
    (hmul : Monotone (fun p : P × P ↦ mul p.1 p.2)) :
    Monotone (fun p : Antisymmetrization P (· ≤ ·) × Antisymmetrization P (· ≤ ·) ↦
      antisymMul mul hmul p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
  dsimp at ha hb ⊢
  refine Quotient.inductionOn₂ a₁ a₂ (fun x₁ x₂ hx ↦ ?_) ha
  refine Quotient.inductionOn₂ b₁ b₂ (fun y₁ y₂ hy ↦ ?_) hb
  change toAntisymmetrization (· ≤ ·) x₁ ≤ toAntisymmetrization (· ≤ ·) x₂ at hx
  change toAntisymmetrization (· ≤ ·) y₁ ≤ toAntisymmetrization (· ≤ ·) y₂ at hy
  exact (toAntisymmetrization_le_toAntisymmetrization_iff).mpr
    (hmul (show (x₁, y₁) ≤ (x₂, y₂) from
      ⟨(toAntisymmetrization_le_toAntisymmetrization_iff).mp hx,
       (toAntisymmetrization_le_toAntisymmetrization_iff).mp hy⟩))

/-- The descended operations `(antisymMul, antisymRDiv)` form a right-residual pair. -/
theorem antisymmetrization_isPreorderRightResidual {P : Type u} [Preorder P]
    {mul rdiv : P → P → P} (h : IsPreorderRightResidual mul rdiv) :
    IsPreorderRightResidual (antisymMul mul h.1) (antisymRDiv h) := by
  refine ⟨antisymMul_monotone h.1, fun a b c ↦ Quotient.inductionOn₃ a b c (fun x y z ↦ ?_)⟩
  change antisymMul mul h.1 (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y) ≤
      toAntisymmetrization (· ≤ ·) z ↔
    toAntisymmetrization (· ≤ ·) x ≤
      antisymRDiv h (toAntisymmetrization (· ≤ ·) z) (toAntisymmetrization (· ≤ ·) y)
  simpa [toAntisymmetrization_le_toAntisymmetrization_iff] using h.2 x y z

/-- The descended operations `(antisymMul, antisymLDiv)` form a left-residual pair. -/
theorem antisymmetrization_isPreorderLeftResidual {P : Type u} [Preorder P]
    {mul ldiv : P → P → P} (h : IsPreorderLeftResidual mul ldiv) :
    IsPreorderLeftResidual (antisymMul mul h.1) (antisymLDiv h) := by
  refine ⟨antisymMul_monotone h.1, fun a b c ↦ Quotient.inductionOn₃ a b c (fun x y z ↦ ?_)⟩
  change antisymMul mul h.1 (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y) ≤
      toAntisymmetrization (· ≤ ·) z ↔
    toAntisymmetrization (· ≤ ·) y ≤
      antisymLDiv h (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) z)
  simpa [toAntisymmetrization_le_toAntisymmetrization_iff] using h.2 x y z

/-- Fixed-right-factor Galois connection induced by `antisymRDiv`. -/
theorem antisymmetrization_rdiv_galoisConnection {P : Type u} [Preorder P]
    {mul rdiv : P → P → P} (h : IsPreorderRightResidual mul rdiv)
    (b : Antisymmetrization P (· ≤ ·)) :
    GaloisConnection (fun a ↦ antisymMul mul h.1 a b) (fun c ↦ antisymRDiv h c b) :=
  fun a c ↦ (antisymmetrization_isPreorderRightResidual h).2 a b c

/-- Fixed-left-factor Galois connection induced by `antisymLDiv`. -/
theorem antisymmetrization_ldiv_galoisConnection {P : Type u} [Preorder P]
    {mul ldiv : P → P → P} (h : IsPreorderLeftResidual mul ldiv)
    (a : Antisymmetrization P (· ≤ ·)) :
    GaloisConnection (fun b ↦ antisymMul mul h.1 a b) (fun c ↦ antisymLDiv h a c) :=
  fun b c ↦ (antisymmetrization_isPreorderLeftResidual h).2 a b c

/-- Any binary preorder join operation is jointly monotone. -/
theorem sup_monotone_of_isLUB {P : Type u} [Preorder P] {sup : P → P → P}
    (hsup : ∀ a b : P, IsLUB {a, b} (sup a b)) :
    Monotone (fun p : P × P ↦ sup p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
  refine (hsup a₁ b₁).2 (fun x hx ↦ ?_)
  rcases hx with rfl | rfl
  · exact ha.trans ((hsup a₂ b₂).1 (by simp))
  · exact hb.trans ((hsup a₂ b₂).1 (by simp))

/-- Any binary preorder meet operation is jointly monotone. -/
theorem inf_monotone_of_isGLB {P : Type u} [Preorder P] {inf : P → P → P}
    (hinf : ∀ a b : P, IsGLB {a, b} (inf a b)) :
    Monotone (fun p : P × P ↦ inf p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
  refine (hinf a₂ b₂).2 (fun x hx ↦ ?_)
  rcases hx with rfl | rfl
  · exact ((hinf a₁ b₁).1 (by simp)).trans ha
  · exact ((hinf a₁ b₁).1 (by simp)).trans hb

/-- Explicit `Lattice` structure on `Antisymmetrization P (· ≤ ·)` induced by preorder binary
join and meet operations `(sup, inf)`, extending its canonical `PartialOrder`. -/
@[expose, instance_reducible]
def antisymmetrizationLattice {P : Type u} [Preorder P]
    (sup inf : P → P → P)
    (hsup : ∀ a b : P, IsLUB {a, b} (sup a b))
    (hinf : ∀ a b : P, IsGLB {a, b} (inf a b)) :
    Lattice (Antisymmetrization P (· ≤ ·)) :=
  { (inferInstance : PartialOrder (Antisymmetrization P (· ≤ ·))) with
    sup := antisymMul sup (sup_monotone_of_isLUB hsup)
    le_sup_left := fun c d ↦ Quotient.inductionOn₂ c d (fun a b ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr ((hsup a b).1 (by simp)))
    le_sup_right := fun c d ↦ Quotient.inductionOn₂ c d (fun a b ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr ((hsup a b).1 (by simp)))
    sup_le := fun c d e hce hde ↦ Quotient.inductionOn₃ c d e (fun a b x hax hbx ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr ((hsup a b).2 (fun y hy ↦ by
        rcases hy with rfl | rfl
        · exact (toAntisymmetrization_le_toAntisymmetrization_iff).mp hax
        · exact (toAntisymmetrization_le_toAntisymmetrization_iff).mp hbx))) hce hde
    inf := antisymMul inf (inf_monotone_of_isGLB hinf)
    inf_le_left := fun c d ↦ Quotient.inductionOn₂ c d (fun a b ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr ((hinf a b).1 (by simp)))
    inf_le_right := fun c d ↦ Quotient.inductionOn₂ c d (fun a b ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr ((hinf a b).1 (by simp)))
    le_inf := fun c d e hcd hce ↦ Quotient.inductionOn₃ c d e (fun x a b hxa hxb ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr ((hinf a b).2 (fun y hy ↦ by
        rcases hy with rfl | rfl
        · exact (toAntisymmetrization_le_toAntisymmetrization_iff).mp hxa
        · exact (toAntisymmetrization_le_toAntisymmetrization_iff).mp hxb))) hcd hce }

/-- Explicit `HeytingAlgebra` structure on `Antisymmetrization P (· ≤ ·)` extending
`antisymmetrizationLattice` from `(bot, top, himp)` on `P`. -/
@[expose, instance_reducible]
def antisymmetrizationHeytingAlgebra {P : Type u} [Preorder P]
    (sup inf himp : P → P → P) (bot top : P)
    (hsup : ∀ a b : P, IsLUB {a, b} (sup a b))
    (hinf : ∀ a b : P, IsGLB {a, b} (inf a b))
    (hbot : IsLeast Set.univ bot)
    (htop : IsGreatest Set.univ top)
    (hhimp : ∀ a b c : P, inf a b ≤ c ↔ a ≤ himp b c) :
    HeytingAlgebra (Antisymmetrization P (· ≤ ·)) :=
  let hres : IsPreorderRightResidual inf (fun z y ↦ himp y z) :=
    ⟨inf_monotone_of_isGLB hinf, fun x y z ↦ hhimp x y z⟩
  let hHImp : Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) →
      Antisymmetrization P (· ≤ ·) := fun x y ↦ antisymRDiv hres y x
  { antisymmetrizationLattice sup inf hsup hinf with
    bot := toAntisymmetrization (· ≤ ·) bot
    bot_le := fun c ↦ Quotient.inductionOn c (fun x ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr (hbot.2 (Set.mem_univ x)))
    top := toAntisymmetrization (· ≤ ·) top
    le_top := fun c ↦ Quotient.inductionOn c (fun x ↦
      (toAntisymmetrization_le_toAntisymmetrization_iff).mpr (htop.2 (Set.mem_univ x)))
    himp := hHImp
    le_himp_iff := fun a b c ↦ Quotient.inductionOn₃ a b c (fun x y z ↦ by
      change toAntisymmetrization (· ≤ ·) x ≤
          antisymRDiv hres (toAntisymmetrization (· ≤ ·) z) (toAntisymmetrization (· ≤ ·) y) ↔
        antisymMul inf (inf_monotone_of_isGLB hinf)
          (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y) ≤
          toAntisymmetrization (· ≤ ·) z
      simpa [toAntisymmetrization_le_toAntisymmetrization_iff] using (hhimp x y z).symm)
    compl := fun a ↦ hHImp a (toAntisymmetrization (· ≤ ·) bot)
    himp_bot := fun _ ↦ rfl }

/-- Universal left-adjoint lattice and Heyting-residual lifting theorem for preorder
antisymmetrization. -/
theorem antisymmetrization_leftAdjoint_latticeLift
    {P : Type u} [Preorder P]
    (sup inf : P → P → P)
    (hsup : ∀ a b : P, IsLUB {a, b} (sup a b))
    (hinf : ∀ a b : P, IsGLB {a, b} (inf a b)) :
    let instL := antisymmetrizationLattice sup inf hsup hinf
    instL.toPartialOrder = (inferInstance : PartialOrder (Antisymmetrization P (· ≤ ·))) ∧
    (∀ a b : P,
      toAntisymmetrization (· ≤ ·) (sup a b) =
        @Max.max _ instL.toMax
          (toAntisymmetrization (· ≤ ·) a) (toAntisymmetrization (· ≤ ·) b)) ∧
    (∀ a b : P,
      toAntisymmetrization (· ≤ ·) (inf a b) =
        @Min.min _ instL.toMin
          (toAntisymmetrization (· ≤ ·) a) (toAntisymmetrization (· ≤ ·) b)) ∧
    (∀ {L : Type v} [Lattice L] (f : P →o L),
      (∀ a b : P, f (sup a b) = f a ⊔ f b) →
      (∀ a b : P, f (inf a b) = f a ⊓ f b) →
      ∃! g : @LatticeHom (Antisymmetrization P (· ≤ ·)) L instL _,
        ∀ a : P, g (toAntisymmetrization (· ≤ ·) a) = f a) ∧
    (∀ (bot top : P) (himp : P → P → P),
      IsLeast Set.univ bot →
      IsGreatest Set.univ top →
      (∀ a b c : P, inf a b ≤ c ↔ a ≤ himp b c) →
      ∃ instH : HeytingAlgebra (Antisymmetrization P (· ≤ ·)),
        instH.toLattice = instL ∧
        @Bot.bot _ instH.toBot = toAntisymmetrization (· ≤ ·) bot ∧
        @Top.top _ instH.toTop = toAntisymmetrization (· ≤ ·) top ∧
        ∀ a b : P,
          @HImp.himp _ instH.toHImp
            (toAntisymmetrization (· ≤ ·) a) (toAntisymmetrization (· ≤ ·) b) =
            toAntisymmetrization (· ≤ ·) (himp a b)) := by
  intro instL
  refine ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro L _ f hfsup hfinf
    let _ : Lattice (Antisymmetrization P (· ≤ ·)) := instL
    let g : LatticeHom (Antisymmetrization P (· ≤ ·)) L :=
      { toFun := antisymmetrizationLiftOrderHom f
        map_sup' := fun c d ↦ Quotient.inductionOn₂ c d (fun a b ↦ hfsup a b)
        map_inf' := fun c d ↦ Quotient.inductionOn₂ c d (fun a b ↦ hfinf a b) }
    refine ⟨g, fun _ ↦ rfl, fun g' hg' ↦ ?_⟩
    ext c
    exact Quotient.inductionOn c (fun a ↦ hg' a)
  · intro bot top himp hbot htop hhimp
    exact ⟨antisymmetrizationHeytingAlgebra sup inf himp bot top hsup hinf hbot htop hhimp,
      rfl, rfl, rfl, fun _ _ ↦ rfl⟩

/-! ### Section 3: Convex Equivalence-Relation Condensations on Preorders & Posets -/

/-- The one-step induced relation on `Quotient r`: `C₁ ≤ C₂` when there exist `x ∈ C₁` and
`y ∈ C₂` with `x ≤ y`. -/
@[expose] def QuotientStepLe {P : Type u} [Preorder P] (r : Setoid P)
    (C₁ C₂ : Quotient r) : Prop :=
  ∃ x y : P, Quotient.mk r x = C₁ ∧ Quotient.mk r y = C₂ ∧ x ≤ y

/-- Definitional characterization of `QuotientStepLe`. -/
theorem quotientStepLe_def {P : Type u} [Preorder P] (r : Setoid P) (C₁ C₂ : Quotient r) :
    QuotientStepLe r C₁ C₂ =
      (∃ x y : P, Quotient.mk r x = C₁ ∧ Quotient.mk r y = C₂ ∧ x ≤ y) :=
  rfl

/-- Characterization of `QuotientStepLe` on equivalence classes. -/
@[simp]
theorem quotientStepLe_mk_iff {P : Type u} [Preorder P] (r : Setoid P) (x y : P) :
    QuotientStepLe r (Quotient.mk r x) (Quotient.mk r y) ↔
      ∃ x' y' : P, r.r x x' ∧ r.r y y' ∧ x' ≤ y' := by
  constructor
  · rintro ⟨x', y', hx', hy', hxy⟩
    exact ⟨x', y', r.symm (Quotient.exact hx'), r.symm (Quotient.exact hy'), hxy⟩
  · rintro ⟨x', y', hx', hy', hxy⟩
    exact ⟨x', y', Quotient.sound (r.symm hx'), Quotient.sound (r.symm hy'), hxy⟩

/-- `QuotientStepLe r` is reflexive. -/
theorem quotientStepLe_refl {P : Type u} [Preorder P] (r : Setoid P) (C : Quotient r) :
    QuotientStepLe r C C :=
  Quotient.inductionOn C (fun x ↦ ⟨x, x, rfl, rfl, le_rfl⟩)

/-- Order comparisons in `P` project to `QuotientStepLe r` comparisons in `Quotient r`. -/
theorem quotientStepLe_of_le {P : Type u} [Preorder P] (r : Setoid P) {x y : P} (h : x ≤ y) :
    QuotientStepLe r (Quotient.mk r x) (Quotient.mk r y) :=
  ⟨x, y, rfl, rfl, h⟩

/-- An equivalence relation `r` on `P` is convex when every equivalence class is
order-convex (`Set.OrdConnected`). -/
@[expose] def IsConvexEquivRelation {P : Type u} [Preorder P] (r : Setoid P) : Prop :=
  ∀ x : P, Set.OrdConnected {y : P | r.r x y}

/-- Definitional characterization of `IsConvexEquivRelation`. -/
theorem isConvexEquivRelation_def {P : Type u} [Preorder P] (r : Setoid P) :
    IsConvexEquivRelation r = (∀ x : P, Set.OrdConnected {y : P | r.r x y}) :=
  rfl

/-- Elementary interval characterization of `IsConvexEquivRelation`. -/
@[simp]
theorem isConvexEquivRelation_iff {P : Type u} [Preorder P] {r : Setoid P} :
    IsConvexEquivRelation r ↔ ∀ x y z : P, r.r x z → x ≤ y → y ≤ z → r.r x y := by
  constructor
  · intro hr x y z hxz hxy hyz
    exact (hr x).out (r.refl x) hxz ⟨hxy, hyz⟩
  · intro hr x
    refine ⟨fun u hu v hv y hy ↦ ?_⟩
    exact r.trans hu (hr u y v (r.trans (r.symm hu) hv) hy.1 hy.2)

/-- The antisymmetrization equivalence relation `AntisymmRel (· ≤ ·)` is convex. -/
theorem isConvexEquivRelation_antisymmRel (P : Type u) [Preorder P] :
    IsConvexEquivRelation (AntisymmRel.setoid P (· ≤ ·)) := by
  rw [isConvexEquivRelation_iff]
  exact fun _ _ _ hxz hxy hyz ↦ ⟨hxy, hyz.trans hxz.2⟩

/-- Antisymmetry predicate for `QuotientStepLe r` on `Quotient r`. -/
@[expose] def IsQuotientOrderAntisymm {P : Type u} [Preorder P] (r : Setoid P) : Prop :=
  ∀ ⦃C₁ C₂ : Quotient r⦄, QuotientStepLe r C₁ C₂ → QuotientStepLe r C₂ C₁ → C₁ = C₂

/-- Definitional characterization of `IsQuotientOrderAntisymm`. -/
theorem isQuotientOrderAntisymm_def {P : Type u} [Preorder P] (r : Setoid P) :
    IsQuotientOrderAntisymm r =
      (∀ ⦃C₁ C₂ : Quotient r⦄, QuotientStepLe r C₁ C₂ → QuotientStepLe r C₂ C₁ → C₁ = C₂) :=
  rfl

/-- Element-level characterization of `IsQuotientOrderAntisymm`. -/
theorem isQuotientOrderAntisymm_iff {P : Type u} [Preorder P] {r : Setoid P} :
    IsQuotientOrderAntisymm r ↔
      ∀ x₁ y₁ x₂ y₂ : P, r.r x₁ y₁ → r.r x₂ y₂ → x₁ ≤ x₂ → y₂ ≤ y₁ → r.r x₁ x₂ := by
  constructor
  · intro h x₁ y₁ x₂ y₂ h₁ h₂ h12 h21
    exact Quotient.exact (h ⟨x₁, x₂, rfl, rfl, h12⟩
      ⟨y₂, y₁, Quotient.sound (r.symm h₂), Quotient.sound (r.symm h₁), h21⟩)
  · intro h C₁ C₂ h12 h21
    rcases h12 with ⟨x₁, x₂, rfl, rfl, hx12⟩
    rcases h21 with ⟨y₂, y₁, hy₂, hy₁, hy21⟩
    exact Quotient.sound (h x₁ y₁ x₂ y₂ (r.symm (Quotient.exact hy₁))
      (r.symm (Quotient.exact hy₂)) hx12 hy21)

/-- Antisymmetry of `QuotientStepLe r` always implies convexity of `r`. -/
theorem IsQuotientOrderAntisymm.isConvexEquivRelation {P : Type u} [Preorder P]
    {r : Setoid P} (h : IsQuotientOrderAntisymm r) : IsConvexEquivRelation r := by
  rw [isConvexEquivRelation_iff]
  exact fun x y z hxz hxy hyz ↦ isQuotientOrderAntisymm_iff.mp h x z y y hxz (r.refl y) hxy hyz

/-- Any setoid with antisymmetric `QuotientStepLe` coarsens `AntisymmRel (· ≤ ·)`. -/
theorem IsQuotientOrderAntisymm.antisymmRel_le {P : Type u} [Preorder P]
    {r : Setoid P} (h : IsQuotientOrderAntisymm r) {x y : P}
    (hxy : AntisymmRel (· ≤ ·) x y) : r.r x y :=
  isQuotientOrderAntisymm_iff.mp h x x y y (r.refl x) (r.refl y) hxy.1 hxy.2

/-- On a linear order, convexity of `r` is equivalent to antisymmetry of `QuotientStepLe r`. -/
theorem isConvexEquivRelation_iff_isQuotientOrderAntisymm {L : Type u} [LinearOrder L]
    (r : Setoid L) : IsConvexEquivRelation r ↔ IsQuotientOrderAntisymm r := by
  refine ⟨fun hconv ↦ ?_, IsQuotientOrderAntisymm.isConvexEquivRelation⟩
  rw [isQuotientOrderAntisymm_iff]
  intro x₁ y₁ x₂ y₂ h₁ h₂ hx12 hy21
  rcases le_total x₂ y₁ with hle | hle
  · exact isConvexEquivRelation_iff.mp hconv x₁ x₂ y₁ h₁ hx12 hle
  · have hy2y1 : r.r y₂ y₁ :=
      isConvexEquivRelation_iff.mp hconv y₂ y₁ x₂ (r.symm h₂) hy21 hle
    exact r.trans h₁ (r.trans (r.symm hy2y1) (r.symm h₂))

/-- On a linear order, convexity of `r` implies transitivity of `QuotientStepLe r`. -/
theorem IsConvexEquivRelation.quotientStepLe_isTrans {L : Type u} [LinearOrder L]
    {r : Setoid L} (hconv : IsConvexEquivRelation r) :
    IsTrans (Quotient r) (QuotientStepLe r) := by
  refine ⟨fun C₁ C₂ C₃ h12 h23 ↦ ?_⟩
  rcases h12 with ⟨x₁, x₂, rfl, hC₂, hx12⟩
  rcases h23 with ⟨y₂, y₃, hy₂, rfl, hy23⟩
  have hx2y2 : r.r x₂ y₂ := Quotient.exact (hC₂.trans hy₂.symm)
  rcases le_total x₁ y₂ with hle | hle
  · exact ⟨x₁, y₃, rfl, rfl, hle.trans hy23⟩
  · have hy2x1 : r.r y₂ x₁ :=
      isConvexEquivRelation_iff.mp hconv y₂ x₁ x₂ (r.symm hx2y2) hle hx12
    exact ⟨y₂, y₃, Quotient.sound hy2x1, rfl, hy23⟩

/-- Predicate asserting that `QuotientStepLe r` is both transitive and antisymmetric. -/
@[expose] def IsOrderQuotientSetoid {P : Type u} [Preorder P] (r : Setoid P) : Prop :=
  IsTrans (Quotient r) (QuotientStepLe r) ∧ IsQuotientOrderAntisymm r

/-- Definitional characterization of `IsOrderQuotientSetoid`. -/
theorem isOrderQuotientSetoid_def {P : Type u} [Preorder P] (r : Setoid P) :
    IsOrderQuotientSetoid r =
      (IsTrans (Quotient r) (QuotientStepLe r) ∧ IsQuotientOrderAntisymm r) :=
  rfl

/-- Element-level characterization of transitivity of `QuotientStepLe r`. -/
theorem quotientStepLe_isTrans_iff {P : Type u} [Preorder P] {r : Setoid P} :
    IsTrans (Quotient r) (QuotientStepLe r) ↔
      ∀ x y y' z : P, x ≤ y → r.r y y' → y' ≤ z →
        ∃ x' z' : P, r.r x x' ∧ r.r z z' ∧ x' ≤ z' := by
  constructor
  · intro htrans x y y' z hxy hyy' hyz
    exact (quotientStepLe_mk_iff r x z).mp
      (htrans.trans _ _ _ ⟨x, y, rfl, rfl, hxy⟩ ⟨y', z, Quotient.sound (r.symm hyy'), rfl, hyz⟩)
  · intro h
    refine ⟨fun C₁ C₂ C₃ h12 h23 ↦ ?_⟩
    rcases h12 with ⟨x, y, rfl, hC₂, hxy⟩
    rcases h23 with ⟨y', z, hy', rfl, hyz⟩
    have hyy' : r.r y y' := Quotient.exact (hC₂.trans hy'.symm)
    exact (quotientStepLe_mk_iff r x z).mpr (h x y y' z hxy hyy' hyz)

/-- Combined element-level characterization of `IsOrderQuotientSetoid`. -/
theorem isOrderQuotientSetoid_iff {P : Type u} [Preorder P] {r : Setoid P} :
    IsOrderQuotientSetoid r ↔
      (∀ x y y' z : P, x ≤ y → r.r y y' → y' ≤ z →
        ∃ x' z' : P, r.r x x' ∧ r.r z z' ∧ x' ≤ z') ∧
      (∀ x₁ y₁ x₂ y₂ : P, r.r x₁ y₁ → r.r x₂ y₂ → x₁ ≤ x₂ → y₂ ≤ y₁ → r.r x₁ x₂) := by
  rw [IsOrderQuotientSetoid, quotientStepLe_isTrans_iff, isQuotientOrderAntisymm_iff]

/-- On a linear order, every convex equivalence relation satisfies `IsOrderQuotientSetoid`. -/
theorem IsConvexEquivRelation.isOrderQuotientSetoid {L : Type u} [LinearOrder L]
    {r : Setoid L} (hconv : IsConvexEquivRelation r) : IsOrderQuotientSetoid r :=
  ⟨hconv.quotientStepLe_isTrans,
    (isConvexEquivRelation_iff_isQuotientOrderAntisymm r).mp hconv⟩

/-- The antisymmetrization setoid always satisfies `IsOrderQuotientSetoid`. -/
theorem isOrderQuotientSetoid_antisymmRel (P : Type u) [Preorder P] :
    IsOrderQuotientSetoid (AntisymmRel.setoid P (· ≤ ·)) := by
  rw [isOrderQuotientSetoid_iff]
  exact ⟨fun x _ _ z hxy hyy' hyz ↦
      ⟨x, z, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, hxy.trans (hyy'.1.trans hyz)⟩,
    fun _ _ _ _ h₁ h₂ hx12 hy21 ↦ ⟨hx12, h₂.1.trans (hy21.trans h₁.2)⟩⟩

/-- Antisymmetry predicate for the reflexive-transitive closure
`Relation.ReflTransGen (QuotientStepLe r)`. -/
@[expose] def IsReflTransQuotientAntisymm {P : Type u} [Preorder P] (r : Setoid P) : Prop :=
  ∀ ⦃C₁ C₂ : Quotient r⦄,
    Relation.ReflTransGen (QuotientStepLe r) C₁ C₂ →
    Relation.ReflTransGen (QuotientStepLe r) C₂ C₁ → C₁ = C₂

/-- Definitional characterization of `IsReflTransQuotientAntisymm`. -/
theorem isReflTransQuotientAntisymm_def {P : Type u} [Preorder P] (r : Setoid P) :
    IsReflTransQuotientAntisymm r =
      (∀ ⦃C₁ C₂ : Quotient r⦄,
        Relation.ReflTransGen (QuotientStepLe r) C₁ C₂ →
        Relation.ReflTransGen (QuotientStepLe r) C₂ C₁ → C₁ = C₂) :=
  rfl

/-- Antisymmetry of `Relation.ReflTransGen (QuotientStepLe r)` implies one-step antisymmetry. -/
theorem IsReflTransQuotientAntisymm.isQuotientOrderAntisymm {P : Type u} [Preorder P]
    {r : Setoid P} (h : IsReflTransQuotientAntisymm r) : IsQuotientOrderAntisymm r :=
  fun _ _ h12 h21 ↦ h (Relation.ReflTransGen.single h12) (Relation.ReflTransGen.single h21)

/-- When `QuotientStepLe r` is transitive, its reflexive-transitive closure equals itself. -/
theorem reflTransGen_quotientStepLe_iff {P : Type u} [Preorder P] {r : Setoid P}
    (htrans : IsTrans (Quotient r) (QuotientStepLe r)) {C₁ C₂ : Quotient r} :
    Relation.ReflTransGen (QuotientStepLe r) C₁ C₂ ↔ QuotientStepLe r C₁ C₂ := by
  refine ⟨fun h ↦ ?_, Relation.ReflTransGen.single⟩
  induction h with
  | refl => exact quotientStepLe_refl r C₁
  | tail _ hstep ih => exact htrans.trans _ _ _ ih hstep

/-- Every `IsOrderQuotientSetoid` has antisymmetric reflexive-transitive quotient order. -/
theorem IsOrderQuotientSetoid.isReflTransQuotientAntisymm {P : Type u} [Preorder P]
    {r : Setoid P} (hr : IsOrderQuotientSetoid r) : IsReflTransQuotientAntisymm r :=
  fun _ _ h12 h21 ↦ hr.2 ((reflTransGen_quotientStepLe_iff hr.1).mp h12)
    ((reflTransGen_quotientStepLe_iff hr.1).mp h21)

/-- Explicit `PartialOrder` on `Quotient r` induced by `Relation.ReflTransGen (QuotientStepLe r)`
whenever it is antisymmetric. -/
@[expose, instance_reducible]
def reflTransQuotientPartialOrder {P : Type u} [Preorder P] {r : Setoid P}
    (hr : IsReflTransQuotientAntisymm r) : PartialOrder (Quotient r) where
  le := Relation.ReflTransGen (QuotientStepLe r)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ h12 h21 := hr h12 h21

/-- The kernel setoid `Setoid.ker f` of any `f : P →o Q` into a partial order `Q` is convex. -/
theorem orderHom_ker_isConvexEquivRelation {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) :
    IsConvexEquivRelation (Setoid.ker f) := by
  rw [isConvexEquivRelation_iff]
  exact fun _ _ _ hxz hxy hyz ↦ le_antisymm (f.monotone hxy) ((f.monotone hyz).trans hxz.symm.le)

/-- Chains in `Relation.ReflTransGen (QuotientStepLe (Setoid.ker f))` project to `f a ≤ f b`. -/
theorem orderHom_ker_reflTransGen_le {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) {a b : P}
    (h : Relation.ReflTransGen (QuotientStepLe (Setoid.ker f))
      (Quotient.mk (Setoid.ker f) a) (Quotient.mk (Setoid.ker f) b)) :
    f a ≤ f b := by
  have key : ∀ C₁ C₂ : Quotient (Setoid.ker f),
      Relation.ReflTransGen (QuotientStepLe (Setoid.ker f)) C₁ C₂ →
      Quotient.lift f (fun _ _ h ↦ h) C₁ ≤ Quotient.lift f (fun _ _ h ↦ h) C₂ := by
    intro C₁ C₂ hrel
    induction hrel with
    | refl => exact le_rfl
    | @tail B C _ hBC ih =>
      rcases hBC with ⟨x, y, hx, hy, hxy⟩
      have hx' : Quotient.lift f (fun _ _ h ↦ h) B = f x := by rw [← hx]; rfl
      have hy' : Quotient.lift f (fun _ _ h ↦ h) C = f y := by rw [← hy]; rfl
      exact ih.trans (by rw [hx', hy']; exact f.monotone hxy)
  exact key _ _ h

/-- For any `f : P →o Q` into a partial order `Q`,
`Relation.ReflTransGen (QuotientStepLe (Setoid.ker f))` is antisymmetric. -/
theorem orderHom_ker_isReflTransQuotientAntisymm {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) :
    IsReflTransQuotientAntisymm (Setoid.ker f) := by
  intro C₁ C₂ h12 h21
  refine Quotient.inductionOn₂ C₁ C₂ (fun a b hab hba ↦ ?_) h12 h21
  exact Quotient.sound (le_antisymm (orderHom_ker_reflTransGen_le f hab)
    (orderHom_ker_reflTransGen_le f hba))

/-- Exact characterization of when `Setoid.ker f` satisfies `IsOrderQuotientSetoid`. -/
theorem orderHom_ker_isOrderQuotientSetoid_iff {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) :
    IsOrderQuotientSetoid (Setoid.ker f) ↔
      ∀ x y y' z : P, x ≤ y → f y = f y' → y' ≤ z →
        ∃ x' z' : P, f x' = f x ∧ f z' = f z ∧ x' ≤ z' := by
  rw [IsOrderQuotientSetoid, quotientStepLe_isTrans_iff]
  constructor
  · intro h x y y' z hxy hyy' hyz
    rcases h.1 x y y' z hxy hyy' hyz with ⟨x', z', hx', hz', hxz⟩
    exact ⟨x', z', hx'.symm, hz'.symm, hxz⟩
  · intro h
    refine ⟨fun x y y' z hxy hyy' hyz ↦ ?_,
      (orderHom_ker_isReflTransQuotientAntisymm f).isQuotientOrderAntisymm⟩
    rcases h x y y' z hxy hyy' hyz with ⟨x', z', hx', hz', hxz⟩
    exact ⟨x', z', hx'.symm, hz'.symm, hxz⟩

/-- If `f : P →o Q` lifts order comparisons along fibers, then `Setoid.ker f` satisfies
`IsOrderQuotientSetoid`. -/
theorem orderHom_ker_isOrderQuotientSetoid_of_lifts_le {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q)
    (hlift : ∀ a b : P, f a ≤ f b → ∃ a' b' : P, f a' = f a ∧ f b' = f b ∧ a' ≤ b') :
    IsOrderQuotientSetoid (Setoid.ker f) := by
  rw [orderHom_ker_isOrderQuotientSetoid_iff]
  intro x _ _ z hxy hyy' hyz
  exact hlift x z ((f.monotone hxy).trans (hyy'.le.trans (f.monotone hyz)))

/-- Lifting order comparisons along fibers of `f : P →o Q` is equivalent to `QuotientStepLe`
on `Setoid.ker f` coinciding with `f a ≤ f b`. -/
theorem orderHom_ker_quotientStepLe_iff_le_iff {P : Type u} {Q : Type v}
    [Preorder P] [PartialOrder Q] (f : P →o Q) :
    (∀ a b : P,
      QuotientStepLe (Setoid.ker f) (Quotient.mk (Setoid.ker f) a)
        (Quotient.mk (Setoid.ker f) b) ↔ f a ≤ f b) ↔
      (∀ a b : P, f a ≤ f b → ∃ a' b' : P, f a' = f a ∧ f b' = f b ∧ a' ≤ b') := by
  constructor
  · intro h a b hab
    rcases (quotientStepLe_mk_iff (Setoid.ker f) a b).mp ((h a b).mpr hab) with
      ⟨a', b', ha', hb', hle⟩
    exact ⟨a', b', ha'.symm, hb'.symm, hle⟩
  · intro hlift a b
    refine ⟨fun hstep ↦ orderHom_ker_reflTransGen_le f (Relation.ReflTransGen.single hstep),
      fun hab ↦ ?_⟩
    rcases hlift a b hab with ⟨a', b', ha', hb', hle⟩
    exact (quotientStepLe_mk_iff (Setoid.ker f) a b).mpr ⟨a', b', ha'.symm, hb'.symm, hle⟩

/-- Explicit `PartialOrder` structure on `Quotient r` induced by `QuotientStepLe r`. -/
@[expose, instance_reducible]
def quotientOrderPartialOrder {P : Type u} [Preorder P] {r : Setoid P}
    (hr : IsOrderQuotientSetoid r) : PartialOrder (Quotient r) where
  le := QuotientStepLe r
  le_refl := quotientStepLe_refl r
  le_trans _ _ _ := hr.1.trans _ _ _
  le_antisymm _ _ h₁ h₂ := hr.2 h₁ h₂

/-- Order comparison characterization for `quotientOrderPartialOrder`. -/
@[simp]
theorem quotientOrderPartialOrder_le_iff {P : Type u} [Preorder P] {r : Setoid P}
    (hr : IsOrderQuotientSetoid r) (C₁ C₂ : Quotient r) :
    @LE.le _ (quotientOrderPartialOrder hr).toLE C₁ C₂ ↔ QuotientStepLe r C₁ C₂ :=
  Iff.rfl

/-- Canonical surjective monotone quotient projection `P →o Quotient r`. -/
@[expose] def quotientOrderMk {P : Type u} [Preorder P] {r : Setoid P}
    (hr : IsOrderQuotientSetoid r) :
    @OrderHom P (Quotient r) _ (quotientOrderPartialOrder hr).toPreorder :=
  let _ : PartialOrder (Quotient r) := quotientOrderPartialOrder hr
  { toFun := Quotient.mk r
    monotone' := fun _ _ h ↦ quotientStepLe_of_le r h }

/-- Evaluation of `quotientOrderMk`. -/
@[simp]
theorem quotientOrderMk_apply {P : Type u} [Preorder P] {r : Setoid P}
    (hr : IsOrderQuotientSetoid r) (a : P) :
    quotientOrderMk hr a = Quotient.mk r a :=
  rfl

/-- Surjectivity of `quotientOrderMk`. -/
theorem quotientOrderMk_surjective {P : Type u} [Preorder P] {r : Setoid P}
    (hr : IsOrderQuotientSetoid r) : Function.Surjective (quotientOrderMk hr) :=
  Quotient.mk_surjective

/-- Universal monotone lift of `f : P →o Q` constant on `r`-classes through `quotientOrderMk`. -/
@[expose] def quotientOrderLift {P : Type u} {Q : Type v} [Preorder P] [PartialOrder Q]
    {r : Setoid P} (hr : IsOrderQuotientSetoid r)
    (f : P →o Q) (hf : ∀ a b : P, r.r a b → f a = f b) :
    @OrderHom (Quotient r) Q (quotientOrderPartialOrder hr).toPreorder _ :=
  let _ : PartialOrder (Quotient r) := quotientOrderPartialOrder hr
  { toFun := Quotient.lift f hf
    monotone' := by
      intro C₁ C₂ hle
      rcases hle with ⟨x, y, rfl, rfl, hxy⟩
      exact f.monotone hxy }

/-- Evaluation of `quotientOrderLift` on equivalence classes. -/
@[simp]
theorem quotientOrderLift_apply_mk {P : Type u} {Q : Type v} [Preorder P] [PartialOrder Q]
    {r : Setoid P} (hr : IsOrderQuotientSetoid r)
    (f : P →o Q) (hf : ∀ a b : P, r.r a b → f a = f b) (a : P) :
    quotientOrderLift hr f hf (Quotient.mk r a) = f a :=
  rfl

/-- Uniqueness of monotone factorizations through `Quotient.mk r`. -/
theorem quotientOrderLift_unique {P : Type u} {Q : Type v} [Preorder P] [PartialOrder Q]
    {r : Setoid P} (hr : IsOrderQuotientSetoid r)
    {g₁ g₂ : @OrderHom (Quotient r) Q (quotientOrderPartialOrder hr).toPreorder _}
    (h : ∀ a : P, g₁ (Quotient.mk r a) = g₂ (Quotient.mk r a)) :
    g₁ = g₂ := by
  let _ : PartialOrder (Quotient r) := quotientOrderPartialOrder hr
  ext c
  exact Quotient.inductionOn c h

/-- Characterization and universal factorization theorem for convex equivalence-relation
quotient orders on preorders and posets. -/
theorem convexEquivRelation_quotientOrder_factor
    {P : Type u} [Preorder P] (r : Setoid P) :
    IsOrderQuotientSetoid r ↔
      ∃ inst : PartialOrder (Quotient r),
        (∀ C₁ C₂ : Quotient r, @LE.le _ inst.toLE C₁ C₂ ↔ QuotientStepLe r C₁ C₂) ∧
        IsConvexEquivRelation r ∧
        (∃ π : @OrderHom P (Quotient r) _ inst.toPreorder,
          (∀ a : P, π a = Quotient.mk r a) ∧ Function.Surjective π) ∧
        (∀ {Q : Type v} [PartialOrder Q] (f : P →o Q),
          (∀ a b : P, r.r a b → f a = f b) →
          ∃! g : @OrderHom (Quotient r) Q inst.toPreorder _,
            ∀ a : P, g (Quotient.mk r a) = f a) := by
  constructor
  · intro hr
    refine ⟨quotientOrderPartialOrder hr, fun _ _ ↦ Iff.rfl,
      hr.2.isConvexEquivRelation,
      ⟨quotientOrderMk hr, fun _ ↦ rfl, quotientOrderMk_surjective hr⟩, ?_⟩
    intro Q _ f hf
    exact ⟨quotientOrderLift hr f hf, fun _ ↦ rfl, fun _ hg ↦ quotientOrderLift_unique hr hg⟩
  · rintro ⟨inst, hle, _, _, _⟩
    refine ⟨⟨fun C₁ C₂ C₃ h12 h23 ↦ ?_⟩, fun C₁ C₂ h12 h21 ↦ ?_⟩
    · exact (hle C₁ C₃).mp (inst.le_trans C₁ C₂ C₃ ((hle C₁ C₂).mpr h12) ((hle C₂ C₃).mpr h23))
    · exact inst.le_antisymm C₁ C₂ ((hle C₁ C₂).mpr h12) ((hle C₂ C₁).mpr h21)

/-! ### Section 4: Concrete Non-Vacuity & Sharpness Witnesses -/

/-- Three-element carrier (`≃ Fin 3`) endowed with the non-antisymmetric preorder having bottom
`0` and a two-cycle `1 ≤ 2 ≤ 1`. -/
@[ext]
structure TwoCycleFin3 where
  /-- Underlying element of `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Canonical bijection `TwoCycleFin3 ≃ Fin 3`. -/
def twoCycleFin3Equiv : TwoCycleFin3 ≃ Fin 3 where
  toFun := TwoCycleFin3.val
  invFun := TwoCycleFin3.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two-cycle preorder on `TwoCycleFin3`: `a ≤ b` iff `a.val = 0 ∨ b.val ≠ 0`. -/
instance instPreorderTwoCycleFin3 : Preorder TwoCycleFin3 where
  le a b := a.val = 0 ∨ b.val ≠ 0
  lt a b := (a.val = 0 ∨ b.val ≠ 0) ∧ ¬ (b.val = 0 ∨ a.val ≠ 0)
  le_refl a := by
    by_cases h : a.val = 0
    · exact Or.inl h
    · exact Or.inr h
  le_trans a b c hab hbc := by
    rcases hab with ha | hb
    · exact Or.inl ha
    · rcases hbc with hb0 | hc
      · exact False.elim (hb hb0)
      · exact Or.inr hc
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Preorder join operation on `TwoCycleFin3`. -/
@[expose] def twoCycleSup (a b : TwoCycleFin3) : TwoCycleFin3 :=
  if a.val = 0 then b else a

/-- Preorder meet operation on `TwoCycleFin3`. -/
@[expose] def twoCycleInf (a b : TwoCycleFin3) : TwoCycleFin3 :=
  if a.val = 0 then ⟨0⟩ else b

/-- Preorder Heyting implication operation on `TwoCycleFin3`. -/
@[expose] def twoCycleHImp (a b : TwoCycleFin3) : TwoCycleFin3 :=
  if a.val = 0 then ⟨1⟩ else b

private theorem twoCycleSup_isLUB (a b : TwoCycleFin3) :
    IsLUB {a, b} (twoCycleSup a b) := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · rcases hx with rfl | rfl
    · change a = 0 ∨ (twoCycleSup ⟨a⟩ ⟨b⟩).val ≠ 0
      fin_cases a <;> fin_cases b <;> simp [twoCycleSup]
    · change b = 0 ∨ (twoCycleSup ⟨a⟩ ⟨b⟩).val ≠ 0
      fin_cases a <;> fin_cases b <;> simp [twoCycleSup]
  · rcases c with ⟨c⟩
    have ha : a = 0 ∨ c ≠ 0 := hc (by simp)
    have hb : b = 0 ∨ c ≠ 0 := hc (by simp)
    change (twoCycleSup ⟨a⟩ ⟨b⟩).val = 0 ∨ c ≠ 0
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [twoCycleSup]

private theorem twoCycleInf_isGLB (a b : TwoCycleFin3) :
    IsGLB {a, b} (twoCycleInf a b) := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · rcases hx with rfl | rfl
    · change (twoCycleInf ⟨a⟩ ⟨b⟩).val = 0 ∨ a ≠ 0
      fin_cases a <;> fin_cases b <;> simp [twoCycleInf]
    · change (twoCycleInf ⟨a⟩ ⟨b⟩).val = 0 ∨ b ≠ 0
      fin_cases a <;> fin_cases b <;> simp [twoCycleInf]
  · rcases c with ⟨c⟩
    have ha : c = 0 ∨ a ≠ 0 := hc (by simp)
    have hb : c = 0 ∨ b ≠ 0 := hc (by simp)
    change c = 0 ∨ (twoCycleInf ⟨a⟩ ⟨b⟩).val ≠ 0
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [twoCycleInf]

private theorem twoCycleHImp_adj (a b c : TwoCycleFin3) :
    twoCycleInf a b ≤ c ↔ a ≤ twoCycleHImp b c := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  change ((twoCycleInf ⟨a⟩ ⟨b⟩).val = 0 ∨ c ≠ 0) ↔ (a = 0 ∨ (twoCycleHImp ⟨b⟩ ⟨c⟩).val ≠ 0)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [twoCycleInf, twoCycleHImp]

/-- Concrete non-vacuity witness on `TwoCycleFin3` (`≃ Fin 3`) for
`antisymmetrization_leftAdjoint_latticeLift` and preorder residuation: `1` and `2` collapse to
the same class distinct from `0`, yielding a nontrivial two-element `HeytingAlgebra`. -/
theorem twoCycleFin3_antisymmetrization_heyting_witness :
    (⟨1⟩ : TwoCycleFin3) ≠ ⟨2⟩ ∧
    toAntisymmetrization (· ≤ ·) (⟨1⟩ : TwoCycleFin3) =
      toAntisymmetrization (· ≤ ·) (⟨2⟩ : TwoCycleFin3) ∧
    toAntisymmetrization (· ≤ ·) (⟨0⟩ : TwoCycleFin3) ≠
      toAntisymmetrization (· ≤ ·) (⟨1⟩ : TwoCycleFin3) ∧
    IsPreorderRightResidual twoCycleInf (fun z y ↦ twoCycleHImp y z) ∧
    IsPreorderLeftResidual twoCycleInf twoCycleHImp ∧
    ∃ instH : HeytingAlgebra (Antisymmetrization TwoCycleFin3 (· ≤ ·)),
      @Bot.bot _ instH.toBot ≠ @Top.top _ instH.toTop := by
  have hbot : IsLeast Set.univ (⟨0⟩ : TwoCycleFin3) := ⟨Set.mem_univ _, fun _ _ ↦ Or.inl rfl⟩
  have htop : IsGreatest Set.univ (⟨1⟩ : TwoCycleFin3) :=
    ⟨Set.mem_univ _, fun _ _ ↦ Or.inr (by decide)⟩
  have h01 : toAntisymmetrization (· ≤ ·) (⟨0⟩ : TwoCycleFin3) ≠
      toAntisymmetrization (· ≤ ·) (⟨1⟩ : TwoCycleFin3) := fun h ↦ by
    have hle : (⟨1⟩ : TwoCycleFin3) ≤ ⟨0⟩ := (Quotient.exact h).2
    rcases hle with h1 | h0
    · exact (by decide : (1 : Fin 3) ≠ 0) h1
    · exact h0 rfl
  have h12 : toAntisymmetrization (· ≤ ·) (⟨1⟩ : TwoCycleFin3) =
      toAntisymmetrization (· ≤ ·) (⟨2⟩ : TwoCycleFin3) :=
    Quotient.sound ⟨Or.inr (by decide), Or.inr (by decide)⟩
  have hmul : Monotone (fun p : TwoCycleFin3 × TwoCycleFin3 ↦ twoCycleInf p.1 p.2) :=
    inf_monotone_of_isGLB twoCycleInf_isGLB
  have hright : IsPreorderRightResidual twoCycleInf (fun z y ↦ twoCycleHImp y z) :=
    ⟨hmul, fun x y z ↦ twoCycleHImp_adj x y z⟩
  have hleft : IsPreorderLeftResidual twoCycleInf twoCycleHImp := by
    refine ⟨hmul, fun x y z ↦ ?_⟩
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    change ((twoCycleInf ⟨x⟩ ⟨y⟩).val = 0 ∨ z ≠ 0) ↔ (y = 0 ∨ (twoCycleHImp ⟨x⟩ ⟨z⟩).val ≠ 0)
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [twoCycleInf, twoCycleHImp]
  have hlift := antisymmetrization_leftAdjoint_latticeLift.{0, 0}
    twoCycleSup twoCycleInf twoCycleSup_isLUB twoCycleInf_isGLB
  rcases hlift.2.2.2.2 ⟨0⟩ ⟨1⟩ twoCycleHImp hbot htop twoCycleHImp_adj with
    ⟨instH, _, hbotEq, htopEq, _⟩
  refine ⟨by decide, h12, h01, hright, hleft, instH, ?_⟩
  rw [hbotEq, htopEq]
  exact h01

/-- Concrete nontrivial witness on `Fin 2 × Fin 2` for `IsOrderQuotientSetoid` and
`convexEquivRelation_quotientOrder_factor`, using the first-coordinate projection kernel. -/
theorem prodFin2_projection_quotientOrder_witness :
    let r : Setoid (Fin 2 × Fin 2) := Setoid.ker (OrderHom.fst : Fin 2 × Fin 2 →o Fin 2)
    IsOrderQuotientSetoid r ∧
    IsConvexEquivRelation r ∧
    Quotient.mk r ((0 : Fin 2), (0 : Fin 2)) = Quotient.mk r (0, 1) ∧
    Quotient.mk r ((0 : Fin 2), (0 : Fin 2)) ≠ Quotient.mk r (1, 0) ∧
    ∃ inst : PartialOrder (Quotient r),
      ∃! g : @OrderHom (Quotient r) (Fin 2) inst.toPreorder _,
        ∀ p : Fin 2 × Fin 2, g (Quotient.mk r p) = p.1 := by
  let r : Setoid (Fin 2 × Fin 2) := Setoid.ker (OrderHom.fst : Fin 2 × Fin 2 →o Fin 2)
  have hlift : ∀ a b : Fin 2 × Fin 2, a.1 ≤ b.1 →
      ∃ a' b' : Fin 2 × Fin 2, a'.1 = a.1 ∧ b'.1 = b.1 ∧ a' ≤ b' :=
    fun a b hab ↦ ⟨(a.1, 0), (b.1, 0), rfl, rfl, ⟨hab, le_rfl⟩⟩
  have hr : IsOrderQuotientSetoid r :=
    orderHom_ker_isOrderQuotientSetoid_of_lifts_le OrderHom.fst hlift
  rcases (convexEquivRelation_quotientOrder_factor r).mp hr with
    ⟨inst, _, hconv, _, hfac⟩
  have heq : Quotient.mk r ((0 : Fin 2), (0 : Fin 2)) = Quotient.mk r (0, 1) :=
    Quotient.sound rfl
  have hne : Quotient.mk r ((0 : Fin 2), (0 : Fin 2)) ≠ Quotient.mk r (1, 0) :=
    fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Quotient.exact h)
  exact ⟨hr, hconv, heq, hne, inst, hfac OrderHom.fst (fun _ _ h ↦ h)⟩

/-- Four-element poset carrier (`≃ Fin 4`) with comparable pairs `0 < 3` and `2 < 1`, separating
`IsConvexEquivRelation` from `IsQuotientOrderAntisymm`. -/
@[ext]
structure Fin4CrossedPoset where
  /-- Underlying element of `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical bijection `Fin4CrossedPoset ≃ Fin 4`. -/
def fin4CrossedPosetEquiv : Fin4CrossedPoset ≃ Fin 4 where
  toFun := Fin4CrossedPoset.val
  invFun := Fin4CrossedPoset.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partial order on `Fin4CrossedPoset` with strict comparisons `0 < 3` and `2 < 1`. -/
instance instPartialOrderFin4CrossedPoset : PartialOrder Fin4CrossedPoset where
  le a b := a.val = b.val ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 1)
  lt a b := (a.val = 0 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 1)
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ hab hba
    apply Fin4CrossedPoset.ext
    fin_cases a <;> fin_cases b <;> simp_all
  lt_iff_le_not_ge := by
    rintro ⟨a⟩ ⟨b⟩
    fin_cases a <;> fin_cases b <;> simp

/-- Sharpness counterexample on `Fin4CrossedPoset` (`≃ Fin 4`): the equivalence relation with
classes `{0, 1}` and `{2, 3}` is convex but does not satisfy `IsQuotientOrderAntisymm`. -/
theorem fin4_convex_not_quotientOrderAntisymm_counterexample :
    ∃ r : Setoid Fin4CrossedPoset,
      IsConvexEquivRelation r ∧ ¬ IsQuotientOrderAntisymm r := by
  let r : Setoid Fin4CrossedPoset := Setoid.ker (fun x : Fin4CrossedPoset ↦ x.val.val / 2)
  refine ⟨r, ?_, ?_⟩
  · rw [isConvexEquivRelation_iff]
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ hxz hxy hyz
    change x.val / 2 = z.val / 2 at hxz
    change x = y ∨ (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = 1) at hxy
    change y = z ∨ (y = 0 ∧ z = 3) ∨ (y = 2 ∧ z = 1) at hyz
    change x.val / 2 = y.val / 2
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
  · intro hanti
    have h03 : r.r ⟨0⟩ ⟨3⟩ := isQuotientOrderAntisymm_iff.mp hanti ⟨0⟩ ⟨1⟩ ⟨3⟩ ⟨2⟩
      (rfl : (0 : Fin 4).val / 2 = (1 : Fin 4).val / 2)
      (rfl : (3 : Fin 4).val / 2 = (2 : Fin 4).val / 2)
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))
    exact (by decide : (0 : Fin 4).val / 2 ≠ (3 : Fin 4).val / 2) h03

/-- Four-element poset carrier (`≃ Fin 4`) with comparable pairs `0 < 1` and `2 < 3`, separating
`IsConvexEquivRelation ∧ IsQuotientOrderAntisymm` from `IsTrans (Quotient r) (QuotientStepLe r)`. -/
@[ext]
structure Fin4DisjointPoset where
  /-- Underlying element of `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical bijection `Fin4DisjointPoset ≃ Fin 4`. -/
def fin4DisjointPosetEquiv : Fin4DisjointPoset ≃ Fin 4 where
  toFun := Fin4DisjointPoset.val
  invFun := Fin4DisjointPoset.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partial order on `Fin4DisjointPoset` with strict comparisons `0 < 1` and `2 < 3`. -/
instance instPartialOrderFin4DisjointPoset : PartialOrder Fin4DisjointPoset where
  le a b := a.val = b.val ∨ (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3)
  lt a b := (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3)
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ hab hba
    apply Fin4DisjointPoset.ext
    fin_cases a <;> fin_cases b <;> simp_all
  lt_iff_le_not_ge := by
    rintro ⟨a⟩ ⟨b⟩
    fin_cases a <;> fin_cases b <;> simp

private def fin4ThreeClasses (x : Fin4DisjointPoset) : Fin 3 :=
  if x.val = 0 then 0 else if x.val = 3 then 2 else 1

/-- Sharpness counterexample on `Fin4DisjointPoset` (`≃ Fin 4`): the equivalence relation with
classes `{0}`, `{1, 2}`, `{3}` is convex and quotient-order antisymmetric, yet `QuotientStepLe r`
fails to be transitive. -/
theorem fin4_antisymm_not_transitive_counterexample :
    ∃ r : Setoid Fin4DisjointPoset,
      IsConvexEquivRelation r ∧
      IsQuotientOrderAntisymm r ∧
      ¬ IsTrans (Quotient r) (QuotientStepLe r) ∧
      ¬ IsOrderQuotientSetoid r := by
  let r : Setoid Fin4DisjointPoset := Setoid.ker fin4ThreeClasses
  have hanti : IsQuotientOrderAntisymm r := by
    rw [isQuotientOrderAntisymm_iff]
    rintro ⟨x₁⟩ ⟨y₁⟩ ⟨x₂⟩ ⟨y₂⟩ h₁ h₂ hx12 hy21
    change fin4ThreeClasses ⟨x₁⟩ = fin4ThreeClasses ⟨y₁⟩ at h₁
    change fin4ThreeClasses ⟨x₂⟩ = fin4ThreeClasses ⟨y₂⟩ at h₂
    change x₁ = x₂ ∨ (x₁ = 0 ∧ x₂ = 1) ∨ (x₁ = 2 ∧ x₂ = 3) at hx12
    change y₂ = y₁ ∨ (y₂ = 0 ∧ y₁ = 1) ∨ (y₂ = 2 ∧ y₁ = 3) at hy21
    change fin4ThreeClasses ⟨x₁⟩ = fin4ThreeClasses ⟨x₂⟩
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
      simp_all [fin4ThreeClasses]
  have hnottrans : ¬ IsTrans (Quotient r) (QuotientStepLe r) := by
    intro htrans
    have h01 : QuotientStepLe r (Quotient.mk r ⟨0⟩) (Quotient.mk r ⟨1⟩) :=
      ⟨⟨0⟩, ⟨1⟩, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have h13 : QuotientStepLe r (Quotient.mk r ⟨1⟩) (Quotient.mk r ⟨3⟩) :=
      ⟨⟨2⟩, ⟨3⟩, Quotient.sound (rfl : fin4ThreeClasses ⟨2⟩ = fin4ThreeClasses ⟨1⟩),
        rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    rcases (quotientStepLe_mk_iff r ⟨0⟩ ⟨3⟩).mp (htrans.trans _ _ _ h01 h13) with
      ⟨⟨x'⟩, ⟨z'⟩, hx', hz', hle⟩
    change fin4ThreeClasses ⟨0⟩ = fin4ThreeClasses ⟨x'⟩ at hx'
    change fin4ThreeClasses ⟨3⟩ = fin4ThreeClasses ⟨z'⟩ at hz'
    change x' = z' ∨ (x' = 0 ∧ z' = 1) ∨ (x' = 2 ∧ z' = 3) at hle
    fin_cases x' <;> fin_cases z' <;> simp_all [fin4ThreeClasses]
  exact ⟨r, hanti.isConvexEquivRelation, hanti, hnottrans, fun h ↦ hnottrans h.1⟩

end

end Order.MacNeilleHausdorffScattered
