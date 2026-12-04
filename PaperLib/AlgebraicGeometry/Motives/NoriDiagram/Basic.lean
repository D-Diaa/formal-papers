module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict

/-!
# Nori's Diagram Endomorphism Algebras, Finiteness, and Comodule Corestriction

For any quiver `V` and representation `T : Prefunctor V (SemimoduleCat R)` (or `ModuleCat R`) over a
commutative semiring or commutative ring `R`, this file constructs Nori's diagram endomorphism
subalgebra, proves its contravariant restriction functoriality and two-sided Noetherian finiteness,
and establishes the `R`-linear and exact structure of comodule corestriction on
`TauCeti.FGComoduleCat`.

## Main declarations

* `PaperLib.CategoryTheory.semimoduleDiagramEndSubalgebra`,
  `PaperLib.CategoryTheory.diagramEndSubalgebra`: the `R`-subalgebra of
  `∀ v : V, Module.End R (T.obj v)` consisting of vertex endomorphism families commuting with
  every arrow of `T`.
* `PaperLib.CategoryTheory.diagramEndEvalAlgHom`: the vertex evaluation `R`-algebra homomorphism
  `diagramEndSubalgebra R T →ₐ[R] Module.End R (T.obj v)`.
* `PaperLib.CategoryTheory.diagramEndRestrictAlgHom`: contravariant restriction along a quiver
  prefunctor `Φ : Prefunctor V₁ V₂`, with `diagramEndRestrictAlgHom_id` and
  `diagramEndRestrictAlgHom_comp`.
* `PaperLib.CategoryTheory.instModuleFiniteDiagramEndSubalgebra`,
  `PaperLib.CategoryTheory.moduleFinite_diagramEndSubalgebra_of_projective`,
  `PaperLib.CategoryTheory.instIsNoetherianRingDiagramEndSubalgebra`,
  `PaperLib.CategoryTheory.instIsNoetherianRingMulOppositeDiagramEndSubalgebra`: module finiteness
  and left and right Noetherianity of `diagramEndSubalgebra R T` over a Noetherian commutative
  ring.
* `PaperLib.CategoryTheory.instLinearComoduleCat`,
  `PaperLib.CategoryTheory.instLinearFGComoduleCat`,
  `PaperLib.CategoryTheory.instAdditiveCorestrictFGComoduleCat`,
  `PaperLib.CategoryTheory.instLinearCorestrictFGComoduleCat`,
  `PaperLib.CategoryTheory.forget₂_moduleCat_corestrict`,
  `PaperLib.CategoryTheory.instPreservesFiniteLimitsCorestrictFGComoduleCat`,
  `PaperLib.CategoryTheory.instPreservesFiniteColimitsCorestrictFGComoduleCat`: `R`-linear and
  exact structure of `TauCeti.FGComoduleCat.corestrict`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace PaperLib.CategoryTheory

universe u v v₁ v₂ v₃ w z

/-! ### Diagram Endomorphism Algebras over Commutative Semirings and Rings -/

section SemimoduleDiagram

variable (R : Type u) [CommSemiring R] {V : Type v} [Quiver V]

/-- The diagram endomorphism `R`-subalgebra of `∀ v : V, Module.End R (T.obj v)` attached to a
quiver representation `T : Prefunctor V (SemimoduleCat R)` over a commutative semiring `R`,
consisting of vertex endomorphism families that commute with every arrow of `V`. -/
def semimoduleDiagramEndSubalgebra (T : Prefunctor V (SemimoduleCat.{z} R)) :
    Subalgebra R (∀ v : V, Module.End R (T.obj v)) where
  carrier := {η | ∀ ⦃u v : V⦄ (e : u ⟶ v), (T.map e).hom.comp (η u) = (η v).comp (T.map e).hom}
  mul_mem' {η₁ η₂} h₁ h₂ u v e := by
    change (T.map e).hom.comp ((η₁ u).comp (η₂ u)) = ((η₁ v).comp (η₂ v)).comp (T.map e).hom
    rw [← LinearMap.comp_assoc, h₁ e, LinearMap.comp_assoc, h₂ e, LinearMap.comp_assoc]
  one_mem' _ _ _ := by ext; simp
  add_mem' {η₁ η₂} h₁ h₂ u v e := by
    change (T.map e).hom.comp (η₁ u + η₂ u) = (η₁ v + η₂ v).comp (T.map e).hom
    rw [LinearMap.comp_add, LinearMap.add_comp, h₁ e, h₂ e]
  zero_mem' _ _ _ := by ext; simp
  algebraMap_mem' r u v e := by ext; simp

/-- Defining carrier set of `semimoduleDiagramEndSubalgebra`. -/
theorem semimoduleDiagramEndSubalgebra_def (T : Prefunctor V (SemimoduleCat.{z} R)) :
    (semimoduleDiagramEndSubalgebra R T : Set (∀ v : V, Module.End R (T.obj v))) =
      {η | ∀ ⦃u v : V⦄ (e : u ⟶ v), (T.map e).hom.comp (η u) = (η v).comp (T.map e).hom} :=
  (rfl)

variable {R} in
@[grind =]
theorem mem_semimoduleDiagramEndSubalgebra_iff {T : Prefunctor V (SemimoduleCat.{z} R)}
    {η : ∀ v : V, Module.End R (T.obj v)} :
    η ∈ semimoduleDiagramEndSubalgebra R T ↔
      ∀ ⦃u v : V⦄ (e : u ⟶ v), (T.map e).hom.comp (η u) = (η v).comp (T.map e).hom :=
  Iff.rfl

end SemimoduleDiagram

section DiagramEndAlgebra

variable (R : Type u) [CommRing R] {V : Type v} [Quiver V]

/-- The diagram endomorphism `R`-subalgebra `E_R(D, T)` of `∀ v : V, Module.End R (T.obj v)`
attached to a quiver representation `T : Prefunctor V (ModuleCat R)` over a commutative ring `R`,
consisting of families `η` of `R`-linear endomorphisms commuting with every arrow of `V`. -/
def diagramEndSubalgebra (T : Prefunctor V (ModuleCat.{z} R)) :
    Subalgebra R (∀ v : V, Module.End R (T.obj v)) where
  carrier := {η | ∀ ⦃u v : V⦄ (e : u ⟶ v), (T.map e).hom.comp (η u) = (η v).comp (T.map e).hom}
  mul_mem' {η₁ η₂} h₁ h₂ u v e := by
    change (T.map e).hom.comp ((η₁ u).comp (η₂ u)) = ((η₁ v).comp (η₂ v)).comp (T.map e).hom
    rw [← LinearMap.comp_assoc, h₁ e, LinearMap.comp_assoc, h₂ e, LinearMap.comp_assoc]
  one_mem' _ _ _ := by ext; simp
  add_mem' {η₁ η₂} h₁ h₂ u v e := by
    change (T.map e).hom.comp (η₁ u + η₂ u) = (η₁ v + η₂ v).comp (T.map e).hom
    rw [LinearMap.comp_add, LinearMap.add_comp, h₁ e, h₂ e]
  zero_mem' _ _ _ := by ext; simp
  algebraMap_mem' r u v e := by ext; simp

/-- Defining carrier set of `diagramEndSubalgebra`. -/
theorem diagramEndSubalgebra_def (T : Prefunctor V (ModuleCat.{z} R)) :
    (diagramEndSubalgebra R T : Set (∀ v : V, Module.End R (T.obj v))) =
      {η | ∀ ⦃u v : V⦄ (e : u ⟶ v), (T.map e).hom.comp (η u) = (η v).comp (T.map e).hom} :=
  (rfl)

variable {R} in
@[grind =]
theorem mem_diagramEndSubalgebra_iff {T : Prefunctor V (ModuleCat.{z} R)}
    {η : ∀ v : V, Module.End R (T.obj v)} :
    η ∈ diagramEndSubalgebra R T ↔
      ∀ ⦃u v : V⦄ (e : u ⟶ v), (T.map e).hom.comp (η u) = (η v).comp (T.map e).hom :=
  Iff.rfl

/-- Evaluation at a vertex `v : V` as an `R`-algebra homomorphism out of
`diagramEndSubalgebra R T`. -/
def diagramEndEvalAlgHom (T : Prefunctor V (ModuleCat.{z} R)) (v : V) :
    diagramEndSubalgebra R T →ₐ[R] Module.End R (T.obj v) :=
  (Pi.evalAlgHom R (fun u : V ↦ Module.End R (T.obj u)) v).comp
    (diagramEndSubalgebra R T).val

/-- Explicit definition of `diagramEndEvalAlgHom`. -/
theorem diagramEndEvalAlgHom_def (T : Prefunctor V (ModuleCat.{z} R)) (v : V) :
    diagramEndEvalAlgHom R T v =
      (Pi.evalAlgHom R (fun u : V ↦ Module.End R (T.obj u)) v).comp
        (diagramEndSubalgebra R T).val :=
  (rfl)

@[simp, grind =]
theorem diagramEndEvalAlgHom_apply (T : Prefunctor V (ModuleCat.{z} R)) (v : V)
    (η : diagramEndSubalgebra R T) :
    diagramEndEvalAlgHom R T v η = η.1 v :=
  (rfl)

variable {R} in
/-- Every element of `diagramEndSubalgebra R T` intertwines the linear map attached to an arrow
`e : u ⟶ v`. -/
theorem diagramEndEvalAlgHom_commute {T : Prefunctor V (ModuleCat.{z} R)}
    (η : diagramEndSubalgebra R T) {u v : V} (e : u ⟶ v) :
    (T.map e).hom.comp (diagramEndEvalAlgHom R T u η) =
      (diagramEndEvalAlgHom R T v η).comp (T.map e).hom :=
  η.2 e

end DiagramEndAlgebra

/-! ### Contravariant Restriction Along Quiver Prefunctors -/

section Restriction

variable (R : Type u) [CommRing R]
variable {V₁ : Type v₁} [Quiver V₁] {V₂ : Type v₂} [Quiver V₂] {V₃ : Type v₃} [Quiver V₃]

/-- Precomposition with a morphism of quivers `Φ : Prefunctor V₁ V₂` induces a contravariant
`R`-algebra homomorphism `diagramEndSubalgebra R T →ₐ[R] diagramEndSubalgebra R (Φ ⋙q T)`. -/
def diagramEndRestrictAlgHom (T : Prefunctor V₂ (ModuleCat.{z} R)) (Φ : Prefunctor V₁ V₂) :
    diagramEndSubalgebra R T →ₐ[R] diagramEndSubalgebra R (Φ ⋙q T) where
  toFun η := ⟨fun v ↦ η.1 (Φ.obj v), fun _ _ e ↦ η.2 (Φ.map e)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Explicit component formula for `diagramEndRestrictAlgHom`. -/
theorem diagramEndRestrictAlgHom_def (T : Prefunctor V₂ (ModuleCat.{z} R)) (Φ : Prefunctor V₁ V₂)
    (η : diagramEndSubalgebra R T) :
    (diagramEndRestrictAlgHom R T Φ η : ∀ v : V₁, Module.End R ((Φ ⋙q T).obj v)) =
      fun v ↦ η.1 (Φ.obj v) :=
  (rfl)

@[simp, grind =]
theorem diagramEndRestrictAlgHom_apply (T : Prefunctor V₂ (ModuleCat.{z} R))
    (Φ : Prefunctor V₁ V₂) (η : diagramEndSubalgebra R T) (v : V₁) :
    (diagramEndRestrictAlgHom R T Φ η).1 v = η.1 (Φ.obj v) :=
  (rfl)

/-- Restricting `diagramEndSubalgebra` along the identity prefunctor is the identity `R`-algebra
homomorphism. -/
@[simp]
theorem diagramEndRestrictAlgHom_id (T : Prefunctor V₁ (ModuleCat.{z} R)) :
    diagramEndRestrictAlgHom R T (Prefunctor.id V₁) = AlgHom.id R (diagramEndSubalgebra R T) := by
  ext η v m
  rfl

/-- Restricting `diagramEndSubalgebra` along a composite of prefunctors reverses composition order:
`res_{Φ ⋙q Ψ} = res_Φ ∘ res_Ψ`. -/
@[simp]
theorem diagramEndRestrictAlgHom_comp (T : Prefunctor V₃ (ModuleCat.{z} R))
    (Φ : Prefunctor V₁ V₂) (Ψ : Prefunctor V₂ V₃) :
    diagramEndRestrictAlgHom R T (Φ ⋙q Ψ) =
      (diagramEndRestrictAlgHom R (Ψ ⋙q T) Φ).comp (diagramEndRestrictAlgHom R T Ψ) := by
  ext η v m
  rfl

end Restriction

/-! ### Module Finiteness and Left/Right Noetherianity over Noetherian Rings -/

section NoetherianFiniteness

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {V : Type v} [Quiver V] [Finite V]

/-- Over a Noetherian commutative ring `R`, if `V` is finite and each vertex endomorphism module
`Module.End R (T.obj v)` is finitely generated over `R`, then `diagramEndSubalgebra R T` is a
finitely generated `R`-module. -/
instance instModuleFiniteDiagramEndSubalgebra (T : Prefunctor V (ModuleCat.{z} R))
    [∀ v : V, Module.Finite R (Module.End R (T.obj v))] :
    Module.Finite R (diagramEndSubalgebra R T) := by
  have : Module.Finite R (∀ v : V, Module.End R (T.obj v)) := inferInstance
  have : IsNoetherian R (∀ v : V, Module.End R (T.obj v)) := inferInstance
  exact inferInstanceAs (Module.Finite R (diagramEndSubalgebra R T).toSubmodule)

/-- When each fiber `T.obj v` is finitely generated and projective over a Noetherian commutative
ring `R` on a finite vertex set `V`, `diagramEndSubalgebra R T` is finitely generated as an
`R`-module. -/
theorem moduleFinite_diagramEndSubalgebra_of_projective (T : Prefunctor V (ModuleCat.{z} R))
    [∀ v : V, Module.Finite R (T.obj v)] [∀ v : V, Module.Projective R (T.obj v)] :
    Module.Finite R (diagramEndSubalgebra R T) := by
  have _ (v : V) : Module.Finite R (Module.End R (T.obj v)) :=
    Module.Finite.equiv (dualTensorHomEquiv R (T.obj v) (T.obj v))
  exact inferInstance

/-- Under the Noetherian finiteness hypotheses, `diagramEndSubalgebra R T` is a left Noetherian
ring. -/
instance instIsNoetherianRingDiagramEndSubalgebra (T : Prefunctor V (ModuleCat.{z} R))
    [∀ v : V, Module.Finite R (Module.End R (T.obj v))] :
    IsNoetherianRing (diagramEndSubalgebra R T) :=
  IsNoetherianRing.of_finite R (diagramEndSubalgebra R T)

/-- Under the Noetherian finiteness hypotheses, `diagramEndSubalgebra R T` is also a right
Noetherian ring (`IsNoetherianRing (diagramEndSubalgebra R T)ᵐᵒᵖ`). -/
instance instIsNoetherianRingMulOppositeDiagramEndSubalgebra
    (T : Prefunctor V (ModuleCat.{z} R))
    [∀ v : V, Module.Finite R (Module.End R (T.obj v))] :
    IsNoetherianRing (diagramEndSubalgebra R T)ᵐᵒᵖ := by
  have : Module.Finite R (diagramEndSubalgebra R T)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  exact IsNoetherianRing.of_finite R (diagramEndSubalgebra R T)ᵐᵒᵖ

end NoetherianFiniteness

/-! ### Exact and Linear Structure of Comodule Corestriction -/

section CorestrictExactLinear

variable {R : Type u} [CommRing R] {C : Type v} {D : Type w}
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- Right comodules over an `R`-coalgebra form an `R`-linear category. -/
scoped instance instLinearComoduleCat : CategoryTheory.Linear R (ComoduleCat.{u, v, z} R C) where
  homModule := ComoduleCat.homModule R C
  smul_comp _ _ _ _ _ _ := Comodule.Hom.toLinearMap_injective (by simp)
  comp_smul _ _ _ _ _ _ := Comodule.Hom.toLinearMap_injective (by simp)

/-- Finitely generated right comodules over an `R`-coalgebra form an `R`-linear category. -/
scoped instance instLinearFGComoduleCat : CategoryTheory.Linear R (FGComoduleCat.{u, v, z} R C) :=
  CategoryTheory.Linear.fullSubcategory (ComoduleCat.isFG R C)

/-- Corestriction of finitely generated comodules along a coalgebra morphism is additive. -/
scoped instance instAdditiveCorestrictFGComoduleCat (f : C →ₗc[R] D) :
    (FGComoduleCat.corestrict.{u, v, w, z} f).Additive where
  map_add := rfl

/-- Corestriction of finitely generated comodules along a coalgebra morphism is `R`-linear. -/
scoped instance instLinearCorestrictFGComoduleCat (f : C →ₗc[R] D) :
    (FGComoduleCat.corestrict.{u, v, w, z} f).Linear R where
  map_smul _ _ := rfl

/-- Corestriction of finitely generated comodules commutes strictly with the forgetful fiber
functor to `ModuleCat R`. -/
theorem forget₂_moduleCat_corestrict (f : C →ₗc[R] D) :
    FGComoduleCat.corestrict.{u, v, w, z} f ⋙
        forget₂ (FGComoduleCat.{u, w, z} R D) (ModuleCat.{z} R) =
      forget₂ (FGComoduleCat.{u, v, z} R C) (ModuleCat.{z} R) :=
  (rfl)

private theorem reflectsIsomorphisms_forget₂_fgComoduleCat :
    (forget₂ (FGComoduleCat.{u, w, z} R D) (ModuleCat.{z} R)).ReflectsIsomorphisms := by
  let G := forget₂ (FGComoduleCat.{u, w, z} R D) (ModuleCat.{z} R)
  have : (G ⋙ forget (ModuleCat.{z} R)).ReflectsIsomorphisms :=
    inferInstanceAs ((FGComoduleCat.incl (R := R) (C := D) ⋙
      forget (ComoduleCat.{u, w, z} R D)).ReflectsIsomorphisms)
  exact CategoryTheory.reflectsIsomorphisms_of_comp G (forget (ModuleCat.{z} R))

/-- Over a Noetherian commutative ring and flat coalgebras, corestriction of finitely generated
comodules preserves all finite limits. -/
noncomputable scoped instance instPreservesFiniteLimitsCorestrictFGComoduleCat
    [IsNoetherianRing R] [Module.Flat R C] [Module.Flat R D] (f : C →ₗc[R] D) :
    PreservesFiniteLimits (FGComoduleCat.corestrict.{u, v, w, z} f) := by
  let G := forget₂ (FGComoduleCat.{u, w, z} R D) (ModuleCat.{z} R)
  have := reflectsIsomorphisms_forget₂_fgComoduleCat (R := R) (D := D)
  have : PreservesFiniteLimits (FGComoduleCat.corestrict.{u, v, w, z} f ⋙ G) :=
    inferInstanceAs
      (PreservesFiniteLimits (forget₂ (FGComoduleCat.{u, v, z} R C) (ModuleCat.{z} R)))
  exact preservesFiniteLimits_of_reflects_of_preserves
    (FGComoduleCat.corestrict.{u, v, w, z} f) G

/-- Over a Noetherian commutative ring and flat target coalgebra, corestriction of finitely
generated comodules preserves all finite colimits. -/
noncomputable scoped instance instPreservesFiniteColimitsCorestrictFGComoduleCat
    [IsNoetherianRing R] [Module.Flat R D] (f : C →ₗc[R] D) :
    PreservesFiniteColimits (FGComoduleCat.corestrict.{u, v, w, z} f) := by
  let G := forget₂ (FGComoduleCat.{u, w, z} R D) (ModuleCat.{z} R)
  have := reflectsIsomorphisms_forget₂_fgComoduleCat (R := R) (D := D)
  have : ReflectsFiniteColimits G :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have : PreservesFiniteColimits (FGComoduleCat.corestrict.{u, v, w, z} f ⋙ G) :=
    inferInstanceAs
      (PreservesFiniteColimits (forget₂ (FGComoduleCat.{u, v, z} R C) (ModuleCat.{z} R)))
  exact preservesFiniteColimits_of_reflects_of_preserves
    (FGComoduleCat.corestrict.{u, v, w, z} f) G

end CorestrictExactLinear

end PaperLib.CategoryTheory
