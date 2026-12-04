module

public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor

/-!
# Degree-Zero Algebra of an `ℕ`-Graded Commutative `𝒪_X`-Algebra

Let `X` be a scheme and let `A` be a commutative monoid object in `GradedObject ℕ X.Modules`, i.e.
an `ℕ`-graded commutative `𝒪_X`-algebra. Its degree-zero component `A.X 0` inherits a canonical
commutative `𝒪_X`-algebra structure `A.degreeZeroAlgebra` from the unit `𝒪_X ⟶ A.X 0` and the
homogeneous multiplication `A.X 0 ⊗ A.X 0 ⟶ A.X 0`. On sections over any open `U ⊆ X`, inclusion
into the degree-zero summand identifies `Γ(A.degreeZeroAlgebra.X, U)` as a `Γ(X, U)`-algebra with
the degree-zero subalgebra `A.gradedSectionsGrading U 0` of `⨁ n, Γ(A.X n, U)`, compatibly with
open restriction and with graded algebra morphisms.

## Main declarations

* `CategoryTheory.CommMon.degreeZeroAlgebra`, `CategoryTheory.CommMon.degreeZeroAlgebraMap`,
  `CategoryTheory.CommMon.degreeZeroAlgebraFunctor`,
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.degreeZeroAlgebra`: extraction of the
  degree-zero commutative `𝒪_X`-algebra and its covariant functors on graded algebras and graded
  quasi-coherent algebras.
* `CategoryTheory.CommMon.degreeZeroSectionsAlgEquiv`: canonical `Γ(X, U)`-algebra equivalence
  `Γ(A.degreeZeroAlgebra.X, U) ≃ₐ[Γ(X, U)] A.gradedSectionsGrading U 0`, together with restriction
  and morphism naturality (`CategoryTheory.CommMon.degreeZeroSectionsAlgEquiv_restrictSections`,
  `CategoryTheory.CommMon.degreeZeroSectionsAlgEquiv_sectionsAlgHom`).
-/

public section

open CategoryTheory MonObj DirectSum

universe u

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry

noncomputable section DegreeZeroAlgebra

variable {X : Scheme.{u}}

/-- The **degree-zero commutative `𝒪_X`-algebra** `A_0` of an `ℕ`-graded commutative
`𝒪_X`-algebra `A`, with underlying `𝒪_X`-module `A.X 0`, unit `A.toMon.one`, and multiplication
`A.toMon.mul 0 0`. -/
@[expose]
def degreeZeroAlgebra (A : CommMon (GradedObject ℕ X.Modules)) : CommMon X.Modules :=
  let m : MonObj (A.X 0) :=
    { one := A.toMon.one
      mul := A.toMon.mul 0 0
      one_mul := (A.toMon.one_mul 0).trans (Category.comp_id _)
      mul_one := (A.toMon.mul_one 0).trans (Category.comp_id _)
      mul_assoc := (A.toMon.mul_assoc 0 0 0).trans <| by
        rw [eqToHom_refl, Category.comp_id]
        rfl }
  @CommMon.mk X.Modules _ _ _ (A.X 0) m
    (@IsCommMonObj.mk _ _ _ _ (A.X 0) m ((A.mul_comm 0 0).trans (Category.comp_id _)))

/-- The underlying `𝒪_X`-module of `A.degreeZeroAlgebra` is `A.X 0`. -/
theorem degreeZeroAlgebra_X (A : CommMon (GradedObject ℕ X.Modules)) :
    A.degreeZeroAlgebra.X = A.X 0 :=
  rfl

/-- The unit `𝒪_X ⟶ A_0` of `A.degreeZeroAlgebra` is `A.toMon.one`. -/
@[simp]
theorem one_degreeZeroAlgebra (A : CommMon (GradedObject ℕ X.Modules)) :
    η[A.degreeZeroAlgebra.X] = A.toMon.one :=
  rfl

/-- The multiplication `A_0 ⊗ A_0 ⟶ A_0` of `A.degreeZeroAlgebra` is `A.toMon.mul 0 0`. -/
@[simp]
theorem mul_degreeZeroAlgebra (A : CommMon (GradedObject ℕ X.Modules)) :
    μ[A.degreeZeroAlgebra.X] = A.toMon.mul 0 0 :=
  rfl

/-- When the degree-zero component `A.X 0` is quasi-coherent, the underlying module of
`A.degreeZeroAlgebra` is quasi-coherent. -/
instance isQuasicoherent_degreeZeroAlgebra (A : CommMon (GradedObject ℕ X.Modules))
    [(A.X 0).IsQuasicoherent] : A.degreeZeroAlgebra.X.IsQuasicoherent :=
  inferInstanceAs (A.X 0).IsQuasicoherent

/-- A morphism `φ : B ⟶ A` of `ℕ`-graded commutative `𝒪_X`-algebras induces a morphism of
commutative `𝒪_X`-algebras on degree-zero components via `φ.hom.hom 0`. -/
@[expose]
def degreeZeroAlgebraMap {B A : CommMon (GradedObject ℕ X.Modules)} (φ : B ⟶ A) :
    B.degreeZeroAlgebra ⟶ A.degreeZeroAlgebra :=
  CommMon.homMk (Mon.Hom.mk' (M := B.degreeZeroAlgebra.toMon) (N := A.degreeZeroAlgebra.toMon)
    (φ.hom.hom 0) (Mon.one_map φ.hom) (Mon.map_mul φ.hom 0 0).symm)

/-- The underlying `𝒪_X`-module morphism of `degreeZeroAlgebraMap φ` is `φ.hom.hom 0`. -/
@[simp]
theorem degreeZeroAlgebraMap_hom_hom {B A : CommMon (GradedObject ℕ X.Modules)} (φ : B ⟶ A) :
    (degreeZeroAlgebraMap φ).hom.hom = φ.hom.hom 0 :=
  rfl

/-- `degreeZeroAlgebraMap` preserves identities. -/
@[simp]
theorem degreeZeroAlgebraMap_id (A : CommMon (GradedObject ℕ X.Modules)) :
    degreeZeroAlgebraMap (𝟙 A) = 𝟙 A.degreeZeroAlgebra :=
  CommMon.hom_ext _ _ rfl

/-- `degreeZeroAlgebraMap` preserves composition. -/
@[simp]
theorem degreeZeroAlgebraMap_comp {C B A : CommMon (GradedObject ℕ X.Modules)}
    (φ : C ⟶ B) (ψ : B ⟶ A) :
    degreeZeroAlgebraMap (φ ≫ ψ) = degreeZeroAlgebraMap φ ≫ degreeZeroAlgebraMap ψ :=
  CommMon.hom_ext _ _ rfl

/-- Covariant functor extracting the degree-zero commutative `𝒪_X`-algebra from an `ℕ`-graded
commutative `𝒪_X`-algebra. -/
@[expose]
def degreeZeroAlgebraFunctor : CommMon (GradedObject ℕ X.Modules) ⥤ CommMon X.Modules where
  obj A := A.degreeZeroAlgebra
  map φ := degreeZeroAlgebraMap φ
  map_id := degreeZeroAlgebraMap_id
  map_comp := degreeZeroAlgebraMap_comp

/-- On objects, `degreeZeroAlgebraFunctor` sends `A` to `A.degreeZeroAlgebra`. -/
@[simp]
theorem degreeZeroAlgebraFunctor_obj (A : CommMon (GradedObject ℕ X.Modules)) :
    (degreeZeroAlgebraFunctor (X := X)).obj A = A.degreeZeroAlgebra :=
  rfl

/-- When the degree-zero component `A.X 0` is quasi-coherent, the underlying module of
`degreeZeroAlgebraFunctor.obj A` is quasi-coherent. -/
instance isQuasicoherent_degreeZeroAlgebraFunctor_obj (A : CommMon (GradedObject ℕ X.Modules))
    [(A.X 0).IsQuasicoherent] :
    ((degreeZeroAlgebraFunctor (X := X)).obj A).X.IsQuasicoherent :=
  inferInstanceAs (A.X 0).IsQuasicoherent

/-- On morphisms, `degreeZeroAlgebraFunctor` sends `φ` to `degreeZeroAlgebraMap φ`. -/
@[simp]
theorem degreeZeroAlgebraFunctor_map {B A : CommMon (GradedObject ℕ X.Modules)} (φ : B ⟶ A) :
    (degreeZeroAlgebraFunctor (X := X)).map φ = degreeZeroAlgebraMap φ :=
  rfl

/-- Inclusion into the degree-zero summand defines a canonical `Γ(X, U)`-algebra isomorphism
between `Γ(A.degreeZeroAlgebra.X, U)` and the degree-zero subalgebra `A.gradedSectionsGrading U 0`
of `⨁ n, Γ(A.X n, U)`. -/
@[expose]
def degreeZeroSectionsAlgEquiv (A : CommMon (GradedObject ℕ X.Modules)) (U : X.Opens) :
    Γ(A.degreeZeroAlgebra.X, U) ≃ₐ[Γ(X, U)] A.gradedSectionsGrading U 0 :=
  AlgEquiv.ofLinearEquiv
    { toFun x := ⟨DirectSum.of (fun n ↦ Γ(A.X n, U)) 0 x, A.of_mem_gradedSectionsGrading 0 x⟩
      map_add' x y := Subtype.ext (map_add _ x y)
      map_smul' r x := Subtype.ext (DirectSum.of_smul (R := (Γ(X, U) : Type u))
        (M := fun n ↦ Γ(A.X n, U)) 0 r x)
      invFun y := y.1 0
      left_inv x := DirectSum.of_eq_same (β := fun n ↦ Γ(A.X n, U)) 0 x
      right_inv y := by
        apply Subtype.ext
        obtain ⟨x, hx⟩ := DirectSum.mem_summand.mp y.2
        exact (congrArg (DirectSum.of (fun n ↦ Γ(A.X n, U)) 0)
          ((congrArg (fun z : ⨁ n, Γ(A.X n, U) ↦ z 0) hx).symm.trans
            (DirectSum.of_eq_same (β := fun n ↦ Γ(A.X n, U)) 0 x))).trans hx }
    (Subtype.ext <|
      (congrArg (DirectSum.of (fun n ↦ Γ(A.X n, U)) 0)
        ((A.degreeZeroAlgebra.sections_algebraMap_def U 1).trans
          (A.sections_gOne_def U).symm)).trans
        (DirectSum.of_zero_one (fun n ↦ Γ(A.X n, U))))
    (fun x y ↦ Subtype.ext <|
      (congrArg (DirectSum.of (fun n ↦ Γ(A.X n, U)) 0)
        ((A.degreeZeroAlgebra.sections_mul_def U x y).trans
          (A.sections_gMul_def U x y).symm)).trans
        (DirectSum.of_mul_of (A := fun n ↦ Γ(A.X n, U)) x y).symm)

/-- Forward evaluation of `degreeZeroSectionsAlgEquiv` embeds a section into degree zero of the
direct sum. -/
@[simp]
theorem degreeZeroSectionsAlgEquiv_apply (A : CommMon (GradedObject ℕ X.Modules)) (U : X.Opens)
    (x : Γ(A.degreeZeroAlgebra.X, U)) :
    (A.degreeZeroSectionsAlgEquiv U x).1 = DirectSum.of (fun n ↦ Γ(A.X n, U)) 0 x :=
  rfl

/-- Inverse evaluation of `degreeZeroSectionsAlgEquiv` extracts the degree-zero coordinate in the
direct sum. -/
@[simp]
theorem degreeZeroSectionsAlgEquiv_symm_apply (A : CommMon (GradedObject ℕ X.Modules))
    (U : X.Opens) (y : A.gradedSectionsGrading U 0) :
    (A.degreeZeroSectionsAlgEquiv U).symm y = y.1 0 :=
  rfl

/-- Compatibility of `degreeZeroSectionsAlgEquiv` with open restriction `i : V ⟶ U`. -/
theorem degreeZeroSectionsAlgEquiv_restrictSections (A : CommMon (GradedObject ℕ X.Modules))
    {U V : X.Opens} (i : V ⟶ U) (x : Γ(A.degreeZeroAlgebra.X, U)) :
    A.degreeZeroSectionsAlgEquiv V (A.degreeZeroAlgebra.restrictSections i x) =
      (A.restrictGradedSectionsGradedHom i).gradedZeroRingHom
        (A.degreeZeroSectionsAlgEquiv U x) := by
  apply Subtype.ext
  exact (A.degreeZeroSectionsAlgEquiv_apply V _).trans <|
    (congrArg (DirectSum.of (fun n ↦ Γ(A.X n, V)) 0)
      (A.degreeZeroAlgebra.restrictSections_apply i x)).trans <|
      (A.restrictGradedSections_of i 0 x).symm.trans <|
        ((A.restrictGradedSectionsGradedHom_apply i _).symm.trans
          (congrArg (A.restrictGradedSectionsGradedHom i)
            (A.degreeZeroSectionsAlgEquiv_apply U x).symm)).trans
          (GradedRingHom.gradedZeroRingHom_apply_coe _ _).symm

/-- Compatibility of `degreeZeroSectionsAlgEquiv` with graded algebra morphisms `φ : B ⟶ A`. -/
theorem degreeZeroSectionsAlgEquiv_sectionsAlgHom {B A : CommMon (GradedObject ℕ X.Modules)}
    (φ : B ⟶ A) (U : X.Opens) (x : Γ(B.degreeZeroAlgebra.X, U)) :
    A.degreeZeroSectionsAlgEquiv U
        (CommMon.sectionsAlgHom (CommMon.degreeZeroAlgebraFunctor.map φ) U x) =
      (CommMon.gradedSectionsGradedHom φ U).gradedZeroRingHom
        (B.degreeZeroSectionsAlgEquiv U x) := by
  apply Subtype.ext
  exact (A.degreeZeroSectionsAlgEquiv_apply U _).trans <|
    (congrArg (DirectSum.of (fun n ↦ Γ(A.X n, U)) 0)
      (CommMon.sectionsAlgHom_apply (CommMon.degreeZeroAlgebraFunctor.map φ) U x)).trans <|
      (gradedSectionsMap_of φ U 0 x).symm.trans <|
        ((gradedSectionsGradedHom_apply φ U _).symm.trans
          (congrArg (gradedSectionsGradedHom φ U)
            (B.degreeZeroSectionsAlgEquiv_apply U x).symm)).trans
          (GradedRingHom.gradedZeroRingHom_apply_coe _ _).symm

end DegreeZeroAlgebra

end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry

/-- Covariant functor sending a graded quasi-coherent `𝒪_X`-algebra to its degree-zero
quasi-coherent commutative `𝒪_X`-algebra. -/
@[expose]
noncomputable def degreeZeroAlgebra (X : Scheme.{u}) :
    GradedQuasicoherentAlgebra X ⥤ QuasicoherentAlgebra X where
  obj A := ⟨A.obj.degreeZeroAlgebra, inferInstance⟩
  map φ := ⟨CommMon.degreeZeroAlgebraFunctor.map φ.hom⟩
  map_id A := ObjectProperty.hom_ext _ (CommMon.degreeZeroAlgebraFunctor.map_id A.obj)
  map_comp φ ψ := ObjectProperty.hom_ext _ (CommMon.degreeZeroAlgebraFunctor.map_comp φ.hom ψ.hom)

/-- On objects, `GradedQuasicoherentAlgebra.degreeZeroAlgebra` extracts `A.obj.degreeZeroAlgebra`
with its quasi-coherence proof. -/
@[simp]
theorem degreeZeroAlgebra_obj {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X) :
    (degreeZeroAlgebra X).obj A = ⟨A.obj.degreeZeroAlgebra, inferInstance⟩ :=
  rfl

/-- The underlying `CommMon X.Modules` of `(degreeZeroAlgebra X).obj A` is
`A.obj.degreeZeroAlgebra`. -/
theorem degreeZeroAlgebra_obj_obj {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X) :
    ((degreeZeroAlgebra X).obj A).obj = A.obj.degreeZeroAlgebra :=
  rfl

/-- On morphisms, `GradedQuasicoherentAlgebra.degreeZeroAlgebra` acts via
`CommMon.degreeZeroAlgebraFunctor`. -/
@[simp]
theorem degreeZeroAlgebra_map {X : Scheme.{u}} {B A : GradedQuasicoherentAlgebra X} (φ : B ⟶ A) :
    (degreeZeroAlgebra X).map φ = ⟨CommMon.degreeZeroAlgebraFunctor.map φ.hom⟩ :=
  rfl

/-- The underlying `CommMon` morphism of `(degreeZeroAlgebra X).map φ` is
`CommMon.degreeZeroAlgebraFunctor.map φ.hom`. -/
theorem degreeZeroAlgebra_map_hom {X : Scheme.{u}} {B A : GradedQuasicoherentAlgebra X}
    (φ : B ⟶ A) :
    ((degreeZeroAlgebra X).map φ).hom = CommMon.degreeZeroAlgebraFunctor.map φ.hom :=
  rfl

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
