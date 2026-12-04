module

public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.RingTheory.Almost.Algebra
public import TauCeti.RingTheory.Almost.ValuationRing

/-!
# Almost Elements of Almost Algebras

Let `S = (V, m)` be a basic setup for almost mathematics in the sense of Gabber and Ramero. Because
almostification `Module.toAlmost S : ModuleCat V ⥤ Module S` is braided strong monoidal and
`Module.adjElements S : Module.toAlmost S ⊣ Module.elements S` is a monoidal adjunction, the right
adjoint `Module.elements S` carries a canonical lax braided structure. Passing to commutative monoid
objects and composing with the equivalence `CommMon (ModuleCat V) ≌ CommAlgCat V` lifts
`Module.elements S` to the functor of almost elements
`Algebra.elements S : Algebra S ⥤ CommAlgCat V` on almost `V`-algebras.

We show that the underlying lax monoidal structure of `Module.elementsLaxBraided S` agrees with
`Module.elementsLaxMonoidal S`, give explicit formulas for the operations on `Algebra.elements S`,
construct the lifted adjunction `Algebra.adjElements S : Algebra.toAlmost S ⊣ Algebra.elements S`
(so every almost `V`-algebra is canonically isomorphic to the almostification `(A_*)^a` of an
honest commutative `V`-algebra), show that the adjunction unit `R → (R^a)_*` agrees on underlying
`V`-modules with `Module.adjElements` and is an almost isomorphism, and prove that `A_*` has no
nonzero `m`-torsion elements, together with non-vacuity, classical bijectivity, and valuation-ring
separation witnesses.

## Main declarations

- `TauCeti.Almost.Module.adjElements_isMonoidal`,
  `TauCeti.Almost.Module.elementsLaxBraided_toLaxMonoidal`,
  `TauCeti.Almost.Module.instIsMonoidalAdjElementsLaxBraided`: monoidality of
  `Module.adjElements S` and compatibility of `Module.elementsLaxBraided S` with
  `Module.elementsLaxMonoidal S`.
- `TauCeti.Almost.Algebra.elements_def`, `TauCeti.Almost.Algebra.elements_obj_one`,
  `TauCeti.Almost.Algebra.elements_obj_mul`, `TauCeti.Almost.Algebra.elements_obj_algebraMap`:
  definitional presentation of `Algebra.elements S` and explicit ring/algebra formulas on `A_*`.
- `TauCeti.Almost.Algebra.adjElements`,
  `TauCeti.Almost.Algebra.isIso_mapCommMon_adjElements_counit_app`,
  `TauCeti.Almost.Algebra.isIso_adjElements_counit_app`,
  `TauCeti.Almost.Algebra.isIso_adjElements_counit`,
  `TauCeti.Almost.Algebra.instFullElements`, `TauCeti.Almost.Algebra.instFaithfulElements`,
  `TauCeti.Almost.Algebra.instReflectiveElements`,
  `TauCeti.Almost.Algebra.adjElements_unit_app_toLinearMap`,
  `TauCeti.Almost.Algebra.isAlmostIso_adjElements_unit_app`,
  `TauCeti.Almost.Algebra.eq_zero_of_ideal_smul`,
  `TauCeti.Almost.Algebra.subsingleton_elements_obj_iff`: algebra adjunction `(-)^a ⊣ (-)_*`,
  counit isomorphisms, scoped fullness/faithfulness/reflectivity instances, unit almost
  isomorphism, and `m`-torsion-freeness of `A_*`.
- `TauCeti.Almost.Algebra.subsingleton_elements_zero`,
  `TauCeti.Almost.Algebra.not_injective_adjElements_unit_zero_int`,
  `TauCeti.Almost.Algebra.bijective_adjElements_unit_classical`,
  `TauCeti.Almost.Algebra.subsingleton_elements_toAlmost_residueField`,
  `TauCeti.Almost.Algebra.nontrivial_elements_toAlmost_self`: zero-setup, classical, and
  valuation-ring separation witnesses.
-/

public section

open CategoryTheory MonoidalCategory Limits TensorProduct IsLocalRing
open scoped MonObj

namespace TauCeti.Almost

universe u

/-! ### Lax braided structure on almost elements and almost algebras -/

namespace Module

section ElementsLaxBraided

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- The adjunction `Module.toAlmost S ⊣ Module.elements S` is a monoidal adjunction with respect
to `Module.elementsLaxMonoidal S`. -/
theorem adjElements_isMonoidal : (adjElements S).IsMonoidal :=
  inferInstance

/-- The underlying `LaxMonoidal` structure of `Module.elementsLaxBraided S` agrees with
`Module.elementsLaxMonoidal S`. -/
theorem elementsLaxBraided_toLaxMonoidal :
    (elementsLaxBraided S).toLaxMonoidal = elementsLaxMonoidal S := by
  have := adjElements_isMonoidal S
  exact Adjunction.rightAdjointLaxBraided_toLaxMonoidal (adjElements S)

/-- Monoidality of `Module.adjElements S` registered against the `LaxMonoidal` projection of
`Module.elementsLaxBraided S` so downstream `.mapCommMon` lifts synthesize automatically. -/
scoped instance instIsMonoidalAdjElementsLaxBraided :
    @Adjunction.IsMonoidal _ _ _ _ _ _ _ _ (adjElements S) inferInstance
      (elementsLaxBraided S).toLaxMonoidal := by
  rw [elementsLaxBraided_toLaxMonoidal]
  exact adjElements_isMonoidal S

end ElementsLaxBraided

end Module

namespace Algebra

open scoped _root_.TauCeti.Almost.Module

section ElementsAdjunction

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- Definitional equality for the almost-elements functor `Algebra.elements S`. -/
theorem elements_def :
    elements S =
      (Module.elements S).mapCommMon ⋙ ModuleCat.CommMonModuleEquivalenceCommAlgebra.functor :=
  rfl

/-- The multiplicative identity `1` of `A_*` is the composite of the oplax unit comparison
`η (Module.toAlmost S)` with the monoid unit `η[A.X]`. -/
theorem elements_obj_one (A : Algebra S) :
    (1 : (elements S).obj A) = Functor.OplaxMonoidal.η (Module.toAlmost S) ≫ η[A.X] := by
  have h1 : (1 : (elements S).obj A) =
      (η[((Module.elements S).mapCommMon.obj A).X]).hom (1 : V) := rfl
  have h2 := Functor.mapCommMon_obj_mon_one (Module.elements S) A
  rw [Module.elementsLaxBraided_toLaxMonoidal] at h2
  have h4 : ((η[((Module.elements S).mapCommMon.obj A).X]).hom (1 : V) :
      (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X) =
      ((Module.elements S).map η[A.X]).hom
        ((@Functor.LaxMonoidal.ε _ _ _ _ _ _ (Module.elements S)
          (Module.elementsLaxMonoidal S)).hom (1 : V)) :=
    congrArg (fun f : (𝟙_ (ModuleCat.{u} V) ⟶ (Module.elements S).obj A.X) ↦ f.hom 1) h2
  have h5 : ((Module.elements S).map η[A.X]).hom
      ((@Functor.LaxMonoidal.ε _ _ _ _ _ _ (Module.elements S)
        (Module.elementsLaxMonoidal S)).hom (1 : V)) =
      Functor.OplaxMonoidal.η (Module.toAlmost S) ≫ η[A.X] := by
    rw [Module.elements_ε_hom_apply_one, Module.elements_map_hom_apply]
  exact h1.trans (h4.trans h5)

/-- Explicit formula for multiplication in the algebra of almost elements `A_*`. -/
theorem elements_obj_mul (A : Algebra S) (x y : (elements S).obj A) :
    x * y =
      (λ_ ((Module.toAlmost S).obj (𝟙_ (ModuleCat.{u} V)))).inv ≫
        Functor.LaxMonoidal.ε (Module.toAlmost S) ▷ _ ≫
          ((x : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X) ⊗ₘ
            (y : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X)) ≫ μ[A.X] := by
  let x' : (Module.elements S).obj A.X :=
    (x : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X)
  let y' : (Module.elements S).obj A.X :=
    (y : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X)
  have h1 : (x * y : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X) =
      (μ[((Module.elements S).mapCommMon.obj A).X]).hom (x' ⊗ₜ[V] y') := rfl
  have h2 := Functor.mapCommMon_obj_mon_mul (Module.elements S) A
  rw [Module.elementsLaxBraided_toLaxMonoidal] at h2
  have h4 : ((μ[((Module.elements S).mapCommMon.obj A).X]).hom (x' ⊗ₜ[V] y') :
      (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ A.X) =
      ((Module.elements S).map μ[A.X]).hom
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ (Module.elements S) (Module.elementsLaxMonoidal S)
          A.X A.X).hom (x' ⊗ₜ[V] y')) :=
    congrArg (fun f : (MonoidalCategory.tensorObj ((Module.elements S).obj A.X)
        ((Module.elements S).obj A.X) ⟶ (Module.elements S).obj A.X) ↦
          f.hom (x' ⊗ₜ[V] y')) h2
  have h5 := congrArg ((Module.elements S).map μ[A.X]).hom
    (Module.elements_μ_hom_tmul S A.X A.X x y)
  rw [Module.elements_map_hom_apply, Category.assoc, Category.assoc] at h5
  exact h1.trans (h4.trans h5)

/-- Explicit formula for the structure map `algebraMap V A_*` on almost elements. -/
theorem elements_obj_algebraMap (A : Algebra S) (v : V) :
    algebraMap V ((elements S).obj A) v =
      v • (Functor.OplaxMonoidal.η (Module.toAlmost S) ≫ η[A.X]) := by
  rw [Algebra.algebraMap_eq_smul_one, elements_obj_one]
  rfl

/-- Almostification of commutative `V`-algebras is left adjoint to the functor of almost elements
`Algebra.elements S`. -/
noncomputable def adjElements : toAlmost S ⊣ elements S :=
  (((ModuleCat.commMonModuleEquivalenceCommAlgebra (R := V)).symm.toAdjunction.ofNatIsoLeft
    (eqToIso ModuleCat.commMonModuleEquivalenceCommAlgebra_inverse)).ofNatIsoRight
      (eqToIso ModuleCat.commMonModuleEquivalenceCommAlgebra_functor)).comp
    (Module.adjElements S).mapCommMon

/-- Every component of the counit of `(Module.adjElements S).mapCommMon` is an isomorphism. -/
scoped instance isIso_mapCommMon_adjElements_counit_app (A : Algebra S) :
    IsIso (((Module.adjElements S).mapCommMon).counit.app A) := by
  have : IsIso ((CommMon.forget (Module S)).map
      (((Module.adjElements S).mapCommMon).counit.app A)) := by
    change IsIso (𝟙 _ ≫ (Module.adjElements S).counit.app A.X ≫ 𝟙 _)
    infer_instance
  exact isIso_of_reflects_iso _ (CommMon.forget (Module S))

/-- For every almost `V`-algebra `A`, the adjunction counit `(A_*)^a ⟶ A` is an isomorphism: every
almost `V`-algebra is canonically isomorphic to the almostification of an honest commutative
`V`-algebra. -/
scoped instance isIso_adjElements_counit_app (A : Algebra S) :
    IsIso ((adjElements S).counit.app A) := by
  rw [adjElements, Adjunction.comp_counit_app]
  let e :=
    ((ModuleCat.commMonModuleEquivalenceCommAlgebra (R := V)).symm.toAdjunction.ofNatIsoLeft
      (eqToIso ModuleCat.commMonModuleEquivalenceCommAlgebra_inverse)).ofNatIsoRight
        (eqToIso ModuleCat.commMonModuleEquivalenceCommAlgebra_functor)
  have : IsIso (e.counit.app ((Module.elements S).mapCommMon.obj A)) := by
    dsimp [e, Adjunction.ofNatIsoLeft, Adjunction.ofNatIsoRight]
    infer_instance
  have h1 : IsIso ((Module.toAlmost S).mapCommMon.map
      (e.counit.app ((Module.elements S).mapCommMon.obj A))) :=
    Functor.map_isIso (Module.toAlmost S).mapCommMon _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 inferInstance

/-- The counit of `Algebra.adjElements S` is a natural isomorphism. -/
scoped instance isIso_adjElements_counit : IsIso (adjElements S).counit :=
  NatIso.isIso_of_isIso_app _

/-- `Algebra.elements S` is a full functor. -/
scoped instance instFullElements : (elements S).Full :=
  (fullyFaithfulElements S).full

/-- `Algebra.elements S` is a faithful functor. -/
scoped instance instFaithfulElements : (elements S).Faithful :=
  (fullyFaithfulElements S).faithful

/-- Almost `V`-algebras form a reflective subcategory of `CommAlgCat V` via `Algebra.elements S`. -/
noncomputable scoped instance instReflectiveElements : Reflective (elements S) where
  L := toAlmost S
  adj := adjElements S

open Polynomial in
private theorem natIso_commAlg_unit_app_apply
    (u : 𝟭 (CommAlgCat.{u} V) ≅
      ModuleCat.CommMonModuleEquivalenceCommAlgebra.inverse ⋙
        ModuleCat.CommMonModuleEquivalenceCommAlgebra.functor)
    (R : CommAlgCat.{u} V) (x : R) :
    (u.hom.app R).hom x = x := by
  let PV := CommAlgCat.of V (Polynomial V)
  let p : Polynomial V := (u.hom.app PV).hom X
  let q : Polynomial V := (u.inv.app PV).hom X
  let C' : CommAlgCat.{u} V ⥤ CommAlgCat.{u} V :=
    ModuleCat.CommMonModuleEquivalenceCommAlgebra.inverse ⋙
      ModuleCat.CommMonModuleEquivalenceCommAlgebra.functor
  have hhom : ∀ (A : CommAlgCat.{u} V) (a : A),
      ((u.hom.app A).hom a : A) = aeval a p := fun A a ↦ by
    let f : PV ⟶ A := CommAlgCat.ofHom (aeval a)
    have hnat := ConcreteCategory.congr_hom (u.hom.naturality f) X
    change (u.hom.app A).hom (f.hom X) = (C'.map f).hom ((u.hom.app PV).hom X) at hnat
    have h1 : ((C'.map f).hom ((u.hom.app PV).hom X) : A) = f.hom p := rfl
    rw [show f.hom X = a from aeval_X a] at hnat
    exact hnat.trans h1
  have hp0 : p.coeff 0 = 0 := by
    have h0 : ((u.hom.app (CommAlgCat.of V V)).hom 0 : V) = 0 :=
      map_zero (u.hom.app (CommAlgCat.of V V)).hom
    have h1 : (aeval (0 : V) p : V) = 0 := (hhom (CommAlgCat.of V V) 0).symm.trans h0
    exact (show aeval (0 : V) p = p.coeff 0 by simp [aeval_def, eval₂_at_zero]).symm.trans h1
  have hdecomp : ∀ r : Polynomial V,
      r = C (r.coeff 0) + X * (C (r.coeff 1) + X * r.divX.divX) := fun r ↦ by
    have h1 := X_mul_divX_add r
    have h2 := X_mul_divX_add r.divX
    rw [coeff_divX] at h2
    linear_combination -h1 - X * h2
  have h1 : p.coeff 1 * q.coeff 1 = 1 := by
    have hqp : aeval p q = X := by
      let f : PV ⟶ PV := CommAlgCat.ofHom (aeval p)
      have hnat := ConcreteCategory.congr_hom (u.inv.naturality f) X
      change (u.inv.app PV).hom ((C'.map f).hom X) = f.hom ((u.inv.app PV).hom X) at hnat
      have h1 : ((C'.map f).hom (X : PV) : PV) = f.hom X := rfl
      rw [h1, show f.hom X = p from aeval_X p] at hnat
      exact hnat.symm.trans (ConcreteCategory.congr_hom (u.hom_inv_id_app PV) X)
    have hpX : p = X * p.divX := by simpa [hp0] using (X_mul_divX_add p).symm
    have hev := congrArg (fun r : Polynomial V ↦ r.coeff 1)
      ((congrArg (aeval p) (hdecomp q)).symm.trans hqp)
    rw [map_add, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X, hpX] at hev
    simp only [algebraMap_eq, mul_assoc, coeff_add, coeff_C, coeff_X_mul, coeff_X_one] at hev
    rw [mul_add, coeff_add, coeff_mul_C, coeff_divX, mul_left_comm p.divX X, coeff_X_mul_zero,
      add_zero] at hev
    simpa using hev
  have hpX : p = X := by
    let P2 := CommAlgCat.of V (Polynomial (Polynomial V))
    have hm : ((u.hom.app P2).hom (C X * X) : Polynomial (Polynomial V)) =
        ((u.hom.app P2).hom (C X) : Polynomial (Polynomial V)) *
          ((u.hom.app P2).hom X : Polynomial (Polynomial V)) :=
      (map_mul (u.hom.app P2).hom (C X : Polynomial (Polynomial V)) X).trans
        (LinearMap.mul'_apply (R := V)
          (a := ((u.hom.app P2).hom (C X) : Polynomial (Polynomial V)))
          (b := ((u.hom.app P2).hom X : Polynomial (Polynomial V))))
    rw [hhom P2 (C X * X), hhom P2 (C X), hhom P2 X] at hm
    have hCX : aeval (C X : Polynomial (Polynomial V)) p = C p := by
      simpa using congrArg (fun f ↦ f p)
        (aeval_algHom
          ((_root_.Algebra.ofId (Polynomial V) (Polynomial (Polynomial V))).restrictScalars V)
          (X : Polynomial V))
    have hX : aeval (X : Polynomial (Polynomial V)) p = p.map C := by
      simpa using congrArg (fun f ↦ f p)
        (aeval_algHom (mapAlgHom (_root_.Algebra.ofId V (Polynomial V))) (X : Polynomial V))
    have hL : (aeval (C X * X : Polynomial (Polynomial V)) p).coeff 1 = X * C (p.coeff 1) := by
      conv_lhs => rw [hdecomp p]
      rw [hp0, C_0, zero_add, map_mul, map_add, map_mul, aeval_C, aeval_X]
      change ((C X * X) * (C (C (p.coeff 1)) +
        (C X * X) * aeval (C X * X) p.divX.divX)).coeff 1 = _
      have hr : (C X * X) * (C (C (p.coeff 1)) +
          (C X * X) * aeval (C X * X) p.divX.divX) =
          C (X * C (p.coeff 1)) * X +
            X * (X * (C X * C X * aeval (C X * X) p.divX.divX)) := by
        rw [map_mul]; ring
      rw [hr, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_X_mul, coeff_X_mul_zero, add_zero]
    have hc : X * C (p.coeff 1) = p * C (p.coeff 1) := by
      have hc0 := congrArg (fun f : Polynomial (Polynomial V) ↦ f.coeff 1) hm
      rw [hCX, hX, hL] at hc0
      have hR : (C p * p.map C).coeff 1 = p * C (p.coeff 1) := by rw [coeff_C_mul, coeff_map]
      exact hc0.trans hR
    calc p = p * C (p.coeff 1 * q.coeff 1) := by rw [h1, map_one, mul_one]
      _ = (p * C (p.coeff 1)) * C (q.coeff 1) := by rw [map_mul, mul_assoc]
      _ = (X * C (p.coeff 1)) * C (q.coeff 1) := by rw [← hc]
      _ = X * C (p.coeff 1 * q.coeff 1) := by rw [map_mul, mul_assoc]
      _ = X := by rw [h1, map_one, mul_one]
  rw [hhom, hpX, aeval_X]

/-- For every commutative `V`-algebra `R`, the underlying `V`-linear map of the algebra adjunction
unit `R ⟶ (R^a)_*` agrees with the module-level unit `R ⟶ (R^a)_*`. -/
theorem adjElements_unit_app_toLinearMap (R : CommAlgCat.{u} V) :
    ((adjElements S).unit.app R).hom.toLinearMap =
      ((Module.adjElements S).unit.app (ModuleCat.of V R)).hom := by
  refine LinearMap.ext fun x ↦ ?_
  let e :=
    ((ModuleCat.commMonModuleEquivalenceCommAlgebra (R := V)).symm.toAdjunction.ofNatIsoLeft
      (eqToIso ModuleCat.commMonModuleEquivalenceCommAlgebra_inverse)).ofNatIsoRight
        (eqToIso ModuleCat.commMonModuleEquivalenceCommAlgebra_functor)
  have hunit : (adjElements S).unit.app R =
      e.unit.app R ≫
        ModuleCat.CommMonModuleEquivalenceCommAlgebra.functor.map
          (((Module.adjElements S).mapCommMon).unit.app
            (ModuleCat.CommMonModuleEquivalenceCommAlgebra.inverse.obj R)) := by
    rw [adjElements, Adjunction.comp_unit_app]
  have h_eval : (((adjElements S).unit.app R).hom x :
      (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ ((toAlmost S).obj R).X) =
      (((Module.adjElements S).mapCommMon).unit.app
        (ModuleCat.CommMonModuleEquivalenceCommAlgebra.inverse.obj R)).hom.hom
          ((e.unit.app R).hom x) :=
    congrArg (fun (f : R ⟶ (elements S).obj ((toAlmost S).obj R)) ↦
      (f.hom x : (Module.toAlmost S).obj (ModuleCat.of V V) ⟶ ((toAlmost S).obj R).X)) hunit
  have : IsIso e.unit := by
    dsimp [e, Adjunction.ofNatIsoLeft, Adjunction.ofNatIsoRight]
    infer_instance
  have h_u1 : (e.unit.app R).hom x = x := natIso_commAlg_unit_app_apply (asIso e.unit) R x
  have h_u2 : (((Module.adjElements S).mapCommMon).unit.app
        (ModuleCat.CommMonModuleEquivalenceCommAlgebra.inverse.obj R)).hom.hom x =
      ((Module.adjElements S).unit.app (ModuleCat.of V R)).hom x := by
    change (𝟙 _ ≫ ((Module.adjElements S).unit.app (ModuleCat.of V R)) ≫ 𝟙 _).hom x = _
    simp
  exact h_eval.trans ((congrArg _ h_u1).trans h_u2)

/-- For every commutative `V`-algebra `R`, the underlying `V`-linear map of the adjunction unit
`R ⟶ (R^a)_*` is an almost isomorphism over `S`. -/
theorem isAlmostIso_adjElements_unit_app (R : CommAlgCat.{u} V) :
    S.IsAlmostIso ((adjElements S).unit.app R).hom.toLinearMap := by
  rw [adjElements_unit_app_toLinearMap]
  exact Module.isAlmostIso_adjElements_unit_app S (ModuleCat.of V R)

variable {S} in
/-- For any almost `V`-algebra `A`, the algebra of almost elements `A_*` has no nonzero `m`-torsion
elements: if `ε • x = 0` for all `ε ∈ S.ideal`, then `x = 0`. -/
theorem eq_zero_of_ideal_smul {A : Algebra S} {x : (elements S).obj A}
    (hx : ∀ ε ∈ S.ideal, ε • x = 0) : x = 0 :=
  Module.hom_eq_zero_of_ideal_smul S x hx

/-- For any almost `V`-algebra `A`, the algebra of almost elements `A_*` is subsingleton if and only
if the underlying almost module `A.X` is a zero object in `Module S`. -/
theorem subsingleton_elements_obj_iff (A : Algebra S) :
    Subsingleton ((elements S).obj A) ↔ IsZero A.X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun x y ↦ h.eq_of_tgt x y⟩⟩
  have hzero : IsZero ((Module.elements S).obj A.X) :=
    (ModuleCat.isZero_of_iff_subsingleton (R := V)).mpr h
  exact ((Module.toAlmost S).map_isZero hzero).of_iso
    (asIso ((Module.adjElements S).counit.app A.X)).symm

/-! #### Non-vacuity and separation witnesses -/

/-- Over the zero setup `(V, 0)`, the algebra of almost elements of every almost `V`-algebra is
subsingleton. -/
scoped instance subsingleton_elements_zero (A : Algebra (BasicSetup.zero V)) :
    Subsingleton ((elements (BasicSetup.zero V)).obj A) :=
  (subsingleton_elements_obj_iff (BasicSetup.zero V) A).mpr
    (Module.isZero_of_ideal_eq_bot (BasicSetup.zero V) BasicSetup.zero_ideal A.X)

/-- Over `(ℤ, 0)`, the unit `ℤ → (ℤ^a)_*` is not injective because `(ℤ^a)_*` is subsingleton
while `ℤ` is nontrivial. -/
theorem not_injective_adjElements_unit_zero_int :
    ¬ Function.Injective
      (((adjElements (BasicSetup.zero ℤ)).unit.app (CommAlgCat.of ℤ ℤ)).hom) := by
  intro hinj
  have hsub : Subsingleton
      ((elements (BasicSetup.zero ℤ)).obj
        ((toAlmost (BasicSetup.zero ℤ)).obj (CommAlgCat.of ℤ ℤ))) :=
    inferInstance
  exact zero_ne_one (α := ℤ) (hinj (hsub.elim _ _))

/-- Over the classical setup `(V, V)`, the unit `R → (R^a)_*` is bijective for every commutative
`V`-algebra `R` (in particular for `R = ℤ` over `(ℤ, ℤ)`). -/
theorem bijective_adjElements_unit_classical (R : CommAlgCat.{u} V) :
    Function.Bijective (((adjElements (BasicSetup.classical V)).unit.app R).hom) := by
  have h := isAlmostIso_adjElements_unit_app (BasicSetup.classical V) R
  rwa [BasicSetup.isAlmostIso_classical_iff] at h

end ElementsAdjunction

section ValuationRingWitnesses

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] (h : ¬ (maximalIdeal V).FG)

/-- For the basic setup `(V, m)` of a valuation domain whose maximal ideal `m` is not finitely
generated, `((V ⧸ m)^a)_*` is subsingleton because the residue field `V ⧸ m` is almost zero. -/
theorem subsingleton_elements_toAlmost_residueField :
    Subsingleton ((elements (BasicSetup.ofValuationRing h)).obj
      ((toAlmost (BasicSetup.ofValuationRing h)).obj (CommAlgCat.of V (ResidueField V)))) := by
  rw [subsingleton_elements_obj_iff, toAlmost_obj_X, Module.isZero_toAlmost_obj_iff]
  exact BasicSetup.ofValuationRing_isAlmostZero_residueField h

/-- For the basic setup `(V, m)` of a valuation domain whose maximal ideal `m` is not finitely
generated, `(V^a)_*` is nontrivial because `m ≠ 0`. -/
theorem nontrivial_elements_toAlmost_self :
    Nontrivial ((elements (BasicSetup.ofValuationRing h)).obj
      ((toAlmost (BasicSetup.ofValuationRing h)).obj (CommAlgCat.of V V))) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_elements_obj_iff,
    isZero_toAlmost_obj_X_iff, BasicSetup.ofValuationRing_ideal]
  intro hbot
  apply h
  have hker : RingHom.ker (algebraMap V (CommAlgCat.of V V)) = ⊥ := by
    ext x
    simp
  rw [le_bot_iff.mp (hbot.trans hker.le)]
  exact Submodule.fg_bot

end ValuationRingWitnesses

end Algebra

end TauCeti.Almost
