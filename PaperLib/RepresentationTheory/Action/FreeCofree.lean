module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Action.Basic

import TauCeti.CategoryTheory.Action.Connected

/-!
# Free and Cofree Monoid Actions, Copower–Power Realizations, and Concrete Yoneda Corepresentability

For any category `V` and any monoid `G` (without assuming invertibility of elements), the forgetful
functor `Action.forget V G : Action V G ⥤ V` admits left and right adjoints whenever `V` admits
`G`-indexed coproducts or `G`-indexed products:

1. **Copower free actions (`PaperLib.Action.freeObj`, `PaperLib.Action.freeFunctor`,
   `PaperLib.Action.freeAdjunction`)**: The `G`-indexed copower `∐ fun _ : G ↦ X` carries a
   covariant left-translation action sending summand `h` to `g * h`, yielding
   `PaperLib.Action.freeFunctor V G ⊣ Action.forget V G` and preserving projective objects when
   `Action.forget V G` preserves epimorphisms.
2. **Power cofree actions (`PaperLib.Action.cofreeObj`, `PaperLib.Action.cofreeFunctor`,
   `PaperLib.Action.cofreeAdjunction`)**: Dually, the `G`-indexed power `∏ᶜ fun _ : G ↦ X` carries
   a covariant right-translation action projecting `h` after `g` to `h * g`, yielding
   `Action.forget V G ⊣ PaperLib.Action.cofreeFunctor V G` and preserving injective objects when
   `Action.forget V G` preserves monomorphisms.
3. **Epimorphisms, isomorphisms, and `ℤˣ`-witnesses (`PaperLib.Action.epi_iff_surjective`,
   `PaperLib.Action.isIso_iff_bijective`)**: Complementing `TauCeti.mono_action_iff_injective`,
   morphisms in `Action (Type u) G` are epic iff surjective and isomorphisms iff bijective, with
   concrete separation witnesses `Int.natAbs` and `n ↦ 2 * n` under the `ℤˣ`-sign action on `ℤ`.
4. **Concrete Yoneda corepresentability (`PaperLib.Action.leftRegularHomEquiv`,
   `PaperLib.Action.coyonedaLeftRegularIsoForget`, `PaperLib.Action.endLeftRegularMulEquiv`)**:
   Evaluation at `1 : G` identifies `(Action.leftRegular G ⟶ A) ≃ A.V` naturally in `A` and
   `End (Action.leftRegular G) ≃* Gᵐᵒᵖ`.
5. **Concrete free and cofree models (`PaperLib.Action.freeFunctorIsoFreeType`,
   `PaperLib.Action.freeFunctorPUnitIsoLeftRegular`,
   `PaperLib.Action.cofreeFunctorIsoCofreeType`)**: On `Type u`, free and cofree `G`-sets are
   naturally isomorphic to `G × X` and `G → X`, with free `PUnit` isomorphic to
   `Action.leftRegular G`.

## Main definitions
* `PaperLib.Action.freeObj`, `PaperLib.Action.freeFunctor`, `PaperLib.Action.freeAdjunction`:
  copower free `G`-action, functor, and left adjunction to `Action.forget V G`.
* `PaperLib.Action.cofreeObj`, `PaperLib.Action.cofreeFunctor`, `PaperLib.Action.cofreeAdjunction`:
  power cofree `G`-action, functor, and right adjunction to `Action.forget V G`.
* `PaperLib.Action.leftRegularHomEquiv`, `PaperLib.Action.coyonedaLeftRegularIsoForget`,
  `PaperLib.Action.forgetCorepresentableByLeftRegular`, `PaperLib.Action.endLeftRegularMulEquiv`:
  concrete Yoneda corepresentability of `Action.forget (Type u) G` and
  `End (Action.leftRegular G) ≃* Gᵐᵒᵖ`.
* `PaperLib.Action.freeTypeObj`, `PaperLib.Action.freeTypeFunctor`,
  `PaperLib.Action.freeFunctorIsoFreeType`, `PaperLib.Action.freeFunctorPUnitIsoLeftRegular`,
  `PaperLib.Action.cofreeTypeObj`, `PaperLib.Action.cofreeTypeFunctor`,
  `PaperLib.Action.cofreeFunctorIsoCofreeType`: concrete Cartesian-product and function-type
  models.

## Main results
* `PaperLib.Action.projective_freeFunctor_obj`, `PaperLib.Action.injective_cofreeFunctor_obj`:
  projective preservation by free actions and injective preservation by cofree actions.
* `PaperLib.Action.epi_iff_surjective`, `PaperLib.Action.isIso_iff_bijective`,
  `PaperLib.Action.isIso_iff_mono_and_epi`: epimorphism and isomorphism characterizations in
  `Action (Type u) G`, with separation witnesses `PaperLib.Action.intSignNatAbsHom` and
  `PaperLib.Action.intSignMulTwoHom` on `ℤ`.
* `PaperLib.Action.leftRegularHomEquiv_comp`: naturality of evaluation at `1 : G`.

## References
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, New York, 1998. DOI: `10.1007/978-1-4757-4721-8`,
  ISBN: `978-0-387-98403-2`.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017. ISBN: `048680903X`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications, vol. 50, Cambridge University Press, 1994.
  DOI: `10.1017/cbo9780511525858`, ISBN: `0-521-44178-1`.
-/

public section

open CategoryTheory Limits

universe w v u

namespace PaperLib.Action
/-! ### Copower free actions and the free–forget left adjunction -/
section Free
variable {V : Type u} [Category.{v} V]

/-- The free `G`-action on `X : V`, realized on the `G`-indexed copower `∐ fun _ : G ↦ X` with
left-translation action sending the `h`-summand to the `(g * h)`-summand under `g : G`. -/
@[expose, implicit_reducible]
noncomputable def freeObj (G : Type w) [Monoid G] [HasCoproductsOfShape G V] (X : V) :
    Action V G where
  V := ∐ fun _ : G ↦ X
  ρ :=
    { toFun g := .of (Sigma.desc fun h : G ↦ Sigma.ι (fun _ : G ↦ X) (g * h))
      map_one' := by ext : 1; refine Sigma.hom_ext _ _ fun h ↦ ?_; simp
      map_mul' g₁ g₂ := by ext : 1; refine Sigma.hom_ext _ _ fun h ↦ ?_; simp [mul_assoc] }

/-- Definitional characterization of the underlying object and left-translation action of
`PaperLib.Action.freeObj G X`. -/
theorem freeObj_def (G : Type w) [Monoid G] [HasCoproductsOfShape G V] (X : V) :
    (freeObj G X).V = (∐ fun _ : G ↦ X) ∧
      ∀ g : G, ((freeObj G X).ρ g).asHom = Sigma.desc fun h : G ↦ Sigma.ι (fun _ : G ↦ X) (g * h) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The underlying object of `PaperLib.Action.freeObj G X` is the `G`-indexed copower
`∐ fun _ : G ↦ X`. -/
theorem freeObj_V (G : Type w) [Monoid G] [HasCoproductsOfShape G V] (X : V) :
    (freeObj G X).V = ∐ fun _ : G ↦ X := rfl

/-- Acting by `g : G` on `PaperLib.Action.freeObj G X` shifts the `h`-summand coprojection to
`g * h`. -/
@[reassoc (attr := simp)]
theorem ι_freeObj_ρ {G : Type w} [Monoid G] [HasCoproductsOfShape G V] (X : V) (g h : G) :
    Sigma.ι (fun _ : G ↦ X) h ≫ ((freeObj G X).ρ g).asHom = Sigma.ι (fun _ : G ↦ X) (g * h) :=
  Sigma.ι_comp_desc _ h

variable (V) in
/-- The free `G`-action functor `V ⥤ Action V G` sending `X` to `PaperLib.Action.freeObj G X` and
`u : X ⟶ Y` to `Limits.Sigma.map (fun _ : G ↦ u)`. -/
@[expose, implicit_reducible]
noncomputable def freeFunctor (G : Type w) [Monoid G] [HasCoproductsOfShape G V] :
    V ⥤ Action V G where
  obj X := freeObj G X
  map u :=
    { hom := Limits.Sigma.map fun _ : G ↦ u
      comm g := by refine Sigma.hom_ext _ _ fun h ↦ ?_; simp }
  map_id _ := by ext : 1; exact Limits.Sigma.map_id
  map_comp _ _ := by ext : 1; refine Sigma.hom_ext _ _ fun h ↦ ?_; simp

/-- Definitional characterization of `PaperLib.Action.freeFunctor V G` on objects and morphisms. -/
theorem freeFunctor_def (G : Type w) [Monoid G] [HasCoproductsOfShape G V] :
    (∀ X : V, (freeFunctor V G).obj X = freeObj G X) ∧
      ∀ {X Y : V} (u : X ⟶ Y),
        ((freeFunctor V G).map u).hom = Limits.Sigma.map fun _ : G ↦ u :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- On objects, `PaperLib.Action.freeFunctor V G` sends `X` to `PaperLib.Action.freeObj G X`. -/
@[simp]
theorem freeFunctor_obj (G : Type w) [Monoid G] [HasCoproductsOfShape G V] (X : V) :
    (freeFunctor V G).obj X = freeObj G X := rfl

/-- The underlying object of `(PaperLib.Action.freeFunctor V G).obj X` is `∐ fun _ : G ↦ X`. -/
theorem freeFunctor_obj_V (G : Type w) [Monoid G] [HasCoproductsOfShape G V] (X : V) :
    ((freeFunctor V G).obj X).V = ∐ fun _ : G ↦ X := rfl

/-- Coproduct injection compatibility for `(PaperLib.Action.freeFunctor V G).map u`. -/
@[reassoc (attr := simp)]
theorem ι_freeFunctor_map_hom {G : Type w} [Monoid G] [HasCoproductsOfShape G V]
    {X Y : V} (u : X ⟶ Y) (h : G) :
    Sigma.ι (fun _ : G ↦ X) h ≫ ((freeFunctor V G).map u).hom = u ≫ Sigma.ι (fun _ : G ↦ Y) h :=
  Limits.Sigma.ι_map (fun _ : G ↦ u) h

variable (V) in
/-- The copower free functor `PaperLib.Action.freeFunctor V G` is left adjoint to
`Action.forget V G`, with unit given by the `1`-summand coprojection and counit descending
`g ↦ (A.ρ g).asHom`. -/
noncomputable def freeAdjunction (G : Type w) [Monoid G] [HasCoproductsOfShape G V] :
    freeFunctor V G ⊣ Action.forget V G where
  unit :=
    { app X := Sigma.ι (fun _ : G ↦ X) 1
      naturality _ _ u := (Limits.Sigma.ι_map (fun _ : G ↦ u) 1).symm }
  counit :=
    { app A :=
        { hom := Sigma.desc fun g : G ↦ (A.ρ g).asHom
          comm g := by refine Sigma.hom_ext _ _ fun h ↦ ?_; simp }
      naturality _ _ f := by ext : 1; refine Sigma.hom_ext _ _ fun g ↦ ?_; simp [f.comm g] }
  left_triangle_components X := by
    ext : 1
    refine Sigma.hom_ext _ _ fun h ↦ ?_
    simp only [Functor.comp_obj, freeFunctor_obj, Action.forget_obj, Functor.id_obj,
      Action.comp_hom, ι_freeFunctor_map_hom_assoc, Sigma.ι_comp_desc, ι_freeObj_ρ, mul_one,
      Action.id_hom]
    exact (Category.comp_id _).symm
  right_triangle_components _ := by simp

/-- Definitional characterization of the unit and counit of
`PaperLib.Action.freeAdjunction V G`. -/
theorem freeAdjunction_def (G : Type w) [Monoid G] [HasCoproductsOfShape G V] :
    (∀ X : V, (freeAdjunction V G).unit.app X = Sigma.ι (fun _ : G ↦ X) 1) ∧
      ∀ A : Action V G,
        ((freeAdjunction V G).counit.app A).hom = Sigma.desc fun g : G ↦ (A.ρ g).asHom :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The unit of `PaperLib.Action.freeAdjunction V G` at `X` is the `1`-summand coprojection. -/
@[simp, reassoc]
theorem freeAdjunction_unit_app (G : Type w) [Monoid G] [HasCoproductsOfShape G V] (X : V) :
    (freeAdjunction V G).unit.app X = Sigma.ι (fun _ : G ↦ X) 1 := by rfl

/-- Precomposing the counit of `PaperLib.Action.freeAdjunction V G` with the `g`-summand
coprojection recovers `(A.ρ g).asHom`. -/
@[reassoc (attr := simp)]
theorem ι_freeAdjunction_counit_app_hom {G : Type w} [Monoid G] [HasCoproductsOfShape G V]
    (A : Action V G) (g : G) :
    Sigma.ι (fun _ : G ↦ A.V) g ≫ ((freeAdjunction V G).counit.app A).hom = (A.ρ g).asHom :=
  Sigma.ι_comp_desc _ g

/-- Forward hom-set equivalence of `PaperLib.Action.freeAdjunction V G`: precomposition with the
`1`-summand coprojection. -/
@[simp]
theorem freeAdjunction_homEquiv_apply {G : Type w} [Monoid G] [HasCoproductsOfShape G V]
    {X : V} {A : Action V G} (f : (freeFunctor V G).obj X ⟶ A) :
    dsimp% (freeAdjunction V G).homEquiv X A f = Sigma.ι (fun _ : G ↦ X) 1 ≫ f.hom := by rfl

/-- Inverse hom-set equivalence of `PaperLib.Action.freeAdjunction V G` evaluated on the
`g`-summand. -/
@[reassoc (attr := simp)]
theorem ι_freeAdjunction_homEquiv_symm_apply_hom {G : Type w} [Monoid G]
    [HasCoproductsOfShape G V] {X : V} {A : Action V G}
    (f : X ⟶ (Action.forget V G).obj A) (g : G) :
    dsimp% Sigma.ι (fun _ : G ↦ X) g ≫ (((freeAdjunction V G).homEquiv X A).symm f).hom =
      f ≫ (A.ρ g).asHom := by
  change Sigma.ι (fun _ : G ↦ X) g ≫
    ((freeFunctor V G).map f ≫ (freeAdjunction V G).counit.app A).hom = f ≫ (A.ρ g).asHom
  simp

/-- `PaperLib.Action.freeFunctor V G` is a left adjoint whenever `V` has `G`-indexed coproducts. -/
instance isLeftAdjoint_freeFunctor (G : Type w) [Monoid G] [HasCoproductsOfShape G V] :
    (freeFunctor V G).IsLeftAdjoint :=
  (freeAdjunction V G).isLeftAdjoint

/-- When `Action.forget V G` preserves epimorphisms, `PaperLib.Action.freeFunctor V G` preserves
projective objects. -/
instance preservesProjectiveObjects_freeFunctor (G : Type w) [Monoid G]
    [HasCoproductsOfShape G V] [(Action.forget V G).PreservesEpimorphisms] :
    (freeFunctor V G).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms (freeAdjunction V G)

/-- Whenever `Action.forget V G` preserves epimorphisms and `P : V` is projective, the free
`G`-action `(PaperLib.Action.freeFunctor V G).obj P` is projective in `Action V G`. -/
theorem projective_freeFunctor_obj {G : Type w} [Monoid G] [HasCoproductsOfShape G V]
    (P : V) [Projective P] [(Action.forget V G).PreservesEpimorphisms] :
    Projective ((freeFunctor V G).obj P) :=
  (freeAdjunction V G).map_projective P inferInstance

/-- Object-level form of `PaperLib.Action.projective_freeFunctor_obj` for
`PaperLib.Action.freeObj G P`. -/
theorem projective_freeObj {G : Type w} [Monoid G] [HasCoproductsOfShape G V]
    (P : V) [Projective P] [(Action.forget V G).PreservesEpimorphisms] :
    Projective (freeObj G P) :=
  projective_freeFunctor_obj P

end Free
/-! ### Power cofree actions and the forget–cofree right adjunction -/
section Cofree
variable {V : Type u} [Category.{v} V]

/-- The cofree `G`-action on `X : V`, realized on the `G`-indexed power `∏ᶜ fun _ : G ↦ X` with
right-translation action whose `h`-projection after `g : G` is the `(h * g)`-projection. -/
@[expose, implicit_reducible]
noncomputable def cofreeObj (G : Type w) [Monoid G] [HasProductsOfShape G V] (X : V) :
    Action V G where
  V := ∏ᶜ fun _ : G ↦ X
  ρ :=
    { toFun g := .of (Pi.lift fun h : G ↦ Pi.π (fun _ : G ↦ X) (h * g))
      map_one' := by ext : 1; refine Pi.hom_ext _ _ fun h ↦ ?_; simp
      map_mul' g₁ g₂ := by ext : 1; refine Pi.hom_ext _ _ fun h ↦ ?_; simp [mul_assoc] }

/-- Definitional characterization of the underlying object and right-translation action of
`PaperLib.Action.cofreeObj G X`. -/
theorem cofreeObj_def (G : Type w) [Monoid G] [HasProductsOfShape G V] (X : V) :
    (cofreeObj G X).V = (∏ᶜ fun _ : G ↦ X) ∧
      ∀ g : G, ((cofreeObj G X).ρ g).asHom = Pi.lift fun h : G ↦ Pi.π (fun _ : G ↦ X) (h * g) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The underlying object of `PaperLib.Action.cofreeObj G X` is the `G`-indexed power
`∏ᶜ fun _ : G ↦ X`. -/
theorem cofreeObj_V (G : Type w) [Monoid G] [HasProductsOfShape G V] (X : V) :
    (cofreeObj G X).V = ∏ᶜ fun _ : G ↦ X := rfl

/-- Postcomposing the `g`-action on `PaperLib.Action.cofreeObj G X` with the `h`-projection gives
the `(h * g)`-projection. -/
@[reassoc (attr := simp)]
theorem cofreeObj_ρ_π {G : Type w} [Monoid G] [HasProductsOfShape G V] (X : V) (g h : G) :
    ((cofreeObj G X).ρ g).asHom ≫ Pi.π (fun _ : G ↦ X) h = Pi.π (fun _ : G ↦ X) (h * g) :=
  Pi.lift_comp_π _ h

variable (V) in
/-- The cofree `G`-action functor `V ⥤ Action V G` sending `X` to `PaperLib.Action.cofreeObj G X`
and `u : X ⟶ Y` to `Limits.Pi.map (fun _ : G ↦ u)`. -/
@[expose, implicit_reducible]
noncomputable def cofreeFunctor (G : Type w) [Monoid G] [HasProductsOfShape G V] :
    V ⥤ Action V G where
  obj X := cofreeObj G X
  map u :=
    { hom := Limits.Pi.map fun _ : G ↦ u
      comm g := by refine Pi.hom_ext _ _ fun h ↦ ?_; simp }
  map_id _ := by ext : 1; exact Limits.Pi.map_id
  map_comp _ _ := by ext : 1; refine Pi.hom_ext _ _ fun h ↦ ?_; simp

/-- Definitional characterization of `PaperLib.Action.cofreeFunctor V G` on objects and
morphisms. -/
theorem cofreeFunctor_def (G : Type w) [Monoid G] [HasProductsOfShape G V] :
    (∀ X : V, (cofreeFunctor V G).obj X = cofreeObj G X) ∧
      ∀ {X Y : V} (u : X ⟶ Y),
        ((cofreeFunctor V G).map u).hom = Limits.Pi.map fun _ : G ↦ u :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- On objects, `PaperLib.Action.cofreeFunctor V G` sends `X` to `PaperLib.Action.cofreeObj G X`. -/
@[simp]
theorem cofreeFunctor_obj (G : Type w) [Monoid G] [HasProductsOfShape G V] (X : V) :
    (cofreeFunctor V G).obj X = cofreeObj G X := rfl

/-- The underlying object of `(PaperLib.Action.cofreeFunctor V G).obj X` is `∏ᶜ fun _ : G ↦ X`. -/
theorem cofreeFunctor_obj_V (G : Type w) [Monoid G] [HasProductsOfShape G V] (X : V) :
    ((cofreeFunctor V G).obj X).V = ∏ᶜ fun _ : G ↦ X := rfl

/-- Product projection compatibility for `(PaperLib.Action.cofreeFunctor V G).map u`. -/
@[reassoc (attr := simp)]
theorem cofreeFunctor_map_hom_π {G : Type w} [Monoid G] [HasProductsOfShape G V]
    {X Y : V} (u : X ⟶ Y) (h : G) :
    ((cofreeFunctor V G).map u).hom ≫ Pi.π (fun _ : G ↦ Y) h = Pi.π (fun _ : G ↦ X) h ≫ u :=
  Limits.Pi.map_π (fun _ : G ↦ u) h

variable (V) in
/-- `Action.forget V G` is left adjoint to the power cofree functor
`PaperLib.Action.cofreeFunctor V G`, with unit lifting `g ↦ (A.ρ g).asHom` into the `G`-indexed
power and counit projecting at `1`. -/
noncomputable def cofreeAdjunction (G : Type w) [Monoid G] [HasProductsOfShape G V] :
    Action.forget V G ⊣ cofreeFunctor V G where
  unit :=
    { app A :=
        { hom := Pi.lift fun g : G ↦ (A.ρ g).asHom
          comm g := by refine Pi.hom_ext _ _ fun h ↦ ?_; simp }
      naturality _ _ f := by ext : 1; refine Pi.hom_ext _ _ fun g ↦ ?_; simp [f.comm g] }
  counit :=
    { app X := Pi.π (fun _ : G ↦ X) 1
      naturality _ _ u := Limits.Pi.map_π (fun _ : G ↦ u) 1 }
  left_triangle_components _ := by simp
  right_triangle_components X := by
    ext : 1
    refine Pi.hom_ext _ _ fun h ↦ ?_
    simp only [Functor.id_obj, Functor.comp_obj, cofreeFunctor_obj, Action.forget_obj,
      Action.comp_hom, Category.assoc, cofreeFunctor_map_hom_π, Pi.lift_comp_π_assoc,
      cofreeObj_ρ_π, one_mul, Action.id_hom]
    exact (Category.id_comp _).symm

/-- Definitional characterization of the unit and counit of
`PaperLib.Action.cofreeAdjunction V G`. -/
theorem cofreeAdjunction_def (G : Type w) [Monoid G] [HasProductsOfShape G V] :
    (∀ A : Action V G,
        ((cofreeAdjunction V G).unit.app A).hom = Pi.lift fun g : G ↦ (A.ρ g).asHom) ∧
      ∀ X : V, (cofreeAdjunction V G).counit.app X = Pi.π (fun _ : G ↦ X) 1 :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Postcomposing the unit of `PaperLib.Action.cofreeAdjunction V G` with the `g`-projection
recovers `(A.ρ g).asHom`. -/
@[reassoc (attr := simp)]
theorem cofreeAdjunction_unit_app_hom_π {G : Type w} [Monoid G] [HasProductsOfShape G V]
    (A : Action V G) (g : G) :
    ((cofreeAdjunction V G).unit.app A).hom ≫ Pi.π (fun _ : G ↦ A.V) g = (A.ρ g).asHom :=
  Pi.lift_comp_π _ g

/-- The counit of `PaperLib.Action.cofreeAdjunction V G` at `X` is the `1`-factor projection. -/
@[simp, reassoc]
theorem cofreeAdjunction_counit_app (G : Type w) [Monoid G] [HasProductsOfShape G V] (X : V) :
    (cofreeAdjunction V G).counit.app X = Pi.π (fun _ : G ↦ X) 1 := by rfl

/-- Forward hom-set equivalence of `PaperLib.Action.cofreeAdjunction V G` projected onto factor
`g`. -/
@[reassoc (attr := simp)]
theorem cofreeAdjunction_homEquiv_apply_hom_π {G : Type w} [Monoid G]
    [HasProductsOfShape G V] {A : Action V G} {X : V}
    (f : (Action.forget V G).obj A ⟶ X) (g : G) :
    dsimp% ((cofreeAdjunction V G).homEquiv A X f).hom ≫ Pi.π (fun _ : G ↦ X) g =
      (A.ρ g).asHom ≫ f := by
  change ((cofreeAdjunction V G).unit.app A ≫ (cofreeFunctor V G).map f).hom ≫
    Pi.π (fun _ : G ↦ X) g = (A.ρ g).asHom ≫ f
  simp

/-- Inverse hom-set equivalence of `PaperLib.Action.cofreeAdjunction V G`: postcomposition with
the `1`-factor projection. -/
@[simp]
theorem cofreeAdjunction_homEquiv_symm_apply {G : Type w} [Monoid G] [HasProductsOfShape G V]
    {A : Action V G} {X : V} (f : A ⟶ (cofreeFunctor V G).obj X) :
    dsimp% ((cofreeAdjunction V G).homEquiv A X).symm f = f.hom ≫ Pi.π (fun _ : G ↦ X) 1 := by rfl

/-- `PaperLib.Action.cofreeFunctor V G` is a right adjoint whenever `V` has `G`-indexed
products. -/
instance isRightAdjoint_cofreeFunctor (G : Type w) [Monoid G] [HasProductsOfShape G V] :
    (cofreeFunctor V G).IsRightAdjoint :=
  (cofreeAdjunction V G).isRightAdjoint

/-- When `Action.forget V G` preserves monomorphisms, `PaperLib.Action.cofreeFunctor V G`
preserves injective objects. -/
instance preservesInjectiveObjects_cofreeFunctor (G : Type w) [Monoid G]
    [HasProductsOfShape G V] [(Action.forget V G).PreservesMonomorphisms] :
    (cofreeFunctor V G).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (cofreeAdjunction V G)

/-- Whenever `Action.forget V G` preserves monomorphisms and `I : V` is injective, the cofree
`G`-action `(PaperLib.Action.cofreeFunctor V G).obj I` is injective in `Action V G`. -/
theorem injective_cofreeFunctor_obj {G : Type w} [Monoid G] [HasProductsOfShape G V]
    (I : V) [Injective I] [(Action.forget V G).PreservesMonomorphisms] :
    Injective ((cofreeFunctor V G).obj I) :=
  (cofreeAdjunction V G).map_injective I inferInstance

/-- Object-level form of `PaperLib.Action.injective_cofreeFunctor_obj` for
`PaperLib.Action.cofreeObj G I`. -/
theorem injective_cofreeObj {G : Type w} [Monoid G] [HasProductsOfShape G V]
    (I : V) [Injective I] [(Action.forget V G).PreservesMonomorphisms] :
    Injective (cofreeObj G I) :=
  injective_cofreeFunctor_obj I

end Cofree
/-! ### Epimorphisms, isomorphisms, and concrete separation witnesses for `G`-sets -/
section ConcreteEpiIso
variable {G : Type v} [Monoid G]

/-- A morphism of `G`-sets is an epimorphism in `Action (Type u) G` if and only if its underlying
map of types is surjective. -/
theorem epi_iff_surjective {A B : Action (Type u) G} (f : A ⟶ B) :
    Epi f ↔ Function.Surjective f.hom :=
  ((Action.forget (Type u) G).epi_map_iff_epi f).symm.trans
    (CategoryTheory.epi_iff_surjective f.hom)

/-- A morphism of `G`-sets is an isomorphism in `Action (Type u) G` if and only if its underlying
map of types is bijective. -/
theorem isIso_iff_bijective {A B : Action (Type u) G} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f.hom :=
  ⟨fun _ ↦
      (CategoryTheory.isIso_iff_bijective ((Action.forget (Type u) G).map f)).mp inferInstance,
    fun h ↦ by
      have : IsIso f.hom := (CategoryTheory.isIso_iff_bijective f.hom).mpr h
      exact Action.isIso_of_hom_isIso f⟩

/-- The category `Action (Type u) G` is balanced: a morphism is an isomorphism if and only if it
is both a monomorphism and an epimorphism. -/
theorem isIso_iff_mono_and_epi {A B : Action (Type u) G} (f : A ⟶ B) :
    IsIso f ↔ Mono f ∧ Epi f := by
  rw [isIso_iff_bijective, TauCeti.mono_action_iff_injective, epi_iff_surjective]
  rfl

end ConcreteEpiIso

section IntSignWitnesses

/-- Absolute value `Int.natAbs : ℤ → ℕ` as a `ℤˣ`-equivariant morphism from `ℤ` with the
multiplicative sign action to `ℕ` with the trivial `ℤˣ`-action. -/
def intSignNatAbsHom : Action.ofMulAction ℤˣ (ℤ : Type) ⟶ Action.trivial ℤˣ (ℕ : Type) where
  hom := ↾Int.natAbs
  comm u := ConcreteCategory.hom_ext _ _ fun (n : ℤ) ↦ by
    change Int.natAbs ((u : ℤ) * n) = Int.natAbs n
    rw [Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp u.isUnit, one_mul]

/-- Applying `PaperLib.Action.intSignNatAbsHom` to `n : ℤ` yields `n.natAbs`. -/
@[simp, grind =]
theorem intSignNatAbsHom_hom_apply (n : ℤ) : intSignNatAbsHom.hom n = n.natAbs := by rfl

/-- `PaperLib.Action.intSignNatAbsHom` is an epimorphism in `Action Type ℤˣ`. -/
theorem epi_intSignNatAbsHom : Epi intSignNatAbsHom :=
  (epi_iff_surjective intSignNatAbsHom).mpr fun (k : ℕ) ↦ ⟨(k : ℤ), Int.natAbs_natCast k⟩

/-- `PaperLib.Action.intSignNatAbsHom` is not a monomorphism in `Action Type ℤˣ`, since `(1 : ℤ)`
and `(-1 : ℤ)` have equal `natAbs`. -/
theorem not_mono_intSignNatAbsHom : ¬ Mono intSignNatAbsHom := by
  rw [TauCeti.mono_action_iff_injective]
  intro hinj
  have h1 : intSignNatAbsHom.hom (1 : ℤ) = intSignNatAbsHom.hom (-1 : ℤ) := rfl
  have heq : (1 : ℤ) = -1 := hinj h1
  omega

/-- `PaperLib.Action.intSignNatAbsHom` is not an isomorphism in `Action Type ℤˣ`. -/
theorem not_isIso_intSignNatAbsHom : ¬ IsIso intSignNatAbsHom := by
  rw [isIso_iff_mono_and_epi]
  exact fun h ↦ not_mono_intSignNatAbsHom h.1

/-- Doubling `n ↦ 2 * n` on `ℤ` as a `ℤˣ`-equivariant endomorphism of `Action.ofMulAction ℤˣ ℤ`. -/
def intSignMulTwoHom : Action.ofMulAction ℤˣ (ℤ : Type) ⟶ Action.ofMulAction ℤˣ (ℤ : Type) where
  hom := ↾fun n : ℤ ↦ 2 * n
  comm u := ConcreteCategory.hom_ext _ _ fun (n : ℤ) ↦ mul_left_comm 2 (u : ℤ) n

/-- Applying `PaperLib.Action.intSignMulTwoHom` to `n : ℤ` yields `2 * n`. -/
@[simp, grind =]
theorem intSignMulTwoHom_hom_apply (n : ℤ) : intSignMulTwoHom.hom n = 2 * n := by rfl

/-- `PaperLib.Action.intSignMulTwoHom` is a monomorphism in `Action Type ℤˣ`. -/
theorem mono_intSignMulTwoHom : Mono intSignMulTwoHom :=
  (TauCeti.mono_action_iff_injective intSignMulTwoHom).mpr fun a b hab ↦ by
    let a' : ℤ := a
    let b' : ℤ := b
    have h : 2 * a' = 2 * b' := hab
    have heq : a' = b' := by omega
    exact heq

/-- `PaperLib.Action.intSignMulTwoHom` is not an epimorphism in `Action Type ℤˣ`, since `1 : ℤ`
is odd. -/
theorem not_epi_intSignMulTwoHom : ¬ Epi intSignMulTwoHom := by
  rw [epi_iff_surjective]
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj (1 : ℤ)
  let m : ℤ := n
  have hm : 2 * m = 1 := hn
  omega

/-- `PaperLib.Action.intSignMulTwoHom` is not an isomorphism in `Action Type ℤˣ`. -/
theorem not_isIso_intSignMulTwoHom : ¬ IsIso intSignMulTwoHom := by
  rw [isIso_iff_mono_and_epi]
  exact fun h ↦ not_epi_intSignMulTwoHom h.2

/-- Nontrivial witness of an epimorphism in `Action Type ℤˣ` between `[Nontrivial]` carriers that
is not a monomorphism. -/
theorem exists_nontrivial_epi_not_mono :
    ∃ (A B : Action Type ℤˣ) (f : A ⟶ B),
      Nontrivial A.V ∧ Nontrivial B.V ∧ Epi f ∧ ¬ Mono f :=
  ⟨Action.ofMulAction ℤˣ (ℤ : Type), Action.trivial ℤˣ (ℕ : Type), intSignNatAbsHom,
    inferInstanceAs (Nontrivial ℤ), inferInstanceAs (Nontrivial ℕ),
    epi_intSignNatAbsHom, not_mono_intSignNatAbsHom⟩

/-- Nontrivial witness of a monomorphism in `Action Type ℤˣ` on a `[Nontrivial]` carrier that is
not an epimorphism. -/
theorem exists_nontrivial_mono_not_epi :
    ∃ (A : Action Type ℤˣ) (f : A ⟶ A),
      Nontrivial A.V ∧ Mono f ∧ ¬ Epi f :=
  ⟨Action.ofMulAction ℤˣ (ℤ : Type), intSignMulTwoHom,
    inferInstanceAs (Nontrivial ℤ), mono_intSignMulTwoHom, not_epi_intSignMulTwoHom⟩

end IntSignWitnesses
/-! ### Concrete Yoneda corepresentability and endomorphisms of `Action.leftRegular G` -/
section ConcreteYoneda
variable {G : Type u} [Monoid G]

/-- Evaluation at `1 : G` gives an equivalence `(Action.leftRegular G ⟶ A) ≃ A.V` whose inverse
sends `x : A.V` to its equivariant orbit map `Action.leftRegularHom x`. -/
def leftRegularHomEquiv (A : Action (Type u) G) : (Action.leftRegular G ⟶ A) ≃ A.V where
  toFun f := f.hom (1 : G)
  invFun x := Action.leftRegularHom (x : ToType A)
  left_inv f := Action.leftRegularHom_hom_one f
  right_inv x := (Action.leftRegularHom_hom_apply (x : ToType A) (1 : G)).trans
    (@one_smul G (ToType A) _ _ x)

/-- Definitional characterization of the forward and inverse maps of
`PaperLib.Action.leftRegularHomEquiv A`. -/
theorem leftRegularHomEquiv_def (A : Action (Type u) G) :
    (∀ f : Action.leftRegular G ⟶ A, leftRegularHomEquiv A f = f.hom (1 : G)) ∧
      ∀ x : A.V, (leftRegularHomEquiv A).symm x = Action.leftRegularHom (x : ToType A) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Applying `PaperLib.Action.leftRegularHomEquiv A` to `f` evaluates `f.hom` at `1 : G`. -/
@[simp, grind =]
theorem leftRegularHomEquiv_apply {A : Action (Type u) G} (f : Action.leftRegular G ⟶ A) :
    leftRegularHomEquiv A f = f.hom (1 : G) := by rfl

/-- The inverse of `PaperLib.Action.leftRegularHomEquiv A` sends `x : A.V` to
`Action.leftRegularHom x`. -/
@[simp, grind =]
theorem leftRegularHomEquiv_symm_apply {A : Action (Type u) G} (x : A.V) :
    (leftRegularHomEquiv A).symm x = Action.leftRegularHom (x : ToType A) := by rfl

/-- Naturality of `PaperLib.Action.leftRegularHomEquiv` with respect to equivariant morphisms. -/
theorem leftRegularHomEquiv_comp {A B : Action (Type u) G}
    (f : Action.leftRegular G ⟶ A) (u : A ⟶ B) :
    leftRegularHomEquiv B (f ≫ u) = u.hom (leftRegularHomEquiv A f) := by rfl

variable (G)

/-- Natural isomorphism `coyoneda.obj (op (Action.leftRegular G)) ≅ Action.forget (Type u) G`
exhibiting `Action.leftRegular G` as corepresenting the forgetful functor on `G`-sets. -/
def coyonedaLeftRegularIsoForget :
    coyoneda.obj (Opposite.op (Action.leftRegular G)) ≅ Action.forget (Type u) G :=
  NatIso.ofComponents (fun A ↦ (leftRegularHomEquiv A).toIso) fun _ ↦ rfl

/-- Definitional characterization of the component of
`PaperLib.Action.coyonedaLeftRegularIsoForget G` at `A`. -/
theorem coyonedaLeftRegularIsoForget_def (A : Action (Type u) G) :
    (coyonedaLeftRegularIsoForget G).app A = (leftRegularHomEquiv A).toIso := by rfl

/-- The forward component of `PaperLib.Action.coyonedaLeftRegularIsoForget G` at `A` is
`TypeCat.ofHom (leftRegularHomEquiv A)`. -/
@[simp]
theorem coyonedaLeftRegularIsoForget_hom_app (A : Action (Type u) G) :
    (coyonedaLeftRegularIsoForget G).hom.app A = TypeCat.ofHom (leftRegularHomEquiv A) := by rfl

/-- The inverse component of `PaperLib.Action.coyonedaLeftRegularIsoForget G` at `A` is
`TypeCat.ofHom (leftRegularHomEquiv A).symm`. -/
@[simp]
theorem coyonedaLeftRegularIsoForget_inv_app (A : Action (Type u) G) :
    (coyonedaLeftRegularIsoForget G).inv.app A = TypeCat.ofHom (leftRegularHomEquiv A).symm := by
  rfl

/-- Bundled `Functor.CorepresentableBy` witness that `Action.forget (Type u) G` is corepresented
by `Action.leftRegular G`. -/
def forgetCorepresentableByLeftRegular :
    (Action.forget (Type u) G).CorepresentableBy (Action.leftRegular G) where
  homEquiv {A} := leftRegularHomEquiv A
  homEquiv_comp _ _ := rfl

/-- The `homEquiv` of `PaperLib.Action.forgetCorepresentableByLeftRegular G` at `A` is
`PaperLib.Action.leftRegularHomEquiv A`. -/
@[simp]
theorem forgetCorepresentableByLeftRegular_homEquiv (A : Action (Type u) G) :
    (forgetCorepresentableByLeftRegular G).homEquiv (Y := A) = leftRegularHomEquiv A := by rfl

/-- Monoid isomorphism `End (Action.leftRegular G) ≃* Gᵐᵒᵖ` sending an equivariant endomorphism
`f` to `MulOpposite.op (f.asHom.hom 1)` and `MulOpposite.op g` to right multiplication
`a ↦ a * g` (`Action.leftRegularHom g`). -/
def endLeftRegularMulEquiv : End (Action.leftRegular G) ≃* Gᵐᵒᵖ where
  toFun f := MulOpposite.op (show G from f.asHom.hom (1 : G))
  invFun g := .of (Action.leftRegularHom (A := Action.leftRegular G) g.unop)
  left_inv f := End.ext (Action.leftRegularHom_hom_one f.asHom)
  right_inv g := by
    apply MulOpposite.unop_injective
    exact (Action.leftRegularHom_hom_apply (A := Action.leftRegular G) g.unop (1 : G)).trans
      (one_mul g.unop)
  map_mul' f₁ f₂ := by
    apply MulOpposite.unop_injective
    let b : G := f₂.asHom.hom (1 : G)
    have hcomm := Action.hom_comm_apply f₁.asHom b (1 : G)
    have hb : (Action.leftRegular G).ρ b (1 : G) = b := mul_one b
    rw [hb] at hcomm
    exact hcomm

/-- Definitional characterization of the forward and inverse maps of
`PaperLib.Action.endLeftRegularMulEquiv G`. -/
theorem endLeftRegularMulEquiv_def :
    (∀ f : End (Action.leftRegular G),
        endLeftRegularMulEquiv G f = MulOpposite.op (show G from f.asHom.hom (1 : G))) ∧
      ∀ g : Gᵐᵒᵖ,
        ((endLeftRegularMulEquiv G).symm g).asHom =
          Action.leftRegularHom (A := Action.leftRegular G) g.unop :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Applying `PaperLib.Action.endLeftRegularMulEquiv G` to `f` yields
`MulOpposite.op (f.asHom.hom 1)`. -/
@[simp]
theorem endLeftRegularMulEquiv_apply (f : End (Action.leftRegular G)) :
    endLeftRegularMulEquiv G f = MulOpposite.op (show G from f.asHom.hom (1 : G)) := by rfl

/-- The inverse of `PaperLib.Action.endLeftRegularMulEquiv G` sends `g : Gᵐᵒᵖ` to the
endomorphism `Action.leftRegularHom g.unop`. -/
@[simp]
theorem endLeftRegularMulEquiv_symm_apply_asHom (g : Gᵐᵒᵖ) :
    ((endLeftRegularMulEquiv G).symm g).asHom =
      Action.leftRegularHom (A := Action.leftRegular G) g.unop := by rfl

variable {G} in
/-- Applying `(PaperLib.Action.endLeftRegularMulEquiv G).symm (MulOpposite.op g)` at `a : G`
multiplies on the right by `g`. -/
theorem endLeftRegularMulEquiv_symm_apply_hom_apply (g a : G) :
    (((endLeftRegularMulEquiv G).symm (MulOpposite.op g)).asHom.hom a : G) = a * g :=
  Action.leftRegularHom_hom_apply (A := Action.leftRegular G) g a

end ConcreteYoneda
/-! ### Concrete Cartesian-product free model and function-type cofree model on `Type u` -/
section ConcreteModels
variable (G : Type u) [Monoid G]

/-- Concrete free `G`-set on `X : Type u`, with carrier `G × X` and left-translation action
`g • (h, x) = (g * h, x)` on the first coordinate. -/
@[expose, implicit_reducible]
def freeTypeObj (X : Type u) : Action (Type u) G where
  V := G × X
  ρ :=
    { toFun g := .of (↾fun p : G × X ↦ (g * p.1, p.2))
      map_one' := End.ext <| ConcreteCategory.hom_ext _ _ fun ⟨h, _⟩ ↦ Prod.ext (one_mul h) rfl
      map_mul' g₁ g₂ :=
        End.ext <| ConcreteCategory.hom_ext _ _ fun ⟨h, _⟩ ↦ Prod.ext (mul_assoc g₁ g₂ h) rfl }

/-- Definitional characterization of the carrier and left-translation action of
`PaperLib.Action.freeTypeObj G X`. -/
theorem freeTypeObj_def (X : Type u) :
    (freeTypeObj G X).V = (G × X) ∧
      ∀ (g : G) (p : G × X), (freeTypeObj G X).ρ g p = (g * p.1, p.2) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- The underlying type of `PaperLib.Action.freeTypeObj G X` is `G × X`. -/
theorem freeTypeObj_V (X : Type u) : (freeTypeObj G X).V = (G × X) := rfl

variable {G} in
/-- Pointwise formula for the left-translation action on `PaperLib.Action.freeTypeObj G X`. -/
@[simp, grind =]
theorem freeTypeObj_ρ_apply (X : Type u) (g : G) (p : G × X) :
    (freeTypeObj G X).ρ g p = (g * p.1, p.2) := rfl

/-- Concrete free `G`-set functor `Type u ⥤ Action (Type u) G` sending `X` to `G × X` and
`f : X ⟶ Y` to `(h, x) ↦ (h, f x)`. -/
@[expose, implicit_reducible]
def freeTypeFunctor : Type u ⥤ Action (Type u) G where
  obj X := freeTypeObj G X
  map f := { hom := ↾fun p : G × _ ↦ (p.1, f p.2), comm _ := rfl }

/-- Definitional characterization of `PaperLib.Action.freeTypeFunctor G` on objects and
morphisms. -/
theorem freeTypeFunctor_def :
    (∀ X : Type u, (freeTypeFunctor G).obj X = freeTypeObj G X) ∧
      ∀ {X Y : Type u} (f : X ⟶ Y) (p : G × X),
        ((freeTypeFunctor G).map f).hom p = (p.1, f p.2) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- On objects, `PaperLib.Action.freeTypeFunctor G` sends `X` to
`PaperLib.Action.freeTypeObj G X`. -/
@[simp]
theorem freeTypeFunctor_obj (X : Type u) : (freeTypeFunctor G).obj X = freeTypeObj G X := rfl

/-- The underlying type of `(PaperLib.Action.freeTypeFunctor G).obj X` is `G × X`. -/
theorem freeTypeFunctor_obj_V (X : Type u) : ((freeTypeFunctor G).obj X).V = (G × X) := rfl

variable {G} in
/-- Pointwise evaluation of `(PaperLib.Action.freeTypeFunctor G).map f` on `G × X`. -/
@[simp]
theorem freeTypeFunctor_map_hom_apply {X Y : Type u} (f : X ⟶ Y) (p : G × X) :
    dsimp% ((freeTypeFunctor G).map f).hom p = (p.1, f p.2) := rfl

/-- Objectwise isomorphism `PaperLib.Action.freeObj G X ≅ PaperLib.Action.freeTypeObj G X`
identifying the `G`-indexed copower in `Type u` with `G × X`. -/
noncomputable def freeObjIsoFreeTypeObj (X : Type u) : freeObj G X ≅ freeTypeObj G X where
  hom :=
    { hom := Sigma.desc fun h : G ↦ ↾fun x : X ↦ (h, x)
      comm g := by
        refine Sigma.hom_ext _ _ fun h ↦ ?_
        rw [ι_freeObj_ρ_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        rfl }
  inv :=
    { hom := ↾fun p : G × X ↦ Sigma.ι (fun _ : G ↦ X) p.1 p.2
      comm g := ConcreteCategory.hom_ext _ _ fun ⟨h, x⟩ ↦
        (ConcreteCategory.congr_hom (ι_freeObj_ρ X g h) x).symm }
  hom_inv_id := by
    ext : 1
    refine Sigma.hom_ext _ _ fun h ↦ ?_
    rw [Action.comp_hom, Sigma.ι_comp_desc_assoc]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  inv_hom_id := by
    ext : 1
    refine ConcreteCategory.hom_ext _ _ fun ⟨h, x⟩ ↦ ?_
    exact ConcreteCategory.congr_hom (Sigma.ι_comp_desc (fun k : G ↦ ↾fun y : X ↦ (k, y)) h) x

/-- Canonical natural isomorphism between `PaperLib.Action.freeFunctor (Type u) G` and
`PaperLib.Action.freeTypeFunctor G`. -/
noncomputable def freeFunctorIsoFreeType : freeFunctor (Type u) G ≅ freeTypeFunctor G :=
  NatIso.ofComponents (freeObjIsoFreeTypeObj G) fun {X Y} u ↦ by
    ext : 1
    refine Sigma.hom_ext _ _ fun h ↦ ?_
    change Sigma.ι (fun _ : G ↦ X) h ≫ ((freeFunctor (Type u) G).map u).hom ≫
      (freeObjIsoFreeTypeObj G Y).hom.hom =
      Sigma.ι (fun _ : G ↦ X) h ≫ (freeObjIsoFreeTypeObj G X).hom.hom ≫
        ((freeTypeFunctor G).map u).hom
    rw [ι_freeFunctor_map_hom_assoc]
    change u ≫ Sigma.ι (fun _ : G ↦ Y) h ≫ Sigma.desc (fun k : G ↦ ↾fun y : Y ↦ (k, y)) =
      Sigma.ι (fun _ : G ↦ X) h ≫ Sigma.desc (fun k : G ↦ ↾fun x : X ↦ (k, x)) ≫
        ((freeTypeFunctor G).map u).hom
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    rfl

/-- Definitional characterization of the forward and inverse components of
`PaperLib.Action.freeFunctorIsoFreeType G` at `X`. -/
theorem freeFunctorIsoFreeType_def (X : Type u) :
    (∀ h : G,
        Sigma.ι (fun _ : G ↦ X) h ≫ ((freeFunctorIsoFreeType G).hom.app X).hom =
          ↾fun x : X ↦ (h, x)) ∧
      ∀ p : G × X,
        ((freeFunctorIsoFreeType G).inv.app X).hom p = Sigma.ι (fun _ : G ↦ X) p.1 p.2 :=
  ⟨fun h ↦ Sigma.ι_comp_desc _ h, fun _ ↦ rfl⟩

variable {G} in
/-- Precomposing the forward component of `PaperLib.Action.freeFunctorIsoFreeType G` at `X` with
the `h`-summand coprojection yields `x ↦ (h, x)`. -/
@[reassoc (attr := simp)]
theorem ι_freeFunctorIsoFreeType_hom_app_hom (X : Type u) (h : G) :
    Sigma.ι (fun _ : G ↦ X) h ≫ ((freeFunctorIsoFreeType G).hom.app X).hom =
      ↾fun x : X ↦ (h, x) :=
  Sigma.ι_comp_desc _ h

variable {G} in
/-- Pointwise evaluation of the inverse component of `PaperLib.Action.freeFunctorIsoFreeType G`
at `X`. -/
@[simp]
theorem freeFunctorIsoFreeType_inv_app_hom_apply (X : Type u) (p : G × X) :
    dsimp% ((freeFunctorIsoFreeType G).inv.app X).hom p = Sigma.ι (fun _ : G ↦ X) p.1 p.2 := by rfl

/-- Concrete isomorphism `PaperLib.Action.freeTypeObj G PUnit ≅ Action.leftRegular G` via
projection onto the `G` factor. -/
def freeTypePUnitIsoLeftRegular : freeTypeObj G PUnit ≅ Action.leftRegular G :=
  Action.mkIso (Equiv.prodPUnit G).toIso fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, ⟨⟩⟩ ↦ rfl

variable {G} in
/-- The forward morphism of `PaperLib.Action.freeTypePUnitIsoLeftRegular G` projects
`p : G × PUnit` to `p.1`. -/
@[simp]
theorem freeTypePUnitIsoLeftRegular_hom_hom_apply (p : G × PUnit) :
    (freeTypePUnitIsoLeftRegular G).hom.hom p = p.1 := by rfl

variable {G} in
/-- The inverse morphism of `PaperLib.Action.freeTypePUnitIsoLeftRegular G` sends `g : G` to
`(g, PUnit.unit)`. -/
@[simp]
theorem freeTypePUnitIsoLeftRegular_inv_hom_apply (g : G) :
    (freeTypePUnitIsoLeftRegular G).inv.hom g = (g, PUnit.unit) := by rfl

/-- The free `G`-set on a one-point type `(PaperLib.Action.freeFunctor (Type u) G).obj PUnit` is
canonically isomorphic to the left regular `G`-set `Action.leftRegular G`. -/
noncomputable def freeFunctorPUnitIsoLeftRegular :
    (freeFunctor (Type u) G).obj PUnit ≅ Action.leftRegular G :=
  (freeFunctorIsoFreeType G).app PUnit ≪≫ freeTypePUnitIsoLeftRegular G

/-- Definitional characterization of the forward and inverse morphisms of
`PaperLib.Action.freeFunctorPUnitIsoLeftRegular G`. -/
theorem freeFunctorPUnitIsoLeftRegular_def :
    (∀ g : G,
        Sigma.ι (fun _ : G ↦ PUnit) g ≫ (freeFunctorPUnitIsoLeftRegular G).hom.hom =
          ↾fun _ : PUnit ↦ g) ∧
      ∀ g : G,
        (freeFunctorPUnitIsoLeftRegular G).inv.hom g =
          Sigma.ι (fun _ : G ↦ PUnit) g PUnit.unit :=
  ⟨fun g ↦ by
      change Sigma.ι (fun _ : G ↦ PUnit) g ≫
        (((freeFunctorIsoFreeType G).hom.app PUnit).hom ≫
          (freeTypePUnitIsoLeftRegular G).hom.hom) = ↾fun _ : PUnit ↦ g
      rw [ι_freeFunctorIsoFreeType_hom_app_hom_assoc]
      rfl,
    fun _ ↦ rfl⟩

variable {G} in
/-- Precomposing the forward morphism of `PaperLib.Action.freeFunctorPUnitIsoLeftRegular G` with
the `g`-summand coprojection yields the constant map `g`. -/
@[reassoc (attr := simp)]
theorem ι_freeFunctorPUnitIsoLeftRegular_hom_hom (g : G) :
    Sigma.ι (fun _ : G ↦ PUnit) g ≫ (freeFunctorPUnitIsoLeftRegular G).hom.hom =
      ↾fun _ : PUnit ↦ g :=
  (freeFunctorPUnitIsoLeftRegular_def G).1 g

variable {G} in
/-- Pointwise evaluation of the inverse morphism of
`PaperLib.Action.freeFunctorPUnitIsoLeftRegular G`. -/
@[simp]
theorem freeFunctorPUnitIsoLeftRegular_inv_hom_apply (g : G) :
    dsimp% (freeFunctorPUnitIsoLeftRegular G).inv.hom g =
      Sigma.ι (fun _ : G ↦ PUnit) g PUnit.unit := by rfl

/-- Concrete cofree `G`-set on `X : Type u`, with carrier `G → X` and right-translation action
`(g • ψ) h = ψ (h * g)`. -/
@[expose, implicit_reducible]
def cofreeTypeObj (X : Type u) : Action (Type u) G where
  V := G → X
  ρ :=
    { toFun g := .of (↾fun (ψ : G → X) (h : G) ↦ ψ (h * g))
      map_one' := End.ext <| ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun h ↦
        congrArg ψ (mul_one h)
      map_mul' g₁ g₂ := End.ext <| ConcreteCategory.hom_ext _ _ fun ψ ↦ funext fun h ↦
        congrArg ψ (mul_assoc h g₁ g₂).symm }

/-- Definitional characterization of the carrier and right-translation action of
`PaperLib.Action.cofreeTypeObj G X`. -/
theorem cofreeTypeObj_def (X : Type u) :
    (cofreeTypeObj G X).V = (G → X) ∧
      ∀ (g : G) (ψ : G → X) (h : G), (cofreeTypeObj G X).ρ g ψ h = ψ (h * g) :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- The underlying type of `PaperLib.Action.cofreeTypeObj G X` is `G → X`. -/
theorem cofreeTypeObj_V (X : Type u) : (cofreeTypeObj G X).V = (G → X) := rfl

variable {G} in
/-- Pointwise formula for the right-translation action on `PaperLib.Action.cofreeTypeObj G X`. -/
@[simp, grind =]
theorem cofreeTypeObj_ρ_apply (X : Type u) (g : G) (ψ : G → X) (h : G) :
    (cofreeTypeObj G X).ρ g ψ h = ψ (h * g) := rfl

/-- Concrete cofree `G`-set functor `Type u ⥤ Action (Type u) G` sending `X` to `G → X` and
`f : X ⟶ Y` to postcomposition `ψ ↦ f ∘ ψ`. -/
@[expose, implicit_reducible]
def cofreeTypeFunctor : Type u ⥤ Action (Type u) G where
  obj X := cofreeTypeObj G X
  map f := { hom := ↾fun (ψ : G → _) (h : G) ↦ f (ψ h), comm _ := rfl }

/-- Definitional characterization of `PaperLib.Action.cofreeTypeFunctor G` on objects and
morphisms. -/
theorem cofreeTypeFunctor_def :
    (∀ X : Type u, (cofreeTypeFunctor G).obj X = cofreeTypeObj G X) ∧
      ∀ {X Y : Type u} (f : X ⟶ Y) (ψ : G → X) (h : G),
        ((cofreeTypeFunctor G).map f).hom ψ h = f (ψ h) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- On objects, `PaperLib.Action.cofreeTypeFunctor G` sends `X` to
`PaperLib.Action.cofreeTypeObj G X`. -/
@[simp]
theorem cofreeTypeFunctor_obj (X : Type u) : (cofreeTypeFunctor G).obj X = cofreeTypeObj G X := rfl

/-- The underlying type of `(PaperLib.Action.cofreeTypeFunctor G).obj X` is `G → X`. -/
theorem cofreeTypeFunctor_obj_V (X : Type u) : ((cofreeTypeFunctor G).obj X).V = (G → X) := rfl

variable {G} in
/-- Pointwise evaluation of `(PaperLib.Action.cofreeTypeFunctor G).map f` on `G → X`. -/
@[simp]
theorem cofreeTypeFunctor_map_hom_apply {X Y : Type u} (f : X ⟶ Y) (ψ : G → X) (h : G) :
    dsimp% ((cofreeTypeFunctor G).map f).hom ψ h = f (ψ h) := rfl

/-- Objectwise isomorphism `PaperLib.Action.cofreeObj G X ≅ PaperLib.Action.cofreeTypeObj G X`
identifying the `G`-indexed power in `Type u` with `G → X`. -/
noncomputable def cofreeObjIsoCofreeTypeObj (X : Type u) : cofreeObj G X ≅ cofreeTypeObj G X where
  hom :=
    { hom := ↾fun p (h : G) ↦ Pi.π (fun _ : G ↦ X) h p
      comm g := ConcreteCategory.hom_ext _ _ fun p ↦ funext fun h ↦
        ConcreteCategory.congr_hom (cofreeObj_ρ_π X g h) p }
  inv :=
    { hom := Pi.lift fun h : G ↦ ↾fun ψ : G → X ↦ ψ h
      comm g := by
        refine Pi.hom_ext _ _ fun h ↦ ?_
        rw [Category.assoc, Category.assoc, cofreeObj_ρ_π, Pi.lift_comp_π, Pi.lift_comp_π]
        rfl }
  hom_inv_id := by
    ext : 1
    refine Pi.hom_ext _ _ fun h ↦ ?_
    rw [Action.comp_hom, Category.assoc, Pi.lift_comp_π, Action.id_hom, Category.id_comp]
    rfl
  inv_hom_id := by
    ext : 1
    refine ConcreteCategory.hom_ext _ _ fun (ψ : G → X) ↦ funext fun h ↦ ?_
    exact ConcreteCategory.congr_hom (Pi.lift_comp_π (fun k : G ↦ ↾fun φ : G → X ↦ φ k) h) ψ

/-- Canonical natural isomorphism between `PaperLib.Action.cofreeFunctor (Type u) G` and
`PaperLib.Action.cofreeTypeFunctor G`. -/
noncomputable def cofreeFunctorIsoCofreeType : cofreeFunctor (Type u) G ≅ cofreeTypeFunctor G :=
  NatIso.ofComponents (cofreeObjIsoCofreeTypeObj G) fun {X Y} u ↦ by
    ext : 1
    refine ConcreteCategory.hom_ext _ _ fun p ↦ funext fun h ↦ ?_
    exact ConcreteCategory.congr_hom (cofreeFunctor_map_hom_π u h) p

/-- Definitional characterization of the forward and inverse components of
`PaperLib.Action.cofreeFunctorIsoCofreeType G` at `X`. -/
theorem cofreeFunctorIsoCofreeType_def (X : Type u) :
    (∀ (p : (cofreeObj G X).V) (h : G),
        ((cofreeFunctorIsoCofreeType G).hom.app X).hom p h = Pi.π (fun _ : G ↦ X) h p) ∧
      ∀ h : G,
        ((cofreeFunctorIsoCofreeType G).inv.app X).hom ≫ Pi.π (fun _ : G ↦ X) h =
          ↾fun ψ : G → X ↦ ψ h :=
  ⟨fun _ _ ↦ rfl, fun h ↦ Pi.lift_comp_π _ h⟩

variable {G} in
/-- Pointwise evaluation of the forward component of
`PaperLib.Action.cofreeFunctorIsoCofreeType G` at `X`. -/
@[simp]
theorem cofreeFunctorIsoCofreeType_hom_app_hom_apply (X : Type u)
    (p : (cofreeObj G X).V) (h : G) :
    dsimp% ((cofreeFunctorIsoCofreeType G).hom.app X).hom p h = Pi.π (fun _ : G ↦ X) h p := by rfl

variable {G} in
/-- Postcomposing the inverse component of `PaperLib.Action.cofreeFunctorIsoCofreeType G` at `X`
with the `h`-projection yields evaluation at `h`. -/
@[reassoc (attr := simp)]
theorem cofreeFunctorIsoCofreeType_inv_app_hom_π (X : Type u) (h : G) :
    ((cofreeFunctorIsoCofreeType G).inv.app X).hom ≫ Pi.π (fun _ : G ↦ X) h =
      ↾fun ψ : G → X ↦ ψ h :=
  Pi.lift_comp_π _ h

end ConcreteModels

end PaperLib.Action
