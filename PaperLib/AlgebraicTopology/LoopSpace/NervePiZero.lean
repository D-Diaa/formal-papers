/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.LoopSpace.TwoFoldMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Simplicial Nerves of 2-Fold Monoidal Categories and Eckmann--Hilton Commutativity

This module develops the binary product isomorphism for nerves of categories in `SSet`, the
comparison bijection $\pi_0(N\mathbf{C}) \simeq \pi_0(\mathbf{C})$ between simplicial and
categorical connected components, the Eckmann--Hilton commutativity theorem on $\pi_0(\mathbf{C})$
and $\pi_0(N\mathbf{C})$ for categories equipped with shared-unit $2$-fold monoidal operations,
the external and internal simplicial multiplications and middle-four interchange transformation on
$N\mathbf{C}$, and the discrete $2$-fold monoidal recovery of commutative monoids and the second
homotopy group $\pi_2(X, x_0)$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `CategoryTheory.nerveProdSimplex`, `CategoryTheory.nerveProdCone`,
  `CategoryTheory.nerveProdIsLimit`, `CategoryTheory.nerveProdIso`: binary
  product pairing of composable arrow chains, limiting binary product fan, and canonical
  isomorphism $N(\mathbf{C} \times \mathbf{C}') \cong N\mathbf{C} \times N\mathbf{C}'$ in `SSet`.
* `CategoryTheory.nervePiZeroEquivConnectedComponents`: canonical bijection
  $\pi_0(N\mathbf{C}) \simeq \pi_0(\mathbf{C})$ between simplicial connected components of the
  nerve and zigzag connected components of $\mathbf{C}$.
* `CategoryTheory.connectedComponentsUnit`,
  `CategoryTheory.connectedComponentsBoxMul`,
  `CategoryTheory.connectedComponentsCircMul`,
  `CategoryTheory.connectedComponentsCommMonoid`,
  `CategoryTheory.connectedComponentsCommGroup`,
  `CategoryTheory.nervePiZeroCommMonoid`,
  `CategoryTheory.nervePiZeroMulEquivConnectedComponents`: induced operations and
  commutative monoid (and group) structures on $\pi_0(\mathbf{C})$ and $\pi_0(N\mathbf{C})$.
* `CategoryTheory.nerveBoxHom`, `CategoryTheory.nerveBoxSimplex`,
  `CategoryTheory.nerveUnitSimplex`, `CategoryTheory.nerveCircHom`,
  `CategoryTheory.nerveCircSimplex`,
  `CategoryTheory.nerveSimplexInterchange`: bundled and levelwise external and internal
  simplicial multiplications on $N\mathbf{C}$ and simplicial middle-four interchange.
* `CategoryTheory.discreteConnectedComponentsEquiv`,
  `CategoryTheory.commMonoidConnectedComponentsMulEquiv`,
  `CategoryTheory.homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct`,
  `CategoryTheory.homotopyGroupPiTwoConnectedComponentsMulEquiv`: recovery of commutative
  monoids as $\pi_0(\mathbf{D}(M)) \simeq^* M$ and discrete $2$-fold monoidal instantiation on
  $\pi_2(X, x_0)$.

## Main results

* `CategoryTheory.nerveProdIso_hom_fst`, `CategoryTheory.nerveProdIso_hom_snd`:
  compatibility of the nerve binary product isomorphism with product projections.
* `CategoryTheory.isUnital_connectedComponentsBoxMul`,
  `CategoryTheory.isUnital_connectedComponentsCircMul`,
  `CategoryTheory.connectedComponents_interchange`,
  `CategoryTheory.connectedComponentsBoxMul_eq_connectedComponentsCircMul`,
  `CategoryTheory.connectedComponentsCircMul_comm`: Eckmann--Hilton coincidence and
  commutativity on $\pi_0(\mathbf{C})$.
* `CategoryTheory.nerveBoxSimplex_δ`, `CategoryTheory.nerveBoxSimplex_σ`,
  `CategoryTheory.nerveCircSimplex_δ`, `CategoryTheory.nerveCircSimplex_σ`,
  `CategoryTheory.nerveSimplexInterchange_box_assoc`,
  `CategoryTheory.nerveSimplexInterchange_circ_assoc`,
  `CategoryTheory.nerveSimplexInterchange_box_left_unit`,
  `CategoryTheory.nerveSimplexInterchange_box_right_unit`,
  `CategoryTheory.nerveSimplexInterchange_circ_left_unit`,
  `CategoryTheory.nerveSimplexInterchange_circ_right_unit`: simplicial face/degeneracy
  compatibility and all six vertexwise Balteanu--Fiedorowicz--Schwänzl--Vogt coherence laws.
* `CategoryTheory.exists_ne_nervePiZero_discrete_int`,
  `CategoryTheory.isTwoFoldMonoidal_homotopyGroupPiTwo`: nontriviality witness on
  $\mathbf{D}(\mathbb{Z})$ and coherence of the discrete $2$-fold monoidal structure on
  $\pi_2(X, x_0)$.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser Basel, 2009,
  doi:10.1007/978-3-0346-0189-4.
* C. Balteanu, Z. Fiedorowicz, R. Schwänzl, and R. Vogt, *Iterated monoidal categories*,
  Advances in Mathematics **176** (2003), no. 2, 277–349, doi:10.1016/s0001-8708(03)00065-3.
* B. Eckmann and P. J. Hilton, *Group-like structures in general categories I: Multiplications and
  comultiplications*, Mathematische Annalen **145** (1962), 227–255, doi:10.1007/bf01451367.
* J. Kock, *Note on commutativity in double semigroups and two-fold monoidal categories*, 2006,
  arXiv:math/0608452.

## Tags

simplicial nerve, connected components, Eckmann--Hilton, 2-fold monoidal category, homotopy group
-/

public section

namespace CategoryTheory

open Limits Simplicial Opposite MonoidalCategory

section NerveProductAndPiZero

universe u u₁ v v₁

variable {C : Type u} [Category.{v} C]

/-- Pairing of an $n$-simplex of $N\mathbf{C}$ and an $n$-simplex of $N\mathbf{C}'$ into an
$n$-simplex of $N(\mathbf{C} \times \mathbf{C}')$. -/
@[expose, simps] def nerveProdSimplex {C' : Type u₁} [Category.{v₁} C'] {n : ℕ}
    (x : ComposableArrows C n) (y : ComposableArrows C' n) : ComposableArrows (C × C') n where
  obj i := (x.obj i, y.obj i)
  map f := (x.map f, y.map f)

attribute [grind =] nerveProdSimplex_obj nerveProdSimplex_map

/-- Definitional unfolding of `CategoryTheory.nerveProdSimplex`. -/
lemma nerveProdSimplex_def {C' : Type u₁} [Category.{v₁} C'] {n : ℕ}
    (x : ComposableArrows C n) (y : ComposableArrows C' n) :
    nerveProdSimplex x y =
      { obj := fun i ↦ (x.obj i, y.obj i), map := fun f ↦ (x.map f, y.map f) } := rfl

/-- Canonical binary product fan exhibiting $N(\mathbf{C} \times \mathbf{C}')$ over $N\mathbf{C}$
and $N\mathbf{C}'$ with projections induced by $\mathrm{fst}$ and $\mathrm{snd}$. -/
@[expose] def nerveProdCone (C' : Type u) [Category.{v} C'] : BinaryFan (nerve C) (nerve C') :=
  BinaryFan.mk (nerveMap (CategoryTheory.Prod.fst C C'))
    (nerveMap (CategoryTheory.Prod.snd C C'))

/-- Definitional unfolding of `CategoryTheory.nerveProdCone`. -/
lemma nerveProdCone_def (C' : Type u) [Category.{v} C'] :
    nerveProdCone (C := C) C' =
      BinaryFan.mk (nerveMap (CategoryTheory.Prod.fst C C'))
        (nerveMap (CategoryTheory.Prod.snd C C')) := rfl

/-- First projection of the canonical nerve binary product fan `nerveProdCone`. -/
@[simp, grind =] lemma nerveProdCone_fst (C' : Type u) [Category.{v} C'] :
    (nerveProdCone (C := C) C').fst = nerveMap (CategoryTheory.Prod.fst C C') := rfl

/-- Second projection of the canonical nerve binary product fan `nerveProdCone`. -/
@[simp, grind =] lemma nerveProdCone_snd (C' : Type u) [Category.{v} C'] :
    (nerveProdCone (C := C) C').snd = nerveMap (CategoryTheory.Prod.snd C C') := rfl

/-- Universal limit property showing that $N(\mathbf{C} \times \mathbf{C}')$ is a binary product of
$N\mathbf{C}$ and $N\mathbf{C}'$ in simplicial sets. -/
@[expose] def nerveProdIsLimit (C' : Type u) [Category.{v} C'] :
    IsLimit (nerveProdCone (C := C) C') :=
  BinaryFan.isLimitMk
    (fun s ↦
      { app Δ := ↾fun z ↦ nerveProdSimplex (s.fst.app Δ z) (s.snd.app Δ z)
        naturality Δ₁ Δ₂ f := ConcreteCategory.hom_ext _ _ fun z ↦
          have h₁ : s.fst.app Δ₂ (s.pt.map f z) = (nerve C).map f (s.fst.app Δ₁ z) :=
            ConcreteCategory.congr_hom (s.fst.naturality f) z
          have h₂ : s.snd.app Δ₂ (s.pt.map f z) = (nerve C').map f (s.snd.app Δ₁ z) :=
            ConcreteCategory.congr_hom (s.snd.naturality f) z
          congrArg₂ nerveProdSimplex h₁ h₂ })
    (fun _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    (fun _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    (fun s m h₁ h₂ ↦ NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      have hm₁ : (m ≫ nerveMap (CategoryTheory.Prod.fst C C')).app Δ z = s.fst.app Δ z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) z
      have hm₂ : (m ≫ nerveMap (CategoryTheory.Prod.snd C C')).app Δ z = s.snd.app Δ z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h₂ Δ) z
      simp only [NatTrans.comp_app, types_comp_apply, nerveMap_app] at hm₁ hm₂
      have hz :
          m.app Δ z =
            nerveProdSimplex
              (((CategoryTheory.Prod.fst C C').mapComposableArrows _).obj (m.app Δ z))
              (((CategoryTheory.Prod.snd C C').mapComposableArrows _).obj (m.app Δ z)) := by
        cases m.app Δ z; rfl
      exact hz.trans (congrArg₂ nerveProdSimplex hm₁ hm₂)))

/-- Vertex evaluation of the universal mediating map induced by `nerveProdIsLimit`. -/
@[simp, grind =] lemma nerveProdIsLimit_lift_app_obj (C' : Type u) [Category.{v} C']
    (s : BinaryFan (nerve C) (nerve C')) (Δ : SimplexCategoryᵒᵖ) (z : s.pt.obj Δ)
    (i : Fin (Δ.unop.len + 1)) :
    (((nerveProdIsLimit (C := C) C').lift s).app Δ z).obj i =
      ((s.fst.app Δ z).obj i, (s.snd.app Δ z).obj i) := rfl

/-- Simplexwise definitional formula for the mediating map of `nerveProdIsLimit`. -/
lemma nerveProdIsLimit_def (C' : Type u) [Category.{v} C']
    (s : BinaryFan (nerve C) (nerve C')) (Δ : SimplexCategoryᵒᵖ) (z : s.pt.obj Δ) :
    ((nerveProdIsLimit (C := C) C').lift s).app Δ z =
      nerveProdSimplex (s.fst.app Δ z) (s.snd.app Δ z) := rfl

/-- Canonical isomorphism $N(\mathbf{C} \times \mathbf{C}') \cong N\mathbf{C} \times N\mathbf{C}'$
of simplicial sets in `SSet`. -/
@[expose] noncomputable def nerveProdIso (C' : Type u) [Category.{v} C'] :
    nerve (C × C') ≅ nerve C ⨯ nerve C' :=
  (nerveProdIsLimit (C := C) C').conePointUniqueUpToIso (limit.isLimit _)

/-- Definitional unfolding of `CategoryTheory.nerveProdIso`. -/
lemma nerveProdIso_def (C' : Type u) [Category.{v} C'] :
    nerveProdIso (C := C) C' =
      (nerveProdIsLimit (C := C) C').conePointUniqueUpToIso (limit.isLimit _) := rfl

/-- Compatibility of `(nerveProdIso C').hom` with the first product projection. -/
@[simp, grind =] lemma nerveProdIso_hom_fst (C' : Type u) [Category.{v} C'] :
    (nerveProdIso (C := C) C').hom ≫ Limits.prod.fst =
      nerveMap (CategoryTheory.Prod.fst C C') :=
  (nerveProdIsLimit (C := C) C').conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) ⟨WalkingPair.left⟩

/-- Compatibility of `(nerveProdIso C').hom` with the second product projection. -/
@[simp, grind =] lemma nerveProdIso_hom_snd (C' : Type u) [Category.{v} C'] :
    (nerveProdIso (C := C) C').hom ≫ Limits.prod.snd =
      nerveMap (CategoryTheory.Prod.snd C C') :=
  (nerveProdIsLimit (C := C) C').conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) ⟨WalkingPair.right⟩

/-- Vertex evaluation of the inverse isomorphism `(nerveProdIso C').inv` on a simplex of
$N\mathbf{C} \times N\mathbf{C}'$. -/
@[simp, grind =] lemma nerveProdIso_inv_app_obj (C' : Type u) [Category.{v} C']
    (Δ : SimplexCategoryᵒᵖ) (z : (nerve C ⨯ nerve C').obj Δ) (i : Fin (Δ.unop.len + 1)) :
    ((nerveProdIso (C := C) C').inv.app Δ z).obj i =
      (((Limits.prod.fst : nerve C ⨯ nerve C' ⟶ nerve C).app Δ z).obj i,
       ((Limits.prod.snd : nerve C ⨯ nerve C' ⟶ nerve C').app Δ z).obj i) := by
  have h₁ :
      (nerveMap (CategoryTheory.Prod.fst C C')).app Δ
          ((nerveProdIso (C := C) C').inv.app Δ z) =
        ((Limits.prod.fst : nerve C ⨯ nerve C' ⟶ nerve C).app Δ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((nerveProdIsLimit (C := C) C').conePointUniqueUpToIso_inv_comp (limit.isLimit _)
        ⟨WalkingPair.left⟩) Δ) z
  have h₂ :
      (nerveMap (CategoryTheory.Prod.snd C C')).app Δ
          ((nerveProdIso (C := C) C').inv.app Δ z) =
        ((Limits.prod.snd : nerve C ⨯ nerve C' ⟶ nerve C').app Δ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((nerveProdIsLimit (C := C) C').conePointUniqueUpToIso_inv_comp (limit.isLimit _)
        ⟨WalkingPair.right⟩) Δ) z
  exact Prod.ext (congrArg (fun x ↦ x.obj i) h₁) (congrArg (fun x ↦ x.obj i) h₂)

/-- Morphism evaluation of the inverse isomorphism `(nerveProdIso C').inv` on a simplex of
$N\mathbf{C} \times N\mathbf{C}'$. -/
@[simp, grind =] lemma nerveProdIso_inv_app_map (C' : Type u) [Category.{v} C']
    (Δ : SimplexCategoryᵒᵖ) (z : (nerve C ⨯ nerve C').obj Δ)
    {i j : Fin (Δ.unop.len + 1)} (f : i ⟶ j) :
    ((nerveProdIso (C := C) C').inv.app Δ z).map f =
      (eqToHom (congrArg (fun p : C × C' ↦ p.1) (nerveProdIso_inv_app_obj C' Δ z i)) ≫
        ((Limits.prod.fst : nerve C ⨯ nerve C' ⟶ nerve C).app Δ z).map f ≫
        eqToHom (congrArg (fun p : C × C' ↦ p.1) (nerveProdIso_inv_app_obj C' Δ z j)).symm,
       eqToHom (congrArg (fun p : C × C' ↦ p.2) (nerveProdIso_inv_app_obj C' Δ z i)) ≫
        ((Limits.prod.snd : nerve C ⨯ nerve C' ⟶ nerve C').app Δ z).map f ≫
        eqToHom (congrArg (fun p : C × C' ↦ p.2) (nerveProdIso_inv_app_obj C' Δ z j)).symm) := by
  have h₁ :
      (nerveMap (CategoryTheory.Prod.fst C C')).app Δ
          ((nerveProdIso (C := C) C').inv.app Δ z) =
        ((Limits.prod.fst : nerve C ⨯ nerve C' ⟶ nerve C).app Δ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((nerveProdIsLimit (C := C) C').conePointUniqueUpToIso_inv_comp (limit.isLimit _)
        ⟨WalkingPair.left⟩) Δ) z
  have h₂ :
      (nerveMap (CategoryTheory.Prod.snd C C')).app Δ
          ((nerveProdIso (C := C) C').inv.app Δ z) =
        ((Limits.prod.snd : nerve C ⨯ nerve C' ⟶ nerve C').app Δ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((nerveProdIsLimit (C := C) C').conePointUniqueUpToIso_inv_comp (limit.isLimit _)
        ⟨WalkingPair.right⟩) Δ) z
  dsimp only [nerveMap] at h₁ h₂
  ext
  · exact (Functor.congr_hom h₁ f).trans rfl
  · exact (Functor.congr_hom h₂ f).trans rfl

/-- Canonical bijection between the simplicial connected components $\pi_0(N\mathbf{C})$ of the
nerve of $\mathbf{C}$ and the categorical connected components $\pi_0(\mathbf{C})$. -/
@[expose] def nervePiZeroEquivConnectedComponents :
    SSet.π₀ (nerve C) ≃ CategoryTheory.ConnectedComponents C where
  toFun := SSet.π₀.lift (fun x ↦ CategoryTheory.ConnectedComponents.mk (nerveEquiv x))
    (fun _ _ e ↦ Quotient.sound (Zigzag.of_hom (nerve.homEquiv e)))
  invFun := Quotient.lift (fun A ↦ SSet.π₀.mk (X := nerve C) (nerveEquiv.symm A))
    (fun _ _ h ↦ by
      induction h with
      | refl => rfl
      | tail _ hab ih =>
        rcases hab with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · exact ih.trans (SSet.π₀.sound (nerve.edgeMk f))
        · exact ih.trans (SSet.π₀.sound (nerve.edgeMk f)).symm)
  left_inv x := by
    induction x using SSet.π₀.rec with
    | mk x =>
      dsimp only [SSet.π₀.lift_mk, CategoryTheory.ConnectedComponents.mk]
      exact congrArg (SSet.π₀.mk (X := nerve C)) (nerveEquiv.symm_apply_apply x)
  right_inv x := by
    induction x using Quotient.inductionOn' with
    | h _ => rfl

/-- Definitional unfolding of the forward map of `nervePiZeroEquivConnectedComponents`. -/
lemma nervePiZeroEquivConnectedComponents_def :
    (nervePiZeroEquivConnectedComponents (C := C) :
        SSet.π₀ (nerve C) → CategoryTheory.ConnectedComponents C) =
      SSet.π₀.lift (fun x ↦ CategoryTheory.ConnectedComponents.mk (nerveEquiv x))
        (fun _ _ e ↦ Quotient.sound (Zigzag.of_hom (nerve.homEquiv e))) := rfl

/-- Forward evaluation of `nervePiZeroEquivConnectedComponents` on a $0$-simplex class. -/
@[simp, grind =] lemma nervePiZeroEquivConnectedComponents_mk (x : (nerve C) _⦋0⦌) :
    nervePiZeroEquivConnectedComponents (SSet.π₀.mk x) =
      CategoryTheory.ConnectedComponents.mk (nerveEquiv x) := rfl

/-- Inverse evaluation of `nervePiZeroEquivConnectedComponents` on a connected-component class. -/
@[simp, grind =] lemma nervePiZeroEquivConnectedComponents_symm_mk (A : C) :
    (nervePiZeroEquivConnectedComponents (C := C)).symm
        (CategoryTheory.ConnectedComponents.mk A) =
      SSet.π₀.mk (X := nerve C) (nerveEquiv.symm A) := rfl

/-- Simplicial connected components $\pi_0(N\mathbf{C})$ inherit nontriviality whenever
$\pi_0(\mathbf{C})$ is nontrivial. -/
instance instNontrivialNervePiZero [Nontrivial (CategoryTheory.ConnectedComponents C)] :
    Nontrivial (SSet.π₀ (nerve C)) :=
  nervePiZeroEquivConnectedComponents.nontrivial

end NerveProductAndPiZero

section ConnectedComponentsExternalMonoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategoryStruct.{v} C]

variable (C) in
/-- Distinguished unit connected component $[\mathbb{1}_{\mathbf{C}}] \in \pi_0(\mathbf{C})$ of a
category equipped with an external monoidal unit $\mathbb{1}_{\mathbf{C}}$. -/
@[expose] def connectedComponentsUnit : CategoryTheory.ConnectedComponents C :=
  CategoryTheory.ConnectedComponents.mk (𝟙_ C)

variable (C) in
/-- Definitional unfolding of `CategoryTheory.connectedComponentsUnit`. -/
@[simp, grind =] lemma connectedComponentsUnit_def :
    connectedComponentsUnit C = CategoryTheory.ConnectedComponents.mk (𝟙_ C) := rfl

variable (C) in
/-- External ($\otimes$) multiplication induced on categorical connected components
$\pi_0(\mathbf{C})$. -/
@[expose] def connectedComponentsBoxMul :
    CategoryTheory.ConnectedComponents C → CategoryTheory.ConnectedComponents C →
      CategoryTheory.ConnectedComponents C :=
  Quotient.lift₂ (fun A B ↦ CategoryTheory.ConnectedComponents.mk (A ⊗ B))
    (fun _ B₁ A₂ _ hA hB ↦ by
      have hMap (F : C → C) (m : ∀ {X Y : C}, (X ⟶ Y) → (F X ⟶ F Y))
          {X Y : C} (h : Zigzag X Y) : Zigzag (F X) (F Y) := by
        induction h with
        | refl => exact Zigzag.refl _
        | tail _ step ih =>
          rcases step with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
          · exact ih.trans (Zigzag.of_hom (m f))
          · exact ih.trans (Zigzag.of_inv (m f))
      exact Quotient.sound
        ((hMap (· ⊗ B₁) (· ⊗ₘ 𝟙 B₁) hA).trans (hMap (A₂ ⊗ ·) (𝟙 A₂ ⊗ₘ ·) hB)))

variable (C) in
/-- Definitional unfolding of `CategoryTheory.connectedComponentsBoxMul`. -/
lemma connectedComponentsBoxMul_def :
    connectedComponentsBoxMul C =
      Quotient.lift₂ (fun A B ↦ CategoryTheory.ConnectedComponents.mk (A ⊗ B))
        (fun _ B₁ A₂ _ (hA : Zigzag _ _) (hB : Zigzag B₁ _) ↦ by
          have hMap (F : C → C) (m : ∀ {X Y : C}, (X ⟶ Y) → (F X ⟶ F Y))
              {X Y : C} (h : Zigzag X Y) : Zigzag (F X) (F Y) := by
            induction h with
            | refl => exact Zigzag.refl _
            | tail _ step ih =>
              rcases step with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
              · exact ih.trans (Zigzag.of_hom (m f))
              · exact ih.trans (Zigzag.of_inv (m f))
          exact Quotient.sound
            ((hMap (· ⊗ B₁) (· ⊗ₘ 𝟙 B₁) hA).trans (hMap (A₂ ⊗ ·) (𝟙 A₂ ⊗ₘ ·) hB))) := rfl

/-- Evaluation of `CategoryTheory.connectedComponentsBoxMul` on component
representatives. -/
@[simp, grind =] lemma connectedComponentsBoxMul_mk (A B : C) :
    connectedComponentsBoxMul C (CategoryTheory.ConnectedComponents.mk A)
        (CategoryTheory.ConnectedComponents.mk B) =
      CategoryTheory.ConnectedComponents.mk (A ⊗ B) := rfl

variable (C) in
/-- Two-sided unitality of the external ($\otimes$) multiplication on $\pi_0(\mathbf{C})$ with
respect to $[\mathbb{1}_{\mathbf{C}}]$. -/
theorem isUnital_connectedComponentsBoxMul :
    EckmannHilton.IsUnital (connectedComponentsBoxMul C) (connectedComponentsUnit C) where
  left_id := Quotient.ind fun A ↦ Quotient.sound (Zigzag.of_hom (λ_ A).hom)
  right_id := Quotient.ind fun A ↦ Quotient.sound (Zigzag.of_hom (ρ_ A).hom)

end ConnectedComponentsExternalMonoidal

section ConnectedComponentsEckmannHilton

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategoryStruct.{v} C]
  [TwoFoldMonoidalCategoryStruct.{v} C]

variable (C) in
/-- Internal ($\odot$) multiplication induced on categorical connected components
$\pi_0(\mathbf{C})$. -/
@[expose] def connectedComponentsCircMul :
    CategoryTheory.ConnectedComponents C → CategoryTheory.ConnectedComponents C →
      CategoryTheory.ConnectedComponents C :=
  Quotient.lift₂ (fun A B ↦ CategoryTheory.ConnectedComponents.mk (A ⊙ B))
    (fun _ B₁ A₂ _ hA hB ↦ by
      have hMap (F : C → C) (m : ∀ {X Y : C}, (X ⟶ Y) → (F X ⟶ F Y))
          {X Y : C} (h : Zigzag X Y) : Zigzag (F X) (F Y) := by
        induction h with
        | refl => exact Zigzag.refl _
        | tail _ step ih =>
          rcases step with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
          · exact ih.trans (Zigzag.of_hom (m f))
          · exact ih.trans (Zigzag.of_inv (m f))
      exact Quotient.sound
        ((hMap (· ⊙ B₁) (· ⊙ₘ 𝟙 B₁) hA).trans (hMap (A₂ ⊙ ·) (𝟙 A₂ ⊙ₘ ·) hB)))

variable (C) in
/-- Definitional unfolding of `CategoryTheory.connectedComponentsCircMul`. -/
lemma connectedComponentsCircMul_def :
    connectedComponentsCircMul C =
      Quotient.lift₂ (fun A B ↦ CategoryTheory.ConnectedComponents.mk (A ⊙ B))
        (fun _ B₁ A₂ _ (hA : Zigzag _ _) (hB : Zigzag B₁ _) ↦ by
          have hMap (F : C → C) (m : ∀ {X Y : C}, (X ⟶ Y) → (F X ⟶ F Y))
              {X Y : C} (h : Zigzag X Y) : Zigzag (F X) (F Y) := by
            induction h with
            | refl => exact Zigzag.refl _
            | tail _ step ih =>
              rcases step with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
              · exact ih.trans (Zigzag.of_hom (m f))
              · exact ih.trans (Zigzag.of_inv (m f))
          exact Quotient.sound
            ((hMap (· ⊙ B₁) (· ⊙ₘ 𝟙 B₁) hA).trans (hMap (A₂ ⊙ ·) (𝟙 A₂ ⊙ₘ ·) hB))) := rfl

/-- Evaluation of `CategoryTheory.connectedComponentsCircMul` on component
representatives. -/
@[simp, grind =] lemma connectedComponentsCircMul_mk (A B : C) :
    connectedComponentsCircMul C (CategoryTheory.ConnectedComponents.mk A)
        (CategoryTheory.ConnectedComponents.mk B) =
      CategoryTheory.ConnectedComponents.mk (A ⊙ B) := rfl

variable (C) in
/-- Two-sided unitality of the internal ($\odot$) multiplication on $\pi_0(\mathbf{C})$ with
respect to $[\mathbb{1}_{\mathbf{C}}]$. -/
theorem isUnital_connectedComponentsCircMul :
    EckmannHilton.IsUnital (connectedComponentsCircMul C) (connectedComponentsUnit C) where
  left_id := Quotient.ind fun A ↦ Quotient.sound (Zigzag.of_hom (λ⊙_ A).hom)
  right_id := Quotient.ind fun A ↦ Quotient.sound (Zigzag.of_hom (ρ⊙_ A).hom)

/-- Middle-four interchange law between the external ($\otimes$) and internal ($\odot$)
multiplications on $\pi_0(\mathbf{C})$. -/
theorem connectedComponents_interchange (a b c d : CategoryTheory.ConnectedComponents C) :
    connectedComponentsBoxMul C (connectedComponentsCircMul C a b)
        (connectedComponentsCircMul C c d) =
      connectedComponentsCircMul C (connectedComponentsBoxMul C a c)
        (connectedComponentsBoxMul C b d) := by
  induction a using Quotient.inductionOn' with | h A =>
  induction b using Quotient.inductionOn' with | h B =>
  induction c using Quotient.inductionOn' with | h D =>
  induction d using Quotient.inductionOn' with | h E =>
  exact Quotient.sound (Zigzag.of_hom (η_ A B D E))

variable (C) in
/-- Coincidence of the external ($\otimes$) and internal ($\odot$) multiplications on
$\pi_0(\mathbf{C})$ by the Eckmann--Hilton argument. -/
theorem connectedComponentsBoxMul_eq_connectedComponentsCircMul :
    connectedComponentsBoxMul C = connectedComponentsCircMul C :=
  EckmannHilton.mul (isUnital_connectedComponentsBoxMul C) (isUnital_connectedComponentsCircMul C)
    connectedComponents_interchange

/-- Commutativity of the induced multiplication on $\pi_0(\mathbf{C})$ by the Eckmann--Hilton
argument. -/
theorem connectedComponentsCircMul_comm (a b : CategoryTheory.ConnectedComponents C) :
    connectedComponentsCircMul C a b = connectedComponentsCircMul C b a :=
  (EckmannHilton.mul_comm (isUnital_connectedComponentsBoxMul C)
    (isUnital_connectedComponentsCircMul C) connectedComponents_interchange).comm a b

variable (C) in
/-- Canonical commutative monoid structure on $\pi_0(\mathbf{C})$ induced by shared-unit $2$-fold
monoidal operations on $\mathbf{C}$. -/
@[expose, instance_reducible] def connectedComponentsCommMonoid :
    CommMonoid (CategoryTheory.ConnectedComponents C) :=
  let : MulOneClass (CategoryTheory.ConnectedComponents C) :=
    { mul := connectedComponentsCircMul C, one := connectedComponentsUnit C
      one_mul := (isUnital_connectedComponentsCircMul C).left_id
      mul_one := (isUnital_connectedComponentsCircMul C).right_id }
  EckmannHilton.commMonoid (isUnital_connectedComponentsBoxMul C) connectedComponents_interchange

variable (C) in
/-- Identity element of `CategoryTheory.connectedComponentsCommMonoid C`. -/
lemma connectedComponentsCommMonoid_one :
    (connectedComponentsCommMonoid C).one = connectedComponentsUnit C := rfl

variable (C) in
/-- Multiplication of `CategoryTheory.connectedComponentsCommMonoid C`. -/
lemma connectedComponentsCommMonoid_mul :
    (connectedComponentsCommMonoid C).mul = connectedComponentsCircMul C := rfl

variable (C) in
/-- Canonical commutative group structure on $\pi_0(\mathbf{C})$ whenever left inverses exist for
the induced multiplication. -/
@[expose, instance_reducible] def connectedComponentsCommGroup
    (inv : CategoryTheory.ConnectedComponents C → CategoryTheory.ConnectedComponents C)
    (hinv : ∀ a, connectedComponentsCircMul C (inv a) a = connectedComponentsUnit C) :
    CommGroup (CategoryTheory.ConnectedComponents C) :=
  let : Group (CategoryTheory.ConnectedComponents C) :=
    { (connectedComponentsCommMonoid C).toMonoid with inv := inv, inv_mul_cancel := hinv }
  EckmannHilton.commGroup (isUnital_connectedComponentsBoxMul C) connectedComponents_interchange

variable (C) in
/-- Inversion map of `CategoryTheory.connectedComponentsCommGroup C`. -/
lemma connectedComponentsCommGroup_inv
    (inv : CategoryTheory.ConnectedComponents C → CategoryTheory.ConnectedComponents C)
    {hinv : ∀ a, connectedComponentsCircMul C (inv a) a = connectedComponentsUnit C} :
    (connectedComponentsCommGroup C inv hinv).inv = inv := rfl

variable (C) in
/-- Transported commutative monoid structure on the simplicial connected components
$\pi_0(N\mathbf{C})$ along the canonical bijection $\pi_0(N\mathbf{C}) \simeq \pi_0(\mathbf{C})$. -/
@[expose, instance_reducible] def nervePiZeroCommMonoid : CommMonoid (SSet.π₀ (nerve C)) :=
  let : CommMonoid (CategoryTheory.ConnectedComponents C) := connectedComponentsCommMonoid C
  (nervePiZeroEquivConnectedComponents (C := C)).commMonoid

variable (C) in
/-- Identity element of `CategoryTheory.nervePiZeroCommMonoid C`. -/
lemma nervePiZeroCommMonoid_one :
    (nervePiZeroCommMonoid C).one = SSet.π₀.mk (X := nerve C) (nerveEquiv.symm (𝟙_ C)) := rfl

variable (C) in
/-- Multiplication of $0$-simplex classes in `CategoryTheory.nervePiZeroCommMonoid C`.
-/
lemma nervePiZeroCommMonoid_mul (x y : (nerve C) _⦋0⦌) :
    (nervePiZeroCommMonoid C).mul (SSet.π₀.mk x) (SSet.π₀.mk y) =
      SSet.π₀.mk (X := nerve C) (nerveEquiv.symm (nerveEquiv x ⊙ nerveEquiv y)) := rfl

variable (C) in
/-- Canonical multiplicative isomorphism between $\pi_0(N\mathbf{C})$ and $\pi_0(\mathbf{C})$ for
any category $\mathbf{C}$ equipped with `TwoFoldMonoidalCategoryStruct`. -/
@[expose] def nervePiZeroMulEquivConnectedComponents :
    @MulEquiv (SSet.π₀ (nerve C)) (CategoryTheory.ConnectedComponents C)
      (nervePiZeroCommMonoid C).toMul (connectedComponentsCommMonoid C).toMul :=
  let : CommMonoid (SSet.π₀ (nerve C)) := nervePiZeroCommMonoid C
  let : CommMonoid (CategoryTheory.ConnectedComponents C) := connectedComponentsCommMonoid C
  (nervePiZeroEquivConnectedComponents (C := C)).mulEquiv

variable (C) in
/-- Definitional unfolding of
`CategoryTheory.nervePiZeroMulEquivConnectedComponents`. -/
lemma nervePiZeroMulEquivConnectedComponents_def :
    nervePiZeroMulEquivConnectedComponents C =
      (let : CommMonoid (SSet.π₀ (nerve C)) := nervePiZeroCommMonoid C
       let : CommMonoid (CategoryTheory.ConnectedComponents C) := connectedComponentsCommMonoid C
       (nervePiZeroEquivConnectedComponents (C := C)).mulEquiv) := rfl

/-- Forward evaluation of `CategoryTheory.nervePiZeroMulEquivConnectedComponents`. -/
@[simp, grind =] lemma nervePiZeroMulEquivConnectedComponents_apply (x : SSet.π₀ (nerve C)) :
    nervePiZeroMulEquivConnectedComponents C x = nervePiZeroEquivConnectedComponents x := rfl

/-- Inverse evaluation of `CategoryTheory.nervePiZeroMulEquivConnectedComponents`. -/
@[simp, grind =] lemma nervePiZeroMulEquivConnectedComponents_symm_apply
    (a : CategoryTheory.ConnectedComponents C) :
    @MulEquiv.symm (SSet.π₀ (nerve C)) (CategoryTheory.ConnectedComponents C)
      (nervePiZeroCommMonoid C).toMul (connectedComponentsCommMonoid C).toMul
      (nervePiZeroMulEquivConnectedComponents C) a =
      (nervePiZeroEquivConnectedComponents (C := C)).symm a := rfl

end ConnectedComponentsEckmannHilton

section NerveExternalMonoidal

universe u v

private lemma composableArrows_hom_mk₁ {C : Type u} [Category.{v} C] {X₀ X₁ : C} (k : X₀ ⟶ X₁) :
    (ComposableArrows.mk₁ k).hom = k := rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

variable (C) in
/-- Bundled external ($\otimes$) simplicial multiplication morphism
$N\mathbf{C} \times N\mathbf{C} \longrightarrow N\mathbf{C}$ in `SSet`. -/
@[expose] noncomputable def nerveBoxHom : nerve C ⨯ nerve C ⟶ nerve C :=
  (nerveProdIso (C := C) C).inv ≫ nerveMap (MonoidalCategory.tensor C)

variable (C) in
/-- Definitional unfolding of `CategoryTheory.nerveBoxHom`. -/
lemma nerveBoxHom_def :
    nerveBoxHom C = (nerveProdIso (C := C) C).inv ≫ nerveMap (MonoidalCategory.tensor C) := rfl

/-- Vertex evaluation of `CategoryTheory.nerveBoxHom C` on a simplex of
$N\mathbf{C} \times N\mathbf{C}$. -/
@[simp, grind =] lemma nerveBoxHom_app_obj (Δ : SimplexCategoryᵒᵖ) (z : (nerve C ⨯ nerve C).obj Δ)
    (i : Fin (Δ.unop.len + 1)) :
    ((nerveBoxHom C).app Δ z).obj i =
      (((Limits.prod.fst : nerve C ⨯ nerve C ⟶ nerve C).app Δ z).obj i ⊗
        ((Limits.prod.snd : nerve C ⨯ nerve C ⟶ nerve C).app Δ z).obj i) :=
  congrArg₂ MonoidalCategoryStruct.tensorObj
    (congrArg (fun p : C × C ↦ p.1) (nerveProdIso_inv_app_obj C Δ z i))
    (congrArg (fun p : C × C ↦ p.2) (nerveProdIso_inv_app_obj C Δ z i))

/-- Levelwise external ($\otimes$) product of two $n$-simplices in $(N\mathbf{C})_n$ across all
dimensions $n \in \mathbb{N}$. -/
@[expose] def nerveBoxSimplex {n : ℕ} (x y : (nerve C) _⦋n⦌) : (nerve C) _⦋n⦌ :=
  (nerveMap (MonoidalCategory.tensor C)).app (op ⦋n⦌) (nerveProdSimplex x y)

/-- Definitional unfolding of `CategoryTheory.nerveBoxSimplex`. -/
lemma nerveBoxSimplex_def {n : ℕ} (x y : (nerve C) _⦋n⦌) :
    nerveBoxSimplex x y =
      (nerveMap (MonoidalCategory.tensor C)).app (op ⦋n⦌) (nerveProdSimplex x y) := rfl

/-- Identification of the levelwise external $n$-simplex product with evaluation of the bundled
simplicial morphism `CategoryTheory.nerveBoxHom` across
`CategoryTheory.nerveProdIso`. -/
theorem nerveBoxSimplex_eq_nerveBoxHom {n : ℕ} (x y : (nerve C) _⦋n⦌) :
    nerveBoxSimplex x y =
      (nerveBoxHom C).app (op ⦋n⦌)
        ((nerveProdIso (C := C) C).hom.app (op ⦋n⦌) (nerveProdSimplex x y)) :=
  congrArg (fun f : nerve (C × C) ⟶ nerve C ↦ f.app (op ⦋n⦌) (nerveProdSimplex x y))
    (Iso.hom_inv_id_assoc (nerveProdIso (C := C) C) (nerveMap (MonoidalCategory.tensor C))).symm

/-- Vertexwise evaluation of `CategoryTheory.nerveBoxSimplex`. -/
@[simp, grind =] lemma nerveBoxSimplex_obj {n : ℕ} (x y : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    (nerveBoxSimplex x y).obj i = (x.obj i ⊗ y.obj i) := rfl

/-- Arrowwise evaluation of `CategoryTheory.nerveBoxSimplex`. -/
@[simp, grind =] lemma nerveBoxSimplex_map {n : ℕ} (x y : (nerve C) _⦋n⦌)
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    (nerveBoxSimplex x y).map f = (x.map f ⊗ₘ y.map f) := rfl

/-- Compatibility of the external $n$-simplex product with all simplicial face maps $d_i$. -/
@[simp, grind =] theorem nerveBoxSimplex_δ {n : ℕ} (i : Fin (n + 2)) (x y : (nerve C) _⦋n + 1⦌) :
    (nerve C).δ i (nerveBoxSimplex x y) =
      nerveBoxSimplex ((nerve C).δ i x) ((nerve C).δ i y) :=
  (ConcreteCategory.congr_hom
    ((nerveMap (MonoidalCategory.tensor C)).naturality (SimplexCategory.δ i).op)
    (nerveProdSimplex x y)).symm

/-- Compatibility of the external $n$-simplex product with all simplicial degeneracy maps $s_i$. -/
@[simp, grind =] theorem nerveBoxSimplex_σ {n : ℕ} (i : Fin (n + 1)) (x y : (nerve C) _⦋n⦌) :
    (nerve C).σ i (nerveBoxSimplex x y) =
      nerveBoxSimplex ((nerve C).σ i x) ((nerve C).σ i y) :=
  (ConcreteCategory.congr_hom
    ((nerveMap (MonoidalCategory.tensor C)).naturality (SimplexCategory.σ i).op)
    (nerveProdSimplex x y)).symm

/-- Action of `CategoryTheory.nerveBoxSimplex` on $0$-simplices. -/
@[simp, grind =] lemma nerveBoxZero_mk₀ (A B : C) :
    nerveBoxSimplex (.mk₀ A) (.mk₀ B) = .mk₀ (A ⊗ B) :=
  ComposableArrows.ext₀ rfl

/-- Action of `CategoryTheory.nerveBoxSimplex` on $1$-simplices. -/
@[simp, grind =] lemma nerveBoxOne_mk₁ {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    nerveBoxSimplex (.mk₁ f) (.mk₁ g) = .mk₁ (f ⊗ₘ g) :=
  ComposableArrows.ext₁ rfl rfl
    ((congrArg₂ MonoidalCategoryStruct.tensorHom
        (composableArrows_hom_mk₁ f) (composableArrows_hom_mk₁ g)).trans
      ((congrArg (fun k ↦ 𝟙 (A₁ ⊗ B₁) ≫ k ≫ 𝟙 (A₂ ⊗ B₂)) (composableArrows_hom_mk₁ (f ⊗ₘ g))).trans
        ((Category.id_comp ((f ⊗ₘ g) ≫ 𝟙 (A₂ ⊗ B₂))).trans (Category.comp_id (f ⊗ₘ g)))).symm)

variable (C) in
/-- Constant $n$-simplex in $(N\mathbf{C})_n$ at the shared monoidal unit $\mathbb{1}_{\mathbf{C}}$.
-/
@[expose, simps!] def nerveUnitSimplex (n : ℕ) : (nerve C) _⦋n⦌ :=
  (Functor.const (Fin (n + 1))).obj (𝟙_ C)

attribute [grind =] nerveUnitSimplex_obj nerveUnitSimplex_map

variable (C) in
/-- Definitional unfolding of `CategoryTheory.nerveUnitSimplex`. -/
lemma nerveUnitSimplex_def (n : ℕ) :
    nerveUnitSimplex C n = (Functor.const (Fin (n + 1))).obj (𝟙_ C) := rfl

end NerveExternalMonoidal

section NerveInternalMonoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategoryStruct.{v} C]
  [TwoFoldMonoidalCategoryStruct.{v} C] [IsInternalMonoidal C]

variable (C) in
/-- Bundled internal ($\odot$) simplicial multiplication morphism
$N\mathbf{C} \times N\mathbf{C} \longrightarrow N\mathbf{C}$ in `SSet`. -/
@[expose] noncomputable def nerveCircHom : nerve C ⨯ nerve C ⟶ nerve C :=
  (nerveProdIso (C := C) C).inv ≫ nerveMap (circBifunctor C)

variable (C) in
/-- Definitional unfolding of `CategoryTheory.nerveCircHom`. -/
lemma nerveCircHom_def :
    nerveCircHom C = (nerveProdIso (C := C) C).inv ≫ nerveMap (circBifunctor C) := rfl

/-- Vertex evaluation of `CategoryTheory.nerveCircHom C` on a simplex of
$N\mathbf{C} \times N\mathbf{C}$. -/
@[simp, grind =] lemma nerveCircHom_app_obj (Δ : SimplexCategoryᵒᵖ) (z : (nerve C ⨯ nerve C).obj Δ)
    (i : Fin (Δ.unop.len + 1)) :
    ((nerveCircHom C).app Δ z).obj i =
      (((Limits.prod.fst : nerve C ⨯ nerve C ⟶ nerve C).app Δ z).obj i ⊙
        ((Limits.prod.snd : nerve C ⨯ nerve C ⟶ nerve C).app Δ z).obj i) :=
  congrArg₂ TwoFoldMonoidalCategoryStruct.circObj
    (congrArg (fun p : C × C ↦ p.1) (nerveProdIso_inv_app_obj C Δ z i))
    (congrArg (fun p : C × C ↦ p.2) (nerveProdIso_inv_app_obj C Δ z i))

/-- Levelwise internal ($\odot$) product of two $n$-simplices in $(N\mathbf{C})_n$ across all
dimensions $n \in \mathbb{N}$. -/
@[expose] def nerveCircSimplex {n : ℕ} (x y : (nerve C) _⦋n⦌) : (nerve C) _⦋n⦌ :=
  (nerveMap (circBifunctor C)).app (op ⦋n⦌) (nerveProdSimplex x y)

/-- Definitional unfolding of `CategoryTheory.nerveCircSimplex`. -/
lemma nerveCircSimplex_def {n : ℕ} (x y : (nerve C) _⦋n⦌) :
    nerveCircSimplex x y = (nerveMap (circBifunctor C)).app (op ⦋n⦌) (nerveProdSimplex x y) := rfl

/-- Identification of the levelwise internal $n$-simplex product with evaluation of the bundled
simplicial morphism `CategoryTheory.nerveCircHom` across
`CategoryTheory.nerveProdIso`. -/
theorem nerveCircSimplex_eq_nerveCircHom {n : ℕ} (x y : (nerve C) _⦋n⦌) :
    nerveCircSimplex x y =
      (nerveCircHom C).app (op ⦋n⦌)
        ((nerveProdIso (C := C) C).hom.app (op ⦋n⦌) (nerveProdSimplex x y)) :=
  congrArg (fun f : nerve (C × C) ⟶ nerve C ↦ f.app (op ⦋n⦌) (nerveProdSimplex x y))
    (Iso.hom_inv_id_assoc (nerveProdIso (C := C) C) (nerveMap (circBifunctor C))).symm

/-- Vertexwise evaluation of `CategoryTheory.nerveCircSimplex`. -/
@[simp, grind =] lemma nerveCircSimplex_obj {n : ℕ} (x y : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    (nerveCircSimplex x y).obj i = (x.obj i ⊙ y.obj i) := rfl

/-- Arrowwise evaluation of `CategoryTheory.nerveCircSimplex`. -/
@[simp, grind =] lemma nerveCircSimplex_map {n : ℕ} (x y : (nerve C) _⦋n⦌)
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    (nerveCircSimplex x y).map f = (x.map f ⊙ₘ y.map f) := rfl

/-- Compatibility of the internal $n$-simplex product with all simplicial face maps $d_i$. -/
@[simp, grind =] theorem nerveCircSimplex_δ {n : ℕ} (i : Fin (n + 2)) (x y : (nerve C) _⦋n + 1⦌) :
    (nerve C).δ i (nerveCircSimplex x y) =
      nerveCircSimplex ((nerve C).δ i x) ((nerve C).δ i y) :=
  (ConcreteCategory.congr_hom ((nerveMap (circBifunctor C)).naturality (SimplexCategory.δ i).op)
    (nerveProdSimplex x y)).symm

/-- Compatibility of the internal $n$-simplex product with all simplicial degeneracy maps $s_i$. -/
@[simp, grind =] theorem nerveCircSimplex_σ {n : ℕ} (i : Fin (n + 1)) (x y : (nerve C) _⦋n⦌) :
    (nerve C).σ i (nerveCircSimplex x y) =
      nerveCircSimplex ((nerve C).σ i x) ((nerve C).σ i y) :=
  (ConcreteCategory.congr_hom ((nerveMap (circBifunctor C)).naturality (SimplexCategory.σ i).op)
    (nerveProdSimplex x y)).symm

/-- Action of `CategoryTheory.nerveCircSimplex` on $0$-simplices. -/
@[simp, grind =] lemma nerveCircZero_mk₀ (A B : C) :
    nerveCircSimplex (.mk₀ A) (.mk₀ B) = .mk₀ (A ⊙ B) :=
  ComposableArrows.ext₀ rfl

/-- Action of `CategoryTheory.nerveCircSimplex` on $1$-simplices. -/
@[simp, grind =] lemma nerveCircOne_mk₁ {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    nerveCircSimplex (.mk₁ f) (.mk₁ g) = .mk₁ (f ⊙ₘ g) :=
  ComposableArrows.ext₁ rfl rfl
    ((congrArg₂ TwoFoldMonoidalCategoryStruct.circHom
        (composableArrows_hom_mk₁ f) (composableArrows_hom_mk₁ g)).trans
      ((congrArg (fun k ↦ 𝟙 (A₁ ⊙ B₁) ≫ k ≫ 𝟙 (A₂ ⊙ B₂)) (composableArrows_hom_mk₁ (f ⊙ₘ g))).trans
        ((Category.id_comp ((f ⊙ₘ g) ≫ 𝟙 (A₂ ⊙ B₂))).trans (Category.comp_id (f ⊙ₘ g)))).symm)

end NerveInternalMonoidal

section NerveSimplexCoherence

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  [TwoFoldMonoidalCategoryStruct.{v} C] [IsTwoFoldMonoidal C]

/-- Simplicial middle-four interchange natural transformation between $n$-simplices in
$(N\mathbf{C})_n$ across all dimensions $n \in \mathbb{N}$. -/
@[expose, simps] def nerveSimplexInterchange {n : ℕ} (a b c d : (nerve C) _⦋n⦌) :
    nerveBoxSimplex (nerveCircSimplex a b) (nerveCircSimplex c d) ⟶
      nerveCircSimplex (nerveBoxSimplex a c) (nerveBoxSimplex b d) where
  app i := η_ (a.obj i) (b.obj i) (c.obj i) (d.obj i)
  naturality i j f := IsTwoFoldMonoidal.interchange_naturality
    (A₁ := a.obj i) (A₂ := a.obj j) (B₁ := b.obj i) (B₂ := b.obj j)
    (D₁ := c.obj i) (D₂ := c.obj j) (E₁ := d.obj i) (E₂ := d.obj j)
    (a.map f) (b.map f) (c.map f) (d.map f)

attribute [grind =] nerveSimplexInterchange_app

/-- Component evaluation of `CategoryTheory.nerveSimplexInterchange` at vertex `i`. -/
lemma nerveSimplexInterchange_def {n : ℕ} (a b c d : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    (nerveSimplexInterchange a b c d).app i = η_ (a.obj i) (b.obj i) (c.obj i) (d.obj i) := rfl

/-- External ($\otimes$) associativity hexagon for the simplicial interchange transformation
`CategoryTheory.nerveSimplexInterchange` at every vertex $i$ of $(N\mathbf{C})_n$. -/
theorem nerveSimplexInterchange_box_assoc {n : ℕ}
    (a₁ b₁ a₂ b₂ a₃ b₃ : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    ((nerveSimplexInterchange a₁ b₁ a₂ b₂).app i ⊗ₘ 𝟙 ((nerveCircSimplex a₃ b₃).obj i)) ≫
      (nerveSimplexInterchange (nerveBoxSimplex a₁ a₂) (nerveBoxSimplex b₁ b₂) a₃ b₃).app i ≫
      ((α_ (a₁.obj i) (a₂.obj i) (a₃.obj i)).hom ⊙ₘ
        (α_ (b₁.obj i) (b₂.obj i) (b₃.obj i)).hom) =
    (α_ ((nerveCircSimplex a₁ b₁).obj i) ((nerveCircSimplex a₂ b₂).obj i)
        ((nerveCircSimplex a₃ b₃).obj i)).hom ≫
      (𝟙 ((nerveCircSimplex a₁ b₁).obj i) ⊗ₘ
        (nerveSimplexInterchange a₂ b₂ a₃ b₃).app i) ≫
      (nerveSimplexInterchange a₁ b₁ (nerveBoxSimplex a₂ a₃) (nerveBoxSimplex b₂ b₃)).app i :=
  IsTwoFoldMonoidal.box_assoc_hexagon (a₁.obj i) (b₁.obj i) (a₂.obj i) (b₂.obj i) (a₃.obj i)
    (b₃.obj i)

/-- Internal ($\odot$) associativity hexagon for the simplicial interchange transformation
`CategoryTheory.nerveSimplexInterchange` at every vertex $i$ of $(N\mathbf{C})_n$. -/
theorem nerveSimplexInterchange_circ_assoc {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    ((α⊙_ (a₁.obj i) (a₂.obj i) (a₃.obj i)).hom ⊗ₘ
        (α⊙_ (b₁.obj i) (b₂.obj i) (b₃.obj i)).hom) ≫
      (nerveSimplexInterchange a₁ (nerveCircSimplex a₂ a₃) b₁ (nerveCircSimplex b₂ b₃)).app i ≫
      (𝟙 ((nerveBoxSimplex a₁ b₁).obj i) ⊙ₘ
        (nerveSimplexInterchange a₂ a₃ b₂ b₃).app i) =
    (nerveSimplexInterchange (nerveCircSimplex a₁ a₂) a₃ (nerveCircSimplex b₁ b₂) b₃).app i ≫
      ((nerveSimplexInterchange a₁ a₂ b₁ b₂).app i ⊙ₘ
        𝟙 ((nerveBoxSimplex a₃ b₃).obj i)) ≫
      (α⊙_ ((nerveBoxSimplex a₁ b₁).obj i) ((nerveBoxSimplex a₂ b₂).obj i)
        ((nerveBoxSimplex a₃ b₃).obj i)).hom :=
  IsTwoFoldMonoidal.circ_assoc_hexagon (a₁.obj i) (a₂.obj i) (a₃.obj i) (b₁.obj i) (b₂.obj i)
    (b₃.obj i)

/-- Left external ($\otimes$) unit coherence for `CategoryTheory.nerveSimplexInterchange`
relative to the unit $n$-simplex `CategoryTheory.nerveUnitSimplex`. -/
theorem nerveSimplexInterchange_box_left_unit {n : ℕ} (a b : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    ((λ⊙_ (𝟙_ C)).hom ⊗ₘ 𝟙 ((nerveCircSimplex a b).obj i)) ≫
        (λ_ ((nerveCircSimplex a b).obj i)).hom =
      (nerveSimplexInterchange (nerveUnitSimplex C n) (nerveUnitSimplex C n) a b).app i ≫
        ((λ_ (a.obj i)).hom ⊙ₘ (λ_ (b.obj i)).hom) :=
  IsTwoFoldMonoidal.box_left_unit (a.obj i) (b.obj i)

/-- Right external ($\otimes$) unit coherence for `CategoryTheory.nerveSimplexInterchange`
relative to the unit $n$-simplex `CategoryTheory.nerveUnitSimplex`. -/
theorem nerveSimplexInterchange_box_right_unit {n : ℕ} (a b : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    (𝟙 ((nerveCircSimplex a b).obj i) ⊗ₘ (ρ⊙_ (𝟙_ C)).hom) ≫
        (ρ_ ((nerveCircSimplex a b).obj i)).hom =
      (nerveSimplexInterchange a b (nerveUnitSimplex C n) (nerveUnitSimplex C n)).app i ≫
        ((ρ_ (a.obj i)).hom ⊙ₘ (ρ_ (b.obj i)).hom) :=
  IsTwoFoldMonoidal.box_right_unit (a.obj i) (b.obj i)

/-- Left internal ($\odot$) unit coherence for `CategoryTheory.nerveSimplexInterchange`
relative to the unit $n$-simplex `CategoryTheory.nerveUnitSimplex`. -/
theorem nerveSimplexInterchange_circ_left_unit {n : ℕ} (a b : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    (λ⊙_ (a.obj i)).hom ⊗ₘ (λ⊙_ (b.obj i)).hom =
      (nerveSimplexInterchange (nerveUnitSimplex C n) a (nerveUnitSimplex C n) b).app i ≫
        ((λ_ (𝟙_ C)).hom ⊙ₘ 𝟙 ((nerveBoxSimplex a b).obj i)) ≫
        (λ⊙_ ((nerveBoxSimplex a b).obj i)).hom :=
  IsTwoFoldMonoidal.circ_left_unit (a.obj i) (b.obj i)

/-- Right internal ($\odot$) unit coherence for `CategoryTheory.nerveSimplexInterchange`
relative to the unit $n$-simplex `CategoryTheory.nerveUnitSimplex`. -/
theorem nerveSimplexInterchange_circ_right_unit {n : ℕ} (a b : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    (ρ⊙_ (a.obj i)).hom ⊗ₘ (ρ⊙_ (b.obj i)).hom =
      (nerveSimplexInterchange a (nerveUnitSimplex C n) b (nerveUnitSimplex C n)).app i ≫
        (𝟙 ((nerveBoxSimplex a b).obj i) ⊙ₘ (ρ_ (𝟙_ C)).hom) ≫
        (ρ⊙_ ((nerveBoxSimplex a b).obj i)).hom :=
  IsTwoFoldMonoidal.circ_right_unit (a.obj i) (b.obj i)

end NerveSimplexCoherence

section DiscreteAndPiTwo

universe u

/-- Canonical bijection $\pi_0(\mathbf{D}(M)) \simeq M$ between `CategoryTheory.ConnectedComponents`
of `Discrete` and its underlying carrier type. -/
@[expose] def discreteConnectedComponentsEquiv (M : Type u) :
    CategoryTheory.ConnectedComponents (Discrete M) ≃ M where
  toFun := Quotient.lift Discrete.as (@eq_of_zigzag M)
  invFun m := CategoryTheory.ConnectedComponents.mk (Discrete.mk m)
  left_inv x := Quotient.inductionOn' x fun ⟨m⟩ ↦
    Eq.refl (CategoryTheory.ConnectedComponents.mk (Discrete.mk m))
  right_inv m := Eq.refl m

/-- Definitional unfolding of `CategoryTheory.discreteConnectedComponentsEquiv`. -/
lemma discreteConnectedComponentsEquiv_def (M : Type u)
    (x : CategoryTheory.ConnectedComponents (Discrete M)) :
    discreteConnectedComponentsEquiv M x = Quotient.lift Discrete.as (@eq_of_zigzag M) x := rfl

/-- Evaluation of `CategoryTheory.discreteConnectedComponentsEquiv` on a discrete object
class. -/
@[simp, grind =] lemma discreteConnectedComponentsEquiv_mk (M : Type u) (m : M) :
    discreteConnectedComponentsEquiv M
        (CategoryTheory.ConnectedComponents.mk (Discrete.mk m)) = m := rfl

/-- Inverse evaluation of `CategoryTheory.discreteConnectedComponentsEquiv`. -/
@[simp, grind =] lemma discreteConnectedComponentsEquiv_symm_apply (M : Type u) (m : M) :
    (discreteConnectedComponentsEquiv M).symm m =
      CategoryTheory.ConnectedComponents.mk (Discrete.mk m) := rfl

/-- Categorical connected components of `Discrete M` inherit nontriviality from `M`. -/
instance instNontrivialConnectedComponentsDiscrete {M : Type u} [Nontrivial M] :
    Nontrivial (CategoryTheory.ConnectedComponents (Discrete M)) :=
  (discreteConnectedComponentsEquiv M).nontrivial

/-- Nontriviality witness: on `Discrete (Multiplicative ℤ)`, the simplicial nerve has distinct
connected components. -/
theorem exists_ne_nervePiZero_discrete_int :
    ∃ x y : SSet.π₀ (nerve (Discrete (Multiplicative ℤ))), x ≠ y :=
  exists_pair_ne (SSet.π₀ (nerve (Discrete (Multiplicative ℤ))))

/-- Canonical multiplicative isomorphism $\pi_0(\mathbf{D}(M)) \simeq^* M$ identifying the
Eckmann--Hilton commutative monoid on $\pi_0(\mathbf{D}(M))$ with $M$. -/
@[expose] def commMonoidConnectedComponentsMulEquiv (M : Type u) [CommMonoid M] :
    @MulEquiv (CategoryTheory.ConnectedComponents (Discrete M)) M
      (@connectedComponentsCommMonoid (Discrete M) _ _
        (Discrete.twoFoldMonoidalCategoryStruct M)).toMul _ :=
  let : TwoFoldMonoidalCategoryStruct (Discrete M) := Discrete.twoFoldMonoidalCategoryStruct M
  let : CommMonoid (CategoryTheory.ConnectedComponents (Discrete M)) :=
    connectedComponentsCommMonoid (Discrete M)
  { discreteConnectedComponentsEquiv M with
    map_mul' := fun x y ↦ Quotient.inductionOn₂' x y fun ⟨a⟩ ⟨b⟩ ↦ Eq.refl (a * b) }

/-- Underlying equivalence of `CategoryTheory.commMonoidConnectedComponentsMulEquiv`. -/
lemma commMonoidConnectedComponentsMulEquiv_def (M : Type u) [CommMonoid M] :
    @MulEquiv.toEquiv (CategoryTheory.ConnectedComponents (Discrete M)) M
      (@connectedComponentsCommMonoid (Discrete M) _ _
        (Discrete.twoFoldMonoidalCategoryStruct M)).toMul _
      (commMonoidConnectedComponentsMulEquiv M) = discreteConnectedComponentsEquiv M := rfl

/-- Forward evaluation of `CategoryTheory.commMonoidConnectedComponentsMulEquiv`. -/
@[simp, grind =] lemma commMonoidConnectedComponentsMulEquiv_apply (M : Type u) [CommMonoid M]
    (x : CategoryTheory.ConnectedComponents (Discrete M)) :
    commMonoidConnectedComponentsMulEquiv M x = discreteConnectedComponentsEquiv M x := rfl

/-- Inverse evaluation of `CategoryTheory.commMonoidConnectedComponentsMulEquiv`. -/
@[simp, grind =] lemma commMonoidConnectedComponentsMulEquiv_symm_apply
    (M : Type u) [CommMonoid M] (m : M) :
    @MulEquiv.symm (CategoryTheory.ConnectedComponents (Discrete M)) M
      (@connectedComponentsCommMonoid (Discrete M) _ _
        (Discrete.twoFoldMonoidalCategoryStruct M)).toMul _
      (commMonoidConnectedComponentsMulEquiv M) m =
      CategoryTheory.ConnectedComponents.mk (Discrete.mk m) := rfl

/-- Canonical `TwoFoldMonoidalCategoryStruct` on `Discrete` of the
second homotopy group $\pi_2(X, x_0)$ of a pointed topological space $(X, x_0)$. -/
@[expose, instance_reducible] noncomputable def homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    TwoFoldMonoidalCategoryStruct (Discrete (HomotopyGroup.Pi 2 X x₀)) :=
  Discrete.twoFoldMonoidalCategoryStruct (HomotopyGroup.Pi 2 X x₀)

/-- Definitional unfolding of
`CategoryTheory.homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct`. -/
lemma homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct_def
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct X x₀ =
      Discrete.twoFoldMonoidalCategoryStruct (HomotopyGroup.Pi 2 X x₀) := rfl

/-- Coherence of the discrete $2$-fold monoidal category structure on $\pi_2(X, x_0)$. -/
theorem isTwoFoldMonoidal_homotopyGroupPiTwo (X : Type u) [TopologicalSpace X] (x₀ : X) :
    @IsTwoFoldMonoidal (Discrete (HomotopyGroup.Pi 2 X x₀)) _ _
      (homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct X x₀) :=
  Discrete.isTwoFoldMonoidal (HomotopyGroup.Pi 2 X x₀)

/-- Canonical multiplicative isomorphism identifying the Eckmann--Hilton connected-components
monoid of `CategoryTheory.homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct` with
$\pi_2(X, x_0)$. -/
@[expose] noncomputable def homotopyGroupPiTwoConnectedComponentsMulEquiv
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    @MulEquiv (CategoryTheory.ConnectedComponents (Discrete (HomotopyGroup.Pi 2 X x₀)))
      (HomotopyGroup.Pi 2 X x₀)
      (@connectedComponentsCommMonoid (Discrete (HomotopyGroup.Pi 2 X x₀)) _ _
        (homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct X x₀)).toMul _ :=
  commMonoidConnectedComponentsMulEquiv (HomotopyGroup.Pi 2 X x₀)

/-- Definitional unfolding of
`CategoryTheory.homotopyGroupPiTwoConnectedComponentsMulEquiv`. -/
lemma homotopyGroupPiTwoConnectedComponentsMulEquiv_def
    (X : Type u) [TopologicalSpace X] (x₀ : X) :
    homotopyGroupPiTwoConnectedComponentsMulEquiv X x₀ =
      commMonoidConnectedComponentsMulEquiv (HomotopyGroup.Pi 2 X x₀) := rfl

/-- Forward evaluation of
`CategoryTheory.homotopyGroupPiTwoConnectedComponentsMulEquiv`. -/
@[simp, grind =] lemma homotopyGroupPiTwoConnectedComponentsMulEquiv_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X)
    (z : CategoryTheory.ConnectedComponents (Discrete (HomotopyGroup.Pi 2 X x₀))) :
    homotopyGroupPiTwoConnectedComponentsMulEquiv X x₀ z =
      discreteConnectedComponentsEquiv (HomotopyGroup.Pi 2 X x₀) z := rfl

/-- Inverse evaluation of
`CategoryTheory.homotopyGroupPiTwoConnectedComponentsMulEquiv`. -/
@[simp, grind =] lemma homotopyGroupPiTwoConnectedComponentsMulEquiv_symm_apply
    (X : Type u) [TopologicalSpace X] (x₀ : X) (g : HomotopyGroup.Pi 2 X x₀) :
    @MulEquiv.symm (CategoryTheory.ConnectedComponents (Discrete (HomotopyGroup.Pi 2 X x₀)))
      (HomotopyGroup.Pi 2 X x₀)
      (@connectedComponentsCommMonoid (Discrete (HomotopyGroup.Pi 2 X x₀)) _ _
        (homotopyGroupPiTwoTwoFoldMonoidalCategoryStruct X x₀)).toMul _
      (homotopyGroupPiTwoConnectedComponentsMulEquiv X x₀) g =
      CategoryTheory.ConnectedComponents.mk (Discrete.mk g) := rfl

end DiscreteAndPiTwo

end CategoryTheory
