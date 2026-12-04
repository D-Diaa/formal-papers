/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence

/-!
# Coordinate Weil Restriction Adjunction and Finitely Presented Affine Group Schemes

Let $A \to B$ be a finite projective homomorphism of commutative rings, and let $H$ be a finitely
presented commutative $B$-bialgebra or $B$-Hopf algebra. This module sets up the coordinate-side
adjunction for `TauCeti.Algebra.WeilRestriction A B H` and restricts the affine Hopf-spectrum
anti-equivalence to finitely presented objects:

1. **Bialgebraic universal point and coordinate adjunction**: upgrades `universalPoint A B H` to a
   $B$-bialgebra homomorphism (`universalPointBialgHom`), upgrades `homEquiv` to a natural
   equivalence of bialgebra homomorphisms (`bialgHomEquiv`), and proves naturality in both arguments
   and both triangle identities against `diagonal`.
2. **Finitely presented categories and restricted anti-equivalence**: defines
   `FinitelyPresentedCommHopfAlgCat` and `FinitelyPresentedAffineGroupSchemeCat`, constructs
   `FinitelyPresentedCommHopfAlgCat.baseChangeFunctor`,
   `FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor`, and the coordinate adjunction
   `FinitelyPresentedCommHopfAlgCat.weilRestrictionBaseChangeAdjunction`, and restricts the affine
   Hopf-spectrum anti-equivalence to
   `finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.universalPointBialgHom`,
  `TauCeti.Algebra.WeilRestriction.bialgHomEquiv`,
  `TauCeti.Algebra.WeilRestriction.diagonal_comp_mapBialgHom_universalPointBialgHom`,
  `TauCeti.Algebra.WeilRestriction.map_diagonal_comp_universalPointBialgHom`
* `TauCeti.finitelyPresentedCommHopfAlgProperty`, `TauCeti.FinitelyPresentedCommHopfAlgCat`,
  `TauCeti.FinitelyPresentedCommHopfAlgCat.baseChangeFunctor`,
  `TauCeti.FinitelyPresentedCommHopfAlgCat.weilRestrictionFunctor`,
  `TauCeti.FinitelyPresentedCommHopfAlgCat.weilRestrictionBaseChangeAdjunction`
* `TauCeti.finitelyPresentedAffineGroupSchemeProperty`,
  `TauCeti.FinitelyPresentedAffineGroupSchemeCat`,
  `TauCeti.finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat`,
  `TauCeti.finitelyPresented_objectProperty_iff_coordinate`
-/

public section

open Bialgebra WithConv CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section Helpers

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

private noncomputable def lTensorBialgHom {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂]
    [Bialgebra A K₁] [Bialgebra A K₂] (g : K₁ →ₐc[A] K₂) : B ⊗[A] K₁ →ₐc[B] B ⊗[A] K₂ :=
  Bialgebra.TensorProduct.map (BialgHom.id B B) g

private lemma lTensorBialgHom_toAlgHom {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂]
    [Bialgebra A K₁] [Bialgebra A K₂] (g : K₁ →ₐc[A] K₂) :
    (lTensorBialgHom A B g : B ⊗[A] K₁ →ₐ[B] B ⊗[A] K₂) =
      Algebra.TensorProduct.lTensor (S := B) B (g : K₁ →ₐ[A] K₂) := by
  apply Algebra.TensorProduct.ext'; intro b k; simp [lTensorBialgHom]

end Helpers

section UniversalPointBialgHom

variable (A B H : Type*) [CommRing A] [CommRing B] [CommRing H] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B] [Bialgebra B H]

/-- The universal point of the Weil restriction of a finitely presented commutative $B$-bialgebra
respects the counit. -/
theorem counitAlgHom_comp_universalPoint :
    (counitAlgHom B (B ⊗[A] WeilRestriction A B H)).comp (universalPoint A B H) =
      counitAlgHom B H := by
  have hcounit : counitAlgHom B (B ⊗[A] WeilRestriction A B H) =
      (Algebra.TensorProduct.rid A B B).toAlgHom.comp
        (Algebra.TensorProduct.lTensor (S := B) B (counit A B H)) := by
    apply Algebra.TensorProduct.ext'; intro b w; rw [AlgHom.comp_apply, ← counitAlgHom_eq]; simp
  rw [hcounit, AlgHom.comp_assoc, ← homEquiv_apply, homEquiv_counit]
  apply AlgHom.ext; intro h; simp [AlgHom.convOne_def, Algebra.algebraMap_eq_smul_one]

/-- The universal point of the Weil restriction of a finitely presented commutative $B$-bialgebra
respects comultiplication. -/
theorem map_universalPoint_comp_comulAlgHom :
    (Algebra.TensorProduct.map (universalPoint A B H) (universalPoint A B H)).comp
        (comulAlgHom B H) =
      (comulAlgHom B (B ⊗[A] WeilRestriction A B H)).comp (universalPoint A B H) := by
  let W := WeilRestriction A B H
  let e := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv A B W W
  have he_mul (u v : B ⊗[A] W) :
      e.symm (u ⊗ₜ[B] v) =
        Algebra.TensorProduct.lTensor (S := B) B
            (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := W) (B := W)) u *
          Algebra.TensorProduct.lTensor (S := B) B
            (Algebra.TensorProduct.includeRight (R := A) (A := W) (B := W)) v := by
    induction u using TensorProduct.inductionOn with
    | tmul b₁ w₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul b₂ w₂ =>
        rw [TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul]
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => simp [TensorProduct.tmul_add, mul_add, hx, hy]
    | add x y hx hy => simp [TensorProduct.add_tmul, add_mul, hx, hy]
  have hcomul : comulAlgHom B (B ⊗[A] W) =
      e.toAlgHom.comp (Algebra.TensorProduct.lTensor (S := B) B (comul A B H)) := by
    apply AlgHom.ext; intro z
    rw [AlgHom.comp_apply, _root_.TensorProduct.comulAlgHom_baseChange, ← comulAlgHom_eq]
    exact (DFunLike.congr_fun
      (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_toLinearEquiv A B W W) _).symm
  have hrhs : (comulAlgHom B (B ⊗[A] W)).comp (universalPoint A B H) =
      e.toAlgHom.comp ((toConv (homEquiv A B H (W ⊗[A] W) Algebra.TensorProduct.includeLeft) *
        toConv (homEquiv A B H (W ⊗[A] W) Algebra.TensorProduct.includeRight)).ofConv) := by
    rw [hcomul, AlgHom.comp_assoc, ← homEquiv_apply, homEquiv_comul]
  apply AlgHom.ext; intro h; apply e.symm.injective
  rw [hrhs, AlgHom.comp_apply]
  conv_rhs => rw [AlgHom.comp_apply]; change e.symm (e _); rw [e.symm_apply_apply]
  rw [AlgHom.convMul_def, ofConv_toConv, AlgHom.comp_apply, AlgHom.comp_apply]
  generalize comulAlgHom B H h = z
  induction z using TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [he_mul]
  | add x y hx hy => simp [hx, hy]

/-- The universal point of the Weil restriction of a finitely presented commutative $B$-bialgebra
as a $B$-bialgebra homomorphism `H →ₐc[B] B ⊗[A] WeilRestriction A B H`. -/
noncomputable def universalPointBialgHom [Algebra.FinitePresentation B H] :
    H →ₐc[B] B ⊗[A] WeilRestriction A B H :=
  .ofAlgHom (universalPoint A B H) (counitAlgHom_comp_universalPoint A B H)
    (map_universalPoint_comp_comulAlgHom A B H)

variable [Algebra.FinitePresentation B H]

/-- Explicit definition of `universalPointBialgHom` in terms of `universalPoint`. -/
theorem universalPointBialgHom_def :
    universalPointBialgHom A B H =
      BialgHom.ofAlgHom (universalPoint A B H) (counitAlgHom_comp_universalPoint A B H)
        (map_universalPoint_comp_comulAlgHom A B H) := by rfl

@[simp, grind =]
theorem universalPointBialgHom_toAlgHom :
    (universalPointBialgHom A B H : H →ₐ[B] B ⊗[A] WeilRestriction A B H) =
      universalPoint A B H := by rfl

@[simp, grind =]
theorem universalPointBialgHom_apply (h : H) :
    universalPointBialgHom A B H h = universalPoint A B H h := by rfl

section BialgHomEquiv

variable (H₀ : Type*) [CommRing H₀] [Bialgebra A H₀]

omit [Algebra.FinitePresentation B H] in
/-- The $A$-algebra map out of `WeilRestriction A B H` classifying `f : H →ₐc[B] B ⊗[A] H₀`
respects the counit. -/
theorem counitAlgHom_comp_homEquiv_symm (f : H →ₐc[B] B ⊗[A] H₀) :
    (counitAlgHom A H₀).comp ((homEquiv A B H H₀).symm (f : H →ₐ[B] B ⊗[A] H₀)) =
      counitAlgHom A (WeilRestriction A B H) := by
  apply (homEquiv A B H A).injective
  rw [homEquiv_comp, Equiv.apply_symm_apply, counitAlgHom_eq, homEquiv_counit]
  have hcounit : (Algebra.TensorProduct.rid A B B).toAlgHom.comp
      (Algebra.TensorProduct.lTensor (S := B) B (counitAlgHom A H₀)) =
      counitAlgHom B (B ⊗[A] H₀) := by
    apply Algebra.TensorProduct.ext'; intro b x; simp
  apply AlgHom.ext; intro h; apply (Algebra.TensorProduct.rid A B B).injective
  change ((Algebra.TensorProduct.rid A B B).toAlgHom.comp
      ((Algebra.TensorProduct.lTensor (S := B) B (counitAlgHom A H₀)).comp
        (f : H →ₐ[B] B ⊗[A] H₀))) h =
    (Algebra.TensorProduct.rid A B B) ((1 : WithConv (H →ₐ[B] B ⊗[A] A)).ofConv h)
  rw [← AlgHom.comp_assoc, hcounit, BialgHom.counitAlgHom_comp]
  simp [AlgHom.convOne_def, Algebra.algebraMap_eq_smul_one]

omit [Algebra.FinitePresentation B H] in
/-- The $A$-algebra map out of `WeilRestriction A B H` classifying `f : H →ₐc[B] B ⊗[A] H₀`
respects comultiplication. -/
theorem map_homEquiv_symm_comp_comulAlgHom (f : H →ₐc[B] B ⊗[A] H₀) :
    (Algebra.TensorProduct.map
        ((homEquiv A B H H₀).symm (f : H →ₐ[B] B ⊗[A] H₀))
        ((homEquiv A B H H₀).symm (f : H →ₐ[B] B ⊗[A] H₀))).comp
      (comulAlgHom A (WeilRestriction A B H)) =
      (comulAlgHom A H₀).comp ((homEquiv A B H H₀).symm (f : H →ₐ[B] B ⊗[A] H₀)) := by
  apply (homEquiv A B H (H₀ ⊗[A] H₀)).injective
  rw [comulAlgHom_eq, homEquiv_comp_comul, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]
  rw [homEquiv_comp (A := A) (B := B) (C := H) (T := H₀) (T' := H₀ ⊗[A] H₀),
    homEquiv_comp (A := A) (B := B) (C := H) (T := H₀) (T' := H₀ ⊗[A] H₀),
    homEquiv_comp (A := A) (B := B) (C := H) (T := H₀) (T' := H₀ ⊗[A] H₀),
    Equiv.apply_symm_apply]
  have hl : Algebra.TensorProduct.map (AlgHom.id B B)
      (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := H₀) (B := H₀)) =
      (TauCeti.AlgHom.pointsLTensor B
        (toConv (Algebra.TensorProduct.includeLeft
          (R := A) (S := A) (A := H₀) (B := H₀)))).ofConv :=
    (TauCeti.AlgHom.ofConv_pointsLTensor B _).symm
  have hr : Algebra.TensorProduct.map (AlgHom.id B B)
      (Algebra.TensorProduct.includeRight (R := A) (A := H₀) (B := H₀)) =
      (TauCeti.AlgHom.pointsLTensor B
        (toConv (Algebra.TensorProduct.includeRight (R := A) (A := H₀) (B := H₀)))).ofConv :=
    (TauCeti.AlgHom.ofConv_pointsLTensor B _).symm
  have hc : Algebra.TensorProduct.lTensor (S := B) B (comulAlgHom A H₀) =
      (TauCeti.AlgHom.pointsLTensor B (toConv (comulAlgHom A H₀))).ofConv :=
    (TauCeti.AlgHom.ofConv_pointsLTensor B _).symm
  rw [← AlgHom.convMul_comp_bialgHom_distrib]
  congr 1
  rw [hl, hr, hc, toConv_ofConv, toConv_ofConv, ← map_mul,
    ← TauCeti.Bialgebra.comulPoint_eq_include_mul]

/-- The coordinate adjunction equivalence between $A$-bialgebra homomorphisms out of
`WeilRestriction A B H` and $B$-bialgebra homomorphisms into the base change `B ⊗[A] H₀`. -/
noncomputable def bialgHomEquiv :
    (WeilRestriction A B H →ₐc[A] H₀) ≃ (H →ₐc[B] B ⊗[A] H₀) where
  toFun g := (lTensorBialgHom A B g).comp (universalPointBialgHom A B H)
  invFun f := BialgHom.ofAlgHom ((homEquiv A B H H₀).symm (f : H →ₐ[B] B ⊗[A] H₀))
    (counitAlgHom_comp_homEquiv_symm A B H H₀ f)
    (map_homEquiv_symm_comp_comulAlgHom A B H H₀ f)
  left_inv g := by
    apply BialgHom.coe_toAlgHom_injective
    change (homEquiv A B H H₀).symm (((lTensorBialgHom A B g).toAlgHom).comp
      (universalPoint A B H)) = (g : WeilRestriction A B H →ₐ[A] H₀)
    rw [lTensorBialgHom_toAlgHom, ← homEquiv_apply]
    exact (homEquiv A B H H₀).symm_apply_apply (g : WeilRestriction A B H →ₐ[A] H₀)
  right_inv f := by
    apply BialgHom.coe_toAlgHom_injective
    change ((lTensorBialgHom A B _).toAlgHom).comp (universalPoint A B H) =
      (f : H →ₐ[B] B ⊗[A] H₀)
    rw [lTensorBialgHom_toAlgHom, ← homEquiv_apply]
    exact (homEquiv A B H H₀).apply_symm_apply (f : H →ₐ[B] B ⊗[A] H₀)

/-- Explicit formula for `bialgHomEquiv` via scalar extension and `universalPointBialgHom`. -/
theorem bialgHomEquiv_def (g : WeilRestriction A B H →ₐc[A] H₀) :
    bialgHomEquiv A B H H₀ g =
      (Bialgebra.TensorProduct.map (BialgHom.id B B) g).comp (universalPointBialgHom A B H) := by
  rfl

@[simp, grind =]
theorem bialgHomEquiv_toAlgHom (g : WeilRestriction A B H →ₐc[A] H₀) :
    (bialgHomEquiv A B H H₀ g : H →ₐ[B] B ⊗[A] H₀) =
      homEquiv A B H H₀ (g : WeilRestriction A B H →ₐ[A] H₀) := by
  change ((lTensorBialgHom A B g).toAlgHom).comp (universalPoint A B H) = _
  rw [lTensorBialgHom_toAlgHom, homEquiv_apply]

@[simp, grind =]
theorem bialgHomEquiv_apply (g : WeilRestriction A B H →ₐc[A] H₀) (h : H) :
    bialgHomEquiv A B H H₀ g h = homEquiv A B H H₀ (g : WeilRestriction A B H →ₐ[A] H₀) h := by
  rw [← BialgHom.coe_toAlgHom, bialgHomEquiv_toAlgHom]

@[simp, grind =]
theorem bialgHomEquiv_symm_toAlgHom (f : H →ₐc[B] B ⊗[A] H₀) :
    ((bialgHomEquiv A B H H₀).symm f : WeilRestriction A B H →ₐ[A] H₀) =
      (homEquiv A B H H₀).symm (f : H →ₐ[B] B ⊗[A] H₀) := by rfl

@[simp, grind =]
theorem bialgHomEquiv_symm_apply (f : H →ₐc[B] B ⊗[A] H₀) (w : WeilRestriction A B H) :
    (bialgHomEquiv A B H H₀).symm f w = (homEquiv A B H H₀).symm (f : H →ₐ[B] B ⊗[A] H₀) w := by
  rfl

end BialgHomEquiv

@[simp]
theorem bialgHomEquiv_id :
    bialgHomEquiv A B H (WeilRestriction A B H) (BialgHom.id A (WeilRestriction A B H)) =
      universalPointBialgHom A B H := by
  apply BialgHom.coe_toAlgHom_injective; simp

@[simp]
theorem bialgHomEquiv_symm_universalPointBialgHom :
    (bialgHomEquiv A B H (WeilRestriction A B H)).symm (universalPointBialgHom A B H) =
      BialgHom.id A (WeilRestriction A B H) :=
  (bialgHomEquiv A B H (WeilRestriction A B H)).symm_apply_eq.mpr (bialgHomEquiv_id A B H).symm

/-- Naturality of `bialgHomEquiv` in the target $A$-bialgebra `H₀`. -/
theorem bialgHomEquiv_comp {H₀ H₁ : Type*} [CommRing H₀] [CommRing H₁]
    [Bialgebra A H₀] [Bialgebra A H₁]
    (g : WeilRestriction A B H →ₐc[A] H₀) (ψ : H₀ →ₐc[A] H₁) :
    bialgHomEquiv A B H H₁ (ψ.comp g) =
      (Bialgebra.TensorProduct.map (BialgHom.id B B) ψ).comp (bialgHomEquiv A B H H₀ g) := by
  apply BialgHom.coe_toAlgHom_injective
  rw [bialgHomEquiv_toAlgHom, BialgHom.comp_toAlgHom, BialgHom.comp_toAlgHom,
    bialgHomEquiv_toAlgHom, homEquiv_comp, ← lTensorBialgHom_toAlgHom A B ψ]
  rfl

/-- Naturality of `bialgHomEquiv` in the source $B$-bialgebra `H`. -/
theorem bialgHomEquiv_comp_mapBialgHom {H' H₀ : Type*} [CommRing H'] [CommRing H₀]
    [Bialgebra B H'] [Algebra.FinitePresentation B H'] [Bialgebra A H₀]
    (φ : H' →ₐc[B] H) (g : WeilRestriction A B H →ₐc[A] H₀) :
    bialgHomEquiv A B H' H₀ (g.comp (mapBialgHom A B φ)) =
      (bialgHomEquiv A B H H₀ g).comp φ := by
  apply BialgHom.coe_toAlgHom_injective
  rw [bialgHomEquiv_toAlgHom, BialgHom.comp_toAlgHom, BialgHom.comp_toAlgHom,
    mapBialgHom_toAlgHom, homEquiv_comp_map, bialgHomEquiv_toAlgHom]

/-- Left triangle identity for the bialgebra Weil restriction adjunction: applying `mapBialgHom` to
`universalPointBialgHom` and composing with `diagonal` recovers the identity on
`WeilRestriction A B H`. -/
theorem diagonal_comp_mapBialgHom_universalPointBialgHom :
    (diagonal A B (WeilRestriction A B H)).comp
        (mapBialgHom A B (universalPointBialgHom A B H)) =
      BialgHom.id A (WeilRestriction A B H) := by
  apply (bialgHomEquiv A B H (WeilRestriction A B H)).injective
  rw [bialgHomEquiv_comp_mapBialgHom, bialgHomEquiv_id]
  apply BialgHom.coe_toAlgHom_injective
  rw [BialgHom.comp_toAlgHom, bialgHomEquiv_toAlgHom, homEquiv_diagonal, AlgHom.id_comp,
    universalPointBialgHom_toAlgHom]

end UniversalPointBialgHom

section TriangleIdentities

variable (A B H₀ : Type*) [CommRing A] [CommRing B] [CommRing H₀] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B] [Bialgebra A H₀] [Algebra.FinitePresentation A H₀]

@[simp]
theorem bialgHomEquiv_diagonal :
    bialgHomEquiv A B (B ⊗[A] H₀) H₀ (diagonal A B H₀) = BialgHom.id B (B ⊗[A] H₀) := by
  apply BialgHom.coe_toAlgHom_injective
  rw [bialgHomEquiv_toAlgHom, homEquiv_diagonal]; rfl

@[simp]
theorem bialgHomEquiv_symm_id :
    (bialgHomEquiv A B (B ⊗[A] H₀) H₀).symm (BialgHom.id B (B ⊗[A] H₀)) = diagonal A B H₀ :=
  (bialgHomEquiv A B (B ⊗[A] H₀) H₀).symm_apply_eq.mpr (bialgHomEquiv_diagonal A B H₀).symm

/-- Right triangle identity for the bialgebra Weil restriction adjunction: extending `diagonal` by
scalars to $B$ and composing with `universalPointBialgHom` recovers the identity on `B ⊗[A] H₀`. -/
theorem map_diagonal_comp_universalPointBialgHom :
    (Bialgebra.TensorProduct.map (BialgHom.id B B) (diagonal A B H₀)).comp
        (universalPointBialgHom A B (B ⊗[A] H₀)) = BialgHom.id B (B ⊗[A] H₀) :=
  bialgHomEquiv_diagonal A B H₀

end TriangleIdentities

end TauCeti.Algebra.WeilRestriction

namespace TauCeti

universe u

/-- The object property on commutative $R$-Hopf algebras selecting those whose underlying
$R$-algebra is of finite presentation. -/
@[expose] def finitelyPresentedCommHopfAlgProperty (R : Type u) [CommRing R] :
    ObjectProperty (CommHopfAlgCat.{u} R) := fun H ↦ Algebra.FinitePresentation R H

@[simp, grind =]
lemma finitelyPresentedCommHopfAlgProperty_iff {R : Type u} [CommRing R]
    (H : CommHopfAlgCat.{u} R) :
    finitelyPresentedCommHopfAlgProperty R H ↔ Algebra.FinitePresentation R H := Iff.rfl

/-- The full subcategory of finitely presented commutative $R$-Hopf algebras. -/
abbrev FinitelyPresentedCommHopfAlgCat (R : Type u) [CommRing R] : Type _ :=
  (finitelyPresentedCommHopfAlgProperty R).FullSubcategory

namespace FinitelyPresentedCommHopfAlgCat

section Basic

variable {R : Type u} [CommRing R]

/-- Coercion from a bundled finitely presented commutative Hopf algebra to its carrier type. -/
instance : CoeSort (FinitelyPresentedCommHopfAlgCat.{u} R) (Type u) := ⟨fun H ↦ H.obj⟩

/-- Commutative ring instance on a bundled finitely presented commutative Hopf algebra. -/
instance commRing (H : FinitelyPresentedCommHopfAlgCat.{u} R) : CommRing H :=
  inferInstanceAs (CommRing H.obj)

/-- Hopf algebra instance on a bundled finitely presented commutative Hopf algebra. -/
instance hopfAlgebra (H : FinitelyPresentedCommHopfAlgCat.{u} R) : _root_.HopfAlgebra R H :=
  inferInstanceAs (_root_.HopfAlgebra R H.obj)

/-- Finite-presentation instance on a bundled finitely presented commutative Hopf algebra. -/
instance finitePresentation (H : FinitelyPresentedCommHopfAlgCat.{u} R) :
    Algebra.FinitePresentation R H := H.property

variable (R) in
/-- Bundle a finitely presented commutative $R$-Hopf algebra from unbundled typeclasses. -/
abbrev of (H : Type u) [CommRing H] [_root_.HopfAlgebra R H] [Algebra.FinitePresentation R H] :
    FinitelyPresentedCommHopfAlgCat.{u} R :=
  ⟨_root_.CommHopfAlgCat.of R H,
    inferInstanceAs (Algebra.FinitePresentation R (_root_.CommHopfAlgCat.of R H))⟩

/-- Extract the underlying $R$-bialgebra homomorphism of a morphism in
`FinitelyPresentedCommHopfAlgCat R`. -/
abbrev toBialgHom {H K : FinitelyPresentedCommHopfAlgCat.{u} R} (φ : H ⟶ K) : H →ₐc[R] K :=
  φ.hom.hom

/-- Bundle an $R$-bialgebra homomorphism between finitely presented commutative Hopf algebras. -/
abbrev ofHom {H K : Type u} [CommRing H] [CommRing K]
    [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R K]
    [Algebra.FinitePresentation R H] [Algebra.FinitePresentation R K] (φ : H →ₐc[R] K) :
    of R H ⟶ of R K := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom φ)

@[ext]
lemma hom_ext {H K : FinitelyPresentedCommHopfAlgCat.{u} R} {φ ψ : H ⟶ K}
    (h : toBialgHom φ = toBialgHom ψ) : φ = ψ :=
  ObjectProperty.hom_ext (P := finitelyPresentedCommHopfAlgProperty R)
    (_root_.CommHopfAlgCat.hom_ext h)

@[simp] lemma toBialgHom_id {H : FinitelyPresentedCommHopfAlgCat.{u} R} :
    toBialgHom (𝟙 H : H ⟶ H) = BialgHom.id R H := rfl

@[simp] lemma toBialgHom_comp {H K L : FinitelyPresentedCommHopfAlgCat.{u} R}
    (φ : H ⟶ K) (ψ : K ⟶ L) : toBialgHom (φ ≫ ψ) = (toBialgHom ψ).comp (toBialgHom φ) := rfl

@[simp] lemma ofHom_toBialgHom {H K : FinitelyPresentedCommHopfAlgCat.{u} R} (φ : H ⟶ K) :
    ofHom (toBialgHom φ) = φ := rfl

@[simp] lemma toBialgHom_ofHom {H K : Type u} [CommRing H] [CommRing K]
    [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R K]
    [Algebra.FinitePresentation R H] [Algebra.FinitePresentation R K] (φ : H →ₐc[R] K) :
    toBialgHom (ofHom (R := R) φ) = φ := rfl

@[simp] lemma forget₂_commHopfAlgCat_obj (H : FinitelyPresentedCommHopfAlgCat.{u} R) :
    (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).obj H = H.obj := rfl

@[simp] lemma forget₂_commHopfAlgCat_map {H K : FinitelyPresentedCommHopfAlgCat.{u} R}
    (φ : H ⟶ K) :
    (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).map φ = φ.hom := rfl

end Basic

section CoordinateAdjunction

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Scalar extension of finitely presented commutative Hopf algebras along `A → B`. -/
@[expose] noncomputable def baseChangeFunctor :
    FinitelyPresentedCommHopfAlgCat.{u} A ⥤ FinitelyPresentedCommHopfAlgCat.{u} B where
  obj H := of B (B ⊗[A] H.obj)
  map φ := ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (K := B) φ.hom)
  map_id H := ObjectProperty.hom_ext (P := finitelyPresentedCommHopfAlgProperty B)
    ((CommHopfAlgCat.baseChangeFunctor (K := B)).map_id H.obj)
  map_comp φ ψ := ObjectProperty.hom_ext (P := finitelyPresentedCommHopfAlgProperty B)
    ((CommHopfAlgCat.baseChangeFunctor (K := B)).map_comp φ.hom ψ.hom)

/-- Object-level formula for scalar extension on `FinitelyPresentedCommHopfAlgCat`. -/
lemma baseChangeFunctor_obj (H : FinitelyPresentedCommHopfAlgCat.{u} A) :
    (baseChangeFunctor A B).obj H = of B (B ⊗[A] H.obj) := rfl

@[simp] lemma baseChangeFunctor_map_hom {H K : FinitelyPresentedCommHopfAlgCat.{u} A} (φ : H ⟶ K) :
    ((baseChangeFunctor A B).map φ).hom = CommHopfAlgCat.baseChangeMap (K := B) φ.hom := rfl

section WeilRestriction

variable [Module.Finite A B] [Module.Projective A B]

/-- Weil restriction of finitely presented commutative Hopf algebras along a finite projective
extension `A → B`. -/
@[expose] noncomputable def weilRestrictionFunctor :
    FinitelyPresentedCommHopfAlgCat.{u} B ⥤ FinitelyPresentedCommHopfAlgCat.{u} A where
  obj H := of A (Algebra.WeilRestriction A B H)
  map φ := ofHom (Algebra.WeilRestriction.mapBialgHom A B (toBialgHom φ))
  map_id H := by apply hom_ext; simp
  map_comp φ ψ := by apply hom_ext; simp [Algebra.WeilRestriction.mapBialgHom_comp]

/-- Object-level formula for Weil restriction on `FinitelyPresentedCommHopfAlgCat`. -/
lemma weilRestrictionFunctor_obj (H : FinitelyPresentedCommHopfAlgCat.{u} B) :
    (weilRestrictionFunctor A B).obj H = of A (Algebra.WeilRestriction A B H) := rfl

@[simp] lemma toBialgHom_weilRestrictionFunctor_map
    {H K : FinitelyPresentedCommHopfAlgCat.{u} B} (φ : H ⟶ K) :
    toBialgHom ((weilRestrictionFunctor A B).map φ) =
      Algebra.WeilRestriction.mapBialgHom A B (toBialgHom φ) := rfl

/-- The hom-set equivalence between morphisms out of `weilRestrictionFunctor` and morphisms into
`baseChangeFunctor` on finitely presented commutative Hopf algebras. -/
noncomputable def coordHomEquiv
    (H : FinitelyPresentedCommHopfAlgCat.{u} B) (H₀ : FinitelyPresentedCommHopfAlgCat.{u} A) :
    ((weilRestrictionFunctor A B).obj H ⟶ H₀) ≃ (H ⟶ (baseChangeFunctor A B).obj H₀) where
  toFun g := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
    (Algebra.WeilRestriction.bialgHomEquiv A B H.obj H₀.obj (toBialgHom g)))
  invFun f := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
    ((Algebra.WeilRestriction.bialgHomEquiv A B H.obj H₀.obj).symm (toBialgHom f)))
  left_inv g := hom_ext
    ((Algebra.WeilRestriction.bialgHomEquiv A B H.obj H₀.obj).symm_apply_apply (toBialgHom g))
  right_inv f := hom_ext
    ((Algebra.WeilRestriction.bialgHomEquiv A B H.obj H₀.obj).apply_symm_apply (toBialgHom f))

@[simp] lemma toBialgHom_coordHomEquiv
    (H : FinitelyPresentedCommHopfAlgCat.{u} B) (H₀ : FinitelyPresentedCommHopfAlgCat.{u} A)
    (g : (weilRestrictionFunctor A B).obj H ⟶ H₀) :
    toBialgHom (coordHomEquiv A B H H₀ g) =
      Algebra.WeilRestriction.bialgHomEquiv A B H.obj H₀.obj (toBialgHom g) := by rfl

@[simp] lemma toBialgHom_coordHomEquiv_symm
    (H : FinitelyPresentedCommHopfAlgCat.{u} B) (H₀ : FinitelyPresentedCommHopfAlgCat.{u} A)
    (f : H ⟶ (baseChangeFunctor A B).obj H₀) :
    toBialgHom ((coordHomEquiv A B H H₀).symm f) =
      (Algebra.WeilRestriction.bialgHomEquiv A B H.obj H₀.obj).symm (toBialgHom f) := by rfl

/-- On finitely presented commutative Hopf algebras, Weil restriction along a finite projective
algebra `A → B` is left adjoint to scalar extension. -/
noncomputable def weilRestrictionBaseChangeAdjunction :
    weilRestrictionFunctor A B ⊣ baseChangeFunctor A B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := coordHomEquiv A B
      homEquiv_naturality_left_symm := fun {H' H H₀} φ g ↦ by
        apply hom_ext; apply (Algebra.WeilRestriction.bialgHomEquiv A B H'.obj H₀.obj).injective
        let g' : H.obj →ₐc[B] B ⊗[A] H₀.obj := toBialgHom g
        have h1 : Algebra.WeilRestriction.bialgHomEquiv A B H'.obj H₀.obj
            (toBialgHom ((coordHomEquiv A B H' H₀).symm (φ ≫ g))) = g'.comp (toBialgHom φ) :=
          (Algebra.WeilRestriction.bialgHomEquiv A B H'.obj H₀.obj).apply_symm_apply _
        have h2 : Algebra.WeilRestriction.bialgHomEquiv A B H'.obj H₀.obj
            (toBialgHom ((weilRestrictionFunctor A B).map φ ≫
              (coordHomEquiv A B H H₀).symm g)) = g'.comp (toBialgHom φ) := by
          change Algebra.WeilRestriction.bialgHomEquiv A B H'.obj H₀.obj
              (((Algebra.WeilRestriction.bialgHomEquiv A B H.obj H₀.obj).symm g').comp
                (Algebra.WeilRestriction.mapBialgHom A B (toBialgHom φ))) = g'.comp (toBialgHom φ)
          rw [Algebra.WeilRestriction.bialgHomEquiv_comp_mapBialgHom, Equiv.apply_symm_apply]
        exact h1.trans h2.symm
      homEquiv_naturality_right := fun {H H₀ H₁} g ψ ↦
        hom_ext (Algebra.WeilRestriction.bialgHomEquiv_comp A B H.obj (toBialgHom g)
          (toBialgHom ψ)) }

@[simp] lemma toBialgHom_weilRestrictionBaseChangeAdjunction_unit_app
    (H : FinitelyPresentedCommHopfAlgCat.{u} B) :
    toBialgHom ((weilRestrictionBaseChangeAdjunction A B).unit.app H) =
      Algebra.WeilRestriction.universalPointBialgHom A B H.obj := by
  rw [weilRestrictionBaseChangeAdjunction, Adjunction.mkOfHomEquiv_unit_app,
    toBialgHom_coordHomEquiv, toBialgHom_id]
  exact Algebra.WeilRestriction.bialgHomEquiv_id A B H.obj

@[simp] lemma toBialgHom_weilRestrictionBaseChangeAdjunction_counit_app
    (H₀ : FinitelyPresentedCommHopfAlgCat.{u} A) :
    toBialgHom ((weilRestrictionBaseChangeAdjunction A B).counit.app H₀) =
      Algebra.WeilRestriction.diagonal A B H₀.obj := by
  rw [weilRestrictionBaseChangeAdjunction, Adjunction.mkOfHomEquiv_counit_app,
    toBialgHom_coordHomEquiv_symm, toBialgHom_id]
  exact Algebra.WeilRestriction.bialgHomEquiv_symm_id A B H₀.obj

end WeilRestriction

end CoordinateAdjunction

end FinitelyPresentedCommHopfAlgCat

/-- The object property on affine group schemes over `Spec S` selecting those whose structural
morphism is locally of finite presentation. -/
def finitelyPresentedAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    ObjectProperty (AffineGroupSchemeCat S) := fun G ↦ LocallyOfFinitePresentation G.obj.X.hom

@[simp, grind =] lemma finitelyPresentedAffineGroupSchemeProperty_iff (S : CommRingCat.{u})
    (G : AffineGroupSchemeCat S) :
    finitelyPresentedAffineGroupSchemeProperty S G ↔ LocallyOfFinitePresentation G.obj.X.hom :=
  Iff.rfl

/-- Local finite presentation of the structural morphism is invariant under isomorphism of affine
group schemes. -/
instance (S : CommRingCat.{u}) :
    (finitelyPresentedAffineGroupSchemeProperty S).IsClosedUnderIsomorphisms where
  of_iso e hX := (MorphismProperty.over_iso_iff (@LocallyOfFinitePresentation)
    ((Grp.forget _).mapIso ((affineGroupSchemeProperty S).ι.mapIso e))).mp hX

/-- The category of finitely presented affine group schemes over `Spec S`. -/
abbrev FinitelyPresentedAffineGroupSchemeCat (S : CommRingCat.{u}) : Type _ :=
  (finitelyPresentedAffineGroupSchemeProperty S).FullSubcategory

/-- Every finitely presented affine group scheme has locally finitely presented structural
morphism. -/
instance {S : CommRingCat.{u}} (G : FinitelyPresentedAffineGroupSchemeCat S) :
    LocallyOfFinitePresentation G.obj.obj.X.hom := G.property

/-- Under the affine Hopf/group-scheme anti-equivalence, local finite presentation of the
structural morphism corresponds to finite presentation of the coordinate Hopf algebra. -/
theorem finitelyPresentedAffineGroupSchemeProperty_inverseImage (R : Type u) [CommRing R] :
    (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of R)).inverseImage
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor =
      (finitelyPresentedCommHopfAlgProperty R).op :=
  objectProperty_inverseImage_commHopfAlgCatOpEquiv R _ _ fun H ↦
    (algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec R H).symm

/-- `Spec` restricts to an anti-equivalence from finitely presented commutative $R$-Hopf algebras
to finitely presented affine group schemes over `Spec R`. -/
noncomputable def finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat
    (R : Type u) [CommRing R] :
    (FinitelyPresentedCommHopfAlgCat.{u} R)ᵒᵖ ≌
      FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R) :=
  (ObjectProperty.opEquivalence (finitelyPresentedCommHopfAlgProperty R)).symm.trans <|
    (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).congrFullSubcategory
      (finitelyPresentedAffineGroupSchemeProperty_inverseImage R)

private noncomputable def fpEquivFunctorCompιIso (R : Type u) [CommRing R] :
    (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R).functor ⋙
        (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of R)).ι ≅
      (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op ⋙
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor :=
  Iso.refl _

namespace finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat

/-- After forgetting finite presentation and affineness, the forward functor of
`finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat` is Mathlib's
`hopfSpec`. -/
noncomputable def functorCompιIso (R : Type u) [CommRing R] :
    (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R).functor ⋙
          (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
        (affineGroupSchemeProperty (CommRingCat.of R)).ι ≅
      (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op ⋙
        hopfSpec (CommRingCat.of R) :=
  Functor.isoWhiskerRight (fpEquivFunctorCompιIso R)
      (affineGroupSchemeProperty (CommRingCat.of R)).ι ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op
      (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (CommRingCat.of R))

/-- Object-level identification of the finitely presented anti-equivalence with the bundled Hopf
spectrum. -/
noncomputable def functorObjIso
    (R : Type u) [CommRing R] (H : (FinitelyPresentedCommHopfAlgCat.{u} R)ᵒᵖ) :
    (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R).functor.obj H ≅
      ⟨⟨(hopfSpec (CommRingCat.of R)).obj (op H.unop.obj), by
          rw [affineGroupSchemeProperty_iff, hopfSpec_obj_X_left]; infer_instance⟩,
        by
          rw [finitelyPresentedAffineGroupSchemeProperty_iff]
          exact (algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec R
            H.unop.obj).mp H.unop.property⟩ :=
  (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
    ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso ((functorCompιIso R).app H))

end finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat

/-- Transport of an isomorphism-invariant object property of affine group schemes across the
finitely presented Hopf/group-scheme anti-equivalence. -/
theorem finitelyPresented_objectProperty_iff_coordinate
    (R : Type u) [CommRing R]
    (P : ObjectProperty (AffineGroupSchemeCat (CommRingCat.of R))) [P.IsClosedUnderIsomorphisms]
    (Q : ObjectProperty (CommHopfAlgCat.{u} R))
    (hPQ : P.inverseImage
      (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor = Q.op)
    (G : FinitelyPresentedAffineGroupSchemeCat (CommRingCat.of R)) :
    P G.obj ↔
      Q ((finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R).inverse.obj
        G).unop.obj := by
  let E := finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat R
  let H := E.inverse.obj G
  let H₀ := (forget₂ (FinitelyPresentedCommHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op.obj H
  let eSpec := (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of R)).ι.mapIso
      (finitelyPresentedCommHopfAlgCatOpEquivFinitelyPresentedAffineGroupSchemeCat.functorObjIso
        R H) ≪≫ (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorObjIso R H₀).symm
  let eG := (finitelyPresentedAffineGroupSchemeProperty (CommRingCat.of R)).ι.mapIso
    (E.counitIso.app G)
  refine ((P.prop_iff_of_iso eG).symm.trans (P.prop_iff_of_iso eSpec)).trans ?_
  refine (Iff.of_eq <| congrArg (fun T : ObjectProperty (CommHopfAlgCat.{u} R)ᵒᵖ ↦ T H₀) hPQ).trans
    ?_
  rw [ObjectProperty.op_iff]
  simp only [H₀, H, E, Functor.op_obj, FinitelyPresentedCommHopfAlgCat.forget₂_commHopfAlgCat_obj]

end TauCeti
