/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import PaperLib.Analysis.InnerProductSpace.FiniteHilbMonoidal
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
public import TauCeti.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.Conjugate
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Reducing

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Symmetric Monoidal Dagger Category of Finite-Dimensional Unitary Representations

For any topological group `G` and `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), this module constructs the
category `PaperLib.RepresentationTheory.Compact.UnitaryFDRep 𝕜 G` of finite-dimensional
norm-continuous unitary representations of `G` and continuous `𝕜`-linear intertwiners, equipped
with:

* `Category`, `Preadditive`, `Linear 𝕜`, and Hilbert-space adjoint `DaggerCategory` instances;
* the Hilbert tensor product symmetric monoidal dagger structure (`MonoidalCategory`,
  `SymmetricCategory`, `DaggerMonoidalCategory`, `DaggerBraidedCategory`);
* the strict symmetric monoidal dagger forgetful fiber functor
  `UnitaryFDRep.forgetFunctor : UnitaryFDRep 𝕜 G ⥤ FDHilbCat 𝕜` and its bundled
  `LaxMonoidalFunctor`;
* invariant and cyclic subrepresentations (`subrep`, `subrepIncl`, `cyclicSubmodule`),
  orthogonal direct sums (`directSum`, `directSumInl`, `directSumInr`, `directSumFst`,
  `directSumSnd`, `matrixCoeff_directSum`), universe-lifted Euclidean realizations
  (`ofEuclideanSpace`, `matrixCoeff_ofEuclideanSpace`), and orthonormal conjugate representations
  with equivariant coevaluation (`conjugate`, `conjugateCoeval`, `conjugateCoeval_equivariant`,
  `matrixCoeff_conjugate_basis`);
* a concrete non-isomorphism witness on the circle group `Multiplicative (AddCircle (1 : ℝ))`
  separating the trivial and weight-`1` Fourier characters (`circleFourierObj`,
  `not_iso_circleFourierObj_zero_one`).

Every result in this module is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep`: finite-dimensional norm-continuous
  unitary representations of a topological group `G` over `𝕜`.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.Hom`: continuous `𝕜`-linear intertwiners.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instCategory`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instPreadditive`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instLinear`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instDaggerCategory`: linear dagger category
  structure.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instMonoidalCategory`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instSymmetricCategory`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instDaggerMonoidalCategory`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instDaggerBraidedCategory`: symmetric
  monoidal dagger structure.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.forgetFunctor`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.forgetLaxMonoidalFunctor`: strict symmetric
  monoidal dagger forgetful fiber functor into `FDHilbCat 𝕜`.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.subrep`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.subrepIncl`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.cyclicSubmodule`: invariant and cyclic
  subrepresentations.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.directSum`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.directSumInl`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.directSumInr`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.directSumFst`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.directSumSnd`: orthogonal direct sums on
  `WithLp 2 (X × Y)`.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.ofEuclideanSpace`: universe-polymorphic
  lift of unitary representations on `EuclideanSpace ℂ (Fin n)`.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.conjugate`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.conjugateCoeval`: orthonormal conjugate
  representations and equivariant coevaluation.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.circleFourierObj`: Fourier character
  representations on `Multiplicative (AddCircle (1 : ℝ))`.

## Main results

* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instDaggerCategory`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instDaggerMonoidalCategory`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instDaggerBraidedCategory`: adjoint
  equivariance and symmetric monoidal dagger coherence.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instIsDaggerForgetFunctor`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instMonoidalForgetFunctor`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.instBraidedForgetFunctor`: strict symmetric
  monoidal dagger structure on `forgetFunctor`.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.isIsometry_subrepIncl`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.mem_cyclicSubmodule_self`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.rep_mem_cyclicSubmodule`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.inner_eq_zero_of_matrixCoeff_eq_zero`:
  isometry of subrepresentation inclusions, invariance of cyclic subspaces, and orthogonality from
  vanishing matrix coefficients.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.matrixCoeff_directSum`: additivity of
  matrix coefficients under orthogonal direct sums.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.matrixCoeff_ofEuclideanSpace`: preservation
  of matrix coefficients under `ofEuclideanSpace`.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.conjugateCoeval_equivariant`,
  `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.matrixCoeff_conjugate_basis`: invariance
  of the coevaluation vector and conjugation of basis matrix coefficients.
* `PaperLib.RepresentationTheory.Compact.UnitaryFDRep.not_iso_circleFourierObj_zero_one`:
  non-isomorphism of the trivial and weight-`1` circle Fourier representations.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. II, Springer-Verlag, 1979
  (originally published 1970), `doi:10.1007/978-1-4419-8638-2`.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer-Verlag, 1985,
  `doi:10.1007/978-3-662-12918-0`.
* C. Heunen and J. Vicary, *Categories for Quantum Theory: An Introduction*, Oxford University
  Press, 2019 (ISBN 978-0-19-873961-6).
* A. Joyal and R. Street, *Braided Tensor Categories*, Adv. Math. 102 (1993), 20–78,
  `doi:10.1006/aima.1993.1055`.

## Tags

unitary representation, compact group, symmetric monoidal dagger category, fiber functor,
Tannaka--Krein duality, conjugate representation
-/

public section

universe u v w

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.DaggerCategory PaperLib.Analysis.InnerProductSpace
open scoped TensorProduct InnerProductSpace DaggerCategory

namespace PaperLib.RepresentationTheory.Compact

/-- An object of the category of finite-dimensional norm-continuous unitary representations of a
topological group `G` over `𝕜 ∈ {ℝ, ℂ}`. -/
@[ext]
structure UnitaryFDRep (𝕜 : Type u) [RCLike 𝕜] (G : Type w) [Group G] [TopologicalSpace G] :
    Type (max (u + 1) (v + 1) w) where
  /-- Underlying finite-dimensional `𝕜`-Hilbert space. -/
  toFDHilbCat : FDHilbCat.{u, v} 𝕜
  /-- Continuous linear group representation on `toFDHilbCat`. -/
  rep : ContRepresentation 𝕜 G toFDHilbCat
  /-- Norm continuity of `g ↦ rep g`. -/
  continuous_rep : Continuous rep
  /-- Unitarity of `rep`. -/
  isUnitary_rep : rep.IsUnitary

namespace UnitaryFDRep

/-- Bundle a finite-dimensional inner-product space equipped with a norm-continuous unitary
representation as an object of `UnitaryFDRep 𝕜 G`. -/
noncomputable abbrev of (𝕜 : Type u) [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]
    (E : Type (max u v)) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (π : ContRepresentation 𝕜 G E) (hcont : Continuous π) (hunit : π.IsUnitary) :
    UnitaryFDRep.{u, v, w} 𝕜 G where
  toFDHilbCat := FDHilbCat.of.{u, v} 𝕜 E
  rep := π
  continuous_rep := hcont
  isUnitary_rep := hunit

section Basic

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]

/-- The underlying vector space carrier of an object in `UnitaryFDRep 𝕜 G`. -/
@[expose, reducible] def carrier (X : UnitaryFDRep.{u, v, w} 𝕜 G) : Type (max u v) :=
  X.toFDHilbCat.carrier

/-- Coercion of an object of `UnitaryFDRep 𝕜 G` to its underlying Hilbert space carrier. -/
instance instCoeSort : CoeSort (UnitaryFDRep.{u, v, w} 𝕜 G) (Type (max u v)) :=
  ⟨UnitaryFDRep.carrier⟩

attribute [coe] UnitaryFDRep.carrier

/-- Definitional identification of the underlying `FDHilbCat` carrier with `X.carrier`. -/
theorem toFDHilbCat_carrier (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    X.toFDHilbCat.carrier = X.carrier := rfl

/-- Every object of `UnitaryFDRep 𝕜 G` is finite-dimensional over `𝕜`. -/
instance instFiniteDimensional (X : UnitaryFDRep.{u, v, w} 𝕜 G) : FiniteDimensional 𝕜 X :=
  inferInstanceAs (FiniteDimensional 𝕜 X.toFDHilbCat)

/-- Every object of `UnitaryFDRep 𝕜 G` inherits its `NormedAddCommGroup` structure. -/
instance instNormedAddCommGroup (X : UnitaryFDRep.{u, v, w} 𝕜 G) : NormedAddCommGroup X :=
  inferInstanceAs (NormedAddCommGroup X.toFDHilbCat)

/-- Every object of `UnitaryFDRep 𝕜 G` inherits its `InnerProductSpace 𝕜` structure. -/
instance instInnerProductSpace (X : UnitaryFDRep.{u, v, w} 𝕜 G) : InnerProductSpace 𝕜 X :=
  inferInstanceAs (InnerProductSpace 𝕜 X.toFDHilbCat)

/-- Every object of `UnitaryFDRep 𝕜 G` inherits its `CompleteSpace` structure. -/
instance instCompleteSpace (X : UnitaryFDRep.{u, v, w} 𝕜 G) : CompleteSpace X :=
  inferInstanceAs (CompleteSpace X.toFDHilbCat)

/-- A morphism (intertwiner) between objects of `UnitaryFDRep 𝕜 G` is a continuous `𝕜`-linear map
commuting with the `G`-action. -/
@[ext]
structure Hom (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) : Type (max u v) where
  /-- Underlying morphism in `FDHilbCat 𝕜`. -/
  hom : X.toFDHilbCat ⟶ Y.toFDHilbCat
  /-- `G`-equivariance of the underlying continuous linear map. -/
  comm (g : G) : hom.hom.comp (X.rep g) = (Y.rep g).comp hom.hom

/-- Category structure on `UnitaryFDRep 𝕜 G`. -/
instance instCategory : Category.{max u v} (UnitaryFDRep.{u, v, w} 𝕜 G) where
  Hom := Hom
  id X := ⟨𝟙 X.toFDHilbCat, fun _ ↦ by rw [FDHilbCat.id_hom, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]⟩
  comp f g :=
    ⟨f.hom ≫ g.hom, fun x ↦ by
      rw [FDHilbCat.comp_hom, ContinuousLinearMap.comp_assoc, f.comm x,
        ← ContinuousLinearMap.comp_assoc, g.comm x, ContinuousLinearMap.comp_assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable {X Y Z : UnitaryFDRep.{u, v, w} 𝕜 G}

/-- Intertwiners are equal when their underlying `FDHilbCat` morphisms coincide. -/
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Intertwiners are equal when their underlying continuous linear maps agree pointwise. -/
@[ext] theorem hom_ext_apply {f g : X ⟶ Y} (h : ∀ x : X, f.hom.hom x = g.hom.hom x) : f = g :=
  hom_ext (FDHilbCat.hom_ext_apply h)

/-- Pointwise equivariance of an intertwiner `f : X ⟶ Y`. -/
theorem comm_apply (f : X ⟶ Y) (g : G) (x : X) :
    f.hom.hom (X.rep g x) = Y.rep g (f.hom.hom x) :=
  ContinuousLinearMap.ext_iff.mp (f.comm g) x

/-- Underlying `FDHilbCat` morphism of the identity intertwiner. -/
@[simp, grind =] theorem id_hom (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.toFDHilbCat := rfl

/-- Underlying `FDHilbCat` morphism of a composition of intertwiners. -/
@[simp, grind =] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- `Preadditive` structure on `UnitaryFDRep 𝕜 G` inherited from `FDHilbCat 𝕜`. -/
noncomputable instance instPreadditive : Preadditive (UnitaryFDRep.{u, v, w} 𝕜 G) where
  homGroup X Y :=
    { zero :=
        ⟨0, fun _ ↦ by
          rw [FDHilbCat.zero_hom, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]⟩
      add f₁ f₂ :=
        ⟨f₁.hom + f₂.hom, fun g ↦ by
          rw [FDHilbCat.add_hom, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            f₁.comm g, f₂.comm g]⟩
      neg f :=
        ⟨-f.hom, fun g ↦ by
          rw [FDHilbCat.neg_hom, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
            f.comm g]⟩
      sub f₁ f₂ :=
        ⟨f₁.hom - f₂.hom, fun g ↦ by
          rw [FDHilbCat.sub_hom, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            f₁.comm g, f₂.comm g]⟩
      nsmul n f :=
        ⟨n • f.hom, fun g ↦ by
          change (n • f.hom.hom).comp (X.rep g) = (Y.rep g).comp (n • f.hom.hom)
          rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, f.comm g]⟩
      zsmul n f :=
        ⟨n • f.hom, fun g ↦ by
          change (n • f.hom.hom).comp (X.rep g) = (Y.rep g).comp (n • f.hom.hom)
          rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, f.comm g]⟩
      nsmul_zero _ := hom_ext (zero_nsmul _)
      nsmul_succ _ _ := hom_ext (succ_nsmul _ _)
      zsmul_zero' _ := hom_ext (zero_zsmul _)
      zsmul_succ' n f := hom_ext (SubNegMonoid.zsmul_succ' n f.hom)
      zsmul_neg' n f := hom_ext (SubNegMonoid.zsmul_neg' n f.hom)
      add_assoc _ _ _ := hom_ext (add_assoc _ _ _)
      zero_add _ := hom_ext (zero_add _)
      add_zero _ := hom_ext (add_zero _)
      add_comm _ _ := hom_ext (add_comm _ _)
      sub_eq_add_neg _ _ := hom_ext (sub_eq_add_neg _ _)
      neg_add_cancel _ := hom_ext (neg_add_cancel _) }
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- Underlying `FDHilbCat` morphism of the zero intertwiner. -/
@[simp, grind =] theorem zero_hom : (0 : X ⟶ Y).hom = 0 := rfl

/-- Underlying `FDHilbCat` morphism of a sum of intertwiners. -/
@[simp, grind =] theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

/-- Underlying `FDHilbCat` morphism of the negation of an intertwiner. -/
@[simp, grind =] theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl

/-- Underlying `FDHilbCat` morphism of a difference of intertwiners. -/
@[simp, grind =] theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl

/-- `𝕜`-linear category structure on `UnitaryFDRep 𝕜 G`. -/
noncomputable instance instLinear : Linear 𝕜 (UnitaryFDRep.{u, v, w} 𝕜 G) where
  homModule X Y :=
    { smul c f :=
        ⟨c • f.hom, fun g ↦ by
          rw [FDHilbCat.smul_hom, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            f.comm g]⟩
      one_smul _ := hom_ext (one_smul 𝕜 _)
      mul_smul _ _ _ := hom_ext (mul_smul _ _ _)
      smul_zero _ := hom_ext (smul_zero _)
      smul_add _ _ _ := hom_ext (smul_add _ _ _)
      add_smul _ _ _ := hom_ext (add_smul _ _ _)
      zero_smul _ := hom_ext (zero_smul 𝕜 _) }
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

/-- Underlying `FDHilbCat` morphism of a scalar multiple of an intertwiner. -/
@[simp, grind =] theorem smul_hom (c : 𝕜) (f : X ⟶ Y) : (c • f).hom = c • f.hom := rfl

/-- Hilbert-space adjoint dagger category structure on `UnitaryFDRep 𝕜 G`: the adjoint of an
intertwiner between unitary representations is again an intertwiner. -/
noncomputable instance instDaggerCategory :
    CategoryTheory.DaggerCategory.{max u v} (UnitaryFDRep.{u, v, w} 𝕜 G) where
  dagger {X Y} f :=
    ⟨f.hom†, fun g ↦ by
      have hcomm := congrArg ContinuousLinearMap.adjoint (f.comm g⁻¹)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        X.isUnitary_rep.adjoint_eq_inv g⁻¹, Y.isUnitary_rep.adjoint_eq_inv g⁻¹, inv_inv] at hcomm
      exact hcomm.symm⟩
  dagger_id X := hom_ext (DaggerCategory.dagger_id X.toFDHilbCat)
  dagger_comp f g := hom_ext (DaggerCategory.dagger_comp f.hom g.hom)
  dagger_dagger f := hom_ext (DaggerCategory.dagger_dagger f.hom)

/-- Underlying `FDHilbCat` morphism of the dagger of an intertwiner. -/
@[simp, grind =] theorem dagger_hom (f : X ⟶ Y) : (f†).hom = f.hom† := rfl

/-- An intertwiner in `UnitaryFDRep 𝕜 G` is unitary if and only if its underlying morphism in
`FDHilbCat 𝕜` is unitary. -/
@[grind =] theorem isUnitary_iff (f : X ⟶ Y) : IsUnitary f ↔ IsUnitary f.hom := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨congrArg Hom.hom h1, congrArg Hom.hom h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨hom_ext h1, hom_ext h2⟩

end Basic

/-! ### Symmetric Monoidal Dagger Structure -/

/-- Monoidal unit of `UnitaryFDRep 𝕜 G` given by the trivial representation on
`𝟙_ (FDHilbCat 𝕜)`. -/
noncomputable abbrev tensorUnit (𝕜 : Type u) [RCLike 𝕜] (G : Type w)
    [Group G] [TopologicalSpace G] : UnitaryFDRep.{u, v, w} 𝕜 G where
  toFDHilbCat := 𝟙_ (FDHilbCat.{u, v} 𝕜)
  rep := ContRepresentation.trivial 𝕜 G (𝟙_ (FDHilbCat.{u, v} 𝕜))
  continuous_rep := continuous_const
  isUnitary_rep := ContRepresentation.isUnitary_trivial

section Monoidal

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]

private lemma tensorProduct_clm_ext
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {L₁ L₂ : TensorProduct 𝕜 E₁ E₂ →L[𝕜] F}
    (h : ∀ x : E₁, ∀ y : E₂, L₁ (x ⊗ₜ[𝕜] y) = L₂ (x ⊗ₜ[𝕜] y)) : L₁ = L₂ :=
  ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' h)

private lemma tensorProduct_clm_ext_three
    {E₁ E₂ E₃ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {L₁ L₂ : TensorProduct 𝕜 (TensorProduct 𝕜 E₁ E₂) E₃ →L[𝕜] F}
    (h : ∀ x : E₁, ∀ y : E₂, ∀ z : E₃, L₁ ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z) = L₂ ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) :
    L₁ = L₂ :=
  ContinuousLinearMap.coe_inj.mp <| TensorProduct.ext' fun xy z ↦ by
    induction xy using TensorProduct.inductionOn with
    | tmul x y => exact h x y z
    | add a b ha hb =>
      change L₁ ((a + b) ⊗ₜ[𝕜] z) = L₂ ((a + b) ⊗ₜ[𝕜] z)
      rw [TensorProduct.add_tmul, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb

private lemma tensorProduct_clm_ext_three_right
    {E₁ E₂ E₃ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {L₁ L₂ : TensorProduct 𝕜 E₁ (TensorProduct 𝕜 E₂ E₃) →L[𝕜] F}
    (h : ∀ x : E₁, ∀ y : E₂, ∀ z : E₃, L₁ (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)) = L₂ (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z))) :
    L₁ = L₂ :=
  ContinuousLinearMap.coe_inj.mp <| TensorProduct.ext' fun x yz ↦ by
    induction yz using TensorProduct.inductionOn with
    | tmul y z => exact h x y z
    | add a b ha hb =>
      change L₁ (x ⊗ₜ[𝕜] (a + b)) = L₂ (x ⊗ₜ[𝕜] (a + b))
      rw [TensorProduct.tmul_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb

/-- Tensor product of two objects in `UnitaryFDRep 𝕜 G`. -/
noncomputable abbrev tensorObj (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    UnitaryFDRep.{u, v, w} 𝕜 G where
  toFDHilbCat := X.toFDHilbCat ⊗ Y.toFDHilbCat
  rep := X.rep.tprod Y.rep
  continuous_rep := X.rep.continuous_tprod Y.rep X.continuous_rep Y.continuous_rep
  isUnitary_rep := X.isUnitary_rep.tprod Y.isUnitary_rep

/-- Tensor product of two intertwiners in `UnitaryFDRep 𝕜 G`. -/
@[expose] noncomputable def tensorHom {X₁ Y₁ X₂ Y₂ : UnitaryFDRep.{u, v, w} 𝕜 G}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ where
  hom := f.hom ⊗ₘ g.hom
  comm x := by
    apply tensorProduct_clm_ext (𝕜 := 𝕜)
    intro a b
    let Lf : X₁ →L[𝕜] Y₁ := f.hom.hom
    let Lg : X₂ →L[𝕜] Y₂ := g.hom.hom
    have hf : Lf (X₁.rep x a) = Y₁.rep x (Lf a) := ContinuousLinearMap.ext_iff.mp (f.comm x) a
    have hg : Lg (X₂.rep x b) = Y₂.rep x (Lg b) := ContinuousLinearMap.ext_iff.mp (g.comm x) b
    change (TensorProduct.mapL Lf Lg) ((X₁.rep.tprod X₂.rep x) (a ⊗ₜ[𝕜] b)) =
      (Y₁.rep.tprod Y₂.rep x) ((TensorProduct.mapL Lf Lg) (a ⊗ₜ[𝕜] b))
    rw [ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
      TensorProduct.mapL_tmul, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
      TensorProduct.mapL_tmul, hf, hg]

/-- Hilbert tensor product monoidal category structure on `UnitaryFDRep 𝕜 G`. -/
noncomputable instance instMonoidalCategory :
    MonoidalCategory (UnitaryFDRep.{u, v, w} 𝕜 G) where
  tensorObj := tensorObj
  whiskerLeft X {Y Z} f :=
    ⟨X.toFDHilbCat ◁ f.hom, fun g ↦ by
      apply tensorProduct_clm_ext (𝕜 := 𝕜)
      intro a b
      let Lf : Y →L[𝕜] Z := f.hom.hom
      have hf : Lf (Y.rep g b) = Z.rep g (Lf b) := ContinuousLinearMap.ext_iff.mp (f.comm g) b
      change (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X) Lf)
          ((X.rep.tprod Y.rep g) (a ⊗ₜ[𝕜] b)) =
        (X.rep.tprod Z.rep g)
          ((TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X) Lf) (a ⊗ₜ[𝕜] b))
      rw [ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
        TensorProduct.mapL_tmul, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
        TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hf]⟩
  whiskerRight {X Y} f Z :=
    ⟨f.hom ▷ Z.toFDHilbCat, fun g ↦ by
      apply tensorProduct_clm_ext (𝕜 := 𝕜)
      intro a b
      let Lf : X →L[𝕜] Y := f.hom.hom
      have hf : Lf (X.rep g a) = Y.rep g (Lf a) := ContinuousLinearMap.ext_iff.mp (f.comm g) a
      change (TensorProduct.mapL Lf (ContinuousLinearMap.id 𝕜 Z))
          ((X.rep.tprod Z.rep g) (a ⊗ₜ[𝕜] b)) =
        (Y.rep.tprod Z.rep g)
          ((TensorProduct.mapL Lf (ContinuousLinearMap.id 𝕜 Z)) (a ⊗ₜ[𝕜] b))
      rw [ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
        TensorProduct.mapL_tmul, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
        TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hf]⟩
  tensorHom := tensorHom
  tensorUnit := tensorUnit.{u, v, w} 𝕜 G
  associator X Y Z :=
    { hom :=
        ⟨(α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).hom, fun g ↦ by
          apply tensorProduct_clm_ext_three (𝕜 := 𝕜)
          intro x y z
          change (α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).hom.hom
              (((X.rep.tprod Y.rep).tprod Z.rep g) ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) =
            (X.rep.tprod (Y.rep.tprod Z.rep) g)
              ((α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).hom.hom ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z))
          rw [ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
            ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
            TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
            FDHilbCat.associator_hom_tmul X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat x y z,
            TensorProduct.mapL_tmul, TensorProduct.mapL_tmul]
          exact FDHilbCat.associator_hom_tmul X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat
            (X.rep g x) (Y.rep g y) (Z.rep g z)⟩
      inv :=
        ⟨(α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).inv, fun g ↦ by
          apply tensorProduct_clm_ext_three_right (𝕜 := 𝕜)
          intro x y z
          change (α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).inv.hom
              ((X.rep.tprod (Y.rep.tprod Z.rep) g) (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z))) =
            ((X.rep.tprod Y.rep).tprod Z.rep g)
              ((α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).inv.hom (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)))
          rw [ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
            ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
            TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
            FDHilbCat.associator_inv_tmul X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat x y z,
            TensorProduct.mapL_tmul, TensorProduct.mapL_tmul]
          exact FDHilbCat.associator_inv_tmul X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat
            (X.rep g x) (Y.rep g y) (Z.rep g z)⟩
      hom_inv_id := hom_ext (α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).hom_inv_id
      inv_hom_id := hom_ext (α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).inv_hom_id }
  leftUnitor X :=
    { hom :=
        ⟨(λ_ X.toFDHilbCat).hom, fun g ↦ by
          apply tensorProduct_clm_ext (𝕜 := 𝕜)
          intro c x
          let c' : 𝟙_ (FDHilbCat.{u, v} 𝕜) := c
          change (λ_ X.toFDHilbCat).hom.hom
              (((ContRepresentation.trivial 𝕜 G _).tprod X.rep g) (c' ⊗ₜ[𝕜] x)) =
            X.rep g ((λ_ X.toFDHilbCat).hom.hom (c' ⊗ₜ[𝕜] x))
          rw [ContRepresentation.tprod_apply, TensorProduct.mapL_tmul,
            ContRepresentation.trivial_apply,
            FDHilbCat.leftUnitor_hom_tmul X.toFDHilbCat c' x,
            FDHilbCat.leftUnitor_hom_tmul X.toFDHilbCat c' (X.rep g x), map_smul]⟩
      inv :=
        ⟨(λ_ X.toFDHilbCat).inv, fun g ↦ by
          ext x
          change (λ_ X.toFDHilbCat).inv.hom (X.rep g x) =
            ((ContRepresentation.trivial 𝕜 G _).tprod X.rep g) ((λ_ X.toFDHilbCat).inv.hom x)
          rw [ContRepresentation.tprod_apply,
            FDHilbCat.leftUnitor_inv_apply X.toFDHilbCat x,
            FDHilbCat.leftUnitor_inv_apply X.toFDHilbCat (X.rep g x),
            TensorProduct.mapL_tmul, ContRepresentation.trivial_apply]⟩
      hom_inv_id := hom_ext (λ_ X.toFDHilbCat).hom_inv_id
      inv_hom_id := hom_ext (λ_ X.toFDHilbCat).inv_hom_id }
  rightUnitor X :=
    { hom :=
        ⟨(ρ_ X.toFDHilbCat).hom, fun g ↦ by
          apply tensorProduct_clm_ext (𝕜 := 𝕜)
          intro x c
          let c' : 𝟙_ (FDHilbCat.{u, v} 𝕜) := c
          change (ρ_ X.toFDHilbCat).hom.hom
              ((X.rep.tprod (ContRepresentation.trivial 𝕜 G _) g) (x ⊗ₜ[𝕜] c')) =
            X.rep g ((ρ_ X.toFDHilbCat).hom.hom (x ⊗ₜ[𝕜] c'))
          rw [ContRepresentation.tprod_apply, TensorProduct.mapL_tmul,
            ContRepresentation.trivial_apply,
            FDHilbCat.rightUnitor_hom_tmul X.toFDHilbCat x c',
            FDHilbCat.rightUnitor_hom_tmul X.toFDHilbCat (X.rep g x) c', map_smul]⟩
      inv :=
        ⟨(ρ_ X.toFDHilbCat).inv, fun g ↦ by
          ext x
          change (ρ_ X.toFDHilbCat).inv.hom (X.rep g x) =
            (X.rep.tprod (ContRepresentation.trivial 𝕜 G _) g) ((ρ_ X.toFDHilbCat).inv.hom x)
          rw [ContRepresentation.tprod_apply,
            FDHilbCat.rightUnitor_inv_apply X.toFDHilbCat x,
            FDHilbCat.rightUnitor_inv_apply X.toFDHilbCat (X.rep g x),
            TensorProduct.mapL_tmul, ContRepresentation.trivial_apply]⟩
      hom_inv_id := hom_ext (ρ_ X.toFDHilbCat).hom_inv_id
      inv_hom_id := hom_ext (ρ_ X.toFDHilbCat).inv_hom_id }
  tensorHom_def _ _ := hom_ext (MonoidalCategory.tensorHom_def _ _)
  id_tensorHom_id X Y := hom_ext (MonoidalCategory.id_tensorHom_id X.toFDHilbCat Y.toFDHilbCat)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := hom_ext (MonoidalCategory.whiskerLeft_id X.toFDHilbCat Y.toFDHilbCat)
  id_whiskerRight X Y := hom_ext (MonoidalCategory.id_whiskerRight X.toFDHilbCat Y.toFDHilbCat)
  associator_naturality f₁ f₂ f₃ :=
    hom_ext (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality f := hom_ext (MonoidalCategory.leftUnitor_naturality f.hom)
  rightUnitor_naturality f := hom_ext (MonoidalCategory.rightUnitor_naturality f.hom)
  pentagon W X Y Z :=
    hom_ext (MonoidalCategory.pentagon W.toFDHilbCat X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat)
  triangle X Y := hom_ext (MonoidalCategory.triangle X.toFDHilbCat Y.toFDHilbCat)

/-- Underlying `FDHilbCat` object of a tensor product in `UnitaryFDRep 𝕜 G`. -/
@[simp, grind =] theorem tensorObj_toFDHilbCat (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (X ⊗ Y).toFDHilbCat = X.toFDHilbCat ⊗ Y.toFDHilbCat := rfl

/-- Representation of a tensor product in `UnitaryFDRep 𝕜 G`. -/
@[simp, grind =] theorem tensorObj_rep (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (X ⊗ Y).rep = X.rep.tprod Y.rep := rfl

/-- Underlying `FDHilbCat` object of the monoidal unit in `UnitaryFDRep 𝕜 G`. -/
@[simp, grind =] theorem tensorUnit_toFDHilbCat :
    (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)).toFDHilbCat = 𝟙_ (FDHilbCat.{u, v} 𝕜) := rfl

/-- Representation of the monoidal unit in `UnitaryFDRep 𝕜 G`. -/
@[simp, grind =] theorem tensorUnit_rep :
    (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)).rep =
      ContRepresentation.trivial 𝕜 G (𝟙_ (FDHilbCat.{u, v} 𝕜)) := rfl

/-- Underlying `FDHilbCat` morphism of a tensor product of intertwiners. -/
@[simp, grind =] theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : UnitaryFDRep.{u, v, w} 𝕜 G}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

/-- Underlying `FDHilbCat` morphism of left whiskering. -/
@[simp, grind =] theorem whiskerLeft_hom (X : UnitaryFDRep.{u, v, w} 𝕜 G)
    {Y Z : UnitaryFDRep.{u, v, w} 𝕜 G} (f : Y ⟶ Z) :
    (X ◁ f).hom = X.toFDHilbCat ◁ f.hom := rfl

/-- Underlying `FDHilbCat` morphism of right whiskering. -/
@[simp, grind =] theorem whiskerRight_hom {X Y : UnitaryFDRep.{u, v, w} 𝕜 G} (f : X ⟶ Y)
    (Z : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (f ▷ Z).hom = f.hom ▷ Z.toFDHilbCat := rfl

/-- Underlying `FDHilbCat` morphism of the associator `(α_ X Y Z).hom`. -/
@[simp, grind =] theorem associator_hom_hom (X Y Z : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (α_ X Y Z).hom.hom = (α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).hom := rfl

/-- Underlying `FDHilbCat` morphism of the inverse associator `(α_ X Y Z).inv`. -/
@[simp, grind =] theorem associator_inv_hom (X Y Z : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (α_ X Y Z).inv.hom = (α_ X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat).inv := rfl

/-- Underlying `FDHilbCat` morphism of the left unitor `(λ_ X).hom`. -/
@[simp, grind =] theorem leftUnitor_hom_hom (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (λ_ X).hom.hom = (λ_ X.toFDHilbCat).hom := rfl

/-- Underlying `FDHilbCat` morphism of the inverse left unitor `(λ_ X).inv`. -/
@[simp, grind =] theorem leftUnitor_inv_hom (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (λ_ X).inv.hom = (λ_ X.toFDHilbCat).inv := rfl

/-- Underlying `FDHilbCat` morphism of the right unitor `(ρ_ X).hom`. -/
@[simp, grind =] theorem rightUnitor_hom_hom (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (ρ_ X).hom.hom = (ρ_ X.toFDHilbCat).hom := rfl

/-- Underlying `FDHilbCat` morphism of the inverse right unitor `(ρ_ X).inv`. -/
@[simp, grind =] theorem rightUnitor_inv_hom (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (ρ_ X).inv.hom = (ρ_ X.toFDHilbCat).inv := rfl

/-- Symmetric braiding on `UnitaryFDRep 𝕜 G` given by swapping Hilbert tensor factors. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (UnitaryFDRep.{u, v, w} 𝕜 G) where
  braiding X Y :=
    { hom :=
        ⟨(β_ X.toFDHilbCat Y.toFDHilbCat).hom, fun g ↦ by
          apply tensorProduct_clm_ext (𝕜 := 𝕜)
          intro x y
          change (β_ X.toFDHilbCat Y.toFDHilbCat).hom.hom ((X.rep.tprod Y.rep g) (x ⊗ₜ[𝕜] y)) =
            (Y.rep.tprod X.rep g) ((β_ X.toFDHilbCat Y.toFDHilbCat).hom.hom (x ⊗ₜ[𝕜] y))
          rw [ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
            TensorProduct.mapL_tmul, FDHilbCat.braiding_hom_tmul X.toFDHilbCat Y.toFDHilbCat x y,
            TensorProduct.mapL_tmul]
          exact FDHilbCat.braiding_hom_tmul X.toFDHilbCat Y.toFDHilbCat (X.rep g x) (Y.rep g y)⟩
      inv :=
        ⟨(β_ X.toFDHilbCat Y.toFDHilbCat).inv, fun g ↦ by
          apply tensorProduct_clm_ext (𝕜 := 𝕜)
          intro y x
          change (β_ X.toFDHilbCat Y.toFDHilbCat).inv.hom ((Y.rep.tprod X.rep g) (y ⊗ₜ[𝕜] x)) =
            (X.rep.tprod Y.rep g) ((β_ X.toFDHilbCat Y.toFDHilbCat).inv.hom (y ⊗ₜ[𝕜] x))
          rw [ContRepresentation.tprod_apply, ContRepresentation.tprod_apply,
            TensorProduct.mapL_tmul, FDHilbCat.braiding_inv_tmul X.toFDHilbCat Y.toFDHilbCat y x,
            TensorProduct.mapL_tmul]
          exact FDHilbCat.braiding_inv_tmul X.toFDHilbCat Y.toFDHilbCat (Y.rep g y) (X.rep g x)⟩
      hom_inv_id := hom_ext (β_ X.toFDHilbCat Y.toFDHilbCat).hom_inv_id
      inv_hom_id := hom_ext (β_ X.toFDHilbCat Y.toFDHilbCat).inv_hom_id }
  braiding_naturality_right X _ _ f :=
    hom_ext (BraidedCategory.braiding_naturality_right X.toFDHilbCat f.hom)
  braiding_naturality_left f Z :=
    hom_ext (BraidedCategory.braiding_naturality_left f.hom Z.toFDHilbCat)
  hexagon_forward X Y Z :=
    hom_ext (BraidedCategory.hexagon_forward X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat)
  hexagon_reverse X Y Z :=
    hom_ext (BraidedCategory.hexagon_reverse X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat)
  symmetry X Y :=
    hom_ext (SymmetricCategory.symmetry X.toFDHilbCat Y.toFDHilbCat)

/-- Underlying `FDHilbCat` morphism of the braiding `(β_ X Y).hom`. -/
@[simp, grind =] theorem braiding_hom_hom (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (β_ X Y).hom.hom = (β_ X.toFDHilbCat Y.toFDHilbCat).hom := rfl

/-- Underlying `FDHilbCat` morphism of the inverse braiding `(β_ X Y).inv`. -/
@[simp, grind =] theorem braiding_inv_hom (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (β_ X Y).inv.hom = (β_ X.toFDHilbCat Y.toFDHilbCat).inv := rfl

/-- `UnitaryFDRep 𝕜 G` is a dagger monoidal category. -/
instance instDaggerMonoidalCategory : DaggerMonoidalCategory (UnitaryFDRep.{u, v, w} 𝕜 G) where
  tensorHom_dagger f g := hom_ext (DaggerMonoidalCategory.tensorHom_dagger f.hom g.hom)
  unitary_associator X Y Z :=
    (isUnitary_iff _).mpr
      (DaggerMonoidalCategory.unitary_associator X.toFDHilbCat Y.toFDHilbCat Z.toFDHilbCat)
  unitary_leftUnitor X :=
    (isUnitary_iff _).mpr (DaggerMonoidalCategory.unitary_leftUnitor X.toFDHilbCat)
  unitary_rightUnitor X :=
    (isUnitary_iff _).mpr (DaggerMonoidalCategory.unitary_rightUnitor X.toFDHilbCat)

/-- `UnitaryFDRep 𝕜 G` is a dagger braided (hence symmetric monoidal dagger) category. -/
instance instDaggerBraidedCategory : DaggerBraidedCategory (UnitaryFDRep.{u, v, w} 𝕜 G) where
  unitary_braiding X Y :=
    (isUnitary_iff _).mpr (DaggerBraidedCategory.unitary_braiding X.toFDHilbCat Y.toFDHilbCat)

end Monoidal

/-! ### Strict Symmetric Monoidal Dagger Forgetful Fiber Functor -/

section FiberFunctor

variable (𝕜 : Type u) [RCLike 𝕜] (G : Type w) [Group G] [TopologicalSpace G]

/-- The canonical forgetful fiber functor `UnitaryFDRep 𝕜 G ⥤ FDHilbCat 𝕜` forgetting the
`G`-action. -/
@[expose] def forgetFunctor : UnitaryFDRep.{u, v, w} 𝕜 G ⥤ FDHilbCat.{u, v} 𝕜 where
  obj X := X.toFDHilbCat
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `forgetFunctor 𝕜 G`. -/
@[simp, grind =] theorem forgetFunctor_obj (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (forgetFunctor.{u, v, w} 𝕜 G).obj X = X.toFDHilbCat := rfl

/-- Morphism action of `forgetFunctor 𝕜 G`. -/
@[simp, grind =] theorem forgetFunctor_map {X Y : UnitaryFDRep.{u, v, w} 𝕜 G} (f : X ⟶ Y) :
    (forgetFunctor.{u, v, w} 𝕜 G).map f = f.hom := rfl

/-- The forgetful fiber functor `forgetFunctor 𝕜 G` is faithful. -/
instance instFaithfulForgetFunctor : (forgetFunctor.{u, v, w} 𝕜 G).Faithful where
  map_injective h := hom_ext h

/-- The forgetful fiber functor `forgetFunctor 𝕜 G` is a dagger functor. -/
instance instIsDaggerForgetFunctor : (forgetFunctor.{u, v, w} 𝕜 G).IsDagger where
  map_dagger _ := rfl

/-- Strict monoidal structure (`ε = 𝟙 _`, `μ = 𝟙 _`) on `forgetFunctor 𝕜 G`. -/
noncomputable instance instMonoidalForgetFunctor : (forgetFunctor.{u, v, w} 𝕜 G).Monoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := by simp
  μ_natural_right _ _ := by simp
  associativity _ _ _ := by simp
  left_unitality _ := by simp
  right_unitality _ := by simp
  η := 𝟙 _
  δ _ _ := 𝟙 _
  δ_natural_left _ _ := by simp
  δ_natural_right _ _ := by simp
  oplax_associativity _ _ _ := by simp
  oplax_left_unitality _ := by simp
  oplax_right_unitality _ := by simp
  ε_η := by simp
  η_ε := by simp
  μ_δ _ _ := by simp
  δ_μ _ _ := by simp

/-- The unit constraint of `forgetFunctor 𝕜 G` is the identity morphism. -/
@[simp, grind =] theorem forgetFunctor_ε :
    Functor.LaxMonoidal.ε (forgetFunctor.{u, v, w} 𝕜 G) = 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜)) := rfl

/-- The tensor constraint of `forgetFunctor 𝕜 G` is the identity morphism. -/
@[simp, grind =] theorem forgetFunctor_μ (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    Functor.LaxMonoidal.μ (forgetFunctor.{u, v, w} 𝕜 G) X Y =
      𝟙 (X.toFDHilbCat ⊗ Y.toFDHilbCat) := rfl

/-- The forgetful fiber functor `forgetFunctor 𝕜 G` is braided (strict symmetric monoidal). -/
noncomputable instance instBraidedForgetFunctor : (forgetFunctor.{u, v, w} 𝕜 G).Braided where
  braided X Y := by
    simp only [forgetFunctor_μ, forgetFunctor_map, forgetFunctor_obj, braiding_hom_hom,
      Category.id_comp, Category.comp_id]

/-- The forgetful fiber functor bundled as a `LaxMonoidalFunctor`. -/
@[expose] noncomputable def forgetLaxMonoidalFunctor :
    LaxMonoidalFunctor (UnitaryFDRep.{u, v, w} 𝕜 G) (FDHilbCat.{u, v} 𝕜) :=
  ⟨forgetFunctor.{u, v, w} 𝕜 G, inferInstance⟩

/-- The underlying functor of `forgetLaxMonoidalFunctor 𝕜 G` is `forgetFunctor 𝕜 G`. -/
@[simp, grind =] theorem forgetLaxMonoidalFunctor_toFunctor :
    (forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G).toFunctor = forgetFunctor.{u, v, w} 𝕜 G := rfl

end FiberFunctor

/-! ### Invariant and Cyclic Subrepresentations -/

section Subrepresentations

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]

/-- Restriction of a finite-dimensional continuous unitary representation `X` to a `G`-invariant
`𝕜`-linear subspace `S`. -/
@[expose] noncomputable def subrep (X : UnitaryFDRep.{u, v, w} 𝕜 G) (S : Submodule 𝕜 X)
    (hS : ∀ g : G, ∀ v ∈ S, X.rep g v ∈ S) : UnitaryFDRep.{u, v, w} 𝕜 G :=
  of.{u, v, w} 𝕜 (↥S) (X.rep.subrepresentation S hS)
    (X.rep.continuous_subrepresentation X.continuous_rep)
    (X.isUnitary_rep.subrepresentation hS)

/-- The canonical isometric inclusion intertwiner `subrep X S hS ⟶ X`. -/
noncomputable def subrepIncl (X : UnitaryFDRep.{u, v, w} 𝕜 G) (S : Submodule 𝕜 X)
    (hS : ∀ g : G, ∀ v ∈ S, X.rep g v ∈ S) : subrep X S hS ⟶ X where
  hom := FDHilbCat.ofCLM S.subtypeL
  comm g := by
    ext v
    let v' : S := v
    change ((X.rep.subrepresentation S hS g v' : S) : X) = X.rep g (v' : X)
    exact ContRepresentation.coe_subrepresentation_apply g v'

/-- Pointwise evaluation of the inclusion intertwiner `subrepIncl`. -/
@[simp, grind =] theorem subrepIncl_apply (X : UnitaryFDRep.{u, v, w} 𝕜 G) (S : Submodule 𝕜 X)
    (hS : ∀ g : G, ∀ v ∈ S, X.rep g v ∈ S) (v : S) :
    (subrepIncl X S hS).hom.hom v = (v : X) := by rfl

/-- The inclusion intertwiner `subrepIncl X S hS` is a dagger isometry. -/
theorem isIsometry_subrepIncl (X : UnitaryFDRep.{u, v, w} 𝕜 G) (S : Submodule 𝕜 X)
    (hS : ∀ g : G, ∀ v ∈ S, X.rep g v ∈ S) : IsIsometry (subrepIncl X S hS) := by
  rw [DaggerCategory.isIsometry_iff]
  apply hom_ext_apply
  intro u
  let u' : S := u
  apply ext_inner_right 𝕜
  intro v
  let v' : S := v
  change inner 𝕜 (ContinuousLinearMap.adjoint S.subtypeL (S.subtypeL u')) v' = inner 𝕜 u' v'
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The cyclic `𝕜`-linear subspace generated by the `G`-orbit of a vector `v : X`. -/
def cyclicSubmodule (X : UnitaryFDRep.{u, v, w} 𝕜 G) (v : X) : Submodule 𝕜 X :=
  Submodule.span 𝕜 (Set.range fun g : G ↦ X.rep g v)

/-- Every vector `v` belongs to its cyclic subspace `cyclicSubmodule X v`. -/
theorem mem_cyclicSubmodule_self (X : UnitaryFDRep.{u, v, w} 𝕜 G) (v : X) :
    v ∈ cyclicSubmodule X v := by
  refine Submodule.subset_span ⟨1, ?_⟩
  simp

/-- The cyclic subspace `cyclicSubmodule X v` is invariant under the `G`-action. -/
theorem rep_mem_cyclicSubmodule (X : UnitaryFDRep.{u, v, w} 𝕜 G) (v : X) (g : G) {u : X}
    (hu : u ∈ cyclicSubmodule X v) : X.rep g u ∈ cyclicSubmodule X v := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨h, rfl⟩
    refine Submodule.subset_span ⟨g * h, ?_⟩
    simp [map_mul]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- If the matrix coefficient `g ↦ ⟪X.rep g v, w⟫_𝕜` vanishes identically on `G`, then `w` is
orthogonal to the cyclic subspace `cyclicSubmodule X v`. -/
theorem inner_eq_zero_of_matrixCoeff_eq_zero (X : UnitaryFDRep.{u, v, w} 𝕜 G) {v w : X}
    (h : X.rep.matrixCoeff X.continuous_rep v w = 0) {u : X} (hu : u ∈ cyclicSubmodule X v) :
    inner 𝕜 u w = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩
    have hg := DFunLike.congr_fun h g
    simpa [ContRepresentation.matrixCoeff_apply] using hg
  | zero => simp
  | add x y _ _ hx hy =>
    rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [inner_smul_left, hx, mul_zero]

end Subrepresentations

/-! ### Orthogonal Direct Sums -/

section DirectSum

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]

/-- Orthogonal direct sum of two finite-dimensional unitary representations on
`WithLp 2 (X × Y)`. -/
@[expose] noncomputable def directSum (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    UnitaryFDRep.{u, v, w} 𝕜 G :=
  let inlL : X →L[𝕜] WithLp 2 (X × Y) :=
    ((WithLp.linearEquiv 2 𝕜 (X × Y)).symm.toLinearMap.comp
      (LinearMap.inl 𝕜 X Y)).toContinuousLinearMap
  let inrL : Y →L[𝕜] WithLp 2 (X × Y) :=
    ((WithLp.linearEquiv 2 𝕜 (X × Y)).symm.toLinearMap.comp
      (LinearMap.inr 𝕜 X Y)).toContinuousLinearMap
  let fstL : WithLp 2 (X × Y) →L[𝕜] X :=
    ((LinearMap.fst 𝕜 X Y).comp (WithLp.linearEquiv 2 𝕜 (X × Y)).toLinearMap).toContinuousLinearMap
  let sndL : WithLp 2 (X × Y) →L[𝕜] Y :=
    ((LinearMap.snd 𝕜 X Y).comp (WithLp.linearEquiv 2 𝕜 (X × Y)).toLinearMap).toContinuousLinearMap
  let op (g : G) : WithLp 2 (X × Y) →L[𝕜] WithLp 2 (X × Y) :=
    inlL.comp ((X.rep g).comp fstL) + inrL.comp ((Y.rep g).comp sndL)
  have hop : ∀ (g : G) (p : WithLp 2 (X × Y)),
      op g p = WithLp.toLp 2 (X.rep g p.ofLp.fst, Y.rep g p.ofLp.snd) := fun g p ↦ by
    apply (WithLp.equiv 2 (X × Y)).injective
    ext <;> simp [op, inlL, inrL, fstL, sndL]
  let π : ContRepresentation 𝕜 G (WithLp 2 (X × Y)) :=
    { toMonoidHom :=
        { toFun := op
          map_one' := by
            ext p
            change op 1 p = p
            rw [hop]
            apply (WithLp.equiv 2 (X × Y)).injective
            ext <;> simp
          map_mul' := fun g h ↦ by
            ext p
            change op (g * h) p = op g (op h p)
            rw [hop, hop, hop]
            simp [map_mul] } }
  of.{u, v, w} 𝕜 (WithLp 2 (X × Y)) π
    (by
      have h1 : Continuous fun g : G ↦ inlL.comp ((X.rep g).comp fstL) :=
        (ContinuousLinearMap.compL 𝕜 (WithLp 2 (X × Y)) X (WithLp 2 (X × Y)) inlL).continuous.comp
          (((ContinuousLinearMap.compL 𝕜 (WithLp 2 (X × Y)) X X).flip fstL).continuous.comp
            X.continuous_rep)
      have h2 : Continuous fun g : G ↦ inrL.comp ((Y.rep g).comp sndL) :=
        (ContinuousLinearMap.compL 𝕜 (WithLp 2 (X × Y)) Y (WithLp 2 (X × Y)) inrL).continuous.comp
          (((ContinuousLinearMap.compL 𝕜 (WithLp 2 (X × Y)) Y Y).flip sndL).continuous.comp
            Y.continuous_rep)
      exact h1.add h2)
    (by
      rw [ContRepresentation.isUnitary_iff_norm_map]
      intro g p
      change ‖op g p‖ = ‖p‖
      have hinner : inner 𝕜 (op g p) (op g p) = inner 𝕜 p p := by
        rw [hop, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        change inner 𝕜 (X.rep g p.ofLp.fst) (X.rep g p.ofLp.fst) +
            inner 𝕜 (Y.rep g p.ofLp.snd) (Y.rep g p.ofLp.snd) =
          inner 𝕜 p.ofLp.fst p.ofLp.fst + inner 𝕜 p.ofLp.snd p.ofLp.snd
        rw [X.isUnitary_rep.inner_map_map, Y.isUnitary_rep.inner_map_map]
      have hsq : ‖op g p‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜), hinner]
      nlinarith [norm_nonneg (op g p), norm_nonneg p])

/-- Action of `(directSum X Y).rep g` on `p : WithLp 2 (X × Y)`. -/
@[simp, grind =] theorem directSum_rep_apply (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) (g : G)
    (p : WithLp 2 (X × Y)) :
    (directSum X Y).rep g p = WithLp.toLp 2 (X.rep g p.ofLp.fst, Y.rep g p.ofLp.snd) := by
  apply (WithLp.equiv 2 (X × Y)).injective
  change ((directSum X Y).rep g p).ofLp = (X.rep g p.ofLp.fst, Y.rep g p.ofLp.snd)
  ext
  · change ((X.rep g p.ofLp.fst, (0 : Y)).1 + ((0 : X), Y.rep g p.ofLp.snd).1) = X.rep g p.ofLp.fst
    simp
  · change ((X.rep g p.ofLp.fst, (0 : Y)).2 + ((0 : X), Y.rep g p.ofLp.snd).2) = Y.rep g p.ofLp.snd
    simp

/-- Left isometric inclusion `X ⟶ directSum X Y`. -/
noncomputable def directSumInl (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) : X ⟶ directSum X Y where
  hom :=
    FDHilbCat.ofCLM
      (((WithLp.linearEquiv 2 𝕜 (X × Y)).symm.toLinearMap.comp
        (LinearMap.inl 𝕜 X Y)).toContinuousLinearMap)
  comm g := by
    ext x
    change WithLp.toLp 2 (X.rep g x, (0 : Y)) =
      (directSum X Y).rep g (WithLp.toLp 2 (x, (0 : Y)))
    rw [directSum_rep_apply]
    simp

/-- Right isometric inclusion `Y ⟶ directSum X Y`. -/
noncomputable def directSumInr (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) : Y ⟶ directSum X Y where
  hom :=
    FDHilbCat.ofCLM
      (((WithLp.linearEquiv 2 𝕜 (X × Y)).symm.toLinearMap.comp
        (LinearMap.inr 𝕜 X Y)).toContinuousLinearMap)
  comm g := by
    ext y
    change WithLp.toLp 2 ((0 : X), Y.rep g y) =
      (directSum X Y).rep g (WithLp.toLp 2 ((0 : X), y))
    rw [directSum_rep_apply]
    simp

/-- First orthogonal projection `directSum X Y ⟶ X`. -/
noncomputable def directSumFst (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) : directSum X Y ⟶ X where
  hom :=
    FDHilbCat.ofCLM
      (((LinearMap.fst 𝕜 X Y).comp
        (WithLp.linearEquiv 2 𝕜 (X × Y)).toLinearMap).toContinuousLinearMap)
  comm g := by
    ext p
    let p' : WithLp 2 (X × Y) := p
    change ((directSum X Y).rep g p').ofLp.fst = X.rep g p'.ofLp.fst
    rw [directSum_rep_apply]

/-- Second orthogonal projection `directSum X Y ⟶ Y`. -/
noncomputable def directSumSnd (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) : directSum X Y ⟶ Y where
  hom :=
    FDHilbCat.ofCLM
      (((LinearMap.snd 𝕜 X Y).comp
        (WithLp.linearEquiv 2 𝕜 (X × Y)).toLinearMap).toContinuousLinearMap)
  comm g := by
    ext p
    let p' : WithLp 2 (X × Y) := p
    change ((directSum X Y).rep g p').ofLp.snd = Y.rep g p'.ofLp.snd
    rw [directSum_rep_apply]

/-- Pointwise evaluation of `directSumInl X Y`. -/
@[simp, grind =] theorem directSumInl_apply (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) (x : X) :
    (directSumInl X Y).hom.hom x = WithLp.toLp 2 (x, (0 : Y)) := by rfl

/-- Pointwise evaluation of `directSumInr X Y`. -/
@[simp, grind =] theorem directSumInr_apply (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) (y : Y) :
    (directSumInr X Y).hom.hom y = WithLp.toLp 2 ((0 : X), y) := by rfl

/-- Pointwise evaluation of `directSumFst X Y`. -/
@[simp, grind =] theorem directSumFst_apply (X Y : UnitaryFDRep.{u, v, w} 𝕜 G)
    (p : WithLp 2 (X × Y)) :
    (directSumFst X Y).hom.hom p = p.ofLp.fst := by rfl

/-- Pointwise evaluation of `directSumSnd X Y`. -/
@[simp, grind =] theorem directSumSnd_apply (X Y : UnitaryFDRep.{u, v, w} 𝕜 G)
    (p : WithLp 2 (X × Y)) :
    (directSumSnd X Y).hom.hom p = p.ofLp.snd := by rfl

/-- Matrix coefficients of an orthogonal direct sum split as the sum of the component matrix
coefficients. -/
theorem matrixCoeff_directSum (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) (v w : WithLp 2 (X × Y)) :
    (directSum X Y).rep.matrixCoeff (directSum X Y).continuous_rep v w =
      X.rep.matrixCoeff X.continuous_rep v.ofLp.fst w.ofLp.fst +
        Y.rep.matrixCoeff Y.continuous_rep v.ofLp.snd w.ofLp.snd := by
  ext g
  have hL := ContRepresentation.matrixCoeff_apply
    (directSum X Y).rep (directSum X Y).continuous_rep v w g
  have hX := ContRepresentation.matrixCoeff_apply X.rep X.continuous_rep v.ofLp.fst w.ofLp.fst g
  have hY := ContRepresentation.matrixCoeff_apply Y.rep Y.continuous_rep v.ofLp.snd w.ofLp.snd g
  rw [ContinuousMap.add_apply, hL, hX, hY]
  change inner 𝕜 ((directSum X Y).rep g v) w =
    inner 𝕜 (X.rep g v.ofLp.fst) w.ofLp.fst + inner 𝕜 (Y.rep g v.ofLp.snd) w.ofLp.snd
  rw [directSum_rep_apply]
  exact WithLp.prod_inner_apply (WithLp.toLp 2 (X.rep g v.ofLp.fst, Y.rep g v.ofLp.snd)) w

end DirectSum

/-! ### Universe-Polymorphic Euclidean Lift -/

section EuclideanLift

variable {G : Type w} [Group G] [TopologicalSpace G]

/-- Canonical `ℂ`-linear isometric isomorphism lifting `EuclideanSpace ℂ (Fin n)` to
`EuclideanSpace ℂ (ULift.{v} (Fin n))`. -/
noncomputable def ofEuclideanSpaceEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ULift.{v} (Fin n)) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : ULift.{v} (Fin n) ↦ x.ofLp i.down)
      invFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦ y.ofLp (ULift.up i))
      left_inv := fun x ↦ by
        apply (WithLp.equiv 2 (Fin n → ℂ)).injective
        funext i
        rfl
      right_inv := fun y ↦ by
        apply (WithLp.equiv 2 (ULift.{v} (Fin n) → ℂ)).injective
        funext i
        rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun x ↦ by
    let y : EuclideanSpace ℂ (ULift.{v} (Fin n)) :=
      WithLp.toLp 2 (fun i : ULift.{v} (Fin n) ↦ x.ofLp i.down)
    change ‖y‖ = ‖x‖
    have hinner : inner ℂ y y = inner ℂ x x := by
      simp only [y, PiLp.inner_apply]
      exact Equiv.sum_comp Equiv.ulift (fun i : Fin n ↦ inner ℂ (x.ofLp i) (x.ofLp i))
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
    nlinarith [norm_nonneg y, norm_nonneg x]

/-- Lift a continuous unitary representation on `EuclideanSpace ℂ (Fin n)` to an object of
`UnitaryFDRep.{0, v, w} ℂ G` on `EuclideanSpace ℂ (ULift.{v} (Fin n))`. -/
@[expose] noncomputable def ofEuclideanSpace {n : ℕ}
    (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n)))
    (hcont : Continuous π) (hunit : π.IsUnitary) : UnitaryFDRep.{0, v, w} ℂ G :=
  let e := (ofEuclideanSpaceEquiv.{v} n).toContinuousLinearEquiv.toContinuousLinearMap
  let eInv := (ofEuclideanSpaceEquiv.{v} n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let πLift : ContRepresentation ℂ G (EuclideanSpace ℂ (ULift.{v} (Fin n))) :=
    { toMonoidHom :=
        { toFun := fun g ↦ e.comp ((π g).comp eInv)
          map_one' := by
            ext y
            simp [e, eInv]
          map_mul' := fun g h ↦ by
            ext y
            simp [e, eInv, map_mul] } }
  of.{0, v, w} ℂ (EuclideanSpace ℂ (ULift.{v} (Fin n))) πLift
    (by
      have hcompR : Continuous fun g : G ↦ (π g).comp eInv :=
        ((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (ULift.{v} (Fin n)))
          (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).flip eInv).continuous.comp hcont
      exact (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (ULift.{v} (Fin n)))
        (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (ULift.{v} (Fin n))) e).continuous.comp
        hcompR)
    (by
      rw [ContRepresentation.isUnitary_iff_norm_map]
      intro g x
      change ‖ofEuclideanSpaceEquiv.{v} n (π g ((ofEuclideanSpaceEquiv.{v} n).symm x))‖ = ‖x‖
      rw [(ofEuclideanSpaceEquiv.{v} n).norm_map, hunit.norm_map,
        (ofEuclideanSpaceEquiv.{v} n).symm.norm_map])

/-- `ofEuclideanSpace` preserves matrix coefficients along `ofEuclideanSpaceEquiv`. -/
theorem matrixCoeff_ofEuclideanSpace {n : ℕ}
    (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n)))
    (hcont : Continuous π) (hunit : π.IsUnitary) (x y : EuclideanSpace ℂ (Fin n)) :
    (ofEuclideanSpace.{v} π hcont hunit).rep.matrixCoeff
        (ofEuclideanSpace.{v} π hcont hunit).continuous_rep
        (ofEuclideanSpaceEquiv.{v} n x) (ofEuclideanSpaceEquiv.{v} n y) =
      π.matrixCoeff hcont x y := by
  ext g
  have hL := ContRepresentation.matrixCoeff_apply
    (ofEuclideanSpace.{v} π hcont hunit).rep (ofEuclideanSpace.{v} π hcont hunit).continuous_rep
    (ofEuclideanSpaceEquiv.{v} n x) (ofEuclideanSpaceEquiv.{v} n y) g
  have hR := ContRepresentation.matrixCoeff_apply π hcont x y g
  rw [hL, hR]
  change inner ℂ
      (ofEuclideanSpaceEquiv.{v} n (π g ((ofEuclideanSpaceEquiv.{v} n).symm
        (ofEuclideanSpaceEquiv.{v} n x))))
      (ofEuclideanSpaceEquiv.{v} n y) =
    inner ℂ (π g x) y
  rw [(ofEuclideanSpaceEquiv.{v} n).symm_apply_apply, (ofEuclideanSpaceEquiv.{v} n).inner_map_map]

end EuclideanLift

/-! ### Orthonormal Conjugate Representations and Coevaluation -/

section Conjugate

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]

/-- The conjugate unitary representation `(V, πᶜ)` associated to a finite orthonormal basis
`e : OrthonormalBasis ι 𝕜 X`. -/
@[expose] noncomputable def conjugate {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) (e : OrthonormalBasis ι 𝕜 X) :
    UnitaryFDRep.{u, v, w} 𝕜 G where
  toFDHilbCat := X.toFDHilbCat
  rep := e.conjugate X.rep
  continuous_rep := e.continuous_conjugate X.rep X.continuous_rep
  isUnitary_rep := e.isUnitary_conjugate X.isUnitary_rep

/-- The underlying Hilbert space of `conjugate X e` coincides with that of `X`. -/
@[simp, grind =] theorem conjugate_toFDHilbCat {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) (e : OrthonormalBasis ι 𝕜 X) :
    (conjugate X e).toFDHilbCat = X.toFDHilbCat := rfl

/-- The representation of `conjugate X e` is `e.conjugate X.rep`. -/
@[simp, grind =] theorem conjugate_rep {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) (e : OrthonormalBasis ι 𝕜 X) :
    (conjugate X e).rep = e.conjugate X.rep := rfl

/-- Matrix coefficients of `conjugate X e` in the orthonormal basis `e` are the complex conjugates
of the matrix coefficients of `X`. -/
theorem matrixCoeff_conjugate_basis {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) (e : OrthonormalBasis ι 𝕜 X) (i j : ι) :
    (conjugate X e).rep.matrixCoeff (conjugate X e).continuous_rep (e i) (e j) =
      star (X.rep.matrixCoeff X.continuous_rep (e i) (e j)) := by
  ext g
  have hL := ContRepresentation.matrixCoeff_apply
    (conjugate X e).rep (conjugate X e).continuous_rep (e i) (e j) g
  have hR := ContRepresentation.matrixCoeff_apply X.rep X.continuous_rep (e i) (e j) g
  rw [ContinuousMap.star_apply, hL, hR]
  change inner 𝕜 ((e.conjugate X.rep g) (e i)) (e j) = star (inner 𝕜 (X.rep g (e i)) (e j))
  rw [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
    OrthonormalBasis.conjugation_basis,
    ← inner_conj_symm (e.conjugation (X.rep g (e i))) (e j),
    e.inner_conjugation (X.rep g (e i)) j, RCLike.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, inner_conj_symm]

/-- The canonical coevaluation vector `∑ i, e i ⊗ₜ[𝕜] e i` in `X ⊗ conjugate X e` is invariant
under `(X ⊗ conjugate X e).rep g` for every `g : G`. -/
theorem conjugateCoeval_equivariant {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) (e : OrthonormalBasis ι 𝕜 X) (g : G) :
    (X ⊗ conjugate X e : UnitaryFDRep.{u, v, w} 𝕜 G).rep g (∑ i : ι, e i ⊗ₜ[𝕜] e i) =
      ∑ i : ι, e i ⊗ₜ[𝕜] e i := by
  classical
  change (X.rep.tprod (e.conjugate X.rep) g) (∑ i : ι, e i ⊗ₜ[𝕜] e i) = ∑ i : ι, e i ⊗ₜ[𝕜] e i
  have hL : ∀ i : ι,
      (X.rep.tprod (e.conjugate X.rep) g) (e i ⊗ₜ[𝕜] e i) =
        ∑ j : ι, ∑ k : ι,
          (inner 𝕜 (X.rep g⁻¹ (e j)) (e i) * inner 𝕜 (e i) (X.rep g⁻¹ (e k))) •
            (e j ⊗ₜ[𝕜] e k) := by
    intro i
    rw [ContRepresentation.tprod_apply, TensorProduct.mapL_tmul,
      OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
      OrthonormalBasis.conjugation_basis]
    rw [congrArg₂ (· ⊗ₜ[𝕜] ·) (e.sum_repr' (X.rep g (e i))).symm
      (e.conjugation_apply (X.rep g (e i)))]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
    congr 1
    have hj : inner 𝕜 (e j) (X.rep g (e i)) = inner 𝕜 (X.rep g⁻¹ (e j)) (e i) := by
      rw [← X.isUnitary_rep.adjoint_eq_inv g, ContinuousLinearMap.adjoint_inner_left]
    have hk : starRingEnd 𝕜 (inner 𝕜 (e k) (X.rep g (e i))) =
        inner 𝕜 (e i) (X.rep g⁻¹ (e k)) := by
      rw [inner_conj_symm, ← X.isUnitary_rep.adjoint_eq_inv g,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hj, hk]
  rw [map_sum]
  calc
    ∑ i : ι, (X.rep.tprod (e.conjugate X.rep) g) (e i ⊗ₜ[𝕜] e i)
        = ∑ i : ι, ∑ j : ι, ∑ k : ι,
            (inner 𝕜 (X.rep g⁻¹ (e j)) (e i) * inner 𝕜 (e i) (X.rep g⁻¹ (e k))) •
              (e j ⊗ₜ[𝕜] e k) := Finset.sum_congr rfl fun i _ ↦ hL i
    _ = ∑ j : ι, ∑ k : ι,
          (∑ i : ι, inner 𝕜 (X.rep g⁻¹ (e j)) (e i) * inner 𝕜 (e i) (X.rep g⁻¹ (e k))) •
            (e j ⊗ₜ[𝕜] e k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_smul]
    _ = ∑ j : ι, ∑ k : ι, inner 𝕜 (e j) (e k) • (e j ⊗ₜ[𝕜] e k) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [e.sum_inner_mul_inner, X.isUnitary_rep.inner_map_map]
    _ = ∑ j : ι, e j ⊗ₜ[𝕜] e j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
        simp
      · intro k _ hkj
        rw [e.orthonormal.2 hkj.symm, zero_smul]
      · intro hj
        exact absurd (Finset.mem_univ j) hj

/-- The `G`-equivariant coevaluation morphism `𝟙_ (UnitaryFDRep 𝕜 G) ⟶ X ⊗ conjugate X e` sending
the canonical unit vector to `∑ i, e i ⊗ₜ[𝕜] e i`. -/
noncomputable def conjugateCoeval {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) (e : OrthonormalBasis ι 𝕜 X) :
    𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G) ⟶ (X ⊗ conjugate X e : UnitaryFDRep.{u, v, w} 𝕜 G) where
  hom :=
    FDHilbCat.ofCLM
      ({ toFun := fun c : EuclideanSpace 𝕜 PUnit.{v + 1} ↦
            c.ofLp PUnit.unit • ∑ i : ι, e i ⊗ₜ[𝕜] e i
         map_add' := fun c₁ c₂ ↦ by simp [add_smul]
         map_smul' := fun a c ↦ by simp [smul_smul] } :
        EuclideanSpace 𝕜 PUnit.{v + 1} →ₗ[𝕜] TensorProduct 𝕜 X X).toContinuousLinearMap
  comm g := by
    ext c
    let c' : EuclideanSpace 𝕜 PUnit.{v + 1} := c
    have hinv : (X.rep.tprod (e.conjugate X.rep) g) (∑ i : ι, e i ⊗ₜ[𝕜] e i) =
        ∑ i : ι, e i ⊗ₜ[𝕜] e i := conjugateCoeval_equivariant X e g
    change c'.ofLp PUnit.unit • ∑ i : ι, e i ⊗ₜ[𝕜] e i =
      (X.rep.tprod (e.conjugate X.rep) g) (c'.ofLp PUnit.unit • ∑ i : ι, e i ⊗ₜ[𝕜] e i)
    rw [map_smul, hinv]

/-- Pointwise evaluation of the coevaluation morphism `conjugateCoeval X e`. -/
@[grind =] theorem conjugateCoeval_apply {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) (e : OrthonormalBasis ι 𝕜 X)
    (c : EuclideanSpace 𝕜 PUnit.{v + 1}) :
    (conjugateCoeval X e).hom.hom c = c.ofLp PUnit.unit • ∑ i : ι, e i ⊗ₜ[𝕜] e i := by rfl

end Conjugate

/-! ### Concrete Separation Witness on the Circle Group -/

section CircleWitness

/-- The `n`-th Fourier character unitary representation on `Multiplicative (AddCircle (1 : ℝ))`,
bundled as an object of `UnitaryFDRep.{0, 0, 0} ℂ (Multiplicative (AddCircle (1 : ℝ)))`. -/
@[expose] noncomputable def circleFourierObj (n : ℤ) :
    UnitaryFDRep.{0, 0, 0} ℂ (Multiplicative (AddCircle (1 : ℝ))) :=
  of.{0, 0, 0} ℂ ℂ (TauCeti.fourierRep (1 : ℝ) n)
    (TauCeti.continuous_fourierRep (1 : ℝ) n) (TauCeti.isUnitary_fourierRep (1 : ℝ) n)

/-- Pointwise action of `circleFourierObj n` on `Multiplicative (AddCircle (1 : ℝ))`. -/
@[simp, grind =] theorem circleFourierObj_rep_apply (n : ℤ)
    (g : Multiplicative (AddCircle (1 : ℝ))) (z : ℂ) :
    (circleFourierObj n).rep g z = fourier n (Multiplicative.toAdd g) * z :=
  TauCeti.fourierRep_apply (1 : ℝ) n g z

/-- Concrete witness on `S¹ = ℝ / ℤ`: the trivial representation `circleFourierObj 0` and the
weight-`1` Fourier character representation `circleFourierObj 1` are non-isomorphic in
`UnitaryFDRep ℂ (Multiplicative (AddCircle (1 : ℝ)))`. -/
theorem not_iso_circleFourierObj_zero_one :
    IsEmpty (circleFourierObj 0 ≅ circleFourierObj 1) := by
  refine ⟨fun e ↦ ?_⟩
  let g : Multiplicative (AddCircle (1 : ℝ)) :=
    Multiplicative.ofAdd (((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
  let L : ℂ →L[ℂ] ℂ := e.hom.hom.hom
  let Linv : ℂ →L[ℂ] ℂ := e.inv.hom.hom
  let z : ℂ := L (1 : ℂ)
  have hcomm : z = fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd g) * z := by
    have h := comm_apply e.hom g (1 : ℂ)
    have h0 : (circleFourierObj 0).rep g (1 : ℂ) = (1 : ℂ) := by
      rw [circleFourierObj_rep_apply, fourier_zero, one_mul]
    have h1 : (circleFourierObj 1).rep g z =
        fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd g) * z :=
      circleFourierObj_rep_apply 1 g z
    change L ((circleFourierObj 0).rep g (1 : ℂ)) = (circleFourierObj 1).rep g z at h
    rw [h0, h1] at h
    exact h
  have hfourier : fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd g) = -1 := by
    simp only [g, toAdd_ofAdd, fourier_coe_apply]
    have harg : (2 * Real.pi * Complex.I * (1 : ℤ) * (1 / 2 : ℝ) / (1 : ℝ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hfourier] at hcomm
  have hzero : z = 0 := by
    have : (2 : ℂ) * z = 0 := by linear_combination hcomm
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hcomp : Linv.comp L = ContinuousLinearMap.id ℂ ℂ :=
    congrArg (fun f : circleFourierObj 0 ⟶ circleFourierObj 0 ↦ (f.hom.hom : ℂ →L[ℂ] ℂ))
      e.hom_inv_id
  have hid : Linv z = (1 : ℂ) := by
    have h1 := ContinuousLinearMap.ext_iff.mp hcomp (1 : ℂ)
    simpa [z, ContinuousLinearMap.comp_apply] using h1
  rw [hzero, map_zero] at hid
  exact zero_ne_one hid

end CircleWitness

end UnitaryFDRep

end PaperLib.RepresentationTheory.Compact
