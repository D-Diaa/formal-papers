module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.RibbonEnvelopes
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.OfSpherical

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Ribbon Semisimplification and Modular Realization Packaging

Constructs the negligible tensor ideal `g2NegligIdeal C` of any spherical category, establishes
the categorical partial-trace multiplicativity law for double braidings, proves abelianness and
finite semisimplicity for any `ℂ`-linear category with a finite family of orthogonal Schur-like
split generators, and packages any such spherical braided category with orthogonal Hopf-link
$S$-matrix into a `ModularFusionRing` equipped with `ExistsModularRealization`.

## Main declarations

- `CategoryTheory.g2NegligIdeal`: the tensor ideal of negligible morphisms of a spherical
  category.
- `CategoryTheory.doubleBraidingPartialTrace`,
  `CategoryTheory.doubleBraidingPartialTrace_tensor_left`: partial trace of double braiding and
  its multiplicativity in the looping object.
- `CategoryTheory.IsSplitGeneratorFamily`, `CategoryTheory.abelianOfSplitGenerators`,
  `CategoryTheory.isFiniteSemisimple_of_splitGenerators`: finite semisimple abelian structure from
  a finite family of orthogonal split generators.
- `CategoryTheory.existsModularRealization_of_sphericalBraided`: constructs a
  `ModularFusionRing I` and `ExistsModularRealization M` from a `ℂ`-linear spherical braided
  category with finite orthogonal generating family and orthogonal Hopf-link matrix.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
  MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject Matrix

universe v u

namespace CategoryTheory

/-! ### 1. The Negligible Tensor Ideal of a Spherical Category -/

section NegligibleIdeal

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C]

/-- The **negligible tensor ideal** of a spherical category `C`: a morphism `f : X ⟶ Y` is
negligible if `trace (f ≫ g) = 0` for every `g : Y ⟶ X`. -/
def g2NegligIdeal : MonoidalIdeal C where
  hom X Y :=
    { carrier := {f : X ⟶ Y | ∀ g : Y ⟶ X, trace (f ≫ g) = 0}
      zero_mem' := fun g ↦ by simp
      add_mem' := fun hf₁ hf₂ g ↦ by rw [Preadditive.add_comp, trace_add, hf₁ g, hf₂ g, add_zero]
      neg_mem' := fun hf g ↦ by rw [Preadditive.neg_comp, trace_neg, hf g, neg_zero] }
  comp_mem_left {X Y Z} h {f} hf := fun k ↦ by
    rw [Category.assoc, trace_comm, Category.assoc]
    exact hf (k ≫ h)
  comp_mem_right {X Y Z} {f} h hf := fun k ↦ by
    rw [Category.assoc]
    exact hf (h ≫ k)
  whiskerLeft_mem W {X Y} {f} hf g := by
    rw [trace_eq_leftTrace, leftTrace_tensorObj, ← trace_eq_leftTrace]
    have hslide :
        (λ_ X).inv ≫
          @coevaluation C _ _ Wᘁ W (pivotalExactPairing W) ▷ X ≫ (α_ Wᘁ W X).hom ≫
          Wᘁ ◁ (W ◁ f ≫ g) ≫ (α_ Wᘁ W X).inv ≫ ε_ W Wᘁ ▷ X ≫ (λ_ X).hom =
        f ≫ ((λ_ Y).inv ≫
          @coevaluation C _ _ Wᘁ W (pivotalExactPairing W) ▷ Y ≫ (α_ Wᘁ W Y).hom ≫
          Wᘁ ◁ g ≫ (α_ Wᘁ W X).inv ≫ ε_ W Wᘁ ▷ X ≫ (λ_ X).hom) := by
      rw [MonoidalCategory.whiskerLeft_comp]
      simp only [← Category.assoc]
      congr 4
      simp only [Category.assoc]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        associator_naturality_right]
    rw [hslide]
    exact hf _
  whiskerRight_mem {X Y} {f} W hf g := by
    rw [trace_eq_rightTrace, rightTrace_tensorObj, ← trace_eq_rightTrace]
    have hslide :
        (ρ_ X).inv ≫ X ◁ η_ W Wᘁ ≫ (α_ X W Wᘁ).inv ≫
          (f ▷ W ≫ g) ▷ Wᘁ ≫ (α_ X W Wᘁ).hom ≫
          X ◁ @ExactPairing.evaluation C _ _ Wᘁ W (pivotalExactPairing W) ≫ (ρ_ X).hom =
        f ≫ ((ρ_ Y).inv ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv ≫
          g ▷ Wᘁ ≫ (α_ X W Wᘁ).hom ≫
          X ◁ @ExactPairing.evaluation C _ _ Wᘁ W (pivotalExactPairing W) ≫ (ρ_ X).hom) := by
      rw [comp_whiskerRight]
      simp only [← Category.assoc]
      congr 4
      simp only [Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
    rw [hslide]
    exact hf _

@[simp] theorem mem_negligibleIdeal_hom {X Y : C} (f : X ⟶ Y) :
    f ∈ (g2NegligIdeal C).hom X Y ↔ ∀ g : Y ⟶ X, trace (f ≫ g) = 0 := Iff.rfl

theorem toMonoidalQuotient_negligible_map_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    (toMonoidalQuotient (g2NegligIdeal C)).map f = 0 ↔
      ∀ g : Y ⟶ X, trace (f ≫ g) = 0 :=
  (g2NegligIdeal C).toMorphismIdeal.quotientFunctor_map_eq_zero_iff (f := f)

@[simp] theorem hopfLink_monoidalQuotient_obj [BraidedCategory C] {I : MonoidalIdeal C} (X Y : C) :
    hopfLink ((toMonoidalQuotient I).obj X) ((toMonoidalQuotient I).obj Y) =
      (toMonoidalQuotient I).map (hopfLink X Y) := by
  rw [hopfLink_def, hopfLink_def, ← MonoidalQuotient.trace_map, Functor.map_comp]
  rfl

end NegligibleIdeal

/-! ### 2. Categorical Partial-Trace Character Law and Biproduct Hopf-Link Additivity -/

section PartialTraceLaw

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RigidCategory D] [PivotalCategory D] [SphericalCategory D]

/-- The partial trace over `X` of the double braiding `β_{X, Y} ≫ β_{Y, X}`, an endomorphism of `Y`.
-/
def doubleBraidingPartialTrace (X Y : D) : Y ⟶ Y :=
  (λ_ Y).inv ≫
    @coevaluation D _ _ Xᘁ X (pivotalExactPairing X) ▷ Y ≫ (α_ Xᘁ X Y).hom ≫
    Xᘁ ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (α_ Xᘁ X Y).inv ≫
    ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom

theorem trace_doubleBraidingPartialTrace (X Y : D) :
    trace (doubleBraidingPartialTrace X Y) = hopfLink X Y := by
  rw [hopfLink_def, trace_eq_leftTrace, trace_eq_leftTrace]
  exact (leftTrace_tensorObj ((β_ X Y).hom ≫ (β_ Y X).hom)).symm

omit [RigidCategory D] [PivotalCategory D] [SphericalCategory D] in
private theorem doubleBraiding_tensor_left (X Z Y : D) :
    (β_ (X ⊗ Z) Y).hom ≫ (β_ Y (X ⊗ Z)).hom =
      (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫
        ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫ (α_ X Y Z).hom ≫
        X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv := by
  have hf := BraidedCategory.hexagon_forward Y X Z
  have hr := BraidedCategory.hexagon_reverse X Z Y
  have h1 : (β_ (X ⊗ Z) Y).hom =
      (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫
        (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom := by
    have h := congrArg (fun k ↦ (α_ X Z Y).hom ≫ k ≫ (α_ Y X Z).hom) hr
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h
  have h2 : (β_ Y (X ⊗ Z)).hom =
      (α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z ≫ (α_ X Y Z).hom ≫
        X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv := by
    have h := congrArg (fun k ↦ (α_ Y X Z).inv ≫ k ≫ (α_ X Z Y).inv) hf
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h
  rw [h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]

omit [SphericalCategory D] in
/-- Looping `X ⊗ Z` around `Y` equals looping `Z` around `Y` followed by looping `X` around `Y`. -/
theorem doubleBraidingPartialTrace_tensor_left (X Z Y : D) :
    doubleBraidingPartialTrace (X ⊗ Z) Y =
      doubleBraidingPartialTrace Z Y ≫ doubleBraidingPartialTrace X Y := by
  let f := doubleBraidingPartialTrace X Y
  have h1 : doubleBraidingPartialTrace (X ⊗ Z) Y =
      (λ_ Y).inv ≫
        @coevaluation D _ _ (Zᘁ ⊗ Xᘁ) (X ⊗ Z)
          (@ExactPairing.tensor D _ _ Zᘁ Xᘁ Z X (pivotalExactPairing Z)
            (pivotalExactPairing X)) ▷ Y ≫
        (α_ (Zᘁ ⊗ Xᘁ) (X ⊗ Z) Y).hom ≫
        (Zᘁ ⊗ Xᘁ) ◁ ((β_ (X ⊗ Z) Y).hom ≫ (β_ Y (X ⊗ Z)).hom) ≫
        (α_ (Zᘁ ⊗ Xᘁ) (X ⊗ Z) Y).inv ≫
        ε_ (X ⊗ Z) (Zᘁ ⊗ Xᘁ) ▷ Y ≫ (λ_ Y).hom := by
    unfold doubleBraidingPartialTrace
    rw [← rightDualTensorIso_hom_whiskerRight_evaluation X Z,
      comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc, pivotalExactPairing_tensor_coevaluation]
  rw [h1, doubleBraiding_tensor_left,
    @ExactPairing.tensor_coevaluation D _ _ Zᘁ Xᘁ Z X
      (pivotalExactPairing Z) (pivotalExactPairing X),
    ExactPairing.tensor_evaluation]
  have hinner :
      (λ_ (Y ⊗ Z)).inv ≫
        @coevaluation D _ _ Xᘁ X (pivotalExactPairing X) ▷ (Y ⊗ Z) ≫
        (α_ Xᘁ X (Y ⊗ Z)).hom ≫
        Xᘁ ◁ ((α_ X Y Z).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫ (α_ X Y Z).hom) ≫
        (α_ Xᘁ X (Y ⊗ Z)).inv ≫
        ε_ X Xᘁ ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom =
      f ▷ Z := by
    have hnat :
        Xᘁ ◁ ((α_ X Y Z).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫ (α_ X Y Z).hom) =
          Xᘁ ◁ (α_ X Y Z).inv ≫ (α_ Xᘁ (X ⊗ Y) Z).inv ≫
            (Xᘁ ◁ ((β_ X Y).hom ≫ (β_ Y X).hom)) ▷ Z ≫
            (α_ Xᘁ (X ⊗ Y) Z).hom ≫ Xᘁ ◁ (α_ X Y Z).hom := by
      simp [MonoidalCategory.whiskerLeft_comp]
    rw [hnat]
    dsimp only [f, doubleBraidingPartialTrace]
    simp only [comp_whiskerRight, Category.assoc]
    monoidal
  have houter :
      doubleBraidingPartialTrace Z Y ≫ f =
        (λ_ Y).inv ≫
          @coevaluation D _ _ Zᘁ Z (pivotalExactPairing Z) ▷ Y ≫ (α_ Zᘁ Z Y).hom ≫
          Zᘁ ◁ ((β_ Z Y).hom ≫ f ▷ Z ≫ (β_ Y Z).hom) ≫ (α_ Zᘁ Z Y).inv ≫
          ε_ Z Zᘁ ▷ Y ≫ (λ_ Y).hom := by
    rw [BraidedCategory.braiding_naturality_left f Z]
    simp only [doubleBraidingPartialTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  rw [houter, ← hinner]
  have hL :
      Zᘁ ◁ ((β_ Z Y).hom ≫
        ((λ_ (Y ⊗ Z)).inv ≫
          @coevaluation D _ _ Xᘁ X (pivotalExactPairing X) ▷ (Y ⊗ Z) ≫
          (α_ Xᘁ X (Y ⊗ Z)).hom ≫
          Xᘁ ◁ ((α_ X Y Z).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫ (α_ X Y Z).hom) ≫
          (α_ Xᘁ X (Y ⊗ Z)).inv ≫
          ε_ X Xᘁ ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom) ≫ (β_ Y Z).hom) =
      Zᘁ ◁ ((λ_ (Z ⊗ Y)).inv ≫
        @coevaluation D _ _ Xᘁ X (pivotalExactPairing X) ▷ (Z ⊗ Y) ≫
        (α_ Xᘁ X (Z ⊗ Y)).hom ≫
        Xᘁ ◁ (X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫
          (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom) ≫
        (α_ Xᘁ X (Z ⊗ Y)).inv ≫
        ε_ X Xᘁ ▷ (Z ⊗ Y) ≫ (λ_ (Z ⊗ Y)).hom) := by
    congr 1
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, leftUnitor_naturality]
  rw [hL]
  monoidal

/-- Hopf links are additive over finite biproducts in the left argument. -/
theorem hopfLink_biproduct_left [Preadditive D] [MonoidalPreadditive D]
    {ι : Type*} [Fintype ι] (f : ι → D) (Y : D) [HasBiproduct f]
    [HasBiproduct (fun r ↦ f r ⊗ Y)] :
    hopfLink (⨁ f) Y = ∑ r : ι, hopfLink (f r) Y := by
  let e : (⨁ f) ⊗ Y ≅ ⨁ (fun r ↦ f r ⊗ Y) :=
    { hom := biproduct.lift fun r ↦ biproduct.π f r ▷ Y
      inv := biproduct.desc fun r ↦ biproduct.ι f r ▷ Y
      hom_inv_id := by
        rw [biproduct.lift_desc]
        simp only [← comp_whiskerRight, ← sum_whiskerRight, biproduct.total, id_whiskerRight]
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro r
        apply biproduct.hom_ext
        intro s
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, ← comp_whiskerRight,
          Category.comp_id]
        by_cases h : r = s
        · subst h; simp
        · simp [h] }
  rw [hopfLink_def, ← trace_conj e, trace_biproduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hopfLink_def]
  congr 1
  simp only [e, biproduct.ι_desc_assoc, biproduct.lift_π, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight,
    biproduct.ι_π_self, id_whiskerRight, Category.comp_id]

end PartialTraceLaw

/-! ### 3. Split Finite Generators and Abelian Semisimple Equivalence -/

section SplitGenerators

variable {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℂ D] [HasFiniteBiproducts D]
  {I : Type} (W : I → D)

/-- Hypothesis bundle for a finite family `W : I → D` of orthogonal Schur-like generators whose
finite biproducts exhaust `D`. -/
structure IsSplitGeneratorFamily : Prop where
  hom_zero : ∀ i j, i ≠ j → ∀ f : W i ⟶ W j, f = 0
  end_span : ∀ i (f : W i ⟶ W i), ∃ c : ℂ, f = c • 𝟙 (W i)
  id_ne_zero : ∀ i, 𝟙 (W i) ≠ 0
  gen : ∀ X : D, ∃ (ι : Type) (_ : Fintype ι) (c : ι → I), Nonempty (X ≅ ⨁ fun a ↦ W (c a))

variable {W}

/-- Scalar extraction on `End (W i)` for a split generator family. -/
private theorem IsSplitGeneratorFamily.smul_id_inj (hW : IsSplitGeneratorFamily W) (i : I)
    {a b : ℂ} (h : a • 𝟙 (W i) = b • 𝟙 (W i)) : a = b := by
  by_contra hne
  have hsub : (a - b) • 𝟙 (W i) = 0 := by rw [sub_smul, h, sub_self]
  have h1 := congrArg ((a - b)⁻¹ • ·) hsub
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h1
  exact hW.id_ne_zero i h1

/-- `W i ⟶ W j` is finite-dimensional over `ℂ` (dimension 1 if `i = j`, else 0). -/
private theorem IsSplitGeneratorFamily.finDim_gen (hW : IsSplitGeneratorFamily W) (i j : I) :
    FiniteDimensional ℂ (W i ⟶ W j) := by
  by_cases hij : i = j
  · subst hij
    let e : ℂ ≃ₗ[ℂ] (W i ⟶ W i) :=
      LinearEquiv.ofBijective
        { toFun := fun c ↦ c • 𝟙 (W i)
          map_add' := fun a b ↦ add_smul a b _
          map_smul' := fun r a ↦ smul_assoc r a _ }
        ⟨fun _ _ h ↦ hW.smul_id_inj i h, fun f ↦ let ⟨c, hc⟩ := hW.end_span i f; ⟨c, hc.symm⟩⟩
    exact Module.Finite.equiv e
  · let _ : Subsingleton (W i ⟶ W j) := ⟨fun f g ↦ by
      rw [hW.hom_zero i j hij f, hW.hom_zero i j hij g]⟩
    infer_instance

private theorem IsSplitGeneratorFamily.finrank_gen [DecidableEq I]
    (hW : IsSplitGeneratorFamily W) (i j : I) :
    Module.finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    let e : ℂ ≃ₗ[ℂ] (W i ⟶ W i) :=
      LinearEquiv.ofBijective
        { toFun := fun c ↦ c • 𝟙 (W i)
          map_add' := fun a b ↦ add_smul a b _
          map_smul' := fun r a ↦ smul_assoc r a _ }
        ⟨fun _ _ h ↦ hW.smul_id_inj i h, fun f ↦ let ⟨c, hc⟩ := hW.end_span i f; ⟨c, hc.symm⟩⟩
    simp [← e.finrank_eq]
  · let _ : Subsingleton (W i ⟶ W j) := ⟨fun f g ↦ by
      rw [hW.hom_zero i j hij f, hW.hom_zero i j hij g]⟩
    simp [hij, Module.finrank_zero_of_subsingleton]

/-- Every hom-space `W i ⟶ X` is finite-dimensional over `ℂ`. -/
theorem IsSplitGeneratorFamily.finDim_hom (hW : IsSplitGeneratorFamily W) (i : I)
    (X : D) : FiniteDimensional ℂ (W i ⟶ X) := by
  obtain ⟨ι, hι, c, ⟨e⟩⟩ := hW.gen X
  let _ := hι
  let φ : (W i ⟶ X) ≃ₗ[ℂ] (∀ a : ι, W i ⟶ W (c a)) :=
    { toFun := fun f a ↦ f ≫ e.hom ≫ biproduct.π (fun b ↦ W (c b)) a
      invFun := fun g ↦ biproduct.lift g ≫ e.inv
      map_add' := fun f₁ f₂ ↦ by ext a; simp
      map_smul' := fun r f ↦ by ext a; simp
      left_inv := fun f ↦ by
        rw [← cancel_mono e.hom]
        apply biproduct.hom_ext
        intro a
        simp
      right_inv := fun g ↦ by ext a; simp }
  let _ : ∀ a : ι, FiniteDimensional ℂ (W i ⟶ W (c a)) := fun a ↦ hW.finDim_gen i (c a)
  exact Module.Finite.equiv φ.symm

/-- The representable functor `D ⥤ (Discrete I ⥤ FGModuleCat.{0} ℂ)` sending `X` to
`i ↦ Hom(W i, X)`. -/
def splitHomFunctor (hW : IsSplitGeneratorFamily W) :
    D ⥤ (Discrete I ⥤ FGModuleCat.{0} ℂ) where
  obj X := Discrete.functor fun i ↦
    let _ := hW.finDim_hom i X
    FGModuleCat.of ℂ (W i ⟶ X)
  map {X Y} f := Discrete.natTrans fun ⟨i⟩ ↦
    let _ := hW.finDim_hom i X
    let _ := hW.finDim_hom i Y
    FGModuleCat.ofHom
      { toFun := fun g ↦ g ≫ f
        map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ }
  map_id X := by
    ext ⟨i⟩ g
    exact Category.comp_id g
  map_comp f g := by
    ext ⟨i⟩ h
    exact (Category.assoc h f g).symm

theorem splitHomFunctor_faithful (hW : IsSplitGeneratorFamily W) :
    (splitHomFunctor hW).Faithful where
  map_injective {X Y} f₁ f₂ h := by
    obtain ⟨ι, hι, c, ⟨e⟩⟩ := hW.gen X
    let _ := hι
    rw [← cancel_epi e.inv]
    apply biproduct.hom_ext'
    intro a
    have happ := congrArg
      (fun η ↦ (η.app ⟨c a⟩).hom.hom (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv)) h
    change (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv) ≫ f₁ =
      (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv) ≫ f₂ at happ
    simpa only [Category.assoc] using happ

theorem splitHomFunctor_full (hW : IsSplitGeneratorFamily W) :
    (splitHomFunctor hW).Full where
  map_surjective {X Y} η := by
    obtain ⟨ι, hι, c, ⟨e⟩⟩ := hW.gen X
    let _ := hι
    let desc_f : ∀ a : ι, W (c a) ⟶ Y := fun a ↦
      (η.app ⟨c a⟩).hom.hom (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv)
    let f : X ⟶ Y := e.hom ≫ biproduct.desc desc_f
    refine ⟨f, ?_⟩
    ext ⟨i⟩ u
    change u ≫ f = (η.app ⟨i⟩).hom.hom u
    let g_hom : (W i ⟶ X) →ₗ[ℂ] (W i ⟶ Y) := (η.app ⟨i⟩).hom.hom
    let u' : W i ⟶ X := u
    change u' ≫ f = g_hom u'
    have hu : u' = ∑ a : ι, (u' ≫ e.hom ≫ biproduct.π (fun b ↦ W (c b)) a) ≫
        (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv) := by
      rw [← cancel_mono e.hom, Preadditive.sum_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Preadditive.comp_sum,
        biproduct.total, Category.comp_id]
    have hterm (a : ι) :
        g_hom
            ((u' ≫ e.hom ≫ biproduct.π (fun b ↦ W (c b)) a) ≫
              (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv)) =
          ((u' ≫ e.hom ≫ biproduct.π (fun b ↦ W (c b)) a) ≫
            (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv)) ≫ f := by
      by_cases hi : i = c a
      · subst hi
        obtain ⟨α, hα⟩ := hW.end_span (c a) (u' ≫ e.hom ≫ biproduct.π (fun b ↦ W (c b)) a)
        rw [hα, Linear.smul_comp, Category.id_comp, Linear.smul_comp, map_smul]
        congr 1
        dsimp only [g_hom, f]
        rw [Category.assoc, Iso.inv_hom_id_assoc]
        exact (biproduct.ι_desc desc_f a).symm
      · rw [hW.hom_zero i (c a) hi (u' ≫ e.hom ≫ biproduct.π (fun b ↦ W (c b)) a),
          zero_comp, zero_comp, map_zero]
    conv_rhs => rw [hu, map_sum]
    conv_lhs => rw [hu, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ (hterm a).symm

theorem splitHomFunctor_essSurj [Finite I] (hW : IsSplitGeneratorFamily W) :
    (splitHomFunctor hW).EssSurj where
  mem_essImage V := by
    classical
    let _ := Fintype.ofFinite I
    let d (i : I) : ℕ := Module.finrank ℂ (V.obj ⟨i⟩)
    let b (i : I) : Module.Basis (Fin (d i)) ℂ (V.obj ⟨i⟩) := Module.finBasis ℂ (V.obj ⟨i⟩)
    let X : D := ⨁ fun (p : Σ i : I, Fin (d i)) ↦ W p.1
    refine ⟨X, ⟨Discrete.natIso fun ⟨i⟩ ↦ ?_⟩⟩
    let _ := hW.finDim_hom i X
    let e_lin : (W i ⟶ X) ≃ₗ[ℂ] V.obj ⟨i⟩ :=
      { toFun := fun f ↦
          ∑ j : Fin (d i),
            (Classical.choose (hW.end_span i
              (f ≫ biproduct.π (fun p : Σ k : I, Fin (d k) ↦ W p.1) ⟨i, j⟩))) • b i j
        invFun := fun v ↦
          biproduct.lift fun p : Σ k : I, Fin (d k) ↦
            if h : i = p.1 then
              ((b i).repr v (cast (by rw [h]) p.2)) • eqToHom (by rw [h])
            else 0
        map_add' := fun f₁ f₂ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← add_smul]
          congr 1
          apply hW.smul_id_inj i
          rw [add_smul, ← Classical.choose_spec (hW.end_span i _),
            ← Classical.choose_spec (hW.end_span i _),
            ← Classical.choose_spec (hW.end_span i _), Preadditive.add_comp]
        map_smul' := fun r f ↦ by
          dsimp
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul]
          congr 1
          apply hW.smul_id_inj i
          rw [mul_smul, ← Classical.choose_spec (hW.end_span i _),
            ← Classical.choose_spec (hW.end_span i _), Linear.smul_comp]
        left_inv := fun f ↦ by
          apply biproduct.hom_ext
          rintro ⟨k, j⟩
          simp only [biproduct.lift_π]
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceDIte, eqToHom_refl, cast_eq, map_sum, map_smul,
              Module.Basis.repr_self]
            have hcoeff :
                (∑ x : Fin (d i),
                  (Classical.choose (hW.end_span i
                    (f ≫ biproduct.π (fun p : Σ k : I, Fin (d k) ↦ W p.1) ⟨i, x⟩))) •
                    Finsupp.single x (1 : ℂ)) j =
                Classical.choose (hW.end_span i
                  (f ≫ biproduct.π (fun p : Σ k : I, Fin (d k) ↦ W p.1) ⟨i, j⟩)) := by
              change (Finsupp.applyAddHom j) (∑ x : Fin (d i), _) = _
              rw [map_sum]
              simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, Finsupp.single_apply,
                smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
            rw [hcoeff]
            exact (Classical.choose_spec (hW.end_span i _)).symm
          · simp only [hik, ↓reduceDIte]
            exact (hW.hom_zero i k hik _).symm
        right_inv := fun v ↦ by
          conv_rhs => rw [← (b i).sum_repr v]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          apply hW.smul_id_inj i
          rw [← Classical.choose_spec (hW.end_span i _), biproduct.lift_π]
          simp }
    exact
      { hom := FGModuleCat.ofHom e_lin.toLinearMap
        inv := FGModuleCat.ofHom e_lin.symm.toLinearMap
        hom_inv_id := by ext x; exact e_lin.left_inv x
        inv_hom_id := by ext x; exact e_lin.right_inv x }

/-- `D` is abelian whenever it admits a finite split generator family. -/
@[instance_reducible]
def abelianOfSplitGenerators [Finite I] (hW : IsSplitGeneratorFamily W) : Abelian D :=
  let _ := splitHomFunctor_faithful hW
  let _ := splitHomFunctor_full hW
  let _ := splitHomFunctor_essSurj hW
  let _ : (splitHomFunctor hW).IsEquivalence := {}
  abelianOfEquivalence (splitHomFunctor hW)

/-- Every generator `W i` is simple. -/
theorem simple_of_splitGenerators (hW : IsSplitGeneratorFamily W) (i : I) :
    Simple (W i) := by
  refine Simple.mk fun {Z} f _ ↦ ⟨fun hf h0 ↦ ?_, fun hf ↦ ?_⟩
  · have hcomp : inv f ≫ f = 0 := (congrArg (inv f ≫ ·) h0).trans comp_zero
    exact hW.id_ne_zero i ((IsIso.inv_hom_id f).symm.trans hcomp)
  · obtain ⟨ι, hι, c, ⟨e⟩⟩ := hW.gen Z
    let _ := hι
    obtain ⟨a, ha⟩ : ∃ a : ι, biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv ≫ f ≠ 0 := by
      by_contra h
      push Not at h
      exact hf ((cancel_epi e.inv).mp (biproduct.hom_ext' _ _ fun a ↦ by simpa using h a))
    have hca : c a = i := by
      by_contra hne
      exact ha (hW.hom_zero (c a) i hne _)
    obtain ⟨α, hα⟩ := hW.end_span i (eqToHom (by rw [hca]) ≫ biproduct.ι _ a ≫ e.inv ≫ f)
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hα
      have h' := congrArg (eqToHom (by rw [hca] : W (c a) = W i) ≫ ·) hα
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, comp_zero] at h'
      exact ha h'
    let s : W i ⟶ Z := α⁻¹ • (eqToHom (by rw [hca]) ≫ biproduct.ι _ a ≫ e.inv)
    have hs : s ≫ f = 𝟙 (W i) := by
      dsimp only [s]
      rw [Linear.smul_comp, Category.assoc, Category.assoc, hα, smul_smul,
        inv_mul_cancel₀ hα0, one_smul]
    have hfs : f ≫ s = 𝟙 Z := by
      rw [← cancel_mono f, Category.assoc, hs, Category.comp_id, Category.id_comp]
    exact ⟨⟨s, hfs, hs⟩⟩

/-- `D` is finite semisimple with respect to `abelianOfSplitGenerators hW`. -/
theorem isFiniteSemisimple_of_splitGenerators [Finite I] (hW : IsSplitGeneratorFamily W) :
    @IsFiniteSemisimpleCategory D _ (abelianOfSplitGenerators hW) := by
  let _ := abelianOfSplitGenerators hW
  let _ : ∀ i, Simple (W i) := simple_of_splitGenerators hW
  exact
    { exists_biproduct_simples := fun X ↦ by
        obtain ⟨ι, hι, c, ⟨e⟩⟩ := hW.gen X
        let _ := hι
        exact ⟨ι, hι, fun a ↦ W (c a), fun a ↦ simple_of_splitGenerators hW (c a),
          inferInstance, ⟨e⟩⟩ }

/-- Bijection `I ≃ SimpleClasses D` sending `i ↦ classOf (W i)`. -/
def simpleClassesEquivOfSplitGenerators [Finite I] (hW : IsSplitGeneratorFamily W) :
    I ≃ SimpleClasses D := by
  let _ := abelianOfSplitGenerators hW
  let _ : ∀ i, Simple (W i) := simple_of_splitGenerators hW
  refine Equiv.ofBijective (fun i ↦ SimpleClasses.classOf (W i)) ⟨?_, ?_⟩
  · intro i j hij
    rw [SimpleClasses.classOf_eq_iff_nonempty_iso] at hij
    obtain ⟨e⟩ := hij
    by_contra hne
    have h0 : e.hom = 0 := hW.hom_zero i j hne e.hom
    have h1 : 𝟙 (W i) = 0 := by rw [← e.hom_inv_id, h0, zero_comp]
    exact hW.id_ne_zero i h1
  · intro S
    obtain ⟨ι, hι, c, ⟨e⟩⟩ := hW.gen S.repr
    let _ := hι
    obtain ⟨a, ha⟩ : ∃ a : ι, biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : e.inv = 0 := biproduct.hom_ext' _ _ fun a ↦ by simpa using h a
      have h1 : 𝟙 S.repr = 0 := by rw [← e.hom_inv_id, h0, comp_zero]
      exact CategoryTheory.id_ne_zero S.repr h1
    have hiso : IsIso (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv) := isIso_of_hom_simple ha
    refine ⟨c a, ?_⟩
    rw [← SimpleClasses.classOf_repr S, SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨asIso (biproduct.ι (fun b ↦ W (c b)) a ≫ e.inv)⟩

@[simp] theorem simpleClassesEquivOfSplitGenerators_apply [Finite I]
    (hW : IsSplitGeneratorFamily W) (i : I) :
    simpleClassesEquivOfSplitGenerators hW i =
      @SimpleClasses.classOf D _ _ (W i) (simple_of_splitGenerators hW i) := rfl

/-- Multiplicity of `W k` in `X` equals `finrank ℂ (W k ⟶ X)`. -/
private theorem finrank_hom_eq_simpleMultiplicities [Finite I]
    (hW : IsSplitGeneratorFamily W) (k : I) (X : D) :
    let _ := abelianOfSplitGenerators hW
    let _ := isFiniteSemisimple_of_splitGenerators hW
    Module.finrank ℂ (W k ⟶ X) =
      simpleMultiplicities X (simpleClassesEquivOfSplitGenerators hW k) := by
  classical
  dsimp only
  let _ := abelianOfSplitGenerators hW
  let _ : ∀ i, Simple (W i) := simple_of_splitGenerators hW
  let _ := isFiniteSemisimple_of_splitGenerators hW
  let e := simpleClassesEquivOfSplitGenerators hW
  obtain ⟨ι, hι, c, ⟨iso⟩⟩ := hW.gen X
  let _ := hι
  let φ : (W k ⟶ X) ≃ₗ[ℂ] (∀ a : ι, W k ⟶ W (c a)) :=
    { toFun := fun f a ↦ f ≫ iso.hom ≫ biproduct.π (fun b ↦ W (c b)) a
      invFun := fun g ↦ biproduct.lift g ≫ iso.inv
      map_add' := fun _ _ ↦ by ext a; simp
      map_smul' := fun _ _ ↦ by ext a; simp
      left_inv := fun f ↦ by
        rw [← cancel_mono iso.hom]
        apply biproduct.hom_ext
        intro a; simp
      right_inv := fun g ↦ by ext a; simp }
  let _ : ∀ a : ι, FiniteDimensional ℂ (W k ⟶ W (c a)) := fun a ↦ hW.finDim_gen k (c a)
  rw [φ.finrank_eq, Module.finrank_pi_fintype,
    @simpleMultiplicities_apply_eq_card D _ _ _ ι _ (fun a ↦ W (c a))
      (fun a ↦ simple_of_splitGenerators hW (c a)) _ iso (e k),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hW.finrank_gen]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change k = c a ↔ e (c a) = e k
  rw [e.injective.eq_iff, eq_comm]

end SplitGenerators

/-! ### 4. Master Modular Realization Packager -/

/-- **Modular Realization Packager**: given a locally small `ℂ`-linear spherical braided category
`D : Type 1` generated under finite biproducts by a finite orthogonal Schur-like family `W : I → D`
matching the unit `i₀`, duality `dual`, positive quantum dimensions `qdim`, unit-norm ribbon twists
`twist`, and an orthogonal Hopf-link matrix `sMat`, builds a `ModularFusionRing I` with those exact
invariants together with its categorical modular realization `ExistsModularRealization M`. -/
theorem existsModularRealization_of_sphericalBraided
    (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D] [HasFiniteBiproducts D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]
    [RigidCategory D] [PivotalCategory D] [SphericalCategory D]
    {I : Type} [Fintype I] [DecidableEq I]
    (W : I → D) (hW : IsSplitGeneratorFamily W)
    (i₀ : I) (dual : I → I) (qdim : I → ℝ) (twist : I → ℂ) (sMat : Matrix I I ℂ)
    (h_unit : Nonempty (W i₀ ≅ 𝟙_ D))
    (h_dual : ∀ i, Nonempty (W (dual i) ≅ (W i)ᘁ))
    (h_qdim_pos : ∀ i, 0 < qdim i)
    (h_qdim : ∀ i, quantumDim (W i) = (qdim i : ℂ) • 𝟙 (𝟙_ D))
    (h_twist_norm : ∀ i, ‖twist i‖ = 1)
    (h_twist : ∀ i, (balancedOfBraidedPivotal D).twist.hom.app (W i) = twist i • 𝟙 (W i))
    (h_sMat : ∀ i j, hopfLink (W i) (W j) = sMat i j • 𝟙 (𝟙_ D))
    (h_sMat_orthog : ∀ i j,
      ∑ k : I, sMat i k * star (sMat j k) =
        if i = j then ((∑ m : I, qdim m ^ 2 : ℝ) : ℂ) else 0) :
    ∃ M : ModularFusionRing I,
      M.unit = i₀ ∧ M.dual = dual ∧ M.qdim = qdim ∧ M.twist = twist ∧ M.sMatrix = sMat ∧
      ExistsModularRealization M := by
  classical
  let _ : Abelian D := abelianOfSplitGenerators hW
  let _ : ∀ i, Simple (W i) := simple_of_splitGenerators hW
  let _ : IsFiniteSemisimpleCategory D := isFiniteSemisimple_of_splitGenerators hW
  let e : I ≃ SimpleClasses D := simpleClassesEquivOfSplitGenerators hW
  have he_repr (i : I) : Nonempty ((e i).repr ≅ W i) := by
    dsimp only [e]
    rw [simpleClassesEquivOfSplitGenerators_apply]
    exact ⟨SimpleClasses.classOfReprIso (W i)⟩
  obtain ⟨eUnit⟩ := h_unit
  let _ : Simple (𝟙_ D) := Simple.of_iso eUnit.symm
  have hfin_simple : ∀ (X : D) [Simple X], FiniteDimensional ℂ (X ⟶ X) := by
    intro X _
    let i := e.symm (SimpleClasses.classOf X)
    have hXi : Nonempty (X ≅ W i) := by
      have hcl : SimpleClasses.classOf X = SimpleClasses.classOf (W i) := by
        rw [← simpleClassesEquivOfSplitGenerators_apply hW i]
        exact (e.apply_symm_apply (SimpleClasses.classOf X)).symm
      exact (SimpleClasses.classOf_eq_iff_nonempty_iso X (W i)).mp hcl
    obtain ⟨iso⟩ := hXi
    let φ : (X ⟶ X) ≃ₗ[ℂ] (W i ⟶ W i) :=
      { toFun := fun f ↦ iso.inv ≫ f ≫ iso.hom
        invFun := fun g ↦ iso.hom ≫ g ≫ iso.inv
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
    let _ := hW.finDim_gen i i
    exact Module.Finite.equiv φ.symm
  let _ : FiniteDimensional ℂ (𝟙_ D ⟶ 𝟙_ D) := hfin_simple (𝟙_ D)
  let _ : BalancedCategory D := balancedOfBraidedPivotal D
  let _ : RibbonCategory D := ribbonCategory_of_sphericalCategory (hfin := hfin_simple) ℂ
  have hscalar_unit (c : ℂ) :
      endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (c • 𝟙 (𝟙_ D))) = c := by
    rw [endAlgEquivOfSimple_apply_eq_iff]
  have hunit_smul_inj {a b : ℂ} (h : a • 𝟙 (𝟙_ D) = b • 𝟙 (𝟙_ D)) : a = b := by
    have h1 := congrArg (fun f ↦ endAlgEquivOfSimple ℂ (𝟙_ D) (End.of f)) h
    simpa [hscalar_unit] using h1
  let fusion (i j k : I) : ℕ := simpleMultiplicities (W i ⊗ W j) (e k)
  have hW_iso_eq {i j : I} (iso : W i ≅ W j) : i = j := by
    have hcl : e i = e j := by
      dsimp only [e]
      rw [simpleClassesEquivOfSplitGenerators_apply, simpleClassesEquivOfSplitGenerators_apply]
      exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨iso⟩
    exact e.injective hcl
  have h_dual_unit : dual i₀ = i₀ := by
    obtain ⟨ed⟩ := h_dual i₀
    let iso : W (dual i₀) ≅ W i₀ :=
      ed ≪≫ (rightDualIso HasRightDual.exact
        (@exactPairingCongrLeft D _ _ _ _ _ exactPairingUnit eUnit)) ≪≫ eUnit.symm
    exact hW_iso_eq iso
  have h_dual_dual (i : I) : dual (dual i) = i := by
    obtain ⟨e1⟩ := h_dual i
    obtain ⟨e2⟩ := h_dual (dual i)
    let iso : W (dual (dual i)) ≅ W i :=
      e2 ≪≫ e1.rightAdjointMate.symm ≪≫ (pivotalIsoApp (W i)).symm
    exact hW_iso_eq iso
  have h_fusion_comm (i j k : I) : fusion i j k = fusion j i k :=
    congrArg (fun m ↦ m (e k)) (simpleMultiplicities_eq_of_iso (β_ (W i) (W j)))
  have h_fusion_unit_left (i j : I) : fusion i₀ i j = if i = j then 1 else 0 := by
    dsimp only [fusion]
    rw [simpleMultiplicities_eq_of_iso (tensorIso eUnit (Iso.refl (W i)) ≪≫ λ_ (W i)),
      simpleMultiplicities_simple]
    change (Finsupp.single (e i) 1) (e j) = _
    rw [Finsupp.single_apply]
    by_cases h : i = j <;> simp [h]
  have h_fusion_dual (i j : I) : fusion i j i₀ = if j = dual i then 1 else 0 := by
    obtain ⟨ed⟩ := h_dual i
    let e1 : (W i₀ ⟶ W i ⊗ W j) ≃ₗ[ℂ] (𝟙_ D ⟶ W i ⊗ W j) :=
      { toFun := fun f ↦ eUnit.inv ≫ f
        invFun := fun g ↦ eUnit.hom ≫ g
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
    let e2 : (𝟙_ D ⟶ W i ⊗ W j) ≃ₗ[ℂ] ((W i)ᘁ ⊗ 𝟙_ D ⟶ W j) :=
      { toFun := (tensorLeftHomEquiv (𝟙_ D) (W i) (W i)ᘁ (W j)).symm
        invFun := tensorLeftHomEquiv (𝟙_ D) (W i) (W i)ᘁ (W j)
        map_add' := fun _ _ ↦ by simp [tensorLeftHomEquiv]
        map_smul' := fun _ _ ↦ by simp [tensorLeftHomEquiv]
        left_inv := (tensorLeftHomEquiv (𝟙_ D) (W i) (W i)ᘁ (W j)).right_inv
        right_inv := (tensorLeftHomEquiv (𝟙_ D) (W i) (W i)ᘁ (W j)).left_inv }
    let e3 : ((W i)ᘁ ⊗ 𝟙_ D ⟶ W j) ≃ₗ[ℂ] (W (dual i) ⟶ W j) :=
      { toFun := fun f ↦ (ed.hom ≫ (ρ_ (W i)ᘁ).inv) ≫ f
        invFun := fun g ↦ ((ρ_ (W i)ᘁ).hom ≫ ed.inv) ≫ g
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun _ ↦ by simp [Category.assoc]
        right_inv := fun _ ↦ by simp [Category.assoc] }
    have hdim : fusion i j i₀ = Module.finrank ℂ (W (dual i) ⟶ W j) := by
      rw [← (e1.trans (e2.trans e3)).finrank_eq]
      exact (finrank_hom_eq_simpleMultiplicities hW i₀ (W i ⊗ W j)).symm
    rw [hdim, hW.finrank_gen (dual i) j]
    by_cases h : j = dual i <;> simp [h, eq_comm]
  have h_qdim_unit : qdim i₀ = 1 := by
    have h1 : (qdim i₀ : ℂ) • 𝟙 (𝟙_ D) = (1 : ℂ) • 𝟙 (𝟙_ D) := by
      rw [← h_qdim i₀, quantumDim_congr eUnit, quantumDim_unit, one_smul]
    exact Complex.ofReal_injective (hunit_smul_inj h1)
  have h_qdim_dual (i : I) : qdim (dual i) = qdim i := by
    obtain ⟨ed⟩ := h_dual i
    have h1 : (qdim (dual i) : ℂ) • 𝟙 (𝟙_ D) = (qdim i : ℂ) • 𝟙 (𝟙_ D) := by
      rw [← h_qdim (dual i), quantumDim_congr ed, quantumDim_rightDual, h_qdim i]
    exact Complex.ofReal_injective (hunit_smul_inj h1)
  have h_twist_conj {X Y : D} (iso : X ≅ Y) :
      iso.hom ≫ BalancedCategory.twist.hom.app Y ≫ iso.inv = BalancedCategory.twist.hom.app X := by
    have hnat := BalancedCategory.twist.hom.naturality iso.hom
    dsimp only [Functor.id_map, Functor.id_obj] at hnat
    rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h_twist_unit : twist i₀ = 1 := by
    have h1 : twist i₀ • 𝟙 (W i₀) = (1 : ℂ) • 𝟙 (W i₀) := by
      rw [← h_twist i₀, ← h_twist_conj eUnit, BalancedCategory.twist_hom_app_unit,
        Category.id_comp, Iso.hom_inv_id, one_smul]
    exact hW.smul_id_inj i₀ h1
  have h_twist_dual (i : I) : twist (dual i) = twist i := by
    obtain ⟨ed⟩ := h_dual i
    have hmate : (twist i • 𝟙 (W i))ᘁ = twist i • 𝟙 (W i)ᘁ := by
      apply ExactPairing.rightHom_ext (X := W i) (Y := (W i)ᘁ)
      rw [rightAdjointMate_comp_evaluation, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.smul_comp,
        id_whiskerRight, whiskerLeft_id, Category.id_comp]
    have h1 : twist (dual i) • 𝟙 (W (dual i)) = twist i • 𝟙 (W (dual i)) := by
      rw [← h_twist (dual i), ← h_twist_conj ed, RibbonCategory.twist_rightDual (W i),
        h_twist i, hmate, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
    exact hW.smul_id_inj (dual i) h1
  have h_sMat_symm (i j : I) : sMat i j = sMat j i := by
    apply hunit_smul_inj
    rw [← h_sMat i j, hopfLink_symm, h_sMat j i]
  have h_sMat_unit_left (i : I) : sMat i₀ i = (qdim i : ℂ) := by
    apply hunit_smul_inj
    rw [← h_sMat i₀ i, hopfLink_eq_of_iso eUnit (Iso.refl (W i)), hopfLink_unit_left, h_qdim i]
  have h_balancing (i j : I) :
      sMat i j =
        (twist i)⁻¹ * (twist j)⁻¹ * ∑ k : I, (fusion i j k : ℂ) * twist k * (qdim k : ℂ) := by
    have htw_t : BalancedCategory.twist.hom.app (W i ⊗ W j) =
        (twist i * twist j) • ((β_ (W i) (W j)).hom ≫ (β_ (W j) (W i)).hom) := by
      rw [BalancedCategory.twist_tensor (W i) (W j), h_twist i, h_twist j, tensorHom_def]
      dsimp only [Functor.id_obj]
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
        smul_smul, mul_comm]
    have hLHS : trace (BalancedCategory.twist.hom.app (W i ⊗ W j)) =
        (twist i * twist j * sMat i j) • 𝟙 (𝟙_ D) := by
      rw [htw_t, trace_smul, ← hopfLink_def, h_sMat i j, smul_smul]
    obtain ⟨ι, hι, c, ⟨iso⟩⟩ := hW.gen (W i ⊗ W j)
    let _ := hι
    have hRHS : trace (BalancedCategory.twist.hom.app (W i ⊗ W j)) =
        (∑ k : I, (fusion i j k : ℂ) * twist k * (qdim k : ℂ)) • 𝟙 (𝟙_ D) := by
      have htr_iso : trace (BalancedCategory.twist.hom.app (W i ⊗ W j)) =
          ∑ a : ι, trace (BalancedCategory.twist.hom.app (W (c a))) := by
        rw [← h_twist_conj iso]
        change trace (iso.symm.inv ≫ _ ≫ iso.symm.hom) = _
        rw [trace_conj iso.symm, trace_biproduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hna := BalancedCategory.twist.hom.naturality (biproduct.ι (fun b ↦ W (c b)) a)
        dsimp only [Functor.id_map, Functor.id_obj] at hna
        rw [← Category.assoc, hna, Category.assoc, biproduct.ι_π_self, Category.comp_id]
      rw [htr_iso]
      have hterm (a : ι) :
          trace (BalancedCategory.twist.hom.app (W (c a))) =
            (twist (c a) * (qdim (c a) : ℂ)) • 𝟙 (𝟙_ D) := by
        rw [h_twist (c a), trace_smul]
        dsimp only [Functor.id_obj]
        rw [trace_id (W (c a)), h_qdim (c a), smul_smul]
      simp_rw [hterm, ← Finset.sum_smul]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset I)) (g := c) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 2
      have hcard : (Finset.univ.filter (fun a ↦ c a = k)).card = fusion i j k := by
        dsimp only [fusion]
        rw [@simpleMultiplicities_apply_eq_card D _ _ _ ι _ (fun a ↦ W (c a))
            (fun a ↦ simple_of_splitGenerators hW (c a)) _ iso (e k),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change c a = k ↔ e (c a) = e k
        exact e.injective.eq_iff.symm
      rw [hcard]
    have heq : twist i * twist j * sMat i j =
        ∑ k : I, (fusion i j k : ℂ) * twist k * (qdim k : ℂ) :=
      hunit_smul_inj (hLHS.symm.trans hRHS)
    have hti : twist i ≠ 0 := norm_ne_zero_iff.mp (by rw [h_twist_norm i]; norm_num)
    have htj : twist j ≠ 0 := norm_ne_zero_iff.mp (by rw [h_twist_norm j]; norm_num)
    rw [← heq]
    field_simp [hti, htj]
  have h_verlinde (a b c : I) :
      (fusion a b c : ℂ) =
        ((∑ m : I, qdim m ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ x : I, sMat a x * sMat b x * star (sMat c x) / (qdim x : ℂ) := by
    have hchar (x : I) :
        ∑ k : I, (fusion a b k : ℂ) * sMat k x = sMat a x * sMat b x / (qdim x : ℂ) := by
      have hqx : (qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h_qdim_pos x).ne'
      obtain ⟨ca, hca⟩ := hW.end_span x (doubleBraidingPartialTrace (W a) (W x))
      obtain ⟨cb, hcb⟩ := hW.end_span x (doubleBraidingPartialTrace (W b) (W x))
      have hca_val : ca * (qdim x : ℂ) = sMat a x := by
        apply hunit_smul_inj
        rw [← h_sMat a x, ← trace_doubleBraidingPartialTrace (W a) (W x), hca, trace_smul,
          trace_id, h_qdim x, smul_smul]
      have hcb_val : cb * (qdim x : ℂ) = sMat b x := by
        apply hunit_smul_inj
        rw [← h_sMat b x, ← trace_doubleBraidingPartialTrace (W b) (W x), hcb, trace_smul,
          trace_id, h_qdim x, smul_smul]
      have hprod : hopfLink (W a ⊗ W b) (W x) = (cb * ca * (qdim x : ℂ)) • 𝟙 (𝟙_ D) := by
        rw [← trace_doubleBraidingPartialTrace (W a ⊗ W b) (W x),
          doubleBraidingPartialTrace_tensor_left (W a) (W b) (W x), hca, hcb,
          Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
          trace_smul, trace_id, h_qdim x, smul_smul]
      obtain ⟨ι, hι, f, ⟨iso⟩⟩ := hW.gen (W a ⊗ W b)
      let _ := hι
      have hsum_hopf : hopfLink (W a ⊗ W b) (W x) =
          (∑ k : I, (fusion a b k : ℂ) * sMat k x) • 𝟙 (𝟙_ D) := by
        rw [hopfLink_eq_of_iso iso (Iso.refl (W x)),
          hopfLink_biproduct_left (fun r ↦ W (f r)) (W x)]
        simp_rw [h_sMat, ← Finset.sum_smul]
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
          (t := (Finset.univ : Finset I)) (g := f) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]),
          Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun r ↦ f r = k)).card = fusion a b k := by
          dsimp only [fusion]
          rw [@simpleMultiplicities_apply_eq_card D _ _ _ ι _ (fun r ↦ W (f r))
              (fun r ↦ simple_of_splitGenerators hW (f r)) _ iso (e k),
            Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change f r = k ↔ e (f r) = e k
          exact e.injective.eq_iff.symm
        rw [hcard]
      have hval : ∑ k : I, (fusion a b k : ℂ) * sMat k x = cb * ca * (qdim x : ℂ) :=
        hunit_smul_inj (hsum_hopf.symm.trans hprod)
      rw [hval, eq_div_iff hqx, ← hca_val, ← hcb_val]
      ring
    have hD_ne : ((∑ m : I, qdim m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (h_qdim_pos m)) ⟨i₀, Finset.mem_univ _⟩).ne'
    have hsum :
        ∑ x : I, sMat a x * sMat b x * star (sMat c x) / (qdim x : ℂ) =
          (fusion a b c : ℂ) * ((∑ m : I, qdim m ^ 2 : ℝ) : ℂ) := by
      calc ∑ x : I, sMat a x * sMat b x * star (sMat c x) / (qdim x : ℂ)
          = ∑ x : I, (∑ k : I, (fusion a b k : ℂ) * sMat k x) * star (sMat c x) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [hchar x, mul_div_right_comm]
        _ = ∑ k : I, (fusion a b k : ℂ) * ∑ x : I, sMat k x * star (sMat c x) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
        _ = (fusion a b c : ℂ) * ((∑ m : I, qdim m ^ 2 : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single c]
            · rw [h_sMat_orthog c c]; simp
            · intro k _ hkc; rw [h_sMat_orthog k c]; simp [hkc]
            · intro hc; exact (hc (Finset.mem_univ _)).elim
    rw [hsum]
    field_simp [hD_ne]
  let M : ModularFusionRing I :=
    { unit := i₀
      dual := dual
      fusion := fusion
      qdim := qdim
      twist := twist
      sMatrix := sMat
      dual_unit := h_dual_unit
      dual_dual := h_dual_dual
      fusion_comm := h_fusion_comm
      fusion_unit_left := h_fusion_unit_left
      fusion_dual := h_fusion_dual
      qdim_pos := h_qdim_pos
      qdim_unit := h_qdim_unit
      qdim_dual := h_qdim_dual
      twist_unit := h_twist_unit
      twist_dual := h_twist_dual
      norm_twist := h_twist_norm
      sMatrix_symm := h_sMat_symm
      sMatrix_unit_left := h_sMat_unit_left
      sMatrix_orthog := h_sMat_orthog
      balancing := h_balancing
      verlinde := h_verlinde }
  refine ⟨M, rfl, rfl, rfl, rfl, rfl, D, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    e, ?_⟩
  refine ⟨?_, fun i j k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · change SimpleClasses.classOf (W i₀) = SimpleClasses.classOf (𝟙_ D)
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨eUnit⟩
  · obtain ⟨ei⟩ := he_repr i
    obtain ⟨ej⟩ := he_repr j
    exact congrArg (fun m ↦ m (e k)) (simpleMultiplicities_eq_of_iso (tensorIso ei ej))
  · obtain ⟨ei⟩ := he_repr i
    rw [quantumDim_congr ei, h_qdim i, hscalar_unit]
  · obtain ⟨ei⟩ := he_repr i
    rw [← h_twist_conj ei, h_twist i, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      Iso.hom_inv_id]
  · obtain ⟨ei⟩ := he_repr i
    obtain ⟨ej⟩ := he_repr j
    rw [hopfLink_eq_of_iso ei ej, h_sMat i j, hscalar_unit]

end CategoryTheory
