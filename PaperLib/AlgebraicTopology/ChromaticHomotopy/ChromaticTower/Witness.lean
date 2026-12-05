module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticTower.Fracture
public import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# Coordinate-Split Product Localizations and Chromatic Fracture Witnesses

Coordinate-split triangulated Bousfield localizations on binary and triple products of
pretriangulated categories together with concrete `[Nontrivial]` positive and negative witnesses on
products of `PeriodicVectorCat ℚ`:
1. Binary coordinate-projection localization `prodFstLocalization` killing `prodFstZeroIdeal`,
   positive smashing instance `instIsSmashingProdFstLocalization` under componentwise monoidal
   structures, and negative smashing witness `not_isSmashing_prodFstLocalization_coprod` under
   `monoidalOfHasFiniteCoproducts`.
2. Triple coordinate-projection ideals (`tripleZeroIdealZero`, `tripleZeroIdealAux`,
   `tripleZeroIdealOne`) and localizations (`tripleLocalizationZero`, `tripleLocalizationOne`,
   `tripleLocalizationAux`) satisfying the chromatic fracture intersection and orthogonality
   hypotheses, with vanishing compositions and explicit monochromatic layer computation.
3. Concrete `[Nontrivial]` non-vanishing (`periodicTripleMonochromatic_not_isZero`) and vanishing
   (`periodicTripleMonochromatic_isZero`) witnesses on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ ×
   PeriodicVectorCat ℚ`.

## Main declarations

- `CategoryTheory.prod_triangle_distinguished`, `CategoryTheory.prodFstZeroIdeal`,
  `CategoryTheory.prodFstLocalization`, `CategoryTheory.instIsSmashingProdFstLocalization`,
  `CategoryTheory.not_isSmashing_prodFstLocalization_coprod`.
- `CategoryTheory.tripleZeroIdealZero`, `CategoryTheory.tripleZeroIdealAux`,
  `CategoryTheory.tripleZeroIdealOne`, `CategoryTheory.tripleZeroIdealOne_eq_inf`,
  `CategoryTheory.tripleZeroIdealOne_le_zero`,
  `CategoryTheory.tripleZeroIdealZero_rightOrthogonal_le_aux`.
- `CategoryTheory.tripleLocalizationZero`, `CategoryTheory.tripleLocalizationOne`,
  `CategoryTheory.tripleLocalizationAux`, `CategoryTheory.isZero_tripleAux_tripleZero`,
  `CategoryTheory.isZero_tripleZero_tripleAux`, `CategoryTheory.tripleMonochromatic_obj`,
  `CategoryTheory.not_isZero_tripleMonochromatic_of_not_isZero`,
  `CategoryTheory.periodicTripleMonochromatic_not_isZero`,
  `CategoryTheory.periodicTripleMonochromatic_isZero`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits MonoidalCategory Pretriangulated Triangulated ZeroObject
universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Coordinate-Split Product Localizations and Concrete Non-Vacuity Witnesses -/

section ProductLocalizations
/-- Componentwise distinguished triangles in `C₁` and `C₂` assemble into a distinguished triangle
in the product pretriangulated category `C₁ × C₂`. -/
lemma prod_triangle_distinguished
    {C₁ : Type u₁} [Category.{v₁} C₁] [HasZeroObject C₁] [Preadditive C₁] [HasShift C₁ ℤ]
    [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroObject C₂] [Preadditive C₂] [HasShift C₂ ℤ]
    [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C₂]
    {A₁ B₁ D₁ : C₁} {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ D₁} {h₁ : D₁ ⟶ A₁⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk f₁ g₁ h₁ ∈ distTriang C₁)
    {A₂ B₂ D₂ : C₂} {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ D₂} {h₂ : D₂ ⟶ A₂⟦(1 : ℤ)⟧}
    (hT₂ : Triangle.mk f₂ g₂ h₂ ∈ distTriang C₂) :
    Triangle.mk ((f₁, f₂) : (A₁, A₂) ⟶ (B₁, B₂)) ((g₁, g₂) : (B₁, B₂) ⟶ (D₁, D₂))
      ((h₁, h₂) : (D₁, D₂) ⟶ ((A₁, A₂) : C₁ × C₂)⟦(1 : ℤ)⟧) ∈ distTriang (C₁ × C₂) :=
  ⟨isomorphic_distinguished _ hT₁ _
      (Triangle.isoMk _ _ (Iso.refl A₁) (Iso.refl B₁) (Iso.refl D₁) (by simp) (by simp) (by simp)),
    isomorphic_distinguished _ hT₂ _
      (Triangle.isoMk _ _ (Iso.refl A₂) (Iso.refl B₂) (Iso.refl D₂) (by simp) (by simp) (by simp))⟩

section BinaryProduct
variable (C₁ : Type u₁) [Category.{v₁} C₁] [HasZeroObject C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  (C₂ : Type u₂) [Category.{v₂} C₂] [HasZeroObject C₂] [Preadditive C₂] [HasShift C₂ ℤ]
  [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C₂]
/-- Thick triangulated subcategory `{(X₁, X₂) | IsZero X₁}` of `C₁ × C₂`. -/
abbrev prodFstZeroIdeal : ObjectProperty (C₁ × C₂) :=
  ObjectProperty.inverseImage (IsZero (C := C₁)) (CategoryTheory.Prod.fst C₁ C₂)

/-- Coordinate-projection Bousfield localization on `C₁ × C₂` killing `prodFstZeroIdeal C₁ C₂`. -/
noncomputable def prodFstLocalization : BousfieldLocalization (prodFstZeroIdeal C₁ C₂) where
  coloc := { obj := fun X ↦ ((0 : C₁), X.2), map := fun f ↦ ((0 : (0 : C₁) ⟶ (0 : C₁)), f.2) }
  loc := { obj := fun X ↦ (X.1, (0 : C₂)), map := fun f ↦ (f.1, (0 : (0 : C₂) ⟶ (0 : C₂))) }
  ε := { app := fun X ↦ ((0 : (0 : C₁) ⟶ X.1), 𝟙 X.2)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (by simp) }
  η := { app := fun X ↦ (𝟙 X.1, (0 : X.2 ⟶ (0 : C₂)))
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (by simp) }
  δ := { app := fun X ↦ ((0 : X.1 ⟶ (0 : C₁)⟦(1 : ℤ)⟧), (0 : (0 : C₂) ⟶ X.2⟦(1 : ℤ)⟧))
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (by simp) }
  distinguished X :=
    prod_triangle_distinguished (contractible_distinguished₁ X.1) (contractible_distinguished X.2)
  coloc_mem _ := isZero_zero C₁
  loc_mem _ _ _ hY := Prod.hom_ext (hY.eq_of_src _ _) ((isZero_zero C₂).eq_of_tgt _ _)

/-- The colocalization of `X` under `prodFstLocalization C₁ C₂` is `(0, X.2)`. -/
@[simp, grind =] lemma prodFstLocalization_coloc_obj (X : C₁ × C₂) :
    (prodFstLocalization C₁ C₂).coloc.obj X = ((0 : C₁), X.2) := rfl

/-- The localization of `X` under `prodFstLocalization C₁ C₂` is `(X.1, 0)`. -/
@[simp, grind =] lemma prodFstLocalization_loc_obj (X : C₁ × C₂) :
    (prodFstLocalization C₁ C₂).loc.obj X = (X.1, (0 : C₂)) := rfl

/-- Positive smashing witness: in a product of monoidal pretriangulated categories with preadditive
tensoring, `prodFstLocalization C₁ C₂` is smashing. -/
instance instIsSmashingProdFstLocalization
    [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalPreadditive C₂] :
    (prodFstLocalization C₁ C₂).IsSmashing where
  rightOrthogonal_tensor_loc_unit X _ _ hY :=
    Prod.hom_ext (hY.eq_of_src _ _) ((isZero_tensorRight (isZero_zero C₂) X.2).eq_of_tgt _ _)

/-- Negative smashing witness on `[Nontrivial]` `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`:
under the cocartesian monoidal structure `monoidalOfHasFiniteCoproducts`, `prodFstLocalization` is
not smashing because `prodFstZeroIdeal` is not closed under coproducts with `(0, 𝟙_)`. -/
theorem not_isSmashing_prodFstLocalization_coprod :
    ¬ @BousfieldLocalization.IsSmashing _ _ _ _ _ _ _ _
      (monoidalOfHasFiniteCoproducts (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
      (prodFstLocalization (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)) := by
  let mc : MonoidalCategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) :=
    monoidalOfHasFiniteCoproducts (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
  intro hsm
  let Y : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ :=
    ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))
  have hY : prodFstZeroIdeal (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ) Y :=
    isZero_zero (PeriodicVectorCat ℚ)
  let Z := (prodFstLocalization (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)).loc.obj
    (⊥_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
  have hZ : IsZero Z := by
    have hinit : IsZero (⊥_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) :=
      IsZero.of_iso (isZero_zero _)
        (Limits.initialIsInitial.uniqueUpToIso (isZero_zero _).isInitial)
    have hZ1 : IsZero (⊥_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)).1 :=
      (CategoryTheory.Prod.fst _ _).map_isZero hinit
    rw [IsZero.iff_id_eq_zero]
    exact Prod.hom_ext (hZ1.eq_of_src _ _) ((isZero_zero _).eq_of_src _ _)
  let ιY : Y ⟶ Limits.coprod Z Y := Limits.coprod.inr
  have horth : (prodFstZeroIdeal (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)).rightOrthogonal
      (Limits.coprod Z Y) :=
    @BousfieldLocalization.prop_rightOrthogonal_tensor_loc_unit _ _ _ _ _ _ _ _ mc
      (prodFstLocalization (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)) hsm Y
  have hι0 : ιY = 0 := horth ιY hY
  have hid0 : 𝟙 Y = 0 := by
    calc 𝟙 Y = ιY ≫ Limits.coprod.desc (hZ.to_ Y) (𝟙 Y) := (Limits.coprod.inr_desc _ _).symm
      _ = 0 ≫ Limits.coprod.desc (hZ.to_ Y) (𝟙 Y) := by rw [hι0]
      _ = 0 := zero_comp
  exact PeriodicVectorCat.not_isZero_unit ℚ
    ((CategoryTheory.Prod.snd _ _).map_isZero ((IsZero.iff_id_eq_zero Y).mpr hid0))
end BinaryProduct

section TripleProductIdeals
variable (K₁ : Type u₁) [Category.{v₁} K₁]
  (K₂ : Type u₂) [Category.{v₂} K₂]
  (K₃ : Type u₃) [Category.{v₃} K₃]
/-- $\mathcal{P}_0 = \{(0, Y_2, Y_3) \mid Y_2 \in K_2, Y_3 \in K_3\}$ on
$K_1 \times K_2 \times K_3$. -/
abbrev tripleZeroIdealZero : ObjectProperty (K₁ × K₂ × K₃) :=
  ObjectProperty.inverseImage (IsZero (C := K₁)) (CategoryTheory.Prod.fst K₁ (K₂ × K₃))

/-- $\mathcal{K}_1' = \{(Y_1, 0, Y_3) \mid Y_1 \in K_1, Y_3 \in K_3\}$ on
$K_1 \times K_2 \times K_3$. -/
abbrev tripleZeroIdealAux : ObjectProperty (K₁ × K₂ × K₃) :=
  ObjectProperty.inverseImage
    (ObjectProperty.inverseImage (IsZero (C := K₂)) (CategoryTheory.Prod.fst K₂ K₃))
    (CategoryTheory.Prod.snd K₁ (K₂ × K₃))

/-- $\mathcal{P}_1 = \{(0, 0, Y_3) \mid Y_3 \in K_3\}$ on $K_1 \times K_2 \times K_3$. -/
abbrev tripleZeroIdealOne : ObjectProperty (K₁ × K₂ × K₃) :=
  tripleZeroIdealZero K₁ K₂ K₃ ⊓ tripleZeroIdealAux K₁ K₂ K₃

/-- Exact intersection identity $\mathcal{P}_1 = \mathcal{P}_0 \cap \mathcal{K}_1'$. -/
theorem tripleZeroIdealOne_eq_inf :
    tripleZeroIdealOne K₁ K₂ K₃ =
      tripleZeroIdealZero K₁ K₂ K₃ ⊓ tripleZeroIdealAux K₁ K₂ K₃ := rfl

/-- Inclusion $\mathcal{P}_1 \subseteq \mathcal{P}_0$ on $K_1 \times K_2 \times K_3$. -/
theorem tripleZeroIdealOne_le_zero :
    tripleZeroIdealOne K₁ K₂ K₃ ≤ tripleZeroIdealZero K₁ K₂ K₃ := inf_le_left

/-- Chromatic fracture orthogonality hypothesis $\mathcal{P}_0^{\perp} \subseteq \mathcal{K}_1'$. -/
theorem tripleZeroIdealZero_rightOrthogonal_le_aux
    [HasZeroMorphisms K₁] [HasZeroMorphisms K₂] [HasZeroMorphisms K₃]
    [HasZeroObject K₁] [HasZeroObject K₃] :
    (tripleZeroIdealZero K₁ K₂ K₃).rightOrthogonal ≤ tripleZeroIdealAux K₁ K₂ K₃ := by
  intro X hX
  let Y : K₁ × K₂ × K₃ := ((0 : K₁), X.2.1, (0 : K₃))
  let f : Y ⟶ X := ((0 : (0 : K₁) ⟶ X.1), 𝟙 X.2.1, (0 : (0 : K₃) ⟶ X.2.2))
  exact (IsZero.iff_id_eq_zero X.2.1).mpr (congrArg (fun g : Y ⟶ X ↦ g.2.1) (hX f (isZero_zero K₁)))
end TripleProductIdeals

section TripleProductLocalizations
variable (K₁ : Type u₁) [Category.{v₁} K₁] [HasZeroObject K₁] [Preadditive K₁] [HasShift K₁ ℤ]
  [∀ n : ℤ, (shiftFunctor K₁ n).Additive] [Pretriangulated K₁]
  (K₂ : Type u₂) [Category.{v₂} K₂] [HasZeroObject K₂] [Preadditive K₂] [HasShift K₂ ℤ]
  [∀ n : ℤ, (shiftFunctor K₂ n).Additive] [Pretriangulated K₂]
  (K₃ : Type u₃) [Category.{v₃} K₃] [HasZeroObject K₃] [Preadditive K₃] [HasShift K₃ ℤ]
  [∀ n : ℤ, (shiftFunctor K₃ n).Additive] [Pretriangulated K₃]
/-- Coordinate-projection Bousfield localization $L_0(X_1, X_2, X_3) = (X_1, 0, 0)$. -/
@[simps coloc_obj loc_obj]
noncomputable def tripleLocalizationZero :
    BousfieldLocalization (tripleZeroIdealZero K₁ K₂ K₃) where
  coloc := { obj := fun X ↦ ((0 : K₁), X.2.1, X.2.2), map := fun f ↦ (0, f.2.1, f.2.2) }
  loc := { obj := fun X ↦ (X.1, (0 : K₂), (0 : K₃)), map := fun f ↦ (f.1, 0, 0) }
  ε := { app := fun X ↦ (0, 𝟙 X.2.1, 𝟙 X.2.2)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  η := { app := fun X ↦ (𝟙 X.1, 0, 0)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  δ := { app := fun _ ↦ (0, 0, 0)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  distinguished X := prod_triangle_distinguished (contractible_distinguished₁ X.1)
    (prod_triangle_distinguished (contractible_distinguished X.2.1)
      (contractible_distinguished X.2.2))
  coloc_mem _ := isZero_zero K₁
  loc_mem _ _ _ hY := Prod.hom_ext (hY.eq_of_src _ _)
    (Prod.hom_ext ((isZero_zero K₂).eq_of_tgt _ _) ((isZero_zero K₃).eq_of_tgt _ _))

/-- Coordinate-projection Bousfield localization $L_1(X_1, X_2, X_3) = (X_1, X_2, 0)$. -/
@[simps coloc_obj loc_obj]
noncomputable def tripleLocalizationOne :
    BousfieldLocalization (tripleZeroIdealOne K₁ K₂ K₃) where
  coloc := { obj := fun X ↦ ((0 : K₁), (0 : K₂), X.2.2), map := fun f ↦ (0, 0, f.2.2) }
  loc := { obj := fun X ↦ (X.1, X.2.1, (0 : K₃)), map := fun f ↦ (f.1, f.2.1, 0) }
  ε := { app := fun X ↦ (0, 0, 𝟙 X.2.2)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  η := { app := fun X ↦ (𝟙 X.1, 𝟙 X.2.1, 0)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  δ := { app := fun _ ↦ (0, 0, 0)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  distinguished X := prod_triangle_distinguished (contractible_distinguished₁ X.1)
    (prod_triangle_distinguished (contractible_distinguished₁ X.2.1)
      (contractible_distinguished X.2.2))
  coloc_mem _ := ⟨isZero_zero K₁, isZero_zero K₂⟩
  loc_mem _ _ _ hY := Prod.hom_ext (hY.1.eq_of_src _ _)
    (Prod.hom_ext (hY.2.eq_of_src _ _) ((isZero_zero K₃).eq_of_tgt _ _))

/-- Coordinate-projection localization $L_{\mathcal{K}_1'}(X_1, X_2, X_3) = (0, X_2, 0)$. -/
@[simps coloc_obj loc_obj]
noncomputable def tripleLocalizationAux :
    BousfieldLocalization (tripleZeroIdealAux K₁ K₂ K₃) where
  coloc := { obj := fun X ↦ (X.1, (0 : K₂), X.2.2), map := fun f ↦ (f.1, 0, f.2.2) }
  loc := { obj := fun X ↦ ((0 : K₁), X.2.1, (0 : K₃)), map := fun f ↦ (0, f.2.1, 0) }
  ε := { app := fun X ↦ (𝟙 X.1, 0, 𝟙 X.2.2)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  η := { app := fun X ↦ (0, 𝟙 X.2.1, 0)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  δ := { app := fun _ ↦ (0, 0, 0)
         naturality := fun _ _ _ ↦ Prod.hom_ext (by simp) (Prod.hom_ext (by simp) (by simp)) }
  distinguished X := prod_triangle_distinguished (contractible_distinguished X.1)
    (prod_triangle_distinguished (contractible_distinguished₁ X.2.1)
      (contractible_distinguished X.2.2))
  coloc_mem _ := isZero_zero K₂
  loc_mem _ _ _ hY := Prod.hom_ext ((isZero_zero K₁).eq_of_tgt _ _)
    (Prod.hom_ext (hY.eq_of_src _ _) ((isZero_zero K₃).eq_of_tgt _ _))

/-- Vanishing $L_{\mathcal{K}_1'}(L_0 X) \simeq 0$ on $K_1 \times K_2 \times K_3$. -/
theorem isZero_tripleAux_tripleZero (X : K₁ × K₂ × K₃) :
    IsZero ((tripleLocalizationAux K₁ K₂ K₃).loc.obj
      ((tripleLocalizationZero K₁ K₂ K₃).loc.obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  exact Prod.hom_ext ((isZero_zero K₁).eq_of_src _ _)
    (Prod.hom_ext ((isZero_zero K₂).eq_of_src _ _) ((isZero_zero K₃).eq_of_src _ _))

/-- Vanishing $L_0(L_{\mathcal{K}_1'} X) \simeq 0$ on $K_1 \times K_2 \times K_3$. -/
theorem isZero_tripleZero_tripleAux (X : K₁ × K₂ × K₃) :
    IsZero ((tripleLocalizationZero K₁ K₂ K₃).loc.obj
      ((tripleLocalizationAux K₁ K₂ K₃).loc.obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  exact Prod.hom_ext ((isZero_zero K₁).eq_of_src _ _)
    (Prod.hom_ext ((isZero_zero K₂).eq_of_src _ _) ((isZero_zero K₃).eq_of_src _ _))

/-- Explicit computation $M_1(X_1, X_2, X_3) = C_0(L_1(X_1, X_2, X_3)) = (0, X_2, 0)$. -/
theorem tripleMonochromatic_obj (X : K₁ × K₂ × K₃) :
    (BousfieldLocalization.monochromaticFunctor
      (tripleLocalizationOne K₁ K₂ K₃) (tripleLocalizationZero K₁ K₂ K₃)).obj X =
      ((0 : K₁), X.2.1, (0 : K₃)) := rfl

/-- Whenever `¬ IsZero X.2.1`, $M_1(X_1, X_2, X_3) = (0, X_2, 0)$ is nonzero. -/
theorem not_isZero_tripleMonochromatic_of_not_isZero {X : K₁ × K₂ × K₃} (hX₂ : ¬ IsZero X.2.1) :
    ¬ IsZero ((BousfieldLocalization.monochromaticFunctor
      (tripleLocalizationOne K₁ K₂ K₃) (tripleLocalizationZero K₁ K₂ K₃)).obj X) := by
  intro h0
  have hid : 𝟙 (((0 : K₁), X.2.1, (0 : K₃)) : K₁ × K₂ × K₃) = 0 := h0.eq_of_src _ _
  exact hX₂ ((IsZero.iff_id_eq_zero X.2.1).mpr
    (congrArg (fun g : ((0 : K₁), X.2.1, (0 : K₃)) ⟶ ((0 : K₁), X.2.1, (0 : K₃)) ↦ g.2.1) hid))
end TripleProductLocalizations

section PeriodicWitnesses
/-- Concrete `[Nontrivial]` positive witness on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ ×
PeriodicVectorCat ℚ`: the monochromatic layer of `(0, 𝟙_, 0)` is nonzero. -/
theorem periodicTripleMonochromatic_not_isZero :
    ¬ IsZero ((BousfieldLocalization.monochromaticFunctor
      (tripleLocalizationOne (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ))
      (tripleLocalizationZero (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
        (PeriodicVectorCat ℚ))).obj
      ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ))) :=
  not_isZero_tripleMonochromatic_of_not_isZero _ _ _ (PeriodicVectorCat.not_isZero_unit ℚ)

/-- Concrete `[Nontrivial]` negative/vanishing witness on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ
× PeriodicVectorCat ℚ`: `(𝟙_, 0, 𝟙_)` is nonzero while its monochromatic layer is zero. -/
theorem periodicTripleMonochromatic_isZero :
    let W : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ × PeriodicVectorCat ℚ :=
      (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))
    ¬ IsZero W ∧
      IsZero ((BousfieldLocalization.monochromaticFunctor
        (tripleLocalizationOne (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ))
        (tripleLocalizationZero (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
          (PeriodicVectorCat ℚ))).obj W) := by
  refine ⟨fun hW ↦ PeriodicVectorCat.not_isZero_unit ℚ
    ((CategoryTheory.Prod.fst _ _).map_isZero hW), ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact Prod.hom_ext ((isZero_zero _).eq_of_src _ _)
    (Prod.hom_ext ((isZero_zero _).eq_of_src _ _) ((isZero_zero _).eq_of_src _ _))
end PeriodicWitnesses
end ProductLocalizations
end CategoryTheory
