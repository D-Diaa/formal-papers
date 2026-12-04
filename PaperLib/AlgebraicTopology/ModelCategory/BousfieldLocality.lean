module

public import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Saturation

/-!
# Homotopy-Category Bousfield Locality and Colocality in Model Categories

This module develops the theory of homotopy-category (`Ho(C)` / `π₀`-level) left `S`-local objects
and `S`-local equivalences together with the dual theory of homotopy-category right `S`-colocal
objects and `S`-colocal equivalences in a Quillen model category `C` with respect to an arbitrary
class of morphisms `S : MorphismProperty C`: localization independence, right-homotopy-class
characterization, weak-equivalence invariance, fibrant/cofibrant testing reductions,
two-out-of-three and retract closure, and the homotopy-category Bousfield--Whitehead theorems.

Note that `IsBousfieldLocalObject`, `IsBousfieldLocalEquivalence`,
`IsRightBousfieldColocalObject`, and `IsRightBousfieldColocalEquivalence` test bijectivity on
`Hom_{Ho(C)}` (orthogonality in the homotopy category, i.e., `π₀`-level locality) rather than
weak equivalence of full homotopy function complexes `Map^h`. In a general model category, this
notion is strictly coarser than Hirschhorn's derived-mapping-space Bousfield locality (for
example, in `Top` with `S = {S¹ → *}`, `K(ℤ, 2)` is homotopy-category `S`-local while `S² → *`
is not a homotopy-category `S`-local equivalence).

All results are proved under standard Lean axioms.

## Main declarations

- `HomotopicalAlgebra.IsBousfieldLocalObject`, `HomotopicalAlgebra.isBousfieldLocalObject_iff`,
  `HomotopicalAlgebra.IsBousfieldLocalEquivalence`,
  `HomotopicalAlgebra.isBousfieldLocalEquivalence_iff`.
- `HomotopicalAlgebra.isBousfieldLocalObject_iff_of_isLocalization`,
  `HomotopicalAlgebra.isBousfieldLocalObject_iff_rightHomotopyClass`,
  `HomotopicalAlgebra.isBousfieldLocalObject_iff_of_weakEquivalence`,
  `HomotopicalAlgebra.isBousfieldLocalObject_of_weakEquivalence`,
  `HomotopicalAlgebra.isBousfieldLocalEquivalence_iff_fibrant`.
- `HomotopicalAlgebra.weakEquivalences_le_isBousfieldLocalEquivalence`,
  `HomotopicalAlgebra.le_isBousfieldLocalEquivalence`,
  `HomotopicalAlgebra.instHasTwoOutOfThreePropertyIsBousfieldLocalEquivalence`,
  `HomotopicalAlgebra.isBousfieldLocalEquivalence_of_retract`,
  `HomotopicalAlgebra.isWeakEquivalence_of_isBousfieldLocalEquivalence_of_isLocalObject`.
- `HomotopicalAlgebra.IsRightBousfieldColocalObject`,
  `HomotopicalAlgebra.isRightBousfieldColocalObject_iff`,
  `HomotopicalAlgebra.IsRightBousfieldColocalEquivalence`,
  `HomotopicalAlgebra.isRightBousfieldColocalEquivalence_iff`,
  `HomotopicalAlgebra.isRightBousfieldColocalEquivalence_iff_cofibrant`,
  `HomotopicalAlgebra.isWeakEquivalence_of_isRightBousfieldColocalEquivalence_of_isColocalObject`.
-/

public section

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Category Limits MorphismProperty

namespace HomotopicalAlgebra

/-! ### Private Auxiliary Lemmas on Precomposition, Postcomposition, and Localizations -/

section Aux

variable {C : Type u} [Category.{v} C]

private lemma bijective_precomp_iff_of_equiv {α β α' β' : Type*}
    (e₁ : α ≃ α') (e₂ : β ≃ β') (φ : α → β) (φ' : α' → β')
    (hcomm : ∀ x, e₂ (φ x) = φ' (e₁ x)) :
    Function.Bijective φ ↔ Function.Bijective φ' := by
  have h : (e₂ ∘ φ) = (φ' ∘ e₁) := funext hcomm
  rw [← e₂.bijective.of_comp_iff' φ, h, e₁.bijective.of_comp_iff φ']

private lemma bijective_precomp_map_iff_of_isLocalization
    {W : MorphismProperty C}
    {H₁ : Type u₁} [Category.{v₁} H₁] (L₁ : C ⥤ H₁) [Functor.IsLocalization L₁ W]
    {H₂ : Type u₂} [Category.{v₂} H₂] (L₂ : C ⥤ H₂) [Functor.IsLocalization L₂ W]
    {A B : C} (f : A ⟶ B) (X : C) :
    Function.Bijective (fun (g : L₁.obj B ⟶ L₁.obj X) ↦ L₁.map f ≫ g) ↔
      Function.Bijective (fun (g : L₂.obj B ⟶ L₂.obj X) ↦ L₂.map f ≫ g) := by
  let E : H₁ ≌ H₂ := Localization.uniq L₁ L₂ W
  let e : L₁ ⋙ E.functor ≅ L₂ := Localization.compUniqFunctor L₁ L₂ W
  let eB : (L₁.obj B ⟶ L₁.obj X) ≃ (L₂.obj B ⟶ L₂.obj X) :=
    E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (e.app B) (e.app X))
  let eA : (L₁.obj A ⟶ L₁.obj X) ≃ (L₂.obj A ⟶ L₂.obj X) :=
    E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (e.app A) (e.app X))
  refine bijective_precomp_iff_of_equiv eB eA _ _ fun g ↦ ?_
  change (e.app A).inv ≫ E.functor.map (L₁.map f ≫ g) ≫ (e.app X).hom =
    L₂.map f ≫ (e.app B).inv ≫ E.functor.map g ≫ (e.app X).hom
  have hnat : E.functor.map (L₁.map f) ≫ (e.app B).hom = (e.app A).hom ≫ L₂.map f :=
    e.hom.naturality f
  have hnat' : (e.app A).inv ≫ E.functor.map (L₁.map f) = L₂.map f ≫ (e.app B).inv := by
    rw [Iso.inv_comp_eq, ← assoc, ← hnat, assoc, Iso.hom_inv_id, comp_id]
  rw [E.functor.map_comp, ← assoc, ← assoc, hnat', assoc, assoc]

private lemma bijective_postcomp_map_iff_of_isLocalization
    {W : MorphismProperty C}
    {H₁ : Type u₁} [Category.{v₁} H₁] (L₁ : C ⥤ H₁) [Functor.IsLocalization L₁ W]
    {H₂ : Type u₂} [Category.{v₂} H₂] (L₂ : C ⥤ H₂) [Functor.IsLocalization L₂ W]
    {A B : C} (f : A ⟶ B) (X : C) :
    Function.Bijective (fun (g : L₁.obj X ⟶ L₁.obj A) ↦ g ≫ L₁.map f) ↔
      Function.Bijective (fun (g : L₂.obj X ⟶ L₂.obj A) ↦ g ≫ L₂.map f) := by
  let E : H₁ ≌ H₂ := Localization.uniq L₁ L₂ W
  let e : L₁ ⋙ E.functor ≅ L₂ := Localization.compUniqFunctor L₁ L₂ W
  let eA : (L₁.obj X ⟶ L₁.obj A) ≃ (L₂.obj X ⟶ L₂.obj A) :=
    E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (e.app X) (e.app A))
  let eB : (L₁.obj X ⟶ L₁.obj B) ≃ (L₂.obj X ⟶ L₂.obj B) :=
    E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (e.app X) (e.app B))
  refine bijective_precomp_iff_of_equiv eA eB _ _ fun g ↦ ?_
  change (e.app X).inv ≫ E.functor.map (g ≫ L₁.map f) ≫ (e.app B).hom =
    ((e.app X).inv ≫ E.functor.map g ≫ (e.app A).hom) ≫ L₂.map f
  have hnat : E.functor.map (L₁.map f) ≫ (e.app B).hom = (e.app A).hom ≫ L₂.map f :=
    e.hom.naturality f
  rw [E.functor.map_comp, assoc, assoc, hnat]; simp only [assoc]

private lemma bijective_precomp_of_iso {H : Type u₁} [Category.{v₁} H]
    {A B Z : H} (f : A ⟶ B) [IsIso f] :
    Function.Bijective (fun (g : B ⟶ Z) ↦ f ≫ g) := by
  have h : (fun (g : B ⟶ Z) ↦ f ≫ g) = ((asIso f).homCongr (Iso.refl Z)).symm := by
    funext g; simp [Iso.homCongr]
  rw [h]
  exact ((asIso f).homCongr (Iso.refl Z)).symm.bijective

private lemma bijective_postcomp_of_iso {H : Type u₁} [Category.{v₁} H]
    {A B W : H} (f : A ⟶ B) [IsIso f] :
    Function.Bijective (fun (g : W ⟶ A) ↦ g ≫ f) := by
  have h : (fun (g : W ⟶ A) ↦ g ≫ f) = ((Iso.refl W).homCongr (asIso f)) := by
    funext g; simp [Iso.homCongr]
  rw [h]
  exact ((Iso.refl W).homCongr (asIso f)).bijective

private lemma bijective_precomp_target_iso_iff {H : Type u₁} [Category.{v₁} H]
    {A B X Y : H} (f : A ⟶ B) (w : X ⟶ Y) [IsIso w] :
    Function.Bijective (fun (g : B ⟶ X) ↦ f ≫ g) ↔
      Function.Bijective (fun (g : B ⟶ Y) ↦ f ≫ g) := by
  let eB : (B ⟶ X) ≃ (B ⟶ Y) := Iso.homCongr (Iso.refl B) (asIso w)
  let eA : (A ⟶ X) ≃ (A ⟶ Y) := Iso.homCongr (Iso.refl A) (asIso w)
  exact bijective_precomp_iff_of_equiv eB eA _ _ fun g ↦ by
    dsimp [eB, eA, Iso.homCongr]; simp

private lemma bijective_postcomp_source_iso_iff {H : Type u₁} [Category.{v₁} H]
    {A B X Y : H} (f : A ⟶ B) (w : X ⟶ Y) [IsIso w] :
    Function.Bijective (fun (g : X ⟶ A) ↦ g ≫ f) ↔
      Function.Bijective (fun (g : Y ⟶ A) ↦ g ≫ f) := by
  let eA : (X ⟶ A) ≃ (Y ⟶ A) := Iso.homCongr (asIso w) (Iso.refl A)
  let eB : (X ⟶ B) ≃ (Y ⟶ B) := Iso.homCongr (asIso w) (Iso.refl B)
  exact bijective_precomp_iff_of_equiv eA eB _ _ fun g ↦ by
    dsimp [eA, eB, Iso.homCongr]; simp

private lemma bijective_precomp_of_retract {H : Type u₁} [Category.{v₁} H]
    {X Y Z W T : H} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g)
    (hg : Function.Bijective (fun (u : W ⟶ T) ↦ g ≫ u)) :
    Function.Bijective (fun (u : Y ⟶ T) ↦ f ≫ u) := by
  have hi_l : h.i.left ≫ h.r.left = 𝟙 X := congrArg CommaMorphism.left h.retract
  have hi_r : h.i.right ≫ h.r.right = 𝟙 Y := congrArg CommaMorphism.right h.retract
  have hsq_i : f ≫ h.i.right = h.i.left ≫ g := h.i.w.symm
  have hsq_r : g ≫ h.r.right = h.r.left ≫ f := h.r.w.symm
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun v ↦ ?_⟩
  · dsimp only at hu
    have hgu : g ≫ (h.r.right ≫ u₁) = g ≫ (h.r.right ≫ u₂) := by
      rw [← assoc, hsq_r, assoc, hu, ← assoc, ← hsq_r, assoc]
    have hru : h.r.right ≫ u₁ = h.r.right ≫ u₂ := hg.1 hgu
    calc u₁ = 𝟙 Y ≫ u₁ := (id_comp u₁).symm
      _ = (h.i.right ≫ h.r.right) ≫ u₁ := by rw [hi_r]
      _ = h.i.right ≫ (h.r.right ≫ u₁) := assoc _ _ _
      _ = h.i.right ≫ (h.r.right ≫ u₂) := by rw [hru]
      _ = (h.i.right ≫ h.r.right) ≫ u₂ := (assoc _ _ _).symm
      _ = 𝟙 Y ≫ u₂ := by rw [hi_r]
      _ = u₂ := id_comp u₂
  · obtain ⟨u, hu⟩ := hg.2 (h.r.left ≫ v)
    dsimp only at hu
    refine ⟨h.i.right ≫ u, ?_⟩
    dsimp only
    calc f ≫ (h.i.right ≫ u) = (f ≫ h.i.right) ≫ u := (assoc _ _ _).symm
      _ = (h.i.left ≫ g) ≫ u := by rw [hsq_i]
      _ = h.i.left ≫ (g ≫ u) := assoc _ _ _
      _ = h.i.left ≫ (h.r.left ≫ v) := by rw [hu]
      _ = (h.i.left ≫ h.r.left) ≫ v := (assoc _ _ _).symm
      _ = 𝟙 X ≫ v := by rw [hi_l]
      _ = v := id_comp v

private lemma bijective_postcomp_of_retract {H : Type u₁} [Category.{v₁} H]
    {X Y Z W T : H} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g)
    (hg : Function.Bijective (fun (u : T ⟶ Z) ↦ u ≫ g)) :
    Function.Bijective (fun (u : T ⟶ X) ↦ u ≫ f) := by
  have hi_l : h.i.left ≫ h.r.left = 𝟙 X := congrArg CommaMorphism.left h.retract
  have hi_r : h.i.right ≫ h.r.right = 𝟙 Y := congrArg CommaMorphism.right h.retract
  have hsq_i : f ≫ h.i.right = h.i.left ≫ g := h.i.w.symm
  have hsq_r : g ≫ h.r.right = h.r.left ≫ f := h.r.w.symm
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun v ↦ ?_⟩
  · dsimp only at hu
    have hgu : (u₁ ≫ h.i.left) ≫ g = (u₂ ≫ h.i.left) ≫ g := by
      rw [assoc, ← hsq_i, ← assoc, hu, assoc, hsq_i, ← assoc]
    have hiu : u₁ ≫ h.i.left = u₂ ≫ h.i.left := hg.1 hgu
    calc u₁ = u₁ ≫ 𝟙 X := (comp_id u₁).symm
      _ = u₁ ≫ (h.i.left ≫ h.r.left) := by rw [hi_l]
      _ = (u₁ ≫ h.i.left) ≫ h.r.left := (assoc _ _ _).symm
      _ = (u₂ ≫ h.i.left) ≫ h.r.left := by rw [hiu]
      _ = u₂ ≫ (h.i.left ≫ h.r.left) := assoc _ _ _
      _ = u₂ ≫ 𝟙 X := by rw [hi_l]
      _ = u₂ := comp_id u₂
  · obtain ⟨u, hu⟩ := hg.2 (v ≫ h.i.right)
    dsimp only at hu
    refine ⟨u ≫ h.r.left, ?_⟩
    dsimp only
    calc (u ≫ h.r.left) ≫ f = u ≫ (h.r.left ≫ f) := assoc _ _ _
      _ = u ≫ (g ≫ h.r.right) := by rw [hsq_r]
      _ = (u ≫ g) ≫ h.r.right := (assoc _ _ _).symm
      _ = (v ≫ h.i.right) ≫ h.r.right := by rw [hu]
      _ = v ≫ (h.i.right ≫ h.r.right) := assoc _ _ _
      _ = v ≫ 𝟙 Y := by rw [hi_r]
      _ = v := comp_id v

private lemma isIso_of_bijective_precomp {H : Type u₁} [Category.{v₁} H]
    {X Y : H} (f : X ⟶ Y)
    (hX : Function.Bijective (fun (u : Y ⟶ X) ↦ f ≫ u))
    (hY : Function.Bijective (fun (u : Y ⟶ Y) ↦ f ≫ u)) :
    IsIso f := by
  obtain ⟨g, hg⟩ := hX.2 (𝟙 X)
  dsimp only at hg
  have hgf : g ≫ f = 𝟙 Y := by
    apply hY.1
    dsimp only
    rw [← assoc, hg, id_comp, comp_id]
  exact ⟨⟨g, hg, hgf⟩⟩

private lemma isIso_of_bijective_postcomp {H : Type u₁} [Category.{v₁} H]
    {X Y : H} (f : X ⟶ Y)
    (hX : Function.Bijective (fun (u : X ⟶ X) ↦ u ≫ f))
    (hY : Function.Bijective (fun (u : Y ⟶ X) ↦ u ≫ f)) :
    IsIso f := by
  obtain ⟨g, hg⟩ := hY.2 (𝟙 Y)
  dsimp only at hg
  have hfg : f ≫ g = 𝟙 X := by
    apply hX.1
    dsimp only
    rw [assoc, hg, comp_id, id_comp]
  exact ⟨⟨g, hfg, hg⟩⟩

end Aux

/-! ### Part 1: Homotopy-Category Left Local Objects, Equivalences, and Bousfield--Whitehead -/

section LeftBousfieldLocal

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- An object `X` in a model category `C` is **homotopy-category left `S`-local** (orthogonal to
`S` in `Ho(C)`) if precomposition with `γ(f)` is a bijection on homotopy classes
`Hom_{Ho(C)}(γ(B), γ(X)) → Hom_{Ho(C)}(γ(A), γ(X))` for every `f : A ⟶ B` in `S`, where
`γ = (weakEquivalences C).Q` is the canonical localization functor at weak equivalences. Note that
this tests `π₀`-level orthogonality in `Ho(C)` rather than weak equivalence of derived mapping
spaces `Map^h`. -/
def IsBousfieldLocalObject (S : MorphismProperty C) (X : C) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
    Function.Bijective
      (fun (g : (weakEquivalences C).Q.obj B ⟶ (weakEquivalences C).Q.obj X) ↦
        (weakEquivalences C).Q.map f ≫ g)

/-- Definitional unfolding of `IsBousfieldLocalObject`. -/
theorem isBousfieldLocalObject_def (S : MorphismProperty C) (X : C) :
    IsBousfieldLocalObject S X =
      ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
        Function.Bijective
          (fun (g : (weakEquivalences C).Q.obj B ⟶ (weakEquivalences C).Q.obj X) ↦
            (weakEquivalences C).Q.map f ≫ g) :=
  propext Iff.rfl

/-- Characterization of `IsBousfieldLocalObject`. -/
theorem isBousfieldLocalObject_iff (S : MorphismProperty C) (X : C) :
    IsBousfieldLocalObject S X ↔
      ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
        Function.Bijective
          (fun (g : (weakEquivalences C).Q.obj B ⟶ (weakEquivalences C).Q.obj X) ↦
            (weakEquivalences C).Q.map f ≫ g) :=
  Iff.rfl

/-- A morphism `g : X ⟶ Y` in a model category `C` is a **homotopy-category left `S`-local
equivalence** if precomposition with `γ(g)` is a bijection
`Hom_{Ho(C)}(γ(Y), γ(Z)) → Hom_{Ho(C)}(γ(X), γ(Z))` for every homotopy-category `S`-local object
`Z : C`. -/
def IsBousfieldLocalEquivalence (S : MorphismProperty C) : MorphismProperty C :=
  fun _X Y g ↦ ∀ Z : C, IsBousfieldLocalObject S Z →
    Function.Bijective
      (fun (h : (weakEquivalences C).Q.obj Y ⟶ (weakEquivalences C).Q.obj Z) ↦
        (weakEquivalences C).Q.map g ≫ h)

/-- Definitional unfolding of `IsBousfieldLocalEquivalence`. -/
theorem isBousfieldLocalEquivalence_def (S : MorphismProperty C) :
    IsBousfieldLocalEquivalence S =
      fun _X Y g ↦ ∀ Z : C, IsBousfieldLocalObject S Z →
        Function.Bijective
          (fun (h : (weakEquivalences C).Q.obj Y ⟶ (weakEquivalences C).Q.obj Z) ↦
            (weakEquivalences C).Q.map g ≫ h) :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ propext Iff.rfl

/-- Characterization of `IsBousfieldLocalEquivalence`. -/
theorem isBousfieldLocalEquivalence_iff (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y) :
    IsBousfieldLocalEquivalence S g ↔
      ∀ Z : C, IsBousfieldLocalObject S Z →
        Function.Bijective
          (fun (h : (weakEquivalences C).Q.obj Y ⟶ (weakEquivalences C).Q.obj Z) ↦
            (weakEquivalences C).Q.map g ≫ h) :=
  Iff.rfl

/-- `IsBousfieldLocalObject` is independent of the choice of localization functor `L : C ⥤ H` at
`weakEquivalences C`. -/
theorem isBousfieldLocalObject_iff_of_isLocalization
    {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    (S : MorphismProperty C) (X : C) :
    IsBousfieldLocalObject S X ↔
      ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
        Function.Bijective (fun (g : L.obj B ⟶ L.obj X) ↦ L.map f ≫ g) := by
  rw [isBousfieldLocalObject_iff]
  refine forall₄_congr fun A B f _ ↦ ?_
  exact bijective_precomp_map_iff_of_isLocalization (W := weakEquivalences C)
    (weakEquivalences C).Q L f X

/-- `IsBousfieldLocalEquivalence` is independent of the choice of localization functor `L : C ⥤ H`
at `weakEquivalences C`. -/
theorem isBousfieldLocalEquivalence_iff_of_isLocalization
    {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y) :
    IsBousfieldLocalEquivalence S g ↔
      ∀ Z : C, IsBousfieldLocalObject S Z →
        Function.Bijective (fun (h : L.obj Y ⟶ L.obj Z) ↦ L.map g ≫ h) := by
  rw [isBousfieldLocalEquivalence_iff]
  refine forall₂_congr fun Z _ ↦ ?_
  exact bijective_precomp_map_iff_of_isLocalization (W := weakEquivalences C)
    (weakEquivalences C).Q L g Z

/-- When every morphism in `S` has cofibrant domain and codomain and `X` is fibrant, `X` is
`S`-local if and only if right-homotopy precomposition `[B, X]_r → [A, X]_r` is bijective for
every `f : A ⟶ B` in `S`. -/
theorem isBousfieldLocalObject_iff_rightHomotopyClass
    (S : MorphismProperty C)
    (hS : ∀ ⦃A B : C⦄ (f : A ⟶ B), S f → IsCofibrant A ∧ IsCofibrant B)
    (X : C) [IsFibrant X] :
    IsBousfieldLocalObject S X ↔
      ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
        Function.Bijective (fun (g : RightHomotopyClass B X) ↦ g.precomp f) := by
  rw [isBousfieldLocalObject_iff]
  refine forall₄_congr fun A B f hf ↦ ?_
  obtain ⟨hA, hB⟩ := hS f hf
  let L := (weakEquivalences C).Q
  let eB : RightHomotopyClass B X ≃ (L.obj B ⟶ L.obj X) :=
    Equiv.ofBijective (rightHomotopyClassToHom L) (bijective_rightHomotopyClassToHom L B X)
  let eA : RightHomotopyClass A X ≃ (L.obj A ⟶ L.obj X) :=
    Equiv.ofBijective (rightHomotopyClassToHom L) (bijective_rightHomotopyClassToHom L A X)
  refine (bijective_precomp_iff_of_equiv eB eA _ _ fun g ↦ ?_).symm
  obtain ⟨g₀, rfl⟩ := RightHomotopyClass.mk_surjective g
  change rightHomotopyClassToHom L ((RightHomotopyClass.mk g₀).precomp f) =
    L.map f ≫ rightHomotopyClassToHom L (RightHomotopyClass.mk g₀)
  rw [RightHomotopyClass.precomp_mk, rightHomotopyClassToHom_mk,
    rightHomotopyClassToHom_mk, L.map_comp]

/-- Invariance of `S`-locality under weak equivalence: if `w : X ⟶ Y` is a weak equivalence, then
`X` is `S`-local if and only if `Y` is `S`-local. -/
theorem isBousfieldLocalObject_iff_of_weakEquivalence
    (S : MorphismProperty C) {X Y : C} (w : X ⟶ Y) [WeakEquivalence w] :
    IsBousfieldLocalObject S X ↔ IsBousfieldLocalObject S Y := by
  rw [isBousfieldLocalObject_iff, isBousfieldLocalObject_iff]
  have hw : IsIso ((weakEquivalences C).Q.map w) :=
    (isIso_map_iff_weakEquivalence (weakEquivalences C).Q w).mpr inferInstance
  exact forall₄_congr fun _ _ f _ ↦
    bijective_precomp_target_iso_iff ((weakEquivalences C).Q.map f) ((weakEquivalences C).Q.map w)

/-- Forward transport of `S`-locality along a weak equivalence `w : X ⟶ Y`. -/
theorem isBousfieldLocalObject_of_weakEquivalence
    (S : MorphismProperty C) {X Y : C} (w : X ⟶ Y) [WeakEquivalence w]
    (hX : IsBousfieldLocalObject S X) :
    IsBousfieldLocalObject S Y :=
  (isBousfieldLocalObject_iff_of_weakEquivalence S w).mp hX

/-- Fibrant-target characterization: a morphism `g : X ⟶ Y` is an `S`-local equivalence if and
only if precomposition by `γ(g)` is bijective on morphisms into every fibrant `S`-local object. -/
theorem isBousfieldLocalEquivalence_iff_fibrant (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y) :
    IsBousfieldLocalEquivalence S g ↔
      ∀ (Z : C) [IsFibrant Z], IsBousfieldLocalObject S Z →
        Function.Bijective
          (fun (h : (weakEquivalences C).Q.obj Y ⟶ (weakEquivalences C).Q.obj Z) ↦
            (weakEquivalences C).Q.map g ≫ h) := by
  rw [isBousfieldLocalEquivalence_iff]
  refine ⟨fun hg Z _ hZ ↦ hg Z hZ, fun hg Z hZ ↦ ?_⟩
  let rZ := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from Z)
  have hrZ_fib : IsFibrant rZ.Z := by
    rw [isFibrant_iff_of_isTerminal rZ.p terminalIsTerminal]; infer_instance
  have hrZ_loc : IsBousfieldLocalObject S rZ.Z :=
    isBousfieldLocalObject_of_weakEquivalence S rZ.i hZ
  have hrZ_iso : IsIso ((weakEquivalences C).Q.map rZ.i) :=
    (isIso_map_iff_weakEquivalence (weakEquivalences C).Q rZ.i).mpr inferInstance
  exact (bijective_precomp_target_iso_iff ((weakEquivalences C).Q.map g)
    ((weakEquivalences C).Q.map rZ.i)).mpr (hg rZ.Z hrZ_loc)

/-- Every weak equivalence in `C` is an `S`-local equivalence. -/
theorem weakEquivalences_le_isBousfieldLocalEquivalence (S : MorphismProperty C) :
    weakEquivalences C ≤ IsBousfieldLocalEquivalence S := by
  intro X Y w hw
  rw [isBousfieldLocalEquivalence_iff]
  have hw' : WeakEquivalence w := (weakEquivalence_iff w).mpr hw
  have : IsIso ((weakEquivalences C).Q.map w) :=
    (isIso_map_iff_weakEquivalence (weakEquivalences C).Q w).mpr hw'
  intro Z _
  exact bijective_precomp_of_iso ((weakEquivalences C).Q.map w)

/-- Every morphism in `S` is an `S`-local equivalence. -/
theorem le_isBousfieldLocalEquivalence (S : MorphismProperty C) :
    S ≤ IsBousfieldLocalEquivalence S := by
  intro A B f hf
  rw [isBousfieldLocalEquivalence_iff]
  intro Z hZ
  exact (isBousfieldLocalObject_iff S Z).mp hZ f hf

/-- `IsBousfieldLocalEquivalence S` contains all identity morphisms. -/
instance instContainsIdentitiesIsBousfieldLocalEquivalence (S : MorphismProperty C) :
    (IsBousfieldLocalEquivalence S).ContainsIdentities where
  id_mem X :=
    weakEquivalences_le_isBousfieldLocalEquivalence S (𝟙 X) (MorphismProperty.id_mem _ X)

/-- `IsBousfieldLocalEquivalence S` satisfies the two-out-of-three property. -/
instance instHasTwoOutOfThreePropertyIsBousfieldLocalEquivalence (S : MorphismProperty C) :
    (IsBousfieldLocalEquivalence S).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    rw [isBousfieldLocalEquivalence_iff] at hf hg ⊢
    intro Z hZ
    have hcomp :
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map (f ≫ g) ≫ u) =
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map f ≫ u) ∘
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map g ≫ u) := by
      funext u; simp [Functor.map_comp, assoc]
    rw [hcomp]
    exact (hf Z hZ).comp (hg Z hZ)
  of_postcomp f g hg hfg := by
    rw [isBousfieldLocalEquivalence_iff] at hg hfg ⊢
    intro Z hZ
    have hcomp :
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map (f ≫ g) ≫ u) =
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map f ≫ u) ∘
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map g ≫ u) := by
      funext u; simp [Functor.map_comp, assoc]
    exact ((hg Z hZ).of_comp_iff _).mp (hcomp ▸ hfg Z hZ)
  of_precomp f g hf hfg := by
    rw [isBousfieldLocalEquivalence_iff] at hf hfg ⊢
    intro Z hZ
    have hcomp :
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map (f ≫ g) ≫ u) =
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map f ≫ u) ∘
        (fun (u : (weakEquivalences C).Q.obj _ ⟶ (weakEquivalences C).Q.obj Z) ↦
          (weakEquivalences C).Q.map g ≫ u) := by
      funext u; simp [Functor.map_comp, assoc]
    exact ((hf Z hZ).of_comp_iff' _).mp (hcomp ▸ hfg Z hZ)

/-- `IsBousfieldLocalEquivalence S` is closed under retracts in the arrow category. -/
theorem isBousfieldLocalEquivalence_of_retract (S : MorphismProperty C)
    {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g)
    (hg : IsBousfieldLocalEquivalence S g) :
    IsBousfieldLocalEquivalence S f := by
  rw [isBousfieldLocalEquivalence_iff] at hg ⊢
  intro T hT
  exact bijective_precomp_of_retract (h.map (weakEquivalences C).Q) (hg T hT)

/-- `IsStableUnderRetracts` instance for `IsBousfieldLocalEquivalence S`. -/
instance instIsStableUnderRetractsIsBousfieldLocalEquivalence (S : MorphismProperty C) :
    (IsBousfieldLocalEquivalence S).IsStableUnderRetracts where
  of_retract h hg := isBousfieldLocalEquivalence_of_retract S h hg

/-- **Bousfield--Whitehead theorem**: an `S`-local equivalence `g : X ⟶ Y` whose domain `X` and
codomain `Y` are both `S`-local is a weak equivalence in `C`. -/
theorem isWeakEquivalence_of_isBousfieldLocalEquivalence_of_isLocalObject
    (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y)
    (hg : IsBousfieldLocalEquivalence S g)
    (hX : IsBousfieldLocalObject S X) (hY : IsBousfieldLocalObject S Y) :
    WeakEquivalence g := by
  rw [isBousfieldLocalEquivalence_iff] at hg
  have hiso : IsIso ((weakEquivalences C).Q.map g) :=
    isIso_of_bijective_precomp ((weakEquivalences C).Q.map g) (hg X hX) (hg Y hY)
  exact (isIso_map_iff_weakEquivalence (weakEquivalences C).Q g).mp hiso

end LeftBousfieldLocal

/-! ### Part 2: Right Bousfield Colocal Objects and Equivalences -/

section RightBousfieldColocal

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- An object `W` in a model category `C` is **right Bousfield `S`-colocal** (with respect to a
morphism class `S`) if postcomposition with `γ(f)` is a bijection
`Hom_{Ho(C)}(γ(W), γ(A)) → Hom_{Ho(C)}(γ(W), γ(B))` for every `f : A ⟶ B` in `S`. -/
def IsRightBousfieldColocalObject (S : MorphismProperty C) (W : C) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
    Function.Bijective
      (fun (g : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj A) ↦
        g ≫ (weakEquivalences C).Q.map f)

/-- Definitional unfolding of `IsRightBousfieldColocalObject`. -/
theorem isRightBousfieldColocalObject_def (S : MorphismProperty C) (W : C) :
    IsRightBousfieldColocalObject S W =
      ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
        Function.Bijective
          (fun (g : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj A) ↦
            g ≫ (weakEquivalences C).Q.map f) :=
  propext Iff.rfl

/-- Characterization of `IsRightBousfieldColocalObject`. -/
@[simp, grind =]
theorem isRightBousfieldColocalObject_iff (S : MorphismProperty C) (W : C) :
    IsRightBousfieldColocalObject S W ↔
      ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
        Function.Bijective
          (fun (g : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj A) ↦
            g ≫ (weakEquivalences C).Q.map f) :=
  Iff.rfl

/-- A morphism `g : X ⟶ Y` in a model category `C` is a **right Bousfield `S`-colocal
equivalence** if postcomposition with `γ(g)` is a bijection
`Hom_{Ho(C)}(γ(W), γ(X)) → Hom_{Ho(C)}(γ(W), γ(Y))` for every `S`-colocal object `W : C`. -/
def IsRightBousfieldColocalEquivalence (S : MorphismProperty C) : MorphismProperty C :=
  fun X _Y g ↦ ∀ W : C, IsRightBousfieldColocalObject S W →
    Function.Bijective
      (fun (h : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj X) ↦
        h ≫ (weakEquivalences C).Q.map g)

/-- Definitional unfolding of `IsRightBousfieldColocalEquivalence`. -/
theorem isRightBousfieldColocalEquivalence_def (S : MorphismProperty C) :
    IsRightBousfieldColocalEquivalence S =
      fun X _Y g ↦ ∀ W : C, IsRightBousfieldColocalObject S W →
        Function.Bijective
          (fun (h : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj X) ↦
            h ≫ (weakEquivalences C).Q.map g) :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ propext Iff.rfl

/-- Characterization of `IsRightBousfieldColocalEquivalence`. -/
@[simp, grind =]
theorem isRightBousfieldColocalEquivalence_iff (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y) :
    IsRightBousfieldColocalEquivalence S g ↔
      ∀ W : C, IsRightBousfieldColocalObject S W →
        Function.Bijective
          (fun (h : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj X) ↦
            h ≫ (weakEquivalences C).Q.map g) :=
  Iff.rfl

/-- `IsRightBousfieldColocalObject` is independent of the choice of localization functor
`L : C ⥤ H` at `weakEquivalences C`. -/
theorem isRightBousfieldColocalObject_iff_of_isLocalization
    {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    (S : MorphismProperty C) (W : C) :
    IsRightBousfieldColocalObject S W ↔
      ∀ ⦃A B : C⦄ (f : A ⟶ B), S f →
        Function.Bijective (fun (g : L.obj W ⟶ L.obj A) ↦ g ≫ L.map f) := by
  rw [isRightBousfieldColocalObject_iff]
  exact forall₄_congr fun _ _ f _ ↦
    bijective_postcomp_map_iff_of_isLocalization (W := weakEquivalences C)
      (weakEquivalences C).Q L f W

/-- `IsRightBousfieldColocalEquivalence` is independent of the choice of localization functor
`L : C ⥤ H` at `weakEquivalences C`. -/
theorem isRightBousfieldColocalEquivalence_iff_of_isLocalization
    {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y) :
    IsRightBousfieldColocalEquivalence S g ↔
      ∀ W : C, IsRightBousfieldColocalObject S W →
        Function.Bijective (fun (h : L.obj W ⟶ L.obj X) ↦ h ≫ L.map g) := by
  rw [isRightBousfieldColocalEquivalence_iff]
  exact forall₂_congr fun W _ ↦
    bijective_postcomp_map_iff_of_isLocalization (W := weakEquivalences C)
      (weakEquivalences C).Q L g W

/-- Invariance of `S`-colocality under weak equivalence. -/
theorem isRightBousfieldColocalObject_iff_of_weakEquivalence
    (S : MorphismProperty C) {X Y : C} (w : X ⟶ Y) [WeakEquivalence w] :
    IsRightBousfieldColocalObject S X ↔ IsRightBousfieldColocalObject S Y := by
  rw [isRightBousfieldColocalObject_iff, isRightBousfieldColocalObject_iff]
  have hw : IsIso ((weakEquivalences C).Q.map w) :=
    (isIso_map_iff_weakEquivalence (weakEquivalences C).Q w).mpr inferInstance
  exact forall₄_congr fun _ _ f _ ↦
    bijective_postcomp_source_iso_iff ((weakEquivalences C).Q.map f) ((weakEquivalences C).Q.map w)

/-- Forward transport of `S`-colocality along a weak equivalence `w : X ⟶ Y`. -/
theorem isRightBousfieldColocalObject_of_weakEquivalence
    (S : MorphismProperty C) {X Y : C} (w : X ⟶ Y) [WeakEquivalence w]
    (hX : IsRightBousfieldColocalObject S X) :
    IsRightBousfieldColocalObject S Y :=
  (isRightBousfieldColocalObject_iff_of_weakEquivalence S w).mp hX

/-- Cofibrant-source characterization of `S`-colocal equivalences. -/
theorem isRightBousfieldColocalEquivalence_iff_cofibrant
    (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y) :
    IsRightBousfieldColocalEquivalence S g ↔
      ∀ (W : C) [IsCofibrant W], IsRightBousfieldColocalObject S W →
        Function.Bijective
          (fun (h : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj X) ↦
            h ≫ (weakEquivalences C).Q.map g) := by
  rw [isRightBousfieldColocalEquivalence_iff]
  refine ⟨fun hg W _ hW ↦ hg W hW, fun hg W hW ↦ ?_⟩
  let qW := factorizationData (cofibrations C) (trivialFibrations C) (initial.to W)
  have hqW_cof : IsCofibrant qW.Z := by
    rw [isCofibrant_iff_of_isInitial qW.i initialIsInitial]; infer_instance
  have hqW_coloc : IsRightBousfieldColocalObject S qW.Z :=
    (isRightBousfieldColocalObject_iff_of_weakEquivalence S qW.p).mpr hW
  have hqW_iso : IsIso ((weakEquivalences C).Q.map qW.p) :=
    (isIso_map_iff_weakEquivalence (weakEquivalences C).Q qW.p).mpr inferInstance
  exact (bijective_postcomp_source_iso_iff ((weakEquivalences C).Q.map g)
    ((weakEquivalences C).Q.map qW.p)).mp (hg qW.Z hqW_coloc)

/-- Every weak equivalence in `C` is an `S`-colocal equivalence. -/
theorem weakEquivalences_le_isRightBousfieldColocalEquivalence (S : MorphismProperty C) :
    weakEquivalences C ≤ IsRightBousfieldColocalEquivalence S := by
  intro X Y w hw
  rw [isRightBousfieldColocalEquivalence_iff]
  have hw' : WeakEquivalence w := (weakEquivalence_iff w).mpr hw
  have : IsIso ((weakEquivalences C).Q.map w) :=
    (isIso_map_iff_weakEquivalence (weakEquivalences C).Q w).mpr hw'
  intro W _
  exact bijective_postcomp_of_iso ((weakEquivalences C).Q.map w)

/-- Every morphism in `S` is an `S`-colocal equivalence. -/
theorem le_isRightBousfieldColocalEquivalence (S : MorphismProperty C) :
    S ≤ IsRightBousfieldColocalEquivalence S := by
  intro A B f hf
  rw [isRightBousfieldColocalEquivalence_iff]
  intro W hW
  exact (isRightBousfieldColocalObject_iff S W).mp hW f hf

/-- `IsRightBousfieldColocalEquivalence S` contains all identity morphisms. -/
instance instContainsIdentitiesIsRightBousfieldColocalEquivalence (S : MorphismProperty C) :
    (IsRightBousfieldColocalEquivalence S).ContainsIdentities where
  id_mem X :=
    weakEquivalences_le_isRightBousfieldColocalEquivalence S (𝟙 X) (MorphismProperty.id_mem _ X)

/-- `IsRightBousfieldColocalEquivalence S` satisfies the two-out-of-three property. -/
instance instHasTwoOutOfThreePropertyIsRightBousfieldColocalEquivalence (S : MorphismProperty C) :
    (IsRightBousfieldColocalEquivalence S).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    rw [isRightBousfieldColocalEquivalence_iff] at hf hg ⊢
    intro W hW
    have hcomp :
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map (f ≫ g)) =
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map g) ∘
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map f) := by
      funext u; simp [Functor.map_comp, assoc]
    rw [hcomp]
    exact (hg W hW).comp (hf W hW)
  of_postcomp f g hg hfg := by
    rw [isRightBousfieldColocalEquivalence_iff] at hg hfg ⊢
    intro W hW
    have hcomp :
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map (f ≫ g)) =
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map g) ∘
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map f) := by
      funext u; simp [Functor.map_comp, assoc]
    exact ((hg W hW).of_comp_iff' _).mp (hcomp ▸ hfg W hW)
  of_precomp f g hf hfg := by
    rw [isRightBousfieldColocalEquivalence_iff] at hf hfg ⊢
    intro W hW
    have hcomp :
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map (f ≫ g)) =
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map g) ∘
        (fun (u : (weakEquivalences C).Q.obj W ⟶ (weakEquivalences C).Q.obj _) ↦
          u ≫ (weakEquivalences C).Q.map f) := by
      funext u; simp [Functor.map_comp, assoc]
    exact ((hf W hW).of_comp_iff _).mp (hcomp ▸ hfg W hW)

/-- `IsRightBousfieldColocalEquivalence S` is closed under retracts in the arrow category. -/
theorem isRightBousfieldColocalEquivalence_of_retract (S : MorphismProperty C)
    {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g)
    (hg : IsRightBousfieldColocalEquivalence S g) :
    IsRightBousfieldColocalEquivalence S f := by
  rw [isRightBousfieldColocalEquivalence_iff] at hg ⊢
  intro T hT
  exact bijective_postcomp_of_retract (h.map (weakEquivalences C).Q) (hg T hT)

/-- `IsStableUnderRetracts` instance for `IsRightBousfieldColocalEquivalence S`. -/
instance instIsStableUnderRetractsIsRightBousfieldColocalEquivalence (S : MorphismProperty C) :
    (IsRightBousfieldColocalEquivalence S).IsStableUnderRetracts where
  of_retract h hg := isRightBousfieldColocalEquivalence_of_retract S h hg

/-- **Dual Bousfield--Whitehead theorem**: an `S`-colocal equivalence `g : X ⟶ Y` whose domain `X`
and codomain `Y` are both `S`-colocal is a weak equivalence in `C`. -/
theorem isWeakEquivalence_of_isRightBousfieldColocalEquivalence_of_isColocalObject
    (S : MorphismProperty C) {X Y : C} (g : X ⟶ Y)
    (hg : IsRightBousfieldColocalEquivalence S g)
    (hX : IsRightBousfieldColocalObject S X) (hY : IsRightBousfieldColocalObject S Y) :
    WeakEquivalence g := by
  rw [isRightBousfieldColocalEquivalence_iff] at hg
  have hiso : IsIso ((weakEquivalences C).Q.map g) :=
    isIso_of_bijective_postcomp ((weakEquivalences C).Q.map g) (hg X hX) (hg Y hY)
  exact (isIso_map_iff_weakEquivalence (weakEquivalences C).Q g).mp hiso

end RightBousfieldColocal


end HomotopicalAlgebra
