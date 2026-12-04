module

public import PaperLib.AlgebraicTopology.SimplicialSet.LocallyFinite
public import PaperLib.AlgebraicTopology.SimplicialSet.PosetFiltered
public import PaperLib.Topology.Convenient.DeltaGenerated
public import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit
public import Mathlib.CategoryTheory.Limits.Types.Colimits

import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Pullbacks of Proper Cell Covers and Realizations of Locally Finite Simplicial Sets

Develops base change of colimits along proper topological covers in `TopCat.{u}` and
`DeltaGenerated.{u}`, specializing to geometric realizations of locally finite simplicial sets:

1. **Categorical pullback-colimit comparison (`CategoryTheory.Limits.pullbackColimitComparison`)**:
   Given a diagram `D : J ⥤ C`, a cocone `c₀ : Cocone D`, and morphisms `φ : c₀.pt ⟶ A` and
   `f : B ⟶ A` in a category `C` with pullbacks, `pullbackDiagram D c₀ φ f` sends `j` to
   `pullback (c₀.ι.app j ≫ φ) f`, `pullbackCocone D c₀ φ f` has apex `pullback φ f`, and
   `pullbackColimitComparison D c₀ φ f : colimit (pullbackDiagram D c₀ φ f) ⟶ pullback φ f`
   commutes over `B` via `pullbackColimitToBase`.
2. **Base change along proper covers in `TopCat.{u}` and `DeltaGenerated.{u}`**:
   - For any proper surjection `(Σ i : ι, E i) → Z` in `TopCat.{u}` and arbitrary morphisms
     `φ : Z ⟶ A` and `f : B ⟶ A` (with no separation assumptions on `A` or `B`), the pulled-back
     sigma cover `(Σ i : ι, pullback (g i ≫ φ) f) → pullback φ f` is a quotient map
     (`TopCat.isQuotientMap_pullback_sigma_of_isProperMap`), and whenever `c₀` is a colimit cocone
     with proper sigma cover, `pullbackCocone D c₀ φ f` is a colimit cocone in `TopCat.{u}`
     (`TopCat.isColimitPullbackCoconeOfIsProperMap`,
     `TopCat.isIso_pullbackColimitComparison_of_isProperMap`).
   - For `[X.LocallyFinite]`, this gives unconditional `TopCat.{u}` pullback-colimit isomorphisms
     over `X.functorN` (`SSet.isIso_pullbackColimitComparison_functorN_toTop`) and, when
     `[X.Nonsingular]`, over `X.functorN'`
     (`SSet.isIso_pullbackColimitComparison_functorN'_toTop`).
   - Whenever `[X.LocallyFinite]` holds and every naive `TopCat.{u}` simplex fiber product (for
     `|Δ[s.dim]|` or `|s.subcomplex|`) is `DeltaGeneratedSpace`, the naive total pullback
     `pullback φ f` is `DeltaGeneratedSpace`
     (`SSet.deltaGeneratedSpace_pullback_toTop_of_stdSimplex`,
     `SSet.deltaGeneratedSpace_pullback_toTop_of_functorN`), its coreflection counit is an
     isomorphism (`SSet.isIso_counit_pullback_toTop_of_stdSimplex`), and the `DeltaGenerated.{u}`
     comparison morphism `colimit (f^*(|Δ_•|)) ⟶ f^*(|X|)` is an isomorphism
     (`SSet.isIso_pullbackColimitComparison_functorN_toDeltaGenerated`,
     `SSet.isIso_pullbackColimitComparison_functorN'_toDeltaGenerated`, and unconditionally along
     open embeddings `SSet.isIso_pullbackColimitComparison_functorN_of_isOpenEmbedding`).
3. **Horn counterexample in `DeltaGenerated.{u}`**:
   Even on the finite nonsingular horn `Λ[2, 1] : SSet.{u}` over `A = ULift ℝ` and
   `B = ULift [0, 1]`, the unconditional `DeltaGenerated.{u}` pullback-colimit comparison fails to
   be an isomorphism (`SSet.exists_horn_not_isIso_pullbackColimitComparison_toDeltaGenerated`).

## Main declarations

- `CategoryTheory.Limits.pullbackDiagram`, `CategoryTheory.Limits.pullbackCocone`,
  `CategoryTheory.Limits.pullbackColimitComparison`,
  `CategoryTheory.Limits.pullbackColimitToBase`.
- `TopCat.isQuotientMap_pullback_sigma_of_isProperMap`, `TopCat.coconeSigmaCover`,
  `TopCat.isQuotientMap_pullbackCocone_sigma`,
  `TopCat.isColimitPullbackCoconeOfIsProperMap`,
  `TopCat.isIso_pullbackColimitComparison_of_isProperMap`,
  `DeltaGenerated.isoPullbackToTop`,
  `DeltaGenerated.isIso_pullbackColimitComparison_of_toTop`.
- `SSet.isIso_pullbackColimitComparison_functorN_toTop`,
  `SSet.isIso_pullbackColimitComparison_functorN'_toTop`,
  `SSet.deltaGeneratedSpace_pullback_toTop_of_stdSimplex`,
  `SSet.deltaGeneratedSpace_pullback_toTop_of_functorN`,
  `SSet.isIso_counit_pullback_toTop_of_stdSimplex`,
  `SSet.isIso_pullbackColimitComparison_functorN_toDeltaGenerated`,
  `SSet.isIso_pullbackColimitComparison_functorN'_toDeltaGenerated`,
  `SSet.isIso_pullbackColimitComparison_functorN_of_isOpenEmbedding`,
  `SSet.exists_horn_not_isIso_pullbackColimitComparison_toDeltaGenerated`.
-/

public section

noncomputable section

universe v w u₁ v₁ u

open CategoryTheory Limits Opposite Set Filter Topology Convexity
open scoped Simplicial

/-! ### 1. Categorical Diagram Pullback Infrastructure -/

namespace CategoryTheory.Limits

section PullbackDiagram

variable {J : Type v} [Category.{w} J] {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  (D : J ⥤ C) (c₀ : Cocone D) {A B : C} (φ : c₀.pt ⟶ A) (f : B ⟶ A)

/-- Given a diagram `D : J ⥤ C`, a cocone `c₀ : Cocone D`, and morphisms `φ : c₀.pt ⟶ A` and
`f : B ⟶ A` in a category `C` with pullbacks, `pullbackDiagram D c₀ φ f : J ⥤ C` sends `j` to
`pullback (c₀.ι.app j ≫ φ) f`. -/
abbrev pullbackDiagram : J ⥤ C where
  obj j := pullback (c₀.ι.app j ≫ φ) f
  map {j₁ j₂} u :=
    pullback.map (c₀.ι.app j₁ ≫ φ) f (c₀.ι.app j₂ ≫ φ) f (D.map u) (𝟙 B) (𝟙 A)
      (by rw [Category.comp_id, ← Category.assoc, c₀.w])
      (by rw [Category.comp_id, Category.id_comp])
  map_id _ := by
    apply pullback.hom_ext <;> simp
  map_comp _ _ := by
    apply pullback.hom_ext <;> simp

@[reassoc]
lemma pullbackDiagram_map_fst {j₁ j₂ : J} (u : j₁ ⟶ j₂) :
    (pullbackDiagram D c₀ φ f).map u ≫ pullback.fst (c₀.ι.app j₂ ≫ φ) f =
      pullback.fst (c₀.ι.app j₁ ≫ φ) f ≫ D.map u :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma pullbackDiagram_map_snd {j₁ j₂ : J} (u : j₁ ⟶ j₂) :
    (pullbackDiagram D c₀ φ f).map u ≫ pullback.snd (c₀.ι.app j₂ ≫ φ) f =
      pullback.snd (c₀.ι.app j₁ ≫ φ) f := by
  simp

/-- Canonical cocone on `pullbackDiagram D c₀ φ f` with apex `pullback φ f`. -/
abbrev pullbackCocone : Cocone (pullbackDiagram D c₀ φ f) where
  pt := pullback φ f
  ι :=
    { app := fun j ↦
        pullback.map (c₀.ι.app j ≫ φ) f φ f (c₀.ι.app j) (𝟙 B) (𝟙 A)
          (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
      naturality := fun _ _ _ ↦ by
        apply pullback.hom_ext <;> simp [c₀.w] }

@[reassoc]
lemma pullbackCocone_ι_fst (j : J) :
    (pullbackCocone D c₀ φ f).ι.app j ≫ pullback.fst φ f =
      pullback.fst (c₀.ι.app j ≫ φ) f ≫ c₀.ι.app j :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma pullbackCocone_ι_snd (j : J) :
    (pullbackCocone D c₀ φ f).ι.app j ≫ pullback.snd φ f =
      pullback.snd (c₀.ι.app j ≫ φ) f := by
  simp

/-- Canonical comparison morphism `colimit (pullbackDiagram D c₀ φ f) ⟶ pullback φ f` induced by
the universal property of the pullback and colimit. -/
def pullbackColimitComparison [HasColimit (pullbackDiagram D c₀ φ f)] :
    colimit (pullbackDiagram D c₀ φ f) ⟶ pullback φ f :=
  colimit.desc (pullbackDiagram D c₀ φ f) (pullbackCocone D c₀ φ f)

@[reassoc (attr := simp)]
lemma ι_pullbackColimitComparison [HasColimit (pullbackDiagram D c₀ φ f)] (j : J) :
    colimit.ι (pullbackDiagram D c₀ φ f) j ≫ pullbackColimitComparison D c₀ φ f =
      (pullbackCocone D c₀ φ f).ι.app j :=
  colimit.ι_desc _ _

/-- Canonical projection `colimit (pullbackDiagram D c₀ φ f) ⟶ B` induced by the second pullback
projections, making `pullbackColimitComparison D c₀ φ f` a morphism over `B`. -/
def pullbackColimitToBase [HasColimit (pullbackDiagram D c₀ φ f)] :
    colimit (pullbackDiagram D c₀ φ f) ⟶ B :=
  colimit.desc (pullbackDiagram D c₀ φ f)
    { pt := B
      ι :=
        { app := fun j ↦ pullback.snd (c₀.ι.app j ≫ φ) f
          naturality := fun _ _ u ↦ by
            dsimp
            rw [Category.comp_id, pullbackDiagram_map_snd] } }

@[reassoc (attr := simp)]
lemma pullbackColimitComparison_snd [HasColimit (pullbackDiagram D c₀ φ f)] :
    pullbackColimitComparison D c₀ φ f ≫ pullback.snd φ f =
      pullbackColimitToBase D c₀ φ f := by
  apply colimit.hom_ext
  intro j
  rw [ι_pullbackColimitComparison_assoc, pullbackCocone_ι_snd, pullbackColimitToBase,
    colimit.ι_desc]

end PullbackDiagram

private theorem isIso_pullbackColimitComparison_of_iso {J : Type v} [Category.{w} J]
    {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {D₁ D₂ : J ⥤ C}
    {c₁ : Cocone D₁} {c₂ : Cocone D₂} (eD : D₁ ≅ D₂) (ePt : c₁.pt ≅ c₂.pt)
    {A B : C} (φ₁ : c₁.pt ⟶ A) (φ₂ : c₂.pt ⟶ A) (f : B ⟶ A)
    (hφ : ePt.hom ≫ φ₂ = φ₁)
    (hι : ∀ j : J, eD.hom.app j ≫ c₂.ι.app j = c₁.ι.app j ≫ ePt.hom)
    [HasColimit (pullbackDiagram D₁ c₁ φ₁ f)] [HasColimit (pullbackDiagram D₂ c₂ φ₂ f)]
    (hIso : IsIso (pullbackColimitComparison D₂ c₂ φ₂ f)) :
    IsIso (pullbackColimitComparison D₁ c₁ φ₁ f) := by
  have : IsIso (pullbackColimitComparison D₂ c₂ φ₂ f) := hIso
  let P₁ := pullbackDiagram D₁ c₁ φ₁ f
  let P₂ := pullbackDiagram D₂ c₂ φ₂ f
  let eObj (j : J) : P₁.obj j ≅ P₂.obj j :=
    { hom := pullback.map (c₁.ι.app j ≫ φ₁) f (c₂.ι.app j ≫ φ₂) f (eD.hom.app j) (𝟙 B) (𝟙 A)
        (by rw [Category.comp_id, ← Category.assoc, hι j, Category.assoc, hφ])
        (by rw [Category.comp_id, Category.id_comp])
      inv := pullback.map (c₂.ι.app j ≫ φ₂) f (c₁.ι.app j ≫ φ₁) f (eD.inv.app j) (𝟙 B) (𝟙 A)
        (by
          rw [Category.comp_id, ← hφ, ← Category.assoc (c₁.ι.app j), ← hι j, ← Category.assoc,
            ← Category.assoc, eD.inv_hom_id_app, Category.id_comp])
        (by rw [Category.comp_id, Category.id_comp])
      hom_inv_id := by apply pullback.hom_ext <;> simp [P₁]
      inv_hom_id := by apply pullback.hom_ext <;> simp [P₂] }
  let eP : P₁ ≅ P₂ :=
    NatIso.ofComponents eObj fun {j₁ j₂} u ↦ by
      apply pullback.hom_ext
      · dsimp [eObj, P₁, P₂]
        simp [eD.hom.naturality]
      · dsimp [eObj, P₁, P₂]
        simp
  let eApex : pullback φ₁ f ≅ pullback φ₂ f :=
    { hom := pullback.map φ₁ f φ₂ f ePt.hom (𝟙 B) (𝟙 A)
        (by rw [Category.comp_id, hφ]) (by rw [Category.comp_id, Category.id_comp])
      inv := pullback.map φ₂ f φ₁ f ePt.inv (𝟙 B) (𝟙 A)
        (by rw [Category.comp_id, ← hφ, ePt.inv_hom_id_assoc])
        (by rw [Category.comp_id, Category.id_comp])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let eColim : colimit P₁ ≅ colimit P₂ := HasColimit.isoOfNatIso eP
  have hcomm : pullbackColimitComparison D₁ c₁ φ₁ f ≫ eApex.hom =
      eColim.hom ≫ pullbackColimitComparison D₂ c₂ φ₂ f := by
    apply colimit.hom_ext
    intro j
    rw [ι_pullbackColimitComparison_assoc, ← Category.assoc, HasColimit.ι_isoOfNatIso_hom,
      Category.assoc, ι_pullbackColimitComparison]
    apply pullback.hom_ext
    · dsimp [eP, eObj, eApex]
      simp [hι j]
    · dsimp [eP, eObj, eApex]
      simp
  have hfac : pullbackColimitComparison D₁ c₁ φ₁ f =
      eColim.hom ≫ pullbackColimitComparison D₂ c₂ φ₂ f ≫ eApex.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, eApex.hom_inv_id, Category.comp_id]
  rw [hfac]
  exact @IsIso.comp_isIso _ _ _ _ _ eColim.hom _ (Iso.isIso_hom eColim)
    (@IsIso.comp_isIso _ _ _ _ _ _ eApex.inv hIso (Iso.isIso_inv eApex))

end CategoryTheory.Limits

/-! ### 2. Proper-Cover Pullback-Colimit Theorems in `TopCat` and `DeltaGenerated` -/

namespace TopCat

section ProperPullbackColimit

private lemma eq_of_colimitTypeRel_eqvGen {J : Type u} [SmallCategory J] {G : J ⥤ Type u}
    (c₀ : Cocone G) {a₁ a₂ : Σ j : J, G.obj j} (hrel : Relation.EqvGen G.ColimitTypeRel a₁ a₂) :
    (c₀.ι.app a₁.1 a₁.2 : c₀.pt) = c₀.ι.app a₂.1 a₂.2 := by
  induction hrel with
  | rel x y hxy =>
    obtain ⟨u, hu⟩ := hxy
    have hcw := ConcreteCategory.congr_hom (c₀.w u) x.2
    rw [types_comp_apply, ← hu] at hcw
    exact hcw.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In `Type u`, base change along any `f : B ⟶ A` preserves any small colimit cocone `hc₀`. -/
private def isColimit_pullbackCocone_types {J : Type u} [SmallCategory J] (G : J ⥤ Type u)
    (c₀ : Cocone G) (hc₀ : IsColimit c₀) {A B : Type u} (φ : c₀.pt ⟶ A) (f : B ⟶ A) :
    IsColimit (Limits.pullbackCocone G c₀ φ f) := by
  let P := Limits.pullbackDiagram G c₀ φ f
  let c := Limits.pullbackCocone G c₀ φ f
  let d : colimit P ⟶ pullback φ f := Limits.pullbackColimitComparison G c₀ φ f
  let mkPt (j : J) (x : G.obj j) (b : B) (h : φ (c₀.ι.app j x) = f b) : P.obj j :=
    pullback.lift (f := c₀.ι.app j ≫ φ) (g := f)
      (↾fun _ : PUnit.{u + 1} ↦ x) (↾fun _ : PUnit.{u + 1} ↦ b)
      (by ext ⟨⟩; exact h) PUnit.unit
  have hmk_fst (j : J) (x : G.obj j) (b : B) (h : φ (c₀.ι.app j x) = f b) :
      pullback.fst (c₀.ι.app j ≫ φ) f (mkPt j x b h) = x :=
    (types_comp_apply _ _ PUnit.unit).symm.trans
      (ConcreteCategory.congr_hom
        (pullback.lift_fst (f := c₀.ι.app j ≫ φ) (g := f)
          (↾fun _ : PUnit.{u + 1} ↦ x) (↾fun _ : PUnit.{u + 1} ↦ b) _) PUnit.unit)
  have hmk_snd (j : J) (x : G.obj j) (b : B) (h : φ (c₀.ι.app j x) = f b) :
      pullback.snd (c₀.ι.app j ≫ φ) f (mkPt j x b h) = b :=
    (types_comp_apply _ _ PUnit.unit).symm.trans
      (ConcreteCategory.congr_hom
        (pullback.lift_snd (f := c₀.ι.app j ≫ φ) (g := f)
          (↾fun _ : PUnit.{u + 1} ↦ x) (↾fun _ : PUnit.{u + 1} ↦ b) _) PUnit.unit)
  have hmk_eq {j : J} (p : P.obj j) :
      mkPt j (pullback.fst (c₀.ι.app j ≫ φ) f p) (pullback.snd (c₀.ι.app j ≫ φ) f p)
        (ConcreteCategory.congr_hom (pullback.condition (f := c₀.ι.app j ≫ φ) (g := f)) p) = p := by
    have hp : φ (c₀.ι.app j (pullback.fst (c₀.ι.app j ≫ φ) f p)) =
        f (pullback.snd (c₀.ι.app j ≫ φ) f p) :=
      ConcreteCategory.congr_hom (pullback.condition (f := c₀.ι.app j ≫ φ) (g := f)) p
    let g₁ : PUnit.{u + 1} ⟶ P.obj j :=
      ↾fun _ ↦ mkPt j (pullback.fst (c₀.ι.app j ≫ φ) f p) (pullback.snd (c₀.ι.app j ≫ φ) f p) hp
    let g₂ : PUnit.{u + 1} ⟶ P.obj j := ↾fun _ ↦ p
    have hg : g₁ = g₂ := by
      apply pullback.hom_ext
      · ext ⟨⟩; exact hmk_fst j _ _ hp
      · ext ⟨⟩; exact hmk_snd j _ _ hp
    exact ConcreteCategory.congr_hom hg PUnit.unit
  have heqv : ∀ {a₁ a₂ : Σ j : J, G.obj j}, Relation.EqvGen G.ColimitTypeRel a₁ a₂ →
      ∀ (b : B) (h₁ : φ (c₀.ι.app a₁.1 a₁.2) = f b) (h₂ : φ (c₀.ι.app a₂.1 a₂.2) = f b),
        colimit.ι P a₁.1 (mkPt a₁.1 a₁.2 b h₁) = colimit.ι P a₂.1 (mkPt a₂.1 a₂.2 b h₂) := by
    intro a₁ a₂ hrel
    induction hrel with
    | rel a₁ a₂ hstep =>
      intro b h₁ h₂
      obtain ⟨u, hu⟩ := hstep
      refine Types.colimit_sound u ?_
      let m₁ : PUnit.{u + 1} ⟶ P.obj a₂.1 := ↾fun _ ↦ P.map u (mkPt a₁.1 a₁.2 b h₁)
      let m₂ : PUnit.{u + 1} ⟶ P.obj a₂.1 := ↾fun _ ↦ mkPt a₂.1 a₂.2 b h₂
      have hm : m₁ = m₂ := by
        apply pullback.hom_ext
        · ext ⟨⟩
          change pullback.fst (c₀.ι.app a₂.1 ≫ φ) f (P.map u (mkPt a₁.1 a₁.2 b h₁)) =
            pullback.fst (c₀.ι.app a₂.1 ≫ φ) f (mkPt a₂.1 a₂.2 b h₂)
          rw [← types_comp_apply (P.map u), Limits.pullbackDiagram_map_fst, types_comp_apply,
            hmk_fst a₁.1 a₁.2 b h₁, ← hu, hmk_fst a₂.1 a₂.2 b h₂]
        · ext ⟨⟩
          change pullback.snd (c₀.ι.app a₂.1 ≫ φ) f (P.map u (mkPt a₁.1 a₁.2 b h₁)) =
            pullback.snd (c₀.ι.app a₂.1 ≫ φ) f (mkPt a₂.1 a₂.2 b h₂)
          rw [← types_comp_apply (P.map u), Limits.pullbackDiagram_map_snd,
            hmk_snd a₁.1 a₁.2 b h₁, hmk_snd a₂.1 a₂.2 b h₂]
      exact ConcreteCategory.congr_hom hm PUnit.unit
    | refl _ =>
      intro _ _ _
      rfl
    | symm _ _ _ ih =>
      intro b h₁ h₂
      exact (ih b h₂ h₁).symm
    | trans _ y _ h₁₂ _ ih₁ ih₂ =>
      intro b h₁ h₃
      have h₂ : φ (c₀.ι.app y.1 y.2) = f b := by
        rw [← eq_of_colimitTypeRel_eqvGen c₀ h₁₂]
        exact h₁
      exact (ih₁ b h₁ h₂).trans (ih₂ b h₂ h₃)
  have hbij : Function.Bijective d := by
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨j₁, p₁, rfl⟩ := Types.jointly_surjective P (colimit.isColimit P) z₁
      obtain ⟨j₂, p₂, rfl⟩ := Types.jointly_surjective P (colimit.isColimit P) z₂
      let fst₁ := pullback.fst (c₀.ι.app j₁ ≫ φ) f
      let snd₁ := pullback.snd (c₀.ι.app j₁ ≫ φ) f
      let fst₂ := pullback.fst (c₀.ι.app j₂ ≫ φ) f
      let snd₂ := pullback.snd (c₀.ι.app j₂ ≫ φ) f
      have hd₁ : d (colimit.ι P j₁ p₁) = c.ι.app j₁ p₁ :=
        (types_comp_apply _ _ p₁).symm.trans
          (ConcreteCategory.congr_hom (Limits.ι_pullbackColimitComparison G c₀ φ f j₁) p₁)
      have hd₂ : d (colimit.ι P j₂ p₂) = c.ι.app j₂ p₂ :=
        (types_comp_apply _ _ p₂).symm.trans
          (ConcreteCategory.congr_hom (Limits.ι_pullbackColimitComparison G c₀ φ f j₂) p₂)
      have hceq : (c.ι.app j₁ p₁ : pullback φ f) = c.ι.app j₂ p₂ := hd₁.symm.trans (hz.trans hd₂)
      have hb : snd₁ p₁ = snd₂ p₂ := by
        have h1 := (types_comp_apply _ _ p₁).symm.trans
          (ConcreteCategory.congr_hom (Limits.pullbackCocone_ι_snd G c₀ φ f j₁) p₁)
        have h2 := (types_comp_apply _ _ p₂).symm.trans
          (ConcreteCategory.congr_hom (Limits.pullbackCocone_ι_snd G c₀ φ f j₂) p₂)
        exact h1.symm.trans ((congrArg (pullback.snd φ f) hceq).trans h2)
      have hx : (c₀.ι.app j₁ (fst₁ p₁) : c₀.pt) = c₀.ι.app j₂ (fst₂ p₂) := by
        have h1 := (types_comp_apply _ _ p₁).symm.trans
          (ConcreteCategory.congr_hom (Limits.pullbackCocone_ι_fst G c₀ φ f j₁) p₁)
        have h2 := (types_comp_apply _ _ p₂).symm.trans
          (ConcreteCategory.congr_hom (Limits.pullbackCocone_ι_fst G c₀ φ f j₂) p₂)
        exact h1.symm.trans ((congrArg (pullback.fst φ f) hceq).trans h2)
      let eColim := IsColimit.coconePointUniqueUpToIso (colimit.isColimit G) hc₀
      have hcolim_eq : colimit.ι G j₁ (fst₁ p₁) = colimit.ι G j₂ (fst₂ p₂) := by
        apply ((isIso_iff_bijective eColim.hom).1 inferInstance).1
        have hi₁ := (types_comp_apply _ _ (fst₁ p₁)).symm.trans
          (ConcreteCategory.congr_hom
            (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit G) hc₀ j₁)
            (fst₁ p₁))
        have hi₂ := (types_comp_apply _ _ (fst₂ p₂)).symm.trans
          (ConcreteCategory.congr_hom
            (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit G) hc₀ j₂)
            (fst₂ p₂))
        exact hi₁.trans (hx.trans hi₂.symm)
      have hrel := Types.colimit_eq hcolim_eq
      have hp₁_cond : φ (c₀.ι.app j₁ (fst₁ p₁)) = f (snd₁ p₁) :=
        ConcreteCategory.congr_hom (pullback.condition (f := c₀.ι.app j₁ ≫ φ) (g := f)) p₁
      have hp₁_b : φ (c₀.ι.app j₁ (fst₁ p₁)) = f (snd₂ p₂) := hb ▸ hp₁_cond
      have hp₂_b : φ (c₀.ι.app j₂ (fst₂ p₂)) = f (snd₂ p₂) :=
        ConcreteCategory.congr_hom (pullback.condition (f := c₀.ι.app j₂ ≫ φ) (g := f)) p₂
      have hmk_b : ∀ {b₁ b₂ : B} (_ : b₁ = b₂) (h₁ : φ (c₀.ι.app j₁ (fst₁ p₁)) = f b₁)
          (h₂ : φ (c₀.ι.app j₁ (fst₁ p₁)) = f b₂),
          mkPt j₁ (fst₁ p₁) b₁ h₁ = mkPt j₁ (fst₁ p₁) b₂ h₂ := by
        rintro _ _ rfl _ _; rfl
      rw [← hmk_eq p₁, ← hmk_eq p₂, hmk_b hb hp₁_cond hp₁_b]
      exact heqv hrel (snd₂ p₂) hp₁_b hp₂_b
    · obtain ⟨j, x, hx⟩ := Types.jointly_surjective G hc₀ (pullback.fst φ f q)
      have hcond : φ (c₀.ι.app j x) = f (pullback.snd φ f q) := by
        rw [hx]
        exact ConcreteCategory.congr_hom (pullback.condition (f := φ) (g := f)) q
      let p : P.obj j := mkPt j x (pullback.snd φ f q) hcond
      refine ⟨colimit.ι P j p, ?_⟩
      have hd : d (colimit.ι P j p) = c.ι.app j p :=
        (types_comp_apply _ _ p).symm.trans
          (ConcreteCategory.congr_hom (Limits.ι_pullbackColimitComparison G c₀ φ f j) p)
      rw [hd]
      let m₁ : PUnit.{u + 1} ⟶ pullback φ f := ↾fun _ ↦ c.ι.app j p
      let m₂ : PUnit.{u + 1} ⟶ pullback φ f := ↾fun _ ↦ q
      have hm : m₁ = m₂ := by
        apply pullback.hom_ext
        · ext ⟨⟩
          change pullback.fst φ f (c.ι.app j p) = pullback.fst φ f q
          dsimp only [p]
          rw [← types_comp_apply (c.ι.app j), Limits.pullbackCocone_ι_fst, types_comp_apply,
            hmk_fst j x (pullback.snd φ f q) hcond, hx]
        · ext ⟨⟩
          change pullback.snd φ f (c.ι.app j p) = pullback.snd φ f q
          dsimp only [p]
          rw [← types_comp_apply (c.ι.app j), Limits.pullbackCocone_ι_snd,
            hmk_snd j x (pullback.snd φ f q) hcond]
      exact ConcreteCategory.congr_hom hm PUnit.unit
  have : IsIso d := (isIso_iff_bijective d).2 hbij
  exact IsColimit.ofIsoColimit (colimit.isColimit P)
    (Cocone.ext (asIso d) fun j ↦ Limits.ι_pullbackColimitComparison G c₀ φ f j)

/-- **General proper-surjection sigma pullback quotient lemma in `TopCat.{u}`**: for any indexed
family `g : ∀ i : ι, E i ⟶ Z` in `TopCat.{u}` whose sigma map `p ↦ g p.1 p.2` is proper and
surjective, and any morphisms `φ : Z ⟶ A` and `f : B ⟶ A` in `TopCat.{u}` (with no separation
assumptions on `A` or `B`), the pulled-back sigma map
`(Σ i : ι, pullback (g i ≫ φ) f) → pullback φ f` is a topological quotient map. -/
theorem isQuotientMap_pullback_sigma_of_isProperMap {ι : Type u} {E : ι → TopCat.{u}}
    {Z : TopCat.{u}} (g : ∀ i : ι, E i ⟶ Z)
    (hprop : IsProperMap (fun p : Σ i : ι, E i ↦ g p.1 p.2))
    (hsurj : Function.Surjective (fun p : Σ i : ι, E i ↦ g p.1 p.2))
    {A B : TopCat.{u}} (φ : Z ⟶ A) (f : B ⟶ A) :
    Topology.IsQuotientMap
      (fun p : Σ i : ι, ↑(pullback (g i ≫ φ) f) ↦
        pullback.map (g p.1 ≫ φ) f φ f (g p.1) (𝟙 B) (𝟙 A)
          (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp]) p.2) := by
  let P (i : ι) := pullback (g i ≫ φ) f
  let ιP (i : ι) : P i ⟶ pullback φ f :=
    pullback.map (g i ≫ φ) f φ f (g i) (𝟙 B) (𝟙 A)
      (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
  let π : (Σ i : ι, E i) → Z := fun p ↦ g p.1 p.2
  let FP := { r : ↑(pullback φ f) × (Σ i : ι, E i) // pullback.fst φ f r.1 = π r.2 }
  have hfp_prop : IsProperMap (fun r : FP ↦ r.1.1) :=
    hprop.fiberProd_fst (pullback.fst φ f).hom.continuous
  have hfp_surj : Function.Surjective (fun r : FP ↦ r.1.1) := fun z ↦ by
    obtain ⟨p, hp⟩ := hsurj (pullback.fst φ f z)
    exact ⟨⟨(z, p), hp.symm⟩, rfl⟩
  have hfp_quot : Topology.IsQuotientMap (fun r : FP ↦ r.1.1) :=
    hfp_prop.isClosedMap.isQuotientMap hfp_prop.continuous hfp_surj
  let dist : ↑(pullback φ f) × (Σ i : ι, E i) ≃ₜ Σ i : ι, E i × ↑(pullback φ f) :=
    (Homeomorph.prodComm (↑(pullback φ f)) (Σ i : ι, E i)).trans Homeomorph.sigmaProdDistrib
  let S := { s : Σ i : ι, E i × ↑(pullback φ f) // pullback.fst φ f s.2.2 = g s.1 s.2.1 }
  let toS : FP → S := fun r ↦ ⟨dist r.1, r.2⟩
  have htoS_cont : Continuous toS :=
    (dist.continuous.comp continuous_subtype_val).subtype_mk _
  let β : S → Σ i : ι, ↑(P i) := fun s ↦
    ⟨s.1.1, (pullbackIsoProdSubtype (g s.1.1 ≫ φ) f).inv
      ⟨(s.1.2.1, pullback.snd φ f s.1.2.2), by
        change φ (g s.1.1 s.1.2.1) = f (pullback.snd φ f s.1.2.2)
        rw [← s.2]
        exact ConcreteCategory.congr_hom (pullback.condition (f := φ) (g := f)) s.1.2.2⟩⟩
  have hβ_cont : Continuous β := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨i₀, y₀, z₀⟩, hs₀⟩
    let U : Set (Σ i : ι, E i × ↑(pullback φ f)) := Set.range (Sigma.mk i₀)
    have hU_open : IsOpen U := isOpen_sigma_iff.2 fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        convert isOpen_univ
        ext x; simp [U]
      · convert isOpen_empty
        ext x
        simp only [Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists,
          U]
        intro a ha
        exact hi (congrArg Sigma.fst ha).symm
    let V : Set S := Subtype.val ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage continuous_subtype_val
    have hV_mem : (⟨⟨i₀, y₀, z₀⟩, hs₀⟩ : S) ∈ V := ⟨(y₀, z₀), rfl⟩
    classical
    let proj : (Σ i : ι, E i × ↑(pullback φ f)) → E i₀ × ↑(pullback φ f) :=
      fun s ↦ if h : s.1 = i₀ then h ▸ s.2 else (y₀, z₀)
    have hproj_cont : Continuous proj := continuous_sigma fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have hid : (fun x : E i × ↑(pullback φ f) ↦ proj ⟨i, x⟩) = id := by
          funext x; simp [proj]
        rw [hid]
        exact continuous_id
      · have hconst : (fun x : E i × ↑(pullback φ f) ↦ proj ⟨i, x⟩) = fun _ ↦ (y₀, z₀) := by
          funext x; simp [proj, hi]
        rw [hconst]
        exact continuous_const
    let localSub : S → { pair : E i₀ × ↑(pullback φ f) //
        (g i₀ ≫ φ) pair.1 = f (pullback.snd φ f pair.2) } :=
      fun s ↦
        if h : s.1.1 = i₀ then
          ⟨h ▸ s.1.2, by
            rcases s with ⟨⟨i, y, z⟩, hs⟩
            dsimp at h; subst h
            change φ (g i y) = f (pullback.snd φ f z)
            rw [← hs]
            exact ConcreteCategory.congr_hom (pullback.condition (f := φ) (g := f)) z⟩
        else
          ⟨(y₀, z₀), by
            change φ (g i₀ y₀) = f (pullback.snd φ f z₀)
            rw [← hs₀]
            exact ConcreteCategory.congr_hom (pullback.condition (f := φ) (g := f)) z₀⟩
    have hlocalSub_contOn : ContinuousOn localSub V := by
      rw [IsEmbedding.subtypeVal.continuousOn_iff]
      refine ContinuousOn.congr (f := fun s : S ↦ proj s.1)
        ((hproj_cont.comp continuous_subtype_val).continuousOn) ?_
      rintro ⟨⟨i, y, z⟩, _⟩ ⟨_, hU⟩
      have hi : i = i₀ := (congrArg Sigma.fst hU).symm
      subst hi; simp [localSub, proj]
    let liftI₀ : { pair : E i₀ × ↑(pullback φ f) //
        (g i₀ ≫ φ) pair.1 = f (pullback.snd φ f pair.2) } → ↑(P i₀) :=
      fun pair ↦ (pullbackIsoProdSubtype (g i₀ ≫ φ) f).inv
        ⟨(pair.1.1, pullback.snd φ f pair.1.2), pair.2⟩
    have hliftI₀_cont : Continuous liftI₀ :=
      (pullbackIsoProdSubtype (g i₀ ≫ φ) f).inv.hom.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          ((pullback.snd φ f).hom.continuous.comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
    have hβ_contOn : ContinuousOn β V := by
      refine ContinuousOn.congr (f := fun s : S ↦ (⟨i₀, liftI₀ (localSub s)⟩ : Σ i, ↑(P i)))
        (((continuous_sigmaMk (σ := fun i : ι ↦ ↑(P i))).comp hliftI₀_cont).comp_continuousOn
          hlocalSub_contOn) ?_
      rintro ⟨⟨i, y, z⟩, _⟩ ⟨_, hU⟩
      have hi : i = i₀ := (congrArg Sigma.fst hU).symm
      subst hi; simp [β, liftI₀, localSub]
    exact hβ_contOn.continuousAt (hV_open.mem_nhds hV_mem)
  let q : (Σ i : ι, ↑(P i)) → ↑(pullback φ f) := fun p ↦ ιP p.1 p.2
  have hq_cont : Continuous q := continuous_sigma fun i ↦ (ιP i).hom.continuous
  have hcomp : q ∘ (β ∘ toS) = fun r : FP ↦ r.1.1 := by
    funext ⟨⟨z, ⟨i, y⟩⟩, hr⟩
    have hr' : pullback.fst φ f z = g i y := hr
    have htoS_val : toS ⟨⟨z, ⟨i, y⟩⟩, hr⟩ = ⟨⟨i, (y, z)⟩, hr⟩ := rfl
    change q (β (toS ⟨⟨z, ⟨i, y⟩⟩, hr⟩)) = z
    rw [htoS_val]
    let ptSub : { pair : E i × B // (g i ≫ φ) pair.1 = f pair.2 } :=
      ⟨(y, pullback.snd φ f z), by
        change φ (g i y) = f (pullback.snd φ f z)
        rw [← hr']
        exact ConcreteCategory.congr_hom (pullback.condition (f := φ) (g := f)) z⟩
    change ιP i ((pullbackIsoProdSubtype (g i ≫ φ) f).inv ptSub) = z
    apply (TopCat.homeoOfIso (pullbackIsoProdSubtype φ f)).injective
    change (pullbackIsoProdSubtype φ f).hom
        (ιP i ((pullbackIsoProdSubtype (g i ≫ φ) f).inv ptSub)) =
      (pullbackIsoProdSubtype φ f).hom z
    rw [pullbackIsoProdSubtype_hom_apply, pullbackIsoProdSubtype_hom_apply]
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      change (ιP i ≫ pullback.fst φ f) ((pullbackIsoProdSubtype (g i ≫ φ) f).inv ptSub) = _
      have hfst : ιP i ≫ pullback.fst φ f = pullback.fst (g i ≫ φ) f ≫ g i := by simp [ιP]
      rw [hfst, ConcreteCategory.comp_apply, pullbackIsoProdSubtype_inv_fst_apply]
      exact hr'.symm
    · dsimp
      change (ιP i ≫ pullback.snd φ f) ((pullbackIsoProdSubtype (g i ≫ φ) f).inv ptSub) = _
      have hsnd : ιP i ≫ pullback.snd φ f = pullback.snd (g i ≫ φ) f := by simp [ιP]
      rw [hsnd, pullbackIsoProdSubtype_inv_snd_apply]
  exact Topology.IsQuotientMap.of_comp (hβ_cont.comp htoS_cont) hq_cont (hcomp ▸ hfp_quot)

/-- Canonical sigma cover `(Σ j : J, D.obj j) → c₀.pt` induced by the legs of a cocone `c₀` in
`TopCat.{u}`. -/
abbrev coconeSigmaCover {J : Type u} [SmallCategory J] {D : J ⥤ TopCat.{u}} (c₀ : Cocone D)
    (p : Σ j : J, ↑(D.obj j)) : ↑c₀.pt :=
  c₀.ι.app p.1 p.2

/-- If `D : J ⥤ TopCat.{u}` has colimit cocone `c₀` and `coconeSigmaCover c₀` is proper, then for
any morphisms `φ : c₀.pt ⟶ A` and `f : B ⟶ A` in `TopCat.{u}`, the pulled-back sigma cover
`coconeSigmaCover (Limits.pullbackCocone D c₀ φ f)` is a topological quotient map. -/
theorem isQuotientMap_pullbackCocone_sigma {J : Type u} [SmallCategory J] {D : J ⥤ TopCat.{u}}
    {c₀ : Cocone D} (hc₀ : IsColimit c₀) (hprop : IsProperMap (coconeSigmaCover c₀))
    {A B : TopCat.{u}} (φ : c₀.pt ⟶ A) (f : B ⟶ A) :
    Topology.IsQuotientMap (coconeSigmaCover (Limits.pullbackCocone D c₀ φ f)) := by
  have hsurj : Function.Surjective (coconeSigmaCover c₀) := by
    intro y
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective (D ⋙ forget TopCat)
      (isColimitOfPreserves (forget TopCat) hc₀) y
    exact ⟨⟨j, x⟩, hx⟩
  exact isQuotientMap_pullback_sigma_of_isProperMap (fun j ↦ c₀.ι.app j) hprop hsurj φ f

/-- **Proper-cover pullback-colimit theorem in `TopCat.{u}`**: if `D : J ⥤ TopCat.{u}` has colimit
cocone `c₀` and `coconeSigmaCover c₀` is proper, then for any morphisms `φ : c₀.pt ⟶ A` and
`f : B ⟶ A` in `TopCat.{u}`, `Limits.pullbackCocone D c₀ φ f` is a colimit cocone in `TopCat.{u}`.
No separation assumptions on `A` or `B` are needed. -/
def isColimitPullbackCoconeOfIsProperMap {J : Type u} [SmallCategory J] {D : J ⥤ TopCat.{u}}
    {c₀ : Cocone D} (hc₀ : IsColimit c₀) (hprop : IsProperMap (coconeSigmaCover c₀))
    {A B : TopCat.{u}} (φ : c₀.pt ⟶ A) (f : B ⟶ A) :
    IsColimit (Limits.pullbackCocone D c₀ φ f) := by
  let F := forget TopCat.{u}
  let P := Limits.pullbackDiagram D c₀ φ f
  let c := Limits.pullbackCocone D c₀ φ f
  let G : J ⥤ Type u := D ⋙ F
  let c₀_set : Cocone G := F.mapCocone c₀
  let hc₀_set : IsColimit c₀_set := isColimitOfPreserves F hc₀
  let P_set := Limits.pullbackDiagram G c₀_set (F.map φ) (F.map f)
  let c_set := Limits.pullbackCocone G c₀_set (F.map φ) (F.map f)
  have hcomp_eq (j : J) : F.map (c₀.ι.app j ≫ φ) = c₀_set.ι.app j ≫ F.map φ := F.map_comp _ _
  let eComp (j : J) : (P ⋙ F).obj j ≅ P_set.obj j :=
    PreservesPullback.iso F (c₀.ι.app j ≫ φ) f ≪≫ pullback.congrHom (hcomp_eq j) rfl
  have heComp_fst (j : J) :
      (eComp j).hom ≫ pullback.fst (c₀_set.ι.app j ≫ F.map φ) (F.map f) =
        F.map (pullback.fst (c₀.ι.app j ≫ φ) f) := by
    have hmap : (pullback.congrHom (hcomp_eq j) (rfl : F.map f = F.map f)).hom ≫
        pullback.fst (c₀_set.ι.app j ≫ F.map φ) (F.map f) =
        pullback.fst (F.map (c₀.ι.app j ≫ φ)) (F.map f) := by simp
    rw [Iso.trans_hom, Category.assoc, hmap, PreservesPullback.iso_hom_fst]
  have heComp_snd (j : J) :
      (eComp j).hom ≫ pullback.snd (c₀_set.ι.app j ≫ F.map φ) (F.map f) =
        F.map (pullback.snd (c₀.ι.app j ≫ φ) f) := by
    have hmap : (pullback.congrHom (hcomp_eq j) (rfl : F.map f = F.map f)).hom ≫
        pullback.snd (c₀_set.ι.app j ≫ F.map φ) (F.map f) =
        pullback.snd (F.map (c₀.ι.app j ≫ φ)) (F.map f) := by simp
    rw [Iso.trans_hom, Category.assoc, hmap, PreservesPullback.iso_hom_snd]
  let hP_iso : P ⋙ F ≅ P_set :=
    NatIso.ofComponents eComp fun {j₁ j₂} u ↦ by
      apply pullback.hom_ext
      · change (F.map (P.map u) ≫ (eComp j₂).hom) ≫ _ = ((eComp j₁).hom ≫ P_set.map u) ≫ _
        rw [Category.assoc, heComp_fst, ← F.map_comp, Limits.pullbackDiagram_map_fst, F.map_comp,
          Category.assoc, Limits.pullbackDiagram_map_fst, ← Category.assoc, heComp_fst]
        rfl
      · change (F.map (P.map u) ≫ (eComp j₂).hom) ≫ _ = ((eComp j₁).hom ≫ P_set.map u) ≫ _
        rw [Category.assoc, heComp_snd, ← F.map_comp, Limits.pullbackDiagram_map_snd,
          Category.assoc, Limits.pullbackDiagram_map_snd, heComp_snd]
  let hc_types_raw := isColimit_pullbackCocone_types G c₀_set hc₀_set (F.map φ) (F.map f)
  let hc_forget : IsColimit (F.mapCocone c) :=
    (IsColimit.equivOfNatIsoOfIso hP_iso (F.mapCocone c) c_set
      (Cocone.ext (PreservesPullback.iso F φ f) fun j ↦ by
        apply pullback.hom_ext
        · change ((eComp j).inv ≫ F.map (c.ι.app j)) ≫ (PreservesPullback.iso F φ f).hom ≫
              pullback.fst (F.map φ) (F.map f) =
            c_set.ι.app j ≫ pullback.fst (F.map φ) (F.map f)
          rw [PreservesPullback.iso_hom_fst, Category.assoc, ← F.map_comp,
            Limits.pullbackCocone_ι_fst, F.map_comp, Limits.pullbackCocone_ι_fst, Iso.inv_comp_eq,
            ← Category.assoc, heComp_fst]
          rfl
        · change ((eComp j).inv ≫ F.map (c.ι.app j)) ≫ (PreservesPullback.iso F φ f).hom ≫
              pullback.snd (F.map φ) (F.map f) =
            c_set.ι.app j ≫ pullback.snd (F.map φ) (F.map f)
          rw [PreservesPullback.iso_hom_snd, Category.assoc, ← F.map_comp,
            Limits.pullbackCocone_ι_snd, Limits.pullbackCocone_ι_snd, Iso.inv_comp_eq,
            heComp_snd])).symm hc_types_raw
  have hquot := isQuotientMap_pullbackCocone_sigma hc₀ hprop φ f
  refine ((TopCat.nonempty_isColimit_iff_eq_coinduced c hc_forget).2 ?_).some
  refine TopologicalSpace.ext_iff.2 fun U ↦ ?_
  rw [← hquot.isOpen_preimage, isOpen_sigma_iff, isOpen_iSup_iff]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- Under the hypotheses of `isColimitPullbackCoconeOfIsProperMap`, the canonical comparison
morphism `colimit (pullbackDiagram D c₀ φ f) ⟶ pullback φ f` in `TopCat.{u}` is an isomorphism. -/
theorem isIso_pullbackColimitComparison_of_isProperMap {J : Type u} [SmallCategory J]
    {D : J ⥤ TopCat.{u}} {c₀ : Cocone D} (hc₀ : IsColimit c₀)
    (hprop : IsProperMap (coconeSigmaCover c₀))
    {A B : TopCat.{u}} (φ : c₀.pt ⟶ A) (f : B ⟶ A) :
    IsIso (Limits.pullbackColimitComparison D c₀ φ f) := by
  let hc := isColimitPullbackCoconeOfIsProperMap hc₀ hprop φ f
  have heq : Limits.pullbackColimitComparison D c₀ φ f =
      (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc).hom := by
    apply colimit.hom_ext
    intro j
    simp
  rw [heq]
  infer_instance

end ProperPullbackColimit

end TopCat

namespace DeltaGenerated

private abbrev pullbackConeDelta {Z A B : DeltaGenerated.{u}} (g : Z ⟶ A) (f : B ⟶ A)
    (hP : DeltaGeneratedSpace ↑(pullback (deltaGeneratedToTop.map g)
      (deltaGeneratedToTop.map f))) : PullbackCone g f :=
  let ι := deltaGeneratedToTop.{u}
  let ff := fullyFaithfulDeltaGeneratedToTop.{u}
  let PΔ : DeltaGenerated.{u} := ⟨pullback (ι.map g) (ι.map f), hP⟩
  PullbackCone.mk
    (ff.preimage (X := PΔ) (Y := Z) (pullback.fst (ι.map g) (ι.map f)))
    (ff.preimage (X := PΔ) (Y := B) (pullback.snd (ι.map g) (ι.map f)))
    (ff.map_injective (by
      rw [ι.map_comp, ι.map_comp, ff.map_preimage, ff.map_preimage]
      exact pullback.condition))

private def isLimitPullbackConeDelta {Z A B : DeltaGenerated.{u}} (g : Z ⟶ A) (f : B ⟶ A)
    (hP : DeltaGeneratedSpace ↑(pullback (deltaGeneratedToTop.map g)
      (deltaGeneratedToTop.map f))) : IsLimit (pullbackConeDelta g f hP) := by
  let ι := deltaGeneratedToTop.{u}
  let ff := fullyFaithfulDeltaGeneratedToTop.{u}
  let PΔ : DeltaGenerated.{u} := ⟨pullback (ι.map g) (ι.map f), hP⟩
  have hfst : ι.map (pullbackConeDelta g f hP).fst = pullback.fst (ι.map g) (ι.map f) :=
    ff.map_preimage (X := PΔ) (Y := Z) (pullback.fst (ι.map g) (ι.map f))
  have hsnd : ι.map (pullbackConeDelta g f hP).snd = pullback.snd (ι.map g) (ι.map f) :=
    ff.map_preimage (X := PΔ) (Y := B) (pullback.snd (ι.map g) (ι.map f))
  exact PullbackCone.IsLimit.mk (pullbackConeDelta g f hP).condition
    (fun s ↦ ff.preimage (X := s.pt) (Y := PΔ)
      (pullback.lift (ι.map s.fst) (ι.map s.snd) (by
        rw [← ι.map_comp, ← ι.map_comp, s.condition])))
    (fun s ↦ ff.map_injective (by
      rw [ι.map_comp, hfst, ff.map_preimage (X := s.pt) (Y := PΔ), pullback.lift_fst]))
    (fun s ↦ ff.map_injective (by
      rw [ι.map_comp, hsnd, ff.map_preimage (X := s.pt) (Y := PΔ), pullback.lift_snd]))
    (fun s m hm₁ hm₂ ↦ ff.map_injective (by
      apply pullback.hom_ext
      · rw [ff.map_preimage (X := s.pt) (Y := PΔ), pullback.lift_fst, ← hm₁, ι.map_comp, hfst]
      · rw [ff.map_preimage (X := s.pt) (Y := PΔ), pullback.lift_snd, ← hm₂, ι.map_comp, hsnd]))

/-- When a `TopCat.{u}` pullback of morphisms in `DeltaGenerated.{u}` is itself a
`DeltaGeneratedSpace`, `deltaGeneratedToTop` preserves that pullback up to canonical isomorphism. -/
def isoPullbackToTop {Z A B : DeltaGenerated.{u}} (g : Z ⟶ A) (f : B ⟶ A)
    (hP : DeltaGeneratedSpace ↑(pullback (deltaGeneratedToTop.map g)
      (deltaGeneratedToTop.map f))) :
    deltaGeneratedToTop.obj (pullback g f) ≅
      pullback (deltaGeneratedToTop.map g) (deltaGeneratedToTop.map f) :=
  deltaGeneratedToTop.mapIso
    ((limit.isLimit (cospan g f)).conePointUniqueUpToIso (isLimitPullbackConeDelta g f hP))

@[reassoc]
private lemma isoPullbackToTop_hom_fst {Z A B : DeltaGenerated.{u}} (g : Z ⟶ A) (f : B ⟶ A)
    (hP : DeltaGeneratedSpace ↑(pullback (deltaGeneratedToTop.map g)
      (deltaGeneratedToTop.map f))) :
    (isoPullbackToTop g f hP).hom ≫
      pullback.fst (deltaGeneratedToTop.map g) (deltaGeneratedToTop.map f) =
      deltaGeneratedToTop.map (pullback.fst g f) := by
  let ι := deltaGeneratedToTop.{u}
  let ff := fullyFaithfulDeltaGeneratedToTop.{u}
  let PΔ : DeltaGenerated.{u} := ⟨pullback (ι.map g) (ι.map f), hP⟩
  have hfst : pullback.fst (ι.map g) (ι.map f) = ι.map (pullbackConeDelta g f hP).fst :=
    (ff.map_preimage (X := PΔ) (Y := Z) (pullback.fst (ι.map g) (ι.map f))).symm
  change ι.map ((limit.isLimit (cospan g f)).conePointUniqueUpToIso
      (isLimitPullbackConeDelta g f hP)).hom ≫ pullback.fst (ι.map g) (ι.map f) =
    ι.map (pullback.fst g f)
  rw [hfst, ← ι.map_comp]
  congr 1
  exact IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (cospan g f))
    (isLimitPullbackConeDelta g f hP) WalkingCospan.left

@[reassoc]
private lemma isoPullbackToTop_hom_snd {Z A B : DeltaGenerated.{u}} (g : Z ⟶ A) (f : B ⟶ A)
    (hP : DeltaGeneratedSpace ↑(pullback (deltaGeneratedToTop.map g)
      (deltaGeneratedToTop.map f))) :
    (isoPullbackToTop g f hP).hom ≫
      pullback.snd (deltaGeneratedToTop.map g) (deltaGeneratedToTop.map f) =
      deltaGeneratedToTop.map (pullback.snd g f) := by
  let ι := deltaGeneratedToTop.{u}
  let ff := fullyFaithfulDeltaGeneratedToTop.{u}
  let PΔ : DeltaGenerated.{u} := ⟨pullback (ι.map g) (ι.map f), hP⟩
  have hsnd : pullback.snd (ι.map g) (ι.map f) = ι.map (pullbackConeDelta g f hP).snd :=
    (ff.map_preimage (X := PΔ) (Y := B) (pullback.snd (ι.map g) (ι.map f))).symm
  change ι.map ((limit.isLimit (cospan g f)).conePointUniqueUpToIso
      (isLimitPullbackConeDelta g f hP)).hom ≫ pullback.snd (ι.map g) (ι.map f) =
    ι.map (pullback.snd g f)
  rw [hsnd, ← ι.map_comp]
  congr 1
  exact IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit (cospan g f))
    (isLimitPullbackConeDelta g f hP) WalkingCospan.right

/-- **General `DeltaGenerated.{u}` pullback-colimit criterion**: if `D : J ⥤ DeltaGenerated.{u}`
and `c₀ : Cocone D` satisfy `IsIso` on the naive `TopCat.{u}` pullback-colimit comparison, and both
the total naive pullback and every diagram naive pullback are `DeltaGeneratedSpace`, then
`Limits.pullbackColimitComparison D c₀ φ f` is an isomorphism in `DeltaGenerated.{u}`. -/
theorem isIso_pullbackColimitComparison_of_toTop {J : Type u} [SmallCategory J]
    (D : J ⥤ DeltaGenerated.{u}) (c₀ : Cocone D) {A B : DeltaGenerated.{u}}
    (φ : c₀.pt ⟶ A) (f : B ⟶ A)
    (hTop : IsIso (Limits.pullbackColimitComparison
      (D ⋙ deltaGeneratedToTop) (deltaGeneratedToTop.mapCocone c₀)
      (deltaGeneratedToTop.map φ) (deltaGeneratedToTop.map f)))
    (htot : DeltaGeneratedSpace ↑(pullback
      (deltaGeneratedToTop.map φ) (deltaGeneratedToTop.map f)))
    (hΔ : ∀ j : J, DeltaGeneratedSpace ↑(pullback
      (deltaGeneratedToTop.map (c₀.ι.app j ≫ φ)) (deltaGeneratedToTop.map f))) :
    IsIso (Limits.pullbackColimitComparison D c₀ φ f) := by
  let ι := deltaGeneratedToTop.{u}
  let PΔ := Limits.pullbackDiagram D c₀ φ f
  let Ptop := Limits.pullbackDiagram (D ⋙ ι) (ι.mapCocone c₀) (ι.map φ) (ι.map f)
  have hcomp_eq (j : J) : ι.map (c₀.ι.app j ≫ φ) = (ι.mapCocone c₀).ι.app j ≫ ι.map φ :=
    ι.map_comp _ _
  let eComp (j : J) : ι.obj (PΔ.obj j) ≅ Ptop.obj j :=
    isoPullbackToTop (c₀.ι.app j ≫ φ) f (hΔ j) ≪≫ pullback.congrHom (hcomp_eq j) rfl
  have heComp_fst (j : J) :
      (eComp j).hom ≫ pullback.fst ((ι.mapCocone c₀).ι.app j ≫ ι.map φ) (ι.map f) =
        ι.map (pullback.fst (c₀.ι.app j ≫ φ) f) := by
    have hmap : (pullback.congrHom (hcomp_eq j) (rfl : ι.map f = ι.map f)).hom ≫
        pullback.fst ((ι.mapCocone c₀).ι.app j ≫ ι.map φ) (ι.map f) =
        pullback.fst (ι.map (c₀.ι.app j ≫ φ)) (ι.map f) := by simp
    rw [Iso.trans_hom, Category.assoc, hmap, isoPullbackToTop_hom_fst]
  have heComp_snd (j : J) :
      (eComp j).hom ≫ pullback.snd ((ι.mapCocone c₀).ι.app j ≫ ι.map φ) (ι.map f) =
        ι.map (pullback.snd (c₀.ι.app j ≫ φ) f) := by
    have hmap : (pullback.congrHom (hcomp_eq j) (rfl : ι.map f = ι.map f)).hom ≫
        pullback.snd ((ι.mapCocone c₀).ι.app j ≫ ι.map φ) (ι.map f) =
        pullback.snd (ι.map (c₀.ι.app j ≫ φ)) (ι.map f) := by simp
    rw [Iso.trans_hom, Category.assoc, hmap, isoPullbackToTop_hom_snd]
  let eDiag : PΔ ⋙ ι ≅ Ptop :=
    NatIso.ofComponents eComp fun {j₁ j₂} u ↦ by
      apply pullback.hom_ext
      · change (ι.map (PΔ.map u) ≫ (eComp j₂).hom) ≫ _ = ((eComp j₁).hom ≫ Ptop.map u) ≫ _
        rw [Category.assoc, heComp_fst, ← ι.map_comp, Limits.pullbackDiagram_map_fst, ι.map_comp,
          Category.assoc, Limits.pullbackDiagram_map_fst, ← Category.assoc, heComp_fst]
        rfl
      · change (ι.map (PΔ.map u) ≫ (eComp j₂).hom) ≫ _ = ((eComp j₁).hom ≫ Ptop.map u) ≫ _
        rw [Category.assoc, heComp_snd, ← ι.map_comp, Limits.pullbackDiagram_map_snd,
          Category.assoc, Limits.pullbackDiagram_map_snd, heComp_snd]
  let eTot := isoPullbackToTop φ f htot
  let eColim : ι.obj (colimit PΔ) ≅ colimit Ptop :=
    preservesColimitIso ι PΔ ≪≫ HasColimit.isoOfNatIso eDiag
  have hcomm : ι.map (Limits.pullbackColimitComparison D c₀ φ f) ≫ eTot.hom =
      eColim.hom ≫ Limits.pullbackColimitComparison (D ⋙ ι) (ι.mapCocone c₀)
        (ι.map φ) (ι.map f) := by
    apply (isColimitOfPreserves ι (colimit.isColimit PΔ)).hom_ext
    intro j
    have hL : ι.map (colimit.ι PΔ j) ≫ ι.map (Limits.pullbackColimitComparison D c₀ φ f) =
        ι.map ((Limits.pullbackCocone D c₀ φ f).ι.app j) := by
      rw [← ι.map_comp, Limits.ι_pullbackColimitComparison]
    have hR : ι.map (colimit.ι PΔ j) ≫ eColim.hom =
        (eComp j).hom ≫ colimit.ι Ptop j := by
      dsimp [eColim, eDiag]
      rw [← Category.assoc, ι_preservesColimitIso_hom, HasColimit.ι_isoOfNatIso_hom]
      rfl
    change (ι.map (colimit.ι PΔ j) ≫ ι.map (Limits.pullbackColimitComparison D c₀ φ f)) ≫
        eTot.hom =
      (ι.map (colimit.ι PΔ j) ≫ eColim.hom) ≫
        Limits.pullbackColimitComparison (D ⋙ ι) (ι.mapCocone c₀) (ι.map φ) (ι.map f)
    rw [hL, hR, Category.assoc, Limits.ι_pullbackColimitComparison]
    apply pullback.hom_ext
    · rw [Category.assoc, isoPullbackToTop_hom_fst, ← ι.map_comp, Limits.pullbackCocone_ι_fst,
        ι.map_comp, Category.assoc, Limits.pullbackCocone_ι_fst, ← Category.assoc, heComp_fst]
      rfl
    · rw [Category.assoc, isoPullbackToTop_hom_snd, ← ι.map_comp, Limits.pullbackCocone_ι_snd,
        Category.assoc, Limits.pullbackCocone_ι_snd, heComp_snd]
  have hIso_map : IsIso (ι.map (Limits.pullbackColimitComparison D c₀ φ f)) := by
    have hfac : ι.map (Limits.pullbackColimitComparison D c₀ φ f) =
        eColim.hom ≫ Limits.pullbackColimitComparison (D ⋙ ι) (ι.mapCocone c₀)
          (ι.map φ) (ι.map f) ≫ eTot.inv := by
      rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac]
    infer_instance
  exact isIso_of_reflects_iso (Limits.pullbackColimitComparison D c₀ φ f) ι

end DeltaGenerated

/-! ### 3. Pullbacks of Locally Finite Realizations in `TopCat` and `DeltaGenerated` -/

namespace SSet

section RealizationPullback

/-- For any locally finite simplicial set `X` (`[X.LocallyFinite]`) and continuous maps
`φ : |X| ⟶ A` and `f : B ⟶ A` in `TopCat.{u}`, the canonical comparison morphism from the colimit
of `pullbackDiagram (X.functorN ⋙ toTop) (toTop.mapCocone X.coconeN) φ f` to `pullback φ f` is an
isomorphism in `TopCat.{u}`. -/
theorem isIso_pullbackColimitComparison_functorN_toTop (X : SSet.{u}) [X.LocallyFinite]
    {A B : TopCat.{u}} (φ : |X| ⟶ A) (f : B ⟶ A) :
    IsIso (Limits.pullbackColimitComparison (X.functorN ⋙ toTop) (toTop.mapCocone X.coconeN)
      φ f) :=
  TopCat.isIso_pullbackColimitComparison_of_isProperMap
    (isColimitOfPreserves toTop X.isColimitCoconeN)
    ((isProperMap_nonDegenerateSubcomplexCover_iff_locallyFinite X).2 inferInstance) φ f

/-- For any locally finite nonsingular simplicial set `X` (`[X.LocallyFinite] [X.Nonsingular]`) and
maps `φ : |X| ⟶ A` and `f : B ⟶ A` in `TopCat.{u}`, the canonical comparison morphism over standard
simplices `X.functorN' ⋙ toTop` is an isomorphism in `TopCat.{u}`. -/
theorem isIso_pullbackColimitComparison_functorN'_toTop (X : SSet.{u}) [X.LocallyFinite]
    [X.Nonsingular] {A B : TopCat.{u}} (φ : |X| ⟶ A) (f : B ⟶ A) :
    IsIso (Limits.pullbackColimitComparison (X.functorN' ⋙ toTop)
      (toTop.mapCocone X.coconeN') φ f) :=
  TopCat.isIso_pullbackColimitComparison_of_isProperMap
    (isColimitOfPreserves toTop X.isColimitCoconeN')
    ((isProperMap_nonDegenerateStdCover_iff_locallyFinite X).2 inferInstance) φ f

/-- **Delta-generated descent from standard-simplex fiber products**: if `[X.LocallyFinite]` holds
and for every nondegenerate simplex `s : X.N` the naive `TopCat.{u}` pullback
`pullback (toTop.map (yonedaEquiv.symm s.simplex) ≫ φ) f` is a `DeltaGeneratedSpace`, then the
naive total pullback `pullback φ f` in `TopCat.{u}` is also a `DeltaGeneratedSpace`. -/
theorem deltaGeneratedSpace_pullback_toTop_of_stdSimplex (X : SSet.{u}) [X.LocallyFinite]
    {A B : TopCat.{u}} (φ : |X| ⟶ A) (f : B ⟶ A)
    (hΔ : ∀ s : X.N,
      DeltaGeneratedSpace ↑(pullback (toTop.map (yonedaEquiv.symm s.simplex) ≫ φ) f)) :
    DeltaGeneratedSpace ↑(pullback φ f) := by
  have hquot := TopCat.isQuotientMap_pullback_sigma_of_isProperMap
    (fun s : X.N ↦ toTop.map (yonedaEquiv.symm s.simplex))
    ((isProperMap_nonDegenerateStdCover_iff_locallyFinite X).2 inferInstance)
    (surjective_nonDegenerateStdCover X) φ f
  have : ∀ s : X.N,
      DeltaGeneratedSpace ↑(pullback (toTop.map (yonedaEquiv.symm s.simplex) ≫ φ) f) := hΔ
  exact hquot.isGeneratedBy

/-- **Delta-generated descent from monogenous-subcomplex fiber products**: if `[X.LocallyFinite]`
holds and for every `s : X.N` the naive `TopCat.{u}` pullback
`pullback (toTop.map s.subcomplex.ι ≫ φ) f` is a `DeltaGeneratedSpace`, then `pullback φ f` is a
`DeltaGeneratedSpace`. -/
theorem deltaGeneratedSpace_pullback_toTop_of_functorN (X : SSet.{u}) [X.LocallyFinite]
    {A B : TopCat.{u}} (φ : |X| ⟶ A) (f : B ⟶ A)
    (hΔ : ∀ s : X.N,
      DeltaGeneratedSpace ↑(pullback (toTop.map s.subcomplex.ι ≫ φ) f)) :
    DeltaGeneratedSpace ↑(pullback φ f) := by
  have hquot := TopCat.isQuotientMap_pullbackCocone_sigma
    (isColimitOfPreserves toTop X.isColimitCoconeN)
    ((isProperMap_nonDegenerateSubcomplexCover_iff_locallyFinite X).2 inferInstance) φ f
  have : ∀ s : X.N, DeltaGeneratedSpace
      ↑((Limits.pullbackDiagram (X.functorN ⋙ toTop) (toTop.mapCocone X.coconeN) φ f).obj s) := hΔ
  exact hquot.isGeneratedBy

/-- When `[X.LocallyFinite]` holds and each standard-simplex naive pullback is
`DeltaGeneratedSpace`, the coreflection counit on `pullback φ_top f_top` is an isomorphism in
`TopCat.{u}` (identifying `f^*(|X|) = f^*(|X|)^{naive}`). -/
theorem isIso_counit_pullback_toTop_of_stdSimplex (X : SSet.{u}) [X.LocallyFinite]
    {A B : DeltaGenerated.{u}} (φ : SSet.toDeltaGenerated.obj X ⟶ A) (f : B ⟶ A)
    (hΔ : ∀ s : X.N,
      DeltaGeneratedSpace ↑(pullback
        (toTop.map (yonedaEquiv.symm s.simplex) ≫ DeltaGenerated.deltaGeneratedToTop.map φ)
        (DeltaGenerated.deltaGeneratedToTop.map f))) :
    IsIso (DeltaGenerated.coreflectorAdjunction.counit.app
      (pullback (DeltaGenerated.deltaGeneratedToTop.map φ)
        (DeltaGenerated.deltaGeneratedToTop.map f))) := by
  let Ptop := pullback (DeltaGenerated.deltaGeneratedToTop.map φ)
    (DeltaGenerated.deltaGeneratedToTop.map f)
  have hP : DeltaGeneratedSpace ↑Ptop :=
    deltaGeneratedSpace_pullback_toTop_of_stdSimplex X _ _ hΔ
  let PΔ : DeltaGenerated.{u} := ⟨Ptop, hP⟩
  change IsIso (DeltaGenerated.coreflectorAdjunction.counit.app
    (DeltaGenerated.deltaGeneratedToTop.obj PΔ))
  have htri : DeltaGenerated.deltaGeneratedToTop.map
        (DeltaGenerated.coreflectorAdjunction.unit.app PΔ) ≫
      DeltaGenerated.coreflectorAdjunction.counit.app
        (DeltaGenerated.deltaGeneratedToTop.obj PΔ) = 𝟙 _ :=
    DeltaGenerated.coreflectorAdjunction.left_triangle_components PΔ
  have : IsIso (DeltaGenerated.deltaGeneratedToTop.map
      (DeltaGenerated.coreflectorAdjunction.unit.app PΔ) ≫
    DeltaGenerated.coreflectorAdjunction.counit.app
      (DeltaGenerated.deltaGeneratedToTop.obj PΔ)) := by
    rw [htri]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (DeltaGenerated.deltaGeneratedToTop.map (DeltaGenerated.coreflectorAdjunction.unit.app PΔ))
    (DeltaGenerated.coreflectorAdjunction.counit.app _)

/-- **Sharp `DeltaGenerated.{u}` pullback-colimit theorem over `X.functorN`**: if
`[X.LocallyFinite]` holds and for every nondegenerate simplex `s : X.N` the naive `TopCat.{u}`
fiber product of `|s.subcomplex| ⟶ |X| ⟶ A` along `f : B ⟶ A` is `DeltaGeneratedSpace`, then the
canonical comparison morphism
`colimit (pullbackDiagram (X.functorN ⋙ SSet.toDeltaGenerated) _ φ f) ⟶ pullback φ f` in
`DeltaGenerated.{u}` is an isomorphism. -/
theorem isIso_pullbackColimitComparison_functorN_toDeltaGenerated (X : SSet.{u}) [X.LocallyFinite]
    {A B : DeltaGenerated.{u}} (φ : SSet.toDeltaGenerated.obj X ⟶ A) (f : B ⟶ A)
    (hΔ : ∀ s : X.N,
      DeltaGeneratedSpace ↑(pullback
        (toTop.map s.subcomplex.ι ≫ DeltaGenerated.deltaGeneratedToTop.map φ)
        (DeltaGenerated.deltaGeneratedToTop.map f))) :
    IsIso (Limits.pullbackColimitComparison
      (X.functorN ⋙ SSet.toDeltaGenerated)
      (SSet.toDeltaGenerated.mapCocone X.coconeN) φ f) :=
  DeltaGenerated.isIso_pullbackColimitComparison_of_toTop
    (X.functorN ⋙ SSet.toDeltaGenerated) (SSet.toDeltaGenerated.mapCocone X.coconeN) φ f
    (isIso_pullbackColimitComparison_functorN_toTop X
      (DeltaGenerated.deltaGeneratedToTop.map φ) (DeltaGenerated.deltaGeneratedToTop.map f))
    (deltaGeneratedSpace_pullback_toTop_of_functorN X _ _ hΔ)
    (fun s ↦ hΔ s)

/-- **Sharp `DeltaGenerated.{u}` pullback-colimit theorem over `X.functorN'` for nonsingular `X`**:
if `[X.LocallyFinite] [X.Nonsingular]` holds and for every `s : X.N` the naive `TopCat.{u}` fiber
product of `|Δ[s.dim]| ⟶ |X| ⟶ A` along `f : B ⟶ A` is `DeltaGeneratedSpace`, then the canonical
comparison morphism over `X.functorN' ⋙ SSet.toDeltaGenerated` is an isomorphism in
`DeltaGenerated.{u}`. -/
theorem isIso_pullbackColimitComparison_functorN'_toDeltaGenerated (X : SSet.{u}) [X.LocallyFinite]
    [X.Nonsingular] {A B : DeltaGenerated.{u}} (φ : SSet.toDeltaGenerated.obj X ⟶ A) (f : B ⟶ A)
    (hΔ : ∀ s : X.N,
      DeltaGeneratedSpace ↑(pullback
        (toTop.map (yonedaEquiv.symm s.simplex) ≫ DeltaGenerated.deltaGeneratedToTop.map φ)
        (DeltaGenerated.deltaGeneratedToTop.map f))) :
    IsIso (Limits.pullbackColimitComparison
      (X.functorN' ⋙ SSet.toDeltaGenerated)
      (SSet.toDeltaGenerated.mapCocone X.coconeN') φ f) :=
  DeltaGenerated.isIso_pullbackColimitComparison_of_toTop
    (X.functorN' ⋙ SSet.toDeltaGenerated) (SSet.toDeltaGenerated.mapCocone X.coconeN') φ f
    (isIso_pullbackColimitComparison_functorN'_toTop X
      (DeltaGenerated.deltaGeneratedToTop.map φ) (DeltaGenerated.deltaGeneratedToTop.map f))
    (deltaGeneratedSpace_pullback_toTop_of_stdSimplex X _ _ hΔ)
    (fun s ↦ hΔ s)

/-- **Unconditional `DeltaGenerated.{u}` pullback-colimit corollary along open embeddings**: if
`[X.LocallyFinite]` holds and `f : B ⟶ A` in `DeltaGenerated.{u}` is a topological open embedding,
then `Limits.pullbackColimitComparison` over `X.functorN ⋙ SSet.toDeltaGenerated` is an
isomorphism. -/
theorem isIso_pullbackColimitComparison_functorN_of_isOpenEmbedding (X : SSet.{u})
    [X.LocallyFinite] {A B : DeltaGenerated.{u}} (φ : SSet.toDeltaGenerated.obj X ⟶ A)
    (f : B ⟶ A) (hf : Topology.IsOpenEmbedding (DeltaGenerated.deltaGeneratedToTop.map f)) :
    IsIso (Limits.pullbackColimitComparison
      (X.functorN ⋙ SSet.toDeltaGenerated)
      (SSet.toDeltaGenerated.mapCocone X.coconeN) φ f) := by
  refine isIso_pullbackColimitComparison_functorN_toDeltaGenerated X φ f fun s ↦ ?_
  let g := toTop.map s.subcomplex.ι ≫ DeltaGenerated.deltaGeneratedToTop.map φ
  let f_top := DeltaGenerated.deltaGeneratedToTop.map f
  have hopen : IsOpen (g ⁻¹' Set.range f_top) := hf.isOpen_range.preimage g.hom.continuous
  have : DeltaGeneratedSpace (g ⁻¹' Set.range f_top) := IsOpen.deltaGeneratedSpace hopen
  let e : ↑(pullback g f_top) ≃ₜ (g ⁻¹' Set.range f_top) :=
    (TopCat.homeoOfIso (TopCat.pullbackIsoProdSubtype g f_top)).trans
      (TopCat.pullbackHomeoPreimage g g.hom.continuous f_top hf.isEmbedding)
  exact e.symm.isQuotientMap.isGeneratedBy

end RealizationPullback

/-! ### 4. Horn Counterexample to Unconditional Pullback-Colimit Interchange in `DeltaGenerated` -/

section HornCounterexample

local instance instDeltaGeneratedSpaceULiftReal : DeltaGeneratedSpace (ULift.{u} ℝ) :=
  Homeomorph.ulift.symm.isQuotientMap.isGeneratedBy

local instance instDeltaGeneratedSpaceULiftUnitInterval :
    DeltaGeneratedSpace (ULift.{u} unitInterval) :=
  Homeomorph.ulift.symm.isQuotientMap.isGeneratedBy

private lemma continuous_mul_sin_inv : Continuous (fun x : ℝ ↦ x * Real.sin x⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    simp only [zero_mul, dist_zero_right, Real.norm_eq_abs, abs_mul] at hy ⊢
    calc |y| * |Real.sin y⁻¹|
        ≤ |y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one y⁻¹) (abs_nonneg y)
      _ = |y| := mul_one _
      _ < ε := hy
  · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hx))

private def clampSimplex1 (r : ℝ) : StdSimplex ℝ (Fin 2) :=
  let s : ℝ := min (max r 0) 1
  { weights := Finsupp.equivFunOnFinite.symm ![1 - s, s]
    nonneg := fun i ↦ by
      fin_cases i
      · change 0 ≤ 1 - min (max r 0) 1
        have : min (max r 0) 1 ≤ 1 := min_le_right _ _
        linarith
      · change 0 ≤ min (max r 0) 1
        exact le_min (le_max_right r 0) zero_le_one
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      change (1 - s) + s = 1
      ring }

private lemma continuous_clampSimplex1 : Continuous clampSimplex1 := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff, continuous_pi_iff]
  intro i
  fin_cases i
  · change Continuous fun r : ℝ ↦ 1 - min (max r 0) 1
    fun_prop
  · change Continuous fun r : ℝ ↦ min (max r 0) 1
    fun_prop

private lemma toTopHomeo_toTopObjMk_stdSimplex {n m : ℕ} (y : (Δ[n] : SSet.{u}) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    ⦋n⦌.toTopHomeo (toTopObjMk y w) = StdSimplex.map (stdSimplex.objEquiv y) w := by
  have hy_yon : yonedaEquiv.symm y = SSet.stdSimplex.{u}.map (stdSimplex.objEquiv y) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change y = (SSet.stdSimplex.{u}.map (stdSimplex.objEquiv y)).app (op ⦋m⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
    exact (stdSimplex.objEquiv.symm_apply_apply y).symm.trans
      (congrArg stdSimplex.objEquiv.symm (Category.id_comp _).symm)
  have hmk : toTopObjMk y w =
      toTop.map (yonedaEquiv.symm y) ((⦋m⦌.toTopHomeo).symm w) := by
    rw [toTopObjMk_def]
    dsimp [TopCat.toSSetObjEquiv, SimplexCategory.toTopHomeo]
    exact ConcreteCategory.congr_hom (sSetTopAdj_unit_app_app_down (Δ[n] : SSet.{u}) (op ⦋m⦌) y)
      (ULift.up w)
  rw [hmk, hy_yon, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]

private lemma weights_map_δ₂ (w : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.map (SimplexCategory.δ (n := 1) 2) w).weights 0 = w.weights 0 ∧
    (StdSimplex.map (SimplexCategory.δ (n := 1) 2) w).weights 1 = w.weights 1 ∧
    (StdSimplex.map (SimplexCategory.δ (n := 1) 2) w).weights 2 = 0 := by
  have hf0 : Finset.univ.filter
      (fun i : Fin 2 ↦ (SimplexCategory.δ (n := 1) 2 : Fin 2 → Fin 3) i = 0) = {0} := by decide
  have hf1 : Finset.univ.filter
      (fun i : Fin 2 ↦ (SimplexCategory.δ (n := 1) 2 : Fin 2 → Fin 3) i = 1) = {1} := by decide
  have hf2 : Finset.univ.filter
      (fun i : Fin 2 ↦ (SimplexCategory.δ (n := 1) 2 : Fin 2 → Fin 3) i = 2) = ∅ := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [StdSimplex.weights_map_apply, hf0, Finset.sum_singleton]
  · rw [StdSimplex.weights_map_apply, hf1, Finset.sum_singleton]
  · rw [StdSimplex.weights_map_apply, hf2, Finset.sum_empty]

private lemma weights_map_δ₀ (w : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.map (SimplexCategory.δ (n := 1) 0) w).weights 0 = 0 ∧
    (StdSimplex.map (SimplexCategory.δ (n := 1) 0) w).weights 1 = w.weights 0 ∧
    (StdSimplex.map (SimplexCategory.δ (n := 1) 0) w).weights 2 = w.weights 1 := by
  have hf0 : Finset.univ.filter
      (fun i : Fin 2 ↦ (SimplexCategory.δ (n := 1) 0 : Fin 2 → Fin 3) i = 0) = ∅ := by decide
  have hf1 : Finset.univ.filter
      (fun i : Fin 2 ↦ (SimplexCategory.δ (n := 1) 0 : Fin 2 → Fin 3) i = 1) = {0} := by decide
  have hf2 : Finset.univ.filter
      (fun i : Fin 2 ↦ (SimplexCategory.δ (n := 1) 0 : Fin 2 → Fin 3) i = 2) = {1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [StdSimplex.weights_map_apply, hf0, Finset.sum_empty]
  · rw [StdSimplex.weights_map_apply, hf1, Finset.sum_singleton]
  · rw [StdSimplex.weights_map_apply, hf2, Finset.sum_singleton]

private def sierpinskiZeroTest (b : ULift.{u} unitInterval) :
    Topology.WithUpperSet (ULift.{u} Bool) :=
  Topology.WithUpperSet.toUpperSet (ULift.up (decide ((b.down : ℝ) = 0)))

private lemma not_continuous_sierpinskiZeroTest : ¬ Continuous sierpinskiZeroTest.{u} := by
  intro hcont
  let U : Set (Topology.WithUpperSet (ULift.{u} Bool)) :=
    Set.ofPred fun x ↦ Topology.WithUpperSet.ofUpperSet x = ULift.up true
  have hU_open : IsOpen U := by
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    rintro a b hab ha
    rw [Set.mem_ofPred_eq] at ha ⊢
    have hle : Topology.WithUpperSet.ofUpperSet a ≤ Topology.WithUpperSet.ofUpperSet b :=
      Topology.WithUpperSet.ofUpperSet_le_iff.mp hab
    rw [ha] at hle
    rcases hb : Topology.WithUpperSet.ofUpperSet b with ⟨bv⟩
    rw [hb] at hle
    have hle_bool : (true : Bool) ≤ bv := hle
    cases bv
    · exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) hle_bool)
    · rfl
  have hpre_open : IsOpen (sierpinskiZeroTest.{u} ⁻¹' U) := hU_open.preimage hcont
  have hzero_mem : (ULift.up (0 : unitInterval)) ∈ sierpinskiZeroTest.{u} ⁻¹' U := by
    change Topology.WithUpperSet.ofUpperSet (sierpinskiZeroTest.{u} (ULift.up 0)) = ULift.up true
    simp [sierpinskiZeroTest]
  let seq (k : ℕ) : ULift.{u} unitInterval :=
    ULift.up ⟨((k : ℝ) + 2)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩⟩
  have htend : Tendsto seq atTop (𝓝 (ULift.up (0 : unitInterval))) := by
    refine (continuous_uliftUp.tendsto (0 : unitInterval)).comp ?_
    rw [tendsto_subtype_rng]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨k, hk⟩ := (htend.eventually (hpre_open.mem_nhds hzero_mem)).exists
  have hdec : decide ((((seq k).down : unitInterval) : ℝ) = 0) = true := by
    have hk' : Topology.WithUpperSet.ofUpperSet (sierpinskiZeroTest.{u} (seq k)) = ULift.up true :=
      hk
    exact congrArg ULift.down hk'
  have hk0 : ((k : ℝ) + 2)⁻¹ = 0 := of_decide_eq_true hdec
  have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
  linarith

private lemma continuous_sierpinskiZeroTest_of_sign {Q : DeltaGenerated.{u}}
    (πB : Q ⟶ DeltaGenerated.of (ULift.{u} unitInterval))
    (hsign : (∀ q : Q, 0 ≤ ((πB.hom q).down : ℝ) * Real.sin ((πB.hom q).down : ℝ)⁻¹) ∨
      (∀ q : Q, ((πB.hom q).down : ℝ) * Real.sin ((πB.hom q).down : ℝ)⁻¹ ≤ 0)) :
    Continuous (sierpinskiZeroTest.{u} ∘ πB.hom) := by
  rw [continuous_def]
  intro W hW
  rw [Topology.IsGeneratedBy.isOpen_iff (X := fun m : ℕ ↦ Fin m → ℝ)]
  intro m α
  let β : (Fin m → ℝ) → ℝ := fun v ↦ ((πB.hom (α v)).down : ℝ)
  have hβ_cont : Continuous β :=
    continuous_subtype_val.comp
      (continuous_uliftDown.comp (πB.hom.hom.continuous.comp α.continuous))
  by_cases h0 : ∃ u₀ : Fin m → ℝ, β u₀ = 0
  · have hconst : ∀ v : Fin m → ℝ, β v = 0 := by
      obtain ⟨u₀, hu₀⟩ := h0
      intro u₁
      have hβ_nonneg (v : Fin m → ℝ) : 0 ≤ β v := ((πB.hom (α v)).down).2.1
      by_contra hne
      have hpos : 0 < β u₁ := lt_of_le_of_ne (hβ_nonneg u₁) (Ne.symm hne)
      have hconn : _root_.IsPreconnected (Set.range β) :=
        Set.image_univ ▸ isPreconnected_univ.image β hβ_cont.continuousOn
      have hIcc : Set.Icc (0 : ℝ) (β u₁) ⊆ Set.range β := hconn.Icc_subset ⟨u₀, hu₀⟩ ⟨u₁, rfl⟩
      rcases hsign with hge | hle
      · obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / β u₁ / Real.pi)
        let t : ℝ := ((2 * (k : ℝ) + 3 / 2) * Real.pi)⁻¹
        have ht_pos : 0 < t := by have := Real.pi_pos; positivity
        have ht_le : t ≤ β u₁ := by
          have hpi := Real.pi_pos
          have h1 : 1 / β u₁ < (k : ℝ) * Real.pi := (div_lt_iff₀ hpi).1 hk
          have h2 : 1 / β u₁ ≤ (2 * (k : ℝ) + 3 / 2) * Real.pi := by nlinarith
          simpa [t, one_div] using inv_anti₀ (div_pos one_pos hpos) h2
        obtain ⟨u_t, hu_t⟩ := hIcc ⟨ht_pos.le, ht_le⟩
        have hf_ge := hge (α u_t)
        have hbt : ((πB.hom (α u_t)).down : ℝ) = t := hu_t
        have hsin : Real.sin t⁻¹ = -1 := by
          have ht_inv : t⁻¹ = (3 * Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
            dsimp [t]; rw [inv_inv]; ring
          rw [ht_inv, Real.sin_add_nat_mul_two_pi]
          have h32 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
          rw [h32, Real.sin_add_pi, Real.sin_pi_div_two]
        rw [hbt, hsin] at hf_ge
        linarith
      · obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / β u₁ / Real.pi)
        let s : ℝ := ((2 * (k : ℝ) + 1 / 2) * Real.pi)⁻¹
        have hs_pos : 0 < s := by have := Real.pi_pos; positivity
        have hs_le : s ≤ β u₁ := by
          have hpi := Real.pi_pos
          have h1 : 1 / β u₁ < (k : ℝ) * Real.pi := (div_lt_iff₀ hpi).1 hk
          have h2 : 1 / β u₁ ≤ (2 * (k : ℝ) + 1 / 2) * Real.pi := by nlinarith
          simpa [s, one_div] using inv_anti₀ (div_pos one_pos hpos) h2
        obtain ⟨u_s, hu_s⟩ := hIcc ⟨hs_pos.le, hs_le⟩
        have hf_le := hle (α u_s)
        have hbs : ((πB.hom (α u_s)).down : ℝ) = s := hu_s
        have hsin : Real.sin s⁻¹ = 1 := by
          have hs_inv : s⁻¹ = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
            dsimp [s]; rw [inv_inv]; ring
          rw [hs_inv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
        rw [hbs, hsin, mul_one] at hf_le
        linarith
    have hconst_map : (fun v : Fin m → ℝ ↦ sierpinskiZeroTest.{u} (πB.hom (α v))) =
        fun _ ↦ Topology.WithUpperSet.toUpperSet (ULift.up true) := by
      funext v; dsimp [sierpinskiZeroTest]; congr 2; exact decide_eq_true (hconst v)
    exact hW.preimage (hconst_map ▸ continuous_const)
  · push Not at h0
    have hconst_map : (fun v : Fin m → ℝ ↦ sierpinskiZeroTest.{u} (πB.hom (α v))) =
        fun _ ↦ Topology.WithUpperSet.toUpperSet (ULift.up false) := by
      funext v; dsimp [sierpinskiZeroTest]; congr 2; exact decide_eq_false (h0 v)
    exact hW.preimage (hconst_map ▸ continuous_const)

/-- Helper constructing the coordinate map `φ : |Λ[2, 1]|_Δ ⟶ ULift ℝ`, the oscillating path
`f : ULift [0, 1] ⟶ ULift ℝ`, its continuous section lift `g : ULift [0, 1] ⟶ |Λ[2, 1]|_Δ`, and
the constant-sign property on all nondegenerate simplices of `Λ[2, 1]`. -/
private lemma exists_horn_counterexample_data :
    ∃ (φ : SSet.toDeltaGenerated.obj (Λ[2, 1] : SSet.{u}) ⟶ DeltaGenerated.of (ULift.{u} ℝ))
      (f : DeltaGenerated.of (ULift.{u} unitInterval) ⟶ DeltaGenerated.of (ULift.{u} ℝ))
      (g : DeltaGenerated.of (ULift.{u} unitInterval) ⟶
        SSet.toDeltaGenerated.obj (Λ[2, 1] : SSet.{u})),
      g ≫ φ = f ∧
      (∀ b : ULift.{u} unitInterval, (f.hom b).down = (b.down : ℝ) * Real.sin (b.down : ℝ)⁻¹) ∧
      (∀ s : (Λ[2, 1] : SSet.{u}).N,
        (∀ z : |(Δ[s.dim] : SSet.{u})|,
          0 ≤ (φ.hom (toTop.map (yonedaEquiv.symm s.simplex) z)).down) ∨
        (∀ z : |(Δ[s.dim] : SSet.{u})|,
          (φ.hom (toTop.map (yonedaEquiv.symm s.simplex) z)).down ≤ 0)) := by
  let X : SSet.{u} := (Λ[2, 1] : SSet.{u})
  let A : DeltaGenerated.{u} := DeltaGenerated.of (ULift.{u} ℝ)
  let B : DeltaGenerated.{u} := DeltaGenerated.of (ULift.{u} unitInterval)
  let φ_std : C(|(Δ[2] : SSet.{u})|, ULift.{u} ℝ) :=
    ⟨fun z ↦ ULift.up (((⦋2⦌.toTopHomeo z).weights 2) - ((⦋2⦌.toTopHomeo z).weights 0)),
      continuous_uliftUp.comp
        (((StdSimplex.continuous_weights_apply ℝ 2).comp (⦋2⦌.toTopHomeo).continuous).sub
          ((StdSimplex.continuous_weights_apply ℝ 0).comp (⦋2⦌.toTopHomeo).continuous))⟩
  let φ_top : |X| ⟶ TopCat.of (ULift.{u} ℝ) :=
    toTop.map (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ TopCat.ofHom φ_std
  let φ : SSet.toDeltaGenerated.obj X ⟶ A := ObjectProperty.homMk φ_top
  let yFun (t : unitInterval) : ℝ := (t : ℝ) * Real.sin (t : ℝ)⁻¹
  have hy_cont : Continuous yFun := continuous_mul_sin_inv.comp continuous_subtype_val
  let f : B ⟶ A :=
    ObjectProperty.homMk (TopCat.ofHom ⟨fun b ↦ ULift.up (yFun b.down),
      continuous_uliftUp.comp (hy_cont.comp continuous_uliftDown)⟩)
  let eNeg : X _⦋1⦌ :=
    (horn.ι (n := 1) 1 2 (by decide)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  let ePos : X _⦋1⦌ :=
    (horn.ι (n := 1) 1 0 (by decide)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  let Fneg (t : unitInterval) : |X| := toTopObjMk eNeg (clampSimplex1 (1 + yFun t))
  let Fpos (t : unitInterval) : |X| := toTopObjMk ePos (clampSimplex1 (yFun t))
  have hmap_val {m : ℕ} (x : X _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
      ⦋2⦌.toTopHomeo (toTop.map (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι (toTopObjMk x w)) =
        StdSimplex.map (stdSimplex.objEquiv x.1) w := by
    rw [toTop_map_toTopObjMk]
    exact toTopHomeo_toTopObjMk_stdSimplex x.1 w
  have hφ_toTopObjMk {m : ℕ} (x : X _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
      (φ_top (toTopObjMk x w)).down =
        (StdSimplex.map (stdSimplex.objEquiv x.1) w).weights 2 -
          (StdSimplex.map (stdSimplex.objEquiv x.1) w).weights 0 := by
    change (φ_std (toTop.map (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι (toTopObjMk x w))).down = _
    dsimp [φ_std]
    rw [hmap_val]
  have heNeg_eq : stdSimplex.objEquiv eNeg.1 = SimplexCategory.δ (n := 1) 2 := by
    ext i : 3; fin_cases i <;> rfl
  have hePos_eq : stdSimplex.objEquiv ePos.1 = SimplexCategory.δ (n := 1) 0 := by
    ext i : 3; fin_cases i <;> rfl
  have hagree : ∀ t : unitInterval, yFun t = 0 → Fneg t = Fpos t := by
    intro t ht0
    apply toTop_map_ι_injective (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    apply (⦋2⦌.toTopHomeo).injective
    dsimp [Fneg, Fpos]
    rw [hmap_val, hmap_val, heNeg_eq, hePos_eq, ht0]
    obtain ⟨hN0, hN1, hN2⟩ := weights_map_δ₂ (clampSimplex1 (1 + 0))
    obtain ⟨hP0, hP1, hP2⟩ := weights_map_δ₀ (clampSimplex1 0)
    apply StdSimplex.weights_inj.1
    ext j
    fin_cases j
    · change (StdSimplex.map (SimplexCategory.δ 2) _).weights 0 =
        (StdSimplex.map (SimplexCategory.δ 0) _).weights 0
      rw [hN0, hP0]
      change 1 - min (max (1 + 0 : ℝ) 0) 1 = 0
      norm_num
    · change (StdSimplex.map (SimplexCategory.δ 2) _).weights 1 =
        (StdSimplex.map (SimplexCategory.δ 0) _).weights 1
      rw [hN1, hP1]
      change min (max (1 + 0 : ℝ) 0) 1 = 1 - min (max (0 : ℝ) 0) 1
      norm_num
    · change (StdSimplex.map (SimplexCategory.δ 2) _).weights 2 =
        (StdSimplex.map (SimplexCategory.δ 0) _).weights 2
      rw [hN2, hP2]
      change (0 : ℝ) = min (max (0 : ℝ) 0) 1
      norm_num
  let gFun (t : unitInterval) : |X| := if yFun t ≤ 0 then Fneg t else Fpos t
  have hg_cont : Continuous gFun :=
    Continuous.if_le
      ((continuous_toTopObjMk eNeg).comp
        (continuous_clampSimplex1.comp (continuous_const.add hy_cont)))
      ((continuous_toTopObjMk ePos).comp (continuous_clampSimplex1.comp hy_cont))
      hy_cont continuous_const hagree
  have hy_abs (t : unitInterval) : |yFun t| ≤ 1 := by
    dsimp [yFun]
    rw [abs_mul, abs_of_nonneg t.2.1]
    calc (t : ℝ) * |Real.sin (t : ℝ)⁻¹| ≤ (t : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) t.2.1
      _ = (t : ℝ) := mul_one _
      _ ≤ 1 := t.2.2
  have hg_comp (t : unitInterval) : (φ_top (gFun t)).down = yFun t := by
    have hbd := abs_le.1 (hy_abs t)
    dsimp [gFun]
    split_ifs with hle
    · dsimp [Fneg]
      rw [hφ_toTopObjMk, heNeg_eq]
      obtain ⟨hN0, _, hN2⟩ := weights_map_δ₂ (clampSimplex1 (1 + yFun t))
      rw [hN2, hN0]
      change 0 - (1 - min (max (1 + yFun t) 0) 1) = yFun t
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · push Not at hle
      dsimp [Fpos]
      rw [hφ_toTopObjMk, hePos_eq]
      obtain ⟨hP0, _, hP2⟩ := weights_map_δ₀ (clampSimplex1 (yFun t))
      rw [hP2, hP0]
      change min (max (yFun t) 0) 1 - 0 = yFun t
      rw [max_eq_left hle.le, min_eq_left hbd.2, sub_zero]
  let g : B ⟶ SSet.toDeltaGenerated.obj X :=
    ObjectProperty.homMk (TopCat.ofHom ⟨fun b ↦ gFun b.down, hg_cont.comp continuous_uliftDown⟩)
  have hmk_simplex (s : X.N) (z : |(Δ[s.dim] : SSet.{u})|) :
      toTop.map (yonedaEquiv.symm s.simplex) z = toTopObjMk s.simplex (⦋s.dim⦌.toTopHomeo z) := by
    have h1 : z = (⦋s.dim⦌.toTopHomeo).symm (⦋s.dim⦌.toTopHomeo z) :=
      (Homeomorph.symm_apply_apply _ z).symm
    conv_lhs => rw [h1]
    rw [toTopObjMk_def]
    dsimp [TopCat.toSSetObjEquiv, SimplexCategory.toTopHomeo]
    exact (ConcreteCategory.congr_hom
      (sSetTopAdj_unit_app_app_down X (op ⦋s.dim⦌) s.simplex)
      (ULift.up (⦋s.dim⦌.toTopHomeo z))).symm
  refine ⟨φ, f, g, ?_, fun _ ↦ rfl, fun s ↦ ?_⟩
  · ext b
    exact hg_comp b.down
  · obtain ⟨j, hj1, hj_not⟩ := (mem_horn_iff_notMem_range s.simplex.1 1).1 s.simplex.2
    have hj02 : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
    rcases hj02 with rfl | rfl
    · left
      intro z
      change 0 ≤ (φ_top (toTop.map (yonedaEquiv.symm s.simplex) z)).down
      rw [hmk_simplex s z, hφ_toTopObjMk]
      have hw0 :
          (StdSimplex.map (stdSimplex.objEquiv s.simplex.1) (⦋s.dim⦌.toTopHomeo z)).weights 0 =
            0 := by
        rw [StdSimplex.weights_map_apply]
        exact Finset.sum_eq_zero fun a ha ↦ False.elim (hj_not ⟨a, (Finset.mem_filter.1 ha).2⟩)
      rw [hw0, sub_zero]
      exact (StdSimplex.map _ _).nonneg 2
    · right
      intro z
      change (φ_top (toTop.map (yonedaEquiv.symm s.simplex) z)).down ≤ 0
      rw [hmk_simplex s z, hφ_toTopObjMk]
      have hw2 :
          (StdSimplex.map (stdSimplex.objEquiv s.simplex.1) (⦋s.dim⦌.toTopHomeo z)).weights 2 =
            0 := by
        rw [StdSimplex.weights_map_apply]
        exact Finset.sum_eq_zero fun a ha ↦ False.elim (hj_not ⟨a, (Finset.mem_filter.1 ha).2⟩)
      rw [hw2, zero_sub, neg_nonpos]
      exact (StdSimplex.map _ _).nonneg 0

/-- **Counterexample to unconditional pullback-colimit interchange in `DeltaGenerated.{u}`**:
on the finite nonsingular horn `X = (Λ[2, 1] : SSet.{u})` (`X.Finite`, `X.LocallyFinite`,
`X.Nonsingular`), there exist delta-generated spaces `A` and `B` and morphisms
`φ : SSet.toDeltaGenerated.obj X ⟶ A` and `f : B ⟶ A` such that neither the `X.functorN`
comparison morphism nor the `X.functorN'` comparison morphism in `DeltaGenerated.{u}` is an
isomorphism. -/
theorem exists_horn_not_isIso_pullbackColimitComparison_toDeltaGenerated :
    ∃ (A B : DeltaGenerated.{u})
      (φ : SSet.toDeltaGenerated.obj (Λ[2, 1] : SSet.{u}) ⟶ A) (f : B ⟶ A),
      ¬ IsIso (Limits.pullbackColimitComparison
        ((Λ[2, 1] : SSet.{u}).functorN ⋙ SSet.toDeltaGenerated)
        (SSet.toDeltaGenerated.mapCocone (Λ[2, 1] : SSet.{u}).coconeN) φ f) ∧
      ¬ IsIso (Limits.pullbackColimitComparison
        ((Λ[2, 1] : SSet.{u}).functorN' ⋙ SSet.toDeltaGenerated)
        (SSet.toDeltaGenerated.mapCocone (Λ[2, 1] : SSet.{u}).coconeN') φ f) := by
  let X : SSet.{u} := (Λ[2, 1] : SSet.{u})
  let A : DeltaGenerated.{u} := DeltaGenerated.of (ULift.{u} ℝ)
  let B : DeltaGenerated.{u} := DeltaGenerated.of (ULift.{u} unitInterval)
  obtain ⟨φ, f, g, hgφ, hf_val, hsimplex_sign⟩ := exists_horn_counterexample_data.{u}
  let Sierp : DeltaGenerated.{u} := PartOrd.toDeltaGenerated.obj (PartOrd.of (ULift.{u} Bool))
  let D' := X.functorN' ⋙ SSet.toDeltaGenerated
  let c' := SSet.toDeltaGenerated.mapCocone X.coconeN'
  let φ' : c'.pt ⟶ A := φ
  let P' := Limits.pullbackDiagram D' c' φ' f
  have hnot_iso' : ¬ IsIso (Limits.pullbackColimitComparison D' c' φ' f) := by
    intro hIso
    let coconeSierp : Cocone P' :=
      { pt := Sierp
        ι :=
          { app := fun s ↦
              ObjectProperty.homMk (TopCat.ofHom
                ⟨sierpinskiZeroTest.{u} ∘ (pullback.snd (c'.ι.app s ≫ φ') f).hom,
                  continuous_sierpinskiZeroTest_of_sign (pullback.snd (c'.ι.app s ≫ φ') f) (by
                    rcases hsimplex_sign s with hge | hle
                    · left
                      intro q
                      have hcond := ConcreteCategory.congr_hom
                        (congrArg InducedCategory.Hom.hom
                          (pullback.condition (f := c'.ι.app s ≫ φ') (g := f))) q
                      rw [← hf_val]
                      change 0 ≤ ((pullback.snd (c'.ι.app s ≫ φ') f ≫ f).hom q).down
                      rw [← hcond]
                      exact hge ((pullback.fst (c'.ι.app s ≫ φ') f).hom q)
                    · right
                      intro q
                      have hcond := ConcreteCategory.congr_hom
                        (congrArg InducedCategory.Hom.hom
                          (pullback.condition (f := c'.ι.app s ≫ φ') (g := f))) q
                      rw [← hf_val]
                      change ((pullback.snd (c'.ι.app s ≫ φ') f ≫ f).hom q).down ≤ 0
                      rw [← hcond]
                      exact hle ((pullback.fst (c'.ι.app s ≫ φ') f).hom q))⟩)
            naturality := fun _ _ u ↦ by
              ext q
              dsimp
              have hsnd := ConcreteCategory.congr_hom
                (congrArg InducedCategory.Hom.hom (Limits.pullbackDiagram_map_snd D' c' φ' f u)) q
              exact congrArg sierpinskiZeroTest.{u} hsnd } }
    let descSierp : colimit P' ⟶ Sierp := colimit.desc P' coconeSierp
    let g' : B ⟶ c'.pt := g
    let secB : B ⟶ pullback φ' f := pullback.lift g' (𝟙 B) (by rw [Category.id_comp]; exact hgφ)
    let cmp := Limits.pullbackColimitComparison D' c' φ' f
    have : IsIso cmp := hIso
    let ψ : B ⟶ Sierp := secB ≫ inv cmp ≫ descSierp
    let Fforget := DeltaGenerated.deltaGeneratedToTop.{u} ⋙ forget TopCat
    have hdesc_eq : Fforget.map descSierp =
        Fforget.map (cmp ≫ pullback.snd φ' f) ≫ (↾sierpinskiZeroTest.{u}) := by
      apply (isColimitOfPreserves Fforget (colimit.isColimit P')).hom_ext
      intro s
      change Fforget.map (colimit.ι P' s) ≫ Fforget.map descSierp =
        Fforget.map (colimit.ι P' s) ≫ Fforget.map (cmp ≫ pullback.snd φ' f) ≫
          (↾sierpinskiZeroTest.{u})
      rw [← Fforget.map_comp, colimit.ι_desc, ← Category.assoc, ← Fforget.map_comp,
        Limits.ι_pullbackColimitComparison_assoc, Limits.pullbackCocone_ι_snd]
      rfl
    have hψ_eq : (ψ.hom : B.obj → Sierp.obj) = sierpinskiZeroTest.{u} := by
      funext b
      have hb := ConcreteCategory.congr_hom hdesc_eq ((inv cmp).hom (secB.hom b))
      have hψ_app : (ψ.hom : B.obj → Sierp.obj) b =
          Fforget.map descSierp ((inv cmp).hom (secB.hom b)) := rfl
      rw [hψ_app, hb]
      change sierpinskiZeroTest.{u} ((inv cmp ≫ cmp ≫ pullback.snd φ' f).hom (secB.hom b)) =
        sierpinskiZeroTest.{u} b
      rw [IsIso.inv_hom_id_assoc]
      have hsec : secB ≫ pullback.snd φ' f = 𝟙 B := pullback.lift_snd g' (𝟙 B) _
      exact congrArg sierpinskiZeroTest.{u}
        (ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hsec) b)
    exact not_continuous_sierpinskiZeroTest (hψ_eq ▸ ψ.hom.hom.continuous)
  let D := X.functorN ⋙ SSet.toDeltaGenerated
  let c := SSet.toDeltaGenerated.mapCocone X.coconeN
  let φ_c : c.pt ⟶ A := φ
  have hnot_iso : ¬ IsIso (Limits.pullbackColimitComparison D c φ_c f) := by
    intro hIso
    let eF : D' ≅ D := Functor.isoWhiskerRight X.functorN'Iso SSet.toDeltaGenerated
    let ePt : c'.pt ≅ c.pt := Iso.refl (SSet.toDeltaGenerated.obj X)
    have hφ_eq : ePt.hom ≫ φ_c = φ' := Category.id_comp φ
    have hsset (s : X.N) :
        X.functorN'Iso.hom.app s ≫ X.coconeN.ι.app s = yonedaEquiv.symm s.simplex := rfl
    have hc_ι (s : X.N) : eF.hom.app s ≫ c.ι.app s = c'.ι.app s ≫ ePt.hom :=
      (SSet.toDeltaGenerated.map_comp (X.functorN'Iso.hom.app s) (X.coconeN.ι.app s)).symm.trans
        ((congrArg SSet.toDeltaGenerated.map (hsset s)).trans (Category.comp_id (c'.ι.app s)).symm)
    exact hnot_iso'
      (Limits.isIso_pullbackColimitComparison_of_iso eF ePt φ' φ_c f hφ_eq hc_ι hIso)
  exact ⟨A, B, φ, f, hnot_iso, hnot_iso'⟩

end HornCounterexample

end SSet
