module

public import TauCeti.CategoryTheory.Pro.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Stage Morphisms, Cone Equivalences, and Functoriality for Pro-Categories

Building on `TauCeti.Pro`, which realizes the pro-category `Pro C` of a category `C` in the same
morphism universe as `(Ind Cᵒᵖ)ᵒᵖ`, this module develops the stage-morphism calculus, cone-family
characterization, presentation existence, and covariant functoriality of `Pro C`:

1. **Stage morphisms into constant pro-objects**: Every morphism `Pro.mk F ⟶ Pro.const.obj Y` out
   of a small cofiltered presentation `F : I ⥤ C` factors as `Pro.π F i ≫ Pro.const.map f` for
   some stage `i : I` and arrow `f : F.obj i ⟶ Y`, and two such composites agree if and only if
   they become equal after pulling back along a common roof `k ⟶ i₁`, `k ⟶ i₂` in `I` (or a single
   arrow `k ⟶ i` when `i₁ = i₂`).
2. **Cone families out of constant pro-objects**: Morphisms `Pro.const.obj X ⟶ Pro.mk F` correspond
   via `PaperLib.CategoryTheory.Pro.constHomMkEquiv` to compatible cone families
   `{ c : ∀ i, X ⟶ F.obj i // ... }` in `C`.
3. **Covariant functoriality**: Every functor `G : C ⥤ D` between categories sharing the morphism
   universe `v` induces `PaperLib.CategoryTheory.Pro.map G : Pro C ⥤ Pro D` via opposite pointwise
   Kan extension, equipped with natural isomorphisms
   `constCompMapIso G : Pro.const ⋙ map G ≅ G ⋙ Pro.const` and
   `limCompMapIso G I : Pro.lim ⋙ map G ≅ (whiskeringRight I C D).obj G ⋙ Pro.lim`
   compatible with stage projections `Pro.π`, and preserving faithfulness and full faithfulness.
4. **Concrete benchmarks**: Using the Cantor prefix diagram on `AsSmall.{v} ℕᵒᵖ ⥤ Type v`, we
   establish `[Nontrivial]` witnesses for incoming cone morphisms, outgoing stage morphisms, and
   `Pro (Type v)`, and prove that `Pro.mk cantorPrefixDiagram` is not isomorphic to
   `Pro.const.obj (ULift.{v} Bool)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Pro.constHomMkEquiv`: equivalence between `Pro.const.obj X ⟶ Pro.mk F`
  and compatible cone families `(c i : X ⟶ F.obj i)` in `C`.
* `PaperLib.CategoryTheory.Pro.map`: covariant functor `Pro C ⥤ Pro D` induced by `G : C ⥤ D`.
* `PaperLib.CategoryTheory.Pro.constCompMapIso`: natural isomorphism
  `Pro.const ⋙ PaperLib.CategoryTheory.Pro.map G ≅ G ⋙ Pro.const`.
* `PaperLib.CategoryTheory.Pro.limCompMapIso`: natural isomorphism
  `Pro.lim ⋙ PaperLib.CategoryTheory.Pro.map G ≅ (whiskeringRight I C D).obj G ⋙ Pro.lim`.
* `PaperLib.CategoryTheory.Functor.FullyFaithful.proMap`: preservation of full faithfulness by
  `PaperLib.CategoryTheory.Pro.map`.
* `PaperLib.CategoryTheory.Pro.cantorPrefixDiagram`: concrete Cantor finite-prefix inverse system
  on `AsSmall.{v} ℕᵒᵖ ⥤ Type v`.

## Main results

* `PaperLib.CategoryTheory.Pro.exists_iso_mk`: every object of `Pro C` is isomorphic to
  `Pro.mk F` for some small cofiltered diagram `F : I ⥤ C`.
* `PaperLib.CategoryTheory.Pro.hom_const_exists_eq_π_comp_const_map`: stage factorization of
  morphisms `Pro.mk F ⟶ Pro.const.obj Y`.
* `PaperLib.CategoryTheory.Pro.π_comp_const_map_eq_iff`,
  `PaperLib.CategoryTheory.Pro.π_comp_const_map_eq_iff'`: roof and single-arrow equality criteria
  for stage morphisms into `Pro.const.obj Y`.
* `PaperLib.CategoryTheory.Pro.map_π_comp_constCompMapIso_hom`,
  `PaperLib.CategoryTheory.Pro.limCompMapIso_inv_app_comp_map_π`,
  `PaperLib.CategoryTheory.Pro.map_const_map_comp_constCompMapIso_hom`: compatibility of
  `PaperLib.CategoryTheory.Pro.map` with `Pro.π` and `Pro.const.map`.
* `PaperLib.CategoryTheory.Pro.instFaithfulMap`, `PaperLib.CategoryTheory.Pro.instFullMap`:
  preservation of faithfulness and fullness by `PaperLib.CategoryTheory.Pro.map`.
* `PaperLib.CategoryTheory.Pro.isEmpty_iso_cantorPrefixDiagram_const_bool`: concrete `[Nontrivial]`
  and non-constancy benchmarks in `Pro (Type v)`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale
  des schémas (SGA 4), Tome 1: Théorie des topos (Exposés I à IV)*, Lecture Notes in Mathematics
  269, Springer-Verlag, Berlin, 1972, Exposé I, §8, doi:10.1007/bfb0081551.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer-Verlag, Berlin, 2006, Chapter 6, doi:10.1007/3-540-27950-4.
* S. Mardešić and J. Segal, *Shape Theory — The Inverse System Approach*, North-Holland
  Mathematical Library 26, North-Holland, Amsterdam, 1982, doi:10.1016/c2009-0-07328-0.
* D. C. Isaksen, *Calculating limits and colimits in pro-categories*, Fundamenta Mathematicae
  175 (2002), no. 2, 175–194, doi:10.4064/fm175-2-7.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti

namespace PaperLib.CategoryTheory.Pro

universe v u u₁ u₂

/-! ### Private `Ind` helpers for stage morphisms and pointwise Kan extensions -/

section IndHelpers

private def indYonedaHomColimitEquiv {M : Type u} [Category.{v} M]
    {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M) (X : M) :
    (Ind.yoneda.obj X ⟶ colimit (D ⋙ Ind.yoneda)) ≃
      colimit ((D ⋙ yoneda) ⋙ (evaluation Mᵒᵖ (Type v)).obj (op X)) :=
  (Ind.inclusion.fullyFaithful (C := M)).homEquiv.trans <|
    (Iso.homCongr ((Ind.yonedaCompInclusion (C := M)).app X)
      (preservesColimitIso (Ind.inclusion M) (D ⋙ Ind.yoneda) ≪≫
        HasColimit.isoOfNatIso
          (Functor.isoWhiskerLeft D (Ind.yonedaCompInclusion (C := M))))).trans <|
    yonedaEquiv.trans <|
    (colimitObjIsoColimitCompEvaluation (D ⋙ yoneda) (op X)).toEquiv

private theorem indYonedaHomColimitEquiv_map_comp_ι {M : Type u} [Category.{v} M]
    {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M) {X : M}
    (j : J) (h : X ⟶ D.obj j) :
    indYonedaHomColimitEquiv D X (Ind.yoneda.map h ≫ colimit.ι (D ⋙ Ind.yoneda) j) =
      colimit.ι ((D ⋙ yoneda) ⋙ (evaluation Mᵒᵖ (Type v)).obj (op X)) j h := by
  simp only [indYonedaHomColimitEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, Iso.app_inv, Iso.trans_hom, Iso.toEquiv_fun]
  have hnat := (Ind.yonedaCompInclusion (C := M)).inv.naturality h
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  have hlim : (Ind.inclusion M).map (colimit.ι (D ⋙ Ind.yoneda) j) ≫
      (preservesColimitIso (Ind.inclusion M) (D ⋙ Ind.yoneda)).hom ≫
      (HasColimit.isoOfNatIso
        (Functor.isoWhiskerLeft D (Ind.yonedaCompInclusion (C := M)))).hom =
      (Ind.yonedaCompInclusion (C := M)).hom.app (D.obj j) ≫ colimit.ι (D ⋙ yoneda) j := by
    rw [ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom]
    rfl
  rw [Functor.map_comp, Category.assoc, reassoc_of% hnat.symm, hlim, Iso.inv_hom_id_app_assoc]
  simp only [yonedaEquiv_apply, NatTrans.comp_app, yoneda_map_app, ConcreteCategory.comp_apply,
    ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, Category.id_comp]
  rw [← ConcreteCategory.comp_apply]
  exact congrArg (fun f ↦ f h)
    (colimitObjIsoColimitCompEvaluation_ι_app_hom (D ⋙ yoneda) j (op X))

private theorem ind_exists_eq_map_comp_ι {M : Type u} [Category.{v} M]
    {J : Type v} [SmallCategory J] [IsFiltered J] {D : J ⥤ M} {X : M}
    (u : Ind.yoneda.obj X ⟶ colimit (D ⋙ Ind.yoneda)) :
    ∃ (j : J) (h : X ⟶ D.obj j), u = Ind.yoneda.map h ≫ colimit.ι (D ⋙ Ind.yoneda) j := by
  obtain ⟨j, h, hjh⟩ := Types.jointly_surjective
    ((D ⋙ yoneda) ⋙ (evaluation Mᵒᵖ (Type v)).obj (op X)) (colimit.isColimit _)
    (indYonedaHomColimitEquiv D X u)
  refine ⟨j, h, (indYonedaHomColimitEquiv D X).injective ?_⟩
  rw [indYonedaHomColimitEquiv_map_comp_ι]
  exact hjh.symm

private theorem ind_map_comp_ι_eq_iff {M : Type u} [Category.{v} M]
    {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M) {X : M}
    {j₁ j₂ : J} (h₁ : X ⟶ D.obj j₁) (h₂ : X ⟶ D.obj j₂) :
    Ind.yoneda.map h₁ ≫ colimit.ι (D ⋙ Ind.yoneda) j₁ =
      Ind.yoneda.map h₂ ≫ colimit.ι (D ⋙ Ind.yoneda) j₂ ↔
      ∃ (k : J) (b₁ : j₁ ⟶ k) (b₂ : j₂ ⟶ k), h₁ ≫ D.map b₁ = h₂ ≫ D.map b₂ := by
  rw [← (indYonedaHomColimitEquiv D X).injective.eq_iff,
    indYonedaHomColimitEquiv_map_comp_ι, indYonedaHomColimitEquiv_map_comp_ι,
    Types.FilteredColimit.colimit_eq_iff]
  rfl

private theorem final_toCostructuredArrow_ind_yoneda {M : Type u₁} [Category.{v} M]
    {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M)
    {c : Cocone (D ⋙ Ind.yoneda)} (hc : IsColimit c) :
    Functor.Final (c.toCostructuredArrow ⋙ CostructuredArrow.pre D Ind.yoneda c.pt) := by
  let α : (D ⋙ Ind.yoneda) ⋙ Ind.inclusion M ≅ D ⋙ yoneda :=
    Functor.associator D Ind.yoneda (Ind.inclusion M) ≪≫
      Functor.isoWhiskerLeft D (Ind.yonedaCompInclusion (C := M))
  let c' : Cocone (D ⋙ yoneda) := (Cocone.precompose α.inv).obj ((Ind.inclusion M).mapCocone c)
  let hc' : IsColimit c' :=
    (IsColimit.precomposeInvEquiv α ((Ind.inclusion M).mapCocone c)).symm
      (isColimitOfPreserves (Ind.inclusion M) hc)
  have hfin' : Functor.Final
      (c'.toCostructuredArrow ⋙ CostructuredArrow.pre D yoneda ((Ind.inclusion M).obj c.pt)) :=
    Presheaf.final_toCostructuredArrow_comp_pre D hc'
  let e : CostructuredArrow (Ind.yoneda (C := M)) c.pt ≌
      CostructuredArrow yoneda ((Ind.inclusion M).obj c.pt) :=
    (CostructuredArrow.post Ind.yoneda (Ind.inclusion M) c.pt).asEquivalence.trans
      (CostructuredArrow.mapNatIso (Ind.yonedaCompInclusion (C := M)))
  let iso : (c.toCostructuredArrow ⋙ CostructuredArrow.pre D Ind.yoneda c.pt) ⋙ e.functor ≅
      c'.toCostructuredArrow ⋙ CostructuredArrow.pre D yoneda ((Ind.inclusion M).obj c.pt) :=
    NatIso.ofComponents
      (fun j ↦ CostructuredArrow.isoMk (Iso.refl (D.obj j)) (by simp [c', α, e]))
      (fun f ↦ by ext; simp [e])
  have hcomp : Functor.Final
      ((c.toCostructuredArrow ⋙ CostructuredArrow.pre D Ind.yoneda c.pt) ⋙ e.functor) :=
    Functor.final_of_natIso iso.symm
  exact Functor.final_of_comp_full_faithful
    (c.toCostructuredArrow ⋙ CostructuredArrow.pre D Ind.yoneda c.pt) e.functor

private instance hasPointwiseLeftKanExtension_ind_yoneda {M : Type u₁} [Category.{v} M]
    {N : Type u₂} [Category.{v} N] (H : M ⥤ N) :
    Functor.HasPointwiseLeftKanExtension (Ind.yoneda (C := M)) (H ⋙ Ind.yoneda (C := N)) := by
  intro A
  let c : Cocone (A.presentation.F ⋙ Ind.yoneda) :=
    (colimit.cocone (A.presentation.F ⋙ Ind.yoneda)).extend
      (Ind.colimitPresentationCompYoneda A).hom
  let hc : IsColimit c :=
    (colimit.isColimit (A.presentation.F ⋙ Ind.yoneda)).extendIso
      (Ind.colimitPresentationCompYoneda A).hom
  have hfin : Functor.Final
      (c.toCostructuredArrow ⋙ CostructuredArrow.pre A.presentation.F Ind.yoneda A) :=
    final_toCostructuredArrow_ind_yoneda A.presentation.F hc
  exact Functor.Final.hasColimit_of_comp
    (c.toCostructuredArrow ⋙ CostructuredArrow.pre A.presentation.F Ind.yoneda A)

private def indMap {M : Type u₁} [Category.{v} M] {N : Type u₂} [Category.{v} N]
    (H : M ⥤ N) : Ind M ⥤ Ind N :=
  Functor.pointwiseLeftKanExtension (Ind.yoneda (C := M)) (H ⋙ Ind.yoneda (C := N))

private def indMapUnitIso {M : Type u₁} [Category.{v} M] {N : Type u₂} [Category.{v} N]
    (H : M ⥤ N) : H ⋙ Ind.yoneda ≅ Ind.yoneda ⋙ indMap H :=
  @asIso _ _ _ _
    (Functor.pointwiseLeftKanExtensionUnit (Ind.yoneda (C := M)) (H ⋙ Ind.yoneda (C := N)))
    (Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
      (Ind.yoneda (C := M)) (H ⋙ Ind.yoneda (C := N))).isIso_hom

private def indLimToCostructuredArrow {M : Type u₁} [Category.{v} M]
    {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M) :
    J ⥤ CostructuredArrow (Ind.yoneda (C := M)) (colimit (D ⋙ Ind.yoneda)) :=
  (colimit.cocone (D ⋙ Ind.yoneda)).toCostructuredArrow ⋙
    CostructuredArrow.pre D Ind.yoneda (colimit (D ⋙ Ind.yoneda))

private instance final_indLimToCostructuredArrow {M : Type u₁} [Category.{v} M]
    {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M) :
    Functor.Final (indLimToCostructuredArrow D) :=
  final_toCostructuredArrow_ind_yoneda D (colimit.isColimit (D ⋙ Ind.yoneda))

private def indLimCompIndMapObjIso {M : Type u₁} [Category.{v} M] {N : Type u₂} [Category.{v} N]
    (H : M ⥤ N) {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M) :
    colimit ((D ⋙ H) ⋙ Ind.yoneda) ≅ (indMap H).obj (colimit (D ⋙ Ind.yoneda)) :=
  Functor.Final.colimitIso (indLimToCostructuredArrow D)
    (CostructuredArrow.proj (Ind.yoneda (C := M)) (colimit (D ⋙ Ind.yoneda)) ⋙ (H ⋙ Ind.yoneda))

@[reassoc]
private theorem ι_comp_indLimCompIndMapObjIso_hom {M : Type u₁} [Category.{v} M]
    {N : Type u₂} [Category.{v} N] (H : M ⥤ N)
    {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ M) (j : J) :
    colimit.ι ((D ⋙ H) ⋙ Ind.yoneda) j ≫ (indLimCompIndMapObjIso H D).hom =
      (indMapUnitIso H).hom.app (D.obj j) ≫
        (indMap H).map (colimit.ι (D ⋙ Ind.yoneda) j) := by
  change colimit.ι (indLimToCostructuredArrow D ⋙
      CostructuredArrow.proj (Ind.yoneda (C := M)) (colimit (D ⋙ Ind.yoneda)) ⋙
        (H ⋙ Ind.yoneda)) j ≫
      (Functor.Final.colimitIso (indLimToCostructuredArrow D) _).hom = _
  rw [Functor.Final.ι_colimitIso_hom]
  simp only [indMapUnitIso, asIso_hom, Functor.pointwiseLeftKanExtensionUnit_app,
    indMap, Functor.pointwiseLeftKanExtension_map, indLimToCostructuredArrow, Functor.comp_obj,
    Cocone.toCostructuredArrow_obj, colimit.cocone_x, colimit.cocone_ι]
  let g₀ : CostructuredArrow (Ind.yoneda (C := M)) (Ind.yoneda.obj (D.obj j)) :=
    CostructuredArrow.mk (𝟙 (Ind.yoneda.obj (D.obj j)))
  have hdesc := colimit.ι_desc
    (F := CostructuredArrow.proj (Ind.yoneda (C := M)) (Ind.yoneda.obj (D.obj j)) ⋙
      (H ⋙ Ind.yoneda))
    (Cocone.mk (colimit (CostructuredArrow.proj (Ind.yoneda (C := M))
      (colimit (D ⋙ Ind.yoneda)) ⋙ (H ⋙ Ind.yoneda)))
      { app := fun g ↦ colimit.ι
          (CostructuredArrow.proj (Ind.yoneda (C := M)) (colimit (D ⋙ Ind.yoneda)) ⋙
            (H ⋙ Ind.yoneda))
          ((CostructuredArrow.map (colimit.ι (D ⋙ Ind.yoneda) j)).obj g)
        naturality := fun _ _ φ ↦ by
          simpa using colimit.w
            (CostructuredArrow.proj (Ind.yoneda (C := M)) (colimit (D ⋙ Ind.yoneda)) ⋙
              (H ⋙ Ind.yoneda))
            ((CostructuredArrow.map (colimit.ι (D ⋙ Ind.yoneda) j)).map φ) })
    g₀
  refine Eq.trans ?_ hdesc.symm
  dsimp [g₀]
  rw [Category.id_comp]
  rfl

private def indLimCompIndMapIso {M : Type u₁} [Category.{v} M] {N : Type u₂} [Category.{v} N]
    (H : M ⥤ N) (J : Type v) [SmallCategory J] [IsFiltered J] :
    (Functor.whiskeringRight J M N).obj H ⋙ Ind.lim J ≅ Ind.lim J ⋙ indMap H :=
  NatIso.ofComponents (fun D ↦ indLimCompIndMapObjIso H D) fun {D₁ D₂} γ ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, Ind.lim, Functor.whiskeringRight_obj_obj,
      Functor.whiskeringRight_obj_map, colim_obj]
    apply colimit.hom_ext
    intro j
    have hγ₁ : colimit.ι ((D₁ ⋙ H) ⋙ Ind.yoneda) j ≫
        colim.map (Functor.whiskerRight (Functor.whiskerRight γ H) Ind.yoneda) =
        Ind.yoneda.map (H.map (γ.app j)) ≫ colimit.ι ((D₂ ⋙ H) ⋙ Ind.yoneda) j :=
      colimit.ι_map (Functor.whiskerRight (Functor.whiskerRight γ H) Ind.yoneda) j
    have hγ₂ : colimit.ι (D₁ ⋙ Ind.yoneda) j ≫ colim.map (Functor.whiskerRight γ Ind.yoneda) =
        Ind.yoneda.map (γ.app j) ≫ colimit.ι (D₂ ⋙ Ind.yoneda) j :=
      colimit.ι_map (Functor.whiskerRight γ Ind.yoneda) j
    have hunit := (indMapUnitIso H).hom.naturality (γ.app j)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hunit
    rw [reassoc_of% hγ₁, ι_comp_indLimCompIndMapObjIso_hom,
      ι_comp_indLimCompIndMapObjIso_hom_assoc, ← Functor.map_comp, hγ₂, Functor.map_comp,
      reassoc_of% hunit]

end IndHelpers

/-! ### Presentations, stage morphisms, and cone families -/

section StageAndCone

variable {C : Type u} [Category.{v} C]

/-- Every object of `Pro C` is isomorphic to `Pro.mk F` for some small cofiltered category
`I : Type v` and diagram `F : I ⥤ C`. -/
theorem exists_iso_mk (X : Pro C) :
    ∃ (I : Type v) (_ : SmallCategory I) (_ : IsCofiltered I) (F : I ⥤ C),
      Nonempty (X ≅ Pro.mk F) := by
  let P := X.unop.presentation
  let F : P.Iᵒᵖ ⥤ C := P.F.leftOp
  let eNat : (opOpEquivalence P.I).inverse ⋙ F.op ⋙ Ind.yoneda ≅ P.F ⋙ Ind.yoneda :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
      dsimp [F, opOpEquivalence]
      simp)
  let eInd : (Ind.lim P.Iᵒᵖᵒᵖ).obj F.op ≅ X.unop :=
    (Functor.Final.colimitIso (opOpEquivalence P.I).inverse (F.op ⋙ Ind.yoneda)).symm ≪≫
      HasColimit.isoOfNatIso eNat ≪≫
      Ind.colimitPresentationCompYoneda X.unop
  exact ⟨P.Iᵒᵖ, inferInstance, inferInstance, F, ⟨eInd.op⟩⟩

variable {I : Type v} [SmallCategory I] [IsCofiltered I]

/-- Every morphism in `Pro C` from a presented pro-object `Pro.mk F` into a constant pro-object
`Pro.const.obj Y` factors through one of the canonical stage projections `Pro.π F i`. -/
theorem hom_const_exists_eq_π_comp_const_map {F : I ⥤ C} {Y : C} (g : Pro.mk F ⟶ Pro.const.obj Y) :
    ∃ (i : I) (f : F.obj i ⟶ Y), g = Pro.π F i ≫ Pro.const.map f := by
  obtain ⟨j, h, hjh⟩ := ind_exists_eq_map_comp_ι (D := F.op) (X := op Y) g.unop
  refine ⟨j.unop, h.unop, Quiver.Hom.unop_inj ?_⟩
  rw [unop_comp, Pro.π_def, Pro.const_map]
  exact hjh

/-- Two stage morphisms `Pro.π F i₁ ≫ Pro.const.map f₁` and `Pro.π F i₂ ≫ Pro.const.map f₂` into a
constant pro-object `Pro.const.obj Y` are equal if and only if they agree after pulling back along a
common roof `k ⟶ i₁`, `k ⟶ i₂` in `I`. -/
theorem π_comp_const_map_eq_iff (F : I ⥤ C) {Y : C} {i₁ i₂ : I}
    (f₁ : F.obj i₁ ⟶ Y) (f₂ : F.obj i₂ ⟶ Y) :
    Pro.π F i₁ ≫ Pro.const.map f₁ = Pro.π F i₂ ≫ Pro.const.map f₂ ↔
      ∃ (k : I) (a₁ : k ⟶ i₁) (a₂ : k ⟶ i₂), F.map a₁ ≫ f₁ = F.map a₂ ≫ f₂ := by
  rw [← Quiver.Hom.unop_inj.eq_iff, unop_comp, unop_comp, Pro.π_def, Pro.π_def,
    Pro.const_map, Pro.const_map]
  change Ind.yoneda.map f₁.op ≫ colimit.ι (F.op ⋙ Ind.yoneda) (op i₁) =
      Ind.yoneda.map f₂.op ≫ colimit.ι (F.op ⋙ Ind.yoneda) (op i₂) ↔ _
  rw [ind_map_comp_ι_eq_iff F.op f₁.op f₂.op]
  constructor
  · rintro ⟨k, b₁, b₂, h⟩
    exact ⟨k.unop, b₁.unop, b₂.unop, Quiver.Hom.op_inj h⟩
  · rintro ⟨k, a₁, a₂, h⟩
    exact ⟨op k, a₁.op, a₂.op, Quiver.Hom.unop_inj h⟩

/-- At a common stage `i : I`, two stage morphisms `Pro.π F i ≫ Pro.const.map f₁` and
`Pro.π F i ≫ Pro.const.map f₂` agree if and only if some transition arrow `a : k ⟶ i` equalizes
`f₁` and `f₂` along `F`. -/
theorem π_comp_const_map_eq_iff' (F : I ⥤ C) {Y : C} {i : I}
    (f₁ f₂ : F.obj i ⟶ Y) :
    Pro.π F i ≫ Pro.const.map f₁ = Pro.π F i ≫ Pro.const.map f₂ ↔
      ∃ (k : I) (a : k ⟶ i), F.map a ≫ f₁ = F.map a ≫ f₂ := by
  rw [π_comp_const_map_eq_iff]
  constructor
  · rintro ⟨k₀, a₁, a₂, h⟩
    refine ⟨IsCofiltered.eq a₁ a₂, IsCofiltered.eqHom a₁ a₂ ≫ a₁, ?_⟩
    have heq := IsCofiltered.eq_condition a₁ a₂
    calc
      F.map (IsCofiltered.eqHom a₁ a₂ ≫ a₁) ≫ f₁
          = F.map (IsCofiltered.eqHom a₁ a₂) ≫ F.map a₁ ≫ f₁ := by simp
      _ = F.map (IsCofiltered.eqHom a₁ a₂) ≫ F.map a₂ ≫ f₂ := by rw [h]
      _ = F.map (IsCofiltered.eqHom a₁ a₂ ≫ a₂) ≫ f₂ := by simp
      _ = F.map (IsCofiltered.eqHom a₁ a₂ ≫ a₁) ≫ f₂ := by rw [heq]
  · rintro ⟨k, a, h⟩
    exact ⟨k, a, a, h⟩

private def coneOfFamily (X : C) (F : I ⥤ C)
    (c : { c : ∀ i : I, X ⟶ F.obj i // ∀ ⦃i j : I⦄ (a : i ⟶ j), c i ≫ F.map a = c j }) :
    Cone (F ⋙ Pro.const) where
  pt := Pro.const.obj X
  π :=
    { app := fun i ↦ Pro.const.map (c.1 i)
      naturality := fun i j a ↦ by
        dsimp
        rw [Category.id_comp, ← Functor.map_comp, c.2 a] }

/-- Morphisms in `Pro C` from a constant pro-object `Pro.const.obj X` to a presented pro-object
`Pro.mk F` correspond bijectively to compatible cone families `(c i : X ⟶ F.obj i)` in `C`. -/
def constHomMkEquiv (X : C) (F : I ⥤ C) :
    (Pro.const.obj X ⟶ Pro.mk F) ≃
      { c : ∀ i : I, X ⟶ F.obj i // ∀ ⦃i j : I⦄ (a : i ⟶ j), c i ≫ F.map a = c j } where
  toFun r :=
    ⟨fun i ↦ Pro.const.fullyFaithful.preimage (r ≫ Pro.π F i), fun i j a ↦
      Pro.const.fullyFaithful.map_injective <| by
        simp⟩
  invFun c := Pro.lift (coneOfFamily X F c)
  left_inv r := Pro.hom_ext fun i ↦ by
    simp [coneOfFamily]
  right_inv c := Subtype.ext <| funext fun i ↦
    Pro.const.fullyFaithful.map_injective <| by
      simp [coneOfFamily]

/-- Explicit description of the `i`-th leg of `constHomMkEquiv X F r` via `Pro.const.preimage`. -/
@[simp, grind =]
theorem constHomMkEquiv_coe (X : C) (F : I ⥤ C) (r : Pro.const.obj X ⟶ Pro.mk F) (i : I) :
    (constHomMkEquiv X F r).1 i = Pro.const.preimage (r ≫ Pro.π F i) := by
  apply Pro.const.fullyFaithful.map_injective
  change Pro.const.map (Pro.const.fullyFaithful.preimage (r ≫ Pro.π F i)) =
    Pro.const.map (Pro.const.preimage (r ≫ Pro.π F i))
  simp

/-- Applying `Pro.const.map` to the `i`-th component of `constHomMkEquiv X F r` recovers
`r ≫ Pro.π F i`. -/
@[reassoc, grind =]
theorem const_map_constHomMkEquiv_coe (X : C) (F : I ⥤ C)
    (r : Pro.const.obj X ⟶ Pro.mk F) (i : I) :
    Pro.const.map ((constHomMkEquiv X F r).1 i) = r ≫ Pro.π F i := by
  simp

/-- Postcomposing `(constHomMkEquiv X F).symm c` with `Pro.π F i` gives `Pro.const.map (c.1 i)`. -/
@[reassoc (attr := simp), grind =]
theorem constHomMkEquiv_symm_comp_π (X : C) (F : I ⥤ C)
    (c : { c : ∀ i : I, X ⟶ F.obj i // ∀ ⦃i j : I⦄ (a : i ⟶ j), c i ≫ F.map a = c j }) (i : I) :
    (constHomMkEquiv X F).symm c ≫ Pro.π F i = Pro.const.map (c.1 i) := by
  simp [constHomMkEquiv, coneOfFamily]

end StageAndCone

/-! ### Covariant functoriality `Pro.map` and full faithfulness -/

section Functoriality

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]

/-- Covariant functor `Pro C ⥤ Pro D` induced by a functor `G : C ⥤ D` sharing the same morphism
universe `v`. -/
def map (G : C ⥤ D) : Pro C ⥤ Pro D :=
  (indMap G.op).op

/-- Natural isomorphism `Pro.const ⋙ map G ≅ G ⋙ Pro.const` expressing compatibility of
`map G` with the constant-object embedding. -/
def constCompMapIso (G : C ⥤ D) : Pro.const ⋙ map G ≅ G ⋙ Pro.const :=
  NatIso.ofComponents (fun X ↦ ((indMapUnitIso G.op).app (op X)).op) fun f ↦
    Quiver.Hom.unop_inj ((indMapUnitIso G.op).hom.naturality f.op).symm

/-- Natural isomorphism `Pro.lim ⋙ map G ≅ (whiskeringRight I C D).obj G ⋙ Pro.lim`
expressing compatibility of `map G` with cofiltered presentations. -/
def limCompMapIso (G : C ⥤ D) (I : Type v) [SmallCategory I] [IsCofiltered I] :
    Pro.lim (I := I) ⋙ map G ≅ (Functor.whiskeringRight I C D).obj G ⋙ Pro.lim :=
  NatIso.ofComponents
    (fun F ↦ (indLimCompIndMapObjIso G.op F.op).op)
    fun α ↦ Quiver.Hom.unop_inj <| by
      have hnat := (indLimCompIndMapIso G.op Iᵒᵖ).hom.naturality (NatTrans.op α)
      exact hnat.symm

/-- Naturality of `(constCompMapIso G).hom` along `Pro.const.map f`. -/
@[reassoc, grind =]
theorem map_const_map_comp_constCompMapIso_hom (G : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    (map G).map (Pro.const.map f) ≫ (constCompMapIso G).hom.app Y =
      (constCompMapIso G).hom.app X ≫ Pro.const.map (G.map f) :=
  (constCompMapIso G).hom.naturality f

/-- Compatibility of `map G`, `constCompMapIso G`, and `limCompMapIso G I` with the canonical
stage projections `Pro.π`. -/
@[reassoc (attr := simp), grind =]
theorem map_π_comp_constCompMapIso_hom (G : C ⥤ D)
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) (i : I) :
    (map G).map (Pro.π F i) ≫ (constCompMapIso G).hom.app (F.obj i) =
      (limCompMapIso G I).hom.app F ≫ Pro.π (F ⋙ G) i := by
  apply Quiver.Hom.unop_inj
  dsimp only [unop_comp, map, constCompMapIso, limCompMapIso, NatIso.ofComponents_hom_app,
    Iso.op_hom, Iso.app_hom, Functor.op_map, unop_op]
  rw [Pro.π_def, Pro.π_def]
  exact (ι_comp_indLimCompIndMapObjIso_hom G.op F.op (op i)).symm

/-- Inverse-side compatibility of `limCompMapIso G I` and `constCompMapIso G` with `Pro.π`. -/
@[reassoc, grind =]
theorem limCompMapIso_inv_app_comp_map_π (G : C ⥤ D)
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) (i : I) :
    (limCompMapIso G I).inv.app F ≫ (map G).map (Pro.π F i) =
      Pro.π (F ⋙ G) i ≫ (constCompMapIso G).inv.app (F.obj i) := by
  rw [← cancel_mono ((constCompMapIso G).hom.app (F.obj i)), Category.assoc, Category.assoc,
    map_π_comp_constCompMapIso_hom, Iso.inv_hom_id_app_assoc]
  simp

@[reassoc]
private theorem limCompMapIso_inv_comp_map_π_comp_constCompMapIso_hom (G : C ⥤ D)
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) (i : I) :
    (limCompMapIso G I).inv.app F ≫ (map G).map (Pro.π F i) ≫
      (constCompMapIso G).hom.app (F.obj i) = Pro.π (F ⋙ G) i := by
  rw [map_π_comp_constCompMapIso_hom, Iso.inv_hom_id_app_assoc]

private def stageMap (G : C ⥤ D) {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) (Y : C) (u : Pro.mk F ⟶ Pro.const.obj Y) :
    Pro.mk (F ⋙ G) ⟶ Pro.const.obj (G.obj Y) :=
  (limCompMapIso G I).inv.app F ≫ (map G).map u ≫ (constCompMapIso G).hom.app Y

private theorem stageMap_π_comp_const_map (G : C ⥤ D)
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) {Y : C}
    (i : I) (f : F.obj i ⟶ Y) :
    stageMap G F Y (Pro.π F i ≫ Pro.const.map f) =
      Pro.π (F ⋙ G) i ≫ Pro.const.map (G.map f) := by
  dsimp only [stageMap]
  have hnat := (constCompMapIso G).hom.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [Functor.map_comp, Category.assoc, hnat,
    limCompMapIso_inv_comp_map_π_comp_constCompMapIso_hom_assoc]

private theorem stageMap_comp_const_map (G : C ⥤ D)
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) {Y₁ Y₂ : C}
    (u : Pro.mk F ⟶ Pro.const.obj Y₁) (b : Y₁ ⟶ Y₂) :
    stageMap G F Y₁ u ≫ Pro.const.map (G.map b) =
      stageMap G F Y₂ (u ≫ Pro.const.map b) := by
  dsimp only [stageMap]
  have hnat := (constCompMapIso G).hom.naturality b
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [Functor.map_comp, Category.assoc, Category.assoc, ← hnat, Category.assoc]

private theorem stageMap_injective (G : C ⥤ D) [G.Faithful]
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) (Y : C) :
    Function.Injective (stageMap G F Y) := by
  intro u₁ u₂ hu
  obtain ⟨i₁, f₁, rfl⟩ := hom_const_exists_eq_π_comp_const_map u₁
  obtain ⟨i₂, f₂, rfl⟩ := hom_const_exists_eq_π_comp_const_map u₂
  rw [stageMap_π_comp_const_map, stageMap_π_comp_const_map,
    π_comp_const_map_eq_iff (F ⋙ G)] at hu
  obtain ⟨k, a₁, a₂, hk⟩ := hu
  dsimp only [Functor.comp_map] at hk
  rw [← G.map_comp, ← G.map_comp] at hk
  exact (π_comp_const_map_eq_iff F f₁ f₂).mpr ⟨k, a₁, a₂, G.map_injective hk⟩

private theorem stageMap_surjective (G : C ⥤ D) [G.Full]
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) (Y : C) :
    Function.Surjective (stageMap G F Y) := by
  intro v
  obtain ⟨i, h, rfl⟩ := hom_const_exists_eq_π_comp_const_map v
  refine ⟨Pro.π F i ≫ Pro.const.map (G.preimage h), ?_⟩
  rw [stageMap_π_comp_const_map, G.map_preimage]

/-- If `G : C ⥤ D` is faithful, then `map G : Pro C ⥤ Pro D` is faithful. -/
instance instFaithfulMap (G : C ⥤ D) [G.Faithful] : (map G).Faithful where
  map_injective {A B} w₁ w₂ hw := by
    obtain ⟨I₁, _, _, F₁, ⟨e₁⟩⟩ := exists_iso_mk A
    obtain ⟨I₂, _, _, F₂, ⟨e₂⟩⟩ := exists_iso_mk B
    suffices e₁.inv ≫ w₁ ≫ e₂.hom = e₁.inv ≫ w₂ ≫ e₂.hom by
      simpa using e₁.hom ≫= this =≫ e₂.inv
    apply Pro.hom_ext
    intro j
    apply stageMap_injective G F₁ (F₂.obj j)
    dsimp only [stageMap]
    simp only [Functor.map_comp, hw]

/-- If `G : C ⥤ D` is full and faithful, then `map G : Pro C ⥤ Pro D` is full. -/
instance instFullMap (G : C ⥤ D) [G.Full] [G.Faithful] : (map G).Full where
  map_surjective {A B} w' := by
    obtain ⟨I₁, _, _, F₁, ⟨e₁⟩⟩ := exists_iso_mk A
    obtain ⟨I₂, _, _, F₂, ⟨e₂⟩⟩ := exists_iso_mk B
    let w₀ : Pro.mk (F₁ ⋙ G) ⟶ Pro.mk (F₂ ⋙ G) :=
      (limCompMapIso G I₁).inv.app F₁ ≫ (map G).map e₁.inv ≫ w' ≫
        (map G).map e₂.hom ≫ (limCompMapIso G I₂).hom.app F₂
    have hbij : ∀ j : I₂, Function.Bijective (stageMap G F₁ (F₂.obj j)) :=
      fun j ↦ ⟨stageMap_injective G F₁ (F₂.obj j), stageMap_surjective G F₁ (F₂.obj j)⟩
    let u : ∀ j : I₂, Pro.mk F₁ ⟶ Pro.const.obj (F₂.obj j) :=
      fun j ↦ (Equiv.ofBijective _ (hbij j)).symm (w₀ ≫ Pro.π (F₂ ⋙ G) j)
    have hu : ∀ j : I₂, stageMap G F₁ (F₂.obj j) (u j) = w₀ ≫ Pro.π (F₂ ⋙ G) j :=
      fun j ↦ (Equiv.ofBijective _ (hbij j)).apply_symm_apply _
    let c : Cone (F₂ ⋙ Pro.const) :=
      { pt := Pro.mk F₁
        π :=
          { app := u
            naturality := fun j₁ j₂ b ↦ by
              dsimp
              rw [Category.id_comp]
              apply stageMap_injective G F₁ (F₂.obj j₂)
              rw [← stageMap_comp_const_map, hu j₁, Category.assoc, hu j₂]
              exact w₀ ≫= (Pro.π_naturality (F₂ ⋙ G) b).symm } }
    let w : Pro.mk F₁ ⟶ Pro.mk F₂ := Pro.lift c
    have hw : (limCompMapIso G I₁).inv.app F₁ ≫ (map G).map w ≫
        (limCompMapIso G I₂).hom.app F₂ = w₀ := by
      apply Pro.hom_ext
      intro j
      have hleg : Pro.lift c ≫ Pro.π F₂ j = u j := Pro.lift_π c j
      calc
        ((limCompMapIso G I₁).inv.app F₁ ≫ (map G).map w ≫
            (limCompMapIso G I₂).hom.app F₂) ≫ Pro.π (F₂ ⋙ G) j
            = (limCompMapIso G I₁).inv.app F₁ ≫ (map G).map w ≫
                (map G).map (Pro.π F₂ j) ≫ (constCompMapIso G).hom.app (F₂.obj j) := by
              rw [Category.assoc, Category.assoc, map_π_comp_constCompMapIso_hom]
        _ = stageMap G F₁ (F₂.obj j) (w ≫ Pro.π F₂ j) := by
              simp [stageMap, Functor.map_comp]
        _ = stageMap G F₁ (F₂.obj j) (u j) := by rw [hleg]
        _ = w₀ ≫ Pro.π (F₂ ⋙ G) j := hu j
    refine ⟨e₁.hom ≫ w ≫ e₂.inv, ?_⟩
    have hw' : (map G).map w =
        (map G).map e₁.inv ≫ w' ≫ (map G).map e₂.hom := by
      simpa [w₀] using (limCompMapIso G I₁).hom.app F₁ ≫= hw =≫ (limCompMapIso G I₂).inv.app F₂
    simp [Functor.map_comp, hw', ← Functor.map_comp_assoc]

end Functoriality

end PaperLib.CategoryTheory.Pro

namespace PaperLib.CategoryTheory.Functor

universe v u₁ u₂

/-- A fully faithful functor `G : C ⥤ D` induces a fully faithful functor
`PaperLib.CategoryTheory.Pro.map G : Pro C ⥤ Pro D`. -/
def FullyFaithful.proMap {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    {G : C ⥤ D} (hG : G.FullyFaithful) : (PaperLib.CategoryTheory.Pro.map G).FullyFaithful :=
  have := hG.full
  have := hG.faithful
  .ofFullyFaithful (PaperLib.CategoryTheory.Pro.map G)

end PaperLib.CategoryTheory.Functor

namespace PaperLib.CategoryTheory.Pro

universe v

/-! ### Concrete `[Nontrivial]` and non-constancy benchmarks on `Type v` -/

section Benchmarks

/-- The Cantor finite-prefix diagram `AsSmall.{v} ℕᵒᵖ ⥤ Type v`, sending stage `n` to
`ULift.{v} (Fin n → Bool)` and each transition `m ≤ n` (`n ⟶ m` in `ℕᵒᵖ`) to prefix restriction. -/
@[expose]
def cantorPrefixDiagram : AsSmall.{v} ℕᵒᵖ ⥤ Type v where
  obj k := ULift.{v} (Fin (AsSmall.down.obj k).unop → Bool)
  map {k₁ k₂} f := TypeCat.ofHom fun s ↦
    ULift.up fun i ↦ s.down (Fin.castLE (leOfHom (AsSmall.down.map f).unop) i)

/-- Explicit stage description of `cantorPrefixDiagram`. -/
theorem cantorPrefixDiagram_obj (k : AsSmall.{v} ℕᵒᵖ) :
    cantorPrefixDiagram.obj k = ULift.{v} (Fin (AsSmall.down.obj k).unop → Bool) :=
  rfl

private def constBoolCone (b : Bool) :
    { c : ∀ k : AsSmall.{v} ℕᵒᵖ, ULift.{v} Unit ⟶ cantorPrefixDiagram.obj k //
        ∀ ⦃k₁ k₂ : AsSmall.{v} ℕᵒᵖ⦄ (a : k₁ ⟶ k₂),
          c k₁ ≫ cantorPrefixDiagram.map a = c k₂ } :=
  ⟨fun _ ↦ TypeCat.ofHom fun _ ↦ ULift.up fun _ ↦ b, fun _ _ _ ↦ rfl⟩

private def stepCone :
    { c : ∀ k : AsSmall.{v} ℕᵒᵖ, ULift.{v} Unit ⟶ cantorPrefixDiagram.obj k //
        ∀ ⦃k₁ k₂ : AsSmall.{v} ℕᵒᵖ⦄ (a : k₁ ⟶ k₂),
          c k₁ ≫ cantorPrefixDiagram.map a = c k₂ } :=
  ⟨fun _ ↦ TypeCat.ofHom fun _ ↦ ULift.up fun i ↦ decide (i.1 = 0), fun _ _ _ ↦ rfl⟩

private def stageIdx (n : ℕ) : AsSmall.{v} ℕᵒᵖ :=
  AsSmall.up.obj (op n)

private theorem stageIdx_val (n : ℕ) : (AsSmall.down.obj (stageIdx.{v} n)).unop = n :=
  rfl

/-- Incoming cone morphisms `Pro.const.obj (ULift.{v} Unit) ⟶ Pro.mk cantorPrefixDiagram` form a
`Nontrivial` type. -/
instance instNontrivialConstHomCantorPrefix :
    Nontrivial (Pro.const.obj (ULift.{v} Unit) ⟶ Pro.mk cantorPrefixDiagram) := by
  refine ⟨(constHomMkEquiv _ _).symm (constBoolCone false),
    (constHomMkEquiv _ _).symm (constBoolCone true), fun h ↦ ?_⟩
  have hc := congrArg (fun r ↦ (constHomMkEquiv _ _ r).1 (stageIdx.{v} 1)) h
  simp only [Equiv.apply_symm_apply] at hc
  have hval := congrArg (fun f ↦ (f (ULift.up ())).down) hc
  have hbit := congrFun hval ⟨0, by rw [stageIdx_val]; exact Nat.zero_lt_one⟩
  exact Bool.false_ne_true hbit

/-- Outgoing stage morphisms `Pro.mk cantorPrefixDiagram ⟶ Pro.const.obj (ULift.{v} Bool)` form a
`Nontrivial` type, witnessed by reading bit `0` at stage `1` versus bit `1` at stage `2`. -/
instance instNontrivialCantorPrefixHomConstBool :
    Nontrivial (Pro.mk cantorPrefixDiagram.{v} ⟶ Pro.const.obj (ULift.{v} Bool)) := by
  let read₀ : cantorPrefixDiagram.obj (stageIdx.{v} 1) ⟶ ULift.{v} Bool :=
    TypeCat.ofHom fun s ↦ ULift.up (s.down ⟨0, by rw [stageIdx_val]; exact Nat.zero_lt_one⟩)
  let read₁ : cantorPrefixDiagram.obj (stageIdx.{v} 2) ⟶ ULift.{v} Bool :=
    TypeCat.ofHom fun s ↦ ULift.up (s.down ⟨1, by rw [stageIdx_val]; decide⟩)
  refine ⟨Pro.π cantorPrefixDiagram (stageIdx 1) ≫ Pro.const.map read₀,
    Pro.π cantorPrefixDiagram (stageIdx 2) ≫ Pro.const.map read₁, fun h ↦ ?_⟩
  obtain ⟨k, a₁, a₂, hk⟩ := (π_comp_const_map_eq_iff cantorPrefixDiagram read₀ read₁).mp h
  let testVec : cantorPrefixDiagram.obj k :=
    ULift.up fun i ↦ decide (i.1 = 1)
  have hval := congrArg (fun f ↦ (f testVec).down) hk
  dsimp [cantorPrefixDiagram, read₀, read₁, stageIdx] at hval
  exact Bool.false_ne_true hval

/-- The pro-category `Pro (Type v)` is nontrivial. -/
scoped instance instNontrivialProType : Nontrivial (Pro (Type v)) := by
  refine ⟨Pro.const.obj (ULift.{v} Empty), Pro.const.obj (ULift.{v} Unit), fun h ↦ ?_⟩
  have e : Pro.const.obj (ULift.{v} Unit) ≅ Pro.const.obj (ULift.{v} Empty) := eqToIso h.symm
  have f : ULift.{v} Unit ⟶ ULift.{v} Empty := Pro.const.preimage e.hom
  exact Empty.elim (f (ULift.up ())).down

/-- The Cantor prefix pro-set `Pro.mk cantorPrefixDiagram` is genuinely non-constant: it is not
isomorphic in `Pro (Type v)` to `Pro.const.obj (ULift.{v} Bool)`. -/
theorem isEmpty_iso_cantorPrefixDiagram_const_bool :
    IsEmpty (Pro.mk cantorPrefixDiagram.{v} ≅ Pro.const.obj (ULift.{v} Bool)) := by
  refine ⟨fun e ↦ ?_⟩
  let φ : { c : ∀ k : AsSmall.{v} ℕᵒᵖ, ULift.{v} Unit ⟶ cantorPrefixDiagram.obj k //
        ∀ ⦃k₁ k₂ : AsSmall.{v} ℕᵒᵖ⦄ (a : k₁ ⟶ k₂),
          c k₁ ≫ cantorPrefixDiagram.map a = c k₂ } ≃ Bool :=
    (constHomMkEquiv (ULift.{v} Unit) cantorPrefixDiagram).symm.trans <|
      (Iso.homCongr (Iso.refl _) e).trans <|
      Pro.const.fullyFaithful.homEquiv.symm.trans
        { toFun := fun f ↦ (f (ULift.up ())).down
          invFun := fun b ↦ TypeCat.ofHom fun _ ↦ ULift.up b
          left_inv := fun f ↦ by
            apply ConcreteCategory.hom_ext
            rintro ⟨⟨⟩⟩
            rfl
          right_inv := fun _ ↦ rfl }
  have hne₀₁ : constBoolCone.{v} false ≠ constBoolCone.{v} true := fun h ↦ by
    have hval := congrArg (fun c ↦ (c.1 (stageIdx 1) (ULift.up ())).down) h
    exact Bool.false_ne_true (congrFun hval ⟨0, by rw [stageIdx_val]; exact Nat.zero_lt_one⟩)
  have hne₀₂ : constBoolCone.{v} false ≠ stepCone.{v} := fun h ↦ by
    have hval := congrArg (fun c ↦ (c.1 (stageIdx 1) (ULift.up ())).down) h
    exact Bool.false_ne_true (congrFun hval ⟨0, by rw [stageIdx_val]; exact Nat.zero_lt_one⟩)
  have hne₁₂ : constBoolCone.{v} true ≠ stepCone.{v} := fun h ↦ by
    have hval := congrArg (fun c ↦ (c.1 (stageIdx 2) (ULift.up ())).down) h
    exact Bool.false_ne_true (congrFun hval ⟨1, by rw [stageIdx_val]; decide⟩).symm
  cases h0 : φ (constBoolCone false) <;>
    cases h1 : φ (constBoolCone true) <;>
    cases h2 : φ stepCone
  · exact hne₀₁ (φ.injective (h0.trans h1.symm))
  · exact hne₀₁ (φ.injective (h0.trans h1.symm))
  · exact hne₀₂ (φ.injective (h0.trans h2.symm))
  · exact hne₁₂ (φ.injective (h1.trans h2.symm))
  · exact hne₁₂ (φ.injective (h1.trans h2.symm))
  · exact hne₀₂ (φ.injective (h0.trans h2.symm))
  · exact hne₀₁ (φ.injective (h0.trans h1.symm))
  · exact hne₀₁ (φ.injective (h0.trans h1.symm))

end Benchmarks

end PaperLib.CategoryTheory.Pro
