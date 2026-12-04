module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Cech.Colimit
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Cech.Map
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Cech.Refinement

/-!
# Cosheaf Descent and Čech Refinement Invariance for Fundamental Groupoids

This module develops cosheaf descent for functors, natural transformations, and natural
isomorphisms out of fundamental groupoids along arbitrary neighbourhood covers, together with Čech
colimit existence, refinement-map invariance, pullback open covers, and homotopy naturality of
covered maps in `Grpd`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.TopCat.pullbackOpens`: pullback of an open family along `f : X ⟶ Y` in `TopCat`.
- `PaperLib.FundamentalGroupoid.IsCompatibleFunctorFamily`,
  `PaperLib.FundamentalGroupoid.glueEquiv`: pairwise compatibility of local functors and descent
  equivalence with `FundamentalGroupoid X ⥤ D`.
- `PaperLib.FundamentalGroupoid.IsCompatibleNatTransFamily`,
  `PaperLib.FundamentalGroupoid.glueNatTrans`,
  `PaperLib.FundamentalGroupoid.glueNatTransEquiv`: compatibility and descent equivalence for
  natural transformations along neighbourhood covers.
- `PaperLib.FundamentalGroupoid.glueNatIso`: gluing of compatible local natural isomorphisms.
- `PaperLib.FundamentalGroupoid.cechRefinementRestrictCocone`,
  `PaperLib.FundamentalGroupoid.cechRefinementCocone`,
  `PaperLib.FundamentalGroupoid.isColimitCechCoconeIso`,
  `PaperLib.FundamentalGroupoid.cechColimitIso`,
  `PaperLib.FundamentalGroupoid.cechColimitCoverIso`,
  `PaperLib.FundamentalGroupoid.cechColimitRefinementHom`: Čech refinement cocones, colimit
  comparison isomorphisms, and refinement-induced colimit morphisms.
- `PaperLib.FundamentalGroupoid.cechMapRestrictCocone`,
  `PaperLib.FundamentalGroupoid.cechColimitMapHom`,
  `PaperLib.FundamentalGroupoid.cechMapDescFunctor`,
  `PaperLib.FundamentalGroupoid.cechMapDescHomotopicNatIso`: covered-map Čech cocones, induced
  colimit morphisms, descended functors, and trace-path natural isomorphisms.

## Main results

- `PaperLib.TopCat.isOpenCover_pullbackOpens`: pullback of an open cover along `f : X ⟶ Y` is an
  open cover.
- `PaperLib.FundamentalGroupoid.natTrans_ext_iff`,
  `PaperLib.FundamentalGroupoid.isIso_natTrans_iff_forall_cover`: local extensionality and local
  invertibility criteria for natural transformations along neighbourhood covers.
- `PaperLib.FundamentalGroupoid.hasColimit_cechDiagram`,
  `PaperLib.FundamentalGroupoid.isColimit_desc_cechRefinementCocone`,
  `PaperLib.FundamentalGroupoid.cechRefinement_desc_eq`,
  `PaperLib.FundamentalGroupoid.isIso_cechColimitRefinementHom`,
  `PaperLib.FundamentalGroupoid.cechColimitRefinementHom_indep`: Čech colimit existence, strict
  identity refinement descent, and refinement-map independence.
- `PaperLib.FundamentalGroupoid.isColimit_desc_pullbackOpens`,
  `PaperLib.FundamentalGroupoid.cechColimitMapHom_comp_cechColimitIso`,
  `PaperLib.FundamentalGroupoid.cechMapDescFunctor_eq_map`,
  `PaperLib.FundamentalGroupoid.cechMapDescHomotopicNatIso_hom_app`: pullback-cover naturality and
  trace-path natural isomorphisms between Čech-descended functors of homotopic covered maps.

## References

- R. Brown, *Topology and Groupoids*, BookSurge, 2006, `ISBN 1-4196-2722-8`, `Zbl 1093.55001`.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998,
  `ISBN 978-0-387-98403-2`, `doi:10.1007/978-1-4757-4721-8`.

## Tags

fundamental groupoid, cosheaf descent, Čech nerve, open cover, refinement invariance, colimit
-/

public section

noncomputable section

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.Limits Set TopologicalSpace Topology
open scoped _root_.FundamentalGroupoid

/-! ### Pullback open families in `TopCat` -/

namespace TopCat

universe v z

variable {X Y Z : _root_.TopCat.{v}} {κ : Type z}

/-- The pullback open family `(f^* V)_k = f⁻¹(V_k)` of an indexed family of open subsets `V` of `Y`
along a morphism `f : X ⟶ Y` in `TopCat`. -/
@[expose]
def pullbackOpens (f : X ⟶ Y) (V : κ → Opens Y) : κ → Opens X :=
  fun k ↦ (V k).comap f.hom

/-- Defining formula for `PaperLib.TopCat.pullbackOpens`. -/
theorem pullbackOpens_def (f : X ⟶ Y) (V : κ → Opens Y) :
    pullbackOpens f V = fun k ↦ (V k).comap f.hom := rfl

/-- Evaluation of `PaperLib.TopCat.pullbackOpens` at an index `k : κ`. -/
@[grind =]
theorem pullbackOpens_apply (f : X ⟶ Y) (V : κ → Opens Y) (k : κ) :
    pullbackOpens f V k = (V k).comap f.hom := rfl

/-- Membership characterization for `PaperLib.TopCat.pullbackOpens`. -/
@[grind =]
theorem mem_pullbackOpens {f : X ⟶ Y} {V : κ → Opens Y} {k : κ} {x : X} :
    x ∈ pullbackOpens f V k ↔ f x ∈ V k := Iff.rfl

/-- Underlying set of the `k`-th member of `PaperLib.TopCat.pullbackOpens`. -/
@[simp]
theorem coe_pullbackOpens (f : X ⟶ Y) (V : κ → Opens Y) (k : κ) :
    (pullbackOpens f V k : Set X) = f ⁻¹' (V k : Set Y) := rfl

/-- Pulling back an open family along the identity morphism `𝟙 X` leaves it unchanged. -/
@[simp]
theorem pullbackOpens_id (V : κ → Opens X) : pullbackOpens (𝟙 X) V = V := rfl

/-- Contravariant functoriality of `PaperLib.TopCat.pullbackOpens` along composition in
`TopCat`. -/
theorem pullbackOpens_comp (f : X ⟶ Y) (g : Y ⟶ Z) (W : κ → Opens Z) :
    pullbackOpens (f ≫ g) W = pullbackOpens f (pullbackOpens g W) := rfl

/-- Every member `(f^* V)_k` of the pullback open family maps into `V_k` under `f`. -/
theorem mapsTo_pullbackOpens (f : X ⟶ Y) (V : κ → Opens Y) (k : κ) :
    MapsTo f (pullbackOpens f V k) (V k) :=
  fun _ hx ↦ hx

/-- Pulling back an open cover of `Y` along a morphism `f : X ⟶ Y` in `TopCat` yields an open
cover of `X`. -/
theorem isOpenCover_pullbackOpens (f : X ⟶ Y) {V : κ → Opens Y} (hV : IsOpenCover V) :
    IsOpenCover (pullbackOpens f V) :=
  hV.comap f.hom

end TopCat

/-! ### Cosheaf descent for functors, natural transformations, and natural isomorphisms -/

namespace FundamentalGroupoid

open _root_.TauCeti.FundamentalGroupoid

section CoverDescent
open _root_.FundamentalGroupoid

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Composing the left pairwise-intersection inclusion functor with the subspace inclusion functor
of `U i` agrees strictly with the subspace inclusion functor of `U i ∩ U j`. -/
theorem map_inclusion_left_comp_subtypeVal (U : ι → Set X) (i j : ι) :
    map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i)) ⋙
        map (ContinuousMap.subtypeVal (U i)) =
      map (ContinuousMap.subtypeVal (U i ∩ U j : Set X)) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ p ↦ heq_of_eq
    (_root_.FundamentalGroupoid.map_comp_map (ContinuousMap.subtypeVal (U i))
      (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i)) p).symm

/-- Composing the right pairwise-intersection inclusion functor with the subspace inclusion functor
of `U j` agrees strictly with the subspace inclusion functor of `U i ∩ U j`. -/
theorem map_inclusion_right_comp_subtypeVal (U : ι → Set X) (i j : ι) :
    map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j)) ⋙
        map (ContinuousMap.subtypeVal (U j)) =
      map (ContinuousMap.subtypeVal (U i ∩ U j : Set X)) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ p ↦ heq_of_eq
    (_root_.FundamentalGroupoid.map_comp_map (ContinuousMap.subtypeVal (U j))
      (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j)) p).symm

variable {D : Type*} [Category D]

/-- A family of local functors `F i : FundamentalGroupoid (U i) ⥤ D` on subsets `U : ι → Set X` is
pairwise compatible if for all `i, j : ι` the restrictions of `F i` and `F j` to
`FundamentalGroupoid (U i ∩ U j)` coincide strictly. -/
@[expose]
def IsCompatibleFunctorFamily (U : ι → Set X)
    (F : ∀ i, _root_.FundamentalGroupoid (U i) ⥤ D) : Prop :=
  ∀ i j, map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i)) ⋙ F i =
      map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j)) ⋙ F j

/-- Unfolding characterization of `IsCompatibleFunctorFamily`. -/
@[grind =]
theorem isCompatibleFunctorFamily_iff {U : ι → Set X}
    {F : ∀ i, _root_.FundamentalGroupoid (U i) ⥤ D} : IsCompatibleFunctorFamily U F ↔ ∀ i j,
        map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i)) ⋙ F i =
          map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j)) ⋙ F j := Iff.rfl

/-- Compatible local functors assign identical objects of `D` to every point in `U i ∩ U j`. -/
theorem IsCompatibleFunctorFamily.obj_eq {U : ι → Set X}
    {F : ∀ i, _root_.FundamentalGroupoid (U i) ⥤ D} (hF : IsCompatibleFunctorFamily U F)
    (i j : ι) {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
    (F i).obj (mk ⟨x, hi⟩) = (F j).obj (mk ⟨x, hj⟩) :=
  Functor.congr_obj (hF i j) (mk ⟨x, hi, hj⟩)

/-- Restricting a global functor `G : FundamentalGroupoid X ⥤ D` to every member of `U` produces a
compatible local functor family. -/
theorem isCompatibleFunctorFamily_restrict (U : ι → Set X)
    (G : _root_.FundamentalGroupoid X ⥤ D) :
    IsCompatibleFunctorFamily U (fun i ↦ map (ContinuousMap.subtypeVal (U i)) ⋙ G) := by
  intro i j
  rw [← Functor.assoc, map_inclusion_left_comp_subtypeVal, ← Functor.assoc,
    map_inclusion_right_comp_subtypeVal]

/-- Postcomposing a compatible local functor family with any functor `H : D ⥤ E` preserves
compatibility. -/
theorem IsCompatibleFunctorFamily.comp_functor {E : Type*} [Category E] {U : ι → Set X}
    {F : ∀ i, _root_.FundamentalGroupoid (U i) ⥤ D} (hF : IsCompatibleFunctorFamily U F)
    (H : D ⥤ E) : IsCompatibleFunctorFamily U (fun i ↦ F i ⋙ H) := by
  intro i j
  rw [← Functor.assoc, hF i j, Functor.assoc]

/-- Cosheaf descent equivalence for functors out of `FundamentalGroupoid X` along a neighbourhood
cover `U`: gluing compatible local functors and restricting global functors are mutually inverse
bijections. -/
@[expose]
def glueEquiv {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) :
    { F : ∀ i, _root_.FundamentalGroupoid (U i) ⥤ D // IsCompatibleFunctorFamily U F } ≃
      (_root_.FundamentalGroupoid X ⥤ D) where
  toFun F := glue hU F.1 F.2
  invFun G := ⟨fun i ↦ map (ContinuousMap.subtypeVal (U i)) ⋙ G,
    isCompatibleFunctorFamily_restrict U G⟩
  left_inv F := Subtype.ext (funext fun i ↦ map_subtypeVal_comp_glue hU F.1 F.2 i)
  right_inv G := (eq_glue hU _ (isCompatibleFunctorFamily_restrict U G) fun _ ↦ rfl).symm

/-- Evaluating `glueEquiv hU` on a compatible functor family `F` yields `glue hU F.1 F.2`. -/
@[simp, grind =]
theorem glueEquiv_apply {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (F : { F : ∀ i, _root_.FundamentalGroupoid (U i) ⥤ D // IsCompatibleFunctorFamily U F }) :
    glueEquiv hU F = glue hU F.1 F.2 := rfl

/-- The `i`-th component of `(glueEquiv hU).symm G` is the restriction of `G` to `U i`. -/
@[simp, grind =]
theorem glueEquiv_symm_apply_coe {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (G : _root_.FundamentalGroupoid X ⥤ D) (i : ι) :
    ((glueEquiv hU).symm G).1 i = map (ContinuousMap.subtypeVal (U i)) ⋙ G := rfl

/-- Restricting `glueEquiv hU F` to the subspace `U i` recovers the local functor `F.1 i`. -/
theorem map_subtypeVal_comp_glueEquiv {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (F : { F : ∀ i, _root_.FundamentalGroupoid (U i) ⥤ D // IsCompatibleFunctorFamily U F })
    (i : ι) : map (ContinuousMap.subtypeVal (U i)) ⋙ glueEquiv hU F = F.1 i :=
  map_subtypeVal_comp_glue hU F.1 F.2 i

variable {G₁ G₂ G₃ : _root_.FundamentalGroupoid X ⥤ D}

private lemma natTrans_heq_iff {C : Type*} [Category C] {F₁ F₂ H₁ H₂ : C ⥤ D}
    (hF : F₁ = F₂) (hH : H₁ = H₂) (α : F₁ ⟶ H₁) (β : F₂ ⟶ H₂) : HEq α β ↔
      ∀ z, α.app z = eqToHom (Functor.congr_obj hF z) ≫ β.app z ≫
        eqToHom (Functor.congr_obj hH z).symm := by
  subst hF hH
  constructor
  · rintro rfl z
    simp
  · intro h
    rw [heq_iff_eq]
    ext z
    simpa using h z

/-- A family of local natural transformations
`η i : (map (subtypeVal (U i)) ⋙ G₁) ⟶ (map (subtypeVal (U i)) ⋙ G₂)` is pairwise compatible if
for all `i, j : ι` its restrictions to `FundamentalGroupoid (U i ∩ U j)` agree at every object. -/
@[expose]
def IsCompatibleNatTransFamily (U : ι → Set X)
    (η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂)) : Prop :=
  ∀ i j (z : _root_.FundamentalGroupoid (U i ∩ U j : Set X)),
    (η i).app ((map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i))).obj z) =
      (η j).app ((map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j))).obj z)

/-- Unfolding characterization of `IsCompatibleNatTransFamily`. -/
@[grind =]
theorem isCompatibleNatTransFamily_iff {U : ι → Set X}
    {η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂)} : IsCompatibleNatTransFamily U η ↔
      ∀ i j (z : _root_.FundamentalGroupoid (U i ∩ U j : Set X)),
        (η i).app ((map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i))).obj z) =
          (η j).app
            ((map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j))).obj z) :=
  Iff.rfl

/-- Pointwise characterization of `IsCompatibleNatTransFamily` on points `x ∈ U i` and
`x ∈ U j`. -/
theorem isCompatibleNatTransFamily_iff_app_mk {U : ι → Set X}
    {η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂)} : IsCompatibleNatTransFamily U η ↔
      ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
        (η i).app (mk ⟨x, hi⟩) = (η j).app (mk ⟨x, hj⟩) :=
  ⟨fun h i j x hi hj ↦ h i j (mk ⟨x, hi, hj⟩), fun h i j ⟨⟨x, hi, hj⟩⟩ ↦ h i j x hi hj⟩

/-- Compatible local natural transformations agree pointwise on every overlap `U i ∩ U j`. -/
theorem IsCompatibleNatTransFamily.app_mk_eq {U : ι → Set X}
    {η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂)}
    (hη : IsCompatibleNatTransFamily U η) (i j : ι) {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
    (η i).app (mk ⟨x, hi⟩) = (η j).app (mk ⟨x, hj⟩) :=
  hη i j (mk ⟨x, hi, hj⟩)

/-- Natural-transformation-level characterization of `IsCompatibleNatTransFamily`: the whiskered
restrictions of `η i` and `η j` to `FundamentalGroupoid (U i ∩ U j)` coincide as morphisms of
functors. -/
theorem isCompatibleNatTransFamily_iff_heq_whiskerLeft {U : ι → Set X}
    {η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂)} : IsCompatibleNatTransFamily U η ↔ ∀ i j,
        HEq (Functor.whiskerLeft
            (map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i))) (η i))
          (Functor.whiskerLeft
            (map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j))) (η j)) := by
  have hdom : ∀ i j (G : _root_.FundamentalGroupoid X ⥤ D),
      map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i)) ⋙
          map (ContinuousMap.subtypeVal (U i)) ⋙ G =
        map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j)) ⋙
          map (ContinuousMap.subtypeVal (U j)) ⋙ G := by
    intro i j G
    rw [← Functor.assoc, map_inclusion_left_comp_subtypeVal, ← Functor.assoc,
      map_inclusion_right_comp_subtypeVal]
  refine forall₂_congr fun i j ↦ ?_
  rw [natTrans_heq_iff (hdom i j G₁) (hdom i j G₂)]
  refine forall_congr' fun z ↦ ?_
  let e₁ : (map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i)) ⋙
        map (ContinuousMap.subtypeVal (U i)) ⋙ G₁).obj z ⟶
      (map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j)) ⋙
        map (ContinuousMap.subtypeVal (U j)) ⋙ G₁).obj z :=
    eqToHom (Functor.congr_obj (hdom i j G₁) z)
  let e₂ : (map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j)) ⋙
        map (ContinuousMap.subtypeVal (U j)) ⋙ G₂).obj z ⟶
      (map (ContinuousMap.inclusion (inter_subset_left : U i ∩ U j ⊆ U i)) ⋙
        map (ContinuousMap.subtypeVal (U i)) ⋙ G₂).obj z :=
    eqToHom (Functor.congr_obj (hdom i j G₂) z).symm
  have he₁ : (e₁ : G₁.obj (mk z.as.1) ⟶ G₁.obj (mk z.as.1)) = 𝟙 _ := rfl
  have he₂ : (e₂ : G₂.obj (mk z.as.1) ⟶ G₂.obj (mk z.as.1)) = 𝟙 _ := rfl
  let b : G₁.obj (mk z.as.1) ⟶ G₂.obj (mk z.as.1) :=
    (η j).app ((map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j))).obj z)
  have hcomp : (e₁ ≫ (η j).app
      ((map (ContinuousMap.inclusion (inter_subset_right : U i ∩ U j ⊆ U j))).obj z) ≫ e₂ :
      G₁.obj (mk z.as.1) ⟶ G₂.obj (mk z.as.1)) = b := (congrArg (· ≫ (b ≫ e₂)) he₁).trans
      ((Category.id_comp (b ≫ e₂)).trans ((congrArg (b ≫ ·) he₂).trans (Category.comp_id b)))
  exact iff_of_eq (congrArg (_ = ·) hcomp.symm)

/-- Whiskering a global natural transformation `α : G₁ ⟶ G₂` along the subspace inclusions `U i ↪ X`
produces a compatible local natural-transformation family. -/
theorem isCompatibleNatTransFamily_whiskerLeft (U : ι → Set X) (α : G₁ ⟶ G₂) :
    IsCompatibleNatTransFamily U
      (fun i ↦ Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) α) :=
  fun _ _ _ ↦ rfl

/-- The family of identity local natural transformations is pairwise compatible. -/
theorem isCompatibleNatTransFamily_id (U : ι → Set X) (G : _root_.FundamentalGroupoid X ⥤ D) :
    IsCompatibleNatTransFamily (G₁ := G) (G₂ := G) U (fun _ ↦ 𝟙 _) :=
  fun _ _ _ ↦ rfl

/-- Vertical composition preserves pairwise compatibility of local natural transformations. -/
theorem IsCompatibleNatTransFamily.vcomp {U : ι → Set X}
    {η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂)}
    {θ : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₃)}
    (hη : IsCompatibleNatTransFamily U η) (hθ : IsCompatibleNatTransFamily U θ) :
    IsCompatibleNatTransFamily U (fun i ↦ η i ≫ θ i) := by
  intro i j z
  rw [NatTrans.comp_app, NatTrans.comp_app, hη i j z, hθ i j z]
  rfl

/-- Two natural transformations between functors out of `FundamentalGroupoid X` are equal as soon
as their whiskered restrictions to every member of a neighbourhood cover agree. -/
theorem natTrans_ext {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) {α β : G₁ ⟶ G₂}
    (h : ∀ i, Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) α =
      Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) β) : α = β := by
  ext ⟨x⟩
  obtain ⟨i, hi⟩ := hU x
  exact NatTrans.congr_app (h i) (mk ⟨x, mem_of_mem_nhds hi⟩)

/-- Local equality characterization for natural transformations along a neighbourhood cover. -/
theorem natTrans_ext_iff {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) {α β : G₁ ⟶ G₂} : α = β ↔
      ∀ i, Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) α =
        Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) β :=
  ⟨fun h _ ↦ h ▸ rfl, natTrans_ext hU⟩

/-- Gluing a pairwise compatible family of local natural transformations along a neighbourhood
cover `U` into a global natural transformation `G₁ ⟶ G₂`. -/
@[expose]
def glueNatTrans {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (hη : IsCompatibleNatTransFamily U η) : G₁ ⟶ G₂ where
  app c := (η (hU c.as).choose).app (mk ⟨c.as, mem_of_mem_nhds (hU c.as).choose_spec⟩)
  naturality := by
    let appObj : ∀ c : _root_.FundamentalGroupoid X, G₁.obj c ⟶ G₂.obj c := fun c ↦
      (η (hU c.as).choose).app (mk ⟨c.as, mem_of_mem_nhds (hU c.as).choose_spec⟩)
    have happ : ∀ (i : ι) (x : X) (hx : x ∈ U i), appObj (mk x) = (η i).app (mk ⟨x, hx⟩) :=
      fun i x hx ↦ hη.app_mk_eq _ i (mem_of_mem_nhds (hU x).choose_spec) hx
    let S : Subgroupoid (_root_.FundamentalGroupoid X) :=
      { arrows := fun c d ↦ {f | G₁.map f ≫ appObj d = appObj c ≫ G₂.map f}
        inv := fun {c d f} hf ↦ by
          simp only [mem_ofPred_eq, Groupoid.inv_eq_inv] at hf ⊢
          calc G₁.map (CategoryTheory.inv f) ≫ appObj c
              = G₁.map (CategoryTheory.inv f) ≫ (appObj c ≫ G₂.map f) ≫
                  G₂.map (CategoryTheory.inv f) := by
                rw [Category.assoc, ← G₂.map_comp, IsIso.hom_inv_id, G₂.map_id, Category.comp_id]
            _ = (G₁.map (CategoryTheory.inv f) ≫ G₁.map f) ≫ appObj d ≫
                  G₂.map (CategoryTheory.inv f) := by
                rw [← hf]
                simp only [Category.assoc]
            _ = appObj d ≫ G₂.map (CategoryTheory.inv f) := by
                rw [← G₁.map_comp, IsIso.inv_hom_id, G₁.map_id, Category.id_comp]
        mul := fun {c d e f} hf {g} hg ↦ by
          simp only [mem_ofPred_eq, Functor.map_comp] at hf hg ⊢
          rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc] }
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← iSup_im_map_subtypeVal_eq_top hU]
      refine iSup_le fun i ↦ ?_
      rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, g⟩ -
      change G₁.map ((map (ContinuousMap.subtypeVal (U i))).map g) ≫ appObj (mk b) =
        appObj (mk a) ≫ G₂.map ((map (ContinuousMap.subtypeVal (U i))).map g)
      rw [happ i a ha, happ i b hb]
      exact (η i).naturality g
    intro c d f
    have hf : f ∈ S.arrows c d := by
      rw [hS]
      trivial
    exact hf

/-- On any point `x ∈ U i`, the component of `glueNatTrans hU η hη` agrees with `(η i).app`. -/
theorem glueNatTrans_app_mk {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (hη : IsCompatibleNatTransFamily U η) (i : ι) {x : X} (hx : x ∈ U i) :
    (glueNatTrans hU η hη).app (mk x) = (η i).app (mk ⟨x, hx⟩) :=
  hη.app_mk_eq _ i (mem_of_mem_nhds (hU x).choose_spec) hx

/-- Whiskering `glueNatTrans hU η hη` along the subspace inclusion of `U i` recovers `η i`. -/
theorem whiskerLeft_glueNatTrans {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (hη : IsCompatibleNatTransFamily U η) (i : ι) :
    Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) (glueNatTrans hU η hη) = η i := by
  ext ⟨⟨x, hx⟩⟩
  exact glueNatTrans_app_mk hU η hη i hx

/-- Uniqueness of `glueNatTrans`: any global natural transformation restricting to `η i` on every
`U i` coincides with `glueNatTrans hU η hη`. -/
theorem eq_glueNatTrans {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (hη : IsCompatibleNatTransFamily U η) {α : G₁ ⟶ G₂}
    (hα : ∀ i, Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) α = η i) :
    α = glueNatTrans hU η hη :=
  natTrans_ext hU fun i ↦ (hα i).trans (whiskerLeft_glueNatTrans hU η hη i).symm

/-- Gluing the family of identity local natural transformations yields `𝟙 G`. -/
@[simp]
theorem glueNatTrans_id {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (G : _root_.FundamentalGroupoid X ⥤ D) :
    glueNatTrans hU (fun _ ↦ 𝟙 _) (isCompatibleNatTransFamily_id U G) = 𝟙 G :=
  (eq_glueNatTrans hU (fun _ ↦ 𝟙 _) (isCompatibleNatTransFamily_id U G) (α := 𝟙 G)
    fun _ ↦ rfl).symm

/-- Gluing compatible local natural transformations commutes with vertical composition. -/
theorem glueNatTrans_vcomp {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (θ : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂) ⟶
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₃))
    (hη : IsCompatibleNatTransFamily U η) (hθ : IsCompatibleNatTransFamily U θ) :
    glueNatTrans hU (fun i ↦ η i ≫ θ i) (hη.vcomp hθ) =
      glueNatTrans hU η hη ≫ glueNatTrans hU θ hθ := by
  symm
  refine eq_glueNatTrans hU _ (hη.vcomp hθ) fun i ↦ ?_
  rw [Functor.whiskerLeft_comp, whiskerLeft_glueNatTrans, whiskerLeft_glueNatTrans]

/-- Cosheaf descent equivalence for natural transformations between functors out of
`FundamentalGroupoid X` along a neighbourhood cover `U`. -/
@[expose]
def glueNatTransEquiv {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) :
    { η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
        (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂) //
      IsCompatibleNatTransFamily U η } ≃ (G₁ ⟶ G₂) where
  toFun η := glueNatTrans hU η.1 η.2
  invFun α := ⟨fun i ↦ Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) α,
    isCompatibleNatTransFamily_whiskerLeft U α⟩
  left_inv η := Subtype.ext (funext fun i ↦ whiskerLeft_glueNatTrans hU η.1 η.2 i)
  right_inv α :=
    (eq_glueNatTrans hU _ (isCompatibleNatTransFamily_whiskerLeft U α) fun _ ↦ rfl).symm

/-- Evaluating `glueNatTransEquiv hU` on a compatible family `η` yields `glueNatTrans hU η.1 η.2`.
-/
@[simp, grind =]
theorem glueNatTransEquiv_apply {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (η : { η : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ⟶
        (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂) // IsCompatibleNatTransFamily U η }) :
    glueNatTransEquiv hU η = glueNatTrans hU η.1 η.2 := rfl

/-- The `i`-th component of `(glueNatTransEquiv hU).symm α` is the restriction of `α` to `U i`. -/
@[simp, grind =]
theorem glueNatTransEquiv_symm_apply_coe {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (α : G₁ ⟶ G₂) (i : ι) : ((glueNatTransEquiv hU).symm α).1 i =
      Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) α := rfl

/-- A natural transformation between functors out of `FundamentalGroupoid X` is an isomorphism if
and only if its whiskered restriction to every member of a neighbourhood cover is an isomorphism. -/
theorem isIso_natTrans_iff_forall_cover {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (α : G₁ ⟶ G₂) :
    IsIso α ↔ ∀ i, IsIso (Functor.whiskerLeft (map (ContinuousMap.subtypeVal (U i))) α) := by
  constructor
  · intro hα i
    infer_instance
  · intro h
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨x⟩
    obtain ⟨i, hi⟩ := hU x
    have h_iso := h i
    exact (NatTrans.isIso_iff_isIso_app _).1 h_iso (mk ⟨x, mem_of_mem_nhds hi⟩)

/-- If the forward natural transformations of a family of local natural isomorphisms are pairwise
compatible, their inverses are also pairwise compatible. -/
theorem IsCompatibleNatTransFamily.inv_of_iso {U : ι → Set X}
    (e : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ≅
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (he : IsCompatibleNatTransFamily U (fun i ↦ (e i).hom)) :
    IsCompatibleNatTransFamily U (fun i ↦ (e i).inv) := by
  rw [isCompatibleNatTransFamily_iff_app_mk] at he ⊢
  intro i j x hi hj
  let f₁ : G₁.obj (mk x) ⟶ G₂.obj (mk x) := (e i).hom.app (mk ⟨x, hi⟩)
  let g₁ : G₂.obj (mk x) ⟶ G₁.obj (mk x) := (e i).inv.app (mk ⟨x, hi⟩)
  let f₂ : G₁.obj (mk x) ⟶ G₂.obj (mk x) := (e j).hom.app (mk ⟨x, hj⟩)
  let g₂ : G₂.obj (mk x) ⟶ G₁.obj (mk x) := (e j).inv.app (mk ⟨x, hj⟩)
  have hfg : f₁ = f₂ := he i j x hi hj
  have h₁ : g₁ ≫ f₁ = 𝟙 (G₂.obj (mk x)) := (e i).inv_hom_id_app (mk ⟨x, hi⟩)
  have h₂ : f₂ ≫ g₂ = 𝟙 (G₁.obj (mk x)) := (e j).hom_inv_id_app (mk ⟨x, hj⟩)
  change g₁ = g₂
  rw [← Category.comp_id g₁, ← h₂, ← hfg, ← Category.assoc, h₁, Category.id_comp]

/-- Gluing a pairwise compatible family of local natural isomorphisms along a neighbourhood cover
`U` into a global natural isomorphism `G₁ ≅ G₂`. -/
@[expose]
def glueNatIso {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (e : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ≅
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (he : IsCompatibleNatTransFamily U (fun i ↦ (e i).hom)) : G₁ ≅ G₂ where
  hom := glueNatTrans hU (fun i ↦ (e i).hom) he
  inv := glueNatTrans hU (fun i ↦ (e i).inv) (he.inv_of_iso e)
  hom_inv_id := by
    rw [← glueNatTrans_vcomp, ← glueNatTrans_id hU G₁]
    congr 1
    funext i
    exact (e i).hom_inv_id
  inv_hom_id := by
    rw [← glueNatTrans_vcomp, ← glueNatTrans_id hU G₂]
    congr 1
    funext i
    exact (e i).inv_hom_id

/-- The forward morphism of `glueNatIso hU e he` is obtained by gluing `(e i).hom`. -/
@[simp, grind =]
theorem glueNatIso_hom {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (e : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ≅
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (he : IsCompatibleNatTransFamily U (fun i ↦ (e i).hom)) :
    (glueNatIso hU e he).hom = glueNatTrans hU (fun i ↦ (e i).hom) he := rfl

/-- The inverse morphism of `glueNatIso hU e he` is obtained by gluing `(e i).inv`. -/
@[simp, grind =]
theorem glueNatIso_inv {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (e : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ≅
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (he : IsCompatibleNatTransFamily U (fun i ↦ (e i).hom)) :
    (glueNatIso hU e he).inv = glueNatTrans hU (fun i ↦ (e i).inv) (he.inv_of_iso e) := rfl

/-- Left-whiskering `glueNatIso hU e he` along the subspace inclusion of `U i` recovers `e i`. -/
theorem whiskerLeft_glueNatIso {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (e : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ≅
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (he : IsCompatibleNatTransFamily U (fun i ↦ (e i).hom)) (i : ι) :
    Functor.isoWhiskerLeft (map (ContinuousMap.subtypeVal (U i))) (glueNatIso hU e he) = e i :=
  Iso.ext (whiskerLeft_glueNatTrans hU (fun i ↦ (e i).hom) he i)

/-- Uniqueness of `glueNatIso`: any global natural isomorphism restricting to `e i` on every `U i`
coincides with `glueNatIso hU e he`. -/
theorem eq_glueNatIso {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (e : ∀ i, (map (ContinuousMap.subtypeVal (U i)) ⋙ G₁) ≅
      (map (ContinuousMap.subtypeVal (U i)) ⋙ G₂))
    (he : IsCompatibleNatTransFamily U (fun i ↦ (e i).hom)) {α : G₁ ≅ G₂}
    (hα : ∀ i, Functor.isoWhiskerLeft (map (ContinuousMap.subtypeVal (U i))) α = e i) :
    α = glueNatIso hU e he :=
  Iso.ext (eq_glueNatTrans hU _ he fun i ↦ congrArg Iso.hom (hα i))

end CoverDescent

/-! #### Non-vacuity and non-tautology witnesses on `ℝ` -/

section Witnesses
open _root_.FundamentalGroupoid

private def realTwoRayCover (b : Bool) : Set ℝ :=
  if b then Set.Iio 1 else Set.Ioi (-1)

private lemma exists_realTwoRayCover_mem_nhds (x : ℝ) : ∃ b, realTwoRayCover b ∈ 𝓝 x := by
  rcases lt_or_ge x 0 with hx | hx
  · exact ⟨true, isOpen_Iio.mem_nhds (hx.trans zero_lt_one)⟩
  · exact ⟨false, isOpen_Ioi.mem_nhds (neg_one_lt_zero.trans_le hx)⟩

/-- Positive non-vacuity witness on the nontrivial space `ℝ` and nontrivial target category
`Discrete Bool`: a neighbourhood cover of `ℝ` carrying a compatible local functor family. -/
theorem exists_isCompatibleFunctorFamily_real :
    ∃ (U : Bool → Set ℝ) (F : ∀ b, _root_.FundamentalGroupoid (U b) ⥤ Discrete Bool),
      (∀ x, ∃ b, U b ∈ 𝓝 x) ∧ IsCompatibleFunctorFamily U F :=
  ⟨realTwoRayCover, fun _ ↦ (Functor.const _).obj (Discrete.mk true),
    exists_realTwoRayCover_mem_nhds, fun _ _ ↦ rfl⟩

/-- Negative non-tautology witness on the nontrivial space `ℝ` and nontrivial target category
`Discrete Bool`: a neighbourhood cover of `ℝ` carrying a local functor family that fails pairwise
compatibility on the overlap `(-1, 1)`. -/
theorem exists_not_isCompatibleFunctorFamily_real :
    ∃ (U : Bool → Set ℝ) (F : ∀ b, _root_.FundamentalGroupoid (U b) ⥤ Discrete Bool),
      (∀ x, ∃ b, U b ∈ 𝓝 x) ∧ ¬ IsCompatibleFunctorFamily U F := by
  refine ⟨realTwoRayCover, fun b ↦ (Functor.const _).obj (Discrete.mk b),
    exists_realTwoRayCover_mem_nhds, ?_⟩
  intro hF
  have h0_true : (0 : ℝ) ∈ realTwoRayCover true := zero_lt_one
  have h0_false : (0 : ℝ) ∈ realTwoRayCover false := neg_one_lt_zero
  have h : true = false := congrArg Discrete.as (hF.obj_eq true false h0_true h0_false)
  exact Bool.noConfusion h

/-- Positive and negative witnesses on `ℝ` for `IsCompatibleNatTransFamily` valued in the
delooping groupoid `SingleObj ℤˣ` of the nontrivial group `ℤˣ`. -/
theorem exists_compatible_and_incompatible_natTransFamily_real :
    ∃ (U : Bool → Set ℝ), (∀ x, ∃ b, U b ∈ 𝓝 x) ∧ (∃ η : ∀ b,
          (map (ContinuousMap.subtypeVal (U b)) ⋙ (Functor.const _).obj (SingleObj.star ℤˣ)) ⟶
            (map (ContinuousMap.subtypeVal (U b)) ⋙ (Functor.const _).obj (SingleObj.star ℤˣ)),
        IsCompatibleNatTransFamily U η) ∧ (∃ η : ∀ b,
          (map (ContinuousMap.subtypeVal (U b)) ⋙ (Functor.const _).obj (SingleObj.star ℤˣ)) ⟶
            (map (ContinuousMap.subtypeVal (U b)) ⋙ (Functor.const _).obj (SingleObj.star ℤˣ)),
        ¬ IsCompatibleNatTransFamily U η) := by
  refine ⟨realTwoRayCover, exists_realTwoRayCover_mem_nhds,
    ⟨fun _ ↦ 𝟙 _, isCompatibleNatTransFamily_id _ _⟩, ?_⟩
  refine ⟨fun b ↦
    { app := fun _ ↦ (if b then (1 : ℤˣ) else (-1 : ℤˣ) : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ)
      naturality := fun _ _ _ ↦ by
        simp only [SingleObj.comp_as_mul]
        exact @mul_comm ℤˣ _ _ _ }, ?_⟩
  intro hη
  have h0_true : (0 : ℝ) ∈ realTwoRayCover true := zero_lt_one
  have h0_false : (0 : ℝ) ∈ realTwoRayCover false := neg_one_lt_zero
  have h : (1 : ℤˣ) = -1 := hη.app_mk_eq true false h0_true h0_false
  have hval : (1 : ℤ) = -1 := congrArg Units.val h
  omega

end Witnesses

/-! ### Čech colimit existence, refinement invariance, pullback covers, and homotopy naturality -/

open _root_.TauCeti.TopCat (CechIndex)
open PaperLib.TopCat

universe u v w z

section RefinementCocone

variable {X : _root_.TopCat.{w}} {ι : Type u} {κ : Type v}
  (U : ι → Opens X) (V : κ → Opens X) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i))

/-- Restricting an arbitrary cocone `c` on the fundamental-groupoid Čech diagram of `V` along a
refinement map `r : ι → κ` (`∀ i, U i ≤ V (r i)`) produces a cocone on the Čech diagram of `U` with
the same vertex. -/
@[expose]
def cechRefinementRestrictCocone (c : Cocone (cechDiagram V)) : Cocone (cechDiagram U) :=
  (Cocone.precompose (cechRefinementNatTrans U V r hr)).obj (c.whisker (CechIndex.map r))

/-- The vertex of `cechRefinementRestrictCocone` coincides with the vertex of `c`. -/
@[simp, grind =]
theorem cechRefinementRestrictCocone_pt (c : Cocone (cechDiagram V)) :
    (cechRefinementRestrictCocone U V r hr c).pt = c.pt := rfl

/-- Formula for the leg of `cechRefinementRestrictCocone` at a Čech simplex `s : CechIndex ι`. -/
@[simp, grind =]
theorem cechRefinementRestrictCocone_ι_app (c : Cocone (cechDiagram V)) (s : CechIndex ι) :
    (cechRefinementRestrictCocone U V r hr c).ι.app s =
      (cechRefinementNatTrans U V r hr).app s ≫ c.ι.app ((CechIndex.map r).obj s) := by
  simp only [cechRefinementRestrictCocone, Cocone.precompose_obj_ι, Cocone.whisker_ι,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.const_obj_obj, Functor.comp_obj]

/-- The canonical Čech cocone of `V` restricted along a refinement map `r : ι → κ`
(`∀ i, U i ≤ V (r i)`), viewed as a cocone on `cechDiagram U` with vertex `πₓ X`. -/
@[expose]
def cechRefinementCocone : Cocone (cechDiagram U) :=
  cechRefinementRestrictCocone U V r hr (cechCocone V)

/-- Defining formula for `cechRefinementCocone`. -/
theorem cechRefinementCocone_def : cechRefinementCocone U V r hr =
      (Cocone.precompose (cechRefinementNatTrans U V r hr)).obj
        ((cechCocone V).whisker (CechIndex.map r)) := rfl

/-- The vertex of `cechRefinementCocone U V r hr` is `(cechCocone V).pt`. -/
@[simp, grind =]
theorem cechRefinementCocone_pt : (cechRefinementCocone U V r hr).pt = (cechCocone V).pt := rfl

/-- Formula for the leg of `cechRefinementCocone U V r hr` at `s : CechIndex ι`. -/
@[simp, grind =]
theorem cechRefinementCocone_ι_app (s : CechIndex ι) : (cechRefinementCocone U V r hr).ι.app s =
      (cechRefinementNatTrans U V r hr).app s ≫
        (cechCocone V).ι.app ((CechIndex.map r).obj s) :=
  cechRefinementRestrictCocone_ι_app U V r hr (cechCocone V) s

/-- Every leg of `cechRefinementCocone U V r hr` coincides strictly with the corresponding leg of
`cechCocone U`. -/
theorem cechRefinementCocone_ι_app_eq_cechCocone (s : CechIndex ι) :
    (cechRefinementCocone U V r hr).ι.app s = (cechCocone U).ι.app s :=
  (cechRefinementCocone_ι_app U V r hr s).trans (cechRefinement_comp_cocone U V r hr s)

end RefinementCocone

section ColimitAndInvariance

variable {X : _root_.TopCat.{w}} {ι : Type u} {κ : Type v}

/-- For every open cover `U` of `X`, the fundamental-groupoid Čech diagram `cechDiagram U` admits a
colimit in `Grpd`. -/
theorem hasColimit_cechDiagram {U : ι → Opens X} (hU : IsOpenCover U) :
    HasColimit (cechDiagram U) :=
  HasColimit.mk ⟨cechCocone U, isColimitCechCocone hU⟩

/-- Any colimit cocone `c` on the fundamental-groupoid Čech diagram of an open cover `U` has vertex
canonically isomorphic in `Grpd` to `πₓ X`. -/
@[expose]
def isColimitCechCoconeIso {U : ι → Opens X} (hU : IsOpenCover U)
    {c : Cocone (cechDiagram U)} (hc : IsColimit c) :
    c.pt ≅ _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.obj X :=
  hc.coconePointUniqueUpToIso (isColimitCechCocone hU)

/-- Composing a leg of `c` with `(isColimitCechCoconeIso hU hc).hom` recovers
`(cechCocone U).ι.app s`. -/
@[simp]
theorem ι_comp_isColimitCechCoconeIso_hom {U : ι → Opens X} (hU : IsOpenCover U)
    {c : Cocone (cechDiagram U)} (hc : IsColimit c) (s : CechIndex ι) :
    c.ι.app s ≫ (isColimitCechCoconeIso hU hc).hom = (cechCocone U).ι.app s :=
  hc.comp_coconePointUniqueUpToIso_hom (isColimitCechCocone hU) s

/-- Composing a leg of `cechCocone U` with `(isColimitCechCoconeIso hU hc).inv` recovers
`c.ι.app s`. -/
@[simp]
theorem cechCocone_ι_comp_isColimitCechCoconeIso_inv {U : ι → Opens X} (hU : IsOpenCover U)
    {c : Cocone (cechDiagram U)} (hc : IsColimit c) (s : CechIndex ι) :
    (cechCocone U).ι.app s ≫ (isColimitCechCoconeIso hU hc).inv = c.ι.app s :=
  hc.comp_coconePointUniqueUpToIso_inv (isColimitCechCocone hU) s

/-- Canonical isomorphism in `Grpd` between the colimit of the fundamental-groupoid Čech diagram of
an open cover `U` and `πₓ X`. -/
@[expose]
def cechColimitIso {U : ι → Opens X} (hU : IsOpenCover U) :
    @colimit _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) ≅
      _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.obj X :=
  @colimit.isoColimitCocone _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU)
    ⟨cechCocone U, isColimitCechCocone hU⟩

/-- Composing a Čech colimit structure leg with `(cechColimitIso hU).hom` recovers the canonical
cocone leg `(cechCocone U).ι.app s`. -/
@[simp]
theorem ι_cechColimitIso_hom {U : ι → Opens X} (hU : IsOpenCover U) (s : CechIndex ι) :
    @colimit.ι _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) s ≫ (cechColimitIso hU).hom =
      (cechCocone U).ι.app s :=
  @colimit.isoColimitCocone_ι_hom _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU)
    ⟨cechCocone U, isColimitCechCocone hU⟩ s

/-- Composing a canonical Čech cocone leg with `(cechColimitIso hU).inv` recovers the colimit
structure leg `colimit.ι`. -/
@[simp]
theorem cechCocone_ι_cechColimitIso_inv {U : ι → Opens X} (hU : IsOpenCover U) (s : CechIndex ι) :
    (cechCocone U).ι.app s ≫ (cechColimitIso hU).inv =
      @colimit.ι _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) s :=
  @colimit.isoColimitCocone_ι_inv _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU)
    ⟨cechCocone U, isColimitCechCocone hU⟩ s

/-- Descending the restricted refinement cocone `cechRefinementCocone U V r hr` from the colimiting
cocone `cechCocone U` yields strictly the identity functor on `πₓ X`. -/
@[simp]
theorem isColimit_desc_cechRefinementCocone {U : ι → Opens X} (hU : IsOpenCover U)
    (V : κ → Opens X) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    (isColimitCechCocone hU).desc (cechRefinementCocone U V r hr) = 𝟙 _ := by
  apply (isColimitCechCocone hU).hom_ext
  intro s
  exact ((isColimitCechCocone hU).fac (cechRefinementCocone U V r hr) s).trans
    ((cechRefinementCocone_ι_app_eq_cechCocone U V r hr s).trans
      (Category.comp_id ((cechCocone U).ι.app s)).symm)

/-- When both `U` and `V` are open covers of `X`, restricting any cocone `cV` on `cechDiagram V`
along any refinement `(r, hr)` and descending from `cechCocone U` produces the exact same morphism
out of `πₓ X` as descending `cV` directly from `cechCocone V`. -/
theorem isColimit_desc_cechRefinementRestrictCocone {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i))
    (cV : Cocone (cechDiagram V)) :
    (isColimitCechCocone hU).desc (cechRefinementRestrictCocone U V r hr cV) =
      (isColimitCechCocone hV).desc cV := by
  apply (isColimitCechCocone hU).hom_ext
  intro s
  rw [(isColimitCechCocone hU).fac, cechRefinementRestrictCocone_ι_app,
    ← (isColimitCechCocone hV).fac cV ((CechIndex.map r).obj s), ← Category.assoc,
    cechRefinement_comp_cocone]
  rfl

/-- Refinement-map independence of cocone descent: for any two refinement maps `(r₁, hr₁)` and
`(r₂, hr₂)` between open covers `U` and `V` of `X` and any cocone `cV` on `cechDiagram V`, the
morphisms descended from the two restricted cocones coincide strictly. -/
theorem cechRefinement_desc_eq {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V)
    (r₁ r₂ : ι → κ) (hr₁ : ∀ i, U i ≤ V (r₁ i)) (hr₂ : ∀ i, U i ≤ V (r₂ i))
    (cV : Cocone (cechDiagram V)) :
    (isColimitCechCocone hU).desc (cechRefinementRestrictCocone U V r₁ hr₁ cV) =
      (isColimitCechCocone hU).desc (cechRefinementRestrictCocone U V r₂ hr₂ cV) := by
  rw [isColimit_desc_cechRefinementRestrictCocone hU hV r₁ hr₁ cV,
    isColimit_desc_cechRefinementRestrictCocone hU hV r₂ hr₂ cV]

/-- Canonical refinement-free isomorphism between the fundamental-groupoid Čech colimits of any two
open covers `U` and `V` of `X`. -/
@[expose]
def cechColimitCoverIso {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V) :
    @colimit _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) ≅
      @colimit _ _ _ _ (cechDiagram V) (hasColimit_cechDiagram hV) :=
  cechColimitIso hU ≪≫ (cechColimitIso hV).symm

/-- The morphism between fundamental-groupoid Čech colimits induced by a specific refinement map
`r : ι → κ` (`∀ i, U i ≤ V (r i)`). -/
@[expose]
def cechColimitRefinementHom {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    @colimit _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) ⟶
      @colimit _ _ _ _ (cechDiagram V) (hasColimit_cechDiagram hV) :=
  @colimit.desc _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU)
    (cechRefinementRestrictCocone U V r hr
      (@colimit.cocone _ _ _ _ (cechDiagram V) (hasColimit_cechDiagram hV)))

/-- Compatibility of `cechColimitRefinementHom` with the Čech colimit structure legs. -/
@[simp]
theorem ι_cechColimitRefinementHom {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i))
    (s : CechIndex ι) : @colimit.ι _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) s ≫
        cechColimitRefinementHom hU hV r hr = (cechRefinementNatTrans U V r hr).app s ≫
        @colimit.ι _ _ _ _ (cechDiagram V) (hasColimit_cechDiagram hV)
          ((CechIndex.map r).obj s) := by
  have : HasColimit (cechDiagram U) := hasColimit_cechDiagram hU
  have : HasColimit (cechDiagram V) := hasColimit_cechDiagram hV
  exact (@colimit.ι_desc _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU)
    (cechRefinementRestrictCocone U V r hr (colimit.cocone (cechDiagram V))) s).trans
      (cechRefinementRestrictCocone_ι_app U V r hr (colimit.cocone (cechDiagram V)) s)

/-- Every refinement-induced morphism `cechColimitRefinementHom hU hV r hr` coincides strictly with
the canonical cover-comparison isomorphism `(cechColimitCoverIso hU hV).hom`. -/
theorem cechColimitRefinementHom_eq_hom {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    cechColimitRefinementHom hU hV r hr = (cechColimitCoverIso hU hV).hom := by
  have : HasColimit (cechDiagram U) := hasColimit_cechDiagram hU
  have : HasColimit (cechDiagram V) := hasColimit_cechDiagram hV
  apply colimit.hom_ext
  intro s
  refine (ι_cechColimitRefinementHom hU hV r hr s).trans ?_
  refine (congrArg ((cechRefinementNatTrans U V r hr).app s ≫ ·)
    (cechCocone_ι_cechColimitIso_inv hV ((CechIndex.map r).obj s)).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (cechColimitIso hV).inv)
    (cechRefinement_comp_cocone U V r hr s)).trans ?_
  refine (congrArg (· ≫ (cechColimitIso hV).inv) (ι_cechColimitIso_hom hU s).symm).trans ?_
  exact Category.assoc _ _ _

/-- Any refinement map between open covers induces an isomorphism on fundamental-groupoid Čech
colimits. -/
theorem isIso_cechColimitRefinementHom {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (r : ι → κ) (hr : ∀ i, U i ≤ V (r i)) :
    IsIso (cechColimitRefinementHom hU hV r hr) := by
  rw [cechColimitRefinementHom_eq_hom hU hV r hr]
  infer_instance

/-- Independence of choice of refinement map on Čech colimits: any two refinement maps `(r₁, hr₁)`
and `(r₂, hr₂)` between open covers `U` and `V` of `X` induce the exact same morphism on
fundamental-groupoid Čech colimits. -/
theorem cechColimitRefinementHom_indep {U : ι → Opens X} {V : κ → Opens X}
    (hU : IsOpenCover U) (hV : IsOpenCover V)
    (r₁ r₂ : ι → κ) (hr₁ : ∀ i, U i ≤ V (r₁ i)) (hr₂ : ∀ i, U i ≤ V (r₂ i)) :
    cechColimitRefinementHom hU hV r₁ hr₁ = cechColimitRefinementHom hU hV r₂ hr₂ := by
  rw [cechColimitRefinementHom_eq_hom hU hV r₁ hr₁, cechColimitRefinementHom_eq_hom hU hV r₂ hr₂]

end ColimitAndInvariance

section PullbackAndHomotopy

variable {X Y : _root_.TopCat.{v}} {ι : Type u} {κ : Type z}

/-- The canonical Čech map `(X, f^* V) → (Y, V)` associated to a morphism `f : X ⟶ Y` in `TopCat`
and an open cover `V` of `Y` descends from `cechCocone (pullbackOpens f V)` to the induced
fundamental-groupoid functor `πₘ f`. -/
@[simp]
theorem isColimit_desc_pullbackOpens (f : X ⟶ Y) {V : κ → Opens Y} (hV : IsOpenCover V) :
    (isColimitCechCocone (isOpenCover_pullbackOpens f hV)).desc
        (cechMapCocone (pullbackOpens f V) V f id (mapsTo_pullbackOpens f V)) =
      _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.map f :=
  isColimit_desc_cechMapCocone (pullbackOpens f V) V f id (mapsTo_pullbackOpens f V)
    (isColimitCechCocone (isOpenCover_pullbackOpens f hV))

/-- Restricting any cocone `cV` on `cechDiagram V` along a covered map `(f, r, hf)` produces a
cocone on `cechDiagram U` with the same vertex. -/
@[expose]
def cechMapRestrictCocone (U : ι → Opens X) (V : κ → Opens Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (U i) (V (r i))) (cV : Cocone (cechDiagram V)) :
    Cocone (cechDiagram U) :=
  (Cocone.precompose (cechMapNatTrans U V f r hf)).obj (cV.whisker (CechIndex.map r))

/-- The vertex of `cechMapRestrictCocone` coincides with the vertex of `cV`. -/
@[simp, grind =]
theorem cechMapRestrictCocone_pt (U : ι → Opens X) (V : κ → Opens Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (U i) (V (r i))) (cV : Cocone (cechDiagram V)) :
    (cechMapRestrictCocone U V f r hf cV).pt = cV.pt := rfl

/-- Formula for the leg of `cechMapRestrictCocone` at a Čech simplex `s : CechIndex ι`. -/
@[simp, grind =]
theorem cechMapRestrictCocone_ι_app (U : ι → Opens X) (V : κ → Opens Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (U i) (V (r i))) (cV : Cocone (cechDiagram V)) (s : CechIndex ι) :
    (cechMapRestrictCocone U V f r hf cV).ι.app s =
      (cechMapNatTrans U V f r hf).app s ≫ cV.ι.app ((CechIndex.map r).obj s) := by
  simp only [cechMapRestrictCocone, Cocone.precompose_obj_ι, Cocone.whisker_ι,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.const_obj_obj, Functor.comp_obj]

/-- The morphism on fundamental-groupoid Čech colimits induced by a covered map `(f, r, hf)`
between open covers `(X, U)` and `(Y, V)`. -/
@[expose]
def cechColimitMapHom {U : ι → Opens X} {V : κ → Opens Y}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (U i) (V (r i))) :
    @colimit _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) ⟶
      @colimit _ _ _ _ (cechDiagram V) (hasColimit_cechDiagram hV) :=
  @colimit.desc _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU)
    (cechMapRestrictCocone U V f r hf
      (@colimit.cocone _ _ _ _ (cechDiagram V) (hasColimit_cechDiagram hV)))

/-- Compatibility of `cechColimitMapHom` with the Čech colimit structure legs. -/
@[simp]
theorem ι_cechColimitMapHom {U : ι → Opens X} {V : κ → Opens Y}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (U i) (V (r i))) (s : CechIndex ι) :
    @colimit.ι _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU) s ≫
        cechColimitMapHom hU hV f r hf = (cechMapNatTrans U V f r hf).app s ≫
        @colimit.ι _ _ _ _ (cechDiagram V) (hasColimit_cechDiagram hV)
          ((CechIndex.map r).obj s) := by
  have : HasColimit (cechDiagram U) := hasColimit_cechDiagram hU
  have : HasColimit (cechDiagram V) := hasColimit_cechDiagram hV
  exact (@colimit.ι_desc _ _ _ _ (cechDiagram U) (hasColimit_cechDiagram hU)
    (cechMapRestrictCocone U V f r hf (colimit.cocone (cechDiagram V))) s).trans
      (cechMapRestrictCocone_ι_app U V f r hf (colimit.cocone (cechDiagram V)) s)

/-- Naturality of `cechColimitIso` with respect to covered maps: `cechColimitMapHom` commutes
strictly with `πₘ f` across the canonical Čech colimit isomorphisms. -/
theorem cechColimitMapHom_comp_cechColimitIso {U : ι → Opens X} {V : κ → Opens Y}
    (hU : IsOpenCover U) (hV : IsOpenCover V) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (U i) (V (r i))) :
    cechColimitMapHom hU hV f r hf ≫ (cechColimitIso hV).hom =
      (cechColimitIso hU).hom ≫ _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.map f := by
  have : HasColimit (cechDiagram U) := hasColimit_cechDiagram hU
  have : HasColimit (cechDiagram V) := hasColimit_cechDiagram hV
  apply colimit.hom_ext
  intro s
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (cechColimitIso hV).hom) (ι_cechColimitMapHom hU hV f r hf s)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((cechMapNatTrans U V f r hf).app s ≫ ·)
    (ι_cechColimitIso_hom hV ((CechIndex.map r).obj s))).trans ?_
  refine (cechMap_comp_cocone U V f r hf s).trans ?_
  refine (congrArg (· ≫ _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.map f)
    (ι_cechColimitIso_hom hU s).symm).trans ?_
  exact Category.assoc _ _ _

/-- Specialization of `cechColimitMapHom_comp_cechColimitIso` to the pullback cover
`(X, pullbackOpens f V) → (Y, V)`: the induced morphism on Čech colimits transports to `πₘ f`. -/
theorem cechColimitPullback_comp_cechColimitIso (f : X ⟶ Y) {V : κ → Opens Y}
    (hV : IsOpenCover V) :
    cechColimitMapHom (isOpenCover_pullbackOpens f hV) hV f id (mapsTo_pullbackOpens f V) ≫
        (cechColimitIso hV).hom = (cechColimitIso (isOpenCover_pullbackOpens f hV)).hom ≫
        _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.map f :=
  cechColimitMapHom_comp_cechColimitIso (isOpenCover_pullbackOpens f hV) hV f id
    (mapsTo_pullbackOpens f V)

/-- The functor `FundamentalGroupoid X ⥤ FundamentalGroupoid Y` underlying the morphism in `Grpd`
descended from `cechMapCocone U V f r hf` over an open cover `U` of `X`. -/
@[expose]
def cechMapDescFunctor {U : ι → Opens X} (hU : IsOpenCover U) (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, MapsTo f (U i) (V (r i))) :
    _root_.FundamentalGroupoid X ⥤ _root_.FundamentalGroupoid Y :=
  (isColimitCechCocone hU).desc (cechMapCocone U V f r hf)

/-- Defining formula for `cechMapDescFunctor`. -/
theorem cechMapDescFunctor_def {U : ι → Opens X} (hU : IsOpenCover U) (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, MapsTo f (U i) (V (r i))) :
    cechMapDescFunctor hU V f r hf =
      (isColimitCechCocone hU).desc (cechMapCocone U V f r hf) := rfl

/-- `cechMapDescFunctor` coincides strictly with `FundamentalGroupoid.map f.hom`. -/
theorem cechMapDescFunctor_eq_map {U : ι → Opens X} (hU : IsOpenCover U) (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, MapsTo f (U i) (V (r i))) :
    cechMapDescFunctor hU V f r hf = _root_.FundamentalGroupoid.map f.hom :=
  isColimit_desc_cechMapCocone U V f r hf (isColimitCechCocone hU)

/-- Explicit natural isomorphism between the functors
`FundamentalGroupoid X ⥤ FundamentalGroupoid Y`
descended from the Čech cocone maps of two homotopic covered maps `(f₀, r₀, hf₀)` and
`(f₁, r₁, hf₁)` over an open cover `U` of `X`, whose components are the homotopy classes of the
trace paths `H.evalAt x.as`. -/
@[expose]
def cechMapDescHomotopicNatIso {U : ι → Opens X} (hU : IsOpenCover U) (V : κ → Opens Y)
    {f₀ f₁ : X ⟶ Y} {r₀ r₁ : ι → κ} (hf₀ : ∀ i, MapsTo f₀ (U i) (V (r₀ i)))
    (hf₁ : ∀ i, MapsTo f₁ (U i) (V (r₁ i))) (H : f₀.hom.Homotopy f₁.hom) :
    cechMapDescFunctor hU V f₀ r₀ hf₀ ≅ cechMapDescFunctor hU V f₁ r₁ hf₁ :=
  eqToIso (cechMapDescFunctor_eq_map hU V f₀ r₀ hf₀) ≪≫
    asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H) ≪≫
    (eqToIso (cechMapDescFunctor_eq_map hU V f₁ r₁ hf₁)).symm

/-- On each object `x : FundamentalGroupoid X`, transporting the component of
`cechMapDescHomotopicNatIso` along `cechMapDescFunctor_eq_map` recovers the homotopy class
`⟦H.evalAt x.as⟧` of the trace path of `H` at `x.as`. -/
@[simp]
theorem cechMapDescHomotopicNatIso_hom_app {U : ι → Opens X} (hU : IsOpenCover U)
    (V : κ → Opens Y) {f₀ f₁ : X ⟶ Y} {r₀ r₁ : ι → κ} (hf₀ : ∀ i, MapsTo f₀ (U i) (V (r₀ i)))
    (hf₁ : ∀ i, MapsTo f₁ (U i) (V (r₁ i)))
    (H : f₀.hom.Homotopy f₁.hom) (x : _root_.FundamentalGroupoid X) :
    eqToHom (Functor.congr_obj (cechMapDescFunctor_eq_map hU V f₀ r₀ hf₀) x).symm ≫
      (cechMapDescHomotopicNatIso hU V hf₀ hf₁ H).hom.app x ≫
      eqToHom (Functor.congr_obj (cechMapDescFunctor_eq_map hU V f₁ r₁ hf₁) x) =
      ⟦H.evalAt x.as⟧ := by
  simp only [cechMapDescHomotopicNatIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    eqToIso.inv, NatTrans.comp_app, eqToHom_app, asIso_hom,
    FundamentalGroupoidFunctor.homotopicMapsNatIso_app, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hid : (eqToHom (Functor.congr_obj (cechMapDescFunctor_eq_map hU V f₁ r₁ hf₁) x).symm :
        _root_.FundamentalGroupoid.mk (f₁ x.as) ⟶ (cechMapDescFunctor hU V f₁ r₁ hf₁).obj x) ≫
      eqToHom (Functor.congr_obj (cechMapDescFunctor_eq_map hU V f₁ r₁ hf₁) x) = 𝟙 _ :=
    eqToHom_trans _ _
  let q : _root_.FundamentalGroupoid.mk (f₀ x.as) ⟶ _root_.FundamentalGroupoid.mk (f₁ x.as) :=
    ⟦H.evalAt x.as⟧
  exact (Category.assoc q _ _).trans ((congrArg (q ≫ ·) hid).trans (Category.comp_id q))

end PullbackAndHomotopy

end FundamentalGroupoid

end PaperLib
