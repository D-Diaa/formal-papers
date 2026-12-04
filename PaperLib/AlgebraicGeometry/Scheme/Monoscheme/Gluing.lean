module

public import PaperLib.AlgebraicGeometry.Scheme.Monoscheme.LocallyMonoidalSpace
public import Mathlib.CategoryTheory.GlueData
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing

/-!
# Gluing and Wide Pushouts of Locally Monoidal Spaces

This module develops gluing of locally monoidal spaces along open immersions and the existence of
wide pushouts along families of open immersions:

1. **Gluing (`glued`, `glueι`, `glueDesc`, `glueIsColimit`)**: gluing a
   `SheafedSpace.GlueData CommMonCat` in `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace`,
   showing that each chart map `glueι D i` is an open immersion, that the charts are jointly
   surjective, that compatibility on overlaps determines `glueι_eq_iff`, and that compatible
   morphisms descend uniquely with local stalk maps (`glueDesc`, `glueIsColimit`).
2. **Wide pushouts along open immersions (`widePushout`, `widePushoutι`, `widePushoutHead`)**:
   constructing wide pushouts for arbitrary families of open immersions `f : (i : J) → U₀ ⟶ U i`,
   establishing `widePushoutIsColimit`, `widePushoutι_eq_iff_of_ne`, and the `HasColimit`
   instance `hasColimit_widePushoutShape_of_isOpenImmersion`.
3. **One-point locally monoidal spaces (`pointPresheaf`, `pointSpace`)**: constant sheaf of
   commutative monoids on a one-point space, yielding a non-degenerate locally monoidal space with
   nontrivial stalks and wide pushout.

All results in this module hold unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glued`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueι`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueDesc`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueT`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueF`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueDiagram`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueCocone`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueIsColimit`: gluing of locally monoidal
  spaces.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushout`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutι`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutHead`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutCocone`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutIsColimit`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutDesc`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutCoconeOfDiagram`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutIsColimitOfDiagram`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.hasColimit_widePushoutShape_of_isOpenImmersion`:
  wide pushouts along open immersions in `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace`.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.pointPresheaf`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.pointSpace`: constant sheaf of commutative
  monoids on a one-point topological space.

## Main results

- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isOpenImmersion_glueι`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueι_jointly_surjective`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueι_eq_iff`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glueι_glueDesc`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.glue_hom_ext`: chart open immersions, joint
  surjectivity, overlap identification, and descent uniqueness for glued spaces.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushoutι_eq_iff_of_ne`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.widePushout_jointly_surjective`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isOpenImmersion_colimit_ι`: point
  identification, joint surjectivity, and open-immersion legs for wide pushouts.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isSheaf_pointPresheaf`: sheaf condition for
  the constant commutative-monoid presheaf on a one-point space.

## References

- K. Kato, *Toric singularities*, Amer. J. Math. 116 (1994), no. 5, 1073–1099,
  `doi:10.2307/2374941`.
- A. Connes and C. Consani, *Schemes over $\mathbb{F}_1$ and zeta functions*, Compos. Math. 146
  (2010), no. 6, 1383–1415, `doi:10.1112/s0010437x09004692`.
- A. Ogus, *Lectures on Logarithmic Algebraic Geometry*, Cambridge Univ. Press, 2018,
  `doi:10.1017/9781316941614`.
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des schémas*,
  Grundlehren der mathematischen Wissenschaften, vol. 166, Springer-Verlag, Berlin–New York, 1971,
  ISBN 978-3-540-05113-8.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace PaperLib

namespace AlgebraicGeometry.LocallyMonoidalSpace

open _root_.AlgebraicGeometry
open scoped PaperLib.CommMonCat.Colimits

section Gluing

/-- The locally monoidal space obtained by gluing a `SheafedSpace.GlueData CommMonCat`. -/
@[expose] noncomputable def glued (D : SheafedSpace.GlueData CommMonCat.{u}) :
    LocallyMonoidalSpace.{u} where
  toSheafedSpace := D.toGlueData.glued

/-- The canonical open immersion from the `i`-th chart `⟨D.U i⟩` into `glued D`. -/
@[expose] noncomputable def glueι (D : SheafedSpace.GlueData CommMonCat.{u}) (i : D.J) :
    ⟨D.U i⟩ ⟶ glued D :=
  have _ : SheafedSpace.IsOpenImmersion (D.ι i) := D.ιIsOpenImmersion i
  homMk (D.ι i) fun x =>
    commMonCat_isLocalHom_of_isIso ((D.ι i).hom.stalkMap x)

instance isOpenImmersion_glueι (D : SheafedSpace.GlueData CommMonCat.{u}) (i : D.J) :
    IsOpenImmersion (glueι D i) :=
  D.ιIsOpenImmersion i

@[simp]
theorem glueι_toShHom (D : SheafedSpace.GlueData CommMonCat.{u}) (i : D.J) :
    (glueι D i).toShHom = D.ι i :=
  rfl

/-- The canonical open immersions `glueι D i` are jointly surjective onto `glued D`. -/
theorem glueι_jointly_surjective (D : SheafedSpace.GlueData CommMonCat.{u}) (x : glued D) :
    ∃ (i : D.J) (y : D.U i), (glueι D i).base y = x :=
  D.ι_jointly_surjective x

private theorem isLocalHom_glueDesc_stalk (D : SheafedSpace.GlueData CommMonCat.{u})
    {Y : LocallyMonoidalSpace.{u}} (g : ∀ i : D.J, ⟨D.U i⟩ ⟶ Y)
    (descSh : D.toGlueData.glued ⟶ Y.toSheafedSpace)
    (hFac : ∀ i : D.J, D.ι i ≫ descSh = (g i).toShHom)
    (x : glued D) :
    IsLocalHom (descSh.hom.stalkMap x).hom := by
  obtain ⟨i, y, hxy⟩ := glueι_jointly_surjective D x
  change (D.ι i).hom.base y = x at hxy
  subst hxy
  have hFacHom : (D.ι i).hom ≫ descSh.hom = (g i).toHom :=
    congrArg InducedCategory.Hom.hom (hFac i)
  have hBase : descSh.hom.base ((D.ι i).hom.base y) = (g i).toShHom.hom.base y :=
    congrArg (fun k : (D.U i).toPresheafedSpace ⟶ Y.toPresheafedSpace => k.base y) hFacHom
  have hComp := (PresheafedSpace.stalkMap.comp (D.ι i).hom descSh.hom y).symm.trans
    (PresheafedSpace.stalkMap.congr_hom _ _ hFacHom y)
  have _ : SheafedSpace.IsOpenImmersion (D.ι i) := D.ιIsOpenImmersion i
  have hIsoι : IsIso ((D.ι i).hom.stalkMap y) :=
    SheafedSpace.IsOpenImmersion.stalk_iso (D.ι i) y
  have hStalkY : descSh.hom.stalkMap ((D.ι i).hom.base y) =
      (eqToHom (by rw [hBase]) ≫ (g i).toShHom.hom.stalkMap y) ≫
        inv ((D.ι i).hom.stalkMap y) := by
    rw [IsIso.eq_comp_inv]
    exact hComp
  rw [hStalkY]
  have _ : IsLocalHom (eqToHom (by rw [hBase] :
      Y.presheaf.stalk (descSh.hom.base ((D.ι i).hom.base y)) =
        Y.presheaf.stalk ((g i).toShHom.hom.base y))).hom :=
    commMonCat_isLocalHom_of_isIso _
  have _ : IsLocalHom ((g i).toShHom.hom.stalkMap y).hom := (g i).2 y
  have _ : IsLocalHom (inv ((D.ι i).hom.stalkMap y)).hom :=
    commMonCat_isLocalHom_of_isIso _
  rw [CommMonCat.hom_comp, CommMonCat.hom_comp]
  exact MonoidHom.isLocalHom_comp _ _

/-- Universal descent morphism out of `glued D` from compatible morphisms `g i : ⟨D.U i⟩ ⟶ Y`. -/
noncomputable def glueDesc (D : SheafedSpace.GlueData CommMonCat.{u})
    {Y : LocallyMonoidalSpace.{u}} (g : ∀ i : D.J, ⟨D.U i⟩ ⟶ Y)
    (hg : ∀ i j : D.J, D.t i j ≫ D.f j i ≫ (g j).toShHom = D.f i j ≫ (g i).toShHom) :
    glued D ⟶ Y :=
  let descSh : D.toGlueData.glued ⟶ Y.toSheafedSpace :=
    Multicoequalizer.desc D.toGlueData.diagram Y.toSheafedSpace
      (fun i => (g i).toShHom)
      (fun ⟨i, j⟩ => (hg i j).symm.trans (Category.assoc _ _ _).symm)
  homMk descSh
    (isLocalHom_glueDesc_stalk D g descSh
      (Multicoequalizer.π_desc D.toGlueData.diagram Y.toSheafedSpace _ _))

@[reassoc (attr := simp)]
theorem glueι_glueDesc (D : SheafedSpace.GlueData CommMonCat.{u})
    {Y : LocallyMonoidalSpace.{u}} (g : ∀ i : D.J, ⟨D.U i⟩ ⟶ Y)
    (hg : ∀ i j : D.J, D.t i j ≫ D.f j i ≫ (g j).toShHom = D.f i j ≫ (g i).toShHom)
    (i : D.J) :
    glueι D i ≫ glueDesc D g hg = g i :=
  Hom.ext (Multicoequalizer.π_desc D.toGlueData.diagram Y.toSheafedSpace _ _ i)

@[ext]
theorem glue_hom_ext (D : SheafedSpace.GlueData CommMonCat.{u})
    {Y : LocallyMonoidalSpace.{u}} {h₁ h₂ : glued D ⟶ Y}
    (h : ∀ i : D.J, glueι D i ≫ h₁ = glueι D i ≫ h₂) : h₁ = h₂ := by
  apply Hom.ext
  apply Multicoequalizer.hom_ext D.toGlueData.diagram
  intro i
  exact congrArg Hom.toShHom (h i)

/-- Lift the transition isomorphism `D.t i j` of `D : SheafedSpace.GlueData CommMonCat` to
`LocallyMonoidalSpace`. -/
@[expose] noncomputable def glueT (D : SheafedSpace.GlueData CommMonCat.{u}) (i j : D.J) :
    (⟨D.V (i, j)⟩ : LocallyMonoidalSpace.{u}) ⟶ ⟨D.V (j, i)⟩ :=
  homMk (D.t i j) fun _ => by
    have _ : IsIso (D.t i j).hom := SheafedSpace.is_presheafedSpace_iso (D.t i j)
    exact commMonCat_isLocalHom_of_isIso _

/-- Lift the overlap open immersion `D.f i j` of `D : SheafedSpace.GlueData CommMonCat` to
`LocallyMonoidalSpace`. -/
@[expose] noncomputable def glueF (D : SheafedSpace.GlueData CommMonCat.{u}) (i j : D.J) :
    (⟨D.V (i, j)⟩ : LocallyMonoidalSpace.{u}) ⟶ ⟨D.U i⟩ :=
  homMk (D.f i j) fun x => by
    have hIso : IsIso ((D.f i j).hom.stalkMap x) :=
      SheafedSpace.IsOpenImmersion.stalk_iso (D.f i j) x
    exact commMonCat_isLocalHom_of_isIso _

@[reassoc (attr := simp)]
theorem glue_condition (D : SheafedSpace.GlueData CommMonCat.{u}) (i j : D.J) :
    glueT D i j ≫ glueF D j i ≫ glueι D j = glueF D i j ≫ glueι D i :=
  Hom.ext (D.toGlueData.glue_condition i j)

/-- The multispan diagram in `LocallyMonoidalSpace` associated with `D`. -/
@[expose] noncomputable def glueDiagram (D : SheafedSpace.GlueData CommMonCat.{u}) :
    WalkingMultispan (.prod D.J) ⥤ LocallyMonoidalSpace.{u} :=
  MultispanIndex.multispan
    ({ left := fun p => ⟨D.V p⟩
       right := fun i => ⟨D.U i⟩
       fst := fun p => glueF D p.1 p.2
       snd := fun p => glueT D p.1 p.2 ≫ glueF D p.2 p.1 } :
      MultispanIndex (.prod D.J) LocallyMonoidalSpace.{u})

/-- The colimit cocone over `glueDiagram D` with apex `glued D`. -/
@[expose] noncomputable def glueCocone (D : SheafedSpace.GlueData CommMonCat.{u}) :
    Cocone (glueDiagram D) :=
  Multicofork.ofπ _ (glued D) (glueι D) fun ⟨i, j⟩ => (glue_condition D i j).symm

/-- `glueCocone D` is a colimit cocone in `LocallyMonoidalSpace`. -/
noncomputable def glueIsColimit (D : SheafedSpace.GlueData CommMonCat.{u}) :
    IsColimit (glueCocone D) :=
  Multicofork.IsColimit.mk _
    (fun s => glueDesc D s.π fun i j => by
      have h : (glueF D i j ≫ s.π i).toShHom =
          ((glueT D i j ≫ glueF D j i) ≫ s.π j).toShHom :=
        congrArg Hom.toShHom (s.condition ⟨i, j⟩)
      rw [comp_toShHom, comp_toShHom, comp_toShHom] at h
      change D.f i j ≫ (s.π i).toShHom = (D.t i j ≫ D.f j i) ≫ (s.π j).toShHom at h
      exact (Category.assoc (D.t i j) (D.f j i) (s.π j).toShHom).symm.trans h.symm)
    (fun s i => glueι_glueDesc D s.π _ i)
    (fun s m hm => glue_hom_ext D fun i =>
      (hm i).trans (glueι_glueDesc D s.π _ i).symm)

private noncomputable def glueIsoCarrierTop (D : SheafedSpace.GlueData CommMonCat.{u}) :
    D.toPresheafedSpaceGlueData.toGlueData.glued.carrier ≅
      D.toPresheafedSpaceGlueData.toTopGlueData.toGlueData.glued :=
  have _ : ∀ (i j k : D.toPresheafedSpaceGlueData.toGlueData.J),
      PreservesLimit
        (cospan (D.toPresheafedSpaceGlueData.toGlueData.f i j)
          (D.toPresheafedSpaceGlueData.toGlueData.f i k))
        (PresheafedSpace.forget CommMonCat.{u}) :=
    fun i j _ =>
      have _ :
          PresheafedSpace.IsOpenImmersion
            (D.toPresheafedSpaceGlueData.toGlueData.f i j) :=
        D.f_open i j
      inferInstance
  CategoryTheory.GlueData.gluedIso D.toPresheafedSpaceGlueData.toGlueData
    (PresheafedSpace.forget CommMonCat.{u})

private theorem ι_glueIsoCarrierTop_inv (D : SheafedSpace.GlueData CommMonCat.{u}) (i : D.J) :
    D.toPresheafedSpaceGlueData.toTopGlueData.toGlueData.ι i ≫ (glueIsoCarrierTop D).inv =
      (D.toPresheafedSpaceGlueData.toGlueData.ι i).base := by
  have _ : ∀ (i j k : D.toPresheafedSpaceGlueData.toGlueData.J),
      PreservesLimit
        (cospan (D.toPresheafedSpaceGlueData.toGlueData.f i j)
          (D.toPresheafedSpaceGlueData.toGlueData.f i k))
        (PresheafedSpace.forget CommMonCat.{u}) :=
    fun i j _ =>
      have _ :
          PresheafedSpace.IsOpenImmersion
            (D.toPresheafedSpaceGlueData.toGlueData.f i j) :=
        D.f_open i j
      inferInstance
  exact CategoryTheory.GlueData.ι_gluedIso_inv D.toPresheafedSpaceGlueData.toGlueData
    (PresheafedSpace.forget CommMonCat.{u}) i

private noncomputable def glueIsoCarrier (D : SheafedSpace.GlueData CommMonCat.{u}) :
    (glued D).toTopCat ≅ D.toPresheafedSpaceGlueData.toTopGlueData.toGlueData.glued :=
  (PresheafedSpace.forget CommMonCat.{u}).mapIso D.isoPresheafedSpace ≪≫ glueIsoCarrierTop D

private theorem ι_glueIsoCarrier_inv (D : SheafedSpace.GlueData CommMonCat.{u}) (i : D.J) :
    D.toPresheafedSpaceGlueData.toTopGlueData.toGlueData.ι i ≫ (glueIsoCarrier D).inv =
      (glueι D i).base :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (PresheafedSpace.forget CommMonCat.{u}).map D.isoPresheafedSpace.inv)
      (ι_glueIsoCarrierTop_inv D i))).trans
    (congrArg PresheafedSpace.Hom.base (D.ι_isoPresheafedSpace_inv i))

/-- Two chart points `glueι D i x` and `glueι D j y` coincide in `glued D` iff they come from a
common point of the overlap `D.V (i, j)`. -/
theorem glueι_eq_iff (D : SheafedSpace.GlueData CommMonCat.{u}) (i j : D.J)
    (x : D.U i) (y : D.U j) :
    (glueι D i).base x = (glueι D j).base y ↔
      ∃ z : D.V (i, j), (D.f i j).hom.base z = x ∧ (D.t i j ≫ D.f j i).hom.base z = y := by
  let DTop := D.toPresheafedSpaceGlueData.toTopGlueData
  have hInj : Function.Injective (glueIsoCarrier D).inv :=
    (TopCat.mono_iff_injective (glueIsoCarrier D).inv).mp inferInstance
  have hL : (glueIsoCarrier D).inv (DTop.toGlueData.ι i x) = (glueι D i).base x := by
    change (D.toPresheafedSpaceGlueData.toTopGlueData.toGlueData.ι i ≫
      (glueIsoCarrier D).inv) x = _
    rw [ι_glueIsoCarrier_inv D i]
    rfl
  have hR : (glueIsoCarrier D).inv (DTop.toGlueData.ι j y) = (glueι D j).base y := by
    change (D.toPresheafedSpaceGlueData.toTopGlueData.toGlueData.ι j ≫
      (glueIsoCarrier D).inv) y = _
    rw [ι_glueIsoCarrier_inv D j]
    rfl
  calc
    (glueι D i).base x = (glueι D j).base y
      ↔ (glueIsoCarrier D).inv (DTop.toGlueData.ι i x) =
          (glueIsoCarrier D).inv (DTop.toGlueData.ι j y) := by rw [hL, hR]
    _ ↔ DTop.toGlueData.ι i x = DTop.toGlueData.ι j y := hInj.eq_iff
    _ ↔ ∃ z : D.V (i, j), (D.f i j).hom.base z = x ∧
          (D.t i j ≫ D.f j i).hom.base z = y :=
        TopCat.GlueData.ι_eq_iff_rel DTop i j x y

end Gluing

section WidePushout

/-- Auxiliary `GlueData'` on `J` for a family of open immersions `f : (i : J) → U₀ ⟶ U i`, with
off-diagonal overlaps `U₀` and cocycle transport via `pullback (f i).toShHom (f i).toShHom`. -/
@[expose] noncomputable def widePushoutGlueData' {J : Type u}
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [hf : ∀ i, IsOpenImmersion (f i)] :
    CategoryTheory.GlueData' (SheafedSpace.{u + 1, u, u} CommMonCat.{u}) where
  J := J
  U i := (U i).toSheafedSpace
  V _ _ _ := U₀.toSheafedSpace
  f i _ _ := (f i).toShHom
  f_mono i _ _ :=
    have _ : SheafedSpace.IsOpenImmersion (f i).toShHom := hf i
    inferInstance
  f_hasPullback i _ _ _ _ :=
    have _ : SheafedSpace.IsOpenImmersion (f i).toShHom := hf i
    inferInstance
  t _ _ _ := 𝟙 U₀.toSheafedSpace
  t' i j _ _ _ _ :=
    have _ : SheafedSpace.IsOpenImmersion (f i).toShHom := hf i
    have _ : SheafedSpace.IsOpenImmersion (f j).toShHom := hf j
    pullback.fst (f i).toShHom (f i).toShHom ≫ inv (pullback.snd (f j).toShHom (f j).toShHom)
  t_fac _ _ _ _ _ _ := by simp
  t_inv _ _ _ := Category.id_comp _
  cocycle _ _ _ _ _ _ := by
    simp [fst_eq_snd_of_mono_eq]

/-- The `SheafedSpace.GlueData CommMonCat` attached to a family of open immersions
`f : (i : J) → U₀ ⟶ U i`, with diagonal charts `U i` and off-diagonal overlaps `U₀`. -/
@[expose] noncomputable def widePushoutGlueData {J : Type u}
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [hf : ∀ i, IsOpenImmersion (f i)] :
    SheafedSpace.GlueData CommMonCat.{u} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (widePushoutGlueData' U₀ U f)
  f_open i j := by
    classical
    dsimp [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
      widePushoutGlueData']
    split_ifs
    · infer_instance
    · have _ : SheafedSpace.IsOpenImmersion (f i).toShHom := hf i
      exact SheafedSpace.IsOpenImmersion.comp _ _

/-- Canonical inclusion of `U i` into the glued space `glued (widePushoutGlueData U₀ U f)`. -/
noncomputable def widePushoutChartι {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (i : J) :
    U i ⟶ glued (widePushoutGlueData U₀ U f) :=
  glueι (widePushoutGlueData U₀ U f) i

instance isOpenImmersion_widePushoutChartι {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (i : J) :
    IsOpenImmersion (widePushoutChartι U₀ U f i) :=
  isOpenImmersion_glueι (widePushoutGlueData U₀ U f) i

private theorem widePushoutGlueData_f_of_ne {J : Type u}
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [∀ i, IsOpenImmersion (f i)] {i j : J} (hij : i ≠ j) :
    ∃ h : (widePushoutGlueData U₀ U f).V (i, j) = U₀.toSheafedSpace,
      (widePushoutGlueData U₀ U f).f i j = eqToHom h ≫ (f i).toShHom := by
  classical
  dsimp [widePushoutGlueData, CategoryTheory.GlueData.ofGlueData',
    CategoryTheory.GlueData'.f', widePushoutGlueData']
  exact ⟨dite_eq_right hij, dite_eq_right hij⟩

private theorem widePushoutGlueData_t_of_ne {J : Type u}
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [∀ i, IsOpenImmersion (f i)] {i j : J} (hij : i ≠ j) :
    ∃ (h₁ : (widePushoutGlueData U₀ U f).V (i, j) = U₀.toSheafedSpace)
      (h₂ : U₀.toSheafedSpace = (widePushoutGlueData U₀ U f).V (j, i)),
      (widePushoutGlueData U₀ U f).t i j =
        eqToHom h₁ ≫ 𝟙 U₀.toSheafedSpace ≫ eqToHom h₂ := by
  classical
  dsimp [widePushoutGlueData, CategoryTheory.GlueData.ofGlueData',
    CategoryTheory.GlueData'.f', widePushoutGlueData']
  exact ⟨ite_eq_right hij, (ite_eq_right hij.symm).symm, dite_eq_right hij⟩

private theorem eqToHom_id_eqToHom_comp {C : Type*} [Category C] {A B D E : C}
    (h1 : A = B) (h2 : B = D) (h3 : D = B) (h4 : A = B) (g : B ⟶ E) :
    (eqToHom h1 ≫ 𝟙 B ≫ eqToHom h2) ≫ eqToHom h3 ≫ g = eqToHom h4 ≫ g := by
  simp

private theorem widePushoutGlueData_tf_of_ne {J : Type u}
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [∀ i, IsOpenImmersion (f i)] {i j : J} (hij : i ≠ j) :
    ∃ h : (widePushoutGlueData U₀ U f).V (i, j) = U₀.toSheafedSpace,
      (widePushoutGlueData U₀ U f).t i j ≫ (widePushoutGlueData U₀ U f).f j i =
        eqToHom h ≫ (f j).toShHom := by
  obtain ⟨h1, _⟩ := widePushoutGlueData_f_of_ne U₀ U f hij
  obtain ⟨h2, hf2⟩ := widePushoutGlueData_f_of_ne U₀ U f hij.symm
  obtain ⟨ht1, ht2, ht⟩ := widePushoutGlueData_t_of_ne U₀ U f hij
  refine ⟨h1, ?_⟩
  rw [ht, hf2]
  exact eqToHom_id_eqToHom_comp ht1 ht2 h2 h1 (f j).toShHom

private theorem widePushoutGlueData_comp_glueι {J : Type u}
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [∀ i, IsOpenImmersion (f i)] (i j : J) :
    f i ≫ widePushoutChartι U₀ U f i =
      f j ≫ widePushoutChartι U₀ U f j := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  apply Hom.ext
  have hGlue := (widePushoutGlueData U₀ U f).toGlueData.glue_condition i j
  change ((widePushoutGlueData U₀ U f).t i j ≫
      (widePushoutGlueData U₀ U f).f j i) ≫ (widePushoutGlueData U₀ U f).ι j =
    (widePushoutGlueData U₀ U f).f i j ≫ (widePushoutGlueData U₀ U f).ι i at hGlue
  obtain ⟨h1, hf1⟩ := widePushoutGlueData_f_of_ne U₀ U f hij
  obtain ⟨htf1, htf⟩ := widePushoutGlueData_tf_of_ne U₀ U f hij
  rw [htf, hf1] at hGlue
  exact (cancel_epi (eqToHom h1)).mp
    (((Category.assoc _ _ _).symm.trans hGlue).trans (Category.assoc _ _ _)).symm

private theorem widePushoutGlueData_desc_compat {J : Type u}
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [∀ i, IsOpenImmersion (f i)]
    {Y : LocallyMonoidalSpace.{u}} (s₀ : U₀ ⟶ Y) (s : ∀ i : J, U i ⟶ Y)
    (hs : ∀ i : J, f i ≫ s i = s₀) (i j : J) :
    (widePushoutGlueData U₀ U f).t i j ≫
        (widePushoutGlueData U₀ U f).f j i ≫ (s j).toShHom =
      (widePushoutGlueData U₀ U f).f i j ≫ (s i).toShHom := by
  obtain rfl | hij := eq_or_ne i j
  · rw [(widePushoutGlueData U₀ U f).t_id i, Category.id_comp]
  obtain ⟨h1, hf1⟩ := widePushoutGlueData_f_of_ne U₀ U f hij
  obtain ⟨_, htf⟩ := widePushoutGlueData_tf_of_ne U₀ U f hij
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [htf, hf1]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  congr 1
  exact congrArg Hom.toShHom ((hs j).trans (hs i).symm)

/-- The wide pushout of a family of open immersions `f : (i : J) → U₀ ⟶ U i` in
`LocallyMonoidalSpace.{u}`, defined as `U₀` when `IsEmpty J` and via `glued` when
`Nonempty J`. -/
@[expose] noncomputable def widePushout {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] : LocallyMonoidalSpace.{u} := by
  classical
  exact if _ : Nonempty J then glued (widePushoutGlueData U₀ U f) else U₀

@[simp]
theorem widePushout_of_nonempty {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (hJ : Nonempty J) :
    widePushout U₀ U f = glued (widePushoutGlueData U₀ U f) := by
  classical
  exact dite_eq_left hJ

@[simp]
theorem widePushout_of_isEmpty {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (hJ : ¬ Nonempty J) :
    widePushout U₀ U f = U₀ := by
  classical
  exact dite_eq_right hJ

/-- The `i`-th canonical inclusion `U i ⟶ widePushout U₀ U f`. -/
@[expose] noncomputable def widePushoutι {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (i : J) :
    U i ⟶ widePushout U₀ U f :=
  widePushoutChartι U₀ U f i ≫ eqToHom (widePushout_of_nonempty U₀ U f ⟨i⟩).symm

instance isOpenImmersion_widePushoutι {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (i : J) :
    IsOpenImmersion (widePushoutι U₀ U f i) :=
  IsOpenImmersion.comp _ _

/-- The canonical morphism `U₀ ⟶ widePushout U₀ U f` from the apex. -/
@[expose] noncomputable def widePushoutHead {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    U₀ ⟶ widePushout U₀ U f := by
  classical
  exact if hJ : Nonempty J then
    f hJ.some ≫ widePushoutι U₀ U f hJ.some
  else
    𝟙 U₀ ≫ eqToHom (widePushout_of_isEmpty U₀ U f hJ).symm

theorem widePushoutHead_of_nonempty {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (hJ : Nonempty J) :
    widePushoutHead U₀ U f = f hJ.some ≫ widePushoutι U₀ U f hJ.some := by
  classical
  exact dite_eq_left hJ

@[simp]
theorem widePushoutHead_of_isEmpty {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (hJ : ¬ Nonempty J) :
    widePushoutHead U₀ U f = 𝟙 U₀ ≫ eqToHom (widePushout_of_isEmpty U₀ U f hJ).symm := by
  classical
  exact dite_eq_right hJ

instance isOpenImmersion_widePushoutHead {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    IsOpenImmersion (widePushoutHead U₀ U f) := by
  by_cases hJ : Nonempty J
  · rw [widePushoutHead_of_nonempty U₀ U f hJ]
    exact IsOpenImmersion.comp _ _
  · rw [widePushoutHead_of_isEmpty U₀ U f hJ]
    exact IsOpenImmersion.comp _ _

@[reassoc (attr := simp)]
theorem widePushoutHead_eq {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (i : J) :
    f i ≫ widePushoutι U₀ U f i = widePushoutHead U₀ U f := by
  have hJ : Nonempty J := ⟨i⟩
  rw [widePushoutHead_of_nonempty U₀ U f hJ, widePushoutι, widePushoutι,
    ← Category.assoc (f i), ← Category.assoc (f hJ.some),
    widePushoutGlueData_comp_glueι U₀ U f i hJ.some]

private theorem glueι_eq_iff_widePushout {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (i j : J) (x : U i) (y : U j) :
    (widePushoutChartι U₀ U f i).base x = (widePushoutChartι U₀ U f j).base y ↔
      ∃ z : (widePushoutGlueData U₀ U f).V (i, j),
        ((widePushoutGlueData U₀ U f).f i j).hom.base z = x ∧
        ((widePushoutGlueData U₀ U f).t i j ≫
          (widePushoutGlueData U₀ U f).f j i).hom.base z = y :=
  glueι_eq_iff (widePushoutGlueData U₀ U f) i j x y

/-- For distinct indices `i ≠ j`, two chart points `x : U i` and `y : U j` coincide in
`widePushout U₀ U f` iff they share a common preimage in `U₀`. -/
theorem widePushoutι_eq_iff_of_ne {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {i j : J} (hij : i ≠ j) (x : U i) (y : U j) :
    (widePushoutι U₀ U f i).base x = (widePushoutι U₀ U f j).base y ↔
      ∃ z : U₀, (f i).base z = x ∧ (f j).base z = y := by
  let e : glued (widePushoutGlueData U₀ U f) ≅ widePushout U₀ U f :=
    eqToIso (widePushout_of_nonempty U₀ U f ⟨i⟩).symm
  have hInj : Function.Injective e.inv.base :=
    (ConcreteCategory.bijective_of_isIso (forgetToTop.map e.inv)).1
  have hL : e.inv.base ((widePushoutι U₀ U f i).base x) =
      (widePushoutChartι U₀ U f i).base x := by
    change (widePushoutι U₀ U f i ≫ e.inv).base x = _
    simp [widePushoutι, e]
  have hR : e.inv.base ((widePushoutι U₀ U f j).base y) =
      (widePushoutChartι U₀ U f j).base y := by
    change (widePushoutι U₀ U f j ≫ e.inv).base y = _
    simp [widePushoutι, e]
  rw [← hInj.eq_iff, hL, hR, glueι_eq_iff_widePushout]
  obtain ⟨h1, hf1⟩ := widePushoutGlueData_f_of_ne U₀ U f hij
  obtain ⟨htf1, htf⟩ := widePushoutGlueData_tf_of_ne U₀ U f hij
  let eqV : (⟨(widePushoutGlueData U₀ U f).V (i, j)⟩ : LocallyMonoidalSpace.{u}).toTopCat ≅
      U₀.toTopCat :=
    (SheafedSpace.forget CommMonCat.{u}).mapIso (eqToIso h1)
  have hbij := ConcreteCategory.bijective_of_isIso eqV.hom
  constructor
  · rintro ⟨z, hz1, hz2⟩
    refine ⟨eqV.hom z, ?_, ?_⟩
    · rw [← hz1, hf1]
      rfl
    · rw [← hz2, htf]
      rfl
  · rintro ⟨z, hz1, hz2⟩
    obtain ⟨w, rfl⟩ := hbij.2 z
    refine ⟨w, ?_, ?_⟩
    · rw [← hz1, hf1]
      rfl
    · rw [← hz2, htf]
      rfl

/-- The colimit cocone over `WidePushoutShape.wideSpan U₀ U f`. -/
@[expose] noncomputable def widePushoutCocone {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    Cocone (WidePushoutShape.wideSpan U₀ U f) :=
  WidePushoutShape.mkCocone
    (widePushoutHead U₀ U f)
    (widePushoutι U₀ U f)
    (fun i => by simp)

@[simp]
theorem widePushoutCocone_pt {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    (widePushoutCocone U₀ U f).pt = widePushout U₀ U f :=
  rfl

@[simp]
theorem widePushoutCocone_ι_none {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    (widePushoutCocone U₀ U f).ι.app none = widePushoutHead U₀ U f :=
  rfl

@[simp]
theorem widePushoutCocone_ι_some {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (i : J) :
    (widePushoutCocone U₀ U f).ι.app (some i) = widePushoutι U₀ U f i :=
  rfl

private theorem cocone_naturality_init {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    (s : Cocone (WidePushoutShape.wideSpan U₀ U f)) (i : J) :
    f i ≫ s.ι.app (some i) = s.ι.app none := by
  simpa using s.w (.init i)

private noncomputable def widePushoutDescGlue {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {Y : LocallyMonoidalSpace.{u}}
    (s₀ : U₀ ⟶ Y) (s : ∀ i : J, U i ⟶ Y) (hs : ∀ i : J, f i ≫ s i = s₀) :
    glued (widePushoutGlueData U₀ U f) ⟶ Y :=
  glueDesc (widePushoutGlueData U₀ U f) s (widePushoutGlueData_desc_compat U₀ U f s₀ s hs)

private theorem widePushoutChartι_descGlue {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {Y : LocallyMonoidalSpace.{u}}
    (s₀ : U₀ ⟶ Y) (s : ∀ i : J, U i ⟶ Y) (hs : ∀ i : J, f i ≫ s i = s₀) (i : J) :
    widePushoutChartι U₀ U f i ≫ widePushoutDescGlue U₀ U f s₀ s hs = s i :=
  glueι_glueDesc (widePushoutGlueData U₀ U f) s
    (widePushoutGlueData_desc_compat U₀ U f s₀ s hs) i

private theorem glue_hom_ext_widePushout {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {Y : LocallyMonoidalSpace.{u}}
    {h₁ h₂ : glued (widePushoutGlueData U₀ U f) ⟶ Y}
    (h : ∀ i : J, widePushoutChartι U₀ U f i ≫ h₁ = widePushoutChartι U₀ U f i ≫ h₂) :
    h₁ = h₂ :=
  glue_hom_ext (widePushoutGlueData U₀ U f) h

/-- Auxiliary universal descent map for `widePushoutCocone`. -/
private noncomputable def widePushoutDescAux {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (s : Cocone (WidePushoutShape.wideSpan U₀ U f)) :
    widePushout U₀ U f ⟶ s.pt := by
  classical
  exact if hJ : Nonempty J then
    eqToHom (widePushout_of_nonempty U₀ U f hJ) ≫
      widePushoutDescGlue U₀ U f (s.ι.app none) (fun i => s.ι.app (some i))
        (cocone_naturality_init U₀ U f s)
  else
    eqToHom (widePushout_of_isEmpty U₀ U f hJ) ≫ s.ι.app none

private theorem widePushoutDescAux_of_nonempty {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (s : Cocone (WidePushoutShape.wideSpan U₀ U f))
    (hJ : Nonempty J) :
    widePushoutDescAux U₀ U f s =
      eqToHom (widePushout_of_nonempty U₀ U f hJ) ≫
        widePushoutDescGlue U₀ U f (s.ι.app none) (fun i => s.ι.app (some i))
          (cocone_naturality_init U₀ U f s) := by
  classical
  exact dite_eq_left hJ

private theorem widePushoutDescAux_of_isEmpty {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] (s : Cocone (WidePushoutShape.wideSpan U₀ U f))
    (hJ : ¬ Nonempty J) :
    widePushoutDescAux U₀ U f s =
      eqToHom (widePushout_of_isEmpty U₀ U f hJ) ≫ s.ι.app none := by
  classical
  exact dite_eq_right hJ

/-- `widePushoutCocone U₀ U f` is a colimit cocone in `LocallyMonoidalSpace`. -/
noncomputable def widePushoutIsColimit {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    IsColimit (widePushoutCocone U₀ U f) where
  desc := widePushoutDescAux U₀ U f
  fac s j := by
    by_cases hJ : Nonempty J
    · rcases j with (_ | i)
      · have hSome : widePushoutι U₀ U f hJ.some ≫ widePushoutDescAux U₀ U f s =
            s.ι.app (some hJ.some) := by
          rw [widePushoutι, widePushoutDescAux_of_nonempty U₀ U f s hJ, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, widePushoutChartι_descGlue]
        dsimp [widePushoutCocone]
        rw [widePushoutHead_of_nonempty U₀ U f hJ, Category.assoc, hSome]
        exact cocone_naturality_init U₀ U f s hJ.some
      · dsimp [widePushoutCocone]
        rw [widePushoutι, widePushoutDescAux_of_nonempty U₀ U f s hJ, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, widePushoutChartι_descGlue]
    · rcases j with (_ | i)
      · dsimp [widePushoutCocone]
        rw [widePushoutHead_of_isEmpty U₀ U f hJ, widePushoutDescAux_of_isEmpty U₀ U f s hJ,
          Category.id_comp]
        change (eqToHom (widePushout_of_isEmpty U₀ U f hJ).symm ≫
            eqToHom (widePushout_of_isEmpty U₀ U f hJ)) ≫ s.ι.app none = s.ι.app none
        rw [eqToHom_trans, eqToHom_refl, Category.id_comp]
      · exact False.elim (hJ ⟨i⟩)
  uniq s m hm := by
    change widePushout U₀ U f ⟶ s.pt at m
    by_cases hJ : Nonempty J
    · rw [widePushoutDescAux_of_nonempty U₀ U f s hJ]
      refine (Iso.inv_comp_eq (eqToIso (widePushout_of_nonempty U₀ U f hJ))).mp ?_
      apply glue_hom_ext_widePushout
      intro i
      rw [widePushoutChartι_descGlue]
      have hi := hm (some i)
      dsimp [widePushoutCocone] at hi
      rw [widePushoutι, Category.assoc] at hi
      exact hi
    · have h0 := hm none
      dsimp [widePushoutCocone] at h0
      rw [widePushoutHead_of_isEmpty U₀ U f hJ, Category.id_comp] at h0
      change eqToHom (widePushout_of_isEmpty U₀ U f hJ).symm ≫ m = s.ι.app none at h0
      rw [widePushoutDescAux_of_isEmpty U₀ U f s hJ, ← h0, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]

/-- Descend a compatible family of morphisms out of `widePushout U₀ U f`. -/
noncomputable def widePushoutDesc {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {Y : LocallyMonoidalSpace.{u}}
    (s₀ : U₀ ⟶ Y) (s : ∀ i : J, U i ⟶ Y) (hs : ∀ i : J, f i ≫ s i = s₀) :
    widePushout U₀ U f ⟶ Y :=
  (widePushoutIsColimit U₀ U f).desc (WidePushoutShape.mkCocone s₀ s fun i => by simp [hs])

@[reassoc (attr := simp)]
theorem widePushoutι_desc {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {Y : LocallyMonoidalSpace.{u}}
    (s₀ : U₀ ⟶ Y) (s : ∀ i : J, U i ⟶ Y) (hs : ∀ i : J, f i ≫ s i = s₀) (i : J) :
    widePushoutι U₀ U f i ≫ widePushoutDesc U₀ U f s₀ s hs = s i :=
  (widePushoutIsColimit U₀ U f).fac _ (some i)

@[reassoc (attr := simp)]
theorem widePushoutHead_desc {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {Y : LocallyMonoidalSpace.{u}}
    (s₀ : U₀ ⟶ Y) (s : ∀ i : J, U i ⟶ Y) (hs : ∀ i : J, f i ≫ s i = s₀) :
    widePushoutHead U₀ U f ≫ widePushoutDesc U₀ U f s₀ s hs = s₀ :=
  (widePushoutIsColimit U₀ U f).fac _ none

theorem widePushout_hom_ext {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] {Y : LocallyMonoidalSpace.{u}}
    {h₁ h₂ : widePushout U₀ U f ⟶ Y}
    (hHead : widePushoutHead U₀ U f ≫ h₁ = widePushoutHead U₀ U f ≫ h₂)
    (hι : ∀ i : J, widePushoutι U₀ U f i ≫ h₁ = widePushoutι U₀ U f i ≫ h₂) :
    h₁ = h₂ := by
  apply (widePushoutIsColimit U₀ U f).hom_ext
  rintro (_ | i)
  · exact hHead
  · exact hι i

/-- When `J` is nonempty, the inclusions `widePushoutι U₀ U f i` are jointly surjective. -/
theorem widePushout_jointly_surjective {J : Type u} [Nonempty J]
    (U₀ : LocallyMonoidalSpace.{u}) (U : J → LocallyMonoidalSpace.{u})
    (f : (i : J) → U₀ ⟶ U i) [∀ i, IsOpenImmersion (f i)]
    (x : widePushout U₀ U f) :
    ∃ (i : J) (y : U i), (widePushoutι U₀ U f i).base y = x := by
  have hJ : Nonempty J := inferInstance
  let e : widePushout U₀ U f ≅ glued (widePushoutGlueData U₀ U f) :=
    eqToIso (widePushout_of_nonempty U₀ U f hJ)
  obtain ⟨i, y, hy⟩ := glueι_jointly_surjective (widePushoutGlueData U₀ U f) (e.hom.base x)
  refine ⟨i, y, ?_⟩
  change e.inv.base ((glueι (widePushoutGlueData U₀ U f) i).base y) = x
  rw [hy]
  exact congrArg (fun k : widePushout U₀ U f ⟶ widePushout U₀ U f => k.base x) e.hom_inv_id

/-- Colimit cocone for any functor `F : WidePushoutShape J ⥤ LocallyMonoidalSpace.{u}` whose
arrows `F.map (.init j)` are open immersions. -/
@[expose] noncomputable def widePushoutCoconeOfDiagram {J : Type u}
    (F : WidePushoutShape J ⥤ LocallyMonoidalSpace.{u})
    [∀ j : J, IsOpenImmersion (F.map (WidePushoutShape.Hom.init j))] :
    Cocone F :=
  (Cocone.precompose (WidePushoutShape.diagramIsoWideSpan F).hom).obj
    (widePushoutCocone (F.obj none) (fun j => F.obj (some j))
      (fun j => F.map (WidePushoutShape.Hom.init j)))

/-- `widePushoutCoconeOfDiagram F` is a colimit cocone in `LocallyMonoidalSpace`. -/
noncomputable def widePushoutIsColimitOfDiagram {J : Type u}
    (F : WidePushoutShape J ⥤ LocallyMonoidalSpace.{u})
    [∀ j : J, IsOpenImmersion (F.map (WidePushoutShape.Hom.init j))] :
    IsColimit (widePushoutCoconeOfDiagram F) :=
  (IsColimit.precomposeHomEquiv (WidePushoutShape.diagramIsoWideSpan F) _).symm
    (widePushoutIsColimit (F.obj none) (fun j => F.obj (some j))
      (fun j => F.map (WidePushoutShape.Hom.init j)))

/-- Every diagram `F : WidePushoutShape J ⥤ LocallyMonoidalSpace.{u}` whose arrows are open
immersions admits a colimit in `LocallyMonoidalSpace.{u}`. -/
instance hasColimit_widePushoutShape_of_isOpenImmersion {J : Type u}
    (F : WidePushoutShape J ⥤ LocallyMonoidalSpace.{u})
    [∀ j : J, IsOpenImmersion (F.map (WidePushoutShape.Hom.init j))] :
    HasColimit F :=
  ⟨⟨⟨_, widePushoutIsColimitOfDiagram F⟩⟩⟩

instance isOpenImmersion_colimit_ι {J : Type u}
    (F : WidePushoutShape J ⥤ LocallyMonoidalSpace.{u})
    [∀ j : J, IsOpenImmersion (F.map (WidePushoutShape.Hom.init j))]
    (j : WidePushoutShape J) :
    IsOpenImmersion (colimit.ι F j) := by
  have hEq : colimit.ι F j =
      (widePushoutCoconeOfDiagram F).ι.app j ≫
        (colimit.isoColimitCocone
          ⟨widePushoutCoconeOfDiagram F, widePushoutIsColimitOfDiagram F⟩).inv := by
    rw [Iso.eq_comp_inv]
    simp
  rw [hEq]
  have hApp : IsOpenImmersion ((widePushoutCoconeOfDiagram F).ι.app j) := by
    rcases j with (_ | i)
    · dsimp [widePushoutCoconeOfDiagram, widePushoutCocone]
      exact IsOpenImmersion.comp _ _
    · dsimp [widePushoutCoconeOfDiagram, widePushoutCocone]
      exact IsOpenImmersion.comp _ _
  exact IsOpenImmersion.comp _ _

end WidePushout

section Witness

/-- Constant sheaf of `M : CommMonCat.{u}` on the one-point space `TopCat.of PUnit.{u + 1}`. -/
@[expose] noncomputable def pointPresheaf (M : CommMonCat.{u}) :
    TopCat.Presheaf CommMonCat.{u} (TopCat.of PUnit.{u + 1}) where
  obj U := by
    classical
    exact if Nonempty U.unop then M else CommMonCat.of PUnit.{u + 1}
  map {U V} i := by
    classical
    exact if hV : Nonempty V.unop then
      have hU : Nonempty U.unop := ⟨⟨hV.some.1, i.unop.le hV.some.2⟩⟩
      eqToHom (ite_eq_left hU) ≫ 𝟙 M ≫ eqToHom (ite_eq_left hV).symm
    else
      CommMonCat.ofHom (1 : _ →* PUnit.{u + 1}) ≫ eqToHom (ite_eq_right hV).symm
  map_id U := by
    classical
    by_cases hU : Nonempty U.unop
    · dsimp
      rw [dite_eq_left hU]
      simp
    · have hSub : Subsingleton ((if Nonempty U.unop then M else CommMonCat.of PUnit.{u + 1} :
          CommMonCat.{u})) := by
        rw [ite_eq_right hU]
        exact ⟨fun a b => by cases a; cases b; rfl⟩
      ext x
      exact Subsingleton.elim _ _
  map_comp {U V W} i j := by
    classical
    by_cases hW : Nonempty W.unop
    · have hV : Nonempty V.unop := ⟨⟨hW.some.1, j.unop.le hW.some.2⟩⟩
      dsimp
      simp only [dite_eq_left hW, dite_eq_left hV, Category.id_comp, Category.assoc]
      rw [eqToHom_trans_assoc (ite_eq_left hV).symm (ite_eq_left hV),
        eqToHom_refl, Category.id_comp]
    · have hSub : Subsingleton ((if Nonempty W.unop then M else CommMonCat.of PUnit.{u + 1} :
          CommMonCat.{u})) := by
        rw [ite_eq_right hW]
        exact ⟨fun a b => by cases a; cases b; rfl⟩
      ext x
      exact Subsingleton.elim _ _

private theorem subsingleton_pointPresheaf_obj (M : CommMonCat.{u})
    (U : Opens (TopCat.of PUnit.{u + 1})) (hU : ¬ Nonempty U) :
    Subsingleton ((pointPresheaf M).obj (op U)) := by
  classical
  dsimp [pointPresheaf]
  rw [ite_eq_right hU]
  exact ⟨fun a b => by cases a; cases b; rfl⟩

private theorem pointPresheaf_map_of_nonempty (M : CommMonCat.{u})
    {U V : Opens (TopCat.of PUnit.{u + 1})} (i : V ⟶ U) (hV : Nonempty V) :
    have hU : Nonempty U := ⟨⟨hV.some.1, i.le hV.some.2⟩⟩
    (pointPresheaf M).map i.op =
      eqToHom (ite_eq_left hU) ≫ 𝟙 M ≫ eqToHom (ite_eq_left hV).symm := by
  classical
  dsimp [pointPresheaf]
  exact dite_eq_left hV

/-- `pointPresheaf M` satisfies the sheaf condition on `TopCat.of PUnit.{u + 1}`. -/
theorem isSheaf_pointPresheaf (M : CommMonCat.{u}) :
    (pointPresheaf M).IsSheaf := by
  classical
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let USup : Opens (TopCat.of PUnit.{u + 1}) := iSup U
  by_cases hEx : ∃ i : ι, Nonempty (U i)
  · obtain ⟨i₀, hi₀⟩ := hEx
    have hMemSup : hi₀.some.1 ∈ USup := (Opens.leSupr U i₀).le hi₀.some.2
    have hSup : Nonempty USup := ⟨⟨hi₀.some.1, hMemSup⟩⟩
    let isoSup : (pointPresheaf M).obj (op USup) ≅ M := eqToIso (ite_eq_left hSup)
    let iso0 : (pointPresheaf M).obj (op (U i₀)) ≅ M := eqToIso (ite_eq_left hi₀)
    let s : (pointPresheaf M).obj (op USup) := isoSup.inv.hom (iso0.hom.hom (sf i₀))
    refine ⟨s, ?_, ?_⟩
    · intro i
      by_cases hi : Nonempty (U i)
      · have hInf : Nonempty (U i₀ ⊓ U i : Opens (TopCat.of PUnit.{u + 1})) := by
          obtain ⟨x₀, hx₀⟩ := hi₀
          obtain ⟨x₁, hx₁⟩ := hi
          obtain rfl : x₀ = x₁ := Subsingleton.elim x₀ x₁
          exact ⟨⟨x₀, hx₀, hx₁⟩⟩
        have hCompat := hsf i₀ i
        rw [pointPresheaf_map_of_nonempty M ((U i₀).infLELeft (U i)) hInf,
          pointPresheaf_map_of_nonempty M ((U i₀).infLERight (U i)) hInf] at hCompat
        let isoI : (pointPresheaf M).obj (op (U i)) ≅ M := eqToIso (ite_eq_left hi)
        let isoInf : (pointPresheaf M).obj (op (U i₀ ⊓ U i)) ≅ M := eqToIso (ite_eq_left hInf)
        have hEq0 : iso0.hom.hom (sf i₀) = isoI.hom.hom (sf i) := by
          have hL : (iso0.hom ≫ 𝟙 M ≫ isoInf.inv).hom (sf i₀) =
              isoInf.inv.hom (iso0.hom.hom (sf i₀)) := rfl
          have hR : (isoI.hom ≫ 𝟙 M ≫ isoInf.inv).hom (sf i) =
              isoInf.inv.hom (isoI.hom.hom (sf i)) := rfl
          exact (ConcreteCategory.bijective_of_isIso isoInf.inv).1
            (by rw [← hL, ← hR]; exact hCompat)
        rw [pointPresheaf_map_of_nonempty M (Opens.leSupr U i) hi]
        change (isoSup.hom ≫ 𝟙 M ≫ isoI.inv).hom (isoSup.inv.hom (iso0.hom.hom (sf i₀))) = sf i
        have hComp : (isoSup.hom ≫ 𝟙 M ≫ isoI.inv).hom (isoSup.inv.hom (iso0.hom.hom (sf i₀))) =
            isoI.inv.hom (iso0.hom.hom (sf i₀)) := by
          change ((isoSup.inv ≫ isoSup.hom) ≫ 𝟙 M ≫ isoI.inv).hom (iso0.hom.hom (sf i₀)) = _
          simp
        rw [hComp, hEq0]
        change (isoI.hom ≫ isoI.inv).hom (sf i) = sf i
        simp
      · have _ := subsingleton_pointPresheaf_obj M (U i) hi
        exact Subsingleton.elim _ _
    · intro y hy
      have hy0 := hy i₀
      rw [pointPresheaf_map_of_nonempty M (Opens.leSupr U i₀) hi₀] at hy0
      change (isoSup.hom ≫ 𝟙 M ≫ iso0.inv).hom y = sf i₀ at hy0
      have hIsIso : IsIso (isoSup.hom ≫ 𝟙 M ≫ iso0.inv) := IsIso.comp_isIso
      have hInj : Function.Injective (isoSup.hom ≫ 𝟙 M ≫ iso0.inv).hom :=
        (ConcreteCategory.bijective_of_isIso (isoSup.hom ≫ 𝟙 M ≫ iso0.inv)).1
      apply hInj
      rw [hy0]
      change sf i₀ =
        ((isoSup.inv ≫ isoSup.hom) ≫ 𝟙 M ≫ iso0.inv).hom (iso0.hom.hom (sf i₀))
      simp
  · push Not at hEx
    have hSupLe : USup ≤ ⊥ := iSup_le fun i =>
      le_bot_iff.mpr <| Opens.ext <|
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => (hEx i).false ⟨x, hx⟩
    have hSup : ¬ Nonempty USup := fun ⟨x, hx⟩ => hSupLe hx
    have _ := subsingleton_pointPresheaf_obj M USup hSup
    let fromUnit : CommMonCat.of PUnit.{u + 1} ⟶ (pointPresheaf M).obj (op USup) :=
      eqToHom (ite_eq_right hSup).symm
    refine ⟨fromUnit.hom PUnit.unit, ?_, ?_⟩
    · intro i
      have _ := subsingleton_pointPresheaf_obj M (U i) (not_nonempty_iff.mpr (hEx i))
      exact Subsingleton.elim _ _
    · intro y _
      exact Subsingleton.elim _ _

/-- The one-point locally monoidal space with stalk `M : CommMonCat.{u}`. -/
@[expose] noncomputable def pointSpace (M : CommMonCat.{u}) : LocallyMonoidalSpace.{u} where
  toSheafedSpace :=
    { carrier := TopCat.of PUnit.{u + 1}
      presheaf := pointPresheaf M
      IsSheaf := isSheaf_pointPresheaf M }

/- Existence of a non-degenerate locally monoidal space with nontrivial stalks and nontrivial
wide pushout along open immersions. -/
example :
    ∃ (X : LocallyMonoidalSpace.{0}) (x : X),
      Nontrivial (X.stalk x) ∧
        Nonempty (widePushout X (fun _ : Fin 2 => X) (fun _ => 𝟙 X)) := by
  classical
  let M : CommMonCat.{0} := CommMonCat.of (Multiplicative ℕ)
  let X := pointSpace M
  refine ⟨X, PUnit.unit, ?_,
    ⟨(widePushoutHead X (fun _ : Fin 2 => X) (fun _ => 𝟙 X)).base PUnit.unit⟩⟩
  have hGerm : Function.Injective
      (X.presheaf.germ (⊤ : Opens X.toTopCat) PUnit.unit trivial :
        X.presheaf.obj (op (⊤ : Opens X.toTopCat)) → X.stalk PUnit.unit) := by
    intro a b hab
    obtain ⟨V, hV, i₁, i₂, heq⟩ :=
      TopCat.Presheaf.germ_eq X.presheaf PUnit.unit trivial trivial a b hab
    have hTop : (⊤ : Opens X.toTopCat) = V :=
      Opens.ext (Set.eq_univ_of_forall fun (z : PUnit.{1}) => by cases z; exact hV).symm
    subst hTop
    have hi₁ : i₁ = 𝟙 _ := Subsingleton.elim _ _
    have hi₂ : i₂ = 𝟙 _ := Subsingleton.elim _ _
    subst hi₁ hi₂
    simpa using heq
  have hTopNe : Nonempty (⊤ : Opens X.toTopCat) := ⟨⟨PUnit.unit, trivial⟩⟩
  have hEq : X.presheaf.obj (op (⊤ : Opens X.toTopCat)) = M := ite_eq_left hTopNe
  have hTopNontriv : Nontrivial (X.presheaf.obj (op (⊤ : Opens X.toTopCat))) :=
    (Iso.commMonCatIsoToMulEquiv (eqToIso hEq)).toEquiv.nontrivial
  exact @Function.Injective.nontrivial _ _ hTopNontriv _ hGerm

end Witness

end AlgebraicGeometry.LocallyMonoidalSpace

end PaperLib
