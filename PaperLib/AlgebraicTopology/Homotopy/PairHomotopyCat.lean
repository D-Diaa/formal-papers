/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.ClassicalHomotopyCat
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import TauCeti.Topology.Category.BasedTopPair
public import TauCeti.Topology.Triangulable.Basic

/-!
# Homotopy Categories of Pairs, Based Pairs, and Polyhedral Subcategories

This module develops the quotient homotopy category `PaperLib.TopPair.HomotopyCat` (`HTop²`) of
topological pairs, the pointed homotopy category `PaperLib.BasedTopPair.HomotopyCat` (`HTop_*²`)
of based topological pairs, the notion `PaperLib.TopPair.IsTriangulablePair` of triangulable
pairs realized by vertex-spanning subcomplex inclusions `|K| ↪ |L|` (where `K ≤ L` share the full
vertex type `ι` because `AbstractSimplicialComplex ι` requires every `v : ι` as a singleton face),
and the four polyhedral object properties `PaperLib.TopCat.HomotopyCat.isPolyhedral` (`HPol`),
`PaperLib.PointedHomotopyCat.isPolyhedral` (`HPol_*`),
`PaperLib.TopPair.HomotopyCat.isPolyhedral` (vertex-spanning polyhedral pairs in `HTop²`), and
`PaperLib.BasedTopPair.HomotopyCat.isPolyhedral` (vertex-spanning polyhedral based pairs in
`HTop_*²`). All definitions and results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.TopPair.homotopicRel`: pair homotopy of morphisms of topological pairs as a `HomRel`
  on `TopPair`.
- `PaperLib.TopPair.HomotopyCat`, `PaperLib.TopPair.HomotopyCat.quotient`,
  `PaperLib.TopPair.HomotopyCat.proj₁Functor`, `PaperLib.TopPair.HomotopyCat.proj₂Functor`:
  the homotopy category `HTop²` of topological pairs, its projection functor, and its ambient and
  subspace projection functors to `TopCat.HomotopyCat`.
- `PaperLib.BasedTopPair.Homotopy`, `PaperLib.BasedTopPair.Homotopic`,
  `PaperLib.BasedTopPair.homotopicRel`: basepoint-preserving homotopies of based pairs as a
  congruence on `TauCeti.BasedTopPair`.
- `PaperLib.BasedTopPair.sndBased`, `PaperLib.BasedTopPair.HomotopyCat`,
  `PaperLib.BasedTopPair.HomotopyCat.quotient`,
  `PaperLib.BasedTopPair.HomotopyCat.forgetFunctor`,
  `PaperLib.BasedTopPair.HomotopyCat.sndFunctor`: the pointed homotopy category `HTop_*²` of
  based topological pairs and its forgetful and subspace functors.
- `PaperLib.TopPair.IsTriangulablePair`: triangulability of a topological pair via a subcomplex
  inclusion `K ≤ L` of abstract simplicial complexes.
- `PaperLib.TopCat.HomotopyCat.isPolyhedral`, `PaperLib.PointedHomotopyCat.isPolyhedral`,
  `PaperLib.TopPair.HomotopyCat.isPolyhedral`, `PaperLib.BasedTopPair.HomotopyCat.isPolyhedral`:
  full isomorphism-closed polyhedral subcategories `HPol`, `HPol_*`, `HPol²`, and `HPol_*²`.

## Main results

- `PaperLib.TopPair.instCongruenceHomotopicRel`,
  `PaperLib.TopPair.HomotopyCat.quotient_map_eq_iff`,
  `PaperLib.TopPair.HomotopyCat.exists_ne_hom_punit_bool`: congruence property, quotient universal
  property, and nontriviality of `HTop²`.
- `PaperLib.BasedTopPair.Homotopic.equivalence`,
  `PaperLib.BasedTopPair.instCongruenceHomotopicRel`,
  `PaperLib.BasedTopPair.HomotopyCat.quotient_map_eq_iff`: congruence and quotient universal
  property of `HTop_*²`.
- `PaperLib.TopPair.isTriangulablePair_iff_of_iso`,
  `PaperLib.TopPair.IsTriangulablePair.isTriangulable_fst`,
  `PaperLib.TopPair.IsTriangulablePair.isTriangulable_snd`,
  `PaperLib.AbstractSimplicialComplex.isTriangulablePair_realization`: isomorphism invariance,
  component triangulability, and simplicial-pair realization.
- `PaperLib.TopCat.HomotopyCat.instIsClosedUnderIsomorphismsIsPolyhedral`,
  `PaperLib.PointedHomotopyCat.instIsClosedUnderIsomorphismsIsPolyhedral`,
  `PaperLib.TopPair.HomotopyCat.instIsClosedUnderIsomorphismsIsPolyhedral`,
  `PaperLib.BasedTopPair.HomotopyCat.instIsClosedUnderIsomorphismsIsPolyhedral`: closure of the
  four polyhedral object properties under homotopy equivalence.

## References

- S. Eilenberg and N. E. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  Princeton, NJ, 1952, `doi:10.1515/9781400877492`.
- E. H. Spanier, *Algebraic Topology*, Springer-Verlag, New York, 1981 (originally published 1966),
  `doi:10.1007/978-1-4684-9322-1`.
- G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics, vol. 61,
  Springer-Verlag, New York, 1978, `doi:10.1007/978-1-4612-6318-0`, `ISBN 0-387-90336-4`.
- T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, European Mathematical Society,
  Zürich, 2008, `doi:10.4171/048`.

## Tags

homotopy category, topological pair, based pair, triangulable pair, polyhedral subcategory
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace PaperLib

/-! ### 1. The Homotopy Category of Topological Pairs `HTop²` -/

namespace TopPair

/-- Homotopy of morphisms of topological pairs as a relation on `TopPair`. -/
def homotopicRel : HomRel TopPair.{u} :=
  fun _ _ f g ↦ TopPair.Homotopic f g

@[simp, grind =]
theorem homotopicRel_iff {X Y : TopPair.{u}} {f g : X ⟶ Y} :
    homotopicRel f g ↔ TopPair.Homotopic f g :=
  Iff.rfl

instance instCongruenceHomotopicRel : Congruence homotopicRel.{u} where
  equivalence := TopPair.Homotopic.equivalence
  comp_left f _ _ := fun ⟨H⟩ ↦ ⟨H.comp (TopPair.Homotopy.refl f)⟩
  comp_right g := fun ⟨H⟩ ↦ ⟨(TopPair.Homotopy.refl g).comp H⟩

/-- The homotopy category `HTop²` of topological pairs and homotopy classes of maps of pairs. -/
@[expose] def HomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient homotopicRel.{u}

namespace HomotopyCat

instance instCategory : Category HomotopyCat.{u} :=
  inferInstanceAs (Category (CategoryTheory.Quotient homotopicRel.{u}))

/-- The canonical projection functor `TopPair ⥤ PaperLib.TopPair.HomotopyCat` sending a pair to
itself and a map of pairs to its pair homotopy class. -/
@[expose] def quotient : TopPair.{u} ⥤ HomotopyCat.{u} :=
  CategoryTheory.Quotient.functor _

instance instFullQuotient : quotient.{u}.Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).Full

instance instEssSurjQuotient : quotient.{u}.EssSurj :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).EssSurj

/-- Two maps of topological pairs determine the same morphism in `PaperLib.TopPair.HomotopyCat` if
and only if they are homotopic as maps of pairs. -/
@[simp, grind =]
theorem quotient_map_eq_iff {X Y : TopPair.{u}} (f g : X ⟶ Y) :
    quotient.map f = quotient.map g ↔ TopPair.Homotopic f g :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

/-- Induction principle on objects of `PaperLib.TopPair.HomotopyCat`. -/
theorem obj_induction {motive : HomotopyCat.{u} → Prop}
    (h : ∀ X : TopPair.{u}, motive (quotient.obj X)) (A : HomotopyCat.{u}) : motive A := by
  cases A with | mk X => exact h X

/-- Induction principle on morphisms in `PaperLib.TopPair.HomotopyCat`. -/
theorem hom_induction {X Y : TopPair.{u}} {motive : (quotient.obj X ⟶ quotient.obj Y) → Prop}
    (h : ∀ f : X ⟶ Y, motive (quotient.map f)) (α : quotient.obj X ⟶ quotient.obj Y) :
    motive α := by
  obtain ⟨f, rfl⟩ := quotient.map_surjective α
  exact h f

/-- The first projection functor `PaperLib.TopPair.HomotopyCat ⥤ TopCat.HomotopyCat` sending
`(X, A)` to the free homotopy class of `X`. -/
@[expose] def proj₁Functor : HomotopyCat.{u} ⥤ TopCat.HomotopyCat.{u} :=
  CategoryTheory.Quotient.lift _ (TopPair.proj₁ ⋙ TopCat.HomotopyCat.quotient)
    fun _ _ _ _ h ↦ by
      obtain ⟨H⟩ := h
      exact (TopCat.HomotopyCat.quotient_map_eq_iff _ _).2 ⟨H.fst⟩

/-- The first projection functor commutes with the quotient functors. -/
theorem quotient_comp_proj₁Functor :
    quotient.{u} ⋙ proj₁Functor = TopPair.proj₁ ⋙ TopCat.HomotopyCat.quotient :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem proj₁Functor_obj_quotient_obj (X : TopPair.{u}) :
    proj₁Functor.obj (quotient.obj X) = TopCat.HomotopyCat.quotient.obj X.fst :=
  rfl

@[simp]
theorem proj₁Functor_map_quotient_map {X Y : TopPair.{u}} (f : X ⟶ Y) :
    proj₁Functor.map (quotient.map f) = TopCat.HomotopyCat.quotient.map (TopPair.Hom.fst f) :=
  rfl

/-- The second projection functor `PaperLib.TopPair.HomotopyCat ⥤ TopCat.HomotopyCat` sending
`(X, A)` to the free homotopy class of `A`. -/
@[expose] def proj₂Functor : HomotopyCat.{u} ⥤ TopCat.HomotopyCat.{u} :=
  CategoryTheory.Quotient.lift _ (TopPair.proj₂ ⋙ TopCat.HomotopyCat.quotient)
    fun _ _ _ _ h ↦ by
      obtain ⟨H⟩ := h
      exact (TopCat.HomotopyCat.quotient_map_eq_iff _ _).2 ⟨H.snd⟩

/-- The second projection functor commutes with the quotient functors. -/
theorem quotient_comp_proj₂Functor :
    quotient.{u} ⋙ proj₂Functor = TopPair.proj₂ ⋙ TopCat.HomotopyCat.quotient :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem proj₂Functor_obj_quotient_obj (X : TopPair.{u}) :
    proj₂Functor.obj (quotient.obj X) = TopCat.HomotopyCat.quotient.obj X.snd :=
  rfl

@[simp]
theorem proj₂Functor_map_quotient_map {X Y : TopPair.{u}} (f : X ⟶ Y) :
    proj₂Functor.map (quotient.map f) = TopCat.HomotopyCat.quotient.map (TopPair.Hom.snd f) :=
  rfl

/-- Nontriviality witness: `PaperLib.TopPair.HomotopyCat` has distinct parallel morphisms. -/
theorem exists_ne_hom_punit_bool :
    ∃ f g : quotient.obj (TopPair.diag.obj (TopCat.of PUnit.{u + 1})) ⟶
      quotient.obj (TopPair.diag.obj (TopCat.of (ULift.{u} Bool))), f ≠ g := by
  obtain ⟨f₀, g₀, hne⟩ := TopCat.HomotopyCat.exists_ne_hom_punit_bool.{u}
  obtain ⟨f₁, hf₁⟩ := TopCat.HomotopyCat.quotient.map_surjective f₀
  obtain ⟨g₁, hg₁⟩ := TopCat.HomotopyCat.quotient.map_surjective g₀
  refine ⟨quotient.map (TopPair.diag.map f₁), quotient.map (TopPair.diag.map g₁), fun h ↦ ?_⟩
  have h1 := congrArg proj₁Functor.map h
  simp only [proj₁Functor_map_quotient_map] at h1
  exact hne (hf₁.symm.trans (h1.trans hg₁))

end HomotopyCat

end TopPair

/-! ### 2. The Pointed Homotopy Category of Based Topological Pairs `HTop_*²` -/

namespace BasedTopPair

/-- A pointed homotopy between morphisms `f, g : X ⟶ Y` of based topological pairs is a homotopy
of the underlying maps of pairs whose subspace homotopy fixes the basepoint at every time `t`. -/
@[ext]
structure Homotopy {X Y : TauCeti.BasedTopPair.{u}} (f g : X ⟶ Y) extends
    TopPair.Homotopy f.toTopPairHom g.toTopPairHom where
  /-- At every time `t ∈ [0, 1]`, the subspace homotopy sends `X.basepoint` to `Y.basepoint`. -/
  map_basepoint_at : ∀ t : unitInterval, snd (t, X.basepoint) = Y.basepoint

namespace Homotopy

variable {X Y Z : TauCeti.BasedTopPair.{u}}

/-- The ambient homotopy of a pointed homotopy of based pairs also fixes the basepoint at every
time `t ∈ [0, 1]`. -/
@[simp]
theorem fst_map_basepoint_at {f g : X ⟶ Y} (H : Homotopy f g) (t : unitInterval) :
    H.fst (t, X.pair.map X.basepoint) = Y.pair.map Y.basepoint :=
  (H.toHomotopy.w_apply' X.basepoint t).trans (congrArg Y.pair.map (H.map_basepoint_at t))

/-- The constant pointed homotopy from a based pair map `f` to itself. -/
@[expose] def refl (f : X ⟶ Y) : Homotopy f f where
  toHomotopy := TopPair.Homotopy.refl f.toTopPairHom
  map_basepoint_at _ := f.map_basepoint

@[simp]
theorem refl_toHomotopy (f : X ⟶ Y) :
    (refl f).toHomotopy = TopPair.Homotopy.refl f.toTopPairHom :=
  rfl

/-- Reversal of a pointed homotopy of based pairs. -/
@[expose] def symm {f₀ f₁ : X ⟶ Y} (H : Homotopy f₀ f₁) : Homotopy f₁ f₀ where
  toHomotopy := H.toHomotopy.symm
  map_basepoint_at t := H.map_basepoint_at (unitInterval.symm t)

@[simp]
theorem symm_toHomotopy {f₀ f₁ : X ⟶ Y} (H : Homotopy f₀ f₁) :
    H.symm.toHomotopy = H.toHomotopy.symm :=
  rfl

/-- Concatenation of two composable pointed homotopies of based pairs. -/
@[expose] def trans {f₀ f₁ f₂ : X ⟶ Y} (F : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) :
    Homotopy f₀ f₂ where
  toHomotopy := F.toHomotopy.trans G.toHomotopy
  map_basepoint_at t := by
    simp only [TopPair.Homotopy.trans_snd, ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> simp only [F.map_basepoint_at, G.map_basepoint_at]

@[simp]
theorem trans_toHomotopy {f₀ f₁ f₂ : X ⟶ Y} (F : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) :
    (F.trans G).toHomotopy = F.toHomotopy.trans G.toHomotopy :=
  rfl

/-- Horizontal composition of pointed homotopies of based pairs. -/
@[expose] def comp {f₀ f₁ : X ⟶ Y} {g₀ g₁ : Y ⟶ Z} (G : Homotopy g₀ g₁) (F : Homotopy f₀ f₁) :
    Homotopy (f₀ ≫ g₀) (f₁ ≫ g₁) where
  toHomotopy := G.toHomotopy.comp F.toHomotopy
  map_basepoint_at t := by
    change G.snd (t, F.snd (t, X.basepoint)) = Z.basepoint
    rw [F.map_basepoint_at t, G.map_basepoint_at t]

@[simp]
theorem comp_toHomotopy {f₀ f₁ : X ⟶ Y} {g₀ g₁ : Y ⟶ Z} (G : Homotopy g₀ g₁) (F : Homotopy f₀ f₁) :
    (G.comp F).toHomotopy = G.toHomotopy.comp F.toHomotopy :=
  rfl

end Homotopy

/-- Two morphisms of based topological pairs are pointed-homotopic if there exists a pointed
homotopy between them. -/
def Homotopic {X Y : TauCeti.BasedTopPair.{u}} (f g : X ⟶ Y) : Prop :=
  Nonempty (Homotopy f g)

/-- Two morphisms of based topological pairs are pointed-homotopic if and only if there exists a
pointed homotopy between them. -/
theorem homotopic_iff {X Y : TauCeti.BasedTopPair.{u}} {f g : X ⟶ Y} :
    Homotopic f g ↔ Nonempty (Homotopy f g) :=
  Iff.rfl

namespace Homotopic

/-- Pointed homotopy of morphisms of based topological pairs is an equivalence relation. -/
theorem equivalence {X Y : TauCeti.BasedTopPair.{u}} :
    Equivalence (Homotopic (X := X) (Y := Y)) :=
  ⟨fun f ↦ ⟨Homotopy.refl f⟩, fun h ↦ h.map Homotopy.symm, fun h₀ h₁ ↦ h₀.map2 Homotopy.trans h₁⟩

end Homotopic

/-- Pointed homotopy of morphisms of based topological pairs as a `HomRel` on
`TauCeti.BasedTopPair`. -/
def homotopicRel : HomRel TauCeti.BasedTopPair.{u} :=
  fun _ _ f g ↦ Homotopic f g

@[simp, grind =]
theorem homotopicRel_iff {X Y : TauCeti.BasedTopPair.{u}} {f g : X ⟶ Y} :
    homotopicRel f g ↔ Homotopic f g :=
  Iff.rfl

instance instCongruenceHomotopicRel : Congruence homotopicRel.{u} where
  equivalence := Homotopic.equivalence
  comp_left f _ _ := fun ⟨H⟩ ↦ ⟨H.comp (Homotopy.refl f)⟩
  comp_right g := fun ⟨H⟩ ↦ ⟨(Homotopy.refl g).comp H⟩

/-- The functor sending a based topological pair `(X, A, a₀)` to the based subspace `(A, a₀)`. -/
@[expose] def sndBased : TauCeti.BasedTopPair.{u} ⥤ TauCeti.BasedTopologicalSpace.{u} where
  obj X := { carrier := X.pair.snd, basepoint := X.basepoint }
  map f :=
    { toContinuousMap := (TopPair.Hom.snd f.toTopPairHom).hom
      map_basepoint := f.map_basepoint }
  map_id _ := TauCeti.BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun _ ↦ by
    simp only [TauCeti.BasedTopPair.id_toTopPairHom,
      TauCeti.BasedTopologicalSpace.id_eq_hom_id,
      TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_id, ContinuousMap.id_apply]
    rfl)
  map_comp _ _ := TauCeti.BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun _ ↦ by
    simp only [TauCeti.BasedTopPair.comp_toTopPairHom,
      TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
      TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    rfl)

/-- The pointed homotopy category `HTop_*²` of based topological pairs and pointed homotopy
classes of basepoint-preserving maps of pairs. -/
@[expose] def HomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient homotopicRel.{u}

namespace HomotopyCat

instance instCategory : Category HomotopyCat.{u} :=
  inferInstanceAs (Category (CategoryTheory.Quotient homotopicRel.{u}))

/-- The canonical projection functor `TauCeti.BasedTopPair ⥤ PaperLib.BasedTopPair.HomotopyCat`. -/
@[expose] def quotient : TauCeti.BasedTopPair.{u} ⥤ HomotopyCat.{u} :=
  CategoryTheory.Quotient.functor _

instance instFullQuotient : quotient.{u}.Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).Full

instance instEssSurjQuotient : quotient.{u}.EssSurj :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).EssSurj

/-- Two morphisms of based topological pairs determine the same morphism in
`PaperLib.BasedTopPair.HomotopyCat` if and only if they are pointed-homotopic. -/
@[simp, grind =]
theorem quotient_map_eq_iff {X Y : TauCeti.BasedTopPair.{u}} (f g : X ⟶ Y) :
    quotient.map f = quotient.map g ↔ Homotopic f g :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

/-- Induction principle on objects of `PaperLib.BasedTopPair.HomotopyCat`. -/
theorem obj_induction {motive : HomotopyCat.{u} → Prop}
    (h : ∀ X : TauCeti.BasedTopPair.{u}, motive (quotient.obj X)) (A : HomotopyCat.{u}) :
    motive A := by
  cases A with | mk X => exact h X

/-- Induction principle on morphisms in `PaperLib.BasedTopPair.HomotopyCat`. -/
theorem hom_induction {X Y : TauCeti.BasedTopPair.{u}}
    {motive : (quotient.obj X ⟶ quotient.obj Y) → Prop}
    (h : ∀ f : X ⟶ Y, motive (quotient.map f)) (α : quotient.obj X ⟶ quotient.obj Y) :
    motive α := by
  obtain ⟨f, rfl⟩ := quotient.map_surjective α
  exact h f

/-- The forgetful functor `PaperLib.BasedTopPair.HomotopyCat ⥤ PaperLib.TopPair.HomotopyCat`
forgetting the basepoint. -/
@[expose] def forgetFunctor : HomotopyCat.{u} ⥤ TopPair.HomotopyCat.{u} :=
  CategoryTheory.Quotient.lift _ (TauCeti.BasedTopPair.forget ⋙ TopPair.HomotopyCat.quotient)
    fun _ _ _ _ h ↦ by
      obtain ⟨H⟩ := h
      exact (TopPair.HomotopyCat.quotient_map_eq_iff _ _).2 ⟨H.toHomotopy⟩

/-- The forgetful functor on homotopy categories commutes with the quotient functors. -/
theorem quotient_comp_forgetFunctor :
    quotient.{u} ⋙ forgetFunctor = TauCeti.BasedTopPair.forget ⋙ TopPair.HomotopyCat.quotient :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem forgetFunctor_obj_quotient_obj (X : TauCeti.BasedTopPair.{u}) :
    forgetFunctor.obj (quotient.obj X) = TopPair.HomotopyCat.quotient.obj X.pair :=
  rfl

@[simp]
theorem forgetFunctor_map_quotient_map {X Y : TauCeti.BasedTopPair.{u}} (f : X ⟶ Y) :
    forgetFunctor.map (quotient.map f) = TopPair.HomotopyCat.quotient.map f.toTopPairHom :=
  rfl

/-- The subspace functor `PaperLib.BasedTopPair.HomotopyCat ⥤ TauCeti.PointedHomotopyCat`
sending a based pair `(X, A, a₀)` to the based subspace `(A, a₀)`. -/
@[expose] def sndFunctor : HomotopyCat.{u} ⥤ TauCeti.PointedHomotopyCat.{u} :=
  CategoryTheory.Quotient.lift _ (sndBased ⋙ TauCeti.PointedHomotopyCat.quotient)
    fun _ _ f _ h ↦ by
      obtain ⟨H⟩ := h
      dsimp only [Functor.comp_map, sndBased]
      rw [TauCeti.PointedHomotopyCat.quotient_map_eq_iff]
      refine ⟨H.snd, fun t x hx ↦ ?_⟩
      obtain rfl := Set.mem_singleton_iff.1 hx
      exact (H.map_basepoint_at t).trans f.map_basepoint.symm

/-- The subspace functor on homotopy categories commutes with the quotient functors. -/
theorem quotient_comp_sndFunctor :
    quotient.{u} ⋙ sndFunctor = sndBased ⋙ TauCeti.PointedHomotopyCat.quotient :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem sndFunctor_obj_quotient_obj (X : TauCeti.BasedTopPair.{u}) :
    sndFunctor.obj (quotient.obj X) =
      TauCeti.PointedHomotopyCat.quotient.obj (sndBased.obj X) :=
  rfl

@[simp]
theorem sndFunctor_map_quotient_map {X Y : TauCeti.BasedTopPair.{u}} (f : X ⟶ Y) :
    sndFunctor.map (quotient.map f) =
      TauCeti.PointedHomotopyCat.quotient.map (sndBased.map f) :=
  rfl

end HomotopyCat

end BasedTopPair

/-! ### 3. Polyhedral Pairs and Polyhedral Subcategories (`HPol`, `HPol_*`, `HPol²`, `HPol_*²`) -/

namespace TopPair

/-- A topological pair `(X, A)` is triangulable via a vertex-spanning subcomplex pair if it is
isomorphic in `TopPair` to the pair `(|L|, |K|)` induced by an inclusion `K ≤ L` of abstract
simplicial complexes on the same vertex type `ι` (every `v : ι` is a vertex of both `K` and `L`). -/
def IsTriangulablePair (X : TopPair.{u}) : Prop :=
  ∃ (ι : Type u) (K L : AbstractSimplicialComplex ι) (hKL : K ≤ L),
    Nonempty (TopPair.of
      (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap hKL,
        AbstractSimplicialComplex.continuous_realizationMap hKL⟩)
      (AbstractSimplicialComplex.isClosedEmbedding_realizationMap hKL).isEmbedding ≅ X)

/-- Characterization of `PaperLib.TopPair.IsTriangulablePair`. -/
theorem isTriangulablePair_iff (X : TopPair.{u}) :
    IsTriangulablePair X ↔
      ∃ (ι : Type u) (K L : AbstractSimplicialComplex ι) (hKL : K ≤ L),
        Nonempty (TopPair.of
          (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap hKL,
            AbstractSimplicialComplex.continuous_realizationMap hKL⟩)
          (AbstractSimplicialComplex.isClosedEmbedding_realizationMap hKL).isEmbedding ≅ X) :=
  Iff.rfl

/-- Triangulability of topological pairs is invariant under isomorphism in `TopPair`. -/
theorem isTriangulablePair_iff_of_iso {X Y : TopPair.{u}} (e : X ≅ Y) :
    IsTriangulablePair X ↔ IsTriangulablePair Y := by
  constructor
  · rintro ⟨ι, K, L, hKL, ⟨f⟩⟩
    exact ⟨ι, K, L, hKL, ⟨f ≪≫ e⟩⟩
  · rintro ⟨ι, K, L, hKL, ⟨f⟩⟩
    exact ⟨ι, K, L, hKL, ⟨f ≪≫ e.symm⟩⟩

/-- The ambient space of a triangulable pair is triangulable. -/
theorem IsTriangulablePair.isTriangulable_fst {X : TopPair.{u}} (hX : IsTriangulablePair X) :
    TauCeti.IsTriangulable.{u} X.fst := by
  obtain ⟨ι, K, L, hKL, ⟨e⟩⟩ := hX
  exact (TauCeti.isTriangulable_iff _).2
    ⟨ι, L, ⟨TopCat.homeoOfIso (TopPair.proj₁.mapIso e)⟩⟩

/-- The subspace of a triangulable pair is triangulable. -/
theorem IsTriangulablePair.isTriangulable_snd {X : TopPair.{u}} (hX : IsTriangulablePair X) :
    TauCeti.IsTriangulable.{u} X.snd := by
  obtain ⟨ι, K, L, hKL, ⟨e⟩⟩ := hX
  exact (TauCeti.isTriangulable_iff _).2
    ⟨ι, K, ⟨TopCat.homeoOfIso (TopPair.proj₂.mapIso e)⟩⟩

end TopPair

namespace AbstractSimplicialComplex

/-- The pair of geometric realizations `(|L|, |K|)` of any vertex-spanning subcomplex inclusion
`K ≤ L` on `ι` satisfies `PaperLib.TopPair.IsTriangulablePair`. -/
theorem isTriangulablePair_realization {ι : Type u} {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) :
    TopPair.IsTriangulablePair (TopPair.of
      (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap hKL,
        AbstractSimplicialComplex.continuous_realizationMap hKL⟩)
      (AbstractSimplicialComplex.isClosedEmbedding_realizationMap hKL).isEmbedding) :=
  ⟨ι, K, L, hKL, ⟨Iso.refl _⟩⟩

end AbstractSimplicialComplex

namespace TopCat.HomotopyCat

/-- The object property `HPol` on `TopCat.HomotopyCat` of spaces homotopy equivalent to a
triangulable space (a polyhedron). -/
def isPolyhedral : ObjectProperty TopCat.HomotopyCat.{u} :=
  fun X ↦ ∃ (P : TopCat.{u}),
    TauCeti.IsTriangulable.{u} P ∧ Nonempty (X ≅ TopCat.HomotopyCat.quotient.obj P)

/-- Characterization of `PaperLib.TopCat.HomotopyCat.isPolyhedral`. -/
theorem isPolyhedral_iff (X : TopCat.HomotopyCat.{u}) :
    isPolyhedral X ↔ ∃ (P : TopCat.{u}),
      TauCeti.IsTriangulable.{u} P ∧ Nonempty (X ≅ TopCat.HomotopyCat.quotient.obj P) :=
  Iff.rfl

/-- Every triangulable topological space defines a polyhedral object in `TopCat.HomotopyCat`. -/
theorem isPolyhedral_of_isTriangulable {P : TopCat.{u}} (hP : TauCeti.IsTriangulable.{u} P) :
    isPolyhedral (TopCat.HomotopyCat.quotient.obj P) :=
  ⟨P, hP, ⟨Iso.refl _⟩⟩

/-- Being polyhedral in `TopCat.HomotopyCat` is invariant under homotopy equivalence. -/
theorem isPolyhedral_of_iso {X Y : TopCat.HomotopyCat.{u}} (e : X ≅ Y) (hX : isPolyhedral X) :
    isPolyhedral Y := by
  obtain ⟨P, hP, ⟨f⟩⟩ := hX
  exact ⟨P, hP, ⟨e.symm ≪≫ f⟩⟩

instance instIsClosedUnderIsomorphismsIsPolyhedral :
    isPolyhedral.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := isPolyhedral_of_iso e hX

end TopCat.HomotopyCat

namespace PointedHomotopyCat

/-- The object property `HPol_*` on `TauCeti.PointedHomotopyCat` of based spaces pointed-homotopy
equivalent to a based triangulable space. -/
def isPolyhedral : ObjectProperty TauCeti.PointedHomotopyCat.{u} :=
  fun X ↦ ∃ (P : TauCeti.BasedTopologicalSpace.{u}),
    TauCeti.IsTriangulable.{u} P.carrier ∧
      Nonempty (X ≅ TauCeti.PointedHomotopyCat.quotient.obj P)

/-- Characterization of `PaperLib.PointedHomotopyCat.isPolyhedral`. -/
theorem isPolyhedral_iff (X : TauCeti.PointedHomotopyCat.{u}) :
    isPolyhedral X ↔ ∃ (P : TauCeti.BasedTopologicalSpace.{u}),
      TauCeti.IsTriangulable.{u} P.carrier ∧
        Nonempty (X ≅ TauCeti.PointedHomotopyCat.quotient.obj P) :=
  Iff.rfl

/-- Every based space whose underlying space is triangulable defines a polyhedral object in
`TauCeti.PointedHomotopyCat`. -/
theorem isPolyhedral_of_isTriangulable {P : TauCeti.BasedTopologicalSpace.{u}}
    (hP : TauCeti.IsTriangulable.{u} P.carrier) :
    isPolyhedral (TauCeti.PointedHomotopyCat.quotient.obj P) :=
  ⟨P, hP, ⟨Iso.refl _⟩⟩

/-- Being polyhedral in `TauCeti.PointedHomotopyCat` is invariant under pointed homotopy
equivalence. -/
theorem isPolyhedral_of_iso {X Y : TauCeti.PointedHomotopyCat.{u}} (e : X ≅ Y)
    (hX : isPolyhedral X) : isPolyhedral Y := by
  obtain ⟨P, hP, ⟨f⟩⟩ := hX
  exact ⟨P, hP, ⟨e.symm ≪≫ f⟩⟩

instance instIsClosedUnderIsomorphismsIsPolyhedral :
    isPolyhedral.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := isPolyhedral_of_iso e hX

end PointedHomotopyCat

namespace TopPair.HomotopyCat

/-- The object property on `PaperLib.TopPair.HomotopyCat` of topological pairs homotopy equivalent
to a vertex-spanning triangulable pair (`PaperLib.TopPair.IsTriangulablePair`). -/
def isPolyhedral : ObjectProperty TopPair.HomotopyCat.{u} :=
  fun X ↦ ∃ (P : TopPair.{u}), TopPair.IsTriangulablePair P ∧ Nonempty (X ≅ quotient.obj P)

/-- Characterization of `PaperLib.TopPair.HomotopyCat.isPolyhedral`. -/
theorem isPolyhedral_iff (X : TopPair.HomotopyCat.{u}) :
    isPolyhedral X ↔
      ∃ (P : TopPair.{u}), TopPair.IsTriangulablePair P ∧ Nonempty (X ≅ quotient.obj P) :=
  Iff.rfl

/-- Every vertex-spanning triangulable pair defines a polyhedral object in
`PaperLib.TopPair.HomotopyCat`. -/
theorem isPolyhedral_of_isTriangulablePair {P : TopPair.{u}}
    (hP : TopPair.IsTriangulablePair P) : isPolyhedral (quotient.obj P) :=
  ⟨P, hP, ⟨Iso.refl _⟩⟩

/-- Being polyhedral in `PaperLib.TopPair.HomotopyCat` is invariant under pair homotopy
equivalence. -/
theorem isPolyhedral_of_iso {X Y : TopPair.HomotopyCat.{u}} (e : X ≅ Y) (hX : isPolyhedral X) :
    isPolyhedral Y := by
  obtain ⟨P, hP, ⟨f⟩⟩ := hX
  exact ⟨P, hP, ⟨e.symm ≪≫ f⟩⟩

instance instIsClosedUnderIsomorphismsIsPolyhedral :
    isPolyhedral.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := isPolyhedral_of_iso e hX

end TopPair.HomotopyCat

namespace BasedTopPair.HomotopyCat

/-- The object property on `PaperLib.BasedTopPair.HomotopyCat` of based topological pairs
pointed-homotopy equivalent to a based vertex-spanning triangulable pair. -/
def isPolyhedral : ObjectProperty BasedTopPair.HomotopyCat.{u} :=
  fun X ↦ ∃ (P : TauCeti.BasedTopPair.{u}),
    TopPair.IsTriangulablePair P.pair ∧ Nonempty (X ≅ quotient.obj P)

/-- Characterization of `PaperLib.BasedTopPair.HomotopyCat.isPolyhedral`. -/
theorem isPolyhedral_iff (X : BasedTopPair.HomotopyCat.{u}) :
    isPolyhedral X ↔ ∃ (P : TauCeti.BasedTopPair.{u}),
      TopPair.IsTriangulablePair P.pair ∧ Nonempty (X ≅ quotient.obj P) :=
  Iff.rfl

/-- Every based pair whose underlying topological pair is vertex-spanning triangulable defines a
polyhedral object in `PaperLib.BasedTopPair.HomotopyCat`. -/
theorem isPolyhedral_of_isTriangulablePair {P : TauCeti.BasedTopPair.{u}}
    (hP : TopPair.IsTriangulablePair P.pair) : isPolyhedral (quotient.obj P) :=
  ⟨P, hP, ⟨Iso.refl _⟩⟩

/-- Being polyhedral in `PaperLib.BasedTopPair.HomotopyCat` is invariant under pointed homotopy
equivalence of based pairs. -/
theorem isPolyhedral_of_iso {X Y : BasedTopPair.HomotopyCat.{u}} (e : X ≅ Y)
    (hX : isPolyhedral X) : isPolyhedral Y := by
  obtain ⟨P, hP, ⟨f⟩⟩ := hX
  exact ⟨P, hP, ⟨e.symm ≪≫ f⟩⟩

instance instIsClosedUnderIsomorphismsIsPolyhedral :
    isPolyhedral.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := isPolyhedral_of_iso e hX

end BasedTopPair.HomotopyCat

section

example : ∃ f g :
    BasedTopPair.HomotopyCat.quotient.obj
      ⟨TopPair.of (TopCat.ofHom (ContinuousMap.id (ULift.{u} Bool))) Topology.IsEmbedding.id,
        (ULift.up false : ULift.{u} Bool)⟩ ⟶
    BasedTopPair.HomotopyCat.quotient.obj
      ⟨TopPair.of (TopCat.ofHom (ContinuousMap.id (ULift.{u} Bool))) Topology.IsEmbedding.id,
        (ULift.up false : ULift.{u} Bool)⟩,
    f ≠ g := by
  let B := TopCat.of (ULift.{u} Bool)
  let P : TopPair.{u} :=
    TopPair.of (TopCat.ofHom (ContinuousMap.id (ULift.{u} Bool))) Topology.IsEmbedding.id
  let X : TauCeti.BasedTopPair.{u} := ⟨P, ULift.up false⟩
  let cFalseMap : B ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up false, continuous_const⟩
  let cFalse : X ⟶ X := ⟨TopPair.ofHom cFalseMap cFalseMap rfl, rfl⟩
  refine ⟨BasedTopPair.HomotopyCat.quotient.map (𝟙 X),
    BasedTopPair.HomotopyCat.quotient.map cFalse, fun h ↦ ?_⟩
  have h1 := congrArg
    (fun α ↦ TopPair.HomotopyCat.proj₁Functor.map
      (BasedTopPair.HomotopyCat.forgetFunctor.map α)) h
  rw [BasedTopPair.HomotopyCat.forgetFunctor_map_quotient_map,
    BasedTopPair.HomotopyCat.forgetFunctor_map_quotient_map] at h1
  change TopCat.HomotopyCat.quotient.map
      (TopPair.Hom.fst (TauCeti.BasedTopPair.Hom.toTopPairHom (𝟙 X))) =
    TopCat.HomotopyCat.quotient.map (TopPair.Hom.fst cFalse.toTopPairHom) at h1
  rw [TopCat.HomotopyCat.quotient_map_eq_iff] at h1
  obtain ⟨H⟩ := h1
  let γ : C(unitInterval, ULift.{u} Bool) :=
    ⟨fun t ↦ H (t, ULift.up true), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hpre : IsClopen (γ ⁻¹' {ULift.up true}) :=
    (isClopen_discrete {ULift.up true}).preimage γ.continuous
  have h0 : (0 : unitInterval) ∈ γ ⁻¹' {ULift.up true} := H.map_zero_left (ULift.up true)
  have huniv : γ ⁻¹' {ULift.up true} = Set.univ :=
    isClopen_iff.1 hpre |>.resolve_left (Set.Nonempty.ne_empty ⟨0, h0⟩)
  have h1a : γ 1 = ULift.up true := by
    have : (1 : unitInterval) ∈ γ ⁻¹' {ULift.up true} := huniv ▸ Set.mem_univ _
    exact this
  have h1b : γ 1 = ULift.up false := H.map_one_left (ULift.up true)
  exact Bool.false_ne_true (congrArg ULift.down (h1b.symm.trans h1a))

example :
    let K : AbstractSimplicialComplex (ULift.{u} (Fin 2)) := ⊥
    let L : AbstractSimplicialComplex (ULift.{u} (Fin 2)) := ⊤
    let P : TopPair.{u} := TopPair.of
      (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap (bot_le : K ≤ L),
        AbstractSimplicialComplex.continuous_realizationMap (bot_le : K ≤ L)⟩)
      (AbstractSimplicialComplex.isClosedEmbedding_realizationMap (bot_le : K ≤ L)).isEmbedding
    TopPair.IsTriangulablePair P ∧
      TopPair.HomotopyCat.isPolyhedral (TopPair.HomotopyCat.quotient.obj P) ∧
      BasedTopPair.HomotopyCat.isPolyhedral
        (BasedTopPair.HomotopyCat.quotient.obj ⟨P, K.vertex (ULift.up 0)⟩) := by
  intro K L P
  have hP : TopPair.IsTriangulablePair P :=
    AbstractSimplicialComplex.isTriangulablePair_realization (bot_le : K ≤ L)
  exact ⟨hP, TopPair.HomotopyCat.isPolyhedral_of_isTriangulablePair hP,
    BasedTopPair.HomotopyCat.isPolyhedral_of_isTriangulablePair hP⟩

end

end PaperLib
