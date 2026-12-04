/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex
public import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn

import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# The Classical Homotopy Category of Topological Spaces and Simplicial Mapping Spaces

This module defines the classical (unpointed) homotopy category `TopCat.HomotopyCat` of all
topological spaces and free homotopy classes of continuous maps, together with its cartesian
monoidal structure (`CartesianMonoidalCategory`, `BraidedCategory`), and the simplicial mapping
space `TopCat.mapSSet U V` whose `n`-simplices are continuous maps `|Δ[n]| × U → V`.

## Main declarations

- `TopCat.homotopicRel`: free homotopy of continuous maps as a `HomRel` and `Congruence` on
  `TopCat`.
- `TopCat.HomotopyCat`: the classical homotopy category `Ho(Top)` as
  `CategoryTheory.Quotient TopCat.homotopicRel`.
- `TopCat.HomotopyCat.quotient`: the canonical projection functor `TopCat ⥤ TopCat.HomotopyCat`,
  together with `TopCat.HomotopyCat.quotient_map_eq_iff`.
- `TopCat.HomotopyCat.instCartesianMonoidalCategory`, `TopCat.HomotopyCat.instBraidedCategory`:
  finite products and cartesian monoidal structure on `TopCat.HomotopyCat`.
- `TopCat.mapSSet`: the simplicial mapping space `Map(U, V)` with
  `Map(U, V)_n = Hom(|Δ[n]| × U, V)`, bifunctorial in `U` and `V` (`TopCat.mapSSetPre`,
  `TopCat.mapSSetPost`), and `TopCat.mapSSetEvalTranspose`.
- `TopCat.instKanComplexMapSSet`: `TopCat.mapSSet U V` is a Kan complex for all topological spaces
  `U` and `V`.
- `TopCat.mapSSetPiZeroEquivHomotopyCat`: natural bijection between `π₀ (mapSSet U V)` and
  `HomotopyCat` morphisms `U ⟶ V`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Convexity

namespace TopCat

/-! ### 1. The Classical Homotopy Category `Ho(Top)` -/

section ClassicalHomotopyCat

/-- Free homotopy of continuous maps as a relation on morphisms of `TopCat`. -/
def homotopicRel : HomRel TopCat.{u} :=
  fun _ _ f g ↦ f.hom.Homotopic g.hom

@[simp, grind =]
theorem homotopicRel_iff {X Y : TopCat.{u}} {f g : X ⟶ Y} :
    homotopicRel f g ↔ f.hom.Homotopic g.hom :=
  Iff.rfl

instance instCongruenceHomotopicRel : Congruence homotopicRel.{u} where
  equivalence := ⟨fun f ↦ .refl f.hom, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  comp_left f g g' h := by
    simp only [homotopicRel_iff, TopCat.hom_comp]
    obtain ⟨H⟩ := h
    exact ⟨⟨⟨fun p ↦ H (p.1, f p.2),
      H.continuous.comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))⟩,
      fun x ↦ H.map_zero_left (f x), fun x ↦ H.map_one_left (f x)⟩⟩
  comp_right g h := by
    simp only [homotopicRel_iff, TopCat.hom_comp]
    obtain ⟨H⟩ := h
    exact ⟨⟨⟨fun p ↦ g (H p), g.hom.continuous.comp H.continuous⟩,
      fun x ↦ congrArg g (H.map_zero_left x), fun x ↦ congrArg g (H.map_one_left x)⟩⟩

/-- The classical (unpointed) homotopy category `Ho(Top)` of all topological spaces and free
homotopy classes of continuous maps. -/
@[expose] def HomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient homotopicRel.{u}

namespace HomotopyCat

instance : Category HomotopyCat.{u} :=
  inferInstanceAs (Category (CategoryTheory.Quotient homotopicRel.{u}))

/-- The canonical projection functor `TopCat ⥤ HomotopyCat` sending a space to itself and a
continuous map to its free homotopy class. -/
@[expose] def quotient : TopCat.{u} ⥤ HomotopyCat.{u} :=
  CategoryTheory.Quotient.functor _

instance : quotient.{u}.Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).Full

instance : quotient.{u}.EssSurj :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).EssSurj

/-- Two continuous maps determine the same morphism in `HomotopyCat` if and only if they are
homotopic. -/
@[simp, grind =]
theorem quotient_map_eq_iff {X Y : TopCat.{u}} (f g : X ⟶ Y) :
    quotient.map f = quotient.map g ↔ f.hom.Homotopic g.hom :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

/-- Induction principle on objects of `HomotopyCat`: every object is `quotient.obj X` for a
topological space `X`. -/
@[elab_as_elim]
theorem obj_induction {motive : HomotopyCat.{u} → Prop}
    (h : ∀ X : TopCat.{u}, motive (quotient.obj X)) (A : HomotopyCat.{u}) : motive A := by
  cases A with | mk X => exact h X

/-- Induction principle on morphisms in `HomotopyCat`. -/
@[elab_as_elim]
theorem hom_induction {X Y : TopCat.{u}} {motive : (quotient.obj X ⟶ quotient.obj Y) → Prop}
    (h : ∀ f : X ⟶ Y, motive (quotient.map f)) (α : quotient.obj X ⟶ quotient.obj Y) :
    motive α := by
  obtain ⟨f, rfl⟩ := quotient.map_surjective α
  exact h f

/-- The one-point space is terminal in `HomotopyCat`. -/
@[expose] def isTerminalPUnit : IsTerminal (quotient.obj (TopCat.of PUnit.{u + 1})) :=
  IsTerminal.ofUniqueHom
    (fun A ↦ quotient.map (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩))
    fun A α ↦ by
      induction A using obj_induction with | h X =>
      induction α using hom_induction with | h f =>
      have hf : f = TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ := by
        ext x
      exact congrArg quotient.map hf

/-- Binary product fan in `HomotopyCat` obtained as the image of the topological product. -/
@[expose] def prodBinaryFan (X Y : HomotopyCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := quotient.obj (X.as ⊗ Y.as))
    (quotient.map (CartesianMonoidalCategory.fst X.as Y.as))
    (quotient.map (CartesianMonoidalCategory.snd X.as Y.as))

private lemma homotopic_lift {W X Y : TopCat.{u}} {f₁ f₂ : W ⟶ X} {g₁ g₂ : W ⟶ Y}
    (hf : f₁.hom.Homotopic f₂.hom) (hg : g₁.hom.Homotopic g₂.hom) :
    (CartesianMonoidalCategory.lift f₁ g₁).hom.Homotopic
      (CartesianMonoidalCategory.lift f₂ g₂).hom := by
  obtain ⟨Hf⟩ := hf
  obtain ⟨Hg⟩ := hg
  refine ⟨⟨⟨fun p ↦ (Hf p, Hg p), Hf.continuous.prodMk Hg.continuous⟩, ?_, ?_⟩⟩
  · intro w
    exact Prod.ext (Hf.map_zero_left w) (Hg.map_zero_left w)
  · intro w
    exact Prod.ext (Hf.map_one_left w) (Hg.map_one_left w)

/-- The topological product is a categorical binary product in `HomotopyCat`. -/
@[expose] def prodBinaryFanIsLimit (X Y : HomotopyCat.{u}) : IsLimit (prodBinaryFan X Y) :=
  BinaryFan.isLimitMk
    (fun s ↦
      quotient.map
        (CartesianMonoidalCategory.lift
          (quotient.preimage s.fst) (quotient.preimage s.snd)))
    (fun s ↦ by
      change quotient.map _ ≫ quotient.map (CartesianMonoidalCategory.fst X.as Y.as) = s.fst
      rw [← quotient.map_comp, CartesianMonoidalCategory.lift_fst]
      exact quotient.map_preimage s.fst)
    (fun s ↦ by
      change quotient.map _ ≫ quotient.map (CartesianMonoidalCategory.snd X.as Y.as) = s.snd
      rw [← quotient.map_comp, CartesianMonoidalCategory.lift_snd]
      exact quotient.map_preimage s.snd)
    (fun s m hm₁ hm₂ ↦ by
      obtain ⟨f, rfl⟩ := quotient.map_surjective m
      change quotient.map f = quotient.map _
      have h1 : (f ≫ CartesianMonoidalCategory.fst X.as Y.as).hom.Homotopic
          (quotient.preimage s.fst).hom := by
        rw [← quotient_map_eq_iff, quotient.map_comp]
        exact hm₁.trans (quotient.map_preimage s.fst).symm
      have h2 : (f ≫ CartesianMonoidalCategory.snd X.as Y.as).hom.Homotopic
          (quotient.preimage s.snd).hom := by
        rw [← quotient_map_eq_iff, quotient.map_comp]
        exact hm₂.trans (quotient.map_preimage s.snd).symm
      have hf : f = CartesianMonoidalCategory.lift
          (f ≫ CartesianMonoidalCategory.fst X.as Y.as)
          (f ≫ CartesianMonoidalCategory.snd X.as Y.as) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hf, quotient_map_eq_iff]
      exact homotopic_lift h1 h2)

/-- Cartesian monoidal structure on `HomotopyCat` induced by topological products. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory HomotopyCat.{u} :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩
    (fun X Y ↦ ⟨prodBinaryFan X Y, prodBinaryFanIsLimit X Y⟩)

instance instBraidedCategory : BraidedCategory HomotopyCat.{u} :=
  .ofCartesianMonoidalCategory

@[simp]
theorem tensorObj_quotient (X Y : TopCat.{u}) :
    quotient.obj X ⊗ quotient.obj Y = quotient.obj (X ⊗ Y) :=
  rfl

@[simp]
theorem fst_quotient (X Y : TopCat.{u}) :
    CartesianMonoidalCategory.fst (quotient.obj X) (quotient.obj Y) =
      quotient.map (CartesianMonoidalCategory.fst X Y) :=
  rfl

@[simp]
theorem snd_quotient (X Y : TopCat.{u}) :
    CartesianMonoidalCategory.snd (quotient.obj X) (quotient.obj Y) =
      quotient.map (CartesianMonoidalCategory.snd X Y) :=
  rfl

@[simp]
theorem lift_quotient_map {W X Y : TopCat.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
    CartesianMonoidalCategory.lift (quotient.map f) (quotient.map g) =
      quotient.map (CartesianMonoidalCategory.lift f g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]
    exact (quotient.map_comp (CartesianMonoidalCategory.lift f g) _).symm.trans
      (congrArg quotient.map (CartesianMonoidalCategory.lift_fst f g)) |>.symm
  · rw [CartesianMonoidalCategory.lift_snd]
    exact (quotient.map_comp (CartesianMonoidalCategory.lift f g) _).symm.trans
      (congrArg quotient.map (CartesianMonoidalCategory.lift_snd f g)) |>.symm

@[simp]
theorem tensorHom_quotient_map {X₁ Y₁ X₂ Y₂ : TopCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    quotient.map f ⊗ₘ quotient.map g = quotient.map (f ⊗ₘ g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [tensorHom_fst]
    exact ((quotient.map_comp (f ⊗ₘ g) (CartesianMonoidalCategory.fst Y₁ Y₂)).symm.trans
      ((congrArg quotient.map (tensorHom_fst f g)).trans
        (quotient.map_comp (CartesianMonoidalCategory.fst X₁ X₂) f))).symm
  · rw [tensorHom_snd]
    exact ((quotient.map_comp (f ⊗ₘ g) (CartesianMonoidalCategory.snd Y₁ Y₂)).symm.trans
      ((congrArg quotient.map (tensorHom_snd f g)).trans
        (quotient.map_comp (CartesianMonoidalCategory.snd X₁ X₂) g))).symm

@[simp]
theorem whiskerLeft_quotient_map (X : TopCat.{u}) {Y₁ Y₂ : TopCat.{u}} (f : Y₁ ⟶ Y₂) :
    quotient.obj X ◁ quotient.map f = quotient.map (X ◁ f) := by
  rw [← id_tensorHom, ← quotient.map_id, tensorHom_quotient_map, id_tensorHom]

@[simp]
theorem whiskerRight_quotient_map {X₁ X₂ : TopCat.{u}} (f : X₁ ⟶ X₂) (Y : TopCat.{u}) :
    quotient.map f ▷ quotient.obj Y = quotient.map (f ▷ Y) := by
  rw [← tensorHom_id, ← quotient.map_id, tensorHom_quotient_map, tensorHom_id]

/-- Nontrivial witness: `HomotopyCat` has non-homotopic morphisms (the two constant maps
`PUnit → Bool`). -/
theorem exists_ne_hom_punit_bool :
    ∃ f g : quotient.obj (TopCat.of PUnit.{u + 1}) ⟶ quotient.obj (TopCat.of (ULift.{u} Bool)),
      f ≠ g := by
  refine ⟨quotient.map (TopCat.ofHom ⟨fun _ ↦ ULift.up false, continuous_const⟩),
    quotient.map (TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩), fun h ↦ ?_⟩
  rw [quotient_map_eq_iff] at h
  obtain ⟨H⟩ := h
  let γ : C(unitInterval, ULift.{u} Bool) :=
    ⟨fun t ↦ H (t, PUnit.unit), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hpre : IsClopen (γ ⁻¹' {ULift.up false}) :=
    (isClopen_discrete {ULift.up false}).preimage γ.continuous
  have h0 : (0 : unitInterval) ∈ γ ⁻¹' {ULift.up false} := H.map_zero_left PUnit.unit
  have huniv : γ ⁻¹' {ULift.up false} = Set.univ :=
    isClopen_iff.1 hpre |>.resolve_left (Set.Nonempty.ne_empty ⟨0, h0⟩)
  have h1 : γ 1 = ULift.up false := by
    have : (1 : unitInterval) ∈ γ ⁻¹' {ULift.up false} := huniv ▸ Set.mem_univ _
    exact this
  have h1' : γ 1 = ULift.up true := H.map_one_left PUnit.unit
  exact Bool.false_ne_true (congrArg ULift.down (h1.symm.trans h1'))

end HomotopyCat

end ClassicalHomotopyCat

/-! ### 2. The Simplicial Mapping Space `Map(U, V)` -/

section SimplicialMappingSpace

/-- The simplicial mapping space `Map(U, V)` between topological spaces `U` and `V`, with
`n`-simplices `Map(U, V)_n = Hom(|Δ[n]| × U, V)`. -/
@[expose] def mapSSet (U V : TopCat.{u}) : SSet.{u} where
  obj n := (|SSet.stdSimplex.{u}.obj n.unop| ⊗ U) ⟶ V
  map f := TypeCat.ofHom fun g ↦ (SSet.toTop.map (SSet.stdSimplex.map f.unop) ▷ U) ≫ g
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro g
    change (SSet.toTop.map (SSet.stdSimplex.map (𝟙 n.unop)) ▷ U) ≫ g = g
    have hid : SSet.stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ := SSet.stdSimplex.map_id n.unop
    rw [hid, CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]
  map_comp f₁ f₂ := by
    apply ConcreteCategory.hom_ext
    intro g
    change (SSet.toTop.map (SSet.stdSimplex.map (f₂.unop ≫ f₁.unop)) ▷ U) ≫ g =
      (SSet.toTop.map (SSet.stdSimplex.map f₂.unop) ▷ U) ≫
        (SSet.toTop.map (SSet.stdSimplex.map f₁.unop) ▷ U) ≫ g
    rw [SSet.stdSimplex.map_comp, Functor.map_comp, comp_whiskerRight, Category.assoc]

/-- The `n`-simplices of `mapSSet U V` are morphisms `|Δ[n]| ⊗ U ⟶ V`. -/
theorem mapSSet_obj (U V : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (mapSSet U V).obj n = ((|SSet.stdSimplex.{u}.obj n.unop| ⊗ U) ⟶ V) :=
  rfl

/-- Canonical equivalence viewing an `n`-simplex of `mapSSet U V` as a `TopCat` morphism
`|Δ[n]| ⊗ U ⟶ V`. -/
@[expose] def mapSSetToHom (U V : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (mapSSet U V).obj n ≃ ((|SSet.stdSimplex.{u}.obj n.unop| ⊗ U) ⟶ V) :=
  Equiv.refl _

@[simp, grind =]
theorem mapSSet_map_apply {U V : TopCat.{u}} {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (g : (mapSSet U V).obj m) :
    mapSSetToHom U V n ((mapSSet U V).map f g) =
      (SSet.toTop.map (SSet.stdSimplex.map f.unop) ▷ U) ≫ mapSSetToHom U V m g :=
  rfl

/-- Equivalence identifying `n`-simplices of `mapSSet U V` with continuous maps
`StdSimplex ℝ (Fin (n + 1)) × U → V`. -/
@[expose] def mapSSetObjEquiv (U V : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (mapSSet U V).obj n ≃ C(StdSimplex ℝ (Fin (n.unop.len + 1)) × U, V) where
  toFun g := (mapSSetToHom U V n g).hom.comp
    (ContinuousMap.prodMap ⟨n.unop.toTopHomeo.symm, n.unop.toTopHomeo.symm.continuous⟩ (.id U))
  invFun f := (mapSSetToHom U V n).symm <| TopCat.ofHom (f.comp
    (ContinuousMap.prodMap ⟨n.unop.toTopHomeo, n.unop.toTopHomeo.continuous⟩ (.id U)))
  left_inv g := by
    apply (mapSSetToHom U V n).injective
    ext ⟨s, u⟩
    change (mapSSetToHom U V n g) (n.unop.toTopHomeo.symm (n.unop.toTopHomeo s), u) =
      (mapSSetToHom U V n g) (s, u)
    rw [Homeomorph.symm_apply_apply]
  right_inv f := by
    ext ⟨s, u⟩
    change f (n.unop.toTopHomeo (n.unop.toTopHomeo.symm s), u) = f (s, u)
    rw [Homeomorph.apply_symm_apply]

@[simp, grind =]
theorem mapSSetObjEquiv_apply {U V : TopCat.{u}} {n : SimplexCategoryᵒᵖ}
    (g : (mapSSet U V).obj n) (s : StdSimplex ℝ (Fin (n.unop.len + 1))) (u : U) :
    mapSSetObjEquiv U V n g (s, u) = (mapSSetToHom U V n g) (n.unop.toTopHomeo.symm s, u) :=
  rfl

@[simp, grind =]
theorem mapSSetObjEquiv_symm_apply {U V : TopCat.{u}} {n : SimplexCategoryᵒᵖ}
    (f : C(StdSimplex ℝ (Fin (n.unop.len + 1)) × U, V))
    (s : |SSet.stdSimplex.{u}.obj n.unop|) (u : U) :
    mapSSetToHom U V n ((mapSSetObjEquiv U V n).symm f) (s, u) = f (n.unop.toTopHomeo s, u) :=
  rfl

theorem mapSSetObjEquiv_map_apply {U V : TopCat.{u}} {m n : SimplexCategory} (f : m ⟶ n)
    (g : (mapSSet U V).obj (op n)) (s : StdSimplex ℝ (Fin (m.len + 1))) (u : U) :
    mapSSetObjEquiv U V (op m) ((mapSSet U V).map f.op g) (s, u) =
      mapSSetObjEquiv U V (op n) g (StdSimplex.map f s, u) := by
  simp only [mapSSetObjEquiv_apply]
  change (mapSSetToHom U V (op n) g)
      (SSet.toTop.map (SSet.stdSimplex.map f) (m.toTopHomeo.symm s), u) =
    (mapSSetToHom U V (op n) g) (n.toTopHomeo.symm (StdSimplex.map f s), u)
  rw [SimplexCategory.toTopHomeo_symm_naturality_apply]

theorem mapSSetObjEquiv_δ_apply {U V : TopCat.{u}} {n : ℕ}
    (g : (mapSSet U V) _⦋n + 1⦌) (i : Fin (n + 2))
    (s : StdSimplex ℝ (Fin (n + 1))) (u : U) :
    mapSSetObjEquiv U V (op ⦋n⦌) ((mapSSet U V).δ i g) (s, u) =
      mapSSetObjEquiv U V (op ⦋n + 1⦌) g (StdSimplex.map i.succAbove s, u) :=
  mapSSetObjEquiv_map_apply (SimplexCategory.δ i) g s u

/-- Equivalence identifying vertices of `mapSSet U V` with morphisms `U ⟶ V` in `TopCat`. -/
@[expose] def mapSSetObj₀Equiv (U V : TopCat.{u}) : (mapSSet U V) _⦋0⦌ ≃ (U ⟶ V) where
  toFun g := TopCat.ofHom
    ⟨fun u ↦ (mapSSetToHom U V (op ⦋0⦌) g) (default, u),
      (mapSSetToHom U V (op ⦋0⦌) g).hom.continuous.comp (continuous_const.prodMk continuous_id)⟩
  invFun f := (mapSSetToHom U V (op ⦋0⦌)).symm (CartesianMonoidalCategory.snd |Δ[0]| U ≫ f)
  left_inv g := by
    apply (mapSSetToHom U V (op ⦋0⦌)).injective
    ext ⟨s, u⟩
    change (mapSSetToHom U V (op ⦋0⦌) g) (default, u) = (mapSSetToHom U V (op ⦋0⦌) g) (s, u)
    rw [Subsingleton.elim default s]
  right_inv f := by
    ext u
    rfl

@[simp, grind =]
theorem mapSSetObj₀Equiv_apply {U V : TopCat.{u}} (g : (mapSSet U V) _⦋0⦌) (u : U) :
    mapSSetObj₀Equiv U V g u = (mapSSetToHom U V (op ⦋0⦌) g) (default, u) :=
  rfl

@[simp, grind =]
theorem mapSSetObj₀Equiv_symm_apply {U V : TopCat.{u}} (f : U ⟶ V)
    (s : |(Δ[0] : SSet.{u})|) (u : U) :
    mapSSetToHom U V (op ⦋0⦌) ((mapSSetObj₀Equiv U V).symm f) (s, u) = f u :=
  rfl

/-- Contravariant functoriality of `mapSSet` in the first variable (precomposition). -/
@[expose] def mapSSetPre {U₁ U₂ : TopCat.{u}} (h : U₁ ⟶ U₂) (V : TopCat.{u}) :
    mapSSet U₂ V ⟶ mapSSet U₁ V where
  app n := TypeCat.ofHom fun g ↦
    (mapSSetToHom U₁ V n).symm ((|SSet.stdSimplex.{u}.obj n.unop| ◁ h) ≫ mapSSetToHom U₂ V n g)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro g
    apply (mapSSetToHom _ _ _).injective
    ext ⟨s, u⟩
    rfl

@[simp, grind =]
theorem mapSSetPre_app_apply {U₁ U₂ V : TopCat.{u}} (h : U₁ ⟶ U₂)
    (n : SimplexCategoryᵒᵖ) (g : (mapSSet U₂ V).obj n) :
    mapSSetToHom U₁ V n ((mapSSetPre h V).app n g) =
      (|SSet.stdSimplex.{u}.obj n.unop| ◁ h) ≫ mapSSetToHom U₂ V n g :=
  rfl

@[simp]
theorem mapSSetPre_id (U V : TopCat.{u}) : mapSSetPre (𝟙 U) V = 𝟙 (mapSSet U V) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply (mapSSetToHom U V n).injective
  ext ⟨s, u⟩
  rfl

@[simp]
theorem mapSSetPre_comp {U₁ U₂ U₃ V : TopCat.{u}} (h₁ : U₁ ⟶ U₂) (h₂ : U₂ ⟶ U₃) :
    mapSSetPre (h₁ ≫ h₂) V = mapSSetPre h₂ V ≫ mapSSetPre h₁ V := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply (mapSSetToHom U₁ V n).injective
  ext ⟨s, u⟩
  rfl

/-- Covariant functoriality of `mapSSet` in the second variable (postcomposition). -/
@[expose] def mapSSetPost (U : TopCat.{u}) {V₁ V₂ : TopCat.{u}} (k : V₁ ⟶ V₂) :
    mapSSet U V₁ ⟶ mapSSet U V₂ where
  app n := TypeCat.ofHom fun g ↦
    (mapSSetToHom U V₂ n).symm (mapSSetToHom U V₁ n g ≫ k)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro g
    apply (mapSSetToHom _ _ _).injective
    ext ⟨s, u⟩
    rfl

@[simp, grind =]
theorem mapSSetPost_app_apply {U V₁ V₂ : TopCat.{u}} (k : V₁ ⟶ V₂)
    (n : SimplexCategoryᵒᵖ) (g : (mapSSet U V₁).obj n) :
    mapSSetToHom U V₂ n ((mapSSetPost U k).app n g) = mapSSetToHom U V₁ n g ≫ k :=
  rfl

@[simp]
theorem mapSSetPost_id (U V : TopCat.{u}) : mapSSetPost U (𝟙 V) = 𝟙 (mapSSet U V) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply (mapSSetToHom U V n).injective
  ext ⟨s, u⟩
  rfl

@[simp]
theorem mapSSetPost_comp {U V₁ V₂ V₃ : TopCat.{u}} (k₁ : V₁ ⟶ V₂) (k₂ : V₂ ⟶ V₃) :
    mapSSetPost U (k₁ ≫ k₂) = mapSSetPost U k₁ ≫ mapSSetPost U k₂ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply (mapSSetToHom U V₃ n).injective
  ext ⟨s, u⟩
  rfl

/-- Given a morphism `ε : E ⊗ T ⟶ Y`, the induced simplicial map
`ε ∘ (- × id_T) : Map(X, E) ⟶ Map(X ⊗ T, Y)`. -/
@[expose] def mapSSetEvalTranspose {X T E Y : TopCat.{u}} (ε : E ⊗ T ⟶ Y) :
    mapSSet X E ⟶ mapSSet (X ⊗ T) Y where
  app n := TypeCat.ofHom fun g ↦
    (mapSSetToHom (X ⊗ T) Y n).symm <|
      (α_ |SSet.stdSimplex.{u}.obj n.unop| X T).inv ≫ (mapSSetToHom X E n g ▷ T) ≫ ε
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro g
    apply (mapSSetToHom _ _ _).injective
    ext ⟨s, x, t⟩
    rfl

@[simp, grind =]
theorem mapSSetEvalTranspose_app_apply {X T E Y : TopCat.{u}} (ε : E ⊗ T ⟶ Y)
    (n : SimplexCategoryᵒᵖ) (g : (mapSSet X E).obj n)
    (s : |SSet.stdSimplex.{u}.obj n.unop|) (x : X) (t : T) :
    mapSSetToHom (X ⊗ T) Y n ((mapSSetEvalTranspose ε).app n g) (s, (x, t)) =
      ε (mapSSetToHom X E n g (s, x), t) :=
  rfl

/-- Naturality of `mapSSetEvalTranspose` in `X`. -/
theorem mapSSetEvalTranspose_naturality_left {X₁ X₂ T E Y : TopCat.{u}}
    (h : X₁ ⟶ X₂) (ε : E ⊗ T ⟶ Y) :
    mapSSetPre h E ≫ mapSSetEvalTranspose ε =
      mapSSetEvalTranspose ε ≫ mapSSetPre (h ▷ T) Y := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply (mapSSetToHom (X₁ ⊗ T) Y n).injective
  ext ⟨s, x, t⟩
  rfl

/-- Naturality of `mapSSetEvalTranspose` in `Y` along a morphism `k : E ⟶ E'` compatible with
evaluation maps `ε : E ⊗ T ⟶ Y` and `ε' : E' ⊗ T ⟶ Y'`. -/
theorem mapSSetEvalTranspose_naturality_right {X T E E' Y Y' : TopCat.{u}}
    (ε : E ⊗ T ⟶ Y) (ε' : E' ⊗ T ⟶ Y') (k : E ⟶ E') (θ : Y ⟶ Y')
    (hcomm : (k ▷ T) ≫ ε' = ε ≫ θ) :
    mapSSetPost X k ≫ mapSSetEvalTranspose ε' =
      mapSSetEvalTranspose ε ≫ mapSSetPost (X ⊗ T) θ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply (mapSSetToHom (X ⊗ T) Y' n).injective
  ext ⟨s, x, t⟩
  change ε' (k (mapSSetToHom X E n g (s, x)), t) = θ (ε (mapSSetToHom X E n g (s, x), t))
  exact ConcreteCategory.congr_hom hcomm (mapSSetToHom X E n g (s, x), t)

/-- Auxiliary horn gluing for products with an arbitrary topological space `U`: a compatible family
of continuous maps `StdSimplex ℝ (Fin (n + 1)) × U → V` on the facets of the `i`-th horn of
`Δ^{n+1}` extends to a continuous map on `StdSimplex ℝ (Fin (n + 2)) × U`. -/
private lemma exists_continuousMap_prod_comp_map_succAbove {n : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] (i : Fin (n + 2))
    (g : ∀ j : Fin (n + 2), j ≠ i → C(StdSimplex ℝ (Fin (n + 1)) × U, V))
    (hg : ∀ j hj k hk (y z : StdSimplex ℝ (Fin (n + 1))) (u : U),
      y.map j.succAbove = z.map k.succAbove → g j hj (y, u) = g k hk (z, u)) :
    ∃ F : C(StdSimplex ℝ (Fin (n + 2)) × U, V),
      ∀ j hj (y : StdSimplex ℝ (Fin (n + 1))) (u : U),
        F (y.map j.succAbove, u) = g j hj (y, u) := by
  classical
  let ι : Type := { j : Fin (n + 2) // j ≠ i }
  let π : (Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) → StdSimplex.horn i := fun p ↦
    ⟨p.2.map p.1.1.succAbove,
      StdSimplex.mem_horn_iff.2 ⟨p.1.1, p.1.2, StdSimplex.weights_map_succAbove_self _ _⟩⟩
  have hπ_cont : Continuous π := by
    rw [continuous_sigma_iff]
    intro j
    exact Continuous.subtype_mk (StdSimplex.continuous_map (R := ℝ) j.1.succAbove) _
  have hπ_surj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    obtain ⟨j, hj, hxj⟩ := StdSimplex.mem_horn_iff.1 hx
    obtain ⟨y, rfl⟩ := (StdSimplex.mem_range_map_succAbove_iff j x).2 hxj
    exact ⟨⟨⟨j, hj⟩, y⟩, rfl⟩
  have hπ_proper : IsProperMap π := hπ_cont.isProperMap
  let πU : C((Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) × U, (StdSimplex.horn i) × U) :=
    ⟨Prod.map π id, hπ_cont.prodMap continuous_id⟩
  have hπU_closed : IsClosedMap πU := hπ_proper.universally_closed U
  have hπU_surj : Function.Surjective πU := hπ_surj.prodMap Function.surjective_id
  have hπU_quot : Topology.IsQuotientMap πU := hπU_closed.isQuotientMap πU.continuous hπU_surj
  let Gfun : (Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) × U → V :=
    fun q ↦ g q.1.1.1 q.1.1.2 (q.1.2, q.2)
  have hGfun_cont : Continuous Gfun := by
    let e : (Σ _ : ι, StdSimplex ℝ (Fin (n + 1)) × U) ≃ₜ
        (Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) × U :=
      { toFun := fun p ↦ (⟨p.1, p.2.1⟩, p.2.2)
        invFun := fun q ↦ ⟨q.1.1, (q.1.2, q.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_sigma fun j ↦
          ((continuous_sigmaMk (σ := fun _ : ι ↦ StdSimplex ℝ (Fin (n + 1))) (i := j)).comp
            continuous_fst).prodMk continuous_snd
        continuous_invFun := by
          rw [continuous_iff_continuousAt]
          intro ⟨⟨j, y⟩, u⟩
          let W : Set ((Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) × U) :=
            Set.range (fun z : StdSimplex ℝ (Fin (n + 1)) ↦ (⟨j, z⟩ : Σ _ : ι, _)) ×ˢ Set.univ
          have hW_open : IsOpen W :=
            (isOpen_sigma_iff.2 fun k ↦ by
              by_cases hk : k = j
              · subst hk
                convert isOpen_univ
                ext z; simp
              · convert isOpen_empty
                ext z; simp [Ne.symm hk]).prod isOpen_univ
          have hW_mem : ((⟨j, y⟩ : Σ _ : ι, _), u) ∈ W := ⟨⟨y, rfl⟩, Set.mem_univ u⟩
          have hcontOn : ContinuousOn
              (fun q : (Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) × U ↦
                (⟨q.1.1, (q.1.2, q.2)⟩ : Σ _ : ι, StdSimplex ℝ (Fin (n + 1)) × U)) W := by
            let e_j : (Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) → StdSimplex ℝ (Fin (n + 1)) :=
              fun p ↦ p.2
            have hej_cont : Continuous e_j := continuous_sigma_iff.2 fun _ ↦ continuous_id
            refine ContinuousOn.congr
              (f := fun q ↦
                (⟨j, (e_j q.1, q.2)⟩ : Σ _ : ι, StdSimplex ℝ (Fin (n + 1)) × U))
              (continuous_sigmaMk.comp ((hej_cont.comp continuous_fst).prodMk continuous_snd)
                |>.continuousOn) ?_
            rintro ⟨⟨k, z⟩, v⟩ ⟨⟨z', hz'⟩, _⟩
            cases hz'
            rfl
          exact hcontOn.continuousAt (hW_open.mem_nhds hW_mem) }
    have hcomp : Continuous (Gfun ∘ e) := continuous_sigma fun j ↦ (g j.1 j.2).continuous
    simpa [Function.comp_def] using hcomp.comp e.symm.continuous
  let G : C((Σ _ : ι, StdSimplex ℝ (Fin (n + 1))) × U, V) := ⟨Gfun, hGfun_cont⟩
  have hG : Function.FactorsThrough G πU := by
    rintro ⟨⟨j, y⟩, u⟩ ⟨⟨k, z⟩, v⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    dsimp only [id_eq] at h2
    subst h2
    exact hg j.1 j.2 k.1 k.2 y z u (congrArg Subtype.val h1)
  let F : C(StdSimplex ℝ (Fin (n + 2)) × U, V) :=
    (hπU_quot.lift G hG).comp ((StdSimplex.hornRetraction i).prodMap (.id U))
  refine ⟨F, fun j hj y u ↦ ?_⟩
  have hret : StdSimplex.hornRetraction i (y.map j.succAbove) = π ⟨⟨j, hj⟩, y⟩ :=
    StdSimplex.hornRetraction_apply_coe i (π ⟨⟨j, hj⟩, y⟩)
  change (hπU_quot.lift G hG) (StdSimplex.hornRetraction i (y.map j.succAbove), u) = g j hj (y, u)
  rw [hret]
  exact DFunLike.congr_fun (hπU_quot.lift_comp G hG) (⟨⟨j, hj⟩, y⟩, u)

/-- The simplicial mapping space `mapSSet U V` is a Kan complex for all topological spaces `U`
and `V`. -/
instance instKanComplexMapSSet (U V : TopCat.{u}) : (mapSSet U V).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let g : ∀ j : Fin (n + 2), j ≠ i → C(StdSimplex ℝ (Fin (n + 1)) × U, V) :=
    fun j hj ↦ mapSSetObjEquiv U V (op ⦋n⦌) (SSet.yonedaEquiv (f j hj))
  have key : ∀ j hj k hk (y z : StdSimplex ℝ (Fin (n + 1))) (u : U), j < k →
      y.map j.succAbove = z.map k.succAbove → g j hj (y, u) = g k hk (z, u) := by
    intro j hj k hk y z u hjk h
    obtain _ | n := n
    · have := Fin.lt_def.1 hjk
      have := Fin.val_ne_of_ne hj
      have := Fin.val_ne_of_ne hk
      omega
    obtain ⟨w, rfl, rfl⟩ := StdSimplex.exists_map_succAbove_of_map_succAbove_eq hjk h
    have hcomp := congrArg (fun φ ↦ mapSSetObjEquiv U V (op ⦋n⦌) (SSet.yonedaEquiv φ) (w, u))
      (hf.δ_pred_comp j k hj hk hjk)
    simp only [g, SSet.stdSimplex.yonedaEquiv_δ_comp, mapSSetObjEquiv_δ_apply] at hcomp ⊢
    exact hcomp
  have hg : ∀ j hj k hk (y z : StdSimplex ℝ (Fin (n + 1))) (u : U),
      y.map j.succAbove = z.map k.succAbove → g j hj (y, u) = g k hk (z, u) := by
    intro j hj k hk y z u h
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact key j hj k hk y z u hjk h
    · rw [StdSimplex.map_injective Fin.succAbove_right_injective h]
    · exact (key k hk j hj z y u hjk h.symm).symm
  obtain ⟨F, hF⟩ := exists_continuousMap_prod_comp_map_succAbove i g hg
  refine ⟨SSet.yonedaEquiv.symm ((mapSSetObjEquiv U V (op ⦋n + 1⦌)).symm F), fun j hj ↦ ?_⟩
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  apply (mapSSetObjEquiv U V (op ⦋n⦌)).injective
  ext ⟨y, u⟩
  simp only [mapSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  exact hF j hj y u

/-- Two vertices of `mapSSet U V` lie in the same connected component if and only if their
corresponding continuous maps `U ⟶ V` are homotopic. -/
theorem mapSSet_π₀_mk_eq_iff {U V : TopCat.{u}} (f g : U ⟶ V) :
    SSet.π₀.mk ((mapSSetObj₀Equiv U V).symm f) = SSet.π₀.mk ((mapSSetObj₀Equiv U V).symm g) ↔
      f.hom.Homotopic g.hom := by
  rw [SSet.π₀.mk_eq_mk_iff_nonempty_edge]
  constructor
  · rintro ⟨e⟩
    let Hfun : C(unitInterval × U, V) :=
      (mapSSetObjEquiv U V (op ⦋1⦌) e.edge).comp
        (ContinuousMap.prodMap
          ⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩ (.id U))
    refine ⟨⟨Hfun, ?_, ?_⟩⟩
    · intro u
      have hsrc := congrArg (fun v ↦ mapSSetObj₀Equiv U V v u) e.src_eq
      change mapSSetObjEquiv U V (op ⦋1⦌) e.edge (StdSimplex.homeomorphI.symm 0, u) = f u
      have h0 : StdSimplex.homeomorphI.symm (0 : unitInterval) =
          StdSimplex.map (1 : Fin 2).succAbove (default : StdSimplex ℝ (Fin 1)) := by
        apply StdSimplex.homeomorphI.injective
        rw [Homeomorph.apply_symm_apply, StdSimplex.homeomorphI_map_succAbove_one]
      rw [h0, ← mapSSetObjEquiv_δ_apply]
      have hsub : ⦋0⦌.toTopHomeo.symm (default : StdSimplex ℝ (Fin 1)) = default :=
        Subsingleton.elim _ _
      rw [mapSSetObjEquiv_apply, hsub]
      exact hsrc
    · intro u
      have htgt := congrArg (fun v ↦ mapSSetObj₀Equiv U V v u) e.tgt_eq
      change mapSSetObjEquiv U V (op ⦋1⦌) e.edge (StdSimplex.homeomorphI.symm 1, u) = g u
      have h1 : StdSimplex.homeomorphI.symm (1 : unitInterval) =
          StdSimplex.map (0 : Fin 2).succAbove (default : StdSimplex ℝ (Fin 1)) := by
        apply StdSimplex.homeomorphI.injective
        rw [Homeomorph.apply_symm_apply, StdSimplex.homeomorphI_map_succAbove_zero]
      rw [h1, ← mapSSetObjEquiv_δ_apply]
      have hsub : ⦋0⦌.toTopHomeo.symm (default : StdSimplex ℝ (Fin 1)) = default :=
        Subsingleton.elim _ _
      rw [mapSSetObjEquiv_apply, hsub]
      exact htgt
  · rintro ⟨H⟩
    let σ : (mapSSet U V) _⦋1⦌ :=
      (mapSSetObjEquiv U V (op ⦋1⦌)).symm
        (H.toContinuousMap.comp
          (ContinuousMap.prodMap
            ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ (.id U)))
    refine ⟨SSet.Edge.mk σ ?_ ?_⟩
    · apply (mapSSetObj₀Equiv U V).injective
      ext u
      have h0 : mapSSetObj₀Equiv U V ((mapSSet U V).δ 1 σ) u =
          mapSSetObjEquiv U V (op ⦋0⦌) ((mapSSet U V).δ 1 σ) (default, u) := by
        simp only [mapSSetObj₀Equiv_apply, mapSSetObjEquiv_apply]
        congr 2
      rw [h0, mapSSetObjEquiv_δ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change H (StdSimplex.homeomorphI (StdSimplex.map (1 : Fin 2).succAbove default), u) = f u
      rw [StdSimplex.homeomorphI_map_succAbove_one]
      exact H.map_zero_left u
    · apply (mapSSetObj₀Equiv U V).injective
      ext u
      have h1 : mapSSetObj₀Equiv U V ((mapSSet U V).δ 0 σ) u =
          mapSSetObjEquiv U V (op ⦋0⦌) ((mapSSet U V).δ 0 σ) (default, u) := by
        simp only [mapSSetObj₀Equiv_apply, mapSSetObjEquiv_apply]
        congr 2
      rw [h1, mapSSetObjEquiv_δ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change H (StdSimplex.homeomorphI (StdSimplex.map (0 : Fin 2).succAbove default), u) = g u
      rw [StdSimplex.homeomorphI_map_succAbove_zero]
      exact H.map_one_left u

/-- Canonical bijection identifying the connected components `π₀ (mapSSet U V)` with the morphisms
`U ⟶ V` in `TopCat.HomotopyCat`. -/
@[expose] def mapSSetPiZeroEquivHomotopyCat (U V : TopCat.{u}) :
    SSet.π₀ (mapSSet U V) ≃ (HomotopyCat.quotient.obj U ⟶ HomotopyCat.quotient.obj V) where
  toFun := SSet.π₀.lift
    (fun v ↦ HomotopyCat.quotient.map (mapSSetObj₀Equiv U V v))
    (fun v₁ v₂ e ↦ by
      rw [HomotopyCat.quotient_map_eq_iff, ← mapSSet_π₀_mk_eq_iff]
      simpa using SSet.π₀.sound e)
  invFun := fun α ↦ SSet.π₀.mk ((mapSSetObj₀Equiv U V).symm (HomotopyCat.quotient.preimage α))
  left_inv c := by
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨f, rfl⟩ := (mapSSetObj₀Equiv U V).symm.surjective v
    have hpre : HomotopyCat.quotient.map (HomotopyCat.quotient.preimage
        (HomotopyCat.quotient.map (mapSSetObj₀Equiv U V ((mapSSetObj₀Equiv U V).symm f)))) =
        HomotopyCat.quotient.map f := by
      rw [Functor.map_preimage, Equiv.apply_symm_apply]
    exact (mapSSet_π₀_mk_eq_iff _ _).2 ((HomotopyCat.quotient_map_eq_iff _ _).1 hpre)
  right_inv α := by
    induction α using HomotopyCat.hom_induction with | h f =>
    change HomotopyCat.quotient.map
        (mapSSetObj₀Equiv U V ((mapSSetObj₀Equiv U V).symm
          (HomotopyCat.quotient.preimage (HomotopyCat.quotient.map f)))) =
      HomotopyCat.quotient.map f
    rw [Equiv.apply_symm_apply, Functor.map_preimage]

@[simp, grind =]
theorem mapSSetPiZeroEquivHomotopyCat_mk {U V : TopCat.{u}} (f : U ⟶ V) :
    mapSSetPiZeroEquivHomotopyCat U V (SSet.π₀.mk ((mapSSetObj₀Equiv U V).symm f)) =
      HomotopyCat.quotient.map f := by
  change HomotopyCat.quotient.map
      (mapSSetObj₀Equiv U V ((mapSSetObj₀Equiv U V).symm f)) =
    HomotopyCat.quotient.map f
  rw [Equiv.apply_symm_apply]

@[simp, grind =]
theorem mapSSetPiZeroEquivHomotopyCat_symm_quotient_map {U V : TopCat.{u}} (f : U ⟶ V) :
    (mapSSetPiZeroEquivHomotopyCat U V).symm (HomotopyCat.quotient.map f) =
      SSet.π₀.mk ((mapSSetObj₀Equiv U V).symm f) := by
  apply (mapSSetPiZeroEquivHomotopyCat U V).injective
  rw [Equiv.apply_symm_apply, mapSSetPiZeroEquivHomotopyCat_mk]

/-- `mapSSetPiZeroEquivHomotopyCat` intertwines `SSet.mapπ₀ (mapSSetPre h V)` with precomposition
in `HomotopyCat`. -/
theorem mapSSetPiZeroEquivHomotopyCat_mapπ₀_pre {U₁ U₂ V : TopCat.{u}} (h : U₁ ⟶ U₂)
    (c : SSet.π₀ (mapSSet U₂ V)) :
    mapSSetPiZeroEquivHomotopyCat U₁ V (SSet.mapπ₀ (mapSSetPre h V) c) =
      HomotopyCat.quotient.map h ≫ mapSSetPiZeroEquivHomotopyCat U₂ V c := by
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨f, rfl⟩ := (mapSSetObj₀Equiv U₂ V).symm.surjective v
  rw [SSet.mapπ₀_mk, mapSSetPiZeroEquivHomotopyCat_mk, ← HomotopyCat.quotient.map_comp]
  have hv : (mapSSetPre h V).app (op ⦋0⦌) ((mapSSetObj₀Equiv U₂ V).symm f) =
      (mapSSetObj₀Equiv U₁ V).symm (h ≫ f) := by
    apply (mapSSetToHom U₁ V (op ⦋0⦌)).injective
    ext ⟨s, u⟩; rfl
  rw [hv, mapSSetPiZeroEquivHomotopyCat_mk]

/-- `mapSSetPiZeroEquivHomotopyCat` intertwines `SSet.mapπ₀ (mapSSetPost U k)` with postcomposition
in `HomotopyCat`. -/
theorem mapSSetPiZeroEquivHomotopyCat_mapπ₀_post {U V₁ V₂ : TopCat.{u}} (k : V₁ ⟶ V₂)
    (c : SSet.π₀ (mapSSet U V₁)) :
    mapSSetPiZeroEquivHomotopyCat U V₂ (SSet.mapπ₀ (mapSSetPost U k) c) =
      mapSSetPiZeroEquivHomotopyCat U V₁ c ≫ HomotopyCat.quotient.map k := by
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨f, rfl⟩ := (mapSSetObj₀Equiv U V₁).symm.surjective v
  rw [SSet.mapπ₀_mk, mapSSetPiZeroEquivHomotopyCat_mk, ← HomotopyCat.quotient.map_comp]
  have hv : (mapSSetPost U k).app (op ⦋0⦌) ((mapSSetObj₀Equiv U V₁).symm f) =
      (mapSSetObj₀Equiv U V₂).symm (f ≫ k) := by
    apply (mapSSetToHom U V₂ (op ⦋0⦌)).injective
    ext ⟨s, u⟩; rfl
  rw [hv, mapSSetPiZeroEquivHomotopyCat_mk]

/-- `mapSSetPiZeroEquivHomotopyCat` intertwines `SSet.mapπ₀ (mapSSetEvalTranspose ε)` with
evaluation transpose `(- ▷ T) ≫ ε` in `HomotopyCat`. -/
theorem mapSSetPiZeroEquivHomotopyCat_mapπ₀_evalTranspose {X T E Y : TopCat.{u}}
    (ε : E ⊗ T ⟶ Y) (c : SSet.π₀ (mapSSet X E)) :
    mapSSetPiZeroEquivHomotopyCat (X ⊗ T) Y (SSet.mapπ₀ (mapSSetEvalTranspose ε) c) =
      (mapSSetPiZeroEquivHomotopyCat X E c ▷ HomotopyCat.quotient.obj T) ≫
        HomotopyCat.quotient.map ε := by
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨f, rfl⟩ := (mapSSetObj₀Equiv X E).symm.surjective v
  rw [SSet.mapπ₀_mk, mapSSetPiZeroEquivHomotopyCat_mk, HomotopyCat.whiskerRight_quotient_map]
  have hv : (mapSSetEvalTranspose ε).app (op ⦋0⦌) ((mapSSetObj₀Equiv X E).symm f) =
      (mapSSetObj₀Equiv (X ⊗ T) Y).symm ((f ▷ T) ≫ ε) := by
    apply (mapSSetToHom (X ⊗ T) Y (op ⦋0⦌)).injective
    ext ⟨s, x, t⟩; rfl
  rw [hv, mapSSetPiZeroEquivHomotopyCat_mk]
  exact HomotopyCat.quotient.map_comp (f ▷ T) ε

end SimplicialMappingSpace

end TopCat
