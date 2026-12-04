module

public import PaperLib.AlgebraicTopology.SimplicialCategory.Homotopy.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core

import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn

/-!
# Locally Kan Simplicial Categories

This module introduces locally Kan (Bergner-fibrant) simplicially enriched categories
(`CategoryTheory.SimplicialCategory.IsLocallyKan`), proves that elementary simplicial homotopy is
symmetric and transitive in any locally Kan simplicial category (`Homotopy.symm`, `Homotopy.trans`,
`homotopySetoid`), equips `DiscreteEnriched C`, full subcategories of locally Kan simplicial
categories, Kan complexes in `SSet.{v}`, and `TopCat.{u}` (with `TopCat.Simplicial`) with
`IsLocallyKan` instances, and records nontrivial positive and negative witnesses including
`not_isLocallyKan_sset`.

## Main declarations

* `CategoryTheory.SimplicialCategory.IsLocallyKan`,
  `CategoryTheory.SimplicialCategory.isLocallyKan_iff`: simplicially enriched categories whose
  mapping simplicial sets are Kan complexes.
* `CategoryTheory.SimplicialCategory.Homotopy.symm`,
  `CategoryTheory.SimplicialCategory.Homotopy.nonempty_symm`,
  `CategoryTheory.SimplicialCategory.Homotopy.trans`,
  `CategoryTheory.SimplicialCategory.Homotopy.nonempty_trans`,
  `CategoryTheory.SimplicialCategory.homotopySetoid`: symmetry, transitivity, and equivalence
  relation structure for elementary simplicial homotopies in locally Kan simplicial categories.
* `TopCat.Simplicial.instIsLocallyKan`: scoped `IsLocallyKan TopCat.{u}` instance under the
  standard-simplex enrichment `TopCat.Simplicial`.
* `CategoryTheory.SimplicialCategory.isLocallyKan_discreteEnriched_bool`,
  `CategoryTheory.SimplicialCategory.nonempty_homotopy_const_stdSimplex_one_and_not_symm`,
  `CategoryTheory.SimplicialCategory.not_isLocallyKan_sset`: nontrivial positive and negative
  witnesses.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial

/-! ### Locally Kan simplicial categories -/

namespace CategoryTheory.SimplicialCategory

section IsLocallyKan

universe v u

/-- A category enriched over `SSet.{v}` is *locally Kan* (or *fibrant* in the Bergner model
structure) when every mapping simplicial set `X ⟶[SSet.{v}] Y` is a Kan complex. -/
class IsLocallyKan (C : Type u) [EnrichedCategory SSet.{v} C] : Prop where
  /-- Every enriched hom simplicial set `X ⟶[SSet.{v}] Y` is a Kan complex. -/
  kanComplex_sHom (X Y : C) : SSet.KanComplex (X ⟶[SSet.{v}] Y)

attribute [instance] IsLocallyKan.kanComplex_sHom

/-- Characterization of `IsLocallyKan C` as every mapping simplicial set being a Kan complex. -/
lemma isLocallyKan_iff (C : Type u) [EnrichedCategory SSet.{v} C] :
    IsLocallyKan C ↔ ∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{v}] Y) :=
  ⟨fun h ↦ h.kanComplex_sHom, fun h ↦ ⟨h⟩⟩

/-- Every discretely enriched category is locally Kan because constant simplicial sets are Kan
complexes. -/
instance {C : Type u} [Category.{v} C] : IsLocallyKan (DiscreteEnriched C) where
  kanComplex_sHom X Y := SSet.kanComplex_const (X.as ⟶ Y.as)

/-- Any full subcategory of a locally Kan simplicial category is locally Kan. -/
instance {C : Type u} [Category.{v} C] [SimplicialCategory C] [IsLocallyKan C]
    (P : ObjectProperty C) : IsLocallyKan (ObjectProperty.FullSubcategory P) where
  kanComplex_sHom X Y := IsLocallyKan.kanComplex_sHom X.obj Y.obj

open MonoidalClosed in
/-- The full subcategory of Kan complexes in `SSet.{v}` is locally Kan because internal homs into
Kan complexes are Kan complexes. -/
instance : IsLocallyKan (ObjectProperty.FullSubcategory (C := SSet.{v}) SSet.KanComplex) where
  kanComplex_sHom X Y := by
    have : SSet.KanComplex Y.obj := Y.property
    change SSet.KanComplex ((ihom X.obj).obj Y.obj); infer_instance

section LocallyKanHomotopy

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [IsLocallyKan C]
  {X Y : C} {f g h : X ⟶ Y}

/-- Reversal of an elementary simplicial homotopy in a locally Kan simplicial category. -/
noncomputable def Homotopy.symm (H : Homotopy f g) : Homotopy g f :=
  (SSet.Edge.isEquivalence_of_kanComplex H).invStruct.inv

/-- In a locally Kan simplicial category, existence of an elementary simplicial homotopy is
symmetric. -/
lemma Homotopy.nonempty_symm (H : Homotopy f g) : Nonempty (Homotopy g f) := ⟨H.symm⟩

/-- Transitive composition of elementary simplicial homotopies in a locally Kan simplicial
category. -/
noncomputable def Homotopy.trans (H₁ : Homotopy f g) (H₂ : Homotopy g h) : Homotopy f h :=
  H₁.comp H₂

/-- In a locally Kan simplicial category, existence of an elementary simplicial homotopy is
transitive. -/
lemma Homotopy.nonempty_trans (H₁ : Homotopy f g) (H₂ : Homotopy g h) : Nonempty (Homotopy f h) :=
  ⟨H₁.trans H₂⟩

/-- The equivalence relation `Nonempty (Homotopy f g)` on `X ⟶ Y` in a locally Kan simplicial
category. -/
def homotopySetoid (X Y : C) : Setoid (X ⟶ Y) where
  r f g := Nonempty (Homotopy f g)
  iseqv := ⟨fun f ↦ ⟨Homotopy.refl f⟩, fun ⟨H⟩ ↦ H.nonempty_symm,
    fun ⟨H₁⟩ ⟨H₂⟩ ↦ H₁.nonempty_trans H₂⟩

/-- Two morphisms are related in `homotopySetoid X Y` if and only if they admit an elementary
simplicial homotopy between them. -/
@[simp] lemma homotopySetoid_rel (f g : X ⟶ Y) :
    (homotopySetoid X Y).r f g ↔ Nonempty (Homotopy f g) := Iff.rfl

end LocallyKanHomotopy

section Witnesses

/-- `SSet.{v}` is nontrivial: the empty discrete simplicial set and the terminal discrete
simplicial set have non-equivalent `0`-simplices. -/
instance : Nontrivial SSet.{v} where
  exists_pair_ne :=
    ⟨(Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{v + 1},
      (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{v + 1}, fun h ↦
        PEmpty.elim (cast (congrArg (fun K : SSet.{v} ↦ K _⦋0⦌) h).symm PUnit.unit)⟩

/-- The full subcategory of Kan complexes in `SSet.{v}` is nontrivial. -/
instance : Nontrivial (ObjectProperty.FullSubcategory (C := SSet.{v}) SSet.KanComplex) where
  exists_pair_ne :=
    ⟨⟨(Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{v + 1}, SSet.kanComplex_const _⟩,
      ⟨(Functor.const SimplexCategoryᵒᵖ).obj PUnit.{v + 1}, SSet.kanComplex_const _⟩, fun h ↦
        PEmpty.elim (cast
          (congrArg (fun K : ObjectProperty.FullSubcategory SSet.KanComplex ↦ K.obj _⦋0⦌) h).symm
          PUnit.unit)⟩

/-- Nontrivial positive witness: `DiscreteEnriched Bool` is both nontrivial and locally Kan. -/
lemma isLocallyKan_discreteEnriched_bool :
    Nontrivial (DiscreteEnriched Bool) ∧ IsLocallyKan (DiscreteEnriched Bool) :=
  ⟨inferInstance, inferInstance⟩

/-- Directedness of elementary simplicial homotopies in `SSet.{v}`: the two constant endomorphisms
`c₀, c₁ : Δ[1] ⟶ Δ[1]` at vertices `0` and `1` admit an elementary simplicial homotopy from `c₀` to
`c₁`, whereas no elementary simplicial homotopy from `c₁` to `c₀` exists. -/
theorem nonempty_homotopy_const_stdSimplex_one_and_not_symm :
    Nonempty (Homotopy (X := (Δ[1] : SSet.{v})) (Y := Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ∧
    ¬ Nonempty (Homotopy (X := (Δ[1] : SSet.{v})) (Y := Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := by
  let v₀ : (Δ[1] : SSet.{v}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{v}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let c₀ : (Δ[1] : SSet.{v}) ⟶ Δ[1] := SSet.const v₀
  let c₁ : (Δ[1] : SSet.{v}) ⟶ Δ[1] := SSet.const v₁
  refine ⟨⟨(ssetHomotopyEquiv c₀ c₁).symm
      (SSet.Homotopy.mk' (CartesianMonoidalCategory.snd Δ[1] Δ[1])
        (SSet.ι₀_snd Δ[1]) (SSet.ι₁_snd Δ[1]))⟩,
    fun ⟨hrev⟩ ↦ ?_⟩
  have hedge : Nonempty ((Δ[1] : SSet.{v}).Edge v₁ v₀) :=
    ⟨SSet.Edge.ofSimplicialObjectHomotopy
      (ssetHomotopyEquiv c₁ c₀ hrev).toSimplicialObjectHomotopy v₀⟩
  exact absurd ((SSet.stdSimplex.nonempty_edge_iff (1 : Fin 2) 0).1 hedge) (by decide)

/-- Nontrivial negative witness: the ambient simplicial category `SSet.{v}` is not locally Kan,
since elementary simplicial homotopy on `Δ[1] ⟶ Δ[1]` is not symmetric. -/
theorem not_isLocallyKan_sset : ¬ IsLocallyKan SSet.{v} := fun _ ↦
  let ⟨⟨hfwd⟩, hnot⟩ := nonempty_homotopy_const_stdSimplex_one_and_not_symm.{v}
  hnot hfwd.nonempty_symm

end Witnesses

end IsLocallyKan

end CategoryTheory.SimplicialCategory

namespace TopCat.Simplicial

universe u

open CategoryTheory SimplicialCategory Convexity

private lemma exists_continuousMap_prod_comp_map_succAbove {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} (i : Fin (n + 2))
    (g : ∀ j : Fin (n + 2), j ≠ i → C(X × StdSimplex ℝ (Fin (n + 1)), Y))
    (hg : ∀ j hj k hk (x : X) (y z : StdSimplex ℝ (Fin (n + 1))),
      y.map j.succAbove = z.map k.succAbove → g j hj (x, y) = g k hk (x, z)) :
    ∃ F : C(X × StdSimplex ℝ (Fin (n + 2)), Y),
      ∀ j hj (x : X) (y : StdSimplex ℝ (Fin (n + 1))),
        F (x, y.map j.succAbove) = g j hj (x, y) := by
  let p : C(Σ j : {j : Fin (n + 2) // j ≠ i}, StdSimplex ℝ (Fin (n + 1)), StdSimplex.horn i) :=
    ⟨fun s ↦ ⟨s.2.map s.1.1.succAbove,
      StdSimplex.mem_horn_iff.2 ⟨s.1.1, s.1.2, StdSimplex.weights_map_succAbove_self _ _⟩⟩,
      continuous_sigma fun j ↦ (StdSimplex.continuous_map ℝ j.1.succAbove).subtype_mk _⟩
  have hp_surj : Function.Surjective p := fun ⟨z, hz⟩ ↦
    let ⟨j, hj, hz⟩ := StdSimplex.mem_horn_iff.1 hz
    let ⟨y, hy⟩ := (StdSimplex.mem_range_map_succAbove_iff j z).2 hz
    ⟨⟨⟨j, hj⟩, y⟩, Subtype.ext hy⟩
  have : T2Space (StdSimplex ℝ (Fin (n + 2))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).t2Space
  let φ : C(Σ j : {j : Fin (n + 2) // j ≠ i}, X × StdSimplex ℝ (Fin (n + 1)),
      X × Σ j : {j : Fin (n + 2) // j ≠ i}, StdSimplex ℝ (Fin (n + 1))) :=
    ⟨fun s ↦ (s.2.1, ⟨s.1, s.2.2⟩),
      continuous_sigma fun _ ↦ continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)⟩
  have hφ : Topology.IsQuotientMap φ := (isOpenMap_sigma.2 fun j ↦ IsOpenMap.id.prodMap
    (isOpenMap_sigmaMk (σ := fun _ : {j : Fin (n + 2) // j ≠ i} ↦ StdSimplex ℝ (Fin (n + 1)))
      (i := j))).isQuotientMap φ.continuous fun ⟨x, j, y⟩ ↦ ⟨⟨j, x, y⟩, rfl⟩
  let q := (ContinuousMap.prodMap (.id X) p).comp φ
  have hq : Topology.IsQuotientMap q :=
    ((isProperMap_id.prodMap p.continuous.isProperMap).isClosedMap.isQuotientMap
      (ContinuousMap.prodMap (.id X) p).continuous
      (Function.Surjective.prodMap Function.surjective_id hp_surj)).comp hφ
  let G : C(Σ j : {j : Fin (n + 2) // j ≠ i}, X × StdSimplex ℝ (Fin (n + 1)), Y) :=
    ⟨fun s ↦ g s.1.1 s.1.2 s.2, continuous_sigma fun j ↦ (g j.1 j.2).continuous⟩
  have hG : Function.FactorsThrough G q := fun ⟨j₁, x₁, y₁⟩ ⟨j₂, x₂, y₂⟩ hst ↦ by
    obtain rfl : x₁ = x₂ := congrArg Prod.fst hst
    exact hg j₁.1 j₁.2 j₂.1 j₂.2 x₁ y₁ y₂ (congrArg (Subtype.val ∘ Prod.snd) hst)
  refine ⟨(hq.lift G hG).comp (ContinuousMap.prodMap (.id X) (StdSimplex.hornRetraction i)),
    fun j hj x y ↦ ?_⟩
  have hy : StdSimplex.hornRetraction i (y.map j.succAbove) = p ⟨⟨j, hj⟩, y⟩ :=
    StdSimplex.hornRetraction_apply_coe i (p ⟨⟨j, hj⟩, y⟩)
  change (hq.lift G hG) (x, StdSimplex.hornRetraction i (y.map j.succAbove)) = g j hj (x, y)
  rw [hy]
  exact DFunLike.congr_fun (hq.lift_comp G hG) ⟨⟨j, hj⟩, x, y⟩

/-- Equipped with the standard-simplex enrichment `TopCat.Simplicial`, `TopCat.{u}` is locally
Kan: compatible facet maps in `C(X × StdSimplex ℝ (Fin (n + 1)), Y)` descend along the proper
surjection onto `X × StdSimplex.horn i` and extend via `StdSimplex.hornRetraction`. -/
scoped instance instIsLocallyKan : IsLocallyKan TopCat.{u} where
  kanComplex_sHom X Y := by
    rw [SSet.KanComplex.iff]; intro n i f hf
    let g : ∀ j : Fin (n + 2), j ≠ i → C(X × StdSimplex ℝ (Fin (n + 1)), Y) :=
      fun j hj ↦ SSet.yonedaEquiv (f j hj)
    have key : ∀ j hj k hk (x : X) (y z : StdSimplex ℝ (Fin (n + 1))), j < k →
        y.map j.succAbove = z.map k.succAbove → g j hj (x, y) = g k hk (x, z) := by
      intro j hj k hk x y z hjk h
      obtain _ | n := n
      · have := Fin.lt_def.1 hjk; have := Fin.val_ne_of_ne hj; have := Fin.val_ne_of_ne hk; omega
      obtain ⟨w, rfl, rfl⟩ := StdSimplex.exists_map_succAbove_of_map_succAbove_eq hjk h
      have hδ := congrArg (fun φ : Δ[n] ⟶ sHom X Y ↦ (SSet.yonedaEquiv φ) (x, w))
        (hf.δ_pred_comp j k hj hk hjk)
      rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
        sHom_δ_apply, sHom_δ_apply] at hδ
    obtain ⟨F, hF⟩ := exists_continuousMap_prod_comp_map_succAbove i g fun j hj k hk x y z h ↦ by
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact key j hj k hk x y z hjk h
      · rw [StdSimplex.map_injective Fin.succAbove_right_injective h]
      · exact (key k hk j hj x z y hjk h.symm).symm
    let F' : (sHom X Y) _⦋n + 1⦌ := F
    refine ⟨SSet.yonedaEquiv.symm F', fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact DFunLike.ext _ _ fun ⟨x, (y : StdSimplex ℝ (Fin (n + 1)))⟩ ↦
      (sHom_δ_apply X Y j F' x y).trans (hF j hj x y)

end TopCat.Simplicial
