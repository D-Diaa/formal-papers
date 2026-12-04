module

public import TauCeti.AlgebraicTopology.SimplicialCategory.DwyerKan
public import TauCeti.CategoryTheory.Enriched.EnrichedCat

import PaperLib.AlgebraicTopology.SimplicialCategory.DwyerKan.Whiskering

/-!
# Two-out-of-Six and Model-Categorical Closure of Dwyer–Kan Equivalences

Combining mapping-space homotopy invariance (`DwyerKan.Whiskering`) with two-out-of-six for
topological weak homotopy equivalences
(`ContinuousMap.IsWeakHomotopyEquivalence.of_two_out_of_six_first`) and Kan–Quillen weak
equivalences (`SSet.modelCategoryQuillen.weakEquivalence_of_two_out_of_six_first`), this module
proves right cancellation (`CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_precomp`),
two-out-of-six (`CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_first`),
and retract stability (`CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_retract`) for
Dwyer–Kan equivalences, packaged on `EnrichedCat.{v, v + 1, u} SSet.{v}` as
`CategoryTheory.EnrichedCat.dwyerKanEquivalences`.

## Main declarations

- `ContinuousMap.IsWeakHomotopyEquivalence.of_two_out_of_six_first`,
  `ContinuousMap.IsWeakHomotopyEquivalence.of_two_out_of_six_second`,
  `ContinuousMap.IsWeakHomotopyEquivalence.of_two_out_of_six_third`,
  `ContinuousMap.IsWeakHomotopyEquivalence.of_two_out_of_six_comp`,
  `SSet.modelCategoryQuillen.weakEquivalence_of_two_out_of_six_first`,
  `SSet.modelCategoryQuillen.weakEquivalence_of_two_out_of_six_second`,
  `SSet.modelCategoryQuillen.weakEquivalence_of_two_out_of_six_third`,
  `SSet.modelCategoryQuillen.weakEquivalence_of_two_out_of_six_comp`: two-out-of-six closure.
- `CategoryTheory.EnrichedFunctor.isDwyerKanEquivalence_iff`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_precomp`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.precomp_iff`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.postcomp_iff`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_first`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_second`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_third`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_comp`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_retract`,
  `CategoryTheory.EnrichedCat.dwyerKanEquivalences`,
  `CategoryTheory.EnrichedCat.dwyerKanEquivalences_of_two_out_of_six`,
  `CategoryTheory.EnrichedCat.isDwyerKanEquivalence_of_isIso`: model-categorical closure of
  Dwyer–Kan equivalences.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite Simplicial
  TauCeti SimplicialHomotopyCategory Topology.Homotopy

open scoped SSet.modelCategoryQuillen

universe v u u₁ u₂ u₃ u₄

/-! ### 1. Two-out-of-Six for Weak Homotopy Equivalences and Kan–Quillen Weak Equivalences -/

namespace ContinuousMap.IsWeakHomotopyEquivalence

section TwoOutOfSix

variable {W₁ W₂ W₃ W₄ : Type*} [TopologicalSpace W₁] [TopologicalSpace W₂]
  [TopologicalSpace W₃] [TopologicalSpace W₄]
  {u : C(W₁, W₂)} {v : C(W₂, W₃)} {w : C(W₃, W₄)}

/-- **Two-out-of-six (first factor)** for weak homotopy equivalences: if `v ∘ u` and `w ∘ v` are
weak homotopy equivalences, then `u` is a weak homotopy equivalence. -/
theorem of_two_out_of_six_first (hvu : (v.comp u).IsWeakHomotopyEquivalence)
    (hwv : (w.comp v).IsWeakHomotopyEquivalence) : u.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x, hx⟩ := hvu.exists_joined (v y)
    exact ⟨x, hwv.joined_iff.1 (hx.map w.continuous)⟩
  bijective n x := by
    have hvu_bij : Function.Bijective
        (HomotopyGroup.map (N := Fin n) v (rfl : v (u x) = v (u x)) ∘
          HomotopyGroup.map (N := Fin n) u (rfl : u x = u x)) :=
      HomotopyGroup.map_comp_map v rfl u rfl ▸ hvu.bijective n x
    have hwv_bij : Function.Bijective
        (HomotopyGroup.map (N := Fin n) w (rfl : w (v (u x)) = w (v (u x))) ∘
          HomotopyGroup.map (N := Fin n) v (rfl : v (u x) = v (u x))) :=
      HomotopyGroup.map_comp_map w rfl v rfl ▸ hwv.bijective n (u x)
    have hv_bij : Function.Bijective
        (HomotopyGroup.map (N := Fin n) v (rfl : v (u x) = v (u x))) :=
      ⟨fun a b hab ↦ hwv_bij.1
        (congrArg (HomotopyGroup.map (N := Fin n) w (rfl : w (v (u x)) = w (v (u x)))) hab),
        fun c ↦ let ⟨a, ha⟩ := hvu_bij.2 c; ⟨_, ha⟩⟩
    exact (Function.Bijective.of_comp_iff' hv_bij _).1 hvu_bij

/-- **Two-out-of-six (middle factor)** for weak homotopy equivalences: if `v ∘ u` and `w ∘ v` are
weak homotopy equivalences, then `v` is a weak homotopy equivalence. -/
theorem of_two_out_of_six_second (hvu : (v.comp u).IsWeakHomotopyEquivalence)
    (hwv : (w.comp v).IsWeakHomotopyEquivalence) : v.IsWeakHomotopyEquivalence :=
  (of_two_out_of_six_first hvu hwv).of_precomp hvu

/-- **Two-out-of-six (third factor)** for weak homotopy equivalences: if `v ∘ u` and `w ∘ v` are
weak homotopy equivalences, then `w` is a weak homotopy equivalence. -/
theorem of_two_out_of_six_third (hvu : (v.comp u).IsWeakHomotopyEquivalence)
    (hwv : (w.comp v).IsWeakHomotopyEquivalence) : w.IsWeakHomotopyEquivalence :=
  (of_two_out_of_six_second hvu hwv).of_precomp hwv

/-- **Two-out-of-six (triple composite)** for weak homotopy equivalences: if `v ∘ u` and `w ∘ v`
are weak homotopy equivalences, then `w ∘ (v ∘ u)` is a weak homotopy equivalence. -/
theorem of_two_out_of_six_comp (hvu : (v.comp u).IsWeakHomotopyEquivalence)
    (hwv : (w.comp v).IsWeakHomotopyEquivalence) : (w.comp (v.comp u)).IsWeakHomotopyEquivalence :=
  (of_two_out_of_six_third hvu hwv).comp hvu

end TwoOutOfSix

end ContinuousMap.IsWeakHomotopyEquivalence

namespace SSet.modelCategoryQuillen

section TwoOutOfSix

variable {X₁ X₂ X₃ X₄ : SSet.{v}} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (w : X₃ ⟶ X₄)

/-- **Two-out-of-six (first factor)** for Kan–Quillen weak equivalences of simplicial sets. -/
theorem weakEquivalence_of_two_out_of_six_first [WeakEquivalence (u ≫ v)]
    [WeakEquivalence (v ≫ w)] : WeakEquivalence u := by
  have huv := (weakEquivalence_iff (u ≫ v)).1 inferInstance
  have hvw := (weakEquivalence_iff (v ≫ w)).1 inferInstance
  rw [SSet.toTop.map_comp, TopCat.hom_comp] at huv hvw
  exact (weakEquivalence_iff u).2 (huv.of_two_out_of_six_first hvw)

/-- **Two-out-of-six (middle factor)** for Kan–Quillen weak equivalences of simplicial sets. -/
theorem weakEquivalence_of_two_out_of_six_second [WeakEquivalence (u ≫ v)]
    [WeakEquivalence (v ≫ w)] : WeakEquivalence v := by
  have := weakEquivalence_of_two_out_of_six_first u v w
  exact weakEquivalence_of_precomp u v

/-- **Two-out-of-six (third factor)** for Kan–Quillen weak equivalences of simplicial sets. -/
theorem weakEquivalence_of_two_out_of_six_third [WeakEquivalence (u ≫ v)]
    [WeakEquivalence (v ≫ w)] : WeakEquivalence w := by
  have := weakEquivalence_of_two_out_of_six_second u v w
  exact weakEquivalence_of_precomp v w

/-- **Two-out-of-six (triple composite)** for Kan–Quillen weak equivalences of simplicial sets. -/
theorem weakEquivalence_of_two_out_of_six_comp [WeakEquivalence (u ≫ v)]
    [WeakEquivalence (v ≫ w)] : WeakEquivalence (u ≫ v ≫ w) := by
  have := weakEquivalence_of_two_out_of_six_first u v w
  infer_instance

end TwoOutOfSix

end SSet.modelCategoryQuillen

/-! ### 2. Full Closure of Dwyer–Kan Equivalences -/

namespace CategoryTheory.EnrichedFunctor

private lemma comp_map_eq_of_eq {A : Type u₁} {B : Type u₂} {E : Type u₃}
    [EnrichedCategory SSet.{v} A] [EnrichedCategory SSet.{v} B] [EnrichedCategory SSet.{v} E]
    {K₁ : EnrichedFunctor SSet.{v} A B} {K₂ : EnrichedFunctor SSet.{v} B E}
    {L : EnrichedFunctor SSet.{v} A E} (h : K₁.comp SSet.{v} K₂ = L) (X Y : A)
    (eqHom : (K₂.obj (K₁.obj X) ⟶[SSet.{v}] K₂.obj (K₁.obj Y)) = (L.obj X ⟶[SSet.{v}] L.obj Y)) :
    K₁.map X Y ≫ K₂.map (K₁.obj X) (K₁.obj Y) ≫ eqToHom eqHom = L.map X Y := by
  subst h
  change K₁.map X Y ≫ K₂.map (K₁.obj X) (K₁.obj Y) ≫
    eqToHom (rfl : (K₂.obj (K₁.obj X) ⟶[SSet.{v}] K₂.obj (K₁.obj Y)) = _) =
    K₁.map X Y ≫ K₂.map (K₁.obj X) (K₁.obj Y)
  rw [eqToHom_refl, Category.comp_id]

@[reassoc]
private lemma eqToHom_comp_map {A : Type u₁} {B : Type u₂} [EnrichedCategory SSet.{v} A]
    [EnrichedCategory SSet.{v} B] (K : EnrichedFunctor SSet.{v} A B) {a₁ a₁' a₂ a₂' : A}
    (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') :
    eqToHom (by rw [h₁, h₂]) ≫ K.map a₁' a₂' = K.map a₁ a₂ ≫ eqToHom (by rw [h₁, h₂]) := by
  subst h₁ h₂
  simp

/-- Unpacked characterization of `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence`. -/
theorem isDwyerKanEquivalence_iff {C : Type u₁} {D : Type u₂} [EnrichedCategory SSet.{v} C]
    [EnrichedCategory SSet.{v} D] (F : EnrichedFunctor SSet.{v} C D) :
    F.IsDwyerKanEquivalence ↔
      (∀ X Y : C, WeakEquivalence (F.map X Y)) ∧ F.mapHomotopyCategory.EssSurj :=
  ⟨fun h ↦ ⟨h.weakEquivalence_map, h.essSurj⟩, fun ⟨hm, he⟩ ↦ ⟨hm, he⟩⟩

namespace IsDwyerKanEquivalence

section Precomp

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [EnrichedCategory SSet.{v} C] [EnrichedCategory SSet.{v} D] [EnrichedCategory SSet.{v} E]

/-- **Right cancellation (two-out-of-three)** for Dwyer–Kan equivalences: if `F` and `F.comp G`
are Dwyer–Kan equivalences, then `G` is a Dwyer–Kan equivalence. -/
theorem of_precomp (F : EnrichedFunctor SSet.{v} C D) (G : EnrichedFunctor SSet.{v} D E)
    [F.IsDwyerKanEquivalence] [(EnrichedFunctor.comp SSet.{v} F G).IsDwyerKanEquivalence] :
    G.IsDwyerKanEquivalence where
  weakEquivalence_map Y₁ Y₂ := by
    let X₁ : C := (F.mapHomotopyCategory.objPreimage (of Y₁)).as
    let X₂ : C := (F.mapHomotopyCategory.objPreimage (of Y₂)).as
    let e₁ : of (F.obj X₁) ≅ of Y₁ := F.mapHomotopyCategory.objObjPreimageIso (of Y₁)
    let e₂ : of Y₂ ≅ of (F.obj X₂) := (F.mapHomotopyCategory.objObjPreimageIso (of Y₂)).symm
    obtain ⟨u₁, hu₁⟩ := SimplicialHomotopyCategory.homMk_surjective (X := F.obj X₁) (Y := Y₁) e₁.hom
    obtain ⟨u₂, hu₂⟩ := SimplicialHomotopyCategory.homMk_surjective (X := Y₂) (Y := F.obj X₂) e₂.hom
    have hu₁_iso : IsIso (SimplicialHomotopyCategory.homMk u₁) := hu₁ ▸ inferInstance
    have hu₂_iso : IsIso (SimplicialHomotopyCategory.homMk u₂) := hu₂ ▸ inferInstance
    have hgu₁_iso :
        IsIso (SimplicialHomotopyCategory.homMk ((G.map (F.obj X₁) Y₁).app (op ⦋0⦌) u₁)) := by
      rw [← G.mapHomotopyCategory_map_homMk, hu₁]
      exact (G.mapHomotopyCategory.mapIso e₁).isIso_hom
    have hgu₂_iso :
        IsIso (SimplicialHomotopyCategory.homMk ((G.map Y₂ (F.obj X₂)).app (op ⦋0⦌) u₂)) := by
      rw [← G.mapHomotopyCategory_map_homMk, hu₂]
      exact (G.mapHomotopyCategory.mapIso e₂).isIso_hom
    have := weakEquivalence_vertexPrecomp_of_isIso_homMk hu₁_iso Y₂
    have := weakEquivalence_vertexPostcomp_of_isIso_homMk (F.obj X₁) hu₂_iso
    have := weakEquivalence_vertexPrecomp_of_isIso_homMk hgu₁_iso (G.obj Y₂)
    have := weakEquivalence_vertexPostcomp_of_isIso_homMk (G.obj (F.obj X₁)) hgu₂_iso
    have : WeakEquivalence (F.map X₁ X₂ ≫ G.map (F.obj X₁) (F.obj X₂)) :=
      inferInstanceAs (WeakEquivalence ((EnrichedFunctor.comp SSet.{v} F G).map X₁ X₂))
    have := weakEquivalence_of_precomp (F.map X₁ X₂) (G.map (F.obj X₁) (F.obj X₂))
    have hsq : G.map Y₁ Y₂ ≫
        (vertexPrecomp ((G.map (F.obj X₁) Y₁).app (op ⦋0⦌) u₁) (G.obj Y₂) ≫
          vertexPostcomp (G.obj (F.obj X₁)) ((G.map Y₂ (F.obj X₂)).app (op ⦋0⦌) u₂)) =
        (vertexPrecomp u₁ Y₂ ≫ vertexPostcomp (F.obj X₁) u₂) ≫ G.map (F.obj X₁) (F.obj X₂) := by
      rw [← Category.assoc, G.map_comp_vertexPrecomp, Category.assoc, G.map_comp_vertexPostcomp,
        Category.assoc]
    have : WeakEquivalence (G.map Y₁ Y₂ ≫
        (vertexPrecomp ((G.map (F.obj X₁) Y₁).app (op ⦋0⦌) u₁) (G.obj Y₂) ≫
          vertexPostcomp (G.obj (F.obj X₁)) ((G.map Y₂ (F.obj X₂)).app (op ⦋0⦌) u₂))) := by
      rw [hsq]
      infer_instance
    exact weakEquivalence_of_postcomp (G.map Y₁ Y₂)
      (vertexPrecomp ((G.map (F.obj X₁) Y₁).app (op ⦋0⦌) u₁) (G.obj Y₂) ≫
        vertexPostcomp (G.obj (F.obj X₁)) ((G.map Y₂ (F.obj X₂)).app (op ⦋0⦌) u₂))
  essSurj := by
    have hFG := Functor.essSurj_of_iso (F.mapHomotopyCategoryComp G)
    exact ⟨fun Z ↦ ⟨F.mapHomotopyCategory.obj
      ((F.mapHomotopyCategory ⋙ G.mapHomotopyCategory).objPreimage Z),
      ⟨(F.mapHomotopyCategory ⋙ G.mapHomotopyCategory).objObjPreimageIso Z⟩⟩⟩

/-- When `F` is a Dwyer–Kan equivalence, `F.comp G` is a Dwyer–Kan equivalence if and only if
`G` is. -/
theorem precomp_iff (F : EnrichedFunctor SSet.{v} C D) (G : EnrichedFunctor SSet.{v} D E)
    [F.IsDwyerKanEquivalence] :
    (EnrichedFunctor.comp SSet.{v} F G).IsDwyerKanEquivalence ↔ G.IsDwyerKanEquivalence :=
  ⟨fun _ ↦ of_precomp F G, fun _ ↦ inferInstance⟩

/-- When `G` is a Dwyer–Kan equivalence, `F.comp G` is a Dwyer–Kan equivalence if and only if
`F` is. -/
theorem postcomp_iff (F : EnrichedFunctor SSet.{v} C D) (G : EnrichedFunctor SSet.{v} D E)
    [G.IsDwyerKanEquivalence] :
    (EnrichedFunctor.comp SSet.{v} F G).IsDwyerKanEquivalence ↔ F.IsDwyerKanEquivalence :=
  ⟨fun _ ↦ of_comp F G, fun _ ↦ inferInstance⟩

end Precomp

section TwoOutOfSix

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [EnrichedCategory SSet.{v} A] [EnrichedCategory SSet.{v} B]
  [EnrichedCategory SSet.{v} C] [EnrichedCategory SSet.{v} D]
  (F : EnrichedFunctor SSet.{v} A B) (G : EnrichedFunctor SSet.{v} B C)
  (H : EnrichedFunctor SSet.{v} C D)

/-- **Two-out-of-six (first factor)** for Dwyer–Kan equivalences: if `F.comp G` and `G.comp H` are
Dwyer–Kan equivalences, then `F` is a Dwyer–Kan equivalence. -/
theorem of_two_out_of_six_first [(F.comp SSet.{v} G).IsDwyerKanEquivalence]
    [(G.comp SSet.{v} H).IsDwyerKanEquivalence] : F.IsDwyerKanEquivalence where
  weakEquivalence_map X₁ X₂ := by
    have : WeakEquivalence (F.map X₁ X₂ ≫ G.map (F.obj X₁) (F.obj X₂)) :=
      inferInstanceAs (WeakEquivalence ((F.comp SSet.{v} G).map X₁ X₂))
    have : WeakEquivalence
        (G.map (F.obj X₁) (F.obj X₂) ≫ H.map (G.obj (F.obj X₁)) (G.obj (F.obj X₂))) :=
      inferInstanceAs (WeakEquivalence ((G.comp SSet.{v} H).map (F.obj X₁) (F.obj X₂)))
    exact SSet.modelCategoryQuillen.weakEquivalence_of_two_out_of_six_first
      (F.map X₁ X₂) (G.map (F.obj X₁) (F.obj X₂)) (H.map (G.obj (F.obj X₁)) (G.obj (F.obj X₂)))
  essSurj := by
    have hFG := Functor.essSurj_of_iso (F.mapHomotopyCategoryComp G)
    refine ⟨fun b ↦ ?_⟩
    let a := (F.mapHomotopyCategory ⋙ G.mapHomotopyCategory).objPreimage
      (G.mapHomotopyCategory.obj b)
    let α : G.mapHomotopyCategory.obj (F.mapHomotopyCategory.obj a) ≅
        G.mapHomotopyCategory.obj b :=
      (F.mapHomotopyCategory ⋙ G.mapHomotopyCategory).objObjPreimageIso
        (G.mapHomotopyCategory.obj b)
    let β : (G.comp SSet.{v} H).mapHomotopyCategory.obj (F.mapHomotopyCategory.obj a) ≅
        (G.comp SSet.{v} H).mapHomotopyCategory.obj b :=
      (G.mapHomotopyCategoryComp H).app (F.mapHomotopyCategory.obj a) ≪≫
        H.mapHomotopyCategory.mapIso α ≪≫ (G.mapHomotopyCategoryComp H).symm.app b
    exact ⟨a, ⟨(G.comp SSet.{v} H).mapHomotopyCategory.preimageIso β⟩⟩

/-- **Two-out-of-six (middle factor)** for Dwyer–Kan equivalences: if `F.comp G` and `G.comp H` are
Dwyer–Kan equivalences, then `G` is a Dwyer–Kan equivalence. -/
theorem of_two_out_of_six_second [(F.comp SSet.{v} G).IsDwyerKanEquivalence]
    [(G.comp SSet.{v} H).IsDwyerKanEquivalence] : G.IsDwyerKanEquivalence := by
  have := of_two_out_of_six_first F G H
  exact of_precomp F G

/-- **Two-out-of-six (third factor)** for Dwyer–Kan equivalences: if `F.comp G` and `G.comp H` are
Dwyer–Kan equivalences, then `H` is a Dwyer–Kan equivalence. -/
theorem of_two_out_of_six_third [(F.comp SSet.{v} G).IsDwyerKanEquivalence]
    [(G.comp SSet.{v} H).IsDwyerKanEquivalence] : H.IsDwyerKanEquivalence := by
  have := of_two_out_of_six_second F G H
  exact of_precomp G H

/-- **Two-out-of-six (triple composite)** for Dwyer–Kan equivalences: if `F.comp G` and `G.comp H`
are Dwyer–Kan equivalences, then `F.comp (G.comp H)` is a Dwyer–Kan equivalence. -/
theorem of_two_out_of_six_comp [(F.comp SSet.{v} G).IsDwyerKanEquivalence]
    [(G.comp SSet.{v} H).IsDwyerKanEquivalence] :
    (F.comp SSet.{v} (G.comp SSet.{v} H)).IsDwyerKanEquivalence := by
  have := of_two_out_of_six_first F G H
  infer_instance

end TwoOutOfSix

section Retract

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [EnrichedCategory SSet.{v} C] [EnrichedCategory SSet.{v} D]
  [EnrichedCategory SSet.{v} C'] [EnrichedCategory SSet.{v} D']

/-- **Stability under retracts** for Dwyer–Kan equivalences: any retract of a Dwyer–Kan equivalence
is a Dwyer–Kan equivalence. -/
theorem of_retract {F : EnrichedFunctor SSet.{v} C D} {G : EnrichedFunctor SSet.{v} C' D'}
    (i₁ : EnrichedFunctor SSet.{v} C C') (r₁ : EnrichedFunctor SSet.{v} C' C)
    (i₂ : EnrichedFunctor SSet.{v} D D') (r₂ : EnrichedFunctor SSet.{v} D' D)
    (hr₁ : i₁.comp SSet.{v} r₁ = EnrichedFunctor.id SSet.{v} C)
    (hr₂ : i₂.comp SSet.{v} r₂ = EnrichedFunctor.id SSet.{v} D)
    (hi : i₁.comp SSet.{v} G = F.comp SSet.{v} i₂)
    (hr : r₁.comp SSet.{v} F = G.comp SSet.{v} r₂)
    [G.IsDwyerKanEquivalence] : F.IsDwyerKanEquivalence where
  weakEquivalence_map X Y := by
    have hx : r₁.obj (i₁.obj X) = X := congrArg (fun K ↦ K.obj X) hr₁
    have hy : r₁.obj (i₁.obj Y) = Y := congrArg (fun K ↦ K.obj Y) hr₁
    have hfx : G.obj (i₁.obj X) = i₂.obj (F.obj X) := congrArg (fun K ↦ K.obj X) hi
    have hfy : G.obj (i₁.obj Y) = i₂.obj (F.obj Y) := congrArg (fun K ↦ K.obj Y) hi
    have hrfx : r₂.obj (i₂.obj (F.obj X)) = F.obj X := congrArg (fun K ↦ K.obj (F.obj X)) hr₂
    have hrfy : r₂.obj (i₂.obj (F.obj Y)) = F.obj Y := congrArg (fun K ↦ K.obj (F.obj Y)) hr₂
    have eqXY : (r₁.obj (i₁.obj X) ⟶[SSet.{v}] r₁.obj (i₁.obj Y)) = (X ⟶[SSet.{v}] Y) := by
      rw [hx, hy]
    have eqFG : (i₂.obj (F.obj X) ⟶[SSet.{v}] i₂.obj (F.obj Y)) =
        (G.obj (i₁.obj X) ⟶[SSet.{v}] G.obj (i₁.obj Y)) := by
      rw [hfx, hfy]
    have eqRF : (r₂.obj (i₂.obj (F.obj X)) ⟶[SSet.{v}] r₂.obj (i₂.obj (F.obj Y))) =
        (F.obj X ⟶[SSet.{v}] F.obj Y) := by
      rw [hrfx, hrfy]
    have eqGR : (r₂.obj (G.obj (i₁.obj X)) ⟶[SSet.{v}] r₂.obj (G.obj (i₁.obj Y))) =
        (F.obj (r₁.obj (i₁.obj X)) ⟶[SSet.{v}] F.obj (r₁.obj (i₁.obj Y))) := by
      rw [congrArg r₂.obj hfx, congrArg r₂.obj hfy, hrfx, hrfy, hx, hy]
    let ret : RetractArrow (F.map X Y) (G.map (i₁.obj X) (i₁.obj Y)) :=
      { i := Arrow.homMk (i₁.map X Y) (i₂.map (F.obj X) (F.obj Y) ≫ eqToHom eqFG)
          (comp_map_eq_of_eq hi.symm X Y eqFG).symm
        r := Arrow.homMk (r₁.map (i₁.obj X) (i₁.obj Y) ≫ eqToHom eqXY)
          (eqToHom eqFG.symm ≫ r₂.map (i₂.obj (F.obj X)) (i₂.obj (F.obj Y)) ≫ eqToHom eqRF)
          (by
            change (r₁.map (i₁.obj X) (i₁.obj Y) ≫ eqToHom eqXY) ≫ F.map X Y =
              G.map (i₁.obj X) (i₁.obj Y) ≫ eqToHom (by rw [hfx, hfy]) ≫
                r₂.map (i₂.obj (F.obj X)) (i₂.obj (F.obj Y)) ≫ eqToHom eqRF
            rw [Category.assoc, eqToHom_comp_map F hx hy, ← Category.assoc,
              ← show G.map (i₁.obj X) (i₁.obj Y) ≫ r₂.map (G.obj (i₁.obj X)) (G.obj (i₁.obj Y)) ≫
                  eqToHom eqGR = r₁.map (i₁.obj X) (i₁.obj Y) ≫
                    F.map (r₁.obj (i₁.obj X)) (r₁.obj (i₁.obj Y)) from
                comp_map_eq_of_eq hr.symm (i₁.obj X) (i₁.obj Y) eqGR,
              eqToHom_comp_map_assoc r₂ hfx hfy]
            simp only [Category.assoc, eqToHom_trans])
        retract := by
          ext : 1
          · exact comp_map_eq_of_eq hr₁ X Y eqXY
          · change (i₂.map (F.obj X) (F.obj Y) ≫ eqToHom eqFG) ≫
              eqToHom eqFG.symm ≫ r₂.map _ _ ≫ eqToHom eqRF = 𝟙 _
            rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            exact comp_map_eq_of_eq hr₂ (F.obj X) (F.obj Y) eqRF }
    exact (HomotopicalAlgebra.weakEquivalence_iff _).2
      (MorphismProperty.of_retract ret
        ((HomotopicalAlgebra.weakEquivalence_iff _).1 inferInstance))
  essSurj := by
    refine ⟨fun ⟨y⟩ ↦ ?_⟩
    let x' : C' := (G.mapHomotopyCategory.objPreimage (of (i₂.obj y))).as
    let e' : of (G.obj x') ≅ of (i₂.obj y) :=
      G.mapHomotopyCategory.objObjPreimageIso (of (i₂.obj y))
    have h₁ : F.obj (r₁.obj x') = r₂.obj (G.obj x') := congrArg (fun K ↦ K.obj x') hr
    have h₂ : r₂.obj (i₂.obj y) = y := congrArg (fun K ↦ K.obj y) hr₂
    exact ⟨of (r₁.obj x'),
      ⟨eqToIso (by rw [mapHomotopyCategory_obj_of, mapHomotopyCategory_obj_of, h₁]) ≪≫
        r₂.mapHomotopyCategory.mapIso e' ≪≫
        eqToIso (by rw [mapHomotopyCategory_obj_of, h₂])⟩⟩

end Retract

end IsDwyerKanEquivalence

end CategoryTheory.EnrichedFunctor

namespace CategoryTheory.EnrichedCat

/-- The `MorphismProperty` of Dwyer–Kan equivalences on the category of simplicially enriched
categories `EnrichedCat.{v, v + 1, u} SSet.{v}`. -/
def dwyerKanEquivalences : MorphismProperty (EnrichedCat.{v, v + 1, u} SSet.{v}) :=
  fun _ _ F ↦ F.IsDwyerKanEquivalence

/-- Explicit predicate formula for `CategoryTheory.EnrichedCat.dwyerKanEquivalences`. -/
lemma dwyerKanEquivalences_def :
    dwyerKanEquivalences.{v, u} = fun _ _ F ↦ F.IsDwyerKanEquivalence := (rfl)

/-- Membership in `dwyerKanEquivalences` is equivalent to `F.IsDwyerKanEquivalence`. -/
@[simp, grind =]
theorem mem_dwyerKanEquivalences_iff {C D : EnrichedCat.{v, v + 1, u} SSet.{v}} (F : C ⟶ D) :
    dwyerKanEquivalences F ↔ F.IsDwyerKanEquivalence := Iff.rfl

/-- Dwyer–Kan equivalences on `EnrichedCat SSet` satisfy the two-out-of-three property. -/
instance : dwyerKanEquivalences.{v, u}.HasTwoOutOfThreeProperty where
  comp_mem F G hF hG := by
    rw [mem_dwyerKanEquivalences_iff] at hF hG ⊢
    rw [comp_eq]
    exact EnrichedFunctor.IsDwyerKanEquivalence.comp F G
  of_postcomp F G hG hFG := by
    rw [mem_dwyerKanEquivalences_iff] at hG ⊢
    rw [mem_dwyerKanEquivalences_iff, comp_eq] at hFG
    exact EnrichedFunctor.IsDwyerKanEquivalence.of_comp F G
  of_precomp F G hF hFG := by
    rw [mem_dwyerKanEquivalences_iff] at hF ⊢
    rw [mem_dwyerKanEquivalences_iff, comp_eq] at hFG
    exact EnrichedFunctor.IsDwyerKanEquivalence.of_precomp F G

/-- Dwyer–Kan equivalences on `EnrichedCat SSet` contain identities and composites. -/
instance : dwyerKanEquivalences.{v, u}.IsMultiplicative where
  id_mem C := EnrichedFunctor.IsDwyerKanEquivalence.id (C := C)
  comp_mem := dwyerKanEquivalences.comp_mem

/-- Dwyer–Kan equivalences on `EnrichedCat SSet` are stable under retracts in the arrow category. -/
instance : dwyerKanEquivalences.{v, u}.IsStableUnderRetracts where
  of_retract h hG := by
    rw [mem_dwyerKanEquivalences_iff] at hG ⊢
    exact EnrichedFunctor.IsDwyerKanEquivalence.of_retract h.i.left h.r.left h.i.right h.r.right
      h.retract_left h.retract_right h.i_w h.r_w

/-- Two-out-of-six for `CategoryTheory.EnrichedCat.dwyerKanEquivalences`. -/
theorem dwyerKanEquivalences_of_two_out_of_six {A B C D : EnrichedCat.{v, v + 1, u} SSet.{v}}
    {F : A ⟶ B} {G : B ⟶ C} {H : C ⟶ D}
    (hFG : dwyerKanEquivalences (F ≫ G)) (hGH : dwyerKanEquivalences (G ≫ H)) :
    dwyerKanEquivalences F ∧ dwyerKanEquivalences G ∧ dwyerKanEquivalences H ∧
      dwyerKanEquivalences (F ≫ G ≫ H) := by
  rw [mem_dwyerKanEquivalences_iff, comp_eq] at hFG hGH
  exact ⟨EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_first F G H,
    EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_second F G H,
    EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_third F G H,
    EnrichedFunctor.IsDwyerKanEquivalence.of_two_out_of_six_comp F G H⟩

/-- Every isomorphism in `EnrichedCat.{v, v + 1, u} SSet.{v}` is a Dwyer–Kan equivalence. -/
instance isDwyerKanEquivalence_of_isIso {C D : EnrichedCat.{v, v + 1, u} SSet.{v}} (F : C ⟶ D)
    [IsIso F] : F.IsDwyerKanEquivalence :=
  (mem_dwyerKanEquivalences_iff F).1 (dwyerKanEquivalences.of_isIso F)

end CategoryTheory.EnrichedCat
