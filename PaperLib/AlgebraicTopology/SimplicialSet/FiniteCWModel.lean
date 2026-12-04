/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW
public import PaperLib.Topology.Homotopy.CofiberGluing
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
public import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType

import PaperLib.Topology.CWComplex.OneReduction
import PaperLib.Topology.CWComplex.SubcomplexLattice
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# Simplicial Mapping Cones and Finite Simplicial Models of Finite CW Complexes

This module constructs the simplicial cone `SSet.cone L` and the simplicial mapping cone
`SSet.mappingCone φ` for a morphism `φ : L ⟶ K` in `SSet.{u}`, proves that `SSet.coneIncl L` is
a monomorphism, that `|SSet.cone L|` is contractible, that `SSet.cone L` and `SSet.mappingCone φ`
preserve `SSet.Finite`, and that geometric realization identifies `|SSet.mappingCone φ|` up to
homotopy equivalence with `TauCeti.MappingCone |φ|`.

Using these constructions together with cell-by-cell CW induction, we prove the conditional finite
simplicial model theorem for spaces of `TauCeti.FiniteCWType` parameterized by finite simplicial
approximation (`SSet.exists_finite_sSet_homotopyEquiv_of_approx`, Hatcher's theorem on finite
simplicial models of finite CW complexes), along with the connectedness transfer from a
path-connected space to any simplicial model (`SSet.isConnected_of_homotopyEquiv_toTop`).

## Main declarations

- `SSet.instFinitePushout`, `SSet.coprodToTopHomeomorph`: finiteness of pushouts of finite
  simplicial sets and the canonical homeomorphism `|X ⨿ Y| ≃ₜ |X| ⊕ |Y|`.
- `SSet.cone`, `SSet.cone_def`, `SSet.coneIncl`, `SSet.coneIncl_def`, `SSet.coneApex`,
  `SSet.coneApex_def`, `SSet.instMonoConeIncl`, `SSet.instFiniteCone`,
  `SSet.instContractibleSpaceToTopCone`: the simplicial cone, its base monomorphism, finiteness, and
  contractibility of its geometric realization.
- `SSet.mappingCone`, `SSet.mappingCone_def`, `SSet.mappingConeBase`, `SSet.mappingConeBase_def`,
  `SSet.instFiniteMappingCone`, `SSet.mappingConeToTopHomotopyEquiv`: the simplicial mapping cone,
  preservation of finiteness, and the homotopy equivalence
  `|SSet.mappingCone φ| ≃ₕ TauCeti.MappingCone (SSet.toTop.map φ).hom`.
- `SSet.isConnected_of_homotopyEquiv_toTop`: connectedness bridge from `[PathConnectedSpace X]`
  and `|K| ≃ₕ X` to `K.IsConnected`.
- `SSet.boundaryToTopHomeomorphSupSphere`, `SSet.exists_finite_sSet_homotopyEquiv_of_approx`:
  finite CW complex to finite simplicial set induction parameterized by finite simplicial
  approximation.
- `SSet.finite_boundary_two`, `SSet.boundaryTwoToTopHomeomorphCircle`,
  `SSet.isConnected_boundary_two`, `SSet.not_isConnected_coprod_stdSimplex_zero`: domain-authentic
  `[Nontrivial]` witnesses on `∂Δ[2]` and `Δ[0] ⨿ Δ[0]`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Topology
open Topology.RelCWComplex Metric Set
open scoped Simplicial ContinuousMap

universe u

namespace SSet

/-! ### 1. Finite Pushouts and Binary Coproduct Realizations -/

section ColimitHelpers

/-- The pushout of morphisms between finite simplicial sets is finite. -/
instance instFinitePushout {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C)
    [A.Finite] [B.Finite] [C.Finite] : (pushout f g).Finite := by
  have : _root_.Finite WalkingSpan := by
    refine _root_.Finite.of_equiv (Option WalkingPair)
      { toFun := fun x ↦ match x with
          | none => WalkingSpan.zero
          | some WalkingPair.left => WalkingSpan.left
          | some WalkingPair.right => WalkingSpan.right
        invFun := fun x ↦ match x with
          | WalkingSpan.zero => none
          | WalkingSpan.left => some WalkingPair.left
          | WalkingSpan.right => some WalkingPair.right
        left_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl
        right_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl }
  refine finite_of_isColimit (colimit.isColimit (span f g)) ?_
  rintro (_ | ⟨_ | _⟩) <;> dsimp <;> infer_instance

/-- The geometric realization of a binary coproduct `X ⨿ Y` is canonically homeomorphic to the
topological disjoint union `|X| ⊕ |Y|`. -/
def coprodToTopHomeomorph (X Y : SSet.{u}) : |X ⨿ Y| ≃ₜ |X| ⊕ |Y| :=
  TopCat.homeoOfIso <|
    (PreservesColimitPair.iso toTop.{u} X Y).symm ≪≫
      (coprodIsCoprod |X| |Y|).coconePointUniqueUpToIso (TopCat.binaryCofanIsColimit |X| |Y|)

@[simp, grind =]
theorem coprodToTopHomeomorph_inl (X Y : SSet.{u}) (x : |X|) :
    coprodToTopHomeomorph X Y (toTop.{u}.map coprod.inl x) = Sum.inl x := by
  have h1 : toTop.{u}.map (coprod.inl : X ⟶ X ⨿ Y) ≫
      (PreservesColimitPair.iso toTop.{u} X Y).inv = coprod.inl := by
    rw [Iso.comp_inv_eq, PreservesColimitPair.iso_hom, coprodComparison, coprod.inl_desc]
  have h2 : (coprod.inl : |X| ⟶ |X| ⨿ |Y|) ≫
      ((coprodIsCoprod |X| |Y|).coconePointUniqueUpToIso
        (TopCat.binaryCofanIsColimit |X| |Y|)).hom =
      (TopCat.binaryCofan |X| |Y|).inl :=
    (coprodIsCoprod |X| |Y|).comp_coconePointUniqueUpToIso_hom
      (TopCat.binaryCofanIsColimit |X| |Y|) ⟨WalkingPair.left⟩
  have hcomp : toTop.{u}.map (coprod.inl : X ⟶ X ⨿ Y) ≫
      ((PreservesColimitPair.iso toTop.{u} X Y).symm ≪≫
        (coprodIsCoprod |X| |Y|).coconePointUniqueUpToIso
          (TopCat.binaryCofanIsColimit |X| |Y|)).hom =
      (TopCat.binaryCofan |X| |Y|).inl := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h1, h2]
  exact ConcreteCategory.congr_hom hcomp x

@[simp, grind =]
theorem coprodToTopHomeomorph_inr (X Y : SSet.{u}) (y : |Y|) :
    coprodToTopHomeomorph X Y (toTop.{u}.map coprod.inr y) = Sum.inr y := by
  have h1 : toTop.{u}.map (coprod.inr : Y ⟶ X ⨿ Y) ≫
      (PreservesColimitPair.iso toTop.{u} X Y).inv = coprod.inr := by
    rw [Iso.comp_inv_eq, PreservesColimitPair.iso_hom, coprodComparison, coprod.inr_desc]
  have h2 : (coprod.inr : |Y| ⟶ |X| ⨿ |Y|) ≫
      ((coprodIsCoprod |X| |Y|).coconePointUniqueUpToIso
        (TopCat.binaryCofanIsColimit |X| |Y|)).hom =
      (TopCat.binaryCofan |X| |Y|).inr :=
    (coprodIsCoprod |X| |Y|).comp_coconePointUniqueUpToIso_hom
      (TopCat.binaryCofanIsColimit |X| |Y|) ⟨WalkingPair.right⟩
  have hcomp : toTop.{u}.map (coprod.inr : Y ⟶ X ⨿ Y) ≫
      ((PreservesColimitPair.iso toTop.{u} X Y).symm ≪≫
        (coprodIsCoprod |X| |Y|).coconePointUniqueUpToIso
          (TopCat.binaryCofanIsColimit |X| |Y|)).hom =
      (TopCat.binaryCofan |X| |Y|).inr := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h1, h2]
  exact ConcreteCategory.congr_hom hcomp y

end ColimitHelpers

/-! ### 2. Simplicial Cone -/

section Cone

/-- The simplicial cone on a simplicial set `L`, obtained by collapsing the top face
`L ⊗ {1}` of the cylinder `L ⊗ Δ[1]` to a point `Δ[0]`. -/
@[expose]
def cone (L : SSet.{u}) : SSet.{u} :=
  pushout (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L)

/-- Definitional expansion of `SSet.cone`. -/
theorem cone_def (L : SSet.{u}) :
    cone L = pushout (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L) := rfl

/-- The canonical base inclusion `L ⟶ SSet.cone L` factoring through the bottom `ι₀` of the
cylinder `L ⊗ Δ[1]`. -/
@[expose]
def coneIncl (L : SSet.{u}) : L ⟶ cone L :=
  ι₀ ≫ pushout.inl (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L)

/-- Definitional expansion of `SSet.coneIncl`. -/
theorem coneIncl_def (L : SSet.{u}) :
    coneIncl L =
      ι₀ ≫ pushout.inl (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L) :=
  rfl

/-- The cone point inclusion `Δ[0] ⟶ SSet.cone L`. -/
@[expose]
def coneApex (L : SSet.{u}) : Δ[0] ⟶ cone L :=
  pushout.inr (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L)

/-- Definitional expansion of `SSet.coneApex`. -/
theorem coneApex_def (L : SSet.{u}) :
    coneApex L = pushout.inr (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L) := rfl

/-- The cone of a finite simplicial set is finite. -/
instance instFiniteCone (L : SSet.{u}) [L.Finite] : (cone L).Finite := by
  rw [cone_def]
  infer_instance

/-- The base inclusion `SSet.coneIncl L : L ⟶ SSet.cone L` is a monomorphism: since `L × {0}` is
disjoint from the collapsed top `L × {1}`, distinct simplices of `L` remain distinct in
`cone L`. -/
instance instMonoConeIncl (L : SSet.{u}) : Mono (coneIncl L) := by
  classical
  have happ : ∀ n : SimplexCategoryᵒᵖ, Mono ((coneIncl L).app n) := fun n ↦ by
    rw [mono_iff_injective]
    intro x y hxy
    let i₀ : L ⟶ L ⊗ Δ[1] := ι₀
    let i₁ : L ⟶ L ⊗ Δ[1] := ι₁
    let tL : L ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from L
    let P := Option (L.obj n)
    let fL : ((L ⊗ Δ[1]).obj n) ⟶ P := TypeCat.ofHom fun p ↦
      if p ∈ (Subcomplex.range i₀).obj n then some p.1 else none
    let f0 : ((Δ[0] : SSet.{u}).obj n) ⟶ P := TypeCat.ofHom fun _ ↦ none
    have hcond : i₁.app n ≫ fL = tL.app n ≫ f0 := by
      apply ConcreteCategory.hom_ext
      intro z
      have hnot : i₁.app n z ∉ (Subcomplex.range i₀).obj n := by
        intro hmem
        have hinter : i₁.app n z ∈ (Subcomplex.range i₀ ⊓ Subcomplex.range i₁).obj n :=
          ⟨hmem, ⟨z, rfl⟩⟩
        rw [range_ι₀_inf_range_ι₁] at hinter
        exact hinter
      change (if i₁.app n z ∈ (Subcomplex.range i₀).obj n then some _ else none) = none
      exact ite_eq_right hnot
    let hpo : IsPushout (i₁.app n) (tL.app n)
        ((pushout.inl i₁ tL).app n) ((pushout.inr i₁ tL).app n) :=
      (IsPushout.of_hasPushout i₁ tL).map ((evaluation _ _).obj n)
    let r : (cone L).obj n ⟶ P := hpo.desc fL f0 hcond
    have hrl : (pushout.inl i₁ tL).app n ≫ r = fL := hpo.inl_desc fL f0 hcond
    have hr (z : L.obj n) : r ((coneIncl L).app n z) = some z := by
      have h1 : r ((coneIncl L).app n z) =
          ((i₀.app n ≫ (pushout.inl i₁ tL).app n) ≫ r) z := rfl
      rw [h1, Category.assoc, hrl]
      change (if i₀.app n z ∈ (Subcomplex.range i₀).obj n
        then some (i₀.app n z).1 else none) = some z
      rw [ite_eq_left ⟨z, rfl⟩]
      rfl
    exact Option.some.inj ((hr x).symm.trans ((congrArg r hxy).trans (hr y)))
  exact NatTrans.mono_of_mono_app (coneIncl L)

/-- The simplicial homotopy contracting `Δ[1]` to its vertex `1` along
`max : [1] × [1] → [1]`. -/
private def cylinderCollapseHomotopy (L : SSet.{u}) :
    Homotopy (𝟙 (L ⊗ Δ[1])) (fst L Δ[1] ≫ ι₁) := by
  let μ : Δ[1] ⊗ Δ[1] ⟶ Δ[1] :=
    { app := fun n ↦ TypeCat.ofHom fun p ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ max (stdSimplex.asOrderHom p.1 i) (stdSimplex.asOrderHom p.2 i),
            fun _ _ hij ↦ max_le_max ((stdSimplex.asOrderHom p.1).monotone hij)
              ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
      naturality := fun _ _ _ ↦ by
        ext p
        exact stdSimplex.objEquiv.injective (by ext i; rfl) }
  let H : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ L ⊗ Δ[1] :=
    (α_ L Δ[1] Δ[1]).hom ≫ (L ◁ μ)
  refine Homotopy.mk' H ?_ ?_
  · refine CartesianMonoidalCategory.hom_ext _ _ (by ext n ⟨x, t⟩; rfl) ?_
    ext n ⟨x, t⟩
    apply stdSimplex.objEquiv.injective
    ext i
    change (max (stdSimplex.asOrderHom t i) (0 : Fin 2) : ℕ) = (stdSimplex.asOrderHom t i : ℕ)
    exact congrArg Fin.val (max_eq_left (Fin.zero_le _))
  · refine CartesianMonoidalCategory.hom_ext _ _ (by ext n ⟨x, t⟩; rfl) ?_
    ext n ⟨x, t⟩
    apply stdSimplex.objEquiv.injective
    ext i
    change (max (stdSimplex.asOrderHom t i) (1 : Fin 2) : ℕ) = (1 : Fin 2)
    exact congrArg Fin.val (max_eq_right (Fin.le_last _))

/-- The geometric realization `|SSet.cone L|` of the simplicial cone on any simplicial set `L` is
contractible. -/
instance instContractibleSpaceToTopCone (L : SSet.{u}) : ContractibleSpace |cone L| := by
  let i₁ : L ⟶ L ⊗ Δ[1] := ι₁
  let tL : L ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from L
  have hpo : IsPushout (toTop.{u}.map tL) (toTop.{u}.map i₁)
      (toTop.{u}.map (coneApex L)) (toTop.{u}.map (pushout.inl i₁ tL)) :=
    (IsPushout.of_hasPushout i₁ tL).flip.map toTop.{u}
  have hmono : Mono i₁ := mono_of_mono_fac (ι₁_fst L)
  have hemb : IsEmbedding (toTop.{u}.map i₁) :=
    (isClosedEmbedding_toTop_map_of_mono i₁).isEmbedding
  have hhep : TauCeti.HasHomotopyExtensionProperty (Set.range (toTop.{u}.map i₁)) :=
    hasHomotopyExtensionProperty_range_toTop_map_of_mono i₁
  let e : |L| ≃ₕ |L ⊗ Δ[1]| :=
    { toFun := (toTop.{u}.map (ι₁ : L ⟶ L ⊗ Δ[1])).hom
      invFun := (toTop.{u}.map (fst L Δ[1])).hom
      left_inv := by
        rw [← TopCat.hom_comp, ← Functor.map_comp, ι₁_fst, toTop.map_id, TopCat.hom_id]
      right_inv := by
        have h := (cylinderCollapseHomotopy L).toTop.symm
        rw [toTop.map_comp, toTop.map_id] at h
        exact ⟨h⟩ }
  obtain ⟨e', -⟩ := hpo.exists_homotopyEquiv_inl_of_isEmbedding_inr hemb hhep e rfl
  exact e'.symm.contractibleSpace

end Cone

/-! ### 3. Simplicial Mapping Cone -/

section MappingCone

/-- The simplicial mapping cone of a morphism `φ : L ⟶ K` in `SSet.{u}`, formed as the pushout of
`φ` along the base inclusion `SSet.coneIncl L : L ⟶ SSet.cone L`. -/
@[expose]
def mappingCone {L K : SSet.{u}} (φ : L ⟶ K) : SSet.{u} :=
  pushout φ (coneIncl L)

/-- Definitional expansion of `SSet.mappingCone`. -/
theorem mappingCone_def {L K : SSet.{u}} (φ : L ⟶ K) :
    mappingCone φ = pushout φ (coneIncl L) := rfl

/-- The canonical inclusion `K ⟶ SSet.mappingCone φ` of the codomain into the simplicial mapping
cone. -/
@[expose]
def mappingConeBase {L K : SSet.{u}} (φ : L ⟶ K) : K ⟶ mappingCone φ :=
  pushout.inl φ (coneIncl L)

/-- Definitional expansion of `SSet.mappingConeBase`. -/
theorem mappingConeBase_def {L K : SSet.{u}} (φ : L ⟶ K) :
    mappingConeBase φ = pushout.inl φ (coneIncl L) := rfl

/-- The simplicial mapping cone of a morphism between finite simplicial sets is finite. -/
instance instFiniteMappingCone {L K : SSet.{u}} (φ : L ⟶ K) [L.Finite] [K.Finite] :
    (mappingCone φ).Finite := by
  rw [mappingCone_def]
  infer_instance

/-- **Realization of the simplicial mapping cone:** for every morphism `φ : L ⟶ K` in `SSet.{u}`,
the geometric realization `|SSet.mappingCone φ|` is homotopy equivalent to the topological mapping
cone `TauCeti.MappingCone (SSet.toTop.map φ).hom`. -/
def mappingConeToTopHomotopyEquiv {L K : SSet.{u}} (φ : L ⟶ K) :
    |mappingCone φ| ≃ₕ TauCeti.MappingCone (toTop.map φ).hom :=
  let hpo : IsPushout (toTop.{u}.map φ) (toTop.{u}.map (coneIncl L))
      (toTop.{u}.map (mappingConeBase φ))
      (toTop.{u}.map (pushout.inr φ (coneIncl L))) :=
    (IsPushout.of_hasPushout φ (coneIncl L)).map toTop.{u}
  let e₁ : HomotopyPushout (toTop.{u}.map φ).hom (toTop.{u}.map (coneIncl L)).hom ≃ₕ
      |mappingCone φ| :=
    HomotopyPushout.homotopyEquivPushoutOfRight hpo
      (isClosedEmbedding_toTop_map_of_mono (coneIncl L)).isEmbedding
      (hasHomotopyExtensionProperty_range_toTop_map_of_mono (coneIncl L))
  let e₂ : HomotopyPushout (toTop.{u}.map φ).hom (toTop.{u}.map (coneIncl L)).hom ≃ₕ
      TauCeti.MappingCone (toTop.{u}.map φ).hom :=
    HomotopyPushout.homotopyEquivMappingConeOfContractible
      (toTop.{u}.map φ).hom (toTop.{u}.map (coneIncl L)).hom
  e₁.symm.trans e₂

end MappingCone

/-! ### 4. Connectedness Bridge -/

section Connectedness

/-- If the geometric realization `|K|` of a simplicial set `K` is homotopy equivalent to a
path-connected space `X`, then `K` is connected (`K.IsConnected`). -/
theorem isConnected_of_homotopyEquiv_toTop {K : SSet.{u}} {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (e : |K| ≃ₕ X) : K.IsConnected := by
  have : PathConnectedSpace |K| := e.symm.pathConnectedSpace
  obtain ⟨hne, hsub⟩ := pathConnectedSpace_iff_zerothHomotopy.1 ‹PathConnectedSpace |K|›
  have hsubK : Subsingleton (π₀ K) := K.π₀EquivZerothHomotopy.injective.subsingleton
  have hneK : Nonempty (π₀ K) := hne.map K.π₀EquivZerothHomotopy.symm
  rw [isConnected_iff_nonempty_unique, unique_iff_subsingleton_and_nonempty]
  exact ⟨hsubK, hneK⟩

end Connectedness

/-! ### 5. Finite Simplicial Models of Finite CW Complexes -/

section FiniteCWModel

/-- Homeomorphism between the geometric realization `|∂Δ[m + 1]|` and the sup-norm unit sphere
`Metric.sphere (0 : Fin (m + 1) → ℝ) 1` used as the domain of classical CW attaching maps. -/
def boundaryToTopHomeomorphSupSphere (m : ℕ) :
    |(∂Δ[m + 1] : SSet.{u})| ≃ₜ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 :=
  (TopCat.homeoOfIso (boundaryToTopIsoDiskBoundary.{u} (m + 1))).trans <|
    Homeomorph.ulift.trans <|
      ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).unitBallHomeomorph.image _).trans
        (Homeomorph.setCongr
          (EuclideanSpace.equiv (Fin (m + 1)) ℝ).image_unitBallHomeomorph_sphere)

/-- Continuous map on binary disjoint unions `Sum.map f g : C(A ⊕ B, A' ⊕ B')`. -/
private def continuousMapSumMap {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] (f : C(A, A')) (g : C(B, B')) :
    C(A ⊕ B, A' ⊕ B') :=
  ⟨Sum.map f g, f.continuous.sumMap g.continuous⟩

/-- Continuity of a binary-sum homotopy built from homotopies on each summand. -/
private lemma continuous_sumHomotopy {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B']
    (H₁ : C(unitInterval × A, A')) (H₂ : C(unitInterval × B, B')) :
    Continuous (fun p : unitInterval × (A ⊕ B) ↦ match p.2 with
      | .inl a => (Sum.inl (H₁ (p.1, a)) : A' ⊕ B')
      | .inr b => .inr (H₂ (p.1, b))) := by
  let f : unitInterval × (A ⊕ B) → (unitInterval × A) ⊕ (unitInterval × B) :=
    Equiv.prodSumDistrib unitInterval A B
  have hf : Continuous f := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_sum_iff] at hU
    have hpre : f ⁻¹' U =
        ((Prod.map id Sum.inl) '' (Sum.inl ⁻¹' U)) ∪
          ((Prod.map id Sum.inr) '' (Sum.inr ⁻¹' U)) := by
      ext ⟨t, a | b⟩ <;> simp [f, Equiv.prodSumDistrib]
    rw [hpre]
    exact ((IsOpenEmbedding.id.prodMap IsOpenEmbedding.inl).isOpenMap _ hU.1).union
      ((IsOpenEmbedding.id.prodMap IsOpenEmbedding.inr).isOpenMap _ hU.2)
  have hcomp : (fun p : unitInterval × (A ⊕ B) ↦ match p.2 with
      | .inl a => (Sum.inl (H₁ (p.1, a)) : A' ⊕ B')
      | .inr b => .inr (H₂ (p.1, b))) =
      Sum.elim (Sum.inl ∘ H₁) (Sum.inr ∘ H₂) ∘ f := by
    ext ⟨t, a | b⟩ <;> rfl
  rw [hcomp]
  exact (Continuous.sumElim (continuous_inl.comp H₁.continuous)
    (continuous_inr.comp H₂.continuous)).comp hf

/-- Homotopy equivalence on binary disjoint unions `A ⊕ B ≃ₕ A' ⊕ B'`. -/
private def homotopyEquivSumCongr {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] (e₁ : A ≃ₕ A') (e₂ : B ≃ₕ B') :
    (A ⊕ B) ≃ₕ (A' ⊕ B') where
  toFun := continuousMapSumMap e₁.toFun e₂.toFun
  invFun := continuousMapSumMap e₁.invFun e₂.invFun
  left_inv := by
    obtain ⟨H₁⟩ := e₁.left_inv
    obtain ⟨H₂⟩ := e₂.left_inv
    refine ⟨{
      toFun := fun p ↦ match p.2 with
        | .inl a => .inl (H₁ (p.1, a))
        | .inr b => .inr (H₂ (p.1, b))
      continuous_toFun := continuous_sumHomotopy H₁.toContinuousMap H₂.toContinuousMap
      map_zero_left := fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (H₁.apply_zero a)
        · exact congrArg Sum.inr (H₂.apply_zero b)
      map_one_left := fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (H₁.apply_one a)
        · exact congrArg Sum.inr (H₂.apply_one b) }⟩
  right_inv := by
    obtain ⟨H₁⟩ := e₁.right_inv
    obtain ⟨H₂⟩ := e₂.right_inv
    refine ⟨{
      toFun := fun p ↦ match p.2 with
        | .inl a => .inl (H₁ (p.1, a))
        | .inr b => .inr (H₂ (p.1, b))
      continuous_toFun := continuous_sumHomotopy H₁.toContinuousMap H₂.toContinuousMap
      map_zero_left := fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (H₁.apply_zero a)
        · exact congrArg Sum.inr (H₂.apply_zero b)
      map_one_left := fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (H₁.apply_one a)
        · exact congrArg Sum.inr (H₂.apply_one b) }⟩

/-- Attaching a single `0`-cell `i` outside a compact subcomplex `E` in a Hausdorff CW complex `C`
is homeomorphic to the disjoint union `E ⊕ PUnit`. -/
private def sumPUnitHomeomorphUnionClosedCellZero {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {C : Set Y} [CWComplex C] (E : Topology.RelCWComplex.Subcomplex C) [CompactSpace (E : Set Y)]
    (i : cell C 0) (hi : i ∉ E.I 0) :
    ((E : Set Y) ⊕ PUnit.{u + 1}) ≃ₜ ((E : Set Y) ∪ closedCell (C := C) 0 i : Set Y) := by
  let Z := ((E : Set Y) ∪ closedCell (C := C) 0 i : Set Y)
  let pt : Z := ⟨map (C := C) 0 i ![], Or.inr (by simp [closedCell_zero_eq_singleton])⟩
  let Φ : (E : Set Y) ⊕ PUnit.{u + 1} → Z :=
    Sum.elim (fun y ↦ ⟨y.1, Or.inl y.2⟩) (fun _ ↦ pt)
  have hcont : Continuous Φ :=
    Continuous.sumElim (continuous_subtype_val.subtype_mk _) continuous_const
  have hdisj : Disjoint (openCell (C := C) 0 i) (E : Set Y) :=
    E.disjoint_openCell_subcomplex_of_notMem hi
  have hinj : Function.Injective Φ := by
    intro a b hab
    have hval : (Φ a : Y) = (Φ b : Y) := congrArg Subtype.val hab
    rcases a with ya | ⟨⟩ <;> rcases b with yb | ⟨⟩
    · exact congrArg Sum.inl (Subtype.ext hval)
    · exfalso
      have hval' : ya.1 = map (C := C) 0 i ![] := hval
      exact hdisj.notMem_of_mem_left (by simp [openCell_zero_eq_singleton]) (hval' ▸ ya.2)
    · exfalso
      have hval' : yb.1 = map (C := C) 0 i ![] := hval.symm
      exact hdisj.notMem_of_mem_left (by simp [openCell_zero_eq_singleton]) (hval' ▸ yb.2)
    · rfl
  have hsurj : Function.Surjective Φ := by
    rintro ⟨z, hzE | hz0⟩
    · exact ⟨Sum.inl ⟨z, hzE⟩, rfl⟩
    · rw [closedCell_zero_eq_singleton, Set.mem_singleton_iff] at hz0
      exact ⟨Sum.inr PUnit.unit, Subtype.ext hz0.symm⟩
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩)

/-- Any subcomplex `E` of a Hausdorff CW complex `C` is the union of its open cells. -/
private lemma coe_subcomplex_eq_iUnion_openCell {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {C : Set Y} [CWComplex C] (E : Topology.RelCWComplex.Subcomplex C) :
    (E : Set Y) = ⋃ n, ⋃ j ∈ E.I n, openCell (C := C) n j := by
  have h := Topology.RelCWComplex.Subcomplex.ofIsCellularClosed_subcomplex_I (C := C) E
  conv_lhs => rw [← h, Topology.RelCWComplex.Subcomplex.coe_ofIsCellularClosed]
  simp only [Set.empty_union, Set.iUnion_coe_set]

/-- Removing a maximum-dimension cell `(d, i)` from a finite subcomplex `F` of `(r + 1)` cells in a
Hausdorff CW complex `C` yields a cellularly closed subcomplex `E` of `r` cells with
`E ∪ closedCell d i = F` and `cellFrontier d i ⊆ E`. -/
private lemma exists_subcomplex_erase_max_cell {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {C : Set Y} [CWComplex C] (F : Topology.RelCWComplex.Subcomplex C)
    (hfinF : _root_.Finite (Σ n, ↥(F.I n))) {r : ℕ}
    (hkr : Nat.card (Σ n, ↥(F.I n)) = r + 1) :
    ∃ (d : ℕ) (i : cell C d) (E : Topology.RelCWComplex.Subcomplex C),
      i ∉ E.I d ∧ Nat.card (Σ n, ↥(E.I n)) = r ∧
      ((E : Set Y) ∪ closedCell (C := C) d i : Set Y) = (F : Set Y) ∧
      cellFrontier (C := C) d i ⊆ (E : Set Y) := by
  classical
  have _ := Fintype.ofFinite (Σ n, ↥(F.I n))
  have hne : Nonempty (Σ n, ↥(F.I n)) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact Nat.succ_ne_zero r (hkr.symm.trans (Nat.card_eq_zero.2 (Or.inl hempty)))
  obtain ⟨⟨d, ⟨i, hiF⟩⟩, -, hmax⟩ :=
    (Finset.univ : Finset (Σ n, ↥(F.I n))).exists_max_image Sigma.fst Finset.univ_nonempty
  let I_E : (n : ℕ) → Set (cell C n) := fun n ↦
    if h : n = d then F.I n \ {h ▸ i} else F.I n
  have hI_sub {n : ℕ} {j : cell C n} (hj : j ∈ I_E n) : j ∈ F.I n := by
    dsimp only [I_E] at hj
    split_ifs at hj with h
    · exact hj.1
    · exact hj
  have hE_closed : RelCWComplex.IsCellularClosed (C := C) I_E := by
    rw [CWComplex.isCellularClosed_iff]
    intro n j hj
    have hjF : j ∈ F.I n := hI_sub hj
    refine ((CWComplex.isCellularClosed_iff (C := C) (I := F.I)).1
      F.isCellularClosed_I n j hjF).trans
      (Set.iUnion₂_mono fun m hm ↦ Set.iUnion₂_mono' fun l hl ↦ ⟨l, ?_, subset_rfl⟩)
    have hmd : m ≠ d := by
      rintro rfl
      have hle := hmax ⟨n, ⟨j, hjF⟩⟩ (Finset.mem_univ _)
      dsimp only at hle
      omega
    dsimp only [I_E]
    rw [dite_eq_right hmd]
    exact hl
  let E : Topology.RelCWComplex.Subcomplex C :=
    Topology.RelCWComplex.Subcomplex.ofIsCellularClosed (I := I_E) hE_closed
  have hE_I (n : ℕ) : E.I n = I_E n := rfl
  have hi_not_E : i ∉ E.I d := by
    rw [hE_I]; dsimp only [I_E]; rw [dite_eq_left rfl]; simp
  have hFE_eq : ((E : Set Y) ∪ closedCell (C := C) d i : Set Y) = (F : Set Y) := by
    refine Set.Subset.antisymm (Set.union_subset ?_ (F.closedCell_subset_of_mem hiF)) ?_
    · rw [coe_subcomplex_eq_iUnion_openCell, coe_subcomplex_eq_iUnion_openCell]
      exact Set.iUnion_mono fun _ ↦
        Set.iUnion₂_mono' fun l hl ↦ ⟨l, hI_sub hl, subset_rfl⟩
    · rw [coe_subcomplex_eq_iUnion_openCell]
      refine Set.iUnion_subset fun m ↦ Set.iUnion₂_subset fun l hl ↦ ?_
      by_cases hmd : m = d
      · subst hmd
        by_cases hli : l = i
        · subst hli
          exact Set.subset_union_of_subset_right (openCell_subset_closedCell m l) _
        · have hlE : l ∈ E.I m := by
            rw [hE_I]; dsimp only [I_E]; rw [dite_eq_left rfl]; exact ⟨hl, hli⟩
          exact Set.subset_union_of_subset_left (E.openCell_subset_of_mem hlE) _
      · have hlE : l ∈ E.I m := by
          rw [hE_I]; dsimp only [I_E]; rw [dite_eq_right hmd]; exact hl
        exact Set.subset_union_of_subset_left (E.openCell_subset_of_mem hlE) _
  have hfront : cellFrontier (C := C) d i ⊆ (E : Set Y) := by
    refine ((CWComplex.isCellularClosed_iff (C := C) (I := F.I)).1
      F.isCellularClosed_I d i hiF).trans ?_
    rw [coe_subcomplex_eq_iUnion_openCell]
    refine Set.iUnion₂_subset fun n hn ↦ Set.iUnion₂_subset fun l hl ↦ ?_
    have hlE : l ∈ E.I n := by
      rw [hE_I]; dsimp only [I_E]; rw [dite_eq_right (ne_of_lt hn)]; exact hl
    exact Set.subset_iUnion_of_subset n (Set.subset_iUnion₂_of_subset l hlE subset_rfl)
  have hcardE : Nat.card (Σ n, ↥(E.I n)) = r := by
    let p₀ : Σ n, ↥(F.I n) := ⟨d, ⟨i, hiF⟩⟩
    let eSplit : (Σ n, ↥(F.I n)) ≃ PUnit.{u + 1} ⊕ (Σ n, ↥(E.I n)) :=
      { toFun := fun ⟨n, ⟨j, hj⟩⟩ ↦
          if h : (⟨n, ⟨j, hj⟩⟩ : Σ n, ↥(F.I n)) = p₀ then .inl PUnit.unit
          else .inr ⟨n, ⟨j, by
            rw [hE_I]; dsimp only [I_E]
            split_ifs with hnd
            · refine ⟨hj, fun hji ↦ h ?_⟩
              subst hnd
              have hj' : j = i := hji
              subst hj'
              rfl
            · exact hj⟩⟩
        invFun := Sum.elim (fun _ ↦ p₀) fun ⟨n, ⟨j, hj⟩⟩ ↦ ⟨n, ⟨j, hI_sub hj⟩⟩
        left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
          by_cases h : (⟨n, ⟨j, hj⟩⟩ : Σ n, ↥(F.I n)) = p₀ <;> simp [h]
        right_inv := fun x ↦ by
          rcases x with ⟨⟩ | ⟨n, ⟨j, hj⟩⟩
          · simp
          · have hne' : (⟨n, ⟨j, hI_sub hj⟩⟩ : Σ n, ↥(F.I n)) ≠ p₀ := by
              intro heq
              have hn : n = d := congrArg Sigma.fst heq
              subst hn
              have hji : j = i := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 heq).2)
              subst hji
              exact hi_not_E hj
            simp [hne'] }
    have hfinE : _root_.Finite (Σ n, ↥(E.I n)) :=
      _root_.Finite.of_injective
        (fun p : Σ n, ↥(E.I n) ↦ (⟨p.1, ⟨p.2.1, hI_sub p.2.2⟩⟩ : Σ n, ↥(F.I n)))
        fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by cases h; rfl
    have hcard_sum : Nat.card (Σ n, ↥(F.I n)) = 1 + Nat.card (Σ n, ↥(E.I n)) := by
      rw [Nat.card_congr eSplit, Nat.card_sum, Nat.card_unique]
    omega
  exact ⟨d, i, E, hi_not_E, hcardE, hFE_eq, hfront⟩

/-- **Finite CW complex to finite simplicial set induction:** given finite simplicial approximation
for continuous maps between geometric realizations of finite simplicial sets, every topological
space `X` of `TauCeti.FiniteCWType` is homotopy equivalent to the geometric realization `|K|` of a
finite simplicial set `K`. -/
theorem exists_finite_sSet_homotopyEquiv_of_approx
    (happrox : ∀ (L K : SSet.{u}) [L.Finite] [K.Finite] (g : C(|L|, |K|)),
      ∃ (L' : SSet.{u}) (_ : L'.Finite) (φ : L' ⟶ K) (v : |L'| ≃ₕ |L|),
        ContinuousMap.Homotopic (toTop.map φ).hom (g.comp v.toFun))
    {X : Type u} [TopologicalSpace X] [hX : TauCeti.FiniteCWType X] :
    ∃ (K : SSet.{u}) (_ : K.Finite), Nonempty (|K| ≃ₕ X) := by
  obtain ⟨Y, _, _, C, _, _, ⟨eXC⟩⟩ := hX.exists_homotopyEquiv
  have hfin_all : _root_.Finite (Σ n, cell C n) := RelCWComplex.finite_cells_of_finite
  have hfin_sub (F : Topology.RelCWComplex.Subcomplex C) : _root_.Finite (Σ n, ↥(F.I n)) :=
    _root_.Finite.of_injective (fun p : Σ n, ↥(F.I n) ↦ (⟨p.1, p.2.1⟩ : Σ n, cell C n))
      fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by cases h; rfl
  suffices hsub : ∀ (k : ℕ) (F : Topology.RelCWComplex.Subcomplex C),
      Nat.card (Σ n, ↥(F.I n)) = k →
      ∃ (K : SSet.{u}) (_ : K.Finite), Nonempty (|K| ≃ₕ (F : Set Y)) by
    obtain ⟨K, hKfin, ⟨eKF⟩⟩ :=
      hsub (Nat.card (Σ n, ↥((⊤ : Topology.RelCWComplex.Subcomplex C).I n))) ⊤ rfl
    have htop : ((⊤ : Topology.RelCWComplex.Subcomplex C) : Set Y) = C := rfl
    exact ⟨K, hKfin,
      ⟨eKF.trans ((Homeomorph.setCongr htop).toHomotopyEquiv.trans eXC.symm)⟩⟩
  intro k
  induction k with
  | zero =>
    intro F hk0
    have := hfin_sub F
    have hEmpty : IsEmpty (Σ n, ↥(F.I n)) := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact Nat.ne_of_gt Nat.card_pos hk0
    have hF_empty : IsEmpty (F : Set Y) := by
      refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      rw [coe_subcomplex_eq_iUnion_openCell] at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨n, j, hj, -⟩ := hx
      exact hEmpty.false ⟨n, ⟨j, hj⟩⟩
    have hbot_empty : IsEmpty |(⊥_ SSet.{u})| :=
      ⟨fun x ↦
        ((initialIsInitial.isInitialObj toTop.{u}).to (TopCat.of PEmpty.{u + 1}) x).elim⟩
    let eHomeo : |(⊥_ SSet.{u})| ≃ₜ (F : Set Y) :=
      { toFun := isEmptyElim
        invFun := isEmptyElim
        left_inv := isEmptyElim
        right_inv := isEmptyElim
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact ⟨⊥_ SSet.{u}, inferInstance, ⟨eHomeo.toHomotopyEquiv⟩⟩
  | succ r ih =>
    intro F hkr
    obtain ⟨d, i, E, hi_not_E, hcardE, hFE_eq, hfront⟩ :=
      exists_subcomplex_erase_max_cell F (hfin_sub F) hkr
    obtain ⟨K, hKfin, ⟨eKE⟩⟩ := ih E hcardE
    have : CompactSpace (E : Set Y) :=
      isCompact_iff_compactSpace.1 (Topology.CWComplex.isCompact_of_finite (C := (E : Set Y)))
    cases d with
    | zero =>
      let ePt : |(Δ[0] : SSet.{u})| ≃ₜ PUnit.{u + 1} :=
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ default
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun ⟨⟩ ↦ rfl
          continuous_toFun := continuous_const
          continuous_invFun := continuous_const }
      let eTotal : |K ⨿ Δ[0]| ≃ₕ (F : Set Y) :=
        (coprodToTopHomeomorph K Δ[0]).toHomotopyEquiv.trans <|
          (homotopyEquivSumCongr eKE ePt.toHomotopyEquiv).trans <|
            ((sumPUnitHomeomorphUnionClosedCellZero E i hi_not_E).trans
              (Homeomorph.setCongr hFE_eq)).toHomotopyEquiv
      exact ⟨K ⨿ Δ[0], inferInstance, ⟨eTotal⟩⟩
    | succ m =>
      let f : C(Metric.sphere (0 : Fin (m + 1) → ℝ) 1, (E : Set Y)) :=
        Topology.CWComplex.cellAttachingMap E i hfront
      let eS : |(∂Δ[m + 1] : SSet.{u})| ≃ₜ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 :=
        boundaryToTopHomeomorphSupSphere.{u} m
      let g : C(|(∂Δ[m + 1] : SSet.{u})|, |K|) :=
        eKE.invFun.comp (f.comp (eS : C(|(∂Δ[m + 1] : SSet.{u})|, _)))
      obtain ⟨L', hL'fin, φ, v, hφ⟩ := happrox ∂Δ[m + 1] K g
      let u : |L'| ≃ₕ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := v.trans eS.toHomotopyEquiv
      have hsq : (eKE.toFun.comp (toTop.map φ).hom).Homotopic (f.comp u.toFun) := by
        have h1 : (eKE.toFun.comp (toTop.map φ).hom).Homotopic
            (eKE.toFun.comp (g.comp v.toFun)) :=
          (ContinuousMap.Homotopic.refl eKE.toFun).comp hφ
        have h2 : (eKE.toFun.comp (g.comp v.toFun)).Homotopic (f.comp u.toFun) := by
          have hassoc : eKE.toFun.comp (g.comp v.toFun) =
              (eKE.toFun.comp eKE.invFun).comp (f.comp u.toFun) := by
            ext z; rfl
          rw [hassoc]
          simpa [ContinuousMap.id_comp] using
            eKE.right_inv.comp (ContinuousMap.Homotopic.refl (f.comp u.toFun))
        exact h1.trans h2
      let eCone : |mappingCone φ| ≃ₕ TauCeti.MappingCone f :=
        (mappingConeToTopHomotopyEquiv φ).trans
          (TauCeti.MappingCone.homotopyEquivOfHomotopySquare u eKE (Classical.choice hsq))
      let eCell : TauCeti.MappingCone f ≃ₜ (F : Set Y) :=
        (Topology.CWComplex.mappingConeHomeomorphUnionClosedCell E i hi_not_E hfront).trans
          (Homeomorph.setCongr hFE_eq)
      exact ⟨mappingCone φ, inferInstance, ⟨eCone.trans eCell.toHomotopyEquiv⟩⟩

end FiniteCWModel

/-! ### 6. Domain-Authentic Nontrivial Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` finiteness witness: the simplicial circle boundary `∂Δ[2]` is
finite. -/
theorem finite_boundary_two : (∂Δ[2] : SSet.{u}).Finite :=
  inferInstance

/-- Positive `[Nontrivial]` geometric witness: `|∂Δ[2]|` is canonically homeomorphic to
`Circle`. -/
def boundaryTwoToTopHomeomorphCircle : |(∂Δ[2] : SSet.{u})| ≃ₜ Circle :=
  (TopCat.homeoOfIso (boundaryToTopIsoDiskBoundary.{u} 2)).trans <|
    Homeomorph.ulift.trans TauCeti.EuclideanSpace.sphereHomeomorphCircle

/-- Positive `[Nontrivial]` connectedness witness: `∂Δ[2]` is connected (via
`|∂Δ[2]| ≃ₜ Circle` and `SSet.isConnected_of_homotopyEquiv_toTop`). -/
theorem isConnected_boundary_two : (∂Δ[2] : SSet.{u}).IsConnected :=
  isConnected_of_homotopyEquiv_toTop boundaryTwoToTopHomeomorphCircle.toHomotopyEquiv

/-- Negative `[Nontrivial]` witness: `Δ[0] ⨿ Δ[0]` is a finite simplicial set that is not
connected (its realization `|Δ[0] ⨿ Δ[0]| ≃ₜ |Δ[0]| ⊕ |Δ[0]|` has two distinct
components). -/
theorem not_isConnected_coprod_stdSimplex_zero :
    ¬ ((Δ[0] : SSet.{u}) ⨿ Δ[0]).IsConnected := by
  intro hconn
  have hsub : Subsingleton (π₀ ((Δ[0] : SSet.{u}) ⨿ Δ[0])) := inferInstance
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have heq : π₀.mk ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app _ v₀) =
      π₀.mk ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app _ v₀) :=
    Subsingleton.elim _ _
  have htop := congrArg (((Δ[0] : SSet.{u}) ⨿ Δ[0]).π₀EquivZerothHomotopy) heq
  rw [π₀EquivZerothHomotopy_mk, π₀EquivZerothHomotopy_mk] at htop
  have hjoined :
      Joined (toTopPoint ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app _ v₀))
        (toTopPoint ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app _ v₀)) :=
    Quotient.exact htop
  rw [← toTop_map_toTopPoint, ← toTop_map_toTopPoint] at hjoined
  have hsum : Joined (Sum.inl (toTopPoint v₀) : |(Δ[0] : SSet.{u})| ⊕ |(Δ[0] : SSet.{u})|)
      (Sum.inr (toTopPoint v₀)) := by
    have hmap := hjoined.map (coprodToTopHomeomorph (Δ[0] : SSet.{u}) Δ[0]).continuous
    rwa [coprodToTopHomeomorph_inl, coprodToTopHomeomorph_inr] at hmap
  obtain ⟨γ⟩ := hsum
  have hcont : Continuous ((Sum.elim (fun _ : |(Δ[0] : SSet.{u})| ↦ false)
      (fun _ : |(Δ[0] : SSet.{u})| ↦ true)) ∘ γ) :=
    (Continuous.sumElim continuous_const continuous_const).comp γ.continuous
  have hconst := hcont.isConst_of_preconnectedSpace 0 1
  simp only [Function.comp_apply, Path.source, Path.target, Sum.elim_inl, Sum.elim_inr] at hconst
  exact Bool.false_ne_true hconst

end Witnesses

end SSet

end
