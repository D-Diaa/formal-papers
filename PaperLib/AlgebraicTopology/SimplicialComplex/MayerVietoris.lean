/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubcomplexNerve

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Simplicial Mayer–Vietoris Sequence on Augmented Ordered Chain Complexes

Constructs the algebraic Mayer–Vietoris short exact sequence of augmented ordered simplicial chain
complexes attached to any two simplicial precomplexes `A, B : PreAbstractSimplicialComplex ι` on a
linearly ordered vertex type `ι`, and derives connecting and gluing isomorphisms on reduced
simplicial homology and order-free reduced Betti numbers under standard Lean axioms.

## Main declarations

- `PreAbstractSimplicialComplex.activeComplexInclusion`,
  `PreAbstractSimplicialComplex.activeComplexInclusion_apply_coe`,
  `PreAbstractSimplicialComplex.mayerVietorisShortComplex`,
  `PreAbstractSimplicialComplex.mayerVietorisShortComplex_X₁`,
  `PreAbstractSimplicialComplex.mayerVietorisShortComplex_X₂`,
  `PreAbstractSimplicialComplex.mayerVietorisShortComplex_X₃`,
  `PreAbstractSimplicialComplex.mayerVietorisShortComplex_shortExact`.
- `PreAbstractSimplicialComplex.mayerVietorisReducedHomologyIsoRight`,
  `PreAbstractSimplicialComplex.mayerVietorisReducedHomologyIsoOfAcyclicLeft`,
  `PreAbstractSimplicialComplex.mayerVietoris_orderFreeReducedBetti_eq_of_acyclic_left`.
- `PreAbstractSimplicialComplex.mayerVietorisReducedHomologySuccIso`,
  `PreAbstractSimplicialComplex.mayerVietorisReducedHomologySuccLinearEquiv`,
  `PreAbstractSimplicialComplex.mayerVietorisReducedHomologyZeroIsoOfDisjoint`,
  `PreAbstractSimplicialComplex.mayerVietorisReducedHomologyZeroIsoOfDisjointSameUniverse`,
  `PreAbstractSimplicialComplex.mayerVietorisReducedHomologyZeroLinearEquivOfDisjoint`,
  `PreAbstractSimplicialComplex.mayerVietorisReducedHomologyOneLinearEquivOfDisjointCones`,
  `PreAbstractSimplicialComplex.isZero_reducedSimplicialHomology_one_of_disjoint`.
- `PreAbstractSimplicialComplex.reducedHomology_finsetSup_eq_zero_of_step`,
  `PreAbstractSimplicialComplex.reducedHomology_finsetSup_eq_zero_of_isCone_step`.
- `PreAbstractSimplicialComplex.mayerVietoris_fin3_hollow_triangle_witness`.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.SetLike

universe u v w

namespace PreAbstractSimplicialComplex

section MayerVietoris

private def moduleCatOfSelfIso {R : Type v} [Ring R] (X : ModuleCat.{w} R) :
    X ≅ ModuleCat.of R X :=
  (LinearEquiv.refl R X).toModuleIso

private def additiveMapBiprod {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (X Y : C) [Limits.HasBinaryBiproduct X Y] [Limits.HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := Limits.biprod.lift (F.map Limits.biprod.fst) (F.map Limits.biprod.snd)
  inv := Limits.biprod.desc (F.map Limits.biprod.inl) (F.map Limits.biprod.inr)
  hom_inv_id := by
    rw [Limits.biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, Limits.biprod.total,
      F.map_id]
  inv_hom_id := by ext <;> simp [← F.map_comp]

private def biprodInrIsoOfIsZero {C : Type*} [Category* C] [Preadditive C]
    {X Y : C} [Limits.HasBinaryBiproduct X Y] (hX : Limits.IsZero X) :
    Y ≅ X ⊞ Y where
  hom := Limits.biprod.inr
  inv := Limits.biprod.snd
  hom_inv_id := Limits.biprod.inr_snd
  inv_hom_id := by
    have hfst0 : (Limits.biprod.fst : X ⊞ Y ⟶ X) = 0 := hX.eq_of_tgt _ _
    rw [← Limits.biprod.total, hfst0, Limits.zero_comp, zero_add]

private lemma isZero_biprod_of {C : Type*} [Category* C] [Preadditive C]
    {X Y : C} [Limits.HasBinaryBiproduct X Y] (hX : Limits.IsZero X) (hY : Limits.IsZero Y) :
    Limits.IsZero (X ⊞ Y) :=
  hY.of_iso (biprodInrIsoOfIsZero hX).symm

private lemma isZero_reducedHomology_of_subsingleton {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ)
    (h : Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R d)) :
    Limits.IsZero
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex K R).homology
        (d + 1)) :=
  (ModuleCat.isZero_iff_subsingleton.mpr h).of_iso
    (moduleCatOfSelfIso
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex K R).homology
        (d + 1)))

private lemma isZero_biprod_homology {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (k : ℕ)
    (hA : Limits.IsZero
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        A.toActiveComplex R).homology k))
    (hB : Limits.IsZero
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        B.toActiveComplex R).homology k)) :
    Limits.IsZero
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          A.toActiveComplex R ⊞
        PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          B.toActiveComplex R).homology k) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) k
  change Limits.IsZero
    (F.obj (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        A.toActiveComplex R ⊞
      PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        B.toActiveComplex R))
  have hA' : Limits.IsZero
      (F.obj (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        A.toActiveComplex R)) :=
    hA
  have hB' : Limits.IsZero
      (F.obj (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        B.toActiveComplex R)) :=
    hB
  exact (isZero_biprod_of hA' hB').of_iso
    (additiveMapBiprod F
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        A.toActiveComplex R)
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        B.toActiveComplex R))

private def homologyEqToIso {C : Type*} [Category* C] [Preadditive C]
    [CategoryWithHomology C] {X Y : ChainComplex C ℕ} (h : X = Y) (k : ℕ) :
    X.homology k ≅ Y.homology k :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) k).mapIso (eqToIso h)

private lemma eqToHom_symm_comp_eqToIso {C : Type*} [Category* C] {X Y : C} (h : X = Y) :
    eqToHom h.symm ≫ (eqToIso h).hom = 𝟙 Y := by
  subst h; simp

private lemma isCone_congr_decidable {ι : Type*} {d₁ d₂ : DecidableEq ι}
    {P : PreAbstractSimplicialComplex ι} {v : ι} (h : @IsCone ι d₁ P v) :
    @IsCone ι d₂ P v := by
  rcases Subsingleton.elim d₁ d₂ with rfl; exact h

/-- Order-preserving simplicial inclusion `A.toActiveComplex → B.toActiveComplex` induced by a
precomplex inclusion `A ≤ B`. -/
@[expose] def activeComplexInclusion {ι : Type*} [LinearOrder ι]
    {A B : PreAbstractSimplicialComplex ι} (hAB : A ≤ B) :
    @SimplicialMap A.ActiveVertex B.ActiveVertex
      (@LinearOrder.toDecidableEq B.ActiveVertex _)
      A.toActiveComplex.toPreAbstractSimplicialComplex
      B.toActiveComplex.toPreAbstractSimplicialComplex :=
  let : DecidableEq B.ActiveVertex := LinearOrder.toDecidableEq
  { toFun := fun v ↦ ⟨v.1, @hAB {v.1} v.2⟩
    map_face' := fun σ hσ ↦ by
      change σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ A at hσ
      change (σ.image fun v : A.ActiveVertex ↦ (⟨v.1, @hAB {v.1} v.2⟩ : B.ActiveVertex)).map
        ⟨Subtype.val, Subtype.val_injective⟩ ∈ B
      have heq : (σ.image fun v : A.ActiveVertex ↦
          (⟨v.1, @hAB {v.1} v.2⟩ : B.ActiveVertex)).map
          ⟨Subtype.val, Subtype.val_injective⟩ =
          σ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        refine Finset.ext fun x ↦ ?_
        simp only [Finset.mem_map, Finset.mem_image, Subtype.exists,
          Function.Embedding.coeFn_mk, Subtype.mk.injEq, exists_and_right, exists_eq_right,
          exists_prop]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hx, h⟩ ↦ ⟨@hAB {x} hx, ⟨hx, h⟩⟩⟩
      rw [heq]; exact @hAB _ hσ }

/-- Underlying vertex value of `PreAbstractSimplicialComplex.activeComplexInclusion`. -/
@[simp, grind =]
theorem activeComplexInclusion_apply_coe {ι : Type*} [LinearOrder ι]
    {A B : PreAbstractSimplicialComplex ι} (hAB : A ≤ B) (v : A.ActiveVertex) :
    (activeComplexInclusion hAB v).1 = v.1 :=
  rfl

private lemma activeComplexInclusion_comp {ι : Type*} [LinearOrder ι]
    {A B C : PreAbstractSimplicialComplex ι} (hAB : A ≤ B) (hBC : B ≤ C) :
    @PreAbstractSimplicialComplex.SimplicialMap.comp
        A.ActiveVertex B.ActiveVertex C.ActiveVertex
        (@LinearOrder.toDecidableEq B.ActiveVertex _)
        (@LinearOrder.toDecidableEq C.ActiveVertex _)
        A.toActiveComplex.toPreAbstractSimplicialComplex
        B.toActiveComplex.toPreAbstractSimplicialComplex
        C.toActiveComplex.toPreAbstractSimplicialComplex
        (activeComplexInclusion hBC) (activeComplexInclusion hAB) =
      activeComplexInclusion (hAB.trans hBC) :=
  DFunLike.ext _ _ fun _ ↦ by simp [activeComplexInclusion]

private lemma strictMono_activeComplexInclusion {ι : Type*} [LinearOrder ι]
    {A B : PreAbstractSimplicialComplex ι} (hAB : A ≤ B) :
    StrictMono (activeComplexInclusion hAB) :=
  fun _ _ h ↦ h

private def cellMap {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : StrictMono φ) (m : ℕ) (c : K.RealizationCell m) : L.RealizationCell m :=
  c.map φ hφ.injective.injOn

private lemma cellMap_face {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : StrictMono φ) (m : ℕ) (c : K.RealizationCell m) :
    (cellMap φ hφ m c).1.1 = Finset.image φ c.1.1 := by
  rw [cellMap, AbstractSimplicialComplex.RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]

private lemma cellMap_injective {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : StrictMono φ) (m : ℕ) :
    Function.Injective (cellMap φ hφ m) := fun c₁ c₂ h ↦ by
  apply AbstractSimplicialComplex.RealizationCell.ext
  have h1 : (cellMap φ hφ m c₁).1.1 = (cellMap φ hφ m c₂).1.1 := congrArg (·.1.1) h
  rw [cellMap_face, cellMap_face] at h1
  exact Finset.image_injective hφ.injective h1

private lemma exists_cell_of_subset_active {ι : Type*} [LinearOrder ι]
    {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) (m : ℕ)
    (c : Q.toActiveComplex.RealizationCell m)
    (hc : c.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ P) :
    ∃ c' : P.toActiveComplex.RealizationCell m,
      cellMap (activeComplexInclusion hPQ) (strictMono_activeComplexInclusion hPQ) m c' = c := by
  let : DecidableEq Q.ActiveVertex := LinearOrder.toDecidableEq
  let τ : Finset ι := c.1.1.map ⟨Subtype.val, Subtype.val_injective⟩
  let fP : ↥τ ↪ P.ActiveVertex :=
    ⟨fun v ↦ ⟨v.1, singleton_mem_of_mem hc v.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let σP : Finset P.ActiveVertex := τ.attach.map fP
  have hσP : σP ∈ P.toActiveComplex := by
    rw [mem_toActiveComplex_iff]
    have heq : σP.map ⟨Subtype.val, Subtype.val_injective⟩ = τ := by
      refine Finset.ext fun x ↦ ?_
      simp only [σP, fP, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩; exact hv
      · intro hx; exact ⟨⟨x, singleton_mem_of_mem hc hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    rwa [heq]
  refine ⟨⟨⟨σP, hσP⟩, by rw [Finset.card_map, Finset.card_attach, Finset.card_map]; exact c.2⟩,
    AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  rw [cellMap_face]
  apply Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.ext fun x ↦ ?_
  simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk, σP, fP,
    Finset.mem_attach, true_and]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩, rfl⟩
    exact Finset.mem_map.mp hv
  · rintro ⟨v, hv, rfl⟩
    have hvτ : v.1 ∈ τ := Finset.mem_map.mpr ⟨v, hv, rfl⟩
    exact ⟨activeComplexInclusion hPQ (fP ⟨v.1, hvτ⟩),
      ⟨fP ⟨v.1, hvτ⟩, ⟨⟨v.1, hvτ⟩, rfl⟩, rfl⟩, rfl⟩

private lemma orderedSimplicialChain_map_eq_mapDomain {ι κ : Type u}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : StrictMono φ) (m : ℕ) (x : K.RealizationCell m →₀ R) :
    TauCeti.OrderedSimplicialChain.map R φ m x =
      Finsupp.mapDomain (cellMap φ hφ m) x := by
  have hlin : TauCeti.OrderedSimplicialChain.map R φ m =
      Finsupp.lmapDomain R R (cellMap φ hφ m) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply,
      TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn φ c (hφ.strictMonoOn _) 1,
      LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rfl
  exact LinearMap.congr_fun hlin x

/-- The Mayer–Vietoris short complex of augmented ordered simplicial chain complexes
`C̃_*(A ⊓ B; R) ⟶ C̃_*(A; R) ⊞ C̃_*(B; R) ⟶ C̃_*(A ⊔ B; R)`. -/
def mayerVietorisShortComplex {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  let iA := activeComplexInclusion (inf_le_left : A ⊓ B ≤ A)
  let iB := activeComplexInclusion (inf_le_right : A ⊓ B ≤ B)
  let jA := activeComplexInclusion (le_sup_left : A ≤ A ⊔ B)
  let jB := activeComplexInclusion (le_sup_right : B ≤ A ⊔ B)
  ShortComplex.mk
    (Limits.biprod.lift
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R iA)
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R iB))
    (Limits.biprod.desc
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R jA)
      (-PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R jB))
    (by
      rw [Limits.biprod.lift_desc, CategoryTheory.Preadditive.comp_neg,
        ← PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_comp
          R iA jA,
        ← PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_comp
          R iB jB,
        activeComplexInclusion_comp inf_le_left le_sup_left,
        activeComplexInclusion_comp inf_le_right le_sup_right, add_neg_cancel])

/-- Left object `X₁` of `PreAbstractSimplicialComplex.mayerVietorisShortComplex`. -/
@[simp]
theorem mayerVietorisShortComplex_X₁ {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (mayerVietorisShortComplex A B R).X₁ =
      PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        (A ⊓ B).toActiveComplex R := by rfl

/-- Middle object `X₂` of `PreAbstractSimplicialComplex.mayerVietorisShortComplex`. -/
@[simp]
theorem mayerVietorisShortComplex_X₂ {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (mayerVietorisShortComplex A B R).X₂ =
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          A.toActiveComplex R ⊞
        PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          B.toActiveComplex R) := by rfl

/-- Right object `X₃` of `PreAbstractSimplicialComplex.mayerVietorisShortComplex`. -/
@[simp]
theorem mayerVietorisShortComplex_X₃ {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (mayerVietorisShortComplex A B R).X₃ =
      PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        (A ⊔ B).toActiveComplex R := by rfl

private lemma shortExact_biprod_lift_desc {R : Type v} [Ring R]
    {M₀ M₁ M₂ M₃ : ModuleCat.{w} R}
    (f₁ : M₀ ⟶ M₁) (f₂ : M₀ ⟶ M₂) (g₁ : M₁ ⟶ M₃) (g₂ : M₂ ⟶ M₃)
    (hcomm : f₁ ≫ g₁ = f₂ ≫ g₂) (hinj : Function.Injective f₁)
    (hexact : ∀ (u : M₁) (v : M₂), g₁ u = g₂ v → ∃ x : M₀, f₁ x = u ∧ f₂ x = v)
    (hsurj : ∀ z : M₃, ∃ (u : M₁) (v : M₂), g₁ u - g₂ v = z) :
    (ShortComplex.mk (Limits.biprod.lift f₁ f₂) (Limits.biprod.desc g₁ (-g₂)) (by
      rw [Limits.biprod.lift_desc, CategoryTheory.Preadditive.comp_neg, hcomm,
        add_neg_cancel])).ShortExact := by
  have hdesc : ∀ (u : M₁) (v : M₂),
      (Limits.biprod.desc g₁ (-g₂))
        ((Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂) u + (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂) v) =
      g₁ u - g₂ v := fun u v ↦ by
    rw [map_add, ← CategoryTheory.comp_apply, Limits.biprod.inl_desc,
      ← CategoryTheory.comp_apply, Limits.biprod.inr_desc]
    change g₁ u + -(g₂ v) = g₁ u - g₂ v; rw [← sub_eq_add_neg]
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro y
    have hydecomp : (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁) y) +
        (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ((Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂) y) = y := by
      have htot := ConcreteCategory.congr_hom (Limits.biprod.total (X := M₁) (Y := M₂)) y
      change (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁) y) +
        (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ((Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂) y) = y at htot
      exact htot
    constructor
    · intro hy; change (Limits.biprod.desc g₁ (-g₂)) y = 0 at hy
      rw [← hydecomp, hdesc, sub_eq_zero] at hy
      obtain ⟨x, hx1, hx2⟩ := hexact ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁) y)
        ((Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂) y) hy
      refine ⟨x, ?_⟩; change (Limits.biprod.lift f₁ f₂) x = y
      have hfx := ConcreteCategory.congr_hom (Limits.biprod.total (X := M₁) (Y := M₂))
        ((Limits.biprod.lift f₁ f₂) x)
      change (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂)
        (((Limits.biprod.lift f₁ f₂) ≫ (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁)) x) +
        (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂)
        (((Limits.biprod.lift f₁ f₂) ≫ (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂)) x) =
        (Limits.biprod.lift f₁ f₂) x at hfx
      rw [Limits.biprod.lift_fst, Limits.biprod.lift_snd] at hfx
      rw [← hfx, hx1, hx2, hydecomp]
    · rintro ⟨x, rfl⟩
      change (Limits.biprod.desc g₁ (-g₂)) ((Limits.biprod.lift f₁ f₂) x) = 0
      rw [← CategoryTheory.comp_apply, Limits.biprod.lift_desc, CategoryTheory.Preadditive.comp_neg,
        hcomm, add_neg_cancel]; rfl
  · intro x₁ x₂ hx; apply hinj
    have hfst := congrArg (fun w ↦ (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁) w) hx
    simpa [← CategoryTheory.comp_apply] using hfst
  · intro z; obtain ⟨u, v, huv⟩ := hsurj z
    refine ⟨(Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂) u + (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂) v, ?_⟩
    change (Limits.biprod.desc g₁ (-g₂))
      ((Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂) u + (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂) v) = z
    rw [hdesc, huv]

private lemma mayerVietorisShortComplex_shortExact_succ {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (m : ℕ)
    (iA : @SimplicialMap (A ⊓ B).ActiveVertex A.ActiveVertex
      (@LinearOrder.toDecidableEq A.ActiveVertex _)
      (A ⊓ B).toActiveComplex.toPreAbstractSimplicialComplex
      A.toActiveComplex.toPreAbstractSimplicialComplex)
    (iB : @SimplicialMap (A ⊓ B).ActiveVertex B.ActiveVertex
      (@LinearOrder.toDecidableEq B.ActiveVertex _)
      (A ⊓ B).toActiveComplex.toPreAbstractSimplicialComplex
      B.toActiveComplex.toPreAbstractSimplicialComplex)
    (jA : @SimplicialMap A.ActiveVertex (A ⊔ B).ActiveVertex
      (@LinearOrder.toDecidableEq (A ⊔ B).ActiveVertex _)
      A.toActiveComplex.toPreAbstractSimplicialComplex
      (A ⊔ B).toActiveComplex.toPreAbstractSimplicialComplex)
    (jB : @SimplicialMap B.ActiveVertex (A ⊔ B).ActiveVertex
      (@LinearOrder.toDecidableEq (A ⊔ B).ActiveVertex _)
      B.toActiveComplex.toPreAbstractSimplicialComplex
      (A ⊔ B).toActiveComplex.toPreAbstractSimplicialComplex)
    (hiA_eq : iA = activeComplexInclusion inf_le_left)
    (hiB_eq : iB = activeComplexInclusion inf_le_right)
    (hjA_eq : jA = activeComplexInclusion le_sup_left)
    (hjB_eq : jB = activeComplexInclusion le_sup_right)
    (hcomm' : (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R iA m) :
        ModuleCat.of R ((A ⊓ B).toActiveComplex.RealizationCell m →₀ R) ⟶ _) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R jA m) =
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R iB m) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R jB m)) :
    (ShortComplex.mk
      (Limits.biprod.lift
        (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R iA m) :
          ModuleCat.of R ((A ⊓ B).toActiveComplex.RealizationCell m →₀ R) ⟶ _)
        (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R iB m)))
      (Limits.biprod.desc
        (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R jA m) :
          ModuleCat.of R (A.toActiveComplex.RealizationCell m →₀ R) ⟶ _)
        (-ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R jB m)))
      (by
        rw [Limits.biprod.lift_desc, CategoryTheory.Preadditive.comp_neg, hcomm',
          add_neg_cancel])).ShortExact := by
  subst hiA_eq hiB_eq hjA_eq hjB_eq
  let _ : DecidableEq A.ActiveVertex := LinearOrder.toDecidableEq
  let _ : DecidableEq B.ActiveVertex := LinearOrder.toDecidableEq
  let _ : DecidableEq (A ⊔ B).ActiveVertex := LinearOrder.toDecidableEq
  have hiA := strictMono_activeComplexInclusion (inf_le_left : A ⊓ B ≤ A)
  have hiB := strictMono_activeComplexInclusion (inf_le_right : A ⊓ B ≤ B)
  have hjA := strictMono_activeComplexInclusion (le_sup_left : A ≤ A ⊔ B)
  have hjB := strictMono_activeComplexInclusion (le_sup_right : B ≤ A ⊔ B)
  let fA := cellMap _ hiA m; let fB := cellMap _ hiB m
  let gA := cellMap _ hjA m; let gB := cellMap _ hjB m
  have hfA := cellMap_injective _ hiA m
  have hgA := cellMap_injective _ hjA m
  have hgB := cellMap_injective _ hjB m
  have hgcomp : gA ∘ fA = gB ∘ fB := funext fun c ↦ by
    apply AbstractSimplicialComplex.RealizationCell.ext
    simp only [Function.comp_apply, gA, fA, gB, fB, cellMap_face, Finset.image_image]
    rfl
  have hrange_union : ∀ c : (A ⊔ B).toActiveComplex.RealizationCell m,
      c ∈ Set.range gA ∨ c ∈ Set.range gB := fun c ↦
    ((mem_sup).mp c.1.2).elim
      (fun h ↦ Or.inl (exists_cell_of_subset_active le_sup_left m c h))
      (fun h ↦ Or.inr (exists_cell_of_subset_active le_sup_right m c h))
  have hinter_cells : ∀ a b, gA a = gB b → ∃ c, fA c = a ∧ fB c = b := fun a b hab ↦ by
    have hab_val := congrArg (fun x ↦ x.1.1.map ⟨Subtype.val, Subtype.val_injective⟩) hab
    have hτA_eq : (gA a).1.1.map ⟨Subtype.val, Subtype.val_injective⟩ =
        a.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      dsimp only [gA]; rw [cellMap_face]
      refine Finset.ext fun x ↦ ?_
      simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hux⟩; exact ⟨u, hu, hux⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨activeComplexInclusion le_sup_left u, ⟨u, hu, rfl⟩, rfl⟩
    have hτB_eq : (gB b).1.1.map ⟨Subtype.val, Subtype.val_injective⟩ =
        b.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      dsimp only [gB]; rw [cellMap_face]
      refine Finset.ext fun x ↦ ?_
      simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hux⟩; exact ⟨u, hu, hux⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨activeComplexInclusion le_sup_right u, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨c, hcA⟩ := exists_cell_of_subset_active inf_le_left m a
      ⟨a.1.2, by rw [← hτA_eq, hab_val, hτB_eq]; exact b.1.2⟩
    have hcA' : fA c = a := hcA
    exact ⟨c, hcA, hgB ((congrFun hgcomp c).symm.trans (by
      dsimp only [Function.comp_apply]; rw [hcA', hab]))⟩
  refine shortExact_biprod_lift_desc _ _ _ _ hcomm'
    (fun x₁ x₂ hx ↦ Finsupp.mapDomain_injective hfA (by
      simpa [orderedSimplicialChain_map_eq_mapDomain R _ hiA m] using hx)) ?_ ?_
  · intro u v huv
    change TauCeti.OrderedSimplicialChain.map R _ m u =
      TauCeti.OrderedSimplicialChain.map R _ m v at huv
    rw [orderedSimplicialChain_map_eq_mapDomain R _ hjA m,
      orderedSimplicialChain_map_eq_mapDomain R _ hjB m] at huv
    let x : (A ⊓ B).toActiveComplex.RealizationCell m →₀ R := u.comapDomain fA hfA.injOn
    have hxA : Finsupp.mapDomain fA x = u := by
      refine Finsupp.mapDomain_comapDomain fA hfA u fun a ha ↦ ?_
      have hga : Finsupp.mapDomain gA u (gA a) ≠ 0 := by
        rw [Finsupp.mapDomain_apply_of_injective hgA]
        exact Finsupp.mem_support_iff.mp ha
      rw [huv] at hga
      obtain ⟨b, _, hab⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hga))
      obtain ⟨c, rfl, _⟩ := hinter_cells a b hab.symm; exact Set.mem_range_self c
    have hxB : Finsupp.mapDomain fB x = v := by
      apply Finsupp.mapDomain_injective hgB
      rw [← Finsupp.mapDomain_comp, ← hgcomp, Finsupp.mapDomain_comp, hxA, huv]
    exact ⟨x, (orderedSimplicialChain_map_eq_mapDomain R _ hiA m x).trans hxA,
      (orderedSimplicialChain_map_eq_mapDomain R _ hiB m x).trans hxB⟩
  · intro z
    let u : A.toActiveComplex.RealizationCell m →₀ R := z.comapDomain gA hgA.injOn
    let r : (A ⊔ B).toActiveComplex.RealizationCell m →₀ R := z - Finsupp.mapDomain gA u
    let v : B.toActiveComplex.RealizationCell m →₀ R := -(r.comapDomain gB hgB.injOn)
    have hrv : Finsupp.mapDomain gB (r.comapDomain gB hgB.injOn) = r := by
      refine Finsupp.mapDomain_comapDomain gB hgB r fun c hc ↦ ?_
      rcases hrange_union c with ⟨a, rfl⟩ | hB
      · exfalso; apply Finsupp.mem_support_iff.mp hc
        simp only [r, Finsupp.coe_sub, Pi.sub_apply]
        rw [Finsupp.mapDomain_apply_of_injective hgA, Finsupp.comapDomain_apply, sub_self]
      · exact hB
    refine ⟨u, v, ?_⟩
    change TauCeti.OrderedSimplicialChain.map R _ m u -
      TauCeti.OrderedSimplicialChain.map R _ m v = z
    rw [orderedSimplicialChain_map_eq_mapDomain R _ hjA m,
      orderedSimplicialChain_map_eq_mapDomain R _ hjB m]
    have hneg : Finsupp.mapDomain gB v =
        -Finsupp.mapDomain gB (r.comapDomain gB hgB.injOn) :=
      (Finsupp.lmapDomain R R gB).map_neg _
    rw [hneg, hrv, sub_neg_eq_add, add_sub_cancel]

/-- **Short Exactness of the Mayer–Vietoris Sequence.** For any two simplicial precomplexes `A` and
`B`, `mayerVietorisShortComplex A B R` is short exact in `ChainComplex (ModuleCat R) ℕ`. -/
theorem mayerVietorisShortComplex_shortExact {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (mayerVietorisShortComplex A B R).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  let iA := activeComplexInclusion (inf_le_left : A ⊓ B ≤ A)
  let iB := activeComplexInclusion (inf_le_right : A ⊓ B ≤ B)
  let jA := activeComplexInclusion (le_sup_left : A ≤ A ⊔ B)
  let jB := activeComplexInclusion (le_sup_right : B ≤ A ⊔ B)
  let φA := PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R iA
  let φB := PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R iB
  let ψA := PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R jA
  let ψB := PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap R jB
  have hcomm : φA.f n ≫ ψA.f n = φB.f n ≫ ψB.f n := by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
      ← PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_comp R iA jA,
      ← PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_comp R iB jB,
      activeComplexInclusion_comp inf_le_left le_sup_left,
      activeComplexInclusion_comp inf_le_right le_sup_right]
  let S' : ShortComplex (ModuleCat.{max u v} R) :=
    ShortComplex.mk (Limits.biprod.lift (φA.f n) (φB.f n))
      (Limits.biprod.desc (ψA.f n) (-ψB.f n))
      (by rw [Limits.biprod.lift_desc, CategoryTheory.Preadditive.comp_neg, hcomm, add_neg_cancel])
  let e₂ : ((mayerVietorisShortComplex A B R).map
      (HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ) n)).X₂ ≅ S'.X₂ :=
    HomologicalComplex.biprodXIso
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        A.toActiveComplex R)
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        B.toActiveComplex R) n
  have hg_eval : S'.g = e₂.inv ≫ ((mayerVietorisShortComplex A B R).map
      (HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ) n)).g ≫
      (Iso.refl _).hom := by
    apply Limits.biprod.hom_ext'
    · simp only [mayerVietorisShortComplex, S', e₂, ψA, ShortComplex.map_g,
        HomologicalComplex.eval_map, Category.comp_id, Iso.refl_hom, Limits.biprod.inl_desc,
        HomologicalComplex.inl_biprodXIso_inv_assoc]
      rw [← HomologicalComplex.comp_f, Limits.biprod.inl_desc]
    · simp only [mayerVietorisShortComplex, S', e₂, ψB, ShortComplex.map_g,
        HomologicalComplex.eval_map, Category.comp_id, Iso.refl_hom, Limits.biprod.inr_desc,
        HomologicalComplex.inr_biprodXIso_inv_assoc]
      rw [← HomologicalComplex.comp_f, Limits.biprod.inr_desc]; rfl
  have hiso : ((mayerVietorisShortComplex A B R).map
      (HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ) n)) ≅ S' := by
    refine ShortComplex.isoMk (Iso.refl _) e₂ (Iso.refl _) ?_ ((Iso.eq_inv_comp e₂).mp hg_eval)
    apply Limits.biprod.hom_ext
    · simp only [mayerVietorisShortComplex, S', e₂, φA, ShortComplex.map_f,
        HomologicalComplex.eval_map, Category.id_comp, Iso.refl_hom, Limits.biprod.lift_fst,
        Category.assoc, HomologicalComplex.biprodXIso_hom_fst]
      rw [← HomologicalComplex.comp_f, Limits.biprod.lift_fst]
    · simp only [mayerVietorisShortComplex, S', e₂, φB, ShortComplex.map_f,
        HomologicalComplex.eval_map, Category.id_comp, Iso.refl_hom, Limits.biprod.lift_snd,
        Category.assoc, HomologicalComplex.biprodXIso_hom_snd]
      rw [← HomologicalComplex.comp_f, Limits.biprod.lift_snd]
  rw [ShortComplex.shortExact_iff_of_iso hiso]
  cases n with
  | zero =>
    have : IsIso (φA.f 0) := by
      rw [PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_f_zero]
      infer_instance
    have : IsIso (ψA.f 0) := by
      rw [PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_f_zero]
      infer_instance
    have : IsIso (ψB.f 0) := by
      rw [PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_f_zero]
      infer_instance
    refine shortExact_biprod_lift_desc (φA.f 0) (φB.f 0) (ψA.f 0) (ψB.f 0) hcomm
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
      (fun u v huv ↦ ⟨(inv (φA.f 0)) u, ?_,
        (ModuleCat.mono_iff_injective (ψB.f 0)).mp inferInstance ?_⟩)
      (fun z ↦ ⟨(inv (ψA.f 0)) z, 0, ?_⟩)
    · rw [← CategoryTheory.comp_apply, IsIso.inv_hom_id, CategoryTheory.id_apply]
    · rw [← CategoryTheory.comp_apply, ← hcomm, CategoryTheory.comp_apply,
        ← CategoryTheory.comp_apply (inv (φA.f 0)), IsIso.inv_hom_id,
        CategoryTheory.id_apply, huv]
    · rw [map_zero, sub_zero, ← CategoryTheory.comp_apply, IsIso.inv_hom_id,
        CategoryTheory.id_apply]
  | succ m =>
    let eAB := eqToIso
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex_X
        (A ⊓ B).toActiveComplex R (m + 1))
    let eA := eqToIso
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex_X
        A.toActiveComplex R (m + 1))
    let eB := eqToIso
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex_X
        B.toActiveComplex R (m + 1))
    let eAuB := eqToIso
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex_X
        (A ⊔ B).toActiveComplex R (m + 1))
    let φA' : ModuleCat.of R ((A ⊓ B).toActiveComplex.RealizationCell m →₀ R) ⟶
        ModuleCat.of R (A.toActiveComplex.RealizationCell m →₀ R) :=
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R iA m)
    let φB' : ModuleCat.of R ((A ⊓ B).toActiveComplex.RealizationCell m →₀ R) ⟶
        ModuleCat.of R (B.toActiveComplex.RealizationCell m →₀ R) :=
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R iB m)
    let ψA' : ModuleCat.of R (A.toActiveComplex.RealizationCell m →₀ R) ⟶
        ModuleCat.of R ((A ⊔ B).toActiveComplex.RealizationCell m →₀ R) :=
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R jA m)
    let ψB' : ModuleCat.of R (B.toActiveComplex.RealizationCell m →₀ R) ⟶
        ModuleCat.of R ((A ⊔ B).toActiveComplex.RealizationCell m →₀ R) :=
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R jB m)
    have hcomm' : φA' ≫ ψA' = φB' ≫ ψB' := by
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
        ← TauCeti.OrderedSimplicialChain.map_comp, ← TauCeti.OrderedSimplicialChain.map_comp,
        activeComplexInclusion_comp inf_le_left le_sup_left,
        activeComplexInclusion_comp inf_le_right le_sup_right]
    let S'' : ShortComplex (ModuleCat.{max u v} R) :=
      ShortComplex.mk (Limits.biprod.lift φA' φB') (Limits.biprod.desc ψA' (-ψB'))
        (by
          rw [Limits.biprod.lift_desc, CategoryTheory.Preadditive.comp_neg, hcomm',
            add_neg_cancel])
    have hiso' : S' ≅ S'' := by
      refine ShortComplex.isoMk eAB (Limits.biprod.mapIso eA eB) eAuB
        (by
          apply Limits.biprod.hom_ext <;>
            simp only [S', S'', φA, φA', φB, φB',
              PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_f_succ,
              Category.assoc, Limits.biprod.mapIso_hom, Limits.biprod.map_fst,
              Limits.biprod.lift_fst, Limits.biprod.lift_fst_assoc, Limits.biprod.map_snd,
              Limits.biprod.lift_snd, Limits.biprod.lift_snd_assoc] <;>
          · rw [eqToHom_symm_comp_eqToIso, Category.comp_id]; rfl)
        (by
          apply Limits.biprod.hom_ext' <;>
            simp only [S', S'', ψA, ψA', ψB, ψB',
              PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap_f_succ,
              Category.assoc, Limits.biprod.mapIso_hom, Limits.biprod.inl_map_assoc,
              Limits.biprod.inl_desc, Limits.biprod.inl_desc_assoc, Limits.biprod.inr_map_assoc,
              Limits.biprod.inr_desc, Limits.biprod.inr_desc_assoc,
              CategoryTheory.Preadditive.comp_neg, CategoryTheory.Preadditive.neg_comp] <;>
          · rw [eqToHom_symm_comp_eqToIso, Category.comp_id]; rfl)
    rw [ShortComplex.shortExact_iff_of_iso hiso']
    exact mayerVietorisShortComplex_shortExact_succ A B R m iA iB jA jB rfl rfl rfl rfl hcomm'

private lemma isZero_augmentedHomology_zero_of_nonempty {ι : Type u} [LinearOrder ι]
    (P : PreAbstractSimplicialComplex ι) (hP : P.faces.Nonempty) (R : Type v) [Ring R] :
    Limits.IsZero
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        P.toActiveComplex R).homology 0) := by
  obtain ⟨σ, hσ⟩ := hP; obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces hσ).1
  let v₀ : P.ActiveVertex := ⟨v, singleton_mem_of_mem hσ hv⟩
  let C :=
    PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex P.toActiveComplex R
  have hsurj : Function.Surjective (C.d 1 0).hom := fun z ↦ by
    let c : P.toActiveComplex.RealizationCell 0 :=
      AbstractSimplicialComplex.RealizationCell.vertex P.toActiveComplex v₀
    let z' : PaperLib.AbstractSimplicialComplex.AugmentedChain P.toActiveComplex R 0 := z
    refine ⟨Finsupp.single c (z' PUnit.unit), ?_⟩
    change PaperLib.AbstractSimplicialComplex.augmentedChainBoundary P.toActiveComplex R 0
      (Finsupp.single c (z' PUnit.unit)) = z'
    rw [PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_zero,
      Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.ext fun p ↦ by cases p; exact Finsupp.single_eq_same
  have : Epi (C.d 1 0) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  have : IsIso (C.iCycles 0) :=
    (HomologicalComplex.iCyclesIso C 0 0 (by simp) (by simp)).isIso_hom
  have : Epi (C.toCycles 1 0) := by
    rw [show C.toCycles 1 0 = C.d 1 0 ≫ inv (C.iCycles 0) by
      rw [IsIso.eq_comp_inv, HomologicalComplex.toCycles_i]]
    infer_instance
  have hpi_zero : C.homologyπ 0 = 0 := by
    rw [← cancel_epi (C.toCycles 1 0), HomologicalComplex.toCycles_comp_homologyπ,
      CategoryTheory.Limits.comp_zero]
  exact (Limits.IsZero.iff_id_eq_zero (C.homology 0)).mpr (by
    rw [← cancel_epi (C.homologyπ 0), hpi_zero, CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero])

private lemma isZero_reducedSimplicialHomology_of_eq_bot {ι : Type u} [LinearOrder ι]
    {P : PreAbstractSimplicialComplex ι} (hP : P = ⊥) (R : Type v) [Ring R] (d : ℕ) :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology P.toActiveComplex R d) := by
  subst hP
  have : IsEmpty ((⊥ : PreAbstractSimplicialComplex ι).toActiveComplex.RealizationCell d) :=
    ⟨fun c ↦ ((⊥ : PreAbstractSimplicialComplex ι).toActiveComplex.isRelLowerSet_faces
      c.1.2).1.elim fun v _ ↦ v.2⟩
  have : Subsingleton
      (PaperLib.AbstractSimplicialComplex.AugmentedChain
        (⊥ : PreAbstractSimplicialComplex ι).toActiveComplex R (d + 1)) :=
    inferInstance
  have : Subsingleton
      (LinearMap.ker (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary
        (⊥ : PreAbstractSimplicialComplex ι).toActiveComplex R d)) := inferInstance
  exact (PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient
    (⊥ : PreAbstractSimplicialComplex ι).toActiveComplex R d).toEquiv.subsingleton

private def augmentedHomologyZeroIsoOfEqBot {ι : Type u} [LinearOrder ι]
    {P : PreAbstractSimplicialComplex ι} (hP : P = ⊥) (R : Type v) [Ring R] :
    ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        P.toActiveComplex R).homology 0) ≅
      ModuleCat.of R (ULift.{u} R) := by
  subst hP
  let K := (⊥ : PreAbstractSimplicialComplex ι).toActiveComplex
  let C := PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex K R
  have : IsEmpty (K.RealizationCell 0) :=
    ⟨fun c ↦ (K.isRelLowerSet_faces c.1.2).1.elim fun v _ ↦ v.2⟩
  have : Subsingleton (K.RealizationCell 0 →₀ R) := inferInstance
  have hd10 : C.d 1 0 = 0 := by
    ext x
    have hx0 : x = 0 := Subsingleton.elim (α := K.RealizationCell 0 →₀ R) x 0
    rw [hx0, map_zero, map_zero]
  have eH0 : C.homology 0 ≅ C.X 0 :=
    ShortComplex.homologyMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫
      (ShortComplex.HomologyData.ofZeros _ hd10 (C.shape 0 0 (by simp))).left.homologyIso
  let eLin : (PUnit.{u + 1} →₀ R) ≃ₗ[R] ULift.{u} R :=
    { toFun := fun f ↦ ⟨f PUnit.unit⟩, invFun := fun r ↦ Finsupp.single PUnit.unit r.down,
      left_inv := fun f ↦ Finsupp.ext fun p ↦ by cases p; exact Finsupp.single_eq_same,
      right_inv := fun r ↦ by cases r; exact congrArg ULift.up Finsupp.single_eq_same,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact eH0 ≪≫ eLin.toModuleIso

/-- **Mayer–Vietoris Vanishing-Intersection Isomorphism.** When the intersection `A ⊓ B` has
vanishing reduced homology in degree `d` and either `d = 0` with `A ⊓ B` nonempty or `d = m + 1`
with vanishing reduced homology in degree `m`, the Mayer–Vietoris map induces an isomorphism
`H̃_d(A; R) ⊞ H̃_d(B; R) ≅ H̃_d(A ⊔ B; R)`. -/
def mayerVietorisReducedHomologyIsoRight {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ)
    (hd : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology (A ⊓ B).toActiveComplex R d))
    (hprev : (d = 0 ∧ (A ⊓ B).faces.Nonempty) ∨
      ∃ m, d = m + 1 ∧ Subsingleton
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊓ B).toActiveComplex R m)) :
    ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R d) ⊞
      ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R d) ≅
      ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊔ B).toActiveComplex R d) := by
  have hS := mayerVietorisShortComplex_shortExact A B R
  have hz1 : Limits.IsZero ((mayerVietorisShortComplex A B R).X₁.homology (d + 1)) := by
    rw [mayerVietorisShortComplex_X₁ A B R]
    exact isZero_reducedHomology_of_subsingleton (A ⊓ B).toActiveComplex R d hd
  have hz0 : Limits.IsZero ((mayerVietorisShortComplex A B R).X₁.homology d) := by
    rw [mayerVietorisShortComplex_X₁ A B R]
    rcases hprev with ⟨rfl, hne⟩ | ⟨m, rfl, hm⟩
    · exact isZero_augmentedHomology_zero_of_nonempty (A ⊓ B) hne R
    · exact isZero_reducedHomology_of_subsingleton (A ⊓ B).toActiveComplex R m hm
  have : Mono (HomologicalComplex.homologyMap (mayerVietorisShortComplex A B R).g (d + 1)) :=
    (hS.homology_exact₂ (d + 1)).mono_g (hz1.eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap (mayerVietorisShortComplex A B R).g (d + 1)) :=
    (hS.homology_exact₃ (d + 1) d rfl).epi_f (hz0.eq_of_tgt _ _)
  have : IsIso (HomologicalComplex.homologyMap (mayerVietorisShortComplex A B R).g (d + 1)) :=
    isIso_of_mono_of_epi _
  have eBiprod := additiveMapBiprod (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R)
    (ComplexShape.down ℕ) (d + 1))
    (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex A.toActiveComplex R)
    (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex B.toActiveComplex R)
  exact (Limits.biprod.mapIso
      (moduleCatOfSelfIso
        ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          A.toActiveComplex R).homology (d + 1))).symm
      (moduleCatOfSelfIso
        ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          B.toActiveComplex R).homology (d + 1))).symm) ≪≫
    eBiprod.symm ≪≫ (homologyEqToIso (mayerVietorisShortComplex_X₂ A B R) (d + 1)).symm ≪≫
    asIso (HomologicalComplex.homologyMap (mayerVietorisShortComplex A B R).g (d + 1)) ≪≫
    homologyEqToIso (mayerVietorisShortComplex_X₃ A B R) (d + 1) ≪≫
    moduleCatOfSelfIso
      (((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        (A ⊔ B).toActiveComplex R).homology (d + 1)))

/-- **Mayer–Vietoris Acyclic-Left Gluing Isomorphism.** If `A` and `A ⊓ B` are cones, then
inclusion induces an isomorphism `H̃_d(B; R) ≅ H̃_d(A ⊔ B; R)` in every degree `d : ℕ`. -/
def mayerVietorisReducedHomologyIsoOfAcyclicLeft {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {vA vAB : ι} (hA : IsCone A vA) (hAB : IsCone (A ⊓ B) vAB) (d : ℕ) :
    ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R d) ≅
      ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊔ B).toActiveComplex R d) := by
  have hd : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology (A ⊓ B).toActiveComplex R d) :=
    PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
      (A ⊓ B).toActiveComplex R
      (mem_toActiveComplex_insert_of_isCone hAB LinearOrder.toDecidableEq) d
  have hprev : (d = 0 ∧ (A ⊓ B).faces.Nonempty) ∨
      ∃ m, d = m + 1 ∧ Subsingleton
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊓ B).toActiveComplex R m) := by
    cases d with
    | zero => exact Or.inl ⟨rfl, ⟨{vAB}, hAB.apex_mem⟩⟩
    | succ m =>
      exact Or.inr ⟨m, rfl,
        PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
          (A ⊓ B).toActiveComplex R
          (mem_toActiveComplex_insert_of_isCone hAB LinearOrder.toDecidableEq) m⟩
  have hzA : Limits.IsZero (ModuleCat.of R
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R d)) :=
    ModuleCat.isZero_iff_subsingleton.mpr
      (PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
        A.toActiveComplex R
        (mem_toActiveComplex_insert_of_isCone hA LinearOrder.toDecidableEq) d)
  exact biprodInrIsoOfIsZero hzA ≪≫ mayerVietorisReducedHomologyIsoRight A B R d hd hprev

/-- **Order-Free Reduced Betti Gluing under Acyclic Left Piece.** If `A` and `A ⊓ B` are cones,
then `B.toActiveComplex` and `(A ⊔ B).toActiveComplex` have equal order-free reduced Betti numbers
over any division ring `𝔽` in every degree `d : ℕ`. -/
theorem mayerVietoris_orderFreeReducedBetti_eq_of_acyclic_left {ι : Type u} [DecidableEq ι]
    (A B : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽]
    {vA vAB : ι} (hA : IsCone A vA) (hAB : IsCone (A ⊓ B) vAB) (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti B.toActiveComplex 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (A ⊔ B).toActiveComplex 𝔽 d := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hA' : @IsCone ι LinearOrder.toDecidableEq A vA :=
    isCone_congr_decidable (d₁ := ‹DecidableEq ι›) hA
  have hAB' : @IsCone ι LinearOrder.toDecidableEq (A ⊓ B) vAB :=
    isCone_congr_decidable (d₁ := ‹DecidableEq ι›) hAB
  rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber
      B.toActiveComplex,
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber
      (A ⊔ B).toActiveComplex,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def]
  exact (mayerVietorisReducedHomologyIsoOfAcyclicLeft A B 𝔽 hA' hAB' d).toLinearEquiv.finrank_eq

/-- **Mayer–Vietoris Connecting Isomorphism.** If `A` and `B` have vanishing reduced simplicial
homology over `R` in degrees `d` and `d + 1` (with `d ≥ 1 ∨ (A ⊓ B).faces.Nonempty`), then the
Mayer–Vietoris connecting morphism gives an isomorphism
`H̃_{d + 1}(A ⊔ B; R) ≅ H̃_d(A ⊓ B; R)`. -/
def mayerVietorisReducedHomologySuccIso {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ)
    (hA0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R d))
    (hB0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R d))
    (hA1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R (d + 1)))
    (hB1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R (d + 1)))
    (_hne : d ≥ 1 ∨ (A ⊓ B).faces.Nonempty) :
    ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊔ B).toActiveComplex R (d + 1)) ≅
      ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊓ B).toActiveComplex R d) := by
  have hS := mayerVietorisShortComplex_shortExact A B R
  have hz1 : Limits.IsZero ((mayerVietorisShortComplex A B R).X₂.homology (d + 1)) := by
    rw [mayerVietorisShortComplex_X₂ A B R]
    exact isZero_biprod_homology A B R (d + 1)
      (isZero_reducedHomology_of_subsingleton A.toActiveComplex R d hA0)
      (isZero_reducedHomology_of_subsingleton B.toActiveComplex R d hB0)
  have hz2 : Limits.IsZero ((mayerVietorisShortComplex A B R).X₂.homology (d + 2)) := by
    rw [mayerVietorisShortComplex_X₂ A B R]
    exact isZero_biprod_homology A B R (d + 2)
      (isZero_reducedHomology_of_subsingleton A.toActiveComplex R (d + 1) hA1)
      (isZero_reducedHomology_of_subsingleton B.toActiveComplex R (d + 1) hB1)
  have hδ : (mayerVietorisShortComplex A B R).X₃.homology (d + 2) ≅
      (mayerVietorisShortComplex A B R).X₁.homology (d + 1) :=
    hS.δIso (d + 2) (d + 1) rfl hz2 hz1
  exact (moduleCatOfSelfIso
      (((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        (A ⊔ B).toActiveComplex R).homology (d + 2)))).symm ≪≫
    (homologyEqToIso (mayerVietorisShortComplex_X₃ A B R) (d + 2)).symm ≪≫ hδ ≪≫
    homologyEqToIso (mayerVietorisShortComplex_X₁ A B R) (d + 1) ≪≫
    moduleCatOfSelfIso
      (((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        (A ⊓ B).toActiveComplex R).homology (d + 1)))

/-- **Mayer–Vietoris Connecting Linear Equivalence.** Linear equivalence version of
`PreAbstractSimplicialComplex.mayerVietorisReducedHomologySuccIso`. -/
def mayerVietorisReducedHomologySuccLinearEquiv {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ)
    (hA0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R d))
    (hB0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R d))
    (hA1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R (d + 1)))
    (hB1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R (d + 1)))
    (hne : d ≥ 1 ∨ (A ⊓ B).faces.Nonempty) :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (A ⊔ B).toActiveComplex R (d + 1) ≃ₗ[R]
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (A ⊓ B).toActiveComplex R d :=
  (mayerVietorisReducedHomologySuccIso A B R d hA0 hB0 hA1 hB1 hne).toLinearEquiv

/-- **Mayer–Vietoris Disjoint-Union Zeroth Reduced Homology Isomorphism.** If `A` and `B` are
disjoint nonempty precomplexes (`A ⊓ B = ⊥`) with vanishing zeroth reduced simplicial homology,
then `(A ⊔ B).toActiveComplex` has zeroth reduced simplicial homology isomorphic to `ULift.{u} R`
in `ModuleCat R`. -/
def mayerVietorisReducedHomologyZeroIsoOfDisjoint {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (hdisj : A ⊓ B = ⊥) (hA : A.faces.Nonempty) (hB : B.faces.Nonempty)
    (hA0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R 0))
    (hB0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R 0)) :
    ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊔ B).toActiveComplex R 0) ≅
      ModuleCat.of R (ULift.{u} R) := by
  have hS := mayerVietorisShortComplex_shortExact A B R
  have hz0 : Limits.IsZero ((mayerVietorisShortComplex A B R).X₂.homology 0) := by
    rw [mayerVietorisShortComplex_X₂ A B R]
    exact isZero_biprod_homology A B R 0
      (isZero_augmentedHomology_zero_of_nonempty A hA R)
      (isZero_augmentedHomology_zero_of_nonempty B hB R)
  have hz1 : Limits.IsZero ((mayerVietorisShortComplex A B R).X₂.homology 1) := by
    rw [mayerVietorisShortComplex_X₂ A B R]
    exact isZero_biprod_homology A B R 1
      (isZero_reducedHomology_of_subsingleton A.toActiveComplex R 0 hA0)
      (isZero_reducedHomology_of_subsingleton B.toActiveComplex R 0 hB0)
  have hδ : (mayerVietorisShortComplex A B R).X₃.homology 1 ≅
      (mayerVietorisShortComplex A B R).X₁.homology 0 :=
    hS.δIso 1 0 rfl hz1 hz0
  exact (moduleCatOfSelfIso
      (((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        (A ⊔ B).toActiveComplex R).homology 1))).symm ≪≫
    (homologyEqToIso (mayerVietorisShortComplex_X₃ A B R) 1).symm ≪≫ hδ ≪≫
    homologyEqToIso (mayerVietorisShortComplex_X₁ A B R) 0 ≪≫
    augmentedHomologyZeroIsoOfEqBot hdisj R

/-- **Same-Universe Disjoint-Union Zeroth Reduced Homology Isomorphism.** When `R : Type u` is in
the same universe as `ι`, `(A ⊔ B).toActiveComplex` has zeroth reduced simplicial homology
isomorphic to `ModuleCat.of R R`. -/
def mayerVietorisReducedHomologyZeroIsoOfDisjointSameUniverse {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type u) [Ring R]
    (hdisj : A ⊓ B = ⊥) (hA : A.faces.Nonempty) (hB : B.faces.Nonempty)
    (hA0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R 0))
    (hB0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R 0)) :
    ModuleCat.of R
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊔ B).toActiveComplex R 0) ≅
      ModuleCat.of R R :=
  mayerVietorisReducedHomologyZeroIsoOfDisjoint A B R hdisj hA hB hA0 hB0 ≪≫
    (ULift.moduleEquiv : ULift.{u} R ≃ₗ[R] R).toModuleIso

/-- **Linear Equivalence for Disjoint-Union Zeroth Reduced Homology.** Across arbitrary universes,
`PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology (A ⊔ B).toActiveComplex R 0 ≃ₗ[R] R`.
-/
def mayerVietorisReducedHomologyZeroLinearEquivOfDisjoint {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (hdisj : A ⊓ B = ⊥) (hA : A.faces.Nonempty) (hB : B.faces.Nonempty)
    (hA0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R 0))
    (hB0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R 0)) :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (A ⊔ B).toActiveComplex R 0 ≃ₗ[R] R :=
  (mayerVietorisReducedHomologyZeroIsoOfDisjoint A B R hdisj hA hB hA0 hB0).toLinearEquiv.trans
    ULift.moduleEquiv

/-- **Gluing Along Two Disjoint Cones.** If `A` and `B` have vanishing reduced homology in degrees
`0` and `1` and their intersection `A ⊓ B` equals `C₁ ⊔ C₂` for two disjoint cones `C₁ ⊓ C₂ = ⊥`,
then `(A ⊔ B).toActiveComplex` has first reduced simplicial homology linearly equivalent to `R`. -/
def mayerVietorisReducedHomologyOneLinearEquivOfDisjointCones {ι : Type u} [LinearOrder ι]
    (A B C₁ C₂ : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (hA0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R 0))
    (hB0 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R 0))
    (hA1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R 1))
    (hB1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R 1))
    (hinter : A ⊓ B = C₁ ⊔ C₂) (hdisj : C₁ ⊓ C₂ = ⊥)
    {v₁ v₂ : ι} (hC₁ : IsCone C₁ v₁) (hC₂ : IsCone C₂ v₂) :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (A ⊔ B).toActiveComplex R 1 ≃ₗ[R] R := by
  have hne : (A ⊓ B).faces.Nonempty := by
    rw [hinter]; exact ⟨{v₁}, (mem_sup).mpr (Or.inl hC₁.apex_mem)⟩
  have e1 := mayerVietorisReducedHomologySuccLinearEquiv A B R 0 hA0 hB0 hA1 hB1 (Or.inr hne)
  have e0 : PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
      (C₁ ⊔ C₂).toActiveComplex R 0 ≃ₗ[R] R :=
    mayerVietorisReducedHomologyZeroLinearEquivOfDisjoint C₁ C₂ R hdisj
      ⟨{v₁}, hC₁.apex_mem⟩ ⟨{v₂}, hC₂.apex_mem⟩
      (PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
        C₁.toActiveComplex R
        (mem_toActiveComplex_insert_of_isCone hC₁ LinearOrder.toDecidableEq) 0)
      (PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
        C₂.toActiveComplex R
        (mem_toActiveComplex_insert_of_isCone hC₂ LinearOrder.toDecidableEq) 0)
  exact e1.trans (hinter ▸ e0)

/-- **Vanishing of First Reduced Homology for Disjoint Acyclic Unions.** If `A ⊓ B = ⊥` and `A, B`
have vanishing first reduced simplicial homology, then `(A ⊔ B).toActiveComplex` also has
vanishing first reduced simplicial homology. -/
theorem isZero_reducedSimplicialHomology_one_of_disjoint {ι : Type u} [LinearOrder ι]
    (A B : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (hdisj : A ⊓ B = ⊥)
    (hA1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R 1))
    (hB1 : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R 1)) :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (A ⊔ B).toActiveComplex R 1) := by
  have hd1 := isZero_reducedSimplicialHomology_of_eq_bot hdisj R 1
  have hd0 := isZero_reducedSimplicialHomology_of_eq_bot hdisj R 0
  have hiso := mayerVietorisReducedHomologyIsoRight A B R 1 hd1 (Or.inr ⟨0, rfl, hd0⟩)
  have hz : Limits.IsZero
      (ModuleCat.of R
          (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex R 1) ⊞
        ModuleCat.of R
          (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex R 1)) :=
    isZero_biprod_of (ModuleCat.isZero_iff_subsingleton.mpr hA1)
      (ModuleCat.isZero_iff_subsingleton.mpr hB1)
  exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso hiso.symm)

/-- **Inductive Acyclicity for Finite Unions along Acyclic Intersections.** If every piece
`P i` (`i ∈ s`) has vanishing reduced homology in all degrees, and every incremental intersection
`P a ⊓ t.sup P` (`t ⊆ s`, `t.Nonempty`, `a ∈ s`, `a ∉ t`) is nonempty and has vanishing reduced
homology in all degrees, then `(s.sup P).toActiveComplex` has vanishing reduced homology in all
degrees. -/
theorem reducedHomology_finsetSup_eq_zero_of_step {ι : Type u} [LinearOrder ι]
    {κ : Type*} (P : κ → PreAbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (s : Finset κ) (hs : s.Nonempty)
    (h_each : ∀ i ∈ s, ∀ d : ℕ, Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology (P i).toActiveComplex R d))
    (h_inter : ∀ t ⊆ s, t.Nonempty → ∀ a ∈ s, a ∉ t →
      (P a ⊓ t.sup P).faces.Nonempty ∧
        ∀ d : ℕ, Subsingleton
          (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
            (P a ⊓ t.sup P).toActiveComplex R d))
    (d : ℕ) :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (s.sup P).toActiveComplex R d) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · rw [Finset.sup_insert, Finset.sup_empty, sup_bot_eq]
      exact h_each a (Finset.mem_singleton_self a) d
    · have ih_t : ∀ k, Subsingleton
          (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
            (t.sup P).toActiveComplex R k) :=
        fun k ↦ ih ht (fun i hi m ↦ h_each i (Finset.mem_insert_of_mem hi) m)
          (fun u hu hu_ne b hb hbu ↦ h_inter u (hu.trans (Finset.subset_insert a t)) hu_ne b
            (Finset.mem_insert_of_mem hb) hbu) k
      obtain ⟨hne_int, hsub_int⟩ :=
        h_inter t (Finset.subset_insert a t) ht a (Finset.mem_insert_self a t) ha
      have hprev : (d = 0 ∧ (P a ⊓ t.sup P).faces.Nonempty) ∨
          ∃ m, d = m + 1 ∧
            Subsingleton
              (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
                (P a ⊓ t.sup P).toActiveComplex R m) := by
        cases d with
        | zero => exact Or.inl ⟨rfl, hne_int⟩
        | succ m => exact Or.inr ⟨m, rfl, hsub_int m⟩
      have hiso := mayerVietorisReducedHomologyIsoRight (P a) (t.sup P) R d
        (hsub_int d) hprev
      have hz : Limits.IsZero
          (ModuleCat.of R
              (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
                (P a).toActiveComplex R d) ⊞
            ModuleCat.of R
              (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
                (t.sup P).toActiveComplex R d)) :=
        isZero_biprod_of
          (ModuleCat.isZero_iff_subsingleton.mpr (h_each a (Finset.mem_insert_self a t) d))
          (ModuleCat.isZero_iff_subsingleton.mpr (ih_t d))
      rw [Finset.sup_insert]
      exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso hiso.symm)

/-- **Inductive Acyclicity for Finite Unions of Cones.** If each `P i` (`i ∈ s`) is a cone and
each incremental intersection `P a ⊓ t.sup P` (`t ⊆ s`, `t.Nonempty`, `a ∈ s`, `a ∉ t`) is a cone,
then `(s.sup P).toActiveComplex` has vanishing reduced homology in all degrees. -/
theorem reducedHomology_finsetSup_eq_zero_of_isCone_step {ι : Type u} [LinearOrder ι]
    {κ : Type*} (P : κ → PreAbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (s : Finset κ) (hs : s.Nonempty)
    (h_each : ∀ i ∈ s, ∃ v, IsCone (P i) v)
    (h_inter : ∀ t ⊆ s, t.Nonempty → ∀ a ∈ s, a ∉ t → ∃ v, IsCone (P a ⊓ t.sup P) v)
    (d : ℕ) :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (s.sup P).toActiveComplex R d) := by
  refine reducedHomology_finsetSup_eq_zero_of_step P R s hs (fun i hi k ↦ ?_)
    (fun t ht ht_ne a ha hat ↦ ?_) d
  · obtain ⟨v, hv⟩ := h_each i hi
    exact PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
      (P i).toActiveComplex R
      (mem_toActiveComplex_insert_of_isCone hv LinearOrder.toDecidableEq) k
  · obtain ⟨v, hv⟩ := h_inter t ht ht_ne a ha hat
    exact ⟨⟨{v}, hv.apex_mem⟩, fun k ↦
      PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
        (P a ⊓ t.sup P).toActiveComplex R
        (mem_toActiveComplex_insert_of_isCone hv LinearOrder.toDecidableEq) k⟩

/-- **Hollow-Triangle Mayer–Vietoris Witness (`Fin 3`).** Decomposing the hollow triangle
`A ⊔ B` on `Fin 3` into the two-edge path `A = simplex {0, 1} ⊔ simplex {1, 2}` (cone with apex
`1`) and the complementary edge `B = simplex {0, 2}` (cone with apex `0`) meets along the disjoint
pair of vertices `A ⊓ B = simplex {0} ⊔ simplex {2}` and yields
`H̃_1(A ⊔ B; ℝ) ≃ₗ[ℝ] ℝ` (`\tilde{β}_1 = 1`). -/
theorem mayerVietoris_fin3_hollow_triangle_witness :
    let A : PreAbstractSimplicialComplex (Fin 3) :=
      simplex ({0, 1} : Finset (Fin 3)) ⊔ simplex ({1, 2} : Finset (Fin 3))
    let B : PreAbstractSimplicialComplex (Fin 3) :=
      simplex ({0, 2} : Finset (Fin 3))
    A ⊓ B = simplex ({0} : Finset (Fin 3)) ⊔ simplex ({2} : Finset (Fin 3)) ∧
    Nonempty
      ((PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (A ⊔ B).toActiveComplex ℝ 1) ≃ₗ[ℝ] ℝ) ∧
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (A ⊔ B).toActiveComplex ℝ 1 = 1 := by
  intro A B
  have hA_cone : IsCone A (1 : Fin 3) := by
    refine ⟨(mem_sup).mpr (Or.inl (mem_simplex.mpr ⟨Finset.singleton_nonempty _, by decide⟩)),
      fun σ hσ ↦ ?_⟩
    rcases (mem_sup).mp hσ with h | h
    · rw [mem_simplex] at h
      exact (mem_sup).mpr (Or.inl (mem_simplex.mpr ⟨Finset.insert_nonempty _ _,
        Finset.insert_subset (by decide) h.2⟩))
    · rw [mem_simplex] at h
      exact (mem_sup).mpr (Or.inr (mem_simplex.mpr ⟨Finset.insert_nonempty _ _,
        Finset.insert_subset (by decide) h.2⟩))
  have hB_cone : IsCone B (0 : Fin 3) :=
    ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty _, by decide⟩, fun σ hσ ↦ by
      rw [mem_simplex] at hσ
      exact mem_simplex.mpr ⟨Finset.insert_nonempty _ _, Finset.insert_subset (by decide) hσ.2⟩⟩
  have hC0 : IsCone (simplex ({0} : Finset (Fin 3))) (0 : Fin 3) :=
    ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty _, by decide⟩, fun σ hσ ↦ by
      rw [mem_simplex] at hσ
      exact mem_simplex.mpr ⟨Finset.insert_nonempty _ _, Finset.insert_subset (by decide) hσ.2⟩⟩
  have hC2 : IsCone (simplex ({2} : Finset (Fin 3))) (2 : Fin 3) :=
    ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty _, by decide⟩, fun σ hσ ↦ by
      rw [mem_simplex] at hσ
      exact mem_simplex.mpr ⟨Finset.insert_nonempty _ _, Finset.insert_subset (by decide) hσ.2⟩⟩
  have hinter : A ⊓ B = simplex ({0} : Finset (Fin 3)) ⊔ simplex ({2} : Finset (Fin 3)) := by
    refine SetLike.ext fun σ ↦ ?_
    simp only [A, B, mem_inf, mem_sup, mem_simplex]
    decide +revert
  have hdisj : simplex ({0} : Finset (Fin 3)) ⊓ simplex ({2} : Finset (Fin 3)) = ⊥ := by
    refine SetLike.ext fun σ ↦ ?_
    simp only [mem_inf, mem_simplex]
    change _ ↔ False
    decide +revert
  have hA_sub : ∀ d, Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A.toActiveComplex ℝ d) :=
    fun d ↦
      PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
        A.toActiveComplex ℝ
        (mem_toActiveComplex_insert_of_isCone hA_cone LinearOrder.toDecidableEq) d
  have hB_sub : ∀ d, Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology B.toActiveComplex ℝ d) :=
    fun d ↦
      PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
        B.toActiveComplex ℝ
        (mem_toActiveComplex_insert_of_isCone hB_cone LinearOrder.toDecidableEq) d
  let e := mayerVietorisReducedHomologyOneLinearEquivOfDisjointCones A B
    (simplex ({0} : Finset (Fin 3))) (simplex ({2} : Finset (Fin 3))) ℝ
    (hA_sub 0) (hB_sub 0) (hA_sub 1) (hB_sub 1) hinter hdisj hC0 hC2
  refine ⟨hinter, ⟨e⟩, ?_⟩
  rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber
      (A ⊔ B).toActiveComplex,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def, e.finrank_eq, Module.finrank_self]

end MayerVietoris

end PreAbstractSimplicialComplex

end
