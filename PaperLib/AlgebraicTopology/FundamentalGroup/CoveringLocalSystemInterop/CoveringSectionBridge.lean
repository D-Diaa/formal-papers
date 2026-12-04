/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import TauCeti.Topology.Covering.AssociatedBundle
public import TauCeti.Topology.Covering.Category
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.HomotopyEquiv
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Retraction
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

/-!
# Sheaves of covering sections, flat associated sections, and simplicial open stars

This module bridges three interrelated perspectives on covering spaces and local systems under
standard Lean axioms:

1. **Sheaves of continuous local sections (`sheafOfSectionsOfCovering`)**: Continuous local
   sections of `p : TauCeti.CoveringSpace X` form a functorial sheaf of types on `X`, unique on
   connected opens, locally equivalent to `LocallyConstant V F`, and isomorphic to
   `TopCat.locallyConstantPresheaf X R` for `X × R → X`.
2. **Associated vector bundle sections (`associatedSectionEquivEquivariantMap`)**: For
   `hp : IsQuotientCoveringMap p G` and `ρ : G →* (F →L[𝕜] F)ˣ`, `hp.associatedSectionEquiv ρ`
   refines to `𝕜`-linear equivalences identifying sections, continuous sections, and flat
   sections with `G`-equivariant maps, continuous `G`-equivariant maps, and locally constant
   `G`-equivariant maps (and `G`-fixed vectors when `E` is connected), plus `characterCore`
   and `ρ = 1` compatibility.
3. **Simplicial realizations and open stars (`simplicialRealization_star_locallyConnected`)**:
   Standard simplices and `AbstractSimplicialComplex.Realization K` are locally path-connected
   and locally connected; every open star `K.openStarRealization v` is open, locally connected,
   path-connected, contractible, and trivializes every covering map over `Realization K`.
-/

public section

noncomputable section

open Bundle CategoryTheory Opposite Set TopologicalSpace Topology

namespace AlgebraicTopology.CoveringSpanierInterop

section CoveringSheaf

universe u v w

/-- The first projection `Prod.fst : X × F → X` is evenly covered when `F` is discrete. -/
theorem covering_isEvenlyCovered_prodFst (X : Type v) (F : Type w)
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] (x : X) :
    IsEvenlyCovered (Prod.fst : X × F → X) x F :=
  ⟨inferInstance, Set.univ, Set.mem_univ x, isOpen_univ, isOpen_univ,
    (Homeomorph.setCongr (Set.preimage_univ (f := (Prod.fst : X × F → X)))).trans
      ((Homeomorph.Set.univ (X × F)).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl F))),
    fun _ ↦ rfl⟩

/-- For any topological space `X` and discrete space `F`, `Prod.fst : X × F → X` is a covering
map. -/
theorem covering_isCoveringMap_prodFst (X : Type v) (F : Type w)
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] :
    IsCoveringMap (Prod.fst : X × F → X) :=
  fun x ↦ (covering_isEvenlyCovered_prodFst X F x).to_isEvenlyCovered_preimage

/-- The trivial product covering space `X × R → X` in `TauCeti.CoveringSpace X`. -/
@[expose] def coveringProdFst (X : TopCat.{u}) (R : Type u)
    [TopologicalSpace R] [DiscreteTopology R] : TauCeti.CoveringSpace X :=
  TauCeti.CoveringSpace.mk (E := TopCat.of (X × R))
    (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (covering_isCoveringMap_prodFst X R)

@[simp]
theorem covering_prodFst_coe (X : TopCat.{u}) (R : Type u)
    [TopologicalSpace R] [DiscreteTopology R] :
    ((coveringProdFst X R : TopCat) : Type u) = (X × R) := (rfl)

@[simp]
theorem covering_prodFst_proj_apply (X : TopCat.{u}) (R : Type u)
    [TopologicalSpace R] [DiscreteTopology R] (z : X × R) :
    (coveringProdFst X R).proj z = z.1 := (rfl)

variable {X : TopCat.{u}}

/-- The presheaf of continuous local sections of a covering space `p : TauCeti.CoveringSpace X`,
with restriction by precomposition along `Set.inclusion`. -/
@[expose] def presheafOfSectionsOfCovering (p : TauCeti.CoveringSpace X) :
    X.Presheaf (Type u) where
  obj U := { s : C(U.unop, (p : TopCat)) // ∀ x : U.unop, p.proj (s x) = x.1 }
  map {_ _} i := ↾fun s ↦
    ⟨s.1.comp ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩,
      fun x ↦ s.2 ⟨x.1, i.unop.le x.2⟩⟩

theorem presheafOfSectionsOfCovering_obj_def (p : TauCeti.CoveringSpace X) (U : (Opens X)ᵒᵖ) :
    (presheafOfSectionsOfCovering p).obj U =
      { s : C(U.unop, (p : TopCat)) // ∀ x : U.unop, p.proj (s x) = x.1 } := (rfl)

@[simp]
theorem presheafOfSectionsOfCovering_map_apply (p : TauCeti.CoveringSpace X)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (s : (presheafOfSectionsOfCovering p).obj U) (x : V.unop) :
    ((presheafOfSectionsOfCovering p).map i s).1 x = s.1 ⟨x.1, i.unop.le x.2⟩ := (rfl)

/-- Continuous local sections of a covering space satisfy unique gluing, hence form a sheaf. -/
theorem isSheaf_presheafOfSectionsOfCovering (p : TauCeti.CoveringSpace X) :
    (presheafOfSectionsOfCovering p).IsSheaf := by
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι U sf hsf ↦ ?_
  have hmem (x : ↥(iSup U)) : ∃ i : ι, x.1 ∈ U i := Opens.mem_iSup.mp x.2
  let idx (x : ↥(iSup U)) : ι := (hmem x).choose
  have hidx (x : ↥(iSup U)) : x.1 ∈ U (idx x) := (hmem x).choose_spec
  let g : ↥(iSup U) → (p : TopCat) := fun x ↦ (sf (idx x)).1 ⟨x.1, hidx x⟩
  have hg (i : ι) (x : ↥(iSup U)) (hx : x.1 ∈ U i) : g x = (sf i).1 ⟨x.1, hx⟩ :=
    congrArg (fun t : (presheafOfSectionsOfCovering p).obj (op (U (idx x) ⊓ U i)) ↦
      t.1 ⟨x.1, hidx x, hx⟩) (hsf (idx x) i)
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    let i := idx x
    have hrest : g ∘ Set.inclusion (Opens.leSupr U i).le = (sf i).1 :=
      funext fun y ↦ hg i ⟨y.1, (Opens.leSupr U i).le y.2⟩ y.2
    exact ((Opens.isOpenEmbedding_of_le (Opens.leSupr U i).le).continuousAt_iff
      (x := ⟨x.1, hidx x⟩)).mp (by rw [hrest]; exact (sf i).1.continuous.continuousAt)
  refine ⟨⟨⟨g, hg_cont⟩, fun x ↦ (sf (idx x)).2 ⟨x.1, hidx x⟩⟩,
    fun i ↦ Subtype.ext (ContinuousMap.ext fun y ↦ hg i ⟨y.1, (Opens.leSupr U i).le y.2⟩ y.2),
    fun t ht ↦ Subtype.ext (ContinuousMap.ext fun x ↦ congrArg
      (fun s : (presheafOfSectionsOfCovering p).obj (op (U (idx x))) ↦ s.1 ⟨x.1, hidx x⟩)
      (ht (idx x)))⟩

/-- The sheaf of continuous local sections of a covering space `p : TauCeti.CoveringSpace X`. -/
@[expose] def sheafOfSectionsOfCovering (p : TauCeti.CoveringSpace X) : TopCat.Sheaf (Type u) X :=
  ⟨presheafOfSectionsOfCovering p, isSheaf_presheafOfSectionsOfCovering p⟩

@[simp] theorem sheafOfSectionsOfCovering_presheaf (p : TauCeti.CoveringSpace X) :
    (sheafOfSectionsOfCovering p).presheaf = presheafOfSectionsOfCovering p := (rfl)

/-- A morphism `f : p ⟶ q` of covering spaces induces a morphism of section presheaves. -/
@[expose] def presheafOfSectionsOfCoveringMap {p q : TauCeti.CoveringSpace X} (f : p ⟶ q) :
    presheafOfSectionsOfCovering p ⟶ presheafOfSectionsOfCovering q where
  app _ := ↾fun s ↦
    ⟨f.hom.left.hom.comp s.1, fun x ↦ by
      change (q.proj.hom ∘ f.hom.left.hom) (s.1 x) = x.1
      rw [TauCeti.CoveringSpace.proj_hom_comp_hom_left_hom f]; exact s.2 x⟩
  naturality _ _ _ := rfl

@[simp] theorem presheafOfSectionsOfCoveringMap_app_apply {p q : TauCeti.CoveringSpace X}
    (f : p ⟶ q) (U : (Opens X)ᵒᵖ) (s : (presheafOfSectionsOfCovering p).obj U) (x : U.unop) :
    ((presheafOfSectionsOfCoveringMap f).app U s).1 x = f.hom.left (s.1 x) := (rfl)

/-- Functorial action of `sheafOfSectionsOfCovering` on morphisms `f : p ⟶ q`. -/
@[expose] def sheafOfSectionsOfCoveringMap {p q : TauCeti.CoveringSpace X} (f : p ⟶ q) :
    sheafOfSectionsOfCovering p ⟶ sheafOfSectionsOfCovering q where
  hom := presheafOfSectionsOfCoveringMap f

@[simp] theorem sheafOfSectionsOfCoveringMap_hom {p q : TauCeti.CoveringSpace X} (f : p ⟶ q) :
    (sheafOfSectionsOfCoveringMap f).hom = presheafOfSectionsOfCoveringMap f := (rfl)

theorem sheafOfSectionsOfCoveringMap_hom_app_apply {p q : TauCeti.CoveringSpace X}
    (f : p ⟶ q) (U : (Opens X)ᵒᵖ) (s : (sheafOfSectionsOfCovering p).presheaf.obj U) (x : U.unop) :
    ((sheafOfSectionsOfCoveringMap f).hom.app U s).1 x = f.hom.left (s.1 x) := (rfl)

@[simp] theorem sheafOfSectionsOfCoveringMap_id (p : TauCeti.CoveringSpace X) :
    sheafOfSectionsOfCoveringMap (𝟙 p) = 𝟙 (sheafOfSectionsOfCovering p) := by ext U s; rfl

@[simp] theorem sheafOfSectionsOfCoveringMap_comp {p q r : TauCeti.CoveringSpace X}
    (f : p ⟶ q) (g : q ⟶ r) :
    sheafOfSectionsOfCoveringMap (f ≫ g) =
      sheafOfSectionsOfCoveringMap f ≫ sheafOfSectionsOfCoveringMap g := by ext U s; rfl

/-- Functor sending each covering space over `X` to its sheaf of continuous local sections. -/
@[expose] def sheafOfSectionsOfCoveringFunctor (X : TopCat.{u}) :
    TauCeti.CoveringSpace X ⥤ TopCat.Sheaf (Type u) X where
  obj := sheafOfSectionsOfCovering
  map f := sheafOfSectionsOfCoveringMap f
  map_id := sheafOfSectionsOfCoveringMap_id
  map_comp f g := sheafOfSectionsOfCoveringMap_comp f g

@[simp] theorem sheafOfSectionsOfCoveringFunctor_obj (p : TauCeti.CoveringSpace X) :
    (sheafOfSectionsOfCoveringFunctor X).obj p = sheafOfSectionsOfCovering p := (rfl)

@[simp] theorem sheafOfSectionsOfCoveringFunctor_map {p q : TauCeti.CoveringSpace X} (f : p ⟶ q) :
    (sheafOfSectionsOfCoveringFunctor X).map f = sheafOfSectionsOfCoveringMap f := (rfl)

/-- Uniqueness of covering sections on preconnected opens: two continuous sections over a
preconnected open `U` agreeing at a point `x : U` are equal. -/
theorem sheafOfSectionsOfCovering_eq_of_apply_eq (p : TauCeti.CoveringSpace X)
    {U : Opens X} [PreconnectedSpace U] {s₁ s₂ : (sheafOfSectionsOfCovering p).presheaf.obj (op U)}
    {x : U} (hx : s₁.1 x = s₂.1 x) : s₁ = s₂ :=
  Subtype.ext (ContinuousMap.ext (congr_fun (p.isCoveringMap_proj.eq_of_comp_eq s₁.1.continuous
    s₂.1.continuous (funext fun y ↦ (s₁.2 y).trans (s₂.2 y).symm) x hx)))

/-- Uniqueness of covering sections on a preconnected open set `U : Opens X`. -/
theorem sheafOfSectionsOfCovering_eq_of_isPreconnected (p : TauCeti.CoveringSpace X)
    {U : Opens X} (hU : IsPreconnected (U : Set X))
    {s₁ s₂ : (sheafOfSectionsOfCovering p).presheaf.obj (op U)}
    {x : X} (hxU : x ∈ U) (hx : s₁.1 ⟨x, hxU⟩ = s₂.1 ⟨x, hxU⟩) : s₁ = s₂ :=
  let _ := isPreconnected_iff_preconnectedSpace.mp hU
  sheafOfSectionsOfCovering_eq_of_apply_eq p hx

private def equivFiberOfConnected (V F : Type*) [TopologicalSpace V] [ConnectedSpace V] :
    LocallyConstant V F ≃ F where
  toFun f := f (Classical.arbitrary V)
  invFun := LocallyConstant.const V
  left_inv f := LocallyConstant.ext fun y ↦
    (f.isLocallyConstant.apply_eq_of_preconnectedSpace y (Classical.arbitrary V)).symm
  right_inv _ := rfl

/-- Over any open `U` in the base set of a covering trivialization `t : Trivialization F p.proj`
with discrete fiber `F`, sections of `p` over `V ≤ U` biject with `LocallyConstant V F`. -/
def sheafOfSectionsOfCoveringEquivLocallyConstantOfTrivialization
    (p : TauCeti.CoveringSpace X) {F : Type u} [TopologicalSpace F] [DiscreteTopology F]
    (t : Bundle.Trivialization F p.proj) {U V : Opens X}
    (hU : (U : Set X) ⊆ t.baseSet) (hVU : V ≤ U) :
    (sheafOfSectionsOfCovering p).presheaf.obj (op V) ≃ LocallyConstant V F where
  toFun s :=
    { toFun := fun y ↦ (t (s.1 y)).2
      isLocallyConstant := (IsLocallyConstant.iff_continuous _).2 <|
        (continuousOn_snd.comp t.continuousOn_toFun (fun _ _ ↦ Set.mem_univ _)).comp_continuous
          s.1.continuous fun y ↦ t.mem_source.2 (by rw [s.2 y]; exact hU (hVU y.2)) }
  invFun f :=
    { val := { toFun := fun y ↦ t.toOpenPartialHomeomorph.symm (y.1, f y)
               continuous_toFun := t.continuousOn_invFun.comp_continuous
                 (continuous_subtype_val.prodMk f.isLocallyConstant.continuous)
                 fun y ↦ t.mem_target.2 (hU (hVU y.2)) }
      property := fun y ↦ t.proj_symm_apply' (hU (hVU y.2)) }
  left_inv s := Subtype.ext (ContinuousMap.ext fun y ↦ (congrArg
    (fun x ↦ t.toOpenPartialHomeomorph.symm (x, (t (s.1 y)).2)) (s.2 y).symm).trans
      (t.symm_apply_mk_proj (t.mem_source.2 (by rw [s.2 y]; exact hU (hVU y.2)))))
  right_inv f := LocallyConstant.ext fun y ↦ congrArg Prod.snd (t.apply_symm_apply' (hU (hVU y.2)))

@[simp]
theorem sheafOfSectionsOfCovering_equiv_locallyConstant_of_trivialization_apply
    (p : TauCeti.CoveringSpace X) {F : Type u} [TopologicalSpace F] [DiscreteTopology F]
    (t : Bundle.Trivialization F p.proj) {U V : Opens X} (hU : (U : Set X) ⊆ t.baseSet)
    (hVU : V ≤ U) (s : (sheafOfSectionsOfCovering p).presheaf.obj (op V)) (y : V) :
    sheafOfSectionsOfCoveringEquivLocallyConstantOfTrivialization p t hU hVU s y =
      (t (s.1 y)).2 := (rfl)

@[simp]
theorem sheafOfSectionsOfCovering_equiv_locallyConstant_of_trivialization_symm_apply
    (p : TauCeti.CoveringSpace X) {F : Type u} [TopologicalSpace F] [DiscreteTopology F]
    (t : Bundle.Trivialization F p.proj) {U V : Opens X} (hU : (U : Set X) ⊆ t.baseSet)
    (hVU : V ≤ U) (f : LocallyConstant V F) (y : V) :
    ((sheafOfSectionsOfCoveringEquivLocallyConstantOfTrivialization p t hU hVU).symm f).1 y =
      t.toOpenPartialHomeomorph.symm (y.1, f y) := (rfl)

/-- Naturality of `sheafOfSectionsOfCoveringEquivLocallyConstantOfTrivialization`. -/
theorem sheafOfSectionsOfCovering_equiv_locallyConstant_of_trivialization_map
    (p : TauCeti.CoveringSpace X) {F : Type u} [TopologicalSpace F] [DiscreteTopology F]
    (t : Bundle.Trivialization F p.proj) {U V W : Opens X} (hU : (U : Set X) ⊆ t.baseSet)
    (hVU : V ≤ U) (hWV : W ⟶ V) (s : (sheafOfSectionsOfCovering p).presheaf.obj (op V)) :
    sheafOfSectionsOfCoveringEquivLocallyConstantOfTrivialization p t hU
        (hWV.le.trans hVU) ((sheafOfSectionsOfCovering p).presheaf.map hWV.op s) =
      (sheafOfSectionsOfCoveringEquivLocallyConstantOfTrivialization p t hU hVU s).comap
        ⟨Set.inclusion hWV.le, continuous_inclusion hWV.le⟩ := (rfl)

/-- Over a connected open `V ≤ U` contained in a covering trivialization `t`, sections of `p`
over `V` biject with the fiber `F`. -/
def sheafOfSectionsOfCoveringEquivFiberOfTrivialization
    (p : TauCeti.CoveringSpace X) {F : Type u} [TopologicalSpace F] [DiscreteTopology F]
    (t : Bundle.Trivialization F p.proj) {U V : Opens X} (hU : (U : Set X) ⊆ t.baseSet)
    (hVU : V ≤ U) [ConnectedSpace V] : (sheafOfSectionsOfCovering p).presheaf.obj (op V) ≃ F :=
  (sheafOfSectionsOfCoveringEquivLocallyConstantOfTrivialization p t hU hVU).trans
    (equivFiberOfConnected V F)

/-- Given an evenly covered homeomorphism `H : p.proj ⁻¹' U₀ ≃ₜ U₀ × I`, sections over any
`V ≤ U₀` biject with `LocallyConstant V I` (including when `I` is empty). -/
def sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered
    (p : TauCeti.CoveringSpace X) {I : Type u} [TopologicalSpace I] [DiscreteTopology I]
    {U₀ : Set X} (H : p.proj ⁻¹' U₀ ≃ₜ U₀ × I)
    (hH : ∀ z : p.proj ⁻¹' U₀, (H z).1.1 = p.proj z.1) {V : Opens X} (hVU : (V : Set X) ⊆ U₀) :
    (sheafOfSectionsOfCovering p).presheaf.obj (op V) ≃ LocallyConstant V I where
  toFun s :=
    { toFun := fun y ↦ (H ⟨s.1 y, by rw [Set.mem_preimage, s.2 y]; exact hVU y.2⟩).2
      isLocallyConstant := (IsLocallyConstant.iff_continuous _).2 <| continuous_snd.comp <|
        H.continuous.comp <| s.1.continuous.subtype_mk fun y ↦ by
          rw [Set.mem_preimage, s.2 y]; exact hVU y.2 }
  invFun f :=
    { val := { toFun := fun y ↦ (H.symm (⟨y.1, hVU y.2⟩, f y)).1
               continuous_toFun := continuous_subtype_val.comp <| H.symm.continuous.comp <|
                 (ContinuousMap.continuous ⟨Set.inclusion hVU, continuous_inclusion hVU⟩).prodMk
                   f.isLocallyConstant.continuous }
      property := fun y ↦ by
        have h := hH (H.symm (⟨y.1, hVU y.2⟩, f y)); rw [H.apply_symm_apply] at h; exact h.symm }
  left_inv s := Subtype.ext (ContinuousMap.ext fun y ↦ by
    let z : p.proj ⁻¹' U₀ := ⟨s.1 y, by rw [Set.mem_preimage, s.2 y]; exact hVU y.2⟩
    have hz : (⟨y.1, hVU y.2⟩, (H z).2) = H z :=
      Prod.ext (Subtype.ext ((hH z).trans (s.2 y)).symm) rfl
    exact congrArg Subtype.val ((congrArg H.symm hz).trans (H.symm_apply_apply z)))
  right_inv f := LocallyConstant.ext fun y ↦
    congrArg Prod.snd (H.apply_symm_apply (⟨y.1, hVU y.2⟩, f y))

@[simp]
theorem sheafOfSectionsOfCovering_equiv_locallyConstant_of_isEvenlyCovered_apply
    (p : TauCeti.CoveringSpace X) {I : Type u} [TopologicalSpace I] [DiscreteTopology I]
    {U₀ : Set X} (H : p.proj ⁻¹' U₀ ≃ₜ U₀ × I)
    (hH : ∀ z : p.proj ⁻¹' U₀, (H z).1.1 = p.proj z.1) {V : Opens X} (hVU : (V : Set X) ⊆ U₀)
    (s : (sheafOfSectionsOfCovering p).presheaf.obj (op V)) (y : V) :
    sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered p H hH hVU s y =
      (H ⟨s.1 y, by rw [Set.mem_preimage, s.2 y]; exact hVU y.2⟩).2 := (rfl)

@[simp]
theorem sheafOfSectionsOfCovering_equiv_locallyConstant_of_isEvenlyCovered_symm_apply
    (p : TauCeti.CoveringSpace X) {I : Type u} [TopologicalSpace I] [DiscreteTopology I]
    {U₀ : Set X} (H : p.proj ⁻¹' U₀ ≃ₜ U₀ × I)
    (hH : ∀ z : p.proj ⁻¹' U₀, (H z).1.1 = p.proj z.1) {V : Opens X} (hVU : (V : Set X) ⊆ U₀)
    (f : LocallyConstant V I) (y : V) :
    ((sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered p H hH hVU).symm f).1 y =
      (H.symm (⟨y.1, hVU y.2⟩, f y)).1 := (rfl)

/-- Naturality of `sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered`. -/
theorem sheafOfSectionsOfCovering_equiv_locallyConstant_of_isEvenlyCovered_map
    (p : TauCeti.CoveringSpace X) {I : Type u} [TopologicalSpace I] [DiscreteTopology I]
    {U₀ : Set X} (H : p.proj ⁻¹' U₀ ≃ₜ U₀ × I)
    (hH : ∀ z : p.proj ⁻¹' U₀, (H z).1.1 = p.proj z.1) {V W : Opens X} (hVU : (V : Set X) ⊆ U₀)
    (hWV : W ⟶ V) (s : (sheafOfSectionsOfCovering p).presheaf.obj (op V)) :
    sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered p H hH
        (Set.Subset.trans hWV.le hVU) ((sheafOfSectionsOfCovering p).presheaf.map hWV.op s) =
      (sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered p H hH hVU s).comap
        ⟨Set.inclusion hWV.le, continuous_inclusion hWV.le⟩ := (rfl)

/-- Over an evenly covered open set `U₀`, sections over any connected open `V ≤ U₀` biject with
the fiber `I`. -/
def sheafOfSectionsOfCoveringEquivFiberOfIsEvenlyCovered
    (p : TauCeti.CoveringSpace X) {I : Type u} [TopologicalSpace I] [DiscreteTopology I]
    {U₀ : Set X} (H : p.proj ⁻¹' U₀ ≃ₜ U₀ × I)
    (hH : ∀ z : p.proj ⁻¹' U₀, (H z).1.1 = p.proj z.1) {V : Opens X} (hVU : (V : Set X) ⊆ U₀)
    [ConnectedSpace V] : (sheafOfSectionsOfCovering p).presheaf.obj (op V) ≃ I :=
  (sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered p H hH hVU).trans
    (equivFiberOfConnected V I)

/-- Local constancy of `sheafOfSectionsOfCovering p`: every `x : X` has an open neighborhood
`U ∋ x` over which sections over `V ≤ U` biject with `LocallyConstant V (p.proj ⁻¹' {x})`, and
for connected `V ≤ U` biject with `p.proj ⁻¹' {x}`. -/
theorem sheafOfSectionsOfCovering_exists_nhds_equiv_locallyConstant
    (p : TauCeti.CoveringSpace X) (x : X) :
    ∃ U : Opens X, x ∈ U ∧
      (∀ V ≤ U, Nonempty ((sheafOfSectionsOfCovering p).presheaf.obj (op V) ≃
        LocallyConstant V (p.proj ⁻¹' {x}))) ∧
      (∀ V ≤ U, ConnectedSpace V →
        Nonempty ((sheafOfSectionsOfCovering p).presheaf.obj (op V) ≃ (p.proj ⁻¹' {x}))) := by
  rcases p.isCoveringMap_proj x with ⟨_, U₀, hxU₀, hU₀, _, H, hH⟩
  exact ⟨⟨U₀, hU₀⟩, hxU₀,
    fun V hVU ↦ ⟨sheafOfSectionsOfCoveringEquivLocallyConstantOfIsEvenlyCovered p H hH hVU⟩,
    fun V hVU _ ↦ ⟨sheafOfSectionsOfCoveringEquivFiberOfIsEvenlyCovered p H hH hVU⟩⟩

/-- Sections of the trivial covering `X × F → X` over `U` identify with `LocallyConstant U F`. -/
def sheafOfSectionsOfCoveringProdFstEquivLocallyConstant
    {F : Type u} [TopologicalSpace F] [DiscreteTopology F] (U : Opens X) :
    (sheafOfSectionsOfCovering (coveringProdFst X F)).presheaf.obj (op U) ≃
      LocallyConstant U F where
  toFun s :=
    { toFun := fun y ↦ (s.1 y).2
      isLocallyConstant := (IsLocallyConstant.iff_continuous _).2
        (continuous_snd.comp s.1.continuous) }
  invFun f :=
    { val := { toFun := fun y ↦ (y.1, f y)
               continuous_toFun := continuous_subtype_val.prodMk f.isLocallyConstant.continuous }
      property := fun _ ↦ rfl }
  left_inv s := Subtype.ext (ContinuousMap.ext fun y ↦ Prod.ext (s.2 y).symm rfl)
  right_inv _ := rfl

@[simp]
theorem sheafOfSectionsOfCovering_prodFst_equiv_locallyConstant_apply
    {F : Type u} [TopologicalSpace F] [DiscreteTopology F] (U : Opens X)
    (s : (sheafOfSectionsOfCovering (coveringProdFst X F)).presheaf.obj (op U)) (y : U) :
    sheafOfSectionsOfCoveringProdFstEquivLocallyConstant U s y = (s.1 y).2 := (rfl)

@[simp]
theorem sheafOfSectionsOfCovering_prodFst_equiv_locallyConstant_symm_apply
    {F : Type u} [TopologicalSpace F] [DiscreteTopology F] (U : Opens X)
    (f : LocallyConstant U F) (y : U) :
    ((sheafOfSectionsOfCoveringProdFstEquivLocallyConstant U).symm f).1 y =
      (y.1, f y) := (rfl)

/-- Sections of `sheafOfSectionsOfCovering (coveringProdFst X R)` over `U` identify canonically
with `(TopCat.locallyConstantPresheaf X R).obj (op U)`. -/
def sheafOfSectionsOfCoveringProdFstEquiv
    {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (U : Opens X) :
    (sheafOfSectionsOfCovering (coveringProdFst X R)).presheaf.obj (op U) ≃
      (TopCat.locallyConstantPresheaf X R).obj (op U) :=
  sheafOfSectionsOfCoveringProdFstEquivLocallyConstant U

@[simp]
theorem sheafOfSectionsOfCovering_prodFstEquiv_apply
    {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (U : Opens X)
    (s : (sheafOfSectionsOfCovering (coveringProdFst X R)).presheaf.obj (op U)) (y : U) :
    (show LocallyConstant U R from sheafOfSectionsOfCoveringProdFstEquiv U s) y =
      (s.1 y).2 := (rfl)

@[simp]
theorem sheafOfSectionsOfCovering_prodFstEquiv_symm_apply
    {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (U : Opens X)
    (f : (TopCat.locallyConstantPresheaf X R).obj (op U)) (y : U) :
    ((sheafOfSectionsOfCoveringProdFstEquiv U).symm f).1 y =
      (y.1, (show LocallyConstant U R from f) y) := (rfl)

/-- Presheaf isomorphism between sections of `X × R → X` and the underlying presheaf of
`TopCat.locallyConstantPresheaf X R`. -/
def sheafOfSectionsOfCoveringProdFstPresheafIso (X : TopCat.{u}) (R : Type u)
    [CommRing R] [TopologicalSpace R] [DiscreteTopology R] :
    (sheafOfSectionsOfCovering (coveringProdFst X R)).presheaf ≅
      TopCat.locallyConstantPresheaf X R ⋙ CategoryTheory.forget CommRingCat.{u} :=
  NatIso.ofComponents (fun U ↦ Equiv.toIso (sheafOfSectionsOfCoveringProdFstEquiv U.unop))
    (fun _ ↦ rfl)

theorem sheafOfSectionsOfCovering_prodFstPresheafIso_hom_app_apply (X : TopCat.{u}) (R : Type u)
    [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (U : (Opens X)ᵒᵖ)
    (s : (sheafOfSectionsOfCovering (coveringProdFst X R)).presheaf.obj U) (y : U.unop) :
    (show LocallyConstant U.unop R from
      (sheafOfSectionsOfCoveringProdFstPresheafIso X R).hom.app U s) y = (s.1 y).2 := (rfl)

theorem sheafOfSectionsOfCovering_prodFstPresheafIso_inv_app_apply (X : TopCat.{u}) (R : Type u)
    [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (U : (Opens X)ᵒᵖ)
    (f : LocallyConstant U.unop R) (y : U.unop) :
    ((sheafOfSectionsOfCoveringProdFstPresheafIso X R).inv.app U f).1 y = (y.1, f y) := (rfl)

/-- Sheaf isomorphism between `sheafOfSectionsOfCovering (coveringProdFst X R)` and the
underlying sheaf of sets of `TopCat.locallyConstantSheaf X R`. -/
def sheafOfSectionsOfCoveringProdFstSheafIso (X : TopCat.{u}) (R : Type u)
    [CommRing R] [TopologicalSpace R] [DiscreteTopology R] :
    sheafOfSectionsOfCovering (coveringProdFst X R) ≅
      (CategoryTheory.sheafCompose _ (CategoryTheory.forget CommRingCat.{u})).obj
        (TopCat.locallyConstantSheaf X R) :=
  { hom := ⟨(sheafOfSectionsOfCoveringProdFstPresheafIso X R).hom⟩
    inv := ⟨(sheafOfSectionsOfCoveringProdFstPresheafIso X R).inv⟩
    hom_inv_id := by ext U s; exact (sheafOfSectionsOfCoveringProdFstEquiv U.unop).left_inv s
    inv_hom_id := by ext U f; exact (sheafOfSectionsOfCoveringProdFstEquiv U.unop).right_inv f }

end CoveringSheaf

section AssociatedVectorBundle

section EquivariantSubmodules

variable {𝕜 E G F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Group G] [MulAction G E]

/-- The `𝕜`-submodule of `G`-equivariant functions `E → F`. -/
def associatedSectionEquivariantSubmodule (ρ : G →* (F →L[𝕜] F)ˣ) : Submodule 𝕜 (E → F) where
  carrier := { f : E → F | ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) }
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ g y := by simp [hf₁ g y, hf₂ g y]
  smul_mem' c f hf g y := by simp [hf g y]

@[simp]
theorem associatedSection_mem_equivariantSubmodule_iff (ρ : G →* (F →L[𝕜] F)ˣ) (f : E → F) :
    f ∈ associatedSectionEquivariantSubmodule (E := E) (G := G) ρ ↔
      ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) := Iff.rfl

/-- The `𝕜`-submodule of `G`-fixed vectors in `F`. -/
def associatedSectionFixedSubmodule (ρ : G →* (F →L[𝕜] F)ˣ) : Submodule 𝕜 F where
  carrier := { v : F | ∀ g : G, (ρ g : F →L[𝕜] F) v = v }
  zero_mem' _ := by simp
  add_mem' hv₁ hv₂ g := by simp [hv₁ g, hv₂ g]
  smul_mem' c v hv g := by simp [hv g]

@[simp]
theorem associatedSection_mem_fixedSubmodule_iff (ρ : G →* (F →L[𝕜] F)ˣ) (v : F) :
    v ∈ associatedSectionFixedSubmodule (F := F) (G := G) ρ ↔
      ∀ g : G, (ρ g : F →L[𝕜] F) v = v := Iff.rfl

end EquivariantSubmodules

variable {𝕜 E X G F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) (ρ : G →* (F →L[𝕜] F)ˣ)

/-- `𝕜`-linear equivalence refining `hp.associatedSectionEquiv ρ`: sections of
`hp.associatedCore ρ` are linearly equivalent over `𝕜` to `G`-equivariant maps `E → F`. -/
def associatedSectionEquivEquivariantMap :
    (∀ x, (hp.associatedCore ρ).Fiber x) ≃ₗ[𝕜]
      ↥(associatedSectionEquivariantSubmodule (E := E) (G := G) ρ) where
  toFun σ := ⟨(hp.associatedSectionEquiv ρ σ : E → F), (hp.associatedSectionEquiv ρ σ).2⟩
  invFun f := (hp.associatedSectionEquiv ρ).symm ⟨f.1, f.2⟩
  left_inv σ := (hp.associatedSectionEquiv ρ).left_inv σ
  right_inv f := Subtype.ext <| congrArg Subtype.val <|
    (hp.associatedSectionEquiv ρ).right_inv ⟨f.1, f.2⟩
  map_add' σ₁ σ₂ := Subtype.ext <| funext fun y ↦ by
    change (hp.associatedSectionEquiv ρ (σ₁ + σ₂) : E → F) y =
      (hp.associatedSectionEquiv ρ σ₁ : E → F) y + (hp.associatedSectionEquiv ρ σ₂ : E → F) y
    simp only [hp.associatedSectionEquiv_apply_coe]
    exact (((hp.associatedCore ρ).localTriv y).linear 𝕜
      (hp.mem_associatedCore_baseSet_self ρ y)).map_add (σ₁ (p y)) (σ₂ (p y))
  map_smul' c σ := Subtype.ext <| funext fun y ↦ by
    change (hp.associatedSectionEquiv ρ (c • σ) : E → F) y =
      c • (hp.associatedSectionEquiv ρ σ : E → F) y
    simp only [hp.associatedSectionEquiv_apply_coe]
    exact (((hp.associatedCore ρ).localTriv y).linear 𝕜
      (hp.mem_associatedCore_baseSet_self ρ y)).map_smul c (σ (p y))

@[simp]
theorem associatedSection_equiv_equivariantMap_apply_coe
    (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    ((associatedSectionEquivEquivariantMap hp ρ σ :
      ↥(associatedSectionEquivariantSubmodule (E := E) (G := G) ρ)) : E → F) =
      (hp.associatedSectionEquiv ρ σ : E → F) := (rfl)

@[simp]
theorem associatedSection_equiv_equivariantMap_symm_apply
    (f : ↥(associatedSectionEquivariantSubmodule (E := E) (G := G) ρ)) (x : X) :
    (associatedSectionEquivEquivariantMap hp ρ).symm f x =
      f.1 ((hp.associatedCore ρ).indexAt x) :=
  hp.associatedSectionEquiv_symm_apply ρ ⟨f.1, f.2⟩ x

private theorem associatedSectionEquiv_zero_coe : (hp.associatedSectionEquiv ρ 0 : E → F) = 0 :=
  funext fun y ↦ congrFun (congrArg Subtype.val
    ((associatedSectionEquivEquivariantMap hp ρ).map_zero)) y

private theorem associatedSectionEquiv_add_coe (σ₁ σ₂ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    (hp.associatedSectionEquiv ρ (σ₁ + σ₂) : E → F) =
      (hp.associatedSectionEquiv ρ σ₁ : E → F) + (hp.associatedSectionEquiv ρ σ₂ : E → F) :=
  funext fun y ↦ congrFun (congrArg Subtype.val
    ((associatedSectionEquivEquivariantMap hp ρ).map_add σ₁ σ₂)) y

private theorem associatedSectionEquiv_smul_coe (c : 𝕜) (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    (hp.associatedSectionEquiv ρ (c • σ) : E → F) =
      c • (hp.associatedSectionEquiv ρ σ : E → F) :=
  funext fun y ↦ congrFun (congrArg Subtype.val
    ((associatedSectionEquivEquivariantMap hp ρ).map_smul c σ)) y

private theorem associatedSectionEquiv_symm_coe {f : E → F}
    (hf : ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y)) :
    (hp.associatedSectionEquiv ρ ((hp.associatedSectionEquiv ρ).symm ⟨f, hf⟩) : E → F) = f :=
  funext fun y ↦ congrFun (congrArg Subtype.val
    ((hp.associatedSectionEquiv ρ).apply_symm_apply ⟨f, hf⟩)) y

/-- Subtype equivalence form of `associatedSectionEquivEquivariantMap`, matching
`hp.associatedSectionEquiv ρ` directly. -/
def associatedSectionSubtypeEquiv :
    (∀ x, (hp.associatedCore ρ).Fiber x) ≃
      { f : E → F // ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) } :=
  hp.associatedSectionEquiv ρ

theorem associatedSection_subtypeEquiv_def :
    associatedSectionSubtypeEquiv hp ρ = hp.associatedSectionEquiv ρ := (rfl)

/-- A section `σ` of `hp.associatedCore ρ` is continuous iff its coordinate expression in every
local chart `(hp.associatedCore ρ).localTriv y` is continuous on `baseSet y`. -/
theorem associatedSection_continuous_iff_localTriv (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    Continuous (fun x ↦ Bundle.TotalSpace.mk' F x (σ x)) ↔
      ∀ y : E, Continuous fun x : ((hp.associatedCore ρ).localTriv y).baseSet ↦
        ((hp.associatedCore ρ).localTriv y ⟨x.1, σ x.1⟩).2 := by
  constructor
  · intro hσ y
    exact (continuousOn_snd.comp ((hp.associatedCore ρ).localTriv y).continuousOn_toFun
      (fun _ _ ↦ Set.mem_univ _)).comp_continuous (hσ.comp continuous_subtype_val) fun x ↦
        ((hp.associatedCore ρ).localTriv y).mem_source.2 x.2
  · intro hloc
    refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    rw [FiberBundle.continuousAt_section]
    let y₀ := (hp.associatedCore ρ).indexAt x₀
    let emb : Topology.IsOpenEmbedding
        (Subtype.val : ((hp.associatedCore ρ).localTriv y₀).baseSet → X) :=
      ((hp.associatedCore ρ).localTriv y₀).open_baseSet.isOpenEmbedding_subtypeVal
    exact (emb.continuousAt_iff (x := ⟨x₀, (hp.associatedCore ρ).mem_baseSet_at x₀⟩)).mp
      (hloc y₀).continuousAt

private theorem associatedSection_target_eq (y₀ : E) (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    let s := hp.isLocalHomeomorph.localInverseAt y₀
    (∀ z : s.target, p z.1 ∈ s.source) ∧
      (∀ z : s.target, (hp.associatedSectionEquiv ρ σ : E → F) z.1 =
        ((hp.associatedCore ρ).localTriv y₀ ⟨p z.1, σ (p z.1)⟩).2) := by
  intro s
  have hp_eq (z : s.target) : p z.1 = s.symm z.1 :=
    congrFun (hp.isLocalHomeomorph.localInverseAt_symm y₀).symm z.1
  have hmem (z : s.target) : p z.1 ∈ s.source := by rw [hp_eq z]; exact s.map_target z.2
  refine ⟨hmem, fun z ↦ ?_⟩
  have hsz : hp.isLocalHomeomorph.localInverseAt y₀ (p z.1) = z.1 := by
    change s (p z.1) = z.1; rw [hp_eq z]; exact s.right_inv z.2
  rw [hp.localTriv_associatedCore_apply_snd ρ σ (hmem z), hsz]

private theorem associatedSection_localTriv_eq_comp (y : E)
    (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    (fun x : ((hp.associatedCore ρ).localTriv y).baseSet ↦
      ((hp.associatedCore ρ).localTriv y ⟨x.1, σ x.1⟩).2) =
      (hp.associatedSectionEquiv ρ σ : E → F) ∘
        fun x : ((hp.associatedCore ρ).localTriv y).baseSet ↦
          hp.isLocalHomeomorph.localInverseAt y x.1 :=
  funext fun x ↦ hp.localTriv_associatedCore_apply_snd ρ σ
    (by simpa only [hp.associatedCore_localTriv_baseSet] using x.2)

private theorem associatedSection_continuous_localInverse (y : E) :
    Continuous fun x : ((hp.associatedCore ρ).localTriv y).baseSet ↦
      hp.isLocalHomeomorph.localInverseAt y x.1 :=
  (hp.isLocalHomeomorph.localInverseAt y).continuousOn.comp_continuous continuous_subtype_val
    fun x ↦ by simpa only [hp.associatedCore_localTriv_baseSet] using x.2

/-- A section `σ` of `hp.associatedCore ρ` is continuous iff the corresponding `G`-equivariant
map `hp.associatedSectionEquiv ρ σ : E → F` is continuous. -/
theorem associatedSection_continuous_iff_equivariantMap (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    Continuous (fun x ↦ Bundle.TotalSpace.mk' F x (σ x)) ↔
      Continuous (hp.associatedSectionEquiv ρ σ : E → F) := by
  rw [associatedSection_continuous_iff_localTriv hp ρ σ]
  constructor
  · intro hloc
    refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
    set s := hp.isLocalHomeomorph.localInverseAt y₀
    have hy₀ : y₀ ∈ s.target := hp.isLocalHomeomorph.self_mem_localInverseAt_target
    obtain ⟨hmem, heq⟩ := associatedSection_target_eq hp ρ y₀ σ
    have hcomp : Continuous fun z : s.target ↦
        ((hp.associatedCore ρ).localTriv y₀ ⟨p z.1, σ (p z.1)⟩).2 :=
      (hloc y₀).comp ((hp.continuous.comp continuous_subtype_val).subtype_mk fun z ↦ by
        rw [hp.associatedCore_localTriv_baseSet]; exact hmem z)
    have hcat : ContinuousAt
        (fun z : s.target ↦ (hp.associatedSectionEquiv ρ σ : E → F) z.1) ⟨y₀, hy₀⟩ := by
      rw [show (fun z : s.target ↦ (hp.associatedSectionEquiv ρ σ : E → F) z.1) =
          fun z ↦ ((hp.associatedCore ρ).localTriv y₀ ⟨p z.1, σ (p z.1)⟩).2 from funext heq]
      exact hcomp.continuousAt
    exact (s.open_target.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y₀, hy₀⟩)).mp hcat
  · intro hf y
    rw [associatedSection_localTriv_eq_comp hp ρ y σ]
    exact hf.comp (associatedSection_continuous_localInverse hp ρ y)

/-- The `𝕜`-submodule of continuous sections of `hp.associatedCore ρ`. -/
def associatedSectionContinuousSubmodule : Submodule 𝕜 (∀ x, (hp.associatedCore ρ).Fiber x) where
  carrier := { σ | Continuous fun x ↦ Bundle.TotalSpace.mk' F x (σ x) }
  zero_mem' := (associatedSection_continuous_iff_equivariantMap hp ρ 0).2 <| by
    rw [associatedSectionEquiv_zero_coe]; exact continuous_zero
  add_mem' {σ₁ σ₂} h₁ h₂ := (associatedSection_continuous_iff_equivariantMap hp ρ (σ₁ + σ₂)).2 <| by
    rw [associatedSectionEquiv_add_coe]
    exact ((associatedSection_continuous_iff_equivariantMap hp ρ σ₁).1 h₁).add
      ((associatedSection_continuous_iff_equivariantMap hp ρ σ₂).1 h₂)
  smul_mem' c σ h := (associatedSection_continuous_iff_equivariantMap hp ρ (c • σ)).2 <| by
    rw [associatedSectionEquiv_smul_coe]
    exact continuous_const.smul ((associatedSection_continuous_iff_equivariantMap hp ρ σ).1 h)

@[simp]
theorem associatedSection_mem_continuousSubmodule_iff (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    σ ∈ associatedSectionContinuousSubmodule hp ρ ↔
      Continuous fun x ↦ Bundle.TotalSpace.mk' F x (σ x) := Iff.rfl

/-- The `𝕜`-submodule of continuous `G`-equivariant maps `C(E, F)`. -/
def associatedSectionContinuousEquivariantSubmodule : Submodule 𝕜 C(E, F) where
  carrier := { f : C(E, F) | ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) }
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ g y := by simp [hf₁ g y, hf₂ g y]
  smul_mem' c f hf g y := by simp [hf g y]

@[simp]
theorem associatedSection_mem_continuousEquivariantSubmodule_iff (f : C(E, F)) :
    f ∈ associatedSectionContinuousEquivariantSubmodule (E := E) (G := G) ρ ↔
      ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) := Iff.rfl

/-- `𝕜`-linear equivalence between continuous sections of `hp.associatedCore ρ` and continuous
`G`-equivariant maps `C(E, F)`. -/
def associatedSectionContinuousEquivContinuousEquivariantMap :
    ↥(associatedSectionContinuousSubmodule hp ρ) ≃ₗ[𝕜]
      ↥(associatedSectionContinuousEquivariantSubmodule (E := E) (G := G) ρ) where
  toFun σ := ⟨⟨(hp.associatedSectionEquiv ρ σ.1 : E → F),
      (associatedSection_continuous_iff_equivariantMap hp ρ σ.1).mp σ.2⟩,
    (hp.associatedSectionEquiv ρ σ.1).2⟩
  invFun f := ⟨(hp.associatedSectionEquiv ρ).symm
      ⟨f.1, (associatedSection_mem_continuousEquivariantSubmodule_iff ρ f.1).mp f.2⟩, by
    rw [associatedSection_mem_continuousSubmodule_iff,
      associatedSection_continuous_iff_equivariantMap hp ρ, associatedSectionEquiv_symm_coe]
    exact f.1.continuous⟩
  left_inv σ := Subtype.ext ((hp.associatedSectionEquiv ρ).left_inv σ.1)
  right_inv f := Subtype.ext (ContinuousMap.ext (congrFun (associatedSectionEquiv_symm_coe hp ρ
    ((associatedSection_mem_continuousEquivariantSubmodule_iff (E := E) (G := G) ρ f.1).mp f.2))))
  map_add' σ₁ σ₂ := Subtype.ext (ContinuousMap.ext
    (congrFun (associatedSectionEquiv_add_coe hp ρ σ₁.1 σ₂.1)))
  map_smul' c σ := Subtype.ext (ContinuousMap.ext
    (congrFun (associatedSectionEquiv_smul_coe hp ρ c σ.1)))

@[simp]
theorem associatedSection_continuous_equiv_continuousEquivariantMap_apply_coe
    (σ : ↥(associatedSectionContinuousSubmodule hp ρ)) (y : E) :
    ((associatedSectionContinuousEquivContinuousEquivariantMap hp ρ σ).1 : C(E, F)) y =
      (hp.associatedSectionEquiv ρ σ.1 : E → F) y := (rfl)

@[simp]
theorem associatedSection_continuous_equiv_continuousEquivariantMap_symm_apply
    (f : ↥(associatedSectionContinuousEquivariantSubmodule (E := E) (G := G) ρ)) (x : X) :
    ((associatedSectionContinuousEquivContinuousEquivariantMap hp ρ).symm f).1 x =
      f.1 ((hp.associatedCore ρ).indexAt x) :=
  hp.associatedSectionEquiv_symm_apply ρ ⟨f.1, f.2⟩ x

/-- Subtype equivalence between continuous sections of `hp.associatedCore ρ` and continuous
`G`-equivariant maps `C(E, F)`. -/
def associatedSectionContinuousSubtypeEquiv :
    { σ : ∀ x, (hp.associatedCore ρ).Fiber x //
        Continuous fun x ↦ Bundle.TotalSpace.mk' F x (σ x) } ≃
      { f : C(E, F) // ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) } :=
  (Equiv.subtypeEquivRight fun σ ↦
      (associatedSection_mem_continuousSubmodule_iff hp ρ σ).symm).trans
    ((associatedSectionContinuousEquivContinuousEquivariantMap hp ρ).toEquiv.trans
      (Equiv.subtypeEquivRight fun f ↦
        associatedSection_mem_continuousEquivariantSubmodule_iff (E := E) (G := G) ρ f))

/-- A section `σ` of `hp.associatedCore ρ` is *flat* (locally constant) if its coordinate
expression is locally constant in every local trivialization `(hp.associatedCore ρ).localTriv y`. -/
def IsAssociatedFlatSection (σ : ∀ x, (hp.associatedCore ρ).Fiber x) : Prop :=
  ∀ y : E, IsLocallyConstant fun x : ((hp.associatedCore ρ).localTriv y).baseSet ↦
    ((hp.associatedCore ρ).localTriv y ⟨x.1, σ x.1⟩).2

theorem associatedFlatSection_isFlat_def (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    IsAssociatedFlatSection hp ρ σ =
      ∀ y : E, IsLocallyConstant fun x : ((hp.associatedCore ρ).localTriv y).baseSet ↦
        ((hp.associatedCore ρ).localTriv y ⟨x.1, σ x.1⟩).2 := (rfl)

/-- A section `σ` of `hp.associatedCore ρ` is flat iff the corresponding `G`-equivariant map
`hp.associatedSectionEquiv ρ σ : E → F` is locally constant on `E`. -/
theorem associatedFlatSection_isFlat_iff_equivariantMap (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    IsAssociatedFlatSection hp ρ σ ↔
      IsLocallyConstant (hp.associatedSectionEquiv ρ σ : E → F) := by
  constructor
  · intro hflat
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ ↦ ?_
    set s := hp.isLocalHomeomorph.localInverseAt y₀
    have hy₀ : y₀ ∈ s.target := hp.isLocalHomeomorph.self_mem_localInverseAt_target
    obtain ⟨hmem, heq⟩ := associatedSection_target_eq hp ρ y₀ σ
    have hcont : ContinuousAt (fun z : s.target ↦ (⟨p z.1, by
        rw [hp.associatedCore_localTriv_baseSet]; exact hmem z⟩ :
        ((hp.associatedCore ρ).localTriv y₀).baseSet)) ⟨y₀, hy₀⟩ :=
      ((hp.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
    rw [← s.open_target.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y₀, hy₀⟩]
    refine Filter.eventually_map.2 ?_
    filter_upwards [hcont.eventually
      ((hflat y₀).eventually_eq ⟨p y₀, hp.mem_associatedCore_baseSet_self ρ y₀⟩)] with z hz
    exact (heq z).trans (hz.trans (hp.associatedSectionEquiv_apply_coe ρ σ y₀).symm)
  · intro hf y
    rw [associatedSection_localTriv_eq_comp hp ρ y σ]
    exact hf.comp_continuous (associatedSection_continuous_localInverse hp ρ y)

/-- Every flat (locally constant) section of `hp.associatedCore ρ` is continuous. -/
theorem associatedFlatSection_continuous (σ : ∀ x, (hp.associatedCore ρ).Fiber x)
    (hσ : IsAssociatedFlatSection hp ρ σ) :
    Continuous (fun x ↦ Bundle.TotalSpace.mk' F x (σ x)) :=
  (associatedSection_continuous_iff_equivariantMap hp ρ σ).2
    ((associatedFlatSection_isFlat_iff_equivariantMap hp ρ σ).1 hσ).continuous

/-- The `𝕜`-submodule of flat (locally constant) sections of `hp.associatedCore ρ`. -/
def associatedFlatSectionSubmodule : Submodule 𝕜 (∀ x, (hp.associatedCore ρ).Fiber x) where
  carrier := { σ | IsAssociatedFlatSection hp ρ σ }
  zero_mem' := (associatedFlatSection_isFlat_iff_equivariantMap hp ρ 0).2 <| by
    rw [associatedSectionEquiv_zero_coe]; exact IsLocallyConstant.const 0
  add_mem' {σ₁ σ₂} h₁ h₂ := (associatedFlatSection_isFlat_iff_equivariantMap hp ρ (σ₁ + σ₂)).2 <| by
    rw [associatedSectionEquiv_add_coe]
    exact ((associatedFlatSection_isFlat_iff_equivariantMap hp ρ σ₁).1 h₁).add
      ((associatedFlatSection_isFlat_iff_equivariantMap hp ρ σ₂).1 h₂)
  smul_mem' c σ h := (associatedFlatSection_isFlat_iff_equivariantMap hp ρ (c • σ)).2 <| by
    rw [associatedSectionEquiv_smul_coe]
    exact ((associatedFlatSection_isFlat_iff_equivariantMap hp ρ σ).1 h).comp (c • ·)

@[simp]
theorem associatedFlatSection_mem_submodule_iff (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    σ ∈ associatedFlatSectionSubmodule hp ρ ↔ IsAssociatedFlatSection hp ρ σ := Iff.rfl

/-- The `𝕜`-submodule of locally constant `G`-equivariant maps `LocallyConstant E F`. -/
def associatedFlatSectionEquivariantSubmodule : Submodule 𝕜 (LocallyConstant E F) where
  carrier := { f : LocallyConstant E F | ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) }
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ g y := by simp [hf₁ g y, hf₂ g y]
  smul_mem' c f hf g y := by simp [hf g y]

@[simp]
theorem associatedFlatSection_mem_equivariantSubmodule_iff (f : LocallyConstant E F) :
    f ∈ associatedFlatSectionEquivariantSubmodule (E := E) (G := G) ρ ↔
      ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) := Iff.rfl

/-- `𝕜`-linear equivalence between flat sections of `hp.associatedCore ρ` and locally constant
`G`-equivariant maps `LocallyConstant E F`. -/
def associatedFlatSectionEquivLocallyConstantEquivariantMap :
    ↥(associatedFlatSectionSubmodule hp ρ) ≃ₗ[𝕜]
      ↥(associatedFlatSectionEquivariantSubmodule (E := E) (G := G) ρ) where
  toFun σ := ⟨⟨(hp.associatedSectionEquiv ρ σ.1 : E → F),
      (associatedFlatSection_isFlat_iff_equivariantMap hp ρ σ.1).mp σ.2⟩,
    (hp.associatedSectionEquiv ρ σ.1).2⟩
  invFun f := ⟨(hp.associatedSectionEquiv ρ).symm
      ⟨f.1, (associatedFlatSection_mem_equivariantSubmodule_iff ρ f.1).mp f.2⟩, by
    rw [associatedFlatSection_mem_submodule_iff,
      associatedFlatSection_isFlat_iff_equivariantMap hp ρ, associatedSectionEquiv_symm_coe]
    exact f.1.isLocallyConstant⟩
  left_inv σ := Subtype.ext ((hp.associatedSectionEquiv ρ).left_inv σ.1)
  right_inv f := Subtype.ext (LocallyConstant.ext (congrFun (associatedSectionEquiv_symm_coe hp ρ
    ((associatedFlatSection_mem_equivariantSubmodule_iff (E := E) (G := G) ρ f.1).mp f.2))))
  map_add' σ₁ σ₂ := Subtype.ext (LocallyConstant.ext
    (congrFun (associatedSectionEquiv_add_coe hp ρ σ₁.1 σ₂.1)))
  map_smul' c σ := Subtype.ext (LocallyConstant.ext
    (congrFun (associatedSectionEquiv_smul_coe hp ρ c σ.1)))

@[simp]
theorem associatedFlatSection_equiv_locallyConstantEquivariantMap_apply_coe
    (σ : ↥(associatedFlatSectionSubmodule hp ρ)) (y : E) :
    ((associatedFlatSectionEquivLocallyConstantEquivariantMap hp ρ σ).1 :
      LocallyConstant E F) y = (hp.associatedSectionEquiv ρ σ.1 : E → F) y := (rfl)

@[simp]
theorem associatedFlatSection_equiv_locallyConstantEquivariantMap_symm_apply
    (f : ↥(associatedFlatSectionEquivariantSubmodule (E := E) (G := G) ρ)) (x : X) :
    ((associatedFlatSectionEquivLocallyConstantEquivariantMap hp ρ).symm f).1 x =
      f.1 ((hp.associatedCore ρ).indexAt x) :=
  hp.associatedSectionEquiv_symm_apply ρ ⟨f.1, f.2⟩ x

/-- Subtype equivalence between flat sections of `hp.associatedCore ρ` and locally constant
`G`-equivariant maps `LocallyConstant E F`. -/
def associatedFlatSectionSubtypeEquiv :
    { σ : ∀ x, (hp.associatedCore ρ).Fiber x // IsAssociatedFlatSection hp ρ σ } ≃
      { f : LocallyConstant E F //
        ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) } :=
  (Equiv.subtypeEquivRight fun σ ↦ (associatedFlatSection_mem_submodule_iff hp ρ σ).symm).trans
    ((associatedFlatSectionEquivLocallyConstantEquivariantMap hp ρ).toEquiv.trans
      (Equiv.subtypeEquivRight fun f ↦
        associatedFlatSection_mem_equivariantSubmodule_iff (E := E) (G := G) ρ f))

/-- When `E` is connected, flat sections of `hp.associatedCore ρ` are linearly equivalent over
`𝕜` to the `G`-fixed subspace `{ v : F // ∀ g : G, (ρ g : F →L[𝕜] F) v = v }`. -/
def associatedFlatSectionEquivFixed [ConnectedSpace E] :
    ↥(associatedFlatSectionSubmodule hp ρ) ≃ₗ[𝕜]
      ↥(associatedSectionFixedSubmodule (F := F) (G := G) ρ) :=
  (associatedFlatSectionEquivLocallyConstantEquivariantMap hp ρ).trans
    { toFun := fun f ↦ ⟨f.1 (Classical.arbitrary E), fun g ↦
        (f.2 g (Classical.arbitrary E)).symm.trans
          (f.1.isLocallyConstant.apply_eq_of_preconnectedSpace
            (g • Classical.arbitrary E) (Classical.arbitrary E))⟩
      invFun := fun v ↦ ⟨LocallyConstant.const E v.1, fun g _ ↦ (v.2 g).symm⟩
      left_inv := fun f ↦ Subtype.ext (LocallyConstant.ext fun y ↦
        f.1.isLocallyConstant.apply_eq_of_preconnectedSpace (Classical.arbitrary E) y)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }

@[simp]
theorem associatedFlatSection_equiv_fixed_apply [ConnectedSpace E]
    (σ : ↥(associatedFlatSectionSubmodule hp ρ)) :
    (associatedFlatSectionEquivFixed hp ρ σ : F) =
      (hp.associatedSectionEquiv ρ σ.1 : E → F) (Classical.arbitrary E) := (rfl)

@[simp]
theorem associatedFlatSection_equiv_fixed_symm_apply [ConnectedSpace E]
    (v : ↥(associatedSectionFixedSubmodule (F := F) (G := G) ρ)) (x : X) :
    ((associatedFlatSectionEquivFixed hp ρ).symm v).1 x = v.1 := by
  change ((associatedFlatSectionEquivLocallyConstantEquivariantMap hp ρ).symm
    ⟨LocallyConstant.const E v.1, _⟩).1 x = v.1
  rw [associatedFlatSection_equiv_locallyConstantEquivariantMap_symm_apply]; rfl

/-- Subtype equivalence form of `associatedFlatSectionEquivFixed`. -/
def associatedFlatSectionSubtypeEquivFixed [ConnectedSpace E] :
    { σ : ∀ x, (hp.associatedCore ρ).Fiber x // IsAssociatedFlatSection hp ρ σ } ≃
      { v : F // ∀ g : G, (ρ g : F →L[𝕜] F) v = v } :=
  (Equiv.subtypeEquivRight fun σ ↦ (associatedFlatSection_mem_submodule_iff hp ρ σ).symm).trans
    ((associatedFlatSectionEquivFixed hp ρ).toEquiv.trans
      (Equiv.subtypeEquivRight fun v ↦
        associatedSection_mem_fixedSubmodule_iff (F := F) (G := G) ρ v))

/-! ### Compatibility with `characterCore` and the trivial representation `ρ = 1` -/

section CoreCongr

variable {𝕜' X' E' F' : Type*} [NontriviallyNormedField 𝕜']
  [NormedAddCommGroup F'] [NormedSpace 𝕜' F'] [TopologicalSpace X']

private def associatedSectionCoreCongr {Z₁ Z₂ : VectorBundleCore 𝕜' X' F' E'} (h : Z₁ = Z₂) :
    (∀ x, Z₁.Fiber x) ≃ₗ[𝕜'] (∀ x, Z₂.Fiber x) := by subst h; exact LinearEquiv.refl 𝕜' _

private theorem associatedSection_coreCongr_localTriv {Z₁ Z₂ : VectorBundleCore 𝕜' X' F' E'}
    (h : Z₁ = Z₂) (σ : ∀ x, Z₁.Fiber x) :
    (∀ y : E', IsLocallyConstant fun x : (Z₂.localTriv y).baseSet ↦
      (Z₂.localTriv y ⟨x.1, associatedSectionCoreCongr h σ x.1⟩).2) ↔
      (∀ y : E', IsLocallyConstant fun x : (Z₁.localTriv y).baseSet ↦
        (Z₁.localTriv y ⟨x.1, σ x.1⟩).2) := by subst h; rfl

end CoreCongr

section CharacterAndTrivial

private abbrev associatedSectionCharacterRep (χ : G →* 𝕜ˣ) : G →* (𝕜 →L[𝕜] 𝕜)ˣ :=
  (Units.map (algebraMap 𝕜 (𝕜 →L[𝕜] 𝕜)).toMonoidHom).comp χ

private theorem associatedSection_characterRep_apply (χ : G →* 𝕜ˣ) (g : G) (v : 𝕜) :
    (associatedSectionCharacterRep (𝕜 := 𝕜) χ g : 𝕜 →L[𝕜] 𝕜) v = (χ g : 𝕜) * v := by
  simp [associatedSectionCharacterRep, ContinuousLinearMap.algebraMap_apply, smul_eq_mul]

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- The `𝕜`-submodule of `χ`-equivariant functions `E → 𝕜` for a character `χ : G →* 𝕜ˣ`. -/
def associatedSectionCharacterEquivariantSubmodule (χ : G →* 𝕜ˣ) : Submodule 𝕜 (E → 𝕜) where
  carrier := { f : E → 𝕜 | ∀ (g : G) (y : E), f (g • y) = (χ g : 𝕜) * f y }
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ g y := by simp [hf₁ g y, hf₂ g y, mul_add]
  smul_mem' c f hf g y := by simp [hf g y, mul_left_comm]

omit [TopologicalSpace X] in
/-- The `𝕜`-submodule of `χ`-equivariant locally constant functions `LocallyConstant E 𝕜`. -/
def associatedFlatSectionCharacterEquivariantSubmodule (χ : G →* 𝕜ˣ) :
    Submodule 𝕜 (LocallyConstant E 𝕜) where
  carrier := { f : LocallyConstant E 𝕜 | ∀ (g : G) (y : E), f (g • y) = (χ g : 𝕜) * f y }
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ g y := by simp [hf₁ g y, hf₂ g y, mul_add]
  smul_mem' c f hf g y := by simp [hf g y, mul_left_comm]

private def associatedSectionCharEquiv {S : Type*} [AddCommMonoid S] [Module 𝕜 S]
    (eval : S → E → 𝕜) (χ : G →* 𝕜ˣ)
    (A : Submodule 𝕜 S) (hA : ∀ f : S, f ∈ A ↔ ∀ g y, eval f (g • y) =
      (associatedSectionCharacterRep (𝕜 := 𝕜) χ g : 𝕜 →L[𝕜] 𝕜) (eval f y))
    (B : Submodule 𝕜 S) (hB : ∀ f : S, f ∈ B ↔ ∀ g y, eval f (g • y) = (χ g : 𝕜) * eval f y) :
    ↥A ≃ₗ[𝕜] ↥B where
  toFun f := ⟨f.1, (hB f.1).2 fun g y ↦
    ((hA f.1).1 f.2 g y).trans (associatedSection_characterRep_apply χ g (eval f.1 y))⟩
  invFun f := ⟨f.1, (hA f.1).2 fun g y ↦
    ((hB f.1).1 f.2 g y).trans (associatedSection_characterRep_apply χ g (eval f.1 y)).symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Sections of the line bundle `hp.characterCore χ` are linearly equivalent over `𝕜` to
`χ`-equivariant functions `f : E → 𝕜` satisfying `f (g • y) = (χ g : 𝕜) * f y`. -/
def associatedSectionCharacterCoreEquivEquivariantMap (χ : G →* 𝕜ˣ) :
    (∀ x, (hp.characterCore χ).Fiber x) ≃ₗ[𝕜]
      ↥(associatedSectionCharacterEquivariantSubmodule (𝕜 := 𝕜) (E := E) (G := G) χ) :=
  (associatedSectionCoreCongr (hp.characterCore_def χ)).trans
    ((associatedSectionEquivEquivariantMap hp (associatedSectionCharacterRep χ)).trans
      (associatedSectionCharEquiv id χ _ (fun _ ↦ Iff.rfl) _ (fun _ ↦ Iff.rfl)))

/-- The `𝕜`-submodule of flat (locally constant) sections of `hp.characterCore χ`. -/
def associatedFlatSectionCharacterSubmodule (χ : G →* 𝕜ˣ) :
    Submodule 𝕜 (∀ x, (hp.characterCore χ).Fiber x) :=
  (associatedFlatSectionSubmodule hp (associatedSectionCharacterRep χ)).comap
    (associatedSectionCoreCongr (hp.characterCore_def χ)).toLinearMap

@[simp]
theorem associatedFlatSection_mem_characterSubmodule_iff (χ : G →* 𝕜ˣ)
    (σ : ∀ x, (hp.characterCore χ).Fiber x) :
    σ ∈ associatedFlatSectionCharacterSubmodule hp χ ↔
      ∀ y : E, IsLocallyConstant fun x : ((hp.characterCore χ).localTriv y).baseSet ↦
        ((hp.characterCore χ).localTriv y ⟨x.1, σ x.1⟩).2 :=
  associatedSection_coreCongr_localTriv (hp.characterCore_def χ) σ

/-- Linear equivalence between flat sections of `hp.characterCore χ` and `χ`-equivariant
locally constant maps `LocallyConstant E 𝕜`. -/
def associatedFlatSectionCharacterCoreEquivLocallyConstant (χ : G →* 𝕜ˣ) :
    ↥(associatedFlatSectionCharacterSubmodule hp χ) ≃ₗ[𝕜]
      ↥(associatedFlatSectionCharacterEquivariantSubmodule (𝕜 := 𝕜) (E := E) (G := G) χ) :=
  let e₀ := associatedSectionCoreCongr (hp.characterCore_def χ)
  let e₁ : ↥(associatedFlatSectionCharacterSubmodule hp χ) ≃ₗ[𝕜]
      ↥(associatedFlatSectionSubmodule hp (associatedSectionCharacterRep χ)) :=
    { toFun := fun σ ↦ ⟨e₀ σ.1, σ.2⟩
      invFun := fun σ ↦ ⟨e₀.symm σ.1, by
        change IsAssociatedFlatSection hp _ (e₀ (e₀.symm σ.1))
        rw [e₀.apply_symm_apply]; exact σ.2⟩
      left_inv := fun σ ↦ Subtype.ext (e₀.left_inv σ.1)
      right_inv := fun σ ↦ Subtype.ext (e₀.right_inv σ.1)
      map_add' := fun σ₁ σ₂ ↦ Subtype.ext (e₀.map_add σ₁.1 σ₂.1)
      map_smul' := fun c σ ↦ Subtype.ext (e₀.map_smul c σ.1) }
  e₁.trans ((associatedFlatSectionEquivLocallyConstantEquivariantMap hp
      (associatedSectionCharacterRep χ)).trans
    (associatedSectionCharEquiv (fun f y ↦ f y) χ _ (fun _ ↦ Iff.rfl) _ (fun _ ↦ Iff.rfl)))

/-- For `ρ = 1`, all coordinate changes of `hp.associatedCore 1` are the identity on `F`. -/
theorem associatedSection_triv_coordChange (e e' : E) (x : X) :
    (hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).coordChange e e' x =
      ContinuousLinearMap.id 𝕜 F := by
  rw [hp.associatedCore_coordChange]; simp only [MonoidHom.one_apply, Units.val_one]; rfl

/-- For `ρ = 1`, the equivariant map corresponding to `σ` sends `y : E` to `σ (p y)`. -/
theorem associatedSection_triv_equivariantMap_apply_coe
    (σ : ∀ x, (hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).Fiber x) (y : E) :
    (hp.associatedSectionEquiv (1 : G →* (F →L[𝕜] F)ˣ) σ : E → F) y = σ (p y) := by
  rw [hp.associatedSectionEquiv_apply_coe, VectorBundleCore.localTriv_apply,
    associatedSection_triv_coordChange]; rfl

private def associatedSectionTrivPullback (g : X → F) :
    { f : E → F // ∀ (h : G) (y : E),
      f (h • y) = ((1 : G →* (F →L[𝕜] F)ˣ) h : F →L[𝕜] F) (f y) } :=
  ⟨fun y ↦ g (p y), fun h y ↦ by
    dsimp only; rw [hp.map_smul h, MonoidHom.one_apply, Units.val_one, one_apply_eq_self]⟩

private theorem associatedSection_triv_indexAt_eq (f : { f : E → F // ∀ (h : G) (y : E),
      f (h • y) = ((1 : G →* (F →L[𝕜] F)ˣ) h : F →L[𝕜] F) (f y) }) (y : E) :
    (f : E → F) ((hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).indexAt (p y)) = (f : E → F) y := by
  have hidx : p ((hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).indexAt (p y)) = p y := by
    rw [hp.associatedCore_indexAt]; exact Function.surjInv_eq hp.surjective (p y)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hidx
  rw [← hg, f.2 g y, MonoidHom.one_apply, Units.val_one, one_apply_eq_self]

/-- For `ρ = 1`, sections of `hp.associatedCore 1` identify linearly over `𝕜` with `X → F`. -/
def associatedSectionTrivEquivFun :
    (∀ x, (hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).Fiber x) ≃ₗ[𝕜] (X → F) where
  toFun σ x := (hp.associatedSectionEquiv (1 : G →* (F →L[𝕜] F)ˣ) σ : E → F)
    ((hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).indexAt x)
  invFun g := (hp.associatedSectionEquiv (1 : G →* (F →L[𝕜] F)ˣ)).symm
    (associatedSectionTrivPullback (𝕜 := 𝕜) hp g)
  left_inv σ := (congrArg (hp.associatedSectionEquiv (1 : G →* (F →L[𝕜] F)ˣ)).symm
    (Subtype.ext (funext fun y ↦ associatedSection_triv_indexAt_eq (𝕜 := 𝕜) hp
      (hp.associatedSectionEquiv _ σ) y))).trans ((hp.associatedSectionEquiv _).left_inv σ)
  right_inv g := funext fun x ↦ by
    have hinv := congrArg (fun t : { f : E → F // ∀ (h : G) (y : E),
        f (h • y) = ((1 : G →* (F →L[𝕜] F)ˣ) h : F →L[𝕜] F) (f y) } ↦
      (t : E → F) ((hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).indexAt x))
      ((hp.associatedSectionEquiv _).apply_symm_apply
        (associatedSectionTrivPullback (𝕜 := 𝕜) hp g))
    exact hinv.trans (congrArg g (by
      rw [hp.associatedCore_indexAt]; exact Function.surjInv_eq hp.surjective x))
  map_add' σ₁ σ₂ := funext fun x ↦ congrFun (associatedSectionEquiv_add_coe hp _ σ₁ σ₂) _
  map_smul' c σ := funext fun x ↦ congrFun (associatedSectionEquiv_smul_coe hp _ c σ) _

theorem associatedSection_triv_equiv_fun_symm_apply_comp (g : X → F) (y : E) :
    (hp.associatedSectionEquiv (1 : G →* (F →L[𝕜] F)ˣ)
      ((associatedSectionTrivEquivFun (𝕜 := 𝕜) hp).symm g) : E → F) y = g (p y) :=
  congrFun (associatedSectionEquiv_symm_coe hp (1 : G →* (F →L[𝕜] F)ˣ)
    (associatedSectionTrivPullback (𝕜 := 𝕜) hp g).2) y

/-- For `ρ = 1`, continuous sections of `hp.associatedCore 1` identify linearly over `𝕜` with
continuous maps `C(X, F)`. -/
def associatedSectionTrivContinuousEquivContinuousMap :
    ↥(associatedSectionContinuousSubmodule hp (1 : G →* (F →L[𝕜] F)ˣ)) ≃ₗ[𝕜] C(X, F) :=
  let e := associatedSectionTrivEquivFun (𝕜 := 𝕜) hp
  { toFun := fun σ ↦ ⟨e σ.1, hp.toIsQuotientMap.continuous_iff.mpr
      (((associatedSection_continuous_iff_equivariantMap hp _ σ.1).mp σ.2).congr fun y ↦
        (associatedSection_triv_indexAt_eq (𝕜 := 𝕜) hp (hp.associatedSectionEquiv _ σ.1) y).symm)⟩
    invFun := fun g ↦ ⟨e.symm g, by
      rw [associatedSection_mem_continuousSubmodule_iff,
        associatedSection_continuous_iff_equivariantMap hp (1 : G →* (F →L[𝕜] F)ˣ),
        show (hp.associatedSectionEquiv _ (e.symm g) : E → F) = fun y ↦ g (p y) from
          funext (associatedSection_triv_equiv_fun_symm_apply_comp hp g)]
      exact g.continuous.comp hp.continuous⟩
    left_inv := fun σ ↦ Subtype.ext (e.left_inv σ.1)
    right_inv := fun g ↦ ContinuousMap.ext (congrFun (e.right_inv g))
    map_add' := fun σ₁ σ₂ ↦ ContinuousMap.ext (congrFun (e.map_add σ₁.1 σ₂.1))
    map_smul' := fun c σ ↦ ContinuousMap.ext (congrFun (e.map_smul c σ.1)) }

/-- For `ρ = 1`, flat sections of `hp.associatedCore 1` identify linearly over `𝕜` with
`LocallyConstant X F`. -/
def associatedFlatSectionTrivEquivLocallyConstant :
    ↥(associatedFlatSectionSubmodule hp (1 : G →* (F →L[𝕜] F)ˣ)) ≃ₗ[𝕜] LocallyConstant X F :=
  let e := associatedSectionTrivEquivFun (𝕜 := 𝕜) hp
  { toFun := fun σ ↦ ⟨e σ.1, fun s ↦ by
      rw [← hp.toIsQuotientMap.isOpen_preimage]
      have hpre : p ⁻¹' (e σ.1 ⁻¹' s) =
          (hp.associatedSectionEquiv (1 : G →* (F →L[𝕜] F)ˣ) σ.1 : E → F) ⁻¹' s := by
        ext y; exact iff_of_eq (congrArg (· ∈ s)
          (associatedSection_triv_indexAt_eq (𝕜 := 𝕜) hp (hp.associatedSectionEquiv _ σ.1) y))
      rw [hpre]; exact (associatedFlatSection_isFlat_iff_equivariantMap hp _ σ.1).mp σ.2 s⟩
    invFun := fun g ↦ ⟨e.symm g, by
      rw [associatedFlatSection_mem_submodule_iff,
        associatedFlatSection_isFlat_iff_equivariantMap hp (1 : G →* (F →L[𝕜] F)ˣ),
        show (hp.associatedSectionEquiv _ (e.symm g) : E → F) = fun y ↦ g (p y) from
          funext (associatedSection_triv_equiv_fun_symm_apply_comp hp g)]
      exact g.isLocallyConstant.comp_continuous hp.continuous⟩
    left_inv := fun σ ↦ Subtype.ext (e.left_inv σ.1)
    right_inv := fun g ↦ LocallyConstant.ext (congrFun (e.right_inv g))
    map_add' := fun σ₁ σ₂ ↦ LocallyConstant.ext (congrFun (e.map_add σ₁.1 σ₂.1))
    map_smul' := fun c σ ↦ LocallyConstant.ext (congrFun (e.map_smul c σ.1)) }

/-- When `E` is connected and `ρ = 1`, flat sections of `hp.associatedCore 1` identify linearly
over `𝕜` with `F`. -/
def associatedFlatSectionTrivEquivFiber [ConnectedSpace E] :
    ↥(associatedFlatSectionSubmodule hp (1 : G →* (F →L[𝕜] F)ˣ)) ≃ₗ[𝕜] F :=
  (associatedFlatSectionEquivFixed hp (1 : G →* (F →L[𝕜] F)ˣ)).trans
    { toFun := fun v ↦ v.1, invFun := fun v ↦ ⟨v, fun g ↦ by simp⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

end CharacterAndTrivial

end AssociatedVectorBundle

section SimplicialRealizations

open AbstractSimplicialComplex

/-- Every closed standard simplex `StandardSimplex σ` is locally path-connected. -/
theorem simplicialRealization_standardSimplex_locallyPathConnected {ι : Type*} (σ : Finset ι) :
    LocallyPathConnectedSpace (StandardSimplex σ) := inferInstance

/-- Every closed standard simplex `StandardSimplex σ` is locally connected. -/
theorem simplicialRealization_standardSimplex_locallyConnected {ι : Type*} (σ : Finset ι) :
    LocallyConnectedSpace (StandardSimplex σ) := inferInstance

/-- The geometric realization `Realization K` of any abstract simplicial complex `K` is locally
path-connected. -/
theorem simplicialRealization_locallyPathConnectedSpace {ι : Type*}
    (K : AbstractSimplicialComplex ι) : LocallyPathConnectedSpace (Realization K) :=
  (isQuotientMap_sigma_faceInclusion K).locallyPathConnectedSpace

/-- The geometric realization `Realization K` of any abstract simplicial complex `K` is locally
connected. -/
theorem simplicialRealization_locallyConnectedSpace {ι : Type*}
    (K : AbstractSimplicialComplex ι) : LocallyConnectedSpace (Realization K) :=
  let _ := simplicialRealization_locallyPathConnectedSpace K; inferInstance

/-- Every connected component of an open subset of `Realization K` is open. -/
theorem simplicialRealization_isOpen_connectedComponentIn {ι : Type*}
    (K : AbstractSimplicialComplex ι) {U : Set (Realization K)} (hU : IsOpen U)
    (x : Realization K) : IsOpen (connectedComponentIn U x) :=
  let _ := simplicialRealization_locallyConnectedSpace K; hU.connectedComponentIn

/-- Every path component of an open subset of `Realization K` is open. -/
theorem simplicialRealization_isOpen_pathComponentIn {ι : Type*}
    (K : AbstractSimplicialComplex ι) {U : Set (Realization K)} (hU : IsOpen U)
    (x : Realization K) : IsOpen (pathComponentIn U x) :=
  let _ := simplicialRealization_locallyPathConnectedSpace K; hU.pathComponentIn x

/-- The canonical vertex `K.vertex v` always belongs to its open star `K.openStarRealization v`. -/
theorem openStar_vertex_mem {ι : Type*} (K : AbstractSimplicialComplex ι) (v : ι) :
    K.vertex v ∈ K.openStarRealization v := by
  classical
  rw [K.mem_openStarRealization, K.vertex_val, Finsupp.single_eq_same]; exact zero_lt_one

/-- Every open star `K.openStarRealization v` is locally path-connected. -/
theorem openStar_locallyPathConnectedSpace {ι : Type*} (K : AbstractSimplicialComplex ι)
    (v : ι) : LocallyPathConnectedSpace (K.openStarRealization v) :=
  let _ := simplicialRealization_locallyPathConnectedSpace K
  (K.isOpen_openStarRealization v).locallyPathConnectedSpace

/-- Every open star `K.openStarRealization v` is locally connected. -/
theorem openStar_locallyConnectedSpace {ι : Type*} (K : AbstractSimplicialComplex ι)
    (v : ι) : LocallyConnectedSpace (K.openStarRealization v) :=
  let _ := simplicialRealization_locallyConnectedSpace K
  (K.isOpen_openStarRealization v).locallyConnectedSpace

/-- Every open star `K.openStarRealization v` is contractible. -/
theorem openStar_contractibleSpace {ι : Type*} (K : AbstractSimplicialComplex ι) (v : ι) :
    ContractibleSpace (K.openStarRealization v) := by
  have _ : Subsingleton (Realization (K.restrict ({v} : Set ι))) := ⟨fun x y ↦ by
    have hsupp (z : Realization (K.restrict ({v} : Set ι))) : z.1.support = {⟨v, rfl⟩} :=
      Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨(K.restrict ({v} : Set ι)).isRelLowerSet_faces.prop_of_mem
          (AbstractSimplicialComplex.support_mem _ z), fun w _ ↦ Subtype.ext w.2⟩
    exact (Realization.eq_vertex_of_support_eq _ x (hsupp x)).trans
      (Realization.eq_vertex_of_support_eq _ y (hsupp y)).symm⟩
  have _ : Nonempty (Realization (K.restrict ({v} : Set ι))) :=
    ⟨AbstractSimplicialComplex.vertex (K.restrict ({v} : Set ι)) ⟨v, rfl⟩⟩
  exact ((Homeomorph.setCongr (K.openStarRealizationSet_singleton v).symm).toHomotopyEquiv.trans
    (K.openStarHomotopyEquiv ({v} : Set ι))).contractibleSpace

/-- Every open star `K.openStarRealization v` is path-connected. -/
theorem openStar_pathConnectedSpace {ι : Type*} (K : AbstractSimplicialComplex ι) (v : ι) :
    PathConnectedSpace (K.openStarRealization v) :=
  let _ := openStar_contractibleSpace K v; inferInstance

/-- **Simplicial realizations and open stars**: `Realization K` is locally path-connected and
locally connected, and every open star `K.openStarRealization v` is open, locally path-connected,
locally connected, path-connected, and contractible. -/
theorem simplicialRealization_star_locallyConnected {ι : Type*} (K : AbstractSimplicialComplex ι) :
    LocallyPathConnectedSpace (Realization K) ∧ LocallyConnectedSpace (Realization K) ∧
    ∀ v : ι, IsOpen (K.openStarRealization v) ∧
      LocallyPathConnectedSpace (K.openStarRealization v) ∧
      LocallyConnectedSpace (K.openStarRealization v) ∧
      PathConnectedSpace (K.openStarRealization v) ∧ ContractibleSpace (K.openStarRealization v) :=
  ⟨simplicialRealization_locallyPathConnectedSpace K,
    simplicialRealization_locallyConnectedSpace K,
    fun v ↦ ⟨K.isOpen_openStarRealization v, openStar_locallyPathConnectedSpace K v,
      openStar_locallyConnectedSpace K v, openStar_pathConnectedSpace K v,
      openStar_contractibleSpace K v⟩⟩

/-- For any covering map `p : E → Realization K` and any vertex `v : ι`, each point
`e ∈ p ⁻¹' {K.vertex v}` extends to a unique continuous section over `K.openStarRealization v`. -/
theorem openStar_existsUnique_section {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) (v : ι)
    (e : p ⁻¹' {K.vertex v}) :
    ∃! s : C(K.openStarRealization v, E), (∀ y : K.openStarRealization v, p (s y) = y.1) ∧
      s ⟨K.vertex v, openStar_vertex_mem K v⟩ = e.1 := by
  have _ : ContractibleSpace (K.openStarRealization v) := openStar_contractibleSpace K v
  have _ : SimplyConnectedSpace (K.openStarRealization v) := SimplyConnectedSpace.ofContractible _
  have _ : LocallyPathConnectedSpace (K.openStarRealization v) :=
    openStar_locallyPathConnectedSpace K v
  obtain ⟨s, ⟨hs_v, hs_comp⟩, hs_uniq⟩ := hp.existsUnique_continuousMap_lifts
    ⟨Subtype.val, continuous_subtype_val⟩ ⟨K.vertex v, openStar_vertex_mem K v⟩ e.1 e.2
  exact ⟨s, ⟨fun y ↦ congr_fun hs_comp y, hs_v⟩, fun s' ⟨hs'_p, hs'_v⟩ ↦
    hs_uniq s' ⟨hs'_v, funext hs'_p⟩⟩

/-- The unique continuous section over `K.openStarRealization v` passing through `e`. -/
def openStarCoveringSection {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) (v : ι)
    (e : p ⁻¹' {K.vertex v}) : C(K.openStarRealization v, E) :=
  (openStar_existsUnique_section K hp v e).choose

theorem openStar_covering_section_proj {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) (v : ι)
    (e : p ⁻¹' {K.vertex v}) (y : K.openStarRealization v) :
    p (openStarCoveringSection K hp v e y) = y.1 :=
  (openStar_existsUnique_section K hp v e).choose_spec.1.1 y

@[simp]
theorem openStar_covering_section_vertex {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) (v : ι)
    (e : p ⁻¹' {K.vertex v}) :
    openStarCoveringSection K hp v e ⟨K.vertex v, openStar_vertex_mem K v⟩ = e.1 :=
  (openStar_existsUnique_section K hp v e).choose_spec.1.2

theorem openStar_covering_section_unique {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) (v : ι)
    (e : p ⁻¹' {K.vertex v}) (s : C(K.openStarRealization v, E))
    (hs_proj : ∀ y : K.openStarRealization v, p (s y) = y.1)
    (hs_v : s ⟨K.vertex v, openStar_vertex_mem K v⟩ = e.1) :
    s = openStarCoveringSection K hp v e :=
  (openStar_existsUnique_section K hp v e).choose_spec.2 s ⟨hs_proj, hs_v⟩

/-- **Trivialization of a covering map over an open star**: for any covering map
`p : E → Realization K` and vertex `v : ι`, assembling the unique sections over
`K.openStarRealization v` yields a homeomorphism
`K.openStarRealization v × (p ⁻¹' {K.vertex v}) ≃ₜ p ⁻¹' (K.openStarRealization v)`. -/
def openStarCoveringTrivialization {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) (v : ι) :
    K.openStarRealization v × (p ⁻¹' {K.vertex v}) ≃ₜ p ⁻¹' (K.openStarRealization v) :=
  let _ : DiscreteTopology (p ⁻¹' {K.vertex v}) := (hp (K.vertex v)).discreteTopology_fiber
  let _ : PathConnectedSpace (K.openStarRealization v) := openStar_pathConnectedSpace K v
  let Φ : K.openStarRealization v × (p ⁻¹' {K.vertex v}) → p ⁻¹' (K.openStarRealization v) :=
    fun ⟨y, e⟩ ↦ ⟨openStarCoveringSection K hp v e y, by
      rw [Set.mem_preimage, openStar_covering_section_proj K hp v e y]; exact y.2⟩
  have hΦ_cont : Continuous Φ := continuous_prod_of_discrete_right.mpr fun e ↦
    (openStarCoveringSection K hp v e).continuous.subtype_mk _
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨y₁, e₁⟩ ⟨y₂, e₂⟩ heq
    have hy : y₁ = y₂ := Subtype.ext <| by
      simpa only [Φ, openStar_covering_section_proj K hp v] using
        congrArg (fun z : p ⁻¹' (K.openStarRealization v) ↦ p z.1) heq
    subst hy
    have hsec := ContinuousMap.ext <| congr_fun <| hp.eq_of_comp_eq
      (openStarCoveringSection K hp v e₁).continuous
      (openStarCoveringSection K hp v e₂).continuous
      (funext fun y ↦ (openStar_covering_section_proj K hp v e₁ y).trans
        (openStar_covering_section_proj K hp v e₂ y).symm) y₁ (congrArg Subtype.val heq)
    exact Prod.ext rfl (Subtype.ext (by
      simpa only [openStar_covering_section_vertex] using congrArg
        (fun s : C(K.openStarRealization v, E) ↦ s ⟨K.vertex v, openStar_vertex_mem K v⟩) hsec))
  have hΦ_surj : Function.Surjective Φ := fun z ↦ by
    have _ : ContractibleSpace (K.openStarRealization v) := openStar_contractibleSpace K v
    have _ : SimplyConnectedSpace (K.openStarRealization v) := SimplyConnectedSpace.ofContractible _
    have _ : LocallyPathConnectedSpace (K.openStarRealization v) :=
      openStar_locallyPathConnectedSpace K v
    obtain ⟨s, ⟨hs_z, hs_comp⟩, _⟩ := hp.existsUnique_continuousMap_lifts
      ⟨Subtype.val, continuous_subtype_val⟩ ⟨p z.1, z.2⟩ z.1 rfl
    let e : p ⁻¹' {K.vertex v} := ⟨s ⟨K.vertex v, openStar_vertex_mem K v⟩,
      congr_fun hs_comp ⟨K.vertex v, openStar_vertex_mem K v⟩⟩
    exact ⟨(⟨p z.1, z.2⟩, e), Subtype.ext <|
      (congrFun (congrArg DFunLike.coe (openStar_covering_section_unique K hp v e s
        (fun y ↦ congr_fun hs_comp y) rfl).symm) ⟨p z.1, z.2⟩).trans hs_z⟩
  have hΦ_open : IsOpenMap Φ := by
    have hcomp_emb (e : p ⁻¹' {K.vertex v}) :
        Topology.IsOpenEmbedding (fun y : K.openStarRealization v ↦ Φ (y, e)) := by
      let hl := (hp.restrictPreimage (K.openStarRealization v)).isLocalHomeomorph
      refine hl.isOpenEmbedding_of_comp ?_
        ((openStarCoveringSection K hp v e).continuous.subtype_mk _)
      rw [show ((K.openStarRealization v).restrictPreimage p) ∘
          (fun y : K.openStarRealization v ↦ Φ (y, e)) = id from funext fun y ↦
        Subtype.ext (openStar_covering_section_proj K hp v e y)]
      exact Topology.IsOpenEmbedding.id
    rw [isOpenMap_iff_nhds_le]; rintro ⟨y, e⟩ S hS
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (Filter.mem_map.mp hS)
    refine Filter.mem_of_superset ((hcomp_emb e).isOpenMap.image_mem_nhds hU) ?_
    rintro _ ⟨y', hy', rfl⟩; exact hUV (Set.mk_mem_prod hy' (mem_of_mem_nhds hV))
  Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩) hΦ_cont hΦ_open

@[simp]
theorem openStar_covering_trivialization_apply_coe {ι E : Type*}
    (K : AbstractSimplicialComplex ι) [TopologicalSpace E] {p : E → Realization K}
    (hp : IsCoveringMap p) (v : ι) (y : K.openStarRealization v) (e : p ⁻¹' {K.vertex v}) :
    ((openStarCoveringTrivialization K hp v (y, e) :
      p ⁻¹' (K.openStarRealization v)) : E) = openStarCoveringSection K hp v e y := (rfl)

theorem openStar_covering_trivialization_proj {ι E : Type*}
    (K : AbstractSimplicialComplex ι) [TopologicalSpace E] {p : E → Realization K}
    (hp : IsCoveringMap p) (v : ι) (y : K.openStarRealization v) (e : p ⁻¹' {K.vertex v}) :
    p ((openStarCoveringTrivialization K hp v (y, e) :
      p ⁻¹' (K.openStarRealization v)) : E) = y.1 :=
  openStar_covering_section_proj K hp v e y

@[simp]
theorem openStar_covering_trivialization_symm_fst {ι E : Type*}
    (K : AbstractSimplicialComplex ι) [TopologicalSpace E] {p : E → Realization K}
    (hp : IsCoveringMap p) (v : ι) (z : p ⁻¹' (K.openStarRealization v)) :
    ((openStarCoveringTrivialization K hp v).symm z).1.1 = p z.1 :=
  (openStar_covering_trivialization_proj K hp v _ _).symm.trans
    (congrArg (fun w : p ⁻¹' (K.openStarRealization v) ↦ p w.1)
      ((openStarCoveringTrivialization K hp v).apply_symm_apply z))

/-- Every point `x ∈ K.openStarRealization v` is evenly covered by `p` with fiber
`p ⁻¹' {K.vertex v}`, witnessed explicitly by `K.openStarRealization v`. -/
theorem openStar_isEvenlyCovered {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) (v : ι)
    {x : Realization K} (hx : x ∈ K.openStarRealization v) :
    IsEvenlyCovered p x (p ⁻¹' {K.vertex v}) :=
  ⟨(hp (K.vertex v)).discreteTopology_fiber, K.openStarRealization v, hx,
    K.isOpen_openStarRealization v, (K.isOpen_openStarRealization v).preimage hp.continuous,
    (openStarCoveringTrivialization K hp v).symm,
    fun z ↦ openStar_covering_trivialization_symm_fst K hp v z⟩

/-- The open stars `{K.openStarRealization v}_{v : ι}` form an evenly covered open cover of
`Realization K` for every covering map `p : E → Realization K`. -/
theorem openStar_covering_openCover {ι E : Type*} (K : AbstractSimplicialComplex ι)
    [TopologicalSpace E] {p : E → Realization K} (hp : IsCoveringMap p) :
    (⋃ v : ι, K.openStarRealization v) = Set.univ ∧ ∀ v : ι, IsOpen (K.openStarRealization v) ∧
      Nonempty (K.openStarRealization v × (p ⁻¹' {K.vertex v}) ≃ₜ
        p ⁻¹' (K.openStarRealization v)) :=
  ⟨K.iUnion_openStarRealization, fun v ↦
    ⟨K.isOpen_openStarRealization v, ⟨openStarCoveringTrivialization K hp v⟩⟩⟩

end SimplicialRealizations

section NonVacuityWitnesses

/-- Concrete non-vacuity witness for `sheafOfSectionsOfCovering`: the trivial `ℤ`-sheeted
covering over `TopCat.of Bool` has two distinct global sections and its global sections identify
with `(TopCat.locallyConstantPresheaf X ℤ).obj (op ⊤)`. -/
theorem sheafOfSectionsOfCovering_witness_twoSheeted :
    ∃ (X : TopCat.{0}) (p : TauCeti.CoveringSpace X)
      (s₁ s₂ : (sheafOfSectionsOfCovering p).presheaf.obj (op ⊤)),
      s₁ ≠ s₂ ∧ Nonempty ((sheafOfSectionsOfCovering p).presheaf.obj (op ⊤) ≃
        (TopCat.locallyConstantPresheaf X ℤ).obj (op ⊤)) :=
  ⟨TopCat.of Bool, coveringProdFst (TopCat.of Bool) ℤ,
    (sheafOfSectionsOfCoveringProdFstEquiv ⊤).symm
      (LocallyConstant.const (⊤ : Opens (TopCat.of Bool)) (0 : ℤ)),
    (sheafOfSectionsOfCoveringProdFstEquiv ⊤).symm
      (LocallyConstant.const (⊤ : Opens (TopCat.of Bool)) (1 : ℤ)),
    fun h ↦ zero_ne_one (congrArg
      (fun s : (sheafOfSectionsOfCovering (coveringProdFst (TopCat.of Bool) ℤ)).presheaf.obj
        (op ⊤) ↦ (s.1 ⟨true, trivial⟩).2) h),
    ⟨sheafOfSectionsOfCoveringProdFstEquiv ⊤⟩⟩

/-- Concrete non-vacuity witness for `associatedSectionEquivEquivariantMap` over a connected
total space with nontrivial deck group (`ℝ → AddCircle 1`, trivial representation on `ℝ`). -/
theorem associatedSection_witness_addCircle :
    ∃ (E X G : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace X) (_ : ConnectedSpace E)
      (_ : Group G) (_ : Nontrivial G) (_ : MulAction G E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (ρ : G →* (ℝ →L[ℝ] ℝ)ˣ)
      (σ : ↥(associatedFlatSectionSubmodule hp ρ)),
      σ ≠ 0 ∧ (associatedFlatSectionEquivFixed hp ρ σ : ℝ) = (1 : ℝ) := by
  let G := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))
  let _ : MulAction G ℝ := Multiplicative.mulAction
  have hnt : Nontrivial G := ⟨⟨Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩, 1,
    fun h ↦ one_ne_zero (congrArg
      (fun g : G ↦ ((Multiplicative.toAdd g : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)) h)⟩⟩
  have hp : IsQuotientCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) G :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _
  let v : ↥(associatedSectionFixedSubmodule (𝕜 := ℝ) (F := ℝ) (G := G) 1) := ⟨1, fun _ ↦ rfl⟩
  let σ : ↥(associatedFlatSectionSubmodule hp 1) := (associatedFlatSectionEquivFixed hp 1).symm v
  refine ⟨ℝ, AddCircle (1 : ℝ), G, inferInstance, inferInstance, inferInstance,
    inferInstance, hnt, inferInstance, (↑), hp, 1, σ, fun h0 ↦ ?_,
    congrArg Subtype.val ((associatedFlatSectionEquivFixed hp 1).apply_symm_apply v)⟩
  have hv := congrArg (fun s ↦ (associatedFlatSectionEquivFixed hp 1 s : ℝ)) h0
  rw [(associatedFlatSectionEquivFixed hp 1).apply_symm_apply v] at hv; simp [v] at hv

/-- Concrete non-vacuity witness for `simplicialRealization_star_locallyConnected`: on the
1-simplex `⊤ : AbstractSimplicialComplex (Fin 2)`, the open star of `0` is open and contractible,
contains `vertex 0`, excludes `vertex 1`, and trivializes `Realization ⊤ × Fin 2 →
  Realization ⊤`. -/
theorem simplicialRealization_witness_oneSimplex :
    ∃ K : AbstractSimplicialComplex (Fin 2),
      LocallyConnectedSpace (AbstractSimplicialComplex.Realization K) ∧
      IsOpen (K.openStarRealization 0) ∧ ContractibleSpace (K.openStarRealization 0) ∧
      K.vertex 0 ∈ K.openStarRealization 0 ∧ K.vertex 1 ∉ K.openStarRealization 0 ∧
      Nonempty (K.openStarRealization 0 ×
        ((Prod.fst : AbstractSimplicialComplex.Realization K × Fin 2 →
          AbstractSimplicialComplex.Realization K) ⁻¹' {K.vertex 0}) ≃ₜ
        (Prod.fst : AbstractSimplicialComplex.Realization K × Fin 2 →
          AbstractSimplicialComplex.Realization K) ⁻¹' (K.openStarRealization 0)) :=
  ⟨⊤, simplicialRealization_locallyConnectedSpace ⊤,
    (⊤ : AbstractSimplicialComplex _).isOpen_openStarRealization 0,
    openStar_contractibleSpace ⊤ 0, openStar_vertex_mem ⊤ 0,
    by rw [(⊤ : AbstractSimplicialComplex (Fin 2)).mem_openStarRealization,
        AbstractSimplicialComplex.vertex_val, Finsupp.single_eq_of_ne (by decide)]
       exact lt_irrefl 0,
    ⟨openStarCoveringTrivialization ⊤ (covering_isCoveringMap_prodFst _ (Fin 2)) 0⟩⟩

end NonVacuityWitnesses

end AlgebraicTopology.CoveringSpanierInterop
