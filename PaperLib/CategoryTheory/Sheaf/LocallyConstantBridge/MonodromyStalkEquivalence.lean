module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.LocallyConstant.Stalks

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Sheaves.Functors
import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import TauCeti.Topology.Sheaves.Stalks

/-!
# Locally Constant Sheaves, Stalks, Constant-Sheaf Adjunction, and Deck-Action Monodromy

Develops locally constant sheaves of `R`-modules (`locallyConstantModuleSheaf`,
`IsLocallyConstantModuleSheaf`), stalk computations (`locallyConstantSheafStalkIso`,
`locallyConstantSheafCommRingStalkIso`), pullback and open-embedding functoriality
(`locallyConstantModuleSheafComap`), the constant-sheaf / global-sections adjunction
(`locallyConstantModuleSheafAdjunction`), and the deck-associated sheaf over a quotient covering
(`deckAssociatedSheaf`, `isLocallyConstant_deckAssociatedSheaf`,
`deckActionGlobalSectionsFixedPoints`).

All results use standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

namespace AlgebraicTopology.CoveringSpanierInterop

/-! ### Section 1: Locally constant module sheaves and stalk computation -/

section LocallyConstantModuleSheaf

section LocallyConstantModuleSheafObj

variable (X : TopCat.{u}) (R : Type u) [Ring R] (M : ModuleCat.{u} R)

/-- The presheaf of `R`-modules of locally constant `M`-valued functions on `X`. -/
@[expose] def locallyConstantModulePresheaf : X.Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (LocallyConstant U.unop M)
  map i := ModuleCat.ofHom
    (LocallyConstant.comapₗ R ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem locallyConstantModulePresheaf_obj (U : (Opens X)ᵒᵖ) :
    (locallyConstantModulePresheaf X R M).obj U = ModuleCat.of R (LocallyConstant U.unop M) := rfl

variable {X R M} in
@[simp] theorem locallyConstantModulePresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop M) :
    (locallyConstantModulePresheaf X R M).map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ := rfl

/-- Locally constant `M`-valued functions glue uniquely, so `locallyConstantModulePresheaf` is
a sheaf of `R`-modules. -/
theorem isSheaf_locallyConstantModulePresheaf :
    (locallyConstantModulePresheaf X R M).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
  change ∀ i, LocallyConstant (U i) M at sf
  have hmem (x : ↥(iSup U)) : ∃ i, x.1 ∈ U i := Opens.mem_iSup.mp x.2
  let g : ↥(iSup U) → M := fun x ↦ sf (hmem x).choose ⟨x, (hmem x).choose_spec⟩
  have hg (i : ι) (x : ↥(iSup U)) (hx : x.1 ∈ U i) : g x = sf i ⟨x, hx⟩ :=
    DFunLike.congr_fun (F := LocallyConstant ↥(U (hmem x).choose ⊓ U i) M)
      (hsf (hmem x).choose i) ⟨x, (hmem x).choose_spec, hx⟩
  have hgc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).mpr fun x ↦ by
    obtain ⟨i, hx⟩ := hmem x
    have hj : IsOpenEmbedding (Set.inclusion (Opens.leSupr U i).le : U i → ↥(iSup U)) :=
      .inclusion _ ((U i).isOpen.preimage continuous_subtype_val)
    rw [← Set.inclusion_right (Opens.leSupr U i).le x hx, ← hj.map_nhds_eq, Filter.eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sf i).isLocallyConstant
      ⟨x, hx⟩] with z hz
    rw [hg i _ z.2, hg i _ hx]; exact hz
  refine ⟨(⟨g, hgc⟩ : LocallyConstant ↥(iSup U) M),
    fun i ↦ LocallyConstant.ext fun x ↦ hg i ⟨x.1, (Opens.leSupr U i).le x.2⟩ x.2,
    fun t ht ↦ LocallyConstant.ext fun x ↦ ?_⟩
  obtain ⟨i, hx⟩ := hmem x
  exact (DFunLike.congr_fun (F := LocallyConstant (U i) M) (ht i) ⟨x, hx⟩).trans (hg i x hx).symm

/-- The sheaf of `R`-modules of locally constant `M`-valued functions on `X`. -/
@[expose] def locallyConstantModuleSheaf : X.Sheaf (ModuleCat.{u} R) :=
  ⟨locallyConstantModulePresheaf X R M, isSheaf_locallyConstantModulePresheaf X R M⟩

theorem locallyConstantModuleSheaf_presheaf :
    (locallyConstantModuleSheaf X R M).presheaf = locallyConstantModulePresheaf X R M := rfl

end LocallyConstantModuleSheafObj

/-- Functoriality of `locallyConstantModuleSheaf X R M` in the `R`-module `M`. -/
@[expose] def locallyConstantModuleSheafFunctor (X : TopCat.{u}) (R : Type u) [Ring R] :
    ModuleCat.{u} R ⥤ X.Sheaf (ModuleCat.{u} R) where
  obj M := locallyConstantModuleSheaf X R M
  map {_ _} φ := ObjectProperty.homMk
    { app := fun _ ↦ ModuleCat.ofHom (LocallyConstant.mapₗ R φ.hom)
      naturality := fun {_ _} _ ↦ by ext f; rfl }
  map_id _ := by ext U f; rfl
  map_comp _ _ := by ext U f; rfl

theorem locallyConstantModuleSheafFunctor_obj (X : TopCat.{u}) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) :
    (locallyConstantModuleSheafFunctor X R).obj M = locallyConstantModuleSheaf X R M := rfl

@[simp] theorem locallyConstantModuleSheafFunctor_map_hom_app_apply {X : TopCat.{u}}
    {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (φ : M ⟶ N) (U : (Opens X)ᵒᵖ)
    (f : LocallyConstant U.unop M) :
    ((locallyConstantModuleSheafFunctor X R).map φ).hom.app U f = f.map φ.hom := rfl

end LocallyConstantModuleSheaf

section Stalks
variable (X : TopCat.{u}) (R : Type u) [Ring R] (M : ModuleCat.{u} R)
private theorem locallyConstant_exists_open_const {X : TopCat.{u}} {M : Type u} {U : Opens X}
    (s : LocallyConstant U M) (x : X) (hx : x ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧ ∀ y : W, s ⟨y.1, hWU y.2⟩ = s ⟨x, hx⟩ := by
  obtain ⟨V, hV, hxV, hVs⟩ := s.isLocallyConstant.exists_open ⟨x, hx⟩
  refine ⟨⟨Subtype.val '' V, U.isOpen.isOpenMap_subtype_val _ hV⟩,
    by rintro _ ⟨y, _, rfl⟩; exact y.2, ⟨⟨x, hx⟩, hxV, rfl⟩, ?_⟩
  rintro ⟨_, z, hz, rfl⟩; exact hVs z hz

private def locallyConstantModuleStalkEval (x : X) :
    (locallyConstantModuleSheaf X R M).presheaf.stalk x ⟶ M :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ locallyConstantModulePresheaf X R M)
    { pt := M
      ι := { app := fun U ↦ ModuleCat.ofHom (LocallyConstant.evalₗ R ⟨x, U.unop.2⟩)
             naturality := fun _ _ _ ↦ by ext; rfl } }

/-- The germ at `x` of a locally constant section `f` on `U` equals the germ of the global
constant function with value `f ⟨x, hx⟩`. -/
theorem locallyConstantSheaf_germ_eq_const (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U M) :
    (locallyConstantModuleSheaf X R M).presheaf.germ U x hx f =
      (locallyConstantModuleSheaf X R M).presheaf.germ ⊤ x trivial
        (LocallyConstant.const (⊤ : Opens X) (f ⟨x, hx⟩)) := by
  obtain ⟨W, hWU, hxW, hf⟩ := locallyConstant_exists_open_const f x hx
  have he : (locallyConstantModulePresheaf X R M).map (homOfLE hWU).op f =
      (locallyConstantModulePresheaf X R M).map (homOfLE (le_top : W ≤ ⊤)).op
        (LocallyConstant.const (⊤ : Opens X) (f ⟨x, hx⟩)) := LocallyConstant.ext hf
  exact (TopCat.Presheaf.germ_res_apply (locallyConstantModulePresheaf X R M)
    (homOfLE hWU) x hxW f).symm.trans <| (congrArg ((locallyConstantModulePresheaf X R M).germ W
      x hxW) he).trans (TopCat.Presheaf.germ_res_apply _ (homOfLE (le_top : W ≤ ⊤)) x hxW _)

/-- Evaluation at `x` identifies the stalk of `locallyConstantModuleSheaf X R M` at `x` with
`M`. Its inverse maps `m : M` to the germ of `LocallyConstant.const ⊤ m`. -/
def locallyConstantSheafStalkIso (x : X) :
    (locallyConstantModuleSheaf X R M).presheaf.stalk x ≅ M where
  hom := locallyConstantModuleStalkEval X R M x
  inv := ModuleCat.ofHom (LocallyConstant.constₗ R) ≫
    (locallyConstantModuleSheaf X R M).presheaf.germ ⊤ x trivial
  hom_inv_id := TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ by
    ext f; let g : LocallyConstant U M := f
    have hev : locallyConstantModuleStalkEval X R M x
        ((locallyConstantModuleSheaf X R M).presheaf.germ U x hx g) = g ⟨x, hx⟩ :=
      ConcreteCategory.congr_hom (colimit.ι_desc
        (F := (OpenNhds.inclusion x).op ⋙ locallyConstantModulePresheaf X R M) _ (op ⟨U, hx⟩)) g
    exact (congrArg (fun m : M ↦ (locallyConstantModuleSheaf X R M).presheaf.germ ⊤ x
      trivial (LocallyConstant.const (⊤ : Opens X) m)) hev).trans
      (locallyConstantSheaf_germ_eq_const X R M x U hx g).symm
  inv_hom_id := by
    ext m; exact ConcreteCategory.congr_hom (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙
      locallyConstantModulePresheaf X R M) _ (op ⟨⊤, trivial⟩)) (LocallyConstant.const _ m)

@[simp] theorem locallyConstantSheaf_stalk_iso_hom_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U M) :
    (locallyConstantSheafStalkIso X R M x).hom
      ((locallyConstantModuleSheaf X R M).presheaf.germ U x hx f) = f ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc
    (F := (OpenNhds.inclusion x).op ⋙ locallyConstantModulePresheaf X R M) _ (op ⟨U, hx⟩)) f

@[simp] theorem locallyConstantSheaf_stalk_iso_inv_apply (x : X) (m : M) :
    (locallyConstantSheafStalkIso X R M x).inv m =
      (locallyConstantModuleSheaf X R M).presheaf.germ ⊤ x trivial
        (LocallyConstant.const (⊤ : Opens X) m) := by rfl

@[simp] theorem locallyConstantSheaf_germ_eq_iff (x : X) {U V : Opens X} (hxU : x ∈ U)
    (hxV : x ∈ V) (f : LocallyConstant U M) (g : LocallyConstant V M) :
    (locallyConstantModuleSheaf X R M).presheaf.germ U x hxU f =
      (locallyConstantModuleSheaf X R M).presheaf.germ V x hxV g ↔ f ⟨x, hxU⟩ = g ⟨x, hxV⟩ :=
  ⟨fun h ↦ (locallyConstantSheaf_stalk_iso_hom_germ X R M x U hxU f).symm.trans
    ((congrArg (locallyConstantSheafStalkIso X R M x).hom h).trans
      (locallyConstantSheaf_stalk_iso_hom_germ X R M x V hxV g)),
   fun h ↦ (locallyConstantSheaf_germ_eq_const X R M x U hxU f).trans
    ((congrArg (fun m : M ↦ (locallyConstantModuleSheaf X R M).presheaf.germ ⊤ x trivial
      (LocallyConstant.const (⊤ : Opens X) m)) h).trans
        (locallyConstantSheaf_germ_eq_const X R M x V hxV g).symm)⟩

variable {M} in
/-- Naturality of `locallyConstantSheafStalkIso` in the coefficient module `M`. -/
@[reassoc (attr := simp)]
theorem locallyConstantSheaf_stalk_iso_naturality {N : ModuleCat.{u} R} (φ : M ⟶ N) (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
        ((locallyConstantModuleSheafFunctor X R).map φ).hom ≫
      (locallyConstantSheafStalkIso X R N x).hom =
    (locallyConstantSheafStalkIso X R M x).hom ≫ φ := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]; ext f
  exact (locallyConstantSheaf_stalk_iso_hom_germ X R N x U hx _).trans
    (congrArg φ (locallyConstantSheaf_stalk_iso_hom_germ X R M x U hx f).symm)

variable {M} in
/-- Naturality of the inverse of `locallyConstantSheafStalkIso` in `M`. -/
@[reassoc (attr := simp)]
theorem locallyConstantSheaf_stalk_iso_inv_naturality {N : ModuleCat.{u} R} (φ : M ⟶ N) (x : X) :
    φ ≫ (locallyConstantSheafStalkIso X R N x).inv =
      (locallyConstantSheafStalkIso X R M x).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
          ((locallyConstantModuleSheafFunctor X R).map φ).hom := by
  refine (Iso.comp_inv_eq (locallyConstantSheafStalkIso X R N x)).mpr ?_
  erw [Category.assoc, locallyConstantSheaf_stalk_iso_naturality]
  exact (Iso.inv_hom_id_assoc (locallyConstantSheafStalkIso X R M x) φ).symm
end Stalks

section CommRingStalks
variable (X : TopCat.{u}) (R : Type u) [CommRing R]
private def locallyConstantCommRingStalkEval (x : X) :
    (TopCat.locallyConstantSheaf X R).presheaf.stalk x ⟶ CommRingCat.of R :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ TopCat.locallyConstantPresheaf X R)
    { pt := CommRingCat.of R
      ι := { app := fun U ↦ CommRingCat.ofHom (LocallyConstant.evalRingHom ⟨x, U.unop.2⟩)
             naturality := fun _ _ _ ↦ by ext; rfl } }

/-- Evaluation identifies the `CommRingCat` stalk of `TopCat.locallyConstantSheaf X R` at `x`
with `CommRingCat.of R`. -/
def locallyConstantSheafCommRingStalkIso (x : X) :
    (TopCat.locallyConstantSheaf X R).presheaf.stalk x ≅ CommRingCat.of R where
  hom := locallyConstantCommRingStalkEval X R x
  inv := CommRingCat.ofHom LocallyConstant.constRingHom ≫
    (TopCat.locallyConstantSheaf X R).presheaf.germ ⊤ x trivial
  hom_inv_id := TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ by
    ext f; let g : LocallyConstant U R := f
    have hev : locallyConstantCommRingStalkEval X R x
        ((TopCat.locallyConstantSheaf X R).presheaf.germ U x hx g) = g ⟨x, hx⟩ :=
      ConcreteCategory.congr_hom (colimit.ι_desc
        (F := (OpenNhds.inclusion x).op ⋙ TopCat.locallyConstantPresheaf X R) _ (op ⟨U, hx⟩)) g
    obtain ⟨W, hWU, hxW, hf⟩ := locallyConstant_exists_open_const g x hx
    have he : (TopCat.locallyConstantPresheaf X R).map (homOfLE hWU).op g =
        (TopCat.locallyConstantPresheaf X R).map (homOfLE (le_top : W ≤ ⊤)).op
          (LocallyConstant.const (⊤ : Opens X) (g ⟨x, hx⟩)) := LocallyConstant.ext hf
    have hconst := (TopCat.Presheaf.germ_res_apply (TopCat.locallyConstantPresheaf X R)
      (homOfLE hWU) x hxW g).symm.trans <| (congrArg ((TopCat.locallyConstantPresheaf X R).germ W
        x hxW) he).trans (TopCat.Presheaf.germ_res_apply _ (homOfLE (le_top : W ≤ ⊤)) x hxW _)
    exact (congrArg (fun r : R ↦ (TopCat.locallyConstantSheaf X R).presheaf.germ ⊤ x
      trivial (LocallyConstant.const (⊤ : Opens X) r)) hev).trans hconst.symm
  inv_hom_id := by
    ext r; exact ConcreteCategory.congr_hom (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙
      TopCat.locallyConstantPresheaf X R) _ (op ⟨⊤, trivial⟩)) (LocallyConstant.const _ r)

@[simp] theorem locallyConstantSheaf_commRing_stalk_iso_hom_germ (x : X) (U : Opens X)
    (hx : x ∈ U) (f : LocallyConstant U R) :
    (locallyConstantSheafCommRingStalkIso X R x).hom
      ((TopCat.locallyConstantSheaf X R).presheaf.germ U x hx f) = f ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc
    (F := (OpenNhds.inclusion x).op ⋙ TopCat.locallyConstantPresheaf X R) _ (op ⟨U, hx⟩)) f

@[simp] theorem locallyConstantSheaf_commRing_stalk_iso_inv_apply (x : X) (r : R) :
    (locallyConstantSheafCommRingStalkIso X R x).inv r =
      (TopCat.locallyConstantSheaf X R).presheaf.germ ⊤ x trivial
        (LocallyConstant.const (⊤ : Opens X) r) := by rfl

/-- Compatibility between `locallyConstantSheafCommRingStalkIso` and `TauCeti`'s
`TopCat.locallyConstantRingCatStalkIso` via forgetting commutativity. -/
theorem locallyConstantSheaf_commRing_stalk_iso_forget₂ (x : X) :
    (forget₂ CommRingCat.{u} RingCat.{u}).map (locallyConstantSheafCommRingStalkIso X R x).hom =
      (preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
        ((OpenNhds.inclusion x).op ⋙ TopCat.locallyConstantPresheaf X R)).hom ≫
        (TopCat.locallyConstantRingCatStalkIso (X := X) (R := R) x).hom := by
  refine (Iso.inv_comp_eq _).mp (colimit.hom_ext fun U ↦ ?_); ext f
  have h1 := ConcreteCategory.congr_hom (ι_preservesColimitIso_inv
    (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion x).op ⋙ TopCat.locallyConstantPresheaf X R) U) f
  change (locallyConstantSheafCommRingStalkIso X R x).hom
      ((preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
          ((OpenNhds.inclusion x).op ⋙ TopCat.locallyConstantPresheaf X R)).inv
        (colimit.ι (((OpenNhds.inclusion x).op ⋙ TopCat.locallyConstantPresheaf X R) ⋙
          forget₂ CommRingCat.{u} RingCat.{u}) U f)) =
    (TopCat.locallyConstantRingCatStalkIso (X := X) (R := R) x).hom
      ((TopCat.locallyConstantRingCatPresheaf X R).germ U.unop.1 x U.unop.2 f)
  rw [← ConcreteCategory.comp_apply (colimit.ι _ U) (preservesColimitIso _ _).inv f, h1]
  exact (locallyConstantSheaf_commRing_stalk_iso_hom_germ X R x U.unop.1 U.unop.2 f).trans
    (TopCat.locallyConstantRingCatStalkIso_hom_germ x U.unop.1 U.unop.2 f).symm

end CommRingStalks

section OpenEmbeddingAndLocallyConstant

private def openEmbeddingImageHomeomorph {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) (V : Opens U) : V ≃ₜ ↥(hj.functor.obj V) where
  toEquiv := Equiv.Set.image j V hj.injective
  continuous_toFun := (j.hom.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hj.isEmbedding.comp .subtypeVal).continuous_iff.mpr <| by
    have heq : (fun y : ↥(hj.functor.obj V) ↦
        j ((Equiv.Set.image j V hj.injective).symm y).1) = Subtype.val :=
      funext fun y ↦ congrArg Subtype.val ((Equiv.Set.image j V hj.injective).apply_symm_apply y)
    change Continuous (fun y : ↥(hj.functor.obj V) ↦
      j ((Equiv.Set.image j V hj.injective).symm y).1)
    rw [heq]; exact continuous_subtype_val

private lemma openEmbedding_functor_map_le {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) (W : Opens Y) : hj.functor.obj ((Opens.map j).obj W) ≤ W :=
  Set.image_preimage_subset j W

private def openEmbeddingStalkHom {C : Type*} [Category.{u} C] [HasColimits C]
    {U Y : TopCat.{u}} {j : U ⟶ Y} (hj : IsOpenEmbedding j) (F : Y.Sheaf C) (u : U) :
    ((hj.sheafPullback C).obj F).presheaf.stalk u ⟶ F.presheaf.stalk (j u) :=
  colimit.desc ((OpenNhds.inclusion u).op ⋙ ((hj.sheafPullback C).obj F).presheaf)
    { pt := F.presheaf.stalk (j u)
      ι := { app := fun V ↦ F.presheaf.germ (hj.functor.obj V.unop.1) (j u)
               (Set.mem_image_of_mem j V.unop.2)
             naturality := fun _ W i ↦ by
               erw [Category.comp_id]
               exact F.presheaf.germ_res (hj.functor.map i.unop) (j u)
                 (Set.mem_image_of_mem j W.unop.2) } }

@[reassoc] private theorem openEmbeddingStalkHom_germ {C : Type*} [Category.{u} C] [HasColimits C]
    {U Y : TopCat.{u}} {j : U ⟶ Y} (hj : IsOpenEmbedding j) (F : Y.Sheaf C) (u : U)
    (V : Opens U) (hu : u ∈ V) :
    ((hj.sheafPullback C).obj F).presheaf.germ V u hu ≫ openEmbeddingStalkHom hj F u =
      F.presheaf.germ (hj.functor.obj V) (j u) (Set.mem_image_of_mem j hu) :=
  colimit.ι_desc (F := (OpenNhds.inclusion u).op ⋙ ((hj.sheafPullback C).obj F).presheaf)
    _ (op (⟨V, hu⟩ : OpenNhds u))

private def openEmbeddingStalkInv {C : Type*} [Category.{u} C] [HasColimits C]
    {U Y : TopCat.{u}} {j : U ⟶ Y} (hj : IsOpenEmbedding j) (F : Y.Sheaf C) (u : U) :
    F.presheaf.stalk (j u) ⟶ ((hj.sheafPullback C).obj F).presheaf.stalk u :=
  colimit.desc ((OpenNhds.inclusion (j u)).op ⋙ F.presheaf)
    { pt := ((hj.sheafPullback C).obj F).presheaf.stalk u
      ι := { app := fun W ↦ F.presheaf.map (homOfLE (openEmbedding_functor_map_le hj
                 W.unop.1)).op ≫ ((hj.sheafPullback C).obj F).presheaf.germ
               ((Opens.map j).obj W.unop.1) u W.unop.2
             naturality := fun W₁ W₂ i ↦ by
               erw [Category.comp_id]
               have hc : F.presheaf.map ((OpenNhds.inclusion (j u)).op.map i) ≫
                     F.presheaf.map (homOfLE (openEmbedding_functor_map_le hj W₂.unop.1)).op =
                   F.presheaf.map (homOfLE (openEmbedding_functor_map_le hj W₁.unop.1)).op ≫
                     ((hj.sheafPullback C).obj F).presheaf.map ((Opens.map j).map i.unop).op := by
                 change F.presheaf.map (homOfLE (X := Opens Y) i.unop.le).op ≫ F.presheaf.map _ =
                   F.presheaf.map _ ≫ F.presheaf.map (hj.functor.map ((Opens.map j).map i.unop)).op
                 rw [← F.presheaf.map_comp, ← F.presheaf.map_comp]
                 exact congrArg F.presheaf.map (Subsingleton.elim _ _)
               erw [← Category.assoc, hc, Category.assoc, ((hj.sheafPullback C).obj
                 F).presheaf.germ_res ((Opens.map j).map i.unop) u W₂.unop.2]; rfl } }

@[reassoc] private theorem openEmbeddingStalkInv_germ {C : Type*} [Category.{u} C] [HasColimits C]
    {U Y : TopCat.{u}} {j : U ⟶ Y} (hj : IsOpenEmbedding j) (F : Y.Sheaf C) (u : U)
    (W : Opens Y) (hW : j u ∈ W) :
    F.presheaf.germ W (j u) hW ≫ openEmbeddingStalkInv hj F u =
    F.presheaf.map (homOfLE (openEmbedding_functor_map_le hj W)).op ≫
      ((hj.sheafPullback C).obj F).presheaf.germ ((Opens.map j).obj W) u hW :=
  colimit.ι_desc (F := (OpenNhds.inclusion (j u)).op ⋙ F.presheaf) _ (op (⟨W, hW⟩ : OpenNhds (j u)))

/-- Restricting a sheaf along an open embedding `j : U ⟶ Y` via `hj.sheafPullback` preserves
stalks: `((hj.sheafPullback C).obj F).presheaf.stalk u ≅ F.presheaf.stalk (j u)`. -/
def openEmbeddingSheafPullbackStalkIso {C : Type*} [Category.{u} C]
    [HasColimits C] {U Y : TopCat.{u}} {j : U ⟶ Y} (hj : IsOpenEmbedding j)
    (F : Y.Sheaf C) (u : U) :
    ((hj.sheafPullback C).obj F).presheaf.stalk u ≅ F.presheaf.stalk (j u) where
  hom := openEmbeddingStalkHom hj F u
  inv := openEmbeddingStalkInv hj F u
  hom_inv_id := TopCat.Presheaf.stalk_hom_ext _ fun V hu ↦ by
    rw [Category.comp_id, ← Category.assoc, openEmbeddingStalkHom_germ]
    erw [openEmbeddingStalkInv_germ]
    have hle : V ≤ (Opens.map j).obj (hj.functor.obj V) := fun x hx ↦ ⟨x, hx, rfl⟩
    have hcomp : F.presheaf.map (homOfLE (openEmbedding_functor_map_le hj (hj.functor.obj V))).op
        ≫ ((hj.sheafPullback C).obj F).presheaf.map (homOfLE hle).op = 𝟙 _ := by
      change F.presheaf.map _ ≫ F.presheaf.map (hj.functor.map (homOfLE hle)).op = _
      rw [← F.presheaf.map_comp]
      exact (congrArg F.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (F.presheaf.map_id _)
    erw [← ((hj.sheafPullback C).obj F).presheaf.germ_res (homOfLE hle) u hu,
      ← Category.assoc, hcomp, Category.id_comp]
  inv_hom_id := TopCat.Presheaf.stalk_hom_ext _ fun W hW ↦ by
    rw [Category.comp_id, ← Category.assoc, openEmbeddingStalkInv_germ]
    erw [Category.assoc, openEmbeddingStalkHom_germ]
    exact F.presheaf.germ_res (homOfLE (openEmbedding_functor_map_le hj W)) (j u)
      (Set.mem_image_of_mem j hW)

@[reassoc (attr := simp)] theorem IsLocallyConstantModuleSheaf_openEmbedding_stalkIso_hom_germ
    {C : Type*} [Category.{u} C] [HasColimits C] {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) (F : Y.Sheaf C) (u : U) (V : Opens U) (hu : u ∈ V) :
    ((hj.sheafPullback C).obj F).presheaf.germ V u hu ≫
      (openEmbeddingSheafPullbackStalkIso hj F u).hom =
    F.presheaf.germ (hj.functor.obj V) (j u) (Set.mem_image_of_mem j hu) :=
  openEmbeddingStalkHom_germ hj F u V hu

@[reassoc (attr := simp)] theorem IsLocallyConstantModuleSheaf_openEmbedding_stalkIso_inv_germ
    {C : Type*} [Category.{u} C] [HasColimits C] {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) (F : Y.Sheaf C) (u : U) (W : Opens Y) (hW : j u ∈ W) :
    F.presheaf.germ W (j u) hW ≫
      (openEmbeddingSheafPullbackStalkIso hj F u).inv =
    F.presheaf.map (homOfLE (Set.image_preimage_subset j W)).op ≫
      ((hj.sheafPullback C).obj F).presheaf.germ ((Opens.map j).obj W) u hW :=
  openEmbeddingStalkInv_germ hj F u W hW

/-- Pulling back `locallyConstantModuleSheaf Y R M` along an open embedding `j : U ⟶ Y` via
`hj.sheafPullback` yields a sheaf canonically isomorphic to `locallyConstantModuleSheaf U R M`. -/
def locallyConstantModuleSheafOpenEmbeddingIso {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) (R : Type u) [Ring R] (M : ModuleCat.{u} R) :
    (hj.sheafPullback (ModuleCat.{u} R)).obj (locallyConstantModuleSheaf Y R M) ≅
      locallyConstantModuleSheaf U R M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun V ↦ (LocallyConstant.congrLeftₗ R
      (openEmbeddingImageHomeomorph hj V.unop).symm).toModuleIso)
    fun {_ _} _ ↦ by ext f; rfl)

theorem locallyConstantModuleSheaf_openEmbeddingIso_hom_hom_app_apply
    {U Y : TopCat.{u}} {j : U ⟶ Y} (hj : IsOpenEmbedding j) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (V : (Opens U)ᵒᵖ)
    (f : LocallyConstant ↥(hj.functor.obj V.unop) M) (v : V.unop) :
    (show LocallyConstant V.unop M from
        (locallyConstantModuleSheafOpenEmbeddingIso hj R M).hom.hom.app V f) v =
      f ⟨j v.1, Set.mem_image_of_mem j v.2⟩ := by rfl

theorem locallyConstantModuleSheaf_openEmbeddingIso_inv_hom_app_apply
    {U Y : TopCat.{u}} {j : U ⟶ Y} (hj : IsOpenEmbedding j) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (V : (Opens U)ᵒᵖ)
    (f : LocallyConstant V.unop M) (y : hj.functor.obj V.unop) :
    (show LocallyConstant ↥(hj.functor.obj V.unop) M from
        (locallyConstantModuleSheafOpenEmbeddingIso hj R M).inv.hom.app V f) y =
      f ⟨y.2.choose, y.2.choose_spec.1⟩ := by rfl

/-- A sheaf of `R`-modules `F` on `X` is **locally constant** if every point `x : X` has an
open neighborhood `U` and an `R`-module `M` such that the restriction of `F` to `U` is
isomorphic to `locallyConstantModuleSheaf (TopCat.of U) R M`. -/
def IsLocallyConstantModuleSheaf {X : TopCat.{u}} {R : Type u} [Ring R]
    (F : X.Sheaf (ModuleCat.{u} R)) : Prop :=
  ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (M : ModuleCat.{u} R),
    Nonempty ((U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
      locallyConstantModuleSheaf (TopCat.of U) R M)

theorem IsLocallyConstantModuleSheaf_def {X : TopCat.{u}} {R : Type u} [Ring R]
    (F : X.Sheaf (ModuleCat.{u} R)) :
    IsLocallyConstantModuleSheaf F ↔
      ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (M : ModuleCat.{u} R),
        Nonempty ((U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
          locallyConstantModuleSheaf (TopCat.of U) R M) := Iff.rfl

/-- Equivalence of `IsLocallyConstantModuleSheaf` with using `TopCat.Sheaf.pullback`. -/
theorem IsLocallyConstantModuleSheaf_iff_pullback {X : TopCat.{u}} {R : Type u} [Ring R]
    (F : X.Sheaf (ModuleCat.{u} R)) :
    IsLocallyConstantModuleSheaf F ↔
      ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (M : ModuleCat.{u} R),
        Nonempty ((TopCat.Sheaf.pullback (ModuleCat.{u} R) U.inclusion').obj F ≅
          locallyConstantModuleSheaf (TopCat.of U) R M) :=
  forall_congr' fun _ ↦ exists_congr fun U ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨e⟩ ↦ ⟨(U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} R)).app F ≪≫ e⟩,
     fun ⟨e⟩ ↦ ⟨((U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} R)).app F).symm ≪≫ e⟩⟩

theorem IsLocallyConstantModuleSheaf.of_iso {X : TopCat.{u}} {R : Type u} [Ring R]
    {F G : X.Sheaf (ModuleCat.{u} R)} (e : F ≅ G) (hF : IsLocallyConstantModuleSheaf F) :
    IsLocallyConstantModuleSheaf G := fun x ↦
  let ⟨U, hx, M, ⟨iso⟩⟩ := hF x
  ⟨U, hx, M, ⟨(U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).mapIso e.symm ≪≫ iso⟩⟩

theorem IsLocallyConstantModuleSheaf_congr {X : TopCat.{u}} {R : Type u} [Ring R]
    {F G : X.Sheaf (ModuleCat.{u} R)} (e : F ≅ G) :
    IsLocallyConstantModuleSheaf F ↔ IsLocallyConstantModuleSheaf G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

theorem IsLocallyConstantModuleSheaf_locallyConstantModuleSheaf (X : TopCat.{u}) (R : Type u)
    [Ring R] (M : ModuleCat.{u} R) :
    IsLocallyConstantModuleSheaf (locallyConstantModuleSheaf X R M) := fun _ ↦
  ⟨⊤, trivial, M, ⟨locallyConstantModuleSheafOpenEmbeddingIso (⊤ : Opens X).isOpenEmbedding R M⟩⟩

/-- Given a local trivialization of `F` over `U ∋ x` with fiber `M`, the stalk of `F` at `x` is
isomorphic to `M`. -/
def IsLocallyConstantModuleSheaf.stalkIsoOfTrivialization {X : TopCat.{u}} {R : Type u} [Ring R]
    {F : X.Sheaf (ModuleCat.{u} R)} {U : Opens X} {x : X} (hx : x ∈ U) {M : ModuleCat.{u} R}
    (e : (U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
      locallyConstantModuleSheaf (TopCat.of U) R M) : F.presheaf.stalk x ≅ M :=
  let ux : (Opens.toTopCat X).obj U := ⟨x, hx⟩
  let e' : (U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
      locallyConstantModuleSheaf ((Opens.toTopCat X).obj U) R M := e
  (openEmbeddingSheafPullbackStalkIso U.isOpenEmbedding F ux).symm ≪≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) ux).mapIso
      ((TopCat.Sheaf.forget (ModuleCat.{u} R) ((Opens.toTopCat X).obj U)).mapIso e') ≪≫
    locallyConstantSheafStalkIso ((Opens.toTopCat X).obj U) R M ux

/-- Two points in the same trivializing open `U` of `F` have isomorphic stalks. -/
def IsLocallyConstantModuleSheaf.stalkIsoCongrOfTrivialization {X : TopCat.{u}} {R : Type u}
    [Ring R] {F : X.Sheaf (ModuleCat.{u} R)} {U : Opens X} {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    {M : ModuleCat.{u} R}
    (e : (U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
      locallyConstantModuleSheaf (TopCat.of U) R M) : F.presheaf.stalk x ≅ F.presheaf.stalk y :=
  IsLocallyConstantModuleSheaf.stalkIsoOfTrivialization hx e ≪≫
    (IsLocallyConstantModuleSheaf.stalkIsoOfTrivialization hy e).symm

/-- On a preconnected open set `V : Opens X` containing `x`, evaluation at `x` identifies
`Γ(V, locallyConstantModuleSheaf X R M)` with `M`. -/
def locallyConstantSheafConnectedOpenEvalIso (X : TopCat.{u}) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (V : Opens X) [PreconnectedSpace V] (x : X) (hx : x ∈ V) :
    (locallyConstantModuleSheaf X R M).presheaf.obj (op V) ≅ M :=
  LinearEquiv.toModuleIso
    { toFun := LocallyConstant.evalₗ R ⟨x, hx⟩, invFun := LocallyConstant.const V
      left_inv := fun f ↦ by ext y; exact (f.apply_eq_of_preconnectedSpace y ⟨x, hx⟩).symm
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem locallyConstantSheaf_connectedOpen_evalIso_hom_apply (X : TopCat.{u}) (R : Type u)
    [Ring R] (M : ModuleCat.{u} R) (V : Opens X) [PreconnectedSpace V] (x : X) (hx : x ∈ V)
    (f : LocallyConstant V M) :
    (locallyConstantSheafConnectedOpenEvalIso X R M V x hx).hom f = f ⟨x, hx⟩ := by rfl

@[simp] theorem locallyConstantSheaf_connectedOpen_evalIso_inv_apply (X : TopCat.{u}) (R : Type u)
    [Ring R] (M : ModuleCat.{u} R) (V : Opens X) [PreconnectedSpace V] (x : X) (hx : x ∈ V)
    (m : M) :
    (locallyConstantSheafConnectedOpenEvalIso X R M V x hx).inv m =
      LocallyConstant.const V m := by rfl

/-- On a preconnected open `V ∋ x`, the germ map of `locallyConstantModuleSheaf X R M` from `V`
to the stalk at `x` is an isomorphism. -/
theorem locallyConstantSheaf_isIso_germ_of_preconnected (X : TopCat.{u}) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (V : Opens X) [PreconnectedSpace V] (x : X) (hx : x ∈ V) :
    IsIso ((locallyConstantModuleSheaf X R M).presheaf.germ V x hx) := by
  have hfac : (locallyConstantModuleSheaf X R M).presheaf.germ V x hx =
      (locallyConstantSheafConnectedOpenEvalIso X R M V x hx).hom ≫
        (locallyConstantSheafStalkIso X R M x).inv := by
    ext f; exact locallyConstantSheaf_germ_eq_const X R M x V hx f
  rw [hfac]; infer_instance

private theorem isIso_germ_congr {C : Type*} [Category.{u} C] [HasColimits C]
    {X : TopCat.{u}} (F : X.Sheaf C) {V₁ V₂ : Opens X} (h : V₁ = V₂) {x : X} (hx₁ : x ∈ V₁)
    (hx₂ : x ∈ V₂) (hi : IsIso (F.presheaf.germ V₁ x hx₁)) : IsIso (F.presheaf.germ V₂ x hx₂) := by
  cases h; exact hi

/-- On a preconnected open `V ≤ U` inside a trivializing neighborhood `U` of a locally constant
sheaf `F`, the germ map `F(V) ⟶ F_x` is an isomorphism for every `x ∈ V`. -/
theorem IsLocallyConstantModuleSheaf.isIso_germ_of_preconnected {X : TopCat.{u}} {R : Type u}
    [Ring R] {F : X.Sheaf (ModuleCat.{u} R)} {U : Opens X} {M : ModuleCat.{u} R}
    (e : (U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
      locallyConstantModuleSheaf (TopCat.of U) R M)
    {V : Opens X} (hVU : V ≤ U) [PreconnectedSpace V] {x : X} (hx : x ∈ V) :
    IsIso (F.presheaf.germ V x hx) := by
  let e' : (U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
      locallyConstantModuleSheaf ((Opens.toTopCat X).obj U) R M := e
  let V' : Opens ((Opens.toTopCat X).obj U) := (Opens.map U.inclusion').obj V
  have hV'eq : U.isOpenEmbedding.functor.obj V' = V := by
    ext y; change y ∈ U.inclusion' '' (U.inclusion' ⁻¹' (V : Set X)) ↔ y ∈ V
    simp only [Opens.coe_inclusion']; constructor
    · rintro ⟨_, hy, rfl⟩; exact hy
    · intro hy; exact ⟨⟨y, hVU hy⟩, hy, rfl⟩
  let eV' : V' ≃ₜ V := (openEmbeddingImageHomeomorph U.isOpenEmbedding V').trans
    (Homeomorph.setCongr (congrArg SetLike.coe hV'eq))
  have hpre : PreconnectedSpace V' := ⟨by
    simpa [Set.image_univ, eV'.symm.surjective.range_eq] using
      isPreconnected_univ.image eV'.symm eV'.symm.continuous.continuousOn⟩
  let ux : (Opens.toTopCat X).obj U := ⟨x, hVU hx⟩
  have hx' : ux ∈ V' := hx
  have hgerm' := @locallyConstantSheaf_isIso_germ_of_preconnected ((Opens.toTopCat X).obj U) R _ M
    V' hpre ux hx'
  have hPullGerm : IsIso (((U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F).presheaf.germ
      V' ux hx') := by
    have hStalk := Functor.map_isIso (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) ux)
      ((TopCat.Sheaf.forget (ModuleCat.{u} R) _).mapIso e').hom
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hStalk ?_
    erw [TopCat.Presheaf.stalkFunctor_map_germ V' ux hx' e'.hom.hom]
    have heApp := NatIso.isIso_app_of_isIso
      ((TopCat.Sheaf.forget (ModuleCat.{u} R) _).mapIso e').hom (op V')
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ heApp hgerm'
  have himg : IsIso (F.presheaf.germ (U.isOpenEmbedding.functor.obj V') x
      (Set.mem_image_of_mem U.inclusion' hx')) := by
    erw [← IsLocallyConstantModuleSheaf_openEmbedding_stalkIso_hom_germ
      U.isOpenEmbedding F ux V' hx']
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hPullGerm
      (openEmbeddingSheafPullbackStalkIso U.isOpenEmbedding F ux).isIso_hom
  exact isIso_germ_congr F hV'eq (Set.mem_image_of_mem U.inclusion' hx') hx himg

end OpenEmbeddingAndLocallyConstant

/-! ### Section 2: Pullback and open-embedding functoriality -/

section PullbackFunctoriality

variable {X Y Z : TopCat.{u}}

/-- The canonical comap morphism
`locallyConstantModuleSheaf Y R M ⟶ f_* (locallyConstantModuleSheaf X R M)`
induced by a continuous map `f : X ⟶ Y` via `LocallyConstant.comap`. -/
def locallyConstantModuleSheafComap (f : X ⟶ Y) (R : Type u) [Ring R] (M : ModuleCat.{u} R) :
    locallyConstantModuleSheaf Y R M ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj (locallyConstantModuleSheaf X R M) :=
  ObjectProperty.homMk
    { app := fun _ ↦ ModuleCat.ofHom (LocallyConstant.comapₗ R
        ⟨fun x ↦ ⟨f x.1, x.2⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      naturality := fun {_ _} _ ↦ by ext g; rfl }

theorem locallyConstantModuleSheafComap_hom_app_apply (f : X ⟶ Y) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (U : (Opens Y)ᵒᵖ) (g : LocallyConstant U.unop M)
    (x : (Opens.map f).obj U.unop) :
    (show LocallyConstant ↥((Opens.map f).obj U.unop) M from
        (locallyConstantModuleSheafComap f R M).hom.app U g) x = g ⟨f x.1, x.2⟩ := by rfl

@[simp] theorem locallyConstantModuleSheafComap_id (X : TopCat.{u}) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) :
    locallyConstantModuleSheafComap (𝟙 X) R M = 𝟙 (locallyConstantModuleSheaf X R M) := by
  ext U g; rfl

@[simp] theorem locallyConstantModuleSheafComap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (R : Type u)
    [Ring R] (M : ModuleCat.{u} R) :
    locallyConstantModuleSheafComap (f ≫ g) R M = locallyConstantModuleSheafComap g R M ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) g).map
        (locallyConstantModuleSheafComap f R M) := by ext U s; rfl

/-- Naturality of `locallyConstantModuleSheafComap` in the coefficient module `M`. -/
@[reassoc]
theorem locallyConstantModuleSheafComap_naturality (f : X ⟶ Y) (R : Type u) [Ring R]
    {M N : ModuleCat.{u} R} (φ : M ⟶ N) :
    (locallyConstantModuleSheafFunctor Y R).map φ ≫ locallyConstantModuleSheafComap f R N =
      locallyConstantModuleSheafComap f R M ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map
        ((locallyConstantModuleSheafFunctor X R).map φ) := by ext U s; rfl

/-- Stalk compatibility for pullback/comap along `f : X ⟶ Y`: the composite stalk map
`M_{Y,f(x)} ⟶ (f_* M_X)_{f(x)} ⟶ M_{X,x}` intertwines the canonical stalk isomorphisms
with `𝟙 M`. -/
@[reassoc]
theorem locallyConstantSheaf_stalkPushforward_comap (f : X ⟶ Y) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (f x)).map
        (locallyConstantModuleSheafComap f R M).hom ≫
      (locallyConstantModuleSheaf X R M).presheaf.stalkPushforward (ModuleCat.{u} R) f x ≫
      (locallyConstantSheafStalkIso X R M x).hom =
    (locallyConstantSheafStalkIso Y R M (f x)).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_; ext s
  change (locallyConstantSheafStalkIso X R M x).hom
      (((locallyConstantModuleSheaf X R M).presheaf.stalkPushforward (ModuleCat.{u} R) f x)
        (((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (f x)).map
          (locallyConstantModuleSheafComap f R M).hom)
          ((locallyConstantModuleSheaf Y R M).presheaf.germ U (f x) hx s))) =
    (locallyConstantSheafStalkIso Y R M (f x)).hom
      ((locallyConstantModuleSheaf Y R M).presheaf.germ U (f x) hx s)
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkPushforward_germ_apply,
    locallyConstantSheaf_stalk_iso_hom_germ, locallyConstantSheaf_stalk_iso_hom_germ]
  exact locallyConstantModuleSheafComap_hom_app_apply f R M (op U) s ⟨x, hx⟩

@[reassoc]
theorem locallyConstantSheaf_stalkPushforward_comap_hom_inv (f : X ⟶ Y) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (x : X) :
    (locallyConstantSheafStalkIso Y R M (f x)).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (f x)).map
        (locallyConstantModuleSheafComap f R M).hom ≫
      (locallyConstantModuleSheaf X R M).presheaf.stalkPushforward (ModuleCat.{u} R) f x ≫
      (locallyConstantSheafStalkIso X R M x).hom = 𝟙 M := by
  erw [locallyConstantSheaf_stalkPushforward_comap]
  exact (locallyConstantSheafStalkIso Y R M (f x)).inv_hom_id

/-- Restricting a locally constant module sheaf along an open embedding `j : U ⟶ Y` via
`hj.sheafPullback` preserves `IsLocallyConstantModuleSheaf`. -/
theorem IsLocallyConstantModuleSheaf.sheafPullback {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) {R : Type u} [Ring R] {F : Y.Sheaf (ModuleCat.{u} R)}
    (hF : IsLocallyConstantModuleSheaf F) :
    IsLocallyConstantModuleSheaf ((hj.sheafPullback (ModuleCat.{u} R)).obj F) := by
  intro u; obtain ⟨W, hjuW, M, ⟨eW⟩⟩ := hF (j u)
  let V : Opens U := (Opens.map j).obj W
  let jVW : ((Opens.toTopCat U).obj V) ⟶ ((Opens.toTopCat Y).obj W) := TopCat.ofHom
    ⟨fun v ↦ ⟨j v.1, v.2⟩, Continuous.subtype_mk (j.hom.continuous.comp continuous_subtype_val) _⟩
  have hjVW : IsOpenEmbedding jVW := .of_comp jVW W.isOpenEmbedding (hj.comp V.isOpenEmbedding)
  let eW' : (W.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F ≅
      locallyConstantModuleSheaf ((Opens.toTopCat Y).obj W) R M := eW
  have hcompIso : (V.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj
        ((hj.sheafPullback (ModuleCat.{u} R)).obj F) ≅ (hjVW.sheafPullback (ModuleCat.{u} R)).obj
        ((W.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj F) :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun A ↦ F.presheaf.mapIso (eqToIso (by
      apply congrArg Opposite.op; ext y
      change y ∈ j '' (V.inclusion' '' (A.unop : Set ((Opens.toTopCat U).obj V))) ↔
        y ∈ W.inclusion' '' (jVW '' (A.unop : Set ((Opens.toTopCat U).obj V)))
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨⟨j a.1, a.2⟩, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩))) fun {_ _} i ↦ by
      change F.obj.map (hj.functor.map (V.isOpenEmbedding.functor.map i.unop)).op ≫ F.obj.map _ =
        F.obj.map _ ≫ F.obj.map (W.isOpenEmbedding.functor.map (hjVW.functor.map i.unop)).op
      rw [← F.obj.map_comp, ← F.obj.map_comp]; exact congrArg F.obj.map (Subsingleton.elim _ _))
  refine ⟨V, hjuW, M, ⟨hcompIso ≪≫ (hjVW.sheafPullback (ModuleCat.{u} R)).mapIso eW' ≪≫
    locallyConstantModuleSheafOpenEmbeddingIso hjVW R M⟩⟩

/-- Restricting a locally constant module sheaf along an open embedding `j : U ⟶ Y` via
`TopCat.Sheaf.pullback` preserves `IsLocallyConstantModuleSheaf`. -/
theorem IsLocallyConstantModuleSheaf.pullback_of_isOpenEmbedding {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) {R : Type u} [Ring R] {F : Y.Sheaf (ModuleCat.{u} R)}
    (hF : IsLocallyConstantModuleSheaf F) :
    IsLocallyConstantModuleSheaf ((TopCat.Sheaf.pullback (ModuleCat.{u} R) j).obj F) :=
  (hF.sheafPullback hj).of_iso ((hj.sheafPullbackIso (ModuleCat.{u} R)).app F).symm

/-- Restricting any `ModuleCat R`-sheaf along an open embedding `j : U ⟶ Y` via
`TopCat.Sheaf.pullback` preserves stalks. -/
def openEmbeddingPullbackStalkIso {U Y : TopCat.{u}} {j : U ⟶ Y}
    (hj : IsOpenEmbedding j) {R : Type u} [Ring R] (F : Y.Sheaf (ModuleCat.{u} R)) (u : U) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} R) j).obj F).presheaf.stalk u ≅ F.presheaf.stalk (j u) :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) u).mapIso ((TopCat.Sheaf.forget (ModuleCat.{u} R)
    U).mapIso ((hj.sheafPullbackIso (ModuleCat.{u} R)).app F)) ≪≫
    openEmbeddingSheafPullbackStalkIso hj F u

/-- Naturality of `stalkPushforward` for morphisms of `locallyConstantModuleSheaf`. -/
theorem locallyConstantModuleSheaf_stalkPushforward_naturality (f : X ⟶ Y) (R : Type u) [Ring R]
    {M N : ModuleCat.{u} R} (φ : M ⟶ N) (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (f x)).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map
          ((locallyConstantModuleSheafFunctor X R).map φ)).hom ≫
      (locallyConstantModuleSheaf X R N).presheaf.stalkPushforward (ModuleCat.{u} R) f x =
    (locallyConstantModuleSheaf X R M).presheaf.stalkPushforward (ModuleCat.{u} R) f x ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
        ((locallyConstantModuleSheafFunctor X R).map φ).hom :=
  TauCeti.Topology.stalkPushforward_naturality f
    ((locallyConstantModuleSheafFunctor X R).map φ).hom x

end PullbackFunctoriality

/-! ### Section 3: Constant-sheaf adjunction on general, connected, and locally connected spaces -/

section ConstantSheafAdjunction

/-- The global sections functor sending a sheaf `F` of `R`-modules on `X` to `Γ(X, F) = F(⊤)`. -/
@[expose] def locallyConstantGlobalSectionsFunctor (X : TopCat.{u}) (R : Type u) [Ring R] :
    X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} R where
  obj F := F.presheaf.obj (op ⊤)
  map φ := φ.hom.app (op ⊤)

theorem locallyConstantGlobalSectionsFunctor_obj (X : TopCat.{u}) (R : Type u) [Ring R]
    (F : X.Sheaf (ModuleCat.{u} R)) :
    (locallyConstantGlobalSectionsFunctor X R).obj F = F.presheaf.obj (op ⊤) := rfl

@[simp] theorem locallyConstantGlobalSectionsFunctor_map (X : TopCat.{u}) (R : Type u) [Ring R]
    {F G : X.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G) :
    (locallyConstantGlobalSectionsFunctor X R).map φ = φ.hom.app (op ⊤) := rfl

private def locallyConstantAdjFiberOpen {X : TopCat.{u}} {M : Type u} {U : Opens X}
    (s : LocallyConstant U M) (m : M) : Opens X :=
  ⟨Subtype.val '' (s ⁻¹' {m}),
    U.isOpen.isOpenMap_subtype_val _ (s.isLocallyConstant.isOpen_fiber m)⟩

private def locallyConstantAdjGlue {X : TopCat.{u}} {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (F : X.Sheaf (ModuleCat.{u} R)) (φ : M ⟶ F.presheaf.obj (op ⊤)) (U : Opens X)
    (s : LocallyConstant U M) :
    { t : F.presheaf.obj (op U) //
      ∀ m : M, F.presheaf.map (homOfLE (by rintro _ ⟨y, _, rfl⟩; exact y.2 :
          locallyConstantAdjFiberOpen s m ≤ U)).op t =
        F.presheaf.map (homOfLE (le_top : locallyConstantAdjFiberOpen s m ≤ ⊤)).op (φ m) } := by
  let V := locallyConstantAdjFiberOpen s
  let sf : (m : M) → F.presheaf.obj (op (V m)) :=
    fun m ↦ F.presheaf.map (homOfLE (le_top : V m ≤ ⊤)).op (φ m)
  have hcomp : TopCat.Presheaf.IsCompatible F.presheaf V sf := fun m₁ m₂ ↦
    TopCat.Presheaf.section_ext F (V m₁ ⊓ V m₂) _ _ fun _ hx ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := hx.1; obtain ⟨y₂, hy₂, heq⟩ := hx.2
      have hm : m₁ = m₂ := by cases Subtype.ext heq; exact hy₁.symm.trans hy₂
      subst hm; dsimp only [sf]; erw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply]
  have hex := TopCat.Sheaf.existsUnique_gluing' F V U
    (fun m ↦ homOfLE (by rintro _ ⟨y, _, rfl⟩; exact y.2))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨s ⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩) sf hcomp
  exact ⟨hex.choose, hex.choose_spec.1⟩

private theorem locallyConstantAdjGlue_germ {X : TopCat.{u}} {R : Type u} [Ring R]
    {M : ModuleCat.{u} R} (F : X.Sheaf (ModuleCat.{u} R)) (φ : M ⟶ F.presheaf.obj (op ⊤))
    (U : Opens X) (s : LocallyConstant U M) (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx (locallyConstantAdjGlue F φ U s).1 =
      F.presheaf.germ ⊤ x trivial (φ (s ⟨x, hx⟩)) := by
  have hxV : x ∈ locallyConstantAdjFiberOpen s (s ⟨x, hx⟩) := ⟨⟨x, hx⟩, rfl, rfl⟩
  have h := congrArg (F.presheaf.germ _ x hxV) ((locallyConstantAdjGlue F φ U s).2 (s ⟨x, hx⟩))
  rwa [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply] at h

private def locallyConstantAdjHomEquiv (X : TopCat.{u}) (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (F : X.Sheaf (ModuleCat.{u} R)) :
    (locallyConstantModuleSheaf X R M ⟶ F) ≃ (M ⟶ F.presheaf.obj (op ⊤)) where
  toFun α := ModuleCat.ofHom (LocallyConstant.constₗ R) ≫ α.hom.app (op ⊤)
  invFun φ := ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun s ↦ (locallyConstantAdjGlue F φ U.unop s).1
          map_add' := fun s₁ s₂ ↦ TopCat.Presheaf.section_ext F U.unop _ _ fun x hx ↦ by
            rw [map_add, locallyConstantAdjGlue_germ, locallyConstantAdjGlue_germ,
              locallyConstantAdjGlue_germ]
            simp only [LocallyConstant.coe_add, Pi.add_apply, map_add]
          map_smul' := fun r s ↦ TopCat.Presheaf.section_ext F U.unop _ _ fun x hx ↦ by
            rw [RingHom.id_apply, map_smul, locallyConstantAdjGlue_germ,
              locallyConstantAdjGlue_germ]
            simp only [LocallyConstant.coe_smul, Pi.smul_apply, map_smul] }
      naturality := fun {U V} i ↦ by
        ext s; let t : LocallyConstant U.unop M := s
        let tV : LocallyConstant V.unop M := (locallyConstantModulePresheaf X R M).map i t
        refine TopCat.Presheaf.section_ext F V.unop _ _ fun x hx ↦ ?_
        have hi : i = (homOfLE i.unop.le).op := Subsingleton.elim _ _
        change F.presheaf.germ V.unop x hx (locallyConstantAdjGlue F φ V.unop tV).1 =
          F.presheaf.germ V.unop x hx (F.presheaf.map i (locallyConstantAdjGlue F φ U.unop t).1)
        rw [locallyConstantAdjGlue_germ, hi, F.presheaf.germ_res_apply,
          locallyConstantAdjGlue_germ F φ U.unop t x (i.unop.le hx)]; rfl }
  left_inv α := by
    ext U s; let t : LocallyConstant U.unop M := s
    refine TopCat.Presheaf.section_ext F U.unop _ _ fun x hx ↦ ?_
    change F.presheaf.germ U.unop x hx (locallyConstantAdjGlue F _ U.unop t).1 =
      F.presheaf.germ U.unop x hx (α.hom.app U t)
    rw [locallyConstantAdjGlue_germ]
    obtain ⟨W, hWU, hxW, hs⟩ := locallyConstant_exists_open_const t x hx
    have hL : (locallyConstantModulePresheaf X R M).map (homOfLE hWU).op t =
        (locallyConstantModulePresheaf X R M).map (homOfLE (le_top : W ≤ ⊤)).op
          (LocallyConstant.const (⊤ : Opens X) (t ⟨x, hx⟩)) := LocallyConstant.ext hs
    have h1 := ConcreteCategory.congr_hom (α.hom.naturality (homOfLE hWU).op) t
    have h2 := ConcreteCategory.congr_hom (α.hom.naturality (homOfLE (le_top : W ≤ ⊤)).op)
      (LocallyConstant.const (⊤ : Opens X) (t ⟨x, hx⟩))
    change α.hom.app (op W) ((locallyConstantModulePresheaf X R M).map (homOfLE hWU).op t) =
      F.presheaf.map (homOfLE hWU).op (α.hom.app U t) at h1
    change α.hom.app (op W) ((locallyConstantModulePresheaf X R M).map (homOfLE _).op _) =
      F.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (α.hom.app (op ⊤) _) at h2
    have hg1 := (congrArg (F.presheaf.germ W x hxW) h1).trans
      (F.presheaf.germ_res_apply (homOfLE hWU) x hxW _)
    have hg2 := (congrArg (F.presheaf.germ W x hxW) h2).trans
      (F.presheaf.germ_res_apply (homOfLE (le_top : W ≤ ⊤)) x hxW _)
    rw [hL] at hg1; exact hg2.symm.trans hg1
  right_inv φ := by
    ext m; exact TopCat.Presheaf.section_ext F ⊤ _ _ fun x _ ↦
      locallyConstantAdjGlue_germ F φ ⊤ (LocallyConstant.const (⊤ : Opens X) m) x trivial

/-- The constant-sheaf / global-sections adjunction for `R`-module sheaves on `X`:
`locallyConstantModuleSheafFunctor X R ⊣ locallyConstantGlobalSectionsFunctor X R`. -/
def locallyConstantModuleSheafAdjunction (X : TopCat.{u}) (R : Type u) [Ring R] :
    locallyConstantModuleSheafFunctor X R ⊣ locallyConstantGlobalSectionsFunctor X R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M F ↦ locallyConstantAdjHomEquiv X R M F
      homEquiv_naturality_left_symm := fun {M' _ F} f φ ↦ by
        ext U s; let t : LocallyConstant U.unop M' := s
        refine TopCat.Presheaf.section_ext F U.unop _ _ fun x hx ↦ ?_
        erw [locallyConstantAdjGlue_germ F (f ≫ φ) U.unop t x hx,
          locallyConstantAdjGlue_germ F φ U.unop (t.map f.hom) x hx]; rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext m; rfl }

theorem locallyConstantModuleSheafAdjunction_homEquiv_apply (X : TopCat.{u}) (R : Type u)
    [Ring R] (M : ModuleCat.{u} R) (F : X.Sheaf (ModuleCat.{u} R))
    (α : locallyConstantModuleSheaf X R M ⟶ F) :
    (locallyConstantModuleSheafAdjunction X R).homEquiv M F α =
      ModuleCat.ofHom (LocallyConstant.constₗ R) ≫ α.hom.app (op ⊤) := by
  rw [locallyConstantModuleSheafAdjunction, Adjunction.mkOfHomEquiv_homEquiv]; rfl

theorem locallyConstantModuleSheafAdjunction_homEquiv_symm_const (X : TopCat.{u})
    (R : Type u) [Ring R] (M : ModuleCat.{u} R) (F : X.Sheaf (ModuleCat.{u} R))
    (φ : M ⟶ F.presheaf.obj (op ⊤)) (U : Opens X) (m : M) :
    (((locallyConstantModuleSheafAdjunction X R).homEquiv M F).symm φ).hom.app (op U)
        (LocallyConstant.const U m) = F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (φ m) := by
  rw [locallyConstantModuleSheafAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  refine TopCat.Presheaf.section_ext F U _ _ fun x hx ↦ ?_
  erw [locallyConstantAdjGlue_germ, F.presheaf.germ_res_apply]; rfl

theorem locallyConstantModuleSheafAdjunction_unit_app_apply (X : TopCat.{u}) (R : Type u)
    [Ring R] (M : ModuleCat.{u} R) (m : M) :
    (locallyConstantModuleSheafAdjunction X R).unit.app M m =
      LocallyConstant.const (⊤ : Opens X) m := by
  rw [locallyConstantModuleSheafAdjunction, Adjunction.mkOfHomEquiv_unit_app]; rfl

theorem locallyConstantModuleSheafAdjunction_counit_app_const (X : TopCat.{u}) (R : Type u)
    [Ring R] (F : X.Sheaf (ModuleCat.{u} R)) (U : Opens X) (s : F.presheaf.obj (op ⊤)) :
    ((locallyConstantModuleSheafAdjunction X R).counit.app F).hom.app (op U)
        (LocallyConstant.const U s) = F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  rw [locallyConstantModuleSheafAdjunction, Adjunction.mkOfHomEquiv_counit_app]
  refine TopCat.Presheaf.section_ext F U _ _ fun x hx ↦ ?_
  erw [locallyConstantAdjGlue_germ, F.presheaf.germ_res_apply]; rfl

theorem locallyConstantModuleSheafAdjunction_counit_app_top_const (X : TopCat.{u})
    (R : Type u) [Ring R] (F : X.Sheaf (ModuleCat.{u} R)) (s : F.presheaf.obj (op ⊤)) :
    ((locallyConstantModuleSheafAdjunction X R).counit.app F).hom.app (op ⊤)
        (LocallyConstant.const (⊤ : Opens X) s) = s := by
  rw [locallyConstantModuleSheafAdjunction_counit_app_const,
    Subsingleton.elim (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)) (𝟙 _),
    op_id, F.presheaf.map_id, ConcreteCategory.id_apply]

/-- On a connected space `X`, the unit `M ⟶ Γ(X, locallyConstantModuleSheaf X R M)` of the
constant-sheaf adjunction is an isomorphism at every `M`. -/
theorem locallyConstantModuleSheaf_unit_app_isIso (X : TopCat.{u}) [ConnectedSpace X]
    (R : Type u) [Ring R] (M : ModuleCat.{u} R) :
    IsIso ((locallyConstantModuleSheafAdjunction X R).unit.app M) := by
  let x₀ : X := Classical.arbitrary X
  refine ⟨ModuleCat.ofHom (LocallyConstant.evalₗ R ⟨x₀, trivial⟩), ?_, ?_⟩
  · ext m
    change (LocallyConstant.evalₗ R ⟨x₀, trivial⟩)
        ((locallyConstantModuleSheafAdjunction X R).unit.app M m) = m
    rw [locallyConstantModuleSheafAdjunction_unit_app_apply]; rfl
  · ext s; let t : LocallyConstant (⊤ : Opens X) M := s; refine LocallyConstant.ext fun x ↦ ?_
    change (show LocallyConstant (⊤ : Opens X) M from
        (locallyConstantModuleSheafAdjunction X R).unit.app M (t ⟨x₀, trivial⟩)) x = t x
    rw [locallyConstantModuleSheafAdjunction_unit_app_apply]
    exact (t.comap ⟨fun y ↦ ⟨y, trivial⟩, Continuous.subtype_mk continuous_id _⟩
      ).apply_eq_of_preconnectedSpace x₀ x.1

theorem locallyConstantModuleSheaf_unit_isIso (X : TopCat.{u}) [ConnectedSpace X]
    (R : Type u) [Ring R] : IsIso (locallyConstantModuleSheafAdjunction X R).unit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (locallyConstantModuleSheaf_unit_app_isIso X R)

/-- On a connected space `X`, `locallyConstantModuleSheafFunctor X R` is fully faithful. -/
def locallyConstantModuleSheafFunctorFullyFaithful (X : TopCat.{u}) [ConnectedSpace X]
    (R : Type u) [Ring R] : (locallyConstantModuleSheafFunctor X R).FullyFaithful :=
  have := locallyConstantModuleSheaf_unit_isIso X R
  (locallyConstantModuleSheafAdjunction X R).fullyFaithfulLOfIsIsoUnit

/-- On a connected space `X`, global sections of `locallyConstantModuleSheaf X R M` are
canonically isomorphic to `M`. -/
def locallyConstantModuleSheafGlobalSectionsIso (X : TopCat.{u}) [ConnectedSpace X]
    (R : Type u) [Ring R] (M : ModuleCat.{u} R) :
    (locallyConstantModuleSheaf X R M).presheaf.obj (op ⊤) ≅ M :=
  have := locallyConstantModuleSheaf_unit_app_isIso X R M
  (asIso ((locallyConstantModuleSheafAdjunction X R).unit.app M)).symm

/-- On a locally connected space `X`, for any open `U : Opens X`, `LocallyConstant U M` is
canonically `R`-linearly equivalent to functions `ConnectedComponents U → M`. -/
def locallyConstantModuleSheafLocallyConnectedEquiv (X : TopCat.{u}) [LocallyConnectedSpace X]
    (R : Type u) [Ring R] (M : ModuleCat.{u} R) (U : Opens X) :
    LocallyConstant U M ≃ₗ[R] (ConnectedComponents U → M) where
  toFun f := Quotient.lift f fun _ _ hxy ↦
    f.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp (Quotient.sound hxy)) mem_connectedComponent
  invFun g :=
    { toFun := g ∘ ConnectedComponents.mk
      isLocallyConstant :=
        have : LocallyConnectedSpace U := U.isOpen.locallyConnectedSpace
        (IsLocallyConstant.of_discrete g).comp_continuous ConnectedComponents.continuous_coe }
  left_inv _ := LocallyConstant.ext fun _ ↦ rfl
  right_inv _ := funext fun c ↦ by obtain ⟨_, rfl⟩ := ConnectedComponents.surjective_coe c; rfl
  map_add' _ _ := funext fun c ↦ by obtain ⟨_, rfl⟩ := ConnectedComponents.surjective_coe c; rfl
  map_smul' _ _ := funext fun c ↦ by obtain ⟨_, rfl⟩ := ConnectedComponents.surjective_coe c; rfl

@[simp] theorem locallyConstantModuleSheaf_locallyConnected_equiv_apply (X : TopCat.{u})
    [LocallyConnectedSpace X] (R : Type u) [Ring R] (M : ModuleCat.{u} R) (U : Opens X)
    (f : LocallyConstant U M) (x : U) :
    locallyConstantModuleSheafLocallyConnectedEquiv X R M U f (ConnectedComponents.mk x) =
      f x := by rfl

@[simp] theorem locallyConstantModuleSheaf_locallyConnected_equiv_symm_apply (X : TopCat.{u})
    [LocallyConnectedSpace X] (R : Type u) [Ring R] (M : ModuleCat.{u} R) (U : Opens X)
    (g : ConnectedComponents U → M) (x : U) :
    (locallyConstantModuleSheafLocallyConnectedEquiv X R M U).symm g x =
      g (ConnectedComponents.mk x) := by rfl

/-- `ModuleCat` isomorphism identifying `Γ(U, locallyConstantModuleSheaf X R M)` with
`ConnectedComponents U → M` on a locally connected space `X`. -/
def locallyConstantModuleSheafLocallyConnectedIso (X : TopCat.{u}) [LocallyConnectedSpace X]
    (R : Type u) [Ring R] (M : ModuleCat.{u} R) (U : Opens X) :
    (locallyConstantModuleSheaf X R M).presheaf.obj (op U) ≅
      ModuleCat.of R (ConnectedComponents U → M) :=
  (locallyConstantModuleSheafLocallyConnectedEquiv X R M U).toModuleIso

/-- On a preconnected open `U ∋ x`, the germ map gives an explicit isomorphism
`Γ(U, locallyConstantModuleSheaf X R M) ≅ (locallyConstantModuleSheaf X R M).presheaf.stalk x`. -/
noncomputable def locallyConstantSheafConnectedOpenGermIso (X : TopCat.{u}) (R : Type u)
    [Ring R] (M : ModuleCat.{u} R) (U : Opens X) [PreconnectedSpace U] (x : X) (hx : x ∈ U) :
    (locallyConstantModuleSheaf X R M).presheaf.obj (op U) ≅
      (locallyConstantModuleSheaf X R M).presheaf.stalk x :=
  have := locallyConstantSheaf_isIso_germ_of_preconnected X R M U x hx
  asIso ((locallyConstantModuleSheaf X R M).presheaf.germ U x hx)

end ConstantSheafAdjunction

/-! ### Section 4: Deck-associated locally constant sheaf and global sections as invariants -/

section DeckAssociatedSheaf

/-- For any ring `R`, the `G`-fixed submodule `{ m : M | ∀ g, ρ g m = m }`. -/
@[expose] def deckActionFixedSubmodule {G : Type*} [Group G] {R : Type u} [Ring R]
    {M : Type u} [AddCommGroup M] [Module R M] (ρ : Representation R G M) : Submodule R M where
  carrier := { m | ∀ g : G, ρ g m = m }
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (ρ g)
  smul_mem' r {a} ha g := by rw [map_smul, ha g]

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {G : Type*} [Group G] [MulAction G E] (hp : IsQuotientCoveringMap p G)

section DeckCoverHelpers
include hp

/-- The canonical local trivializing open neighborhood around `p e` from the local inverse
section at `e`. -/
@[expose] def deckActionSectionOpen (e : E) : Opens (TopCat.of X) :=
  ⟨(hp.isLocalHomeomorph.localInverseAt e).source,
    (hp.isLocalHomeomorph.localInverseAt e).open_source⟩

private abbrev DeckBaseOpen (e : E) :=
  (Opens.toTopCat (TopCat.of X)).obj (deckActionSectionOpen hp e)

private abbrev deckImageOpen (e : E) (V : Opens (DeckBaseOpen hp e)) : Opens (TopCat.of X) :=
  (deckActionSectionOpen hp e).isOpenEmbedding.functor.obj V

private abbrev DeckPre (e : E) (V : Opens (DeckBaseOpen hp e)) :=
  ↥(p ⁻¹' (deckImageOpen hp e V : Set X))

private lemma deckOpen_le_sectionOpen (e : E) (V : Opens (DeckBaseOpen hp e)) :
    deckImageOpen hp e V ≤ deckActionSectionOpen hp e := by rintro _ ⟨v, _, rfl⟩; exact v.2

private lemma deckLocalSection_mem {e : E} (V : Opens (DeckBaseOpen hp e)) (v : V) :
    hp.isLocalHomeomorph.localInverseAt e v.1.1 ∈ p ⁻¹' (deckImageOpen hp e V : Set X) := by
  rw [Set.mem_preimage, hp.isLocalHomeomorph.apply_localInverseAt_of_mem v.1.2]
  exact ⟨v.1, v.2, rfl⟩

private def deckLocalSection {e : E} (V : Opens (DeckBaseOpen hp e)) : C(V, DeckPre hp e V) :=
  ⟨fun v ↦ ⟨hp.isLocalHomeomorph.localInverseAt e v.1.1, deckLocalSection_mem hp V v⟩,
    Continuous.subtype_mk ((hp.isLocalHomeomorph.localInverseAt e).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun v ↦ v.1.2) _⟩

private noncomputable def deckShift {e : E} {V : Opens (DeckBaseOpen hp e)}
    (y : DeckPre hp e V) : G :=
  hp.fiberEquivGroup
    ⟨hp.isLocalHomeomorph.localInverseAt e (p y.1),
      hp.isLocalHomeomorph.apply_localInverseAt_of_mem (deckOpen_le_sectionOpen hp e V y.2)⟩
    ⟨y.1, rfl⟩

private lemma deckShift_smul {e : E} {V : Opens (DeckBaseOpen hp e)} (y : DeckPre hp e V) :
    deckShift hp y • hp.isLocalHomeomorph.localInverseAt e (p y.1) = y.1 :=
  hp.fiberEquivGroup_smul_self _

private lemma deckShift_smul_arg {e : E} {V : Opens (DeckBaseOpen hp e)} (g : G)
    (y : DeckPre hp e V) :
    deckShift hp ⟨g • y.1, by rw [Set.mem_preimage, hp.map_smul]; exact y.2⟩ =
      g * deckShift hp y := by
  refine (hp.fiberEquivGroup_eq_iff _ _ _).mpr ?_
  change g • y.1 = (g * deckShift hp y) • hp.isLocalHomeomorph.localInverseAt e (p (g • y.1))
  rw [hp.map_smul, mul_smul, deckShift_smul]

private lemma isLocallyConstant_deckShift {e : E} (V : Opens (DeckBaseOpen hp e)) :
    IsLocallyConstant (deckShift hp (e := e) (V := V)) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun y₀ ↦ ?_
  obtain ⟨N, hN_nhds, hN_disj⟩ := hp.disjoint y₀.1
  obtain ⟨O, hON, hO_open, hy₀O⟩ := mem_nhds_iff.mp hN_nhds
  let ψ : DeckPre hp e V → E :=
    fun y ↦ deckShift hp y₀ • hp.isLocalHomeomorph.localInverseAt e (p y.1)
  have hψ_cont : Continuous ψ := have : ContinuousConstSMul G E := hp.toContinuousConstSMul
    ((hp.isLocalHomeomorph.localInverseAt e).continuousOn.comp_continuous
      (hp.continuous.comp continuous_subtype_val)
      fun y ↦ deckOpen_le_sectionOpen hp e V y.2).const_smul _
  refine ⟨(Subtype.val ⁻¹' O) ∩ (ψ ⁻¹' O),
    (hO_open.preimage continuous_subtype_val).inter (hO_open.preimage hψ_cont),
    ⟨hy₀O, ?_⟩, fun y hy ↦ ?_⟩
  · change deckShift hp y₀ • hp.isLocalHomeomorph.localInverseAt e (p y₀.1) ∈ O
    rwa [deckShift_smul]
  · refine eq_of_mul_inv_eq_one (hN_disj _ ⟨y.1, ⟨ψ y, hON hy.2, ?_⟩, hON hy.1⟩)
    change (deckShift hp y * (deckShift hp y₀)⁻¹) •
      (deckShift hp y₀ • hp.isLocalHomeomorph.localInverseAt e (p y.1)) = y.1
    rw [← mul_smul, inv_mul_cancel_right, deckShift_smul]

private lemma mem_preimage_openImage_mem {e : E} {V : Opens (DeckBaseOpen hp e)}
    {y : DeckPre hp e V} :
    (⟨p y.1, deckOpen_le_sectionOpen hp e V y.2⟩ : deckActionSectionOpen hp e) ∈ V := by
  obtain ⟨v, hv, heq⟩ := y.2
  exact (Subtype.ext heq : v = ⟨p y.1, deckOpen_le_sectionOpen hp e V y.2⟩) ▸ hv

end DeckCoverHelpers

section DeckSheafCore

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  (ρ : Representation R G M)
include hp ρ

/-- The `R`-submodule of `G`-equivariant locally constant `M`-valued functions on `p ⁻¹' U`. -/
@[expose] def deckActionEquivariantSubmodule (U : Opens (TopCat.of X)) :
    Submodule R (LocallyConstant ↥(p ⁻¹' (U : Set X)) M) where
  carrier := { f | ∀ (g : G) (y : ↥(p ⁻¹' (U : Set X))),
    f ⟨g • y.1, by rw [Set.mem_preimage, hp.map_smul]; exact y.2⟩ = ρ g (f y) }
  add_mem' {f₁ f₂} h₁ h₂ g y := (congrArg₂ (· + ·) (h₁ g y) (h₂ g y)).trans (map_add _ _ _).symm
  zero_mem' g _ := (map_zero (ρ g)).symm
  smul_mem' r {_} hf g y := (congrArg (r • ·) (hf g y)).trans (map_smul (ρ g) r _).symm

/-- The presheaf on `TopCat.of X` whose sections over `U` are `G`-equivariant locally constant
`M`-valued functions on `p ⁻¹' U`. -/
@[expose] def deckAssociatedPresheaf : (TopCat.of X).Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (deckActionEquivariantSubmodule hp ρ U.unop)
  map {_ _} i := ModuleCat.ofHom
    { toFun := fun f ↦ ⟨f.1.comap ⟨Set.inclusion (Set.preimage_mono i.unop.le),
        continuous_inclusion (Set.preimage_mono i.unop.le)⟩, fun g y ↦ f.2 g ⟨y.1, i.unop.le y.2⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem deckAssociatedPresheaf_obj (U : (Opens (TopCat.of X))ᵒᵖ) :
    (deckAssociatedPresheaf hp ρ).obj U =
      ModuleCat.of R (deckActionEquivariantSubmodule hp ρ U.unop) := rfl

@[simp] theorem deckAssociatedPresheaf_map_apply {U V : (Opens (TopCat.of X))ᵒᵖ} (i : U ⟶ V)
    (f : deckActionEquivariantSubmodule hp ρ U.unop) (y : ↥(p ⁻¹' (V.unop : Set X))) :
    ((deckAssociatedPresheaf hp ρ).map i f).1 y = f.1 ⟨y.1, i.unop.le y.2⟩ := rfl

/-- `deckAssociatedPresheaf hp ρ` satisfies unique gluing and is therefore a sheaf. -/
theorem isSheaf_deckAssociatedPresheaf : (deckAssociatedPresheaf hp ρ).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
  change ∀ i, deckActionEquivariantSubmodule hp ρ (U i) at sf
  have hmem (y : ↥(p ⁻¹' ((iSup U : Opens (TopCat.of X)) : Set X))) :
      ∃ i, y.1 ∈ p ⁻¹' (U i : Set X) := Opens.mem_iSup.mp y.2
  let gfun : ↥(p ⁻¹' ((iSup U : Opens (TopCat.of X)) : Set X)) → M :=
    fun y ↦ (sf (hmem y).choose).1 ⟨y.1, (hmem y).choose_spec⟩
  have hg (i : ι) (y : ↥(p ⁻¹' ((iSup U : Opens (TopCat.of X)) : Set X)))
      (hy : y.1 ∈ p ⁻¹' (U i : Set X)) : gfun y = (sf i).1 ⟨y.1, hy⟩ :=
    congrArg (fun k ↦ (k.1 : LocallyConstant _ M) ⟨y.1, (hmem y).choose_spec, hy⟩)
      (hsf (hmem y).choose i)
  have hgc : IsLocallyConstant gfun := (IsLocallyConstant.iff_eventually_eq gfun).mpr fun y ↦ by
    obtain ⟨i, hy⟩ := hmem y
    have hj : IsOpenEmbedding (Set.inclusion (Set.preimage_mono (Opens.leSupr U i).le) :
        ↥(p ⁻¹' (U i : Set X)) → ↥(p ⁻¹' ((iSup U : Opens (TopCat.of X)) : Set X))) :=
      .inclusion _ (((U i).isOpen.preimage hp.continuous).preimage continuous_subtype_val)
    rw [← Set.inclusion_right (Set.preimage_mono (Opens.leSupr U i).le) y hy,
      ← hj.map_nhds_eq, Filter.eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sf i).1.isLocallyConstant
      ⟨y.1, hy⟩] with z hz
    rw [hg i _ z.2, hg i _ hy]; exact hz
  have heq : ∀ (g : G) (y : ↥(p ⁻¹' ((iSup U : Opens (TopCat.of X)) : Set X))),
      gfun ⟨g • y.1, by rw [Set.mem_preimage, hp.map_smul]; exact y.2⟩ = ρ g (gfun y) := by
    intro g y; obtain ⟨i, hy⟩ := hmem y
    rw [hg i _ (by rw [Set.mem_preimage, hp.map_smul]; exact hy), hg i _ hy]
    exact (sf i).2 g ⟨y.1, hy⟩
  refine ⟨⟨⟨gfun, hgc⟩, heq⟩,
    fun i ↦ Subtype.ext (LocallyConstant.ext fun y ↦ hg i ⟨y.1, (Opens.leSupr U i).le y.2⟩ y.2),
    fun t ht ↦ Subtype.ext (LocallyConstant.ext fun y ↦ ?_)⟩
  obtain ⟨i, hy⟩ := hmem y
  exact (congrArg (fun k ↦ (k.1 : LocallyConstant _ M) ⟨y.1, hy⟩) (ht i)).trans (hg i y hy).symm

/-- The locally constant sheaf on `TopCat.of X` associated to a `G`-representation `ρ` on a
quotient covering `hp : IsQuotientCoveringMap p G`. -/
@[expose] def deckAssociatedSheaf : (TopCat.of X).Sheaf (ModuleCat.{u} R) :=
  ⟨deckAssociatedPresheaf hp ρ, isSheaf_deckAssociatedPresheaf hp ρ⟩

theorem deckAssociatedSheaf_presheaf :
    (deckAssociatedSheaf hp ρ).presheaf = deckAssociatedPresheaf hp ρ := rfl

private def deckLocalTrivSectionEquiv (e : E) (V : Opens (DeckBaseOpen hp e)) :
    deckActionEquivariantSubmodule hp ρ (deckImageOpen hp e V) ≃ₗ[R] LocallyConstant V M where
  toFun f := f.1.comap (deckLocalSection hp V)
  invFun h :=
    ⟨{ toFun := fun y ↦ ρ (deckShift hp y) (h ⟨⟨p y.1, deckOpen_le_sectionOpen hp e V y.2⟩,
          mem_preimage_openImage_mem hp⟩)
       isLocallyConstant := (isLocallyConstant_deckShift hp V).comp₂
         (h.isLocallyConstant.comp_continuous <| Continuous.subtype_mk
           (Continuous.subtype_mk (hp.continuous.comp continuous_subtype_val) _) _)
         (fun g m ↦ ρ g m) },
     fun g y ↦ by
       change ρ (deckShift hp ⟨g • y.1, _⟩) _ = ρ g (ρ (deckShift hp y) _)
       rw [deckShift_smul_arg hp g y]; simp only [hp.map_smul, map_mul]; rfl⟩
  left_inv f := Subtype.ext <| LocallyConstant.ext fun y ↦ by
    change ρ (deckShift hp y) (f.1 ⟨hp.isLocalHomeomorph.localInverseAt e (p y.1), _⟩) = f.1 y
    rw [← f.2 (deckShift hp y)]; exact congrArg f.1 (Subtype.ext (deckShift_smul hp y))
  right_inv h := LocallyConstant.ext fun v ↦ by
    have h1 : deckShift hp (deckLocalSection hp V v) = 1 :=
      (hp.fiberEquivGroup_eq_iff _ _ _).mpr <| by
        change hp.isLocalHomeomorph.localInverseAt e v.1.1 = (1 : G) •
          hp.isLocalHomeomorph.localInverseAt e (p (hp.isLocalHomeomorph.localInverseAt e v.1.1))
        rw [hp.isLocalHomeomorph.apply_localInverseAt_of_mem v.1.2, one_smul]
    change ρ (deckShift hp (deckLocalSection hp V v)) _ = h v
    rw [h1, map_one, one_apply_eq_self]
    exact congrArg h (Subtype.ext (Subtype.ext (hp.isLocalHomeomorph.apply_localInverseAt_of_mem
      v.1.2)))
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Over `deckActionSectionOpen hp e`, restricting `deckAssociatedSheaf hp ρ` yields a canonical
isomorphism to `locallyConstantModuleSheaf (TopCat.of _) R (ModuleCat.of R M)`. -/
def deckAssociatedSheafLocalTriv (e : E) :
    ((deckActionSectionOpen hp e).isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj
        (deckAssociatedSheaf hp ρ) ≅
      locallyConstantModuleSheaf (TopCat.of (deckActionSectionOpen hp e)) R (ModuleCat.of R M) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V ↦ (deckLocalTrivSectionEquiv hp ρ e V.unop).toModuleIso)
    fun {_ _} _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦ by
      rw [Topology.IsOpenEmbedding.sheafPullback_obj_obj_map]; exact rfl)

/-- Every sheaf associated to a deck-group representation on a quotient covering is locally
constant: `IsLocallyConstantModuleSheaf (deckAssociatedSheaf hp ρ)`. -/
theorem isLocallyConstant_deckAssociatedSheaf :
    IsLocallyConstantModuleSheaf (deckAssociatedSheaf hp ρ) := fun x ↦ by
  obtain ⟨e, rfl⟩ := hp.surjective x
  exact ⟨deckActionSectionOpen hp e, hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source,
    ModuleCat.of R M, ⟨deckAssociatedSheafLocalTriv hp ρ e⟩⟩

/-- Choosing a lift `e : E` over `p e : X` identifies `(deckAssociatedSheaf hp ρ)_x` with
`ModuleCat.of R M`. -/
def deckAssociatedSheafStalkIso (e : E) :
    (deckAssociatedSheaf hp ρ).presheaf.stalk (p e) ≅ ModuleCat.of R M :=
  IsLocallyConstantModuleSheaf.stalkIsoOfTrivialization
    hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (deckAssociatedSheafLocalTriv hp ρ e)

@[simp] theorem deckAssociatedSheaf_stalk_iso_hom_germ (e : E) (W : Opens (TopCat.of X))
    (hW : p e ∈ W) (f : deckActionEquivariantSubmodule hp ρ W) :
    (deckAssociatedSheafStalkIso hp ρ e).hom
        ((deckAssociatedSheaf hp ρ).presheaf.germ W (p e) hW f) = f.1 ⟨e, hW⟩ := by
  let U := deckActionSectionOpen hp e
  let ux : (Opens.toTopCat (TopCat.of X)).obj U :=
    ⟨p e, hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
  let V := (Opens.map U.inclusion').obj W
  let e' : (U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)).obj (deckAssociatedSheaf hp ρ) ≅
      locallyConstantModuleSheaf ((Opens.toTopCat (TopCat.of X)).obj U) R (ModuleCat.of R M) :=
    deckAssociatedSheafLocalTriv hp ρ e
  have hcomp : (deckAssociatedSheaf hp ρ).presheaf.germ W (p e) hW ≫
        (deckAssociatedSheafStalkIso hp ρ e).hom =
      (deckAssociatedSheaf hp ρ).presheaf.map
          (homOfLE (Set.image_preimage_subset U.inclusion' W)).op ≫ e'.hom.hom.app (op V) ≫
        (locallyConstantModuleSheaf ((Opens.toTopCat (TopCat.of X)).obj U) R
          (ModuleCat.of R M)).presheaf.germ V ux hW ≫
        (locallyConstantSheafStalkIso ((Opens.toTopCat (TopCat.of X)).obj U) R
          (ModuleCat.of R M) ux).hom := by
    erw [IsLocallyConstantModuleSheaf_openEmbedding_stalkIso_inv_germ_assoc U.isOpenEmbedding
      (deckAssociatedSheaf hp ρ) ux W hW]
    erw [Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc V ux hW e'.hom.hom]; rfl
  have hval := ConcreteCategory.congr_hom hcomp f
  erw [locallyConstantSheaf_stalk_iso_hom_germ] at hval
  refine hval.trans ?_; dsimp only [e', deckAssociatedSheafLocalTriv]
  change f.1 ⟨hp.isLocalHomeomorph.localInverseAt e (p e), _⟩ = f.1 ⟨e, hW⟩
  exact congrArg f.1 (Subtype.ext hp.isLocalHomeomorph.localInverseAt_apply_self)

omit hp ρ in
@[reassoc] private lemma germ_eqToIso_stalk {C : Type*} [Category.{u} C] [HasColimits C]
    {X : TopCat.{u}} (F : X.Presheaf C) {x y : X} (h : x = y) (W : Opens X) (hx : x ∈ W)
    (hy : y ∈ W) : F.germ W x hx ≫ (eqToIso (congrArg F.stalk h)).hom = F.germ W y hy := by
  cases h; simp

/-- Changing the lift from `e` to `g • e` twists `deckAssociatedSheafStalkIso` by `ρ g`. -/
theorem deckAssociatedSheaf_stalk_iso_smul (e : E) (g : G) :
    (eqToIso (congrArg (deckAssociatedSheaf hp ρ).presheaf.stalk (hp.map_smul g))).hom ≫
        (deckAssociatedSheafStalkIso hp ρ e).hom ≫ ModuleCat.ofHom (ρ g) =
      (deckAssociatedSheafStalkIso hp ρ (g • e)).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hW ↦ ?_
  have heW : p e ∈ W := by rwa [← hp.map_smul g]
  rw [germ_eqToIso_stalk_assoc (deckAssociatedSheaf hp ρ).presheaf (hp.map_smul g) W hW heW]
  ext f
  exact (congrArg (ρ g) (deckAssociatedSheaf_stalk_iso_hom_germ hp ρ e W heW f)).trans
    ((f.2 g ⟨e, heW⟩).symm.trans
      (deckAssociatedSheaf_stalk_iso_hom_germ hp ρ (g • e) W hW f).symm)

omit [Group G] [MulAction G E] hp ρ in
private theorem preconnected_preimage_top [PreconnectedSpace E] :
    PreconnectedSpace ↥(p ⁻¹' ((⊤ : Opens (TopCat.of X)) : Set X)) := by
  let e : E ≃ₜ ↥(p ⁻¹' ((⊤ : Opens (TopCat.of X)) : Set X)) :=
    { toFun := fun x ↦ ⟨x, trivial⟩, invFun := fun y ↦ y.1, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, continuous_toFun := Continuous.subtype_mk continuous_id _
      continuous_invFun := continuous_subtype_val }
  have h := isPreconnected_univ.image e e.continuous.continuousOn
  rw [Set.image_univ, e.surjective.range_eq] at h; exact ⟨h⟩

/-- For any ring `R` and preconnected nonempty `E`, global sections of
`deckAssociatedSheaf hp ρ` are `R`-linearly equivalent to `deckActionFixedSubmodule ρ`. -/
def deckActionGlobalSectionsFixedSubmoduleEquiv [PreconnectedSpace E] [Nonempty E] :
    (deckAssociatedSheaf hp ρ).presheaf.obj (op ⊤) ≃ₗ[R] deckActionFixedSubmodule ρ where
  toFun f := ⟨f.1 ⟨Classical.arbitrary E, trivial⟩, fun g ↦ by
    have _ := preconnected_preimage_top (p := p)
    rw [← f.2 g ⟨Classical.arbitrary E, trivial⟩]; exact f.1.apply_eq_of_preconnectedSpace _ _⟩
  invFun m := ⟨LocallyConstant.const _ m.1, fun g _ ↦ (m.2 g).symm⟩
  left_inv f := Subtype.ext <| LocallyConstant.ext fun y ↦ by
    have _ := preconnected_preimage_top (p := p)
    exact (f.1.apply_eq_of_preconnectedSpace y ⟨Classical.arbitrary E, trivial⟩).symm
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Special case of the trivial representation `[ρ.IsTrivial]`: `deckAssociatedSheaf hp ρ` is
canonically isomorphic to `locallyConstantModuleSheaf (TopCat.of X) R (ModuleCat.of R M)`. -/
def deckAssociatedSheafTrivialIso [ρ.IsTrivial] :
    deckAssociatedSheaf hp ρ ≅ locallyConstantModuleSheaf (TopCat.of X) R (ModuleCat.of R M) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦ LinearEquiv.toModuleIso
    { toFun := fun f ↦
        { toFun := fun x ↦ f.1 ⟨(hp.surjective x.1).choose,
            by rw [Set.mem_preimage, (hp.surjective x.1).choose_spec]; exact x.2⟩
          isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr fun x ↦ by
            let e := (hp.surjective x.1).choose
            have he : p e = x.1 := (hp.surjective x.1).choose_spec
            obtain ⟨O, hO_open, heO, hfO⟩ := f.1.isLocallyConstant.exists_open
              ⟨e, by rw [Set.mem_preimage, he]; exact x.2⟩
            obtain ⟨O', hO'_open, rfl⟩ := isOpen_induced_iff.mp hO_open
            refine ⟨Subtype.val ⁻¹' (p '' O'), (hp.isOpenQuotientMap.isOpenMap _ hO'_open).preimage
              continuous_subtype_val, ⟨e, heO, he⟩, fun y ⟨z, hzO', hpz⟩ ↦ ?_⟩
            have hzU : z ∈ p ⁻¹' (U.unop : Set X) := by rw [Set.mem_preimage, hpz]; exact y.2
            obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp
              ((hp.surjective y.1).choose_spec.trans hpz.symm)
            have hg' : (⟨(hp.surjective y.1).choose,
                  by simp [(hp.surjective y.1).choose_spec]⟩ :
                ↥(p ⁻¹' (U.unop : Set X))) = ⟨g • z, by simpa [hp.map_smul] using hzU⟩ :=
              Subtype.ext hg.symm
            rw [hg', f.2 g ⟨z, hzU⟩, ρ.isTrivial_apply]; exact hfO ⟨z, hzU⟩ hzO' }
      invFun := fun g ↦ ⟨g.comap ⟨fun y ↦ ⟨p y.1, y.2⟩,
          Continuous.subtype_mk (hp.continuous.comp continuous_subtype_val) _⟩,
        fun g₀ y ↦ by
          change g ⟨p (g₀ • y.1), _⟩ = ρ g₀ (g ⟨p y.1, y.2⟩)
          rw [ρ.isTrivial_apply]; exact congrArg g (Subtype.ext (hp.map_smul g₀))⟩
      left_inv := fun f ↦ Subtype.ext <| LocallyConstant.ext fun y ↦ by
        change f.1 ⟨(hp.surjective (p y.1)).choose, _⟩ = f.1 y
        obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hp.surjective (p y.1)).choose_spec
        have hcp : (hp.surjective (p y.1)).choose ∈ p ⁻¹' (U.unop : Set X) := by
          rw [Set.mem_preimage, (hp.surjective (p y.1)).choose_spec]; exact y.2
        have hgy : g • y.1 ∈ p ⁻¹' (U.unop : Set X) := by
          rw [Set.mem_preimage, hp.map_smul]; exact y.2
        have hy' : (⟨(hp.surjective (p y.1)).choose, hcp⟩ :
            ↥(p ⁻¹' (U.unop : Set X))) = ⟨g • y.1, hgy⟩ := Subtype.ext hg.symm
        rw [hy', f.2 g y, ρ.isTrivial_apply]
      right_inv := fun g ↦ LocallyConstant.ext fun x ↦
        congrArg g (Subtype.ext (hp.surjective x.1).choose_spec)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
    fun {_ _} _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl)

end DeckSheafCore

section DeckSheafFunctoriality
include hp

/-- When `R` is commutative and `E` is preconnected nonempty, global sections of
`deckAssociatedSheaf hp ρ` are `R`-linearly equivalent to `ρ.invariants`. -/
def deckActionGlobalSectionsFixedPointsEquiv [PreconnectedSpace E] [Nonempty E]
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) :
    (deckAssociatedSheaf hp ρ).presheaf.obj (op ⊤) ≃ₗ[R] ρ.invariants :=
  (deckActionGlobalSectionsFixedSubmoduleEquiv hp ρ).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun _ ↦ (Representation.mem_invariants ρ _).symm))

/-- `ModuleCat` isomorphism identifying global sections `(deckAssociatedSheaf hp ρ)(⊤)`
over a connected (or preconnected nonempty) cover with `ρ.invariants`. -/
def deckActionGlobalSectionsFixedPoints [PreconnectedSpace E] [Nonempty E]
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) :
    (deckAssociatedSheaf hp ρ).presheaf.obj (op ⊤) ≅ ModuleCat.of R ρ.invariants :=
  (deckActionGlobalSectionsFixedPointsEquiv hp ρ).toModuleIso

theorem deckAction_globalSections_fixedPoints_hom_apply_coe [PreconnectedSpace E]
    [Nonempty E] {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (f : deckActionEquivariantSubmodule hp ρ ⊤) (e : E) :
    ((deckActionGlobalSectionsFixedPoints hp ρ).hom f : M) = f.1 ⟨e, trivial⟩ := by
  have _ := preconnected_preimage_top (p := p)
  exact f.1.apply_eq_of_preconnectedSpace ⟨Classical.arbitrary E, trivial⟩ ⟨e, trivial⟩

theorem deckAction_globalSections_fixedPoints_inv_apply [PreconnectedSpace E]
    [Nonempty E] {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (m : ρ.invariants)
    (y : ↥(p ⁻¹' ((⊤ : Opens (TopCat.of X)) : Set X))) :
    ((deckActionGlobalSectionsFixedPoints hp ρ).inv m).1 y = m.1 := by rfl

/-- Functoriality of `deckAssociatedSheaf` in `G`-equivariant linear maps (`IntertwiningMap`). -/
def deckAssociatedSheafMap {R : Type u} [Ring R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ρ : Representation R G M} {σ : Representation R G N}
    (φ : ρ.IntertwiningMap σ) : deckAssociatedSheaf hp ρ ⟶ deckAssociatedSheaf hp σ :=
  ObjectProperty.homMk
    { app := fun _ ↦ ModuleCat.ofHom
        { toFun := fun f ↦ ⟨f.1.map φ.toLinearMap, fun g y ↦ by
            change φ (f.1 _) = σ g (φ (f.1 y)); rw [f.2 g y]
            exact LinearMap.congr_fun (φ.isIntertwining' g) (f.1 y)⟩
          map_add' := fun _ _ ↦ Subtype.ext (LocallyConstant.ext fun _ ↦ map_add φ.toLinearMap _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (LocallyConstant.ext fun _ ↦
            map_smul φ.toLinearMap _ _) }
      naturality := fun {_ _} _ ↦ by ext; rfl }

@[simp] theorem deckAssociatedSheafMap_id {R : Type u} [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] (ρ : Representation R G M) :
    deckAssociatedSheafMap hp (Representation.IntertwiningMap.id ρ) =
      𝟙 (deckAssociatedSheaf hp ρ) := by
  ext U f; exact Subtype.ext (LocallyConstant.ext fun _ ↦ rfl)

@[simp] theorem deckAssociatedSheafMap_comp {R : Type u} [Ring R] {M N P : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {ρ : Representation R G M} {σ : Representation R G N} {τ : Representation R G P}
    (φ : ρ.IntertwiningMap σ) (ψ : σ.IntertwiningMap τ) :
    deckAssociatedSheafMap hp (ψ.comp φ) =
      deckAssociatedSheafMap hp φ ≫ deckAssociatedSheafMap hp ψ := by
  ext U f; exact Subtype.ext (LocallyConstant.ext fun _ ↦ rfl)

/-- Compatibility of `deckActionGlobalSectionsFixedPoints` with equivariant linear maps. -/
theorem deckAction_globalSections_fixedPoints_naturality [PreconnectedSpace E] [Nonempty E]
    {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ρ : Representation R G M} {σ : Representation R G N}
    (φ : ρ.IntertwiningMap σ) :
    (deckAssociatedSheafMap hp φ).hom.app (op ⊤) ≫
        (deckActionGlobalSectionsFixedPoints hp σ).hom =
      (deckActionGlobalSectionsFixedPoints hp ρ).hom ≫
        ModuleCat.ofHom (φ.toLinearMap.restrict fun x hm ↦ by
          rw [Representation.mem_invariants] at hm ⊢; intro g
          change (σ g ∘ₗ φ.toLinearMap) x = φ.toLinearMap x
          exact (LinearMap.congr_fun (φ.isIntertwining' g) x).symm.trans (congrArg φ (hm g))) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]; rfl

end DeckSheafFunctoriality

end DeckAssociatedSheaf

/-! ### Section 5: Concrete non-vacuity witnesses -/

section Witnesses

/-- Witness for `locallyConstantSheafStalkIso` on `TopCat.of Bool` separating `true`/`false`. -/
theorem locallyConstantSheaf_stalk_iso_witness_bool :
    ∃ (f : LocallyConstant (⊤ : Opens (TopCat.of Bool)) (ModuleCat.of ℤ ℤ)),
      (locallyConstantSheafStalkIso (TopCat.of Bool) ℤ (ModuleCat.of ℤ ℤ) true).hom
          ((locallyConstantModuleSheaf (TopCat.of Bool) ℤ (ModuleCat.of ℤ ℤ)).presheaf.germ
            ⊤ true trivial f) = (1 : ℤ) ∧
        (locallyConstantSheafStalkIso (TopCat.of Bool) ℤ (ModuleCat.of ℤ ℤ) false).hom
          ((locallyConstantModuleSheaf (TopCat.of Bool) ℤ (ModuleCat.of ℤ ℤ)).presheaf.germ
            ⊤ false trivial f) = (0 : ℤ) :=
  let f : LocallyConstant (⊤ : Opens (TopCat.of Bool)) (ModuleCat.of ℤ ℤ) :=
    ⟨fun b ↦ if b.1 then 1 else 0, IsLocallyConstant.of_discrete _⟩
  ⟨f, (locallyConstantSheaf_stalk_iso_hom_germ _ _ _ true ⊤ trivial f).trans rfl,
    (locallyConstantSheaf_stalk_iso_hom_germ _ _ _ false ⊤ trivial f).trans rfl⟩

private noncomputable def deckWitnessSignRep : Representation ℤ ℤˣ ℤ where
  toFun u := (u : ℤ) • (1 : ℤ →ₗ[ℤ] ℤ)
  map_one' := by ext; simp
  map_mul' u v := LinearMap.ext fun m ↦ by
    change ((u * v : ℤˣ) : ℤ) • m = (u : ℤ) • ((v : ℤ) • m); rw [Units.val_mul, mul_smul]

private def deckWitnessReflRep : Representation ℤ ℤˣ (ℤ × ℤ) where
  toFun u := if u = 1 then 1 else
    { toFun := fun p ↦ (p.2, p.1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> exact LinearMap.ext fun p ↦ by simp

/-- Witness on `S¹ → ℝP¹` with `ℤˣ` sign action on `ℤ`: stalks are `≅ ℤ`, global sections = `0`. -/
theorem deckAction_globalSections_fixedPoints_witness_sign :
    ∃ (E X : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace X) (_ : ConnectedSpace E)
      (_ : MulAction ℤˣ E) (p : E → X) (hp : IsQuotientCoveringMap p ℤˣ)
      (ρ : Representation ℤ ℤˣ ℤ),
      (∀ f : deckActionEquivariantSubmodule hp ρ ⊤, f = 0) ∧
        ∀ e : E, (deckAssociatedSheafStalkIso hp ρ e).inv (1 : ℤ) ≠ 0 := by
  have hp : IsQuotientCoveringMap (TauCeti.RealProjectiveSpace.mk 1) ℤˣ :=
    TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk (n := 1)
  have _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (m := 2) (by decide)
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    _, hp, deckWitnessSignRep, fun f ↦ ?_, fun e he ↦ ?_⟩
  · have hm : (-1 : ℤ) •
        ((deckActionGlobalSectionsFixedPoints hp deckWitnessSignRep).hom f : ℤ) =
        ((deckActionGlobalSectionsFixedPoints hp deckWitnessSignRep).hom f : ℤ) :=
      (Representation.mem_invariants _ _).mp
        ((deckActionGlobalSectionsFixedPoints hp deckWitnessSignRep).hom f).2 (-1)
    simp only [neg_smul, one_smul] at hm
    have hz : ((deckActionGlobalSectionsFixedPoints hp deckWitnessSignRep).hom f : ℤ) = 0 := by
      omega
    exact Subtype.ext (LocallyConstant.ext fun y ↦
      (deckAction_globalSections_fixedPoints_hom_apply_coe hp deckWitnessSignRep f y.1).symm.trans
        hz)
  · have h1 := congrArg (deckAssociatedSheafStalkIso hp deckWitnessSignRep e).hom he
    rw [(deckAssociatedSheafStalkIso hp deckWitnessSignRep e).inv_hom_id_apply, map_zero] at h1
    exact one_ne_zero h1

/-- Witness on `S¹ → ℝP¹` with `ℤˣ` reflection on `ℤ × ℤ`: `0 < M^G < M` with nonzero section. -/
theorem deckAction_globalSections_fixedPoints_witness_reflection :
    ∃ (E X : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace X) (_ : ConnectedSpace E)
      (_ : MulAction ℤˣ E) (p : E → X) (hp : IsQuotientCoveringMap p ℤˣ)
      (ρ : Representation ℤ ℤˣ (ℤ × ℤ)),
      ((1, 1) : ℤ × ℤ) ∈ ρ.invariants ∧ ((1, 0) : ℤ × ℤ) ∉ ρ.invariants ∧
        ∃ s : (deckAssociatedSheaf hp ρ).presheaf.obj (op ⊤),
          ((deckActionGlobalSectionsFixedPoints hp ρ).hom s : ℤ × ℤ) = (1, 1) ∧ s ≠ 0 := by
  have hp : IsQuotientCoveringMap (TauCeti.RealProjectiveSpace.mk 1) ℤˣ :=
    TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk (n := 1)
  have _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (m := 2) (by decide)
  have h11 : ((1, 1) : ℤ × ℤ) ∈ deckWitnessReflRep.invariants :=
    (Representation.mem_invariants _ _).mpr fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  have h10 : ((1, 0) : ℤ × ℤ) ∉ deckWitnessReflRep.invariants := fun h ↦
    absurd (congrArg Prod.fst ((Representation.mem_invariants _ _).mp h (-1))) (by decide)
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    _, hp, deckWitnessReflRep, h11, h10,
    (deckActionGlobalSectionsFixedPoints hp deckWitnessReflRep).inv ⟨(1, 1), h11⟩, ?_, ?_⟩
  · rw [(deckActionGlobalSectionsFixedPoints hp deckWitnessReflRep).inv_hom_id_apply]
  · intro hs
    have h2 := congrArg (deckActionGlobalSectionsFixedPoints hp deckWitnessReflRep).hom hs
    rw [(deckActionGlobalSectionsFixedPoints hp deckWitnessReflRep).inv_hom_id_apply,
      map_zero] at h2
    have hfst : (1 : ℤ) = 0 := congrArg (fun x : deckWitnessReflRep.invariants ↦ x.1.1) h2
    omega

end Witnesses

end AlgebraicTopology.CoveringSpanierInterop
