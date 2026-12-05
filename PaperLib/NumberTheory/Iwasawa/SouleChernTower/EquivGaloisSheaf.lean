/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.Topology.Algebra.MulAction.Discrete

/-!
# Equivalence Between Equivariant Profinite Galois Sheaves and Smooth Discrete Modules

Following A. Grothendieck (SGA 4, Exposé IV), J. S. Milne (*Étale Cohomology*, Ch. II, §1), and
C. Soulé (*Invent. Math.* **55** (1979), §I.3), this module establishes unconditionally
(ZERO uninstantiated hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO `import all`):

1. **Open Normal Subgroup and Orbit Helpers**:
   `openNormalTop`, finite intersections `openNormalInf`, smooth stabilizer existence
   `exists_openNormalSubgroup_stabilizer`, and orbit morphisms `galoisOrbitHom`.
2. **Sections Functor (`discreteToEquivGaloisSheaf`, `discreteToEquivGaloisAbSheaf`)**:
   sends any smooth discrete `(H × G)`-module `M : DiscreteRep Λ (H × G)` (discrete `H`, profinite
   `G`) to the sheaf on `(EquivGaloisSite H G, equivGaloisTopology H G)` with sections
   `T ↦ Map_G(T, M)` and restriction along `(h, f) : T₁ ⟶ T₂` given by
   `φ ↦ (t ↦ (h⁻¹, 1) • φ (f t))`.
3. **Stalk Functor and Categorical Equivalence (`equivGaloisSheafEquivDiscreteRep`)**:
   constructs the direct-limit stalk functor `equivGaloisSheafToDiscrete` over open normal
   subgroups `U ◁_o G` with left `(H × G)`-action `(h, g) • [U, s] = [U, (h⁻¹, r_g)^* s]` and
   proves the equivalence
   `Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ) ≌ DiscreteRep.{u, u, u} Λ (H × G)`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open FintypeCatDiscrete TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf

universe u

/-! ### 1. Open Normal Subgroup Helpers -/

section OpenNormalHelpers

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The top open normal subgroup `G ◁_o G` (`\label{lem:sct-egs-open-normal}`). -/
def openNormalTop : OpenNormalSubgroup G :=
  ⟨⟨⊤, isOpen_univ⟩, Subgroup.normal_top⟩

/-- Intersection of a finite family of open normal subgroups (`\label{lem:sct-egs-open-normal}`). -/
def openNormalInf {ι : Type*} [Fintype ι] (U : ι → OpenNormalSubgroup G) :
    OpenNormalSubgroup G :=
  { toSubgroup := ⨅ i, (U i).toSubgroup
    isOpen' := by
      have hset : ((⨅ i, (U i).toSubgroup : Subgroup G) : Set G) =
          ⋂ i, ((U i).toSubgroup : Set G) := by
        ext g
        simp
      change IsOpen ((⨅ i, (U i).toSubgroup : Subgroup G) : Set G)
      rw [hset]
      exact isOpen_iInter_of_finite fun i ↦ (U i).isOpen'
    isNormal' := Subgroup.normal_iInf_normal fun i ↦ (U i).isNormal' }

lemma openNormalInf_le {ι : Type*} [Fintype ι] (U : ι → OpenNormalSubgroup G) (i : ι) :
    openNormalInf G U ≤ U i :=
  iInf_le (fun j ↦ (U j).toSubgroup) i

/-- Every element of a smooth discrete `(H × G)`-module is stabilized by `{1} × U` for some open
normal subgroup `U ◁_o G` (`\label{lem:sct-egs-open-normal}`). -/
lemma exists_openNormalSubgroup_stabilizer [IsTopologicalGroup G]
    {H : Type u} [Group H] [TopologicalSpace H]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {R : Type*} [Ring R] [TopologicalSpace R]
    (M : DiscreteRep.{_, u, u} R (H × G)) (x : M.V) :
    ∃ U : OpenNormalSubgroup G, ∀ u ∈ U, ((1 : H), u) • x = x := by
  let act : G → M.V := fun g ↦ ((1 : H), g) • x
  have hcont : Continuous act :=
    continuous_smul.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hopen : IsOpen (act ⁻¹' {x}) := hcont.isOpen_preimage {x} (isOpen_discrete _)
  have hmem : (1 : G) ∈ act ⁻¹' {x} := by
    change ((1 : H), (1 : G)) • x = x
    exact one_smul (H × G) x
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hmem
  exact ⟨U, fun u hu ↦ hU hu⟩

/-- Given a finite `G`-set `T` and an open normal subgroup `U` acting trivially on `T`, the orbit
morphism `G ⧸ U ⟶ T` sending `g U ↦ g • t` (`\label{def:sct-egs-orbit}`). -/
@[expose] def galoisOrbitHom [IsTopologicalGroup G] [CompactSpace G]
    (T : ContAction FintypeCat.{u} G)
    (U : OpenNormalSubgroup G) (hU : Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T.obj)
    (t : T.obj.V) : galoisCosetObj G U ⟶ T :=
  ObjectProperty.homMk
    ⟨FintypeCat.homMk (Quotient.lift (fun g : G ↦ g • t) fun g₁ g₂ hrel ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ U.toSubgroup := QuotientGroup.leftRel_apply.mp hrel
        have htriv : (g₁⁻¹ * g₂) • t = t :=
          ConcreteCategory.congr_hom (congrArg End.asHom (hU (g₁⁻¹ * g₂) hmem)) t
        calc g₁ • t = g₁ • ((g₁⁻¹ * g₂) • t) := by rw [htriv]
          _ = (g₁ * (g₁⁻¹ * g₂)) • t := by rw [← mul_smul]
          _ = g₂ • t := by rw [mul_inv_cancel_left]),
      fun g ↦ by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact mul_smul g x t⟩

lemma galoisOrbitHom_apply [IsTopologicalGroup G] [CompactSpace G] (T : ContAction FintypeCat.{u} G)
    (U : OpenNormalSubgroup G) (hU : Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T.obj)
    (t : T.obj.V) (g : G) :
    (galoisOrbitHom G T U hU t).hom.hom (g : G ⧸ U.toSubgroup) = g • t := rfl

lemma galoisCosetProj_comp_orbit [IsTopologicalGroup G] [CompactSpace G]
    (T : ContAction FintypeCat.{u} G)
    {U V : OpenNormalSubgroup G} (hVU : V ≤ U)
    (hU : Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T.obj)
    (hV : Action.trivialOnSet FintypeCat.{u} V.toOpenSubgroup T.obj) (t : T.obj.V) :
    galoisCosetProj G hVU ≫ galoisOrbitHom G T U hU t = galoisOrbitHom G T V hV t := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rfl

lemma galoisRightMul_comp_orbit [IsTopologicalGroup G] [CompactSpace G]
    (T : ContAction FintypeCat.{u} G)
    (U : OpenNormalSubgroup G) (hU : Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T.obj)
    (t : T.obj.V) (g : G) :
    galoisCosetRightMul G U g ≫ galoisOrbitHom G T U hU t =
      galoisOrbitHom G T U hU (g • t) := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact mul_smul x g t

lemma galoisOrbitHom_comp [IsTopologicalGroup G] [CompactSpace G]
    {T₁ T₂ : ContAction FintypeCat.{u} G} (f : T₁ ⟶ T₂)
    (U : OpenNormalSubgroup G) (hU₁ : Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T₁.obj)
    (hU₂ : Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T₂.obj) (t : T₁.obj.V) :
    galoisOrbitHom G T₁ U hU₁ t ≫ f = galoisOrbitHom G T₂ U hU₂ (f.hom.hom t) := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ConcreteCategory.congr_hom (f.hom.comm g) t
end OpenNormalHelpers

/-! ### 2. Sections Functor `discreteToEquivGaloisSheaf` -/

section SectionsFunctor

variable (H : Type u) [Group H] [TopologicalSpace H]
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]

/-- The `Λ`-module of `G`-equivariant maps `T → M` for a smooth discrete `(H × G)`-module `M` and
object `T : EquivGaloisSite H G` (`\label{def:sct-egs-sections}`). -/
@[expose] def EquivGaloisSections (M : DiscreteRep.{u, u, u} Λ (H × G)) (T : EquivGaloisSite H G) :
    Submodule Λ (T.toAction.obj.V → M.V) where
  carrier := {φ | ∀ (g : G) (t : T.toAction.obj.V), φ (g • t) = ((1 : H), g) • φ t}
  add_mem' {φ₁ φ₂} h₁ h₂ g t := by
    change φ₁ (g • t) + φ₂ (g • t) = ((1 : H), g) • (φ₁ t + φ₂ t)
    rw [h₁ g t, h₂ g t, smul_add]
  zero_mem' g t := by
    change (0 : M.V) = ((1 : H), g) • (0 : M.V)
    rw [smul_zero]
  smul_mem' c {φ} hφ g t := by
    change c • φ (g • t) = ((1 : H), g) • (c • φ t)
    rw [hφ g t, smul_comm ((1 : H), g) c (φ t)]

/-- Presheaf of `Λ`-modules on `EquivGaloisSite H G` associated to `M : DiscreteRep Λ (H × G)`
(`\label{def:sct-egs-sections}`). -/
@[expose] def discreteToEquivGaloisPresheaf (M : DiscreteRep.{u, u, u} Λ (H × G)) :
    (EquivGaloisSite H G)ᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj T := ModuleCat.of Λ (EquivGaloisSections H G Λ M T.unop)
  map {T₂ T₁} f := ModuleCat.ofHom
    { toFun := fun φ ↦
        ⟨fun t ↦ (f.unop.groupElem⁻¹, (1 : G)) • φ.1 (f.unop.hom.hom.hom t), fun g t ↦ by
          dsimp only
          have hf : f.unop.hom.hom.hom (g • t) = g • f.unop.hom.hom.hom t :=
            ConcreteCategory.congr_hom (f.unop.hom.hom.comm g) t
          rw [hf, φ.2 g (f.unop.hom.hom.hom t), ← mul_smul, ← mul_smul]
          congr 1
          exact Prod.ext ((mul_one _).trans (one_mul _).symm)
            ((one_mul _).trans (mul_one _).symm)⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (funext fun t ↦ smul_add _ _ _)
      map_smul' := fun c φ ↦ Subtype.ext (funext fun t ↦ smul_comm _ c _) }
  map_id T := ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext (funext fun t ↦ by
    change ((1 : H)⁻¹, (1 : G)) • φ.1 t = φ.1 t
    rw [inv_one]
    exact one_smul (H × G) (φ.1 t)))
  map_comp {T₃ T₂ T₁} f g := ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext (funext fun t ↦ by
    change ((f.unop.groupElem * g.unop.groupElem)⁻¹, (1 : G)) •
        φ.1 (f.unop.hom.hom.hom (g.unop.hom.hom.hom t)) =
      (g.unop.groupElem⁻¹, (1 : G)) •
        ((f.unop.groupElem⁻¹, (1 : G)) • φ.1 (f.unop.hom.hom.hom (g.unop.hom.hom.hom t)))
    rw [← mul_smul]
    congr 1
    exact Prod.ext (mul_inv_rev _ _) (one_mul _).symm))

lemma isSheaf_discreteToEquivGaloisPresheaf (M : DiscreteRep.{u, u, u} Λ (H × G)) :
    Presheaf.IsSheaf (equivGaloisTopology H G) (discreteToEquivGaloisPresheaf H G Λ M) := by
  rw [isSheaf_equivGaloisTopology_iff_cat]
  intro A X S hS z hz
  have hS' := (mem_galoisTopology_iff G S).mp hS
  have hwell : ∀ (a : A) {Y₁ Y₂ : ContAction FintypeCat.{u} G}
      (f₁ : Y₁ ⟶ X) (hf₁ : S f₁) (y₁ : Y₁.obj.V)
      (f₂ : Y₂ ⟶ X) (hf₂ : S f₂) (y₂ : Y₂.obj.V),
      f₁.hom.hom y₁ = f₂.hom.hom y₂ →
        ((z f₁ hf₁ : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y₁⟩)).hom a).1 y₁ =
          ((z f₂ hf₂ : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y₂⟩)).hom a).1 y₂ := by
    intro a Y₁ Y₂ f₁ hf₁ y₁ f₂ hf₂ y₂ heq
    let Z := galoisFiberProd G f₁ f₂
    let p₁ : Z ⟶ Y₁ := galoisFiberProdFst G f₁ f₂
    let p₂ : Z ⟶ Y₂ := galoisFiberProdSnd G f₁ f₂
    have hcomp := hz p₁ p₂ hf₁ hf₂ (galoisFiberProd_condition G f₁ f₂)
    have hval := congrArg (fun φ : EquivGaloisSections H G Λ M ⟨Z⟩ ↦ φ.1 ⟨(y₁, y₂), heq⟩)
      (ConcreteCategory.congr_hom hcomp a)
    change ((1 : H)⁻¹, (1 : G)) • ((z f₁ hf₁ : A ⟶ _).hom a).1 y₁ =
      ((1 : H)⁻¹, (1 : G)) • ((z f₂ hf₂ : A ⟶ _).hom a).1 y₂ at hval
    rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul, one_smul] at hval
    exact hval
  let tFun : A → X.obj.V → M.V := fun a x ↦
    let hY := hS' x
    let f := hY.choose_spec.choose
    let y := hY.choose_spec.choose_spec.choose
    let hf := hY.choose_spec.choose_spec.choose_spec.1
    ((z f hf : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨hY.choose⟩)).hom a).1 y
  have ht_val : ∀ (a : A) {Y : ContAction FintypeCat.{u} G} (f : Y ⟶ X) (hf : S f) (y : Y.obj.V),
      tFun a (f.hom.hom y) =
        ((z f hf : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y⟩)).hom a).1 y := by
    intro a Y f hf y
    dsimp only [tFun]
    exact hwell a _ _ _ f hf y (hS' (f.hom.hom y)).choose_spec.choose_spec.choose_spec.2
  have ht_eqv : ∀ (a : A) (g : G) (x : X.obj.V), tFun a (g • x) = ((1 : H), g) • tFun a x := by
    intro a g x
    obtain ⟨Y, f, y, hf, hfy⟩ := hS' x
    have hcomm : f.hom.hom (g • y) = g • f.hom.hom y :=
      ConcreteCategory.congr_hom (f.hom.comm g) y
    have hgf : f.hom.hom (g • y) = g • x := hcomm.trans (congrArg (g • ·) hfy)
    rw [← hgf, ← hfy, ht_val a f hf (g • y), ht_val a f hf y]
    exact ((z f hf : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y⟩)).hom a).2 g y
  let t : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨X⟩) := ModuleCat.ofHom
    { toFun := fun a ↦ ⟨tFun a, ht_eqv a⟩
      map_add' := fun a₁ a₂ ↦ Subtype.ext (funext fun x ↦ by
        obtain ⟨Y, f, y, hf, rfl⟩ := hS' x
        change tFun (a₁ + a₂) (f.hom.hom y) = tFun a₁ (f.hom.hom y) + tFun a₂ (f.hom.hom y)
        rw [ht_val (a₁ + a₂) f hf y, ht_val a₁ f hf y, ht_val a₂ f hf y]
        exact congrArg (fun φ : EquivGaloisSections H G Λ M ⟨Y⟩ ↦ φ.1 y)
          (map_add (z f hf : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y⟩)).hom a₁ a₂))
      map_smul' := fun c a ↦ Subtype.ext (funext fun x ↦ by
        obtain ⟨Y, f, y, hf, rfl⟩ := hS' x
        change tFun (c • a) (f.hom.hom y) = c • tFun a (f.hom.hom y)
        rw [ht_val (c • a) f hf y, ht_val a f hf y]
        exact congrArg (fun φ : EquivGaloisSections H G Λ M ⟨Y⟩ ↦ φ.1 y)
          (map_smul (z f hf : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y⟩)).hom c a)) }
  refine ⟨t, fun Y f hf ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ Subtype.ext (funext fun y ↦ ?_)),
    fun t' ht' ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ Subtype.ext (funext fun x ↦ ?_))⟩
  · change ((1 : H)⁻¹, (1 : G)) • tFun a (f.hom.hom y) =
      ((z f hf : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y⟩)).hom a).1 y
    rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul, ht_val a f hf y]
  · obtain ⟨Y, f, y, hf, rfl⟩ := hS' x
    have h1 := congrArg (fun φ : EquivGaloisSections H G Λ M ⟨Y⟩ ↦ φ.1 y)
      (ConcreteCategory.congr_hom (ht' f hf) a)
    change ((1 : H)⁻¹, (1 : G)) •
        ((t' : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨X⟩)).hom a).1 (f.hom.hom y) =
      ((z f hf : A ⟶ ModuleCat.of Λ (EquivGaloisSections H G Λ M ⟨Y⟩)).hom a).1 y at h1
    rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul] at h1
    exact h1.trans (ht_val a f hf y).symm

/-- The canonical functor from smooth discrete `(H × G)`-modules over `Λ` to `Λ`-module sheaves on
`(EquivGaloisSite H G, equivGaloisTopology H G)` (`\label{def:sct-egs-sections}`). -/
@[expose] def discreteToEquivGaloisSheaf :
    DiscreteRep.{u, u, u} Λ (H × G) ⥤ Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ) where
  obj M := ⟨discreteToEquivGaloisPresheaf H G Λ M, isSheaf_discreteToEquivGaloisPresheaf H G Λ M⟩
  map {M₁ M₂} α :=
    ⟨{ app := fun T ↦ ModuleCat.ofHom
         { toFun := fun φ ↦ ⟨fun t ↦ α.toLinearMap (φ.1 t), fun g t ↦ by
             dsimp only
             rw [φ.2 g t, DiscreteRep.equivariant α ((1 : H), g) (φ.1 t)]⟩
           map_add' := fun _ _ ↦ Subtype.ext (funext fun t ↦ map_add α.toLinearMap _ _)
           map_smul' := fun c _ ↦ Subtype.ext (funext fun t ↦ map_smul α.toLinearMap c _) }
       naturality := fun T₂ T₁ f ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext (funext
         fun t ↦ by
           change α.toLinearMap ((f.unop.groupElem⁻¹, (1 : G)) • φ.1 (f.unop.hom.hom.hom t)) =
             (f.unop.groupElem⁻¹, (1 : G)) • α.toLinearMap (φ.1 (f.unop.hom.hom.hom t))
           exact DiscreteRep.equivariant α (f.unop.groupElem⁻¹, (1 : G)) _)) }⟩
  map_id M := Sheaf.hom_ext (NatTrans.ext (funext fun T ↦ ModuleCat.hom_ext (LinearMap.ext
    fun φ ↦ Subtype.ext (funext fun t ↦ rfl))))
  map_comp α β := Sheaf.hom_ext (NatTrans.ext (funext fun T ↦ ModuleCat.hom_ext (LinearMap.ext
    fun φ ↦ Subtype.ext (funext fun t ↦ rfl))))

/-- Abelian subgroup of `G`-equivariant maps `T → M` for `M : DiscreteRep.{0, u, u} ℤ (H × G)`
(`\label{def:sct-egs-sections}`). -/
@[expose] def EquivGaloisAbSections (M : DiscreteRep.{0, u, u} ℤ (H × G))
    (T : EquivGaloisSite H G) :
    AddSubgroup (T.toAction.obj.V → M.V) where
  carrier := {φ | ∀ (g : G) (t : T.toAction.obj.V), φ (g • t) = ((1 : H), g) • φ t}
  add_mem' {φ₁ φ₂} h₁ h₂ g t := by
    change φ₁ (g • t) + φ₂ (g • t) = ((1 : H), g) • (φ₁ t + φ₂ t)
    rw [h₁ g t, h₂ g t, smul_add]
  zero_mem' g t := by
    change (0 : M.V) = ((1 : H), g) • (0 : M.V)
    rw [smul_zero]
  neg_mem' {φ} hφ g t := by
    change -φ (g • t) = ((1 : H), g) • (-φ t)
    rw [hφ g t, smul_neg]

/-- The abelian-group sections functor from `DiscreteRep.{0, u, u} ℤ (H × G)` to
`Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}` (`\label{def:sct-egs-sections}`). -/
@[expose] def discreteToEquivGaloisAbSheaf :
    DiscreteRep.{0, u, u} ℤ (H × G) ⥤ Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u} where
  obj M :=
    let P : (EquivGaloisSite H G)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
      { obj := fun T ↦ AddCommGrpCat.of (EquivGaloisAbSections H G M T.unop)
        map := fun {T₂ T₁} f ↦ AddCommGrpCat.ofHom
          { toFun := fun φ ↦
              ⟨fun t ↦ (f.unop.groupElem⁻¹, (1 : G)) • φ.1 (f.unop.hom.hom.hom t), fun g t ↦ by
                dsimp only
                have hf : f.unop.hom.hom.hom (g • t) = g • f.unop.hom.hom.hom t :=
                  ConcreteCategory.congr_hom (f.unop.hom.hom.comm g) t
                rw [hf, φ.2 g (f.unop.hom.hom.hom t), ← mul_smul, ← mul_smul]
                congr 1
                exact Prod.ext ((mul_one _).trans (one_mul _).symm)
                  ((one_mul _).trans (mul_one _).symm)⟩
            map_zero' := Subtype.ext (funext fun _ ↦ smul_zero _)
            map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ smul_add _ _ _) }
        map_id := fun T ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ Subtype.ext (funext
          fun t ↦ by
            change ((1 : H)⁻¹, (1 : G)) • φ.1 t = φ.1 t
            rw [inv_one]
            exact one_smul (H × G) (φ.1 t)))
        map_comp := fun {T₃ T₂ T₁} f g ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦
          Subtype.ext (funext fun t ↦ by
            change ((f.unop.groupElem * g.unop.groupElem)⁻¹, (1 : G)) •
                φ.1 (f.unop.hom.hom.hom (g.unop.hom.hom.hom t)) =
              (g.unop.groupElem⁻¹, (1 : G)) •
                ((f.unop.groupElem⁻¹, (1 : G)) • φ.1 (f.unop.hom.hom.hom (g.unop.hom.hom.hom t)))
            rw [← mul_smul]
            congr 1
            exact Prod.ext (mul_inv_rev _ _) (one_mul _).symm)) }
    ⟨P, by
      rw [isSheaf_equivGaloisTopology_iff_cat]
      intro A X S hS z hz
      have hS' := (mem_galoisTopology_iff G S).mp hS
      have hwell : ∀ (a : A) {Y₁ Y₂ : ContAction FintypeCat.{u} G}
          (f₁ : Y₁ ⟶ X) (hf₁ : S f₁) (y₁ : Y₁.obj.V)
          (f₂ : Y₂ ⟶ X) (hf₂ : S f₂) (y₂ : Y₂.obj.V),
          f₁.hom.hom y₁ = f₂.hom.hom y₂ →
            ((z f₁ hf₁ : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y₁⟩)).hom a).1 y₁ =
              ((z f₂ hf₂ : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y₂⟩)).hom a).1
                y₂ := by
        intro a Y₁ Y₂ f₁ hf₁ y₁ f₂ hf₂ y₂ heq
        let Z := galoisFiberProd G f₁ f₂
        have hcomp := hz (galoisFiberProdFst G f₁ f₂) (galoisFiberProdSnd G f₁ f₂) hf₁ hf₂
          (galoisFiberProd_condition G f₁ f₂)
        have hval := congrArg (fun φ : EquivGaloisAbSections H G M ⟨Z⟩ ↦ φ.1 ⟨(y₁, y₂), heq⟩)
          (ConcreteCategory.congr_hom hcomp a)
        change ((1 : H)⁻¹, (1 : G)) • ((z f₁ hf₁ : A ⟶ _).hom a).1 y₁ =
          ((1 : H)⁻¹, (1 : G)) • ((z f₂ hf₂ : A ⟶ _).hom a).1 y₂ at hval
        rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul, one_smul] at hval
        exact hval
      let tFun : A → X.obj.V → M.V := fun a x ↦
        let hY := hS' x
        let f := hY.choose_spec.choose
        let y := hY.choose_spec.choose_spec.choose
        let hf := hY.choose_spec.choose_spec.choose_spec.1
        ((z f hf : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨hY.choose⟩)).hom a).1 y
      have ht_val : ∀ (a : A) {Y : ContAction FintypeCat.{u} G} (f : Y ⟶ X) (hf : S f)
          (y : Y.obj.V), tFun a (f.hom.hom y) =
            ((z f hf : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y⟩)).hom a).1 y := by
        intro a Y f hf y
        dsimp only [tFun]
        exact hwell a _ _ _ f hf y (hS' (f.hom.hom y)).choose_spec.choose_spec.choose_spec.2
      have ht_eqv : ∀ (a : A) (g : G) (x : X.obj.V),
          tFun a (g • x) = ((1 : H), g) • tFun a x := by
        intro a g x
        obtain ⟨Y, f, y, hf, hfy⟩ := hS' x
        have hcomm : f.hom.hom (g • y) = g • f.hom.hom y :=
          ConcreteCategory.congr_hom (f.hom.comm g) y
        have hgf : f.hom.hom (g • y) = g • x := hcomm.trans (congrArg (g • ·) hfy)
        rw [← hgf, ← hfy, ht_val a f hf (g • y), ht_val a f hf y]
        exact ((z f hf : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y⟩)).hom a).2 g y
      let t : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨X⟩) := AddCommGrpCat.ofHom
        { toFun := fun a ↦ ⟨tFun a, ht_eqv a⟩
          map_zero' := Subtype.ext (funext fun x ↦ by
            obtain ⟨Y, f, y, hf, rfl⟩ := hS' x
            change tFun 0 (f.hom.hom y) = 0
            rw [ht_val 0 f hf y]
            exact congrArg (fun φ : EquivGaloisAbSections H G M ⟨Y⟩ ↦ φ.1 y)
              (map_zero (z f hf : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y⟩)).hom))
          map_add' := fun a₁ a₂ ↦ Subtype.ext (funext fun x ↦ by
            obtain ⟨Y, f, y, hf, rfl⟩ := hS' x
            change tFun (a₁ + a₂) (f.hom.hom y) = tFun a₁ (f.hom.hom y) + tFun a₂ (f.hom.hom y)
            rw [ht_val (a₁ + a₂) f hf y, ht_val a₁ f hf y, ht_val a₂ f hf y]
            exact congrArg (fun φ : EquivGaloisAbSections H G M ⟨Y⟩ ↦ φ.1 y)
              (map_add (z f hf : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y⟩)).hom
                a₁ a₂)) }
      refine ⟨t, fun Y f hf ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
          Subtype.ext (funext fun y ↦ ?_)),
        fun t' ht' ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
          Subtype.ext (funext fun x ↦ ?_))⟩
      · change ((1 : H)⁻¹, (1 : G)) • tFun a (f.hom.hom y) =
          ((z f hf : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y⟩)).hom a).1 y
        rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul, ht_val a f hf y]
      · obtain ⟨Y, f, y, hf, rfl⟩ := hS' x
        have h1 := congrArg (fun φ : EquivGaloisAbSections H G M ⟨Y⟩ ↦ φ.1 y)
          (ConcreteCategory.congr_hom (ht' f hf) a)
        change ((1 : H)⁻¹, (1 : G)) •
            ((t' : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨X⟩)).hom a).1 (f.hom.hom y) =
          ((z f hf : A ⟶ AddCommGrpCat.of (EquivGaloisAbSections H G M ⟨Y⟩)).hom a).1 y at h1
        rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul] at h1
        exact h1.trans (ht_val a f hf y).symm⟩
  map {M₁ M₂} α :=
    let fMap : M₁.V →+ M₂.V :=
      { toFun := fun x ↦ α.toFun x
        map_zero' := add_right_cancel (b := α.toFun 0)
          ((α.map_add' 0 0).symm.trans (by rw [add_zero, zero_add]))
        map_add' := fun x y ↦ α.map_add' x y }
    have hEqv : ∀ (p : H × G) (x : M₁.V), fMap (p • x) = p • fMap x := fun p x ↦
      DiscreteRep.equivariant α p x
    ⟨{ app := fun T ↦ AddCommGrpCat.ofHom
         { toFun := fun φ ↦ ⟨fun t ↦ fMap (φ.1 t), fun g t ↦ by
             dsimp only
             rw [φ.2 g t, hEqv ((1 : H), g) (φ.1 t)]⟩
           map_zero' := Subtype.ext (funext fun _ ↦ fMap.map_zero)
           map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ fMap.map_add _ _) }
       naturality := fun T₂ T₁ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦
         Subtype.ext (funext fun t ↦ by
           change fMap ((f.unop.groupElem⁻¹, (1 : G)) • φ.1 (f.unop.hom.hom.hom t)) =
             (f.unop.groupElem⁻¹, (1 : G)) • fMap (φ.1 (f.unop.hom.hom.hom t))
           exact hEqv (f.unop.groupElem⁻¹, (1 : G)) _)) }⟩
  map_id M := Sheaf.hom_ext (NatTrans.ext (funext fun T ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext
    fun φ ↦ Subtype.ext (funext fun _ ↦ rfl))))
  map_comp α β := Sheaf.hom_ext (NatTrans.ext (funext fun T ↦ AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun φ ↦ Subtype.ext (funext fun _ ↦ rfl))))
end SectionsFunctor

/-! ### 3. Stalk Functor and Categorical Equivalence -/

section StalkEquivalence

variable (H : Type u) [Group H]
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (Λ : Type u) [CommRing Λ]

/-- Equivariant right-multiplication morphism `(h, r_g)` on `⟨galoisCosetObj G U⟩`
(`\label{def:sct-egs-stalk}`). -/
@[expose] def equivGaloisRightMul (U : OpenNormalSubgroup G) (h : H) (g : G) :
    (⟨galoisCosetObj G U⟩ : EquivGaloisSite H G) ⟶ ⟨galoisCosetObj G U⟩ :=
  ⟨h, galoisCosetRightMul G U g⟩

/-- Raw germs `(U, s)` with `U ◁_o G` and `s ∈ F(G ⧸ U)` (`\label{def:sct-egs-stalk}`). -/
private abbrev RawGerm (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) : Type u :=
  Σ U : OpenNormalSubgroup G, F.obj.obj (op ⟨galoisCosetObj G U⟩)

private def germRel (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
    (x y : RawGerm H G Λ F) : Prop :=
  ∃ (V : OpenNormalSubgroup G) (h₁ : V ≤ x.1) (h₂ : V ≤ y.1),
    F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G x.1⟩)
      (galoisCosetProj G h₁)).op x.2 =
    F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G y.1⟩)
      (galoisCosetProj G h₂)).op y.2

private def germSetoid (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    Setoid (RawGerm H G Λ F) where
  r := germRel H G Λ F
  iseqv :=
    { refl := fun x ↦ ⟨x.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨V, h₁, h₂, h⟩ ↦ ⟨V, h₂, h₁, h.symm⟩
      trans := fun {x y z} ⟨V₁, hx₁, hy₁, h₁⟩ ⟨V₂, hy₂, hz₂, h₂⟩ ↦ by
        let W := openNormalInf G ![V₁, V₂]
        have hW₁ : W ≤ V₁ := openNormalInf_le G ![V₁, V₂] 0
        have hW₂ : W ≤ V₂ := openNormalInf_le G ![V₁, V₂] 1
        refine ⟨W, hW₁.trans hx₁, hW₂.trans hz₂, ?_⟩
        have hcomp : ∀ {A B C : OpenNormalSubgroup G} (hAB : A ≤ B) (hBC : B ≤ C)
            (s : F.obj.obj (op ⟨galoisCosetObj G C⟩)),
            F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩)
              (T₂ := ⟨galoisCosetObj G C⟩) (galoisCosetProj G (hAB.trans hBC))).op s =
            F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩)
              (T₂ := ⟨galoisCosetObj G B⟩) (galoisCosetProj G hAB)).op
              (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G B⟩)
                (T₂ := ⟨galoisCosetObj G C⟩) (galoisCosetProj G hBC)).op s) := by
          intro A B C hAB hBC s
          have hproj : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩) (T₂ := ⟨galoisCosetObj G C⟩)
              (galoisCosetProj G (hAB.trans hBC)) =
            ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩) (T₂ := ⟨galoisCosetObj G B⟩)
              (galoisCosetProj G hAB) ≫
            ofGaloisHom H G (T₁ := ⟨galoisCosetObj G B⟩) (T₂ := ⟨galoisCosetObj G C⟩)
              (galoisCosetProj G hBC) :=
            EquivGaloisHom.hom_ext H G (mul_one 1).symm (galoisCosetProj_comp G hAB hBC).symm
          rw [hproj, op_comp, F.obj.map_comp]
          rfl
        rw [hcomp hW₁ hx₁ x.2, h₁, ← hcomp hW₁ hy₁ y.2, hcomp hW₂ hz₂ z.2, ← h₂,
          ← hcomp hW₂ hy₂ y.2] }

/-- Direct-limit stalk `varinjlim_{U ◁_o G} F(G ⧸ U)` of a sheaf `F` on `EquivGaloisSite H G`
(`\label{def:sct-egs-stalk}`). -/
def EquivGaloisStalk (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) : Type u :=
  Quotient (germSetoid H G Λ F)

/-- Canonical map `F(G ⧸ U) → EquivGaloisStalk F` (`\label{def:sct-egs-stalk}`). -/
def stalkMk {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} (U : OpenNormalSubgroup G)
    (s : F.obj.obj (op ⟨galoisCosetObj G U⟩)) : EquivGaloisStalk H G Λ F :=
  Quotient.mk (germSetoid H G Λ F) ⟨U, s⟩

lemma exists_stalkMk {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    (a : EquivGaloisStalk H G Λ F) :
    ∃ (U : OpenNormalSubgroup G) (s : F.obj.obj (op ⟨galoisCosetObj G U⟩)),
      a = stalkMk H G Λ U s :=
  Quotient.inductionOn a fun x ↦ ⟨x.1, x.2, rfl⟩

/-- Universal recursion principle out of `EquivGaloisStalk F` (`\label{def:sct-egs-stalk}`). -/
def stalkLift {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} {α : Sort*}
    (f : ∀ U : OpenNormalSubgroup G, F.obj.obj (op ⟨galoisCosetObj G U⟩) → α)
    (hf : ∀ {U₁ U₂ : OpenNormalSubgroup G} (s₁ : F.obj.obj (op ⟨galoisCosetObj G U₁⟩))
      (s₂ : F.obj.obj (op ⟨galoisCosetObj G U₂⟩))
      (V : OpenNormalSubgroup G) (h₁ : V ≤ U₁) (h₂ : V ≤ U₂),
      F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₁⟩)
        (galoisCosetProj G h₁)).op s₁ =
      F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₂⟩)
        (galoisCosetProj G h₂)).op s₂ → f U₁ s₁ = f U₂ s₂) :
    EquivGaloisStalk H G Λ F → α :=
  Quotient.lift (fun x : RawGerm H G Λ F ↦ f x.1 x.2)
    fun x₁ x₂ ⟨V, h₁, h₂, h⟩ ↦ hf x₁.2 x₂.2 V h₁ h₂ h

@[simp]
lemma stalkLift_mk {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} {α : Sort*}
    (f : ∀ U : OpenNormalSubgroup G, F.obj.obj (op ⟨galoisCosetObj G U⟩) → α)
    (hf : ∀ {U₁ U₂ : OpenNormalSubgroup G} (s₁ : F.obj.obj (op ⟨galoisCosetObj G U₁⟩))
      (s₂ : F.obj.obj (op ⟨galoisCosetObj G U₂⟩))
      (V : OpenNormalSubgroup G) (h₁ : V ≤ U₁) (h₂ : V ≤ U₂),
      F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₁⟩)
        (galoisCosetProj G h₁)).op s₁ =
      F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₂⟩)
        (galoisCosetProj G h₂)).op s₂ → f U₁ s₁ = f U₂ s₂)
    (U : OpenNormalSubgroup G) (s : F.obj.obj (op ⟨galoisCosetObj G U⟩)) :
    stalkLift H G Λ f hf (stalkMk H G Λ U s) = f U s := by rfl

lemma stalkMk_eq_iff {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    {U₁ U₂ : OpenNormalSubgroup G} (s₁ : F.obj.obj (op ⟨galoisCosetObj G U₁⟩))
    (s₂ : F.obj.obj (op ⟨galoisCosetObj G U₂⟩)) :
    stalkMk H G Λ U₁ s₁ = stalkMk H G Λ U₂ s₂ ↔
      ∃ (V : OpenNormalSubgroup G) (h₁ : V ≤ U₁) (h₂ : V ≤ U₂),
        F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₁⟩)
          (galoisCosetProj G h₁)).op s₁ =
        F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₂⟩)
          (galoisCosetProj G h₂)).op s₂ :=
  Quotient.eq (r := germSetoid H G Λ F)

lemma stalkMk_proj {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    {U V : OpenNormalSubgroup G} (h : V ≤ U) (s : F.obj.obj (op ⟨galoisCosetObj G U⟩)) :
    stalkMk H G Λ V
      (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U⟩)
        (galoisCosetProj G h)).op s) = stalkMk H G Λ U s := by
  rw [stalkMk_eq_iff]
  refine ⟨V, le_rfl, h, ?_⟩
  have hid : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G V⟩)
      (galoisCosetProj G le_rfl) = 𝟙 _ :=
    EquivGaloisHom.hom_ext H G rfl (galoisCosetProj_refl G V)
  rw [hid, op_id, F.obj.map_id]
  rfl

/-- Addition on `EquivGaloisStalk F` (`\label{def:sct-egs-stalk}`). -/
def stalkAdd {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} :
    EquivGaloisStalk H G Λ F → EquivGaloisStalk H G Λ F → EquivGaloisStalk H G Λ F :=
  Quotient.lift₂ (fun x y : RawGerm H G Λ F ↦
    let W := openNormalInf G ![x.1, y.1]
    stalkMk H G Λ W
      (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G W⟩) (T₂ := ⟨galoisCosetObj G x.1⟩)
        (galoisCosetProj G (openNormalInf_le G ![x.1, y.1] 0))).op x.2 +
      F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G W⟩) (T₂ := ⟨galoisCosetObj G y.1⟩)
        (galoisCosetProj G (openNormalInf_le G ![x.1, y.1] 1))).op y.2))
    fun x₁ y₁ x₂ y₂ ⟨Vx, h₁x, h₂x, hx⟩ ⟨Vy, h₁y, h₂y, hy⟩ ↦ by
      let W₁ := openNormalInf G ![x₁.1, y₁.1]
      let W₂ := openNormalInf G ![x₂.1, y₂.1]
      let Z := openNormalInf G ![W₁, W₂, Vx, Vy]
      have hZW₁ : Z ≤ W₁ := openNormalInf_le G ![W₁, W₂, Vx, Vy] 0
      have hZW₂ : Z ≤ W₂ := openNormalInf_le G ![W₁, W₂, Vx, Vy] 1
      have hZVx : Z ≤ Vx := openNormalInf_le G ![W₁, W₂, Vx, Vy] 2
      have hZVy : Z ≤ Vy := openNormalInf_le G ![W₁, W₂, Vx, Vy] 3
      rw [stalkMk_eq_iff]
      refine ⟨Z, hZW₁, hZW₂, ?_⟩
      simp only [map_add]
      have hproj : ∀ {A B C : OpenNormalSubgroup G} (hAB : A ≤ B) (hBC : B ≤ C)
          (s : F.obj.obj (op ⟨galoisCosetObj G C⟩)),
          F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩) (T₂ := ⟨galoisCosetObj G B⟩)
            (galoisCosetProj G hAB)).op
            (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G B⟩) (T₂ := ⟨galoisCosetObj G C⟩)
              (galoisCosetProj G hBC)).op s) =
          F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩) (T₂ := ⟨galoisCosetObj G C⟩)
            (galoisCosetProj G (hAB.trans hBC))).op s := fun {A B C} hAB hBC s ↦ by
        have hp : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩) (T₂ := ⟨galoisCosetObj G B⟩)
              (galoisCosetProj G hAB) ≫
            ofGaloisHom H G (T₁ := ⟨galoisCosetObj G B⟩) (T₂ := ⟨galoisCosetObj G C⟩)
              (galoisCosetProj G hBC) =
            ofGaloisHom H G (T₁ := ⟨galoisCosetObj G A⟩) (T₂ := ⟨galoisCosetObj G C⟩)
              (galoisCosetProj G (hAB.trans hBC)) :=
          EquivGaloisHom.hom_ext H G (mul_one 1) (galoisCosetProj_comp G hAB hBC)
        change (F.obj.map _ ≫ F.obj.map _) s = _
        rw [← F.obj.map_comp, ← op_comp, hp]
      have hW₁x : W₁ ≤ x₁.1 := openNormalInf_le G ![x₁.1, y₁.1] 0
      have hW₁y : W₁ ≤ y₁.1 := openNormalInf_le G ![x₁.1, y₁.1] 1
      have hW₂x : W₂ ≤ x₂.1 := openNormalInf_le G ![x₂.1, y₂.1] 0
      have hW₂y : W₂ ≤ y₂.1 := openNormalInf_le G ![x₂.1, y₂.1] 1
      have hxZ : F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Z⟩)
            (T₂ := ⟨galoisCosetObj G x₁.1⟩) (galoisCosetProj G (hZVx.trans h₁x))).op x₁.2 =
          F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Z⟩)
            (T₂ := ⟨galoisCosetObj G x₂.1⟩) (galoisCosetProj G (hZVx.trans h₂x))).op x₂.2 := by
        rw [← hproj hZVx h₁x x₁.2, ← hproj hZVx h₂x x₂.2, hx]
      have hyZ : F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Z⟩)
            (T₂ := ⟨galoisCosetObj G y₁.1⟩) (galoisCosetProj G (hZVy.trans h₁y))).op y₁.2 =
          F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Z⟩)
            (T₂ := ⟨galoisCosetObj G y₂.1⟩) (galoisCosetProj G (hZVy.trans h₂y))).op y₂.2 := by
        rw [← hproj hZVy h₁y y₁.2, ← hproj hZVy h₂y y₂.2, hy]
      rw [hproj hZW₁ hW₁x x₁.2, hproj hZW₁ hW₁y y₁.2,
        hproj hZW₂ hW₂x x₂.2, hproj hZW₂ hW₂y y₂.2, hxZ, hyZ]

lemma stalkAdd_same {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    (U : OpenNormalSubgroup G) (s₁ s₂ : F.obj.obj (op ⟨galoisCosetObj G U⟩)) :
    stalkAdd H G Λ (stalkMk H G Λ U s₁) (stalkMk H G Λ U s₂) = stalkMk H G Λ U (s₁ + s₂) := by
  change stalkMk H G Λ (openNormalInf G ![U, U]) _ = _
  rw [← map_add]
  exact stalkMk_proj H G Λ (openNormalInf_le G ![U, U] 0) (s₁ + s₂)

/-- Negation on `EquivGaloisStalk F` (`\label{def:sct-egs-stalk}`). -/
def stalkNeg {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} :
    EquivGaloisStalk H G Λ F → EquivGaloisStalk H G Λ F :=
  Quotient.lift (fun x : RawGerm H G Λ F ↦ stalkMk H G Λ x.1 (-x.2))
    fun x₁ x₂ ⟨V, h₁, h₂, h⟩ ↦ by
      rw [stalkMk_eq_iff]
      exact ⟨V, h₁, h₂, by simp only [map_neg, h]⟩

lemma stalkNeg_mk {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    (U : OpenNormalSubgroup G) (s : F.obj.obj (op ⟨galoisCosetObj G U⟩)) :
    stalkNeg H G Λ (stalkMk H G Λ U s) = stalkMk H G Λ U (-s) := by rfl

/-- Scalar multiplication by `Λ` on `EquivGaloisStalk F` (`\label{def:sct-egs-stalk}`). -/
def stalkSmulRing {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} (c : Λ) :
    EquivGaloisStalk H G Λ F → EquivGaloisStalk H G Λ F :=
  Quotient.lift (fun x : RawGerm H G Λ F ↦ stalkMk H G Λ x.1 (c • x.2))
    fun x₁ x₂ ⟨V, h₁, h₂, h⟩ ↦ by
      rw [stalkMk_eq_iff]
      exact ⟨V, h₁, h₂, by simp only [map_smul, h]⟩

lemma stalkSmulRing_mk {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} (c : Λ)
    (U : OpenNormalSubgroup G) (s : F.obj.obj (op ⟨galoisCosetObj G U⟩)) :
    stalkSmulRing H G Λ c (stalkMk H G Λ U s) = stalkMk H G Λ U (c • s) := by rfl

/-- Left `(H × G)`-action on `EquivGaloisStalk F` (`\label{def:sct-egs-stalk}`). -/
def stalkSmulGroup {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} (p : H × G) :
    EquivGaloisStalk H G Λ F → EquivGaloisStalk H G Λ F :=
  Quotient.lift (fun x : RawGerm H G Λ F ↦
    stalkMk H G Λ x.1 (F.obj.map (equivGaloisRightMul H G x.1 p.1⁻¹ p.2).op x.2))
    fun x₁ x₂ ⟨V, h₁, h₂, h⟩ ↦ by
      rw [stalkMk_eq_iff]
      refine ⟨V, h₁, h₂, ?_⟩
      have hcomm : ∀ {U : OpenNormalSubgroup G} (hVU : V ≤ U),
          ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U⟩)
              (galoisCosetProj G hVU) ≫ equivGaloisRightMul H G U p.1⁻¹ p.2 =
          equivGaloisRightMul H G V p.1⁻¹ p.2 ≫
            ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U⟩)
              (galoisCosetProj G hVU) := fun hVU ↦
        EquivGaloisHom.hom_ext H G ((mul_one _).trans (one_mul _).symm)
          (galoisCosetRightMul_proj G hVU p.2).symm
      change (F.obj.map _ ≫ F.obj.map _) x₁.2 = (F.obj.map _ ≫ F.obj.map _) x₂.2
      rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp,
        hcomm h₁, hcomm h₂, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
      exact congrArg (F.obj.map _) h

lemma stalkSmulGroup_mk {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} (p : H × G)
    (U : OpenNormalSubgroup G) (s : F.obj.obj (op ⟨galoisCosetObj G U⟩)) :
    stalkSmulGroup H G Λ p (stalkMk H G Λ U s) =
      stalkMk H G Λ U (F.obj.map (equivGaloisRightMul H G U p.1⁻¹ p.2).op s) := by rfl

private lemma exists_common_stalkMk₂ {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    (a b : EquivGaloisStalk H G Λ F) :
    ∃ (U : OpenNormalSubgroup G) (s₁ s₂ : F.obj.obj (op ⟨galoisCosetObj G U⟩)),
      a = stalkMk H G Λ U s₁ ∧ b = stalkMk H G Λ U s₂ := by
  obtain ⟨U₁, x, rfl⟩ := exists_stalkMk H G Λ a
  obtain ⟨U₂, y, rfl⟩ := exists_stalkMk H G Λ b
  let W := openNormalInf G ![U₁, U₂]
  refine ⟨W, F.obj.map (ofGaloisHom H G (galoisCosetProj G (openNormalInf_le G ![U₁, U₂] 0))).op x,
    F.obj.map (ofGaloisHom H G (galoisCosetProj G (openNormalInf_le G ![U₁, U₂] 1))).op y,
    (stalkMk_proj H G Λ _ x).symm, (stalkMk_proj H G Λ _ y).symm⟩

private lemma exists_common_stalkMk₃ {F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    (a b c : EquivGaloisStalk H G Λ F) :
    ∃ (U : OpenNormalSubgroup G) (s₁ s₂ s₃ : F.obj.obj (op ⟨galoisCosetObj G U⟩)),
      a = stalkMk H G Λ U s₁ ∧ b = stalkMk H G Λ U s₂ ∧ c = stalkMk H G Λ U s₃ := by
  obtain ⟨U₁, x, rfl⟩ := exists_stalkMk H G Λ a
  obtain ⟨U₂, y, rfl⟩ := exists_stalkMk H G Λ b
  obtain ⟨U₃, z, rfl⟩ := exists_stalkMk H G Λ c
  let W := openNormalInf G ![U₁, U₂, U₃]
  refine ⟨W,
    F.obj.map (ofGaloisHom H G (galoisCosetProj G (openNormalInf_le G ![U₁, U₂, U₃] 0))).op x,
    F.obj.map (ofGaloisHom H G (galoisCosetProj G (openNormalInf_le G ![U₁, U₂, U₃] 1))).op y,
    F.obj.map (ofGaloisHom H G (galoisCosetProj G (openNormalInf_le G ![U₁, U₂, U₃] 2))).op z,
    (stalkMk_proj H G Λ _ x).symm, (stalkMk_proj H G Λ _ y).symm, (stalkMk_proj H G Λ _ z).symm⟩

instance instAddCommGroupEquivGaloisStalk (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    AddCommGroup (EquivGaloisStalk H G Λ F) :=
  let : Zero (EquivGaloisStalk H G Λ F) := ⟨stalkMk H G Λ (openNormalTop G) 0⟩
  let : Add (EquivGaloisStalk H G Λ F) := ⟨stalkAdd H G Λ⟩
  let : Neg (EquivGaloisStalk H G Λ F) := ⟨stalkNeg H G Λ⟩
  have hzero (U : OpenNormalSubgroup G) :
      stalkMk H G Λ (F := F) (openNormalTop G) 0 = stalkMk H G Λ U 0 := by
    rw [← stalkMk_proj H G Λ (show U ≤ openNormalTop G from fun _ _ ↦ trivial) 0, map_zero]
  { add := stalkAdd H G Λ, zero := stalkMk H G Λ (openNormalTop G) 0, neg := stalkNeg H G Λ
    nsmul := nsmulRec, zsmul := zsmulRec
    add_assoc := fun a b c ↦ by
      obtain ⟨U, s₁, s₂, s₃, rfl, rfl, rfl⟩ := exists_common_stalkMk₃ H G Λ a b c
      change stalkAdd H G Λ (stalkAdd H G Λ _ _) _ = stalkAdd H G Λ _ (stalkAdd H G Λ _ _)
      rw [stalkAdd_same, stalkAdd_same, stalkAdd_same, stalkAdd_same, add_assoc]
    zero_add := fun a ↦ by
      obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
      change stalkAdd H G Λ (stalkMk H G Λ (openNormalTop G) 0) _ = _
      rw [hzero U, stalkAdd_same, zero_add]
    add_zero := fun a ↦ by
      obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
      change stalkAdd H G Λ _ (stalkMk H G Λ (openNormalTop G) 0) = _
      rw [hzero U, stalkAdd_same, add_zero]
    neg_add_cancel := fun a ↦ by
      obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
      change stalkAdd H G Λ (stalkNeg H G Λ _) _ = stalkMk H G Λ (openNormalTop G) 0
      rw [stalkNeg_mk, stalkAdd_same, neg_add_cancel, hzero U]
    add_comm := fun a b ↦ by
      obtain ⟨U, s₁, s₂, rfl, rfl⟩ := exists_common_stalkMk₂ H G Λ a b
      change stalkAdd H G Λ _ _ = stalkAdd H G Λ _ _
      rw [stalkAdd_same, stalkAdd_same, add_comm] }

instance instModuleEquivGaloisStalk (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    Module Λ (EquivGaloisStalk H G Λ F) where
  smul := stalkSmulRing H G Λ
  one_smul a := by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    exact (stalkSmulRing_mk H G Λ 1 U s).trans (by rw [one_smul])
  mul_smul c₁ c₂ a := by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    change stalkSmulRing H G Λ (c₁ * c₂) _ = stalkSmulRing H G Λ c₁ (stalkSmulRing H G Λ c₂ _)
    rw [stalkSmulRing_mk, stalkSmulRing_mk, stalkSmulRing_mk, mul_smul]
  smul_zero c :=
    (stalkSmulRing_mk H G Λ c (openNormalTop G) 0).trans (congrArg _ (smul_zero c))
  smul_add c a b := by
    obtain ⟨U, s₁, s₂, rfl, rfl⟩ := exists_common_stalkMk₂ H G Λ a b
    change stalkSmulRing H G Λ c (stalkAdd H G Λ _ _) =
      stalkAdd H G Λ (stalkSmulRing H G Λ c _) (stalkSmulRing H G Λ c _)
    rw [stalkAdd_same, stalkSmulRing_mk, stalkSmulRing_mk, stalkSmulRing_mk, stalkAdd_same,
      smul_add]
  add_smul c₁ c₂ a := by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    change stalkSmulRing H G Λ (c₁ + c₂) _ =
      stalkAdd H G Λ (stalkSmulRing H G Λ c₁ _) (stalkSmulRing H G Λ c₂ _)
    rw [stalkSmulRing_mk, stalkSmulRing_mk, stalkSmulRing_mk, stalkAdd_same, add_smul]
  zero_smul a := by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    change stalkSmulRing H G Λ 0 _ = stalkMk H G Λ (openNormalTop G) 0
    rw [stalkSmulRing_mk, zero_smul,
      ← stalkMk_proj H G Λ (show U ≤ openNormalTop G from fun _ _ ↦ trivial) 0, map_zero]

instance equivGaloisStalkDistribMulAction (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    DistribMulAction (H × G) (EquivGaloisStalk H G Λ F) where
  smul := stalkSmulGroup H G Λ
  one_smul a := by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    change stalkSmulGroup H G Λ (1 : H × G) (stalkMk H G Λ U s) = stalkMk H G Λ U s
    rw [stalkSmulGroup_mk]
    dsimp only [Prod.fst_one, Prod.snd_one]
    have hid : equivGaloisRightMul H G U (1 : H)⁻¹ 1 = 𝟙 _ :=
      EquivGaloisHom.hom_ext H G inv_one (galoisCosetRightMul_one G U)
    rw [hid, op_id, F.obj.map_id]
    rfl
  mul_smul p₁ p₂ a := by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    change stalkSmulGroup H G Λ (p₁ * p₂) (stalkMk H G Λ U s) =
      stalkSmulGroup H G Λ p₁ (stalkSmulGroup H G Λ p₂ (stalkMk H G Λ U s))
    rw [stalkSmulGroup_mk, stalkSmulGroup_mk, stalkSmulGroup_mk]
    dsimp only [Prod.fst_mul, Prod.snd_mul]
    have hcomp : equivGaloisRightMul H G U (p₁.1 * p₂.1)⁻¹ (p₁.2 * p₂.2) =
        equivGaloisRightMul H G U p₁.1⁻¹ p₁.2 ≫ equivGaloisRightMul H G U p₂.1⁻¹ p₂.2 :=
      EquivGaloisHom.hom_ext H G (mul_inv_rev p₁.1 p₂.1)
        (galoisCosetRightMul_mul G U p₁.2 p₂.2).symm
    rw [hcomp, op_comp, F.obj.map_comp]
    rfl
  smul_zero p := by
    change stalkSmulGroup H G Λ p (stalkMk H G Λ (openNormalTop G) 0) =
      stalkMk H G Λ (openNormalTop G) 0
    rw [stalkSmulGroup_mk, map_zero]
  smul_add p a b := by
    obtain ⟨U, s₁, s₂, rfl, rfl⟩ := exists_common_stalkMk₂ H G Λ a b
    change stalkSmulGroup H G Λ p (stalkAdd H G Λ _ _) =
      stalkAdd H G Λ (stalkSmulGroup H G Λ p _) (stalkSmulGroup H G Λ p _)
    rw [stalkAdd_same, stalkSmulGroup_mk, stalkSmulGroup_mk, stalkSmulGroup_mk, stalkAdd_same,
      map_add]

instance smulCommClass_equivGaloisStalk (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    SMulCommClass (H × G) Λ (EquivGaloisStalk H G Λ F) where
  smul_comm p c a := by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    change stalkSmulGroup H G Λ p (stalkSmulRing H G Λ c (stalkMk H G Λ U s)) =
      stalkSmulRing H G Λ c (stalkSmulGroup H G Λ p (stalkMk H G Λ U s))
    rw [stalkSmulRing_mk, stalkSmulGroup_mk, stalkSmulGroup_mk, stalkSmulRing_mk, map_smul]

instance equivGaloisStalkTopSpace (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    TopologicalSpace (EquivGaloisStalk H G Λ F) := ⊥

instance discreteTopology_equivGaloisStalk (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    DiscreteTopology (EquivGaloisStalk H G Λ F) := ⟨rfl⟩

instance continuousSMul_equivGaloisStalk [TopologicalSpace H] [DiscreteTopology H]
    (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :
    ContinuousSMul (H × G) (EquivGaloisStalk H G Λ F) := by
  refine ⟨continuous_discrete_rng.mpr fun z ↦ ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, a⟩ hpa
  obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
  let S : Set (H × G) := {q : H × G | q.1 = p.1 ∧ p.2⁻¹ * q.2 ∈ U}
  have hS_open : IsOpen S :=
    ((isOpen_discrete {p.1}).preimage continuous_fst).inter
      (U.isOpen'.preimage ((continuous_const.mul continuous_id).comp continuous_snd))
  refine Filter.mem_of_superset
    (IsOpen.mem_nhds (hS_open.prod (isOpen_discrete {stalkMk H G Λ U s})) ⟨⟨rfl, by simp⟩, rfl⟩) ?_
  rintro ⟨q, b⟩ ⟨⟨hq1, hq2⟩, rfl⟩
  have hq : q = p * (1, p.2⁻¹ * q.2) :=
    Prod.ext (by change q.1 = p.1 * 1; rw [mul_one]; exact hq1) (by simp)
  change q • stalkMk H G Λ U s = z
  rw [hq, mul_smul]
  have hstab : ((1 : H), p.2⁻¹ * q.2) • stalkMk H G Λ U s = stalkMk H G Λ U s := by
    change stalkSmulGroup H G Λ ((1 : H), p.2⁻¹ * q.2) (stalkMk H G Λ U s) = _
    rw [stalkSmulGroup_mk]
    have hid : equivGaloisRightMul H G U (1 : H)⁻¹ (p.2⁻¹ * q.2) = 𝟙 _ :=
      EquivGaloisHom.hom_ext H G inv_one (galoisCosetRightMul_mem G U hq2)
    rw [hid, op_id, F.obj.map_id]; rfl
  rw [hstab]; exact hpa

lemma equivGaloisSheafToDiscrete_map_wd
    {F₁ F₂ : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)} (α : F₁ ⟶ F₂)
    {U₁ U₂ : OpenNormalSubgroup G} (s₁ : F₁.obj.obj (op ⟨galoisCosetObj G U₁⟩))
    (s₂ : F₁.obj.obj (op ⟨galoisCosetObj G U₂⟩)) (V : OpenNormalSubgroup G)
    (h₁ : V ≤ U₁) (h₂ : V ≤ U₂)
    (h : F₁.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₁⟩)
      (galoisCosetProj G h₁)).op s₁ =
    F₁.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₂⟩)
      (galoisCosetProj G h₂)).op s₂) :
    stalkMk H G Λ U₁ (α.hom.app (op ⟨galoisCosetObj G U₁⟩) s₁) =
      stalkMk H G Λ U₂ (α.hom.app (op ⟨galoisCosetObj G U₂⟩) s₂) := by
  rw [stalkMk_eq_iff]
  refine ⟨V, h₁, h₂, ?_⟩
  exact (ConcreteCategory.congr_hom (α.hom.naturality
    (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₁⟩)
      (galoisCosetProj G h₁)).op) s₁).symm.trans ((congrArg (α.hom.app _) h).trans
    (ConcreteCategory.congr_hom (α.hom.naturality
      (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₂⟩)
        (galoisCosetProj G h₂)).op) s₂))

/-- The stalk functor `Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ) ⥤ DiscreteRep Λ (H × G)`
(`\label{def:sct-egs-stalk}`). -/
@[expose] def equivGaloisSheafToDiscrete [TopologicalSpace H] [DiscreteTopology H]
    [TopologicalSpace Λ] [DiscreteTopology Λ] :
    Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ) ⥤ DiscreteRep.{u, u, u} Λ (H × G) where
  obj F :=
    let : ContinuousSMul Λ (EquivGaloisStalk H G Λ F) := continuousSMul_of_discreteTopology
    { V := EquivGaloisStalk H G Λ F }
  map {F₁ F₂} α :=
    { toFun := stalkLift H G Λ (fun U s ↦ stalkMk H G Λ U (α.hom.app (op ⟨galoisCosetObj G U⟩) s))
        (equivGaloisSheafToDiscrete_map_wd H G Λ α)
      map_add' := fun a b ↦ by
        obtain ⟨U, s₁, s₂, rfl, rfl⟩ := exists_common_stalkMk₂ H G Λ a b
        change stalkLift H G Λ _ _ (stalkAdd H G Λ _ _) = stalkAdd H G Λ _ _
        rw [stalkAdd_same, stalkLift_mk, stalkLift_mk, stalkLift_mk, stalkAdd_same, map_add]
      map_smul' := fun c a ↦ by
        obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
        change stalkLift H G Λ _ _ (stalkSmulRing H G Λ c (stalkMk H G Λ U s)) =
          stalkSmulRing H G Λ c (stalkLift H G Λ _ _ (stalkMk H G Λ U s))
        rw [stalkSmulRing_mk, stalkLift_mk, stalkLift_mk, stalkSmulRing_mk, map_smul]
      isIntertwining' := fun p ↦ LinearMap.ext fun a ↦ by
        obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
        have hρ : ∀ (X : DiscreteRep.{u, u, u} Λ (H × G)) (x : X.V), X.ρ p x = p • x :=
          fun _ _ ↦ rfl
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, hρ]
        change stalkLift H G Λ _ _ (stalkSmulGroup H G Λ p (stalkMk H G Λ U s)) =
          stalkSmulGroup H G Λ p (stalkLift H G Λ _ _ (stalkMk H G Λ U s))
        rw [stalkSmulGroup_mk, stalkLift_mk, stalkLift_mk, stalkSmulGroup_mk]
        exact congrArg (stalkMk H G Λ U) (ConcreteCategory.congr_hom
          (α.hom.naturality (equivGaloisRightMul H G U p.1⁻¹ p.2).op) s) }
  map_id F := Representation.IntertwiningMap.ext (LinearMap.ext fun a ↦ by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    rw [DiscreteRep.id_toLinearMap, LinearMap.id_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, stalkLift_mk]
    rfl)
  map_comp α β := Representation.IntertwiningMap.ext (LinearMap.ext fun a ↦ by
    obtain ⟨U, s, rfl⟩ := exists_stalkMk H G Λ a
    rw [DiscreteRep.comp_toLinearMap, LinearMap.comp_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, stalkLift_mk]
    rfl)

/-- Unit natural isomorphism `𝟭 ≅ discreteToEquivGaloisSheaf ⋙ equivGaloisSheafToDiscrete`
(`\label{thm:sct-egs-equiv}`). -/
def discreteToEquivGaloisUnitIso [TopologicalSpace H] [DiscreteTopology H]
    [T2Space G] [TotallyDisconnectedSpace G] [TopologicalSpace Λ] [DiscreteTopology Λ] :
    𝟭 (DiscreteRep.{u, u, u} Λ (H × G)) ≅
      discreteToEquivGaloisSheaf H G Λ ⋙ equivGaloisSheafToDiscrete H G Λ := by
  let eval1 : ∀ (M : DiscreteRep.{u, u, u} Λ (H × G)) (U : OpenNormalSubgroup G),
      ((discreteToEquivGaloisSheaf H G Λ).obj M).obj.obj (op ⟨galoisCosetObj G U⟩) → M.V :=
    fun M U φ ↦ (φ : EquivGaloisSections H G Λ M ⟨galoisCosetObj G U⟩).1 (1 : G ⧸ U.toSubgroup)
  have hwd : ∀ (M : DiscreteRep.{u, u, u} Λ (H × G)) {U₁ U₂ : OpenNormalSubgroup G}
      (φ₁ : ((discreteToEquivGaloisSheaf H G Λ).obj M).obj.obj (op ⟨galoisCosetObj G U₁⟩))
      (φ₂ : ((discreteToEquivGaloisSheaf H G Λ).obj M).obj.obj (op ⟨galoisCosetObj G U₂⟩))
      (V : OpenNormalSubgroup G) (h₁ : V ≤ U₁) (h₂ : V ≤ U₂),
      ((discreteToEquivGaloisSheaf H G Λ).obj M).obj.map
        (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₁⟩)
          (galoisCosetProj G h₁)).op φ₁ =
      ((discreteToEquivGaloisSheaf H G Λ).obj M).obj.map
        (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G U₂⟩)
          (galoisCosetProj G h₂)).op φ₂ →
      eval1 M U₁ φ₁ = eval1 M U₂ φ₂ := fun M _ _ φ₁ φ₂ V _ _ h ↦ by
    have h1 := congrArg (fun φ : EquivGaloisSections H G Λ M ⟨galoisCosetObj G V⟩ ↦
      φ.1 (1 : G ⧸ V.toSubgroup)) h
    change ((1 : H)⁻¹, (1 : G)) • eval1 M _ φ₁ = ((1 : H)⁻¹, (1 : G)) • eval1 M _ φ₂ at h1
    rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul, one_smul] at h1
    exact h1
  let invMap : ∀ M : DiscreteRep.{u, u, u} Λ (H × G),
      (equivGaloisSheafToDiscrete H G Λ).obj ((discreteToEquivGaloisSheaf H G Λ).obj M) ⟶ M :=
    fun M ↦
      { toFun := stalkLift H G Λ (F := (discreteToEquivGaloisSheaf H G Λ).obj M) (eval1 M) (hwd M)
        map_add' := fun a b ↦ by
          obtain ⟨U, s₁, s₂, rfl, rfl⟩ := exists_common_stalkMk₂ H G Λ a b
          change stalkLift H G Λ (eval1 M) (hwd M) (stalkAdd H G Λ _ _) = _
          rw [stalkAdd_same, stalkLift_mk, stalkLift_mk, stalkLift_mk]; rfl
        map_smul' := fun c a ↦ by
          obtain ⟨U, φ, rfl⟩ := exists_stalkMk H G Λ a
          change stalkLift H G Λ (eval1 M) (hwd M) (stalkSmulRing H G Λ c (stalkMk H G Λ U φ)) =
            c • stalkLift H G Λ (eval1 M) (hwd M) (stalkMk H G Λ U φ)
          rw [stalkSmulRing_mk, stalkLift_mk, stalkLift_mk]; rfl
        isIntertwining' := fun p ↦ LinearMap.ext fun a ↦ by
          obtain ⟨U, φ, rfl⟩ := exists_stalkMk H G Λ a
          change stalkLift H G Λ (eval1 M) (hwd M) (stalkSmulGroup H G Λ p (stalkMk H G Λ U φ)) =
            p • stalkLift H G Λ (eval1 M) (hwd M) (stalkMk H G Λ U φ)
          rw [stalkSmulGroup_mk, stalkLift_mk, stalkLift_mk]
          change ((p.1⁻¹)⁻¹, (1 : G)) • φ.1 ((1 * p.2 : G) : G ⧸ U.toSubgroup) =
            p • φ.1 (1 : G ⧸ U.toSubgroup)
          rw [inv_inv, one_mul]
          let φ' : EquivGaloisSections H G Λ M ⟨galoisCosetObj G U⟩ := φ
          let q1 : (galoisCosetObj G U).obj.V := (1 : G ⧸ U.toSubgroup)
          have hq : ((p.2 : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V) = p.2 • q1 :=
            (congrArg (fun g : G ↦ (g : G ⧸ U.toSubgroup)) (mul_one p.2)).symm
          change (p.1, (1 : G)) • φ'.1 ((p.2 : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V) =
            p • φ'.1 q1
          rw [hq, φ'.2 p.2 q1, ← mul_smul]
          congr 1; exact Prod.ext (mul_one p.1) (one_mul p.2) }
  have hbij : ∀ M, Function.Bijective (invMap M).toLinearMap := fun M ↦ by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
      obtain ⟨U, φ, rfl⟩ := exists_stalkMk H G Λ a
      have hφ1 : eval1 M U φ = 0 :=
        (stalkLift_mk H G Λ (F := (discreteToEquivGaloisSheaf H G Λ).obj M)
          (eval1 M) (hwd M) U φ).symm.trans ha
      let φ' : EquivGaloisSections H G Λ M ⟨galoisCosetObj G U⟩ := φ
      have hφ0 : φ = 0 := Subtype.ext (funext fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        let q1 : (galoisCosetObj G U).obj.V := (1 : G ⧸ U.toSubgroup)
        have hq : ((g : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V) = g • q1 :=
          (congrArg (fun x : G ↦ (x : G ⧸ U.toSubgroup)) (mul_one g)).symm
        change φ'.1 ((g : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V) = 0
        have hφ1' : φ'.1 q1 = 0 := hφ1
        rw [hq, φ'.2 g q1, hφ1', smul_zero])
      change stalkMk H G Λ U φ = stalkMk H G Λ (openNormalTop G) 0
      rw [hφ0, ← stalkMk_proj H G Λ (show U ≤ openNormalTop G from fun _ _ ↦ trivial) 0, map_zero]
    · intro m
      obtain ⟨U, hU⟩ := exists_openNormalSubgroup_stabilizer G M m
      let φ : EquivGaloisSections H G Λ M ⟨galoisCosetObj G U⟩ :=
        ⟨Quotient.lift (fun g : G ↦ ((1 : H), g) • m) fun g₁ g₂ hrel ↦ by
          have hstab : ((1 : H), g₁⁻¹ * g₂) • m = m := hU _ (QuotientGroup.leftRel_apply.mp hrel)
          calc ((1 : H), g₁) • m = ((1 : H), g₁) • (((1 : H), g₁⁻¹ * g₂) • m) := by rw [hstab]
            _ = (((1 : H), g₁) * ((1 : H), g₁⁻¹ * g₂)) • m := by rw [← mul_smul]
            _ = ((1 : H), g₂) • m := by
              congr 1; exact Prod.ext (mul_one 1) (mul_inv_cancel_left g₁ g₂),
        fun g q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change ((1 : H), g * x) • m = ((1 : H), g) • (((1 : H), x) • m)
          rw [← mul_smul]; congr 1; exact Prod.ext (mul_one 1).symm rfl⟩
      refine ⟨stalkMk H G Λ (F := (discreteToEquivGaloisSheaf H G Λ).obj M) U φ, ?_⟩
      exact (stalkLift_mk H G Λ (F := (discreteToEquivGaloisSheaf H G Λ).obj M)
        (eval1 M) (hwd M) U φ).trans (one_smul (H × G) m)
  let isoAt : ∀ M, (equivGaloisSheafToDiscrete H G Λ).obj
      ((discreteToEquivGaloisSheaf H G Λ).obj M) ≅ M := fun M ↦
    let e := LinearEquiv.ofBijective (invMap M).toLinearMap (hbij M)
    { hom := invMap M
      inv :=
        { toLinearMap := e.symm.toLinearMap
          isIntertwining' := fun p ↦ LinearMap.ext fun m ↦ e.injective (by
            have hρ : ∀ (X : DiscreteRep.{u, u, u} Λ (H × G)) (x : X.V), X.ρ p x = p • x :=
          fun _ _ ↦ rfl
            rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ, hρ]
            change e (e.symm (p • m)) = e (p • e.symm m)
            have hL : e (e.symm (p • m)) = p • m := e.apply_symm_apply (p • m)
            have hR : e (p • e.symm m) = p • m := by
              rw [LinearEquiv.ofBijective_apply, DiscreteRep.equivariant (invMap M) p (e.symm m),
                ← LinearEquiv.ofBijective_apply (f := (invMap M).toLinearMap) (hf := hbij M),
                e.apply_symm_apply]
            exact hL.trans hR.symm) }
      hom_inv_id := Representation.IntertwiningMap.ext (LinearMap.ext e.symm_apply_apply)
      inv_hom_id := Representation.IntertwiningMap.ext (LinearMap.ext e.apply_symm_apply) }
  have hnat : ∀ {M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)} (α : M₁ ⟶ M₂),
      (equivGaloisSheafToDiscrete H G Λ).map ((discreteToEquivGaloisSheaf H G Λ).map α) ≫
        invMap M₂ = invMap M₁ ≫ α := fun {M₁ M₂} α ↦
    Representation.IntertwiningMap.ext (LinearMap.ext fun a ↦ by
      let a' : EquivGaloisStalk H G Λ ((discreteToEquivGaloisSheaf H G Λ).obj M₁) := a
      obtain ⟨U, φ, ha'⟩ := exists_stalkMk H G Λ a'
      rw [DiscreteRep.comp_toLinearMap, DiscreteRep.comp_toLinearMap,
        LinearMap.comp_apply, LinearMap.comp_apply]
      change (invMap M₂).toLinearMap (((equivGaloisSheafToDiscrete H G Λ).map
          ((discreteToEquivGaloisSheaf H G Λ).map α)).toLinearMap a') =
        α.toLinearMap ((invMap M₁).toLinearMap a')
      rw [ha']
      dsimp only [invMap, equivGaloisSheafToDiscrete, discreteToEquivGaloisSheaf,
        discreteToEquivGaloisPresheaf]
      rfl)
  exact (NatIso.ofComponents isoAt fun {M₁ M₂} α ↦ hnat α).symm

/-- Counit natural isomorphism `equivGaloisSheafToDiscrete ⋙ discreteToEquivGaloisSheaf ≅ 𝟭`
(`\label{thm:sct-egs-equiv}`). -/
def discreteToEquivGaloisCounitIso [TopologicalSpace H] [DiscreteTopology H]
    [T2Space G] [TotallyDisconnectedSpace G] [TopologicalSpace Λ] [DiscreteTopology Λ] :
    equivGaloisSheafToDiscrete H G Λ ⋙ discreteToEquivGaloisSheaf H G Λ ≅
      𝟭 (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) := by
  have hEval : ∀ (F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
      (T : EquivGaloisSite H G) (s : F.obj.obj (op T)) (t : T.toAction.obj.V)
      (U₁ U₂ : OpenNormalSubgroup G)
      (hU₁ : Action.trivialOnSet FintypeCat.{u} U₁.toOpenSubgroup T.toAction.obj)
      (hU₂ : Action.trivialOnSet FintypeCat.{u} U₂.toOpenSubgroup T.toAction.obj),
      stalkMk H G Λ U₁ (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U₁⟩) (T₂ := T)
        (galoisOrbitHom G T.toAction U₁ hU₁ t)).op s) =
      stalkMk H G Λ U₂ (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U₂⟩) (T₂ := T)
        (galoisOrbitHom G T.toAction U₂ hU₂ t)).op s) := by
    intro F T s t U₁ U₂ hU₁ hU₂
    let W := openNormalInf G ![U₁, U₂]
    have hW₁ : W ≤ U₁ := openNormalInf_le G ![U₁, U₂] 0
    have hW₂ : W ≤ U₂ := openNormalInf_le G ![U₁, U₂] 1
    have hW : Action.trivialOnSet FintypeCat.{u} W.toOpenSubgroup T.toAction.obj :=
      fun g hg ↦ hU₁ g (hW₁ hg)
    rw [stalkMk_eq_iff]
    refine ⟨W, hW₁, hW₂, ?_⟩
    change (F.obj.map _ ≫ F.obj.map _) s = (F.obj.map _ ≫ F.obj.map _) s
    rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp]
    have hEq : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G W⟩) (T₂ := ⟨galoisCosetObj G U₁⟩)
          (galoisCosetProj G hW₁) ≫
        ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U₁⟩) (T₂ := T)
          (galoisOrbitHom G T.toAction U₁ hU₁ t) =
        ofGaloisHom H G (T₁ := ⟨galoisCosetObj G W⟩) (T₂ := ⟨galoisCosetObj G U₂⟩)
          (galoisCosetProj G hW₂) ≫
        ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U₂⟩) (T₂ := T)
          (galoisOrbitHom G T.toAction U₂ hU₂ t) :=
      EquivGaloisHom.hom_ext H G rfl
        ((galoisCosetProj_comp_orbit G T.toAction hW₁ hU₁ hW t).trans
          (galoisCosetProj_comp_orbit G T.toAction hW₂ hU₂ hW t).symm)
    rw [hEq]
  let getU : ∀ T : EquivGaloisSite H G,
      {U : OpenNormalSubgroup G //
        Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T.toAction.obj} := fun T ↦
    let W := (exists_openSubgroup_trivialOnSet G T.toAction).choose
    let hW := (exists_openSubgroup_trivialOnSet G T.toAction).choose_spec
    let U := (exists_openNormalSubgroup_le G W).choose
    let hUW := (exists_openNormalSubgroup_le G W).choose_spec
    ⟨U, fun g hg ↦ hW g (hUW hg)⟩
  let toSec : ∀ F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ),
      F ⟶ (discreteToEquivGaloisSheaf H G Λ).obj ((equivGaloisSheafToDiscrete H G Λ).obj F) :=
    fun F ↦
      ⟨{ app := fun T ↦
           let U := (getU T.unop).1
           let hU := (getU T.unop).2
           ModuleCat.ofHom
             { toFun := fun s ↦
                 ⟨fun t ↦ stalkMk H G Λ U
                     (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U⟩) (T₂ := T.unop)
                       (galoisOrbitHom G T.unop.toAction U hU t)).op s),
                   fun g t ↦ by
                     change stalkMk H G Λ U _ = stalkMk H G Λ U (F.obj.map _ (F.obj.map _ s))
                     have hcomm : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U⟩) (T₂ := T.unop)
                         (galoisOrbitHom G T.unop.toAction U hU (g • t)) =
                       equivGaloisRightMul H G U (1 : H)⁻¹ g ≫
                       ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U⟩) (T₂ := T.unop)
                         (galoisOrbitHom G T.unop.toAction U hU t) :=
                       EquivGaloisHom.hom_ext H G
                         (by change (1 : H) = 1 * (1 : H)⁻¹; rw [inv_one, one_mul])
                         (galoisRightMul_comp_orbit G T.unop.toAction U hU t g).symm
                     rw [hcomm, op_comp, F.obj.map_comp]
                     rfl⟩
               map_add' := fun s₁ s₂ ↦ Subtype.ext (funext fun t ↦
                 (congrArg (stalkMk H G Λ U) (map_add _ s₁ s₂)).trans
                   (stalkAdd_same H G Λ U _ _).symm)
               map_smul' := fun c s ↦ Subtype.ext (funext fun t ↦
                 congrArg (stalkMk H G Λ U) (map_smul _ c s)) }
         naturality := fun T₂ T₁ f ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
           Subtype.ext (funext fun t ↦ by
             let U₁ := (getU T₁.unop).1
             let hU₁ := (getU T₁.unop).2
             let U₂ := (getU T₂.unop).1
             let hU₂ := (getU T₂.unop).2
             let W := openNormalInf G ![U₁, U₂]
             have hW₁ : W ≤ U₁ := openNormalInf_le G ![U₁, U₂] 0
             have hW₂ : W ≤ U₂ := openNormalInf_le G ![U₁, U₂] 1
             have hWT₁ : Action.trivialOnSet FintypeCat.{u} W.toOpenSubgroup T₁.unop.toAction.obj :=
               fun g hg ↦ hU₁ g (hW₁ hg)
             have hWT₂ : Action.trivialOnSet FintypeCat.{u} W.toOpenSubgroup T₂.unop.toAction.obj :=
               fun g hg ↦ hU₂ g (hW₂ hg)
             change stalkMk H G Λ U₁ (F.obj.map _ (F.obj.map f s)) =
               (f.unop.groupElem⁻¹, (1 : G)) • stalkMk H G Λ U₂ (F.obj.map _ s)
             have hL := hEval F T₁.unop (F.obj.map f s) t U₁ W hU₁ hWT₁
             have hR := hEval F T₂.unop s (f.unop.hom.hom.hom t) U₂ W hU₂ hWT₂
             rw [hL, hR]
             change stalkMk H G Λ W (F.obj.map _ (F.obj.map f s)) =
               stalkMk H G Λ W (F.obj.map _ (F.obj.map _ s))
             have hcomm : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G W⟩) (T₂ := T₁.unop)
                   (galoisOrbitHom G T₁.unop.toAction W hWT₁ t) ≫ f.unop =
                 equivGaloisRightMul H G W (f.unop.groupElem⁻¹)⁻¹ 1 ≫
                 ofGaloisHom H G (T₁ := ⟨galoisCosetObj G W⟩) (T₂ := T₂.unop)
                   (galoisOrbitHom G T₂.unop.toAction W hWT₂ (f.unop.hom.hom.hom t)) := by
               apply EquivGaloisHom.hom_ext H G
               · change f.unop.groupElem * 1 = 1 * (f.unop.groupElem⁻¹)⁻¹
                 rw [mul_one, one_mul, inv_inv]
               · change galoisOrbitHom G T₁.unop.toAction W hWT₁ t ≫ f.unop.hom =
                   galoisCosetRightMul G W 1 ≫
                   galoisOrbitHom G T₂.unop.toAction W hWT₂ (f.unop.hom.hom.hom t)
                 rw [galoisCosetRightMul_one, Category.id_comp]
                 exact galoisOrbitHom_comp G f.unop.hom W hWT₁ hWT₂ t
             change stalkMk H G Λ W ((F.obj.map f ≫ F.obj.map _) s) =
               stalkMk H G Λ W ((F.obj.map _ ≫ F.obj.map _) s)
             rw [← F.obj.map_comp, ← F.obj.map_comp]
             exact congrArg (fun k : ⟨galoisCosetObj G W⟩ ⟶ T₂.unop ↦
               stalkMk H G Λ W (F.obj.map k.op s)) hcomm)) }⟩
  have hIso : ∀ F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ), IsIso (toSec F) := fun F ↦ by
    have hApp : ∀ T : (EquivGaloisSite H G)ᵒᵖ, IsIso ((toSec F).hom.app T) := fun T ↦ by
      rw [ConcreteCategory.isIso_iff_bijective]
      let W0 := (exists_openSubgroup_trivialOnSet G T.unop.toAction).choose
      let hW0 := (exists_openSubgroup_trivialOnSet G T.unop.toAction).choose_spec
      let U := (exists_openNormalSubgroup_le G W0).choose
      let hUW0 := (exists_openNormalSubgroup_le G W0).choose_spec
      have hU : Action.trivialOnSet FintypeCat.{u} U.toOpenSubgroup T.unop.toAction.obj :=
        fun g hg ↦ hW0 g (hUW0 hg)
      have hF : Presieve.IsSheaf (galoisTopology G)
          ((forgetEquivGalois H G).op ⋙ F.obj ⋙ forget (ModuleCat.{u} Λ)) := by
        have hF1 := (isSheaf_equivGaloisTopology_iff_cat H G F.obj).mp F.2
        have hF2 := hF1 (ModuleCat.of Λ Λ)
        let e : ∀ X : ContAction FintypeCat.{u} G,
            (ModuleCat.of Λ Λ ⟶ F.obj.obj (op ⟨X⟩)) ≃ (F.obj.obj (op ⟨X⟩) : Type u) := fun X ↦
          { toFun := fun f ↦ f.hom (1 : Λ)
            invFun := fun x ↦ ModuleCat.ofHom
              { toFun := fun c ↦ c • x
                map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ x
                map_smul' := fun c₁ c₂ ↦ mul_smul c₁ c₂ x }
            left_inv := fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ by
              change c • f.hom 1 = f.hom c
              rw [← map_smul, smul_eq_mul, mul_one])
            right_inv := fun x ↦ one_smul Λ x }
        exact Presieve.isSheaf_of_nat_equiv (fun {X} ↦ e X) (fun {X Y} f g ↦ rfl) hF2
      constructor
      · refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_
        have hzero : ∀ t : T.unop.toAction.obj.V,
            ∃ (Vt : OpenNormalSubgroup G) (hVt : Vt ≤ U),
              F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Vt⟩) (T₂ := T.unop)
                (galoisOrbitHom G T.unop.toAction Vt (fun g hg ↦ hU g (hVt hg)) t)).op s = 0 := by
          intro t
          have ht0 : stalkMk H G Λ U (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U⟩)
              (T₂ := T.unop) (galoisOrbitHom G T.unop.toAction U hU t)).op s) =
              (0 : EquivGaloisStalk H G Λ F) := by
            have h1 := congrArg (fun φ ↦ φ.1 t) hs
            have h2 := hEval F T.unop s t (getU T.unop).1 U (getU T.unop).2 hU
            exact h2.symm.trans h1
          have h0 : (0 : EquivGaloisStalk H G Λ F) = stalkMk H G Λ U 0 := by
            change stalkMk H G Λ (openNormalTop G) 0 = stalkMk H G Λ U 0
            rw [← stalkMk_proj H G Λ (show U ≤ openNormalTop G from fun _ _ ↦ trivial) 0, map_zero]
          rw [h0, stalkMk_eq_iff] at ht0
          obtain ⟨Vt, h₁, _, hEq⟩ := ht0
          refine ⟨Vt, h₁, ?_⟩
          rw [map_zero] at hEq
          have hcomp : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Vt⟩) (T₂ := ⟨galoisCosetObj G U⟩)
                (galoisCosetProj G h₁) ≫
              ofGaloisHom H G (T₁ := ⟨galoisCosetObj G U⟩) (T₂ := T.unop)
                (galoisOrbitHom G T.unop.toAction U hU t) =
              ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Vt⟩) (T₂ := T.unop)
                (galoisOrbitHom G T.unop.toAction Vt (fun g hg ↦ hU g (h₁ hg)) t) :=
            EquivGaloisHom.hom_ext H G (mul_one 1)
              (galoisCosetProj_comp_orbit G T.unop.toAction h₁ hU (fun g hg ↦ hU g (h₁ hg)) t)
          change (F.obj.map _ ≫ F.obj.map _) s = 0 at hEq
          rw [← F.obj.map_comp, ← op_comp, hcomp] at hEq
          exact hEq
        let R : Sieve T.unop.toAction :=
          Sieve.generate (Presieve.ofArrows
            (fun t : T.unop.toAction.obj.V ↦ galoisCosetObj G (hzero t).choose)
            (fun t : T.unop.toAction.obj.V ↦
              galoisOrbitHom G T.unop.toAction (hzero t).choose
                (fun g hg ↦ hU g ((hzero t).choose_spec.choose hg)) t))
        have hR : R ∈ galoisTopology G T.unop.toAction :=
          (mem_galoisTopology_iff G R).mpr fun t ↦
            ⟨galoisCosetObj G (hzero t).choose,
              galoisOrbitHom G T.unop.toAction (hzero t).choose
                (fun g hg ↦ hU g ((hzero t).choose_spec.choose hg)) t,
              (1 : G ⧸ (hzero t).choose.toSubgroup),
              Sieve.le_generate _ _ _ (Presieve.ofArrows.mk t),
              one_smul G t⟩
        refine (hF R hR).isSeparatedFor.ext fun Y f hf ↦ ?_
        obtain ⟨Z, g, h, hmem, hEq⟩ := hf
        cases hmem with
        | mk t =>
          subst hEq
          change F.obj.map (ofGaloisHom H G (T₁ := ⟨Y⟩) (T₂ := T.unop) (g ≫ _)).op s =
            F.obj.map (ofGaloisHom H G (T₁ := ⟨Y⟩) (T₂ := T.unop) (g ≫ _)).op 0
          have hfac : ofGaloisHom H G (T₁ := ⟨Y⟩) (T₂ := T.unop) (g ≫
                galoisOrbitHom G T.unop.toAction (hzero t).choose
                  (fun x hx ↦ hU x ((hzero t).choose_spec.choose hx)) t) =
              ofGaloisHom H G (T₁ := ⟨Y⟩) (T₂ := ⟨galoisCosetObj G (hzero t).choose⟩) g ≫
              ofGaloisHom H G (T₁ := ⟨galoisCosetObj G (hzero t).choose⟩) (T₂ := T.unop)
                (galoisOrbitHom G T.unop.toAction (hzero t).choose
                  (fun x hx ↦ hU x ((hzero t).choose_spec.choose hx)) t) :=
            EquivGaloisHom.hom_ext H G (mul_one 1).symm rfl
          rw [hfac, op_comp, F.obj.map_comp, map_zero]
          change F.obj.map _ (F.obj.map _ s) = 0
          rw [(hzero t).choose_spec.choose_spec, map_zero]
      · intro φ
        let _ : Fintype T.unop.toAction.obj.V := Fintype.ofFinite _
        have hrep : ∀ t : T.unop.toAction.obj.V,
            ∃ (Ut : OpenNormalSubgroup G) (st : F.obj.obj (op ⟨galoisCosetObj G Ut⟩)),
              φ.1 t = stalkMk H G Λ Ut st := fun t ↦
          exists_stalkMk H G Λ (φ.1 t)
        let V₀ : OpenNormalSubgroup G := openNormalInf G fun o : Option T.unop.toAction.obj.V ↦
          match o with | none => U | some t => (hrep t).choose
        have hV₀U : V₀ ≤ U := openNormalInf_le G _ none
        have hV₀t : ∀ t, V₀ ≤ (hrep t).choose := fun t ↦ openNormalInf_le G _ (some t)
        let s₀ : ∀ t : T.unop.toAction.obj.V, F.obj.obj (op ⟨galoisCosetObj G V₀⟩) := fun t ↦
          F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V₀⟩)
            (T₂ := ⟨galoisCosetObj G (hrep t).choose⟩)
            (galoisCosetProj G (hV₀t t))).op (hrep t).choose_spec.choose
        have hs₀_mk : ∀ t, stalkMk H G Λ V₀ (s₀ t) = φ.1 t := fun t ↦
          (stalkMk_proj H G Λ (hV₀t t) _).trans (hrep t).choose_spec.choose_spec.symm
        let _ : Fintype (G ⧸ V₀.toSubgroup) := Fintype.ofFinite _
        have hstab : ∀ p : T.unop.toAction.obj.V × (G ⧸ V₀.toSubgroup),
            ∃ (Wp : OpenNormalSubgroup G) (hWp : Wp ≤ V₀),
              F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Wp⟩)
                (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetProj G hWp)).op
                (s₀ (p.2.out • p.1)) =
              F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G Wp⟩)
                (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetProj G hWp)).op
                (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V₀⟩)
                  (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetRightMul G V₀ p.2.out)).op
                  (s₀ p.1)) := by
          intro p
          have h1 : stalkMk H G Λ V₀ (s₀ (p.2.out • p.1)) =
              stalkMk H G Λ V₀ (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V₀⟩)
                (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetRightMul G V₀ p.2.out)).op (s₀ p.1)) := by
            rw [hs₀_mk, φ.2 p.2.out p.1, ← hs₀_mk]
            change stalkMk H G Λ V₀
              (F.obj.map (equivGaloisRightMul H G V₀ (1 : H)⁻¹ p.2.out).op (s₀ p.1)) = _
            have hid : equivGaloisRightMul H G V₀ (1 : H)⁻¹ p.2.out =
                ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V₀⟩) (T₂ := ⟨galoisCosetObj G V₀⟩)
                  (galoisCosetRightMul G V₀ p.2.out) :=
              EquivGaloisHom.hom_ext H G inv_one rfl
            rw [hid]
          rw [stalkMk_eq_iff] at h1
          obtain ⟨Wp, h₁, _, heq⟩ := h1
          exact ⟨Wp, h₁, heq⟩
        let V : OpenNormalSubgroup G :=
          openNormalInf G fun o : Option (T.unop.toAction.obj.V × (G ⧸ V₀.toSubgroup)) ↦
            match o with | none => V₀ | some p => (hstab p).choose
        have hVV₀ : V ≤ V₀ := openNormalInf_le G _ none
        have hVU : V ≤ U := hVV₀.trans hV₀U
        have hV : Action.trivialOnSet FintypeCat.{u} V.toOpenSubgroup T.unop.toAction.obj :=
          fun g hg ↦ hU g (hVU hg)
        let σ : T.unop.toAction.obj.V → F.obj.obj (op ⟨galoisCosetObj G V⟩) := fun t ↦
          F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩)
            (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetProj G hVV₀)).op (s₀ t)
        have hσ_mk : ∀ t, stalkMk H G Λ V (σ t) = φ.1 t := fun t ↦
          (stalkMk_proj H G Λ hVV₀ (s₀ t)).trans (hs₀_mk t)
        have hσ_eqv : ∀ (g : G) (t : T.unop.toAction.obj.V),
            F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩)
              (T₂ := ⟨galoisCosetObj G V⟩) (galoisCosetRightMul G V g)).op (σ t) =
              σ (g • t) := by
          intro g t
          let q : G ⧸ V₀.toSubgroup := (g : G ⧸ V₀.toSubgroup)
          have hu : q.out⁻¹ * g ∈ V₀.toSubgroup := by
            rw [← QuotientGroup.eq]
            exact QuotientGroup.out_eq' q
          have hgt : g • t = q.out • t := by
            have htriv : (q.out⁻¹ * g) • t = t :=
              ConcreteCategory.congr_hom (congrArg End.asHom (hU _ (hV₀U hu))) t
            calc g • t = (q.out * (q.out⁻¹ * g)) • t := by rw [mul_inv_cancel_left]
              _ = q.out • ((q.out⁻¹ * g) • t) := mul_smul _ _ _
              _ = q.out • t := by rw [htriv]
          rw [hgt]
          have hVW : V ≤ (hstab (t, q)).choose := openNormalInf_le G _ (some (t, q))
          have hWV₀ : (hstab (t, q)).choose ≤ V₀ := (hstab (t, q)).choose_spec.choose
          have h1 := congrArg (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩)
              (T₂ := ⟨galoisCosetObj G (hstab (t, q)).choose⟩)
              (galoisCosetProj G hVW)).op) (hstab (t, q)).choose_spec.choose_spec
          have hproj_comp : ∀ (s : F.obj.obj (op ⟨galoisCosetObj G V₀⟩)),
              F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩)
                (T₂ := ⟨galoisCosetObj G (hstab (t, q)).choose⟩) (galoisCosetProj G hVW)).op
                (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G (hstab (t, q)).choose⟩)
                  (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetProj G hWV₀)).op s) =
              F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩)
                (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetProj G hVV₀)).op s := fun s ↦ by
            have hp : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩)
                  (T₂ := ⟨galoisCosetObj G (hstab (t, q)).choose⟩) (galoisCosetProj G hVW) ≫
                ofGaloisHom H G (T₁ := ⟨galoisCosetObj G (hstab (t, q)).choose⟩)
                  (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetProj G hWV₀) =
                ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩)
                  (T₂ := ⟨galoisCosetObj G V₀⟩) (galoisCosetProj G hVV₀) := by
              apply EquivGaloisHom.hom_ext H G (mul_one 1)
              apply ObjectProperty.hom_ext
              ext x; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x; rfl
            change (F.obj.map _ ≫ F.obj.map _) s = _
            rw [← F.obj.map_comp, ← op_comp, hp]
          rw [hproj_comp, hproj_comp] at h1
          have hr_eq : galoisCosetRightMul G V g ≫ galoisCosetProj G hVV₀ =
              galoisCosetProj G hVV₀ ≫ galoisCosetRightMul G V₀ q.out := by
            rw [galoisCosetRightMul_proj G hVV₀ g]
            congr 1
            have hmul : g = q.out * (q.out⁻¹ * g) := (mul_inv_cancel_left q.out g).symm
            rw [hmul, ← galoisCosetRightMul_mul G V₀ q.out (q.out⁻¹ * g),
              galoisCosetRightMul_mem G V₀ hu, Category.comp_id]
          have hr_eq' : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G V⟩)
                (galoisCosetRightMul G V g) ≫
              ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G V₀⟩)
                (galoisCosetProj G hVV₀) =
              ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G V₀⟩)
                (galoisCosetProj G hVV₀) ≫
              ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V₀⟩) (T₂ := ⟨galoisCosetObj G V₀⟩)
                (galoisCosetRightMul G V₀ q.out) :=
            EquivGaloisHom.hom_ext H G rfl hr_eq
          change (F.obj.map _ ≫ F.obj.map _) (s₀ t) = _
          rw [← F.obj.map_comp, ← op_comp, hr_eq', op_comp, F.obj.map_comp]
          exact h1.symm
        let P₀ : Presieve T.unop.toAction :=
          Presieve.ofArrows (fun _ : T.unop.toAction.obj.V ↦ galoisCosetObj G V)
            (fun t ↦ galoisOrbitHom G T.unop.toAction V hV t)
        have hP₀ : Sieve.generate P₀ ∈ galoisTopology G T.unop.toAction :=
          (mem_galoisTopology_iff G (Sieve.generate P₀)).mpr fun t ↦
            ⟨galoisCosetObj G V, galoisOrbitHom G T.unop.toAction V hV t,
              (1 : G ⧸ V.toSubgroup), Sieve.le_generate _ _ _ (Presieve.ofArrows.mk t),
              one_smul G t⟩
        let hidx : ∀ {Y : ContAction FintypeCat.{u} G} {f : Y ⟶ T.unop.toAction},
            P₀ f → ∃ t : T.unop.toAction.obj.V,
              HEq f (galoisOrbitHom G T.unop.toAction V hV t) := fun {Y f} hf ↦ by
          cases hf with | mk t => exact ⟨t, HEq.rfl⟩
        let hY : ∀ {Y : ContAction FintypeCat.{u} G} {f : Y ⟶ T.unop.toAction},
            P₀ f → galoisCosetObj G V = Y := fun {Y f} hf ↦ by
          cases hf; rfl
        let xFam : Presieve.FamilyOfElements
            ((forgetEquivGalois H G).op ⋙ F.obj ⋙ forget (ModuleCat.{u} Λ)) P₀ :=
          fun Y f hf ↦ cast (congrArg (fun X ↦ (F.obj.obj (op ⟨X⟩) : Type u)) (hY hf))
            (σ (hidx hf).choose)
        have hxFam_val : ∀ (t : T.unop.toAction.obj.V)
            (hf : P₀ (galoisOrbitHom G T.unop.toAction V hV t)),
            xFam (galoisOrbitHom G T.unop.toAction V hV t) hf = σ t := by
          intro t hf
          dsimp only [xFam]
          have ht : (hidx hf).choose = t := by
            have h1 := congrArg (fun k : galoisCosetObj G V ⟶ T.unop.toAction ↦
              k.hom.hom (1 : G ⧸ V.toSubgroup)) (eq_of_heq (hidx hf).choose_spec)
            exact (one_smul G (hidx hf).choose).symm.trans (h1.symm.trans (one_smul G t))
          rw [ht]; rfl
        have hxFam_comp : xFam.Compatible := by
          intro Y₁ Y₂ Z a₁ a₂ f₁ f₂ hf₁ hf₂ heq
          cases hf₁ with | mk t₁ =>
          cases hf₂ with | mk t₂ =>
          rw [hxFam_val t₁ (Presieve.ofArrows.mk t₁), hxFam_val t₂ (Presieve.ofArrows.mk t₂)]
          obtain ⟨WZ, hWZ⟩ := exists_openSubgroup_trivialOnSet G Z
          obtain ⟨UZ, hUZ_le⟩ := exists_openNormalSubgroup_le G WZ
          let K := openNormalInf G ![V, UZ]
          have hKV : K ≤ V := openNormalInf_le G ![V, UZ] 0
          have hKZ : Action.trivialOnSet FintypeCat.{u} K.toOpenSubgroup Z.obj :=
            fun g hg ↦ hWZ g (hUZ_le (openNormalInf_le G ![V, UZ] 1 hg))
          let RZ : Sieve Z :=
            Sieve.generate (Presieve.ofArrows (fun _ : Z.obj.V ↦ galoisCosetObj G K)
              (fun z ↦ galoisOrbitHom G Z K hKZ z))
          have hRZ : RZ ∈ galoisTopology G Z :=
            (mem_galoisTopology_iff G RZ).mpr fun z ↦
              ⟨galoisCosetObj G K, galoisOrbitHom G Z K hKZ z, (1 : G ⧸ K.toSubgroup),
                Sieve.le_generate _ _ _ (Presieve.ofArrows.mk z), one_smul G z⟩
          refine (hF RZ hRZ).isSeparatedFor.ext fun W β hβ ↦ ?_
          obtain ⟨_, α, _, hmem, hβEq⟩ := hβ
          cases hmem with
          | mk z =>
          subst hβEq
          suffices hsuff : F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G K⟩)
              (T₂ := ⟨galoisCosetObj G V⟩) (galoisOrbitHom G Z K hKZ z ≫ a₁)).op (σ t₁) =
            F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G K⟩)
              (T₂ := ⟨galoisCosetObj G V⟩) (galoisOrbitHom G Z K hKZ z ≫ a₂)).op (σ t₂) by
            change F.obj.map (ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := ⟨Z⟩)
              (α ≫ galoisOrbitHom G Z K hKZ z)).op
              (F.obj.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := ⟨galoisCosetObj G V⟩) a₁).op (σ t₁)) =
              F.obj.map (ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := ⟨Z⟩)
                (α ≫ galoisOrbitHom G Z K hKZ z)).op
                (F.obj.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := ⟨galoisCosetObj G V⟩) a₂).op (σ t₂))
            have h1 : ∀ (a : Z ⟶ galoisCosetObj G V) (s : F.obj.obj (op ⟨galoisCosetObj G V⟩)),
                F.obj.map (ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := ⟨Z⟩)
                  (α ≫ galoisOrbitHom G Z K hKZ z)).op
                  (F.obj.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := ⟨galoisCosetObj G V⟩) a).op s) =
                F.obj.map (ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := ⟨galoisCosetObj G K⟩) α).op
                  (F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G K⟩)
                    (T₂ := ⟨galoisCosetObj G V⟩) (galoisOrbitHom G Z K hKZ z ≫ a)).op s) := by
              intro a s
              change (F.obj.map _ ≫ F.obj.map _) s = (F.obj.map _ ≫ F.obj.map _) s
              rw [← F.obj.map_comp, ← F.obj.map_comp]
              exact congrArg (fun k : ⟨W⟩ ⟶ ⟨galoisCosetObj G V⟩ ↦ F.obj.map k.op s)
                (EquivGaloisHom.hom_ext H G rfl (Category.assoc _ _ _))
            rw [h1 a₁ (σ t₁), h1 a₂ (σ t₂), hsuff]
          obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective (a₁.hom.hom z)
          obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective (a₂.hom.hom z)
          have hfac₁ : galoisOrbitHom G Z K hKZ z ≫ a₁ =
              galoisCosetProj G hKV ≫ galoisCosetRightMul G V g₁ := by
            apply ObjectProperty.hom_ext
            ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
            have hcom : a₁.hom.hom (x • z) = x • a₁.hom.hom z :=
              ConcreteCategory.congr_hom (a₁.hom.comm x) z
            change a₁.hom.hom (x • z) = ((x * g₁ : G) : G ⧸ V.toSubgroup)
            rw [hcom, ← hg₁]
            rfl
          have hfac₂ : galoisOrbitHom G Z K hKZ z ≫ a₂ =
              galoisCosetProj G hKV ≫ galoisCosetRightMul G V g₂ := by
            apply ObjectProperty.hom_ext
            ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
            have hcom : a₂.hom.hom (x • z) = x • a₂.hom.hom z :=
              ConcreteCategory.congr_hom (a₂.hom.comm x) z
            change a₂.hom.hom (x • z) = ((x * g₂ : G) : G ⧸ V.toSubgroup)
            rw [hcom, ← hg₂]
            rfl
          have hgt_eq : g₁ • t₁ = g₂ • t₂ := by
            have hcomp := congrArg (fun k : Z ⟶ T.unop.toAction ↦ k.hom.hom z) heq
            change (galoisOrbitHom G T.unop.toAction V hV t₁).hom.hom (a₁.hom.hom z) =
              (galoisOrbitHom G T.unop.toAction V hV t₂).hom.hom (a₂.hom.hom z) at hcomp
            rw [← hg₁, ← hg₂] at hcomp
            exact hcomp
          rw [hfac₁, hfac₂]
          have hsplit : ∀ (g : G) (t : T.unop.toAction.obj.V),
              F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G K⟩)
                (T₂ := ⟨galoisCosetObj G V⟩)
                (galoisCosetProj G hKV ≫ galoisCosetRightMul G V g)).op (σ t) =
              F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G K⟩)
                (T₂ := ⟨galoisCosetObj G V⟩) (galoisCosetProj G hKV)).op (σ (g • t)) := by
            intro g t
            have hsp : ofGaloisHom H G (T₁ := ⟨galoisCosetObj G K⟩) (T₂ := ⟨galoisCosetObj G V⟩)
                  (galoisCosetProj G hKV ≫ galoisCosetRightMul G V g) =
                ofGaloisHom H G (T₁ := ⟨galoisCosetObj G K⟩) (T₂ := ⟨galoisCosetObj G V⟩)
                  (galoisCosetProj G hKV) ≫
                ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := ⟨galoisCosetObj G V⟩)
                  (galoisCosetRightMul G V g) :=
              EquivGaloisHom.hom_ext H G (mul_one 1).symm rfl
            rw [hsp, op_comp, F.obj.map_comp]
            change F.obj.map _ (F.obj.map _ (σ t)) = _
            rw [hσ_eqv g t]
          rw [hsplit g₁ t₁, hsplit g₂ t₂, hgt_eq]
        obtain ⟨s, hs_glue, _⟩ := hF.isSheafFor P₀ hP₀ xFam hxFam_comp
        let s' : F.obj.obj T := s
        refine ⟨s', Subtype.ext (funext fun t ↦ ?_)⟩
        have hEqU := hEval F T.unop s' t (getU T.unop).1 V (getU T.unop).2 hV
        have hglue_t : F.obj.map (ofGaloisHom H G (T₁ := ⟨galoisCosetObj G V⟩) (T₂ := T.unop)
            (galoisOrbitHom G T.unop.toAction V hV t)).op s' = σ t :=
          (hs_glue _ (Presieve.ofArrows.mk t)).trans (hxFam_val t (Presieve.ofArrows.mk t))
        exact hEqU.trans ((congrArg (stalkMk H G Λ V) hglue_t).trans (hσ_mk t))
    have : IsIso ((sheafToPresheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)).map (toSec F)) :=
      NatIso.isIso_of_isIso_app (toSec F).hom
    exact isIso_of_reflects_iso (toSec F)
      (sheafToPresheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
  refine (NatIso.ofComponents (fun F ↦ asIso (toSec F)) fun {F₁ F₂} α ↦ ?_).symm
  refine Sheaf.hom_ext (NatTrans.ext (funext fun T ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    Subtype.ext (funext fun t ↦ ?_))))
  let m := ofGaloisHom H G (T₁ := ⟨galoisCosetObj G (getU T.unop).1⟩) (T₂ := T.unop)
    (galoisOrbitHom G T.unop.toAction (getU T.unop).1 (getU T.unop).2 t)
  have hL : stalkMk H G Λ (getU T.unop).1 (F₂.obj.map m.op (α.hom.app T s)) =
      stalkMk H G Λ (getU T.unop).1 (α.hom.app _ (F₁.obj.map m.op s)) :=
    congrArg (stalkMk H G Λ (getU T.unop).1)
      (ConcreteCategory.congr_hom (α.hom.naturality m.op).symm s)
  have hR : ((equivGaloisSheafToDiscrete H G Λ).map α).toLinearMap
      (stalkMk H G Λ (getU T.unop).1 (F₁.obj.map m.op s)) =
      stalkMk H G Λ (getU T.unop).1 (α.hom.app _ (F₁.obj.map m.op s)) :=
    stalkLift_mk H G Λ (F := F₁)
      (fun U s ↦ stalkMk H G Λ U (α.hom.app (op ⟨galoisCosetObj G U⟩) s))
      (equivGaloisSheafToDiscrete_map_wd H G Λ α) (getU T.unop).1 (F₁.obj.map m.op s)
  exact hL.trans hR.symm

/-- **Equivariant Galois Sheaf Equivalence Theorem** (`\label{thm:sct-egs-equiv}`):
`Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ) ≌ DiscreteRep.{u, u, u} Λ (H × G)`. -/
def equivGaloisSheafEquivDiscreteRep [TopologicalSpace H] [DiscreteTopology H]
    [T2Space G] [TotallyDisconnectedSpace G] [TopologicalSpace Λ] [DiscreteTopology Λ] :
    Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ) ≌ DiscreteRep.{u, u, u} Λ (H × G) :=
  CategoryTheory.Equivalence.mk (equivGaloisSheafToDiscrete H G Λ)
    (discreteToEquivGaloisSheaf H G Λ) (discreteToEquivGaloisCounitIso H G Λ).symm
    (discreteToEquivGaloisUnitIso H G Λ).symm

end StalkEquivalence

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf

