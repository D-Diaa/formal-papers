/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf

/-!
# Monoidal Structure, Pullbacks, and Non-Equivariant Galois Sheaves

This module equips the discrete-representation-to-equivariant-Galois-sheaf functor
`discreteToEquivGaloisSheaf` (constructed in `EquivGaloisSheaf`) with its canonical fiber
isomorphism at `equivGaloisPoint`, its strong monoidal unit and tensor isomorphisms on
`Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)`, pullback compatibility for left and right
group homomorphisms (`restrictEquivGaloisLeft`, `restrictEquivGaloisRight`, `forgetEquivGalois`),
and the specialization to the non-equivariant profinite Galois site `(ContAction FintypeCat G,
galoisTopology G)`.

## Main Definitions & Theorems

- `equivGaloisPointFiberIso`: canonical isomorphism between the fiber at `equivGaloisPoint H G`
  of `discreteToEquivGaloisSheaf H G Λ M` and `ModuleCat.of Λ M.V`.
- `discreteTrivialRep`, `discreteTensor`: unit and diagonal tensor product of discrete
  `(H × G)`-modules over `Λ`.
- `discreteToEquivGaloisSheafUnitIso`, `discreteToEquivGaloisSheafTensorIso`: canonical
  unit and tensor isomorphisms for `discreteToEquivGaloisSheaf`.
- `discreteRepPullbackLeft`, `restrictEquivGaloisLeftDiscreteIso`,
  `restrictEquivGaloisLeftDiscreteAbIso`: pullback functoriality in discrete group homomorphisms
  `φ : H₁ →* H₂`.
- `discreteRepPullbackRight`, `restrictEquivGaloisRightDiscreteHom`,
  `restrictEquivGaloisRightDiscreteAbHom`: restriction functoriality in continuous profinite
  homomorphisms `resG : G₂ →ₜ* G₁`.
- `discreteToGaloisSheaf`, `discreteToGaloisAbSheaf`, `galoisSheafEquivDiscreteRep`,
  `forgetEquivGaloisDiscreteIso`: non-equivariant Galois-sheaf equivalence
  `Sheaf (galoisTopology G) (ModuleCat.{u} Λ) ≌ DiscreteRep.{u, u, u} Λ G`.

## References

- SGA 4, Exposé III & IV (points of sites, monoidal tensor product of sheaves).
- J. S. Milne, *Étale Cohomology*, Ch. II, §1.
-/

public noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory TensorProduct TauCeti FintypeCatDiscrete
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisMonoidal

universe u

private def sheafIsoOfNatIso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {A : Type*} [Category* A] {F₁ F₂ : Sheaf J A} (e : F₁.obj ≅ F₂.obj) : F₁ ≅ F₂ where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := Sheaf.hom_ext e.hom_inv_id
  inv_hom_id := Sheaf.hom_ext e.inv_hom_id

/-! ### 1. Canonical Fiber Isomorphism at `equivGaloisPoint` -/

section FiberIso

variable (H G : Type u) [Group H] [TopologicalSpace H]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]

/-- Orbit section `g U ↦ (1, g) • m` over `G ⧸ U` for an element `m : M.V` stabilized by `U`
(`\label{def:sct-egm-fiber}`). -/
@[expose] def orbitSection [CompactSpace G] {M : DiscreteRep.{u, u, u} Λ (H × G)}
    (U : OpenNormalSubgroup G) (m : M.V)
    (hU : ∀ g ∈ U.toSubgroup, ((1 : H), g) • m = m) :
    EquivGaloisSections H G Λ M ⟨galoisCosetObj G U⟩ :=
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

/-- Forward map `(equivGaloisPoint H G).sheafFiber.obj (F_M) ⟶ ModuleCat.of Λ M.V` sending a germ
`φ` at `(T, (h, t))` to `(h⁻¹, 1) • φ t` (`\label{def:sct-egm-fiber}`). -/
def equivGaloisPointFiberHom (M : DiscreteRep.{u, u, u} Λ (H × G)) :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).obj
      ((discreteToEquivGaloisSheaf H G Λ).obj M) ⟶ ModuleCat.of Λ M.V :=
  (equivGaloisPoint H G).presheafFiberDesc
    (P := ((discreteToEquivGaloisSheaf H G Λ).obj M).obj)
    (T := ModuleCat.of Λ M.V)
    (fun T x ↦ ModuleCat.ofHom
      { toFun := fun φ ↦ (x.1⁻¹, (1 : G)) • (φ : EquivGaloisSections H G Λ M T).1 x.2
        map_add' := fun φ₁ φ₂ ↦ smul_add _ _ _
        map_smul' := fun c φ ↦ smul_comm (x.1⁻¹, (1 : G)) c _ })
    fun {T₁ T₂} f x ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ by
      change (x.1⁻¹, (1 : G)) • ((f.groupElem⁻¹, (1 : G)) • φ.1 (f.hom.hom.hom x.2)) =
        ((f.groupElem * x.1)⁻¹, (1 : G)) • φ.1 (f.hom.hom.hom x.2)
      rw [← mul_smul]
      congr 1
      exact Prod.ext (mul_inv_rev f.groupElem x.1).symm (mul_one 1))

lemma toPresheafFiber_equivGaloisPointFiberHom (M : DiscreteRep.{u, u, u} Λ (H × G))
    (T : EquivGaloisSite H G) (x : (equivGaloisPoint H G).fiber.obj T)
    (φ : EquivGaloisSections H G Λ M T) :
    (equivGaloisPointFiberHom H G Λ M).hom
      (((equivGaloisPoint H G).toPresheafFiber T x
        ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom φ) =
      (x.1⁻¹, (1 : G)) • φ.1 x.2 :=
  ConcreteCategory.congr_hom
    ((equivGaloisPoint H G).toPresheafFiber_presheafFiberDesc
      (P := ((discreteToEquivGaloisSheaf H G Λ).obj M).obj)
      (T := ModuleCat.of Λ M.V)
      (fun T x ↦ ModuleCat.ofHom
        { toFun := fun φ ↦ (x.1⁻¹, (1 : G)) • (φ : EquivGaloisSections H G Λ M T).1 x.2
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun _ _ ↦ smul_comm (x.1⁻¹, (1 : G)) _ _ })
      _ T x) φ

private lemma toPresheafFiber_orbitSection_eq [CompactSpace G]
    (M : DiscreteRep.{u, u, u} Λ (H × G)) (m : M.V)
    (U₁ U₂ : OpenNormalSubgroup G)
    (hU₁ : ∀ g ∈ U₁.toSubgroup, ((1 : H), g) • m = m)
    (hU₂ : ∀ g ∈ U₂.toSubgroup, ((1 : H), g) • m = m) :
    ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G U₁⟩
      ((1 : H), ((1 : G ⧸ U₁.toSubgroup) : (galoisCosetObj G U₁).obj.V))
      ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom (orbitSection H G Λ U₁ m hU₁) =
    ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G U₂⟩
      ((1 : H), ((1 : G ⧸ U₂.toSubgroup) : (galoisCosetObj G U₂).obj.V))
      ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom (orbitSection H G Λ U₂ m hU₂) := by
  let V := openNormalInf G ![U₁, U₂]
  have hV₁ : V ≤ U₁ := openNormalInf_le G ![U₁, U₂] 0
  have hV₂ : V ≤ U₂ := openNormalInf_le G ![U₁, U₂] 1
  have hVm : ∀ g ∈ V.toSubgroup, ((1 : H), g) • m = m := fun g hg ↦ hU₁ g (hV₁ hg)
  have hstep : ∀ (U : OpenNormalSubgroup G) (hVU : V ≤ U)
      (hU : ∀ g ∈ U.toSubgroup, ((1 : H), g) • m = m),
      ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G U⟩
        ((1 : H), ((1 : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V))
        ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom (orbitSection H G Λ U m hU) =
      ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G V⟩
        ((1 : H), ((1 : G ⧸ V.toSubgroup) : (galoisCosetObj G V).obj.V))
        ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom (orbitSection H G Λ V m hVm) := by
    intro U hVU hU
    let f : (⟨galoisCosetObj G V⟩ : EquivGaloisSite H G) ⟶ ⟨galoisCosetObj G U⟩ :=
      ofGaloisHom H G (galoisCosetProj G hVU)
    have hfx : (equivGaloisPoint H G).fiber.map f
        ((1 : H), ((1 : G ⧸ V.toSubgroup) : (galoisCosetObj G V).obj.V)) =
        ((1 : H), ((1 : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V)) :=
      Prod.ext (one_mul 1) rfl
    have hw := ConcreteCategory.congr_hom ((equivGaloisPoint H G).toPresheafFiber_w f
      ((1 : H), ((1 : G ⧸ V.toSubgroup) : (galoisCosetObj G V).obj.V))
      ((discreteToEquivGaloisSheaf H G Λ).obj M).obj) (orbitSection H G Λ U m hU)
    have hw' := hw.trans (congrArg (fun p ↦
      ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G U⟩ p
        ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom (orbitSection H G Λ U m hU)) hfx)
    have hsec : (((discreteToEquivGaloisSheaf H G Λ).obj M).obj.map f.op).hom
        (orbitSection H G Λ U m hU) = orbitSection H G Λ V m hVm := by
      refine Subtype.ext (funext fun q ↦ ?_)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change ((1 : H)⁻¹, (1 : G)) • (((1 : H), g) • m) = ((1 : H), g) • m
      rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul]
    exact hw'.symm.trans (congrArg _ hsec)
  exact (hstep U₁ hV₁ hU₁).trans (hstep U₂ hV₂ hU₂).symm

/-- Inverse map `ModuleCat.of Λ M.V ⟶ (equivGaloisPoint H G).sheafFiber.obj (F_M)` sending `m`
to the germ of its orbit section (`\label{def:sct-egm-fiber}`). -/
def equivGaloisPointFiberInv [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : DiscreteRep.{u, u, u} Λ (H × G)) :
    ModuleCat.of Λ M.V ⟶
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).obj
        ((discreteToEquivGaloisSheaf H G Λ).obj M) :=
  ModuleCat.ofHom
    { toFun := fun m ↦
        let U := (exists_openNormalSubgroup_stabilizer G M m).choose
        let hU := (exists_openNormalSubgroup_stabilizer G M m).choose_spec
        ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G U⟩
          ((1 : H), ((1 : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V))
          ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom (orbitSection H G Λ U m hU)
      map_add' := fun m₁ m₂ ↦ by
        let U₁ := (exists_openNormalSubgroup_stabilizer G M m₁).choose
        let hU₁ := (exists_openNormalSubgroup_stabilizer G M m₁).choose_spec
        let U₂ := (exists_openNormalSubgroup_stabilizer G M m₂).choose
        let hU₂ := (exists_openNormalSubgroup_stabilizer G M m₂).choose_spec
        let V := openNormalInf G ![U₁, U₂]
        have hV₁ : ∀ g ∈ V.toSubgroup, ((1 : H), g) • m₁ = m₁ :=
          fun g hg ↦ hU₁ g (openNormalInf_le G ![U₁, U₂] 0 hg)
        have hV₂ : ∀ g ∈ V.toSubgroup, ((1 : H), g) • m₂ = m₂ :=
          fun g hg ↦ hU₂ g (openNormalInf_le G ![U₁, U₂] 1 hg)
        have hV12 : ∀ g ∈ V.toSubgroup, ((1 : H), g) • (m₁ + m₂) = m₁ + m₂ := fun g hg ↦ by
          rw [smul_add, hV₁ g hg, hV₂ g hg]
        rw [toPresheafFiber_orbitSection_eq H G Λ M (m₁ + m₂) _ V _ hV12,
          toPresheafFiber_orbitSection_eq H G Λ M m₁ U₁ V hU₁ hV₁,
          toPresheafFiber_orbitSection_eq H G Λ M m₂ U₂ V hU₂ hV₂]
        let ι := ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G V⟩
          ((1 : H), ((1 : G ⧸ V.toSubgroup) : (galoisCosetObj G V).obj.V))
          ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom
        have hsec : orbitSection H G Λ V (m₁ + m₂) hV12 =
            orbitSection H G Λ V m₁ hV₁ + orbitSection H G Λ V m₂ hV₂ := by
          refine Subtype.ext (funext fun q ↦ ?_)
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          exact smul_add ((1 : H), g) m₁ m₂
        exact (congrArg ι hsec).trans (map_add ι _ _)
      map_smul' := fun c m ↦ by
        let U := (exists_openNormalSubgroup_stabilizer G M m).choose
        let hU := (exists_openNormalSubgroup_stabilizer G M m).choose_spec
        have hUc : ∀ g ∈ U.toSubgroup, ((1 : H), g) • (c • m) = c • m := fun g hg ↦ by
          rw [smul_comm, hU g hg]
        rw [toPresheafFiber_orbitSection_eq H G Λ M (c • m) _ U _ hUc, RingHom.id_apply]
        let ι := ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G U⟩
          ((1 : H), ((1 : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V))
          ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom
        have hsec : orbitSection H G Λ U (c • m) hUc = c • orbitSection H G Λ U m hU := by
          refine Subtype.ext (funext fun q ↦ ?_)
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          exact smul_comm ((1 : H), g) c m
        exact (congrArg ι hsec).trans (map_smul ι c _) }

/-- Canonical fiber isomorphism at `equivGaloisPoint H G`
(`(equivGaloisPoint H G).sheafFiber.obj (discreteToEquivGaloisSheaf H G Λ M) ≅ ModuleCat.of Λ M.V`)
(`\label{thm:sct-egm-fiber}`). -/
@[expose] def equivGaloisPointFiberIso [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : DiscreteRep.{u, u, u} Λ (H × G)) :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).obj
      ((discreteToEquivGaloisSheaf H G Λ).obj M) ≅ ModuleCat.of Λ M.V where
  hom := equivGaloisPointFiberHom H G Λ M
  inv := equivGaloisPointFiberInv H G Λ M
  hom_inv_id := by
    apply (equivGaloisPoint H G).presheafFiber_hom_ext
    intro T x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    have hL := toPresheafFiber_equivGaloisPointFiberHom H G Λ M T x φ
    change (equivGaloisPointFiberInv H G Λ M).hom
      ((equivGaloisPointFiberHom H G Λ M).hom
        (((equivGaloisPoint H G).toPresheafFiber T x
          ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom φ)) =
      ((equivGaloisPoint H G).toPresheafFiber T x
        ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom φ
    rw [hL]
    let m : M.V := (x.1⁻¹, (1 : G)) • (φ : EquivGaloisSections H G Λ M T).1 x.2
    obtain ⟨W0, hW0⟩ := exists_openSubgroup_trivialOnSet G T.toAction
    obtain ⟨UT, hUT_le⟩ := exists_openNormalSubgroup_le G W0
    obtain ⟨Um, hUm⟩ := exists_openNormalSubgroup_stabilizer G M m
    let V := openNormalInf G ![UT, Um]
    have hVT : Action.trivialOnSet FintypeCat.{u} V.toOpenSubgroup T.toAction.obj :=
      fun g hg ↦ hW0 g (hUT_le (openNormalInf_le G ![UT, Um] 0 hg))
    have hVm : ∀ g ∈ V.toSubgroup, ((1 : H), g) • m = m :=
      fun g hg ↦ hUm g (openNormalInf_le G ![UT, Um] 1 hg)
    have hInv : (equivGaloisPointFiberInv H G Λ M).hom m =
        ((equivGaloisPoint H G).toPresheafFiber ⟨galoisCosetObj G V⟩
          ((1 : H), ((1 : G ⧸ V.toSubgroup) : (galoisCosetObj G V).obj.V))
          ((discreteToEquivGaloisSheaf H G Λ).obj M).obj).hom (orbitSection H G Λ V m hVm) :=
      toPresheafFiber_orbitSection_eq H G Λ M m _ V _ hVm
    rw [hInv]
    let f : (⟨galoisCosetObj G V⟩ : EquivGaloisSite H G) ⟶ T :=
      ⟨x.1, galoisOrbitHom G T.toAction V hVT x.2⟩
    have hfx : (equivGaloisPoint H G).fiber.map f
        ((1 : H), ((1 : G ⧸ V.toSubgroup) : (galoisCosetObj G V).obj.V)) = x :=
      Prod.ext (mul_one x.1) (one_smul G x.2)
    have hw := ConcreteCategory.congr_hom ((equivGaloisPoint H G).toPresheafFiber_w f
      ((1 : H), ((1 : G ⧸ V.toSubgroup) : (galoisCosetObj G V).obj.V))
      ((discreteToEquivGaloisSheaf H G Λ).obj M).obj) φ
    rw [hfx, ConcreteCategory.comp_apply] at hw
    have hsec : orbitSection H G Λ V m hVm =
        (((discreteToEquivGaloisSheaf H G Λ).obj M).obj.map f.op).hom φ := by
      refine Subtype.ext (funext fun q ↦ ?_)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change ((1 : H), g) • ((x.1⁻¹, (1 : G)) • (φ : EquivGaloisSections H G Λ M T).1 x.2) =
        (x.1⁻¹, (1 : G)) • (φ : EquivGaloisSections H G Λ M T).1 (g • x.2)
      rw [(φ : EquivGaloisSections H G Λ M T).2 g x.2, ← mul_smul, ← mul_smul]
      congr 1
      exact Prod.ext ((one_mul _).trans (mul_one _).symm) ((mul_one _).trans (one_mul _).symm)
    exact (congrArg _ hsec).trans hw
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun m ↦ by
    change (equivGaloisPointFiberHom H G Λ M).hom ((equivGaloisPointFiberInv H G Λ M).hom m) = m
    let U := (exists_openNormalSubgroup_stabilizer G M m).choose
    let hU := (exists_openNormalSubgroup_stabilizer G M m).choose_spec
    have h := toPresheafFiber_equivGaloisPointFiberHom H G Λ M ⟨galoisCosetObj G U⟩
      ((1 : H), ((1 : G ⧸ U.toSubgroup) : (galoisCosetObj G U).obj.V))
      (orbitSection H G Λ U m hU)
    refine h.trans ?_
    change ((1 : H)⁻¹, (1 : G)) • (((1 : H), (1 : G)) • m) = m
    rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul, one_smul])

lemma equivGaloisPointFiberIso_naturality [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)} (α : M₁ ⟶ M₂) :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
        ((discreteToEquivGaloisSheaf H G Λ).map α) ≫
      (equivGaloisPointFiberIso H G Λ M₂).hom =
    (equivGaloisPointFiberIso H G Λ M₁).hom ≫ ModuleCat.ofHom α.toLinearMap := by
  apply (equivGaloisPoint H G).presheafFiber_hom_ext
  intro T x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  have hn := ConcreteCategory.congr_hom ((equivGaloisPoint H G).toPresheafFiber_naturality
    ((discreteToEquivGaloisSheaf H G Λ).map α).hom T x) φ
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  change (equivGaloisPointFiberHom H G Λ M₂).hom
      ((((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)).map
        ((discreteToEquivGaloisSheaf H G Λ).map α).hom).hom
        (((equivGaloisPoint H G).toPresheafFiber T x
          ((discreteToEquivGaloisSheaf H G Λ).obj M₁).obj).hom φ)) =
    α.toLinearMap ((equivGaloisPointFiberHom H G Λ M₁).hom
      (((equivGaloisPoint H G).toPresheafFiber T x
        ((discreteToEquivGaloisSheaf H G Λ).obj M₁).obj).hom φ))
  rw [hn]
  exact (toPresheafFiber_equivGaloisPointFiberHom H G Λ M₂ T x
    ((((discreteToEquivGaloisSheaf H G Λ).map α).hom.app (op T)).hom φ)).trans
    ((DiscreteRep.equivariant α (x.1⁻¹, (1 : G)) (φ.1 x.2)).symm.trans
      (congrArg α.toLinearMap (toPresheafFiber_equivGaloisPointFiberHom H G Λ M₁ T x φ).symm))

end FiberIso

/-! ### 2. Monoidal Unit and Tensor Product Isomorphisms -/

section MonoidalCompat

variable (H G : Type u) [Group H] [TopologicalSpace H]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]

/-- The trivial rank-`1` discrete representation of `H × G` over `Λ`
(`\label{def:sct-egm-tensor}`). -/
@[expose] def discreteTrivialRep [DiscreteTopology Λ] :
    DiscreteRep.{u, u, u} Λ (H × G) :=
  let dAct : DistribMulAction (H × G) Λ :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  { V := Λ
    distribMulAction := dAct
    smulCommClass := @SMulCommClass.mk (H × G) Λ Λ dAct.toSMul _ (fun _ _ _ ↦ rfl)
    continuousSMulRing := continuousSMul_of_discreteTopology
    continuousSMul := @ContinuousSMul.mk (H × G) Λ dAct.toSMul _ _ continuous_snd }

/-- Diagonal `H × G` action on `TensorProduct Λ M₁.V M₂.V` (`\label{def:sct-egm-tensor}`). -/
@[instance_reducible, expose] def discreteTensorDistribMulAction
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    DistribMulAction (H × G) (M₁.V ⊗[Λ] M₂.V) where
  smul p z := TensorProduct.map (M₁.ρ p) (M₂.ρ p) z
  one_smul z := by
    have h1 : M₁.ρ 1 = LinearMap.id := map_one M₁.ρ
    have h2 : M₂.ρ 1 = LinearMap.id := map_one M₂.ρ
    change TensorProduct.map (M₁.ρ 1) (M₂.ρ 1) z = z
    rw [h1, h2, TensorProduct.map_id, LinearMap.id_apply]
  mul_smul p q z := by
    have h1 : M₁.ρ (p * q) = M₁.ρ p ∘ₗ M₁.ρ q := map_mul M₁.ρ p q
    have h2 : M₂.ρ (p * q) = M₂.ρ p ∘ₗ M₂.ρ q := map_mul M₂.ρ p q
    change TensorProduct.map (M₁.ρ (p * q)) (M₂.ρ (p * q)) z =
      TensorProduct.map (M₁.ρ p) (M₂.ρ p) (TensorProduct.map (M₁.ρ q) (M₂.ρ q) z)
    rw [h1, h2, TensorProduct.map_comp, LinearMap.comp_apply]
  smul_zero p := map_zero _
  smul_add p z₁ z₂ := map_add _ z₁ z₂

/-- Diagonal tensor product of discrete `(H × G)`-modules over `Λ`
(`M₁ ⊗_Λ M₂` with discrete topology and diagonal action) (`\label{def:sct-egm-tensor}`). -/
@[expose] def discreteTensor [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) : DiscreteRep.{u, u, u} Λ (H × G) :=
  let dAct : DistribMulAction (H × G) (M₁.V ⊗[Λ] M₂.V) :=
    discreteTensorDistribMulAction H G Λ M₁ M₂
  let tTop : TopologicalSpace (M₁.V ⊗[Λ] M₂.V) := ⊥
  let tDisc : @DiscreteTopology (M₁.V ⊗[Λ] M₂.V) tTop := ⟨rfl⟩
  let tComm : @SMulCommClass (H × G) Λ (M₁.V ⊗[Λ] M₂.V) dAct.toSMul _ :=
    @SMulCommClass.mk (H × G) Λ (M₁.V ⊗[Λ] M₂.V) dAct.toSMul _ fun p c z ↦
      (TensorProduct.map (M₁.ρ p) (M₂.ρ p)).map_smul c z
  let tRing : @ContinuousSMul Λ (M₁.V ⊗[Λ] M₂.V) _ _ tTop := by
    let : TopologicalSpace (M₁.V ⊗[Λ] M₂.V) := tTop
    have : DiscreteTopology (M₁.V ⊗[Λ] M₂.V) := tDisc
    exact continuousSMul_of_discreteTopology
  have hStab : ∀ z : M₁.V ⊗[Λ] M₂.V,
      ∃ W : Set (H × G), IsOpen W ∧ (1 : H × G) ∈ W ∧
        ∀ w ∈ W, TensorProduct.map (M₁.ρ w) (M₂.ρ w) z = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have h1 : IsOpen {p : H × G | p • x = x} :=
        (isOpen_discrete {x}).preimage (continuous_id.smul continuous_const)
      have h2 : IsOpen {p : H × G | p • y = y} :=
        (isOpen_discrete {y}).preimage (continuous_id.smul continuous_const)
      refine ⟨{p : H × G | p • x = x} ∩ {p : H × G | p • y = y}, h1.inter h2,
        ⟨one_smul _ x, one_smul _ y⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
      rw [TensorProduct.map_tmul]
      exact congrArg₂ (· ⊗ₜ[Λ] ·) hw1 hw2
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨W₁, hW₁o, hW₁1, hW₁⟩ := ih₁
      obtain ⟨W₂, hW₂o, hW₂1, hW₂⟩ := ih₂
      refine ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hW₁1, hW₂1⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
      rw [map_add, hW₁ w hw1, hW₂ w hw2]
  have hCont : @ContinuousSMul (H × G) (M₁.V ⊗[Λ] M₂.V) dAct.toSMul _ tTop := by
    let : TopologicalSpace (M₁.V ⊗[Λ] M₂.V) := tTop
    have : DiscreteTopology (M₁.V ⊗[Λ] M₂.V) := tDisc
    refine @ContinuousSMul.mk (H × G) (M₁.V ⊗[Λ] M₂.V) dAct.toSMul _ tTop ?_
    rw [continuous_discrete_rng]
    intro target
    rw [isOpen_iff_mem_nhds]
    rintro ⟨p, z⟩ hpz
    obtain ⟨W, hWo, hW1, hWz⟩ := hStab z
    let S : Set (H × G) := {q : H × G | p⁻¹ * q ∈ W}
    have hSo : IsOpen S := hWo.preimage (continuous_const.mul continuous_id)
    have hpS : p ∈ S := by change p⁻¹ * p ∈ W; rw [inv_mul_cancel]; exact hW1
    refine Filter.mem_of_superset
      (IsOpen.mem_nhds (hSo.prod (isOpen_discrete {z})) ⟨hpS, rfl⟩) ?_
    rintro ⟨q, w⟩ ⟨hqS, hwz⟩
    have hwz' : w = z := Set.mem_singleton_iff.mp hwz
    subst hwz'
    change TensorProduct.map (M₁.ρ q) (M₂.ρ q) w = target
    have hq : q = p * (p⁻¹ * q) := by simp
    have hstep : TensorProduct.map (M₁.ρ q) (M₂.ρ q) w =
        TensorProduct.map (M₁.ρ p) (M₂.ρ p)
          (TensorProduct.map (M₁.ρ (p⁻¹ * q)) (M₂.ρ (p⁻¹ * q)) w) := by
      conv_lhs => rw [hq]
      exact dAct.mul_smul p (p⁻¹ * q) w
    rw [hstep, hWz (p⁻¹ * q) hqS]
    exact hpz
  { V := M₁.V ⊗[Λ] M₂.V
    topologicalSpace := tTop
    discreteTopology := tDisc
    distribMulAction := dAct
    smulCommClass := tComm
    continuousSMulRing := tRing
    continuousSMul := hCont }

/-- Underlying unit morphism
`𝟙_ ⟶ (discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ)`
(`\label{thm:sct-egm-monoidal}`). -/
@[expose] def discreteToEquivGaloisSheafUnitHom [DiscreteTopology Λ] :
    𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) ⟶
      (discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ) :=
  let Funit := (discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ)
  let ηPre : 𝟙_ ((EquivGaloisSite H G)ᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ Funit.obj :=
    { app := fun _ ↦ ModuleCat.ofHom
        { toFun := fun c ↦ ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
        Subtype.ext (funext fun _ ↦ rfl)) }
  Functor.LaxMonoidal.ε (presheafToSheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) ≫
    ((sheafificationAdjunction (equivGaloisTopology H G)
      (ModuleCat.{u} Λ)).homEquiv _ _).symm ηPre

/-- Fiber isomorphism at `discreteTrivialRep` typed directly into `𝟙_ (ModuleCat.{u} Λ)`. -/
@[expose] def equivGaloisPointTrivialFiberHom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology Λ] :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).obj
      ((discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ)) ⟶
      𝟙_ (ModuleCat.{u} Λ) :=
  (equivGaloisPointFiberIso H G Λ (discreteTrivialRep H G Λ)).hom

instance isIso_equivGaloisPointTrivialFiberHom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology Λ] :
    IsIso (equivGaloisPointTrivialFiberHom H G Λ) :=
  (equivGaloisPointFiberIso H G Λ (discreteTrivialRep H G Λ)).isIso_hom

/-- Stalk formula for `discreteToEquivGaloisSheafUnitHom` at `equivGaloisPoint H G`
(`\label{thm:sct-egm-monoidal}`). -/
theorem equivGaloisPoint_map_unitHom [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [DiscreteTopology Λ] :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
        (discreteToEquivGaloisSheafUnitHom H G Λ) ≫
      equivGaloisPointTrivialFiberHom H G Λ =
      Functor.OplaxMonoidal.η ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)) := by
  let Funit := (discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ)
  let ηPre : 𝟙_ ((EquivGaloisSite H G)ᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ Funit.obj :=
    { app := fun _ ↦ ModuleCat.ofHom
        { toFun := fun c ↦ ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
        Subtype.ext (funext fun _ ↦ rfl)) }
  let fUnit : ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).obj Funit ⟶
      𝟙_ (ModuleCat.{u} Λ) := (equivGaloisPointFiberIso H G Λ (discreteTrivialRep H G Λ)).hom
  have hUnit := NatTrans.IsMonoidal.unit
    (τ := ((equivGaloisPoint H G).presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom)
  rw [← cancel_epi (Functor.LaxMonoidal.ε
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ))),
    Functor.Monoidal.ε_η ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ))]
  have hLift_fib : ((equivGaloisPoint H G).presheafToSheafCompSheafFiberIso
        (ModuleCat.{u} Λ)).inv.app (𝟙_ _) ≫
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
        (((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).homEquiv
          (𝟙_ _) Funit).symm ηPre) =
      ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)).map ηPre := by
    change ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)).map
        (toSheafify (equivGaloisTopology H G) (𝟙_ _)) ≫
      ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)).map
        (sheafifyLift (equivGaloisTopology H G) ηPre Funit.2) = _
    rw [← Functor.map_comp, toSheafify_sheafifyLift]
  have h1 : Functor.LaxMonoidal.ε ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)) ≫
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
        (Functor.LaxMonoidal.ε (presheafToSheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))) =
      Functor.LaxMonoidal.ε ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)) ≫
        ((equivGaloisPoint H G).presheafToSheafCompSheafFiberIso
          (ModuleCat.{u} Λ)).inv.app (𝟙_ _) := by
    apply (cancel_mono (((equivGaloisPoint H G).presheafToSheafCompSheafFiberIso
      (ModuleCat.{u} Λ)).hom.app (𝟙_ _))).mp
    have hR : (Functor.LaxMonoidal.ε
          ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)) ≫
        ((equivGaloisPoint H G).presheafToSheafCompSheafFiberIso
          (ModuleCat.{u} Λ)).inv.app (𝟙_ _)) ≫
        ((equivGaloisPoint H G).presheafToSheafCompSheafFiberIso
          (ModuleCat.{u} Λ)).hom.app (𝟙_ _) =
      Functor.LaxMonoidal.ε ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)) := by
      rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact hUnit.trans hR.symm
  dsimp only [discreteToEquivGaloisSheafUnitHom]
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (Functor.LaxMonoidal.ε _), h1,
    Category.assoc,
    ← Category.assoc _ (((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map _),
    hLift_fib]
  let pt : EquivGaloisSite H G :=
    ⟨⟨Action.FintypeCat.ofMulAction G (FintypeCat.of PUnit.{u + 1}),
      Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ by ext ⟨⟩; rfl⟩⟩
  let x0 : (equivGaloisPoint H G).fiber.obj pt := ((1 : H), PUnit.unit)
  have hStep : Functor.LaxMonoidal.ε
        ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)) ≫
      ((equivGaloisPoint H G).presheafFiber (A := ModuleCat.{u} Λ)).map ηPre ≫ fUnit =
    (ηPre.app (op pt) ≫ (equivGaloisPoint H G).toPresheafFiber pt x0 Funit.obj) ≫ fUnit := by
    refine (congrArg (· ≫ _) ((equivGaloisPoint H G).toPresheafFiber_ε pt x0)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ fUnit) ((equivGaloisPoint H G).toPresheafFiber_naturality ηPre pt x0)
  refine hStep.trans ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact toPresheafFiber_equivGaloisPointFiberHom H G Λ (discreteTrivialRep H G Λ)
    pt x0 (ηPre.app (op pt) c)

instance isIso_discreteToEquivGaloisSheaf_unitHom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology Λ] :
    IsIso (discreteToEquivGaloisSheafUnitHom H G Λ) := by
  apply isIso_of_isIso_equivGaloisPoint H G Λ
  have hCompIso : IsIso
      (((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
        (discreteToEquivGaloisSheafUnitHom H G Λ) ≫ equivGaloisPointTrivialFiberHom H G Λ) := by
    rw [equivGaloisPoint_map_unitHom H G Λ]
    exact inferInstanceAs (IsIso (Functor.OplaxMonoidal.η
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ))))
  exact IsIso.of_isIso_comp_right
    (((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
      (discreteToEquivGaloisSheafUnitHom H G Λ)) (equivGaloisPointTrivialFiberHom H G Λ)

/-- Canonical unit isomorphism `𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) ≅
(discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ)`
(`\label{thm:sct-egm-monoidal}`). -/
@[expose] def discreteToEquivGaloisSheafUnitIso [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology Λ] :
    𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) ≅
      (discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ) :=
  asIso (discreteToEquivGaloisSheafUnitHom H G Λ)

@[simp]
theorem discreteToEquivGaloisSheaf_unitIso_hom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology Λ] :
    (discreteToEquivGaloisSheafUnitIso H G Λ).hom =
      discreteToEquivGaloisSheafUnitHom H G Λ := rfl

/-- Underlying tensor morphism `F₁ ⊗ F₂ ⟶ F_{M₁ ⊗ M₂}` (`\label{thm:sct-egm-monoidal}`). -/
@[expose] def discreteToEquivGaloisSheafTensorHom [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    (discreteToEquivGaloisSheaf H G Λ).obj M₁ ⊗ (discreteToEquivGaloisSheaf H G Λ).obj M₂ ⟶
      (discreteToEquivGaloisSheaf H G Λ).obj (discreteTensor H G Λ M₁ M₂) :=
  let M₁₂ := discreteTensor H G Λ M₁ M₂
  let F₁ := (discreteToEquivGaloisSheaf H G Λ).obj M₁
  let F₂ := (discreteToEquivGaloisSheaf H G Λ).obj M₂
  let F₁₂ := (discreteToEquivGaloisSheaf H G Λ).obj M₁₂
  let μPre : F₁.obj ⊗ F₂.obj ⟶ F₁₂.obj :=
    { app := fun T ↦ ModuleCat.MonoidalCategory.tensorLift
        (fun (φ₁ : EquivGaloisSections H G Λ M₁ T.unop)
             (φ₂ : EquivGaloisSections H G Λ M₂ T.unop) ↦
          (⟨fun t ↦ (φ₁.1 t ⊗ₜ[Λ] φ₂.1 t : M₁₂.V), fun g t ↦ by
            have h1 := φ₁.2 g t
            have h2 := φ₂.2 g t
            change (φ₁.1 (g • t) ⊗ₜ[Λ] φ₂.1 (g • t) : M₁₂.V) =
              TensorProduct.map (M₁.ρ ((1 : H), g)) (M₂.ρ ((1 : H), g)) (φ₁.1 t ⊗ₜ[Λ] φ₂.1 t)
            rw [h1, h2, TensorProduct.map_tmul]; rfl⟩ :
            EquivGaloisSections H G Λ M₁₂ T.unop))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.add_tmul _ _ _))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.smul_tmul' _ _ _))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.tmul_add _ _ _))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.tmul_smul _ _ _))
      naturality := fun T₂ T₁ f ↦ ModuleCat.MonoidalCategory.tensor_ext fun φ₁ φ₂ ↦
        Subtype.ext (funext fun t ↦ by
          change (((f.unop.groupElem⁻¹, (1 : G)) • φ₁.1 (f.unop.hom.hom.hom t)) ⊗ₜ[Λ]
              ((f.unop.groupElem⁻¹, (1 : G)) • φ₂.1 (f.unop.hom.hom.hom t)) : M₁₂.V) =
            TensorProduct.map (M₁.ρ (f.unop.groupElem⁻¹, (1 : G)))
              (M₂.ρ (f.unop.groupElem⁻¹, (1 : G)))
              (φ₁.1 (f.unop.hom.hom.hom t) ⊗ₜ[Λ] φ₂.1 (f.unop.hom.hom.hom t))
          rw [TensorProduct.map_tmul]; rfl) }
  have : IsIso
      ((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).counit.app F₁) :=
    isIso_of_reflects_iso _ (sheafToPresheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
  have : IsIso
      ((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).counit.app F₂) :=
    isIso_of_reflects_iso _ (sheafToPresheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
  (inv ((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).counit.app F₁) ⊗ₘ
    inv ((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).counit.app F₂)) ≫
  Functor.LaxMonoidal.μ (presheafToSheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
    F₁.obj F₂.obj ≫
  ((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).homEquiv _ _).symm μPre

/-- Fiber isomorphism at `discreteTensor` typed directly into `M₁ ⊗ M₂`. -/
@[expose] def equivGaloisPointTensorFiberHom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).obj
      ((discreteToEquivGaloisSheaf H G Λ).obj (discreteTensor H G Λ M₁ M₂)) ⟶
      ModuleCat.of Λ M₁.V ⊗ ModuleCat.of Λ M₂.V :=
  (equivGaloisPointFiberIso H G Λ (discreteTensor H G Λ M₁ M₂)).hom

instance isIso_equivGaloisPointTensorFiberHom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    IsIso (equivGaloisPointTensorFiberHom H G Λ M₁ M₂) :=
  (equivGaloisPointFiberIso H G Λ (discreteTensor H G Λ M₁ M₂)).isIso_hom

/-- Stalk formula for `discreteToEquivGaloisSheafTensorHom` at `equivGaloisPoint H G`
(`\label{thm:sct-egm-monoidal}`). -/
theorem equivGaloisPoint_map_tensorHom [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    Functor.LaxMonoidal.μ ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ))
        ((discreteToEquivGaloisSheaf H G Λ).obj M₁)
        ((discreteToEquivGaloisSheaf H G Λ).obj M₂) ≫
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
        (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₂ =
      (equivGaloisPointFiberIso H G Λ M₁).hom ⊗ₘ (equivGaloisPointFiberIso H G Λ M₂).hom := by
  let M₁₂ := discreteTensor H G Λ M₁ M₂
  let F₁ := (discreteToEquivGaloisSheaf H G Λ).obj M₁
  let F₂ := (discreteToEquivGaloisSheaf H G Λ).obj M₂
  let F₁₂ := (discreteToEquivGaloisSheaf H G Λ).obj M₁₂
  let μPre : F₁.obj ⊗ F₂.obj ⟶ F₁₂.obj :=
    { app := fun T ↦ ModuleCat.MonoidalCategory.tensorLift
        (fun (φ₁ : EquivGaloisSections H G Λ M₁ T.unop)
             (φ₂ : EquivGaloisSections H G Λ M₂ T.unop) ↦
          (⟨fun t ↦ (φ₁.1 t ⊗ₜ[Λ] φ₂.1 t : M₁₂.V), fun g t ↦ by
            have h1 := φ₁.2 g t
            have h2 := φ₂.2 g t
            change (φ₁.1 (g • t) ⊗ₜ[Λ] φ₂.1 (g • t) : M₁₂.V) =
              TensorProduct.map (M₁.ρ ((1 : H), g)) (M₂.ρ ((1 : H), g)) (φ₁.1 t ⊗ₜ[Λ] φ₂.1 t)
            rw [h1, h2, TensorProduct.map_tmul]; rfl⟩ :
            EquivGaloisSections H G Λ M₁₂ T.unop))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.add_tmul _ _ _))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.smul_tmul' _ _ _))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.tmul_add _ _ _))
        (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.tmul_smul _ _ _))
      naturality := fun T₂ T₁ f ↦ ModuleCat.MonoidalCategory.tensor_ext fun φ₁ φ₂ ↦
        Subtype.ext (funext fun t ↦ by
          change (((f.unop.groupElem⁻¹, (1 : G)) • φ₁.1 (f.unop.hom.hom.hom t)) ⊗ₜ[Λ]
              ((f.unop.groupElem⁻¹, (1 : G)) • φ₂.1 (f.unop.hom.hom.hom t)) : M₁₂.V) =
            TensorProduct.map (M₁.ρ (f.unop.groupElem⁻¹, (1 : G)))
              (M₂.ρ (f.unop.groupElem⁻¹, (1 : G)))
              (φ₁.1 (f.unop.hom.hom.hom t) ⊗ₜ[Λ] φ₂.1 (f.unop.hom.hom.hom t))
          rw [TensorProduct.map_tmul]; rfl) }
  let Φ := equivGaloisPoint H G
  let fTen : (Φ.sheafFiber (A := ModuleCat.{u} Λ)).obj F₁₂ ⟶
      ModuleCat.of Λ M₁.V ⊗ ModuleCat.of Λ M₂.V := (equivGaloisPointFiberIso H G Λ M₁₂).hom
  have hTen := NatTrans.IsMonoidal.tensor
    (τ := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom) F₁.obj F₂.obj
  have hCounit : ∀ F : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ),
      (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
        (inv ((sheafificationAdjunction (equivGaloisTopology H G)
          (ModuleCat.{u} Λ)).counit.app F)) =
        (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app F.obj := fun F ↦ by
    have hIsoC : IsIso
        ((sheafificationAdjunction (equivGaloisTopology H G)
          (ModuleCat.{u} Λ)).counit.app F) :=
      isIso_of_reflects_iso _ (sheafToPresheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
    apply (cancel_mono ((Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
      ((sheafificationAdjunction (equivGaloisTopology H G)
        (ModuleCat.{u} Λ)).counit.app F))).mp
    have hl : (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
          (inv ((sheafificationAdjunction (equivGaloisTopology H G)
            (ModuleCat.{u} Λ)).counit.app F)) ≫
        (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
          ((sheafificationAdjunction (equivGaloisTopology H G)
            (ModuleCat.{u} Λ)).counit.app F) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id,
        CategoryTheory.Functor.map_id]
    have hr : (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app F.obj ≫
        (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
          ((sheafificationAdjunction (equivGaloisTopology H G)
            (ModuleCat.{u} Λ)).counit.app F) = 𝟙 _ := by
      have htri := (sheafificationAdjunction (equivGaloisTopology H G)
        (ModuleCat.{u} Λ)).right_triangle_components F
      have hmap := congrArg (Φ.presheafFiber (A := ModuleCat.{u} Λ)).map htri
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hmap
      exact hmap
    exact hl.trans hr.symm
  have hLift_fib : (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app
        (F₁.obj ⊗ F₂.obj) ≫
      (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
        (((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).homEquiv
          (F₁.obj ⊗ F₂.obj) F₁₂).symm μPre) =
      (Φ.presheafFiber (A := ModuleCat.{u} Λ)).map μPre := by
    change (Φ.presheafFiber (A := ModuleCat.{u} Λ)).map
        (toSheafify (equivGaloisTopology H G) (F₁.obj ⊗ F₂.obj)) ≫
      (Φ.presheafFiber (A := ModuleCat.{u} Λ)).map
        (sheafifyLift (equivGaloisTopology H G) μPre F₁₂.2) = _
    rw [← CategoryTheory.Functor.map_comp, toSheafify_sheafifyLift]
  have hMu : (Functor.LaxMonoidal.μ (Φ.sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂ ≫
      (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
        (inv ((sheafificationAdjunction (equivGaloisTopology H G)
          (ModuleCat.{u} Λ)).counit.app F₁) ⊗ₘ
          inv ((sheafificationAdjunction (equivGaloisTopology H G)
            (ModuleCat.{u} Λ)).counit.app F₂))) ≫
      (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
        (Functor.LaxMonoidal.μ (presheafToSheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
          F₁.obj F₂.obj) =
      Functor.LaxMonoidal.μ (Φ.presheafFiber (A := ModuleCat.{u} Λ)) F₁.obj F₂.obj ≫
        (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app (F₁.obj ⊗ F₂.obj) := by
    apply (cancel_mono ((Φ.presheafToSheafCompSheafFiberIso
      (ModuleCat.{u} Λ)).hom.app (F₁.obj ⊗ F₂.obj))).mp
    have hnat := (Functor.LaxMonoidal.μ_natural (Φ.sheafFiber (A := ModuleCat.{u} Λ))
      (inv ((sheafificationAdjunction (equivGaloisTopology H G)
        (ModuleCat.{u} Λ)).counit.app F₁))
      (inv ((sheafificationAdjunction (equivGaloisTopology H G)
        (ModuleCat.{u} Λ)).counit.app F₂))).symm
    have hstep1 : Functor.LaxMonoidal.μ (Φ.sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂ ≫
        (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
          (inv ((sheafificationAdjunction (equivGaloisTopology H G)
            (ModuleCat.{u} Λ)).counit.app F₁) ⊗ₘ
            inv ((sheafificationAdjunction (equivGaloisTopology H G)
              (ModuleCat.{u} Λ)).counit.app F₂)) =
        ((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app F₁.obj ⊗ₘ
          (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app F₂.obj) ≫
        Functor.LaxMonoidal.μ (Φ.sheafFiber (A := ModuleCat.{u} Λ)) _ _ :=
      hnat.trans (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (hCounit F₁) (hCounit F₂)))
    have hLHS : (((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app F₁.obj ⊗ₘ
          (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app F₂.obj) ≫
        Functor.LaxMonoidal.μ (Φ.sheafFiber (A := ModuleCat.{u} Λ)) _ _) ≫
        (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
          (Functor.LaxMonoidal.μ (presheafToSheaf (equivGaloisTopology H G)
            (ModuleCat.{u} Λ)) F₁.obj F₂.obj) ≫
        (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom.app (F₁.obj ⊗ F₂.obj) =
      Functor.LaxMonoidal.μ (Φ.presheafFiber (A := ModuleCat.{u} Λ)) F₁.obj F₂.obj := by
      refine (Category.assoc _ _ _).trans ?_
      have hmid : Functor.LaxMonoidal.μ (Φ.sheafFiber (A := ModuleCat.{u} Λ)) _ _ ≫
          (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
            (Functor.LaxMonoidal.μ (presheafToSheaf (equivGaloisTopology H G)
              (ModuleCat.{u} Λ)) F₁.obj F₂.obj) ≫
          (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom.app (F₁.obj ⊗ F₂.obj) =
        ((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom.app F₁.obj ⊗ₘ
          (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom.app F₂.obj) ≫
        Functor.LaxMonoidal.μ (Φ.presheafFiber (A := ModuleCat.{u} Λ)) F₁.obj F₂.obj :=
        (Category.assoc _ _ _).symm.trans hTen
      rw [hmid, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id_app, Iso.inv_hom_id_app, MonoidalCategory.id_tensorHom_id,
        Category.id_comp]
    have hRHS : (Functor.LaxMonoidal.μ (Φ.presheafFiber (A := ModuleCat.{u} Λ)) F₁.obj F₂.obj ≫
          (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app (F₁.obj ⊗ F₂.obj)) ≫
        (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom.app (F₁.obj ⊗ F₂.obj) =
      Functor.LaxMonoidal.μ (Φ.presheafFiber (A := ModuleCat.{u} Λ)) F₁.obj F₂.obj := by
      rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    refine (congrArg (fun k ↦ (k ≫ _) ≫ _) hstep1).trans ?_
    exact (Category.assoc _ _ _).trans (hLHS.trans hRHS.symm)
  have hStep1 : Functor.LaxMonoidal.μ (Φ.sheafFiber (A := ModuleCat.{u} Λ)) F₁ F₂ ≫
      (Φ.sheafFiber (A := ModuleCat.{u} Λ)).map
        (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂) =
      Functor.LaxMonoidal.μ (Φ.presheafFiber (A := ModuleCat.{u} Λ)) F₁.obj F₂.obj ≫
        (Φ.presheafFiber (A := ModuleCat.{u} Λ)).map μPre := by
    dsimp only [discreteToEquivGaloisSheafTensorHom]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      ← Category.assoc, ← Category.assoc, hMu]
    exact (Category.assoc _ _ _).trans (congrArg _ hLift_fib)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fTen) hStep1).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro z₁ z₂
  obtain ⟨T₁, x₁, φ₁, rfl⟩ := Φ.toPresheafFiber_jointly_surjective z₁
  obtain ⟨T₂, x₂, φ₂, rfl⟩ := Φ.toPresheafFiber_jointly_surjective z₂
  obtain ⟨c, f₁, f₂, _⟩ := IsCofilteredOrEmpty.cone_objs (Φ.fiber.elementsMk T₁ x₁)
    (Φ.fiber.elementsMk T₂ x₂)
  have h1 : Φ.toPresheafFiber T₁ x₁ F₁.obj φ₁ =
      Φ.toPresheafFiber c.obj c.val F₁.obj (F₁.obj.map f₁.hom.op φ₁) := by
    have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w f₁.hom c.val F₁.obj) φ₁
    rw [f₁.map_val] at hw; exact hw.symm
  have h2 : Φ.toPresheafFiber T₂ x₂ F₂.obj φ₂ =
      Φ.toPresheafFiber c.obj c.val F₂.obj (F₂.obj.map f₂.hom.op φ₂) := by
    have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w f₂.hom c.val F₂.obj) φ₂
    rw [f₂.map_val] at hw; exact hw.symm
  change (equivGaloisPointFiberIso H G Λ M₁₂).hom
      ((Φ.presheafFiber.map μPre)
        ((Functor.LaxMonoidal.μ Φ.presheafFiber F₁.obj F₂.obj)
          ((Φ.toPresheafFiber T₁ x₁ F₁.obj φ₁) ⊗ₜ[Λ]
            (Φ.toPresheafFiber T₂ x₂ F₂.obj φ₂)))) =
    ((equivGaloisPointFiberIso H G Λ M₁).hom (Φ.toPresheafFiber T₁ x₁ F₁.obj φ₁)) ⊗ₜ[Λ]
      ((equivGaloisPointFiberIso H G Λ M₂).hom (Φ.toPresheafFiber T₂ x₂ F₂.obj φ₂))
  rw [h1, h2]
  let ψ₁ := F₁.obj.map f₁.hom.op φ₁
  let ψ₂ := F₂.obj.map f₂.hom.op φ₂
  let w : (F₁.obj ⊗ F₂.obj).obj (op c.obj) := ψ₁ ⊗ₜ[Λ] ψ₂
  have hμ' : (Functor.LaxMonoidal.μ Φ.presheafFiber F₁.obj F₂.obj)
      ((Φ.toPresheafFiber c.obj c.val F₁.obj ψ₁) ⊗ₜ[Λ]
        (Φ.toPresheafFiber c.obj c.val F₂.obj ψ₂)) =
      Φ.toPresheafFiber c.obj c.val (F₁.obj ⊗ F₂.obj) w :=
    ConcreteCategory.congr_hom
      (Φ.tensorHom_comp_toPresheafFiber_μ c.obj c.val F₁.obj F₂.obj) w
  have hnat : (Φ.presheafFiber.map μPre)
      (Φ.toPresheafFiber c.obj c.val (F₁.obj ⊗ F₂.obj) w) =
      Φ.toPresheafFiber c.obj c.val F₁₂.obj (μPre.app (op c.obj) w) :=
    ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality μPre c.obj c.val) w
  rw [hμ', hnat]
  exact (toPresheafFiber_equivGaloisPointFiberHom H G Λ M₁₂ c.obj c.val
      (μPre.app (op c.obj) w)).trans
    ((TensorProduct.map_tmul (M₁.ρ (c.val.1⁻¹, (1 : G))) (M₂.ρ (c.val.1⁻¹, (1 : G)))
        (ψ₁.1 c.val.2) (ψ₂.1 c.val.2)).trans
      (congrArg₂ (· ⊗ₜ[Λ] ·)
        (toPresheafFiber_equivGaloisPointFiberHom H G Λ M₁ c.obj c.val ψ₁).symm
        (toPresheafFiber_equivGaloisPointFiberHom H G Λ M₂ c.obj c.val ψ₂).symm))

instance isIso_discreteToEquivGaloisSheaf_tensorHom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    IsIso (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂) := by
  apply isIso_of_isIso_equivGaloisPoint H G Λ
  have hCompIso : IsIso (Functor.LaxMonoidal.μ
        ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ))
        ((discreteToEquivGaloisSheaf H G Λ).obj M₁)
        ((discreteToEquivGaloisSheaf H G Λ).obj M₂) ≫
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
        (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₂) := by
    rw [equivGaloisPoint_map_tensorHom H G Λ M₁ M₂]
    infer_instance
  have hMidIso : IsIso (((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map
      (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₂) :=
    IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)) _ _) _
  exact IsIso.of_isIso_comp_right
    (((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map _)
    (equivGaloisPointTensorFiberHom H G Λ M₁ M₂)

/-- Canonical tensor product isomorphism `(discreteToEquivGaloisSheaf H G Λ).obj M₁ ⊗
(discreteToEquivGaloisSheaf H G Λ).obj M₂ ≅ (discreteToEquivGaloisSheaf H G Λ).obj
(discreteTensor H G Λ M₁ M₂)` (`\label{thm:sct-egm-monoidal}`). -/
@[expose] def discreteToEquivGaloisSheafTensorIso [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    (discreteToEquivGaloisSheaf H G Λ).obj M₁ ⊗ (discreteToEquivGaloisSheaf H G Λ).obj M₂ ≅
      (discreteToEquivGaloisSheaf H G Λ).obj (discreteTensor H G Λ M₁ M₂) :=
  asIso (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂)

@[simp]
theorem discreteToEquivGaloisSheaf_tensorIso_hom [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ M₂ : DiscreteRep.{u, u, u} Λ (H × G)) :
    (discreteToEquivGaloisSheafTensorIso H G Λ M₁ M₂).hom =
      discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂ := rfl

/-- Naturality of `discreteToEquivGaloisSheafTensorIso` in the second variable
(`\label{thm:sct-egm-monoidal}`). -/
theorem discreteToEquivGaloisSheaf_tensorIso_naturality_right [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [DiscreteTopology H] [DiscreteTopology Λ]
    (M₁ : DiscreteRep.{u, u, u} Λ (H × G)) {M₂ M₃ : DiscreteRep.{u, u, u} Λ (H × G)}
    (g : M₂ ⟶ M₃) (gTen : discreteTensor H G Λ M₁ M₂ ⟶ discreteTensor H G Λ M₁ M₃)
    (hgTen : ∀ (x : M₁.V) (y : M₂.V), gTen.toLinearMap (x ⊗ₜ[Λ] y) = x ⊗ₜ[Λ] g.toLinearMap y) :
    ((discreteToEquivGaloisSheaf H G Λ).obj M₁ ◁ (discreteToEquivGaloisSheaf H G Λ).map g) ≫
        (discreteToEquivGaloisSheafTensorIso H G Λ M₁ M₃).hom =
      (discreteToEquivGaloisSheafTensorIso H G Λ M₁ M₂).hom ≫
        (discreteToEquivGaloisSheaf H G Λ).map gTen := by
  apply hom_ext_of_equivGaloisPoint H G Λ
  let Φ := (equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)
  let F₁ := (discreteToEquivGaloisSheaf H G Λ).obj M₁
  let F₂ := (discreteToEquivGaloisSheaf H G Λ).obj M₂
  let gTenM : ModuleCat.of Λ M₁.V ⊗ ModuleCat.of Λ M₂.V ⟶
      ModuleCat.of Λ M₁.V ⊗ ModuleCat.of Λ M₃.V := ModuleCat.ofHom gTen.toLinearMap
  apply (cancel_epi (Functor.LaxMonoidal.μ Φ F₁ F₂)).mp
  apply (cancel_mono (equivGaloisPointTensorFiberHom H G Λ M₁ M₃)).mp
  simp only [discreteToEquivGaloisSheaf_tensorIso_hom, Functor.map_comp, Category.assoc]
  have hL : Functor.LaxMonoidal.μ Φ F₁ F₂ ≫
      Φ.map (F₁ ◁ (discreteToEquivGaloisSheaf H G Λ).map g) ≫
      Φ.map (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₃) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₃ =
      ((equivGaloisPointFiberIso H G Λ M₁).hom ⊗ₘ
        ((equivGaloisPointFiberIso H G Λ M₂).hom ≫ ModuleCat.ofHom g.toLinearMap)) := by
    rw [← Category.assoc (Functor.LaxMonoidal.μ Φ F₁ F₂), ← Functor.LaxMonoidal.μ_natural_right,
      Category.assoc, equivGaloisPoint_map_tensorHom H G Λ M₁ M₃,
      MonoidalCategory.whiskerLeft_comp_tensorHom, equivGaloisPointFiberIso_naturality H G Λ g]
  have hR : Functor.LaxMonoidal.μ Φ F₁ F₂ ≫
      Φ.map (discreteToEquivGaloisSheafTensorHom H G Λ M₁ M₂) ≫
      Φ.map ((discreteToEquivGaloisSheaf H G Λ).map gTen) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₃ =
      ((equivGaloisPointFiberIso H G Λ M₁).hom ⊗ₘ (equivGaloisPointFiberIso H G Λ M₂).hom) ≫
        gTenM := by
    have hnat : Φ.map ((discreteToEquivGaloisSheaf H G Λ).map gTen) ≫
        equivGaloisPointTensorFiberHom H G Λ M₁ M₃ =
        equivGaloisPointTensorFiberHom H G Λ M₁ M₂ ≫ gTenM :=
      equivGaloisPointFiberIso_naturality H G Λ gTen
    rw [hnat, ← Category.assoc, ← Category.assoc,
      Category.assoc (Functor.LaxMonoidal.μ Φ F₁ F₂),
      equivGaloisPoint_map_tensorHom H G Λ M₁ M₂]
  rw [hL, hR]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact (hgTen ((equivGaloisPointFiberIso H G Λ M₁).hom x)
    ((equivGaloisPointFiberIso H G Λ M₂).hom y)).symm

end MonoidalCompat

/-! ### 3. Pullback Functoriality and Non-Equivariant Galois Sheaves -/

section PullbacksAndGalois

variable {H₁ H₂ H G G₁ G₂ : Type u} [Group H₁] [Group H₂] [Group H]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
variable [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
variable (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]

/-- Pullback of a discrete `(H₂ × G)`-module along `φ : H₁ →* H₂`
(`\label{def:sct-egm-pullback}`). -/
@[expose] def discreteRepPullbackLeft [TopologicalSpace H₁] [DiscreteTopology H₁]
    [TopologicalSpace H₂] (φ : H₁ →* H₂) :
    DiscreteRep.{u, u, u} Λ (H₂ × G) ⥤ DiscreteRep.{u, u, u} Λ (H₁ × G) where
  obj M :=
    let dAct : DistribMulAction (H₁ × G) M.V :=
      DistribMulAction.compHom M.V (MonoidHom.prodMap φ (MonoidHom.id G))
    let dComm : @SMulCommClass (H₁ × G) Λ M.V dAct.toSMul M.module.toSMul :=
      @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul fun p c x ↦ smul_comm (φ p.1, p.2) c x
    let dCont : @ContinuousSMul (H₁ × G) M.V dAct.toSMul _ M.topologicalSpace :=
      @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
        (M.continuousSMul.continuous_smul.comp
          ((((continuous_of_discreteTopology (f := φ)).comp continuous_fst).prodMk
            continuous_snd).prodMap continuous_id))
    { V := M.V
      addCommGroup := M.addCommGroup
      module := M.module
      topologicalSpace := M.topologicalSpace
      discreteTopology := M.discreteTopology
      distribMulAction := dAct
      smulCommClass := dComm
      continuousSMulRing := M.continuousSMulRing
      continuousSMul := dCont }
  map α :=
    { toLinearMap := α.toLinearMap
      isIntertwining' := fun p ↦ α.isIntertwining' (φ p.1, p.2) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Abelian-group pullback of a discrete `ℤ`-module along `φ : H₁ →* H₂`
(`\label{def:sct-egm-pullback}`). -/
@[expose] def discreteAbRepPullbackLeft [TopologicalSpace H₁] [DiscreteTopology H₁]
    [TopologicalSpace H₂] (φ : H₁ →* H₂) :
    DiscreteRep.{0, u, u} ℤ (H₂ × G) ⥤ DiscreteRep.{0, u, u} ℤ (H₁ × G) where
  obj M :=
    let dAct : DistribMulAction (H₁ × G) M.V :=
      DistribMulAction.compHom M.V (MonoidHom.prodMap φ (MonoidHom.id G))
    let dComm : @SMulCommClass (H₁ × G) ℤ M.V dAct.toSMul M.module.toSMul :=
      @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul fun p c x ↦
        @SMulCommClass.smul_comm _ _ _ M.distribMulAction.toSMul M.module.toSMul
          M.smulCommClass (φ p.1, p.2) c x
    let dCont : @ContinuousSMul (H₁ × G) M.V dAct.toSMul _ M.topologicalSpace :=
      @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
        (M.continuousSMul.continuous_smul.comp
          ((((continuous_of_discreteTopology (f := φ)).comp continuous_fst).prodMk
            continuous_snd).prodMap continuous_id))
    { V := M.V
      addCommGroup := M.addCommGroup
      module := M.module
      topologicalSpace := M.topologicalSpace
      discreteTopology := M.discreteTopology
      distribMulAction := dAct
      smulCommClass := dComm
      continuousSMulRing := M.continuousSMulRing
      continuousSMul := dCont }
  map {M₁ M₂} α :=
    @Representation.IntertwiningMap.mk ℤ (H₁ × G) M₁.V M₂.V _ _ _ _ M₁.module M₂.module _ _
      (@Representation.IntertwiningMap.toLinearMap ℤ (H₂ × G) M₁.V M₂.V
        _ _ _ _ M₁.module M₂.module M₁.ρ M₂.ρ α)
      (fun p ↦ @Representation.IntertwiningMap.isIntertwining' ℤ (H₂ × G) M₁.V M₂.V
        _ _ _ _ M₁.module M₂.module M₁.ρ M₂.ρ α (φ p.1, p.2))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pushing forward `discreteToEquivGaloisSheaf H₂ G Λ M` along `restrictEquivGaloisLeft φ` yields
`discreteToEquivGaloisSheaf H₁ G Λ (discreteRepPullbackLeft φ M)`
(`\label{thm:sct-egm-pullback}`). -/
def restrictEquivGaloisLeftDiscreteIso [TopologicalSpace H₁] [DiscreteTopology H₁]
    [TopologicalSpace H₂] (φ : H₁ →* H₂) (M : DiscreteRep.{u, u, u} Λ (H₂ × G)) :
    ((restrictEquivGaloisLeft (G := G) φ).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (equivGaloisTopology H₁ G) (equivGaloisTopology H₂ G)).obj
        ((discreteToEquivGaloisSheaf H₂ G Λ).obj M) ≅
      (discreteToEquivGaloisSheaf H₁ G Λ).obj ((discreteRepPullbackLeft Λ φ).obj M) :=
  sheafIsoOfNatIso (NatIso.ofComponents (fun T ↦
    { hom := ModuleCat.ofHom
        { toFun := fun s ↦ ⟨s.1, fun g t ↦ by
            have h := s.2 g t
            change s.1 (g • t) = (φ 1, g) • (s.1 t : M.V)
            rw [map_one φ]; exact h⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      inv := ModuleCat.ofHom
        { toFun := fun s ↦ ⟨s.1, fun g t ↦ by
            let x : M.V := s.1 t
            have h : s.1 (g • t) = (φ 1, g) • x := s.2 g t
            rw [map_one φ] at h; exact h⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)) })
    fun {T₂ T₁} f ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ Subtype.ext (funext fun t ↦ by
      change ((φ f.unop.groupElem)⁻¹, (1 : G)) • (s.1 (f.unop.hom.hom.hom t) : M.V) =
        (φ f.unop.groupElem⁻¹, (1 : G)) • (s.1 (f.unop.hom.hom.hom t) : M.V)
      rw [map_inv φ])))

/-- Abelian-group version of `restrictEquivGaloisLeftDiscreteIso`
(`\label{thm:sct-egm-pullback}`). -/
def restrictEquivGaloisLeftDiscreteAbIso [TopologicalSpace H₁] [DiscreteTopology H₁]
    [TopologicalSpace H₂] (φ : H₁ →* H₂) (M : DiscreteRep.{0, u, u} ℤ (H₂ × G)) :
    ((restrictEquivGaloisLeft (G := G) φ).sheafPushforwardContinuous AddCommGrpCat.{u}
      (equivGaloisTopology H₁ G) (equivGaloisTopology H₂ G)).obj
        ((discreteToEquivGaloisAbSheaf H₂ G).obj M) ≅
      (discreteToEquivGaloisAbSheaf H₁ G).obj ((discreteAbRepPullbackLeft φ).obj M) :=
  sheafIsoOfNatIso (NatIso.ofComponents (fun T ↦
    { hom := AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨s.1, fun g t ↦ by
            have h := s.2 g t
            change s.1 (g • t) = (φ 1, g) • (s.1 t : M.V)
            rw [map_one φ]; exact h⟩
          map_zero' := Subtype.ext (funext fun _ ↦ rfl)
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      inv := AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨s.1, fun g t ↦ by
            let x : M.V := s.1 t
            have h : s.1 (g • t) = (φ 1, g) • x := s.2 g t
            rw [map_one φ] at h; exact h⟩
          map_zero' := Subtype.ext (funext fun _ ↦ rfl)
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      hom_inv_id := AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))
      inv_hom_id := AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)) })
    fun {T₂ T₁} f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ Subtype.ext (funext fun t ↦ by
      change ((φ f.unop.groupElem)⁻¹, (1 : G)) • (s.1 (f.unop.hom.hom.hom t) : M.V) =
        (φ f.unop.groupElem⁻¹, (1 : G)) • (s.1 (f.unop.hom.hom.hom t) : M.V)
      rw [map_inv φ])))

/-- Pullback of a discrete `(H × G₁)`-module along a continuous homomorphism `resG : G₂ →ₜ* G₁`
(`\label{def:sct-egm-pullback}`). -/
@[expose] def discreteRepPullbackRight [TopologicalSpace H] (resG : G₂ →ₜ* G₁) :
    DiscreteRep.{u, u, u} Λ (H × G₁) ⥤ DiscreteRep.{u, u, u} Λ (H × G₂) where
  obj M :=
    let dAct : DistribMulAction (H × G₂) M.V :=
      DistribMulAction.compHom M.V (MonoidHom.prodMap (MonoidHom.id H) (resG : G₂ →* G₁))
    let dComm : @SMulCommClass (H × G₂) Λ M.V dAct.toSMul M.module.toSMul :=
      @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul fun p c x ↦ smul_comm (p.1, resG p.2) c x
    let dCont : @ContinuousSMul (H × G₂) M.V dAct.toSMul _ M.topologicalSpace :=
      @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
        (M.continuousSMul.continuous_smul.comp
          ((continuous_fst.prodMk (resG.continuous.comp continuous_snd)).prodMap continuous_id))
    { V := M.V
      addCommGroup := M.addCommGroup
      module := M.module
      topologicalSpace := M.topologicalSpace
      discreteTopology := M.discreteTopology
      distribMulAction := dAct
      smulCommClass := dComm
      continuousSMulRing := M.continuousSMulRing
      continuousSMul := dCont }
  map α :=
    { toLinearMap := α.toLinearMap
      isIntertwining' := fun p ↦ α.isIntertwining' (p.1, resG p.2) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Abelian-group pullback of a discrete `ℤ`-module along `resG : G₂ →ₜ* G₁`
(`\label{def:sct-egm-pullback}`). -/
@[expose] def discreteAbRepPullbackRight [TopologicalSpace H] (resG : G₂ →ₜ* G₁) :
    DiscreteRep.{0, u, u} ℤ (H × G₁) ⥤ DiscreteRep.{0, u, u} ℤ (H × G₂) where
  obj M :=
    let dAct : DistribMulAction (H × G₂) M.V :=
      DistribMulAction.compHom M.V (MonoidHom.prodMap (MonoidHom.id H) (resG : G₂ →* G₁))
    let dComm : @SMulCommClass (H × G₂) ℤ M.V dAct.toSMul M.module.toSMul :=
      @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul fun p c x ↦
        @SMulCommClass.smul_comm _ _ _ M.distribMulAction.toSMul M.module.toSMul
          M.smulCommClass (p.1, resG p.2) c x
    let dCont : @ContinuousSMul (H × G₂) M.V dAct.toSMul _ M.topologicalSpace :=
      @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
        (M.continuousSMul.continuous_smul.comp
          ((continuous_fst.prodMk (resG.continuous.comp continuous_snd)).prodMap continuous_id))
    { V := M.V
      addCommGroup := M.addCommGroup
      module := M.module
      topologicalSpace := M.topologicalSpace
      discreteTopology := M.discreteTopology
      distribMulAction := dAct
      smulCommClass := dComm
      continuousSMulRing := M.continuousSMulRing
      continuousSMul := dCont }
  map {M₁ M₂} α :=
    @Representation.IntertwiningMap.mk ℤ (H × G₂) M₁.V M₂.V _ _ _ _ M₁.module M₂.module _ _
      (@Representation.IntertwiningMap.toLinearMap ℤ (H × G₁) M₁.V M₂.V
        _ _ _ _ M₁.module M₂.module M₁.ρ M₂.ρ α)
      (fun p ↦ @Representation.IntertwiningMap.isIntertwining' ℤ (H × G₁) M₁.V M₂.V
        _ _ _ _ M₁.module M₂.module M₁.ρ M₂.ρ α (p.1, resG p.2))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical restriction morphism of sheaves induced by `resG : G₂ →ₜ* G₁`
(`\label{def:sct-egm-pullback}`). -/
def restrictEquivGaloisRightDiscreteHom [TopologicalSpace H] (resG : G₂ →ₜ* G₁)
    (M : DiscreteRep.{u, u, u} Λ (H × G₁)) :
    (discreteToEquivGaloisSheaf H G₁ Λ).obj M ⟶
      ((restrictEquivGaloisRight (H := H) resG).sheafPushforwardContinuous (ModuleCat.{u} Λ)
        (equivGaloisTopology H G₁) (equivGaloisTopology H G₂)).obj
        ((discreteToEquivGaloisSheaf H G₂ Λ).obj ((discreteRepPullbackRight Λ resG).obj M)) :=
  ⟨{ app := fun T ↦ ModuleCat.ofHom
       { toFun := fun s ↦ ⟨s.1, fun g t ↦ s.2 (resG g) t⟩
         map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
         map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
     naturality := fun _ _ f ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
       Subtype.ext (funext fun t ↦ by
         change (f.unop.groupElem⁻¹, (1 : G₁)) • s.1 (f.unop.hom.hom.hom t) =
           (f.unop.groupElem⁻¹, resG (1 : G₂)) • s.1 (f.unop.hom.hom.hom t)
         rw [map_one resG])) }⟩

/-- Abelian-group restriction morphism of sheaves induced by `resG : G₂ →ₜ* G₁`
(`\label{def:sct-egm-pullback}`). -/
def restrictEquivGaloisRightDiscreteAbHom [TopologicalSpace H] (resG : G₂ →ₜ* G₁)
    (M : DiscreteRep.{0, u, u} ℤ (H × G₁)) :
    (discreteToEquivGaloisAbSheaf H G₁).obj M ⟶
      ((restrictEquivGaloisRight (H := H) resG).sheafPushforwardContinuous AddCommGrpCat.{u}
        (equivGaloisTopology H G₁) (equivGaloisTopology H G₂)).obj
        ((discreteToEquivGaloisAbSheaf H G₂).obj ((discreteAbRepPullbackRight resG).obj M)) :=
  ⟨{ app := fun T ↦ AddCommGrpCat.ofHom
       { toFun := fun s ↦ ⟨s.1, fun g t ↦ s.2 (resG g) t⟩
         map_zero' := Subtype.ext (funext fun _ ↦ rfl)
         map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
     naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
       Subtype.ext (funext fun t ↦ by
         change (f.unop.groupElem⁻¹, (1 : G₁)) • s.1 (f.unop.hom.hom.hom t) =
           (f.unop.groupElem⁻¹, resG (1 : G₂)) • s.1 (f.unop.hom.hom.hom t)
         rw [map_one resG])) }⟩

end PullbacksAndGalois

section GaloisNonEquiv

/-- Equivalence `DiscreteRep Λ G ≌ DiscreteRep Λ (PUnit × G)` (`\label{def:sct-egm-galois}`). -/
@[expose] def discreteRepPUnitEquiv (G : Type u) [Group G] [TopologicalSpace G]
    (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ] :
    DiscreteRep.{u, u, u} Λ G ≌ DiscreteRep.{u, u, u} Λ (PUnit.{u + 1} × G) where
  functor :=
    { obj := fun M ↦
        let dAct : DistribMulAction (PUnit.{u + 1} × G) M.V :=
          DistribMulAction.compHom M.V (MonoidHom.snd PUnit.{u + 1} G)
        let dComm : @SMulCommClass (PUnit.{u + 1} × G) Λ M.V dAct.toSMul M.module.toSMul :=
          @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul fun p c x ↦ smul_comm p.2 c x
        let dCont : @ContinuousSMul (PUnit.{u + 1} × G) M.V dAct.toSMul _ M.topologicalSpace :=
          @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
            (M.continuousSMul.continuous_smul.comp (continuous_snd.prodMap continuous_id))
        { V := M.V
          addCommGroup := M.addCommGroup
          module := M.module
          topologicalSpace := M.topologicalSpace
          discreteTopology := M.discreteTopology
          distribMulAction := dAct
          smulCommClass := dComm
          continuousSMulRing := M.continuousSMulRing
          continuousSMul := dCont }
      map := fun α ↦
        { toLinearMap := α.toLinearMap
          isIntertwining' := fun p ↦ α.isIntertwining' p.2 }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun M ↦
        let dAct : DistribMulAction G M.V :=
          DistribMulAction.compHom M.V (MonoidHom.inr PUnit.{u + 1} G)
        let dComm : @SMulCommClass G Λ M.V dAct.toSMul M.module.toSMul :=
          @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul
            fun g c x ↦ smul_comm (PUnit.unit, g) c x
        let dCont : @ContinuousSMul G M.V dAct.toSMul _ M.topologicalSpace :=
          @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
            (M.continuousSMul.continuous_smul.comp
              (((continuous_const (y := PUnit.unit)).prodMk continuous_id).prodMap continuous_id))
        { V := M.V
          addCommGroup := M.addCommGroup
          module := M.module
          topologicalSpace := M.topologicalSpace
          discreteTopology := M.discreteTopology
          distribMulAction := dAct
          smulCommClass := dComm
          continuousSMulRing := M.continuousSMulRing
          continuousSMul := dCont }
      map := fun α ↦
        { toLinearMap := α.toLinearMap
          isIntertwining' := fun g ↦ α.isIntertwining' (PUnit.unit, g) }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun M ↦ Iso.refl M) fun _ ↦ rfl
  counitIso := NatIso.ofComponents (fun M ↦
    { hom :=
        { toLinearMap := LinearMap.id
          isIntertwining' := fun ⟨⟨⟩, _⟩ ↦ rfl }
      inv :=
        { toLinearMap := LinearMap.id
          isIntertwining' := fun ⟨⟨⟩, _⟩ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ ↦ rfl

/-- Inflation functor `DiscreteRep ℤ G ⥤ DiscreteRep ℤ (PUnit × G)`
(`\label{def:sct-egm-galois}`). -/
@[expose] def discreteAbRepToPUnit (G : Type u) [Group G] [TopologicalSpace G] :
    DiscreteRep.{0, u, u} ℤ G ⥤ DiscreteRep.{0, u, u} ℤ (PUnit.{u + 1} × G) where
  obj M :=
    let dAct : DistribMulAction (PUnit.{u + 1} × G) M.V :=
      DistribMulAction.compHom M.V (MonoidHom.snd PUnit.{u + 1} G)
    let dComm : @SMulCommClass (PUnit.{u + 1} × G) ℤ M.V dAct.toSMul M.module.toSMul :=
      @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul fun p c x ↦
        @SMulCommClass.smul_comm _ _ _ M.distribMulAction.toSMul M.module.toSMul
          M.smulCommClass p.2 c x
    let dCont : @ContinuousSMul (PUnit.{u + 1} × G) M.V dAct.toSMul _ M.topologicalSpace :=
      @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
        (M.continuousSMul.continuous_smul.comp (continuous_snd.prodMap continuous_id))
    { V := M.V
      addCommGroup := M.addCommGroup
      module := M.module
      topologicalSpace := M.topologicalSpace
      discreteTopology := M.discreteTopology
      distribMulAction := dAct
      smulCommClass := dComm
      continuousSMulRing := M.continuousSMulRing
      continuousSMul := dCont }
  map {M₁ M₂} α :=
    @Representation.IntertwiningMap.mk ℤ (PUnit.{u + 1} × G) M₁.V M₂.V
      _ _ _ _ M₁.module M₂.module _ _
      (@Representation.IntertwiningMap.toLinearMap ℤ G M₁.V M₂.V
        _ _ _ _ M₁.module M₂.module M₁.ρ M₂.ρ α)
      (fun p ↦ @Representation.IntertwiningMap.isIntertwining' ℤ G M₁.V M₂.V
        _ _ _ _ M₁.module M₂.module M₁.ρ M₂.ρ α p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Site equivalence `ContAction FintypeCat G ≌ EquivGaloisSite PUnit G`
(`\label{def:sct-egm-galois}`). -/
@[expose] def galoisSiteEquivPUnit (G : Type u) [Group G] [TopologicalSpace G] :
    ContAction FintypeCat.{u} G ≌ EquivGaloisSite PUnit.{u + 1} G where
  functor := forgetEquivGalois PUnit.{u + 1} G
  inverse :=
    { obj := fun T ↦ T.toAction
      map := fun f ↦ f.hom
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    EquivGaloisHom.hom_ext PUnit.{u + 1} G rfl
      ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)

/-- Non-equivariant sections functor `DiscreteRep Λ G ⥤ Sheaf (galoisTopology G) (ModuleCat Λ)`
(`\label{def:sct-egm-galois}`). -/
@[expose] def discreteToGaloisSheaf (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ] :
    DiscreteRep.{u, u, u} Λ G ⥤ Sheaf (galoisTopology G) (ModuleCat.{u} Λ) :=
  (discreteRepPUnitEquiv G Λ).functor ⋙
    discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ ⋙
    (forgetEquivGalois PUnit.{u + 1} G).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)

/-- Non-equivariant abelian-group sections functor
`DiscreteRep ℤ G ⥤ Sheaf (galoisTopology G) AddCommGrpCat` (`\label{def:sct-egm-galois}`). -/
@[expose] def discreteToGaloisAbSheaf (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    DiscreteRep.{0, u, u} ℤ G ⥤ Sheaf (galoisTopology G) AddCommGrpCat.{u} :=
  discreteAbRepToPUnit G ⋙
    discreteToEquivGaloisAbSheaf PUnit.{u + 1} G ⋙
    (forgetEquivGalois PUnit.{u + 1} G).sheafPushforwardContinuous AddCommGrpCat.{u}
      (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)

/-- Equivalence `Sheaf (galoisTopology G) (ModuleCat Λ) ≌ Sheaf (equivGaloisTopology PUnit G)
(ModuleCat Λ)` induced by `galoisSiteEquivPUnit` (`\label{thm:sct-egm-galois}`). -/
def galoisSheafEquivPUnit (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Λ : Type u) [CommRing Λ] :
    Sheaf (galoisTopology G) (ModuleCat.{u} Λ) ≌
      Sheaf (equivGaloisTopology PUnit.{u + 1} G) (ModuleCat.{u} Λ) where
  functor :=
    { obj := fun F ↦
        ⟨(galoisSiteEquivPUnit G).inverse.op ⋙ F.obj,
          (isSheaf_equivGaloisTopology_iff_cat PUnit.{u + 1} G _).mpr F.2⟩
      map := fun α ↦ ⟨Functor.whiskerLeft (galoisSiteEquivPUnit G).inverse.op α.hom⟩
      map_id := fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))
      map_comp := fun _ _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl)) }
  inverse := (forgetEquivGalois PUnit.{u + 1} G).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)
  unitIso := NatIso.ofComponents (fun F ↦ sheafIsoOfNatIso (Iso.refl F.obj)) fun _ ↦
    Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents (fun F ↦
    sheafIsoOfNatIso (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {T₂ T₁} f ↦ by
      have hf : ofGaloisHom PUnit.{u + 1} G f.unop.hom = f.unop :=
        EquivGaloisHom.hom_ext PUnit.{u + 1} G rfl rfl
      exact (Category.comp_id _).trans
        ((congrArg (fun k : T₁.unop ⟶ T₂.unop ↦ F.obj.map k.op) hf).trans
          (Category.id_comp _).symm)))
    fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))

/-- **Non-Equivariant Galois Sheaf Equivalence Theorem** (`\label{thm:sct-egm-galois}`):
`Sheaf (galoisTopology G) (ModuleCat.{u} Λ) ≌ DiscreteRep.{u, u, u} Λ G`. -/
def galoisSheafEquivDiscreteRep (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] :
    Sheaf (galoisTopology G) (ModuleCat.{u} Λ) ≌ DiscreteRep.{u, u, u} Λ G :=
  (galoisSheafEquivPUnit G Λ).trans
    ((equivGaloisSheafEquivDiscreteRep PUnit.{u + 1} G Λ).trans (discreteRepPUnitEquiv G Λ).symm)

/-- Restriction of a discrete `(H × G)`-module to `G` (`\label{def:sct-egm-galois}`). -/
@[expose] def discreteRepForgetLeft (H G : Type u) [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G]
    (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ] :
    DiscreteRep.{u, u, u} Λ (H × G) ⥤ DiscreteRep.{u, u, u} Λ G where
  obj M :=
    let dAct : DistribMulAction G M.V := DistribMulAction.compHom M.V (MonoidHom.inr H G)
    let dComm : @SMulCommClass G Λ M.V dAct.toSMul M.module.toSMul :=
      @SMulCommClass.mk _ _ _ dAct.toSMul M.module.toSMul
        fun g c x ↦ smul_comm ((1 : H), g) c x
    let dCont : @ContinuousSMul G M.V dAct.toSMul _ M.topologicalSpace :=
      @ContinuousSMul.mk _ _ dAct.toSMul _ M.topologicalSpace
        (M.continuousSMul.continuous_smul.comp
          (((continuous_const (y := (1 : H))).prodMk continuous_id).prodMap continuous_id))
    { V := M.V
      addCommGroup := M.addCommGroup
      module := M.module
      topologicalSpace := M.topologicalSpace
      discreteTopology := M.discreteTopology
      distribMulAction := dAct
      smulCommClass := dComm
      continuousSMulRing := M.continuousSMulRing
      continuousSMul := dCont }
  map α :=
    { toLinearMap := α.toLinearMap
      isIntertwining' := fun g ↦ α.isIntertwining' ((1 : H), g) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Compatibility of `forgetEquivGalois` with `discreteToEquivGaloisSheaf` and
`discreteToGaloisSheaf` (`\label{thm:sct-egm-galois}`). -/
def forgetEquivGaloisDiscreteIso (H G : Type u) [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ] (M : DiscreteRep.{u, u, u} Λ (H × G)) :
    ((forgetEquivGalois H G).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (galoisTopology G) (equivGaloisTopology H G)).obj
        ((discreteToEquivGaloisSheaf H G Λ).obj M) ≅
      (discreteToGaloisSheaf G Λ).obj ((discreteRepForgetLeft H G Λ).obj M) :=
  sheafIsoOfNatIso (NatIso.ofComponents (fun T ↦
    { hom := ModuleCat.ofHom
        { toFun := fun s ↦ ⟨s.1, fun g t ↦ s.2 g t⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      inv := ModuleCat.ofHom
        { toFun := fun s ↦ ⟨s.1, fun g t ↦ s.2 g t⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)) })
    fun {_ _} _ ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ Subtype.ext (funext fun t ↦ by
      change ((1 : H)⁻¹, (1 : G)) • s.1 _ = ((1 : H), (1 : G)) • s.1 _
      rw [inv_one]; rfl)))

end GaloisNonEquiv

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisMonoidal
