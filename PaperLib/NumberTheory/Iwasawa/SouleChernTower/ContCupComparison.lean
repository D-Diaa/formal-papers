/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContExtComparison
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Tactic.Ring

/-!
# Mod-`k` `Ext` Isomorphism and All-Degree Yoneda Cup-Product Compatibility

Following A. Grothendieck (SGA 4, Exposé V), J. Neukirch, A. Schmidt, and K. Wingberg
(*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Ch. I, §4), and C. Soulé
(*Invent. Math.* **55** (1979), §I.3), this module proves unconditionally (ZERO uninstantiated
hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO `import all`):

1. **Mod-`k` `Ext` Isomorphism (`contToEquivGaloisModExt`)**:
   lifts `ContExtComparison.contToEquivGaloisH` via `ModSheafCohom.forgetModExtEquiv` to a
   canonical additive equivalence
   `H^n_cont(H × G, M) ≃+ Ext^n_{equivGaloisTopology H G}(𝟙_, F_Λ M)`
   for every `[NeZero k]`, `n ≥ 0`, and discrete `ZModULift.{u} k`-representation `M` of `H × G`,
   proving naturality (`contToEquivGaloisModExt_naturality`) and exact `+1` compatibility with
   connecting homomorphisms (`contToEquivGaloisModExt_lcDelta`).
2. **All-Degree Yoneda Cup-Product Compatibility (`contToEquivGaloisModExt_cup`)**:
   proves that tensoring on the left with `F_Λ M₁` is exact whenever `M₁.V` is flat over `Λ`,
   establishes by dimension shifting in the second variable via `SmoothCoind` and
   `Ext.mapExactFunctor_extClass` that
   `Θ^{p+q}(x ⌣ y) = (-1)^(p * q) • (yonedaExtCup Λ (F_Λ M₁) (F_Λ M₂) rfl (Θ^p x) (Θ^q y) ∘ φ_μ)`
   for every equivariant `Λ`-bilinear pairing `μ : M₁ × M₂ → M₃` and every bidegree `(p, q)`, and
   deduces exact **`+1`** sign compatibility in all even degrees `(2a, 2b)`
   (`contToEquivGaloisModExt_cup_even`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Abelian
open Opposite Topology TensorProduct
open TauCeti TauCeti.ContCohomology _root_.ContinuousCohomology FintypeCatDiscrete
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisMonoidal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SmoothCoindAcyclic
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup hiding ZModULift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContExtComparison
open scoped BigOperators ZeroObject

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContCupComparison

universe u

variable (H G : Type u) [Group H] [TopologicalSpace H] [DiscreteTopology H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-! ### 1. Exactness of Left Tensoring and Mod-`k` `Ext` Isomorphism -/

section ModExtComparison

instance wEqualsLocallyBijective_equivGaloisTopology_ab :
    (equivGaloisTopology H G).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  .ofEssentiallySmall (equivGaloisTopology H G)

instance wEqualsLocallyBijective_equivGaloisTopology_mod (Λ : Type u) [Ring Λ] :
    (equivGaloisTopology H G).WEqualsLocallyBijective (ModuleCat.{u} Λ) :=
  .ofEssentiallySmall (equivGaloisTopology H G)

omit [DiscreteTopology H] in
/-- Tensoring on the left with `discreteToEquivGaloisSheaf H G Λ M₁` is exact whenever `M₁.V` is
flat over `Λ` (`\label{lem:sct-ccc-flat}`). -/
theorem exact_tensorLeft_discreteToEquivGaloisSheaf (Λ : Type u) [CommRing Λ]
    [TopologicalSpace Λ] (M₁ : DiscreteRep.{u, u, u} Λ (H × G)) [Module.Flat Λ M₁.V] :
    PreservesFiniteLimits (tensorLeft ((discreteToEquivGaloisSheaf H G Λ).obj M₁)) ∧
      PreservesFiniteColimits (tensorLeft ((discreteToEquivGaloisSheaf H G Λ).obj M₁)) := by
  let F₁ := (discreteToEquivGaloisSheaf H G Λ).obj M₁
  let Φ := (equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)
  have hiff := (Functor.exact_tfae (tensorLeft F₁)).out 2 4
  rw [← hiff]
  intro K hK
  have hExΦ : ((K.map (tensorLeft F₁)).map Φ).Exact := by
    have hFlat : Module.Flat Λ (Φ.obj F₁) :=
      Module.Flat.of_linearEquiv (equivGaloisPointFiberIso H G Λ M₁).toLinearEquiv
    let isoK : (K.map Φ).map (tensorLeft (Φ.obj F₁)) ≅ (K.map (tensorLeft F₁)).map Φ :=
      ShortComplex.isoMk
        (Functor.Monoidal.μIso Φ F₁ K.X₁)
        (Functor.Monoidal.μIso Φ F₁ K.X₂)
        (Functor.Monoidal.μIso Φ F₁ K.X₃)
        (Functor.LaxMonoidal.μ_natural_right Φ F₁ K.f).symm
        (Functor.LaxMonoidal.μ_natural_right Φ F₁ K.g).symm
    exact (ShortComplex.exact_iff_of_iso isoK).mp
      (Module.Flat.lTensor_shortComplex_exact (Φ.obj F₁) _ (hK.map Φ))
  rw [ShortComplex.exact_iff_isZero_homology]
  have hMapZero : IsZero ((K.map (tensorLeft F₁)).map Φ).homology :=
    (ShortComplex.exact_iff_isZero_homology _).mp hExΦ
  have hFibZero : IsZero (Φ.obj (K.map (tensorLeft F₁)).homology) :=
    hMapZero.of_iso ((K.map (tensorLeft F₁)).mapHomologyIso Φ).symm
  have hIso0 : IsIso (0 : (K.map (tensorLeft F₁)).homology ⟶
      (0 : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))) := by
    apply isIso_of_isIso_equivGaloisPoint H G Λ
    rw [Functor.map_zero]
    have h0 : IsZero (Φ.obj (0 : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))) :=
      Functor.map_isZero _ (Limits.isZero_zero _)
    have heq : (0 : Φ.obj (K.map (tensorLeft F₁)).homology ⟶ _) = (hFibZero.iso h0).hom :=
      hFibZero.eq_of_src _ _
    rw [heq]; exact (hFibZero.iso h0).isIso_hom
  exact (Limits.isZero_zero _).of_iso (asIso (0 : (K.map (tensorLeft F₁)).homology ⟶ 0))

instance preservesFiniteLimits_tensorLeft_discrete (Λ : Type u) [CommRing Λ]
    [TopologicalSpace Λ] (M₁ : DiscreteRep.{u, u, u} Λ (H × G)) [Module.Flat Λ M₁.V] :
    PreservesFiniteLimits (tensorLeft ((discreteToEquivGaloisSheaf H G Λ).obj M₁)) :=
  (exact_tensorLeft_discreteToEquivGaloisSheaf H G Λ M₁).1

instance preservesFiniteColimits_tensorLeft_discrete (Λ : Type u) [CommRing Λ]
    [TopologicalSpace Λ] (M₁ : DiscreteRep.{u, u, u} Λ (H × G)) [Module.Flat Λ M₁.V] :
    PreservesFiniteColimits (tensorLeft ((discreteToEquivGaloisSheaf H G Λ).obj M₁)) :=
  (exact_tensorLeft_discreteToEquivGaloisSheaf H G Λ M₁).2

/-- Canonical isomorphism identifying `forgetModSheaf k (discreteToEquivGaloisSheaf M)` with
`discreteToEquivGaloisAbSheaf (mkDiscreteAbRep M.V)` (`\label{def:sct-ccc-modext}`). -/
def forgetModDiscreteSheafIso (k : ℕ)
    (M : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)) :
    (forgetModSheaf.{u} (equivGaloisTopology H G) k).obj
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M) ≅
      (discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M.V) := by
  refine
    { hom :=
        { hom :=
            { app := fun T ↦ AddCommGrpCat.ofHom
                { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
                  map_zero' := Subtype.ext (funext fun _ ↦ rfl)
                  map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
              naturality := fun _ _ _ ↦ AddCommGrpCat.hom_ext
                (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)) } }
      inv :=
        { hom :=
            { app := fun T ↦ AddCommGrpCat.ofHom
                { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
                  map_zero' := Subtype.ext (funext fun _ ↦ rfl)
                  map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
              naturality := fun _ _ _ ↦ AddCommGrpCat.hom_ext
                (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)) } }
      hom_inv_id := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))))
      inv_hom_id := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)))) }

/-- Canonical unit isomorphism `𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat (ZModULift k))) ≅
(constantSheaf _ _).obj (ModuleCat.of (ZModULift k) (ZModULift k))`. -/
@[expose] def equivGaloisUnitToConstIso (k : ℕ) :
    𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k))) ≅
      (constantSheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k))).obj
        (ModuleCat.of (ZModULift.{u} k) (ZModULift.{u} k)) :=
  Functor.Monoidal.εIso
    (presheafToSheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k)))

/-- **Mod-`k` Continuous-to-Equivariant-Galois `Ext` Isomorphism**:
`H^n_cont(H × G, M) ≃+ Ext^n_{Sheaf (equivGaloisTopology H G) (ModuleCat (ZModULift k))}(𝟙_, F_Λ M)`
for every `[NeZero k]`, `n : ℕ`, and discrete `ZModULift.{u} k`-representation `M` of `H × G`
(`\label{thm:sct-ccc-modext}`). -/
def contToEquivGaloisModExt (k : ℕ) [NeZero k] (n : ℕ)
    (M : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)) :
    continuousCohomology n (ofDiscreteModule ℤ (H × G) M.V) ≃+
      Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k))))
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M) n := by
  let e1 := contToEquivGaloisH H G n M.V
  let eIso : Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M.V)) n ≃+
      Sheaf.H ((forgetModSheaf.{u} (equivGaloisTopology H G) k).obj
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M)) n :=
    { toFun := Sheaf.H.map (forgetModDiscreteSheafIso H G k M).inv n
      invFun := Sheaf.H.map (forgetModDiscreteSheafIso H G k M).hom n
      left_inv := fun x ↦ by
        rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      right_inv := fun x ↦ by
        rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
      map_add' := map_add _ }
  let eMod := (AddEquiv.ofBijective
    (forgetModExt.{u} (equivGaloisTopology H G) k
      ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M) n)
    (forgetModExt_bijective.{u} (equivGaloisTopology H G) k
      ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M) n)).symm
  let eUnit : Ext.{u}
        ((constantSheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k))).obj
          (ModuleCat.of (ZModULift.{u} k) (ZModULift.{u} k)))
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M) n ≃+
      Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k))))
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M) n :=
    { toFun := (Ext.mk₀ (equivGaloisUnitToConstIso H G k).hom).precomp _ (zero_add n)
      invFun := (Ext.mk₀ (equivGaloisUnitToConstIso H G k).inv).precomp _ (zero_add n)
      left_inv := fun α ↦ by
        change (Ext.mk₀ (equivGaloisUnitToConstIso H G k).inv).comp
          ((Ext.mk₀ (equivGaloisUnitToConstIso H G k).hom).comp α (zero_add n)) (zero_add n) = α
        rw [← Ext.comp_assoc (Ext.mk₀ _) (Ext.mk₀ _) α (zero_add 0) (zero_add n) (zero_add n),
          Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
      right_inv := fun α ↦ by
        change (Ext.mk₀ (equivGaloisUnitToConstIso H G k).hom).comp
          ((Ext.mk₀ (equivGaloisUnitToConstIso H G k).inv).comp α (zero_add n)) (zero_add n) = α
        rw [← Ext.comp_assoc (Ext.mk₀ _) (Ext.mk₀ _) α (zero_add 0) (zero_add n) (zero_add n),
          Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
      map_add' := map_add _ }
  exact e1.trans (eIso.trans (eMod.trans eUnit))

/-- Helper characterizing `contToEquivGaloisModExt` via `forgetModExt`
(`\label{lem:sct-ccc-modext}`). -/
theorem forgetModExt_contToEquivGaloisModExt (k : ℕ) [NeZero k] (n : ℕ)
    (M : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G))
    (x : continuousCohomology n (ofDiscreteModule ℤ (H × G) M.V)) :
    forgetModExt.{u} (equivGaloisTopology H G) k
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M) n
        ((Ext.mk₀ (equivGaloisUnitToConstIso H G k).inv).comp
          (contToEquivGaloisModExt H G k n M x) (zero_add n)) =
      Sheaf.H.map (forgetModDiscreteSheafIso H G k M).inv n (contToEquivGaloisH H G n M.V x) := by
  dsimp only [contToEquivGaloisModExt, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  change forgetModExt.{u} (equivGaloisTopology H G) k _ n
      ((Ext.mk₀ (equivGaloisUnitToConstIso H G k).inv).comp
        ((Ext.mk₀ (equivGaloisUnitToConstIso H G k).hom).comp _ (zero_add n)) (zero_add n)) = _
  rw [← Ext.comp_assoc (Ext.mk₀ _) (Ext.mk₀ _) _ (zero_add 0) (zero_add n) (zero_add n),
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
  exact (AddEquiv.ofBijective (forgetModExt.{u} (equivGaloisTopology H G) k _ n)
    (forgetModExt_bijective.{u} (equivGaloisTopology H G) k _ n)).apply_symm_apply _

/-- Naturality of `contToEquivGaloisModExt` under any morphism `f : M₁ ⟶ M₂` of discrete
`ZModULift.{u} k`-representations (`\label{thm:sct-ccc-modext}`). -/
theorem contToEquivGaloisModExt_naturality (k : ℕ) [NeZero k] (n : ℕ)
    {M₁ M₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)}
    (f : M₁ ⟶ M₂)
    (x : continuousCohomology n (ofDiscreteModule ℤ (H × G) M₁.V)) :
    contToEquivGaloisModExt H G k n M₂
        (coeffMap (ofDiscreteModuleMap f.toLinearMap.toAddMonoidHom.toIntLinearMap
          fun p m ↦ DiscreteRep.equivariant f p m) n x) =
      (contToEquivGaloisModExt H G k n M₁ x).comp
        (Ext.mk₀ ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).map f)) (add_zero n) := by
  let uIso := equivGaloisUnitToConstIso H G k
  suffices h : forgetModExt.{u} (equivGaloisTopology H G) k _ n
      ((Ext.mk₀ uIso.inv).comp
        (contToEquivGaloisModExt H G k n M₂
          (coeffMap (ofDiscreteModuleMap f.toLinearMap.toAddMonoidHom.toIntLinearMap
            fun p m ↦ DiscreteRep.equivariant f p m) n x)) (zero_add n)) =
      forgetModExt.{u} (equivGaloisTopology H G) k _ n
        ((Ext.mk₀ uIso.inv).comp
          ((contToEquivGaloisModExt H G k n M₁ x).comp
            (Ext.mk₀ ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).map f)) (add_zero n))
          (zero_add n)) by
    have hinj := (forgetModExt_bijective.{u} (equivGaloisTopology H G) k _ n).1 h
    have hpre := congrArg (fun α ↦ (Ext.mk₀ uIso.hom).comp α (zero_add n)) hinj
    dsimp only [] at hpre
    rw [← Ext.comp_assoc (Ext.mk₀ uIso.hom) (Ext.mk₀ uIso.inv) _ (zero_add 0) (zero_add n)
        (zero_add n),
      ← Ext.comp_assoc (Ext.mk₀ uIso.hom) (Ext.mk₀ uIso.inv) _ (zero_add 0) (zero_add n)
        (zero_add n),
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.mk₀_id_comp] at hpre
    exact hpre
  rw [forgetModExt_contToEquivGaloisModExt,
    ← Ext.comp_assoc (Ext.mk₀ uIso.inv) (contToEquivGaloisModExt H G k n M₁ x) _
      (zero_add n) (add_zero n) (by lia),
    forgetModExt_naturality, forgetModExt_contToEquivGaloisModExt]
  let fEquiv : M₁.V →+[H × G] M₂.V :=
    { toFun := f.toLinearMap, map_zero' := map_zero f.toLinearMap,
      map_add' := map_add f.toLinearMap, map_smul' := fun p m ↦ DiscreteRep.equivariant f p m }
  refine (congrArg (Sheaf.H.map (forgetModDiscreteSheafIso H G k M₂).inv n)
    (contToEquivGaloisH_naturality H G n fEquiv x)).trans ?_
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
  congr 1

/-- Short complex of equivariant Galois `Λ`-module sheaves associated to a pair of morphisms
`f : M₁ ⟶ M₂`, `g : M₂ ⟶ M₃` with `g ∘ f = 0` (`\label{def:sct-ccc-mod-exact}`). -/
abbrev repShortComplex (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} Λ (H × G)} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hfg : ∀ m, g.toLinearMap (f.toLinearMap m) = 0) :
    ShortComplex (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :=
  ShortComplex.mk ((discreteToEquivGaloisSheaf H G Λ).map f)
    ((discreteToEquivGaloisSheaf H G Λ).map g)
    (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
      Subtype.ext (funext fun t ↦ hfg (s.1 t))))))

/-- `DiscreteShortExact` packaged from a short exact sequence of `DiscreteRep Λ (H × G)`
(`\label{def:sct-ccc-mod-exact}`). -/
abbrev repShortExact (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} Λ (H × G)} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.toLinearMap) (hg : Function.Surjective g.toLinearMap)
    (hex : Function.Exact f.toLinearMap g.toLinearMap) :
    DiscreteShortExact (H × G) M₁.V M₂.V M₃.V where
  incl := f.toLinearMap.toAddMonoidHom
  proj := g.toLinearMap.toAddMonoidHom
  incl_equivariant := fun p a ↦ DiscreteRep.equivariant f p a
  proj_equivariant := fun p b ↦ DiscreteRep.equivariant g p b
  incl_injective := hf
  proj_surjective := hg
  exact := hex

omit [DiscreteTopology H] in
/-- Exactness of `discreteToEquivGaloisSheaf H G Λ` on short exact sequences of discrete
`Λ`-linear `(H × G)`-modules (`\label{lem:sct-ccc-mod-exact}`). -/
theorem shortExact_discreteToEquivGaloisSheaf (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} Λ (H × G)} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hfg : ∀ m, g.toLinearMap (f.toLinearMap m) = 0) (hf : Function.Injective f.toLinearMap)
    (hg : Function.Surjective g.toLinearMap)
    (hex : Function.Exact f.toLinearMap g.toLinearMap) :
    (repShortComplex H G Λ f g hfg).ShortExact := by
  let Φ := (equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)
  let SC := repShortComplex H G Λ f g hfg
  let SC_mod : ShortComplex (ModuleCat.{u} Λ) :=
    ShortComplex.mk (ModuleCat.ofHom f.toLinearMap) (ModuleCat.ofHom g.toLinearMap)
      (ModuleCat.hom_ext (LinearMap.ext hfg))
  have hSC_mod : SC_mod.ShortExact :=
    ShortComplex.ShortExact.mk'
      ((ShortComplex.moduleCat_exact_iff SC_mod).2 fun x hx ↦ (hex x).1 hx)
      ((ModuleCat.mono_iff_injective _).2 hf)
      ((ModuleCat.epi_iff_surjective _).2 hg)
  let e : SC.map Φ ≅ SC_mod :=
    ShortComplex.isoMk
      (equivGaloisPointFiberIso H G Λ M₁)
      (equivGaloisPointFiberIso H G Λ M₂)
      (equivGaloisPointFiberIso H G Λ M₃)
      (equivGaloisPointFiberIso_naturality H G Λ f).symm
      (equivGaloisPointFiberIso_naturality H G Λ g).symm
  have hMapSE : (SC.map Φ).ShortExact := ShortComplex.shortExact_of_iso e.symm hSC_mod
  have hRefl : Φ.ReflectsIsomorphisms := ⟨fun α hα ↦ isIso_of_isIso_equivGaloisPoint H G Λ α hα⟩
  have hMono : Mono SC.f := Functor.mono_of_mono_map Φ (show Mono (Φ.map SC.f) from hMapSE.mono_f)
  have hEpi : Epi SC.g := Functor.epi_of_epi_map Φ (show Epi (Φ.map SC.g) from hMapSE.epi_g)
  have hEx : SC.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    have hMapZero : IsZero (SC.map Φ).homology :=
      (ShortComplex.exact_iff_isZero_homology _).mp hMapSE.exact
    have hFibZero : IsZero (Φ.obj SC.homology) := hMapZero.of_iso (SC.mapHomologyIso Φ).symm
    have hIso0 : IsIso (0 : SC.homology ⟶
        (0 : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))) := by
      apply isIso_of_isIso_equivGaloisPoint H G Λ
      rw [Functor.map_zero]
      have h0 : IsZero (Φ.obj (0 : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))) :=
        Functor.map_isZero _ (Limits.isZero_zero _)
      have heq : (0 : Φ.obj SC.homology ⟶ _) = (hFibZero.iso h0).hom := hFibZero.eq_of_src _ _
      rw [heq]; exact (hFibZero.iso h0).isIso_hom
    exact (Limits.isZero_zero _).of_iso (asIso (0 : SC.homology ⟶ 0))
  exact ShortComplex.ShortExact.mk' hEx hMono hEpi

/-- Connecting-map compatibility of `contToEquivGaloisModExt`:
`Θ (n + 1) M₁ (lcDelta S n c) = (Θ n M₃ c).comp hSC.extClass rfl`
(`\label{thm:sct-ccc-mod-delta}`). -/
theorem contToEquivGaloisModExt_lcDelta (k : ℕ) [NeZero k] (n : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hfg : ∀ m, g.toLinearMap (f.toLinearMap m) = 0)
    (hf : Function.Injective f.toLinearMap) (hg : Function.Surjective g.toLinearMap)
    (hex : Function.Exact f.toLinearMap g.toLinearMap)
    (c : continuousCohomology n (ofDiscreteModule ℤ (H × G) M₃.V)) :
    let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
    contToEquivGaloisModExt H G k (n + 1) M₁
        (lcDelta (repShortExact H G (ZModULift.{u} k) f g hf hg hex) n c) =
      (contToEquivGaloisModExt H G k n M₃ c).comp
        (shortExact_discreteToEquivGaloisSheaf H G (ZModULift.{u} k) f g hfg hf hg hex).extClass
        rfl := by
  let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
  let S := repShortExact H G (ZModULift.{u} k) f g hf hg hex
  let SC := repShortComplex H G (ZModULift.{u} k) f g hfg
  let hSC := shortExact_discreteToEquivGaloisSheaf H G (ZModULift.{u} k) f g hfg hf hg hex
  let uIso := equivGaloisUnitToConstIso H G k
  suffices h : forgetModExt.{u} (equivGaloisTopology H G) k _ (n + 1)
      ((Ext.mk₀ uIso.inv).comp
        (contToEquivGaloisModExt H G k (n + 1) M₁ (lcDelta S n c)) (zero_add (n + 1))) =
      forgetModExt.{u} (equivGaloisTopology H G) k _ (n + 1)
        ((Ext.mk₀ uIso.inv).comp
          ((contToEquivGaloisModExt H G k n M₃ c).comp hSC.extClass rfl) (zero_add (n + 1))) by
    have hinj := (forgetModExt_bijective.{u} (equivGaloisTopology H G) k _ (n + 1)).1 h
    have hpre := congrArg (fun α ↦ (Ext.mk₀ uIso.hom).comp α (zero_add (n + 1))) hinj
    dsimp only [] at hpre
    rw [← Ext.comp_assoc (Ext.mk₀ uIso.hom) (Ext.mk₀ uIso.inv) _ (zero_add 0) (zero_add (n + 1))
        (zero_add (n + 1)),
      ← Ext.comp_assoc (Ext.mk₀ uIso.hom) (Ext.mk₀ uIso.inv) _ (zero_add 0) (zero_add (n + 1))
        (zero_add (n + 1)),
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.mk₀_id_comp] at hpre
    exact hpre
  rw [forgetModExt_contToEquivGaloisModExt,
    ← Ext.comp_assoc (Ext.mk₀ uIso.inv) (contToEquivGaloisModExt H G k n M₃ c) hSC.extClass
      (zero_add n) rfl (by lia),
    forgetModExt_δ.{u} (equivGaloisTopology H G) k hSC n,
    forgetModExt_contToEquivGaloisModExt, contToEquivGaloisH_lcDelta H G n S c]
  let eSC : discreteShortExactToAbSheafShortComplex H G S ≅
      SC.map (forgetModSheaf.{u} (equivGaloisTopology H G) k) :=
    ShortComplex.isoMk
      (forgetModDiscreteSheafIso H G k M₁).symm
      (forgetModDiscreteSheafIso H G k M₂).symm
      (forgetModDiscreteSheafIso H G k M₃).symm
      (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)))))
      (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)))))
  exact (Sheaf.H.δ_naturality n (n + 1) rfl
    (shortExact_discreteToEquivGaloisAbSheaf H G S)
    (hSC.map_of_exact (forgetModSheaf.{u} (equivGaloisTopology H G) k)) eSC.hom
    (contToEquivGaloisH H G n M₃.V c)).symm

end ModExtComparison

/-! ### 2. All-Degree Yoneda Cup-Product Compatibility -/

section YonedaCupCompatibility

private def modSmoothCoindRep (k : ℕ) (E : ModuleCat.{u} (ZModULift.{u} k)) :
    DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G) := by
  exact
    { V := SmoothCoind H G E
      addCommGroup := inferInstance
      module := instModuleSmoothCoind (ZModULift.{u} k) H G E
      topologicalSpace := inferInstance
      discreteTopology := inferInstance
      distribMulAction := inferInstance
      smulCommClass := instSMulCommClassSmoothCoind (ZModULift.{u} k) H G E
      continuousSMulRing := ⟨continuous_of_discreteTopology⟩
      continuousSMul := inferInstance }

private def modSmoothCoindQuotRep (k : ℕ)
    (M : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G))
    (E : ModuleCat.{u} (ZModULift.{u} k))
    (ι : @LinearMap (ZModULift.{u} k) (ZModULift.{u} k) _ _ (RingHom.id _) M.V E
      M.addCommGroup.toAddCommMonoid _ M.module _) :
    DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G) := by
  let Q := SmoothCoindQuot (H := H) (G := G) ι.toAddMonoidHom
  have hsmul_mem : ∀ (c : ZModULift.{u} k) (x : SmoothCoind H G E),
      x ∈ (toSmoothCoind (H := H) (G := G) ι.toAddMonoidHom).toAddMonoidHom.range →
      c • x ∈ (toSmoothCoind (H := H) (G := G) ι.toAddMonoidHom).toAddMonoidHom.range := by
    rintro c _ ⟨m, rfl⟩
    refine ⟨c • m, SmoothCoind.ext_eval fun g' h' ↦ ?_⟩
    change ι ((h', g') • (c • m)) = c • ι ((h', g') • m)
    rw [smul_comm, map_smul]
  let mQ : Module (ZModULift.{u} k) Q :=
    { smul := fun c q ↦ ⟨QuotientAddGroup.lift _
        ((QuotientAddGroup.mk' _).comp
          ({ toFun := fun x : SmoothCoind H G E ↦ c • x
             map_zero' := smul_zero c
             map_add' := smul_add c } : SmoothCoind H G E →+ SmoothCoind H G E))
        (fun x hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hsmul_mem c x hx)) q.toQuot⟩
      one_smul := fun ⟨q⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (one_smul _ x)
      mul_smul := fun c₁ c₂ ⟨q⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (mul_smul c₁ c₂ x)
      smul_zero := fun c ↦ congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (smul_zero c)
      smul_add := fun c ⟨q₁⟩ ⟨q₂⟩ ↦ by
        obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
        obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
        exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (smul_add c x₁ x₂)
      add_smul := fun c₁ c₂ ⟨q⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (add_smul c₁ c₂ x)
      zero_smul := fun ⟨q⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (zero_smul _ x) }
  exact
    { V := Q
      addCommGroup := inferInstance
      module := mQ
      topologicalSpace := inferInstance
      discreteTopology := inferInstance
      distribMulAction := inferInstance
      smulCommClass := @SMulCommClass.mk _ _ _ _ mQ.toSMul fun p c ⟨q⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (smul_comm p c x)
      continuousSMulRing := ⟨continuous_of_discreteTopology⟩
      continuousSMul := inferInstance }

/-- Universal tensor pairing `M₁ × M₂ → M₁ ⊗_Λ M₂` as a `TopPairing` over `ℤ`
(`\label{def:sct-ccc-cup}`). -/
def tensorTopPairing (k : ℕ)
    (M₁ M₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)) :
    let M₁₂ := discreteTensor H G (ZModULift.{u} k) M₁ M₂
    TopPairing (ofDiscreteModule ℤ (H × G) M₁.V) (ofDiscreteModule ℤ (H × G) M₂.V)
      (ofDiscreteModule ℤ (H × G) M₁₂.V) := by
  let M₁₂ := discreteTensor H G (ZModULift.{u} k) M₁ M₂
  exact ofDiscreteModulePairing
    (AddMonoidHom.mk' (fun m₁ : M₁.V ↦ AddMonoidHom.mk' (fun m₂ : M₂.V ↦
      (m₁ ⊗ₜ[ZModULift.{u} k] m₂ : M₁₂.V)) (fun _ _ ↦ TensorProduct.tmul_add _ _ _))
      (fun _ _ ↦ AddMonoidHom.ext fun _ ↦ TensorProduct.add_tmul _ _ _))
    (fun p m₁ m₂ ↦ (TensorProduct.map_tmul (M₁.ρ p) (M₂.ρ p) m₁ m₂).symm)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
@[simp] lemma tensorTopPairing_bil (k : ℕ)
    (M₁ M₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)) (m₁ : M₁.V) (m₂ : M₂.V) :
    (tensorTopPairing H G k M₁ M₂).bil m₁ m₂ =
      (m₁ ⊗ₜ[ZModULift.{u} k] m₂ : (discreteTensor H G (ZModULift.{u} k) M₁ M₂).V) := by
  exact ofDiscreteModulePairing_bil_apply _ _ m₁ m₂

private lemma ext_zsmul_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {X Y Z : C} {p q r : ℕ} (h : p + q = r) (z : ℤ)
    (α : Ext.{u} X Y p) (β : Ext.{u} Y Z q) :
    (z • α).comp β h = z • (α.comp β h) :=
  map_zsmul (Ext.postcomp β X h) z α

/-- Degree-`0` unit normalization: `contToEquivGaloisModExt` sends `1 ∈ H^0_cont(H × G, Λ)` to
`Ext.mk₀ (discreteToEquivGaloisSheafUnitIso H G Λ).hom` (`\label{lem:sct-ccc-unit}`). -/
theorem contToEquivGaloisModExt_one (k : ℕ) [NeZero k] :
    let Mtriv := discreteTrivialRep H G (ZModULift.{u} k)
    contToEquivGaloisModExt H G k 0 Mtriv
        (degreeZeroClass (ofDiscreteModule ℤ (H × G) Mtriv.V) (1 : ZModULift.{u} k) fun _ ↦ rfl) =
      Ext.mk₀ (discreteToEquivGaloisSheafUnitIso H G (ZModULift.{u} k)).hom := by
  let Λ := ZModULift.{u} k
  let Mtriv := discreteTrivialRep H G Λ
  let uIso := equivGaloisUnitToConstIso H G k
  suffices hfg : forgetModExt.{u} (equivGaloisTopology H G) k _ 0
      ((Ext.mk₀ uIso.inv).comp
        (contToEquivGaloisModExt H G k 0 Mtriv
          (degreeZeroClass (ofDiscreteModule ℤ (H × G) Mtriv.V) (1 : Λ) fun _ ↦ rfl))
        (zero_add 0)) =
      forgetModExt.{u} (equivGaloisTopology H G) k _ 0
        ((Ext.mk₀ uIso.inv).comp
          (Ext.mk₀ (discreteToEquivGaloisSheafUnitIso H G Λ).hom) (zero_add 0)) by
    have hinj := (forgetModExt_bijective.{u} (equivGaloisTopology H G) k _ 0).1 hfg
    have hpre := congrArg (fun α ↦ (Ext.mk₀ uIso.hom).comp α (zero_add 0)) hinj
    rw [← Ext.comp_assoc (Ext.mk₀ uIso.hom) (Ext.mk₀ uIso.inv) _ (zero_add 0) (zero_add 0)
        (zero_add 0),
      ← Ext.comp_assoc (Ext.mk₀ uIso.hom) (Ext.mk₀ uIso.inv) _ (zero_add 0) (zero_add 0)
        (zero_add 0),
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.mk₀_id_comp] at hpre
    exact hpre
  rw [forgetModExt_contToEquivGaloisModExt]
  rw [Ext.mk₀_comp_mk₀]
  let oneM : Mtriv.V := (1 : Λ)
  have h0 : contToEquivGaloisH H G 0 Mtriv.V
      (degreeZeroClass (ofDiscreteModule ℤ (H × G) Mtriv.V) oneM fun _ ↦ rfl) =
      Ext.mk₀ (invToAbSheafHom H G oneM fun _ ↦ rfl) := by
    rw [contToEquivGaloisH_zero]
    exact contToEquivGaloisHZero_degreeZeroClass H G oneM fun _ ↦ rfl
  rw [h0]
  apply Ext.addEquiv₀.injective
  rw [Sheaf.H.addEquiv₀_map, ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply,
    forgetModExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, ← Ext.addEquiv₀_symm_apply,
    AddEquiv.apply_symm_apply]
  apply ((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
    _ _).injective
  ext T z
  refine Subtype.ext (funext fun t ↦ ?_)
  have hunit_app :
      (((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).homEquiv _ _
        (uIso.inv ≫ (discreteToEquivGaloisSheafUnitIso H G Λ).hom)).app T
        (ULift.up (1 : ZMod k))).1 t = (1 : Λ) := by
    have hcomp : uIso.inv ≫ (discreteToEquivGaloisSheafUnitIso H G Λ).hom =
        ((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).homEquiv
          (𝟙_ ((EquivGaloisSite H G)ᵒᵖ ⥤ ModuleCat.{u} Λ))
          ((discreteToEquivGaloisSheaf H G Λ).obj (discreteTrivialRep H G Λ))).symm
          { app := fun _ ↦ ModuleCat.ofHom
              { toFun := fun c : Λ ↦ ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
                map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
                map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
            naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
              Subtype.ext (funext fun _ ↦ rfl)) } := by
      rw [discreteToEquivGaloisSheaf_unitIso_hom]
      have hηε : uIso.inv ≫
          Functor.LaxMonoidal.ε (presheafToSheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) =
          𝟙 _ :=
        Functor.Monoidal.η_ε (presheafToSheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hηε).trans (Category.id_comp _))
    exact congrArg (fun τ ↦ (τ.app T (ULift.up (1 : ZMod k))).1 t)
      ((congrArg ((sheafificationAdjunction (equivGaloisTopology H G) (ModuleCat.{u} Λ)).homEquiv
        _ _) hcomp).trans (Equiv.apply_symm_apply _ _))
  have hzz : z = z.down • ULift.up (1 : ℤ) := ULift.ext (mul_one z.down).symm
  have hL : (((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
      _ _ (invToAbSheafHom H G oneM (fun _ ↦ rfl) ≫
        (forgetModDiscreteSheafIso H G k Mtriv).inv)).app T z).1 t = z.down • (1 : Λ) := by
    rw [Adjunction.homEquiv_naturality_right]
    exact invToAbSheafHom_homEquiv_apply H G oneM (fun _ ↦ rfl) T z t
  let φR := forgetModUnitMap.{u} (equivGaloisTopology H G) k ≫
    (forgetModSheaf.{u} (equivGaloisTopology H G) k).map
      (uIso.inv ≫ (discreteToEquivGaloisSheafUnitIso H G Λ).hom)
  have hR : (((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
      _ _ φR).app T z).1 t = z.down • (1 : Λ) := by
    have hsm : (((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
        _ _ φR).app T z).1 t =
        z.down • (((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
          _ _ φR).app T (ULift.up (1 : ℤ))).1 t := by
      conv_lhs => rw [hzz]
      rw [map_zsmul]
      rfl
    rw [hsm]
    congr 1
    dsimp only [φR]
    rw [forgetModUnitMap_homEquiv_comp_app]
    have h1 : (ULift.up ((1 : ℤ) : ZMod k) : ZModULift.{u} k) = ULift.up (1 : ZMod k) :=
      ULift.ext Int.cast_one
    rw [h1]
    exact hunit_app
  exact hL.trans hR.symm

private lemma contToEquivGaloisModExt_cup_tensor_zero (k : ℕ) [NeZero k] (p : ℕ)
    (M₁ M₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G))
    (hFlat : @Module.Flat (ZModULift.{u} k) M₁.V _ M₁.addCommGroup.toAddCommMonoid M₁.module)
    (x : continuousCohomology p (ofDiscreteModule ℤ (H × G) M₁.V))
    (y : continuousCohomology 0 (ofDiscreteModule ℤ (H × G) M₂.V)) :
    let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
    let M₁₂ := discreteTensor H G (ZModULift.{u} k) M₁ M₂
    contToEquivGaloisModExt H G k (p + 0) M₁₂ ((tensorTopPairing H G k M₁ M₂).cup p 0 x y) =
      (-1 : ℤ) ^ (p * 0) •
        (yonedaExtCup (ZModULift.{u} k)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂)
          rfl (contToEquivGaloisModExt H G k p M₁ x) (contToEquivGaloisModExt H G k 0 M₂ y)).comp
          (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom)
          (add_zero (p + 0)) := by
  let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
  let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
  let Λ := ZModULift.{u} k
  let M₁₂ := discreteTensor H G Λ M₁ M₂
  simp only [Nat.mul_zero, pow_zero, one_zsmul]
  let m₂ : (ofDiscreteModule ℤ (H × G) M₂.V).ρ.invariants :=
    (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H × G) M₂.V)).hom y
  let v₂ : M₂.V := m₂.1
  have hv₂ : ∀ p : H × G, p • v₂ = v₂ := fun p ↦
    (ofDiscreteModule_ρ_apply_apply p v₂).symm.trans (m₂.2 p)
  have hy : y = degreeZeroClass (ofDiscreteModule ℤ (H × G) M₂.V) v₂ m₂.2 := by
    apply (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H × G) M₂.V))
      |>.toContinuousLinearEquiv.toEquiv.injective
    apply Subtype.ext
    exact (coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ (H × G) M₂.V)
      v₂ m₂.2).symm
  let rRep : M₁ ⟶ M₁₂ :=
    { toLinearMap :=
        { toFun := fun m₁ ↦ (m₁ ⊗ₜ[Λ] v₂ : M₁₂.V)
          map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _
          map_smul' := fun _ _ ↦ TensorProduct.smul_tmul' _ _ _ }
      isIntertwining' := fun p ↦ LinearMap.ext fun m₁ ↦ by
        change (M₁.ρ p m₁) ⊗ₜ[Λ] v₂ = (TensorProduct.map (M₁.ρ p) (M₂.ρ p)) (m₁ ⊗ₜ[Λ] v₂)
        rw [TensorProduct.map_tmul]
        exact congrArg (M₁.ρ p m₁ ⊗ₜ[Λ] ·) (hv₂ p).symm }
  let Mtriv := discreteTrivialRep H G Λ
  let val : Mtriv.V → Λ := id
  let oneM : Mtriv.V := (1 : Λ)
  let Punit : TopPairing (ofDiscreteModule ℤ (H × G) M₁.V)
      (ofDiscreteModule ℤ (H × G) Mtriv.V) (ofDiscreteModule ℤ (H × G) M₁.V) :=
    ofDiscreteModulePairing
      (AddMonoidHom.mk' (fun m₁ : M₁.V ↦ AddMonoidHom.mk' (fun c : Mtriv.V ↦ val c • m₁)
          (fun _ _ ↦ add_smul _ _ _))
        (fun _ _ ↦ AddMonoidHom.ext fun _ ↦ smul_add _ _ _))
      (fun p m₁ c ↦ (smul_comm p (val c) m₁).symm)
  let g₂ : Mtriv ⟶ M₂ :=
    { toLinearMap :=
        { toFun := fun c : Mtriv.V ↦ val c • v₂
          map_add' := fun _ _ ↦ add_smul _ _ _
          map_smul' := fun _ _ ↦ mul_smul _ _ _ }
      isIntertwining' := fun p ↦ LinearMap.ext fun c ↦ by
        change val c • v₂ = p • (val c • v₂)
        rw [smul_comm, hv₂ p] }
  have hg₂_zero : coeffMap (ofDiscreteModuleMap g₂.toLinearMap.toAddMonoidHom.toIntLinearMap
      fun p c ↦ DiscreteRep.equivariant g₂ p c) 0
      (degreeZeroClass (ofDiscreteModule ℤ (H × G) Mtriv.V) oneM fun _ ↦ rfl) = y := by
    rw [hy]
    apply (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H × G) M₂.V))
      |>.toContinuousLinearEquiv.toEquiv.injective
    apply Subtype.ext
    have h1 := ConcreteCategory.congr_hom (coeffMap_comp_zeroIso_hom
      (ofDiscreteModuleMap g₂.toLinearMap.toAddMonoidHom.toIntLinearMap
        fun p c ↦ DiscreteRep.equivariant g₂ p c))
      (degreeZeroClass (ofDiscreteModule ℤ (H × G) Mtriv.V) oneM fun _ ↦ rfl)
    simp only [ConcreteCategory.comp_apply] at h1
    refine (congrArg Subtype.val h1).trans ?_
    have hv1 := coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ (H × G) Mtriv.V)
      oneM (fun _ ↦ rfl)
    have hv2 := coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ (H × G) M₂.V)
      v₂ m₂.2
    exact (congrArg g₂.toLinearMap hv1).trans ((one_smul Λ v₂).trans hv2.symm)
  have hcup0 : (tensorTopPairing H G k M₁ M₂).cup p 0 x y =
      coeffMap (ofDiscreteModuleMap rRep.toLinearMap.toAddMonoidHom.toIntLinearMap
        fun g m₁ ↦ DiscreteRep.equivariant rRep g m₁) p x := by
    rw [← hg₂_zero]
    have hnat := Punit.cup_coeffMap (tensorTopPairing H G k M₁ M₂)
      (𝟙 (ofDiscreteModule ℤ (H × G) M₁.V))
      (ofDiscreteModuleMap g₂.toLinearMap.toAddMonoidHom.toIntLinearMap
        fun g c ↦ DiscreteRep.equivariant g₂ g c)
      (ofDiscreteModuleMap rRep.toLinearMap.toAddMonoidHom.toIntLinearMap
        fun g m₁ ↦ DiscreteRep.equivariant rRep g m₁)
      (fun (m₁ : M₁.V) (c : Mtriv.V) ↦
        (ofDiscreteModuleMap_hom_apply rRep.toLinearMap.toAddMonoidHom.toIntLinearMap
          (fun g m₁ ↦ DiscreteRep.equivariant rRep g m₁) (Punit.bil m₁ c)).trans <|
        (congrArg rRep.toLinearMap (ofDiscreteModulePairing_bil_apply _ _ m₁ c)).trans <|
        (TensorProduct.smul_tmul (val c) m₁ v₂).trans <|
        ((tensorTopPairing_bil H G k M₁ M₂ m₁ (val c • v₂)).symm.trans <|
        congrArg ((tensorTopPairing H G k M₁ M₂).bil m₁)
          (ofDiscreteModuleMap_hom_apply g₂.toLinearMap.toAddMonoidHom.toIntLinearMap
            (fun g c ↦ DiscreteRep.equivariant g₂ g c) c).symm))
      p 0 x (degreeZeroClass (ofDiscreteModule ℤ (H × G) Mtriv.V) oneM fun _ ↦ rfl)
    rw [coeffMap_id, Punit.cup_one_right oneM
      (fun m₁ : M₁.V ↦ (ofDiscreteModulePairing_bil_apply _ _ m₁ oneM).trans (one_smul Λ m₁))
      (fun _ ↦ rfl) p x] at hnat
    exact hnat.symm
  have hθ0 : contToEquivGaloisModExt H G k 0 M₂ y =
      Ext.mk₀ ((discreteToEquivGaloisSheafUnitIso H G Λ).hom ≫
        (discreteToEquivGaloisSheaf H G Λ).map g₂) := by
    rw [← hg₂_zero, contToEquivGaloisModExt_naturality H G k 0 g₂,
      contToEquivGaloisModExt_one H G k, Ext.mk₀_comp_mk₀]
  refine (congrArg (contToEquivGaloisModExt H G k p M₁₂) hcup0).trans
    ((contToEquivGaloisModExt_naturality H G k p rRep x).trans ?_)
  rw [hθ0, yonedaExtCup_apply,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]
  congr 1; congr 1
  apply hom_ext_of_equivGaloisPoint H G Λ
  let Φ := (equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)
  let F₁ := (discreteToEquivGaloisSheaf H G Λ).obj M₁
  let F₂ := (discreteToEquivGaloisSheaf H G Λ).obj M₂
  let g₂M : 𝟙_ (ModuleCat.{u} Λ) ⟶ ModuleCat.of Λ M₂.V := ModuleCat.ofHom g₂.toLinearMap
  let rM : ModuleCat.of Λ M₁.V ⟶ ModuleCat.of Λ M₁.V ⊗ ModuleCat.of Λ M₂.V :=
    ModuleCat.ofHom rRep.toLinearMap
  apply (cancel_mono (equivGaloisPointTensorFiberHom H G Λ M₁ M₂)).mp
  have hRHS : Φ.map ((discreteToEquivGaloisSheaf H G Λ).map rRep) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₂ =
      (equivGaloisPointFiberIso H G Λ M₁).hom ≫ rM :=
    equivGaloisPointFiberIso_naturality H G Λ rRep
  rw [hRHS]
  have hρ : Φ.map (ρ_ F₁).inv ≫ Functor.OplaxMonoidal.δ Φ F₁ (𝟙_ _) =
      (ρ_ (Φ.obj F₁)).inv ≫ (Φ.obj F₁ ◁ Functor.LaxMonoidal.ε Φ) := by
    rw [Functor.OplaxMonoidal.oplax_right_unitality Φ F₁, Category.assoc, Category.assoc,
      ← whiskerLeft_comp, Functor.Monoidal.η_ε, whiskerLeft_id, Category.comp_id]
  have hNatg : Φ.map ((discreteToEquivGaloisSheaf H G Λ).map g₂) ≫
      (equivGaloisPointFiberIso H G Λ M₂).hom =
      equivGaloisPointTrivialFiberHom H G Λ ≫ g₂M :=
    equivGaloisPointFiberIso_naturality H G Λ g₂
  have hμ : Φ.map (discreteToEquivGaloisSheafTensorIso H G Λ M₁ M₂).hom ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₂ =
      Functor.OplaxMonoidal.δ Φ F₁ F₂ ≫
        ((equivGaloisPointFiberIso H G Λ M₁).hom ⊗ₘ
          (equivGaloisPointFiberIso H G Λ M₂).hom) := by
    apply (cancel_epi (Functor.LaxMonoidal.μ Φ F₁ F₂)).mp
    rw [← Category.assoc (Functor.LaxMonoidal.μ Φ F₁ F₂) (Functor.OplaxMonoidal.δ Φ F₁ F₂),
      Functor.Monoidal.μ_δ, Category.id_comp]
    exact equivGaloisPoint_map_tensorHom H G Λ M₁ M₂
  have hstep : (Functor.LaxMonoidal.ε Φ ≫
      Φ.map (discreteToEquivGaloisSheafUnitIso H G Λ).hom ≫
      Φ.map ((discreteToEquivGaloisSheaf H G Λ).map g₂)) ≫
      (equivGaloisPointFiberIso H G Λ M₂).hom = g₂M := by
    rw [Category.assoc, Category.assoc, hNatg, ← Category.assoc (Φ.map _),
      discreteToEquivGaloisSheaf_unitIso_hom, equivGaloisPoint_map_unitHom H G Λ,
      ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]
  have hLHS : Φ.map ((ρ_ F₁).inv ≫
        (F₁ ◁ ((discreteToEquivGaloisSheafUnitIso H G Λ).hom ≫
          (discreteToEquivGaloisSheaf H G Λ).map g₂)) ≫
        (discreteToEquivGaloisSheafTensorIso H G Λ M₁ M₂).hom) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₂ =
      (ρ_ (Φ.obj F₁)).inv ≫ ((equivGaloisPointFiberIso H G Λ M₁).hom ⊗ₘ g₂M) := by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hμ,
      ← Category.assoc (Φ.map (F₁ ◁ _)),
      (Functor.OplaxMonoidal.δ_natural_right Φ F₁
        ((discreteToEquivGaloisSheafUnitIso H G Λ).hom ≫
          (discreteToEquivGaloisSheaf H G Λ).map g₂)).symm,
      Category.assoc (Functor.OplaxMonoidal.δ Φ F₁ _),
      ← Category.assoc (Φ.map (ρ_ F₁).inv) (Functor.OplaxMonoidal.δ Φ F₁ _),
      hρ, Category.assoc,
      ← Category.assoc (Φ.obj F₁ ◁ _), ← whiskerLeft_comp, Functor.map_comp,
      MonoidalCategory.whiskerLeft_comp_tensorHom, hstep]
  change (equivGaloisPointFiberIso H G Λ M₁).hom ≫ rM =
    Φ.map (((ρ_ F₁).inv ≫
      (F₁ ◁ ((discreteToEquivGaloisSheafUnitIso H G Λ).hom ≫
        (discreteToEquivGaloisSheaf H G Λ).map g₂))) ≫
      (discreteToEquivGaloisSheafTensorIso H G Λ M₁ M₂).hom) ≫
      equivGaloisPointTensorFiberHom H G Λ M₁ M₂
  rw [Category.assoc (ρ_ F₁).inv, hLHS]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  change ((equivGaloisPointFiberIso H G Λ M₁).hom z) ⊗ₜ[Λ] v₂ =
    ((equivGaloisPointFiberIso H G Λ M₁).hom z) ⊗ₜ[Λ] ((1 : Λ) • v₂)
  rw [one_smul]

private lemma cup_tensor_succ_extStep (k : ℕ) (p q : ℕ)
    (M₁ M₂ I₂ Q₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G))
    [Module.Flat (ZModULift.{u} k) M₁.V]
    (f₂ : M₂ ⟶ I₂) (g₂ : I₂ ⟶ Q₂)
    (hfg₂ : ∀ m, g₂.toLinearMap (f₂.toLinearMap m) = 0)
    (fT : discreteTensor H G (ZModULift.{u} k) M₁ M₂ ⟶
      discreteTensor H G (ZModULift.{u} k) M₁ I₂)
    (gT : discreteTensor H G (ZModULift.{u} k) M₁ I₂ ⟶
      discreteTensor H G (ZModULift.{u} k) M₁ Q₂)
    (hfgT : ∀ z, gT.toLinearMap (fT.toLinearMap z) = 0)
    (hfT_eq : ∀ (a : M₁.V) (b : M₂.V),
      fT.toLinearMap (a ⊗ₜ[ZModULift.{u} k] b) = a ⊗ₜ[ZModULift.{u} k] f₂.toLinearMap b)
    (hgT_eq : ∀ (a : M₁.V) (b : I₂.V),
      gT.toLinearMap (a ⊗ₜ[ZModULift.{u} k] b) = a ⊗ₜ[ZModULift.{u} k] g₂.toLinearMap b)
    (hSC₂ : (repShortComplex H G (ZModULift.{u} k) f₂ g₂ hfg₂).ShortExact)
    (hSCT : (repShortComplex H G (ZModULift.{u} k) fT gT hfgT).ShortExact)
    (α : Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k))))
      ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁) p)
    (β : Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} (ZModULift.{u} k))))
      ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj Q₂) q) :
    ((yonedaExtCup (ZModULift.{u} k)
      ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
      ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj Q₂)
      rfl α β).comp
      (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ Q₂).hom)
      (add_zero (p + q))).comp hSCT.extClass rfl =
      (yonedaExtCup (ZModULift.{u} k)
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂)
        rfl α (β.comp hSC₂.extClass rfl)).comp
        (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom)
        (add_zero (p + (q + 1))) := by
  let F₁ := (discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁
  let eTenSC : (repShortComplex H G (ZModULift.{u} k) f₂ g₂ hfg₂).map (tensorLeft F₁) ≅
      repShortComplex H G (ZModULift.{u} k) fT gT hfgT := ShortComplex.isoMk
    (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂)
    (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ I₂)
    (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ Q₂)
    (discreteToEquivGaloisSheaf_tensorIso_naturality_right H G (ZModULift.{u} k)
      M₁ f₂ fT hfT_eq).symm
    (discreteToEquivGaloisSheaf_tensorIso_naturality_right H G (ZModULift.{u} k)
      M₁ g₂ gT hgT_eq).symm
  have hnatExt : (hSC₂.extClass.mapExactFunctor (tensorLeft F₁)).comp
      (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom)
      (add_zero 1) =
      (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ Q₂).hom).comp
        hSCT.extClass (zero_add 1) := by
    have h1 := ShortComplex.ShortExact.extClass_naturality
      (hSC₂.map_of_exact (tensorLeft F₁)) hSCT eTenSC.hom
    rw [← Ext.mapExactFunctor_extClass] at h1
    exact h1
  have hmid : (yonedaExtCup (ZModULift.{u} k) F₁
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj Q₂) rfl α β).comp
      (hSC₂.extClass.mapExactFunctor (tensorLeft F₁)) (Nat.add_assoc p q 1) =
      yonedaExtCup (ZModULift.{u} k) F₁
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂) rfl α
        (β.comp hSC₂.extClass rfl) := by
    rw [yonedaExtCup_apply, yonedaExtCup_apply, Ext.mapExactFunctor_comp]
    refine (Ext.comp_assoc α
      ((Ext.mk₀ (ρ_ F₁).inv).comp (β.mapExactFunctor (tensorLeft F₁)) (zero_add q))
      (hSC₂.extClass.mapExactFunctor (tensorLeft F₁)) rfl rfl (Nat.add_assoc p q 1)).trans ?_
    exact congrArg (α.comp · rfl)
      (Ext.comp_assoc (Ext.mk₀ (ρ_ F₁).inv) (β.mapExactFunctor (tensorLeft F₁))
        (hSC₂.extClass.mapExactFunctor (tensorLeft F₁)) (zero_add q) rfl (zero_add (q + 1)))
  refine (Ext.comp_assoc _ _ _ (add_zero (p + q)) (zero_add 1) (Nat.add_assoc p q 1)).trans ?_
  refine (congrArg ((yonedaExtCup (ZModULift.{u} k) F₁
    ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj Q₂) rfl α β).comp ·
    (Nat.add_assoc p q 1)) hnatExt.symm).trans ?_
  refine (Ext.comp_assoc _ _ _ (Nat.add_assoc p q 1) (add_zero 1)
    (add_zero (p + (q + 1)))).symm.trans ?_
  exact congrArg (·.comp
    (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom)
    (add_zero (p + (q + 1)))) hmid

private def lTensorRepHom (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
    (M₁ : DiscreteRep.{u, u, u} Λ (H × G)) {A B : DiscreteRep.{u, u, u} Λ (H × G)} (f : A ⟶ B) :
    discreteTensor H G Λ M₁ A ⟶ discreteTensor H G Λ M₁ B where
  toLinearMap := TensorProduct.map LinearMap.id f.toLinearMap
  isIntertwining' p := TensorProduct.ext' fun a b ↦ by
    change (M₁.ρ p a) ⊗ₜ[Λ] (f.toLinearMap (A.ρ p b)) =
      TensorProduct.map (M₁.ρ p) (B.ρ p) (a ⊗ₜ[Λ] f.toLinearMap b)
    rw [TensorProduct.map_tmul]
    exact congrArg (M₁.ρ p a ⊗ₜ[Λ] ·) (DiscreteRep.equivariant f p b)

omit [T2Space G] [TotallyDisconnectedSpace G] in
private lemma cup_tensor_succ_cohomStep (k : ℕ) (p q : ℕ)
    (M₁ M₂ I₂ Q₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G))
    (f₂ : M₂ ⟶ I₂) (g₂ : I₂ ⟶ Q₂)
    (hf₂ : Function.Injective f₂.toLinearMap) (hg₂ : Function.Surjective g₂.toLinearMap)
    (hex₂ : Function.Exact f₂.toLinearMap g₂.toLinearMap)
    (fT : discreteTensor H G (ZModULift.{u} k) M₁ M₂ ⟶
      discreteTensor H G (ZModULift.{u} k) M₁ I₂)
    (gT : discreteTensor H G (ZModULift.{u} k) M₁ I₂ ⟶
      discreteTensor H G (ZModULift.{u} k) M₁ Q₂)
    (hfT : Function.Injective fT.toLinearMap) (hgT : Function.Surjective gT.toLinearMap)
    (hexT : Function.Exact fT.toLinearMap gT.toLinearMap)
    (hfT_eq : ∀ (a : M₁.V) (b : M₂.V),
      fT.toLinearMap (a ⊗ₜ[ZModULift.{u} k] b) = a ⊗ₜ[ZModULift.{u} k] f₂.toLinearMap b)
    (hgT_eq : ∀ (a : M₁.V) (b : I₂.V),
      gT.toLinearMap (a ⊗ₜ[ZModULift.{u} k] b) = a ⊗ₜ[ZModULift.{u} k] g₂.toLinearMap b)
    (x : continuousCohomology p (ofDiscreteModule ℤ (H × G) M₁.V))
    (y' : continuousCohomology q (ofDiscreteModule ℤ (H × G) Q₂.V)) :
    let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
    (tensorTopPairing H G k M₁ M₂).cup p (q + 1) x
        (lcDelta (repShortExact H G (ZModULift.{u} k) f₂ g₂ hf₂ hg₂ hex₂) q y') =
      (-1 : ℤ) ^ p • lcDelta (repShortExact H G (ZModULift.{u} k) fT gT hfT hgT hexT) (p + q)
        ((tensorTopPairing H G k M₁ Q₂).cup p q x y') := by
  let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
  let S₂ := repShortExact H G (ZModULift.{u} k) f₂ g₂ hf₂ hg₂ hex₂
  let ST := repShortExact H G (ZModULift.{u} k) fT gT hfT hgT hexT
  have hcup_step := lcDelta_cup_right S₂ ST
    (tensorTopPairing H G k M₁ I₂) (tensorTopPairing H G k M₁ M₂)
    (tensorTopPairing H G k M₁ Q₂)
    (fun a b ↦ (congrArg ST.incl (tensorTopPairing_bil H G k M₁ M₂ a b)).trans <|
      (hfT_eq a b).trans (tensorTopPairing_bil H G k M₁ I₂ a (S₂.incl b)).symm)
    (fun a b ↦ (congrArg ST.proj (tensorTopPairing_bil H G k M₁ I₂ a b)).trans <|
      (hgT_eq a b).trans (tensorTopPairing_bil H G k M₁ Q₂ a (S₂.proj b)).symm) p q x y'
  dsimp only
  rw [hcup_step, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zsmul]

private lemma cup_tensor_succ_of_shortExact (k : ℕ) [NeZero k] (p q : ℕ)
    (M₁ M₂ I₂ Q₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G))
    [Module.Flat (ZModULift.{u} k) M₁.V]
    (f₂ : M₂ ⟶ I₂) (g₂ : I₂ ⟶ Q₂)
    (hf₂ : Function.Injective f₂.toLinearMap) (hg₂ : Function.Surjective g₂.toLinearMap)
    (hex₂ : Function.Exact f₂.toLinearMap g₂.toLinearMap)
    (x : continuousCohomology p (ofDiscreteModule ℤ (H × G) M₁.V))
    (y' : continuousCohomology q (ofDiscreteModule ℤ (H × G) Q₂.V))
    (ihQ : contToEquivGaloisModExt H G k (p + q) (discreteTensor H G (ZModULift.{u} k) M₁ Q₂)
               ((tensorTopPairing H G k M₁ Q₂).cup p q x y') =
             (-1 : ℤ) ^ (p * q) •
               (yonedaExtCup (ZModULift.{u} k)
                 ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
                 ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj Q₂)
                 rfl (contToEquivGaloisModExt H G k p M₁ x)
                 (contToEquivGaloisModExt H G k q Q₂ y')).comp
                 (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ Q₂).hom)
                 (add_zero (p + q))) :
    let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
    contToEquivGaloisModExt H G k (p + (q + 1)) (discreteTensor H G (ZModULift.{u} k) M₁ M₂)
        ((tensorTopPairing H G k M₁ M₂).cup p (q + 1) x
          (lcDelta (repShortExact H G (ZModULift.{u} k) f₂ g₂ hf₂ hg₂ hex₂) q y')) =
      (-1 : ℤ) ^ (p * (q + 1)) •
        (yonedaExtCup (ZModULift.{u} k)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂)
          rfl (contToEquivGaloisModExt H G k p M₁ x)
          (contToEquivGaloisModExt H G k (q + 1) M₂
            (lcDelta (repShortExact H G (ZModULift.{u} k) f₂ g₂ hf₂ hg₂ hex₂) q y'))).comp
          (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom)
          (add_zero (p + (q + 1))) := by
  let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
  let fT := lTensorRepHom H G (ZModULift.{u} k) M₁ f₂
  let gT := lTensorRepHom H G (ZModULift.{u} k) M₁ g₂
  have hfT : Function.Injective fT.toLinearMap :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := M₁.V) f₂.toLinearMap hf₂
  have hgT : Function.Surjective gT.toLinearMap :=
    TensorProduct.map_surjective Function.surjective_id hg₂
  have hexT : Function.Exact fT.toLinearMap gT.toLinearMap :=
    Module.Flat.lTensor_exact M₁.V (f := f₂.toLinearMap) (g := g₂.toLinearMap) hex₂
  have hfg₂ : ∀ m, g₂.toLinearMap (f₂.toLinearMap m) = 0 := fun m ↦ (hex₂ _).2 ⟨m, rfl⟩
  have hfgT : ∀ z, gT.toLinearMap (fT.toLinearMap z) = 0 := fun z ↦ (hexT _).2 ⟨z, rfl⟩
  have hsign := cup_tensor_succ_cohomStep H G k p q M₁ M₂ I₂ Q₂ f₂ g₂ hf₂ hg₂ hex₂ fT gT
    hfT hgT hexT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x y'
  have hδT := contToEquivGaloisModExt_lcDelta H G k (p + q) fT gT hfgT hfT hgT hexT
    ((tensorTopPairing H G k M₁ Q₂).cup p q x y')
  have hδ₂ := contToEquivGaloisModExt_lcDelta H G k q f₂ g₂ hfg₂ hf₂ hg₂ hex₂ y'
  let hSC₂ := shortExact_discreteToEquivGaloisSheaf H G (ZModULift.{u} k) f₂ g₂ hfg₂ hf₂ hg₂ hex₂
  let hSCT := shortExact_discreteToEquivGaloisSheaf H G (ZModULift.{u} k) fT gT hfgT hfT hgT hexT
  have hL : contToEquivGaloisModExt H G k (p + (q + 1))
        (discreteTensor H G (ZModULift.{u} k) M₁ M₂)
        ((tensorTopPairing H G k M₁ M₂).cup p (q + 1) x
          (lcDelta (repShortExact H G (ZModULift.{u} k) f₂ g₂ hf₂ hg₂ hex₂) q y')) =
      (-1 : ℤ) ^ (p * (q + 1)) •
        (((yonedaExtCup (ZModULift.{u} k)
            ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
            ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj Q₂) rfl
            (contToEquivGaloisModExt H G k p M₁ x) (contToEquivGaloisModExt H G k q Q₂ y')).comp
          (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ Q₂).hom)
          (add_zero (p + q))).comp hSCT.extClass rfl) := by
    refine (congrArg (contToEquivGaloisModExt H G k (p + (q + 1)) _) hsign).trans <|
      (map_zsmul (contToEquivGaloisModExt H G k (p + (q + 1)) _) _ _).trans <|
      (congrArg ((-1 : ℤ) ^ p • ·) (hδT.trans (congrArg (·.comp hSCT.extClass rfl) ihQ))).trans ?_
    rw [ext_zsmul_comp, smul_smul, ← pow_add, show p + p * q = p * (q + 1) by ring]
  have hR := congrArg (fun β ↦ (-1 : ℤ) ^ (p * (q + 1)) •
      ((yonedaExtCup (ZModULift.{u} k)
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂) rfl
        (contToEquivGaloisModExt H G k p M₁ x) β).comp
        (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom)
        (add_zero (p + (q + 1))))) hδ₂.symm
  exact hL.trans ((congrArg ((-1 : ℤ) ^ (p * (q + 1)) • ·)
    (cup_tensor_succ_extStep H G k p q M₁ M₂ I₂ Q₂ f₂ g₂ hfg₂ fT gT hfgT
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hSC₂ hSCT
      (contToEquivGaloisModExt H G k p M₁ x) (contToEquivGaloisModExt H G k q Q₂ y'))).trans hR)

/-- **All-Degree Yoneda Cup-Product Compatibility (Universal Tensor Pairing)**:
for flat `M₁`, any `M₂`, and EVERY bidegree `(p, q)`, `contToEquivGaloisModExt` sends the
continuous cohomology cup product to `(-1)^(p * q)` times the Yoneda `Ext` cup product
(`\label{thm:sct-ccc-cup}`). -/
theorem contToEquivGaloisModExt_cup_tensor (k : ℕ) [NeZero k] (p q : ℕ)
    (M₁ M₂ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G))
    (hFlat : @Module.Flat (ZModULift.{u} k) M₁.V _ M₁.addCommGroup.toAddCommMonoid M₁.module)
    (x : continuousCohomology p (ofDiscreteModule ℤ (H × G) M₁.V))
    (y : continuousCohomology q (ofDiscreteModule ℤ (H × G) M₂.V)) :
    let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
    let M₁₂ := discreteTensor H G (ZModULift.{u} k) M₁ M₂
    contToEquivGaloisModExt H G k (p + q) M₁₂ ((tensorTopPairing H G k M₁ M₂).cup p q x y) =
      (-1 : ℤ) ^ (p * q) •
        (yonedaExtCup (ZModULift.{u} k)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂)
          rfl (contToEquivGaloisModExt H G k p M₁ x) (contToEquivGaloisModExt H G k q M₂ y)).comp
          (Ext.mk₀ (discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom)
          (add_zero (p + q)) := by
  induction q generalizing M₂ with
  | zero => exact contToEquivGaloisModExt_cup_tensor_zero H G k p M₁ M₂ hFlat x y
  | succ q ih =>
    let : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
    let Λ := ZModULift.{u} k
    let E : ModuleCat.{u} Λ := Injective.under (ModuleCat.of Λ M₂.V)
    let ι : M₂.V →ₗ[Λ] E := (Injective.ι (ModuleCat.of Λ M₂.V)).hom
    have hι : Function.Injective ι :=
      (ModuleCat.mono_iff_injective (Injective.ι (ModuleCat.of Λ M₂.V))).1 inferInstance
    let I₂ := modSmoothCoindRep H G k E
    let Q₂ := modSmoothCoindQuotRep H G k M₂ E ι
    let f₂ : M₂ ⟶ I₂ :=
      { toLinearMap :=
          { toFun := fun m ↦ toSmoothCoind (H := H) (G := G) ι.toAddMonoidHom m
            map_add' := fun _ _ ↦ map_add (toSmoothCoind (H := H) (G := G) ι.toAddMonoidHom) _ _
            map_smul' := fun c m ↦ SmoothCoind.ext_eval fun g' h' ↦ by
              change ι ((h', g') • (c • m)) = c • ι ((h', g') • m)
              rw [smul_comm, map_smul] }
        isIntertwining' := fun g ↦ LinearMap.ext fun m ↦
          map_smul (toSmoothCoind (H := H) (G := G) ι.toAddMonoidHom) g m }
    let g₂ : I₂ ⟶ Q₂ :=
      { toLinearMap :=
          { toFun := SmoothCoindQuot.mkHom (H := H) (G := G) ι.toAddMonoidHom
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    let S₂raw : DiscreteShortExact (H × G) M₂.V I₂.V Q₂.V :=
      smoothCoindShortExact (H := H) (G := G) ι.toAddMonoidHom hι
    let S₂ := repShortExact H G Λ f₂ g₂ S₂raw.incl_injective S₂raw.proj_surjective S₂raw.exact
    have : Subsingleton (continuousCohomology (q + 1) (ofDiscreteModule ℤ (H × G) I₂.V)) :=
      subsingleton_continuousCohomology_smoothCoind H G E q
    obtain ⟨y', rfl⟩ := lcDelta_surjective S₂ q y
    let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
    exact cup_tensor_succ_of_shortExact H G k p q M₁ M₂ I₂ Q₂ f₂ g₂ S₂raw.incl_injective
      S₂raw.proj_surjective S₂raw.exact x y' (ih Q₂ y')

/-- **All-Degree Yoneda Cup-Product Compatibility for Arbitrary Equivariant Bilinear Pairings**:
given any equivariant `Λ`-bilinear pairing `μ : M₁ →ₗ[Λ] M₂ →ₗ[Λ] M₃` with `M₁` flat over
`Λ = ZModULift.{u} k` (`[NeZero k]`), `contToEquivGaloisModExt` sends `P_μ.cup p q x y` to
`(-1)^(p * q)` times the Yoneda cup product followed by `F_Λ (TensorProduct.lift μ)`
(`\label{thm:sct-ccc-cup}`). -/
theorem contToEquivGaloisModExt_cup (k : ℕ) [NeZero k] (p q : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)}
    (hFlat : @Module.Flat (ZModULift.{u} k) M₁.V _ M₁.addCommGroup.toAddCommMonoid M₁.module)
    (μ : M₁.V →ₗ[ZModULift.{u} k] M₂.V →ₗ[ZModULift.{u} k] M₃.V)
    (hμ : ∀ (g : H × G) (a : M₁.V) (b : M₂.V),
      μ (M₁.ρ g a) (M₂.ρ g b) = M₃.ρ g (μ a b))
    (x : continuousCohomology p (ofDiscreteModule ℤ (H × G) M₁.V))
    (y : continuousCohomology q (ofDiscreteModule ℤ (H × G) M₂.V)) :
    let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
    let Pμ : TopPairing (ofDiscreteModule ℤ (H × G) M₁.V) (ofDiscreteModule ℤ (H × G) M₂.V)
        (ofDiscreteModule ℤ (H × G) M₃.V) :=
      ofDiscreteModulePairing
        (AddMonoidHom.mk' (fun a : M₁.V ↦ (μ a).toAddMonoidHom)
          fun _ _ ↦ AddMonoidHom.ext fun _ ↦ by simp [map_add])
        (fun g a b ↦ hμ g a b)
    let μRep : discreteTensor H G (ZModULift.{u} k) M₁ M₂ ⟶ M₃ :=
      { toLinearMap := TensorProduct.lift μ
        isIntertwining' := fun g ↦ TensorProduct.ext' fun a b ↦ hμ g a b }
    contToEquivGaloisModExt H G k (p + q) M₃ (Pμ.cup p q x y) =
      (-1 : ℤ) ^ (p * q) •
        (yonedaExtCup (ZModULift.{u} k)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
          ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂)
          rfl (contToEquivGaloisModExt H G k p M₁ x) (contToEquivGaloisModExt H G k q M₂ y)).comp
          (Ext.mk₀ ((discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom ≫
            (discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).map μRep))
          (add_zero (p + q)) := by
  intro _ Pμ μRep
  let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
  have hfac : Pμ.cup p q x y =
      coeffMap (ofDiscreteModuleMap μRep.toLinearMap.toAddMonoidHom.toIntLinearMap
        fun g z ↦ DiscreteRep.equivariant μRep g z) (p + q)
        ((tensorTopPairing H G k M₁ M₂).cup p q x y) := by
    have hnat := (tensorTopPairing H G k M₁ M₂).cup_coeffMap Pμ
      (𝟙 (ofDiscreteModule ℤ (H × G) M₁.V))
      (𝟙 (ofDiscreteModule ℤ (H × G) M₂.V))
      (ofDiscreteModuleMap μRep.toLinearMap.toAddMonoidHom.toIntLinearMap
        fun g z ↦ DiscreteRep.equivariant μRep g z)
      (fun (a : M₁.V) (b : M₂.V) ↦
        (ofDiscreteModuleMap_hom_apply μRep.toLinearMap.toAddMonoidHom.toIntLinearMap
          (fun g z ↦ DiscreteRep.equivariant μRep g z)
          ((tensorTopPairing H G k M₁ M₂).bil a b)).trans <|
        (congrArg μRep.toLinearMap (tensorTopPairing_bil H G k M₁ M₂ a b)).trans <|
        (ofDiscreteModulePairing_bil_apply
          (AddMonoidHom.mk' (fun a : M₁.V ↦ (μ a).toAddMonoidHom)
            fun _ _ ↦ AddMonoidHom.ext fun _ ↦ by simp [map_add])
          (fun g a b ↦ hμ g a b) a b).symm) p q x y
    rw [coeffMap_id, coeffMap_id] at hnat
    exact hnat.symm
  exact (congrArg (contToEquivGaloisModExt H G k (p + q) M₃) hfac).trans (by
    rw [contToEquivGaloisModExt_naturality H G k (p + q) μRep,
      contToEquivGaloisModExt_cup_tensor H G k p q M₁ M₂ hFlat x y, ext_zsmul_comp,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀])

/-- **Sign-Free Even-Degree Yoneda Cup-Product Compatibility**: in even degrees `(2 * a, 2 * b)`,
`(-1)^(2a * 2b) = +1`, so `contToEquivGaloisModExt` commutes with cup products on the nose
(`\label{thm:sct-ccc-cup-even}`). -/
theorem contToEquivGaloisModExt_cup_even (k : ℕ) [NeZero k] (a b : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) (H × G)}
    (hFlat : @Module.Flat (ZModULift.{u} k) M₁.V _ M₁.addCommGroup.toAddCommMonoid M₁.module)
    (μ : M₁.V →ₗ[ZModULift.{u} k] M₂.V →ₗ[ZModULift.{u} k] M₃.V)
    (hμ : ∀ (g : H × G) (u : M₁.V) (v : M₂.V),
      μ (M₁.ρ g u) (M₂.ρ g v) = M₃.ρ g (μ u v))
    (x : continuousCohomology (2 * a) (ofDiscreteModule ℤ (H × G) M₁.V))
    (y : continuousCohomology (2 * b) (ofDiscreteModule ℤ (H × G) M₂.V)) :
    let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
    let Pμ : TopPairing (ofDiscreteModule ℤ (H × G) M₁.V) (ofDiscreteModule ℤ (H × G) M₂.V)
        (ofDiscreteModule ℤ (H × G) M₃.V) :=
      ofDiscreteModulePairing
        (AddMonoidHom.mk' (fun u : M₁.V ↦ (μ u).toAddMonoidHom)
          fun _ _ ↦ AddMonoidHom.ext fun _ ↦ by simp [map_add])
        (fun g u v ↦ hμ g u v)
    let μRep : discreteTensor H G (ZModULift.{u} k) M₁ M₂ ⟶ M₃ :=
      { toLinearMap := TensorProduct.lift μ
        isIntertwining' := fun g ↦ TensorProduct.ext' fun u v ↦ hμ g u v }
    contToEquivGaloisModExt H G k (2 * a + 2 * b) M₃ (Pμ.cup (2 * a) (2 * b) x y) =
      (yonedaExtCup (ZModULift.{u} k)
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₁)
        ((discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).obj M₂)
        rfl (contToEquivGaloisModExt H G k (2 * a) M₁ x)
        (contToEquivGaloisModExt H G k (2 * b) M₂ y)).comp
        (Ext.mk₀ ((discreteToEquivGaloisSheafTensorIso H G (ZModULift.{u} k) M₁ M₂).hom ≫
          (discreteToEquivGaloisSheaf H G (ZModULift.{u} k)).map μRep))
        (add_zero (2 * a + 2 * b)) := by
  have hsign : (-1 : ℤ) ^ (2 * a * (2 * b)) = 1 := by
    rw [show 2 * a * (2 * b) = 2 * (a * (2 * b)) by ring, pow_mul]; norm_num
  simpa only [hsign, one_zsmul] using
    contToEquivGaloisModExt_cup H G k (2 * a) (2 * b) hFlat μ hμ x y

end YonedaCupCompatibility

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContCupComparison
