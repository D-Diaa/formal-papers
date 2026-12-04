/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Nakayama
public import TauCeti.AlgebraicGeometry.Curves.Cohomology
public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.Normalization.Nagata
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Anticanonical
public import PaperLib.AlgebraicGeometry.TangentPositivity.StalkLength

/-!
# Snapper Cycle Devissage and the Curve Normalization Bridge

This module builds on `StalkLength` and `SnapperIntersection` to establish:

1. **Snapper devissage**: the reduced integral closed subscheme `closedPointClosure η` of a point
   closure, `exists_finset_topDim_supportSet`, and the general devissage formula
   `snapperDiff_eq_sum_stalkLength_mul` expressing `Δ_{L₁, …, L_d}(M)` as the stalk-length-weighted
   sum over the `d`-dimensional points of `supportSet M`.
2. **Effective Cartier divisors, curves, and the normalization bridge**:
   `snapperDiff_pushforward_isAffineHom`, `snapperDiff_cons_eq_subscheme`,
   `snapperDiff_singleton_eq_neg_eulerDegree_dual`,
   `snapperDiff_singleton_eq_eulerDegree_of_normal`, the normalization bridge
   `snapperDiff_singleton_eq_intersectionNumber_normalization` for possibly singular integral
   curves over a perfect infinite field, and immediate applications to
   `NumericalAnticanonicalGeMul` and `NumericalAnticanonicalEqMul`.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Section 1: Point-Closure Subschemes and Snapper Devissage -/

section Devissage

variable {X : Scheme.{u}}

private lemma isQuasicoherent_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isFiniteType_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

/-- The reduced integral closed subscheme associated to the closure of a point `η : X`. -/
def closedPointClosure (η : X) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set X), isClosed_closure⟩).subscheme

/-- The closed immersion `closedPointClosure η ⟶ X`. -/
def closedPointClosureι (η : X) : closedPointClosure η ⟶ X :=
  (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set X), isClosed_closure⟩).subschemeι

instance isClosedImmersion_closedPointClosureι (η : X) :
    IsClosedImmersion (closedPointClosureι η) :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal _).subschemeι)

instance isIntegral_closedPointClosure (η : X) :
    IsIntegral (closedPointClosure η) :=
  Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton η

instance instOverClosedPointClosure {S : Scheme.{u}} [X.Over S] (η : X) :
    (closedPointClosure η).Over S :=
  ⟨closedPointClosureι η ≫ (X ↘ S)⟩

instance isOver_closedPointClosureι {S : Scheme.{u}} [X.Over S] (η : X) :
    (closedPointClosureι η).IsOver S :=
  ⟨rfl⟩

/-- The closed immersion `closedPointClosureι η` sends the generic point to `η`. -/
@[simp]
theorem closedPointClosureι_genericPoint (η : X) :
    (closedPointClosureι η).base (genericPoint (closedPointClosure η)) = η :=
  Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton η

/-- The topological Krull dimension of `closedPointClosure η` equals that of `closure {η}`. -/
@[simp]
theorem topologicalKrullDim_closedPointClosure (η : X) :
    topologicalKrullDim (closedPointClosure η) = topologicalKrullDim (closure ({η} : Set X)) := by
  have hrange : Set.range (closedPointClosureι η).base = closure ({η} : Set X) := by
    change Set.range (Scheme.IdealSheafData.vanishingIdeal _).subschemeι.base = _
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let e : closedPointClosure η ≃ₜ closure ({η} : Set X) :=
    (closedPointClosureι η).isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)
  exact e.isHomeomorph.topologicalKrullDim_eq

/-- The unit `M ⟶ i_* i^* M` of a closed immersion is an epimorphism for quasicoherent `M`. -/
private lemma epi_unit_app_of_isClosedImmersion {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction i).unit.app M) := by
  let η : M ⟶ (pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    (pullbackPushforwardAdjunction i).unit.app M
  have hsurj_aff (U : X.affineOpens) : Function.Surjective (η.app U.1) := by
    have hV : IsAffineOpen (i ⁻¹ᵁ U.1) := U.2.preimage i
    let _ : Algebra Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1) := (i.app U.1).hom.toAlgebra
    let e := i.pullbackSectionsEquiv M U.2 hV
    have h1 : ∀ s : Γ(M, U.1), e.symm (η.app U.1 s) =
        (1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U)] s := by
      intro s
      have hps : η.app U.1 s = i.pullbackSections M U.1 s :=
        (i.pullbackSections_apply M U.1 s).symm
      rw [hps]
      exact i.pullbackSectionsEquiv_symm_pullbackSections M U.2 hV s
    intro t
    obtain ⟨w, rfl⟩ := e.surjective t
    have hmk_surj : Function.Surjective
        (TensorProduct.mk Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1) Γ(M, U.1) 1) := by
      intro z
      refine TensorProduct.inductionOn z (fun b m ↦ ?_) (fun z₁ z₂ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦
        ⟨m₁ + m₂, by rw [map_add, h₁, h₂]⟩)
      obtain ⟨a, rfl⟩ := i.app_surjective U.1 U.2 b
      refine ⟨a • m, ?_⟩
      change (1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U)] (a • m) =
        ((i.app U.1) a) ⊗ₜ[Γ(X, U)] m
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    obtain ⟨s, hs⟩ := hmk_surj w
    refine ⟨s, e.symm.injective ?_⟩
    rw [h1 s, LinearEquiv.symm_apply_apply]
    exact hs
  have hstalk (x : X) : Function.Surjective ((moduleStalkFunctor X x).map η) := by
    intro g
    obtain ⟨W, hxW, s, rfl⟩ :=
      ((pushforward i).obj ((Scheme.Modules.pullback i).obj M)).presheaf.exists_germ_eq g
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    obtain ⟨m, hm⟩ := hsurj_aff ⟨U, hU⟩
      (((pushforward i).obj ((Scheme.Modules.pullback i).obj M)).presheaf.map (homOfLE hUW).op s)
    refine ⟨M.presheaf.germ U x hxU m, ?_⟩
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.mapPresheaf
      (M.presheaf.germ U x hxU m) = _
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change ((pushforward i).obj ((Scheme.Modules.pullback i).obj M)).presheaf.germ U x hxU
      (η.app U m) = _
    rw [hm]
    exact TopCat.Presheaf.germ_res_apply
      ((pushforward i).obj ((Scheme.Modules.pullback i).obj M)).presheaf (homOfLE hUW) x hxU s
  refine ⟨fun {P} f₁ f₂ hfg ↦ ?_⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext s
  apply TopCat.Presheaf.section_ext
    (⟨P.presheaf, P.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) U.unop
  intro x hxU
  let Q := (pushforward i).obj ((Scheme.Modules.pullback i).obj M)
  have h1 : (moduleStalkFunctor X x).map f₁ (Q.presheaf.germ U.unop x hxU s) =
      (moduleStalkFunctor X x).map f₂ (Q.presheaf.germ U.unop x hxU s) := by
    obtain ⟨t, ht⟩ := hstalk x (Q.presheaf.germ U.unop x hxU s)
    rw [← ht]
    have hcomp := congrArg (fun u : M ⟶ P ↦ (moduleStalkFunctor X x).map u t) hfg
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hcomp
  have hg₁ : (moduleStalkFunctor X x).map f₁ (Q.presheaf.germ U.unop x hxU s) =
      P.presheaf.germ U.unop x hxU (f₁.mapPresheaf.app U s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hxU f₁.mapPresheaf s
  have hg₂ : (moduleStalkFunctor X x).map f₂ (Q.presheaf.germ U.unop x hxU s) =
      P.presheaf.germ U.unop x hxU (f₂.mapPresheaf.app U s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hxU f₂.mapPresheaf s
  exact hg₁.symm.trans (h1.trans hg₂)

/-- Nakayama nontriviality at `η`: if `M` is coherent on locally Noetherian `X` and `M_η ≠ 0`, then
the stalk at `η` of `i_* i^* M` along `i : closedPointClosure η ⟶ X` is also nontrivial. -/
private lemma nontrivial_stalk_pushforward_pullback_closedPointClosure [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (η : X)
    (hη : Nontrivial (M.presheaf.stalk η)) :
    Nontrivial (((pushforward (closedPointClosureι η)).obj
      ((Scheme.Modules.pullback (closedPointClosureι η)).obj M)).presheaf.stalk η) := by
  let i := closedPointClosureι η
  let Q := (pushforward i).obj ((Scheme.Modules.pullback i).obj M)
  let π : M ⟶ Q := (pullbackPushforwardAdjunction i).unit.app M
  have _ : Q.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward ((Scheme.Modules.pullback i).obj M) i
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let R := Γ(X, U)
  let A := X.presheaf.stalk η
  let N := M.presheaf.stalk η
  let p := hU.primeIdealOf ⟨η, hηU⟩
  let _ : Algebra R A := X.presheaf.algebra_section_stalk ⟨η, hηU⟩
  let _ : Module R N := M.moduleSectionStalk ⟨η, hηU⟩
  have _ : IsScalarTower R A N := M.isScalarTower_sectionStalk ⟨η, hηU⟩
  let _ : Module R (Q.presheaf.stalk η) := Q.moduleSectionStalk ⟨η, hηU⟩
  have _ : IsLocalization.AtPrime A p.asIdeal := hU.isLocalization_stalk ⟨η, hηU⟩
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hMfin : Module.Finite R Γ(M, U) := Scheme.Modules.finite_sections_of_isAffineOpen M U hU
  have hlocM : IsLocalizedModule p.asIdeal.primeCompl (M.germₗ ⟨η, hηU⟩) :=
    M.isLocalizedModule_germₗ ⟨η, hηU⟩ hU
  have hlocQ : IsLocalizedModule p.asIdeal.primeCompl (Q.germₗ ⟨η, hηU⟩) :=
    Q.isLocalizedModule_germₗ ⟨η, hηU⟩ hU
  rw [← not_subsingleton_iff_nontrivial]
  intro hQsub
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let _ : Algebra R Γ(closedPointClosure η, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
  have hker : RingHom.ker (i.app U).hom = p.asIdeal := by
    have h1 := Scheme.IdealSheafData.ker_subschemeι_app
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set X), isClosed_closure⟩) ⟨U, hU⟩
    have h2 := Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal η ⟨U, hU⟩ hηU
    exact h1.trans h2
  let eQ := i.pullbackSectionsEquiv M hU hV
  let hquot_equiv : (R ⧸ p.asIdeal) ≃+* Γ(closedPointClosure η, i ⁻¹ᵁ U) :=
    (Ideal.quotientEquivAlgOfEq R hker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective (i.app_surjective U hU))
  have hsmul_mem : ∀ m : Γ(M, U), ∃ s ∈ p.asIdeal.primeCompl,
      s • m ∈ p.asIdeal • (⊤ : Submodule R Γ(M, U)) := by
    intro m
    have h0 : Q.germₗ ⟨η, hηU⟩ (π.app U m) = 0 := Subsingleton.elim _ _
    obtain ⟨s, hs⟩ := hlocQ.exists_of_eq (h0.trans (map_zero _).symm)
    rw [smul_zero] at hs
    refine ⟨s.1, s.2, ?_⟩
    have hs_eq : π.app U (s.1 • m) = 0 := by
      have hsm : π.app U (s.1 • m) = s.1 • π.app U m :=
        (π.val.app (op U)).hom.map_smul s.1 m
      exact hsm.trans hs
    have hs' : (1 : Γ(closedPointClosure η, i ⁻¹ᵁ U)) ⊗ₜ[R] (s.1 • m) = 0 := by
      have h1 : i.pullbackSections M U (s.1 • m) = 0 :=
        (i.pullbackSections_apply M U (s.1 • m)).trans hs_eq
      rw [← i.pullbackSectionsEquiv_symm_pullbackSections M hU hV (s.1 • m), h1, map_zero]
      rfl
    let eR : (R ⧸ p.asIdeal) ≃ₗ[R] Γ(closedPointClosure η, i ⁻¹ᵁ U) :=
      { hquot_equiv with
        map_smul' := fun r q ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          change hquot_equiv (Ideal.Quotient.mk p.asIdeal (r * a)) =
            (i.app U r) * hquot_equiv (Ideal.Quotient.mk p.asIdeal a)
          rw [map_mul, map_mul]
          rfl }
    let P : Submodule R Γ(M, U) := p.asIdeal • (⊤ : Submodule R Γ(M, U))
    let toEnd : R →ₗ[R] (Γ(M, U) →ₗ[R] (Γ(M, U) ⧸ P)) :=
      { toFun := fun r ↦ r • P.mkQ
        map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ P.mkQ
        map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ P.mkQ }
    have hker_le : p.asIdeal ≤ LinearMap.ker toEnd := by
      intro r hr
      rw [LinearMap.mem_ker]
      ext x
      change r • P.mkQ x = 0
      rw [← _root_.map_smul]
      exact (Submodule.Quotient.mk_eq_zero P).mpr
        (Submodule.smul_mem_smul hr Submodule.mem_top)
    let B : (R ⧸ p.asIdeal) →ₗ[R] (Γ(M, U) →ₗ[R] (Γ(M, U) ⧸ P)) :=
      Submodule.liftQ p.asIdeal toEnd hker_le
    have hzero_q : P.mkQ (s.1 • m) = 0 := by
      have h1 : eR.symm (1 : Γ(closedPointClosure η, i ⁻¹ᵁ U)) =
          Ideal.Quotient.mk p.asIdeal 1 :=
        eR.symm_apply_eq.mpr (map_one hquot_equiv).symm
      have hev := congrArg (TensorProduct.lift (B.comp eR.symm.toLinearMap)) hs'
      rw [TensorProduct.lift.tmul, map_zero] at hev
      change B (eR.symm 1) (s.1 • m) = 0 at hev
      rw [h1] at hev
      change Submodule.liftQ p.asIdeal toEnd hker_le (Submodule.Quotient.mk 1) (s.1 • m) = 0 at hev
      rw [Submodule.liftQ_apply] at hev
      simpa only [toEnd, LinearMap.coe_mk, AddHom.coe_mk, one_smul] using hev
    exact (Submodule.Quotient.mk_eq_zero P).mp hzero_q
  obtain ⟨Gset, hGset⟩ := Module.Finite.fg_top (R := R) (M := Γ(M, U))
  choose sg hsg_mem hsg_smul using hsmul_mem
  let sProd : R := ∏ g ∈ Gset, sg g
  have hsProd_mem : sProd ∈ p.asIdeal.primeCompl :=
    p.asIdeal.primeCompl.prod_mem fun g _ ↦ hsg_mem g
  have hNAfin : Module.Finite A N := by
    let _ := Classical.decEq N
    refine ⟨⟨Gset.image (M.germₗ ⟨η, hηU⟩), eq_top_iff.mpr fun n _ ↦ ?_⟩⟩
    obtain ⟨⟨m, t⟩, hm⟩ := hlocM.surj n
    obtain ⟨u, hu⟩ := IsLocalization.map_units A t
    have hsm : m ∈ Submodule.span R (Gset : Set Γ(M, U)) := hGset.symm ▸ Submodule.mem_top
    have hgm : M.germₗ ⟨η, hηU⟩ m ∈
        Submodule.span A (Gset.image (M.germₗ ⟨η, hηU⟩) : Set N) := by
      refine Submodule.span_induction ?_
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun r _ _ ha ↦ ?_) hsm
      · intro b hb
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
      · rw [LinearMap.map_smul, ← algebraMap_smul A r]
        exact Submodule.smul_mem _ _ ha
    have hn_eq : n = (u⁻¹ : Aˣ) • M.germₗ ⟨η, hηU⟩ m := by
      have h1 : (algebraMap R A t.1) • n = M.germₗ ⟨η, hηU⟩ m := by
        rw [algebraMap_smul]; exact hm
      rw [← hu] at h1
      calc n = u⁻¹ • (u • n) := by rw [inv_smul_smul]
        _ = u⁻¹ • M.germₗ ⟨η, hηU⟩ m := congrArg (u⁻¹ • ·) ((Units.smul_def u n).trans h1)
    rw [hn_eq]
    exact Submodule.smul_mem _ _ hgm
  have htop_le : (⊤ : Submodule A N) ≤ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := by
    intro n _
    obtain ⟨⟨m, t⟩, hm⟩ := hlocM.surj n
    have hsm : m ∈ Submodule.span R (Gset : Set Γ(M, U)) := hGset.symm ▸ Submodule.mem_top
    have hsProd_m : sProd • m ∈ p.asIdeal • (⊤ : Submodule R Γ(M, U)) := by
      refine Submodule.span_induction ?_ (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [smul_add]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ by rw [smul_comm]; exact Submodule.smul_mem _ r hx) hsm
      intro g hg
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem sg hg
      change (∏ i ∈ Gset, sg i) • g ∈ _
      rw [hc, mul_comm, mul_smul]
      exact Submodule.smul_mem _ c (hsg_smul g)
    have hpush : (algebraMap R A sProd) • M.germₗ ⟨η, hηU⟩ m ∈
        IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := by
      rw [algebraMap_smul, ← LinearMap.map_smul]
      refine Submodule.smul_induction_on hsProd_m (fun r hr x _ ↦ ?_)
        (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      rw [LinearMap.map_smul, ← algebraMap_smul A r]
      have hrA : algebraMap R A r ∈ IsLocalRing.maximalIdeal A := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rintro ⟨u, hu⟩
        obtain ⟨⟨a, t'⟩, hat⟩ := IsLocalization.surj p.asIdeal.primeCompl (u⁻¹ : Aˣ).val
        have h1 : algebraMap R A t'.1 = algebraMap R A (r * a) := by
          calc algebraMap R A t'.1 = (u : A) * ((u⁻¹ : Aˣ) * algebraMap R A t'.1) := by
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
            _ = (u : A) * algebraMap R A a := congrArg ((u : A) * ·) hat
            _ = algebraMap R A (r * a) := by rw [hu, map_mul]
        obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.asIdeal.primeCompl A).mp h1
        have hmem : (c : R) * (t' : R) ∈ p.asIdeal := by
          rw [hc, ← mul_assoc]
          exact p.asIdeal.mul_mem_right a (p.asIdeal.mul_mem_left c.1 hr)
        exact (p.asIdeal.primeCompl.mul_mem c.2 t'.2) hmem
      exact Submodule.smul_mem_smul hrA Submodule.mem_top
    obtain ⟨u₁, hu₁⟩ := IsLocalization.map_units A (⟨sProd, hsProd_mem⟩ : p.asIdeal.primeCompl)
    obtain ⟨u₂, hu₂⟩ := IsLocalization.map_units A t
    have hn_eq : n = ((u₂⁻¹ * u₁⁻¹ : Aˣ) : A) • ((algebraMap R A sProd) • M.germₗ ⟨η, hηU⟩ m) := by
      have h1 : (algebraMap R A t.1) • n = M.germₗ ⟨η, hηU⟩ m := by
        rw [algebraMap_smul]; exact hm
      rw [← hu₁]
      rw [← hu₂] at h1
      calc n = u₂⁻¹ • (u₂ • n) := by rw [inv_smul_smul]
        _ = u₂⁻¹ • M.germₗ ⟨η, hηU⟩ m := congrArg (u₂⁻¹ • ·) ((Units.smul_def u₂ n).trans h1)
        _ = u₂⁻¹ • (u₁⁻¹ • (u₁ • M.germₗ ⟨η, hηU⟩ m)) := by rw [inv_smul_smul]
        _ = ((u₂⁻¹ * u₁⁻¹ : Aˣ) : A) • ((u₁ : A) • M.germₗ ⟨η, hηU⟩ m) := by
            rw [← mul_smul]; rfl
    rw [hn_eq]
    exact Submodule.smul_mem _ _ hpush
  have hbot : (⊤ : Submodule A N) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A) (⊤ : Submodule A N)
      (Module.Finite.fg_top (R := A) (M := N)) htop_le
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
  have hsubN : Subsingleton N := (subsingleton_iff_forall_eq 0).mpr fun n ↦
    (Submodule.mem_bot A).mp (hbot ▸ Submodule.mem_top)
  exact not_subsingleton_iff_nontrivial.mpr hη hsubN

/-- On a Noetherian scheme `X`, there exists a finite set `T` of points of `X` whose closures all
have topological Krull dimension `d` and which contains every such point of `supportSet M`. -/
theorem exists_finset_topDim_supportSet [IsNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (d : ℕ)
    (hdim : supportDim M ≤ (d : WithBot ℕ∞)) :
    ∃ T : Finset X,
      (∀ η ∈ T, topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞)) ∧
      (∀ η ∈ supportSet M, topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞) →
        η ∈ T) := by
  classical
  have _ : NoetherianSpace (supportSet M) := inferInstance
  have _ : QuasiSober (supportSet M) :=
    (isClosed_supportSet M).isClosedEmbedding_subtypeVal.quasiSober
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := supportSet M)
  let genPt : irreducibleComponents (supportSet M) → X :=
    fun C ↦ (C.2.1.genericPoint : supportSet M).1
  let T : Finset X :=
    (hfin.toFinset.attach.image (fun C ↦ genPt ⟨C.1, hfin.mem_toFinset.mp C.2⟩)).filter
      (fun η ↦ topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞))
  refine ⟨T, fun η hη ↦ (Finset.mem_filter.mp hη).2, fun η hηM hηd ↦ ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, hηd⟩
  let V : Set (supportSet M) := Subtype.val ⁻¹' closure ({η} : Set X)
  have hV_irred : IsIrreducible V := by
    have heq : V = closure ({⟨η, hηM⟩} : Set (supportSet M)) := by
      ext ⟨y, hy⟩
      simp only [V, Set.mem_preimage, closure_subtype, Set.image_singleton]
    rw [heq]
    exact isIrreducible_singleton.closure
  obtain ⟨C, hC, hVC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible V hV_irred
  let ξ : supportSet M := hC.1.genericPoint
  have hξ_mem : ξ.1 ∈ supportSet M := ξ.2
  have hC_cl : Subtype.val '' C = closure ({ξ.1} : Set X) := by
    have h1 : closure ({ξ} : Set (supportSet M)) = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    rw [← h1]
    have h2 := (isClosed_supportSet M).isClosedEmbedding_subtypeVal.closure_image_eq ({ξ} : Set _)
    simpa only [Set.image_singleton] using h2.symm
  have hη_in_cl : η ∈ closure ({ξ.1} : Set X) := by
    have h1 : (⟨η, hηM⟩ : supportSet M) ∈ V := subset_closure rfl
    have h2 : (⟨η, hηM⟩ : supportSet M) ∈ C := hVC h1
    rw [← hC_cl]
    exact ⟨⟨η, hηM⟩, h2, rfl⟩
  have hsub_cl : closure ({η} : Set X) ⊆ closure ({ξ.1} : Set X) :=
    isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη_in_cl)
  have hη_eq : η = ξ.1 := by
    by_contra hne
    have hξ_not : ξ.1 ∉ closure ({η} : Set X) := by
      intro hmem
      have hsp1 : ξ.1 ⤳ η := specializes_iff_mem_closure.mpr hη_in_cl
      have hsp2 : η ⤳ ξ.1 := specializes_iff_mem_closure.mpr hmem
      exact hne (hsp2.antisymm hsp1).eq
    have hlt : topologicalKrullDim (closure ({η} : Set X)) <
        topologicalKrullDim (closure ({ξ.1} : Set X)) := by
      obtain ⟨p, hp⟩ := Order.le_krullDim_iff.mp hηd.ge
      let incl : closure ({η} : Set X) → closure ({ξ.1} : Set X) := Set.inclusion hsub_cl
      have hincl_emb : Topology.IsClosedEmbedding incl := by
        refine Topology.IsClosedEmbedding.mk (Topology.IsEmbedding.inclusion hsub_cl) ?_
        have hr : Set.range incl = Subtype.val ⁻¹' closure ({η} : Set X) := by
          ext ⟨z, hz⟩
          exact ⟨fun ⟨⟨w, hw⟩, h⟩ ↦ by cases h; exact hw, fun hz' ↦ ⟨⟨z, hz'⟩, rfl⟩⟩
        rw [hr]
        exact isClosed_closure.preimage continuous_subtype_val
      let f : IrreducibleCloseds (closure ({η} : Set X)) →
          IrreducibleCloseds (closure ({ξ.1} : Set X)) := fun D ↦
        ⟨incl '' D.carrier,
          D.isIrreducible.image incl hincl_emb.continuous.continuousOn,
          hincl_emb.isClosedMap _ D.isClosed⟩
      have hf_strict : StrictMono f := fun D₁ D₂ hlt ↦
        lt_of_le_of_ne (Set.image_mono hlt.le) fun heq ↦ hlt.ne
          (IrreducibleCloseds.ext (Set.image_injective.mpr hincl_emb.injective
            (congrArg SetLike.coe heq)))
      let q : LTSeries (IrreducibleCloseds (closure ({ξ.1} : Set X))) := p.map f hf_strict
      have _ : IrreducibleSpace (closure ({ξ.1} : Set X)) :=
        isIrreducible_iff_irreducibleSpace.mp isIrreducible_singleton.closure
      let topD : IrreducibleCloseds (closure ({ξ.1} : Set X)) :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
      have hlast : q.last < topD := by
        refine lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ hξ_not ?_
        have hmem : (⟨ξ.1, subset_closure rfl⟩ : closure ({ξ.1} : Set X)) ∈
            (q.last : Set (closure ({ξ.1} : Set X))) := heq ▸ Set.mem_univ _
        have hmem' : (⟨ξ.1, subset_closure rfl⟩ : closure ({ξ.1} : Set X)) ∈
            incl '' (p.last : Set (closure ({η} : Set X))) := hmem
        obtain ⟨⟨w, hw⟩, _, hweq⟩ := hmem'
        exact (congrArg Subtype.val hweq) ▸ hw
      let q' := q.snoc topD hlast
      have hq' : (q'.length : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({ξ.1} : Set X)) :=
        Order.LTSeries.length_le_krullDim q'
      have hq'len : q'.length = d + 1 := by simp [q', q, hp]
      rw [hq'len] at hq'
      rw [hηd]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d) hq'
    have hle_M : topologicalKrullDim (closure ({ξ.1} : Set X)) ≤ supportDim M := by
      have hsubM : closure ({ξ.1} : Set X) ⊆ supportSet M :=
        (isClosed_supportSet M).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξ_mem)
      exact (Topology.IsEmbedding.inclusion hsubM).isInducing.topologicalKrullDim_le
    exact not_lt_of_ge (hle_M.trans hdim) (hηd ▸ hlt)
  rw [Finset.mem_image]
  exact ⟨⟨C, hfin.mem_toFinset.mpr hC⟩, Finset.mem_attach _ _, hη_eq.symm⟩

/-- **Snapper Devissage**: for any coherent sheaf `M` with `supportDim M ≤ d` on a proper
`k`-scheme `X` (`[Infinite k]`) carrying an ample line bundle `H`, and any finite set `T` of
`d`-dimensional points covering all `d`-dimensional points of `supportSet M`,
`Δ_{L₁, …, L_d}(M) = ∑_{η ∈ T} length(M_η) · Δ_{L₁|_{Z_η}, …, L_d|_{Z_η}}(𝒪_{Z_η})`. -/
theorem snapperDiff_eq_sum_stalkLength_mul (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    {d : ℕ} (Ls : List (InvertibleSheaf X)) (hLs : Ls.length = d)
    (T : Finset X)
    (hT_dim : ∀ η ∈ T, topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞))
    (M : X.Modules) [M.IsCoherent]
    (hM_dim : supportDim M ≤ (d : WithBot ℕ∞))
    (hT_cov : ∀ η ∈ supportSet M, topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞) →
      η ∈ T) :
    snapperDiff k Ls M =
      ∑ η ∈ T, (stalkLength M η : ℤ) *
        snapperDiff k (Ls.map (InvertibleSheaf.pullback (closedPointClosureι η)).obj)
          (𝟙_ (closedPointClosure η).Modules) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  have hmin_of_dim : ∀ (F : X.Modules) [F.IsCoherent], supportDim F ≤ (d : WithBot ℕ∞) →
      ∀ η ∈ T, Module.length (X.presheaf.stalk η) (F.presheaf.stalk η) ≠ ⊤ := by
    intro F _ hFdim η hηT
    refine length_stalk_ne_top_of_minimal_support F η fun y hyF hyη ↦ ?_
    by_contra hne
    have hη_in : η ∈ closure ({y} : Set X) := specializes_iff_mem_closure.mp hyη
    have hsub_cl : closure ({η} : Set X) ⊆ closure ({y} : Set X) :=
      isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη_in)
    have hy_not : y ∉ closure ({η} : Set X) := fun hmem ↦
      hne (hyη.antisymm (specializes_iff_mem_closure.mpr hmem)).eq
    have hcl_subF : closure ({y} : Set X) ⊆ supportSet F :=
      (isClosed_supportSet F).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hyF)
    let Zy := closedPointClosure y
    let iy := closedPointClosureι y
    have hZy_dim : topologicalKrullDim Zy = topologicalKrullDim (closure ({y} : Set X)) :=
      topologicalKrullDim_closedPointClosure y
    let Sη : Set Zy := iy.base ⁻¹' closure ({η} : Set X)
    have hSη_closed : IsClosed Sη := isClosed_closure.preimage iy.continuous
    have hgen_not : genericPoint Zy ∉ Sη := by
      change iy.base (genericPoint Zy) ∉ closure ({η} : Set X)
      rwa [closedPointClosureι_genericPoint y]
    have hSη_dim : topologicalKrullDim Sη = topologicalKrullDim (closure ({η} : Set X)) := by
      have hrange : iy.base '' Sη = closure ({η} : Set X) := by
        rw [Set.image_preimage_eq_iff]
        change closure ({η} : Set X) ⊆
          Set.range (Scheme.IdealSheafData.vanishingIdeal _).subschemeι.base
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact hsub_cl
      let e : Sη ≃ₜ closure ({η} : Set X) :=
        ((iy.isClosedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
          (Homeomorph.setCongr (by
            simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hrange))
      exact e.isHomeomorph.topologicalKrullDim_eq
    have _ : LocallyOfFiniteType (Zy ↘ Spec (.of k)) := by
      change LocallyOfFiniteType (iy ≫ (X ↘ Spec (.of k)))
      infer_instance
    have hlt := topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k) hSη_closed hgen_not
    rw [hSη_dim, hZy_dim, hT_dim η hηT] at hlt
    have hle : topologicalKrullDim (closure ({y} : Set X)) ≤ (d : WithBot ℕ∞) :=
      ((Topology.IsEmbedding.inclusion hcl_subF).isInducing.topologicalKrullDim_le).trans hFdim
    exact not_lt_of_ge hle hlt
  suffices h : ∀ (N : ℕ) (F : X.Modules) [F.IsCoherent],
      supportDim F ≤ (d : WithBot ℕ∞) →
      (∀ η ∈ supportSet F, topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞) →
        η ∈ T) →
      (∑ η ∈ T, stalkLength F η) = N →
      snapperDiff k Ls F =
        ∑ η ∈ T, (stalkLength F η : ℤ) *
          snapperDiff k (Ls.map (InvertibleSheaf.pullback (closedPointClosureι η)).obj)
            (𝟙_ (closedPointClosure η).Modules) from
    h (∑ η ∈ T, stalkLength M η) M hM_dim hT_cov rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro F _ hFdim hFcov hFsum
    by_cases hN0 : N = 0
    · have hall0 : ∀ η ∈ T, stalkLength F η = 0 := by
        intro η hηT
        have hle := Finset.single_le_sum (f := fun x ↦ stalkLength F x)
          (fun _ _ ↦ Nat.zero_le _) hηT
        omega
      have hrhs : (∑ η ∈ T, (stalkLength F η : ℤ) *
          snapperDiff k (Ls.map (InvertibleSheaf.pullback (closedPointClosureι η)).obj)
            (𝟙_ (closedPointClosure η).Modules)) = 0 :=
        Finset.sum_eq_zero fun η hηT ↦ by rw [hall0 η hηT]; simp
      rw [hrhs]
      have hFlt : supportDim F < (Ls.length : WithBot ℕ∞) := by
        rw [hLs]
        rcases (supportSet F).eq_empty_or_nonempty with hemp | hne
        · have _ : IsEmpty (IrreducibleCloseds (supportSet F)) :=
            ⟨fun C ↦ by obtain ⟨⟨x, hx⟩, _⟩ := C.isIrreducible.nonempty; rw [hemp] at hx; exact hx⟩
          change Order.krullDim (IrreducibleCloseds (supportSet F)) < (d : WithBot ℕ∞)
          rw [Order.krullDim_eq_bot]
          exact WithBot.bot_lt_coe _
        · have hpt_lt : ∀ ξ ∈ supportSet F,
              topologicalKrullDim (closure ({ξ} : Set X)) < (d : WithBot ℕ∞) := by
            intro ξ hξF
            have hsub : closure ({ξ} : Set X) ⊆ supportSet F :=
              (isClosed_supportSet F).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξF)
            have hle : topologicalKrullDim (closure ({ξ} : Set X)) ≤ (d : WithBot ℕ∞) :=
              ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans hFdim
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            have hξT : ξ ∈ T := hFcov ξ hξF heq
            have h0 : stalkLength F ξ = 0 := hall0 ξ hξT
            have hpos := (stalkLength_pos_iff_nontrivial_of_ne_top F ξ
              (hmin_of_dim F hFdim ξ hξT)).mpr hξF
            omega
          have _ : NoetherianSpace (supportSet F) := inferInstance
          have _ : QuasiSober (supportSet F) :=
            (isClosed_supportSet F).isClosedEmbedding_subtypeVal.quasiSober
          have _ : Finite (irreducibleComponents (supportSet F)) :=
            (NoetherianSpace.finite_irreducibleComponents (α := supportSet F)).to_subtype
          obtain ⟨x₀, hx₀⟩ := hne
          have _ : Nonempty (irreducibleComponents (supportSet F)) :=
            ⟨⟨irreducibleComponent ⟨x₀, hx₀⟩, irreducibleComponent_mem_irreducibleComponents _⟩⟩
          change topologicalKrullDim (supportSet F) < (d : WithBot ℕ∞)
          rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
          obtain ⟨C, hCeq⟩ := exists_eq_ciSup_of_finite
            (f := fun C : irreducibleComponents (supportSet F) ↦ topologicalKrullDim C.1)
          rw [← hCeq]
          let ξ : supportSet F := C.2.1.genericPoint
          have hC_cl : Subtype.val '' C.1 = closure ({ξ.1} : Set X) := by
            have h1 : closure ({ξ} : Set (supportSet F)) = C.1 :=
              C.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C.1 C.2)
            rw [← h1]
            have h2 := (isClosed_supportSet F).isClosedEmbedding_subtypeVal.closure_image_eq
              ({ξ} : Set _)
            simpa only [Set.image_singleton] using h2.symm
          have hdimC : topologicalKrullDim C.1 = topologicalKrullDim (closure ({ξ.1} : Set X)) := by
            let e : C.1 ≃ₜ closure ({ξ.1} : Set X) :=
              (Topology.IsEmbedding.subtypeVal.comp
                Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
                (Homeomorph.setCongr (by
                  simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
                    using hC_cl))
            exact e.isHomeomorph.topologicalKrullDim_eq
          rw [hdimC]
          exact hpt_lt ξ.1 ξ.2
      exact snapperDiff_eq_zero_of_supportDim_lt k H hH Ls F hFlt
    · have hex_η : ∃ η ∈ T, 0 < stalkLength F η := by
        by_contra hall
        push Not at hall
        have h0 : ∑ η ∈ T, stalkLength F η = 0 :=
          Finset.sum_eq_zero fun η hηT ↦ Nat.eq_zero_of_le_zero (hall η hηT)
        exact hN0 (hFsum.symm.trans h0)
      obtain ⟨η, hηT, hη_pos⟩ := hex_η
      have hη_nt : Nontrivial (F.presheaf.stalk η) :=
        (stalkLength_pos_iff_nontrivial_of_ne_top F η (hmin_of_dim F hFdim η hηT)).mp hη_pos
      let Z := closedPointClosure η
      let i : Z ⟶ X := closedPointClosureι η
      have _ : IsNoetherian Z := isNoetherian_of_finiteType i
      have _ : IsLocallyNoetherian Z := inferInstance
      let G : Z.Modules := (Scheme.Modules.pullback i).obj F
      let Q : X.Modules := (pushforward i).obj G
      let π : F ⟶ Q := (pullbackPushforwardAdjunction i).unit.app F
      have _ : Epi π := epi_unit_app_of_isClosedImmersion i F
      have _ : G.IsCoherent := inferInstance
      have _ : Q.IsCoherent := Scheme.Modules.isCoherent_pushforward_of_isFinite i G
      let K : X.Modules := kernel π
      have _ : K.IsCoherent := inferInstance
      let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π))
          inferInstance inferInstance
      have hK_sub : supportSet K ⊆ supportSet F := supportSet_subset_of_mono (kernel.ι π)
      have hK_dim : supportDim K ≤ (d : WithBot ℕ∞) :=
        (supportDim_le_of_subset hK_sub).trans hFdim
      have hK_cov : ∀ x ∈ supportSet K,
          topologicalKrullDim (closure ({x} : Set X)) = (d : WithBot ℕ∞) → x ∈ T :=
        fun x hx hxd ↦ hFcov x (hK_sub hx) hxd
      have hadd (η' : X) (hη'T : η' ∈ T) :
          stalkLength F η' = stalkLength K η' + stalkLength Q η' :=
        stalkLength_shortExact hS η' (hmin_of_dim F hFdim η' hη'T)
      have hQ_zero_ne (η' : X) (hη'T : η' ∈ T) (hne : η' ≠ η) : stalkLength Q η' = 0 := by
        have hnot_range : η' ∉ Set.range i.base := by
          intro hmem
          have hcl : η' ∈ closure ({η} : Set X) := by
            change η' ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal _).subschemeι.base at hmem
            rw [Scheme.IdealSheafData.range_subschemeι,
              Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
            exact hmem
          have hsp : η ⤳ η' := specializes_iff_mem_closure.mpr hcl
          have hsub_cl : closure ({η'} : Set X) ⊆ closure ({η} : Set X) :=
            isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hcl)
          have hη_not : η ∉ closure ({η'} : Set X) := fun hm ↦
            hne ((specializes_iff_mem_closure.mpr hm).antisymm hsp).eq
          let S' : Set Z := i.base ⁻¹' closure ({η'} : Set X)
          have hS'_closed : IsClosed S' := isClosed_closure.preimage i.continuous
          have hgen_not : genericPoint Z ∉ S' := by
            change i.base (genericPoint Z) ∉ closure ({η'} : Set X)
            rwa [closedPointClosureι_genericPoint η]
          have hS'_dim : topologicalKrullDim S' = topologicalKrullDim (closure ({η'} : Set X)) := by
            have hr : i.base '' S' = closure ({η'} : Set X) := by
              rw [Set.image_preimage_eq_iff]
              change closure ({η'} : Set X) ⊆
                Set.range (Scheme.IdealSheafData.vanishingIdeal _).subschemeι.base
              rw [Scheme.IdealSheafData.range_subschemeι,
                Scheme.IdealSheafData.coe_support_vanishingIdeal]
              exact hsub_cl
            let e : S' ≃ₜ closure ({η'} : Set X) :=
              ((i.isClosedEmbedding.isEmbedding.comp
                Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
                (Homeomorph.setCongr (by
                  simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
                    using hr))
            exact e.isHomeomorph.topologicalKrullDim_eq
          have _ : LocallyOfFiniteType (Z ↘ Spec (.of k)) := by
            change LocallyOfFiniteType (i ≫ (X ↘ Spec (.of k)))
            infer_instance
          have hlt := topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
            hS'_closed hgen_not
          rw [hS'_dim, topologicalKrullDim_closedPointClosure η, hT_dim η hηT,
            hT_dim η' hη'T] at hlt
          exact lt_irrefl _ hlt
        have hnot_supp : η' ∉ supportSet Q := by
          rw [supportSet_pushforward_closedImmersion]
          rintro ⟨z, _, rfl⟩
          exact hnot_range ⟨z, rfl⟩
        have _ : Subsingleton (Q.presheaf.stalk η') :=
          not_nontrivial_iff_subsingleton.mp hnot_supp
        exact stalkLength_eq_zero_of_subsingleton Q η'
      have hQ_pos : 0 < stalkLength Q η := by
        have hQnt : Nontrivial (Q.presheaf.stalk η) :=
          nontrivial_stalk_pushforward_pullback_closedPointClosure F η hη_nt
        have hQfin : Module.length (X.presheaf.stalk η) (Q.presheaf.stalk η) ≠ ⊤ := by
          have hQsub : supportSet Q ⊆ supportSet F := supportSet_subset_of_epi π
          exact hmin_of_dim Q ((supportDim_le_of_subset hQsub).trans hFdim) η hηT
        exact (stalkLength_pos_iff_nontrivial_of_ne_top Q η hQfin).mpr hQnt
      have hK_lt : (∑ η' ∈ T, stalkLength K η') < N := by
        rw [← hFsum]
        calc ∑ η' ∈ T, stalkLength K η'
            < ∑ η' ∈ T, (stalkLength K η' + stalkLength Q η') :=
              Finset.sum_lt_sum (fun η' _ ↦ Nat.le_add_right _ _)
                ⟨η, hηT, Nat.lt_add_of_pos_right hQ_pos⟩
          _ = ∑ η' ∈ T, stalkLength F η' :=
              Finset.sum_congr rfl fun η' hη'T ↦ (hadd η' hη'T).symm
      have hQ_snap : snapperDiff k Ls Q =
          (stalkLength Q η : ℤ) *
            snapperDiff k (Ls.map (InvertibleSheaf.pullback i).obj) (𝟙_ Z.Modules) := by
        have hH_Z : ((InvertibleSheaf.pullback i).obj H).IsAmple := by
          rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
          exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion i
        have hZ_dim : topologicalKrullDim Z ≤ (d : WithBot ℕ∞) := by
          rw [topologicalKrullDim_closedPointClosure η, hT_dim η hηT]
        have hlen_map : (Ls.map (InvertibleSheaf.pullback i).obj).length = d := by
          rw [List.length_map, hLs]
        have _ : IsProper (Z ↘ Spec (.of k)) := by
          change IsProper (i ≫ (X ↘ Spec (.of k)))
          infer_instance
        have h1 := snapperDiff_pushforward_closedImmersion k i Ls G
        have h2 := snapperDiff_eq_stalkLength_mul_unit_of_isIntegral k
          ((InvertibleSheaf.pullback i).obj H) hH_Z hZ_dim
          (Ls.map (InvertibleSheaf.pullback i).obj) hlen_map G
        have hlen_eq : stalkLength Q η = stalkLength G (genericPoint Z) := by
          have hgen : i.base (genericPoint Z) = η := closedPointClosureι_genericPoint η
          exact (congrArg (stalkLength Q) hgen.symm).trans
            (stalkLength_pushforward_closedImmersion i G (genericPoint Z))
        rw [h1, h2, hlen_eq]
      have hF_exact := snapperDiff_shortExact k H hH Ls hS
      have hK_ih := ih (∑ η' ∈ T, stalkLength K η') hK_lt K hK_dim hK_cov rfl
      rw [hF_exact, hK_ih, hQ_snap]
      have hQ_sum : (stalkLength Q η : ℤ) *
          snapperDiff k (Ls.map (InvertibleSheaf.pullback i).obj) (𝟙_ Z.Modules) =
          ∑ η' ∈ T, (stalkLength Q η' : ℤ) *
            snapperDiff k (Ls.map (InvertibleSheaf.pullback (closedPointClosureι η')).obj)
              (𝟙_ (closedPointClosure η').Modules) := by
        rw [Finset.sum_eq_single η]
        · intro η' hη'T hne
          rw [hQ_zero_ne η' hη'T hne]; simp
        · intro hnot; exact (hnot hηT).elim
      rw [hQ_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η' hη'T ↦ ?_
      rw [← add_mul]
      congr 1
      exact_mod_cast (hadd η' hη'T).symm

end Devissage

/-! ### Section 2: Effective Cartier Divisors, Curves, and the Normalization Bridge -/

section CurvesAndCartier

variable (k : Type u) [Field k]

/-- Pushforward along an affine morphism intertwines `snapperDiff` with pullback of line bundles. -/
theorem snapperDiff_pushforward_isAffineHom {Z X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    (f : Z ⟶ X) [IsAffineHom f] [f.IsOver (Spec (.of k))]
    (Ls : List (InvertibleSheaf X)) (G : Z.Modules) [G.IsQuasicoherent] :
    snapperDiff k Ls ((pushforward f).obj G) =
      snapperDiff k (Ls.map (InvertibleSheaf.pullback f).obj) G := by
  have _ : IsSeparated (terminal.from X) := by
    have hcomp : terminal.from X = (X ↘ Spec (.of k)) ≫ terminal.from (Spec (.of k)) :=
      Subsingleton.elim _ _
    rw [hcomp]
    infer_instance
  have _ : IsClosedImmersion (Limits.pullback.diagonal (terminal.from X)) := inferInstance
  have _ : IsAffineHom (Limits.pullback.diagonal (terminal.from X)) := inferInstance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have hcov_all : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := fun x _ ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov_all
  let Uf : ↥s → X.Opens := fun i ↦ i.1.1
  have hUf : ∀ i : ↥s, IsAffineOpen (Uf i) := fun i ↦ i.1.2
  have hcov : ⨆ i : ↥s, Uf i = ⊤ := Opens.ext (by
    rw [Opens.coe_iSup, Opens.coe_top]
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨U, hUs, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨⟨U, hUs⟩, hxU⟩)
  induction Ls generalizing G with
  | nil =>
    simp only [List.map_nil, snapperDiff_nil]
    exact sheafChi_pushforward_isAffineHom k f Uf hUf hcov G
  | cons L Ls ih =>
    simp only [List.map_cons, snapperDiff_cons]
    let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
    let LZ : InvertibleSheaf Z := (InvertibleSheaf.pullback f).obj L
    have _ : LZ.dual.obj.IsQuasicoherent := isQuasicoherent_invertibleObj LZ.dual
    have _ : (G ⊗ LZ.dual.obj).IsQuasicoherent := inferInstance
    have hpullE : ((FiniteLocallyFreeSheaf.pullback f).obj E).obj =
        ((InvertibleSheaf.pullback f).obj L.dual).obj :=
      (FiniteLocallyFreeSheaf.pullback_obj_obj f E).trans
        (InvertibleSheaf.pullback_obj_obj f L.dual).symm
    have hdual_mk : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj L.dual) =
        LineBundleClass.mk LZ.dual := by
      have h1 := LineBundleClass.pullback_inv f (LineBundleClass.mk L)
      simpa only [LineBundleClass.inv_mk, LineBundleClass.pullback_mk, LZ] using h1
    let eProj : (pushforward f).obj G ⊗ L.dual.obj ≅
        (pushforward f).obj (G ⊗ LZ.dual.obj) :=
      (β_ ((pushforward f).obj G) L.dual.obj) ≪≫
        (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E).app G ≪≫
        (pushforward f).mapIso
          (whiskerRightIso (eqToIso hpullE ≪≫ (LineBundleClass.mk_eq_mk_iff.mp hdual_mk).some) G ≪≫
            (β_ LZ.dual.obj G))
    rw [ih G, snapperDiff_congr k Ls eProj, ih (G ⊗ LZ.dual.obj)]

/-- Effective Cartier divisor restriction formula for `snapperDiff`: cutting by `𝒪_X(D)` turns a
Snapper difference of `𝒪_X` into the Snapper difference of the structure sheaf of `D`. -/
theorem snapperDiff_cons_eq_subscheme {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (H : InvertibleSheaf X) (hH : H.IsAmple)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (Ls : List (InvertibleSheaf X)) :
    snapperDiff k (hI.divisorLineBundle :: Ls) (𝟙_ X.Modules) =
      snapperDiff k Ls ((pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  have _ : IsNoetherian I.subscheme := isNoetherian_of_finiteType I.subschemeι
  have _ : IsLocallyNoetherian I.subscheme := inferInstance
  have _ : I.sheaf.IsCoherent :=
    (isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
      ⟨inferInstance,
        hI.toInvertibleSheaf_obj ▸ isFiniteType_invertibleObj hI.toInvertibleSheaf⟩
  have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
  have _ : ((pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι (𝟙_ I.subscheme.Modules)
  have hS := snapperDiff_shortExact k H hH Ls I.shortExact_toPushforwardSubscheme
  have hmk : LineBundleClass.mk hI.divisorLineBundle.dual =
      LineBundleClass.mk hI.toInvertibleSheaf := by
    rw [← LineBundleClass.inv_mk, hI.mk_divisorLineBundle, inv_inv]
  obtain ⟨eD⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let eIso : (𝟙_ X.Modules) ⊗ hI.divisorLineBundle.dual.obj ≅ I.sheaf :=
    (λ_ hI.divisorLineBundle.dual.obj) ≪≫ eD ≪≫ eqToIso hI.toInvertibleSheaf_obj
  rw [snapperDiff_cons, snapperDiff_congr k Ls eIso]
  change snapperDiff k Ls (𝟙_ X.Modules) =
    snapperDiff k Ls I.sheaf +
      snapperDiff k Ls ((pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) at hS
  linarith

/-- On a normal proper curve `C` over `k`, the 1-fold Snapper difference `Δ_L(𝒪_C)` equals
`-deg_k(L^∨)`. -/
theorem snapperDiff_singleton_eq_neg_eulerDegree_dual {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsNormalScheme C] (L : InvertibleSheaf C) :
    snapperDiff k [L] (𝟙_ C.Modules) = -(L.dual.eulerDegree k) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C := inferInstance
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk (x := y.1) y.2
  have _ : L.dual.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L.dual
  have h0 : sheafChi k (𝟙_ C.Modules) =
      Scheme.Modules.eulerCharBelow k C (𝟙_ C.Modules) 2 :=
    sheafChi_eq_eulerCharBelow k (𝟙_ C.Modules) 2 fun i hi ↦
      subsingleton_cohomology_of_two_le_of_isCurveOver k (𝟙_ C.Modules) i hi
  have h1 : sheafChi k ((𝟙_ C.Modules) ⊗ L.dual.obj) =
      Scheme.Modules.eulerCharBelow k C L.dual.obj 2 := by
    rw [sheafChi_congr k (λ_ L.dual.obj)]
    exact sheafChi_eq_eulerCharBelow k L.dual.obj 2 fun i hi ↦
      subsingleton_cohomology_of_two_le_of_isCurveOver k L.dual.obj i hi
  rw [snapperDiff_cons, snapperDiff_nil, snapperDiff_nil, h0, h1,
    InvertibleSheaf.eulerDegree_eq_sub_unit]
  change Scheme.Modules.eulerCharBelow k C (𝟙_ C.Modules) 2 -
      Scheme.Modules.eulerCharBelow k C L.dual.obj 2 =
    -(Scheme.Modules.eulerCharBelow k C L.dual.obj 2 -
      Scheme.Modules.eulerCharBelow k C (𝟙_ C.Modules) 2)
  ring

/-- On a normal proper curve `C` over `k`, `Δ_L(𝒪_C) = deg_k(L)`. -/
theorem snapperDiff_singleton_eq_eulerDegree_of_normal {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsNormalScheme C] (L : InvertibleSheaf C) :
    snapperDiff k [L] (𝟙_ C.Modules) = L.eulerDegree k := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C := inferInstance
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk (x := y.1) y.2
  have _ : Fact (∀ x : C, Order.coheight x ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  let F₀ := InvertibleSheaf.trivial C
  have _ : F₀.obj.IsQuasicoherent := isQuasicoherent_invertibleObj F₀
  have _ : F₀.obj.IsFiniteType := isFiniteType_invertibleObj F₀
  have _ : FiniteDimensional k (Cohomology F₀.obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k F₀.obj 0
  have _ : FiniteDimensional k (Cohomology F₀.obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k F₀.obj 1
  have hinv := LineBundleClass.intersectionNumber_inv_of_isIntegral k (𝟙 C) (LineBundleClass.mk L)
  simp only [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id,
    LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mk] at hinv
  rw [snapperDiff_singleton_eq_neg_eulerDegree_dual k L, hinv, neg_neg]

/-- The normalization of an integral proper curve over a field is again an integral proper curve
over that field. -/
private lemma isCurveOver_normalization {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] :
    let _ : C.normalization.Over (Spec (.of k)) := ⟨C.fromNormalization ≫ (C ↘ Spec (.of k))⟩
    C.normalization.IsCurveOver k := by
  let ν : C.normalization ⟶ C := C.fromNormalization
  let _ : C.normalization.Over (Spec (.of k)) := ⟨ν ≫ (C ↘ Spec (.of k))⟩
  have _ : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsNagataScheme C := IsNagataScheme.of_locallyOfFiniteType_field (C ↘ Spec (.of k))
  have _ : IsFinite ν := IsNagataScheme.isFinite_fromNormalization
  have _ : IsProper (C.normalization ↘ Spec (.of k)) := by
    change IsProper (ν ≫ (C ↘ Spec (.of k)))
    infer_instance
  have hdense := IsNagataScheme.dense_and_isOpen_normalLocus C
  have hη_norm : genericPoint C ∈ C.normalLocus :=
    ((genericPoint_spec C).mem_open_set_iff hdense.2).mpr (by simpa using hdense.1.nonempty)
  let U : C.Opens := ⟨C.normalLocus, hdense.2⟩
  have _ : IsIso (ν ∣_ U) :=
    (C.isIso_morphismRestrict_fromNormalization_iff_subset_normalLocus U).mpr le_rfl
  have hgen_map : ν.base (genericPoint C.normalization) = genericPoint C :=
    C.fromNormalization_genericPoint
  have hdim_norm : topologicalKrullDim C.normalization = 1 := by
    have hcl_norm : closure ({genericPoint C.normalization} : Set C.normalization) = Set.univ :=
      genericPoint_spec C.normalization
    have hcl_C : closure ({genericPoint C} : Set C) = Set.univ := genericPoint_spec C
    have hfin_res : ν.residueDegree (genericPoint C.normalization) ≠ 0 := by
      have hη_pre : genericPoint C.normalization ∈ ν ⁻¹ᵁ U := by
        change ν.base (genericPoint C.normalization) ∈ U
        rwa [hgen_map]
      let ηU : (ν ⁻¹ᵁ U).toScheme := ⟨genericPoint C.normalization, hη_pre⟩
      have hcomp := congrArg (fun f : (ν ⁻¹ᵁ U).toScheme ⟶ C ↦ f.residueDegree ηU)
        (morphismRestrict_ι ν U)
      simp only [Scheme.Hom.residueDegree_comp,
        Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, mul_one] at hcomp
      change 1 = ν.residueDegree (genericPoint C.normalization) at hcomp
      omega
    have h1 := TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero k ν
      hfin_res
    rw [hgen_map] at h1
    have hC1 : topologicalKrullDim C = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one k
    have hht_C : (Order.height (genericPoint C) : WithBot ℕ∞) = topologicalKrullDim C := by
      rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, hcl_C,
        (Homeomorph.Set.univ C).isHomeomorph.topologicalKrullDim_eq]
    have hht_N : (Order.height (genericPoint C.normalization) : WithBot ℕ∞) =
        topologicalKrullDim C.normalization := by
      rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, hcl_norm,
        (Homeomorph.Set.univ C.normalization).isHomeomorph.topologicalKrullDim_eq]
    rw [← hht_N, ← h1, hht_C, hC1]
  exact ⟨hdim_norm⟩

/-- **Curve Normalization Bridge**: for any (possibly singular) integral proper curve `C` over an
infinite field `k` carrying an ample line bundle `H`, and any morphism `ι : C ⟶ X`,
`Δ_{ι^* L}(𝒪_C) = (L · (C.fromNormalization ≫ ι))`. -/
theorem snapperDiff_singleton_eq_intersectionNumber_normalization [Infinite k]
    {C X : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] (H : InvertibleSheaf C) (hH : H.IsAmple)
    (ι : C ⟶ X) (L : InvertibleSheaf X) :
    let _ : C.normalization.Over (Spec (.of k)) := ⟨C.fromNormalization ≫ (C ↘ Spec (.of k))⟩
    snapperDiff k [(InvertibleSheaf.pullback ι).obj L] (𝟙_ C.Modules) =
      LineBundleClass.intersectionNumber k (C.fromNormalization ≫ ι) (LineBundleClass.mk L) := by
  let ν : C.normalization ⟶ C := C.fromNormalization
  let _ : C.normalization.Over (Spec (.of k)) := ⟨ν ≫ (C ↘ Spec (.of k))⟩
  have _ : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsNagataScheme C := IsNagataScheme.of_locallyOfFiniteType_field (C ↘ Spec (.of k))
  have _ : IsFinite ν := IsNagataScheme.isFinite_fromNormalization
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C := inferInstance
  have _ : C.normalization.IsCurveOver k := isCurveOver_normalization k
  have hdense := IsNagataScheme.dense_and_isOpen_normalLocus C
  have hη_norm : genericPoint C ∈ C.normalLocus :=
    ((genericPoint_spec C).mem_open_set_iff hdense.2).mpr (by simpa using hdense.1.nonempty)
  let U : C.Opens := ⟨C.normalLocus, hdense.2⟩
  have hηU : genericPoint C ∈ U := hη_norm
  let u : 𝟙_ C.Modules ⟶ (pushforward ν).obj (𝟙_ C.normalization.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom
  have _ : Mono u := Scheme.Hom.mono_unitToPushforwardObjUnit ν
  let Q : C.Modules := cokernel u
  have _ : Q.IsQuasicoherent := Scheme.Hom.isQuasicoherent_cokernel_unitToPushforwardObjUnit ν
  have _ : ((pushforward ν).obj (𝟙_ C.normalization.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite ν (𝟙_ C.normalization.Modules)
  have _ : (𝟙_ C.Modules).IsCoherent := inferInstance
  have _ : Q.IsCoherent := inferInstance
  have hS : (ShortComplex.cokernelSequence u).ShortExact :=
    TauCeti.cokernelSequence_shortExact u
  have hQ_η : genericPoint C ∉ supportSet Q := by
    have hu_surj : Function.Surjective ((moduleStalkFunctor C (genericPoint C)).map u) := by
      intro g
      obtain ⟨W, hηW, s, rfl⟩ :=
        ((pushforward ν).obj (𝟙_ C.normalization.Modules)).presheaf.exists_germ_eq g
      let V : C.Opens := W ⊓ U
      have hηV : genericPoint C ∈ V := ⟨hηW, hηU⟩
      have hVU : V ≤ U := inf_le_right
      have _ : IsIso (ν ∣_ V) :=
        (C.isIso_morphismRestrict_fromNormalization_iff_subset_normalLocus V).mpr hVU
      have hbijV : Function.Bijective (ν.app V) := by
        have hcomp := morphismRestrict_appTop ν V
        have _ : IsIso (ν.app (V.ι ''ᵁ ⊤) ≫
            C.normalization.presheaf.map
              (eqToHom (image_morphismRestrict_preimage ν V ⊤)).op) :=
          hcomp ▸ (Scheme.Γ.mapIso (asIso (ν ∣_ V)).op).isIso_hom
        have h2 : IsIso (ν.app (V.ι ''ᵁ ⊤)) :=
          IsIso.of_isIso_comp_right (ν.app (V.ι ''ᵁ ⊤))
            (C.normalization.presheaf.map (eqToHom (image_morphismRestrict_preimage ν V ⊤)).op)
        have htop : V.ι ''ᵁ ⊤ = V := Opens.ext (by simp)
        have _ : IsIso (ν.app V) := htop ▸ h2
        exact ConcreteCategory.bijective_of_isIso (ν.app V)
      obtain ⟨r, hr⟩ := hbijV.2 (((pushforward ν).obj (𝟙_ C.normalization.Modules)).presheaf.map
        (homOfLE inf_le_left : V ⟶ W).op s)
      let r' : (𝟙_ C.Modules).presheaf.obj (op V) := r
      refine ⟨(𝟙_ C.Modules).presheaf.germ V (genericPoint C) hηV r', ?_⟩
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (genericPoint C)).map u.mapPresheaf
        ((𝟙_ C.Modules).presheaf.germ V (genericPoint C) hηV r') = _
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      change ((pushforward ν).obj (𝟙_ C.normalization.Modules)).presheaf.germ V (genericPoint C)
        hηV (ν.app V r) = _
      rw [hr]
      exact TopCat.Presheaf.germ_res_apply
        ((pushforward ν).obj (𝟙_ C.normalization.Modules)).presheaf
        (homOfLE inf_le_left : V ⟶ W) (genericPoint C) hηV s
    let stalkF := moduleStalkFunctor C (genericPoint C)
    let Sx := (ShortComplex.cokernelSequence u).map stalkF
    have hSx : Sx.ShortExact := hS.map_of_exact stalkF
    have hsubQ : Subsingleton (stalkF.obj Q) := by
      refine (subsingleton_iff_forall_eq 0).mpr fun c ↦ ?_
      obtain ⟨b, rfl⟩ := (AddCommGrpCat.epi_iff_surjective Sx.g).mp hSx.epi_g c
      obtain ⟨a, rfl⟩ := hu_surj b
      change (Sx.f ≫ Sx.g) a = 0
      rw [Sx.zero]; rfl
    rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial]
    exact not_not.mpr hsubQ
  have hQ_snap : snapperDiff k [(InvertibleSheaf.pullback ι).obj L] Q = 0 := by
    have hC1 : topologicalKrullDim C = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one k
    have hlt : supportDim Q < (([(InvertibleSheaf.pullback ι).obj L]).length : WithBot ℕ∞) := by
      change topologicalKrullDim (supportSet Q) < _
      simpa only [List.length_singleton, Nat.cast_one, ← hC1] using
        topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
          (isClosed_supportSet Q) hQ_η
    exact snapperDiff_eq_zero_of_supportDim_lt k H hH _ Q hlt
  have _ : (ShortComplex.cokernelSequence u).X₁.IsCoherent :=
    inferInstanceAs (𝟙_ C.Modules).IsCoherent
  have _ : (ShortComplex.cokernelSequence u).X₂.IsCoherent :=
    inferInstanceAs ((pushforward ν).obj (𝟙_ C.normalization.Modules)).IsCoherent
  have _ : (ShortComplex.cokernelSequence u).X₃.IsCoherent :=
    inferInstanceAs Q.IsCoherent
  have hex := snapperDiff_shortExact k H hH [(InvertibleSheaf.pullback ι).obj L] hS
  change snapperDiff k [(InvertibleSheaf.pullback ι).obj L]
      ((pushforward ν).obj (𝟙_ C.normalization.Modules)) =
    snapperDiff k [(InvertibleSheaf.pullback ι).obj L] (𝟙_ C.Modules) +
      snapperDiff k [(InvertibleSheaf.pullback ι).obj L] Q at hex
  rw [hQ_snap, add_zero] at hex
  rw [← hex, snapperDiff_pushforward_isAffineHom k ν [(InvertibleSheaf.pullback ι).obj L]
      (𝟙_ C.normalization.Modules)]
  simp only [List.map_cons, List.map_nil]
  rw [snapperDiff_singleton_eq_eulerDegree_of_normal k,
    LineBundleClass.intersectionNumber_mk]
  have hmk : LineBundleClass.mk
      ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback ι).obj L)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (ν ≫ ι)).obj L) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact InvertibleSheaf.eulerDegree_congr k e

/-- Under `NumericalAnticanonicalGeMul k m (.mk L)`, the 1-fold Snapper inequality
`m · Δ_{ι^* L}(𝒪_C) ≤ Δ_{ι^* ω_X^∨}(𝒪_C)` holds on every (possibly singular) integral proper curve
`ι : C ⟶ X` over a perfect infinite field `k` carrying an ample line bundle. -/
theorem snapperDiff_singleton_ge_mul_of_numericalAnticanonicalGeMul [Infinite k] [PerfectField k]
    {X C : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over C (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [C.IsCurveOver k] (H : InvertibleSheaf C) (hH : H.IsAmple)
    (ι : C ⟶ X) [ι.IsOver (Spec (.of k))] (m : ℤ) (L : InvertibleSheaf X)
    (hge : X.NumericalAnticanonicalGeMul k m (LineBundleClass.mk L)) :
    m * snapperDiff k [(InvertibleSheaf.pullback ι).obj L] (𝟙_ C.Modules) ≤
      snapperDiff k [(InvertibleSheaf.pullback ι).obj (anticanonicalSheaf k X)] (𝟙_ C.Modules) := by
  let _ : C.normalization.Over (Spec (.of k)) := ⟨C.fromNormalization ≫ (C ↘ Spec (.of k))⟩
  have _ : C.fromNormalization.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : (C.fromNormalization ≫ ι).IsOver (Spec (.of k)) := inferInstance
  have _ : C.normalization.IsCurveOver k := isCurveOver_normalization k
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian C.normalization :=
    isNoetherian_of_finiteType (C.normalization ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C.normalization := inferInstance
  have _ : ∀ y : CodimensionOnePoint C.normalization,
      IsDiscreteValuationRing (C.normalization.presheaf.stalk (y : C.normalization)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk (x := y.1) y.2
  have _ : SmoothOfRelativeDimension 1 (C.normalization ↘ Spec (.of k)) :=
    Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField k C.normalization
  rw [snapperDiff_singleton_eq_intersectionNumber_normalization k H hH ι L,
    snapperDiff_singleton_eq_intersectionNumber_normalization k H hH ι (anticanonicalSheaf k X)]
  exact hge C.normalization (C.fromNormalization ≫ ι)

/-- Under `NumericalAnticanonicalEqMul k m (.mk L)`, the 1-fold Snapper equality
`Δ_{ι^* ω_X^∨}(𝒪_C) = m · Δ_{ι^* L}(𝒪_C)` holds on every (possibly singular) integral proper curve
`ι : C ⟶ X` over a perfect infinite field `k` carrying an ample line bundle. -/
theorem snapperDiff_singleton_eq_mul_of_numericalAnticanonicalEqMul [Infinite k] [PerfectField k]
    {X C : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over C (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [C.IsCurveOver k] (H : InvertibleSheaf C) (hH : H.IsAmple)
    (ι : C ⟶ X) [ι.IsOver (Spec (.of k))] (m : ℤ) (L : InvertibleSheaf X)
    (heq : X.NumericalAnticanonicalEqMul k m (LineBundleClass.mk L)) :
    snapperDiff k [(InvertibleSheaf.pullback ι).obj (anticanonicalSheaf k X)] (𝟙_ C.Modules) =
      m * snapperDiff k [(InvertibleSheaf.pullback ι).obj L] (𝟙_ C.Modules) := by
  let _ : C.normalization.Over (Spec (.of k)) := ⟨C.fromNormalization ≫ (C ↘ Spec (.of k))⟩
  have _ : C.fromNormalization.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : (C.fromNormalization ≫ ι).IsOver (Spec (.of k)) := inferInstance
  have _ : C.normalization.IsCurveOver k := isCurveOver_normalization k
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian C.normalization :=
    isNoetherian_of_finiteType (C.normalization ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C.normalization := inferInstance
  have _ : ∀ y : CodimensionOnePoint C.normalization,
      IsDiscreteValuationRing (C.normalization.presheaf.stalk (y : C.normalization)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk (x := y.1) y.2
  have _ : SmoothOfRelativeDimension 1 (C.normalization ↘ Spec (.of k)) :=
    Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField k C.normalization
  rw [snapperDiff_singleton_eq_intersectionNumber_normalization k H hH ι L,
    snapperDiff_singleton_eq_intersectionNumber_normalization k H hH ι (anticanonicalSheaf k X)]
  exact heq C.normalization (C.fromNormalization ≫ ι)

/-- Under `NumericalAnticanonicalGeMul k m (.mk L)`, the twisted anticanonical bundle
`L^{⊗ (-m)} ⊗ ω_X^∨` is nef on every (possibly singular) integral proper curve mapping to `X`. -/
theorem snapperDiff_singleton_nonneg_of_numericalAnticanonicalGeMul [Infinite k] [PerfectField k]
    {X C : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over C (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [C.IsCurveOver k] (H : InvertibleSheaf C) (hH : H.IsAmple)
    (ι : C ⟶ X) [ι.IsOver (Spec (.of k))] (m : ℤ) (L : InvertibleSheaf X)
    (hge : X.NumericalAnticanonicalGeMul k m (LineBundleClass.mk L)) :
    0 ≤ snapperDiff k [(InvertibleSheaf.pullback ι).obj
      ((L.zpow (-m)).tensorProduct (anticanonicalSheaf k X))] (𝟙_ C.Modules) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  have _ : IsLocallyNoetherian C := inferInstance
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj
        ((L.zpow (-m)).tensorProduct (anticanonicalSheaf k X))) =
      LineBundleClass.mk ((((InvertibleSheaf.pullback ι).obj L).zpow (-m)).tensorProduct
        ((InvertibleSheaf.pullback ι).obj (anticanonicalSheaf k X))) := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
      LineBundleClass.pullback_mul, LineBundleClass.mk_tensorProduct,
      InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk]
    congr 1
    simpa only [LineBundleClass.pullbackHom_apply] using
      (LineBundleClass.pullbackHom ι).map_zpow (LineBundleClass.mk L) (-m)
  have hlist : List.Forall₂ (fun A B : InvertibleSheaf C ↦
        LineBundleClass.mk A = LineBundleClass.mk B)
      [(InvertibleSheaf.pullback ι).obj ((L.zpow (-m)).tensorProduct (anticanonicalSheaf k X))]
      [(((InvertibleSheaf.pullback ι).obj L).zpow (-m)).tensorProduct
        ((InvertibleSheaf.pullback ι).obj (anticanonicalSheaf k X))] :=
    List.Forall₂.cons hmk List.Forall₂.nil
  rw [snapperDiff_congr_list k hlist (𝟙_ C.Modules)]
  have hC1 : supportDim (𝟙_ C.Modules) ≤ (1 : WithBot ℕ∞) :=
    Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  rw [snapperDiff_tensor_left k H hH _ _ [] (𝟙_ C.Modules) (by simpa using hC1),
    snapperDiff_zpow_left k H hH _ (-m) [] (𝟙_ C.Modules) (by simpa using hC1)]
  have hineq := snapperDiff_singleton_ge_mul_of_numericalAnticanonicalGeMul k H hH ι m L hge
  linarith

end CurvesAndCartier

end

end AlgebraicGeometry
