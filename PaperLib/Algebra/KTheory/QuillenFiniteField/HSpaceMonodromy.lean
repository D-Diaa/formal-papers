/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cellular
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.Topology.Homotopy.HurewiczFibration.MappingPath
public import TauCeti.Topology.Homotopy.MappingPath.Basic
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison
import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
import TauCeti.AlgebraicTopology.FundamentalGroupoid.HSpace
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.AlgebraicTopology.UniversalCover.Basic
import TauCeti.Topology.Covering.Pullback
import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# H-Space Fundamental Group Commutativity and Universal-Cover Trivial Monodromy

Proves that every connected H-space has abelian fundamental group
(`fundamentalGroup_comm_of_hSpace`), transports free (unpointed) H-space structures across homotopy
equivalences (`FreeHSpace`, `freeHSpaceOfHSpace`), proves every deck transformation of the
pulled-back universal cover over a cellular classifying space $K(\pi_1, 1)$ is homotopic to the
identity (`pullbackUniversalCover_simplyConnected_and_deckHomotopic`), and deduces that the
mapping-path Serre fibration over $K(\pi_1, 1)$ has simply connected fiber and trivial
fiber-homology monodromy (`mappingPath_fiber_simplyConnected_and_trivialMonodromy`).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §9.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.C and §4.2.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter IV.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Set Topology TauCeti
open scoped ContinuousMap HSpaces Topology Topology.Homotopy unitInterval

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceMonodromy

/-! ### 3. H-Space Fundamental Group Commutativity and Trivial Monodromy -/

section HSpaceTrivialMonodromy

/-- **Eckmann–Hilton for H-Spaces**: the fundamental group `π₁(X, e)` of any H-space is abelian
(`\label{lem:hw-pi1-comm}`). -/
theorem fundamentalGroup_comm_of_hSpace {X : Type*} [TopologicalSpace X] [HSpace X]
    (a b : FundamentalGroup X HSpace.e) : a * b = b * a := by
  let ε : (⟨(HSpace.e : X) ⋀ HSpace.e⟩ : FundamentalGroupoid X) ⟶ ⟨HSpace.e⟩ :=
    eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e)
  have hL (p : (⟨(HSpace.e : X)⟩ : FundamentalGroupoid X) ⟶ ⟨HSpace.e⟩) :
      HSpace.pathHmul (𝟙 (⟨HSpace.e⟩ : FundamentalGroupoid X)) p = ε ≫ p ≫ inv ε := by
    have h := HSpace.pathHmul_id_left_comp_eqToHom p
    calc HSpace.pathHmul (𝟙 _) p
        = HSpace.pathHmul (𝟙 _) p ≫ ε ≫ inv ε := by simp [ε]
      _ = (HSpace.pathHmul (𝟙 _) p ≫ ε) ≫ inv ε := by rw [Category.assoc]
      _ = (ε ≫ p) ≫ inv ε := by rw [h]
      _ = ε ≫ p ≫ inv ε := Category.assoc _ _ _
  have hR (p : (⟨(HSpace.e : X)⟩ : FundamentalGroupoid X) ⟶ ⟨HSpace.e⟩) :
      HSpace.pathHmul p (𝟙 (⟨HSpace.e⟩ : FundamentalGroupoid X)) = ε ≫ p ≫ inv ε := by
    have h := HSpace.pathHmul_id_right_comp_eqToHom p
    calc HSpace.pathHmul p (𝟙 _)
        = HSpace.pathHmul p (𝟙 _) ≫ ε ≫ inv ε := by simp [ε]
      _ = (HSpace.pathHmul p (𝟙 _) ≫ ε) ≫ inv ε := by rw [Category.assoc]
      _ = (ε ≫ p) ≫ inv ε := by rw [h]
      _ = ε ≫ p ≫ inv ε := Category.assoc _ _ _
  have h1 : HSpace.pathHmul a.toArrow b.toArrow =
      ε ≫ (a.toArrow ≫ b.toArrow) ≫ inv ε := by
    have hcomp := HSpace.pathHmul_comp a.toArrow (𝟙 _) (𝟙 _) b.toArrow
    rw [Category.comp_id, Category.id_comp, hR a.toArrow, hL b.toArrow] at hcomp
    simpa [Category.assoc] using hcomp
  have h2 : HSpace.pathHmul a.toArrow b.toArrow =
      ε ≫ (b.toArrow ≫ a.toArrow) ≫ inv ε := by
    have hcomp := HSpace.pathHmul_comp (𝟙 _) a.toArrow b.toArrow (𝟙 _)
    rw [Category.id_comp, Category.comp_id, hL b.toArrow, hR a.toArrow] at hcomp
    simpa [Category.assoc] using hcomp
  have h3 : a.toArrow ≫ b.toArrow = b.toArrow ≫ a.toArrow := by
    have h := h1.symm.trans h2
    have h' := (cancel_epi ε).1 h
    exact (cancel_mono (inv ε)).1 h'
  exact CategoryTheory.End.ext h3.symm

private lemma fundamentalGroup_comm_at_of_hSpace {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [HSpace X] (x₀ : X) (a b : FundamentalGroup X x₀) :
    a * b = b * a := by
  let γ : Path (HSpace.e : X) x₀ := PathConnectedSpace.somePath HSpace.e x₀
  let e : FundamentalGroup X HSpace.e ≃* FundamentalGroup X x₀ :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  rw [← map_mul, ← map_mul, fundamentalGroup_comm_of_hSpace a' b']

theorem bijective_abelianization_of_comm {G : Type*} [Group G]
    (hcomm : ∀ a b : G, a * b = b * a) :
    Function.Bijective (Group.Abelianization.of (G := G)) := by
  let inst : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  exact (@Group.Abelianization.equivOfComm G inst).bijective

theorem bijective_fundamentalGroup_map_of_isIso_homology₁_of_hSpace
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y] [HSpace X] [HSpace Y]
    (f : X ⟶ Y) (x₀ : X)
    (hH1 : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map f)) :
    Function.Bijective (FundamentalGroup.map f.hom x₀) := by
  have hBijH1 : Function.Bijective
      (HomologicalComplex.homologyMap ((singularChains ℤ).map f) 1).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 hH1
  have hEq : (fun a : Additive (Group.Abelianization (FundamentalGroup X x₀)) ↦
      Additive.ofMul (Group.Abelianization.map (FundamentalGroup.map f.hom x₀) a.toMul)) =
      (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (f x₀)).symm ∘
        (HomologicalComplex.homologyMap ((singularChains ℤ).map f) 1).hom ∘
        (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀) := by
    funext a
    simp only [Function.comp_apply]
    rw [TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv, AddEquiv.symm_apply_apply]
  have hBijAdd : Function.Bijective
      (fun a : Additive (Group.Abelianization (FundamentalGroup X x₀)) ↦
        Additive.ofMul (Group.Abelianization.map (FundamentalGroup.map f.hom x₀) a.toMul)) := by
    rw [hEq]
    exact (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (f x₀)).symm.bijective.comp
      (hBijH1.comp (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).bijective)
  have hBijAb : Function.Bijective (Group.Abelianization.map (FundamentalGroup.map f.hom x₀)) := by
    have hcomp : ⇑(Group.Abelianization.map (FundamentalGroup.map f.hom x₀)) =
        Additive.toMul ∘
          (fun a : Additive (Group.Abelianization (FundamentalGroup X x₀)) ↦
            Additive.ofMul (Group.Abelianization.map (FundamentalGroup.map f.hom x₀) a.toMul)) ∘
          Additive.ofMul := rfl
    rw [hcomp]
    exact Additive.toMul.bijective.comp (hBijAdd.comp Additive.ofMul.bijective)
  have hcommX := fundamentalGroup_comm_at_of_hSpace x₀
  have hcommY := fundamentalGroup_comm_at_of_hSpace (f x₀)
  have hAbX := bijective_abelianization_of_comm hcommX
  have hAbY := bijective_abelianization_of_comm hcommY
  have hnat : (Group.Abelianization.of (G := FundamentalGroup Y (f x₀))) ∘
      (FundamentalGroup.map f.hom x₀) =
      (Group.Abelianization.map (FundamentalGroup.map f.hom x₀)) ∘
        (Group.Abelianization.of (G := FundamentalGroup X x₀)) := by
    funext a
    exact (Group.Abelianization.map_of _ a).symm
  have hcompBij : Function.Bijective ((Group.Abelianization.of (G := FundamentalGroup Y (f x₀))) ∘
      (FundamentalGroup.map f.hom x₀)) := by
    rw [hnat]
    exact hBijAb.comp hAbX
  exact (Function.Bijective.of_comp_iff' hAbY _).1 hcompBij

/-- Free (unpointed) H-space structure transported across homotopy equivalences. -/
structure FreeHSpace (C : Type*) [TopologicalSpace C] where
  /-- Continuous H-space multiplication on `C`. -/
  hmul : C(C × C, C)
  /-- Homotopy identity element of `C`. -/
  e : C
  /-- Left homotopy unit witness `x ↦ hmul (e, x) ≃ id`. -/
  hL : (hmul.comp ((ContinuousMap.const C e).prodMk (ContinuousMap.id C))).Homotopy
    (ContinuousMap.id C)
  /-- Right homotopy unit witness `x ↦ hmul (x, e) ≃ id`. -/
  hR : (hmul.comp ((ContinuousMap.id C).prodMk (ContinuousMap.const C e))).Homotopy
    (ContinuousMap.id C)

/-- Transports an `HSpace` structure on `X` along a homotopy equivalence `φ : X ≃ₕ C` to a
`FreeHSpace` structure on `C`. -/
def freeHSpaceOfHSpace {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    [HSpace X] (φ : X ≃ₕ C) : FreeHSpace C where
  hmul := φ.toFun.comp (HSpace.hmul.comp (φ.invFun.prodMap φ.invFun))
  e := φ.toFun HSpace.e
  hL := by
    let lX : C(X, X) :=
      HSpace.hmul.comp ((ContinuousMap.const X HSpace.e).prodMk (ContinuousMap.id X))
    have h1 : ((φ.toFun.comp (HSpace.hmul.comp (φ.invFun.prodMap φ.invFun))).comp
        ((ContinuousMap.const C (φ.toFun HSpace.e)).prodMk (ContinuousMap.id C))).Homotopic
        (φ.toFun.comp (lX.comp φ.invFun)) := by
      have hleft : (φ.invFun.comp (ContinuousMap.const C (φ.toFun HSpace.e))).Homotopic
          (ContinuousMap.const C HSpace.e) := by
        have h := φ.left_inv.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const C HSpace.e))
        have hEqL : (φ.invFun.comp φ.toFun).comp (ContinuousMap.const C HSpace.e) =
            φ.invFun.comp (ContinuousMap.const C (φ.toFun HSpace.e)) :=
          ContinuousMap.ext fun _ ↦ rfl
        have hEqR : (ContinuousMap.id X).comp (ContinuousMap.const C HSpace.e) =
            ContinuousMap.const C HSpace.e := ContinuousMap.id_comp _
        rwa [hEqL, hEqR] at h
      have hprod : ((φ.invFun.comp (ContinuousMap.const C (φ.toFun HSpace.e))).prodMk
          φ.invFun).Homotopic ((ContinuousMap.const C HSpace.e).prodMk φ.invFun) := by
        obtain ⟨H⟩ := hleft
        refine ⟨⟨⟨fun q ↦ (H q, φ.invFun q.2), by fun_prop⟩, fun c ↦ ?_, fun c ↦ ?_⟩⟩
        · exact Prod.ext (H.apply_zero c) rfl
        · exact Prod.ext (H.apply_one c) rfl
      exact (ContinuousMap.Homotopic.refl (φ.toFun.comp HSpace.hmul)).comp hprod
    have h2 : (φ.toFun.comp (lX.comp φ.invFun)).Homotopic (φ.toFun.comp φ.invFun) := by
      have hmid : (lX.comp φ.invFun).Homotopic ((ContinuousMap.id X).comp φ.invFun) :=
        ContinuousMap.Homotopic.comp ⟨HSpace.eHmul.toHomotopy⟩
          (ContinuousMap.Homotopic.refl φ.invFun)
      rw [ContinuousMap.id_comp] at hmid
      exact (ContinuousMap.Homotopic.refl φ.toFun).comp hmid
    exact (h1.trans (h2.trans φ.right_inv)).some
  hR := by
    let rX : C(X, X) :=
      HSpace.hmul.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X HSpace.e))
    have h1 : ((φ.toFun.comp (HSpace.hmul.comp (φ.invFun.prodMap φ.invFun))).comp
        ((ContinuousMap.id C).prodMk (ContinuousMap.const C (φ.toFun HSpace.e)))).Homotopic
        (φ.toFun.comp (rX.comp φ.invFun)) := by
      have hright : (φ.invFun.comp (ContinuousMap.const C (φ.toFun HSpace.e))).Homotopic
          (ContinuousMap.const C HSpace.e) := by
        have h := φ.left_inv.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const C HSpace.e))
        have hEqL : (φ.invFun.comp φ.toFun).comp (ContinuousMap.const C HSpace.e) =
            φ.invFun.comp (ContinuousMap.const C (φ.toFun HSpace.e)) :=
          ContinuousMap.ext fun _ ↦ rfl
        have hEqR : (ContinuousMap.id X).comp (ContinuousMap.const C HSpace.e) =
            ContinuousMap.const C HSpace.e := ContinuousMap.id_comp _
        rwa [hEqL, hEqR] at h
      have hprod : (φ.invFun.prodMk
          (φ.invFun.comp (ContinuousMap.const C (φ.toFun HSpace.e)))).Homotopic
          (φ.invFun.prodMk (ContinuousMap.const C HSpace.e)) := by
        obtain ⟨H⟩ := hright
        refine ⟨⟨⟨fun q ↦ (φ.invFun q.2, H q), by fun_prop⟩, fun c ↦ ?_, fun c ↦ ?_⟩⟩
        · exact Prod.ext rfl (H.apply_zero c)
        · exact Prod.ext rfl (H.apply_one c)
      exact (ContinuousMap.Homotopic.refl (φ.toFun.comp HSpace.hmul)).comp hprod
    have h2 : (φ.toFun.comp (rX.comp φ.invFun)).Homotopic (φ.toFun.comp φ.invFun) := by
      have hmid : (rX.comp φ.invFun).Homotopic ((ContinuousMap.id X).comp φ.invFun) :=
        ContinuousMap.Homotopic.comp ⟨HSpace.hmulE.toHomotopy⟩
          (ContinuousMap.Homotopic.refl φ.invFun)
      rw [ContinuousMap.id_comp] at hmid
      exact (ContinuousMap.Homotopic.refl φ.toFun).comp hmid
    exact (h1.trans (h2.trans φ.right_inv)).some

private lemma isHurewiczFibration_of_isCoveringMap {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p) :
    IsHurewiczFibration.{0} p := by
  rw [isHurewiczFibration_iff]
  refine ⟨hp.continuous, fun A _ f H hH ↦ ?_⟩
  refine ⟨hp.liftHomotopy H f hH, hp.liftHomotopy_lifts H f hH, hp.liftHomotopy_zero H f hH⟩

private lemma locallyPathConnectedSpace_of_isCoveringMap {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [LocallyPathConnectedSpace B] {p : E → B} (hp : IsCoveringMap p) :
    LocallyPathConnectedSpace E := by
  refine ⟨fun e ↦ Filter.hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨U', hU'sub, hU'open, heU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨hI, V, hpeV, hVopen, _, eTriv, heTriv⟩ := hp (p e)
  have hePre : e ∈ p ⁻¹' V := hpeV
  let W : Set E := U' ∩ (p ⁻¹' V)
  have hWopen : IsOpen W := hU'open.inter (hVopen.preimage hp.continuous)
  have heW : e ∈ W := ⟨heU', hePre⟩
  let i₀ := (eTriv ⟨e, hePre⟩).2
  have hEmb : IsOpenEmbedding (Subtype.val : p ⁻¹' V → E) :=
    (hVopen.preimage hp.continuous).isOpenEmbedding_subtypeVal
  let U₀ : Set (p ⁻¹' V) := Subtype.val ⁻¹' W ∩ (eTriv ⁻¹' (Set.univ ×ˢ {i₀}))
  have hU₀open : IsOpen U₀ :=
    (hWopen.preimage continuous_subtype_val).inter
      ((isOpen_univ.prod (isOpen_discrete _)).preimage eTriv.continuous)
  have heU₀ : (⟨e, hePre⟩ : p ⁻¹' V) ∈ U₀ := ⟨heW, trivial, rfl⟩
  let V₀ : Set B := Subtype.val '' (Prod.fst '' (eTriv '' U₀))
  have hV₀open : IsOpen V₀ := by
    have h1 : IsOpen (eTriv '' U₀) := eTriv.isOpenMap _ hU₀open
    have h2 : IsOpen (Prod.fst '' (eTriv '' U₀)) := isOpenMap_fst _ h1
    exact hVopen.isOpenEmbedding_subtypeVal.isOpenMap _ h2
  have hpeV₀ : p e ∈ V₀ := by
    refine ⟨⟨p e, hpeV⟩, ⟨eTriv ⟨e, hePre⟩, ⟨⟨e, hePre⟩, heU₀, rfl⟩, ?_⟩, rfl⟩
    exact Subtype.ext (heTriv ⟨e, hePre⟩)
  let B₀ : Set B := pathComponentIn V₀ (p e)
  have hB₀sub : B₀ ⊆ V₀ := pathComponentIn_subset
  have hB₀open : IsOpen B₀ := hV₀open.pathComponentIn (p e)
  have hpeB₀ : p e ∈ B₀ := mem_pathComponentIn_self hpeV₀
  have hB₀pc : IsPathConnected B₀ := isPathConnected_pathComponentIn hpeV₀
  let φ : B₀ → E := fun b ↦ (eTriv.symm (⟨b.1, by
    obtain ⟨v, _, hv⟩ := hB₀sub b.2
    exact hv ▸ v.2⟩, i₀)).1
  have hφCont : Continuous φ :=
    continuous_subtype_val.comp (eTriv.symm.continuous.comp
      (((continuous_subtype_val.subtype_mk _).prodMk continuous_const)))
  refine ⟨φ '' Set.univ, ?_, ?_, ?_⟩
  · have hopen_img : IsOpen (φ '' Set.univ) := by
      have hsub : φ '' Set.univ =
          Subtype.val '' (eTriv.symm '' ((Subtype.val ⁻¹' B₀) ×ˢ {i₀})) := by
        ext x
        constructor
        · rintro ⟨b, _, rfl⟩
          exact ⟨eTriv.symm (⟨b.1, by obtain ⟨v, _, hv⟩ := hB₀sub b.2; exact hv ▸ v.2⟩, i₀),
            ⟨(⟨b.1, by obtain ⟨v, _, hv⟩ := hB₀sub b.2; exact hv ▸ v.2⟩, i₀), ⟨b.2, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨⟨v, i⟩, ⟨hvB, hi⟩, rfl⟩, rfl⟩
          obtain rfl : i = i₀ := hi
          exact ⟨⟨v.1, hvB⟩, trivial, rfl⟩
      rw [hsub]
      refine hEmb.isOpenMap _ (eTriv.symm.isOpenMap _ ?_)
      exact (hB₀open.preimage continuous_subtype_val).prod (isOpen_discrete _)
    refine hopen_img.mem_nhds ?_
    refine ⟨⟨p e, hpeB₀⟩, trivial, ?_⟩
    change (eTriv.symm (⟨p e, _⟩, i₀)).1 = e
    have hEq : (⟨p e, hpeV⟩, i₀) = eTriv ⟨e, hePre⟩ :=
      Prod.ext (Subtype.ext (heTriv ⟨e, hePre⟩).symm) rfl
    rw [hEq, eTriv.symm_apply_apply]
  · have _ : PathConnectedSpace B₀ := isPathConnected_iff_pathConnectedSpace.mp hB₀pc
    exact isPathConnected_univ.image hφCont
  · rintro _ ⟨b, _, rfl⟩
    obtain ⟨v, ⟨z, ⟨u, huU₀, rfl⟩, hzv⟩, hvb⟩ := hB₀sub b.2
    have hEq : (⟨b.1, by
        obtain ⟨v', _, hv'⟩ := hB₀sub b.2
        exact hv' ▸ v'.2⟩, i₀) = eTriv u := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact hvb.symm.trans (congrArg Subtype.val hzv).symm
      · exact huU₀.2.2.symm
    have hval : φ b = u.1 := by
      change (eTriv.symm _).1 = u.1
      rw [hEq, eTriv.symm_apply_apply]
    rw [hval]
    exact hU'sub huU₀.1.1

private lemma simplyConnected_iff_pathConnected_and_trivial_pi1 {X : Type*} [TopologicalSpace X] :
    SimplyConnectedSpace X ↔
      PathConnectedSpace X ∧ ∀ x : X, Subsingleton (FundamentalGroup X x) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨fun h ↦ subsingleton_of_forall_eq 1
      fun a ↦ ?_, fun h γ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := Quotient.exists_rep a.toPath
    apply CategoryTheory.End.ext
    change a.toPath = Path.Homotopic.Quotient.mk (Path.refl x)
    rw [← hγ]
    exact Quotient.sound (h γ)
  · have heq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 :=
      @Subsingleton.elim _ h _ _
    exact Quotient.exact (congrArg FundamentalGroup.toPath heq)

/-- Pullback of the universal cover of `B = cellularClassifyingSpace R` along a `π₁`-isomorphism
`α : C → B` from a path-connected locally path-connected space `C` with free H-space structure:
every deck transformation is homotopic to `id`, and the pulled-back cover is simply connected. -/
private lemma pullbackUniversalCover_simplyConnected_and_deckHomotopic
    {S : Type} {R : Set (FreeGroup S)}
    {C : Type} [TopologicalSpace C] [PathConnectedSpace C] [LocallyPathConnectedSpace C]
    (H : FreeHSpace C) (hcommC : ∀ a b : FundamentalGroup C H.e, a * b = b * a)
    (α : C(C, cellularClassifyingSpace R))
    (hαPi1 : Function.Bijective (FundamentalGroup.map α H.e)) :
    let B := cellularClassifyingSpace R
    let b₀ := cellularClassifyingSpaceBasepoint R
    let qB : UniversalCover b₀ → B := UniversalCover.proj
    let Q := Function.Pullback (α : C → B) qB
    SimplyConnectedSpace Q ∧
      ∀ g : FundamentalGroup B b₀,
        (⟨fun q : Q ↦ ⟨(q.1.1, g • q.1.2), q.2.trans (UniversalCover.proj_smul g q.1.2).symm⟩,
          (Function.Pullback.continuous_fst.prodMk
            ((continuous_const_smul g).comp Function.Pullback.continuous_snd)).subtype_mk
              fun q ↦ q.2.trans (UniversalCover.proj_smul g q.1.2).symm⟩ :
          C(Q, Q)).Homotopic (ContinuousMap.id Q) := by
  intro B b₀ qB Q
  let pQ : Q → C := Function.Pullback.fst
  have hcovB : IsCoveringMap qB := UniversalCover.isCoveringMap b₀
  have hcovQ : IsCoveringMap pQ := hcovB.pullback_fst α.continuous
  have hLPC_Q : LocallyPathConnectedSpace Q := locallyPathConnectedSpace_of_isCoveringMap hcovQ
  let b₁ : B := α H.e
  let γ₀ : Path b₀ b₁ := PathConnectedSpace.somePath b₀ b₁
  let bLift1 : UniversalCover b₀ := UniversalCover.mk b₁ (Path.Homotopic.Quotient.mk γ₀)
  have hbLift1_proj : qB bLift1 = b₁ := rfl
  let q₀ : Q := ⟨(H.e, bLift1), rfl⟩
  let T (g : FundamentalGroup B b₀) : C(Q, Q) :=
    ⟨fun q ↦ ⟨(q.1.1, g • q.1.2), q.2.trans (UniversalCover.proj_smul g q.1.2).symm⟩,
      (Function.Pullback.continuous_fst.prodMk
        ((continuous_const_smul g).comp Function.Pullback.continuous_snd)).subtype_mk
          fun q ↦ q.2.trans (UniversalCover.proj_smul g q.1.2).symm⟩
  have hT_proj (g : FundamentalGroup B b₀) (q : Q) : pQ (T g q) = pQ q := rfl
  have hT_comp (g₁ g₂ : FundamentalGroup B b₀) (q : Q) : T g₁ (T g₂ q) = T (g₁ * g₂) q := by
    apply Subtype.ext
    exact Prod.ext rfl (mul_smul g₁ g₂ q.1.2).symm
  have hcommB : ∀ g₁ g₂ : FundamentalGroup B b₀, g₁ * g₂ = g₂ * g₁ := by
    let eγ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀
    intro g₁ g₂
    apply eγ.injective
    rw [map_mul, map_mul]
    obtain ⟨a₁, ha₁⟩ := hαPi1.2 (eγ g₁)
    obtain ⟨a₂, ha₂⟩ := hαPi1.2 (eγ g₂)
    rw [← ha₁, ← ha₂, ← map_mul, ← map_mul, hcommC a₁ a₂]
  have hPC_Q : PathConnectedSpace Q := by
    refine ⟨⟨q₀⟩, fun q₁ q₂ ↦ ?_⟩
    suffices hjoin : ∀ q : Q, Joined q₀ q from (hjoin q₁).symm.trans (hjoin q₂)
    intro q
    let γC : Path H.e q.1.1 := PathConnectedSpace.somePath H.e q.1.1
    let γB : Path b₁ (α q.1.1) := γC.map α.continuous
    let ΓB : C(I, UniversalCover b₀) :=
      hcovB.liftPath γB.toContinuousMap bLift1 (by simp [γB, bLift1, qB, b₁])
    have hΓB_proj : ∀ t, qB (ΓB t) = γB t := fun t ↦ congrFun (hcovB.liftPath_lifts _ _ _) t
    have hΓB0 : ΓB 0 = bLift1 := hcovB.liftPath_zero _ _ _
    have hEqEnd : qB (ΓB 1) = qB q.1.2 := by
      rw [hΓB_proj 1, γB.target, q.2]
    obtain ⟨g, hg⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hEqEnd.symm
    let hTarget : FundamentalGroup B b₁ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀ g⁻¹
    obtain ⟨a, ha⟩ := hαPi1.2 hTarget
    obtain ⟨loop, hloop⟩ := Quotient.exists_rep a.toPath
    have hα_loop : Path.Homotopic.Quotient.mk (loop.map α.continuous) = hTarget.toPath := by
      have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop) = a :=
        CategoryTheory.End.ext hloop
      rw [← h2, FundamentalGroup.map_fromPath] at ha
      exact congrArg FundamentalGroup.toPath ha
    let γC' : Path H.e q.1.1 := loop.trans γC
    let γB' : Path b₁ (α q.1.1) := γC'.map α.continuous
    let ΓB' : C(I, UniversalCover b₀) :=
      hcovB.liftPath γB'.toContinuousMap bLift1 (by simp [γB', bLift1, qB, b₁])
    have hΓB'_proj : ∀ t, qB (ΓB' t) = γB' t := fun t ↦ congrFun (hcovB.liftPath_lifts _ _ _) t
    have hΓB'0 : ΓB' 0 = bLift1 := hcovB.liftPath_zero _ _ _
    have hΓB'1 : ΓB' 1 = q.1.2 := by
      have hbLift1_mem : bLift1 ∈ qB ⁻¹' {b₁} := Set.mem_singleton_iff.mpr hbLift1_proj
      have hcast : γB' = (loop.map α.continuous).trans γB := by
        ext t
        simp [γB', γB, γC', Path.trans_apply]
      have hmon : (hcovB.monodromy (Path.Homotopic.Quotient.mk γB')
          ⟨bLift1, hbLift1_mem⟩ : UniversalCover b₀) = ΓB' 1 := by
        rw [IsCoveringMap.coe_monodromy_mk]
        rfl
      have hmon_γ0 : hcovB.monodromy (Path.Homotopic.Quotient.mk γ₀)
          (UniversalCover.basepointLift b₀) = ⟨bLift1, hbLift1_mem⟩ := by
        apply Subtype.ext
        have hbase : (UniversalCover.basepointLift b₀ : UniversalCover b₀) =
            UniversalCover.ofBasedPath b₀ (BasedPath.ofPath (Path.refl b₀)) := by
          simp only [UniversalCover.basepointLift_coe, UniversalCover.ofBasedPath_ofPath,
            Path.Homotopic.Quotient.mk_refl]
        have hcoe := IsCoveringMap.coe_monodromy_mk hcovB γ₀ (UniversalCover.basepointLift b₀)
        rw [hcoe]
        let δ : Path (BasedPath.endpoint (BasedPath.ofPath (Path.refl b₀))) b₁ :=
          γ₀.cast (BasedPath.endpoint_ofPath _) rfl
        have hδ0 : δ 0 = qB (UniversalCover.ofBasedPath b₀ (BasedPath.ofPath (Path.refl b₀))) := by
          change δ 0 = (UniversalCover.ofBasedPath b₀ (BasedPath.ofPath (Path.refl b₀))).proj
          rw [UniversalCover.proj_ofBasedPath]
          exact δ.source
        have h1 : hcovB.liftPath γ₀ (UniversalCover.basepointLift b₀)
            (γ₀.source.trans (Set.mem_singleton_iff.mp (UniversalCover.basepointLift b₀).2).symm) =
            hcovB.liftPath δ (UniversalCover.ofBasedPath b₀ (BasedPath.ofPath (Path.refl b₀)))
              hδ0 := by
          rw [IsCoveringMap.eq_liftPath_iff']
          exact ⟨funext fun t ↦ congrFun (hcovB.liftPath_lifts _ _ _) t,
            (hcovB.liftPath_zero _ _ _).trans hbase⟩
        change hcovB.liftPath γ₀ (UniversalCover.basepointLift b₀) _ 1 = bLift1
        rw [h1, UniversalCover.liftPath_apply_one_eq_ofBasedPath_append δ,
          UniversalCover.ofBasedPath_def]
        let hend := BasedPath.endpoint_append (BasedPath.ofPath (Path.refl b₀)) δ
        apply UniversalCover.ext hend
        have hcast' : HEq
            (Path.Homotopic.Quotient.mk
              (BasedPath.append (BasedPath.ofPath (Path.refl b₀)) δ).toPath)
            (Path.Homotopic.Quotient.mk ((Path.refl b₀).trans γ₀)) :=
          Path.Homotopic.hpath_hext (fun _ ↦ rfl)
        refine hcast'.trans (heq_of_eq ?_)
        change Path.Homotopic.Quotient.mk ((Path.refl b₀).trans γ₀) =
          Path.Homotopic.Quotient.mk γ₀
        rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.refl_trans]
      have hmon1 : (hcovB.monodromy (Path.Homotopic.Quotient.mk (loop.map α.continuous))
            ⟨bLift1, hbLift1_mem⟩ : UniversalCover b₀) = g • bLift1 := by
        have htrans := IsCoveringMap.monodromy_trans_apply hcovB
          (Path.Homotopic.Quotient.mk γ₀) (Path.Homotopic.Quotient.mk (loop.map α.continuous))
          (UniversalCover.basepointLift b₀)
        rw [hmon_γ0] at htrans
        rw [← htrans, hα_loop]
        have hPathEq : (Path.Homotopic.Quotient.mk γ₀).trans hTarget.toPath =
            (g⁻¹ : FundamentalGroup B b₀).toPath.trans (Path.Homotopic.Quotient.mk γ₀) := by
          change (Path.Homotopic.Quotient.mk γ₀).trans
              ((Path.Homotopic.Quotient.mk γ₀).symm.trans
                ((g⁻¹ : FundamentalGroup B b₀).toPath.trans (Path.Homotopic.Quotient.mk γ₀))) = _
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.refl_trans]
        rw [hPathEq, IsCoveringMap.monodromy_trans_apply]
        have h1 := UniversalCover.monodromy_basepointLift b₀ g⁻¹
        rw [inv_inv] at h1
        have hsub : hcovB.monodromy (g⁻¹ : FundamentalGroup B b₀).toPath
            (UniversalCover.basepointLift b₀) =
            ⟨g • (UniversalCover.basepointLift b₀ : UniversalCover b₀),
              by simp [qB]⟩ := Subtype.ext h1
        rw [hsub, IsCoveringMap.coe_monodromy_mk]
        let Γ₀ : C(I, UniversalCover b₀) :=
          hcovB.liftPath γ₀.toContinuousMap (UniversalCover.basepointLift b₀) (by simp [qB])
        have hΓ0 : (⟨fun t ↦ g • Γ₀ t, (continuous_const_smul g).comp Γ₀.continuous⟩ :
            C(I, UniversalCover b₀)) =
            hcovB.liftPath γ₀.toContinuousMap
              (g • (UniversalCover.basepointLift b₀ : UniversalCover b₀)) (by simp [qB]) := by
          rw [IsCoveringMap.eq_liftPath_iff']
          exact ⟨funext fun t ↦ (UniversalCover.proj_smul g (Γ₀ t)).trans
              (congrFun (hcovB.liftPath_lifts _ _ _) t),
            by simp [Γ₀, hcovB.liftPath_zero]⟩
        have hΓ0_1 : hcovB.liftPath γ₀.toContinuousMap
            (g • (UniversalCover.basepointLift b₀ : UniversalCover b₀)) (by simp [qB]) 1 =
            g • Γ₀ 1 :=
          congrArg (fun f : C(I, UniversalCover b₀) ↦ f 1) hΓ0.symm
        change hcovB.liftPath γ₀.toContinuousMap
            (g • (UniversalCover.basepointLift b₀ : UniversalCover b₀)) _ 1 = g • bLift1
        rw [hΓ0_1]
        have hend := congrArg Subtype.val hmon_γ0
        rw [IsCoveringMap.coe_monodromy_mk] at hend
        exact congrArg (g • ·) hend
      have hΓg : (⟨fun t ↦ g • ΓB t, (continuous_const_smul g).comp ΓB.continuous⟩ :
            C(I, UniversalCover b₀)) =
          hcovB.liftPath γB.toContinuousMap (g • bLift1) (by simp [γB, bLift1, qB, b₁]) := by
        rw [IsCoveringMap.eq_liftPath_iff']
        exact ⟨funext fun t ↦ by simpa [qB] using hΓB_proj t, by simp [hΓB0]⟩
      have hgbLift1_mem : g • bLift1 ∈ qB ⁻¹' {b₁} :=
        Set.mem_singleton_iff.mpr ((UniversalCover.proj_smul g bLift1).trans hbLift1_proj)
      have hmon2 : (hcovB.monodromy (Path.Homotopic.Quotient.mk γB)
            ⟨g • bLift1, hgbLift1_mem⟩ : UniversalCover b₀) = g • ΓB 1 := by
        rw [IsCoveringMap.coe_monodromy_mk]
        exact congrArg (fun f : C(I, UniversalCover b₀) ↦ f 1) hΓg.symm
      rw [← hmon, hcast, Path.Homotopic.Quotient.mk_trans,
        IsCoveringMap.monodromy_trans_apply]
      have hsub : hcovB.monodromy (Path.Homotopic.Quotient.mk (loop.map α.continuous))
          ⟨bLift1, hbLift1_mem⟩ = ⟨g • bLift1, hgbLift1_mem⟩ :=
        Subtype.ext hmon1
      rw [hsub, hmon2]
      exact hg
    refine ⟨{ toFun t := ⟨(γC' t, ΓB' t), (hΓB'_proj t).symm⟩
              continuous_toFun := (γC'.continuous.prodMk ΓB'.continuous).subtype_mk _
              source' := Subtype.ext (Prod.ext γC'.source hΓB'0)
              target' := Subtype.ext (Prod.ext γC'.target hΓB'1) }⟩
  have hSC_Q : SimplyConnectedSpace Q := by
    rw [simplyConnected_iff_pathConnected_and_trivial_pi1]
    refine ⟨hPC_Q, fun q ↦ ?_⟩
    suffices hsub : Subsingleton (FundamentalGroup Q q₀) by
      have _ : Subsingleton (FundamentalGroup Q q₀) := hsub
      let γ := PathConnectedSpace.somePath q₀ q
      exact (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toEquiv.subsingleton
    refine subsingleton_of_forall_eq 1 fun a ↦ ?_
    have hpQ0 : pQ q₀ = H.e := rfl
    have hpQ_inj := IsCoveringMap.mapOfEq_injective hcovQ hpQ0
    apply hpQ_inj
    rw [map_one]
    apply hαPi1.1
    rw [map_one]
    let pQMap0 : C(Q, C) := ⟨pQ, hcovQ.continuous⟩
    let qBMap0 : C(UniversalCover b₀, B) := ⟨qB, hcovB.continuous⟩
    let sndMap0 : C(Q, UniversalCover b₀) :=
      ⟨Function.Pullback.snd, Function.Pullback.continuous_snd⟩
    have hcomp : FundamentalGroup.map α H.e (FundamentalGroup.mapOfEq pQMap0 hpQ0 a) =
        FundamentalGroup.mapOfEq qBMap0 (hbLift1_proj : qBMap0 bLift1 = b₁)
          (FundamentalGroup.mapOfEq sndMap0 (rfl : sndMap0 q₀ = bLift1) a) := by
      rw [← FundamentalGroup.mapOfEq_rfl α,
        FundamentalGroup.mapOfEq_comp α pQMap0 hpQ0 (rfl : α H.e = b₁) a,
        FundamentalGroup.mapOfEq_comp qBMap0 sndMap0 (rfl : sndMap0 q₀ = bLift1)
          (hbLift1_proj : qBMap0 bLift1 = b₁) a]
      have hfun : α.comp pQMap0 = qBMap0.comp sndMap0 := by
        ext q
        exact q.2
      exact FundamentalGroup.mapOfEq_congr hfun _ _ a
    rw [hcomp]
    have hSubU : Subsingleton (FundamentalGroup (UniversalCover b₀) bLift1) :=
      (simplyConnected_iff_pathConnected_and_trivial_pi1.mp inferInstance).2 bLift1
    have h1 : FundamentalGroup.mapOfEq sndMap0 (rfl : sndMap0 q₀ = bLift1) a = 1 :=
      @Subsingleton.elim _ hSubU _ _
    rw [h1, map_one]
  refine ⟨hSC_Q, fun g ↦ ?_⟩
  have hSC_QQ : SimplyConnectedSpace (Q × Q) := inferInstance
  have hLPC_QQ : LocallyPathConnectedSpace (Q × Q) := inferInstance
  let pQMap : C(Q, C) := ⟨pQ, hcovQ.continuous⟩
  let γL : C(I, C) := ⟨fun t ↦ H.hL (σ t, H.e), by fun_prop⟩
  have hγL0 : γL 0 = pQ q₀ := by
    change H.hL (σ 0, H.e) = H.e
    rw [unitInterval.symm_zero]
    exact H.hL.apply_one H.e
  let ΓL : C(I, Q) := hcovQ.liftPath γL q₀ hγL0
  let qStar : Q := ΓL 1
  have hqStar : pQ qStar = H.hmul (H.e, H.e) := by
    have h1 := congrFun (hcovQ.liftPath_lifts γL q₀ hγL0) 1
    have h2 : γL 1 = H.hmul (H.e, H.e) := by
      change H.hL (σ 1, H.e) = H.hmul (H.e, H.e)
      rw [unitInterval.symm_one]
      exact H.hL.apply_zero H.e
    exact h1.trans h2
  let μDown : C(Q × Q, C) := H.hmul.comp (pQMap.prodMap pQMap)
  have hμBase : pQ qStar = μDown (q₀, q₀) := hqStar
  obtain ⟨muLift, ⟨hμ₀, hμLifts⟩, _⟩ :=
    hcovQ.existsUnique_continuousMap_lifts μDown (q₀, q₀) qStar hμBase
  let liftLeft (q : Q) (hq : pQ q = H.e) : C(I × Q, Q) :=
    hcovQ.liftHomotopy
      (H.hL.toContinuousMap.comp ((ContinuousMap.id I).prodMap pQMap))
      (muLift.comp ((ContinuousMap.const Q q).prodMk (ContinuousMap.id Q)))
      (fun y ↦ by
        have h1 := congrFun hμLifts (q, y)
        change H.hL (0, pQ y) = pQ (muLift (q, y))
        rw [H.hL.apply_zero (pQ y)]
        simpa [μDown, pQMap, hq] using h1.symm)
  have hliftLeft_lifts (q : Q) (hq : pQ q = H.e) (t : I) (y : Q) :
      pQ (liftLeft q hq (t, y)) = H.hL (t, pQ y) :=
    congrFun (hcovQ.liftHomotopy_lifts _ _ _) (t, y)
  have hL0_base : (⟨fun t ↦ H.hL (t, H.e), by fun_prop⟩ : C(I, C)) 0 = pQ qStar :=
    (H.hL.apply_zero H.e).trans hqStar.symm
  have hL0_one_q0 : liftLeft q₀ rfl (1, q₀) = q₀ := by
    let path1 : C(I, Q) := ⟨fun t ↦ liftLeft q₀ rfl (t, q₀), by fun_prop⟩
    let path2 : C(I, Q) := ⟨fun t ↦ ΓL (σ t), by fun_prop⟩
    have h1 : path1 = hcovQ.liftPath ⟨fun t ↦ H.hL (t, H.e), by fun_prop⟩ qStar hL0_base := by
      rw [IsCoveringMap.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, ?_⟩
      · exact hliftLeft_lifts q₀ rfl t q₀
      · change liftLeft q₀ rfl (0, q₀) = qStar
        rw [hcovQ.liftHomotopy_zero]
        exact hμ₀
    have h2 : path2 = hcovQ.liftPath ⟨fun t ↦ H.hL (t, H.e), by fun_prop⟩ qStar hL0_base := by
      rw [IsCoveringMap.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, ?_⟩
      · have h := congrFun (hcovQ.liftPath_lifts γL q₀ hγL0) (σ t)
        simpa [path2, γL] using h
      · simp [path2, qStar]
    have h12 := congrArg (fun f : C(I, Q) ↦ f 1) (h1.trans h2.symm)
    simpa [path1, path2, ΓL, hcovQ.liftPath_zero] using h12
  have hL0_one : ∀ y : Q, liftLeft q₀ rfl (1, y) = y := by
    let f1 : C(Q, Q) := ⟨fun y ↦ liftLeft q₀ rfl (1, y), by fun_prop⟩
    have hf1_lifts : pQ ∘ f1 = pQ := funext fun y ↦
      (hliftLeft_lifts q₀ rfl 1 y).trans (H.hL.apply_one (pQ y))
    have hf1_eq := hcovQ.existsUnique_continuousMap_lifts pQMap q₀ q₀ rfl
    have hA : f1 = hf1_eq.choose := hf1_eq.choose_spec.2 f1 ⟨hL0_one_q0, hf1_lifts⟩
    have hB : ContinuousMap.id Q = hf1_eq.choose :=
      hf1_eq.choose_spec.2 (ContinuousMap.id Q) ⟨rfl, rfl⟩
    intro y
    exact congrArg (fun f : C(Q, Q) ↦ f y) (hA.trans hB.symm)
  let liftRight : C(I × Q, Q) :=
    hcovQ.liftHomotopy
      (H.hR.toContinuousMap.comp ((ContinuousMap.id I).prodMap pQMap))
      (muLift.comp ((ContinuousMap.id Q).prodMk (ContinuousMap.const Q q₀)))
      (fun x ↦ by
        have h1 := congrFun hμLifts (x, q₀)
        change H.hR (0, pQ x) = pQ (muLift (x, q₀))
        rw [H.hR.apply_zero (pQ x)]
        exact h1.symm)
  have hliftRight_lifts (t : I) (x : Q) : pQ (liftRight (t, x)) = H.hR (t, pQ x) :=
    congrFun (hcovQ.liftHomotopy_lifts _ _ _) (t, x)
  have hR_one_lifts : ∀ x : Q, pQ (liftRight (1, x)) = pQ x := fun x ↦
    (hliftRight_lifts 1 x).trans (H.hR.apply_one (pQ x))
  have hEqOrb : qB (liftRight (1, q₀)).1.2 = qB bLift1 := by
    have h1 := (liftRight (1, q₀)).2
    have h2 : pQ (liftRight (1, q₀)) = H.e := hR_one_lifts q₀
    change α (pQ (liftRight (1, q₀))) = qB (liftRight (1, q₀)).1.2 at h1
    rw [h2] at h1
    exact h1.symm
  obtain ⟨k, hk⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hEqOrb
  have hR_one_q0 : liftRight (1, q₀) = T k q₀ := by
    apply Subtype.ext
    exact Prod.ext (hR_one_lifts q₀) hk.symm
  have hR_one : ∀ x : Q, liftRight (1, x) = T k x := by
    let f1 : C(Q, Q) := ⟨fun x ↦ liftRight (1, x), by fun_prop⟩
    have hf1_eq := hcovQ.existsUnique_continuousMap_lifts pQMap q₀ (T k q₀) rfl
    have hA : f1 = hf1_eq.choose :=
      hf1_eq.choose_spec.2 f1 ⟨hR_one_q0, funext hR_one_lifts⟩
    have hB : T k = hf1_eq.choose :=
      hf1_eq.choose_spec.2 (T k) ⟨rfl, funext (hT_proj k)⟩
    intro x
    exact congrArg (fun f : C(Q, Q) ↦ f x) (hA.trans hB.symm)
  have hμ_Tg : muLift (T g q₀, q₀) = T g qStar := by
    let rev1 : C(I, Q) := ⟨fun t ↦ liftRight (σ t, T g q₀), by fun_prop⟩
    let rev2 : C(I, Q) := ⟨fun t ↦ T g (liftRight (σ t, q₀)), by fun_prop⟩
    have hbase : (⟨fun t ↦ H.hR (σ t, H.e), by fun_prop⟩ : C(I, C)) 0 = pQ (T (k * g) q₀) := by
      change H.hR (σ 0, H.e) = H.e
      rw [unitInterval.symm_zero]
      exact H.hR.apply_one H.e
    have hr1 : rev1 = hcovQ.liftPath ⟨fun t ↦ H.hR (σ t, H.e), by fun_prop⟩
        (T (k * g) q₀) hbase := by
      rw [IsCoveringMap.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, ?_⟩
      · exact hliftRight_lifts (σ t) (T g q₀)
      · change liftRight (σ 0, T g q₀) = T (k * g) q₀
        rw [unitInterval.symm_zero, hR_one (T g q₀), hT_comp k g q₀]
    have hr2 : rev2 = hcovQ.liftPath ⟨fun t ↦ H.hR (σ t, H.e), by fun_prop⟩
        (T (k * g) q₀) hbase := by
      rw [IsCoveringMap.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, ?_⟩
      · exact (hT_proj g _).trans (hliftRight_lifts (σ t) q₀)
      · change T g (liftRight (σ 0, q₀)) = T (k * g) q₀
        rw [unitInterval.symm_zero, hR_one q₀, hT_comp g k q₀, hcommB g k]
    have h12 := congrArg (fun f : C(I, Q) ↦ f 1) (hr1.trans hr2.symm)
    change liftRight (σ 1, T g q₀) = T g (liftRight (σ 1, q₀)) at h12
    rw [unitInterval.symm_one] at h12
    dsimp only [liftRight] at h12
    rw [hcovQ.liftHomotopy_zero, hcovQ.liftHomotopy_zero] at h12
    exact h12.trans (congrArg (T g) hμ₀)
  have hLg_one_q0 : liftLeft (T g q₀) rfl (1, q₀) = T g q₀ := by
    let p1 : C(I, Q) := ⟨fun t ↦ liftLeft (T g q₀) rfl (t, q₀), by fun_prop⟩
    let p2 : C(I, Q) := ⟨fun t ↦ T g (liftLeft q₀ rfl (t, q₀)), by fun_prop⟩
    have hbase : (⟨fun t ↦ H.hL (t, H.e), by fun_prop⟩ : C(I, C)) 0 = pQ (T g qStar) :=
      (H.hL.apply_zero H.e).trans (hqStar.symm.trans (hT_proj g qStar).symm)
    have hp1 : p1 = hcovQ.liftPath ⟨fun t ↦ H.hL (t, H.e), by fun_prop⟩ (T g qStar) hbase := by
      rw [IsCoveringMap.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, ?_⟩
      · exact hliftLeft_lifts (T g q₀) rfl t q₀
      · change liftLeft (T g q₀) rfl (0, q₀) = T g qStar
        rw [hcovQ.liftHomotopy_zero]
        exact hμ_Tg
    have hp2 : p2 = hcovQ.liftPath ⟨fun t ↦ H.hL (t, H.e), by fun_prop⟩ (T g qStar) hbase := by
      rw [IsCoveringMap.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, ?_⟩
      · exact (hT_proj g _).trans (hliftLeft_lifts q₀ rfl t q₀)
      · change T g (liftLeft q₀ rfl (0, q₀)) = T g qStar
        rw [hcovQ.liftHomotopy_zero]
        exact congrArg (T g) hμ₀
    have h12 := congrArg (fun f : C(I, Q) ↦ f 1) (hp1.trans hp2.symm)
    simpa [p1, p2, hL0_one_q0] using h12
  have hLg_one : ∀ y : Q, liftLeft (T g q₀) rfl (1, y) = T g y := by
    let f1 : C(Q, Q) := ⟨fun y ↦ liftLeft (T g q₀) rfl (1, y), by fun_prop⟩
    have hf1_lifts : pQ ∘ f1 = pQ := funext fun y ↦
      (hliftLeft_lifts (T g q₀) rfl 1 y).trans (H.hL.apply_one (pQ y))
    have hf1_eq := hcovQ.existsUnique_continuousMap_lifts pQMap q₀ (T g q₀) rfl
    have hA : f1 = hf1_eq.choose := hf1_eq.choose_spec.2 f1 ⟨hLg_one_q0, hf1_lifts⟩
    have hB : T g = hf1_eq.choose := hf1_eq.choose_spec.2 (T g) ⟨rfl, funext (hT_proj g)⟩
    intro y
    exact congrArg (fun f : C(Q, Q) ↦ f y) (hA.trans hB.symm)
  let τ : Path q₀ (T g q₀) := PathConnectedSpace.somePath q₀ (T g q₀)
  have hHom1 : (T g).Homotopic
      (muLift.comp ((ContinuousMap.const Q (T g q₀)).prodMk (ContinuousMap.id Q))) :=
    ⟨{ toFun q := liftLeft (T g q₀) rfl (σ q.1, q.2)
       continuous_toFun := by fun_prop
       map_zero_left y := by simpa using hLg_one y
       map_one_left y := by
         change liftLeft (T g q₀) rfl (σ 1, y) = muLift (T g q₀, y)
         rw [unitInterval.symm_one, hcovQ.liftHomotopy_zero]
         rfl }⟩
  have hHom2 : (muLift.comp ((ContinuousMap.const Q (T g q₀)).prodMk
      (ContinuousMap.id Q))).Homotopic
      (muLift.comp ((ContinuousMap.const Q q₀).prodMk (ContinuousMap.id Q))) :=
    ⟨{ toFun q := muLift (τ (σ q.1), q.2)
       continuous_toFun := by fun_prop
       map_zero_left y := by simp [τ]
       map_one_left y := by simp [τ] }⟩
  have hHom3 : (muLift.comp ((ContinuousMap.const Q q₀).prodMk (ContinuousMap.id Q))).Homotopic
      (ContinuousMap.id Q) :=
    ⟨{ toFun q := liftLeft q₀ rfl q
       continuous_toFun := (liftLeft q₀ rfl).continuous
       map_zero_left y := by
         change liftLeft q₀ rfl (0, y) = muLift (q₀, y)
         rw [hcovQ.liftHomotopy_zero]
         rfl
       map_one_left y := hL0_one y }⟩
  exact hHom1.trans (hHom2.trans hHom3)

/-- On the mapping-path Serre fibration `p : MappingPathSpace α → cellularClassifyingSpace R` of a
`π₁`-isomorphism out of a locally path-connected free H-space `C`, the fiber over `b₀` is simply
connected and the fiber homology transport along every loop at `b₀` is the identity. -/
theorem mappingPath_fiber_simplyConnected_and_trivialMonodromy
    {S : Type} {R : Set (FreeGroup S)}
    {C : Type} [TopologicalSpace C] [PathConnectedSpace C] [LocallyPathConnectedSpace C]
    (H : FreeHSpace C) (hcommC : ∀ a b : FundamentalGroup C H.e, a * b = b * a)
    (α : C(C, cellularClassifyingSpace R))
    (hαPi1 : Function.Bijective (FundamentalGroup.map α H.e)) :
    let B := cellularClassifyingSpace R
    let b₀ := cellularClassifyingSpaceBasepoint R
    let E : TopCat.{0} := TopCat.of (MappingPathSpace α)
    let p : E ⟶ B := TopCat.ofHom (MappingPathSpace.endpoint α)
    let hp : TauCeti.TopCat.serreFibrations p :=
      (MappingPathSpace.isHurewiczFibration_endpoint α).mem_serreFibrations
    SimplyConnectedSpace (p.fiber b₀) ∧
      ∀ (q : ℕ) (γ : Path b₀ b₀),
        TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of ℤ ℤ) q γ = 𝟙 _ := by
  intro B b₀ E p hp
  let qB : UniversalCover b₀ → B := UniversalCover.proj
  have hcovB : IsCoveringMap qB := UniversalCover.isCoveringMap b₀
  let qBHom : TopCat.of (UniversalCover b₀) ⟶ B := TopCat.ofHom ⟨qB, hcovB.continuous⟩
  let Q : Type := Function.Pullback (α : C → B) qB
  obtain ⟨hSC_Q, hDeck⟩ :=
    pullbackUniversalCover_simplyConnected_and_deckHomotopic H hcommC α hαPi1
  let pbE : TopCat.{0} := TopCat.of {x : UniversalCover b₀ × E // qBHom x.1 = p x.2}
  let pbProjE : pbE ⟶ E := TopCat.pullbackSnd qBHom p
  let pbProjB : pbE ⟶ TopCat.of (UniversalCover b₀) := TopCat.pullbackFst qBHom p
  let bLift0 : UniversalCover b₀ := UniversalCover.basepointLift b₀
  let γ₀ : Path b₀ (α H.e) := PathConnectedSpace.somePath b₀ (α H.e)
  let bLift1 : UniversalCover b₀ := UniversalCover.mk (α H.e) (Path.Homotopic.Quotient.mk γ₀)
  have hcovPbE : IsCoveringMap pbProjE := by
    have h : IsCoveringMap (Function.Pullback.fst : Function.Pullback p qB → E) :=
      hcovB.pullback_fst p.hom.continuous
    let eSwap : pbE ≃ₜ Function.Pullback p qB :=
      { toFun x := ⟨(x.1.2, x.1.1), x.2.symm⟩
        invFun x := ⟨(x.1.2, x.1.1), x.2.symm⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact h.comp_homeomorph eSwap
  have hSerrePbE : TauCeti.TopCat.serreFibrations pbProjE :=
    (isHurewiczFibration_of_isCoveringMap hcovPbE).mem_serreFibrations
  have hcovQ : IsCoveringMap (Function.Pullback.fst : Q → C) := hcovB.pullback_fst α.continuous
  let pQHom : TopCat.of Q ⟶ TopCat.of C := TopCat.ofHom ⟨Function.Pullback.fst, hcovQ.continuous⟩
  have hSerreQ : TauCeti.TopCat.serreFibrations pQHom :=
    (isHurewiczFibration_of_isCoveringMap hcovQ).mem_serreFibrations
  have hEndIncl (c : C) : MappingPathSpace.endpoint α (MappingPathSpace.incl α c) = α c :=
    congrFun (congrArg DFunLike.coe (MappingPathSpace.endpoint_comp_incl α)) c
  let κ : TopCat.of Q ⟶ pbE :=
    TopCat.ofHom ⟨fun q ↦ ⟨(q.1.2, MappingPathSpace.incl α q.1.1),
      q.2.symm.trans (hEndIncl q.1.1).symm⟩, by fun_prop⟩
  have hκWE : κ.hom.IsWeakHomotopyEquivalence := by
    let sq : CommSq κ pQHom pbProjE (TopCat.ofHom (MappingPathSpace.incl α)) := ⟨rfl⟩
    have hInclWE : (MappingPathSpace.incl α).IsWeakHomotopyEquivalence := by
      have hEq : (MappingPathSpace.homotopyEquiv α).toFun = MappingPathSpace.incl α :=
        ContinuousMap.ext (MappingPathSpace.homotopyEquiv_apply α)
      rw [← hEq]
      exact (MappingPathSpace.homotopyEquiv α).isWeakHomotopyEquivalence
    refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq hSerreQ hSerrePbE sq hInclWE
      fun c ↦ ?_
    let eFib : (pQHom.fiber c : Type) ≃ₜ (pbProjE.fiber (MappingPathSpace.incl α c) : Type) :=
      { toFun x := ⟨κ x.1, Set.mem_singleton_iff.mpr (congrArg (MappingPathSpace.incl α) x.2)⟩
        invFun y := ⟨⟨(c, y.1.1.1), (by
          have hy := y.1.2
          have h2 : y.1.1.2 = MappingPathSpace.incl α c := y.2
          rw [h2] at hy
          exact (hEndIncl c).symm.trans hy.symm)⟩, rfl⟩
        left_inv x := by
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext x.2.symm rfl
        right_inv y := by
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext rfl y.2.symm
        continuous_toFun := by fun_prop
        continuous_invFun :=
          ((continuous_const.prodMk
            (continuous_subtype_val.comp continuous_subtype_val).fst).subtype_mk fun y ↦ by
              have hy := y.1.2
              have h2 : y.1.1.2 = MappingPathSpace.incl α c := y.2
              rw [h2] at hy
              exact (hEndIncl c).symm.trans hy.symm).subtype_mk fun _ ↦ rfl }
    have hEq : (sq.fiberMap c).hom = (eFib : C(_, _)) :=
      ContinuousMap.ext fun x ↦ Subtype.ext (sq.fiberMap_apply_coe c x)
    rw [hEq]
    exact eFib.toHomotopyEquiv.isWeakHomotopyEquivalence
  have hιWE : (p.pullbackFiberι qBHom
      (UniversalCover.proj_basepointLift b₀)).hom.IsWeakHomotopyEquivalence := by
    have hBLift_asph : IsAspherical B b₀ :=
      (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace R).isAspherical
    have hPtWE :
        (TopCat.const (X := TopCat.of PUnit.{1}) (Y := TopCat.of (UniversalCover b₀))
          bLift0).hom.IsWeakHomotopyEquivalence := by
      refine ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2
        ⟨fun y ↦ ⟨PUnit.unit, PathConnectedSpace.joined bLift0 y⟩,
         fun _ _ _ ↦ Joined.refl _, fun n _ ↦ ?_⟩
      have _ : Subsingleton (π_ (n + 1) PUnit.{1} PUnit.unit) :=
        subsingleton_of_forall_eq 1 fun a ↦ Quotient.inductionOn a fun _ ↦ rfl
      have hSubU : Subsingleton (π_ (n + 1) (UniversalCover b₀) bLift0) :=
        hcovB.subsingleton_homotopyGroup_of_isAspherical (UniversalCover.proj_basepointLift b₀)
          hBLift_asph n
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨1, @Subsingleton.elim _ hSubU _ _⟩⟩
    have hSerrePbB : TauCeti.TopCat.serreFibrations pbProjB :=
      TauCeti.TopCat.mem_serreFibrations_pullbackFst hp qBHom
    let sqF : CommSq (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀))
        (TopCat.const (X := p.fiber b₀) (Y := TopCat.of PUnit.{1}) PUnit.unit) pbProjB
        (TopCat.const (X := TopCat.of PUnit.{1}) (Y := TopCat.of (UniversalCover b₀)) bLift0) :=
      ⟨(TopCat.Hom.pullbackFiberι_comp_pullbackFst p qBHom
        (UniversalCover.proj_basepointLift b₀)).trans rfl⟩
    have hSerreConst : TauCeti.TopCat.serreFibrations
        (TopCat.const (X := p.fiber b₀) (Y := TopCat.of PUnit.{1}) PUnit.unit) :=
      isHurewiczFibration_of_subsingleton.{0}.mem_serreFibrations
    refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq hSerreConst hSerrePbB sqF hPtWE
      fun _ ↦ ?_
    let eF : ((TopCat.const (X := p.fiber b₀) (Y := TopCat.of PUnit.{1}) PUnit.unit).fiber
          PUnit.unit : Type) ≃ₜ
        (pbProjB.fiber ((TopCat.const (X := TopCat.of PUnit.{1})
          (Y := TopCat.of (UniversalCover b₀)) bLift0) PUnit.unit) : Type) :=
      { toFun x := ⟨⟨(bLift0, x.1.1), (UniversalCover.proj_basepointLift b₀).trans x.1.2.symm⟩, rfl⟩
        invFun y := ⟨⟨y.1.1.2, (y.1.2.symm.trans (congrArg qBHom y.2)).trans
          (UniversalCover.proj_basepointLift b₀)⟩, rfl⟩
        left_inv _ := rfl
        right_inv y := by
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext y.2.symm rfl
        continuous_toFun := by fun_prop
        continuous_invFun :=
          (((continuous_subtype_val.comp continuous_subtype_val).snd).subtype_mk fun y ↦
            (y.1.2.symm.trans (congrArg qBHom y.2)).trans
              (UniversalCover.proj_basepointLift b₀)).subtype_mk fun _ ↦ rfl }
    have hEq : (sqF.fiberMap PUnit.unit).hom = (eF : C(_, _)) :=
      ContinuousMap.ext fun x ↦ Subtype.ext (Subtype.ext (by
        rw [congrArg Subtype.val (sqF.fiberMap_apply_coe PUnit.unit x),
          TopCat.Hom.coe_pullbackFiberι_apply]
        rfl))
    rw [hEq]
    exact eF.toHomotopyEquiv.isWeakHomotopyEquivalence
  have hSC_F : SimplyConnectedSpace (p.fiber b₀) := by
    rw [simplyConnected_iff_pathConnected_and_trivial_pi1]
    have hPC_pbE : PathConnectedSpace pbE := by
      have _ : Nonempty pbE := ⟨κ ⟨(H.e, bLift1), rfl⟩⟩
      refine ⟨inferInstance, fun y₁ y₂ ↦ ?_⟩
      obtain ⟨q₁, hq₁⟩ := hκWE.exists_joined y₁
      obtain ⟨q₂, hq₂⟩ := hκWE.exists_joined y₂
      exact hq₁.symm.trans (((PathConnectedSpace.joined q₁ q₂).map κ.hom.continuous).trans hq₂)
    have hPC_F : PathConnectedSpace (p.fiber b₀) := by
      let f₀ : p.fiber b₀ := ⟨⟨(H.e, γ₀.symm.toContinuousMap), γ₀.symm.source⟩,
        Set.mem_singleton_iff.mpr ((MappingPathSpace.endpoint_apply α _).trans γ₀.symm.target)⟩
      refine ⟨⟨f₀⟩, fun x₁ x₂ ↦ ?_⟩
      exact (hιWE.joined_iff).mp (PathConnectedSpace.joined _ _)
    refine ⟨hPC_F, fun x ↦ ?_⟩
    have hSubPb : Subsingleton (FundamentalGroup pbE (p.pullbackFiberι qBHom
        (UniversalCover.proj_basepointLift b₀) x)) := by
      obtain ⟨q, hq⟩ := hκWE.exists_joined (p.pullbackFiberι qBHom
        (UniversalCover.proj_basepointLift b₀) x)
      have _ : Subsingleton (FundamentalGroup Q q) :=
        (simplyConnected_iff_pathConnected_and_trivial_pi1.mp hSC_Q).2 q
      have hBij : Function.Bijective (FundamentalGroup.map κ.hom q) :=
        FundamentalGroup.mapOfEq_rfl κ.hom ▸
          (HomotopyGroup.bijective_map_iff_bijective_mapOfEq κ.hom rfl).mp (hκWE.bijective 1 q)
      have _ : Subsingleton (FundamentalGroup pbE (κ q)) :=
        (Equiv.ofBijective _ hBij).symm.subsingleton
      exact (FundamentalGroup.fundamentalGroupMulEquivOfPath hq.somePath).symm.toEquiv.subsingleton
    have hBijι : Function.Bijective (FundamentalGroup.map
        (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀)).hom x) :=
      FundamentalGroup.mapOfEq_rfl
          (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀)).hom ▸
        (HomotopyGroup.bijective_map_iff_bijective_mapOfEq
          (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀)).hom rfl).mp
          (hιWE.bijective 1 x)
    exact (Equiv.ofBijective _ hBijι).subsingleton
  refine ⟨hSC_F, fun n γ ↦ ?_⟩
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M
  let g : FundamentalGroup B b₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  let Γ : C(I, UniversalCover b₀) :=
    hcovB.liftPath γ.toContinuousMap bLift0
      (γ.source.trans (UniversalCover.proj_basepointLift b₀).symm)
  have hΓ_proj : ∀ t, qB (Γ t) = γ t := fun t ↦ congrFun (hcovB.liftPath_lifts _ _ _) t
  have hΓ0 : Γ 0 = bLift0 := hcovB.liftPath_zero _ _ _
  have hΓ1 : Γ 1 = g⁻¹ • bLift0 := by
    have hmon := UniversalCover.monodromy_basepointLift b₀ g
    have hcoe : (hcovB.monodromy g.toPath (UniversalCover.basepointLift b₀) : UniversalCover b₀) =
        Γ 1 := by
      change (hcovB.monodromy (Path.Homotopic.Quotient.mk γ)
        (UniversalCover.basepointLift b₀) : UniversalCover b₀) = Γ 1
      rw [IsCoveringMap.coe_monodromy_mk]
      rfl
    exact hcoe.symm.trans hmon
  let φ : TopCat.I.{0} ⟶ TopCat.of (UniversalCover b₀) :=
    TopCat.ofHom ⟨fun t ↦ Γ (TopCat.I.homeomorph t), by fun_prop⟩
  have hφComp : φ ≫ qBHom = (TopCat.pathEquiv.symm γ).hom := by
    ext t
    exact hΓ_proj (TopCat.I.homeomorph t)
  let sqId : CommSq (𝟙 E) p p (𝟙 B) := CommSq.mk (by simp)
  let liftγ : TopCat.of {x : TopCat.I.{0} × E // (TopCat.pathEquiv.symm γ).hom x.1 = p x.2} ⟶
      pbE :=
    sqId.pullbackMapOfCompEq φ (hφComp.trans (Category.comp_id _).symm)
  have hgbLift0 : qBHom (g⁻¹ • bLift0) = b₀ :=
    (UniversalCover.proj_smul g⁻¹ bLift0).trans (UniversalCover.proj_basepointLift b₀)
  have hι0_comp : p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0)
        (TopCat.pathEquiv.symm γ).hom₀ ≫ liftγ =
      p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀) :=
    TopCat.ext fun x ↦ Subtype.ext (by
      rw [ConcreteCategory.comp_apply, CommSq.coe_pullbackMapOfCompEq_apply,
        TopCat.Hom.coe_pullbackFiberι_apply, TopCat.Hom.coe_pullbackFiberι_apply]
      exact Prod.ext (show Γ (TopCat.I.homeomorph.{0} 0) = bLift0 by simp [hΓ0]) rfl)
  have hι1_comp : p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1)
        (TopCat.pathEquiv.symm γ).hom₁ ≫ liftγ =
      p.pullbackFiberι qBHom (k := g⁻¹ • bLift0) hgbLift0 :=
    TopCat.ext fun x ↦ Subtype.ext (by
      rw [ConcreteCategory.comp_apply, CommSq.coe_pullbackMapOfCompEq_apply,
        TopCat.Hom.coe_pullbackFiberι_apply, TopCat.Hom.coe_pullbackFiberι_apply]
      exact Prod.ext (show Γ (TopCat.I.homeomorph.{0} 1) = g⁻¹ • bLift0 by simp [hΓ1]) rfl)
  let THat : pbE ⟶ pbE :=
    TopCat.ofHom ⟨fun x ↦ ⟨(g⁻¹ • x.1.1, x.1.2),
      (UniversalCover.proj_smul g⁻¹ x.1.1).trans x.2⟩, by fun_prop⟩
  let Tq : TopCat.of Q ⟶ TopCat.of Q :=
    TopCat.ofHom ⟨fun q ↦ ⟨(q.1.1, g⁻¹ • q.1.2),
        q.2.trans (UniversalCover.proj_smul g⁻¹ q.1.2).symm⟩,
      (Function.Pullback.continuous_fst.prodMk
        ((continuous_const_smul g⁻¹).comp Function.Pullback.continuous_snd)).subtype_mk
          fun q ↦ q.2.trans (UniversalCover.proj_smul g⁻¹ q.1.2).symm⟩
  have hComm : Tq ≫ κ = κ ≫ THat := rfl
  have hTq_hom : Hn.map Tq = 𝟙 _ := by
    have hH := (hDeck g⁻¹).some
    have hTopH : _root_.TopCat.Homotopy Tq (𝟙 (TopCat.of Q)) :=
      { toFun z := hH z
        continuous_toFun := hH.continuous
        map_zero_left x := hH.apply_zero x
        map_one_left x := hH.apply_one x }
    exact (hTopH.congr_homologyMap_singularChainComplexFunctor M n).trans (Hn.map_id _)
  have _ : IsIso (Hn.map κ) := hκWE.isIso_singularHomologyMap M n
  have hTHat_hom : Hn.map THat = 𝟙 _ := by
    apply (cancel_epi (Hn.map κ)).1
    rw [← Functor.map_comp, ← hComm, Functor.map_comp, hTq_hom, Category.id_comp, Category.comp_id]
  have hι1_eq : p.pullbackFiberι qBHom (k := g⁻¹ • bLift0) hgbLift0 =
      p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀) ≫ THat :=
    TopCat.ext fun x ↦ Subtype.ext (by
      rw [ConcreteCategory.comp_apply, TopCat.Hom.coe_pullbackFiberι_apply]
      change (g⁻¹ • bLift0, x.1) =
        (g⁻¹ • (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀) x).1.1,
          (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀) x).1.2)
      rw [TopCat.Hom.coe_pullbackFiberι_apply])
  have _ : IsIso (Hn.map (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀))) :=
    hιWE.isIso_singularHomologyMap M n
  apply (cancel_mono (Hn.map (p.pullbackFiberι qBHom (UniversalCover.proj_basepointLift b₀)))).1
  rw [Category.id_comp]
  have hTr := TauCeti.TopCat.fiberHomologyTransport_comp_map_pullbackFiberι hp M n γ
  have hPush := congrArg (· ≫ Hn.map liftγ) hTr
  rw [Category.assoc] at hPush
  change TauCeti.TopCat.fiberHomologyTransport hp M n γ ≫
      Hn.map (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1)
        (TopCat.pathEquiv.symm γ).hom₁) ≫ Hn.map liftγ =
      Hn.map (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0)
        (TopCat.pathEquiv.symm γ).hom₀) ≫ Hn.map liftγ at hPush
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    hι0_comp, hι1_comp] at hPush
  rw [hι1_eq, CategoryTheory.Functor.map_comp, hTHat_hom, Category.comp_id] at hPush
  exact hPush

end HSpaceTrivialMonodromy

end PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceMonodromy
