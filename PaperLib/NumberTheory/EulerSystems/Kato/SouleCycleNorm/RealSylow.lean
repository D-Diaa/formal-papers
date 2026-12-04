/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.RealBaseCase

import Mathlib.GroupTheory.PGroup

/-!
# Five-Lemma Closure and Finite `2`-Group Filtration for Real-Place Localization

This file defines the real-place localization isomorphism predicate `HasRealLocIso` at `p = 2`,
proves its closure under discrete short exact sequences via the five-lemma, and lifts the `μ₂` base
case from `RealBaseCase` to every finite `2`-primary discrete `U`-module whose action factors
through a finite `2`-group quotient `U ⧸ V`.

## Main definitions

* `HasRealLocIso`: predicate asserting surjectivity of `loc_∞^2(U, M)` and bijectivity of
  `loc_∞^q(U, M)` for all `q ≥ 3`.

## Main results

* `hasRealLocIso_of_shortExact`: five-lemma closure of `HasRealLocIso` on short exact sequences.
* `hasRealLocIso_of_isPGroup_quotient`: `HasRealLocIso` for finite `2`-primary `U`-modules with
  action factoring through a finite `2`-group quotient.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §6.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField Module NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Five-Lemma Extension and Finite `2`-Group Filtration -/

section FiveLemmaAndSylow

/-- Bundle predicate: `loc_∞^2(U, M)` is surjective and `loc_∞^q(U, M)` is bijective for `q ≥ 3`. -/
@[expose]
def HasRealLocIso (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] : Prop :=
  Surjective (q0RealLocMap 2 N U M 2) ∧
    ∀ q : ℕ, 3 ≤ q → Bijective (q0RealLocMap 2 N U M q)

private theorem ofDiscreteModuleMap_restrict_proj
    {G A B C : Type} [Group G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : DiscreteShortExact G A B C) (K : Subgroup G) :
    ofDiscreteModuleMap (S.restrict K).proj.toIntLinearMap (S.restrict K).proj_equivariant =
      ofDiscreteModuleMap S.proj.toIntLinearMap (fun (g : K) m ↦ S.proj_equivariant g.1 m) :=
  TopRep.hom_ext (DFunLike.ext _ _ fun m ↦
    congrFun (congrArg DFunLike.coe (DiscreteShortExact.restrict_proj S K)) m)

private theorem ofDiscreteModuleMap_restrict_incl
    {G A B C : Type} [Group G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : DiscreteShortExact G A B C) (K : Subgroup G) :
    ofDiscreteModuleMap (S.restrict K).incl.toIntLinearMap (S.restrict K).incl_equivariant =
      ofDiscreteModuleMap S.incl.toIntLinearMap (fun (g : K) m ↦ S.incl_equivariant g.1 m) :=
  TopRep.hom_ext (DFunLike.ext _ _ fun m ↦
    congrFun (congrArg DFunLike.coe (DiscreteShortExact.restrict_incl S K)) m)

private theorem q0RealLocMap_coeffMap_of_eq (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {M₁ M₂ : Type} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction U.toSubgroup M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction U.toSubgroup M₂]
    (f : M₁ →+ M₂) (hf : ∀ (g : U.toSubgroup) (m : M₁), f (g • m) = g • f m) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup M₁))
    (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}) :
    q0RealLocMap 2 N U M₂ q
        ((TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap f.toIntLinearMap hf) q).hom x) v =
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap f.toIntLinearMap
          (fun (g : q0RealSubgroup 2 N U v.1 v.2) m ↦ hf g.1 m)) q).hom
        (q0RealLocMap 2 N U M₁ q x v) := by
  let fM : M₁ →+[U.toSubgroup] M₂ := { f with map_smul' := hf }
  have hU : ofDiscreteModuleMap f.toIntLinearMap hf =
      ofDiscreteModuleMap fM.toAddMonoidHom.toIntLinearMap (fun g m ↦ _root_.map_smul fM g m) :=
    TopRep.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
  have hC : ofDiscreteModuleMap fM.toAddMonoidHom.toIntLinearMap
        (fun (g : q0RealSubgroup 2 N U v.1 v.2) m ↦ by
          change fM (g.1 • m) = g.1 • fM m; exact _root_.map_smul fM g.1 m) =
      ofDiscreteModuleMap f.toIntLinearMap
        (fun (g : q0RealSubgroup 2 N U v.1 v.2) m ↦ hf g.1 m) :=
    TopRep.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
  exact (congrArg (fun φ ↦ q0RealLocMap 2 N U M₂ q
      ((TauCeti.ContinuousCohomology.coeffMap φ q).hom x) v) hU).trans
    ((q0RealLocMap_coeffMap 2 N U fM q x v).trans
      (congrArg (fun φ ↦ (TauCeti.ContinuousCohomology.coeffMap φ q).hom
        (q0RealLocMap 2 N U M₁ q x v)) hC))

private theorem exists_incl_preimage_at_realPlace (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C]
    (S : DiscreteShortExact U.toSubgroup A B C) (q : ℕ)
    (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal})
    (yB : continuousCohomology q (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) B))
    (xB : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup B))
    (hmatch : q0RealLocMap 2 N U C q
        ((TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) q).hom xB) v =
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.proj.toIntLinearMap
          (fun (g : q0RealSubgroup 2 N U v.1 v.2) m ↦ S.proj_equivariant g.1 m)) q).hom yB) :
    ∃ zA : continuousCohomology q (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) A),
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.incl.toIntLinearMap
          (fun (g : q0RealSubgroup 2 N U v.1 v.2) m ↦ S.incl_equivariant g.1 m)) q).hom zA =
        yB - q0RealLocMap 2 N U B q xB v := by
  have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
    isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
  have hp0 : (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (S.restrict (q0RealSubgroup 2 N U v.1 v.2)).proj.toIntLinearMap
        (S.restrict (q0RealSubgroup 2 N U v.1 v.2)).proj_equivariant) q).hom
      (yB - q0RealLocMap 2 N U B q xB v) = 0 := by
    have hpeq := congrArg (fun φ ↦ (TauCeti.ContinuousCohomology.coeffMap φ q).hom
        (yB - q0RealLocMap 2 N U B q xB v))
      (ofDiscreteModuleMap_restrict_proj S (q0RealSubgroup 2 N U v.1 v.2))
    refine hpeq.trans ?_
    have hloc_xB := (q0RealLocMap_coeffMap_of_eq N U S.proj S.proj_equivariant q xB v).symm.trans
      hmatch
    exact (_root_.map_sub _ yB (q0RealLocMap 2 N U B q xB v)).trans
      ((congrArg (_ - ·) hloc_xB).trans (sub_self _))
  obtain ⟨zA, hzA⟩ := ((S.restrict (q0RealSubgroup 2 N U v.1 v.2)).longExact_exact₂ q
    (yB - q0RealLocMap 2 N U B q xB v)).mp hp0
  have hieq := congrArg (fun φ ↦ (TauCeti.ContinuousCohomology.coeffMap φ q).hom zA)
    (ofDiscreteModuleMap_restrict_incl S (q0RealSubgroup 2 N U v.1 v.2))
  exact ⟨zA, hieq.symm.trans hzA⟩

private theorem surjective_q0RealLocMap_of_shortExact (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A] [ContinuousSMul U.toSubgroup A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C] [ContinuousSMul U.toSubgroup C]
    (S : DiscreteShortExact U.toSubgroup A B C) (q : ℕ)
    (hAs : Surjective (q0RealLocMap 2 N U A q))
    (hCs : Surjective (q0RealLocMap 2 N U C q))
    (hAi : Injective (q0RealLocMap 2 N U A (q + 1))) :
    Surjective (q0RealLocMap 2 N U B q) := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  let F := q0FixedField 2 N U
  intro yB
  let yC : ∀ v : {v : InfinitePlace F // v.IsReal},
      continuousCohomology q (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) C) :=
    fun v ↦ (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap
        (fun (g : q0RealSubgroup 2 N U v.1 v.2) m ↦ S.proj_equivariant g.1 m)) q).hom (yB v)
  obtain ⟨xC, hxC⟩ := hCs yC
  have hdxC : q0RealLocMap 2 N U A (q + 1) ((S.delta q).hom xC) = 0 := by
    funext v
    have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
      isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
    have hcoeff := congrArg (fun φ ↦ (TauCeti.ContinuousCohomology.coeffMap φ q).hom (yB v))
      (ofDiscreteModuleMap_restrict_proj S (q0RealSubgroup 2 N U v.1 v.2))
    refine (q0RealLocMap_delta 2 N U S q xC v).trans ?_
    refine (congrArg ((S.restrict (q0RealSubgroup 2 N U v.1 v.2)).delta q).hom
      ((congrFun hxC v).trans hcoeff.symm)).trans ?_
    exact ((S.restrict (q0RealSubgroup 2 N U v.1 v.2)).longExact_exact₃ q).apply_apply_eq_zero
      (yB v)
  have hd0 : (S.delta q).hom xC = 0 :=
    hAi (hdxC.trans (_root_.map_zero (q0RealLocMap 2 N U A (q + 1))).symm)
  obtain ⟨xB, hxB⟩ := (S.longExact_exact₃ q xC).mp hd0
  choose yA hyA using fun v ↦ exists_incl_preimage_at_realPlace N U S q v (yB v) xB
    ((congrArg (fun z ↦ q0RealLocMap 2 N U C q z v) hxB).trans (congrFun hxC v))
  obtain ⟨xA, hxA⟩ := hAs yA
  let iAx := (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) q).hom xA
  refine ⟨xB + iAx, funext fun v ↦ ?_⟩
  have h2 := congrFun (_root_.map_add (q0RealLocMap 2 N U B q) xB iAx) v
  have h3 : q0RealLocMap 2 N U B q iAx v = yB v - q0RealLocMap 2 N U B q xB v :=
    (q0RealLocMap_coeffMap_of_eq N U S.incl S.incl_equivariant q xA v).trans
      ((congrArg _ (congrFun hxA v)).trans (hyA v))
  exact h2.trans ((congrArg (q0RealLocMap 2 N U B q xB v + ·) h3).trans (add_sub_cancel _ (yB v)))

private theorem exists_delta_preimage_at_realPlace (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C]
    (S : DiscreteShortExact U.toSubgroup A B C) (k : ℕ)
    (xA : continuousCohomology (k + 1) (ofDiscreteModule ℤ U.toSubgroup A))
    (hxB : q0RealLocMap 2 N U B (k + 1)
      ((TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) (k + 1)).hom xA) = 0)
    (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}) :
    let _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
      isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
    ∃ yC : continuousCohomology k (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) C),
      ((S.restrict (q0RealSubgroup 2 N U v.1 v.2)).delta k).hom yC =
        q0RealLocMap 2 N U A (k + 1) xA v := by
  have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
    isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
  refine ((S.restrict (q0RealSubgroup 2 N U v.1 v.2)).longExact_exact₁ k _).mp ?_
  have hieq := congrArg (fun φ ↦ (TauCeti.ContinuousCohomology.coeffMap φ (k + 1)).hom
      (q0RealLocMap 2 N U A (k + 1) xA v))
    (ofDiscreteModuleMap_restrict_incl S (q0RealSubgroup 2 N U v.1 v.2))
  exact hieq.trans
    ((q0RealLocMap_coeffMap_of_eq N U S.incl S.incl_equivariant (k + 1) xA v).symm.trans
      (congrFun hxB v))

/-- Five-lemma closure of `HasRealLocIso` under short exact sequences `0 → A → B → C → 0`. -/
theorem hasRealLocIso_of_shortExact (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A] [ContinuousSMul U.toSubgroup A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C] [ContinuousSMul U.toSubgroup C]
    (S : DiscreteShortExact U.toSubgroup A B C)
    (hA : HasRealLocIso N U A) (hC : HasRealLocIso N U C) :
    HasRealLocIso N U B := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  refine ⟨surjective_q0RealLocMap_of_shortExact N U S 2 hA.1 hC.1 (hA.2 3 le_rfl).1,
    fun q hq ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [injective_iff_map_eq_zero]
    intro xB hxB
    let xC := (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) (k + 1)).hom xB
    have hxC_loc : q0RealLocMap 2 N U C (k + 1) xC = 0 := funext fun v ↦
      (q0RealLocMap_coeffMap_of_eq N U S.proj S.proj_equivariant (k + 1) xB v).trans
        ((congrArg _ (congrFun hxB v)).trans (_root_.map_zero _))
    have hxC0 : xC = 0 := (hC.2 (k + 1) hq).1 (hxC_loc.trans (_root_.map_zero _).symm)
    obtain ⟨xA, rfl⟩ := (S.longExact_exact₂ (k + 1) xB).mp hxC0
    choose yC hyC using fun v ↦ exists_delta_preimage_at_realPlace N U S k xA hxB v
    have hCs_prev : Surjective (q0RealLocMap 2 N U C k) := by
      by_cases hk2 : k = 2
      · subst hk2
        exact hC.1
      · exact (hC.2 k (by omega)).2
    obtain ⟨zC, hzC⟩ := hCs_prev yC
    have hloc_eq : q0RealLocMap 2 N U A (k + 1) ((S.delta k).hom zC) =
        q0RealLocMap 2 N U A (k + 1) xA := funext fun v ↦
      have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
        isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
      (q0RealLocMap_delta 2 N U S k zC v).trans
        ((congrArg ((S.restrict (q0RealSubgroup 2 N U v.1 v.2)).delta k).hom
          (congrFun hzC v)).trans (hyC v))
    have hxA_eq : (S.delta k).hom zC = xA := (hA.2 (k + 1) hq).1 hloc_eq
    rw [← hxA_eq]
    exact (S.longExact_exact₁ k).apply_apply_eq_zero zC
  · exact surjective_q0RealLocMap_of_shortExact N U S q (hA.2 q hq).2 (hC.2 q hq).2
      (hA.2 (q + 1) (by omega)).1

private theorem coeffMap_equiv_apply_symm {G M₁ M₂ : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction G M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction G M₂]
    (e : M₁ ≃+ M₂) (he : ∀ (g : G) (m : M₁), e (g • m) = g • e m)
    (he_symm : ∀ (g : G) (m : M₂), e.symm (g • m) = g • e.symm m) (q : ℕ)
    (y : continuousCohomology q (ofDiscreteModule ℤ G M₂)) :
    (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap e.toAddMonoidHom.toIntLinearMap he) q).hom
      ((TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap e.symm.toAddMonoidHom.toIntLinearMap he_symm) q).hom y) = y := by
  let fG := ofDiscreteModuleMap e.toAddMonoidHom.toIntLinearMap he
  let gG := ofDiscreteModuleMap e.symm.toAddMonoidHom.toIntLinearMap he_symm
  have hgf : gG ≫ fG = 𝟙 _ := by ext m; exact e.apply_symm_apply m
  have h1 := congrArg (fun φ ↦ φ.hom y)
    ((TauCeti.ContinuousCohomology.coeffMap_comp gG fG q).symm.trans
      (hgf ▸ TauCeti.ContinuousCohomology.coeffMap_id _ q))
  simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
    TopModuleCat.hom_id, ContinuousLinearMap.id_apply] using h1

private theorem surjective_q0RealLocMap_of_equiv (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {M₁ M₂ : Type}
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction U.toSubgroup M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction U.toSubgroup M₂]
    (e : M₁ ≃+ M₂) (he : ∀ (u : U.toSubgroup) (m : M₁), e (u • m) = u • e m) (q : ℕ)
    (hs : Surjective (q0RealLocMap 2 N U M₁ q)) :
    Surjective (q0RealLocMap 2 N U M₂ q) := fun y ↦ by
  have he_symm : ∀ (u : U.toSubgroup) (m : M₂), e.symm (u • m) = u • e.symm m := fun u m ↦
    e.injective ((e.apply_symm_apply (u • m)).trans
      ((congrArg (u • ·) (e.apply_symm_apply m).symm).trans (he u (e.symm m)).symm))
  let y₁ : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      continuousCohomology q (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) M₁) :=
    fun v ↦ (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap e.symm.toAddMonoidHom.toIntLinearMap
        (fun (k : q0RealSubgroup 2 N U v.1 v.2) m ↦ he_symm k.1 m)) q).hom (y v)
  obtain ⟨x₁, hx₁⟩ := hs y₁
  refine ⟨(TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap e.toAddMonoidHom.toIntLinearMap he) q).hom x₁,
    funext fun v ↦ ?_⟩
  exact (q0RealLocMap_coeffMap_of_eq N U e.toAddMonoidHom he q x₁ v).trans
    ((congrArg _ (congrFun hx₁ v)).trans
      (coeffMap_equiv_apply_symm e (fun (k : q0RealSubgroup 2 N U v.1 v.2) m ↦ he k.1 m)
        (fun (k : q0RealSubgroup 2 N U v.1 v.2) m ↦ he_symm k.1 m) q (y v)))

private theorem hasRealLocIso_of_equiv (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {M₁ M₂ : Type}
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction U.toSubgroup M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction U.toSubgroup M₂]
    (e : M₁ ≃+ M₂) (he : ∀ (u : U.toSubgroup) (m : M₁), e (u • m) = u • e m)
    (h₁ : HasRealLocIso N U M₁) :
    HasRealLocIso N U M₂ := by
  have he_symm : ∀ (u : U.toSubgroup) (m : M₂), e.symm (u • m) = u • e.symm m := fun u m ↦
    e.injective ((e.apply_symm_apply (u • m)).trans
      ((congrArg (u • ·) (e.apply_symm_apply m).symm).trans (he u (e.symm m)).symm))
  refine ⟨surjective_q0RealLocMap_of_equiv N U e he 2 h₁.1, fun q hq ↦ ⟨fun a b hab ↦ ?_,
    surjective_q0RealLocMap_of_equiv N U e he q (h₁.2 q hq).2⟩⟩
  let a₁ := (TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap e.symm.toAddMonoidHom.toIntLinearMap he_symm) q).hom a
  let b₁ := (TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap e.symm.toAddMonoidHom.toIntLinearMap he_symm) q).hom b
  have ha₁ : (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap e.toAddMonoidHom.toIntLinearMap he) q).hom a₁ = a :=
    coeffMap_equiv_apply_symm e he he_symm q a
  have hb₁ : (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap e.toAddMonoidHom.toIntLinearMap he) q).hom b₁ = b :=
    coeffMap_equiv_apply_symm e he he_symm q b
  have hloc : q0RealLocMap 2 N U M₁ q a₁ = q0RealLocMap 2 N U M₁ q b₁ := funext fun v ↦
    (q0RealLocMap_coeffMap_of_eq N U e.symm.toAddMonoidHom he_symm q a v).trans
      ((congrArg _ (congrFun hab v)).trans
        (q0RealLocMap_coeffMap_of_eq N U e.symm.toAddMonoidHom he_symm q b v).symm)
  exact ha₁.symm.trans ((congrArg _ ((h₁.2 q hq).1 hloc)).trans hb₁)

private theorem exists_order_two_fixed_of_isPGroup {G : Type} [Group G] (V : Subgroup G)
    [V.Normal] (hP : IsPGroup 2 (G ⧸ V))
    {M : Type} [AddCommGroup M] [DistribMulAction G M] [Finite M]
    (hnt : Nontrivial M) (hM2 : IsAddPGroup 2 M) (hVtriv : ∀ (v : V) (m : M), v.1 • m = m) :
    ∃ m₀ : M, m₀ ≠ 0 ∧ 2 • m₀ = 0 ∧ ∀ g : G, g • m₀ = m₀ := by
  let T2 : AddSubgroup M := AddSubgroup.torsionBy M 2
  have hT2_nt : Nontrivial T2 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    obtain ⟨e, he⟩ := hM2 x
    have hord_dvd : addOrderOf x ∣ 2 ^ e := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    have hj_pos : 0 < j := by
      by_contra h0
      have : j = 0 := by omega
      subst this
      rw [pow_zero] at hj
      have h1x : 1 • x = 0 := hj ▸ addOrderOf_nsmul_eq_zero x
      rw [one_nsmul] at h1x
      exact hx h1x
    let y : M := (2 ^ (j - 1)) • x
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy0
      rw [hj] at hdvd
      have hle := Nat.le_of_dvd (pow_pos (by omega) (j - 1)) hdvd
      have hlt : 2 ^ (j - 1) < 2 ^ j := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have h2y : 2 • y = 0 := by
      dsimp only [y]
      rw [← mul_nsmul, ← pow_succ, show j - 1 + 1 = j by omega, ← hj, addOrderOf_nsmul_eq_zero]
    exact ⟨⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr h2y⟩, 0,
      fun h ↦ hy_ne (congrArg Subtype.val h)⟩⟩
  let _ : MulAction (G ⧸ V) T2 :=
    { smul := fun q x ↦
        ⟨Quotient.liftOn' q (fun u ↦ u • x.1) (fun u₁ u₂ hu ↦ by
            have hv : u₁⁻¹ * u₂ ∈ V := QuotientGroup.leftRel_apply.mp hu
            have h1 := hVtriv ⟨u₁⁻¹ * u₂, hv⟩ x.1
            change (u₁⁻¹ * u₂) • x.1 = x.1 at h1
            have h2 := congrArg (u₁ • ·) h1
            rw [smul_smul, mul_inv_cancel_left] at h2
            exact h2.symm),
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            induction q using QuotientGroup.induction_on with
            | H u =>
              change 2 • (u • x.1) = 0
              rw [smul_comm, AddSubgroup.torsionBy.nsmul_iff.mp x.2, smul_zero]⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun q₁ q₂ x ↦ by
        induction q₁ using QuotientGroup.induction_on with
        | H u₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H u₂ => exact Subtype.ext (mul_smul u₁ u₂ x.1) }
  have hT2_card_dvd : 2 ∣ Nat.card T2 := by
    have hT2_2 : IsAddPGroup 2 T2 := fun x ↦ ⟨1, by
      rw [pow_one]
      exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩
    rcases hT2_2.card_eq_or_dvd with h1 | hdvd
    · have hlt := Finite.one_lt_card_iff_nontrivial.mpr hT2_nt
      omega
    · exact hdvd
  have h0_fix : (0 : T2) ∈ MulAction.fixedPoints (G ⧸ V) T2 := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H u => exact Subtype.ext (smul_zero u)
  obtain ⟨m₀, hm₀_fix, hm₀_ne'⟩ :=
    hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point T2 hT2_card_dvd h0_fix
  exact ⟨m₀.1, fun h ↦ hm₀_ne' (Subtype.ext h.symm),
    AddSubgroup.torsionBy.nsmul_iff.mp m₀.2,
    fun g ↦ congrArg Subtype.val (hm₀_fix (QuotientGroup.mk g))⟩

private def addEquivOfTwoElems {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂]
    (r₀ : G₁) (hr₀ : r₀ ≠ 0) (h2r₀ : 2 • r₀ = 0) (hG₁ : ∀ x : G₁, x = 0 ∨ x = r₀)
    (m₀ : G₂) (hm₀ : m₀ ≠ 0) (h2m₀ : 2 • m₀ = 0) (hG₂ : ∀ y : G₂, y = 0 ∨ y = m₀) :
    G₁ ≃+ G₂ where
  toFun x := if x = 0 then 0 else m₀
  invFun y := if y = 0 then 0 else r₀
  left_inv x := by
    rcases hG₁ x with rfl | rfl
    · simp only [↓reduceIte]
    · simp only [hr₀, hm₀, ↓reduceIte]
  right_inv y := by
    rcases hG₂ y with rfl | rfl
    · simp only [↓reduceIte]
    · simp only [hm₀, hr₀, ↓reduceIte]
  map_add' x y := by
    rcases hG₁ x with hx | hx <;> rcases hG₁ y with hy | hy <;> rw [hx, hy]
    · simp only [add_zero, ↓reduceIte]
    · simp only [zero_add, hr₀, ↓reduceIte]
    · simp only [add_zero, hr₀, ↓reduceIte]
    · have hrr : r₀ + r₀ = 0 := (two_nsmul r₀).symm.trans h2r₀
      have hmm : m₀ + m₀ = 0 := (two_nsmul m₀).symm.trans h2m₀
      simp only [hrr, hr₀, ↓reduceIte, hmm]

private theorem addEquivOfTwoElems_smul {G G₁ G₂ : Type*} [Group G]
    [AddCommGroup G₁] [AddCommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    [DistribMulAction G G₁] [DistribMulAction G G₂]
    (r₀ : G₁) (hr₀ : r₀ ≠ 0) (h2r₀ : 2 • r₀ = 0) (hG₁ : ∀ x : G₁, x = 0 ∨ x = r₀)
    (m₀ : G₂) (hm₀ : m₀ ≠ 0) (h2m₀ : 2 • m₀ = 0) (hG₂ : ∀ y : G₂, y = 0 ∨ y = m₀)
    (hm₀_fix : ∀ g : G, g • m₀ = m₀) (g : G) (x : G₁) :
    addEquivOfTwoElems r₀ hr₀ h2r₀ hG₁ m₀ hm₀ h2m₀ hG₂ (g • x) =
      g • addEquivOfTwoElems r₀ hr₀ h2r₀ hG₁ m₀ hm₀ h2m₀ hG₂ x := by
  rcases hG₁ x with hx | hx <;> rw [hx]
  · rw [smul_zero, _root_.map_zero, smul_zero]
  · have hgr : g • r₀ = r₀ := by
      have hne : g • r₀ ≠ 0 := fun h0 ↦ hr₀ (by
        have h1 := congrArg (g⁻¹ • ·) h0
        rwa [inv_smul_smul, smul_zero] at h1)
      rcases hG₁ (g • r₀) with h0 | heq
      · exact absurd h0 hne
      · exact heq
    rw [hgr]
    change (if r₀ = 0 then (0 : G₂) else m₀) = g • (if r₀ = 0 then (0 : G₂) else m₀)
    simp only [hr₀, ↓reduceIte, hm₀_fix]

private theorem hasRealLocIso_zmultiples_order_two (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {M : Type} [AddCommGroup M] [DistribMulAction U.toSubgroup M]
    (m₀ : M) (hm₀_ne : m₀ ≠ 0) (h2m₀ : 2 • m₀ = 0) (hm₀_smul : ∀ u : U.toSubgroup, u • m₀ = m₀)
    [TopologicalSpace (AddSubgroup.zmultiples m₀)]
    [DiscreteTopology (AddSubgroup.zmultiples m₀)]
    [DistribMulAction U.toSubgroup (AddSubgroup.zmultiples m₀)]
    (hAct : ∀ (u : U.toSubgroup) (a : AddSubgroup.zmultiples m₀), (u • a).1 = u • a.1) :
    Nat.card (AddSubgroup.zmultiples m₀) = 2 ∧
      HasRealLocIso N U (AddSubgroup.zmultiples m₀) := by
  classical
  let A := AddSubgroup.zmultiples m₀
  let mA : A := ⟨m₀, AddSubgroup.mem_zmultiples _⟩
  have hmA_ne : mA ≠ 0 := fun h ↦ hm₀_ne (congrArg Subtype.val h)
  have h2mA : 2 • mA = 0 := Subtype.ext h2m₀
  have hA_eq : ∀ a : A, a = 0 ∨ a = mA := fun a ↦ by
    rcases a.2 with ⟨z, hz⟩
    dsimp only at hz
    have hdiv : z = 2 * (z / 2) + z % 2 := (Int.mul_ediv_add_emod z 2).symm
    have h2z : (2 : ℤ) • m₀ = 0 := ((two_zsmul m₀).trans (two_nsmul m₀).symm).trans h2m₀
    rcases Int.emod_two_eq_zero_or_one z with h0 | h1
    · left
      apply Subtype.ext
      rw [← hz, hdiv, h0, add_zero, mul_comm, mul_zsmul, h2z, zsmul_zero]
      rfl
    · right
      apply Subtype.ext
      rw [← hz, hdiv, h1, add_zsmul, mul_comm, mul_zsmul, h2z, zsmul_zero, zero_add, one_zsmul]
  have hRcard : Nat.card (q0RootsAddSubgroup 2 N) = 2 := natCard_q0RootsAddSubgroup 2 N
  have _ : Finite (q0RootsAddSubgroup 2 N) := Nat.finite_of_card_ne_zero (by omega)
  have hR_nt : Nontrivial (q0RootsAddSubgroup 2 N) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r₀, hr₀_ne⟩ := exists_ne (0 : q0RootsAddSubgroup 2 N)
  have h2r₀ : 2 • r₀ = 0 := by
    have hdvd := addOrderOf_dvd_natCard r₀
    rw [hRcard] at hdvd
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
  have hR_eq : ∀ r : q0RootsAddSubgroup 2 N, r = 0 ∨ r = r₀ := fun r ↦ by
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      by_contra hne
      have h3 : 3 ≤ Nat.card (q0RootsAddSubgroup 2 N) := by
        let s : Finset (q0RootsAddSubgroup 2 N) := {0, r₀, r}
        have hs : s.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hr₀_ne.symm, Ne.symm hr]),
            Finset.card_pair (Ne.symm hne)]
        let _ : Fintype (q0RootsAddSubgroup 2 N) := Fintype.ofFinite _
        rw [← hs, Nat.card_eq_fintype_card]
        exact Finset.card_le_univ s
      omega
  let eRA : q0RootsAddSubgroup 2 N ≃+ A :=
    addEquivOfTwoElems r₀ hr₀_ne h2r₀ hR_eq mA hmA_ne h2mA hA_eq
  refine ⟨(Nat.card_congr eRA.toEquiv).symm.trans hRcard,
    hasRealLocIso_of_equiv N U eRA
      (addEquivOfTwoElems_smul r₀ hr₀_ne h2r₀ hR_eq mA hmA_ne h2mA hA_eq
        (fun u ↦ Subtype.ext ((hAct u mA).trans (hm₀_smul u))))
      ⟨surjective_q0RealLocMap_two_q0Roots N hN U,
        fun q hq ↦ bijective_q0RealLocMap_ge_three_q0Roots N hN U hq⟩⟩

/-- `HasRealLocIso` for every finite `2`-primary discrete `U`-module whose action factors through
a finite `2`-group quotient `U ⧸ V`. -/
theorem hasRealLocIso_of_isPGroup_quotient (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (V : OpenNormalSubgroup U.toSubgroup) (hP : IsPGroup 2 (U.toSubgroup ⧸ V.toSubgroup)) :
    ∀ (k : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M],
      Nat.card M = k → IsAddPGroup 2 M →
      (∀ (v : V.toSubgroup) (m : M), v.1 • m = m) →
      HasRealLocIso N U M := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M _ _ _ _ _ _ hcard hM2 hVtriv
    by_cases hk1 : k ≤ 1
    · have hsub : Subsingleton M :=
        not_nontrivial_iff_subsingleton.mp fun hnt ↦ by
          have hlt := Finite.one_lt_card_iff_nontrivial.mpr hnt
          omega
      have _ : Subsingleton M := hsub
      have hsub_cohom : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (q : ℕ)
          [DistribMulAction G M] [ContinuousSMul G M],
          Subsingleton (continuousCohomology q (ofDiscreteModule ℤ G M)) := by
        intro G _ _ _ q _ _
        have h0 : (0 : ofDiscreteModule ℤ G M ⟶ ofDiscreteModule ℤ G M) = 𝟙 _ := by
          ext m
          exact (Subsingleton.elim (0 : M) m : (0 : M) = m)
        refine subsingleton_of_forall_eq 0 fun x ↦ ?_
        have hmap := congrArg (fun φ ↦ φ.hom x)
          ((congrArg (fun ψ ↦ TauCeti.ContinuousCohomology.coeffMap ψ q) h0).trans
            (TauCeti.ContinuousCohomology.coeffMap_id _ q))
        have hz : TauCeti.ContinuousCohomology.coeffMap
            (0 : ofDiscreteModule ℤ G M ⟶ ofDiscreteModule ℤ G M) q = 0 :=
          (continuousCohomologyFunctor ℤ G q).map_zero _ _
        rw [hz] at hmap
        simpa [TopModuleCat.hom_zero, TopModuleCat.hom_id] using hmap.symm
      have _ := hsub_cohom U.toSubgroup 2
      refine ⟨fun y ↦ ⟨0, funext fun v ↦ (hsub_cohom (q0RealSubgroup 2 N U v.1 v.2) 2).elim _ _⟩,
        fun q _ ↦ ⟨fun a b _ ↦ (hsub_cohom U.toSubgroup q).elim a b,
          fun y ↦ ⟨0, funext fun v ↦ (hsub_cohom (q0RealSubgroup 2 N U v.1 v.2) q).elim _ _⟩⟩⟩
    · have hnt : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨m₀, hm₀_val_ne, h2m₀, hm₀_smul⟩ :=
        exists_order_two_fixed_of_isPGroup V.toSubgroup hP hnt hM2 hVtriv
      let A : AddSubgroup M := AddSubgroup.zmultiples m₀
      have hA_smul : ∀ (u : U.toSubgroup) (a : M), a ∈ A → u • a ∈ A := by
        rintro u _ ⟨z, rfl⟩
        exact ⟨z, ((map_zsmul (DistribSMul.toAddMonoidHom M u) z m₀).trans
          (congrArg (z • ·) (hm₀_smul u))).symm⟩
      let _ : DistribMulAction U.toSubgroup A :=
        { smul := fun u a ↦ ⟨u • a.1, hA_smul u a.1 a.2⟩
          one_smul := fun a ↦ Subtype.ext (one_smul U.toSubgroup a.1)
          mul_smul := fun u₁ u₂ a ↦ Subtype.ext (mul_smul u₁ u₂ a.1)
          smul_zero := fun u ↦ Subtype.ext (smul_zero u)
          smul_add := fun u a b ↦ Subtype.ext (smul_add u a.1 b.1) }
      let _ : TopologicalSpace A := ⊥
      have _ : DiscreteTopology A := ⟨rfl⟩
      have _ : ContinuousSMul U.toSubgroup A := ⟨by
        have htriv : ∀ (u : U.toSubgroup) (a : A), u • a = a := fun u a ↦ Subtype.ext <| by
          rcases a.2 with ⟨z, hz⟩
          dsimp only at hz
          change u • a.1 = a.1
          rw [← hz]
          exact (map_zsmul (DistribSMul.toAddMonoidHom M u) z m₀).trans
            (congrArg (z • ·) (hm₀_smul u))
        have heq : (fun p : U.toSubgroup × A ↦ p.1 • p.2) = Prod.snd :=
          funext fun p ↦ htriv p.1 p.2
        rw [heq]
        exact continuous_snd⟩
      obtain ⟨hA_card, hA_iso⟩ :=
        hasRealLocIso_zmultiples_order_two N hN U m₀ hm₀_val_ne h2m₀ hm₀_smul (fun _ _ ↦ rfl)
      let Q := M ⧸ A
      let _ : TopologicalSpace Q := ⊥
      have _ : DiscreteTopology Q := ⟨rfl⟩
      let _ : DistribMulAction U.toSubgroup Q :=
        { smul := fun u q ↦ QuotientAddGroup.lift A
            ((QuotientAddGroup.mk' A).comp (DistribSMul.toAddMonoidHom M u))
            (fun a ha ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hA_smul u a ha)) q
          one_smul := fun q ↦ QuotientAddGroup.induction_on q fun m ↦
            congrArg (QuotientAddGroup.mk' A) (one_smul U.toSubgroup m)
          mul_smul := fun u₁ u₂ q ↦ QuotientAddGroup.induction_on q fun m ↦
            congrArg (QuotientAddGroup.mk' A) (mul_smul u₁ u₂ m)
          smul_zero := fun u ↦ _root_.map_zero _
          smul_add := fun u x y ↦ _root_.map_add _ x y }
      have _ : ContinuousSMul U.toSubgroup Q := by
        refine ⟨continuous_def.mpr fun s _ ↦ isOpen_iff_forall_mem_open.mpr ?_⟩
        rintro ⟨u, x⟩ hux
        refine ⟨((fun g : U.toSubgroup ↦ u⁻¹ * g) ⁻¹' (V.toSubgroup : Set U.toSubgroup)) ×ˢ {x},
          ?_, ((continuous_const.mul continuous_id).isOpen_preimage _ V.isOpen).prod
            (isOpen_discrete {x}),
          ⟨by change u⁻¹ * u ∈ V.toSubgroup; rw [inv_mul_cancel]; exact V.toSubgroup.one_mem, rfl⟩⟩
        rintro ⟨u', x'⟩ ⟨hu', hx'⟩
        rw [Set.mem_singleton_iff] at hx'
        subst hx'
        change u' • x' ∈ s
        have hu'v : u' = u * (u⁻¹ * u') := (mul_inv_cancel_left u u').symm
        rw [hu'v, mul_smul]
        have hvx : (u⁻¹ * u') • x' = x' := QuotientAddGroup.induction_on x' fun m ↦
          congrArg (QuotientAddGroup.mk' A) (hVtriv ⟨u⁻¹ * u', hu'⟩ m)
        rw [hvx]
        exact hux
      have _ : Finite Q := Quotient.finite _
      have hQ_card : Nat.card Q < k := by
        have h1 : Nat.card M = Nat.card Q * Nat.card A := by
          have hcardA := AddSubgroup.card_mul_index A
          rw [AddSubgroup.index_eq_card, mul_comm] at hcardA
          exact hcardA.symm
        rw [hcard, hA_card] at h1
        omega
      have hQ2 : IsAddPGroup 2 Q := fun q ↦ QuotientAddGroup.induction_on q fun m ↦ by
        obtain ⟨e, he⟩ := hM2 m
        exact ⟨e, by
          change (QuotientAddGroup.mk' A) (2 ^ e • m) = 0
          rw [he, _root_.map_zero]⟩
      have hQV : ∀ (v : V.toSubgroup) (q : Q), v.1 • q = q := fun v q ↦
        QuotientAddGroup.induction_on q fun m ↦ congrArg (QuotientAddGroup.mk' A) (hVtriv v m)
      have hQ_iso : HasRealLocIso N U Q := ih (Nat.card Q) hQ_card Q rfl hQ2 hQV
      let S : DiscreteShortExact U.toSubgroup A M Q :=
        { incl := A.subtype
          proj := QuotientAddGroup.mk' A
          incl_equivariant := fun _ _ ↦ rfl
          proj_equivariant := fun _ _ ↦ rfl
          incl_injective := Subtype.val_injective
          proj_surjective := QuotientAddGroup.mk'_surjective A
          exact := fun m ↦ by
            change m ∈ (QuotientAddGroup.mk' A).ker ↔ m ∈ Set.range A.subtype
            rw [QuotientAddGroup.ker_mk']
            exact ⟨fun hm ↦ ⟨⟨m, hm⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩ }
      exact hasRealLocIso_of_shortExact N U S hA_iso hQ_iso

end FiveLemmaAndSylow

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
