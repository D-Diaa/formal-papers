/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.RealSylow

import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.AllDegrees

/-!
# Odd-Index Mackey Descent for Real-Place Localization at `p = 2`

This file proves odd-index Mackey double-coset descent for `HasRealLocIso` from a Sylow-`2` open
subgroup `U₂ ≤ U` back to `U`, establishing `HasRealLocIso N U M` (surjectivity of `loc_∞^2` and
bijectivity of `loc_∞^q` for all `q ≥ 3`) for every finite `2`-primary discrete `U`-module `M`.

## Main results

* `hasRealLocIso_of_odd_index_subgroup`: descent of `HasRealLocIso` along an odd-index open
  subgroup `U₂ ≤ U`.
* `hasRealLocIso_of_finite_twoPrimary`: unconditional real-place localization isomorphism at `p = 2`
  for every finite `2`-primary discrete `U`-module `M`.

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

/-! ### 1. Odd-Index Mackey Double-Coset Descent for Finite `2`-Primary Modules -/

section OddIndexMackeyDescent

private theorem subsingleton_continuousCohomology_of_subsingleton_group {G M : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Subsingleton G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) := by
  let e : M ≃+ DiscreteCoind G ⊥ M :=
    { toFun := DiscreteCoind.unit G ⊥ M
      invFun := fun Φ ↦ Φ 1
      left_inv := fun m ↦ by
        change DiscreteCoind.unit G ⊥ M m 1 = m
        rw [DiscreteCoind.unit_apply, one_smul]
      right_inv := fun Φ ↦ DiscreteCoind.ext fun g ↦ by
        rw [Subsingleton.elim g 1, DiscreteCoind.unit_apply, one_smul]
      map_add' := fun a b ↦ _root_.map_add (DiscreteCoind.unit G ⊥ M) a b }
  let f : ofDiscreteModule ℤ G M ⟶ ofDiscreteModule ℤ G (DiscreteCoind G ⊥ M) :=
    ofDiscreteModuleMap e.toAddMonoidHom.toIntLinearMap
      (fun g m ↦ _root_.map_smul (DiscreteCoind.unit G ⊥ M) g m)
  let g : ofDiscreteModule ℤ G (DiscreteCoind G ⊥ M) ⟶ ofDiscreteModule ℤ G M :=
    ofDiscreteModuleMap e.symm.toAddMonoidHom.toIntLinearMap (fun h Φ ↦ by
      rw [Subsingleton.elim h 1, one_smul, one_smul])
  have hfg : f ≫ g = 𝟙 _ := by ext m; exact e.symm_apply_apply m
  have hsub := subsingleton_continuousCohomology_discreteCoind_bot_int G M n
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h1 := congrArg (fun φ ↦ φ.hom x)
    ((TauCeti.ContinuousCohomology.coeffMap_comp f g (n + 1)).symm.trans
      (hfg ▸ TauCeti.ContinuousCohomology.coeffMap_id _ (n + 1)))
  have hfx0 : (TauCeti.ContinuousCohomology.coeffMap f (n + 1)).hom x = 0 := hsub.elim _ 0
  have h2 : (TauCeti.ContinuousCohomology.coeffMap g (n + 1)).hom
      ((TauCeti.ContinuousCohomology.coeffMap f (n + 1)).hom x) = x := by
    simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
      TopModuleCat.hom_id, ContinuousLinearMap.id_apply] using h1
  rw [hfx0, _root_.map_zero] at h2
  exact h2.symm

private theorem isAddPGroup_continuousCohomology_of_finite_pGroup {G M : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [Finite M]
    {p : ℕ} (hM : IsAddPGroup p M) (q : ℕ) :
    IsAddPGroup p (continuousCohomology q (ofDiscreteModule ℤ G M)) := by
  let _ : Fintype M := Fintype.ofFinite M
  let e : ℕ := Finset.univ.sup fun m : M ↦ (hM m).choose
  have hpe : ∀ m : M, (p ^ e) • m = 0 := fun m ↦ by
    have hle : (hM m).choose ≤ e :=
      Finset.le_sup (f := fun m : M ↦ (hM m).choose) (Finset.mem_univ m)
    have hmul : p ^ e = p ^ (e - (hM m).choose) * p ^ (hM m).choose := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hmul, mul_nsmul', (hM m).choose_spec, smul_zero]
  intro x
  refine ⟨e, ?_⟩
  let idM := CategoryTheory.CategoryStruct.id (ofDiscreteModule ℤ G M)
  have hf : (p ^ e) • idM = 0 := by
    ext m
    exact hpe m
  have hmap : (p ^ e) • (continuousCohomologyFunctor ℤ G q).map idM = 0 := by
    rw [← (continuousCohomologyFunctor ℤ G q).map_nsmul, hf]
    exact (continuousCohomologyFunctor ℤ G q).map_zero _ _
  rw [(continuousCohomologyFunctor ℤ G q).map_id] at hmap
  have hw := congrArg (fun φ ↦ φ.hom x) hmap
  have hsm : ((p ^ e • 𝟙 ((continuousCohomologyFunctor ℤ G q).obj
      (ofDiscreteModule ℤ G M))).hom x) = (p ^ e) • x := rfl
  exact hsm.symm.trans hw

private theorem bijective_nsmul_of_coprime_isAddPGroup {A : Type} [AddCommGroup A]
    (hA : IsAddPGroup 2 A) {m : ℕ} (hm : ¬ 2 ∣ m) :
    Bijective (fun x : A ↦ m • x) := by
  have hcop : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · dsimp only at hxy
    have hdiff : m • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
    obtain ⟨e, he⟩ := hA (x - y)
    let k2 : ℕ := 2 ^ e
    have hc : Nat.Coprime k2 m := hcop.pow_left e
    let a : ℤ := Nat.gcdA k2 m
    let b : ℤ := Nat.gcdB k2 m
    have hab : (Nat.gcd k2 m : ℤ) = (k2 : ℤ) * a + (m : ℤ) * b := Nat.gcd_eq_gcd_ab k2 m
    have hz : (Nat.gcd k2 m : ℤ) • (x - y) = 0 := by
      have hk2 : ((k2 : ℤ) * a) • (x - y) = 0 := by
        rw [mul_comm, mul_zsmul, natCast_zsmul, he, zsmul_zero]
      have hm0 : ((m : ℤ) * b) • (x - y) = 0 := by
        rw [mul_comm, mul_zsmul, natCast_zsmul, hdiff, zsmul_zero]
      rw [hab, add_zsmul, hk2, hm0, add_zero]
    rw [hc.gcd_eq_one, Nat.cast_one, one_zsmul] at hz
    exact sub_eq_zero.mp hz
  · obtain ⟨e, he⟩ := hA y
    let k2 : ℕ := 2 ^ e
    have hc : Nat.Coprime k2 m := hcop.pow_left e
    let a : ℤ := Nat.gcdA k2 m
    let b : ℤ := Nat.gcdB k2 m
    have hab : (Nat.gcd k2 m : ℤ) = (k2 : ℤ) * a + (m : ℤ) * b := Nat.gcd_eq_gcd_ab k2 m
    refine ⟨b • y, ?_⟩
    have hk2 : ((k2 : ℤ) * a) • y = 0 := by
      rw [mul_comm, mul_zsmul, natCast_zsmul, he, zsmul_zero]
    have h1 : y = ((k2 : ℤ) * a) • y + (m : ℤ) • (b • y) := by
      rw [← mul_zsmul, ← add_zsmul, ← hab, hc.gcd_eq_one, Nat.cast_one, one_zsmul]
    rw [hk2, zero_add, natCast_zsmul] at h1
    exact h1.symm

private theorem res_comp_eqToHom_eq_res {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] (K : Subgroup G) (q : ℕ) :
    TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) q ≫
      eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) K)) =
    TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) q :=
  (congrArg (TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) q ≫ ·)
    (eqToHom_refl (continuousCohomology q (ofDiscreteModule ℤ K M)) _)).trans
    (Category.comp_id _)

private theorem corestriction_mackey_apply {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (H K : Subgroup G) (hH : IsOpen (H : Set G)) (hK : IsClosed (K : Set G)) [H.FiniteIndex]
    (q : ℕ) (zH : continuousCohomology q (ofDiscreteModule ℤ H M)) :
    let _ : Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G)) := Fintype.ofFinite _
    (TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) q).hom
      ((TauCeti.ContinuousCohomology.corestriction H M hH q).hom zH) =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        (TauCeti.ContinuousCohomology.mackeyTerm H K M hH hK (Quotient.out D) q).hom zH := by
  intro _
  let ev : (continuousCohomology q (ofDiscreteModule ℤ H M) ⟶
      continuousCohomology q (ofDiscreteModule ℤ K M)) →+
      continuousCohomology q (ofDiscreteModule ℤ K M) :=
    AddMonoidHom.mk' (fun φ ↦ φ.hom zH) (fun _ _ ↦ rfl)
  exact (congrArg ev (TauCeti.ContinuousCohomology.corestriction_mackey H K M hH hK
    Quotient.out DoubleCoset.out_eq' q)).trans (map_sum ev _ _)

private theorem map_comp_eq_map {G₀ G₁ G₂ M : Type}
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G₀ M]
    [DistribMulAction G₁ M]
    [DistribMulAction G₂ M]
    (φ₁ : G₁ →ₜ* G₀) (φ₂ : G₂ →ₜ* G₁) (ψ : G₂ →ₜ* G₀) (hφ : φ₁.comp φ₂ = ψ)
    (f₁ : TopRep.res (φ₁ : G₁ →* G₀) (ofDiscreteModule ℤ G₀ M) ⟶ ofDiscreteModule ℤ G₁ M)
    (f₂ : TopRep.res (φ₂ : G₂ →* G₁) (ofDiscreteModule ℤ G₁ M) ⟶ ofDiscreteModule ℤ G₂ M)
    (g : TopRep.res (ψ : G₂ →* G₀) (ofDiscreteModule ℤ G₀ M) ⟶ ofDiscreteModule ℤ G₂ M)
    (hfg : ∀ m : M, f₂.hom (f₁.hom m) = g.hom m) (q : ℕ) :
    _root_.ContinuousCohomology.map φ₁ f₁ q ≫ _root_.ContinuousCohomology.map φ₂ f₂ q =
      _root_.ContinuousCohomology.map ψ g q :=
  (_root_.ContinuousCohomology.map_comp φ₁ φ₂ f₁ f₂ q).symm.trans
    (map_congr_of_hom_apply hφ _ g (fun (m : M) ↦ hfg m) q)

private theorem map_comp_four_eq_map {G₀ G₁ G₂ G₃ G₄ M : Type}
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    [Group G₄] [TopologicalSpace G₄] [IsTopologicalGroup G₄]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G₀ M]
    [DistribMulAction G₁ M]
    [DistribMulAction G₂ M]
    [DistribMulAction G₃ M]
    [DistribMulAction G₄ M]
    (φ₁ : G₁ →ₜ* G₀) (φ₂ : G₂ →ₜ* G₁) (φ₃ : G₃ →ₜ* G₂) (φ₄ : G₄ →ₜ* G₃) (ψ : G₄ →ₜ* G₀)
    (hφ : ((φ₁.comp φ₂).comp φ₃).comp φ₄ = ψ)
    (f₁ : TopRep.res (φ₁ : G₁ →* G₀) (ofDiscreteModule ℤ G₀ M) ⟶ ofDiscreteModule ℤ G₁ M)
    (f₂ : TopRep.res (φ₂ : G₂ →* G₁) (ofDiscreteModule ℤ G₁ M) ⟶ ofDiscreteModule ℤ G₂ M)
    (f₃ : TopRep.res (φ₃ : G₃ →* G₂) (ofDiscreteModule ℤ G₂ M) ⟶ ofDiscreteModule ℤ G₃ M)
    (f₄ : TopRep.res (φ₄ : G₄ →* G₃) (ofDiscreteModule ℤ G₃ M) ⟶ ofDiscreteModule ℤ G₄ M)
    (g : TopRep.res (ψ : G₄ →* G₀) (ofDiscreteModule ℤ G₀ M) ⟶ ofDiscreteModule ℤ G₄ M)
    (hfg : ∀ m : M, f₄.hom (f₃.hom (f₂.hom (f₁.hom m))) = g.hom m) (q : ℕ) :
    ((_root_.ContinuousCohomology.map φ₁ f₁ q ≫ _root_.ContinuousCohomology.map φ₂ f₂ q) ≫
      _root_.ContinuousCohomology.map φ₃ f₃ q) ≫ _root_.ContinuousCohomology.map φ₄ f₄ q =
      _root_.ContinuousCohomology.map ψ g q := by
  have h12 := (_root_.ContinuousCohomology.map_comp φ₁ φ₂ f₁ f₂ q).symm
  have h123 := (congrArg (· ≫ _) h12).trans
    (_root_.ContinuousCohomology.map_comp (φ₁.comp φ₂) φ₃ _ f₃ q).symm
  have h1234 := (congrArg (· ≫ _) h123).trans
    (_root_.ContinuousCohomology.map_comp ((φ₁.comp φ₂).comp φ₃) φ₄ _ f₄ q).symm
  exact h1234.trans (map_congr_of_hom_apply hφ _ g (fun (m : M) ↦ hfg m) q)

private theorem res_comp_eqToHom_eq_map {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] (K : Subgroup G) (q : ℕ) :
    TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) q ≫
      eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) K)) =
    _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype K)
      (ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* G)
        (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)) q := by
  rw [TauCeti.ContinuousCohomology.res_def]
  have heq : eqToHom (congrArg (continuousCohomology q)
        (res_ofDiscreteModule (R := ℤ) (M := M) K)) =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.id K)
        (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) q := by
    have h1 := eqToHom_map (continuousCohomologyFunctor ℤ K q)
      (res_ofDiscreteModule (R := ℤ) (M := M) K)
    rw [continuousCohomologyFunctor_map, TauCeti.ContinuousCohomology.coeffMap_def] at h1
    exact h1.symm
  have hpair : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* G)
      (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl) =
      eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K) :=
    TopRep.hom_ext (DFunLike.ext _ _ fun (m : M) ↦ ofDiscreteModulePair_hom_apply _ _ _ m)
  have hcomp := _root_.ContinuousCohomology.map_comp
    (X := ofDiscreteModule ℤ G M)
    (Y := TopRep.res (K.subtype : K →* G) (ofDiscreteModule ℤ G M))
    (Z := ofDiscreteModule ℤ K M)
    (ContinuousMonoidHom.subgroupSubtype K) (ContinuousMonoidHom.id K)
    (𝟙 _) (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) q
  rw [heq]
  exact hcomp.symm.trans (map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (heq_of_eq hpair.symm) q)

private theorem corestriction_top_eq_res_inv {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ (⊤ : Subgroup G) M)) :
    (TauCeti.ContinuousCohomology.corestriction (⊤ : Subgroup G) M isOpen_univ q).hom x =
      (_root_.ContinuousCohomology.map
        (ContinuousMonoidHom.mk (Subgroup.topEquiv (G := G)).symm.toMonoidHom
          (continuous_id.subtype_mk _))
        (ofDiscreteModulePair ((Subgroup.topEquiv (G := G)).symm : G →* (⊤ : Subgroup G))
          (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)) q).hom x := by
  let eTop : (⊤ : Subgroup G) ≃ₜ* G :=
    { toMulEquiv := Subgroup.topEquiv
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let rTop := TauCeti.ContinuousCohomology.res (⊤ : Subgroup G) (ofDiscreteModule ℤ G M) q ≫
    eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) (⊤ : Subgroup G)))
  have hrTop_eq : rTop = _root_.ContinuousCohomology.map (eTop : (⊤ : Subgroup G) →ₜ* G)
      (ofDiscreteModulePair (eTop : (⊤ : Subgroup G) →* G) (LinearMap.id : M →ₗ[ℤ] M)
        (fun _ _ ↦ rfl)) q :=
    res_comp_eqToHom_eq_map (⊤ : Subgroup G) q
  have hbij := ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv eTop
    (LinearEquiv.refl ℤ M) (fun _ _ ↦ rfl) q
  obtain ⟨y, hy⟩ := hbij.2 x
  have hy' : rTop.hom y = x := (congrArg (fun φ ↦ φ.hom y) hrTop_eq).trans hy
  have hcor : (TauCeti.ContinuousCohomology.corestriction (⊤ : Subgroup G) M isOpen_univ q).hom
      x = y := by
    rw [← hy']
    have h1 := TauCeti.ContinuousCohomology.corestriction_res (⊤ : Subgroup G) M isOpen_univ q y
    rw [Subgroup.index_top, one_nsmul] at h1
    exact h1
  have hinv : (_root_.ContinuousCohomology.map (eTop.symm : G →ₜ* (⊤ : Subgroup G))
      (ofDiscreteModulePair (eTop.symm : G →* (⊤ : Subgroup G)) (LinearMap.id : M →ₗ[ℤ] M)
        (fun _ _ ↦ rfl)) q).hom x = y := by
    rw [← hy]
    have hcomp : (_root_.ContinuousCohomology.map (eTop : (⊤ : Subgroup G) →ₜ* G)
          (ofDiscreteModulePair (eTop : (⊤ : Subgroup G) →* G) (LinearMap.id : M →ₗ[ℤ] M)
            (fun _ _ ↦ rfl)) q) ≫
        (_root_.ContinuousCohomology.map (eTop.symm : G →ₜ* (⊤ : Subgroup G))
          (ofDiscreteModulePair (eTop.symm : G →* (⊤ : Subgroup G)) (LinearMap.id : M →ₗ[ℤ] M)
            (fun _ _ ↦ rfl)) q) = 𝟙 _ := by
      have hc := (_root_.ContinuousCohomology.map_comp
        (eTop : (⊤ : Subgroup G) →ₜ* G) (eTop.symm : G →ₜ* (⊤ : Subgroup G))
        (ofDiscreteModulePair (eTop : (⊤ : Subgroup G) →* G) (LinearMap.id : M →ₗ[ℤ] M)
          (fun _ _ ↦ rfl))
        (ofDiscreteModulePair (eTop.symm : G →* (⊤ : Subgroup G)) (LinearMap.id : M →ₗ[ℤ] M)
          (fun _ _ ↦ rfl)) q).symm
      refine hc.trans ?_
      rw [← _root_.ContinuousCohomology.map_id (G := G) (X := ofDiscreteModule ℤ G M) q]
      refine map_congr_of_hom_apply (ContinuousMonoidHom.ext fun _ ↦ rfl) _ _ (fun (m : M) ↦ ?_) q
      exact (ofDiscreteModulePair_hom_apply _ _ _ _).trans
        (ofDiscreteModulePair_hom_apply _ _ _ m)
    exact congrArg (fun φ ↦ φ.hom y) hcomp
  exact hcor.trans hinv.symm

private theorem corestriction_eq_top_eq_map {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (K : Subgroup G) (hK_open : IsOpen (K : Set G)) [K.FiniteIndex] (hK_top : K = ⊤) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ K M)) :
    (TauCeti.ContinuousCohomology.corestriction K M hK_open q).hom x =
      (_root_.ContinuousCohomology.map
        (ContinuousMonoidHom.mk
          ({ toFun := fun g ↦ ⟨g, hK_top ▸ Subgroup.mem_top g⟩
             map_one' := rfl
             map_mul' := fun _ _ ↦ rfl } : G →* K)
          (continuous_id.subtype_mk _))
        (ofDiscreteModulePair
          ({ toFun := fun g ↦ ⟨g, hK_top ▸ Subgroup.mem_top g⟩
             map_one' := rfl
             map_mul' := fun _ _ ↦ rfl } : G →* K)
          (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)) q).hom x := by
  subst hK_top
  exact corestriction_top_eq_res_inv q x

private theorem comap_isReal_of_le (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (w : InfinitePlace (q0FixedField 2 N U₂)) (hw : w.IsReal) :
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    (w.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂))).IsReal := by
  intro _
  have h1 := InfinitePlace.comap_mk (f := algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂))
    w.embedding
  rw [InfinitePlace.mk_embedding] at h1
  rw [h1, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  ext a
  change starRingEnd ℂ (w.embedding (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂) a)) =
    w.embedding (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂) a)
  exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw))
    (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂) a)

private theorem exists_realPlace_conjugator (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (w : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal}) :
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    ∃ s : U.toSubgroup, ∃ σ : TauCeti.AbsoluteGaloisGroup ℚ,
      s.1 = QuotientGroup.mk σ ∧
      (∀ x : SeparableClosure ℚ,
        q0RealPlaceLift 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂))) (σ x) =
          q0RealPlaceLift 2 N U₂ w.1 x) ∧
      s⁻¹ * q0RealConj 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2) * s =
        ⟨(q0RealConj 2 N U₂ w.1 w.2).1, hU₂ (q0RealConj 2 N U₂ w.1 w.2).2⟩ := by
  intro _
  let F := q0FixedField 2 N U
  let L := q0FixedField 2 N U₂
  let v := w.1.comap (algebraMap F L)
  have hv : v.IsReal := comap_isReal_of_le N U U₂ hU₂ w.1 w.2
  have hagree : ∀ a : F,
      q0RealPlaceLift 2 N U v a.1 = q0RealPlaceLift 2 N U₂ w.1 a.1 := fun a ↦ by
    rw [q0RealPlaceLift_apply]
    have haL : a.1 = (algebraMap F L a).1 :=
      (instAlgebraQ0FixedFieldOfLe_algebraMap_val 2 N hU₂ a).symm
    rw [haL, q0RealPlaceLift_apply]
    have hmk : InfinitePlace.mk (w.1.embedding.comp (algebraMap F L)) =
        InfinitePlace.mk v.embedding := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding]
    rcases InfinitePlace.mk_eq_iff.mp hmk with heq | hconj
    · exact (RingHom.congr_fun heq a).symm
    · have hreal := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)
      have h2 := congrArg (starRingEnd ℂ) (RingHom.congr_fun hconj a)
      change starRingEnd ℂ (starRingEnd ℂ (w.1.embedding (algebraMap F L a))) =
        starRingEnd ℂ (v.embedding a) at h2
      rw [Complex.conj_conj] at h2
      exact (h2.trans (RingHom.congr_fun hreal a)).symm
  obtain ⟨σ, hσ⟩ := exists_sepClosure_aut_of_embeddings
    (q0RealPlaceLift 2 N U v) (q0RealPlaceLift 2 N U₂ w.1)
  have hσ_fix : σ ∈ F.fixingSubgroup := fun a ↦
    (q0RealPlaceLift 2 N U v).injective ((hσ a.1).trans (hagree a).symm)
  rw [fixingSubgroup_q0FixedField] at hσ_fix
  refine ⟨⟨QuotientGroup.mk σ, hσ_fix⟩, σ, rfl, hσ, ?_⟩
  have hsep : σ⁻¹ * sepComplexConj (q0RealPlaceLift 2 N U v) * σ =
      sepComplexConj (q0RealPlaceLift 2 N U₂ w.1) := by
    refine AlgEquiv.ext fun x ↦ (q0RealPlaceLift 2 N U₂ w.1).injective ?_
    change q0RealPlaceLift 2 N U₂ w.1
        ((σ⁻¹) (sepComplexConj (q0RealPlaceLift 2 N U v) (σ x))) =
      q0RealPlaceLift 2 N U₂ w.1 (sepComplexConj (q0RealPlaceLift 2 N U₂ w.1) x)
    have hinv : σ (σ⁻¹ (sepComplexConj (q0RealPlaceLift 2 N U v) (σ x))) =
        sepComplexConj (q0RealPlaceLift 2 N U v) (σ x) :=
      AlgEquiv.apply_symm_apply σ _
    rw [← hσ, hinv, sepComplexConj_apply, hσ, sepComplexConj_apply]
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, q0RealConj_val]
  change (QuotientGroup.mk σ)⁻¹ * QuotientGroup.mk (sepComplexConj _) *
      QuotientGroup.mk σ = (q0RealConj 2 N U₂ w.1 w.2).1
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hsep,
    q0RealConj_val]

private def q0RealConjSubEquiv (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (w : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal})
    (s : U.toSubgroup)
    (hs :
      let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
        instAlgebraQ0FixedFieldOfLe 2 N hU₂
      s⁻¹ * q0RealConj 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2) * s =
        ⟨(q0RealConj 2 N U₂ w.1 w.2).1, hU₂ (q0RealConj 2 N U₂ w.1 w.2).2⟩) :
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    q0RealSubgroup 2 N U₂ w.1 w.2 ≃ₜ*
      q0RealSubgroup 2 N U
        (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
        (comap_isReal_of_le N U U₂ hU₂ w.1 w.2) :=
  let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
    instAlgebraQ0FixedFieldOfLe 2 N hU₂
  let v := w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂))
  let hv := comap_isReal_of_le N U U₂ hU₂ w.1 w.2
  have hfwd : ∀ k : q0RealSubgroup 2 N U₂ w.1 w.2,
      s * (⟨k.1.1, hU₂ k.1.2⟩ : U.toSubgroup) * s⁻¹ ∈ q0RealSubgroup 2 N U v hv := fun k ↦ by
    rcases eq_one_or_gen_q0RealSubgroup 2 N U₂ w.1 w.2 k with hk | hk
    · have hk1 : (⟨k.1.1, hU₂ k.1.2⟩ : U.toSubgroup) = 1 :=
        Subtype.ext (congrArg (fun x : q0RealSubgroup 2 N U₂ w.1 w.2 ↦ x.1.1) hk)
      rw [hk1, mul_one, mul_inv_cancel]
      exact Subgroup.one_mem _
    · have hkc : (⟨k.1.1, hU₂ k.1.2⟩ : U.toSubgroup) =
          ⟨(q0RealConj 2 N U₂ w.1 w.2).1, hU₂ (q0RealConj 2 N U₂ w.1 w.2).2⟩ :=
        Subtype.ext (congrArg (fun x : q0RealSubgroup 2 N U₂ w.1 w.2 ↦ x.1.1) hk)
      have h1 : s * (⟨k.1.1, hU₂ k.1.2⟩ : U.toSubgroup) * s⁻¹ = q0RealConj 2 N U v hv := by
        rw [hkc, ← hs, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
      rw [h1]
      exact show q0RealConj 2 N U v hv ∈ Subgroup.zpowers _ from Subgroup.mem_zpowers _
  have hbwd_mem : ∀ k : q0RealSubgroup 2 N U v hv, (s⁻¹ * k.1 * s).1 ∈ U₂.toSubgroup := fun k ↦ by
    rcases eq_one_or_gen_q0RealSubgroup 2 N U v hv k with hk | hk
    · have hk1 : k.1 = 1 := congrArg Subtype.val hk
      rw [hk1, mul_one, inv_mul_cancel]
      exact U₂.toSubgroup.one_mem
    · have hkc : k.1 = q0RealConj 2 N U v hv := congrArg Subtype.val hk
      rw [hkc, hs]
      exact (q0RealConj 2 N U₂ w.1 w.2).2
  have hbwd : ∀ k : q0RealSubgroup 2 N U v hv,
      (⟨(s⁻¹ * k.1 * s).1, hbwd_mem k⟩ : U₂.toSubgroup) ∈ q0RealSubgroup 2 N U₂ w.1 w.2 :=
    fun k ↦ by
      rcases eq_one_or_gen_q0RealSubgroup 2 N U v hv k with hk | hk
      · have hk1 : k.1 = 1 := congrArg Subtype.val hk
        have h1 : (⟨(s⁻¹ * k.1 * s).1, hbwd_mem k⟩ : U₂.toSubgroup) = 1 :=
          Subtype.ext (by change (s⁻¹ * k.1 * s).1 = 1; rw [hk1, mul_one, inv_mul_cancel]; rfl)
        rw [h1]
        exact Subgroup.one_mem _
      · have hkc : k.1 = q0RealConj 2 N U v hv := congrArg Subtype.val hk
        have h1 : (⟨(s⁻¹ * k.1 * s).1, hbwd_mem k⟩ : U₂.toSubgroup) =
            q0RealConj 2 N U₂ w.1 w.2 :=
          Subtype.ext (by change (s⁻¹ * k.1 * s).1 = (q0RealConj 2 N U₂ w.1 w.2).1; rw [hkc, hs])
        rw [h1]
        exact show q0RealConj 2 N U₂ w.1 w.2 ∈ Subgroup.zpowers _ from Subgroup.mem_zpowers _
  have _ : Finite (q0RealSubgroup 2 N U₂ w.1 w.2) := finite_q0RealSubgroup 2 N U₂ w.1 w.2
  have _ : Finite (q0RealSubgroup 2 N U v hv) := finite_q0RealSubgroup 2 N U v hv
  { toFun := fun k ↦ ⟨s * ⟨k.1.1, hU₂ k.1.2⟩ * s⁻¹, hfwd k⟩
    invFun := fun k ↦ ⟨⟨(s⁻¹ * k.1 * s).1, hbwd_mem k⟩, hbwd k⟩
    left_inv := fun k ↦ Subtype.ext <| Subtype.ext <| by
      change (s⁻¹ * (s * ⟨k.1.1, hU₂ k.1.2⟩ * s⁻¹) * s).1 = k.1.1
      have h1 : s⁻¹ * (s * (⟨k.1.1, hU₂ k.1.2⟩ : U.toSubgroup) * s⁻¹) * s =
          ⟨k.1.1, hU₂ k.1.2⟩ := by group
      rw [h1]
    right_inv := fun k ↦ Subtype.ext <| by
      change s * (⟨(s⁻¹ * k.1 * s).1, hU₂ (hbwd_mem k)⟩ : U.toSubgroup) * s⁻¹ = k.1
      have h1 : (⟨(s⁻¹ * k.1 * s).1, hU₂ (hbwd_mem k)⟩ : U.toSubgroup) = s⁻¹ * k.1 * s :=
        Subtype.ext rfl
      rw [h1]
      group
    map_mul' := fun a b ↦ Subtype.ext <| by
      change s * (⟨(a.1 * b.1).1, hU₂ (a.1 * b.1).2⟩ : U.toSubgroup) * s⁻¹ =
        (s * ⟨a.1.1, hU₂ a.1.2⟩ * s⁻¹) * (s * ⟨b.1.1, hU₂ b.1.2⟩ * s⁻¹)
      have h1 : (⟨(a.1 * b.1).1, hU₂ (a.1 * b.1).2⟩ : U.toSubgroup) =
          ⟨a.1.1, hU₂ a.1.2⟩ * ⟨b.1.1, hU₂ b.1.2⟩ := Subtype.ext rfl
      rw [h1]
      group
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

private theorem q0RealConjSubEquiv_apply_val (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (w : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal})
    (s : U.toSubgroup)
    (hs :
      let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
        instAlgebraQ0FixedFieldOfLe 2 N hU₂
      s⁻¹ * q0RealConj 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2) * s =
        ⟨(q0RealConj 2 N U₂ w.1 w.2).1, hU₂ (q0RealConj 2 N U₂ w.1 w.2).2⟩)
    (k : q0RealSubgroup 2 N U₂ w.1 w.2) :
    ((q0RealConjSubEquiv N U U₂ hU₂ w s hs k) : U.toSubgroup) =
      s * (⟨k.1.1, hU₂ k.1.2⟩ : U.toSubgroup) * s⁻¹ :=
  rfl

private def continuousCohomologyEquivOfMulEquiv {G₁ G₂ M₁ M₂ : Type}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction G₂ M₂]
    (eG : G₂ ≃ₜ* G₁) (eM : M₁ ≃ₗ[ℤ] M₂)
    (heM : ∀ (g : G₂) (m : M₁), eM (eG g • m) = g • eM m) (q : ℕ) :
    continuousCohomology q (ofDiscreteModule ℤ G₁ M₁) ≃+
      continuousCohomology q (ofDiscreteModule ℤ G₂ M₂) :=
  AddEquiv.ofBijective
    (_root_.ContinuousCohomology.map (eG : G₂ →ₜ* G₁)
      (ofDiscreteModulePair (eG : G₂ →* G₁) eM.toLinearMap heM) q).hom.toAddMonoidHom
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      eG eM heM q)

private theorem continuousCohomologyEquivOfMulEquiv_apply {G₁ G₂ M₁ M₂ : Type}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction G₂ M₂]
    (eG : G₂ ≃ₜ* G₁) (eM : M₁ ≃ₗ[ℤ] M₂)
    (heM : ∀ (g : G₂) (m : M₁), eM (eG g • m) = g • eM m) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ G₁ M₁)) :
    continuousCohomologyEquivOfMulEquiv eG eM heM q x =
      (_root_.ContinuousCohomology.map (eG : G₂ →ₜ* G₁)
        (ofDiscreteModulePair (eG : G₂ →* G₁) eM.toLinearMap heM) q).hom x :=
  rfl

private theorem res_eq_conj_abstract {G U₂ M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group U₂] [TopologicalSpace U₂] [IsTopologicalGroup U₂]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    [DistribMulAction U₂ M]
    (inclU₂ : U₂ →ₜ* G) (hsmul : ∀ (g : U₂) (m : M), g • m = inclU₂ g • m)
    (Kv : Subgroup G) (Kw : Subgroup U₂) (s : G) (eSub : Kw ≃ₜ* Kv)
    (heSub : ∀ k : Kw, (eSub k : G) = s * inclU₂ k.1 * s⁻¹)
    (heM : ∀ (k : Kw) (m : M),
      (DistribMulAction.toLinearEquiv ℤ M s⁻¹) ((eSub k) • m) =
        k • (DistribMulAction.toLinearEquiv ℤ M s⁻¹) m)
    (q : ℕ) (x : continuousCohomology q (ofDiscreteModule ℤ G M)) :
    (TauCeti.ContinuousCohomology.res Kw (ofDiscreteModule ℤ U₂ M) q).hom
      ((_root_.ContinuousCohomology.map inclU₂
        (ofDiscreteModulePair (inclU₂ : U₂ →* G) (LinearMap.id : M →ₗ[ℤ] M)
          (fun g m ↦ (hsmul g m).symm)) q).hom x) =
    continuousCohomologyEquivOfMulEquiv eSub (DistribMulAction.toLinearEquiv ℤ M s⁻¹) heM q
      ((TauCeti.ContinuousCohomology.res Kv (ofDiscreteModule ℤ G M) q).hom x) := by
  let φKw : Kw →ₜ* G := inclU₂.comp (ContinuousMonoidHom.subgroupSubtype Kw)
  let fKw := ofDiscreteModulePair (φKw : Kw →* G) (LinearMap.id : M →ₗ[ℤ] M)
    (fun k m ↦ (hsmul k.1 m).symm)
  let f_inclU₂ := ofDiscreteModulePair (inclU₂ : U₂ →* G) (LinearMap.id : M →ₗ[ℤ] M)
    (fun g m ↦ (hsmul g m).symm)
  let f_Kw := ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype Kw : Kw →* U₂)
    (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)
  let f_Kv := ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype Kv : Kv →* G)
    (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)
  let f_conj := ofDiscreteModulePair (eSub : Kw →* Kv)
    (DistribMulAction.toLinearEquiv ℤ M s⁻¹).toLinearMap heM
  obtain ⟨c, B, hc, hB, hinner⟩ := exists_map_eq_id_conj_smul (G := G) M s⁻¹ q
  have hres_Kw : TauCeti.ContinuousCohomology.res Kw (ofDiscreteModule ℤ U₂ M) q =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype Kw) f_Kw q :=
    (res_comp_eqToHom_eq_res Kw q).symm.trans (res_comp_eqToHom_eq_map Kw q)
  have hres_Kv : TauCeti.ContinuousCohomology.res Kv (ofDiscreteModule ℤ G M) q =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype Kv) f_Kv q :=
    (res_comp_eqToHom_eq_res Kv q).symm.trans (res_comp_eqToHom_eq_map Kv q)
  have hLHS : (TauCeti.ContinuousCohomology.res Kw (ofDiscreteModule ℤ U₂ M) q).hom
      ((_root_.ContinuousCohomology.map inclU₂ f_inclU₂ q).hom x) =
      (_root_.ContinuousCohomology.map φKw fKw q).hom x := by
    rw [hres_Kw]
    have hcomp := map_comp_eq_map inclU₂ (ContinuousMonoidHom.subgroupSubtype Kw) φKw
      (ContinuousMonoidHom.ext fun _ ↦ rfl) f_inclU₂ f_Kw fKw (fun (m : M) ↦ by
        have hm1 : f_inclU₂.hom m = m := ofDiscreteModulePair_hom_apply _ _ _ m
        have hm2 : f_Kw.hom (f_inclU₂.hom m) = m :=
          (ofDiscreteModulePair_hom_apply _ _ _ _).trans hm1
        have hm3 : fKw.hom m = m := ofDiscreteModulePair_hom_apply _ _ _ m
        exact hm2.trans hm3.symm) q
    exact congrArg (fun φ ↦ φ.hom x) hcomp
  have hRHS : continuousCohomologyEquivOfMulEquiv eSub
      (DistribMulAction.toLinearEquiv ℤ M s⁻¹) heM q
      ((TauCeti.ContinuousCohomology.res Kv (ofDiscreteModule ℤ G M) q).hom x) =
      (_root_.ContinuousCohomology.map φKw fKw q).hom x := by
    have hx : (TauCeti.ContinuousCohomology.res Kv (ofDiscreteModule ℤ G M) q).hom x =
        (_root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype Kv) f_Kv q).hom x :=
      congrArg (fun φ ↦ φ.hom x) hres_Kv
    refine (congrArg (continuousCohomologyEquivOfMulEquiv eSub
      (DistribMulAction.toLinearEquiv ℤ M s⁻¹) heM q) hx).trans ?_
    rw [continuousCohomologyEquivOfMulEquiv_apply]
    let φL : Kw →ₜ* G := (ContinuousMonoidHom.subgroupSubtype Kv).comp (eSub : Kw →ₜ* Kv)
    have hφL : φL = c.comp φKw := ContinuousMonoidHom.ext fun k ↦ by
      change (eSub k : G) = c (inclU₂ k.1)
      rw [heSub k, hc]
      group
    let fL := ofDiscreteModulePair (φL : Kw →* G)
      (DistribMulAction.toLinearEquiv ℤ M s⁻¹).toLinearMap (fun k m ↦ by
        change s⁻¹ • ((eSub k : G) • m) = k • (s⁻¹ • m)
        exact heM k m)
    have h1 := map_comp_eq_map (ContinuousMonoidHom.subgroupSubtype Kv) (eSub : Kw →ₜ* Kv) φL rfl
      f_Kv f_conj fL (fun (m : M) ↦ by
        let m1 : M := f_Kv.hom m
        have hm1 : m1 = m := ofDiscreteModulePair_hom_apply _ _ _ m
        have hm2 : (f_conj.hom m1 : M) = s⁻¹ • m :=
          (ofDiscreteModulePair_hom_apply _ _ _ m1).trans (congrArg (s⁻¹ • ·) hm1)
        have hm3 : (fL.hom m : M) = s⁻¹ • m := ofDiscreteModulePair_hom_apply _ _ _ m
        exact hm2.trans hm3.symm) q
    have h2 := map_comp_eq_map c φKw φL hφL.symm B fKw fL (fun (m : M) ↦ by
        have hm2 : fKw.hom (B.hom m) = s⁻¹ • m :=
          (ofDiscreteModulePair_hom_apply _ _ _ _).trans (hB m)
        have hm3 : fL.hom m = s⁻¹ • m := ofDiscreteModulePair_hom_apply _ _ _ m
        exact hm2.trans hm3.symm) q
    have h3 : _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype Kv) f_Kv q ≫
        _root_.ContinuousCohomology.map (eSub : Kw →ₜ* Kv) f_conj q =
        _root_.ContinuousCohomology.map φKw fKw q := by
      rw [h1, ← h2, hinner, Category.id_comp]
    exact congrArg (fun φ ↦ φ.hom x) h3
  exact hLHS.trans hRHS.symm

private theorem conj_mackeyTerm_eq_res_abstract {G U₂ M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    [Group U₂] [TopologicalSpace U₂] [IsTopologicalGroup U₂]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [DistribMulAction U₂ M]
    (H : Subgroup G) (hH_open : IsOpen (H : Set G)) [H.FiniteIndex]
    (eHU₂ : H ≃ₜ* U₂) (hsmul : ∀ (h : H) (m : M), eHU₂ h • m = h.1 • m)
    (Kv : Subgroup G) (hKv_closed : IsClosed (Kv : Set G))
    (Kw : Subgroup U₂) (s : G) (eSub : Kw ≃ₜ* Kv)
    (hMs_top : (mackeySubgroup s H Kv).subgroupOf Kv = ⊤)
    (heSub : ∀ k : Kw, (eSub k : G) = s * (eHU₂.symm k.1).1 * s⁻¹)
    (heM : ∀ (k : Kw) (m : M),
      (DistribMulAction.toLinearEquiv ℤ M s⁻¹) ((eSub k) • m) =
        k • (DistribMulAction.toLinearEquiv ℤ M s⁻¹) m)
    (q : ℕ) (z : continuousCohomology q (ofDiscreteModule ℤ U₂ M)) :
    continuousCohomologyEquivOfMulEquiv eSub (DistribMulAction.toLinearEquiv ℤ M s⁻¹) heM q
      ((TauCeti.ContinuousCohomology.mackeyTerm H Kv M hH_open hKv_closed s q).hom
        ((_root_.ContinuousCohomology.map (eHU₂ : H →ₜ* U₂)
          (ofDiscreteModulePair (eHU₂ : H →* U₂) (LinearMap.id : M →ₗ[ℤ] M) hsmul) q).hom z)) =
    (TauCeti.ContinuousCohomology.res Kw (ofDiscreteModule ℤ U₂ M) q).hom z := by
  have _ : CompactSpace Kv := isCompact_iff_compactSpace.mp hKv_closed.isCompact
  have _ : TotallyDisconnectedSpace Kv := Subtype.totallyDisconnectedSpace
  let Ms : Subgroup Kv := (mackeySubgroup s H Kv).subgroupOf Kv
  have hMs_top' : Ms = ⊤ := hMs_top
  have hMs_open : IsOpen (Ms : Set Kv) := H.isOpen_mackeySubgroup_subgroupOf Kv hH_open s
  let φ1 : H →ₜ* U₂ := eHU₂
  let f1 := ofDiscreteModulePair (φ1 : H →* U₂) (LinearMap.id : M →ₗ[ℤ] M) hsmul
  let φ2 : Ms →ₜ* H := H.continuousMackeyToH Kv s
  let f2 := ofDiscreteModulePair (φ2 : Ms →* H)
    (DistribSMul.toAddMonoidHom M s).toIntLinearMap
    (smul_continuousMackeyToH_smul G M H Kv s)
  let φ3 : Kv →ₜ* Ms :=
    ContinuousMonoidHom.mk
      ({ toFun := fun g ↦ ⟨g, hMs_top' ▸ Subgroup.mem_top g⟩
         map_one' := rfl
         map_mul' := fun _ _ ↦ rfl } : Kv →* Ms)
      (continuous_id.subtype_mk _)
  let f3 := ofDiscreteModulePair (φ3 : Kv →* Ms) (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)
  let φ4 : Kw →ₜ* Kv := eSub
  let f4 := ofDiscreteModulePair (φ4 : Kw →* Kv)
    (DistribMulAction.toLinearEquiv ℤ M s⁻¹).toLinearMap heM
  let φKw : Kw →ₜ* U₂ := ContinuousMonoidHom.subgroupSubtype Kw
  let fKw := ofDiscreteModulePair (φKw : Kw →* U₂) (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)
  have hres_Kw : TauCeti.ContinuousCohomology.res Kw (ofDiscreteModule ℤ U₂ M) q =
      _root_.ContinuousCohomology.map φKw fKw q :=
    (res_comp_eqToHom_eq_res Kw q).symm.trans (res_comp_eqToHom_eq_map Kw q)
  rw [continuousCohomologyEquivOfMulEquiv_apply, TauCeti.ContinuousCohomology.mackeyTerm_def,
    hres_Kw]
  change (_root_.ContinuousCohomology.map φ4 f4 q).hom
    ((TauCeti.ContinuousCohomology.corestriction Ms M hMs_open q).hom
      ((_root_.ContinuousCohomology.map φ2 f2 q).hom
        ((_root_.ContinuousCohomology.map φ1 f1 q).hom z))) = _
  rw [corestriction_eq_top_eq_map Ms hMs_open hMs_top' q]
  have hfinal := map_comp_four_eq_map φ1 φ2 φ3 φ4 φKw
    (ContinuousMonoidHom.ext fun k ↦ by
      apply eHU₂.symm.injective
      apply Subtype.ext
      change (eHU₂.symm (eHU₂ (φ2 (φ3 (eSub k))))).1 = (eHU₂.symm k.1).1
      rw [eHU₂.symm_apply_apply]
      dsimp only [φ2]
      rw [Subgroup.continuousMackeyToH_apply, coe_mackeyToH_apply]
      change s⁻¹ * (eSub k : G) * s = (eHU₂.symm k.1).1
      rw [heSub k]
      group)
    f1 f2 f3 f4 fKw (fun (m : M) ↦ by
      let m1 : M := f1.hom m
      have hm1 : m1 = m := ofDiscreteModulePair_hom_apply _ _ _ m
      let m2 : M := f2.hom m1
      have hm2 : m2 = s • m :=
        (ofDiscreteModulePair_hom_apply _ _ _ m1).trans (congrArg (s • ·) hm1)
      let m3 : M := f3.hom m2
      have hm3 : m3 = s • m := (ofDiscreteModulePair_hom_apply _ _ _ m2).trans hm2
      let m4 : M := f4.hom m3
      have hm4 : m4 = m :=
        (ofDiscreteModulePair_hom_apply _ _ _ m3).trans
          ((congrArg (s⁻¹ • ·) hm3).trans (inv_smul_smul s m))
      have hm5 : (fKw.hom m : M) = m := ofDiscreteModulePair_hom_apply _ _ _ m
      exact hm4.trans hm5.symm) q
  exact congrArg (fun φ ↦ φ.hom z) hfinal

private def q0RealConjCohomEquiv (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M]
    [DistribMulAction U₂.toSubgroup M]
    (hsmul : ∀ (g : U₂.toSubgroup) (m : M), g • m = (⟨g.1, hU₂ g.2⟩ : U.toSubgroup) • m)
    (w : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal})
    (s : U.toSubgroup)
    (hs :
      let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
        instAlgebraQ0FixedFieldOfLe 2 N hU₂
      s⁻¹ * q0RealConj 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2) * s =
        ⟨(q0RealConj 2 N U₂ w.1 w.2).1, hU₂ (q0RealConj 2 N U₂ w.1 w.2).2⟩)
    (q : ℕ) :
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    continuousCohomology q
      (ofDiscreteModule ℤ
        (q0RealSubgroup 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2)) M) ≃+
    continuousCohomology q (ofDiscreteModule ℤ (q0RealSubgroup 2 N U₂ w.1 w.2) M) :=
  let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
    instAlgebraQ0FixedFieldOfLe 2 N hU₂
  let eSub := q0RealConjSubEquiv N U U₂ hU₂ w s hs
  let eM : M ≃ₗ[ℤ] M := DistribMulAction.toLinearEquiv ℤ M s⁻¹
  have heM : ∀ (k : q0RealSubgroup 2 N U₂ w.1 w.2) (m : M),
      eM ((eSub k) • m) = k • eM m := fun k m ↦ by
    change s⁻¹ • ((eSub k : U.toSubgroup) • m) = k.1 • (s⁻¹ • m)
    rw [q0RealConjSubEquiv_apply_val, hsmul k.1 (s⁻¹ • m), smul_smul, smul_smul]
    congr 1
    group
  continuousCohomologyEquivOfMulEquiv eSub eM heM q

private theorem q0RealLocMap_eq_res_hom (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup M))
    (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}) :
    q0RealLocMap 2 N U M q x v =
      (TauCeti.ContinuousCohomology.res (q0RealSubgroup 2 N U v.1 v.2)
        (ofDiscreteModule ℤ U.toSubgroup M) q).hom x :=
  (q0RealLocMap_apply 2 N U M q x v).trans
    (congrArg (fun φ ↦ φ.hom x)
      (res_comp_eqToHom_eq_res (G := U.toSubgroup) (M := M) (q0RealSubgroup 2 N U v.1 v.2) q))

private theorem q0RealLocMap_res_eq_conj (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M]
    [DistribMulAction U₂.toSubgroup M]
    (hsmul : ∀ (g : U₂.toSubgroup) (m : M), g • m = (⟨g.1, hU₂ g.2⟩ : U.toSubgroup) • m)
    (w : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal})
    (s : U.toSubgroup)
    (hs :
      let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
        instAlgebraQ0FixedFieldOfLe 2 N hU₂
      s⁻¹ * q0RealConj 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2) * s =
        ⟨(q0RealConj 2 N U₂ w.1 w.2).1, hU₂ (q0RealConj 2 N U₂ w.1 w.2).2⟩)
    (q : ℕ) (x : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup M)) :
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    let inclU₂ : U₂.toSubgroup →ₜ* U.toSubgroup :=
      ContinuousMonoidHom.mk
        ({ toFun := fun g ↦ ⟨g.1, hU₂ g.2⟩
           map_one' := rfl
           map_mul' := fun _ _ ↦ rfl } : U₂.toSubgroup →* U.toSubgroup)
        (continuous_subtype_val.subtype_mk _)
    let resU₂ : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup M) ⟶
        continuousCohomology q (ofDiscreteModule ℤ U₂.toSubgroup M) :=
      _root_.ContinuousCohomology.map inclU₂
        (ofDiscreteModulePair (inclU₂ : U₂.toSubgroup →* U.toSubgroup)
          (LinearMap.id : M →ₗ[ℤ] M) (fun g m ↦ (hsmul g m).symm)) q
    q0RealLocMap 2 N U₂ M q (resU₂.hom x) w =
      q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w s hs q
        (q0RealLocMap 2 N U M q x
          ⟨w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)),
            comap_isReal_of_le N U U₂ hU₂ w.1 w.2⟩) := by
  intro _ inclU₂ resU₂
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  let v := w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂))
  have hv := comap_isReal_of_le N U U₂ hU₂ w.1 w.2
  have heM : ∀ (k : q0RealSubgroup 2 N U₂ w.1 w.2) (m : M),
      (DistribMulAction.toLinearEquiv ℤ M s⁻¹)
        ((q0RealConjSubEquiv N U U₂ hU₂ w s hs k) • m) =
      k • (DistribMulAction.toLinearEquiv ℤ M s⁻¹) m := fun k m ↦ by
    change s⁻¹ • ((q0RealConjSubEquiv N U U₂ hU₂ w s hs k : U.toSubgroup) • m) = k.1 • (s⁻¹ • m)
    rw [q0RealConjSubEquiv_apply_val, hsmul k.1 (s⁻¹ • m), smul_smul, smul_smul]
    congr 1
    group
  have h1 := q0RealLocMap_eq_res_hom N U₂ M q (resU₂.hom x) w
  have h2 := res_eq_conj_abstract inclU₂ hsmul (q0RealSubgroup 2 N U v hv)
    (q0RealSubgroup 2 N U₂ w.1 w.2) s (q0RealConjSubEquiv N U U₂ hU₂ w s hs)
    (fun k ↦ q0RealConjSubEquiv_apply_val N U U₂ hU₂ w s hs k) heM q x
  have h3 : q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w s hs q
      ((TauCeti.ContinuousCohomology.res (q0RealSubgroup 2 N U v hv)
        (ofDiscreteModule ℤ U.toSubgroup M) q).hom x) =
      q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w s hs q
        (q0RealLocMap 2 N U M q x ⟨v, hv⟩) :=
    congrArg (q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w s hs q)
      (q0RealLocMap_eq_res_hom N U M q x ⟨v, hv⟩).symm
  exact (h1.trans h2).trans h3

private theorem odd_card_fixed_doubleCosets {G : Type} [Group G] (H K : Subgroup G)
    [Finite (G ⧸ H)] (hodd : ¬ 2 ∣ H.index)
    (c : G) (hc2 : c * c = 1) (hK : ∀ k : K, k = 1 ∨ k.1 = c)
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    [DecidablePred fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
      (Quotient.out D)⁻¹ * c * (Quotient.out D) ∈ H] :
    ¬ 2 ∣ (Finset.univ.filter fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
      (Quotient.out D)⁻¹ * c * (Quotient.out D) ∈ H).card := by
  classical
  let Q := G ⧸ H
  let _ : Fintype Q := Fintype.ofFinite Q
  let Dfix := Finset.univ.filter fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
    (Quotient.out D)⁻¹ * c * (Quotient.out D) ∈ H
  let Qfix := Finset.univ.filter fun q : Q ↦ c • q = q
  let Qmov := Finset.univ.filter fun q : Q ↦ c • q ≠ q
  have hpart : Fintype.card Q = Qfix.card + Qmov.card := by
    rw [Fintype.card, ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun q : Q ↦ c • q = q)]
  have hmov_even : 2 ∣ Qmov.card := by
    let ι := Fintype.equivFin Q
    let Qlo := Qmov.filter fun q ↦ ι q < ι (c • q)
    let Qhi := Qmov.filter fun q ↦ ¬ (ι q < ι (c • q))
    have hcard_split : Qmov.card = Qlo.card + Qhi.card :=
      (Finset.card_filter_add_card_filter_not (s := Qmov) _).symm
    have hlo_hi : Qlo.card = Qhi.card := by
      refine Finset.card_bij (fun q _ ↦ c • q) ?_ ?_ ?_
      · intro q hq
        simp only [Qlo, Qhi, Qmov, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨fun h ↦ hq.1 (by rw [smul_smul, hc2, one_smul] at h; exact h.symm), ?_⟩
        rw [smul_smul, hc2, one_smul]
        exact not_lt.mpr (le_of_lt hq.2)
      · intro a _ b _ hab
        have h1 := congrArg (c • ·) hab
        rwa [smul_smul, smul_smul, hc2, one_smul, one_smul] at h1
      · intro q hq
        simp only [Qlo, Qhi, Qmov, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨c • q, ⟨fun h ↦ hq.1 (by rw [smul_smul, hc2, one_smul] at h; exact h.symm), ?_⟩, ?_⟩
        · rw [smul_smul, hc2, one_smul]
          rcases lt_trichotomy (ι (c • q)) (ι q) with hlt | heq | hgt
          · exact hlt
          · exact absurd (ι.injective heq) hq.1
          · exact absurd hgt hq.2
        · rw [smul_smul, hc2, one_smul]
    rw [hcard_split, hlo_hi, ← two_mul]
    exact dvd_mul_right 2 _
  have hQfix_eq : Qfix.card = Dfix.card := by
    refine Finset.card_bij (fun q _ ↦ DoubleCoset.mk K H q.out)
      ?_ ?_ ?_
    · intro q hq
      simp only [Qfix, Dfix, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hq_fix : q.out⁻¹ * c * q.out ∈ H := by
        have h1 : (QuotientGroup.mk (c * q.out) : Q) = QuotientGroup.mk q.out := by
          have h2 : c • (QuotientGroup.mk q.out : Q) = QuotientGroup.mk q.out := by
            rwa [QuotientGroup.out_eq']
          exact h2
        rw [QuotientGroup.eq] at h1
        have hinv : ((c * q.out)⁻¹ * q.out)⁻¹ ∈ H := H.inv_mem h1
        have hsimp : ((c * q.out)⁻¹ * q.out)⁻¹ = q.out⁻¹ * c * q.out := by group
        rwa [← hsimp]
      have hmk : DoubleCoset.mk K H (Quotient.out (DoubleCoset.mk K H q.out)) =
          DoubleCoset.mk K H q.out := DoubleCoset.out_eq' _
      obtain ⟨k, hk, h, hh, hkh⟩ := DoubleCoset.eq.mp hmk.symm
      have hck : k⁻¹ * c * k = c := by
        rcases hK ⟨k, hk⟩ with h1 | hkc
        · have hk1 : k = 1 := congrArg Subtype.val h1
          rw [hk1]
          group
        · change k = c at hkc
          rw [hkc]
          have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
          rw [hc_inv, hc2, one_mul]
      rw [hkh]
      have heq : (k * q.out * h)⁻¹ * c * (k * q.out * h) =
          h⁻¹ * (q.out⁻¹ * (k⁻¹ * c * k) * q.out) * h := by group
      rw [heq, hck]
      exact H.mul_mem (H.mul_mem (H.inv_mem hh) hq_fix) hh
    · intro a ha b hb hab
      simp only [Qfix, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨k, hk, h, hh, hkh⟩ := DoubleCoset.eq.mp hab.symm
      have ha_eq : (QuotientGroup.mk (k * b.out) : Q) = b := by
        rcases hK ⟨k, hk⟩ with h1 | hkc
        · have hk1 : k = 1 := congrArg Subtype.val h1
          rw [hk1, one_mul, QuotientGroup.out_eq']
        · change k = c at hkc
          rw [hkc]
          change c • (QuotientGroup.mk b.out : Q) = b
          rwa [QuotientGroup.out_eq']
      rw [← QuotientGroup.out_eq' a, hkh]
      have hmul : (QuotientGroup.mk (k * b.out * h) : Q) = QuotientGroup.mk (k * b.out) := by
        rw [QuotientGroup.eq]
        have : (k * b.out * h)⁻¹ * (k * b.out) = h⁻¹ := by group
        rw [this]
        exact H.inv_mem hh
      exact hmul.trans ha_eq
    · intro D hD
      simp only [Qfix, Dfix, Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
      let s := Quotient.out D
      let q : Q := QuotientGroup.mk s
      refine ⟨q, ?_, ?_⟩
      · change (QuotientGroup.mk (c * s) : Q) = QuotientGroup.mk s
        rw [QuotientGroup.eq]
        have hinv : (c * s)⁻¹ * s = (s⁻¹ * c * s)⁻¹ := by group
        rw [hinv]
        exact H.inv_mem hD
      · have hq : ∃ h ∈ H, q.out = s * h := by
          have h1 : (QuotientGroup.mk q.out : Q) = QuotientGroup.mk s :=
            QuotientGroup.out_eq' q
          rw [QuotientGroup.eq] at h1
          exact ⟨s⁻¹ * q.out, by
            have h2 := H.inv_mem h1
            have : (q.out⁻¹ * s)⁻¹ = s⁻¹ * q.out := by group
            rwa [← this], by group⟩
        rcases hq with ⟨h, hh, hqh⟩
        rw [hqh]
        have hmk : DoubleCoset.mk K H s = DoubleCoset.mk K H (s * h) :=
          DoubleCoset.eq.mpr ⟨1, K.one_mem, h, hh, by group⟩
        exact hmk.symm.trans (DoubleCoset.out_eq' D)
  intro hdvd
  have hQ_even : 2 ∣ Fintype.card Q := by
    rw [hpart, hQfix_eq]
    exact dvd_add hdvd hmov_even
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hQ_even
  exact hodd hQ_even

private theorem exists_realPlace_of_fixed_doubleCoset (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (sW : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal} → U.toSubgroup)
    (σW : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal} → TauCeti.AbsoluteGaloisGroup ℚ)
    (hsW_eq : ∀ w, (sW w).1 = QuotientGroup.mk (σW w))
    (hσW_apply :
      let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
        instAlgebraQ0FixedFieldOfLe 2 N hU₂
      ∀ w (x : SeparableClosure ℚ),
        q0RealPlaceLift 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂))) (σW w x) =
          q0RealPlaceLift 2 N U₂ w.1 x)
    (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal})
    (D : DoubleCoset.Quotient (q0RealSubgroup 2 N U v.1 v.2 : Set U.toSubgroup)
      (U₂.toSubgroup.subgroupOf U.toSubgroup : Set U.toSubgroup))
    (hD : (Quotient.out D)⁻¹ * q0RealConj 2 N U v.1 v.2 * (Quotient.out D) ∈
      U₂.toSubgroup.subgroupOf U.toSubgroup) :
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    ∃ w : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal},
      w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)) = v.1 ∧
      DoubleCoset.mk (q0RealSubgroup 2 N U v.1 v.2)
        (U₂.toSubgroup.subgroupOf U.toSubgroup) (sW w) = D := by
  intro _
  let F := q0FixedField 2 N U
  let L := q0FixedField 2 N U₂
  let Kv := q0RealSubgroup 2 N U v.1 v.2
  let H : Subgroup U.toSubgroup := U₂.toSubgroup.subgroupOf U.toSubgroup
  let s := Quotient.out D
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective s.1
  let ι_s : L →+* ℂ := ((q0RealPlaceLift 2 N U v.1).comp σ.toRingHom).comp L.val.toRingHom
  let w0 : InfinitePlace L := InfinitePlace.mk ι_s
  have hw0_real : w0.IsReal := by
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext a
    change starRingEnd ℂ (q0RealPlaceLift 2 N U v.1 (σ a.1)) =
      q0RealPlaceLift 2 N U v.1 (σ a.1)
    rw [← Complex.star_def, ← sepComplexConj_apply]
    have hfix : σ⁻¹ * sepComplexConj (q0RealPlaceLift 2 N U v.1) * σ ∈ L.fixingSubgroup := by
      rw [fixingSubgroup_q0FixedField]
      have hmem : s⁻¹ * q0RealConj 2 N U v.1 v.2 * s ∈ H := hD
      change QuotientGroup.mk (σ⁻¹ * sepComplexConj (q0RealPlaceLift 2 N U v.1) * σ) ∈
        U₂.toSubgroup
      have heq : QuotientGroup.mk (σ⁻¹ * sepComplexConj (q0RealPlaceLift 2 N U v.1) * σ) =
          (s⁻¹ * q0RealConj 2 N U v.1 v.2 * s).1 := by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, q0RealConj_val, ← hσ,
          QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [heq]
      exact hmem
    have ha_eq : (σ⁻¹ * sepComplexConj (q0RealPlaceLift 2 N U v.1) * σ) a.1 = a.1 := hfix a
    have ha2 : sepComplexConj (q0RealPlaceLift 2 N U v.1) (σ a.1) = σ a.1 := by
      have := congrArg σ ha_eq
      simpa using this
    exact congrArg (q0RealPlaceLift 2 N U v.1) ha2
  have hw0_comap : w0.comap (algebraMap F L) = v.1 := by
    rw [InfinitePlace.comap_mk]
    have hcomp : ι_s.comp (algebraMap F L) = v.1.embedding := RingHom.ext fun a ↦ by
      change q0RealPlaceLift 2 N U v.1 (σ (algebraMap F L a).1) = v.1.embedding a
      rw [instAlgebraQ0FixedFieldOfLe_algebraMap_val 2 N hU₂ a]
      have hσF : σ ∈ F.fixingSubgroup := by
        rw [fixingSubgroup_q0FixedField]
        change QuotientGroup.mk σ ∈ U.toSubgroup
        rw [hσ]
        exact s.2
      have hfixa : σ a.1 = a.1 := hσF a
      rw [hfixa, q0RealPlaceLift_apply]
    rw [hcomp, InfinitePlace.mk_embedding]
  refine ⟨⟨w0, hw0_real⟩, hw0_comap, ?_⟩
  have hmk_w : InfinitePlace.mk ((q0RealPlaceLift 2 N U v.1).comp
      ((σW ⟨w0, hw0_real⟩).toRingHom.comp L.val.toRingHom)) = InfinitePlace.mk ι_s := by
    have heq1 : (q0RealPlaceLift 2 N U v.1).comp
        ((σW ⟨w0, hw0_real⟩).toRingHom.comp L.val.toRingHom) = w0.embedding := by
      ext a
      change q0RealPlaceLift 2 N U v.1 (σW ⟨w0, hw0_real⟩ a.1) = w0.embedding a
      have h1 := hσW_apply ⟨w0, hw0_real⟩ a.1
      have h2 : q0RealPlaceLift 2 N U (w0.comap (algebraMap F L)) =
          q0RealPlaceLift 2 N U v.1 := congrArg (q0RealPlaceLift 2 N U) hw0_comap
      rw [h2] at h1
      exact h1.trans (q0RealPlaceLift_apply 2 N U₂ w0 a)
    rw [heq1, InfinitePlace.mk_embedding]
  rcases InfinitePlace.mk_eq_iff.mp hmk_w with h1 | h2
  · have hrel : σ⁻¹ * σW ⟨w0, hw0_real⟩ ∈ L.fixingSubgroup := fun a ↦ by
      have ha := RingHom.congr_fun h1 a
      change q0RealPlaceLift 2 N U v.1 (σW ⟨w0, hw0_real⟩ a.1) =
        q0RealPlaceLift 2 N U v.1 (σ a.1) at ha
      have ha' := (q0RealPlaceLift 2 N U v.1).injective ha
      change σ.symm (σW ⟨w0, hw0_real⟩ a.1) = a.1
      exact (congrArg σ.symm ha').trans (AlgEquiv.symm_apply_apply σ a.1)
    rw [fixingSubgroup_q0FixedField] at hrel
    have hs_mem : s⁻¹ * sW ⟨w0, hw0_real⟩ ∈ H := by
      change (s⁻¹ * sW ⟨w0, hw0_real⟩).1 ∈ U₂.toSubgroup
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hσ, hsW_eq ⟨w0, hw0_real⟩,
        ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      exact hrel
    have hmk : DoubleCoset.mk Kv H s = DoubleCoset.mk Kv H (sW ⟨w0, hw0_real⟩) :=
      DoubleCoset.eq.mpr ⟨1, Kv.one_mem, s⁻¹ * sW ⟨w0, hw0_real⟩, hs_mem, by group⟩
    exact hmk.symm.trans (DoubleCoset.out_eq' D)
  · have hrel : σ⁻¹ * sepComplexConj (q0RealPlaceLift 2 N U v.1) * σW ⟨w0, hw0_real⟩ ∈
        L.fixingSubgroup := fun a ↦ by
      have ha := RingHom.congr_fun h2 a
      change starRingEnd ℂ (q0RealPlaceLift 2 N U v.1 (σW ⟨w0, hw0_real⟩ a.1)) =
        q0RealPlaceLift 2 N U v.1 (σ a.1) at ha
      rw [← Complex.star_def, ← sepComplexConj_apply] at ha
      have ha' := (q0RealPlaceLift 2 N U v.1).injective ha
      change σ.symm (sepComplexConj (q0RealPlaceLift 2 N U v.1) (σW ⟨w0, hw0_real⟩ a.1)) = a.1
      exact (congrArg σ.symm ha').trans (AlgEquiv.symm_apply_apply σ a.1)
    rw [fixingSubgroup_q0FixedField] at hrel
    have hs_mem : (q0RealConj 2 N U v.1 v.2 * s)⁻¹ * sW ⟨w0, hw0_real⟩ ∈ H := by
      have hconj_eq : (q0RealConj 2 N U v.1 v.2 * s)⁻¹ * sW ⟨w0, hw0_real⟩ =
          s⁻¹ * q0RealConj 2 N U v.1 v.2 * sW ⟨w0, hw0_real⟩ := by
        have hc_inv : (q0RealConj 2 N U v.1 v.2)⁻¹ = q0RealConj 2 N U v.1 v.2 :=
          inv_eq_of_mul_eq_one_right (q0RealConj_mul_self 2 N U v.1 v.2)
        rw [mul_inv_rev, hc_inv, mul_assoc]
      rw [hconj_eq]
      change (s⁻¹ * q0RealConj 2 N U v.1 v.2 * sW ⟨w0, hw0_real⟩).1 ∈ U₂.toSubgroup
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hσ, q0RealConj_val,
        hsW_eq ⟨w0, hw0_real⟩, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul]
      exact hrel
    have hmk : DoubleCoset.mk Kv H s = DoubleCoset.mk Kv H (sW ⟨w0, hw0_real⟩) :=
      DoubleCoset.eq.mpr ⟨q0RealConj 2 N U v.1 v.2,
        show q0RealConj 2 N U v.1 v.2 ∈ Subgroup.zpowers _ from Subgroup.mem_zpowers _,
        (q0RealConj 2 N U v.1 v.2 * s)⁻¹ * sW ⟨w0, hw0_real⟩, hs_mem, by group⟩
    exact hmk.symm.trans (DoubleCoset.out_eq' D)

private theorem mackeyTerm_free_doubleCoset_eq_zero (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M]
    (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal})
    (s : U.toSubgroup)
    (hfree : ¬ (s⁻¹ * q0RealConj 2 N U v.1 v.2 * s ∈ U₂.toSubgroup.subgroupOf U.toSubgroup))
    (n : ℕ)
    (hH_open : IsOpen ((U₂.toSubgroup.subgroupOf U.toSubgroup : Subgroup U.toSubgroup) :
      Set U.toSubgroup))
    [(U₂.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex]
    (zH : continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (U₂.toSubgroup.subgroupOf U.toSubgroup) M)) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    (TauCeti.ContinuousCohomology.mackeyTerm
      (U₂.toSubgroup.subgroupOf U.toSubgroup) (q0RealSubgroup 2 N U v.1 v.2) M
      hH_open (isClosed_q0RealSubgroup 2 N U v.1 v.2) s (n + 1)).hom zH = 0 := by
  intro _ _
  let H : Subgroup U.toSubgroup := U₂.toSubgroup.subgroupOf U.toSubgroup
  let Kv := q0RealSubgroup 2 N U v.1 v.2
  have hKv_closed : IsClosed (Kv : Set U.toSubgroup) := isClosed_q0RealSubgroup 2 N U v.1 v.2
  have _ : CompactSpace Kv := isCompact_iff_compactSpace.mp hKv_closed.isCompact
  have _ : TotallyDisconnectedSpace Kv := Subtype.totallyDisconnectedSpace
  let Ms : Subgroup Kv := (mackeySubgroup s H Kv).subgroupOf Kv
  have hMs_open : IsOpen (Ms : Set Kv) := H.isOpen_mackeySubgroup_subgroupOf Kv hH_open s
  have _ : CompactSpace Ms :=
    isCompact_iff_compactSpace.mp (Ms.isClosed_of_isOpen hMs_open).isCompact
  have hMs_sub : Subsingleton Ms := by
    refine ⟨fun a b ↦ Subtype.ext <| Subtype.ext ?_⟩
    have hval : ∀ x : Ms, x.1 = 1 := fun x ↦ by
      rcases eq_one_or_gen_q0RealSubgroup 2 N U v.1 v.2 x.1 with h1 | h2
      · exact h1
      · exfalso
        have hmem : s⁻¹ * x.1.1 * s ∈ H := (mem_mackeySubgroup_iff.mp x.2).2
        have hx_val : x.1.1 = q0RealConj 2 N U v.1 v.2 := congrArg Subtype.val h2
        rw [hx_val] at hmem
        exact hfree hmem
    rw [hval a, hval b]
  have hsub := subsingleton_continuousCohomology_of_subsingleton_group (G := Ms) (M := M) n
  let y := (_root_.ContinuousCohomology.map (H.continuousMackeyToH Kv s)
    (ofDiscreteModulePair (H.continuousMackeyToH Kv s : Ms →* H)
      (DistribSMul.toAddMonoidHom M s).toIntLinearMap
      (smul_continuousMackeyToH_smul U.toSubgroup M H Kv s)) (n + 1)).hom zH
  have hy0 : y = 0 := hsub.elim y 0
  rw [TauCeti.ContinuousCohomology.mackeyTerm_def]
  exact (congrArg (TauCeti.ContinuousCohomology.corestriction Ms M hMs_open (n + 1)).hom
    hy0).trans (_root_.map_zero _)

private def subgroupOfEquivOfLe {G : Type} [Group G] [TopologicalSpace G]
    {U U₂ : OpenSubgroup G} (hU₂ : U₂ ≤ U) :
    U₂.toSubgroup.subgroupOf U.toSubgroup ≃ₜ* U₂.toSubgroup where
  toFun g := ⟨g.1.1, g.2⟩
  invFun g := ⟨⟨g.1, hU₂ g.2⟩, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem conj_mackeyTerm_fixed_eq_res (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M]
    [DistribMulAction U₂.toSubgroup M]
    (hsmul : ∀ (g : U₂.toSubgroup) (m : M), g • m = (⟨g.1, hU₂ g.2⟩ : U.toSubgroup) • m)
    (w : {w : InfinitePlace (q0FixedField 2 N U₂) // w.IsReal})
    (s : U.toSubgroup)
    (hs :
      let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
        instAlgebraQ0FixedFieldOfLe 2 N hU₂
      s⁻¹ * q0RealConj 2 N U
          (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2) * s =
        ⟨(q0RealConj 2 N U₂ w.1 w.2).1, hU₂ (q0RealConj 2 N U₂ w.1 w.2).2⟩)
    (hH_open : IsOpen ((U₂.toSubgroup.subgroupOf U.toSubgroup : Subgroup U.toSubgroup) :
      Set U.toSubgroup))
    [(U₂.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex]
    (q : ℕ) (z : continuousCohomology q (ofDiscreteModule ℤ U₂.toSubgroup M)) :
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    let H : Subgroup U.toSubgroup := U₂.toSubgroup.subgroupOf U.toSubgroup
    let eHU₂ : H ≃ₜ* U₂.toSubgroup := subgroupOfEquivOfLe hU₂
    let zH : continuousCohomology q (ofDiscreteModule ℤ H M) :=
      (_root_.ContinuousCohomology.map (eHU₂ : H →ₜ* U₂.toSubgroup)
        (ofDiscreteModulePair (eHU₂ : H →* U₂.toSubgroup) (LinearMap.id : M →ₗ[ℤ] M)
          (fun h m ↦ hsmul ⟨h.1.1, h.2⟩ m)) q).hom z
    q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w s hs q
      ((TauCeti.ContinuousCohomology.mackeyTerm H
        (q0RealSubgroup 2 N U (w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)))
          (comap_isReal_of_le N U U₂ hU₂ w.1 w.2)) M
        hH_open (isClosed_q0RealSubgroup 2 N U _ _) s q).hom zH) =
      q0RealLocMap 2 N U₂ M q z w := by
  intro _ _ _ H eHU₂ _
  let v := w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂))
  have hv := comap_isReal_of_le N U U₂ hU₂ w.1 w.2
  let Kv := q0RealSubgroup 2 N U v hv
  let Kw := q0RealSubgroup 2 N U₂ w.1 w.2
  have hKv_closed : IsClosed (Kv : Set U.toSubgroup) := isClosed_q0RealSubgroup 2 N U v hv
  have hMs_top : (mackeySubgroup s H Kv).subgroupOf Kv = ⊤ := by
    ext k
    simp only [Subgroup.mem_top, iff_true, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
    refine ⟨k.2, ?_⟩
    rcases eq_one_or_gen_q0RealSubgroup 2 N U v hv k with hk | hk
    · have hk1 : k.1 = 1 := congrArg Subtype.val hk
      change s⁻¹ * k.1 * s ∈ H
      rw [hk1, mul_one, inv_mul_cancel]
      exact H.one_mem
    · have hkc : k.1 = q0RealConj 2 N U v hv := congrArg Subtype.val hk
      change s⁻¹ * k.1 * s ∈ H
      rw [hkc, hs]
      exact (q0RealConj 2 N U₂ w.1 w.2).2
  exact (conj_mackeyTerm_eq_res_abstract H hH_open eHU₂ (fun h m ↦ hsmul ⟨h.1.1, h.2⟩ m)
    Kv hKv_closed Kw s (q0RealConjSubEquiv N U U₂ hU₂ w s hs) hMs_top
    (fun k ↦ q0RealConjSubEquiv_apply_val N U U₂ hU₂ w s hs k) _ q z).trans
    (q0RealLocMap_eq_res_hom N U₂ M q z w).symm

private theorem surjective_q0RealLocMap_of_odd_index (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) (hU₂ : U₂ ≤ U)
    (hodd : ¬ 2 ∣ (U₂.toSubgroup.subgroupOf U.toSubgroup).index)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M]
    [DistribMulAction U₂.toSubgroup M] [Finite M]
    (hsmul : ∀ (g : U₂.toSubgroup) (m : M), g • m = (⟨g.1, hU₂ g.2⟩ : U.toSubgroup) • m)
    (hM2 : IsAddPGroup 2 M) {q : ℕ} (hq : 2 ≤ q)
    (h₂_surj : Surjective (q0RealLocMap 2 N U₂ M q)) :
    Surjective (q0RealLocMap 2 N U M q) := by
  classical
  let G := U.toSubgroup
  let H : Subgroup G := U₂.toSubgroup.subgroupOf G
  have hH_open : IsOpen (H : Set G) := U₂.isOpen.preimage continuous_subtype_val
  have _ : CompactSpace G := compactSpace_openSubgroup U
  have _ : TotallyDisconnectedSpace G := Subtype.totallyDisconnectedSpace
  have _ : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH_open
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let F := q0FixedField 2 N U
  let L := q0FixedField 2 N U₂
  let _ : Algebra F L := instAlgebraQ0FixedFieldOfLe 2 N hU₂
  choose sW σW hsW_eq hσW_apply hsW_conj using fun w ↦ exists_realPlace_conjugator N U U₂ hU₂ w
  let eHU₂ : H ≃ₜ* U₂.toSubgroup := subgroupOfEquivOfLe hU₂
  intro y
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  let eHU₂Map :
      continuousCohomology (n + 1) (ofDiscreteModule ℤ U₂.toSubgroup M) ⟶
        continuousCohomology (n + 1) (ofDiscreteModule ℤ H M) :=
    _root_.ContinuousCohomology.map (eHU₂ : H →ₜ* U₂.toSubgroup)
      (ofDiscreteModulePair (eHU₂ : H →* U₂.toSubgroup) (LinearMap.id : M →ₗ[ℤ] M)
        (fun h m ↦ hsmul ⟨h.1.1, h.2⟩ m)) (n + 1)
  let corU₂ :
      continuousCohomology (n + 1) (ofDiscreteModule ℤ U₂.toSubgroup M) ⟶
        continuousCohomology (n + 1) (ofDiscreteModule ℤ G M) :=
    eHU₂Map ≫ TauCeti.ContinuousCohomology.corestriction H M hH_open (n + 1)
  have hy_div : ∀ v : {v : InfinitePlace F // v.IsReal},
      let Kv := q0RealSubgroup 2 N U v.1 v.2
      let _ : Fintype (DoubleCoset.Quotient (Kv : Set G) (H : Set G)) := Fintype.ofFinite _
      let Dfix := Finset.univ.filter fun D : DoubleCoset.Quotient (Kv : Set G) (H : Set G) ↦
        (Quotient.out D)⁻¹ * q0RealConj 2 N U v.1 v.2 * (Quotient.out D) ∈ H
      ∃ y' : continuousCohomology (n + 1) (ofDiscreteModule ℤ Kv M), Dfix.card • y' = y v := by
    intro v Kv _ Dfix
    have hodd_fix : ¬ 2 ∣ Dfix.card := odd_card_fixed_doubleCosets H Kv hodd
      (q0RealConj 2 N U v.1 v.2) (q0RealConj_mul_self 2 N U v.1 v.2)
      (fun k ↦ (eq_one_or_gen_q0RealSubgroup 2 N U v.1 v.2 k).imp id
        (fun h ↦ congrArg Subtype.val h))
    exact (bijective_nsmul_of_coprime_isAddPGroup
      (isAddPGroup_continuousCohomology_of_finite_pGroup (G := Kv) hM2 (n + 1)) hodd_fix).2
      (y v)
  choose y' hy' using hy_div
  let z_inf : ∀ w : {w : InfinitePlace L // w.IsReal},
      continuousCohomology (n + 1) (ofDiscreteModule ℤ (q0RealSubgroup 2 N U₂ w.1 w.2) M) :=
    fun w ↦ q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w (sW w) (hsW_conj w) (n + 1)
      (y' ⟨w.1.comap (algebraMap F L), comap_isReal_of_le N U U₂ hU₂ w.1 w.2⟩)
  obtain ⟨z, hz⟩ := h₂_surj z_inf
  refine ⟨corU₂.hom z, funext fun v ↦ ?_⟩
  let Kv := q0RealSubgroup 2 N U v.1 v.2
  have hKv_closed : IsClosed (Kv : Set G) := isClosed_q0RealSubgroup 2 N U v.1 v.2
  let _ : Fintype (DoubleCoset.Quotient (Kv : Set G) (H : Set G)) := Fintype.ofFinite _
  let Dfix := Finset.univ.filter fun D : DoubleCoset.Quotient (Kv : Set G) (H : Set G) ↦
    (Quotient.out D)⁻¹ * q0RealConj 2 N U v.1 v.2 * (Quotient.out D) ∈ H
  let zH : continuousCohomology (n + 1) (ofDiscreteModule ℤ H M) := eHU₂Map.hom z
  have hloc_sum : q0RealLocMap 2 N U M (n + 1) (corU₂.hom z) v =
      ∑ D : DoubleCoset.Quotient (Kv : Set G) (H : Set G),
        (TauCeti.ContinuousCohomology.mackeyTerm H Kv M hH_open hKv_closed
          (Quotient.out D) (n + 1)).hom zH :=
    (q0RealLocMap_eq_res_hom N U M (n + 1) (corU₂.hom z) v).trans
      (corestriction_mackey_apply H Kv hH_open hKv_closed (n + 1) zH)
  rw [hloc_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun D : DoubleCoset.Quotient (Kv : Set G) (H : Set G) ↦
      (Quotient.out D)⁻¹ * q0RealConj 2 N U v.1 v.2 * (Quotient.out D) ∈ H)]
  have hfree_zero : ∑ D ∈ Finset.univ.filter
      (fun D : DoubleCoset.Quotient (Kv : Set G) (H : Set G) ↦
        ¬ ((Quotient.out D)⁻¹ * q0RealConj 2 N U v.1 v.2 * (Quotient.out D) ∈ H)),
      (TauCeti.ContinuousCohomology.mackeyTerm H Kv M hH_open hKv_closed
        (Quotient.out D) (n + 1)).hom zH = 0 :=
    Finset.sum_eq_zero fun D hD ↦ mackeyTerm_free_doubleCoset_eq_zero N U U₂ M v
      (Quotient.out D) (Finset.mem_filter.mp hD).2 n hH_open zH
  rw [hfree_zero, add_zero]
  have hfix_val : ∀ D ∈ Dfix,
      (TauCeti.ContinuousCohomology.mackeyTerm H Kv M hH_open hKv_closed
        (Quotient.out D) (n + 1)).hom zH = y' v := by
    intro D hD
    have hEX := exists_realPlace_of_fixed_doubleCoset N U U₂ hU₂
      sW σW hsW_eq hσW_apply v D (Finset.mem_filter.mp hD).2
    refine hEX.elim fun w hw ↦ ?_
    have hmt := TauCeti.ContinuousCohomology.mackeyTerm_eq_of_mk_eq H Kv M hH_open hKv_closed
      (hw.2.trans (DoubleCoset.out_eq' D).symm).symm (n + 1)
    refine (congrArg (fun φ ↦ φ.hom zH) hmt).trans ?_
    rcases v with ⟨v1, hv1⟩
    have hw_comap : w.1.comap (algebraMap F L) = v1 := hw.1
    dsimp only [Kv] at *
    subst hw_comap
    apply (q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w (sW w) (hsW_conj w) (n + 1)).injective
    exact (conj_mackeyTerm_fixed_eq_res N U U₂ hU₂ M hsmul w (sW w) (hsW_conj w)
      hH_open (n + 1) z).trans (congrFun hz w)
  rw [Finset.sum_congr rfl hfix_val, Finset.sum_const, hy' v]

/-- Odd-index Mackey double-coset descent for `HasRealLocIso`: if `U₂ ≤ U` has odd index and
`HasRealLocIso N U₂ M`, then `HasRealLocIso N U M`. -/
theorem hasRealLocIso_of_odd_index_subgroup (N : ℕ)
    (U U₂ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (hU₂ : U₂ ≤ U)
    (hodd : ¬ 2 ∣ (U₂.toSubgroup.subgroupOf U.toSubgroup).index)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
    (hM2 : IsAddPGroup 2 M) :
    let eHU₂ : U₂.toSubgroup.subgroupOf U.toSubgroup ≃ₜ* U₂.toSubgroup :=
      { toFun := fun g ↦ ⟨g.1.1, g.2⟩
        invFun := fun g ↦ ⟨⟨g.1, hU₂ g.2⟩, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let _ : DistribMulAction U₂.toSubgroup M :=
      DistribMulAction.compHom M ((Subgroup.subtype _).comp eHU₂.symm.toMonoidHom)
    HasRealLocIso N U₂ M → HasRealLocIso N U M := by
  classical
  intro eHU₂ _ h₂
  have hsmul : ∀ (g : U₂.toSubgroup) (m : M), g • m = (⟨g.1, hU₂ g.2⟩ : U.toSubgroup) • m :=
    fun _ _ ↦ rfl
  let G := U.toSubgroup
  let H : Subgroup G := U₂.toSubgroup.subgroupOf G
  have hH_open : IsOpen (H : Set G) := U₂.isOpen.preimage continuous_subtype_val
  have _ : CompactSpace G := compactSpace_openSubgroup U
  have _ : TotallyDisconnectedSpace G := Subtype.totallyDisconnectedSpace
  have _ : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH_open
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  choose sW _ _ _ hsW_conj using fun w ↦ exists_realPlace_conjugator N U U₂ hU₂ w
  let inclU₂ : U₂.toSubgroup →ₜ* G :=
    ContinuousMonoidHom.mk
      ({ toFun := fun g ↦ ⟨g.1, hU₂ g.2⟩
         map_one' := rfl
         map_mul' := fun _ _ ↦ rfl } : U₂.toSubgroup →* G)
      (continuous_subtype_val.subtype_mk _)
  let resU₂ (q : ℕ) :
      continuousCohomology q (ofDiscreteModule ℤ G M) ⟶
        continuousCohomology q (ofDiscreteModule ℤ U₂.toSubgroup M) :=
    _root_.ContinuousCohomology.map inclU₂
      (ofDiscreteModulePair (inclU₂ : U₂.toSubgroup →* G) (LinearMap.id : M →ₗ[ℤ] M)
        (fun g m ↦ (hsmul g m).symm)) q
  let eHU₂Map (q : ℕ) :
      continuousCohomology q (ofDiscreteModule ℤ U₂.toSubgroup M) ⟶
        continuousCohomology q (ofDiscreteModule ℤ H M) :=
    _root_.ContinuousCohomology.map (eHU₂ : H →ₜ* U₂.toSubgroup)
      (ofDiscreteModulePair (eHU₂ : H →* U₂.toSubgroup) (LinearMap.id : M →ₗ[ℤ] M)
        (fun h m ↦ hsmul ⟨h.1.1, h.2⟩ m)) q
  let corU₂ (q : ℕ) :
      continuousCohomology q (ofDiscreteModule ℤ U₂.toSubgroup M) ⟶
        continuousCohomology q (ofDiscreteModule ℤ G M) :=
    eHU₂Map q ≫ TauCeti.ContinuousCohomology.corestriction H M hH_open q
  have hcor_res : ∀ (q : ℕ) (x : continuousCohomology q (ofDiscreteModule ℤ G M)),
      (corU₂ q).hom ((resU₂ q).hom x) = H.index • x := fun q x ↦ by
    have hres_H : resU₂ q ≫ eHU₂Map q =
        TauCeti.ContinuousCohomology.res H (ofDiscreteModule ℤ G M) q := by
      let f_inclU₂ := ofDiscreteModulePair (inclU₂ : U₂.toSubgroup →* G)
        (LinearMap.id : M →ₗ[ℤ] M) (fun g m ↦ (hsmul g m).symm)
      let f_eHU₂ := ofDiscreteModulePair (eHU₂ : H →* U₂.toSubgroup)
        (LinearMap.id : M →ₗ[ℤ] M) (fun h m ↦ hsmul ⟨h.1.1, h.2⟩ m)
      let f_H := ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype H : H →* G)
        (LinearMap.id : M →ₗ[ℤ] M) (fun _ _ ↦ rfl)
      refine (map_comp_eq_map inclU₂ (eHU₂ : H →ₜ* U₂.toSubgroup)
        (ContinuousMonoidHom.subgroupSubtype H) (ContinuousMonoidHom.ext fun _ ↦ rfl)
        f_inclU₂ f_eHU₂ f_H (fun (m : M) ↦ by
          have hm1 : f_inclU₂.hom m = m := ofDiscreteModulePair_hom_apply _ _ _ m
          have hm2 : f_eHU₂.hom (f_inclU₂.hom m) = m :=
            (ofDiscreteModulePair_hom_apply _ _ _ _).trans hm1
          have hm3 : f_H.hom m = m := ofDiscreteModulePair_hom_apply _ _ _ m
          exact hm2.trans hm3.symm) q).trans ?_
      exact (res_comp_eqToHom_eq_map (G := G) (M := M) H q).symm.trans
        (res_comp_eqToHom_eq_res (G := G) (M := M) H q)
    have hcomp : resU₂ q ≫ corU₂ q =
        TauCeti.ContinuousCohomology.res H (ofDiscreteModule ℤ G M) q ≫
          TauCeti.ContinuousCohomology.corestriction H M hH_open q := by
      dsimp only [corU₂]
      rw [← Category.assoc]
      exact congrArg (· ≫ TauCeti.ContinuousCohomology.corestriction H M hH_open q) hres_H
    exact congrArg (fun φ ↦ φ.hom x)
      (hcomp.trans (TauCeti.ContinuousCohomology.res_comp_corestriction H M hH_open q))
  refine ⟨surjective_q0RealLocMap_of_odd_index N U U₂ hU₂ hodd M hsmul hM2 le_rfl h₂.1,
    fun q hq ↦ ⟨?_,
      surjective_q0RealLocMap_of_odd_index N U U₂ hU₂ hodd M hsmul hM2 (by omega) (h₂.2 q hq).2⟩⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hres0 : q0RealLocMap 2 N U₂ M q ((resU₂ q).hom x) = 0 := funext fun w ↦ by
    let _ : Algebra (q0FixedField 2 N U) (q0FixedField 2 N U₂) :=
      instAlgebraQ0FixedFieldOfLe 2 N hU₂
    let v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} :=
      ⟨w.1.comap (algebraMap (q0FixedField 2 N U) (q0FixedField 2 N U₂)),
        comap_isReal_of_le N U U₂ hU₂ w.1 w.2⟩
    have h1 := q0RealLocMap_res_eq_conj N U U₂ hU₂ M hsmul w (sW w) (hsW_conj w) q x
    have h2 : q0RealLocMap 2 N U M q x v = 0 := congrFun hx v
    exact (h1.trans (congrArg (q0RealConjCohomEquiv N U U₂ hU₂ M hsmul w (sW w) (hsW_conj w) q)
      h2)).trans (_root_.map_zero _)
  have hrx0 : (resU₂ q).hom x = 0 := (h₂.2 q hq).1 (hres0.trans (_root_.map_zero _).symm)
  have hidx : H.index • x = 0 := by
    rw [← hcor_res q x, hrx0, _root_.map_zero]
  exact (bijective_nsmul_of_coprime_isAddPGroup
    (isAddPGroup_continuousCohomology_of_finite_pGroup (G := G) hM2 q) hodd).1
    (hidx.trans (smul_zero H.index).symm)

/-- **Global-to-archimedean localization isomorphism in all degrees `q ≥ 3`**: for every open
subgroup `U ≤ Q₀` at `p = 2` and every finite `2`-primary discrete `U`-module `M`,
`loc_∞^q(U, M) : H^q(U, M) →+ ∏_{v real} H^q(C_{2, v}, M)` is bijective for `q ≥ 3` (and
surjective for `q = 2`). -/
theorem hasRealLocIso_of_finite_twoPrimary (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
    (hM2 : IsAddPGroup 2 M) :
    HasRealLocIso N U M := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
  obtain ⟨V, hV⟩ := (Set.finite_univ (α := M)).exists_openNormalSubgroup_smul_eq_self
    (G := U.toSubgroup)
  have _ : Finite (U.toSubgroup ⧸ V.toSubgroup) :=
    V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (U.toSubgroup ⧸ V.toSubgroup)))
  let U₂ := q0ComapOpenSubgroup 2 N U V P.toSubgroup
  let V₂ := q0ComapNormalSubgroup 2 N U V P.toSubgroup
  have hU₂_le : U₂ ≤ U := q0ComapOpenSubgroup_le 2 N U V P.toSubgroup
  have hH_idx : (U₂.toSubgroup.subgroupOf U.toSubgroup).index = P.toSubgroup.index := by
    have hsub : U₂.toSubgroup.subgroupOf U.toSubgroup =
        P.toSubgroup.comap (QuotientGroup.mk' V.toSubgroup) := by
      ext u
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap]
      change u.1 ∈ q0ComapOpenSubgroup 2 N U V P.toSubgroup ↔ QuotientGroup.mk u ∈ P.toSubgroup
      rw [mem_q0ComapOpenSubgroup_iff]
      constructor
      · rintro ⟨w, hw, hwu⟩
        have : w = u := Subtype.ext hwu
        rwa [← this]
      · intro hu
        exact ⟨u, hu, rfl⟩
    rw [hsub]
    exact Subgroup.index_comap_of_surjective P.toSubgroup (QuotientGroup.mk'_surjective _)
  have hodd : ¬ 2 ∣ (U₂.toSubgroup.subgroupOf U.toSubgroup).index := by
    rw [hH_idx]
    exact P.not_dvd_index
  have hP2 : IsPGroup 2 (U₂.toSubgroup ⧸ V₂.toSubgroup) :=
    P.isPGroup.of_equiv (q0ComapQuotEquiv 2 N U V P.toSubgroup).symm
  refine hasRealLocIso_of_odd_index_subgroup N U U₂ hU₂_le hodd M hM2 ?_
  let eHU₂ : U₂.toSubgroup.subgroupOf U.toSubgroup ≃ₜ* U₂.toSubgroup :=
    subgroupOfEquivOfLe hU₂_le
  let _ : DistribMulAction U₂.toSubgroup M :=
    DistribMulAction.compHom M ((Subgroup.subtype _).comp eHU₂.symm.toMonoidHom)
  let _ : ContinuousSMul U₂.toSubgroup M :=
    ⟨(continuous_smul (M := U.toSubgroup) (X := M)).comp
      (((continuous_subtype_val.comp eHU₂.continuous_invFun).comp
        continuous_fst).prodMk continuous_snd)⟩
  refine hasRealLocIso_of_isPGroup_quotient N hN U₂ V₂ hP2 (Nat.card M) M rfl hM2 fun v m ↦ ?_
  have hv_mem : v.1.1 ∈ (openSubgroupMap U V.toOpenSubgroup).toSubgroup := by
    rw [← openSubgroupMap_q0ComapNormalSubgroup 2 N U V P.toSubgroup]
    exact (mem_openSubgroupMap_iff U₂ V₂.toOpenSubgroup v.1.1).mpr ⟨v.1, v.2, rfl⟩
  obtain ⟨w, hwV, hvw⟩ := (mem_openSubgroupMap_iff U V.toOpenSubgroup v.1.1).mp hv_mem
  change (⟨v.1.1, hU₂_le v.1.2⟩ : U.toSubgroup) • m = m
  have hw_eq : (⟨v.1.1, hU₂_le v.1.2⟩ : U.toSubgroup) = w := Subtype.ext hvw.symm
  rw [hw_eq]
  exact hV w hwV m (Set.mem_univ m)

end OddIndexMackeyDescent

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
