/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisCohomology.BrauerTorsionSequence
public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.IdeleSurjectivity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CoeffMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# `S`-Brauer Torsion Identification for `H²(W, Q0SUnits)`
-/

public section

noncomputable section

open PaperLib

open CategoryTheory CategoryTheory.Limits Function IntermediateField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped AdeleGaloisAction AdicCompletionExtension NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Abstract Homological and Finite-Quotient Helpers -/

section AbstractHelpers

/-- Compactness of an open subgroup of a compact topological group. -/
theorem compactSpace_openSubgroup {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (W : OpenSubgroup G) : CompactSpace W.toSubgroup :=
  isCompact_iff_compactSpace.mp W.isClosed.isCompact

private theorem totallyDisconnectedSpace_openSubgroup {G : Type} [Group G] [TopologicalSpace G]
    [TotallyDisconnectedSpace G] (W : OpenSubgroup G) :
    TotallyDisconnectedSpace W.toSubgroup :=
  Subtype.totallyDisconnectedSpace

private theorem eq_zero_of_coprime_nsmul_of_pow_nsmul {A : Type*} [AddCommGroup A]
    {m p k : ℕ} (hcop : m.Coprime p) {x : A} (hm : m • x = 0) (hpk : p ^ k • x = 0) :
    x = 0 := by
  have hgcd : Nat.gcd m (p ^ k) = 1 := (hcop.pow_right k).gcd_eq_one
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m (p ^ k) + (p ^ k : ℕ) * Nat.gcdB m (p ^ k) := by
    rw [← Nat.cast_one, ← hgcd]
    exact Nat.gcd_eq_gcd_ab m (p ^ k)
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((m : ℤ) * Nat.gcdA m (p ^ k) + (p ^ k : ℕ) * Nat.gcdB m (p ^ k)) • x := by rw [← hbez]
    _ = 0 := by
      rw [add_zsmul, mul_comm (m : ℤ), mul_comm ((p ^ k : ℕ) : ℤ), mul_zsmul, mul_zsmul,
        natCast_zsmul, natCast_zsmul, hm, hpk, zsmul_zero, zsmul_zero, add_zero]

/-- Equivariance of the inverse of an additive equivalence from a `Rep`. -/
theorem addEquiv_symm_smul_of_mulAction {G H M : Type} [Group G] [Group H]
    {A : Type} [CommGroup A] [MulDistribMulAction H A]
    [AddCommGroup M] [DistribMulAction G M]
    (φ : G ≃* H) (ψ : Additive A ≃+ M)
    (hψ : ∀ (h : H) (a : A), ψ (.ofMul (h • a)) = φ.symm h • ψ (.ofMul a))
    (g : G) (m : M) :
    ψ.symm (g • m) = (Rep.ofMulDistribMulAction H A).ρ (φ g) (ψ.symm m) := by
  apply ψ.injective
  rw [ψ.apply_symm_apply, Rep.ofMulDistribMulAction_ρ_apply_apply, hψ,
    φ.symm_apply_apply, ofMul_toMul, ψ.apply_symm_apply]

private theorem addEquiv_symm_smul_of_quot {G H M : Type} [Group G] [Group H]
    [AddCommGroup M] [DistribMulAction G M] {B : Rep ℤ H}
    (φ : G ≃* H) (ψ : B.V ≃+ M)
    (hψ : ∀ (g : G) (b : B.V), ψ (B.ρ (φ g) b) = g • ψ b)
    (g : G) (m : M) :
    ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m) := by
  apply ψ.injective
  rw [ψ.apply_symm_apply, hψ, ψ.apply_symm_apply]

/-- Equivariance of a composed inverse additive equivalence into a `Rep`. -/
theorem addEquiv_symm_trans_smul {L_gal G H M : Type}
    [Group L_gal] [Group G] [Group H] [AddCommGroup M] [DistribMulAction G M]
    (R₁ : Rep ℤ L_gal) (R₂ : Rep ℤ H)
    (e₁ : L_gal ≃* G) (e₂ : G ≃* H)
    (ψ₁ : R₁.V ≃+ M) (ψ₂ : R₂.V ≃+ R₁.V)
    (h₁ : ∀ (l : L_gal) (x : R₁.V), ψ₁ (R₁.ρ l x) = e₁ l • ψ₁ x)
    (h₂ : ∀ (h : H) (c : R₂.V), ψ₂ (R₂.ρ h c) = R₁.ρ ((e₁.trans e₂).symm h) (ψ₂ c))
    (g : G) (m : M) :
    (ψ₁.symm.trans ψ₂.symm) (g • m) = R₂.ρ (e₂ g) ((ψ₁.symm.trans ψ₂.symm) m) := by
  change ψ₂.symm (ψ₁.symm (g • m)) = R₂.ρ (e₂ g) (ψ₂.symm (ψ₁.symm m))
  have h1' : ψ₁.symm (g • m) = R₁.ρ (e₁.symm g) (ψ₁.symm m) := by
    apply ψ₁.injective
    rw [ψ₁.apply_symm_apply, h₁, e₁.apply_symm_apply, ψ₁.apply_symm_apply]
  rw [h1']
  apply ψ₂.injective
  have he : (e₁.trans e₂).symm (e₂ g) = e₁.symm g := by
    apply (e₁.trans e₂).injective
    rw [MulEquiv.apply_symm_apply, MulEquiv.trans_apply, e₁.apply_symm_apply]
  rw [ψ₂.apply_symm_apply, h₂ (e₂ g), he, ψ₂.apply_symm_apply]

/-- Induced quotient-equivariant map on `U`-fixed points. -/
@[expose] def fixedPointsMapEquiv {G M N : Type}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup N] [DistribMulAction G N]
    (U : Subgroup G) [U.Normal] (f : M →+[G] N) :
    FixedPoints.addSubgroup U M →+[G ⧸ U] FixedPoints.addSubgroup U N where
  toFun m := ⟨f m.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun u ↦ by
    change u.1 • f m.1 = f m.1
    rw [← map_smul f u.1 m.1]
    exact congrArg f ((FixedPoints.mem_addSubgroup _ _ _).mp m.2 u)⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)
  map_smul' q m := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (map_smul f g m.1)

/-- Degree-2 cohomology equivalence from a contravariant coefficient equivalence. -/
@[expose] def layerEquivGroupCohomology {G H M : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (B : Rep ℤ H) (φ : G ≃* H) (ψ : B.V ≃+ M)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m)) :
    H2 G M ≃+ groupCohomology B 2 :=
  explicitH2AddEquivGroupCohomology φ ψ.symm hψ

/-- Degree-2 cohomology equivalence from a covariant coefficient equivalence. -/
def layerEquivGroupCohomologyCov {G H N : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (C : Rep ℤ H) (φ : G ≃* H) (χ : N ≃+ C.V)
    (hχ : ∀ g n, χ (g • n) = C.ρ (φ g) (χ n)) :
    H2 G N ≃+ groupCohomology C 2 :=
  explicitH2AddEquivGroupCohomology φ χ hχ

private def layerCocycle2 {G H M : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    (B : Rep ℤ H) (φ : G ≃* H) (ψ : B.V ≃+ M)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (c : groupCohomology.cocycles₂ B) : Z2 G M :=
  ⟨fun q ↦ ψ (c (φ q.1, φ q.2)), by
    refine mem_Z2_iff.mpr ⟨continuous_of_discreteTopology, fun a b d ↦ ?_⟩
    apply ψ.symm.injective
    have hc := (groupCohomology.mem_cocycles₂_iff c.1).mp c.2 (φ a) (φ b) (φ d)
    rw [map_add, map_add, hψ, ψ.symm_apply_apply, ψ.symm_apply_apply,
      ψ.symm_apply_apply, ψ.symm_apply_apply, map_mul, map_mul]
    exact hc⟩

private theorem layerCocycle2_apply {G H M : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    (B : Rep ℤ H) (φ : G ≃* H) (ψ : B.V ≃+ M)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (c : groupCohomology.cocycles₂ B) (q₁ q₂ : G) :
    (layerCocycle2 B φ ψ hψ c).1 (q₁, q₂) = ψ (c (φ q₁, φ q₂)) :=
  rfl

private theorem layerEquivGroupCohomology_symm_H2π {G H M : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (B : Rep ℤ H) (φ : G ≃* H) (ψ : B.V ≃+ M)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (c : groupCohomology.cocycles₂ B) :
    (layerEquivGroupCohomology B φ ψ hψ).symm (groupCohomology.H2π B c) =
      (layerCocycle2 B φ ψ hψ c : H2 G M) := by
  apply (layerEquivGroupCohomology B φ ψ hψ).injective
  rw [AddEquiv.apply_symm_apply]
  exact (explicitH2AddEquivGroupCohomology_mk φ ψ.symm hψ (layerCocycle2 B φ ψ hψ c) c fun q ↦ by
    change c q = ψ.symm (ψ (c (φ (φ.symm q.1), φ (φ.symm q.2))))
    rw [ψ.symm_apply_apply, φ.apply_symm_apply, φ.apply_symm_apply]).symm

/-- Compatibility of `layerEquivGroupCohomology` with `explicitCoeff2` and `groupCohomology.map`. -/
theorem layerEquivGroupCohomology_explicitCoeff2 {G H M N : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (B C : Rep ℤ H) (φ : G ≃* H) (ψ : B.V ≃+ M) (χ : N ≃+ C.V)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (hχ : ∀ g n, χ (g • n) = C.ρ (φ g) (χ n))
    (f : M →+[G] N) (F : B ⟶ C)
    (hF_fwd : ∀ b : B.V, χ (f (ψ b)) = F.hom b) (x : H2 G M) :
    layerEquivGroupCohomologyCov C φ χ hχ (explicitCoeff2 G M f continuous_of_discreteTopology x) =
      (groupCohomology.map (MonoidHom.id H) F 2).hom
        (layerEquivGroupCohomology B φ ψ hψ x) := by
  have hF : ∀ m : M, χ (f m) = F.hom (ψ.symm m) := fun m ↦ by
    rw [← hF_fwd (ψ.symm m), ψ.apply_symm_apply]
  exact explicitH2AddEquivGroupCohomology_explicitCoeff2 φ ψ.symm χ hψ hχ
    f continuous_of_discreteTopology F hF x

/-- Commutativity of `explicitInfl2` with `explicitCoeff2` on `U`-fixed points. -/
theorem explicitInfl2_explicitCoeff2_fixedPoints {G M N : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (U : OpenNormalSubgroup G) (f : M →+[G] N)
    (x : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) :
    explicitInfl2 G N U.toSubgroup
      (explicitCoeff2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
        (fixedPointsMapEquiv U.toSubgroup f) continuous_of_discreteTopology x) =
      explicitCoeff2 G M f continuous_of_discreteTopology (explicitInfl2 G M U.toSubgroup x) := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, explicitInfl2_mk, explicitInfl2_mk, explicitCoeff2_mk]
    refine congrArg (fun z : Z2 G N ↦ (z : H2 G N)) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    let c₁ := cocyclesMap2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)
      (ContinuousMonoidHom.id (G ⧸ U.toSubgroup))
      (fixedPointsMapEquiv U.toSubgroup f).toAddMonoidHom continuous_of_discreteTopology
      (fun q m ↦ map_smul (fixedPointsMapEquiv U.toSubgroup f) q m) c
    let c₂ := cocyclesMap2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) G M
      U.toSubgroup.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup U.toSubgroup M).subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ _)
      U.toSubgroup.fixedPoints_subtype_quotientMk_smul c
    have h1 := cocyclesMap2_apply (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N) G N
      U.toSubgroup.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup U.toSubgroup N).subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ _)
      U.toSubgroup.fixedPoints_subtype_quotientMk_smul c₁ g h
    have h2 := cocyclesMap2_apply (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)
      (ContinuousMonoidHom.id (G ⧸ U.toSubgroup))
      (fixedPointsMapEquiv U.toSubgroup f).toAddMonoidHom continuous_of_discreteTopology
      (fun q m ↦ map_smul (fixedPointsMapEquiv U.toSubgroup f) q m) c
      (U.toSubgroup.quotientMkContinuousMonoidHom g)
      (U.toSubgroup.quotientMkContinuousMonoidHom h)
    have h3 := cocyclesMap2_apply G M G N (ContinuousMonoidHom.id G) f.toAddMonoidHom
      continuous_of_discreteTopology (fun q m ↦ map_smul f q m) c₂ g h
    have h4 := cocyclesMap2_apply (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) G M
      U.toSubgroup.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup U.toSubgroup M).subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ _)
      U.toSubgroup.fixedPoints_subtype_quotientMk_smul c g h
    exact (h1.trans (congrArg Subtype.val h2)).trans (h3.trans (congrArg f h4)).symm

private theorem explicitFiniteQuotientTransition2_explicitCoeff2 {G M N : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N]
    {U₀ U : OpenNormalSubgroup G} (hU : U ≤ U₀) (f : M →+[G] N)
    (x : H2 (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup M)) :
    explicitFiniteQuotientTransition2 G N U₀ U hU
      (explicitCoeff2 (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup M)
        (fixedPointsMapEquiv U₀.toSubgroup f) continuous_of_discreteTopology x) =
      explicitCoeff2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
        (fixedPointsMapEquiv U.toSubgroup f) continuous_of_discreteTopology
        (explicitFiniteQuotientTransition2 G M U₀ U hU x) := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, explicitFiniteQuotientTransition2_mk,
      explicitFiniteQuotientTransition2_mk]
    let c_tr := cocyclesMap2 (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup M)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
      (continuousFiniteQuotientMap G hU) (fixedPointsInclusion hU)
      continuous_of_discreteTopology
      (fixedPointsInclusion_continuousFiniteQuotientMap_smul G M hU) c
    have hmk : H2pi (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) c_tr =
        (c_tr : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) := rfl
    rw [hmk, explicitCoeff2_mk]
    refine congrArg
      (fun z : Z2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N) ↦
        (z : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)))
      (Subtype.ext (funext fun ⟨q₁, q₂⟩ ↦ ?_))
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q₂
    apply Subtype.ext
    let c_N := cocyclesMap2
      (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup M)
      (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup N)
      (ContinuousMonoidHom.id _) (fixedPointsMapEquiv U₀.toSubgroup f).toAddMonoidHom
      continuous_of_discreteTopology
      (fun q m ↦ map_smul (fixedPointsMapEquiv U₀.toSubgroup f) q m) c
    have h1 := cocyclesMap2_apply
      (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup N)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)
      (continuousFiniteQuotientMap G hU) (fixedPointsInclusion hU)
      continuous_of_discreteTopology
      (fixedPointsInclusion_continuousFiniteQuotientMap_smul G N hU) c_N
      (QuotientGroup.mk g) (QuotientGroup.mk h)
    have h2 := cocyclesMap2_apply
      (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup M)
      (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup N)
      (ContinuousMonoidHom.id _) (fixedPointsMapEquiv U₀.toSubgroup f).toAddMonoidHom
      continuous_of_discreteTopology
      (fun q m ↦ map_smul (fixedPointsMapEquiv U₀.toSubgroup f) q m) c
      (continuousFiniteQuotientMap G hU (QuotientGroup.mk g))
      (continuousFiniteQuotientMap G hU (QuotientGroup.mk h))
    have h3 := cocyclesMap2_apply
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)
      (ContinuousMonoidHom.id _) (fixedPointsMapEquiv U.toSubgroup f).toAddMonoidHom
      continuous_of_discreteTopology
      (fun q m ↦ map_smul (fixedPointsMapEquiv U.toSubgroup f) q m) c_tr
      (QuotientGroup.mk g) (QuotientGroup.mk h)
    have h4 := cocyclesMap2_apply
      (G ⧸ U₀.toSubgroup) (FixedPoints.addSubgroup U₀.toSubgroup M)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
      (continuousFiniteQuotientMap G hU) (fixedPointsInclusion hU)
      continuous_of_discreteTopology
      (fixedPointsInclusion_continuousFiniteQuotientMap_smul G M hU) c
      (QuotientGroup.mk g) (QuotientGroup.mk h)
    have h2' : ((c_N.1 (continuousFiniteQuotientMap G hU (QuotientGroup.mk g),
          continuousFiniteQuotientMap G hU (QuotientGroup.mk h))).1 : N) =
        f (c.1 (continuousFiniteQuotientMap G hU (QuotientGroup.mk g),
          continuousFiniteQuotientMap G hU (QuotientGroup.mk h))).1 :=
      congrArg Subtype.val h2
    have h3' : (((cocyclesMap2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
          (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)
          (ContinuousMonoidHom.id _) (fixedPointsMapEquiv U.toSubgroup f).toAddMonoidHom
          continuous_of_discreteTopology
          (fun q m ↦ map_smul (fixedPointsMapEquiv U.toSubgroup f) q m) c_tr).1
          (QuotientGroup.mk g, QuotientGroup.mk h)).1 : N) =
        f (c_tr.1 (QuotientGroup.mk g, QuotientGroup.mk h)).1 :=
      congrArg Subtype.val h3
    have h4' : (c_tr.1 (QuotientGroup.mk g, QuotientGroup.mk h)).1 =
        (c.1 (continuousFiniteQuotientMap G hU (QuotientGroup.mk g),
          continuousFiniteQuotientMap G hU (QuotientGroup.mk h))).1 :=
      (congrArg Subtype.val h4).trans (coe_fixedPointsInclusion hU _)
    exact (congrArg Subtype.val h1).trans <|
      ((coe_fixedPointsInclusion hU _).trans h2').trans (h3'.trans (congrArg f h4')).symm

/-- Functoriality of `explicitCoeff2` under composition of equivariant maps. -/
theorem explicitCoeff2_comp_apply {G B C D : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction G D] [ContinuousSMul G D]
    (f : B →+[G] C) (g : C →+[G] D) (z : H2 G B) :
    explicitCoeff2 G C g continuous_of_discreteTopology
      (explicitCoeff2 G B f continuous_of_discreteTopology z) =
      explicitCoeff2 G B (g.comp f) continuous_of_discreteTopology z := by
  induction z using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk, explicitCoeff2_mk]
    refine congrArg (fun z : Z2 G D ↦ (z : H2 G D)) (Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_))
    let cf := cocyclesMap2 G B G C (ContinuousMonoidHom.id G) f.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul f u m) c
    have h1 := cocyclesMap2_apply G C G D (ContinuousMonoidHom.id G) g.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul g u m) cf x y
    have h2 := cocyclesMap2_apply G B G C (ContinuousMonoidHom.id G) f.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul f u m) c x y
    have h3 := cocyclesMap2_apply G B G D (ContinuousMonoidHom.id G) (g.comp f).toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul (g.comp f) u m) c x y
    exact (h1.trans (congrArg g h2)).trans h3.symm

/-- Profinite colimit criterion for injectivity of `explicitCoeff2`. -/
theorem explicitCoeff2_injective_of_forall_openNormalSubgroup
    {G M N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N)
    (hinj : ∀ U : OpenNormalSubgroup G,
      Function.Injective (explicitCoeff2 (G ⧸ U.toSubgroup)
        (FixedPoints.addSubgroup U.toSubgroup M) (fixedPointsMapEquiv U.toSubgroup f)
        continuous_of_discreteTopology)) :
    Function.Injective (explicitCoeff2 G M f continuous_of_discreteTopology) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨U₀, x₀, rfl⟩ := exists_explicitInfl2_eq x
  rw [← explicitInfl2_explicitCoeff2_fixedPoints U₀ f x₀] at hx
  obtain ⟨U, hUU₀, htr0⟩ := exists_explicitFiniteQuotientTransition2_eq_zero U₀ _ hx
  rw [explicitFiniteQuotientTransition2_explicitCoeff2 hUU₀ f x₀] at htr0
  have hxU0 := (injective_iff_map_eq_zero _).mp (hinj U) _ htr0
  rw [← explicitInfl2_explicitFiniteQuotientTransition2 hUU₀ x₀, hxU0, map_zero]

/-- Vanishing of `explicitCoeff2` lifts to an open normal subgroup layer. -/
theorem exists_openNormalSubgroup_transition_eq_zero_of_explicitCoeff2_eq_zero
    {G M N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) {x : H2 G M}
    (hx : explicitCoeff2 G M f continuous_of_discreteTopology x = 0) :
    ∃ (U : OpenNormalSubgroup G)
      (xU : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)),
      explicitInfl2 G M U.toSubgroup xU = x ∧
      explicitCoeff2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
        (fixedPointsMapEquiv U.toSubgroup f) continuous_of_discreteTopology xU = 0 := by
  obtain ⟨U₀, x₀, rfl⟩ := exists_explicitInfl2_eq x
  rw [← explicitInfl2_explicitCoeff2_fixedPoints U₀ f x₀] at hx
  obtain ⟨U, hUU₀, htr0⟩ := exists_explicitFiniteQuotientTransition2_eq_zero U₀ _ hx
  rw [explicitFiniteQuotientTransition2_explicitCoeff2 hUU₀ f x₀] at htr0
  exact ⟨U, explicitFiniteQuotientTransition2 G M U₀ U hUU₀ x₀,
    explicitInfl2_explicitFiniteQuotientTransition2 hUU₀ x₀, htr0⟩

/-- Finite-quotient injectivity of `explicitCoeff2` from `groupCohomology.map` injectivity. -/
theorem explicitCoeff2_injective_via_groupCohomology
    {G H M N : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    {B C : Rep ℤ H} (φ : G ≃* H) (ψ : B.V ≃+ M) (χ : N ≃+ C.V)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (hχ : ∀ g n, χ (g • n) = C.ρ (φ g) (χ n))
    (f : M →+[G] N) (F : B ⟶ C)
    (hF_fwd : ∀ b : B.V, χ (f (ψ b)) = F.hom b)
    (hinj : Function.Injective (groupCohomology.map (MonoidHom.id H) F 2)) :
    Function.Injective (explicitCoeff2 G M f continuous_of_discreteTopology) := by
  intro x y hxy
  apply (layerEquivGroupCohomology B φ ψ hψ).injective
  apply hinj
  have h1 := layerEquivGroupCohomology_explicitCoeff2 B C φ ψ χ hψ hχ f F hF_fwd x
  have h2 := layerEquivGroupCohomology_explicitCoeff2 B C φ ψ χ hψ hχ f F hF_fwd y
  exact h1.symm.trans ((congrArg (layerEquivGroupCohomologyCov C φ χ hχ) hxy).trans h2)

/-- Injectivity on `p^k`-torsion of `H²` across two short exact sequences with coprime quotient. -/
theorem torsionBy_incl_injective_of_two_shortExact {p : ℕ}
    {G A B C D Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction G D] [ContinuousSMul G D]
    [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [DistribMulAction G Q] [ContinuousSMul G Q]
    (S₁ : DiscreteShortExact G A B C) (S₂ : DiscreteShortExact G C D Q)
    [Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ G D))]
    (hQ : ∀ q : Q, ∃ m : ℕ, m.Coprime p ∧ m • q = 0)
    (incl₁ : A →+[G] B) (hincl₁ : ∀ a : A, incl₁ a = S₁.incl a)
    {k : ℕ} {x : H2 G A} (hx_tor : (p ^ k) • x = 0)
    (hx0 : explicitCoeff2 G A incl₁ continuous_of_discreteTopology x = 0) :
    x = 0 := by
  let eA := explicitH2AddEquivContinuousCohomology G A
  apply eA.injective
  rw [map_zero]
  have hincl_eq : ofDiscreteModuleMap S₁.incl.toIntLinearMap S₁.incl_equivariant =
      ofDiscreteModuleMap incl₁.toAddMonoidHom.toIntLinearMap incl₁.map_smul := by
    ext a
    exact (hincl₁ a).symm
  have hmap0 : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S₁.incl.toIntLinearMap S₁.incl_equivariant) 2 (eA x) = 0 := by
    rw [hincl_eq, explicitH2AddEquivContinuousCohomology_coeffMap G A B incl₁ x, hx0, map_zero]
  obtain ⟨c, hc⟩ := (S₁.longExact_exact₁ 1 (eA x)).mp hmap0
  have hcD : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant) 1 c = 0 :=
    Subsingleton.elim _ 0
  obtain ⟨q, hq⟩ := (S₂.longExact_exact₁ 0 c).mp hcD
  obtain ⟨m, hm_cop, hm0⟩ := exists_coprime_nsmul_continuousCohomology_eq_zero p hQ 0 q
  have hm_x : m • eA x = 0 := by
    rw [← hc, ← hq, ← map_nsmul, ← map_nsmul, hm0, map_zero, map_zero]
  have hpk_x : (p ^ k) • eA x = 0 := by rw [← map_nsmul, hx_tor, map_zero]
  exact eq_zero_of_coprime_nsmul_of_pow_nsmul hm_cop hm_x hpk_x

/-- Lifting `p^k`-torsion classes in `H²` across two short exact sequences. -/
theorem exists_torsionBy_lift_of_two_shortExact {p : ℕ} (hp : p.Prime)
    {G A B C D Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction G D] [ContinuousSMul G D]
    [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [DistribMulAction G Q] [ContinuousSMul G Q]
    (S₁ : DiscreteShortExact G A B C) (S₂ : DiscreteShortExact G C D Q)
    [Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ G D))]
    (hQ : ∀ q : Q, ∃ m : ℕ, m.Coprime p ∧ m • q = 0)
    (incl₁ : A →+[G] B) (hincl₁ : ∀ a : A, incl₁ a = S₁.incl a)
    (fBD : B →+[G] D) (hfBD : ∀ b : B, fBD b = S₂.incl (S₁.proj b))
    {k : ℕ} (z : H2 G B) (hz_tor : (p ^ k) • z = 0)
    (hz_cls : explicitCoeff2 G B fBD continuous_of_discreteTopology z = 0) :
    ∃ x : H2 G A, (p ^ k) • x = 0 ∧
      explicitCoeff2 G A incl₁ continuous_of_discreteTopology x = z := by
  let proj₁ : B →+[G] C :=
    { toFun := S₁.proj
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := S₁.proj_equivariant }
  let incl₂ : C →+[G] D :=
    { toFun := S₂.incl
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := S₂.incl_equivariant }
  have hfBD_eq : incl₂.comp proj₁ = fBD := by
    ext b
    exact (hfBD b).symm
  have hincl_eq : ofDiscreteModuleMap S₁.incl.toIntLinearMap S₁.incl_equivariant =
      ofDiscreteModuleMap incl₁.toAddMonoidHom.toIntLinearMap incl₁.map_smul := by
    ext a
    exact (hincl₁ a).symm
  have hincl₂_eq : ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant =
      ofDiscreteModuleMap incl₂.toAddMonoidHom.toIntLinearMap incl₂.map_smul := rfl
  let eA := explicitH2AddEquivContinuousCohomology G A
  let eB := explicitH2AddEquivContinuousCohomology G B
  let eC := explicitH2AddEquivContinuousCohomology G C
  let zc := eB z
  let wc := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap S₁.proj.toIntLinearMap S₁.proj_equivariant) 2 zc
  have hwc_D : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant) 2 wc = 0 := by
    have hwc_eq : wc = eC (explicitCoeff2 G B proj₁ continuous_of_discreteTopology z) :=
      explicitH2AddEquivContinuousCohomology_coeffMap G B C proj₁ z
    rw [hwc_eq, hincl₂_eq, explicitH2AddEquivContinuousCohomology_coeffMap G C D incl₂,
      explicitCoeff2_comp_apply, hfBD_eq, hz_cls, map_zero]
  obtain ⟨q₁, hq₁⟩ := (S₂.longExact_exact₁ 1 wc).mp hwc_D
  obtain ⟨m, hm_cop, hm0⟩ := exists_coprime_nsmul_continuousCohomology_eq_zero p hQ 1 q₁
  have hwc0 : wc = 0 := eq_zero_of_coprime_nsmul_of_pow_nsmul hm_cop
    (by rw [← hq₁, ← map_nsmul, hm0, map_zero])
    (by rw [← map_nsmul, ← map_nsmul, hz_tor, map_zero, map_zero])
  obtain ⟨x₀, hx₀⟩ := (S₁.longExact_exact₂ 2 zc).mp hwc0
  have hzc_prim : zc ∈ AddCommGroup.primaryComponent
      (continuousCohomology 2 (ofDiscreteModule ℤ G B)) p :=
    ⟨k, by rw [← map_nsmul, hz_tor, map_zero]⟩
  obtain ⟨xc, hxc_prim, hxc_eq⟩ := exists_mem_primaryComponent_apply_eq
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S₁.incl.toIntLinearMap S₁.incl_equivariant) 2).hom hp
    (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology 1 x₀)
    (by simpa only [← AddCommGroup.primaryComponent_toAddSubmonoid,
      AddSubgroup.mem_toAddSubmonoid] using (hx₀.symm ▸ hzc_prim))
  rw [← AddCommGroup.primaryComponent_toAddSubmonoid, AddSubgroup.mem_toAddSubmonoid] at hxc_prim
  obtain ⟨r, hxr⟩ := hxc_prim
  let x := eA.symm xc
  have hx_map : explicitCoeff2 G A incl₁ continuous_of_discreteTopology x = z := by
    apply eB.injective
    rw [← explicitH2AddEquivContinuousCohomology_coeffMap G A B incl₁ x, ← hincl_eq,
      eA.apply_symm_apply]
    exact hxc_eq.trans hx₀
  have hx_tor : (p ^ k) • x = 0 := by
    have hpr : (p ^ r) • ((p ^ k) • x) = 0 := by
      rw [smul_comm (p ^ r) (p ^ k) x, ← map_nsmul, hxr, map_zero, smul_zero]
    have hmap_pk : explicitCoeff2 G A incl₁ continuous_of_discreteTopology ((p ^ k) • x) = 0 := by
      rw [map_nsmul, hx_map, hz_tor]
    exact torsionBy_incl_injective_of_two_shortExact S₁ S₂ hQ incl₁ hincl₁ hpr hmap_pk
  exact ⟨x, hx_tor, hx_map⟩

end AbstractHelpers


/-! ### 2. Units Layer Equivalence and `h2Q0SUnitsToBr` -/

section BrauerBridge

private theorem repUnits_ρ_val {K L : Type} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (u : (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ).V) :
    (((Rep.toAdditive ((Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ).ρ σ u)).toMul : Lˣ) : L) =
      σ (((Rep.toAdditive u).toMul : Lˣ) : L) := by
  have h : Rep.toAdditive ((Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ).ρ σ u) =
      .ofMul (σ • (Rep.toAdditive u).toMul) :=
    Rep.ofMulDistribMulAction_ρ_apply_apply (G := Lˣ) σ u
  rw [h, toMul_ofMul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]

/-- Canonical `q0FixedField`-algebra embedding of `q0TopField p N W U` into
`SeparableClosure (q0FixedField p N W)`. -/
def q0TopAlgHom (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    @AlgHom (q0FixedField p N W) (q0TopField p N W U)
      (SeparableClosure (q0FixedField p N W)) _ _ _ _
      (separableClosure (q0FixedField p N W)
        (AlgebraicClosure (q0FixedField p N W))).algebra' :=
  let _ : Algebra (q0FixedField p N W) (SeparableClosure (q0FixedField p N W)) :=
    (separableClosure (q0FixedField p N W) (AlgebraicClosure (q0FixedField p N W))).algebra'
  { toRingHom :=
      (separableClosureRingEquiv ℚ (q0FixedField p N W)
        (q0FixedField p N W).val).symm.toRingHom.comp (q0TopField p N W U).val.toRingHom
    commutes' x :=
      separableClosureRingEquiv_symm_apply_eq_algebraMap ℚ
        (q0FixedField p N W) (q0FixedField p N W).val x }

/-- Additive equivalence identifying the unit representation of `q0TopField p N W U` with
`U`-invariants of `(ℚˢˣ)^{K₀}`. -/
def q0UnitsLayerCoeffEquiv (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
      (q0TopField p N W U)ˣ).V ≃+
      FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) where
  toFun u :=
    let uM : (q0TopField p N W U)ˣ := (Rep.toAdditive u).toMul
    let y : UnitsCoeff ℚ := .ofMul (Units.map (q0TopField p N W U).val.toMonoidHom uM)
    have hy_top : ∀ g ∈ (q0LiftTopOpenSubgroup p N W U).toSubgroup, g • y = y := fun g hg ↦
      Additive.toMul.injective <| Units.ext <| by
        have hg' : g ∈ (q0TopField p N W U).fixingSubgroup := by
          rwa [fixingSubgroup_q0TopField]
        exact hg' uM.1
    ⟨⟨y, (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦
      hy_top k.1 (sepSRamifiedKer_le_q0LiftTop p N W U k.2)⟩,
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun w ↦ Subtype.ext <| by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective w.1.1
      let y0 : FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ) :=
        ⟨y, (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦
          hy_top k.1 (sepSRamifiedKer_le_q0LiftTop p N W U k.2)⟩
      change (w.1.1 • y0).1 = y0.1
      rw [← hg]
      exact hy_top g ⟨w.1, w.2, hg.symm⟩⟩
  invFun m :=
    have hm_mem : (m.1.1.toMul : SeparableClosure ℚ) ∈ q0TopField p N W U := by
      rw [q0TopField_eq]
      intro ⟨g, hg⟩
      rcases hg with ⟨w, hwU, hwg⟩
      have hfix : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) • m.1 = m.1 :=
        (FixedPoints.mem_addSubgroup U.toSubgroup _ m.1).mp m.2 ⟨w, hwU⟩
      have hwg' : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
          QuotientGroup.mk g := hwg
      rw [hwg'] at hfix
      exact congrArg (fun z : UnitsCoeff ℚ ↦ (z.toMul : SeparableClosure ℚ))
        (congrArg Subtype.val hfix)
    have hm_ne : (⟨(m.1.1.toMul : SeparableClosure ℚ), hm_mem⟩ : q0TopField p N W U) ≠ 0 :=
      fun h0 ↦ m.1.1.toMul.ne_zero (congrArg Subtype.val h0)
    Rep.toAdditive.symm (.ofMul (Units.mk0 ⟨_, hm_mem⟩ hm_ne))
  left_inv u := Rep.toAdditive.injective (Additive.toMul.injective (Units.ext (Subtype.ext rfl)))
  right_inv m := Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext rfl)))
  map_add' a b := Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext rfl)))

/-- Underlying field value of `q0UnitsLayerCoeffEquiv`. -/
theorem coe_q0UnitsLayerCoeffEquiv_apply (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (u : (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
      (q0TopField p N W U)ˣ).V) :
    ((q0UnitsLayerCoeffEquiv p N W U u).1.1.toMul : SeparableClosure ℚ) =
      (((Rep.toAdditive u).toMul : (q0TopField p N W U)ˣ) : q0TopField p N W U) :=
  by rfl

private theorem q0UnitsLayerCoeffEquiv_smul_quot (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (q : W.toSubgroup ⧸ U.toSubgroup)
    (u : (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
      (q0TopField p N W U)ˣ).V) :
    q0UnitsLayerCoeffEquiv p N W U
        ((Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
          (q0TopField p N W U)ˣ).ρ (q0QuotEquivGal p N W U q) u) =
      q • q0UnitsLayerCoeffEquiv p N W U u := by
  obtain ⟨γ, hγ⟩ := (q0LayerGalEquivQuot p N W U).surjective q
  rw [← hγ]
  induction γ using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    let c := q0UnitsLayerCoeffEquiv p N W U u
    have h1 : (((q0LayerGalEquivQuot p N W U (QuotientGroup.mk g)) • c).1.1 : UnitsCoeff ℚ) =
        g.1 • c.1.1 := by
      rw [q0LayerGalEquivQuot_mk]
      rfl
    have h2 : (((q0LayerGalEquivQuot p N W U (QuotientGroup.mk g) • c).1.1.toMul :
        SeparableClosure ℚ)) = g.1 (c.1.1.toMul : SeparableClosure ℚ) :=
      congrArg (fun z : UnitsCoeff ℚ ↦ (z.toMul : SeparableClosure ℚ)) h1
    exact (coe_q0UnitsLayerCoeffEquiv_apply p N W U _).trans
      (((congrArg Subtype.val (repUnits_ρ_val (q0QuotEquivGal p N W U _) u))).trans
        ((coe_q0QuotEquivGal_mk_apply p N W U g ((Rep.toAdditive u).toMul : _)).trans
          ((congrArg (g.1 : TauCeti.AbsoluteGaloisGroup ℚ)
            (coe_q0UnitsLayerCoeffEquiv_apply p N W U u).symm).trans h2.symm)))

/-- Galois equivariance of `(q0UnitsLayerCoeffEquiv).symm`. -/
theorem q0UnitsLayerCoeffEquiv_symm_smul (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (q : W.toSubgroup ⧸ U.toSubgroup)
    (m : FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))) :
    (q0UnitsLayerCoeffEquiv p N W U).symm (q • m) =
      (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
        (q0TopField p N W U)ˣ).ρ (q0QuotEquivGal p N W U q)
          ((q0UnitsLayerCoeffEquiv p N W U).symm m) :=
  addEquiv_symm_smul_of_quot (q0QuotEquivGal p N W U)
    (q0UnitsLayerCoeffEquiv p N W U) (q0UnitsLayerCoeffEquiv_smul_quot p N W U) q m

/-- Degree-2 layer equivalence for units of `q0TopField p N W U`. -/
def q0UnitsLayerEquivH2 (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))) ≃+
      groupCohomology
        (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
          (q0TopField p N W U)ˣ) 2 :=
  layerEquivGroupCohomology
    (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
      (q0TopField p N W U)ˣ)
    (q0QuotEquivGal p N W U) (q0UnitsLayerCoeffEquiv p N W U)
    (q0UnitsLayerCoeffEquiv_symm_smul p N W U)


/-- Underlying `UnitsCoeff` value of `q0UnitsLayerCoeffEquiv`. -/
theorem q0UnitsLayerCoeffEquiv_apply_val (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (u : (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
      (q0TopField p N W U)ˣ).V) :
    (q0UnitsLayerCoeffEquiv p N W U u).1.1 =
      .ofMul (Units.map (q0TopField p N W U).val.toMonoidHom (Rep.toAdditive u).toMul) := by
  rfl

/-- Unfolding equation for `q0UnitsLayerEquivH2`. -/
theorem q0UnitsLayerEquivH2_eq (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    q0UnitsLayerEquivH2 p N W U =
      layerEquivGroupCohomology
        (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
          (q0TopField p N W U)ˣ)
        (q0QuotEquivGal p N W U) (q0UnitsLayerCoeffEquiv p N W U)
        (q0UnitsLayerCoeffEquiv_symm_smul p N W U) := by
  rfl

/-- Topological isomorphism identifying `AbsoluteGaloisGroup (q0FixedField p N W)` with the lift
subgroup `(q0LiftOpenSubgroup p N W).toSubgroup`. -/
def q0AbsGalEquivLift (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    TauCeti.AbsoluteGaloisGroup (q0FixedField p N W) ≃ₜ* (q0LiftOpenSubgroup p N W).toSubgroup :=
  have hfix : (q0FixedField p N W).val.fieldRange.fixingSubgroup =
      (q0LiftOpenSubgroup p N W).toSubgroup :=
    (congrArg IntermediateField.fixingSubgroup
      (IntermediateField.fieldRange_val (q0FixedField p N W))).trans
        (fixingSubgroup_q0FixedField p N W)
  (TauCeti.absoluteGaloisGroupEquivFixingSubgroup ℚ
    (q0FixedField p N W) (q0FixedField p N W).val).trans
    { toMulEquiv := MulEquiv.subgroupCongr hfix
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

private def h2LiftUnitsEquivBr (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    H2 (q0LiftOpenSubgroup p N W).toSubgroup (UnitsCoeff ℚ) ≃+ Br (q0FixedField p N W) :=
  let F := q0FixedField p N W
  let eCoeff : UnitsCoeff ℚ ≃+ UnitsCoeff F :=
    (unitsCoeffMap ℚ F F.val).toAddEquiv (unitsCoeffMapSymm ℚ F F.val)
      (AddMonoidHom.ext (unitsCoeffMapSymm_unitsCoeffMap ℚ F F.val))
      (AddMonoidHom.ext (unitsCoeffMap_unitsCoeffMapSymm ℚ F F.val))
  (explicitMap2Equiv (q0LiftOpenSubgroup p N W).toSubgroup (UnitsCoeff ℚ)
    (TauCeti.AbsoluteGaloisGroup F) (UnitsCoeff F) (q0AbsGalEquivLift p N W) eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun g u ↦ unitsCoeffMap_smul ℚ F F.val g u)).trans (unitsRepH2Equiv F)

/-- Continuous quotient projection from `(q0LiftOpenSubgroup p N W).toSubgroup` to
`W.toSubgroup`. -/
def q0LiftProjHom (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    (q0LiftOpenSubgroup p N W).toSubgroup →ₜ* W.toSubgroup where
  toFun g := ⟨QuotientGroup.mk g.1, g.2⟩
  map_one' := Subtype.ext (QuotientGroup.mk_one _)
  map_mul' a b := Subtype.ext (QuotientGroup.mk_mul _ a.1 b.1)
  continuous_toFun := (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _

/-- Canonical homomorphism from `H²(W, (ℚˢˣ)^{K₀})` to `Br (q0FixedField p N W)`. -/
def h2WFixedUnitsToBr (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    H2 W.toSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) →+
      Br (q0FixedField p N W) :=
  (h2LiftUnitsEquivBr p N W).toAddMonoidHom.comp <|
    explicitMap2 W.toSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))
      (q0LiftOpenSubgroup p N W).toSubgroup (UnitsCoeff ℚ)
      (q0LiftProjHom p N W) (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype
      continuous_of_discreteTopology (fun _ _ ↦ rfl)

/-- Inclusion of `S`-units into `(ℚˢˣ)^{K₀}` as a `W`-equivariant map. -/
def q0SUnitsInclMap (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    q0SUnitsAddSubgroup p N →+[W.toSubgroup]
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ) where
  toFun u := u.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical homomorphism `H²(W, Q0SUnits) →+ Br (q0FixedField p N W)`. -/
def h2Q0SUnitsToBr (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    H2 W.toSubgroup (q0SUnitsAddSubgroup p N) →+ Br (q0FixedField p N W) :=
  (h2WFixedUnitsToBr p N W).comp <|
    explicitCoeff2 W.toSubgroup (q0SUnitsAddSubgroup p N)
      (q0SUnitsInclMap p N W) continuous_of_discreteTopology

private theorem restrictNormalHom_q0TopAlgHom (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (g : TauCeti.AbsoluteGaloisGroup (q0FixedField p N W)) :
    (q0TopAlgHom p N W U).restrictNormalHom g =
      q0QuotEquivGal p N W U
        (QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W g))) := by
  let F := q0FixedField p N W
  let E := q0TopField p N W U
  have hinj : Function.Injective (q0TopAlgHom p N W U) := RingHom.injective _
  refine AlgEquiv.ext fun x ↦ hinj ?_
  rw [(q0TopAlgHom p N W U).restrictNormalHom_commutes g x]
  let g0 := q0AbsGalEquivLift p N W g
  let gL : (q0NormalLayer p N W U).ground :=
    ⟨g0.1, by
      rw [q0NormalLayer_ground]
      exact g0.2⟩
  have hmk : QuotientGroup.mk (q0LiftProjHom p N W g0) =
      q0LayerGalEquivQuot p N W U (QuotientGroup.mk gL) :=
    (congrArg QuotientGroup.mk (Subtype.ext rfl)).trans
      (q0LayerGalEquivQuot_mk p N W U gL).symm
  rw [hmk]
  symm
  change (separableClosureRingEquiv ℚ F F.val).symm
      (((q0QuotEquivGal p N W U (q0LayerGalEquivQuot p N W U (QuotientGroup.mk gL)) x : E) :
        SeparableClosure ℚ)) =
    g ((q0TopAlgHom p N W U) x)
  rw [coe_q0QuotEquivGal_mk_apply]
  change (separableClosureRingEquiv ℚ F F.val).symm
      ((absoluteGaloisGroupEquivFixingSubgroup ℚ F F.val g : TauCeti.AbsoluteGaloisGroup ℚ)
        (x : SeparableClosure ℚ)) =
    g ((separableClosureRingEquiv ℚ F F.val).symm (x : SeparableClosure ℚ))
  rw [absoluteGaloisGroupEquivFixingSubgroup_apply, RingEquiv.symm_apply_apply]

private def tripleMapCocycle {G₂ G₁ G₀ M₁ M₀ N₀ : Type}
    [Group G₂] [TopologicalSpace G₂]
    [Group G₁] [TopologicalSpace G₁]
    [Group G₀] [TopologicalSpace G₀]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction G₁ M₁]
    [AddCommGroup M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [DistribMulAction G₀ M₀]
    [AddCommGroup N₀] [TopologicalSpace N₀] [DiscreteTopology N₀]
    [DistribMulAction G₂ N₀]
    (U : Subgroup G₁) [U.Normal]
    (φ₀ : G₀ →ₜ* G₁) (f₀ : M₁ →+ M₀) (hf₀ : ∀ g m, f₀ (φ₀ g • m) = g • f₀ m)
    (φ₁ : G₂ ≃ₜ* G₀) (f₁ : M₀ ≃+ N₀) (hf₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m)
    (zU : Z2 (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁)) : Z2 G₂ N₀ :=
  cocyclesMap2 G₀ M₀ G₂ N₀ (φ₁ : G₂ →ₜ* G₀) f₁.toAddMonoidHom
    (continuous_of_discreteTopology : Continuous f₁.toAddMonoidHom) (fun a m ↦ hf₁ a m)
    (cocyclesMap2 G₁ M₁ G₀ M₀ φ₀ f₀ continuous_of_discreteTopology hf₀
      (cocyclesMap2 (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁) G₁ M₁
        U.quotientMkContinuousMonoidHom (FixedPoints.addSubgroup U M₁).subtype
        (continuous_fixedPoints_addSubgroup_subtype _ _ _)
        U.fixedPoints_subtype_quotientMk_smul zU))

private theorem tripleMapCocycle_apply {G₂ G₁ G₀ M₁ M₀ N₀ : Type}
    [Group G₂] [TopologicalSpace G₂]
    [Group G₁] [TopologicalSpace G₁]
    [Group G₀] [TopologicalSpace G₀]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction G₁ M₁]
    [AddCommGroup M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [DistribMulAction G₀ M₀]
    [AddCommGroup N₀] [TopologicalSpace N₀] [DiscreteTopology N₀]
    [DistribMulAction G₂ N₀]
    (U : Subgroup G₁) [U.Normal]
    (φ₀ : G₀ →ₜ* G₁) (f₀ : M₁ →+ M₀) (hf₀ : ∀ g m, f₀ (φ₀ g • m) = g • f₀ m)
    (φ₁ : G₂ ≃ₜ* G₀) (f₁ : M₀ ≃+ N₀) (hf₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m)
    (zU : Z2 (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁)) (g h : G₂) :
    (tripleMapCocycle U φ₀ f₀ hf₀ φ₁ f₁ hf₁ zU).1 (g, h) =
      f₁ (f₀ (zU.1 (QuotientGroup.mk (φ₀ (φ₁ g)), QuotientGroup.mk (φ₀ (φ₁ h)))).1) := by
  exact (cocyclesMap2_apply G₀ M₀ G₂ N₀ (φ₁ : G₂ →ₜ* G₀) f₁.toAddMonoidHom
      (continuous_of_discreteTopology : Continuous f₁.toAddMonoidHom)
      (fun a m ↦ hf₁ a m) _ g h).trans <|
    congrArg f₁ ((cocyclesMap2_apply G₁ M₁ G₀ M₀ φ₀ f₀ continuous_of_discreteTopology hf₀
      _ (φ₁ g) (φ₁ h)).trans <|
      congrArg f₀ ((cocyclesMap2_apply (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁) G₁ M₁
        U.quotientMkContinuousMonoidHom (FixedPoints.addSubgroup U M₁).subtype
        (continuous_fixedPoints_addSubgroup_subtype _ _ _)
        U.fixedPoints_subtype_quotientMk_smul zU (φ₀ (φ₁ g)) (φ₀ (φ₁ h))).trans <| by
          rw [Subgroup.quotientMkContinuousMonoidHom_apply,
            Subgroup.quotientMkContinuousMonoidHom_apply]
          rfl))

private theorem explicitMap2Equiv_explicitMap2_explicitInfl2_mk {G₂ G₁ G₀ M₁ M₀ N₀ : Type}
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [AddCommGroup M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [DistribMulAction G₀ M₀] [ContinuousSMul G₀ M₀]
    [AddCommGroup N₀] [TopologicalSpace N₀] [DiscreteTopology N₀]
    [DistribMulAction G₂ N₀] [ContinuousSMul G₂ N₀]
    (U : Subgroup G₁) [U.Normal]
    (φ₀ : G₀ →ₜ* G₁) (f₀ : M₁ →+ M₀) (hf₀ : ∀ g m, f₀ (φ₀ g • m) = g • f₀ m)
    (φ₁ : G₂ ≃ₜ* G₀) (f₁ : M₀ ≃+ N₀) (hf₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m)
    (zU : Z2 (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁)) :
    explicitMap2Equiv G₀ M₀ G₂ N₀ φ₁ f₁ continuous_of_discreteTopology
      continuous_of_discreteTopology hf₁
      (explicitMap2 G₁ M₁ G₀ M₀ φ₀ f₀ continuous_of_discreteTopology hf₀
        (explicitInfl2 G₁ M₁ U (zU : H2 (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁)))) =
      (tripleMapCocycle U φ₀ f₀ hf₀ φ₁ f₁ hf₁ zU : H2 G₂ N₀) := by
  refine (explicitMap2Equiv_apply G₀ M₀ G₂ N₀ φ₁ f₁
      continuous_of_discreteTopology continuous_of_discreteTopology hf₁ _).trans ?_
  have h1 := explicitInfl2_mk G₁ M₁ U zU
  have h2 := explicitMap2_mk G₁ M₁ G₀ M₀ φ₀ f₀ continuous_of_discreteTopology hf₀
    (cocyclesMap2 (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁) G₁ M₁
      U.quotientMkContinuousMonoidHom (FixedPoints.addSubgroup U M₁).subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ _)
      U.fixedPoints_subtype_quotientMk_smul zU)
  have h3 := explicitMap2_mk G₀ M₀ G₂ N₀ (φ₁ : G₂ →ₜ* G₀) f₁.toAddMonoidHom
    (continuous_of_discreteTopology : Continuous f₁.toAddMonoidHom) (fun a m ↦ hf₁ a m)
    (cocyclesMap2 G₁ M₁ G₀ M₀ φ₀ f₀ continuous_of_discreteTopology hf₀
      (cocyclesMap2 (G₁ ⧸ U) (FixedPoints.addSubgroup U M₁) G₁ M₁
        U.quotientMkContinuousMonoidHom (FixedPoints.addSubgroup U M₁).subtype
        (continuous_fixedPoints_addSubgroup_subtype _ _ _)
        U.fixedPoints_subtype_quotientMk_smul zU))
  exact (congrArg _ (congrArg _ h1)).trans ((congrArg _ h2).trans h3)

private theorem eq_relBrInfl_of_cocycle {K L G M : Type} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (σ : L →ₐ[K] SeparableClosure K) (φ : G ≃* Gal(L/K))
    (ψ : (Rep.ofMulDistribMulAction Gal(L/K) Lˣ).V ≃+ M)
    (hψ : ∀ g m, ψ.symm (g • m) =
      (Rep.ofMulDistribMulAction Gal(L/K) Lˣ).ρ (φ g) (ψ.symm m))
    (f : H2 G M →+ Br K)
    (zMap : Z2 G M → Z2 (TauCeti.AbsoluteGaloisGroup K) (UnitsCoeff K))
    (hf_mk : ∀ zU : Z2 G M,
      f (zU : H2 G M) =
        unitsRepH2Equiv K (zMap zU : H2 (TauCeti.AbsoluteGaloisGroup K) (UnitsCoeff K)))
    (hz_val : ∀ (zU : Z2 G M)
      (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)),
      (∀ q₁ q₂, zU.1 (q₁, q₂) = ψ (c.1 (φ q₁, φ q₂))) →
      ∀ g h, (((zMap zU).1 (g, h)).toMul : SeparableClosure K) =
        σ (((Rep.toAdditive (c.1 (σ.restrictNormalHom g, σ.restrictNormalHom h))).toMul : Lˣ) : L))
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) :
    f ((layerEquivGroupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) φ ψ hψ).symm y) =
      relBrInfl K L σ y := by
  induction y using groupCohomology.H2_induction_on with
  | h c =>
    rw [layerEquivGroupCohomology_symm_H2π, hf_mk, relBrInfl_H2π]
    refine congrArg (unitsRepH2Equiv K)
      (congrArg
        (fun w : Z2 (TauCeti.AbsoluteGaloisGroup K) (UnitsCoeff K) ↦
          (w : H2 (TauCeti.AbsoluteGaloisGroup K) (UnitsCoeff K)))
        (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_)))
    rw [relBrCocycle_apply]
    apply Additive.toMul.injective
    apply Units.ext
    rw [embeddedUnitsEquivInvariants_apply, toMul_coe_embeddedUnitsInvariants]
    exact hz_val _ c (layerCocycle2_apply _ φ ψ hψ c) g h

/-- Compatibility of `h2WFixedUnitsToBr` with finite-layer inflation into `Br`. -/
theorem h2WFixedUnitsToBr_infl_eq_relBrInfl (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (y_E : groupCohomology
      (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
        (q0TopField p N W U)ˣ) 2) :
    h2WFixedUnitsToBr p N W
      (explicitInfl2 W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup
        ((q0UnitsLayerEquivH2 p N W U).symm y_E)) =
      relBrInfl (q0FixedField p N W) (q0TopField p N W U) (q0TopAlgHom p N W U) y_E := by
  let eCoeff : UnitsCoeff ℚ ≃+ UnitsCoeff (q0FixedField p N W) :=
    (unitsCoeffMap ℚ (q0FixedField p N W) (q0FixedField p N W).val).toAddEquiv
      (unitsCoeffMapSymm ℚ (q0FixedField p N W) (q0FixedField p N W).val)
      (AddMonoidHom.ext
        (unitsCoeffMapSymm_unitsCoeffMap ℚ (q0FixedField p N W) (q0FixedField p N W).val))
      (AddMonoidHom.ext
        (unitsCoeffMap_unitsCoeffMapSymm ℚ (q0FixedField p N W) (q0FixedField p N W).val))
  let _ : Algebra (q0FixedField p N W) (SeparableClosure (q0FixedField p N W)) :=
    (separableClosure (q0FixedField p N W) (AlgebraicClosure (q0FixedField p N W))).algebra'
  exact eq_relBrInfl_of_cocycle (q0TopAlgHom p N W U) (q0QuotEquivGal p N W U)
    (q0UnitsLayerCoeffEquiv p N W U) (q0UnitsLayerCoeffEquiv_symm_smul p N W U)
    ((h2WFixedUnitsToBr p N W).comp
      (explicitInfl2 W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup))
    (tripleMapCocycle U.toSubgroup (q0LiftProjHom p N W)
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype (fun _ _ ↦ rfl)
      (q0AbsGalEquivLift p N W) eCoeff
      (fun g u ↦ unitsCoeffMap_smul ℚ (q0FixedField p N W) (q0FixedField p N W).val g u))
    (fun zU ↦ congrArg (unitsRepH2Equiv (q0FixedField p N W))
      (explicitMap2Equiv_explicitMap2_explicitInfl2_mk U.toSubgroup (q0LiftProjHom p N W)
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype (fun _ _ ↦ rfl)
        (q0AbsGalEquivLift p N W) eCoeff
        (fun g u ↦ unitsCoeffMap_smul ℚ (q0FixedField p N W) (q0FixedField p N W).val g u) zU))
    (fun zU c hzU_val g h ↦ by
      have hval := congrArg (fun u : UnitsCoeff (q0FixedField p N W) ↦
          (u.toMul : SeparableClosure (q0FixedField p N W)))
        (tripleMapCocycle_apply U.toSubgroup (q0LiftProjHom p N W)
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype (fun _ _ ↦ rfl)
          (q0AbsGalEquivLift p N W) eCoeff
          (fun g u ↦ unitsCoeffMap_smul ℚ (q0FixedField p N W) (q0FixedField p N W).val g u)
          zU g h)
      have hval2 : ((eCoeff
            ((FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype
              (zU.1 (QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W g)),
                QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W h)))).1)).toMul :
          SeparableClosure (q0FixedField p N W)) =
          (separableClosureRingEquiv ℚ (q0FixedField p N W) (q0FixedField p N W).val).symm
            (((zU.1 (QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W g)),
              QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W h)))).1.1.toMul :
                SeparableClosure ℚ)) :=
        congrArg Units.val (toMul_unitsCoeffMap ℚ (q0FixedField p N W) (q0FixedField p N W).val _)
      let qg : W.toSubgroup ⧸ U.toSubgroup :=
        QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W g))
      let qh : W.toSubgroup ⧸ U.toSubgroup :=
        QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W h))
      have h_mid := congrArg
        (separableClosureRingEquiv ℚ (q0FixedField p N W) (q0FixedField p N W).val).symm
        ((congrArg (fun z : UnitsCoeff ℚ ↦ (z.toMul : SeparableClosure ℚ))
          (congrArg Subtype.val (congrArg Subtype.val (hzU_val qg qh)))).trans
            (coe_q0UnitsLayerCoeffEquiv_apply p N W U
              (c.1 (q0QuotEquivGal p N W U qg, q0QuotEquivGal p N W U qh))))
      have hp_eq :
          (q0QuotEquivGal p N W U qg, q0QuotEquivGal p N W U qh) =
            ((q0TopAlgHom p N W U).restrictNormalHom g,
              (q0TopAlgHom p N W U).restrictNormalHom h) :=
        Prod.ext (restrictNormalHom_q0TopAlgHom p N W U g).symm
          (restrictNormalHom_q0TopAlgHom p N W U h).symm
      have h_end : (q0TopAlgHom p N W U)
            (((Rep.toAdditive (c.1
              (q0QuotEquivGal p N W U
                (QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W g))),
              q0QuotEquivGal p N W U
                (QuotientGroup.mk (q0LiftProjHom p N W (q0AbsGalEquivLift p N W h)))))).toMul :
              (q0TopField p N W U)ˣ) : q0TopField p N W U) =
          (q0TopAlgHom p N W U)
            (((Rep.toAdditive (c.1
              ((q0TopAlgHom p N W U).restrictNormalHom g,
                (q0TopAlgHom p N W U).restrictNormalHom h))).toMul :
              (q0TopField p N W U)ˣ) : q0TopField p N W U) :=
        congrArg
          (fun u : (Rep.ofMulDistribMulAction
              Gal(q0TopField p N W U/q0FixedField p N W) (q0TopField p N W U)ˣ).V ↦
            (q0TopAlgHom p N W U)
              (((Rep.toAdditive u).toMul : (q0TopField p N W U)ˣ) : q0TopField p N W U))
          (congrArg c.1 hp_eq)
      exact ((hval.trans hval2).trans h_mid).trans h_end)
    y_E

/-- Injectivity of `h2WFixedUnitsToBr` via relative Brauer injectivity. -/
theorem h2WFixedUnitsToBr_injective (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Function.Injective (h2WFixedUnitsToBr p N W) := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : TotallyDisconnectedSpace W.toSubgroup := totallyDisconnectedSpace_openSubgroup W
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨U, zU, rfl⟩ := exists_explicitInfl2_eq z
  let eU := q0UnitsLayerEquivH2 p N W U
  have hrel : relBrInfl (q0FixedField p N W) (q0TopField p N W U) (q0TopAlgHom p N W U)
      (eU zU) = 0 := by
    have h1 := (h2WFixedUnitsToBr_infl_eq_relBrInfl p N W U (eU zU)).symm
    have h2 : h2WFixedUnitsToBr p N W
        (explicitInfl2 W.toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup
          (eU.symm (eU zU))) =
        h2WFixedUnitsToBr p N W
          (explicitInfl2 W.toSubgroup
            (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup zU) :=
      congrArg (fun t ↦ h2WFixedUnitsToBr p N W (explicitInfl2 W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup t))
        (eU.symm_apply_apply zU)
    exact (h1.trans h2).trans hz
  have hy0 : eU zU = 0 := (map_eq_zero_iff _
    (relBrInfl_injective (q0FixedField p N W) (q0TopField p N W U) (q0TopAlgHom p N W U))).mp hrel
  have hzU0 : zU = 0 := eU.injective (hy0.trans (map_zero eU).symm)
  exact (congrArg (explicitInfl2 W.toSubgroup
    (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup) hzU0).trans
      (map_zero _)


/-- Underlying coordinate of `q0SUnitsInclMap`. -/
@[simp] theorem q0SUnitsInclMap_apply (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (u : q0SUnitsAddSubgroup p N) :
    q0SUnitsInclMap p N W u = u.1 := by
  rfl

/-- Unfolding equation for `h2Q0SUnitsToBr`. -/
theorem h2Q0SUnitsToBr_apply (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (x : H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) :
    h2Q0SUnitsToBr p N W x =
      h2WFixedUnitsToBr p N W
        (explicitCoeff2 W.toSubgroup (q0SUnitsAddSubgroup p N)
          (q0SUnitsInclMap p N W) continuous_of_discreteTopology x) := by
  rfl

/-- Underlying Galois automorphism of `q0AbsGalEquivLift`. -/
@[simp] theorem q0AbsGalEquivLift_coe_val (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (g : TauCeti.AbsoluteGaloisGroup (q0FixedField p N W)) :
    (q0AbsGalEquivLift p N W g).1 =
      (TauCeti.absoluteGaloisGroupEquivFixingSubgroup ℚ (q0FixedField p N W)
        (q0FixedField p N W).val g).1 := by
  rfl

/-- Underlying quotient class of `q0LiftProjHom`. -/
@[simp] theorem q0LiftProjHom_coe_val (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (g : (q0LiftOpenSubgroup p N W).toSubgroup) :
    (q0LiftProjHom p N W g).1 = QuotientGroup.mk g.1 := by
  rfl

/-- Galois equivariance of the composite `q0SUnitsAddSubgroup → UnitsCoeff (q0FixedField)`. -/
theorem q0SUnitsToUnitsCoeff_smul (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (g : TauCeti.AbsoluteGaloisGroup (q0FixedField p N W)) (u : q0SUnitsAddSubgroup p N) :
    ((unitsCoeffMap ℚ (q0FixedField p N W) (q0FixedField p N W).val).comp
        (((FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype).comp
          (q0SUnitsInclMap p N W).toAddMonoidHom))
      (((q0LiftProjHom p N W).comp (q0AbsGalEquivLift p N W :
        TauCeti.AbsoluteGaloisGroup (q0FixedField p N W) →ₜ*
          (q0LiftOpenSubgroup p N W).toSubgroup)) g • u) =
      g • ((unitsCoeffMap ℚ (q0FixedField p N W) (q0FixedField p N W).val).comp
        (((FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype).comp
          (q0SUnitsInclMap p N W).toAddMonoidHom)) u := by
  exact unitsCoeffMap_smul ℚ (q0FixedField p N W) (q0FixedField p N W).val g u.1.1

private theorem explicitMap2Equiv_explicitMap2_explicitCoeff2
    {G₀ G₁ G₂ M₀ M₁ M₂ N₀ : Type}
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [AddCommGroup M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [DistribMulAction G₀ M₀] [ContinuousSMul G₀ M₀]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction G₀ M₁] [ContinuousSMul G₀ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction G₁ M₂] [ContinuousSMul G₁ M₂]
    [AddCommGroup N₀] [TopologicalSpace N₀] [DiscreteTopology N₀]
    [DistribMulAction G₂ N₀] [ContinuousSMul G₂ N₀]
    (f₀ : M₀ →+[G₀] M₁)
    (φ₁ : G₁ →ₜ* G₀) (f₁ : M₁ →+ M₂) (hf₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m)
    (φ₂ : G₂ ≃ₜ* G₁) (f₂ : M₂ ≃+ N₀) (hf₂ : ∀ g m, f₂ (φ₂ g • m) = g • f₂ m)
    (hcomp : ∀ g m, (f₂.toAddMonoidHom.comp (f₁.comp f₀.toAddMonoidHom))
        ((φ₁.comp (φ₂ : G₂ →ₜ* G₁)) g • m) =
      g • (f₂.toAddMonoidHom.comp (f₁.comp f₀.toAddMonoidHom)) m)
    (x : H2 G₀ M₀) :
    explicitMap2Equiv G₁ M₂ G₂ N₀ φ₂ f₂ continuous_of_discreteTopology
      continuous_of_discreteTopology hf₂
      (explicitMap2 G₀ M₁ G₁ M₂ φ₁ f₁ continuous_of_discreteTopology hf₁
        (explicitCoeff2 G₀ M₀ f₀ continuous_of_discreteTopology x)) =
    explicitMap2 G₀ M₀ G₂ N₀ (φ₁.comp (φ₂ : G₂ →ₜ* G₁))
      (f₂.toAddMonoidHom.comp (f₁.comp f₀.toAddMonoidHom))
      continuous_of_discreteTopology hcomp x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitMap2Equiv_apply, explicitCoeff2_mk, explicitMap2_mk, explicitMap2_mk]
    erw [explicitMap2_mk]
    refine congrArg (fun z : Z2 G₂ N₀ ↦ (z : H2 G₂ N₀)) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    rfl

/-- Explicit `H²` pullback formula for `(unitsRepH2Equiv F).symm (h2Q0SUnitsToBr p N W x)`. -/
theorem unitsRepH2Equiv_symm_h2Q0SUnitsToBr (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (x : H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) :
    (unitsRepH2Equiv (q0FixedField p N W)).symm (h2Q0SUnitsToBr p N W x) =
      explicitMap2 W.toSubgroup (q0SUnitsAddSubgroup p N)
        (TauCeti.AbsoluteGaloisGroup (q0FixedField p N W)) (UnitsCoeff (q0FixedField p N W))
        ((q0LiftProjHom p N W).comp (q0AbsGalEquivLift p N W :
          TauCeti.AbsoluteGaloisGroup (q0FixedField p N W) →ₜ*
            (q0LiftOpenSubgroup p N W).toSubgroup))
        ((unitsCoeffMap ℚ (q0FixedField p N W) (q0FixedField p N W).val).comp
          (((FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype).comp
            (q0SUnitsInclMap p N W).toAddMonoidHom))
        continuous_of_discreteTopology
        (q0SUnitsToUnitsCoeff_smul p N W)
        x := by
  let F := q0FixedField p N W
  let eCoeff : UnitsCoeff ℚ ≃+ UnitsCoeff F :=
    (unitsCoeffMap ℚ F F.val).toAddEquiv (unitsCoeffMapSymm ℚ F F.val)
      (AddMonoidHom.ext (unitsCoeffMapSymm_unitsCoeffMap ℚ F F.val))
      (AddMonoidHom.ext (unitsCoeffMap_unitsCoeffMapSymm ℚ F F.val))
  unfold h2Q0SUnitsToBr h2WFixedUnitsToBr h2LiftUnitsEquivBr
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]
  exact explicitMap2Equiv_explicitMap2_explicitCoeff2 (q0SUnitsInclMap p N W)
    (q0LiftProjHom p N W) (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)).subtype
    (fun _ _ ↦ rfl) (q0AbsGalEquivLift p N W) eCoeff
    (fun g u ↦ unitsCoeffMap_smul ℚ F F.val g u) (q0SUnitsToUnitsCoeff_smul p N W) x

end BrauerBridge

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm
