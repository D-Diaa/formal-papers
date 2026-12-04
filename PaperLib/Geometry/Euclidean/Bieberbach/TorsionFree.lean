/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import PaperLib.Geometry.Euclidean.Bieberbach.ClosedSubgroup

import TauCeti.Geometry.Manifold.GroupAction.Cutoff
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Torsion-Free Crystallographic (Bieberbach) Groups and Smooth Equivariant Maps

Under standard Lean axioms, this module characterizes torsion-free crystallographic groups
(**Bieberbach groups**) acting on `EuclideanSpace ℝ (Fin k)` and develops their freeness,
quotient-compactness, and smooth equivariant mapping properties.

## Main definitions

* `PaperLib.EuclideanGeometry.IsBieberbach`: a subgroup `G ≤ Isom(ℝ^k)` is Bieberbach if it is
  crystallographic (`EuclideanGeometry.IsCrystallographic G`) and torsion-free
  (`IsMulTorsionFree G`).
* `PaperLib.EuclideanGeometry.IsBieberbachGroup`: an abstract group `Γ` is an `n`-dimensional
  Bieberbach group if it is multiplicatively isomorphic to a Bieberbach subgroup `G ≤ Isom(ℝ^n)`.

## Main results

* `PaperLib.MulAction.isCancelSMul_of_properlyDiscontinuousSMul_of_isMulTorsionFree`: every
  properly discontinuous action of a torsion-free group on a topological space is free.
* `PaperLib.MulAction.isProperMap_of_equivariant_of_compactQuotient`: a continuous equivariant
  map from a cocompact space into a properly discontinuous space is proper.
* `PaperLib.EuclideanGeometry.properlyDiscontinuousSMul_of_isCrystallographic`,
  `PaperLib.EuclideanGeometry.compactSpace_quotient_of_isCrystallographic`,
  `PaperLib.EuclideanGeometry.isCancelSMul_iff_isMulTorsionFree_of_isCrystallographic`,
  `PaperLib.EuclideanGeometry.IsBieberbach.isCancelSMul`,
  `PaperLib.EuclideanGeometry.IsBieberbach.properlyDiscontinuousSMul`,
  `PaperLib.EuclideanGeometry.IsBieberbach.compactSpace_quotient`: proper discontinuity, compact
  quotient, and freeness characterization for crystallographic and Bieberbach subgroups.
* `PaperLib.EuclideanGeometry.IsBieberbachGroup.isMulTorsionFree`,
  `PaperLib.EuclideanGeometry.IsBieberbachGroup.of_mulEquiv`,
  `PaperLib.EuclideanGeometry.isBieberbachGroup_congr`: torsion-freeness and isomorphism
  invariance of abstract Bieberbach groups.
* `PaperLib.EuclideanGeometry.exists_contMDiff_equivariant_euclideanSpace`: existence of a `C^∞`
  equivariant map from a smooth properly discontinuous manifold action into `ℝ^k`.
* `PaperLib.EuclideanGeometry.isBieberbach_intTranslationSubgroup`,
  `PaperLib.EuclideanGeometry.not_isBieberbach_negIntCrystallographic`,
  `PaperLib.EuclideanGeometry.not_isCancelSMul_negIntCrystallographic`: positive and negative
  Bieberbach witnesses (`ℤ^k` and `ℤ^k ⋊ {±I}`).

## References

* L. Bieberbach, *Über die Bewegungsgruppen der Euklidischen Räume*, Math. Ann. **70** (1911),
  297–336, `doi:10.1007/bf01564500`.
* H. Zassenhaus, *Über einen Algorithmus zur Bestimmung der Raumgruppen*, Comment. Math. Helv.
  **21** (1948), 117–141, `doi:10.1007/bf02568029`.
* L. S. Charlap, *Bieberbach Groups and Flat Manifolds*, Universitext, Springer, 1986,
  ISBN 978-0-387-96395-2, `doi:10.1007/978-1-4613-8687-2`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, 2012, `doi:10.1007/978-1-4419-9982-5`.

## Tags

Bieberbach group, crystallographic group, torsion-free group, properly discontinuous action,
equivariant map
-/

public section

open Bundle Function Manifold Metric Set Topology
open scoped ContDiff Manifold Pointwise

namespace PaperLib

/-! ### Proper actions and torsion-freeness -/

namespace MulAction

open _root_.MulAction (orbitRel mem_stabilizer_iff stabilizer)

/-- Any properly discontinuous action of a torsion-free group on a topological space is free. -/
theorem isCancelSMul_of_properlyDiscontinuousSMul_of_isMulTorsionFree
    {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
    [ProperlyDiscontinuousSMul Γ X] (hT : IsMulTorsionFree Γ) : IsCancelSMul Γ X := by
  refine ⟨fun g h x hgh ↦ ?_⟩
  have hstab : g⁻¹ * h ∈ stabilizer Γ x := by
    rw [mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul]
  have _ : Finite (stabilizer Γ x) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Γ) x).to_subtype
  obtain ⟨m, hm_pos, hm⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g⁻¹ * h, hstab⟩ : stabilizer Γ x))
  have hmΓ : (g⁻¹ * h) ^ m = 1 := by
    have hcoe := congrArg (fun u : stabilizer Γ x ↦ (u : Γ)) hm
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hcoe
  have hordΓ : IsOfFinOrder (g⁻¹ * h) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, hmΓ⟩
  exact inv_mul_eq_one.mp (@IsOfFinOrder.eq_one' Γ _ hT _ hordΓ)

/-- A continuous `Γ`-equivariant map from a locally compact cocompact continuous `Γ`-space `M`
into a compactly coherent Hausdorff properly discontinuous `Γ`-space `X` is a proper map
(`IsProperMap`). -/
theorem isProperMap_of_equivariant_of_compactQuotient
    {Γ M X : Type*} [Group Γ] [MulAction Γ M] [MulAction Γ X]
    [TopologicalSpace M] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace M] [CompactlyCoherentSpace X]
    [ContinuousConstSMul Γ M] [ProperlyDiscontinuousSMul Γ X]
    (hcompact : CompactSpace (orbitRel.Quotient Γ M))
    {ψ : M → X} (hψ_cont : Continuous ψ)
    (hψ_eq : ∀ (γ : Γ) (x : M), ψ (γ • x) = γ • ψ x) :
    IsProperMap ψ := by
  obtain ⟨K, hK, hKG⟩ :=
    (TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact (G := Γ) (X := M)).mp
      hcompact
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hψ_cont, fun C hC ↦ ?_⟩
  let S : Set Γ := {γ : Γ | ((γ • ·) '' C ∩ ψ '' K).Nonempty}
  have hS_fin : S.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hC (hK.image hψ_cont)
  have hpre_sub : ψ ⁻¹' C ⊆ ⋃ γ ∈ S, (γ⁻¹ • ·) '' K := by
    intro x hx
    obtain ⟨γ, hγ⟩ := hKG x
    have hγS : γ ∈ S := ⟨γ • ψ x, ⟨ψ x, hx, rfl⟩, ⟨γ • x, hγ, hψ_eq γ x⟩⟩
    refine mem_iUnion₂.mpr ⟨γ, hγS, γ • x, hγ, ?_⟩
    simp only [inv_smul_smul]
  have hU_comp : IsCompact (⋃ γ ∈ S, (γ⁻¹ • ·) '' K) :=
    hS_fin.isCompact_biUnion fun γ _ ↦ hK.image (continuous_const_smul γ⁻¹)
  exact hU_comp.of_isClosed_subset (hC.isClosed.preimage hψ_cont) hpre_sub

end MulAction

/-! ### Bieberbach groups and crystallographic freeness -/

namespace EuclideanGeometry

open _root_.EuclideanGeometry (IsCrystallographic eucRot eucRot_apply eucTrans
  intTranslationSubgroup isCrystallographic_intTranslationSubgroup
  isCrystallographic_negIntCrystallographic isometryEquiv_ext_eucRot_eucTrans
  mem_translationSubgroup_iff mem_translationSubgroup_iff_forall negIntCrystallographic
  eucTrans_def)

section BieberbachDef

variable {k : ℕ}

/-- A subgroup `G ≤ Isom(ℝ^k)` is a **Bieberbach group** if it is crystallographic (metrically
proper and cocompact) and torsion-free (`IsMulTorsionFree G`). -/
@[expose] def IsBieberbach
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) : Prop :=
  IsCrystallographic G ∧ IsMulTorsionFree G

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsBieberbach`. -/
theorem isBieberbach_def
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    IsBieberbach G = (IsCrystallographic G ∧ IsMulTorsionFree G) := rfl

/-- Characterization of `PaperLib.EuclideanGeometry.IsBieberbach`. -/
@[grind =]
theorem isBieberbach_iff
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))} :
    IsBieberbach G ↔ IsCrystallographic G ∧ IsMulTorsionFree G := Iff.rfl

/-- A Bieberbach subgroup is crystallographic. -/
theorem IsBieberbach.isCrystallographic
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsBieberbach G) : IsCrystallographic G := hG.1

/-- A Bieberbach subgroup is torsion-free. -/
theorem IsBieberbach.isMulTorsionFree
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsBieberbach G) : IsMulTorsionFree G := hG.2

/-- An abstract group `Γ` is an `n`-dimensional **Bieberbach group** if it is isomorphic to a
Bieberbach subgroup `G ≤ Isom(ℝ^n)`. -/
@[expose] def IsBieberbachGroup (n : ℕ) (Γ : Type*) [Group Γ] : Prop :=
  ∃ G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
    IsBieberbach G ∧ Nonempty (Γ ≃* G)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsBieberbachGroup`. -/
theorem isBieberbachGroup_def (n : ℕ) (Γ : Type*) [Group Γ] :
    IsBieberbachGroup n Γ =
      (∃ G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
        IsBieberbach G ∧ Nonempty (Γ ≃* G)) := rfl

/-- Characterization of `PaperLib.EuclideanGeometry.IsBieberbachGroup`. -/
@[grind =]
theorem isBieberbachGroup_iff {n : ℕ} {Γ : Type*} [Group Γ] :
    IsBieberbachGroup n Γ ↔
      ∃ G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
        IsBieberbach G ∧ Nonempty (Γ ≃* G) := Iff.rfl

/-- Any Bieberbach subgroup `G ≤ Isom(ℝ^k)` satisfies `IsBieberbachGroup k G`. -/
theorem IsBieberbach.isBieberbachGroup
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsBieberbach G) : IsBieberbachGroup k G :=
  ⟨G, hG, ⟨MulEquiv.refl G⟩⟩

/-- Being an `n`-dimensional Bieberbach group is preserved under group isomorphisms. -/
theorem IsBieberbachGroup.of_mulEquiv {n : ℕ} {Γ Γ' : Type*} [Group Γ] [Group Γ']
    (hΓ : IsBieberbachGroup n Γ) (e : Γ ≃* Γ') : IsBieberbachGroup n Γ' := by
  obtain ⟨G, hG, ⟨f⟩⟩ := hΓ
  exact ⟨G, hG, ⟨e.symm.trans f⟩⟩

/-- Multiplicatively isomorphic groups are simultaneously `n`-dimensional Bieberbach groups. -/
theorem isBieberbachGroup_congr {n : ℕ} {Γ Γ' : Type*} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') :
    IsBieberbachGroup n Γ ↔ IsBieberbachGroup n Γ' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every `n`-dimensional Bieberbach group is torsion-free. -/
theorem IsBieberbachGroup.isMulTorsionFree {n : ℕ} {Γ : Type*} [Group Γ]
    (hΓ : IsBieberbachGroup n Γ) : IsMulTorsionFree Γ := by
  obtain ⟨G, hG, ⟨e⟩⟩ := hΓ
  exact @Function.Injective.isMulTorsionFree Γ G _ _ hG.2 e.toMonoidHom e.injective

end BieberbachDef

section CrystallographicProperties

variable {k : ℕ}

/-- An affine isometry commutes with finite affine combinations (`∑ w = 1`). -/
private lemma affineIsometry_sum_smul {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : V ≃ᵃⁱ[ℝ] V) (S : Finset ι) {w : ι → ℝ}
    (hw_sum : ∑ i ∈ S, w i = 1) (p : ι → V) :
    A (∑ i ∈ S, w i • p i) = ∑ i ∈ S, w i • A (p i) := by
  rw [← Finset.affineCombination_eq_linear_combination S p w hw_sum,
    ← Finset.affineCombination_eq_linear_combination S (fun i ↦ A (p i)) w hw_sum]
  exact Finset.map_affineCombination S p w hw_sum A.toAffineEquiv.toAffineMap

/-- Every crystallographic subgroup `G ≤ Isom(ℝ^k)` acts properly discontinuously on `ℝ^k`. -/
theorem properlyDiscontinuousSMul_of_isCrystallographic
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) :
    ProperlyDiscontinuousSMul G (EuclideanSpace ℝ (Fin k)) := by
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp only [IsometryEquiv.subgroup_smul_def, image_empty, empty_subset, inf_of_le_left,
      Set.not_nonempty_empty, ofPred_false, finite_empty]
  rcases L.eq_empty_or_nonempty with rfl | ⟨y₀, _⟩
  · simp only [IsometryEquiv.subgroup_smul_def, empty_subset, inf_of_le_right,
      Set.not_nonempty_empty, ofPred_false, finite_empty]
  obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall x₀
  obtain ⟨RL, hRL⟩ := hL.isBounded.subset_closedBall y₀
  let R : ℝ := RK + RL + dist y₀ x₀
  refine (hG.1 x₀ R).subset fun g hg ↦ ?_
  rcases hg with ⟨_, ⟨x, hx, rfl⟩, hy⟩
  rw [_root_.MulAction.mem_orbitReturnSet_iff]
  change dist (g.1 x₀) x₀ ≤ R
  have hxK : dist x x₀ ≤ RK := hRK hx
  have hyL : dist (g.1 x) y₀ ≤ RL := hRL hy
  have hgx : dist (g.1 x₀) (g.1 x) = dist x₀ x := g.1.dist_eq x₀ x
  calc dist (g.1 x₀) x₀
      ≤ dist (g.1 x₀) (g.1 x) + dist (g.1 x) x₀ := dist_triangle _ _ _
    _ ≤ dist (g.1 x₀) (g.1 x) + (dist (g.1 x) y₀ + dist y₀ x₀) := by
        gcongr; exact dist_triangle _ _ _
    _ = dist x x₀ + dist (g.1 x) y₀ + dist y₀ x₀ := by rw [hgx, dist_comm x₀ x]; ring
    _ ≤ RK + RL + dist y₀ x₀ := by linarith

/-- Every finite-order Euclidean isometry `g` fixes the barycenter of its finite orbit of `0`. -/
private lemma exists_fixedPoint_of_isOfFinOrder
    (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (hg : IsOfFinOrder g) :
    ∃ p : EuclideanSpace ℝ (Fin k), g p = p := by
  obtain ⟨m, hm_pos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  let A := g.toRealAffineIsometryEquiv
  let b : EuclideanSpace ℝ (Fin k) := (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (g ^ i) 0
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsum_w : ∑ _i ∈ Finset.range m, ((m : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hm_ne]
  have hA_b : g b = (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, g ((g ^ i) 0) := by
    change A ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (g ^ i) 0) = _
    rw [Finset.smul_sum, affineIsometry_sum_smul A (Finset.range m) hsum_w (fun i ↦ (g ^ i) 0),
      Finset.smul_sum]
    rfl
  have hshift : ∑ i ∈ Finset.range m, g ((g ^ i) 0) = ∑ i ∈ Finset.range m, (g ^ i) 0 := by
    have hstep (i : ℕ) : g ((g ^ i) 0) = (g ^ (i + 1)) 0 := by
      rw [pow_succ', IsometryEquiv.mul_apply]
    have hcongr :
        ∑ i ∈ Finset.range m, g ((g ^ i) 0) = ∑ i ∈ Finset.range m, (g ^ (i + 1)) 0 :=
      Finset.sum_congr rfl fun i _ ↦ hstep i
    rw [hcongr]
    rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨m', rfl⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, IsometryEquiv.coe_one, id_eq, hm,
      IsometryEquiv.coe_one, id_eq]
  exact ⟨b, hA_b.trans (congrArg ((m : ℝ)⁻¹ • ·) hshift)⟩

/-- For any crystallographic subgroup `G ≤ Isom(ℝ^k)`, acting freely on `ℝ^k` is equivalent to
being torsion-free. -/
theorem isCancelSMul_iff_isMulTorsionFree_of_isCrystallographic
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) :
    IsCancelSMul G (EuclideanSpace ℝ (Fin k)) ↔ IsMulTorsionFree G := by
  have _ := properlyDiscontinuousSMul_of_isCrystallographic hG
  constructor
  · intro hfree
    refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg_ne hfin ↦ ?_
    obtain ⟨m, hm_pos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hm1 : g.1 ^ m = 1 := by
      have hcoe := congrArg (fun u : G ↦ u.1) hm
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hcoe
    obtain ⟨p, hp⟩ := exists_fixedPoint_of_isOfFinOrder g.1
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, hm1⟩)
    exact hg_ne (IsCancelSMul.right_cancel g 1 p
      (by simpa only [Subgroup.smul_def, IsometryEquiv.smul_def, one_smul] using hp))
  · intro htf
    exact MulAction.isCancelSMul_of_properlyDiscontinuousSMul_of_isMulTorsionFree htf

/-- Every crystallographic subgroup `G ≤ Isom(ℝ^k)` has a compact orbit space `ℝ^k / G`. -/
theorem compactSpace_quotient_of_isCrystallographic
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) :
    CompactSpace (_root_.MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin k))) := by
  obtain ⟨D, _, hcov⟩ := hG.2
  refine TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) D) fun x ↦ ?_
  obtain ⟨g, hg, hdist⟩ := hcov x
  refine ⟨⟨g, hg⟩⁻¹, ?_⟩
  rw [Metric.mem_closedBall]
  have h1 : dist ((⟨g, hg⟩⁻¹ : G) • x) 0 = dist x (g 0) := by
    change dist (g⁻¹ x) 0 = dist x (g 0)
    rw [← g.dist_eq (g⁻¹ x) 0, IsometryEquiv.apply_inv_self]
  exact h1.symm ▸ hdist

/-- Every Bieberbach subgroup `G ≤ Isom(ℝ^k)` acts properly discontinuously on `ℝ^k`. -/
theorem IsBieberbach.properlyDiscontinuousSMul
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsBieberbach G) :
    ProperlyDiscontinuousSMul G (EuclideanSpace ℝ (Fin k)) :=
  properlyDiscontinuousSMul_of_isCrystallographic hG.1

/-- Every Bieberbach subgroup `G ≤ Isom(ℝ^k)` acts freely on `ℝ^k`. -/
theorem IsBieberbach.isCancelSMul
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsBieberbach G) :
    IsCancelSMul G (EuclideanSpace ℝ (Fin k)) :=
  (isCancelSMul_iff_isMulTorsionFree_of_isCrystallographic hG.1).mpr hG.2

/-- Every Bieberbach subgroup `G ≤ Isom(ℝ^k)` has a compact orbit space `ℝ^k / G`. -/
theorem IsBieberbach.compactSpace_quotient
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsBieberbach G) :
    CompactSpace (_root_.MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin k))) :=
  compactSpace_quotient_of_isCrystallographic hG.1

end CrystallographicProperties

/-! ### Smooth equivariant maps into Euclidean space -/

section EquivariantMaps

private lemma affineIsometry_finsum_smul
    {Γ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V ≃ᵃⁱ[ℝ] V) {w : Γ → ℝ} (hw_supp : HasFiniteSupport w) (hw_sum : ∑ᶠ g : Γ, w g = 1)
    (p : Γ → V) :
    A (∑ᶠ g : Γ, w g • p g) = ∑ᶠ g : Γ, w g • A (p g) := by
  classical
  let S : Finset Γ := hw_supp.toFinset
  have hS_sub : (Function.support fun g ↦ w g • p g) ⊆ S := fun g hg ↦
    hw_supp.mem_toFinset.mpr fun h0 ↦ hg (by dsimp only; rw [h0, zero_smul])
  have hS_subA : (Function.support fun g ↦ w g • A (p g)) ⊆ S := fun g hg ↦
    hw_supp.mem_toFinset.mpr fun h0 ↦ hg (by dsimp only; rw [h0, zero_smul])
  rw [finsum_eq_sum_of_support_subset _ hS_sub, finsum_eq_sum_of_support_subset _ hS_subA]
  rw [finsum_eq_sum_of_support_subset _ (fun g hg ↦ hw_supp.mem_toFinset.mpr hg)] at hw_sum
  exact affineIsometry_sum_smul A S hw_sum p

/-- Given a smooth properly discontinuous action of a group `Γ` on a Hausdorff σ-compact
finite-dimensional manifold `M` and a homomorphism `ρ : Γ →* Isom(ℝ^k)`, there exists a `C^∞`
map `ψ : M → ℝ^k` intertwining the two actions (`ψ (γ • x) = ρ γ (ψ x)`). -/
theorem exists_contMDiff_equivariant_euclideanSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M]
    [ProperlyDiscontinuousSMul Γ M] {k : ℕ}
    (ρ : Γ →* (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    ∃ ψ : M → EuclideanSpace ℝ (Fin k),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ ψ ∧
        ∀ (γ : Γ) (x : M), ψ (γ • x) = ρ γ (ψ x) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨c, hc, hcs⟩ := TauCeti.MulAction.exists_isCutoff_contMDiff (I := I) (M := M) (n := ⊤) Γ
  let ψ : M → EuclideanSpace ℝ (Fin k) := fun x ↦ ∑ᶠ g : Γ, c (g⁻¹ • x) • ((ρ g) 0)
  have hlf : LocallyFinite fun g : Γ ↦ Function.support fun x : M ↦ c (g⁻¹ • x) • ((ρ g) 0) := by
    intro x
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    have hfin_pos : {g : Γ | ((g • ·) '' K ∩ tsupport c).Nonempty}.Finite := by
      simpa only [image_smul] using hc.finite_smul_inter_tsupport hK
    have hfin_inv : {g : Γ | ((g⁻¹ • ·) '' K ∩ tsupport c).Nonempty}.Finite :=
      (hfin_pos.preimage (inv_injective.injOn)).subset fun g hg ↦ hg
    refine ⟨K, hKx, hfin_inv.subset ?_⟩
    rintro g ⟨y, hy_supp, hyK⟩
    have hc_ne : c (g⁻¹ • y) ≠ 0 := fun h0 ↦ hy_supp (by dsimp only; rw [h0, zero_smul])
    exact ⟨g⁻¹ • y, ⟨y, hyK, rfl⟩, subset_tsupport c hc_ne⟩
  have hcmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ ψ := by
    refine contMDiff_finsum (fun g ↦ ?_) hlf
    exact (hcs.comp (contMDiff_const_smul g⁻¹)).smul contMDiff_const
  refine ⟨ψ, hcmd, fun α x ↦ ?_⟩
  have hw_supp : HasFiniteSupport fun g : Γ ↦ c (g⁻¹ • x) :=
    ((hc.hasFiniteSupport x).preimage (inv_injective.injOn)).subset fun g hg ↦ hg
  have hw_sum : ∑ᶠ g : Γ, c (g⁻¹ • x) = 1 := by
    rw [← hc.finsum_smul_eq_one x]
    exact finsum_comp_equiv (Equiv.inv Γ) (f := fun g ↦ c (g • x))
  have hshift : ψ (α • x) = ∑ᶠ g : Γ, c (g⁻¹ • x) • ((ρ α) ((ρ g) 0)) := by
    dsimp only [ψ]
    rw [← finsum_comp_equiv (Equiv.mulLeft α) (f := fun g ↦ c (g⁻¹ • α • x) • ((ρ g) 0))]
    refine finsum_congr fun g ↦ ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_smul, inv_smul_smul, map_mul,
      IsometryEquiv.mul_apply]
  rw [hshift]
  exact (affineIsometry_finsum_smul (ρ α).toRealAffineIsometryEquiv hw_supp hw_sum
    (fun g ↦ (ρ g) 0)).symm

end EquivariantMaps

/-! ### Bieberbach and non-Bieberbach crystallographic witnesses -/

section Witnesses

/-- For every `k : ℕ`, the integer lattice translation group `intTranslationSubgroup k` is a
Bieberbach group. -/
theorem isBieberbach_intTranslationSubgroup (k : ℕ) :
    IsBieberbach (intTranslationSubgroup k) := by
  have hcryst := isCrystallographic_intTranslationSubgroup k
  refine ⟨hcryst, (isCancelSMul_iff_isMulTorsionFree_of_isCrystallographic hcryst).mp ⟨?_⟩⟩
  intro g₁ g₂ x hgx
  have h1 : g₁.1 x = x + eucTrans g₁.1 :=
    mem_translationSubgroup_iff_forall.mp g₁.2.1 x
  have h2 : g₂.1 x = x + eucTrans g₂.1 :=
    mem_translationSubgroup_iff_forall.mp g₂.2.1 x
  have htx : eucTrans g₁.1 = eucTrans g₂.1 :=
    add_left_cancel (h1.symm.trans (hgx.trans h2))
  exact Subtype.ext (isometryEquiv_ext_eucRot_eucTrans
    ((mem_translationSubgroup_iff.mp g₁.2.1).trans (mem_translationSubgroup_iff.mp g₂.2.1).symm)
    htx)

/-- For every `k ≥ 1`, `negIntCrystallographic k = ℤ^k ⋊ {±I}` is not Bieberbach (it contains the
order-2 point reflection `-I` fixing `0`). -/
theorem not_isBieberbach_negIntCrystallographic {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsBieberbach (negIntCrystallographic k) := by
  rintro ⟨_, htf⟩
  let negIso : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
    (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
  have hneg_mem : negIso ∈ negIntCrystallographic k := by
    refine ⟨Or.inr (LinearIsometryEquiv.ext fun y ↦ ?_), fun i ↦ ⟨0, ?_⟩⟩
    · simp only [eucRot_apply, LinearIsometryEquiv.coe_toIsometryEquiv,
        LinearIsometryEquiv.coe_neg, neg_zero, sub_zero, negIso]
    · rw [eucTrans_def]
      simp only [LinearIsometryEquiv.coe_toIsometryEquiv, LinearIsometryEquiv.coe_neg, neg_zero,
        PiLp.zero_apply, Int.cast_zero, negIso]
  have hneg_sq : (⟨negIso, hneg_mem⟩ : negIntCrystallographic k) ^ 2 = 1 := by
    apply Subtype.ext
    ext x
    simp only [pow_two, MulMemClass.mk_mul_mk, IsometryEquiv.coe_mul,
      LinearIsometryEquiv.coe_toIsometryEquiv, LinearIsometryEquiv.coe_neg, comp_apply, neg_neg,
      OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq, negIso]
  have hord : IsOfFinOrder (⟨negIso, hneg_mem⟩ : negIntCrystallographic k) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hneg_sq⟩
  have heq1 : (⟨negIso, hneg_mem⟩ : negIntCrystallographic k) = 1 :=
    @IsOfFinOrder.eq_one' _ _ htf _ hord
  have hcontr : (-1 : ℝ) = 1 := by
    let i₀ : Fin k := ⟨0, hk⟩
    have h := congrArg (fun g : negIntCrystallographic k ↦ (g.1 (EuclideanSpace.single i₀ 1)) i₀)
      heq1
    simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, LinearIsometryEquiv.coe_neg,
      PiLp.neg_apply, PiLp.single_eq_same, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq,
      negIso] using h
  norm_num at hcontr

/-- For every `k ≥ 1`, `negIntCrystallographic k` does not act freely on `ℝ^k`. -/
theorem not_isCancelSMul_negIntCrystallographic {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsCancelSMul (negIntCrystallographic k) (EuclideanSpace ℝ (Fin k)) := by
  intro hfree
  exact not_isBieberbach_negIntCrystallographic hk
    ⟨isCrystallographic_negIntCrystallographic k,
      (isCancelSMul_iff_isMulTorsionFree_of_isCrystallographic
        (isCrystallographic_negIntCrystallographic k)).mp hfree⟩

end Witnesses

end EuclideanGeometry

end PaperLib

end
