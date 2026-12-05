/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.BigradedCohomology.MorganWeights
public import PaperLib.AlgebraicGeometry.Analytification.Basic
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.Geometry.Hodge.RealSplitting.Bilinear
public import PaperLib.Geometry.Lie.UpperUnitriangular
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.FinCases

/-!
# Morgan's Mixed Hodge Structure on Nilpotent Malcev Lie Algebras and Quasi-Projective Realization

This module develops Lie-compatible mixed Hodge structures on rational and real Lie algebras,
proves Morgan's real-splitting bigrading theorem for $\mathfrak{g}_{\mathbb{C}}$, defines the
predicates `IsQuasiProjectiveFundamentalGroup` and `HasMorganMalcevProperty`, and supplies
base-case witnesses ($k = 1, 2, 3$ and $\mathrm{Spec}\,\mathbb{C}$) and hypothesis-sharpness
counterexamples (parity obstruction for proper weight bounds and failure of cocompactness on
trivial discrete subgroups).

## Main declarations (in `namespace PaperLib.HodgeTheory`)

* `MixedHodgeStructure.IsLieCompatible`, `MixedHodgeStructure.isLieCompatible_iff`,
  `MixedHodgeStructure.IsLieCompatible.isRealBigradedLieAlgebra`,
  `MixedHodgeStructure.hasNegativeBidegrees_realSplittingFamily`:
  Lie-compatible mixed Hodge structures on rational Lie algebras and induced real Lie algebra
  bigradings via Deligne's real splitting.
* `complexificationLieEquivOfRatForm`, `complexificationLieEquivOfRatForm_tmul`,
  `complexificationLieEquivOfRatForm_commutes_conj`, `AdmitsMorganMixedHodgeStructure`,
  `admitsMorganMixedHodgeStructure_iff_of_lieEquiv`,
  `AdmitsMorganMixedHodgeStructure.exists_realBigradedLieAlgebra`:
  Morgan mixed Hodge structures on real Lie algebras, isomorphism invariance, and extraction of
  conjugate-symmetric negative bigradings on $\mathbb{C} \otimes_{\mathbb{R}}
  \mathfrak{g}_{\mathbb{R}}$ satisfying conditions `(W)` and `(H)`.
* `IsQuasiProjectiveFundamentalGroup`, `isQuasiProjectiveFundamentalGroup_iff_of_mulEquiv`,
  `HasMorganMalcevProperty`:
  predicates for fundamental groups of smooth quasi-projective complex varieties and Morgan's
  Malcev mixed Hodge property on uniform lattices in nilpotent real Lie groups.
* `admitsMorganMixedHodgeStructure_strictUpperTriangular_fin1`,
  `admitsMorganMixedHodgeStructure_strictUpperTriangular_fin2`,
  `admitsMorganMixedHodgeStructure_strictUpperTriangular_fin3`,
  `isQuasiProjectiveFundamentalGroup_upperUnitriangular_fin1_top`:
  base-case witnesses (including the non-abelian three-dimensional Heisenberg Lie algebra
  $\mathfrak{n}_3(\mathbb{R})$).
* `HasProperMorganH1Weights`, `even_finrank_cohomology_one_of_hasProperMorganH1Weights`,
  `not_exists_properMorganH1Weights_strictUpperTriangular_fin2`,
  `not_isUniformLattice_bot_upperUnitriangular_fin2_and_realized_by_spec_complex`:
  hypothesis-sharpness counterexamples.
-/

public section

open AlgebraicGeometry Manifold TauCeti TauCeti.Hodge
open scoped ContDiff Manifold TensorProduct DirectSum

namespace PaperLib.HodgeTheory

/-! ### 1. Lie-compatible mixed Hodge structures and real-splitting bigradings -/

section LieCompatibleMHS

variable {𝔤ℚ : Type*} [LieRing 𝔤ℚ] [LieAlgebra ℚ 𝔤ℚ]
/-- A mixed Hodge structure on a rational Lie algebra `𝔤ℚ` (with rational model `𝔤ℚ` and complex
model `ℂ ⊗[ℚ] 𝔤ℚ`) is **Lie-compatible** when the Lie bracket preserves both the rational weight
filtration `WQ` and the complex Hodge filtration `F` additively. -/
structure MixedHodgeStructure.IsLieCompatible
    (mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ)
      (isBaseChange_ratTensorMap ℂ 𝔤ℚ)) : Prop where
  /-- The Lie bracket adds rational weight indices. -/
  lie_mem_WQ : ∀ j k (x y : 𝔤ℚ), x ∈ mhs.WQ j → y ∈ mhs.WQ k → ⁅x, y⁆ ∈ mhs.WQ (j + k)
  /-- The extended Lie bracket adds complex Hodge indices. -/
  lie_mem_F : ∀ p q (x y : ℂ ⊗[ℚ] 𝔤ℚ), x ∈ mhs.F p → y ∈ mhs.F q → ⁅x, y⁆ ∈ mhs.F (p + q)

/-- Unfolding characterization of `MixedHodgeStructure.IsLieCompatible`. -/
theorem MixedHodgeStructure.isLieCompatible_iff
    (mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ)
      (isBaseChange_ratTensorMap ℂ 𝔤ℚ)) :
    MixedHodgeStructure.IsLieCompatible mhs ↔
      (∀ j k (x y : 𝔤ℚ), x ∈ mhs.WQ j → y ∈ mhs.WQ k → ⁅x, y⁆ ∈ mhs.WQ (j + k)) ∧
      (∀ p q (x y : ℂ ⊗[ℚ] 𝔤ℚ), x ∈ mhs.F p → y ∈ mhs.F q → ⁅x, y⁆ ∈ mhs.F (p + q)) :=
  ⟨fun h ↦ ⟨h.lie_mem_WQ, h.lie_mem_F⟩, fun ⟨hW, hF⟩ ↦ ⟨hW, hF⟩⟩

/-- **Deligne's real splitting yields a real bigraded Lie algebra**: for any Lie-compatible mixed
Hodge structure on a rational Lie algebra `𝔤ℚ`, `mhs.realSplittingFamily` makes `ℂ ⊗[ℚ] 𝔤ℚ` an
`IsRealBigradedLieAlgebra` with respect to lattice conjugation. -/
theorem MixedHodgeStructure.IsLieCompatible.isRealBigradedLieAlgebra
    {mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ)
      (isBaseChange_ratTensorMap ℂ 𝔤ℚ)} (hlie : MixedHodgeStructure.IsLieCompatible mhs) :
    LieAlgebra.TrivialCohomology.IsRealBigradedLieAlgebra
      (latticeConjugation (isBaseChange_ratTensorMap ℂ 𝔤ℚ)) mhs.realSplittingFamily where
  isInternal := mhs.isInternal_realSplittingFamily
  lie_mem pq rs x y hx hy := by
    rw [TauCeti.Hodge.MixedHodgeStructure.realSplittingFamily_apply] at hx hy ⊢
    exact mhs.lie_mem_realSplitting hlie.lie_mem_WQ hlie.lie_mem_F hx hy
  map_lie x y := by
    have h := (isCompatibleComplexBilinear_lieBracket mhs hlie.lie_mem_WQ hlie.lie_mem_F).map_conj
      x y
    simp only [complexLieBracket_apply] at h
    simpa only [latticeConjugation_toEquiv_apply] using h.symm
  map_conj pq := by
    rw [TauCeti.Hodge.MixedHodgeStructure.realSplittingFamily_apply,
      TauCeti.Hodge.MixedHodgeStructure.realSplittingFamily_apply, latticeConjugation_toLinearMap]
    exact mhs.map_latticeConj_realSplitting pq.1 pq.2

/-- **Negative bidegrees from weight and Hodge bounds**: if `mhs.WQ (-1) = ⊤` and `mhs.F 1 = ⊥`,
then Deligne's real splitting is supported strictly in `{(p, q) | p ≤ 0 ∧ q ≤ 0 ∧ p + q ≤ -1}`. -/
theorem MixedHodgeStructure.hasNegativeBidegrees_realSplittingFamily
    (mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ)
      (isBaseChange_ratTensorMap ℂ 𝔤ℚ))
    (hW : mhs.WQ (-1) = ⊤) (hF : mhs.F 1 = ⊥) :
    LieAlgebra.TrivialCohomology.HasNegativeBidegrees mhs.realSplittingFamily := by
  rw [LieAlgebra.TrivialCohomology.hasNegativeBidegrees_iff]
  intro pq hnot
  rw [TauCeti.Hodge.MixedHodgeStructure.realSplittingFamily_apply]
  by_cases hp : 1 ≤ pq.1
  · exact mhs.realSplitting_eq_bot_of_F_eq_bot_left hF hp
  · by_cases hq : 1 ≤ pq.2
    · exact mhs.realSplitting_eq_bot_of_F_eq_bot_right hF hq
    · exact mhs.realSplitting_eq_bot_of_WQ_eq_top hW (by omega)

end LieCompatibleMHS

/-! ### 2. Transport of bigradings and cohomology along Lie algebra isomorphisms -/

section BigradedTransport

open LieAlgebra.TrivialCohomology

private noncomputable def cochainEquivOfLieEquiv {K : Type*} [CommRing K]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) (n : ℕ) : Cochain K L₁ n ≃ₗ[K] Cochain K L₂ n where
  toFun φ := φ.compLinearMap e.symm.toLinearEquiv.toLinearMap
  invFun ψ := ψ.compLinearMap e.toLinearEquiv.toLinearMap
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  left_inv φ := by
    ext v; change φ (fun i ↦ e.symm (e (v i))) = φ v; simp
  right_inv ψ := by
    ext v; change ψ (fun i ↦ e (e.symm (v i))) = ψ v; simp

private theorem cochainEquivOfLieEquiv_apply {K : Type*} [CommRing K]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) (n : ℕ) (φ : Cochain K L₁ n) (v : Fin n → L₂) :
    cochainEquivOfLieEquiv e n φ v = φ (fun i ↦ e.symm (v i)) := rfl

private theorem cochainEquivOfLieEquiv_ceDiff {K : Type*} [CommRing K]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) (n : ℕ) (φ : Cochain K L₁ n) :
    ceDiff K L₂ n (cochainEquivOfLieEquiv e n φ) =
      cochainEquivOfLieEquiv e (n + 1) (ceDiff K L₁ n φ) := by
  cases n with
  | zero => simp [ceDiff_zero]
  | succ m =>
    ext v
    rw [cochainEquivOfLieEquiv_apply, ceDiff_succ_apply, ceDiff_succ_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [cochainEquivOfLieEquiv_apply]
    exact congrArg φ (funext fun k ↦ Fin.cases (e.symm.map_lie _ _) (fun _ ↦ rfl) k)

private theorem map_cochainBidegree_cochainEquivOfLieEquiv {K : Type*} [CommRing K]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) (𝔤 : ℤ × ℤ → Submodule K L₁) (n : ℕ) (pq : ℤ × ℤ) :
    (cochainBidegree 𝔤 n pq).map (cochainEquivOfLieEquiv e n).toLinearMap =
      cochainBidegree (fun ab ↦ (𝔤 ab).map e.toLinearEquiv.toLinearMap) n pq := by
  ext ψ
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_cochainBidegree_iff]
  constructor
  · rintro ⟨φ, hφ, rfl⟩ d v hv hd
    rw [cochainEquivOfLieEquiv_apply]
    refine hφ d (fun i ↦ e.symm (v i)) (fun i ↦ ?_) hd
    obtain ⟨u, hu, huv⟩ := hv i
    have hu' : e.symm (v i) = u := by rw [← huv]; exact e.symm_apply_apply u
    exact hu' ▸ hu
  · intro hψ
    refine ⟨(cochainEquivOfLieEquiv e n).symm ψ, ?_,
      (cochainEquivOfLieEquiv e n).apply_symm_apply ψ⟩
    intro d u hu hd
    change ψ (fun i ↦ e (u i)) = 0
    exact hψ d (fun i ↦ e (u i)) (fun i ↦ ⟨u i, hu i, rfl⟩) hd

private theorem cohomologySubspace_one_map_eq_bot {K : Type*} [Field K]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) {𝔤 : ℤ × ℤ → Submodule K L₁} {pq : ℤ × ℤ}
    (hbot : cohomologySubspace 𝔤 1 pq = ⊥) :
    cohomologySubspace (fun ab ↦ (𝔤 ab).map e.toLinearEquiv.toLinearMap) 1 pq = ⊥ := by
  rw [cohomologySubspace_one_eq_bot_iff] at hbot ⊢
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  obtain ⟨hψ_bd, hψ_coc⟩ := mem_cocycleBidegree_iff.mp hψ
  rw [← map_cochainBidegree_cochainEquivOfLieEquiv e 𝔤 1 pq] at hψ_bd
  obtain ⟨φ, hφ_bd, rfl⟩ := hψ_bd
  simp only [LinearEquiv.coe_toLinearMap] at hψ_coc ⊢
  have hφ_coc : ceDiff K L₁ 1 φ = 0 := by
    apply (cochainEquivOfLieEquiv e 2).injective
    rw [← cochainEquivOfLieEquiv_ceDiff, hψ_coc, _root_.map_zero]
  have hφ0 : φ = 0 := by
    have hm : φ ∈ cocycleBidegree 𝔤 1 pq := mem_cocycleBidegree_iff.mpr ⟨hφ_bd, hφ_coc⟩
    rw [hbot] at hm
    exact (Submodule.mem_bot K).mp hm
  rw [hφ0, _root_.map_zero]

private theorem cohomologySubspace_succ_map_eq_bot {K : Type*} [Field K]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    [FiniteDimensional K L₁] (e : L₁ ≃ₗ⁅K⁆ L₂) {𝔤 : ℤ × ℤ → Submodule K L₁}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) (h𝔤₂ : IsBigradedLieAlgebra K
      (fun ab ↦ (𝔤 ab).map e.toLinearEquiv.toLinearMap))
    {m : ℕ} {pq : ℤ × ℤ} (hbot : cohomologySubspace 𝔤 (m + 1) pq = ⊥) :
    cohomologySubspace (fun ab ↦ (𝔤 ab).map e.toLinearEquiv.toLinearMap) (m + 1) pq = ⊥ := by
  have _ : FiniteDimensional K L₂ := Module.Finite.equiv e.toLinearEquiv
  rw [cohomologySubspace_succ_eq_bot_iff h𝔤 m pq] at hbot
  rw [cohomologySubspace_succ_eq_bot_iff h𝔤₂ m pq]
  intro ψ hψ
  obtain ⟨hψ_bd, hψ_coc⟩ := mem_cocycleBidegree_iff.mp hψ
  rw [← map_cochainBidegree_cochainEquivOfLieEquiv e 𝔤 (m + 1) pq] at hψ_bd
  obtain ⟨φ, hφ_bd, rfl⟩ := hψ_bd
  simp only [LinearEquiv.coe_toLinearMap] at hψ_coc ⊢
  have hφ_coc : ceDiff K L₁ (m + 1) φ = 0 := by
    apply (cochainEquivOfLieEquiv e (m + 2)).injective
    rw [← cochainEquivOfLieEquiv_ceDiff, hψ_coc, _root_.map_zero]
  obtain ⟨η, hη_bd, hη_eq⟩ := hbot φ (mem_cocycleBidegree_iff.mpr ⟨hφ_bd, hφ_coc⟩)
  refine ⟨cochainEquivOfLieEquiv e m η, ?_, ?_⟩
  · rw [← map_cochainBidegree_cochainEquivOfLieEquiv e 𝔤 m pq]
    exact ⟨η, hη_bd, rfl⟩
  · rw [cochainEquivOfLieEquiv_ceDiff, hη_eq]

private theorem isRealBigradedLieAlgebra_map_of_lieEquiv
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
    {conj₁ : Conjugation L₁} {conj₂ : Conjugation L₂} (e : L₁ ≃ₗ⁅ℂ⁆ L₂)
    (hconj : ∀ x : L₁, e (conj₁.toEquiv x) = conj₂.toEquiv (e x))
    {𝔤 : ℤ × ℤ → Submodule ℂ L₁} (h𝔤 : IsRealBigradedLieAlgebra conj₁ 𝔤) :
    IsRealBigradedLieAlgebra conj₂ (fun pq ↦ (𝔤 pq).map e.toLinearEquiv.toLinearMap) where
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LinearMap.iSupIndep_map e.toLinearEquiv.toLinearMap e.injective
      h𝔤.isInternal.submodule_iSupIndep, ?_⟩
    rw [← Submodule.map_iSup, h𝔤.isInternal.submodule_iSup_eq_top, Submodule.map_top,
      LinearEquiv.range]
  lie_mem pq rs x y hx hy := by
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨⁅u, v⁆, h𝔤.lie_mem pq rs u v hu hv, e.map_lie u v⟩
  map_lie x y := by
    obtain ⟨u, rfl⟩ := e.surjective x; obtain ⟨v, rfl⟩ := e.surjective y
    change conj₂.toEquiv ⁅e u, e v⁆ = ⁅conj₂.toEquiv (e u), conj₂.toEquiv (e v)⁆
    rw [← e.map_lie, ← hconj, ← hconj, ← hconj, h𝔤.map_lie, e.map_lie]
  map_conj pq := by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨conj₁.toEquiv u, ?_, hconj u⟩
      rw [← h𝔤.map_conj pq]
      exact ⟨u, hu, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rw [← h𝔤.map_conj pq] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact ⟨e u, ⟨u, hu, rfl⟩, (hconj u).symm⟩

private theorem hasNegativeBidegrees_map_of_lieEquiv
    {K : Type*} [Field K] {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] (e : L₁ ≃ₗ⁅K⁆ L₂)
    {𝔤 : ℤ × ℤ → Submodule K L₁} (hneg : HasNegativeBidegrees 𝔤) :
    HasNegativeBidegrees (fun pq ↦ (𝔤 pq).map e.toLinearEquiv.toLinearMap) := by
  rw [hasNegativeBidegrees_iff]
  intro pq hnot
  rw [hasNegativeBidegrees_iff.mp hneg pq hnot, Submodule.map_bot]

private theorem hasMorganCohomologyWeights_map_of_lieEquiv
    {K : Type*} [Field K] {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] [FiniteDimensional K L₁]
    (e : L₁ ≃ₗ⁅K⁆ L₂) {𝔤 : ℤ × ℤ → Submodule K L₁} (h𝔤 : IsBigradedLieAlgebra K 𝔤)
    (h𝔤₂ : IsBigradedLieAlgebra K (fun ab ↦ (𝔤 ab).map e.toLinearEquiv.toLinearMap))
    (hmorgan : HasMorganCohomologyWeights 𝔤) :
    HasMorganCohomologyWeights (fun pq ↦ (𝔤 pq).map e.toLinearEquiv.toLinearMap) :=
  hasMorganCohomologyWeights_iff.mpr
    ⟨fun _ hpq ↦ cohomologySubspace_one_map_eq_bot e
       ((hasMorganCohomologyWeights_iff.mp hmorgan).1 _ hpq),
     fun _ hpq ↦ cohomologySubspace_succ_map_eq_bot e h𝔤 h𝔤₂
       ((hasMorganCohomologyWeights_iff.mp hmorgan).2 _ hpq)⟩

private noncomputable def complexificationLinearEquivOfRatForm
    {𝔤ℚ 𝔤ℝ : Type*} [LieRing 𝔤ℚ] [LieAlgebra ℚ 𝔤ℚ] [LieRing 𝔤ℝ] [LieAlgebra ℝ 𝔤ℝ]
    (eℝ : (ℝ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℝ⁆ 𝔤ℝ) : (ℂ ⊗[ℚ] 𝔤ℚ) ≃ₗ[ℂ] (ℂ ⊗[ℝ] 𝔤ℝ) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ 𝔤ℚ).symm.trans
    (LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] 𝔤ℚ) 𝔤ℝ eℝ.toLinearEquiv)

/-- Canonical complexified Lie algebra isomorphism `(ℂ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔤ℝ)` induced by a
real Lie algebra isomorphism `eℝ : (ℝ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℝ⁆ 𝔤ℝ`. -/
noncomputable def complexificationLieEquivOfRatForm
    {𝔤ℚ 𝔤ℝ : Type*} [LieRing 𝔤ℚ] [LieAlgebra ℚ 𝔤ℚ] [LieRing 𝔤ℝ] [LieAlgebra ℝ 𝔤ℝ]
    (eℝ : (ℝ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℝ⁆ 𝔤ℝ) : (ℂ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔤ℝ) :=
  { complexificationLinearEquivOfRatForm eℝ with
    map_lie' := by
      intro x y
      change complexificationLinearEquivOfRatForm eℝ ⁅x, y⁆ =
        ⁅complexificationLinearEquivOfRatForm eℝ x, complexificationLinearEquivOfRatForm eℝ y⁆
      have htmul : ∀ (z : ℂ) (a : 𝔤ℚ),
          complexificationLinearEquivOfRatForm eℝ (z ⊗ₜ[ℚ] a) =
            z ⊗ₜ[ℝ] eℝ ((1 : ℝ) ⊗ₜ[ℚ] a) := by
        intro z a
        simp [complexificationLinearEquivOfRatForm]
      induction x using TensorProduct.inductionOn with
      | tmul z₁ a =>
        induction y using TensorProduct.inductionOn with
        | tmul z₂ b =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, htmul, htmul, htmul,
            LieAlgebra.ExtendScalars.bracket_tmul, ← eℝ.map_lie,
            LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
        | add y₁ y₂ hy₁ hy₂ => rw [lie_add, map_add, map_add, lie_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => rw [add_lie, map_add, map_add, add_lie, hx₁, hx₂] }

/-- Action of `complexificationLieEquivOfRatForm` on a pure tensor `z ⊗ₜ[ℚ] a`. -/
@[simp]
theorem complexificationLieEquivOfRatForm_tmul
    {𝔤ℚ 𝔤ℝ : Type*} [LieRing 𝔤ℚ] [LieAlgebra ℚ 𝔤ℚ] [LieRing 𝔤ℝ] [LieAlgebra ℝ 𝔤ℝ]
    (eℝ : (ℝ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℝ⁆ 𝔤ℝ) (z : ℂ) (a : 𝔤ℚ) :
    complexificationLieEquivOfRatForm eℝ (z ⊗ₜ[ℚ] a) = z ⊗ₜ[ℝ] eℝ ((1 : ℝ) ⊗ₜ[ℚ] a) := by
  change complexificationLinearEquivOfRatForm eℝ (z ⊗ₜ[ℚ] a) = z ⊗ₜ[ℝ] eℝ ((1 : ℝ) ⊗ₜ[ℚ] a)
  simp [complexificationLinearEquivOfRatForm]

/-- `complexificationLieEquivOfRatForm` intertwines rational lattice conjugation on `ℂ ⊗[ℚ] 𝔤ℚ`
with the canonical complexification conjugation on `ℂ ⊗[ℝ] 𝔤ℝ`. -/
theorem complexificationLieEquivOfRatForm_commutes_conj
    {𝔤ℚ 𝔤ℝ : Type*} [LieRing 𝔤ℚ] [LieAlgebra ℚ 𝔤ℚ] [LieRing 𝔤ℝ] [LieAlgebra ℝ 𝔤ℝ]
    (eℝ : (ℝ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℝ⁆ 𝔤ℝ) (x : ℂ ⊗[ℚ] 𝔤ℚ) :
    complexificationLieEquivOfRatForm eℝ
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ 𝔤ℚ)).toEquiv x) =
      (complexificationConjugation 𝔤ℝ).toEquiv (complexificationLieEquivOfRatForm eℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    rw [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
      complexificationLieEquivOfRatForm_tmul, complexificationLieEquivOfRatForm_tmul,
      complexificationConjugation_toEquiv_tmul]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, map_add, map_add, map_add, hx₁, hx₂]

end BigradedTransport

/-! ### 3. Morgan mixed Hodge structures on real Lie algebras -/

section MorganMHS

universe u v
/-- A real Lie algebra `𝔤ℝ` **admits a Morgan mixed Hodge structure** when it has a
finite-dimensional rational form `𝔤ℚ` (`ℝ ⊗[ℚ] 𝔤ℚ ≃ₗ⁅ℝ⁆ 𝔤ℝ`) equipped with a Lie-compatible mixed
Hodge structure satisfying Morgan's negative-weight and Hodge bounds (`WQ (-1) = ⊤`, `F 1 = ⊥`)
and Morgan's cohomology weight condition `(W)` on `H¹` and `H²` of `ℂ ⊗[ℚ] 𝔤ℚ`. -/
@[expose] def AdmitsMorganMixedHodgeStructure (𝔤ℝ : Type u) [LieRing 𝔤ℝ] [LieAlgebra ℝ 𝔤ℝ] : Prop :=
  ∃ (𝔤ℚ : Type) (_ : LieRing 𝔤ℚ) (_ : LieAlgebra ℚ 𝔤ℚ) (_ : FiniteDimensional ℚ 𝔤ℚ)
    (_eℝ : (ℝ ⊗[ℚ] 𝔤ℚ) ≃ₗ⁅ℝ⁆ 𝔤ℝ)
    (mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ)
      (isBaseChange_ratTensorMap ℂ 𝔤ℚ)),
      MixedHodgeStructure.IsLieCompatible mhs ∧
      mhs.WQ (-1) = ⊤ ∧
      mhs.F 1 = ⊥ ∧
      LieAlgebra.TrivialCohomology.HasMorganCohomologyWeights mhs.realSplittingFamily

/-- `AdmitsMorganMixedHodgeStructure` is invariant under real Lie algebra isomorphism. -/
theorem admitsMorganMixedHodgeStructure_iff_of_lieEquiv
    {𝔤₁ : Type u} {𝔤₂ : Type v} [LieRing 𝔤₁] [LieAlgebra ℝ 𝔤₁] [LieRing 𝔤₂] [LieAlgebra ℝ 𝔤₂]
    (e : 𝔤₁ ≃ₗ⁅ℝ⁆ 𝔤₂) :
    AdmitsMorganMixedHodgeStructure 𝔤₁ ↔ AdmitsMorganMixedHodgeStructure 𝔤₂ := by
  constructor
  · rintro ⟨𝔤ℚ, hLR, hLA, hFD, eℝ, mhs, hlie, hW, hF, hM⟩
    exact ⟨𝔤ℚ, hLR, hLA, hFD, eℝ.trans e, mhs, hlie, hW, hF, hM⟩
  · rintro ⟨𝔤ℚ, hLR, hLA, hFD, eℝ, mhs, hlie, hW, hF, hM⟩
    exact ⟨𝔤ℚ, hLR, hLA, hFD, eℝ.trans e.symm, mhs, hlie, hW, hF, hM⟩

/-- **Morgan's real-splitting bigrading corollary**: every real Lie algebra admitting a Morgan
mixed Hodge structure induces a `ℤ × ℤ`-bigrading on its complexification `ℂ ⊗[ℝ] 𝔤ℝ` compatible
with the Lie bracket and `complexificationConjugation 𝔤ℝ`, supported strictly in negative
bidegrees (`p ≤ 0`, `q ≤ 0`, `p + q ≤ -1`), and satisfying both Morgan's weight condition `(W)` and
Hodge dimension symmetry `(H)` on `ℂ ⊗[ℝ] 𝔤ℝ` and its Chevalley–Eilenberg cohomology. -/
theorem AdmitsMorganMixedHodgeStructure.exists_realBigradedLieAlgebra
    {𝔤ℝ : Type u} [LieRing 𝔤ℝ] [LieAlgebra ℝ 𝔤ℝ]
    (h : AdmitsMorganMixedHodgeStructure 𝔤ℝ) :
    ∃ 𝔤 : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℝ] 𝔤ℝ),
      LieAlgebra.TrivialCohomology.IsRealBigradedLieAlgebra (complexificationConjugation 𝔤ℝ) 𝔤 ∧
      LieAlgebra.TrivialCohomology.HasNegativeBidegrees 𝔤 ∧
      LieAlgebra.TrivialCohomology.HasMorganCohomologyWeights 𝔤 ∧
      (∀ pq : ℤ × ℤ, Module.finrank ℂ (𝔤 pq) = Module.finrank ℂ (𝔤 pq.swap)) ∧
      (∀ (n : ℕ) (pq : ℤ × ℤ),
        Module.finrank ℂ (LieAlgebra.TrivialCohomology.cohomologySubspace 𝔤 n pq) =
          Module.finrank ℂ (LieAlgebra.TrivialCohomology.cohomologySubspace 𝔤 n pq.swap)) := by
  obtain ⟨𝔤ℚ, _, _, _, eℝ, mhs, hlie, hW, hF, hM⟩ := h
  let eℂ := complexificationLieEquivOfRatForm eℝ
  let 𝔤 : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℝ] 𝔤ℝ) :=
    fun pq ↦ (mhs.realSplittingFamily pq).map eℂ.toLinearEquiv.toLinearMap
  have hrealℚ := hlie.isRealBigradedLieAlgebra
  have hreal : LieAlgebra.TrivialCohomology.IsRealBigradedLieAlgebra
      (complexificationConjugation 𝔤ℝ) 𝔤 :=
    isRealBigradedLieAlgebra_map_of_lieEquiv eℂ
      (complexificationLieEquivOfRatForm_commutes_conj eℝ) hrealℚ
  have hneg : LieAlgebra.TrivialCohomology.HasNegativeBidegrees 𝔤 :=
    hasNegativeBidegrees_map_of_lieEquiv eℂ
      (MixedHodgeStructure.hasNegativeBidegrees_realSplittingFamily mhs hW hF)
  have hmorgan : LieAlgebra.TrivialCohomology.HasMorganCohomologyWeights 𝔤 :=
    hasMorganCohomologyWeights_map_of_lieEquiv eℂ hrealℚ.toIsBigradedLieAlgebra
      hreal.toIsBigradedLieAlgebra hM
  exact ⟨𝔤, hreal, hneg, hmorgan,
    fun pq ↦ LieAlgebra.TrivialCohomology.finrank_bigrading_swap hreal pq,
    fun n pq ↦ LieAlgebra.TrivialCohomology.finrank_cohomologySubspace_swap hreal n pq⟩

end MorganMHS

/-! ### 4. Quasi-projective fundamental groups and Morgan's Malcev property -/

section MorganMalcevProperty

/-- A group `Γ` is a **quasi-projective fundamental group** if it is isomorphic to the topological
fundamental group `π₁(X^{an}, x)` of some smooth quasi-projective complex variety `X` at some
basepoint `x : X.Analytification ℂ`. -/
@[expose] def IsQuasiProjectiveFundamentalGroup (Γ : Type*) [Group Γ] : Prop :=
  ∃ (X : Scheme.{0}) (_ : Scheme.Over X (Spec (.of ℂ)))
    (_ : X.IsSmoothVarietyOver ℂ) (_ : X.IsQuasiProjectiveVarietyOver ℂ)
    (x : X.Analytification ℂ),
    Nonempty (FundamentalGroup (X.Analytification ℂ) x ≃* Γ)

/-- `IsQuasiProjectiveFundamentalGroup` is invariant under group isomorphism. -/
theorem isQuasiProjectiveFundamentalGroup_iff_of_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) :
    IsQuasiProjectiveFundamentalGroup Γ₁ ↔ IsQuasiProjectiveFundamentalGroup Γ₂ := by
  constructor
  · rintro ⟨X, oX, hSm, hQP, x, ⟨eπ⟩⟩; exact ⟨X, oX, hSm, hQP, x, ⟨eπ.trans e⟩⟩
  · rintro ⟨X, oX, hSm, hQP, x, ⟨eπ⟩⟩; exact ⟨X, oX, hSm, hQP, x, ⟨eπ.trans e.symm⟩⟩

/-- **Morgan's Malcev Mixed Hodge Property** for a real Lie group `G`: whenever a uniform lattice
`Γ ≤ G` is a quasi-projective fundamental group, the Lie algebra `LeftInvariantDerivation I G`
admits a Morgan mixed Hodge structure. -/
@[expose] def HasMorganMalcevProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] : Prop :=
  ∀ (Γ : Subgroup G) [Γ.IsUniformLattice],
    IsQuasiProjectiveFundamentalGroup Γ →
      AdmitsMorganMixedHodgeStructure (LeftInvariantDerivation I G)

end MorganMalcevProperty

/-! ### 5. Base-case witnesses (`k = 1, 2, 3` and `Spec ℂ`) -/

section BaseCases

open LieAlgebra.TrivialCohomology

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma subsingleton_upperUnitriangularGroup_fin1 :
    Subsingleton (TauCeti.upperUnitriangularGroup (Fin 1) ℝ) :=
  ⟨fun g h ↦ Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    rw [TauCeti.UpperUnitriangularGroup.apply_diag g,
      TauCeti.UpperUnitriangularGroup.apply_diag h]))⟩

private def strictUpperTriangularCoordEquiv (R : Type*) [CommRing R] (k : ℕ) :
    TauCeti.strictUpperTriangular R (Fin k) ≃ₗ[R] ({p : Fin k × Fin k // p.1 < p.2} → R) where
  toFun A p := (A : Matrix (Fin k) (Fin k) R) p.1.1 p.1.2
  invFun g :=
    ⟨Matrix.of fun i j ↦ if h : i < j then g ⟨(i, j), h⟩ else 0,
      TauCeti.mem_strictUpperTriangular_iff.mpr fun _ _ hij ↦ dite_eq_right (not_lt.mpr hij)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases hij : i < j
    · simp [hij]
    · simp [hij, TauCeti.mem_strictUpperTriangular_iff.mp A.2 i j (not_lt.mp hij)]
  right_inv g := funext fun _ ↦ dite_eq_left _

private noncomputable def strictUpperTriangularExtendLinearEquiv (S : Type*) [CommRing S]
    [Algebra ℚ S] (k : ℕ) :
    (S ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin k)) ≃ₗ[S]
      TauCeti.strictUpperTriangular S (Fin k) :=
  ((LinearEquiv.baseChange ℚ S _ _ (strictUpperTriangularCoordEquiv ℚ k)).trans
    (TensorProduct.piScalarRight ℚ S S ({p : Fin k × Fin k // p.1 < p.2}))).trans
    (strictUpperTriangularCoordEquiv S k).symm

private theorem strictUpperTriangularExtendLinearEquiv_tmul (S : Type*) [CommRing S]
    [Algebra ℚ S] (k : ℕ) (s : S) (A : TauCeti.strictUpperTriangular ℚ (Fin k)) :
    (strictUpperTriangularExtendLinearEquiv S k (s ⊗ₜ[ℚ] A) : Matrix (Fin k) (Fin k) S) =
      s • A.1.map (algebraMap ℚ S) := by
  ext i j
  simp only [strictUpperTriangularExtendLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  change (if h : i < j then
      (TensorProduct.piScalarRight ℚ S S ({p : Fin k × Fin k // p.1 < p.2}))
        (s ⊗ₜ[ℚ] strictUpperTriangularCoordEquiv ℚ k A) ⟨(i, j), h⟩ else 0) =
    s * algebraMap ℚ S (A.1 i j)
  by_cases hij : i < j
  · simp only [hij, ↓reduceDIte, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_comm]
    rfl
  · simp [hij, TauCeti.mem_strictUpperTriangular_iff.mp A.2 i j (not_lt.mp hij)]

private noncomputable def strictUpperTriangularExtendEquiv (S : Type*) [CommRing S] [Algebra ℚ S]
    (k : ℕ) :
    (S ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin k)) ≃ₗ⁅S⁆
      TauCeti.strictUpperTriangular S (Fin k) :=
  { strictUpperTriangularExtendLinearEquiv S k with
    map_lie' := by
      intro x y
      change strictUpperTriangularExtendLinearEquiv S k ⁅x, y⁆ =
        ⁅strictUpperTriangularExtendLinearEquiv S k x,
          strictUpperTriangularExtendLinearEquiv S k y⁆
      induction x using TensorProduct.inductionOn with
      | tmul s₁ A =>
        induction y using TensorProduct.inductionOn with
        | tmul s₂ B =>
          apply Subtype.ext
          rw [LieAlgebra.ExtendScalars.bracket_tmul,
            strictUpperTriangularExtendLinearEquiv_tmul]
          change (s₁ * s₂) • (A.1 * B.1 - B.1 * A.1).map (algebraMap ℚ S) =
            (strictUpperTriangularExtendLinearEquiv S k (s₁ ⊗ₜ[ℚ] A) : Matrix (Fin k) (Fin k) S) *
              (strictUpperTriangularExtendLinearEquiv S k (s₂ ⊗ₜ[ℚ] B) :
                Matrix (Fin k) (Fin k) S) -
            (strictUpperTriangularExtendLinearEquiv S k (s₂ ⊗ₜ[ℚ] B) : Matrix (Fin k) (Fin k) S) *
              (strictUpperTriangularExtendLinearEquiv S k (s₁ ⊗ₜ[ℚ] A) :
                Matrix (Fin k) (Fin k) S)
          have hsub : (A.1 * B.1 - B.1 * A.1).map (algebraMap ℚ S) =
              (A.1 * B.1).map (algebraMap ℚ S) - (B.1 * A.1).map (algebraMap ℚ S) := by
            ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
          rw [strictUpperTriangularExtendLinearEquiv_tmul,
            strictUpperTriangularExtendLinearEquiv_tmul, hsub, Matrix.map_mul, Matrix.map_mul,
            smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s₂ s₁, smul_sub]
        | add y₁ y₂ hy₁ hy₂ => rw [lie_add, map_add, map_add, lie_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => rw [add_lie, map_add, map_add, add_lie, hx₁, hx₂] }

private theorem strictUpperTriangularExtendEquiv_tmul (S : Type*) [CommRing S] [Algebra ℚ S]
    (k : ℕ) (s : S) (A : TauCeti.strictUpperTriangular ℚ (Fin k)) :
    (strictUpperTriangularExtendEquiv S k (s ⊗ₜ[ℚ] A) : Matrix (Fin k) (Fin k) S) =
      s • A.1.map (algebraMap ℚ S) :=
  strictUpperTriangularExtendLinearEquiv_tmul S k s A

/-- **Base Case 1a (`k = 1`, trivial `0`-dimensional Lie algebra)**: `𝔫_1(ℝ)` admits a Morgan mixed
Hodge structure. -/
theorem admitsMorganMixedHodgeStructure_strictUpperTriangular_fin1 :
    AdmitsMorganMixedHodgeStructure (TauCeti.strictUpperTriangular ℝ (Fin 1)) := by
  have hsubQ : Subsingleton (TauCeti.strictUpperTriangular ℚ (Fin 1)) :=
    ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      rw [TauCeti.apply_diag_eq_zero_of_mem_strictUpperTriangular A.2,
        TauCeti.apply_diag_eq_zero_of_mem_strictUpperTriangular B.2])⟩
  have hsubC : Subsingleton (ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 1)) :=
    ⟨fun x y ↦ by
      have h0 : ∀ t : ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 1), t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul z a => rw [Subsingleton.elim a 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [h0 x, h0 y]⟩
  let hs : HodgeStructure (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 1)))
      (-2) :=
    { F := fun _ ↦ ⊥
      F_antitone := fun _ _ _ ↦ le_rfl
      F_top := ⟨0, Subsingleton.elim _ _⟩
      opposed := fun _ ↦ ⟨by simp, by rw [codisjoint_iff]; exact Subsingleton.elim _ _⟩ }
  let mhs := MixedHodgeStructure.ofPure
    (isBaseChange_restrictScalars_id ℤ ℚ (TauCeti.strictUpperTriangular ℚ (Fin 1)))
    (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 1))) hs
  refine ⟨TauCeti.strictUpperTriangular ℚ (Fin 1), inferInstance, inferInstance, inferInstance,
    strictUpperTriangularExtendEquiv ℝ 1, mhs,
    ⟨fun _ _ _ _ _ _ ↦ by rw [Subsingleton.elim ⁅_, _⁆ 0]; exact zero_mem _,
     fun _ _ _ _ _ _ ↦ by rw [Subsingleton.elim ⁅_, _⁆ 0]; exact zero_mem _⟩,
    by rw [MixedHodgeStructure.ofPure_WQ,
      concentratedWeightFiltration_of_le (by omega : (-2 : ℤ) ≤ -1)],
    by rw [MixedHodgeStructure.ofPure_F], ?_⟩
  refine hasMorganCohomologyWeights_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [cohomologySubspace_one_eq_bot_iff, Submodule.eq_bot_iff]
    intro φ _
    ext v
    have hv : v = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hv]
    exact φ.map_coord_zero 0 rfl
  · rw [Submodule.eq_bot_iff]
    intro c _
    obtain ⟨z, rfl⟩ := (coboundary ℂ
      (ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 1)) 2).mkQ_surjective c
    have hz : z = 0 := Subtype.ext <| by
      ext v
      have hv : v = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
      rw [hv]
      exact z.1.map_coord_zero 0 rfl
    rw [hz, _root_.map_zero]

private def strictUpperTriangularFin2Equiv (R : Type*) [CommRing R] :
    TauCeti.strictUpperTriangular R (Fin 2) ≃ₗ[R] R where
  toFun A := (A : Matrix (Fin 2) (Fin 2) R) 0 1
  invFun r := ⟨Matrix.single 0 1 r, TauCeti.single_mem_strictUpperTriangular (by decide) r⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := Subtype.ext (Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [TauCeti.mem_strictUpperTriangular_iff.mp A.2])
  right_inv _ := by simp

private theorem strictUpperTriangular_fin2_bracket_eq_zero {R : Type*} [CommRing R]
    (A B : TauCeti.strictUpperTriangular R (Fin 2)) : ⁅A, B⁆ = 0 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two,
      TauCeti.mem_strictUpperTriangular_iff.mp A.2, TauCeti.mem_strictUpperTriangular_iff.mp B.2]

private theorem complexTensor_fin2_bracket_eq_zero {R : Type*} [CommRing R] [Algebra R ℂ]
    (x y : ℂ ⊗[R] TauCeti.strictUpperTriangular R (Fin 2)) : ⁅x, y⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul z₁ a =>
    induction y using TensorProduct.inductionOn with
    | tmul z₂ b =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, strictUpperTriangular_fin2_bracket_eq_zero,
        TensorProduct.tmul_zero]
    | add _ _ hy₁ hy₂ => rw [lie_add, hy₁, hy₂, add_zero]
  | add _ _ hx₁ hx₂ => rw [add_lie, hx₁, hx₂, add_zero]

/-- **Base Case 1b (`k = 2`, abelian `1`-dimensional Lie algebra)**: `𝔫_2(ℝ) ≃ ℝ` admits a Morgan
mixed Hodge structure via the pure Tate structure `ℚ(1)` of weight `-2` (bidegree `(-1, -1)`),
realizing the `H¹_{1,1}` component of `𝔾_{m,ℂ}`. -/
theorem admitsMorganMixedHodgeStructure_strictUpperTriangular_fin2 :
    AdmitsMorganMixedHodgeStructure (TauCeti.strictUpperTriangular ℝ (Fin 2)) := by
  let eC : (ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 2)) ≃ₗ[ℂ] ℂ :=
    (LinearEquiv.baseChange ℚ ℂ _ _ (strictUpperTriangularFin2Equiv ℚ)).trans
      (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ)
  have heC_conj : ∀ x, eC ((latticeConjugation (isBaseChange_ratTensorMap ℂ _)).toEquiv x) =
      (latticeConjugation isBaseChange_tateLatticeMap).toEquiv (eC x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul z a =>
      simp only [eC, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.rid_tmul, latticeConjugation_toEquiv_apply,
        latticeConj_ratTensorMap_tmul, latticeConj_tateLatticeMap, Algebra.smul_def, map_mul,
        eq_ratCast, map_ratCast]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  let hs : HodgeStructure (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 2)))
      (-2) := (show -(2 * (1 : ℤ)) = -2 by norm_num) ▸ (tate 1).comap eC heC_conj
  let mhs := MixedHodgeStructure.ofPure
    (isBaseChange_restrictScalars_id ℤ ℚ (TauCeti.strictUpperTriangular ℚ (Fin 2)))
    (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 2))) hs
  have hF1 : mhs.F 1 = ⊥ := by
    rw [MixedHodgeStructure.ofPure_F]
    ext x
    change x ∈ ((tate 1).comap eC heC_conj).F 1 ↔ x ∈ (⊥ : Submodule ℂ _)
    rw [HodgeStructureOn.comap_F, Submodule.mem_comap, tate_F,
      ite_eq_right (by omega : ¬ (1 : ℤ) ≤ -1), Submodule.mem_bot, Submodule.mem_bot,
      LinearEquiv.coe_coe, map_eq_zero_iff _ eC.injective]
  have hreal_neg11 : mhs.realSplitting (-1) (-1) = ⊤ := by
    rw [MixedHodgeStructure.ofPure_realSplitting_eq_deligneSplitting,
      MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq _ _ hs (by omega)]
    ext x
    change x ∈ ((tate 1).comap eC heC_conj).piece (-1) ↔ x ∈ (⊤ : Submodule ℂ _)
    rw [HodgeStructureOn.comap_piece, Submodule.mem_comap, tate_piece, ite_eq_left rfl]; simp
  refine ⟨TauCeti.strictUpperTriangular ℚ (Fin 2), inferInstance, inferInstance, inferInstance,
    strictUpperTriangularExtendEquiv ℝ 2, mhs,
    ⟨fun _ _ _ _ _ _ ↦ by rw [strictUpperTriangular_fin2_bracket_eq_zero]; exact zero_mem _,
     fun _ _ _ _ _ _ ↦ by rw [complexTensor_fin2_bracket_eq_zero]; exact zero_mem _⟩,
    by rw [MixedHodgeStructure.ofPure_WQ,
      concentratedWeightFiltration_of_le (by omega : (-2 : ℤ) ≤ -1)],
    hF1, hasMorganCohomologyWeights_iff.mpr ⟨fun pq hpq ↦ ?_, fun _ _ ↦ ?_⟩⟩
  · rw [cohomologySubspace_one_eq_bot_iff, Submodule.eq_bot_iff]
    intro φ hφ
    have h11 : pq ≠ (1, 1) := fun h ↦ hpq (h ▸ (by simp : ((1, 1) : ℤ × ℤ) ∈ morganH1Weights))
    have hφ_bd := mem_cochainBidegree_iff.mp (mem_cocycleBidegree_iff.mp hφ).1
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    refine hφ_bd ![(-1, -1)] ![v 0] (fun i ↦ by
      fin_cases i
      change v 0 ∈ mhs.realSplittingFamily (-1, -1)
      rw [MixedHodgeStructure.realSplittingFamily_apply, hreal_neg11]; exact Submodule.mem_top) ?_
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    intro heq
    exact h11 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
      simp at this <;> omega)
  · rw [Submodule.eq_bot_iff]
    intro c _
    obtain ⟨z, rfl⟩ := (coboundary ℂ
      (ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 2)) 2).mkQ_surjective c
    have hz : z = 0 := Subtype.ext <| by
      ext v
      have h0 : v 0 = (eC (v 0)) • eC.symm 1 := by apply eC.injective; simp
      have h1 : v 1 = (eC (v 1)) • eC.symm 1 := by apply eC.injective; simp
      have hv : v = ![eC (v 0) • eC.symm 1, eC (v 1) • eC.symm 1] := by
        ext i; fin_cases i <;> [exact h0; exact h1]
      rw [hv, cochain_two_smul_left, cochain_two_smul_right, cochain_two_diag, mul_zero, mul_zero]
      rfl
    rw [hz, _root_.map_zero]

/-- **Base Case 1c (`U_1(ℝ)` realized by `Spec ℂ`)**: the trivial `0`-dimensional real Lie group
`U_1(ℝ)` has its unique uniform lattice `⊤` realized as `π₁((Spec ℂ)^{an}, x)` for the smooth
quasi-projective complex variety `Spec ℂ`. -/
theorem isQuasiProjectiveFundamentalGroup_upperUnitriangular_fin1_top :
    (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 1) ℝ)).IsUniformLattice ∧
    IsQuasiProjectiveFundamentalGroup
      (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 1) ℝ)) := by
  have hAff : (Spec (.of ℂ)).IsAffineVarietyOver ℂ := Scheme.isAffineVarietyOver_spec_self ℂ
  have hSm : (Spec (.of ℂ)).IsSmoothVarietyOver ℂ := by
    have _ : (Spec (.of ℂ)).IsVarietyOver ℂ := hAff.toIsVarietyOver; exact ⟨⟩
  have _ : Subsingleton (TauCeti.upperUnitriangularGroup (Fin 1) ℝ) :=
    subsingleton_upperUnitriangularGroup_fin1
  let x₀ : (Spec (.of ℂ)).Analytification ℂ := default
  have _ : Subsingleton (FundamentalGroup ((Spec (.of ℂ)).Analytification ℂ) x₀) := by
    refine ⟨fun p q ↦ ?_⟩
    have hpath : p.toPath = q.toPath := by
      refine Quotient.inductionOn₂ p.toPath q.toPath fun γ₁ γ₂ ↦ Quotient.sound ?_
      have heq : γ₁ = γ₂ := Path.ext (funext fun t ↦ Subsingleton.elim (γ₁ t) (γ₂ t))
      exact heq ▸ ⟨Path.Homotopy.refl γ₁⟩
    exact CategoryTheory.End.ext hpath
  exact ⟨Subgroup.isUniformLattice_top_iff.mpr inferInstance, Spec (.of ℂ), inferInstance, hSm,
    inferInstance, x₀,
    ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
       right_inv := fun _ ↦ Subsingleton.elim _ _, map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩

/-! #### Heisenberg (`k = 3`) helpers and witness -/

private noncomputable def heisenbergDiagCoordEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v 0 + v 1, Complex.I * (v 0 - v 1), (-2 * Complex.I) * v 2]
  invFun w := ![(w 0 - Complex.I * w 1) / 2, (w 0 + Complex.I * w 1) / 2, w 2 / (-2 * Complex.I)]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    have h2I : (-2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i; fin_cases i
    · change (v 0 + v 1 - Complex.I * (Complex.I * (v 0 - v 1))) / 2 = v 0
      linear_combination -(v 0 / 2) * hI2 + (v 1 / 2) * hI2
    · change (v 0 + v 1 + Complex.I * (Complex.I * (v 0 - v 1))) / 2 = v 1
      linear_combination (v 0 / 2) * hI2 - (v 1 / 2) * hI2
    · change (-2 * Complex.I) * v 2 / (-2 * Complex.I) = v 2
      exact mul_div_cancel_left₀ _ h2I
  right_inv w := by
    have h2I : (-2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i; fin_cases i
    · change (w 0 - Complex.I * w 1) / 2 + (w 0 + Complex.I * w 1) / 2 = w 0; ring
    · change Complex.I * ((w 0 - Complex.I * w 1) / 2 - (w 0 + Complex.I * w 1) / 2) = w 1
      linear_combination -w 1 * hI2
    · change (-2 * Complex.I) * (w 2 / (-2 * Complex.I)) = w 2
      exact mul_div_cancel₀ _ h2I

private noncomputable def heisenbergDiagLinAut : TauCeti.heisenberg ℂ ≃ₗ[ℂ] TauCeti.heisenberg ℂ :=
  ((TauCeti.heisenbergEquivFun ℂ).trans heisenbergDiagCoordEquiv).trans
    (TauCeti.heisenbergEquivFun ℂ).symm

private theorem heisenbergDiagLinAut_apply (A : TauCeti.heisenberg ℂ) :
    heisenbergDiagLinAut A =
      ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 1 + (A : Matrix (Fin 3) (Fin 3) ℂ) 1 2) •
        TauCeti.heisenbergX ℂ +
      (Complex.I * ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 1 -
        (A : Matrix (Fin 3) (Fin 3) ℂ) 1 2)) • TauCeti.heisenbergY ℂ +
      ((-2 * Complex.I) * (A : Matrix (Fin 3) (Fin 3) ℂ) 0 2) • TauCeti.heisenbergZ ℂ := by
  simp [heisenbergDiagLinAut, heisenbergDiagCoordEquiv, TauCeti.heisenbergEquivFun_apply,
    TauCeti.heisenbergEquivFun_symm_apply]

private noncomputable def heisenbergDiagAut : TauCeti.heisenberg ℂ ≃ₗ⁅ℂ⁆ TauCeti.heisenberg ℂ :=
  { heisenbergDiagLinAut with
    map_lie' := by
      intro A B
      change heisenbergDiagLinAut ⁅A, B⁆ = ⁅heisenbergDiagLinAut A, heisenbergDiagLinAut B⁆
      have hcoord (C : TauCeti.heisenberg ℂ) :
          TauCeti.heisenbergEquivFun ℂ (heisenbergDiagLinAut C) =
            heisenbergDiagCoordEquiv (TauCeti.heisenbergEquivFun ℂ C) :=
        (TauCeti.heisenbergEquivFun ℂ).apply_symm_apply _
      have h01 (C : TauCeti.heisenberg ℂ) :
          (heisenbergDiagLinAut C : Matrix (Fin 3) (Fin 3) ℂ) 0 1 =
            (C : Matrix (Fin 3) (Fin 3) ℂ) 0 1 + (C : Matrix (Fin 3) (Fin 3) ℂ) 1 2 := by
        simpa [TauCeti.heisenbergEquivFun_apply, heisenbergDiagCoordEquiv] using
          congrFun (hcoord C) 0
      have h12 (C : TauCeti.heisenberg ℂ) :
          (heisenbergDiagLinAut C : Matrix (Fin 3) (Fin 3) ℂ) 1 2 =
            Complex.I * ((C : Matrix (Fin 3) (Fin 3) ℂ) 0 1 -
              (C : Matrix (Fin 3) (Fin 3) ℂ) 1 2) := by
        simpa [TauCeti.heisenbergEquivFun_apply, heisenbergDiagCoordEquiv] using
          congrFun (hcoord C) 1
      have hZ : heisenbergDiagLinAut (TauCeti.heisenbergZ ℂ) =
          (-2 * Complex.I) • TauCeti.heisenbergZ ℂ := by
        rw [heisenbergDiagLinAut_apply]; simp [TauCeti.coe_heisenbergZ]
      rw [TauCeti.lie_eq_smul_heisenbergZ A B, TauCeti.lie_eq_smul_heisenbergZ, map_smul, hZ,
        h01 A, h12 A, h01 B, h12 B, smul_smul]
      congr 1; ring }

private theorem realSplittingFamily_eq_of_isRealHodgeBigrading
    {𝔤ℚ : Type*} [AddCommGroup 𝔤ℚ] [Module ℚ 𝔤ℚ]
    {WQ : ℤ → Submodule ℚ 𝔤ℚ} {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] 𝔤ℚ)}
    {I : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] 𝔤ℚ)}
    (hHodge : IsHodgeBigrading (isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ)
      (isBaseChange_ratTensorMap ℂ 𝔤ℚ) WQ F I)
    (hconjI : ∀ pq : ℤ × ℤ,
      (I pq).map (latticeConj (isBaseChange_ratTensorMap ℂ 𝔤ℚ)) = I pq.swap)
    (hWtop : ∃ k, WQ k = ⊤) (hWbot : ∃ k, WQ k = ⊥)
    (hFtop : ∃ p, F p = ⊤) (hFbot : ∃ p, F p = ⊥) :
    (MixedHodgeStructure.ofIsHodgeBigrading hHodge hWtop hWbot hFtop hFbot).realSplittingFamily =
      I := by
  classical
  let hℚ := isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ
  let hℂ := isBaseChange_ratTensorMap ℂ 𝔤ℚ
  let mhs := MixedHodgeStructure.ofIsHodgeBigrading hHodge hWtop hWbot hFtop hFbot
  have hmhs_WQ (k : ℤ) : mhs.WQ k = WQ k :=
    congrFun (MixedHodgeStructure.ofIsHodgeBigrading_WQ hHodge hWtop hWbot hFtop hFbot) k
  have hmhs_F (p : ℤ) : mhs.F p = F p :=
    congrFun (MixedHodgeStructure.ofIsHodgeBigrading_F hHodge hWtop hWbot hFtop hFbot) p
  have hI_le (r s : ℤ) : I (r, s) ≤ mhs.deligneSplitting r s := fun x hx ↦ by
    rw [MixedHodgeStructure.mem_deligneSplitting_iff]
    have hWC_eq (k : ℤ) : mhs.WC k = rationalToComplexSubmodule hℚ hℂ (WQ k) := by
      rw [MixedHodgeStructure.WC_def, hmhs_WQ]
    refine ⟨by rw [hmhs_F]; exact hHodge.le_F le_rfl hx,
      by rw [hWC_eq]; exact hHodge.le_rationalToComplexSubmodule le_rfl hx,
      Submodule.mem_sup_left ⟨?_, by
        rw [hWC_eq]; exact hHodge.le_rationalToComplexSubmodule le_rfl hx⟩⟩
    change x ∈ mhs.conjF s
    rw [MixedHodgeStructure.mem_conjF_iff, hmhs_F]
    exact hHodge.le_F le_rfl (hconjI (r, s) ▸ Submodule.mem_map_of_mem hx)
  have hI_int : DirectSum.IsInternal I := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    obtain ⟨k, hk⟩ := hWtop
    refine ⟨hHodge.iSupIndep, eq_top_iff.mpr ?_⟩
    rw [← rationalToComplexSubmodule_top hℚ hℂ, ← hk, hHodge.rationalToComplexSubmodule_eq_iSup]
    exact iSup_le fun pq ↦ iSup_le fun _ ↦ le_iSup I pq
  have hdeligne_eq (p q : ℤ) : mhs.deligneSplitting p q = I (p, q) := by
    refine le_antisymm (fun x hx ↦ ?_) (hI_le p q)
    obtain ⟨v, hv⟩ := hI_int.surjective x
    have hv_zero (ab : ℤ × ℤ) (hab : ab ≠ (p, q)) : v ab = 0 := by
      have hI_le' (cd : ℤ × ℤ) : I cd ≤ mhs.deligneSplittingFamily cd := by
        rw [MixedHodgeStructure.deligneSplittingFamily_apply]; exact hI_le cd.1 cd.2
      have hx' : x ∈ mhs.deligneSplittingFamily (p, q) := by
        rw [MixedHodgeStructure.deligneSplittingFamily_apply]; exact hx
      have hsum : DirectSum.coeAddMonoidHom mhs.deligneSplittingFamily
          (DFinsupp.mapRange (fun cd (y : I cd) ↦ (⟨y.1, hI_le' cd y.2⟩ :
            mhs.deligneSplittingFamily cd)) (fun _ ↦ rfl) v) = x := by
        rw [← hv, DirectSum.coeAddMonoidHom_eq_dfinsuppSum,
          DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, DFinsupp.sum,
          Finset.sum_subset DFinsupp.support_mapRange]
        · exact Finset.sum_congr rfl fun _ _ ↦ rfl
        · intro cd _ hcd
          rw [DFinsupp.notMem_support_iff] at hcd
          exact congrArg (Subtype.val : mhs.deligneSplittingFamily cd → _) hcd
      have hsingle : DirectSum.coeAddMonoidHom mhs.deligneSplittingFamily
          (DFinsupp.single (p, q) (⟨x, hx'⟩ : mhs.deligneSplittingFamily (p, q))) = x :=
        DirectSum.coeAddMonoidHom_of mhs.deligneSplittingFamily (p, q) ⟨x, hx'⟩
      have hat := congrArg (fun f ↦ f ab)
        (mhs.isInternal_deligneSplittingFamily.injective (hsum.trans hsingle.symm))
      rw [DFinsupp.mapRange_apply, DFinsupp.single_eq_of_ne hab] at hat
      exact Subtype.ext (congrArg (Subtype.val : mhs.deligneSplittingFamily ab → _) hat)
    have hx_eq : x = (v (p, q)).1 := by
      rw [← hv, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      by_cases hmem : (p, q) ∈ v.support
      · exact Finset.sum_eq_single (p, q) (fun ab _ hab ↦ by rw [hv_zero ab hab]; rfl)
          (fun hnot ↦ absurd hmem hnot)
      · rw [DFinsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero]
        exact Finset.sum_eq_zero fun ab hab ↦ by rw [hv_zero ab (fun h ↦ hmem (h ▸ hab))]; rfl
    exact hx_eq ▸ (v (p, q)).2
  have hswap : mhs.swappedConj = latticeConj hℂ :=
    mhs.ext_of_deligneSplitting fun p q x hx ↦ by
      rw [mhs.swappedConj_of_mem hx]
      exact mhs.deligneProj_of_mem (by
        rw [hdeligne_eq] at hx ⊢; exact hconjI (p, q) ▸ Submodule.mem_map_of_mem hx)
  have hunip : mhs.realSplittingUnipotent = 1 := LinearMap.ext fun x ↦ by
    rw [MixedHodgeStructure.realSplittingUnipotent_apply, hswap, latticeConj_involutive]; rfl
  have hlog : mhs.realSplittingLog = 0 := by
    rw [mhs.realSplittingLog_eq_sum (show (mhs.realSplittingUnipotent - 1) ^ 1 = 0 by
      rw [pow_one, hunip, sub_self])]; simp
  have hmod : mhs.realSplittingMod = LinearEquiv.refl ℂ (ℂ ⊗[ℚ] 𝔤ℚ) := by
    ext x
    rw [mhs.realSplittingMod_apply,
      mhs.realSplittingFlow_eq_sum (show mhs.realSplittingLog ^ 1 = 0 by rw [pow_one, hlog])]; simp
  funext pq
  rw [MixedHodgeStructure.realSplittingFamily_apply, MixedHodgeStructure.realSplitting_def,
    hmod, hdeligne_eq]; simp

private def heisenbergRatWQ : ℤ → Submodule ℚ (TauCeti.strictUpperTriangular ℚ (Fin 3)) :=
  fun k ↦ if k < -2 then ⊥ else if k = -2 then ℚ ∙ TauCeti.heisenbergZ ℚ else ⊤

private noncomputable def heisenbergRatU1 : ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 3) :=
  (1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergX ℚ + Complex.I • ((1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergY ℚ)

private noncomputable def heisenbergRatU2 : ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 3) :=
  (1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergX ℚ - Complex.I • ((1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergY ℚ)

private noncomputable def heisenbergRatEZ : ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 3) :=
  (1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergZ ℚ

private noncomputable def heisenbergRatF :
    ℤ → Submodule ℂ (ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 3)) :=
  fun p ↦ if 1 ≤ p then ⊥ else if p = 0 then ℂ ∙ heisenbergRatU2 else ⊤

private noncomputable def heisenbergRatI :
    ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 3)) :=
  fun pq ↦
    if pq = (-1, 0) then ℂ ∙ heisenbergRatU1
    else if pq = (0, -1) then ℂ ∙ heisenbergRatU2
    else if pq = (-1, -1) then ℂ ∙ heisenbergRatEZ
    else ⊥

private noncomputable def heisenbergRatPhi :
    TauCeti.heisenberg ℂ ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℚ] TauCeti.strictUpperTriangular ℚ (Fin 3)) :=
  heisenbergDiagAut.trans (strictUpperTriangularExtendEquiv ℂ 3).symm

private theorem heisenbergRatPhi_gens :
    heisenbergRatPhi (TauCeti.heisenbergX ℂ) = heisenbergRatU1 ∧
    heisenbergRatPhi (TauCeti.heisenbergY ℂ) = heisenbergRatU2 ∧
    heisenbergRatPhi (TauCeti.heisenbergZ ℂ) = (-2 * Complex.I) • heisenbergRatEZ := by
  have hX : strictUpperTriangularExtendEquiv ℂ 3 ((1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergX ℚ) =
      TauCeti.heisenbergX ℂ := Subtype.ext <| by
    rw [strictUpperTriangularExtendEquiv_tmul, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hY : strictUpperTriangularExtendEquiv ℂ 3 ((1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergY ℚ) =
      TauCeti.heisenbergY ℂ := Subtype.ext <| by
    rw [strictUpperTriangularExtendEquiv_tmul, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hZ : strictUpperTriangularExtendEquiv ℂ 3 ((1 : ℂ) ⊗ₜ[ℚ] TauCeti.heisenbergZ ℚ) =
      TauCeti.heisenbergZ ℂ := Subtype.ext <| by
    rw [strictUpperTriangularExtendEquiv_tmul, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨EquivLike.injective (strictUpperTriangularExtendEquiv ℂ 3) ?_,
    EquivLike.injective (strictUpperTriangularExtendEquiv ℂ 3) ?_,
    EquivLike.injective (strictUpperTriangularExtendEquiv ℂ 3) ?_⟩
  · rw [show heisenbergRatPhi (TauCeti.heisenbergX ℂ) =
      (strictUpperTriangularExtendEquiv ℂ 3).symm (heisenbergDiagLinAut (TauCeti.heisenbergX ℂ))
      from rfl, LieEquiv.apply_symm_apply, heisenbergDiagLinAut_apply]
    simp [heisenbergRatU1, hX, hY]
  · rw [show heisenbergRatPhi (TauCeti.heisenbergY ℂ) =
      (strictUpperTriangularExtendEquiv ℂ 3).symm (heisenbergDiagLinAut (TauCeti.heisenbergY ℂ))
      from rfl, LieEquiv.apply_symm_apply, heisenbergDiagLinAut_apply]
    simp [heisenbergRatU2, hX, hY, sub_eq_add_neg]
  · rw [show heisenbergRatPhi (TauCeti.heisenbergZ ℂ) =
      (strictUpperTriangularExtendEquiv ℂ 3).symm (heisenbergDiagLinAut (TauCeti.heisenbergZ ℂ))
      from rfl, LieEquiv.apply_symm_apply, heisenbergDiagLinAut_apply]
    simp [heisenbergRatEZ, hZ]

private theorem heisenbergRatPhi_conj (A : TauCeti.heisenberg ℂ) :
    heisenbergRatPhi (heisenbergConj.toEquiv A) =
      (latticeConjugation (isBaseChange_ratTensorMap ℂ
        (TauCeti.strictUpperTriangular ℚ (Fin 3)))).toEquiv (heisenbergRatPhi A) := by
  obtain ⟨hΦX, hΦY, hΦZ⟩ := heisenbergRatPhi_gens
  have hc1 : latticeConj (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 3)))
      heisenbergRatU1 = heisenbergRatU2 := by
    simp [heisenbergRatU1, heisenbergRatU2, sub_eq_add_neg, neg_smul]
  have hc2 : latticeConj (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 3)))
      heisenbergRatU2 = heisenbergRatU1 := by
    simp [heisenbergRatU1, heisenbergRatU2, sub_eq_add_neg, neg_smul]
  have hcZ : latticeConj (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 3)))
      heisenbergRatEZ = heisenbergRatEZ := by simp [heisenbergRatEZ]
  conv_lhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
  conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
  simp only [map_add, map_smulₛₗ, RingHom.id_apply, heisenbergConj_X, heisenbergConj_Y,
    heisenbergConj_Z, map_neg, hΦX, hΦY, hΦZ, latticeConjugation_toEquiv_apply, hc1, hc2, hcZ,
    map_mul, map_ofNat, Complex.conj_I, smul_neg, smul_smul]
  have hcoeff : -((starRingEnd ℂ) ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 2) * (-2 * Complex.I)) =
      (starRingEnd ℂ) ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 2) * (-2 * -Complex.I) := by ring
  rw [← neg_smul, hcoeff]

private theorem heisenbergRatPhi_map (pq : ℤ × ℤ) :
    (heisenbergBigrading pq).map heisenbergRatPhi.toLinearEquiv.toLinearMap =
      heisenbergRatI pq := by
  obtain ⟨hΦX, hΦY, hΦZ⟩ := heisenbergRatPhi_gens
  have h2I : (-2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  by_cases h1 : pq = (-1, 0)
  · subst h1
    rw [heisenbergBigrading_neg_one_zero]
    change (ℂ ∙ TauCeti.heisenbergX ℂ).map heisenbergRatPhi.toLinearEquiv.toLinearMap =
      ℂ ∙ heisenbergRatU1
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (Submodule.span ℂ ∘ Set.singleton) hΦX
  · by_cases h2 : pq = (0, -1)
    · subst h2
      rw [heisenbergBigrading_zero_neg_one]
      change (ℂ ∙ TauCeti.heisenbergY ℂ).map heisenbergRatPhi.toLinearEquiv.toLinearMap =
        ℂ ∙ heisenbergRatU2
      rw [Submodule.map_span, Set.image_singleton]
      exact congrArg (Submodule.span ℂ ∘ Set.singleton) hΦY
    · by_cases h3 : pq = (-1, -1)
      · subst h3
        rw [heisenbergBigrading_neg_one_neg_one]
        change (ℂ ∙ TauCeti.heisenbergZ ℂ).map heisenbergRatPhi.toLinearEquiv.toLinearMap =
          ℂ ∙ heisenbergRatEZ
        rw [Submodule.map_span, Set.image_singleton,
          show heisenbergRatPhi.toLinearEquiv.toLinearMap (TauCeti.heisenbergZ ℂ) =
            (-2 * Complex.I) • heisenbergRatEZ from hΦZ]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h2I) heisenbergRatEZ
      · rw [heisenbergBigrading_eq_bot h1 h2 h3, Submodule.map_bot]
        simp [heisenbergRatI, h1, h2, h3]

private theorem isHodgeBigrading_heisenbergRat :
    let 𝔤ℚ := TauCeti.strictUpperTriangular ℚ (Fin 3)
    let hℚ := isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ
    let hℂ := isBaseChange_ratTensorMap ℂ 𝔤ℚ
    IsHodgeBigrading hℚ hℂ heisenbergRatWQ heisenbergRatF heisenbergRatI := by
  intro 𝔤ℚ hℚ hℂ
  have hfun : (fun pq ↦ (heisenbergBigrading pq).map heisenbergRatPhi.toLinearEquiv.toLinearMap) =
      heisenbergRatI := funext heisenbergRatPhi_map
  have hrealI : IsRealBigradedLieAlgebra (latticeConjugation hℂ) heisenbergRatI :=
    hfun ▸ isRealBigradedLieAlgebra_map_of_lieEquiv heisenbergRatPhi heisenbergRatPhi_conj
      isRealBigradedLieAlgebra_heisenberg
  have hratZ : rationalToComplexSubmodule hℚ hℂ (ℚ ∙ TauCeti.heisenbergZ ℚ) =
      ℂ ∙ heisenbergRatEZ := by
    have h1 : rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] TauCeti.heisenbergZ ℚ) =
        heisenbergRatEZ := by
      simpa [hℚ, hℂ, heisenbergRatEZ] using
        rationalToComplexLinearEquiv_one_tmul_ι hℚ hℂ (TauCeti.heisenbergZ ℚ)
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr <|
      h1 ▸ rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ (Submodule.mem_span_singleton_self _)))
    rw [rationalToComplexSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp ha
    change rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] (q • TauCeti.heisenbergZ ℚ)) ∈
      ℂ ∙ heisenbergRatEZ
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ q, map_smul, h1]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hspan_top : (ℂ ∙ heisenbergRatU1) ⊔ (ℂ ∙ heisenbergRatU2) ⊔ (ℂ ∙ heisenbergRatEZ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : (⨆ pq, heisenbergRatI pq) ≤
        (ℂ ∙ heisenbergRatU1) ⊔ (ℂ ∙ heisenbergRatU2) ⊔ (ℂ ∙ heisenbergRatEZ) := by
      refine iSup_le fun pq ↦ ?_
      simp only [heisenbergRatI]
      split_ifs
      · exact le_sup_of_le_left le_sup_left
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
      · exact bot_le
    exact hle (hrealI.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)
  exact
    { iSupIndep := hrealI.isInternal.submodule_iSupIndep
      rationalToComplexSubmodule_eq_iSup := fun k ↦ by
        by_cases hk1 : k < -2
        · rw [show heisenbergRatWQ k = ⊥ by simp [heisenbergRatWQ, hk1],
            rationalToComplexSubmodule_bot]
          exact (iSup₂_eq_bot.mpr fun pq hpq ↦ by
            simp only [heisenbergRatI]; split_ifs with h1 h2 h3
            · subst h1; omega
            · subst h2; omega
            · subst h3; omega
            · rfl).symm
        · by_cases hk2 : k = -2
          · subst hk2
            rw [show heisenbergRatWQ (-2) = ℚ ∙ TauCeti.heisenbergZ ℚ by simp [heisenbergRatWQ],
              hratZ]
            refine le_antisymm (le_iSup₂_of_le (-1, -1) (by omega) (by simp [heisenbergRatI]))
              (iSup₂_le fun pq hpq ↦ by
                simp only [heisenbergRatI]; split_ifs with h1 h2 h3
                · subst h1; omega
                · subst h2; omega
                · exact le_rfl
                · exact bot_le)
          · rw [show heisenbergRatWQ k = ⊤ by simp [heisenbergRatWQ, hk1, hk2],
              rationalToComplexSubmodule_top]
            refine le_antisymm (hspan_top ▸ sup_le
              (sup_le (le_iSup₂_of_le (-1, 0) (by omega) (by simp [heisenbergRatI]))
                (le_iSup₂_of_le (0, -1) (by omega) (by simp [heisenbergRatI])))
              (le_iSup₂_of_le (-1, -1) (by omega) (by simp [heisenbergRatI]))) le_top
      F_eq_iSup := fun p ↦ by
        by_cases hp1 : 1 ≤ p
        · rw [show heisenbergRatF p = ⊥ by simp [heisenbergRatF, hp1]]
          exact (iSup₂_eq_bot.mpr fun pq hpq ↦ by
            simp only [heisenbergRatI]; split_ifs with h1 h2 h3
            · subst h1; omega
            · subst h2; omega
            · subst h3; omega
            · rfl).symm
        · by_cases hp2 : p = 0
          · subst hp2
            rw [show heisenbergRatF 0 = ℂ ∙ heisenbergRatU2 by simp [heisenbergRatF]]
            refine le_antisymm (le_iSup₂_of_le (0, -1) le_rfl (by simp [heisenbergRatI]))
              (iSup₂_le fun pq hpq ↦ by
                simp only [heisenbergRatI]; split_ifs with h1 h2 h3
                · subst h1; omega
                · exact le_rfl
                · subst h3; omega
                · exact bot_le)
          · rw [show heisenbergRatF p = ⊤ by simp [heisenbergRatF, hp1, hp2]]
            refine le_antisymm (hspan_top ▸ sup_le
              (sup_le (le_iSup₂_of_le (-1, 0) (by omega) (by simp [heisenbergRatI]))
                (le_iSup₂_of_le (0, -1) (by omega) (by simp [heisenbergRatI])))
              (le_iSup₂_of_le (-1, -1) (by omega) (by simp [heisenbergRatI]))) le_top
      map_latticeConj_le := fun pq ↦ by
        have hconj := hrealI.map_conj pq
        rw [latticeConjugation_toLinearMap] at hconj; exact le_sup_of_le_left hconj.le }

private theorem isLieCompatible_heisenbergRat
    {mhs : MixedHodgeStructure
      (isBaseChange_restrictScalars_id ℤ ℚ (TauCeti.strictUpperTriangular ℚ (Fin 3)))
      (isBaseChange_ratTensorMap ℂ (TauCeti.strictUpperTriangular ℚ (Fin 3)))}
    (hmhs_WQ : ∀ k : ℤ, mhs.WQ k = heisenbergRatWQ k)
    (hmhs_F : ∀ p : ℤ, mhs.F p = heisenbergRatF p) :
    MixedHodgeStructure.IsLieCompatible mhs :=
  { lie_mem_WQ := fun j k A B hA hB ↦ by
      rw [hmhs_WQ] at hA hB ⊢
      by_cases hj : j < -2
      · simp only [heisenbergRatWQ, hj, ↓reduceIte, Submodule.mem_bot] at hA
        rw [hA, zero_lie]; exact zero_mem _
      · by_cases hk : k < -2
        · simp only [heisenbergRatWQ, hk, ↓reduceIte, Submodule.mem_bot] at hB
          rw [hB, lie_zero]; exact zero_mem _
        · by_cases hj2 : j = -2
          · subst hj2
            simp only [heisenbergRatWQ, lt_irrefl, ↓reduceIte, Submodule.mem_span_singleton] at hA
            rcases hA with ⟨c, rfl⟩; rw [smul_lie, TauCeti.heisenbergZ_lie, smul_zero]
            exact zero_mem _
          · by_cases hk2 : k = -2
            · subst hk2
              simp only [heisenbergRatWQ, lt_irrefl, ↓reduceIte,
                Submodule.mem_span_singleton] at hB
              rcases hB with ⟨c, rfl⟩; rw [lie_smul, TauCeti.lie_heisenbergZ, smul_zero]
              exact zero_mem _
            · have hjk : ¬ j + k < -2 := by omega
              rw [TauCeti.lie_eq_smul_heisenbergZ A B]
              simp only [heisenbergRatWQ, hjk, ↓reduceIte]
              split_ifs
              · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
              · exact Submodule.mem_top
    lie_mem_F := fun p q x y hx hy ↦ by
      rw [hmhs_F] at hx hy ⊢
      by_cases hp : 1 ≤ p
      · simp only [heisenbergRatF, hp, ↓reduceIte, Submodule.mem_bot] at hx
        rw [hx, zero_lie]; exact zero_mem _
      · by_cases hq : 1 ≤ q
        · simp only [heisenbergRatF, hq, ↓reduceIte, Submodule.mem_bot] at hy
          rw [hy, lie_zero]; exact zero_mem _
        · by_cases hpq : p = 0 ∧ q = 0
          · rcases hpq with ⟨rfl, rfl⟩
            simp only [heisenbergRatF, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte,
              Submodule.mem_span_singleton] at hx hy
            rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
            rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact zero_mem _
          · simp [heisenbergRatF, show ¬ (1 : ℤ) ≤ p + q by omega, show p + q ≠ 0 by omega] }

/-- **Base Case 2 (nontrivial non-abelian `k = 3` Heisenberg Lie algebra `𝔫_3(ℝ)`)**: the
three-dimensional real Heisenberg Lie algebra `TauCeti.strictUpperTriangular ℝ (Fin 3)` admits a
Morgan mixed Hodge structure (pure weight `-1` on `ℚ E₀₁ ⊕ ℚ E₁₂` with `I^{-1,0} = ℂ(E₀₁ + i E₁₂)`,
`I^{0,-1} = ℂ(E₀₁ - i E₁₂)`, and weight `-2` Tate line `ℚ(1)` on the center `ℚ E₀₂`). -/
theorem admitsMorganMixedHodgeStructure_strictUpperTriangular_fin3 :
    AdmitsMorganMixedHodgeStructure (TauCeti.strictUpperTriangular ℝ (Fin 3)) := by
  let 𝔤ℚ := TauCeti.strictUpperTriangular ℚ (Fin 3)
  let hℚ := isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ
  let hℂ := isBaseChange_ratTensorMap ℂ 𝔤ℚ
  have hfun : (fun pq ↦ (heisenbergBigrading pq).map heisenbergRatPhi.toLinearEquiv.toLinearMap) =
      heisenbergRatI := funext heisenbergRatPhi_map
  have hrealI : IsRealBigradedLieAlgebra (latticeConjugation hℂ) heisenbergRatI :=
    hfun ▸ isRealBigradedLieAlgebra_map_of_lieEquiv heisenbergRatPhi heisenbergRatPhi_conj
      isRealBigradedLieAlgebra_heisenberg
  have hHodge := isHodgeBigrading_heisenbergRat
  let mhs : MixedHodgeStructure hℚ hℂ :=
    MixedHodgeStructure.ofIsHodgeBigrading hHodge
      ⟨-1, by simp [heisenbergRatWQ]⟩ ⟨-3, by simp [heisenbergRatWQ]⟩
      ⟨-1, by simp [heisenbergRatF]⟩ ⟨1, by simp [heisenbergRatF]⟩
  have hmhs_WQ (k : ℤ) : mhs.WQ k = heisenbergRatWQ k :=
    congrFun (MixedHodgeStructure.ofIsHodgeBigrading_WQ hHodge _ _ _ _) k
  have hmhs_F (p : ℤ) : mhs.F p = heisenbergRatF p :=
    congrFun (MixedHodgeStructure.ofIsHodgeBigrading_F hHodge _ _ _ _) p
  have hreal_eq_I : mhs.realSplittingFamily = heisenbergRatI :=
    realSplittingFamily_eq_of_isRealHodgeBigrading hHodge
      (fun pq ↦ by have h := hrealI.map_conj pq; rwa [latticeConjugation_toLinearMap] at h) _ _ _ _
  have hlie_compat := isLieCompatible_heisenbergRat hmhs_WQ hmhs_F
  have hM : HasMorganCohomologyWeights mhs.realSplittingFamily := by
    rw [hreal_eq_I]
    exact hfun ▸ hasMorganCohomologyWeights_map_of_lieEquiv heisenbergRatPhi
      isRealBigradedLieAlgebra_heisenberg.toIsBigradedLieAlgebra
      (hfun.symm ▸ hrealI.toIsBigradedLieAlgebra) hasMorganCohomologyWeights_heisenberg
  exact ⟨𝔤ℚ, inferInstance, inferInstance, inferInstance,
    strictUpperTriangularExtendEquiv ℝ 3, mhs, hlie_compat,
    by rw [hmhs_WQ]; simp [heisenbergRatWQ], by rw [hmhs_F]; simp [heisenbergRatF], hM⟩

end BaseCases

/-! ### 6. Hypothesis-sharpness counterexamples -/

section Sharpness

open LieAlgebra.TrivialCohomology

private def cochainOneEquivDual (K : Type*) [CommRing K]
    (L : Type*) [LieRing L] [LieAlgebra K L] :
    Cochain K L 1 ≃ₗ[K] Module.Dual K L where
  toFun φ :=
    { toFun := fun x ↦ φ ![x]
      map_add' := fun x y ↦ cochain_one_add φ x y
      map_smul' := fun c x ↦ cochain_one_smul φ c x }
  invFun f :=
    { toFun := fun v ↦ f (v 0)
      map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp
      map_eq_zero_of_eq' := fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv φ := by
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    conv_rhs => rw [hv]
    rfl
  right_inv _ := by ext; rfl

/-- Proper (compact Kähler) weight-`1` cohomology condition: `H¹` is supported strictly in
`{(1, 0), (0, 1)}` (omitting the non-proper weight-`2` piece `H¹_{1,1}` present in
`morganH1Weights`). -/
@[expose] def HasProperMorganH1Weights {K : Type*} [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (𝔤 : ℤ × ℤ → Submodule K L) : Prop :=
  ∀ pq ∉ ({(1, 0), (0, 1)} : Finset (ℤ × ℤ)), cohomologySubspace 𝔤 1 pq = ⊥

/-- **Evenness under proper `H¹` weights**: any finite-dimensional real bigraded complex Lie
algebra whose first cohomology is supported in `{(1, 0), (0, 1)}` has even first Betti number
`dim_ℂ H¹(L, ℂ)`. -/
theorem even_finrank_cohomology_one_of_hasProperMorganH1Weights
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {conj : Conjugation L} {𝔤 : ℤ × ℤ → Submodule ℂ L}
    (h𝔤 : IsRealBigradedLieAlgebra conj 𝔤) (hprop : HasProperMorganH1Weights 𝔤) :
    Even (Module.finrank ℂ (Cohomology ℂ L 1)) := by
  have _ : FiniteDimensional ℂ (Cochain ℂ L 1) := Module.Finite.equiv (cochainOneEquivDual ℂ L).symm
  have hint := isInternal_cohomologySubspace h𝔤.toIsBigradedLieAlgebra 1
  have hsup : cohomologySubspace 𝔤 1 (1, 0) ⊔ cohomologySubspace 𝔤 1 (0, 1) = ⊤ := by
    rw [← hint.submodule_iSup_eq_top]
    refine le_antisymm (sup_le (le_iSup _ (1, 0)) (le_iSup _ (0, 1))) (iSup_le fun pq ↦ ?_)
    by_cases h1 : pq = (1, 0)
    · subst h1; exact le_sup_left
    · by_cases h2 : pq = (0, 1)
      · subst h2; exact le_sup_right
      · rw [hprop pq (by simp [h1, h2])]; exact bot_le
  have hdisj : Disjoint (cohomologySubspace 𝔤 1 (1, 0)) (cohomologySubspace 𝔤 1 (0, 1)) :=
    hint.submodule_iSupIndep.pairwiseDisjoint (by decide : ((1, 0) : ℤ × ℤ) ≠ (0, 1))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (cohomologySubspace 𝔤 1 (1, 0)) (cohomologySubspace 𝔤 1 (0, 1))
  rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero] at hadd
  have hsymm : Module.finrank ℂ (cohomologySubspace 𝔤 1 (1, 0)) =
      Module.finrank ℂ (cohomologySubspace 𝔤 1 (0, 1)) :=
    finrank_cohomologySubspace_swap h𝔤 1 (1, 0)
  rw [hadd, ← hsymm]
  exact ⟨Module.finrank ℂ (cohomologySubspace 𝔤 1 (1, 0)), rfl⟩

/-- **Sharpness of `H¹_{1,1}` in Morgan's weight condition `(W)`**: on the `1`-dimensional abelian
Lie algebra `ℂ ⊗[ℝ] 𝔫_2(ℝ)` (the Malcev Lie algebra of `ℤ = π₁(𝔾_{m,ℂ}^{an})`), the first Betti
number is `1` (odd), so no real bigrading satisfies `HasProperMorganH1Weights`. Thus the
non-proper weight-`2` piece `H¹_{1,1}` in `morganH1Weights` cannot be omitted for smooth
quasi-projective varieties. -/
theorem not_exists_properMorganH1Weights_strictUpperTriangular_fin2 :
    ¬ ∃ (conj : Conjugation (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)))
        (𝔤 : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2))),
        IsRealBigradedLieAlgebra conj 𝔤 ∧ HasProperMorganH1Weights 𝔤 := by
  rintro ⟨conj, 𝔤, h𝔤, hprop⟩
  let eC : (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) ≃ₗ[ℂ] ℂ :=
    (LinearEquiv.baseChange ℝ ℂ _ _ (strictUpperTriangularFin2Equiv ℝ)).trans
      (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ)
  have hdim_L : Module.finrank ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) = 1 := by
    rw [eC.finrank_eq, Module.finrank_self]
  have _ : FiniteDimensional ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) :=
    Module.finite_of_finrank_pos (by omega)
  have heven := even_finrank_cohomology_one_of_hasProperMorganH1Weights h𝔤 hprop
  have hcoc_top : cocycle ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) 1 = ⊤ :=
    eq_top_iff.mpr fun φ _ ↦ mem_cocycle_iff.mpr <| by
      ext v
      have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv, ceDiff_one_apply, complexTensor_fin2_bracket_eq_zero]
      exact neg_eq_zero.mpr (φ.map_coord_zero 0 rfl)
  have hcob_bot : coboundary ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) 1 = ⊥ :=
    coboundary_one_eq_bot
  let eH1 : Cohomology ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) 1 ≃ₗ[ℂ]
      Module.Dual ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) :=
    ((Submodule.quotEquivOfEq _ _ hcob_bot).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
      (((LinearEquiv.ofEq _ _ hcoc_top).trans Submodule.topEquiv).trans (cochainOneEquivDual ℂ _))
  have hfinH1 : Module.finrank ℂ
      (Cohomology ℂ (ℂ ⊗[ℝ] TauCeti.strictUpperTriangular ℝ (Fin 2)) 1) = 1 := by
    rw [eH1.finrank_eq, Subspace.dual_finrank_eq, hdim_L]
  rw [hfinH1] at heven
  exact (by decide : ¬ Even (1 : ℕ)) heven

/-- **Sharpness of `Subgroup.IsUniformLattice` (cocompactness)**: in `U_2(ℝ) ≃ₜ ℝ`, the trivial
subgroup `⊥` is discrete and realized as `π₁((Spec ℂ)^{an}, x)` for the smooth quasi-projective
complex variety `Spec ℂ`, yet `⊥` is not cocompact (hence not a uniform lattice), showing that
cocompactness cannot be dropped when relating `π₁(X^{an}, x)` to `Lie(G)`. -/
theorem not_isUniformLattice_bot_upperUnitriangular_fin2_and_realized_by_spec_complex :
    DiscreteTopology (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 2) ℝ)) ∧
    ¬ (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 2) ℝ)).IsCocompact ∧
    ¬ (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 2) ℝ)).IsUniformLattice ∧
    IsQuasiProjectiveFundamentalGroup
      (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 2) ℝ)) := by
  have hnot_comp : ¬ CompactSpace (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) := fun hcomp ↦ by
    have _ : CompactSpace (TauCeti.strictUpperTriangular ℝ (Fin 2)) :=
      (TauCeti.strictUpperTriangularHomeomorph (Fin 2)).symm.compactSpace
    let f : TauCeti.strictUpperTriangular ℝ (Fin 2) → ℝ :=
      fun A ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    have hf_cont : Continuous f :=
      (continuous_apply (1 : Fin 2)).comp
        ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
    have hf_surj : Function.Surjective f := fun r ↦
      ⟨⟨Matrix.single 0 1 r, TauCeti.single_mem_strictUpperTriangular (by decide) r⟩, by simp [f]⟩
    exact not_compactSpace_iff.mpr inferInstance (hf_surj.compactSpace hf_cont)
  have hnot_coc : ¬ (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 2) ℝ)).IsCocompact :=
    fun h ↦ hnot_comp (Subgroup.isCocompact_bot_iff.mp h)
  obtain ⟨_, X, oX, hSm, hQP, x₀, ⟨e₁⟩⟩ :=
    isQuasiProjectiveFundamentalGroup_upperUnitriangular_fin1_top
  have _ : Subsingleton (TauCeti.upperUnitriangularGroup (Fin 1) ℝ) :=
    subsingleton_upperUnitriangularGroup_fin1
  have _ : Subsingleton (FundamentalGroup (X.Analytification ℂ) x₀) := e₁.toEquiv.subsingleton
  exact ⟨inferInstance, hnot_coc, fun h ↦ hnot_coc h.toIsCocompact, X, oX, hSm, hQP, x₀,
    ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
       right_inv := fun _ ↦ Subsingleton.elim _ _, map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩

end Sharpness

end PaperLib.HodgeTheory
