/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCancel
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Basis Coordinate Projections and Subspace Wrappers in Quasi-Normed Spaces

This module provides the coordinate-projection infrastructure for normalized quasi-unconditional
bases `(z, ez)` in complete quasi-normed spaces `Z` over `ℝ` or `ℂ`:

1. **Continuous linear maps from quasi-norm bounds** (`clmOfNormBound`).
2. **Coordinate projections `basisProj`** (`Q_S : Z →L[𝕜] Z` for any `S : Set ℕ`): summability of
   indicator subseries (`summable_basisIndicator`), idempotency, complementary sum
   `Q_S + Q_{Sᶜ} = id`, orthogonality on disjoint index sets, finite-set evaluation,
   finite-dimensionality of `Q_S.range` for finite `S`, and finite-set peel-off equivalence
   `basisRangePeelEquiv : Q_S.range ≃L[𝕜] Q_{S \ E}.range × (Fin E.card → 𝕜)`.
3. **Diamond-free quasi-normed subspace wrapper** (`SubspaceCopy`, `subspaceCopyEquiv`,
   `subspaceCopy_isQuasiNormedSpace`, `subspaceCopy_basis`): equips any submodule `M ≤ Z` with the
   restricted quasi-norm, uniformity, and bornology, and exhibits the induced normalized
   quasi-unconditional basis on `SubspaceCopy (basisProj hZ hz S).range` for infinite `S`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Uniformity

namespace PolydiscHardyProj

/-! ### Section 1: Continuous Linear Maps from Quasi-Norm Bounds -/

/-- A linear map between quasi-normed topological additive groups satisfying a uniform quasi-norm
bound `‖f x‖ ≤ C * ‖x‖` is continuous. -/
theorem continuous_of_norm_bound {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Norm E] [UniformSpace E] [Bornology E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [Norm F] [UniformSpace F] [Bornology F] [IsTopologicalAddGroup F]
    {KE KF C : ℝ} (hE : NormedSpace.IsQuasiNormedSpace 𝕜 E KE)
    (hF : NormedSpace.IsQuasiNormedSpace 𝕜 F KF)
    (f : E →ₗ[𝕜] F) (hC : 0 ≤ C) (hbd : ∀ x : E, ‖f x‖ ≤ C * ‖x‖) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero]
  rw [(hE.nhds_hasBasis 0).tendsto_iff (hF.nhds_hasBasis 0)]
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨ε / (C + 1), div_pos hε hC1, fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, sub_zero] at hx ⊢
  calc
    ‖f x‖ ≤ C * ‖x‖ := hbd x
    _ ≤ (C + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (hE.norm_nonneg x)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hx hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-! ### Section 2: Basis Coordinate Projections `basisProj` -/

section BasisProjections

variable {𝕜 Z : Type*} [RCLike 𝕜]
  [AddCommGroup Z] [Module 𝕜 Z] [Norm Z] [UniformSpace Z] [Bornology Z]
  [IsTopologicalAddGroup Z] [ContinuousSMul 𝕜 Z] [T2Space Z] [CompleteSpace Z]
  {KZ : ℝ} {z : ℕ → Z} {ez : ℕ → (Z →L[𝕜] 𝕜)}

omit [IsTopologicalAddGroup Z] [ContinuousSMul 𝕜 Z] [T2Space Z] in
/-- Every indicator subseries `S.indicator (fun n ↦ ez n w • z n)` of a normalized
quasi-unconditional basis in a complete quasi-normed space is unconditionally summable. -/
theorem summable_basisIndicator (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (w : Z) :
    Summable (S.indicator fun n ↦ ez n w • z n) := by
  classical
  have hKZ_pos : 0 < KZ := zero_lt_one.trans_le hZ.one_le
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨hbio, hsum, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  have hKz_pos : 0 < Kz := zero_lt_one.trans_le hKz1
  let f : ℕ → Z := S.indicator fun n ↦ ez n w • z n
  let s : Finset ℕ → Z := fun F ↦ ∑ n ∈ F, f n
  have hcauchy : Cauchy (Filter.map s atTop) := by
    rw [cauchy_map_iff]
    refine ⟨inferInstance, ?_⟩
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := hZ.uniformity_hasBasis.mem_iff.mp hU
    have htend : Tendsto (fun F : Finset ℕ ↦ ‖(∑ n ∈ F, ez n w • z n) - w‖) atTop (𝓝 0) :=
      (hZ.tendsto_iff_norm_sub_tendsto).mp (hsum w)
    have hδ_pos : 0 < ε / (2 * KZ * Kz) := by positivity
    have hev := Metric.tendsto_nhds.mp htend (ε / (2 * KZ * Kz)) hδ_pos
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp hev
    refine Filter.mem_prod_iff.mpr ⟨{F : Finset ℕ | F₀ ⊆ F}, Filter.mem_atTop F₀,
      {F : Finset ℕ | F₀ ⊆ F}, Filter.mem_atTop F₀, ?_⟩
    rintro ⟨F₁, F₂⟩ ⟨h₁, h₂⟩
    apply hεU
    simp only [Set.mem_ofPred_eq]
    let t : Z := w - ∑ n ∈ F₀, ez n w • z n
    have ht_lt : ‖t‖ < ε / (2 * KZ * Kz) := by
      have h0 := hF₀ F₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hZ.norm_nonneg _)] at h0
      have hneg : t = -((∑ n ∈ F₀, ez n w • z n) - w) := by dsimp [t]; abel
      rw [hneg, hZ.norm_neg]
      exact h0
    have hez_t : ∀ n : ℕ, n ∉ F₀ → ez n t = ez n w := fun n hn ↦ by
      dsimp only [t]
      rw [map_sub, map_sum]
      have hzero : ∑ m ∈ F₀, ez n (ez m w • z m) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : n ≠ m := fun hnm ↦ hn (hnm ▸ hm)
        rw [map_smul, hbio n m, ite_eq_right hne, smul_zero]
      rw [hzero, sub_zero]
    have hdisj_bd : ∀ D : Finset ℕ, Disjoint D F₀ → ‖∑ n ∈ D, f n‖ ≤ Kz * ‖t‖ := fun D hD ↦ by
      have hrew : (∑ n ∈ D, f n) =
          ∑ n ∈ D, ((if n ∈ S then (1 : 𝕜) else 0) * ez n t) • z n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnF₀ : n ∉ F₀ := Finset.disjoint_left.mp hD hn
        by_cases hnS : n ∈ S
        · simp [f, hnS, hez_t n hnF₀]
        · simp [f, hnS]
      rw [hrew]
      refine hKz t D (fun n ↦ if n ∈ S then (1 : 𝕜) else 0) fun n _ ↦ ?_
      by_cases hnS : n ∈ S <;> simp [hnS]
    have hsplit : s F₁ - s F₂ = (∑ n ∈ F₁ \ F₂, f n) - (∑ n ∈ F₂ \ F₁, f n) := by
      have hA : (∑ n ∈ F₁ \ F₂, f n) + ∑ n ∈ F₁ ∩ F₂, f n = s F₁ := by
        simpa [s, Finset.sdiff_inter_self_right] using
          Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := F₁) (s₂ := F₂))
      have hB : (∑ n ∈ F₂ \ F₁, f n) + ∑ n ∈ F₁ ∩ F₂, f n = s F₂ := by
        simpa [s, Finset.inter_comm, Finset.sdiff_inter_self_right] using
          Finset.sum_sdiff (f := f) (Finset.inter_subset_right (s₁ := F₁) (s₂ := F₂))
      rw [← hA, ← hB]; abel
    have hD₁ : Disjoint (F₁ \ F₂) F₀ :=
      Finset.disjoint_left.mpr fun n hn hn0 ↦ (Finset.mem_sdiff.mp hn).2 (h₂ hn0)
    have hD₂ : Disjoint (F₂ \ F₁) F₀ :=
      Finset.disjoint_left.mpr fun n hn hn0 ↦ (Finset.mem_sdiff.mp hn).2 (h₁ hn0)
    have hnorm_le : ‖s F₁ - s F₂‖ ≤ 2 * KZ * Kz * ‖t‖ := by
      rw [hsplit, sub_eq_add_neg]
      calc
        ‖(∑ n ∈ F₁ \ F₂, f n) + -(∑ n ∈ F₂ \ F₁, f n)‖
            ≤ KZ * (‖∑ n ∈ F₁ \ F₂, f n‖ + ‖-(∑ n ∈ F₂ \ F₁, f n)‖) := hZ.norm_add_le _ _
        _ = KZ * (‖∑ n ∈ F₁ \ F₂, f n‖ + ‖∑ n ∈ F₂ \ F₁, f n‖) := by rw [hZ.norm_neg]
        _ ≤ KZ * (Kz * ‖t‖ + Kz * ‖t‖) :=
            mul_le_mul_of_nonneg_left (add_le_add (hdisj_bd _ hD₁) (hdisj_bd _ hD₂)) hKZ_pos.le
        _ = 2 * KZ * Kz * ‖t‖ := by ring
    calc
      ‖s F₁ - s F₂‖ ≤ 2 * KZ * Kz * ‖t‖ := hnorm_le
      _ < 2 * KZ * Kz * (ε / (2 * KZ * Kz)) := mul_lt_mul_of_pos_left ht_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨l, hl⟩ := CompleteSpace.complete hcauchy
  exact ⟨l, hl⟩

/-- Continuous linear coordinate projection onto the closed span of `{z n | n ∈ S}` for a
normalized quasi-unconditional basis `(z, ez)` in a complete quasi-normed space `Z`. -/
noncomputable def basisProj (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) : Z →L[𝕜] Z where
  toFun w := ∑' n, S.indicator (fun n ↦ ez n w • z n) n
  map_add' u v := by
    have h1 := ((summable_basisIndicator hZ hz S u).hasSum).add
      ((summable_basisIndicator hZ hz S v).hasSum)
    have h2 : (fun n ↦ S.indicator (fun n ↦ ez n u • z n) n +
        S.indicator (fun n ↦ ez n v • z n) n) =
        S.indicator (fun n ↦ ez n (u + v) • z n) := by
      ext n
      by_cases hn : n ∈ S
      · simp [Set.indicator_of_mem hn, add_smul]
      · simp [Set.indicator_of_notMem hn]
    rw [h2] at h1
    exact ((summable_basisIndicator hZ hz S (u + v)).hasSum).unique h1
  map_smul' c u := by
    have h1 := ((summable_basisIndicator hZ hz S u).hasSum).const_smul c
    have h2 : (fun n ↦ c • S.indicator (fun n ↦ ez n u • z n) n) =
        S.indicator (fun n ↦ ez n (c • u) • z n) := by
      ext n
      by_cases hn : n ∈ S
      · simp [Set.indicator_of_mem hn, smul_smul]
      · simp [Set.indicator_of_notMem hn]
    rw [h2] at h1
    exact ((summable_basisIndicator hZ hz S (c • u)).hasSum).unique h1
  cont := by
    classical
    have hKZ_pos : 0 < KZ := zero_lt_one.trans_le hZ.one_le
    obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
    obtain ⟨_, _, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
    have hKz_pos : 0 < Kz := zero_lt_one.trans_le hKz1
    let flin : Z →ₗ[𝕜] Z :=
      { toFun := fun w ↦ ∑' n, S.indicator (fun n ↦ ez n w • z n) n
        map_add' := fun u v ↦ by
          have h1 := ((summable_basisIndicator hZ hz S u).hasSum).add
            ((summable_basisIndicator hZ hz S v).hasSum)
          have h2 : (fun n ↦ S.indicator (fun n ↦ ez n u • z n) n +
              S.indicator (fun n ↦ ez n v • z n) n) =
              S.indicator (fun n ↦ ez n (u + v) • z n) := by
            ext n
            by_cases hn : n ∈ S
            · simp [Set.indicator_of_mem hn, add_smul]
            · simp [Set.indicator_of_notMem hn]
          rw [h2] at h1
          exact ((summable_basisIndicator hZ hz S (u + v)).hasSum).unique h1
        map_smul' := fun c u ↦ by
          have h1 := ((summable_basisIndicator hZ hz S u).hasSum).const_smul c
          have h2 : (fun n ↦ c • S.indicator (fun n ↦ ez n u • z n) n) =
              S.indicator (fun n ↦ ez n (c • u) • z n) := by
            ext n
            by_cases hn : n ∈ S
            · simp [Set.indicator_of_mem hn, smul_smul]
            · simp [Set.indicator_of_notMem hn]
          rw [h2] at h1
          exact ((summable_basisIndicator hZ hz S (c • u)).hasSum).unique h1 }
    refine continuous_of_norm_bound hZ hZ flin (by positivity : 0 ≤ KZ * Kz) fun w ↦ ?_
    have hpartial : ∀ F : Finset ℕ,
        ‖∑ n ∈ F, S.indicator (fun n ↦ ez n w • z n) n‖ ≤ Kz * ‖w‖ := fun F ↦ by
      have hrew : (∑ n ∈ F, S.indicator (fun n ↦ ez n w • z n) n) =
          ∑ n ∈ F, ((if n ∈ S then (1 : 𝕜) else 0) * ez n w) • z n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n ∈ S
        · simp [hn]
        · simp [hn]
      rw [hrew]
      refine hKz w F (fun n ↦ if n ∈ S then (1 : 𝕜) else 0) fun n _ ↦ ?_
      by_cases hn : n ∈ S <;> simp [hn]
    change ‖∑' n, S.indicator (fun n ↦ ez n w • z n) n‖ ≤ KZ * Kz * ‖w‖
    simpa only [mul_assoc] using
      PolydiscHardyCancel.norm_le_of_hasSum_quasi hZ
        ((summable_basisIndicator hZ hz S w).hasSum) hpartial

/-- Explicit `tsum` formula for `basisProj`. -/
theorem basisProj_apply (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (w : Z) :
    basisProj hZ hz S w = ∑' n, S.indicator (fun n ↦ ez n w • z n) n :=
  rfl

/-- `basisProj hZ hz S w` is the unconditional sum of the `S`-indicator subseries of `w`. -/
theorem hasSum_basisProj (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (w : Z) :
    HasSum (S.indicator fun n ↦ ez n w • z n) (basisProj hZ hz S w) :=
  (summable_basisIndicator hZ hz S w).hasSum

/-- Evaluating a biorthogonal functional on `basisProj hZ hz S w` yields the indicator of `S`. -/
@[simp]
theorem ez_basisProj (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (n : ℕ) (w : Z) :
    ez n (basisProj hZ hz S w) = S.indicator (fun m ↦ ez m w) n := by
  classical
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨hbio, _, _⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  have h1 := (hasSum_basisProj hZ hz S w).map (ez n).toLinearMap (ez n).continuous
  have h2 : HasSum (fun m ↦ if m = n then S.indicator (fun k ↦ ez k w) n else 0)
      (S.indicator (fun k ↦ ez k w) n) := hasSum_ite_eq n _
  have heq : ((ez n).toLinearMap ∘ S.indicator fun m ↦ ez m w • z m) =
      (fun m ↦ if m = n then S.indicator (fun k ↦ ez k w) n else 0) := by
    ext m
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
    by_cases hmn : m = n
    · subst hmn
      by_cases hmS : m ∈ S
      · simp [Set.indicator_of_mem hmS, hbio m m]
      · simp [Set.indicator_of_notMem hmS]
    · by_cases hmS : m ∈ S
      · simp [Set.indicator_of_mem hmS, hmn, hbio n m, Ne.symm hmn]
      · simp [Set.indicator_of_notMem hmS, hmn]
  rw [heq] at h1
  exact h1.unique h2

/-- `basisProj hZ hz S` is idempotent. -/
@[simp]
theorem basisProj_idemp (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (w : Z) :
    basisProj hZ hz S (basisProj hZ hz S w) = basisProj hZ hz S w := by
  have h1 := hasSum_basisProj hZ hz S (basisProj hZ hz S w)
  have heq : (S.indicator fun n ↦ ez n (basisProj hZ hz S w) • z n) =
      (S.indicator fun n ↦ ez n w • z n) := by
    ext n
    by_cases hn : n ∈ S
    · simp [Set.indicator_of_mem hn]
    · simp [Set.indicator_of_notMem hn]
  rw [heq] at h1
  exact h1.unique (hasSum_basisProj hZ hz S w)

/-- Complementary coordinate projections sum to the identity: `Q_S w + Q_{Sᶜ} w = w`. -/
@[simp]
theorem basisProj_add_compl (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (w : Z) :
    basisProj hZ hz S w + basisProj hZ hz Sᶜ w = w := by
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨_, hsum, _⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  have h1 := (hasSum_basisProj hZ hz S w).add (hasSum_basisProj hZ hz Sᶜ w)
  have heq : (fun n ↦ S.indicator (fun k ↦ ez k w • z k) n +
      Sᶜ.indicator (fun k ↦ ez k w • z k) n) = (fun n ↦ ez n w • z n) := by
    ext n
    by_cases hn : n ∈ S
    · simp [Set.indicator_of_mem hn, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hn)]
    · simp [Set.indicator_of_notMem hn, Set.indicator_of_mem (show n ∈ Sᶜ from hn)]
  rw [heq] at h1
  exact h1.unique (hsum w)

/-- Action of `basisProj hZ hz S` on a basis vector `z k`. -/
@[simp]
theorem basisProj_basis (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (k : ℕ) :
    basisProj hZ hz S (z k) = S.indicator z k := by
  classical
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨hbio, _, _⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  have h1 := hasSum_basisProj hZ hz S (z k)
  have heq : (S.indicator fun n ↦ ez n (z k) • z n) =
      (fun n ↦ if n = k then S.indicator z k else 0) := by
    ext n
    by_cases hnk : n = k
    · subst hnk
      by_cases hk : n ∈ S
      · simp [Set.indicator_of_mem hk, hbio n n]
      · simp [Set.indicator_of_notMem hk]
    · by_cases hn : n ∈ S
      · simp [Set.indicator_of_mem hn, hnk, hbio n k]
      · simp [Set.indicator_of_notMem hn, hnk]
  rw [heq] at h1
  exact h1.unique (hasSum_ite_eq k _)

/-- Characterization of the range of `basisProj hZ hz S` as its fixed-point set. -/
theorem mem_range_basisProj_iff (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (S : Set ℕ) (w : Z) :
    w ∈ (basisProj hZ hz S).range ↔ basisProj hZ hz S w = w := by
  constructor
  · rintro ⟨u, rfl⟩; exact basisProj_idemp hZ hz S u
  · intro h; exact ⟨w, h⟩

/-- Projections onto disjoint index sets have zero composition. -/
theorem basisProj_eq_zero_of_disjoint (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    {S T : Set ℕ} (hdisj : Disjoint S T) (w : Z) :
    basisProj hZ hz S (basisProj hZ hz T w) = 0 := by
  have h1 := hasSum_basisProj hZ hz S (basisProj hZ hz T w)
  have heq : (S.indicator fun n ↦ ez n (basisProj hZ hz T w) • z n) = 0 := by
    ext n
    by_cases hnS : n ∈ S
    · have hnT : n ∉ T := Set.disjoint_left.mp hdisj hnS
      simp [Set.indicator_of_mem hnS, Set.indicator_of_notMem hnT]
    · simp [Set.indicator_of_notMem hnS]
  rw [heq] at h1
  exact h1.unique hasSum_zero

/-- Projection onto a disjoint union is the sum of the two projections. -/
theorem basisProj_union_of_disjoint (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    {S T : Set ℕ} (hdisj : Disjoint S T) (w : Z) :
    basisProj hZ hz (S ∪ T) w = basisProj hZ hz S w + basisProj hZ hz T w := by
  have h1 := (hasSum_basisProj hZ hz S w).add (hasSum_basisProj hZ hz T w)
  have heq : (fun n ↦ S.indicator (fun k ↦ ez k w • z k) n +
      T.indicator (fun k ↦ ez k w • z k) n) =
      (S ∪ T).indicator (fun k ↦ ez k w • z k) := by
    ext n
    by_cases hnS : n ∈ S
    · have hnT : n ∉ T := Set.disjoint_left.mp hdisj hnS
      simp [Set.indicator_of_mem hnS, Set.indicator_of_notMem hnT,
        Set.indicator_of_mem (Set.mem_union_left T hnS)]
    · by_cases hnT : n ∈ T
      · simp [Set.indicator_of_notMem hnS, Set.indicator_of_mem hnT,
          Set.indicator_of_mem (Set.mem_union_right S hnT)]
      · simp [Set.indicator_of_notMem hnS, Set.indicator_of_notMem hnT,
          Set.indicator_of_notMem (by simp [hnS, hnT] : n ∉ S ∪ T)]
  rw [heq] at h1
  exact (hasSum_basisProj hZ hz (S ∪ T) w).unique h1

/-- Projection onto a finite index set `E : Finset ℕ` evaluates to the finite partial sum. -/
theorem basisProj_finset (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) (E : Finset ℕ) (w : Z) :
    basisProj hZ hz (E : Set ℕ) w = ∑ n ∈ E, ez n w • z n := by
  have h1 := hasSum_basisProj hZ hz (E : Set ℕ) w
  have h2 : HasSum ((E : Set ℕ).indicator fun n ↦ ez n w • z n)
      (∑ n ∈ E, (E : Set ℕ).indicator (fun n ↦ ez n w • z n) n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ Set.indicator_of_notMem hn _
  have hsum : (∑ n ∈ E, (E : Set ℕ).indicator (fun n ↦ ez n w • z n) n) =
      ∑ n ∈ E, ez n w • z n :=
    Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hn) _
  rw [hsum] at h2
  exact h1.unique h2

/-- If `S` is finite, then `(basisProj hZ hz S).range` is finite-dimensional. -/
theorem basisProj_range_finite (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) {S : Set ℕ} (hS : S.Finite) :
    Module.Finite 𝕜 (basisProj hZ hz S).range := by
  classical
  let E : Finset ℕ := hS.toFinset
  have hES : (E : Set ℕ) = S := hS.coe_toFinset
  let φ : (basisProj hZ hz S).range →ₗ[𝕜] (E → 𝕜) :=
    { toFun := fun w i ↦ ez i.1 w.1
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp }
  have hinj : Function.Injective φ := fun u v h ↦ by
    apply Subtype.ext
    have hu : u.1 = ∑ n ∈ E, ez n u.1 • z n := by
      calc
        u.1 = basisProj hZ hz S u.1 := ((mem_range_basisProj_iff hZ hz S u.1).mp u.2).symm
        _ = basisProj hZ hz (E : Set ℕ) u.1 := by rw [hES]
        _ = ∑ n ∈ E, ez n u.1 • z n := basisProj_finset hZ hz E u.1
    have hv : v.1 = ∑ n ∈ E, ez n v.1 • z n := by
      calc
        v.1 = basisProj hZ hz S v.1 := ((mem_range_basisProj_iff hZ hz S v.1).mp v.2).symm
        _ = basisProj hZ hz (E : Set ℕ) v.1 := by rw [hES]
        _ = ∑ n ∈ E, ez n v.1 • z n := basisProj_finset hZ hz E v.1
    rw [hu, hv]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have hEq : ez n u.1 = ez n v.1 := congrFun h ⟨n, hn⟩
      rw [hEq]
  exact Module.Finite.of_injective φ hinj

/-- Finite-set peel-off topological isomorphism: for any finite `E ⊆ S`,
`(basisProj hZ hz S).range ≃L[𝕜] (basisProj hZ hz (S \ E)).range × (Fin E.card → 𝕜)`. -/
noncomputable def basisRangePeelEquiv (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    (S : Set ℕ) (E : Finset ℕ) (hES : (E : Set ℕ) ⊆ S) :
    (basisProj hZ hz S).range ≃L[𝕜]
      (basisProj hZ hz (S \ (E : Set ℕ))).range × (Fin E.card → 𝕜) := by
  classical
  let S' : Set ℕ := S \ (E : Set ℕ)
  let eqv := E.equivFin
  have hdisj : Disjoint S' (E : Set ℕ) := Set.disjoint_sdiff_left
  have hunion : S' ∪ (E : Set ℕ) = S := Set.sdiff_union_of_subset hES
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨hbio, _, _⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  let toCLM : (basisProj hZ hz S).range →L[𝕜]
      (basisProj hZ hz S').range × (Fin E.card → 𝕜) :=
    ContinuousLinearMap.prod
      (((basisProj hZ hz S').codRestrict (basisProj hZ hz S').range
        (fun w ↦ ⟨w, rfl⟩)).comp (basisProj hZ hz S).range.subtypeL)
      (ContinuousLinearMap.pi fun i ↦
        (ez (eqv.symm i).1).comp (basisProj hZ hz S).range.subtypeL)
  have hinv_mem : ∀ p : (basisProj hZ hz S').range × (Fin E.card → 𝕜),
      p.1.1 + ∑ i : Fin E.card, p.2 i • z (eqv.symm i).1 ∈ (basisProj hZ hz S).range := fun p ↦ by
    rw [mem_range_basisProj_iff]
    have hp1 : basisProj hZ hz S p.1.1 = p.1.1 := by
      have h1 : basisProj hZ hz S' p.1.1 = p.1.1 :=
        (mem_range_basisProj_iff hZ hz S' p.1.1).mp p.1.2
      have h4 : basisProj hZ hz (E : Set ℕ) p.1.1 = 0 := by
        rw [← h1]
        exact basisProj_eq_zero_of_disjoint hZ hz hdisj.symm p.1.1
      rw [← hunion, basisProj_union_of_disjoint hZ hz hdisj, h1, h4, add_zero]
    rw [map_add, hp1, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, basisProj_basis, Set.indicator_of_mem (hES (eqv.symm i).2)]
  let invCLM_Z : (basisProj hZ hz S').range × (Fin E.card → 𝕜) →L[𝕜] Z :=
    ((basisProj hZ hz S').range.subtypeL.comp (ContinuousLinearMap.fst 𝕜 _ _)) +
      ∑ i : Fin E.card,
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd 𝕜 _ _)).smulRight
          (z (eqv.symm i).1)
  have hinv_eq : ∀ p, invCLM_Z p = p.1.1 + ∑ i : Fin E.card, p.2 i • z (eqv.symm i).1 := fun p ↦ by
    simp [invCLM_Z]
  let invCLM : (basisProj hZ hz S').range × (Fin E.card → 𝕜) →L[𝕜]
      (basisProj hZ hz S).range :=
    invCLM_Z.codRestrict (basisProj hZ hz S).range fun p ↦ by rw [hinv_eq p]; exact hinv_mem p
  refine ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun w ↦ ?_) (fun p ↦ ?_)
  · apply Subtype.ext
    change invCLM_Z (toCLM w) = w.1
    rw [hinv_eq]
    have hsumE : ∑ i : Fin E.card, ez (eqv.symm i).1 w.1 • z (eqv.symm i).1 =
        ∑ n ∈ E, ez n w.1 • z n := by
      rw [← Finset.sum_coe_sort E (fun n ↦ ez n w.1 • z n)]
      exact (Fintype.sum_equiv eqv _ _ fun x ↦ by simp).symm
    change basisProj hZ hz S' w.1 +
        ∑ i : Fin E.card, ez (eqv.symm i).1 w.1 • z (eqv.symm i).1 = w.1
    rw [hsumE, ← basisProj_finset hZ hz E w.1, ← basisProj_union_of_disjoint hZ hz hdisj w.1,
      hunion]
    exact (mem_range_basisProj_iff hZ hz S w.1).mp w.2
  · apply Prod.ext
    · apply Subtype.ext
      change basisProj hZ hz S' (invCLM_Z p) = p.1.1
      rw [hinv_eq, map_add, (mem_range_basisProj_iff hZ hz S' p.1.1).mp p.1.2, map_sum]
      have hzero : ∑ i : Fin E.card, basisProj hZ hz S' (p.2 i • z (eqv.symm i).1) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : (eqv.symm i).1 ∉ S' := fun h ↦ h.2 (eqv.symm i).2
        rw [map_smul, basisProj_basis, Set.indicator_of_notMem hnot, smul_zero]
      rw [hzero, add_zero]
    · ext i
      change ez (eqv.symm i).1 (invCLM_Z p) = p.2 i
      rw [hinv_eq, map_add, map_sum]
      have h1 : ez (eqv.symm i).1 p.1.1 = 0 := by
        have hnot : (eqv.symm i).1 ∉ S' := fun h ↦ h.2 (eqv.symm i).2
        rw [← (mem_range_basisProj_iff hZ hz S' p.1.1).mp p.1.2, ez_basisProj,
          Set.indicator_of_notMem hnot]
      have h2 : ∑ j : Fin E.card, ez (eqv.symm i).1 (p.2 j • z (eqv.symm j).1) = p.2 i := by
        rw [Finset.sum_eq_single i]
        · rw [map_smul, hbio, ite_eq_left rfl, smul_eq_mul, mul_one]
        · intro j _ hji
          rw [map_smul, hbio,
            ite_eq_right (fun h ↦ hji (eqv.symm.injective (Subtype.ext h.symm))),
            smul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, zero_add, h2]

end BasisProjections

/-! ### Section 3: Quasi-Normed Subspace Wrapper `SubspaceCopy` -/

section SubspaceWrapper

/-- Diamond-free wrapper equipping a submodule `M ≤ Z` of a quasi-normed space `Z` with the
induced quasi-norm, uniformity, and bornology. -/
@[ext]
structure SubspaceCopy {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    (M : Submodule 𝕜 Z) where
  /-- Underlying element of the submodule `M`. -/
  val : M

instance {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    (M : Submodule 𝕜 Z) : AddCommGroup (SubspaceCopy M) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := SubspaceCopy.ext (add_assoc a.val b.val c.val)
  zero_add a := SubspaceCopy.ext (zero_add a.val)
  add_zero a := SubspaceCopy.ext (add_zero a.val)
  neg_add_cancel a := SubspaceCopy.ext (neg_add_cancel a.val)
  add_comm a b := SubspaceCopy.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := SubspaceCopy.ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := SubspaceCopy.ext (zero_nsmul a.val)
  nsmul_succ n a := SubspaceCopy.ext (succ_nsmul a.val n)
  zsmul_zero' a := SubspaceCopy.ext (zero_zsmul a.val)
  zsmul_succ' n a := SubspaceCopy.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := SubspaceCopy.ext (SubNegMonoid.zsmul_neg' n a.val)

instance {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    (M : Submodule 𝕜 Z) : Module 𝕜 (SubspaceCopy M) where
  smul c a := ⟨c • a.val⟩
  one_smul a := SubspaceCopy.ext (one_smul 𝕜 a.val)
  mul_smul c d a := SubspaceCopy.ext (mul_smul c d a.val)
  smul_zero c := SubspaceCopy.ext (smul_zero c)
  smul_add c a b := SubspaceCopy.ext (smul_add c a.val b.val)
  add_smul c d a := SubspaceCopy.ext (add_smul c d a.val)
  zero_smul a := SubspaceCopy.ext (zero_smul 𝕜 a.val)

instance {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z] [Norm Z]
    (M : Submodule 𝕜 Z) : Norm (SubspaceCopy M) where
  norm a := ‖(a.val : Z)‖

instance {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z] [UniformSpace Z]
    (M : Submodule 𝕜 Z) : UniformSpace (SubspaceCopy M) :=
  UniformSpace.comap (fun a : SubspaceCopy M ↦ (a.val : Z)) inferInstance

instance {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z] [Bornology Z]
    (M : Submodule 𝕜 Z) : Bornology (SubspaceCopy M) :=
  Bornology.induced (fun a : SubspaceCopy M ↦ (a.val : Z))

/-- The coercion `SubspaceCopy M → Z` induces the topology on `SubspaceCopy M`. -/
theorem subspaceCopy_isInducing {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [UniformSpace Z] (M : Submodule 𝕜 Z) :
    Topology.IsInducing (fun a : SubspaceCopy M ↦ (a.val : Z)) :=
  (IsUniformInducing.mk (f := fun a : SubspaceCopy M ↦ (a.val : Z)) rfl).isInducing

instance {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z] [UniformSpace Z]
    [IsTopologicalAddGroup Z] (M : Submodule 𝕜 Z) : IsTopologicalAddGroup (SubspaceCopy M) := by
  have hind := subspaceCopy_isInducing M
  exact
    { continuous_add := hind.continuous_iff.mpr
        (continuous_add.comp ((hind.continuous.comp continuous_fst).prodMk
          (hind.continuous.comp continuous_snd)))
      continuous_neg := hind.continuous_iff.mpr (continuous_neg.comp hind.continuous) }

instance {𝕜 Z : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [UniformSpace Z] [ContinuousSMul 𝕜 Z] (M : Submodule 𝕜 Z) :
    ContinuousSMul 𝕜 (SubspaceCopy M) := by
  have hind := subspaceCopy_isInducing M
  exact ⟨hind.continuous_iff.mpr
    (continuous_smul.comp (continuous_fst.prodMk (hind.continuous.comp continuous_snd)))⟩

/-- Canonical topological linear equivalence `SubspaceCopy M ≃L[𝕜] M`. -/
def subspaceCopyEquiv {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [UniformSpace Z] (M : Submodule 𝕜 Z) : SubspaceCopy M ≃L[𝕜] M where
  toFun a := a.val
  invFun y := ⟨y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr (subspaceCopy_isInducing M).continuous
  continuous_invFun := (subspaceCopy_isInducing M).continuous_iff.mpr continuous_subtype_val

/-- Evaluation formula for `subspaceCopyEquiv`. -/
@[simp]
theorem subspaceCopyEquiv_apply {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [UniformSpace Z] (M : Submodule 𝕜 Z) (a : SubspaceCopy M) :
    subspaceCopyEquiv M a = a.val :=
  rfl

/-- Inverse evaluation formula for `subspaceCopyEquiv`. -/
@[simp]
theorem subspaceCopyEquiv_symm_apply {𝕜 Z : Type*} [Ring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [UniformSpace Z] (M : Submodule 𝕜 Z) (y : M) :
    (subspaceCopyEquiv M).symm y = ⟨y⟩ :=
  rfl

/-- Every submodule wrapper `SubspaceCopy M` inherits the quasi-normed structure from `Z`. -/
theorem subspaceCopy_isQuasiNormedSpace {𝕜 Z : Type*} [RCLike 𝕜]
    [AddCommGroup Z] [Module 𝕜 Z] [Norm Z] [UniformSpace Z] [Bornology Z]
    {KZ : ℝ} (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ) (M : Submodule 𝕜 Z) :
    NormedSpace.IsQuasiNormedSpace 𝕜 (SubspaceCopy M) KZ := by
  refine (NormedSpace.isQuasiNormedSpace_iff _ _ _).mpr
    ⟨hZ.one_le, fun a ↦ hZ.norm_nonneg _, fun a ↦ ?_, fun c a ↦ hZ.norm_smul c _,
      fun a b ↦ hZ.norm_add_le _ _, ?_, fun s ↦ ?_⟩
  · change ‖(a.val : Z)‖ = 0 ↔ a = ⟨0⟩
    rw [hZ.norm_eq_zero]
    exact ⟨fun h ↦ SubspaceCopy.ext (Subtype.ext h), fun h ↦ by rw [h]; rfl⟩
  · exact hZ.uniformity_hasBasis.comap
      (Prod.map (fun a : SubspaceCopy M ↦ (a.val : Z)) (fun a : SubspaceCopy M ↦ (a.val : Z)))
  · rw [Bornology.isBounded_induced, hZ.isBounded_iff]
    exact ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun a ha ↦ hR _ ⟨a, ha, rfl⟩⟩,
      fun ⟨R, hR⟩ ↦ ⟨R, fun _ ⟨a, ha, h⟩ ↦ h ▸ hR a ha⟩⟩

/-- For any enumeration `eS : ℕ ≃ S`, the subsequence `(z (eS k))` forms a normalized
quasi-unconditional basis of `SubspaceCopy (basisProj hZ hz S).range`. -/
theorem subspaceCopy_basis {𝕜 Z : Type*} [RCLike 𝕜]
    [AddCommGroup Z] [Module 𝕜 Z] [Norm Z] [UniformSpace Z] [Bornology Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul 𝕜 Z] [T2Space Z] [CompleteSpace Z]
    {KZ : ℝ} (hZ : NormedSpace.IsQuasiNormedSpace 𝕜 Z KZ)
    {z : ℕ → Z} {ez : ℕ → (Z →L[𝕜] 𝕜)}
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    {S : Set ℕ} (eS : ℕ ≃ S) :
    NormedSpace.IsNormalizedQuasiUnconditionalBasis
      (fun k : ℕ ↦ (⟨⟨z (eS k).1, by
        rw [mem_range_basisProj_iff, basisProj_basis, Set.indicator_of_mem (eS k).2]⟩⟩ :
          SubspaceCopy (basisProj hZ hz S).range))
      (fun k : ℕ ↦ (ez (eS k).1).comp
        ((basisProj hZ hz S).range.subtypeL.comp
          (subspaceCopyEquiv (basisProj hZ hz S).range).toContinuousLinearMap)) := by
  classical
  obtain ⟨hz_ub, hz_n⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨hbio, _, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  let M := (basisProj hZ hz S).range
  let b : ℕ → SubspaceCopy M := fun k ↦
    ⟨⟨z (eS k).1, by rw [mem_range_basisProj_iff, basisProj_basis, Set.indicator_of_mem (eS k).2]⟩⟩
  let eb : ℕ → (SubspaceCopy M →L[𝕜] 𝕜) := fun k ↦
    (ez (eS k).1).comp (M.subtypeL.comp (subspaceCopyEquiv M).toContinuousLinearMap)
  let valAdd : SubspaceCopy M →+ Z :=
    { toFun := fun a ↦ (a.val : Z)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  rw [NormedSpace.isNormalizedQuasiUnconditionalBasis_iff,
    NormedSpace.isQuasiUnconditionalBasis_iff]
  refine ⟨⟨fun i j ↦ ?_, fun x ↦ ?_, Kz, hKz1, fun x σ β hβ ↦ ?_⟩, fun k ↦ hz_n (eS k).1⟩
  · change ez (eS i).1 (z (eS j).1) = if i = j then 1 else 0
    rw [hbio]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right (fun h ↦ hij (eS.injective (Subtype.ext h))), ite_eq_right hij]
  · have h1 := hasSum_basisProj hZ hz S (x.val : Z)
    rw [(mem_range_basisProj_iff hZ hz S (x.val : Z)).mp x.val.2] at h1
    have h3 : HasSum (fun i : S ↦ ez i.1 (x.val : Z) • z i.1) (x.val : Z) :=
      (hasSum_subtype_iff_indicator).mpr h1
    have h4 : HasSum (fun k : ℕ ↦ ez (eS k).1 (x.val : Z) • z (eS k).1) (x.val : Z) :=
      (eS.hasSum_iff).mpr h3
    change Tendsto (fun F : Finset ℕ ↦ ∑ k ∈ F, eb k x • b k) atTop (𝓝 x)
    rw [(subspaceCopy_isInducing M).tendsto_nhds_iff]
    have hcomp : ((fun a : SubspaceCopy M ↦ (a.val : Z)) ∘
        fun F : Finset ℕ ↦ ∑ k ∈ F, eb k x • b k) =
        fun F : Finset ℕ ↦ ∑ k ∈ F, ez (eS k).1 (x.val : Z) • z (eS k).1 := by
      ext F
      change valAdd (∑ k ∈ F, eb k x • b k) = _
      rw [map_sum]
      rfl
    rw [hcomp]
    exact h4
  · let σ' : Finset ℕ := σ.image (fun k ↦ (eS k).1)
    let β' : ℕ → 𝕜 := fun n ↦ if h : n ∈ S then β (eS.symm ⟨n, h⟩) else 0
    have hβ' : ∀ n ∈ σ', ‖β' n‖ ≤ 1 := fun n hn ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hmem : (eS k).1 ∈ S := (eS k).2
      simpa [β', hmem] using hβ k hk
    have hval_sum : ((∑ k ∈ σ, (β k * eb k x) • b k).val : Z) =
        ∑ n ∈ σ', (β' n * ez n (x.val : Z)) • z n := by
      have hinj : Set.InjOn (fun k : ℕ ↦ (eS k).1) (σ : Set ℕ) :=
        fun a _ b _ h ↦ eS.injective (Subtype.ext h)
      have hmap : ((∑ k ∈ σ, (β k * eb k x) • b k).val : Z) =
          ∑ k ∈ σ, (β k * ez (eS k).1 (x.val : Z)) • z (eS k).1 :=
        map_sum valAdd _ σ
      rw [hmap, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmem : (eS k).1 ∈ S := (eS k).2
      simp [β', hmem]
    change ‖((∑ k ∈ σ, (β k * eb k x) • b k).val : Z)‖ ≤ Kz * ‖(x.val : Z)‖
    rw [hval_sum]
    exact hKz (x.val : Z) σ' β' hβ'

end SubspaceWrapper

end PolydiscHardyProj

end
