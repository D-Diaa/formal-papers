/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalEntropyDecay
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockDisintegration

/-!
# Conditional Block Convexity and Exact OU Disintegration

This module supplies the structural disintegration and convexity layer used by
`LocalRelaxation`:

1. **Measurability & integrability for `goeCondBlockMeasure`**:
   - `measurable_lintegral_goeCondBlock`
   - `ae_mem_blockChamber_goeCondBlock`
   - `integrable_of_continuous_goeCondBlock`
2. **Bulk block strong convexity (`condBlockPotential_stronglyConvex_of_extRigid`)**:
   For `y ∈ extRigidEvent N a K τ` and `K ∈ [(1/2) N^{1/4}, N^{1/4}]`, the `K` exterior
   particles in `[a - K, a)` yield strong convexity `c_y ≥ blockConvexConst κ' * N^{7/4}`.
3. **Exact OU exterior marginal and disintegration (`ouExtDensity`, `ouExtMarginal`)**:
   - `ouExtDensity` is globally measurable, nonnegative, strictly positive on `extWeylChamber`,
     and agrees with `∫ u, ouEigDensity N t μ₀ (blockMerge _ u y) ∂σ_y` on `extWeylChamber`.
   - `ouExtMarginal_eq_withDensity` proves
     `ouExtMarginal N a K t μ₀ = (goeExtMarginal N a K).withDensity (ofReal ∘ ouExtDensity)`.
   - `ouExtMarginal_extRigidEvent_compl_le` bounds the exterior rigidity failure probability by the
     full-spectrum failure probability.
   - `sqGradNorm_blockMerge_le` projects the global gradient norm onto the block coordinates.
   - `bochner_disintegrate_ou_nonneg` disintegrates bounded nonnegative block observables under the
     OU eigenvalue law.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Measurability & Integrability Helpers for `goeCondBlockMeasure` -/

private lemma measurable_condBlockWeight_uncurry {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      condBlockWeight ha hN p.2 p.1) := by
  set S : Set ((Fin K → ℝ) × (BlockExt N a K → ℝ)) :=
    {p | p.1 ∈ blockChamber K (p.2 (blockLeftIdx ha hN)) (p.2 (blockRightIdx hN))}
  have hS_open : IsOpen S := by
    have heq : S = (Prod.fst ⁻¹' dysonWeylChamber K) ∩
        (⋂ j : Fin K, {p : (Fin K → ℝ) × (BlockExt N a K → ℝ) |
          p.2 (blockLeftIdx ha hN) < p.1 j}) ∩
        (⋂ j : Fin K, {p : (Fin K → ℝ) × (BlockExt N a K → ℝ) |
          p.1 j < p.2 (blockRightIdx hN)}) := by
      ext ⟨u, y⟩
      dsimp only [S]
      simp only [Set.mem_inter_iff, Set.mem_preimage, mem_dysonWeylChamber_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      rw [blockChamber_def]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun j ↦ (h2 j).1⟩, fun j ↦ (h2 j).2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun j ↦ ⟨h2 j, h3 j⟩⟩
    rw [heq]
    refine (((isOpen_dysonWeylChamber K).preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        ((continuous_apply (blockLeftIdx ha hN)).comp continuous_snd)
        ((continuous_apply j).comp continuous_fst))).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        ((continuous_apply j).comp continuous_fst)
        ((continuous_apply (blockRightIdx hN)).comp continuous_snd))
  have heq :
      (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦ condBlockWeight ha hN p.2 p.1) =
      S.indicator (fun p ↦ ENNReal.ofReal
        (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.1 j) ^ 2) *
          (∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.1 q.1.2 - p.1 q.1.1)) *
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then p.1 j - p.2 r else p.2 r - p.1 j))) := by
    funext ⟨u, y⟩
    rw [condBlockWeight_def]
    by_cases h : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (u, y) ∈ S from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (u, y) ∉ S from h)]
  rw [heq]
  refine Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp ?_) hS_open.measurableSet
  have h1 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.1 j) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_fst).pow 2))
  have h2 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      ∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.1 q.1.2 - p.1 q.1.1)) :=
    continuous_finsetProd _ fun q _ ↦
      ((continuous_apply q.1.2).comp continuous_fst).sub
        ((continuous_apply q.1.1).comp continuous_fst)
  have h3 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then p.1 j - p.2 r else p.2 r - p.1 j)) :=
    continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun r _ ↦ by
      by_cases hlt : r.1.val < a
      · simp only [hlt, ↓reduceIte]
        exact ((continuous_apply j).comp continuous_fst).sub
          ((continuous_apply r).comp continuous_snd)
      · simp only [hlt, ↓reduceIte]
        exact ((continuous_apply r).comp continuous_snd).sub
          ((continuous_apply j).comp continuous_fst)
  exact ((h1.mul h2).mul h3).measurable

private lemma measurable_condBlockZ {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    Measurable (condBlockZ ha hN) := by
  have heq : condBlockZ ha hN = fun y ↦ ∫⁻ u, condBlockWeight ha hN y u ∂volume := by
    funext y
    rw [condBlockZ_def, ← lintegral_indicator
      (isOpen_blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).measurableSet]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, condBlockWeight_of_not_mem ha hN hu]
  rw [heq]
  exact ((measurable_condBlockWeight_uncurry ha hN).comp measurable_swap).lintegral_prod_right'

/-- Measurability of `y ↦ ∫⁻ u, G (u, y) ∂(goeCondBlockMeasure ha hN y)` for any jointly
measurable `G : (Fin K → ℝ) × (BlockExt N a K → ℝ) → ℝ≥0∞`. -/
theorem measurable_lintegral_goeCondBlock {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {G : (Fin K → ℝ) × (BlockExt N a K → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun y : BlockExt N a K → ℝ ↦
      ∫⁻ u, G (u, y) ∂(goeCondBlockMeasure ha hN y)) := by
  have hcond_eq : ∀ y : BlockExt N a K → ℝ,
      ∫⁻ u, G (u, y) ∂(goeCondBlockMeasure ha hN y) =
        (condBlockZ ha hN y)⁻¹ *
          ∫⁻ u, condBlockWeight ha hN y u * G (u, y) ∂volume := fun y ↦ by
    have hc_meas : Measurable (condBlockWeight ha hN y) :=
      (measurable_condBlockWeight_uncurry ha hN).comp (measurable_id.prodMk measurable_const)
    have hGy_meas : Measurable (fun u ↦ G (u, y)) :=
      hG.comp (measurable_id.prodMk measurable_const)
    rw [goeCondBlockMeasure_def, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ hc_meas hGy_meas]
    congr 1
    rw [← lintegral_indicator
      (isOpen_blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).measurableSet]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    · rw [Set.indicator_of_mem hu]; rfl
    · rw [Set.indicator_of_notMem hu, condBlockWeight_of_not_mem ha hN hu, zero_mul]
  have heq : (fun y ↦ ∫⁻ u, G (u, y) ∂(goeCondBlockMeasure ha hN y)) =
      fun y ↦ (condBlockZ ha hN y)⁻¹ *
        ∫⁻ u, condBlockWeight ha hN y u * G (u, y) ∂volume :=
    funext hcond_eq
  rw [heq]
  exact (measurable_condBlockZ ha hN).inv.mul
    ((((measurable_condBlockWeight_uncurry ha hN).mul hG).comp
      measurable_swap).lintegral_prod_right')

/-- `goeCondBlockMeasure ha hN y` is supported inside the open chamber
`blockChamber K (y_L) (y_R)`. -/
theorem ae_mem_blockChamber_goeCondBlock {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} :
    ∀ᵐ u ∂(goeCondBlockMeasure ha hN y),
      u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
  set Ω := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  rw [ae_iff, show {u | u ∉ Ω} = Ωᶜ from rfl, goeCondBlockMeasure_def,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ (isOpen_blockChamber K _ _).measurableSet.compl,
    Measure.restrict_restrict (isOpen_blockChamber K _ _).measurableSet.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- Every continuous function on `Fin K → ℝ` is integrable under `goeCondBlockMeasure ha hN y`
for `y ∈ extWeylChamber N a K`, because the support `blockChamber` is bounded. -/
theorem integrable_of_continuous_goeCondBlock {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {φ : (Fin K → ℝ) → ℝ} (hφ : Continuous φ) :
    Integrable φ (goeCondBlockMeasure ha hN y) := by
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set B : Set (Fin K → ℝ) := Set.univ.pi fun _ ↦ Set.Icc yL yR
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M, hM⟩ := hB_cpt.exists_bound_of_continuousOn hφ.continuousOn
  refine (integrable_const M).mono' hφ.aestronglyMeasurable ?_
  filter_upwards [ae_mem_blockChamber_goeCondBlock ha hN] with u hu
  rw [blockChamber_def] at hu
  have huB : u ∈ B := fun j _ ↦ ⟨(hu.2 j).1.le, (hu.2 j).2.le⟩
  exact hM u huB

theorem measurable_blockMerge_uncurry {N a K : ℕ} (h : a + K ≤ N) :
    Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦ blockMerge h p.1 p.2) := by
  have heq : (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦ blockMerge h p.1 p.2) =
      (blockSplitEquiv h).symm := funext fun p ↦ (blockSplitEquiv_symm_apply h p).symm
  rw [heq]; exact (blockSplitEquiv h).symm.measurable

theorem continuous_blockMerge_left {N a K : ℕ} (h : a + K ≤ N)
    (y : BlockExt N a K → ℝ) :
    Continuous (fun u : Fin K → ℝ ↦ blockMerge h u y) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : a ≤ i.val ∧ i.val < a + K
  · have heq : (fun u : Fin K → ℝ ↦ blockMerge h u y i) =
        fun u ↦ u ⟨i.val - a, by omega⟩ := funext fun u ↦ by
      rw [blockMerge_def]; simp [hi]
    rw [heq]; exact continuous_apply _
  · have heq : (fun u : Fin K → ℝ ↦ blockMerge h u y i) =
        fun _ ↦ y ⟨i, by omega⟩ := funext fun u ↦ by
      rw [blockMerge_def]; simp [hi]
    rw [heq]; exact continuous_const

theorem contDiff_blockMerge_left {N a K : ℕ} (h : a + K ≤ N)
    (y : BlockExt N a K → ℝ) :
    ContDiff ℝ 1 (fun u : Fin K → ℝ ↦ blockMerge h u y) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases hi : a ≤ i.val ∧ i.val < a + K
  · have heq : (fun u : Fin K → ℝ ↦ blockMerge h u y i) =
        fun u ↦ u ⟨i.val - a, by omega⟩ := funext fun u ↦ by
      rw [blockMerge_def]; simp [hi]
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ)
      ⟨i.val - a, by omega⟩).contDiff
  · have heq : (fun u : Fin K → ℝ ↦ blockMerge h u y i) =
        fun _ ↦ y ⟨i, by omega⟩ := funext fun u ↦ by
      rw [blockMerge_def]; simp [hi]
    rw [heq]; exact contDiff_const

/-! ## Section 2: Bulk Block Strong Convexity from Exterior Rigidity -/

/-- Explicit positive convexity constant depending only on the bulk margin `κ' ∈ (0, 1/2)`. -/
def blockConvexConst (κ' : ℝ) : ℝ :=
  1 / (4 * Real.pi / Real.sqrt (κ' / 2) + 1) ^ 2

/-- Definitional expansion of `ProbabilityTheory.blockConvexConst`. -/
theorem blockConvexConst_def (κ' : ℝ) :
    blockConvexConst κ' = 1 / (4 * Real.pi / Real.sqrt (κ' / 2) + 1) ^ 2 := (rfl)

@[simp]
theorem blockConvexConst_zero : blockConvexConst 0 = 1 := by
  rw [blockConvexConst_def]
  simp

theorem blockConvexConst_pos {κ' : ℝ} (hκ' : 0 < κ') : 0 < blockConvexConst κ' := by
  rw [blockConvexConst_def]
  have : 0 < Real.sqrt (κ' / 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- For sufficiently large `N` (depending only on `κ'` and `τ`), every bulk block `[a, a + K)`
with `(1/2) N^{1/4} ≤ K ≤ N^{1/4}` and every rigid exterior configuration
`y ∈ extRigidEvent N a K τ` admits strong convexity `c_y ≥ blockConvexConst κ' * N^{7/4}`
for `condBlockPotential`. -/
theorem condBlockPotential_stronglyConvex_of_extRigid {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ∃ N₀ : ℕ, ∀ (N a K : ℕ), N₀ ≤ N →
      ∀ (ha : 1 ≤ a) (hN : a + K < N),
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ y ∈ extRigidEvent N a K τ,
          ∃ c_y : ℝ,
            blockConvexConst κ' * (N : ℝ) ^ (7 / 4 : ℝ) ≤ c_y ∧
            IsStronglyConvexOn
              (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
              (condBlockPotential (le_of_lt hN) y) c_y := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  obtain ⟨N_bulk, hN_bulk⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (3 / 4 : ℝ)) (by norm_num) (4 / κ')
  obtain ⟨N_rig, hN_rig⟩ := PaperLib.Probability.exists_nat_le_rpow
    (σ := (1 / 4 : ℝ) - 4 * τ) (by linarith) (160 * (κ' / 2) ^ (-(1 / 3 : ℝ)))
  refine ⟨max 2 (max N_bulk N_rig), fun N a K hN0 ha hN ha_lo hR_hi hK_lo hK_hi y hy ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN0
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_bulk_le : N_bulk ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hN_rig_le : N_rig ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
  have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by linarith
  have h2N14 : 2 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (κ' / 2) * (N : ℝ) := by
    have h1 : 4 / κ' ≤ (N : ℝ) ^ (3 / 4 : ℝ) := hN_bulk N hN_bulk_le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ)).le
    have hmul : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    rw [hmul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ' / 2 by positivity)
    have hl : (κ' / 2) * (4 / κ' * (N : ℝ) ^ (1 / 4 : ℝ)) =
        2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      field_simp [hκ'_pos.ne']; ring
    linarith
  have hK_add1 : (K : ℝ) + 1 ≤ (κ' / 2) * (N : ℝ) := by linarith
  have hKa : K ≤ a := by
    have : (K : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast this
  set S : Finset (BlockExt N a K) :=
    Finset.univ.filter fun r : BlockExt N a K ↦ a - K ≤ r.1.val ∧ r.1.val < a
  have hS_card : S.card = K := by
    have hbij : S.card = (Finset.univ : Finset (Fin K)).card := by
      refine Finset.card_bij (fun (r : BlockExt N a K) hr ↦
          ⟨r.1.val - (a - K), by
            have hmem := (Finset.mem_filter.mp hr).2
            omega⟩) ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        have hval : r₁.1.val - (a - K) = r₂.1.val - (a - K) := congrArg Fin.val heq
        apply Subtype.ext; apply Fin.ext; omega
      · intro j _
        have hj : j.val < K := j.isLt
        let r : BlockExt N a K :=
          ⟨⟨a - K + j.val, by omega⟩, Or.inl (by change a - K + j.val < a; omega)⟩
        refine ⟨r, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [r]; omega,
            by dsimp only [r]; omega⟩
        · apply Fin.ext; dsimp only [r]; omega
    simpa using hbij
  set C_sp : ℝ := 4 * Real.pi / Real.sqrt (κ' / 2) + 1
  have hC_sp_pos : 0 < C_sp := by
    dsimp only [C_sp]
    have : 0 < Real.sqrt (κ' / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set R : ℝ := C_sp * (K : ℝ) / (N : ℝ)
  have hR_pos : 0 < R := by positivity
  have hbulk_tol : 2 * bulkRigidityScale N κ' τ ≤ (K : ℝ) / (N : ℝ) := by
    have h1 : 160 * (κ' / 2) ^ (-(1 / 3 : ℝ)) ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - 4 * τ) :=
      hN_rig N hN_rig_le
    have h2 : 80 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h1
        (Real.rpow_pos_of_pos hN_pos (-(1 : ℝ) + 4 * τ)).le
      have hr : (N : ℝ) ^ ((1 / 4 : ℝ) - 4 * τ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
          (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [hr] at hm; linarith
    have hK_div : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (K : ℝ) / (N : ℝ) := by
      have hd := div_le_div_of_nonneg_right hK_lo hN_pos.le
      have hpow : ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) =
          (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), mul_assoc, ← Real.rpow_add hN_pos]
        congr 2; norm_num
      linarith
    rw [bulkRigidityScale_def]; linarith
  have hS_bd : ∀ r ∈ S,
      (r.1.val < a → y (blockRightIdx hN) - y r ≤ R) ∧
      (¬r.1.val < a → y r - y (blockLeftIdx ha hN) ≤ R) := by
    intro r hr
    have hmem := (Finset.mem_filter.mp hr).2
    refine ⟨fun _ ↦ ?_, fun hnot ↦ absurd hmem.2 hnot⟩
    rw [extRigidEvent_def] at hy
    have hr_lo : (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) := by
      have hle : (a - K : ℝ) ≤ (r.1.val : ℝ) := by
        have : ((a - K : ℕ) : ℝ) ≤ (r.1.val : ℝ) := by exact_mod_cast hmem.1
        rwa [Nat.cast_sub hKa] at this
      linarith
    have hr_hi : (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
      have : (r.1.val : ℝ) + 1 ≤ ((a + K : ℕ) : ℝ) := by
        have : r.1.val + 1 ≤ a + K := by omega
        exact_mod_cast this
      linarith
    have hright_val : (blockRightIdx hN).1.val = a + K := by rw [blockRightIdx_def]
    have hR_lo : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) := by
      rw [hright_val]
      have : (r.1.val : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
        exact_mod_cast (show r.1.val ≤ a + K by omega)
      linarith
    have hR_hi' : ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
      rw [hright_val]; push_cast at hR_hi ⊢; linarith
    have htol_r : |y r - classicalIncLoc N r.1| ≤ bulkRigidityScale N κ' τ :=
      (hy.2 r).trans (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hr_lo hr_hi)
    have htol_R : |y (blockRightIdx hN) - classicalIncLoc N (blockRightIdx hN).1| ≤
        bulkRigidityScale N κ' τ :=
      (hy.2 (blockRightIdx hN)).trans
        (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hR_lo hR_hi')
    have hle_idx : r.1 ≤ (blockRightIdx hN).1 := by
      rw [Fin.le_def, hright_val]; omega
    have hγ_diff := classicalIncLoc_sub_le_bulk hN1 hκ2_mem hle_idx hr_lo hR_hi'
    have hspan : ((blockRightIdx hN).1.val - r.1.val : ℕ) ≤ 2 * K := by rw [hright_val]; omega
    have hspan_r : (((blockRightIdx hN).1.val - r.1.val : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      exact_mod_cast hspan
    have hγ_le : classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N r.1 ≤
        (4 * Real.pi / Real.sqrt (κ' / 2)) * (K : ℝ) / (N : ℝ) := by
      have hcoef_nn : 0 ≤ 2 * Real.pi / Real.sqrt (κ' / 2) := by positivity
      calc classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N r.1
          ≤ (2 * Real.pi / Real.sqrt (κ' / 2)) *
              (((blockRightIdx hN).1.val - r.1.val : ℕ) : ℝ) / (N : ℝ) := hγ_diff
        _ ≤ (2 * Real.pi / Real.sqrt (κ' / 2)) * (2 * (K : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hspan_r hcoef_nn) hN_pos.le
        _ = (4 * Real.pi / Real.sqrt (κ' / 2)) * (K : ℝ) / (N : ℝ) := by ring
    have h1 := (abs_le.mp htol_R).2
    have h2 := (abs_le.mp htol_r).1
    calc y (blockRightIdx hN) - y r
        ≤ (classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N r.1) +
            2 * bulkRigidityScale N κ' τ := by linarith
      _ ≤ (4 * Real.pi / Real.sqrt (κ' / 2)) * (K : ℝ) / (N : ℝ) + (K : ℝ) / (N : ℝ) :=
          add_le_add hγ_le hbulk_tol
      _ = R := by dsimp only [R, C_sp]; ring
  have hy_ch : y ∈ extWeylChamber N a K := by
    rw [extRigidEvent_def] at hy; exact hy.1
  have hsc := isStronglyConvexOn_condBlockPotential ha hN hy_ch hR_pos hS_bd
  refine ⟨(N : ℝ) / 2 + (S.card : ℝ) / R ^ 2, ?_, hsc⟩
  rw [hS_card, blockConvexConst_def]
  have hKR : (K : ℝ) / R ^ 2 = (1 / C_sp ^ 2) * ((N : ℝ) ^ 2 / (K : ℝ)) := by
    dsimp only [R]; field_simp [hC_sp_pos.ne', hK_pos_r.ne', hN_pos.ne']
  have hN2K : (N : ℝ) ^ (7 / 4 : ℝ) ≤ (N : ℝ) ^ 2 / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos_r]
    calc (N : ℝ) ^ (7 / 4 : ℝ) * (K : ℝ)
        ≤ (N : ℝ) ^ (7 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hK_hi (Real.rpow_pos_of_pos hN_pos _).le
      _ = (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      _ = (N : ℝ) ^ 2 := Real.rpow_two _
  have h1 : (1 / C_sp ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) ≤ (K : ℝ) / R ^ 2 := by
    rw [hKR]; exact mul_le_mul_of_nonneg_left hN2K (by positivity)
  linarith [show (0 : ℝ) ≤ (N : ℝ) / 2 by positivity]

/-! ## Section 3: Exact Disintegration of `ouEigDensity` and Exterior Marginal -/

/-- Exterior marginal density of the OU eigenvalue law relative to `goeExtMarginal N a K`,
defined via `lintegral` so it is globally measurable and nonnegative everywhere. On
`extWeylChamber N a K` it agrees identically with
`∫ u, ouEigDensity N t μ₀ (blockMerge _ u y) ∂(goeCondBlockMeasure ha hN y)`. -/
def ouExtDensity {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (y : BlockExt N a K → ℝ) : ℝ :=
  (∫⁻ u, ENNReal.ofReal (ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y))
    ∂(goeCondBlockMeasure ha hN y)).toReal

/-- Definitional expansion of `ProbabilityTheory.ouExtDensity`. -/
theorem ouExtDensity_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (y : BlockExt N a K → ℝ) :
    ouExtDensity ha hN t μ₀ y =
      (∫⁻ u, ENNReal.ofReal (ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y))
        ∂(goeCondBlockMeasure ha hN y)).toReal := (rfl)

theorem ouExtDensity_nonneg {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (y : BlockExt N a K → ℝ) :
    0 ≤ ouExtDensity ha hN t μ₀ y := ENNReal.toReal_nonneg

@[simp]
theorem ouExtDensity_of_le_left {N a K : ℕ} (hK : 1 ≤ K) (ha : 1 ≤ a) (hN : a + K < N)
    (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    {y : BlockExt N a K → ℝ} (hle : y (blockRightIdx hN) ≤ y (blockLeftIdx ha hN)) :
    ouExtDensity ha hN t μ₀ y = 0 := by
  have hempty : blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) = ∅ := by
    ext u
    simp only [blockChamber_def, mem_empty_iff_false, iff_false]
    intro hu
    have h0 := hu.2 ⟨0, hK⟩
    linarith [h0.1, h0.2]
  have hwd0 : Measure.withDensity (0 : Measure (Fin K → ℝ)) (condBlockWeight ha hN y) = 0 := by
    ext s hs; rw [withDensity_apply _ hs, Measure.restrict_zero, lintegral_zero_measure]; rfl
  rw [ouExtDensity_def, goeCondBlockMeasure_def, hempty, Measure.restrict_empty,
    hwd0, smul_zero, lintegral_zero_measure, ENNReal.toReal_zero]

theorem measurable_ouExtDensity {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    Measurable (ouExtDensity ha hN t μ₀) := by
  have hN1 : 1 ≤ N := by omega
  have hG : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      ENNReal.ofReal (ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) p.1 p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.measurable.comp
        (measurable_blockMerge_uncurry (le_of_lt hN)))
  have heq : ouExtDensity ha hN t μ₀ = fun y ↦
      (∫⁻ u, ENNReal.ofReal (ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y))
        ∂(goeCondBlockMeasure ha hN y)).toReal :=
    funext fun y ↦ ouExtDensity_def ha hN t μ₀ y
  rw [heq]
  exact ENNReal.measurable_toReal.comp (measurable_lintegral_goeCondBlock ha hN hG)

theorem ouExtDensity_eq_integral {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    ouExtDensity ha hN t μ₀ y =
      ∫ u, ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y)
        ∂(goeCondBlockMeasure ha hN y) := by
  have hN1 : 1 ≤ N := by omega
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  have hcont : Continuous (fun u ↦ ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y)) :=
    (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
  have hint : Integrable (fun u ↦ ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y))
      (goeCondBlockMeasure ha hN y) :=
    integrable_of_continuous_goeCondBlock ha hN hy hcont
  rw [ouExtDensity_def, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ ouEigDensity_nonneg _ _ _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ouEigDensity_nonneg _ _ _ _)]

theorem ouExtDensity_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    0 < ouExtDensity ha hN t μ₀ y := by
  have hN1 : 1 ≤ N := by omega
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  rw [ouExtDensity_eq_integral ha hN ht μ₀ hbd hy]
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set B : Set (Fin K → ℝ) := Set.univ.pi fun _ ↦ Set.Icc yL yR
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hLR : yL < yR := by
    rw [extWeylChamber_def] at hy
    exact hy (blockLeftIdx ha hN) (blockRightIdx hN) (by
      rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  have hB_ne : B.Nonempty := ⟨fun _ ↦ yL, fun _ _ ↦ ⟨le_rfl, hLR.le⟩⟩
  have hcont : Continuous (fun u ↦ ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y)) :=
    (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
  obtain ⟨u₀, _, hu₀⟩ := hB_cpt.exists_isMinOn hB_ne hcont.continuousOn
  set m := ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u₀ y)
  have hm_pos : 0 < m := ouEigDensity_pos hN1 ht μ₀ hbd _
  have hint := integrable_of_continuous_goeCondBlock ha hN hy hcont
  have hae : ∀ᵐ u ∂(goeCondBlockMeasure ha hN y),
      m ≤ ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y) := by
    filter_upwards [ae_mem_blockChamber_goeCondBlock ha hN] with u hu
    rw [blockChamber_def] at hu
    exact hu₀ (fun j _ ↦ ⟨(hu.2 j).1.le, (hu.2 j).2.le⟩)
  calc 0 < m := hm_pos
    _ = ∫ _u, m ∂(goeCondBlockMeasure ha hN y) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ∫ u, ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y)
          ∂(goeCondBlockMeasure ha hN y) := integral_mono_ae (integrable_const m) hint hae

theorem ofReal_ouExtDensity_eq_lintegral {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    ENNReal.ofReal (ouExtDensity ha hN t μ₀ y) =
      ∫⁻ u, ENNReal.ofReal (ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y))
        ∂(goeCondBlockMeasure ha hN y) := by
  have hN1 : 1 ≤ N := by omega
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  rw [ouExtDensity_def, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (?_ : _ ≤ ENNReal.ofReal
    (ouMatrixUpperBound N B₀ t))
  calc ∫⁻ u, ENNReal.ofReal (ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y))
          ∂(goeCondBlockMeasure ha hN y)
      ≤ ∫⁻ _u, ENNReal.ofReal (ouMatrixUpperBound N B₀ t)
          ∂(goeCondBlockMeasure ha hN y) :=
        lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (ouEigDensity_le hN1 ht μ₀ hbd _)
    _ = ENNReal.ofReal (ouMatrixUpperBound N B₀ t) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Exterior marginal of the OU eigenvalue law on `BlockExt N a K → ℝ`. -/
def ouExtMarginal (N a K : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) :
    Measure (BlockExt N a K → ℝ) :=
  ((ouCoordMeasure N t μ₀).map
    (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))).map
      (fun x (r : BlockExt N a K) ↦ x r.1)

/-- Definitional expansion of `ProbabilityTheory.ouExtMarginal`. -/
theorem ouExtMarginal_def (N a K : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) :
    ouExtMarginal N a K t μ₀ =
      ((ouCoordMeasure N t μ₀).map
        (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c)
          (isHermitian_realSymOfCoord c))).map
        (fun x (r : BlockExt N a K) ↦ x r.1) := (rfl)

theorem isProbabilityMeasure_ouExtMarginal (N a K : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)] :
    IsProbabilityMeasure (ouExtMarginal N a K t μ₀) := by
  rw [ouExtMarginal_def]
  have hm1 : Measurable
      (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) :=
    (continuous_realIncreasingEigenvalues N).measurable
  have hm2 : Measurable (fun (x : Fin N → ℝ) (r : BlockExt N a K) ↦ x r.1) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have _ : IsProbabilityMeasure ((ouCoordMeasure N t μ₀).map (fun c ↦
      realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))) :=
    ⟨by rw [Measure.map_apply hm1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ⟨by rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

@[simp]
theorem ouExtMarginal_univ (N a K : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)] :
    ouExtMarginal N a K t μ₀ Set.univ = 1 :=
  (isProbabilityMeasure_ouExtMarginal N a K t μ₀).measure_univ

/-- Exact Radon-Nikodym density identity for `ouExtMarginal N a K t μ₀` relative to
`goeExtMarginal N a K`. -/
theorem ouExtMarginal_eq_withDensity {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ouExtMarginal N a K t μ₀ =
      (goeExtMarginal N a K).withDensity
        (fun y ↦ ENNReal.ofReal (ouExtDensity ha hN t μ₀ y)) := by
  have hN1 : 1 ≤ N := by omega
  let proj : (Fin N → ℝ) → (BlockExt N a K → ℝ) := fun x r ↦ x r.1
  have hproj_m : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  ext s hs
  rw [ouExtMarginal_def, Measure.map_apply hproj_m hs,
    map_realIncreasingEigenvalues_ouCoord hN1 ht μ₀ hbd,
    withDensity_apply _ (hproj_m hs), withDensity_apply _ hs,
    ← lintegral_indicator (hproj_m hs), ← lintegral_indicator hs]
  have hf_m : Measurable (fun x ↦ (proj ⁻¹' s).indicator
      (fun x ↦ ENNReal.ofReal (ouEigDensity N t μ₀ x)) x) :=
    (ENNReal.measurable_ofReal.comp
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.measurable).indicator (hproj_m hs)
  rw [lintegral_goeEigenvalueMeasure_disintegrate ha hN hf_m]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_extWeylChamber_goeExtMarginal ha hN] with y hy
  by_cases hys : y ∈ s
  · rw [Set.indicator_of_mem hys, ofReal_ouExtDensity_eq_lintegral ha hN ht μ₀ hbd hy]
    refine lintegral_congr fun u ↦ ?_
    have hmem : blockMerge (le_of_lt hN) u y ∈ proj ⁻¹' s := by
      change (fun r ↦ blockMerge (le_of_lt hN) u y r.1) ∈ s
      have heq : (fun r ↦ blockMerge (le_of_lt hN) u y r.1) = y :=
        funext fun r ↦ blockMerge_ext (le_of_lt hN) u y r
      rwa [heq]
    rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hys]
    have h0 : ∀ u, (proj ⁻¹' s).indicator
        (fun x ↦ ENNReal.ofReal (ouEigDensity N t μ₀ x))
          (blockMerge (le_of_lt hN) u y) = 0 := by
      intro u
      have hnot : blockMerge (le_of_lt hN) u y ∉ proj ⁻¹' s := by
        change (fun r ↦ blockMerge (le_of_lt hN) u y r.1) ∉ s
        have heq : (fun r ↦ blockMerge (le_of_lt hN) u y r.1) = y :=
          funext fun r ↦ blockMerge_ext (le_of_lt hN) u y r
        rwa [heq]
      rw [Set.indicator_of_notMem hnot]
    simp [h0]

/-- Tail probability of `(extRigidEvent N a K τ)ᶜ` under `ouExtMarginal N a K t μ₀` is bounded
by the full-spectrum tail probability `(fullRigidEvent N τ)ᶜ`. -/
theorem ouExtMarginal_extRigidEvent_compl_le {N a K : ℕ} (t τ : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)] :
    (ouExtMarginal N a K t μ₀).real (extRigidEvent N a K τ)ᶜ ≤
      ((ouCoordMeasure N t μ₀).map
        (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c)
          (isHermitian_realSymOfCoord c))).real (fullRigidEvent N τ)ᶜ := by
  let eig : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → Fin N → ℝ :=
    fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  have _ : IsProbabilityMeasure ((ouCoordMeasure N t μ₀).map eig) :=
    ⟨by rw [Measure.map_apply hm_eig MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let proj : (Fin N → ℝ) → (BlockExt N a K → ℝ) := fun x r ↦ x r.1
  have hproj_m : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hsub : fullRigidEvent N τ ⊆ proj ⁻¹' (extRigidEvent N a K τ) := fun x hx ↦ by
    rw [fullRigidEvent_def] at hx
    rw [Set.mem_preimage, extRigidEvent_def]
    refine ⟨?_, fun r ↦ hx.2 r.1⟩
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ (mem_dysonWeylChamber_iff.mp hx.1) hpq
  rw [Measure.real_def, ouExtMarginal_def,
    Measure.map_apply hproj_m (measurableSet_extRigidEvent N a K τ).compl]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.compl_subset_compl.mpr hsub))

/-- Restriction of `sqGradNorm` to block coordinates via `blockMerge`. -/
theorem sqGradNorm_blockMerge_le {N a K : ℕ} (h : a + K ≤ N)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    sqGradNorm (fun v ↦ f (blockMerge h v y)) u ≤ sqGradNorm f (blockMerge h u y) := by
  have hderiv : ∀ j : Fin K,
      fderiv ℝ (fun v ↦ f (blockMerge h v y)) u (Pi.single j 1) =
        fderiv ℝ f (blockMerge h u y) (Pi.single (blockIdx h j) 1) := fun j ↦ by
    have hbm_lin : HasFDerivAt (fun v ↦ blockMerge h v y)
        (ContinuousLinearMap.pi fun i : Fin N ↦
          if hi : a ≤ i.val ∧ i.val < a + K then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ)
              ⟨i.val - a, by omega⟩
          else 0) u := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      by_cases hi : a ≤ i.val ∧ i.val < a + K
      · simp only [hi]
        have heq : (fun v ↦ blockMerge h v y i) =
            fun v ↦ v ⟨i.val - a, by omega⟩ :=
          funext fun v ↦ by rw [blockMerge_def]; simp [hi]
        rw [heq]
        exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin K ↦ ℝ) ⟨i.val - a, by omega⟩).hasFDerivAt
      · simp only [hi]
        have heq : (fun v ↦ blockMerge h v y i) =
            fun _ ↦ y ⟨i, by omega⟩ :=
          funext fun v ↦ by rw [blockMerge_def]; simp [hi]
        rw [heq]; exact hasFDerivAt_const _ _
    have hcomp :=
      ((hf.differentiable (by norm_num) (blockMerge h u y)).hasFDerivAt).comp u hbm_lin
    change (fderiv ℝ (f ∘ fun v ↦ blockMerge h v y) u) (Pi.single j 1) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1; funext i
    simp only [ContinuousLinearMap.pi_apply]
    by_cases hi : a ≤ i.val ∧ i.val < a + K
    · rw [dite_eq_left hi, ContinuousLinearMap.proj_apply]
      by_cases hij : i = blockIdx h j
      · subst hij
        rw [Pi.single_eq_same]
        have hidx : (⟨(blockIdx h j).val - a, by omega⟩ : Fin K) = j := by
          apply Fin.ext; change (blockIdx h j).val - a = j.val
          rw [blockIdx_def]; dsimp; omega
        rw [hidx, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hij]
        have hne : (⟨i.val - a, by omega⟩ : Fin K) ≠ j := by
          intro heq; apply hij; apply Fin.ext
          have hv : i.val - a = j.val := congrArg Fin.val heq
          rw [blockIdx_def]; dsimp; omega
        rw [Pi.single_eq_of_ne hne]
    · rw [dite_eq_right hi]
      have hij : i ≠ blockIdx h j := by
        intro heq; apply hi; rw [heq, blockIdx_def]; dsimp; omega
      rw [Pi.single_eq_of_ne hij]; rfl
  rw [sqGradNorm_def, sqGradNorm_def]
  simp_rw [hderiv]
  have hinj : Function.Injective (blockIdx h) := fun j₁ j₂ heq ↦ by
    apply Fin.ext
    have := congrArg Fin.val heq
    rw [blockIdx_def, blockIdx_def] at this; dsimp at this; omega
  calc ∑ j : Fin K, (fderiv ℝ f (blockMerge h u y) (Pi.single (blockIdx h j) 1)) ^ 2
      = ∑ i ∈ Finset.univ.image (blockIdx h),
          (fderiv ℝ f (blockMerge h u y) (Pi.single i 1)) ^ 2 := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
    _ ≤ ∑ i : Fin N, (fderiv ℝ f (blockMerge h u y) (Pi.single i 1)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Exact Bochner disintegration for nonnegative bounded measurable block observables under the
OU eigenvalue law. -/
theorem bochner_disintegrate_ou_nonneg {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {t B₀ M_H : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {H : (Fin K → ℝ) → ℝ} (hH_m : Measurable H)
    (hH_nn : ∀ u, 0 ≤ H u) (hH_le : ∀ u, H u ≤ M_H) :
    let ν := (ouCoordMeasure N t μ₀).map
      (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))
    ∫ x, H (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν =
      ∫ y, (∫ u, H u *
          (ouEigDensity N t μ₀ (blockMerge (le_of_lt hN) u y) / ouExtDensity ha hN t μ₀ y)
          ∂(goeCondBlockMeasure ha hN y))
        ∂(ouExtMarginal N a K t μ₀) := by
  have hN1 : 1 ≤ N := by omega
  have hM_nn : 0 ≤ M_H := (hH_nn 0).trans (hH_le 0)
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN1
  have _ : IsProbabilityMeasure (goeExtMarginal N a K) :=
    isProbabilityMeasure_goeExtMarginal hN1
  have _ : IsProbabilityMeasure (ouExtMarginal N a K t μ₀) :=
    isProbabilityMeasure_ouExtMarginal N a K t μ₀
  let f := ouEigDensity N t μ₀
  let Z := ouExtDensity ha hN t μ₀
  let ν := (ouCoordMeasure N t μ₀).map
    (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))
  have hν_wd : ν = (goeEigenvalueMeasure N).withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
    map_realIncreasingEigenvalues_ouCoord hN1 ht μ₀ hbd
  have hprob_ν : IsProbabilityMeasure ν := by
    have hm : Measurable
        (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
          realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) :=
      (continuous_realIncreasingEigenvalues N).measurable
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hHb_m : Measurable (fun x : Fin N → ℝ ↦ H (fun j ↦ x (blockIdx (le_of_lt hN) j))) :=
    hH_m.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  have hint_lhs :
      Integrable (fun x : Fin N → ℝ ↦ H (fun j ↦ x (blockIdx (le_of_lt hN) j))) ν := by
    refine (integrable_const M_H).mono' hHb_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hH_nn _)]; exact hH_le _
  let g_ext : (BlockExt N a K → ℝ) → ℝ := fun y ↦
    (Z y)⁻¹ * (∫⁻ u, ENNReal.ofReal (H u * f (blockMerge (le_of_lt hN) u y))
      ∂(goeCondBlockMeasure ha hN y)).toReal
  have hg_m : Measurable g_ext := by
    have hZ_m : Measurable Z := measurable_ouExtDensity ha hN ht μ₀ hbd
    have hprod_m : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
        ENNReal.ofReal (H p.1 * f (blockMerge (le_of_lt hN) p.1 p.2))) :=
      ENNReal.measurable_ofReal.comp ((hH_m.comp measurable_fst).mul
        ((contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.measurable.comp
          (measurable_blockMerge_uncurry (le_of_lt hN))))
    exact hZ_m.inv.mul (ENNReal.measurable_toReal.comp
      (measurable_lintegral_goeCondBlock ha hN hprod_m))
  have hae_ch : ∀ᵐ y ∂(ouExtMarginal N a K t μ₀), y ∈ extWeylChamber N a K := by
    rw [ouExtMarginal_eq_withDensity ha hN ht μ₀ hbd]
    have hmZ : Measurable (fun y ↦ ENNReal.ofReal (ouExtDensity ha hN t μ₀ y)) :=
      ENNReal.measurable_ofReal.comp (measurable_ouExtDensity ha hN ht μ₀ hbd)
    exact (ae_withDensity_iff hmZ).mpr (by
      filter_upwards [ae_extWeylChamber_goeExtMarginal ha hN] with y hy _
      exact hy)
  have hto_eq : ∀ y ∈ extWeylChamber N a K,
      g_ext y = ∫ u, H u * (f (blockMerge (le_of_lt hN) u y) / Z y)
          ∂(goeCondBlockMeasure ha hN y) := fun y hy ↦ by
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hf_cont : Continuous (fun u ↦ f (blockMerge (le_of_lt hN) u y)) :=
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
    have hf_le : ∀ u, f (blockMerge (le_of_lt hN) u y) ≤ ouMatrixUpperBound N B₀ t :=
      fun _ ↦ ouEigDensity_le hN1 ht μ₀ hbd _
    have hm_uf : Measurable (fun u ↦ H u * f (blockMerge (le_of_lt hN) u y)) :=
      hH_m.mul hf_cont.measurable
    have hint_u : Integrable (fun u ↦ H u * f (blockMerge (le_of_lt hN) u y))
        (goeCondBlockMeasure ha hN y) := by
      refine (integrable_const (M_H * ouMatrixUpperBound N B₀ t)).mono'
        hm_uf.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hH_nn u) (ouEigDensity_nonneg _ _ _ _))]
      exact mul_le_mul (hH_le u) (hf_le u) (ouEigDensity_nonneg _ _ _ _) hM_nn
    have hl_eq := ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_of_all _ fun u ↦ mul_nonneg (hH_nn u) (ouEigDensity_nonneg _ _ _ _))
    dsimp only [g_ext]
    rw [← hl_eq, ENNReal.toReal_ofReal (integral_nonneg fun u ↦
        mul_nonneg (hH_nn u) (ouEigDensity_nonneg _ _ _ _)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hg_le : ∀ y ∈ extWeylChamber N a K, 0 ≤ g_ext y ∧ g_ext y ≤ M_H := fun y hy ↦ by
    rw [hto_eq y hy]
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hZy_pos : 0 < Z y := ouExtDensity_pos ha hN ht μ₀ hbd hy
    have hf_cont : Continuous (fun u ↦ f (blockMerge (le_of_lt hN) u y)) :=
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
    have hf_int := integrable_of_continuous_goeCondBlock ha hN hy hf_cont
    have hnn : ∀ u, 0 ≤ H u * (f (blockMerge (le_of_lt hN) u y) / Z y) := fun u ↦
      mul_nonneg (hH_nn u) (div_nonneg (ouEigDensity_nonneg _ _ _ _) hZy_pos.le)
    refine ⟨integral_nonneg hnn, ?_⟩
    have hm_uf : Measurable (fun u ↦ H u * f (blockMerge (le_of_lt hN) u y)) :=
      hH_m.mul hf_cont.measurable
    have h1 : Integrable (fun u ↦ H u * (f (blockMerge (le_of_lt hN) u y) / Z y))
        (goeCondBlockMeasure ha hN y) := by
      have heq : (fun u ↦ H u * (f (blockMerge (le_of_lt hN) u y) / Z y)) =
          fun u ↦ (Z y)⁻¹ * (H u * f (blockMerge (le_of_lt hN) u y)) :=
        funext fun u ↦ by ring
      rw [heq]
      refine ((integrable_const (M_H * ouMatrixUpperBound N B₀ t)).mono'
        hm_uf.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)).const_mul _
      rw [Real.norm_of_nonneg (mul_nonneg (hH_nn u) (ouEigDensity_nonneg _ _ _ _))]
      exact mul_le_mul (hH_le u) (ouEigDensity_le hN1 ht μ₀ hbd _)
        (ouEigDensity_nonneg _ _ _ _) hM_nn
    have h2 : Integrable (fun u ↦ M_H * (f (blockMerge (le_of_lt hN) u y) / Z y))
        (goeCondBlockMeasure ha hN y) := (hf_int.div_const (Z y)).const_mul M_H
    calc ∫ u, H u * (f (blockMerge (le_of_lt hN) u y) / Z y) ∂(goeCondBlockMeasure ha hN y)
        ≤ ∫ u, M_H * (f (blockMerge (le_of_lt hN) u y) / Z y)
            ∂(goeCondBlockMeasure ha hN y) :=
          integral_mono h1 h2 fun u ↦
            mul_le_mul_of_nonneg_right (hH_le u)
              (div_nonneg (ouEigDensity_nonneg _ _ _ _) hZy_pos.le)
      _ = M_H * ((∫ u, f (blockMerge (le_of_lt hN) u y)
            ∂(goeCondBlockMeasure ha hN y)) / Z y) := by
          rw [integral_const_mul, integral_div]
      _ = M_H := by
          rw [← ouExtDensity_eq_integral ha hN ht μ₀ hbd hy, div_self hZy_pos.ne', mul_one]
  have hint_g : Integrable g_ext (ouExtMarginal N a K t μ₀) := by
    refine (integrable_const M_H).mono' hg_m.aestronglyMeasurable ?_
    filter_upwards [hae_ch] with y hy
    rw [Real.norm_of_nonneg (hg_le y hy).1]
    exact (hg_le y hy).2
  have hlin_lhs : ENNReal.ofReal (∫ x, H (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (Z y) * ENNReal.ofReal (g_ext y) ∂(goeExtMarginal N a K) := by
    have hfm : Measurable (fun x : Fin N → ℝ ↦ ENNReal.ofReal (f x)) :=
      ENNReal.measurable_ofReal.comp
        (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.measurable
    have hHm_enn : Measurable (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (H (fun j ↦ x (blockIdx (le_of_lt hN) j)))) :=
      ENNReal.measurable_ofReal.comp hHb_m
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ hH_nn _),
      hν_wd, lintegral_withDensity_eq_lintegral_mul _ hfm hHm_enn]
    have hprod_m : Measurable (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (f x) * ENNReal.ofReal (H (fun j ↦ x (blockIdx (le_of_lt hN) j)))) :=
      hfm.mul hHm_enn
    change ∫⁻ x, ENNReal.ofReal (f x) *
        ENNReal.ofReal (H (fun j ↦ x (blockIdx (le_of_lt hN) j)))
        ∂(goeEigenvalueMeasure N) = _
    rw [lintegral_goeEigenvalueMeasure_disintegrate ha hN hprod_m]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_extWeylChamber_goeExtMarginal ha hN] with y hy
    have hZy_pos : 0 < Z y := ouExtDensity_pos ha hN ht μ₀ hbd hy
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hlin_in : ∫⁻ u, ENNReal.ofReal (f (blockMerge (le_of_lt hN) u y)) *
          ENNReal.ofReal (H (fun j ↦ blockMerge (le_of_lt hN) u y (blockIdx (le_of_lt hN) j)))
          ∂(goeCondBlockMeasure ha hN y) =
        ∫⁻ u, ENNReal.ofReal (H u * f (blockMerge (le_of_lt hN) u y))
          ∂(goeCondBlockMeasure ha hN y) := by
      refine lintegral_congr fun u ↦ ?_
      have heq_idx : (fun j ↦ blockMerge (le_of_lt hN) u y (blockIdx (le_of_lt hN) j)) = u :=
        funext fun j ↦ blockMerge_blockIdx (le_of_lt hN) u y j
      rw [heq_idx, ← ENNReal.ofReal_mul (ouEigDensity_nonneg _ _ _ _), mul_comm]
    rw [hlin_in]
    have hne : ∫⁻ u, ENNReal.ofReal (H u * f (blockMerge (le_of_lt hN) u y))
        ∂(goeCondBlockMeasure ha hN y) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (?_ : _ ≤ ENNReal.ofReal
        (M_H * ouMatrixUpperBound N B₀ t))
      calc ∫⁻ u, ENNReal.ofReal (H u * f (blockMerge (le_of_lt hN) u y))
              ∂(goeCondBlockMeasure ha hN y)
          ≤ ∫⁻ _u, ENNReal.ofReal (M_H * ouMatrixUpperBound N B₀ t)
              ∂(goeCondBlockMeasure ha hN y) :=
            lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul (hH_le u) (ouEigDensity_le hN1 ht μ₀ hbd _)
                (ouEigDensity_nonneg _ _ _ _) hM_nn)
        _ = ENNReal.ofReal (M_H * ouMatrixUpperBound N B₀ t) := by
            rw [lintegral_const, measure_univ, mul_one]
    dsimp only [g_ext]
    rw [← ENNReal.ofReal_mul hZy_pos.le, ← mul_assoc, mul_inv_cancel₀ hZy_pos.ne', one_mul,
      ENNReal.ofReal_toReal hne]
  have hlin_rhs : ENNReal.ofReal (∫ y, g_ext y ∂(ouExtMarginal N a K t μ₀)) =
      ∫⁻ y, ENNReal.ofReal (Z y) * ENNReal.ofReal (g_ext y) ∂(goeExtMarginal N a K) := by
    have hnn_g : ∀ᵐ y ∂(ouExtMarginal N a K t μ₀), 0 ≤ g_ext y := by
      filter_upwards [hae_ch] with y hy; exact (hg_le y hy).1
    have hZm_enn : Measurable (fun y ↦ ENNReal.ofReal (Z y)) :=
      ENNReal.measurable_ofReal.comp (measurable_ouExtDensity ha hN ht μ₀ hbd)
    have hgm_enn : Measurable (fun y ↦ ENNReal.ofReal (g_ext y)) :=
      ENNReal.measurable_ofReal.comp hg_m
    rw [ofReal_integral_eq_lintegral_ofReal hint_g hnn_g,
      ouExtMarginal_eq_withDensity ha hN ht μ₀ hbd]
    change ∫⁻ y, ENNReal.ofReal (g_ext y) ∂((goeExtMarginal N a K).withDensity
        (fun y ↦ ENNReal.ofReal (Z y))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hZm_enn hgm_enn]
    rfl
  have hnn_lhs : 0 ≤ ∫ x, H (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν :=
    integral_nonneg fun _ ↦ hH_nn _
  have hnn_rhs : 0 ≤ ∫ y, g_ext y ∂(ouExtMarginal N a K t μ₀) :=
    integral_nonneg_of_ae (by filter_upwards [hae_ch] with y hy; exact (hg_le y hy).1)
  have heq_g : ∫ x, H (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν =
      ∫ y, g_ext y ∂(ouExtMarginal N a K t μ₀) := by
    have hof : ENNReal.ofReal (∫ x, H (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν) =
        ENNReal.ofReal (∫ y, g_ext y ∂(ouExtMarginal N a K t μ₀)) :=
      hlin_lhs.trans hlin_rhs.symm
    have h := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs] at h
  dsimp only
  have heq_g' : ∫ x, H (fun j ↦ x (blockIdx (le_of_lt hN) j))
        ∂((ouCoordMeasure N t μ₀).map
          (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c)
            (isHermitian_realSymOfCoord c))) =
      ∫ y, g_ext y ∂(ouExtMarginal N a K t μ₀) := heq_g
  rw [heq_g']
  exact integral_congr_ae (by filter_upwards [hae_ch] with y hy; exact hto_eq y hy)

end ProbabilityTheory
