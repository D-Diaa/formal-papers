/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockHolley
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BulkRigidity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Rigidity for Conditional Block Gibbs Measures

Transfers `BulkRigidity.eigenvalue_rigidity_of_subgaussian_pi` to `goeEigenvalueMeasure N` and
`goeExtMarginal N a K`, extracts a rigid anchor exterior `z_* ∈ extRigidEvent N a K τ` via Markov
and Tonelli disintegration, and combines `BlockHolley` monotonicity, shift domination, and
same-chamber far-particle oscillation bounds to prove uniform conditional block rigidity:
`σ_y(∃ j, |u_j - γ_{a+j}| > 3 * bulkRigidityScale N κ' τ) ≤ N^{-95}` for EVERY
`y ∈ extRigidEvent N a K τ`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory


/-- Optimal pointwise rigidity tolerance at index `k : Fin N` (symmetric under `k ↦ k.rev`). -/
def rigidityTol (N : ℕ) (τ : ℝ) (k : Fin N) : ℝ :=
  40 * (N : ℝ) ^ (4 * τ) *
    ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
    (N : ℝ) ^ (-(2 / 3 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.rigidityTol`. -/
theorem rigidityTol_def (N : ℕ) (τ : ℝ) (k : Fin N) :
    rigidityTol N τ k =
      40 * (N : ℝ) ^ (4 * τ) *
        ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
        (N : ℝ) ^ (-(2 / 3 : ℝ)) := (rfl)

/-- `rigidityTol N τ` is invariant under index reversal `k ↦ k.rev`. -/
@[simp] theorem rigidityTol_rev (N : ℕ) (τ : ℝ) (k : Fin N) :
    rigidityTol N τ k.rev = rigidityTol N τ k := by
  rw [rigidityTol_def, rigidityTol_def]
  have h1 : k.rev.val + 1 = N - k.val := by simp [Fin.val_rev]; omega
  have h2 : N - k.rev.val = k.val + 1 := by simp [Fin.val_rev]; omega
  rw [h1, h2, min_comm]

/-- `rigidityTol N τ k` is nonnegative. -/
theorem rigidityTol_nonneg (N : ℕ) (τ : ℝ) (k : Fin N) : 0 ≤ rigidityTol N τ k := by
  rw [rigidityTol_def]
  positivity

/-- Uniform bulk rigidity tolerance `Δ_bulk(N, κ', τ) = 40 * (κ'/2)^{-1/3} * N^{-1 + 4τ}`. -/
def bulkRigidityScale (N : ℕ) (κ' τ : ℝ) : ℝ :=
  40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)

/-- Definitional expansion of `ProbabilityTheory.bulkRigidityScale`. -/
theorem bulkRigidityScale_def (N : ℕ) (κ' τ : ℝ) :
    bulkRigidityScale N κ' τ =
      40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := (rfl)

/-- For `k` in the `(κ'/2)`-bulk, `rigidityTol N τ k ≤ bulkRigidityScale N κ' τ`. -/
theorem rigidityTol_le_bulkRigidityScale {N : ℕ} (hN : 1 ≤ N) {κ' τ : ℝ} (hκ' : 0 < κ')
    {k : Fin N} (hkL : (κ' / 2) * (N : ℝ) ≤ (k.val + 1 : ℝ))
    (hkR : (k.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :
    rigidityTol N τ k ≤ bulkRigidityScale N κ' τ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmin_ge : (κ' / 2) * (N : ℝ) ≤ ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) := by
    rw [Nat.cast_min, le_min_iff]
    refine ⟨by exact_mod_cast hkL, ?_⟩
    rw [Nat.cast_sub k.isLt.le]
    linarith
  have hκ2_pos : 0 < κ' / 2 := by positivity
  have hmin_pos : 0 < ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hκ2_pos hN_pos) hmin_ge
  have hrpow_le : ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      ((κ' / 2) * (N : ℝ)) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hκ2_pos hN_pos) hmin_ge (by norm_num)
  rw [Real.mul_rpow hκ2_pos.le hN_pos.le] at hrpow_le
  rw [rigidityTol_def, bulkRigidityScale_def]
  have hN_pow : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) =
      (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; ring
  calc 40 * (N : ℝ) ^ (4 * τ) *
        ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
        (N : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ 40 * (N : ℝ) ^ (4 * τ) *
          ((κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 / 3 : ℝ))) *
          (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
          (by positivity)
    _ = 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) *
          ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
    _ = 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by rw [hN_pow]

/-- Coarse global upper bound `rigidityTol N τ k ≤ 40 * N^{-2/3 + 4τ}` for ALL `k : Fin N`. -/
theorem rigidityTol_le_global {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) (k : Fin N) :
    rigidityTol N τ k ≤ 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmin_ge1 : (1 : ℝ) ≤ ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) := by
    have : 1 ≤ min (k.val + 1) (N - k.val) := le_min (Nat.succ_pos _) (Nat.sub_pos_of_lt k.isLt)
    exact_mod_cast this
  have hrpow : ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    calc ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ (1 : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hmin_ge1 (by norm_num)
      _ = 1 := Real.one_rpow _
  rw [rigidityTol_def]
  have hN_pow : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) =
      (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  calc 40 * (N : ℝ) ^ (4 * τ) *
        ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
        (N : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ 40 * (N : ℝ) ^ (4 * τ) * 1 * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
          (by positivity)
    _ = 40 * ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
    _ = 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) := by rw [hN_pow]

/-- Full-spectrum rigid Weyl event for increasing eigenvalues `x : Fin N → ℝ`. -/
def fullRigidEvent (N : ℕ) (τ : ℝ) : Set (Fin N → ℝ) :=
  dysonWeylChamber N ∩ {x | ∀ k : Fin N, |x k - classicalIncLoc N k| ≤ rigidityTol N τ k}

/-- Definitional expansion of `ProbabilityTheory.fullRigidEvent`. -/
theorem fullRigidEvent_def (N : ℕ) (τ : ℝ) :
    fullRigidEvent N τ =
      dysonWeylChamber N ∩
        {x | ∀ k : Fin N, |x k - classicalIncLoc N k| ≤ rigidityTol N τ k} := (rfl)

/-- `fullRigidEvent N τ` is measurable. -/
theorem measurableSet_fullRigidEvent (N : ℕ) (τ : ℝ) :
    MeasurableSet (fullRigidEvent N τ) := by
  rw [fullRigidEvent_def]
  have h2 : MeasurableSet
      {x : Fin N → ℝ | ∀ k : Fin N, |x k - classicalIncLoc N k| ≤ rigidityTol N τ k} := by
    have : {x : Fin N → ℝ | ∀ k : Fin N, |x k - classicalIncLoc N k| ≤ rigidityTol N τ k} =
        ⋂ k : Fin N, {x | |x k - classicalIncLoc N k| ≤ rigidityTol N τ k} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun k ↦
      (isClosed_le ((continuous_apply k).sub continuous_const).abs continuous_const).measurableSet
  exact (isOpen_dysonWeylChamber N).measurableSet.inter h2

/-- Exterior rigid Weyl event `G_rig` on `BlockExt N a K → ℝ`. -/
def extRigidEvent (N a K : ℕ) (τ : ℝ) : Set (BlockExt N a K → ℝ) :=
  extWeylChamber N a K ∩
    {y | ∀ r : BlockExt N a K, |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1}

/-- Definitional expansion of `ProbabilityTheory.extRigidEvent`. -/
theorem extRigidEvent_def (N a K : ℕ) (τ : ℝ) :
    extRigidEvent N a K τ =
      extWeylChamber N a K ∩
        {y | ∀ r : BlockExt N a K,
          |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1} := (rfl)

/-- `extRigidEvent N a K τ` is measurable. -/
theorem measurableSet_extRigidEvent (N a K : ℕ) (τ : ℝ) :
    MeasurableSet (extRigidEvent N a K τ) := by
  rw [extRigidEvent_def]
  have h2 : MeasurableSet
      {y : BlockExt N a K → ℝ |
        ∀ r : BlockExt N a K, |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1} := by
    have : {y : BlockExt N a K → ℝ |
        ∀ r : BlockExt N a K, |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1} =
        ⋂ r : BlockExt N a K, {y | |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1} := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun r ↦
      (isClosed_le ((continuous_apply r).sub continuous_const).abs continuous_const).measurableSet
  exact (isOpen_extWeylChamber N a K).measurableSet.inter h2

/-- Transfer of `BulkRigidity.eigenvalue_rigidity_of_subgaussian_pi` directly to
`goeEigenvalueMeasure N` and `fullRigidEvent N τ`. -/
theorem goeEigenvalueMeasure_fullRigidEvent_compl_le {τ D : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hD_pos : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (goeEigenvalueMeasure N).real (fullRigidEvent N τ)ᶜ ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀⟩ := eigenvalue_rigidity_of_subgaussian_pi
    (c₁ := 1) (c₂ := 2) (c₃ := 1) (C_K := 2)
    zero_lt_one (by norm_num) zero_le_one (by norm_num) hτ_pos hτ_le hD_pos
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hrow (i : Fin N) :
      |∑ j : Fin N, (∫ r, r ^ 2 ∂(goeEntryMeasure N (upperIdx i j))) - 1| ≤
        1 / (N : ℝ) := by
    have hsum : ∑ j : Fin N, ∫ r, r ^ 2 ∂(goeEntryMeasure N (upperIdx i j)) =
        ((N : ℝ) + 1) / (N : ℝ) := by
      have hterm (j : Fin N) :
          ∫ r, r ^ 2 ∂(goeEntryMeasure N (upperIdx i j)) =
            1 / (N : ℝ) + if j = i then 1 / (N : ℝ) else 0 := by
        rw [integral_sq_goeEntryMeasure]
        have heq : (upperIdx i j).1.1 = (upperIdx i j).1.2 ↔ j = i := by
          rw [upperIdx_def]
          split_ifs with h
          · exact ⟨fun he ↦ he.symm, fun he ↦ he.symm⟩
          · exact ⟨fun he ↦ he, fun he ↦ he⟩
        simp only [heq]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hN_pos.ne']
    rw [hsum, show ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) by field_simp [hN_pos.ne']; ring,
      abs_of_pos (by positivity)]
  obtain ⟨Ω_rig, hΩ_meas, hΩ_prob, hΩ_all, _, _⟩ := hN₀ N ((le_max_right _ _).trans hN)
    (goeEntryMeasure N) (K := Real.toNNReal (2 / (N : ℝ)))
    (fun e ↦ hasSubgaussianMGF_goeEntryMeasure N e)
    (fun e ↦ integral_goeEntryMeasure N e)
    (fun i j hij ↦ by
      rw [integral_sq_goeEntryMeasure]
      have hne : (upperIdx i j).1.1 ≠ (upperIdx i j).1.2 := by
        rw [upperIdx_def]; split_ifs with h <;> [exact hij; exact hij.symm]
      simp [hne])
    (fun i j ↦ by
      rw [integral_sq_goeEntryMeasure]
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le)
    hrow
    (by
      rw [Real.coe_toNNReal _ (by positivity)]
      field_simp [hN_pos.ne']; exact le_rfl)
  let ev : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → Fin N → ℝ :=
    fun u i ↦
      (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)
  have hev_meas : Measurable ev := by
    have hcomp : ev = (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c)
        (isHermitian_realSymOfCoord c)) ∘ (upperEquivSymCoord N) := by
      funext u i
      have hmat := symMatrixOfUpper_eq_map_realSymOfCoord u
      have hEq := realIncreasingEigenvalues_eq_complex
        (realSymOfCoord (upperEquivSymCoord N u)) (isHermitian_realSymOfCoord _)
        (by rw [← hmat]; exact isHermitian_symMatrixOfUpper u) i
      dsimp only [ev, Function.comp_apply]
      rw [hEq]; congr 1
    rw [hcomp]
    exact (continuous_realIncreasingEigenvalues N).measurable.comp
      (upperEquivSymCoord N).measurable
  have hprob_ev : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN1
  have hch_zero : (goeEigenvalueMeasure N) (dysonWeylChamber N)ᶜ = 0 := by
    rw [← map_realIncreasingEigenvalues_goeCoord hN1,
      Measure.map_apply (continuous_realIncreasingEigenvalues N).measurable
        (isOpen_dysonWeylChamber N).measurableSet.compl]
    exact goeCoordMeasure_realIncreasingEigenvalues_not_mem_chamber hN1
  set R_tol : Set (Fin N → ℝ) :=
    {x | ∀ k : Fin N, |x k - classicalIncLoc N k| ≤ rigidityTol N τ k}
  have hR_meas : MeasurableSet R_tol := by
    have : R_tol = ⋂ k : Fin N, {x | |x k - classicalIncLoc N k| ≤ rigidityTol N τ k} := by
      ext x; simp [R_tol]
    rw [this]
    exact MeasurableSet.iInter fun k ↦
      (isClosed_le ((continuous_apply k).sub continuous_const).abs continuous_const).measurableSet
  have hcompl_eq : (fullRigidEvent N τ)ᶜ = (dysonWeylChamber N)ᶜ ∪ R_tolᶜ := by
    rw [fullRigidEvent_def, Set.compl_inter]
  have hsub : Ω_rig ⊆ ev ⁻¹' R_tol := fun u hu k ↦ by
    have hk := (hΩ_all u hu).1 k.rev
    have htol : rigidityTol N τ k =
        40 * (N : ℝ) ^ (4 * τ) *
          ((min (k.rev.val + 1) (N - k.rev.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [← rigidityTol_rev N τ k, rigidityTol_def]
    change |ev u k - classicalIncLoc N k| ≤ rigidityTol N τ k
    rw [classicalIncLoc_def, htol]
    exact hk
  have hcompl_le : (goeEigenvalueMeasure N) (fullRigidEvent N τ)ᶜ ≤
      (goeEigenvalueMeasure N) R_tolᶜ := by
    rw [hcompl_eq]
    calc (goeEigenvalueMeasure N) ((dysonWeylChamber N)ᶜ ∪ R_tolᶜ)
        ≤ (goeEigenvalueMeasure N) (dysonWeylChamber N)ᶜ + (goeEigenvalueMeasure N) R_tolᶜ :=
          measure_union_le _ _
      _ = (goeEigenvalueMeasure N) R_tolᶜ := by rw [hch_zero, zero_add]
  have hmap_eq : (goeEigenvalueMeasure N) R_tolᶜ =
      (Measure.pi (goeEntryMeasure N)) (ev ⁻¹' R_tolᶜ) := by
    rw [← map_complexIncreasingEigenvalues_goeEntry hN1, Measure.map_apply hev_meas hR_meas.compl]
  calc (goeEigenvalueMeasure N).real (fullRigidEvent N τ)ᶜ
      ≤ (goeEigenvalueMeasure N).real R_tolᶜ := by
        rw [Measure.real_def, Measure.real_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hcompl_le
    _ = (Measure.pi (goeEntryMeasure N)).real (ev ⁻¹' R_tolᶜ) := by
        rw [Measure.real_def, hmap_eq, Measure.real_def]
    _ ≤ (Measure.pi (goeEntryMeasure N)).real Ω_rigᶜ :=
        measureReal_mono (Set.compl_subset_compl.mpr hsub)
    _ ≤ (N : ℝ) ^ (-D) := hΩ_prob

/-- Tail probability of `(extRigidEvent N a K τ)ᶜ` under `goeExtMarginal N a K`. -/
theorem goeExtMarginal_extRigidEvent_compl_le {τ D : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hD_pos : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N a K : ℕ), N₀ ≤ N →
      (goeExtMarginal N a K).real (extRigidEvent N a K τ)ᶜ ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀⟩ := goeEigenvalueMeasure_fullRigidEvent_compl_le hτ_pos hτ_le hD_pos
  refine ⟨max 1 N₀, fun N a K hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN1
  let proj : (Fin N → ℝ) → (BlockExt N a K → ℝ) := fun x r ↦ x r.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hsub : fullRigidEvent N τ ⊆ proj ⁻¹' (extRigidEvent N a K τ) := fun x hx ↦ by
    rw [fullRigidEvent_def] at hx
    rw [Set.mem_preimage, extRigidEvent_def]
    refine ⟨?_, fun r ↦ hx.2 r.1⟩
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ (mem_dysonWeylChamber_iff.mp hx.1) hpq
  rw [Measure.real_def, goeExtMarginal_def,
    Measure.map_apply hproj_meas (measurableSet_extRigidEvent N a K τ).compl]
  calc ((goeEigenvalueMeasure N) (proj ⁻¹' (extRigidEvent N a K τ)ᶜ)).toReal
      ≤ ((goeEigenvalueMeasure N) (fullRigidEvent N τ)ᶜ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.compl_subset_compl.mpr hsub))
    _ = (goeEigenvalueMeasure N).real (fullRigidEvent N τ)ᶜ := rfl
    _ ≤ (N : ℝ) ^ (-D) := hN₀ N ((le_max_right _ _).trans hN)

/-! ### 4. Uniform conditional block rigidity via Markov + Holley sandwich -/

private lemma exists_rigid_anchor {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) {τ D : ℝ}
    (hD : 1 ≤ D) (hN2 : 2 ≤ N)
    (hfull : (goeEigenvalueMeasure N).real (fullRigidEvent N τ)ᶜ ≤ (N : ℝ) ^ (-D))
    (B_u : Set (Fin K → ℝ)) (hB_meas : MeasurableSet B_u)
    (hB_sub : ∀ x : Fin N → ℝ, (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∈ B_u →
      x ∉ fullRigidEvent N τ) :
    ∃ z ∈ extRigidEvent N a K τ,
      (goeCondBlockMeasure ha hN z).real B_u ≤ 2 * (N : ℝ) ^ (-D) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN1
  have _ : IsProbabilityMeasure (goeExtMarginal N a K) :=
    isProbabilityMeasure_goeExtMarginal hN1
  set p0 : ℝ := (N : ℝ) ^ (-D)
  have hp0_pos : 0 < p0 := Real.rpow_pos_of_pos hN_pos _
  have hp0_le_half : p0 ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    calc (N : ℝ) ^ (-D)
        ≤ (2 : ℝ) ^ (-D) := Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  let proj : (Fin N → ℝ) → (BlockExt N a K → ℝ) := fun x r ↦ x r.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hsub_ext : fullRigidEvent N τ ⊆ proj ⁻¹' (extRigidEvent N a K τ) := fun x hx ↦ by
    rw [fullRigidEvent_def] at hx
    rw [Set.mem_preimage, extRigidEvent_def]
    refine ⟨?_, fun r ↦ hx.2 r.1⟩
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ (mem_dysonWeylChamber_iff.mp hx.1) hpq
  have hExt_compl : (goeExtMarginal N a K).real (extRigidEvent N a K τ)ᶜ ≤ p0 := by
    rw [Measure.real_def, goeExtMarginal_def,
      Measure.map_apply hproj_meas (measurableSet_extRigidEvent N a K τ).compl]
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.compl_subset_compl.mpr hsub_ext))).trans hfull
  have hExt_ge : (1 / 2 : ℝ≥0∞) ≤ (goeExtMarginal N a K) (extRigidEvent N a K τ) := by
    have hsum : (goeExtMarginal N a K).real (extRigidEvent N a K τ) +
        (goeExtMarginal N a K).real (extRigidEvent N a K τ)ᶜ = 1 := by
      have h := measureReal_add_measureReal_compl (μ := goeExtMarginal N a K)
        (measurableSet_extRigidEvent N a K τ)
      simpa using h
    have hreal : (1 / 2 : ℝ) ≤ (goeExtMarginal N a K).real (extRigidEvent N a K τ) := by
      linarith
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (goeExtMarginal N a K) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  set B_full : Set (Fin N → ℝ) := {x | (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∈ B_u}
  have hBfull_meas : MeasurableSet B_full :=
    hB_meas.preimage (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  have hdis := lintegral_goeEigenvalueMeasure_disintegrate ha hN
    (F := B_full.indicator (1 : (Fin N → ℝ) → ℝ≥0∞))
    (measurable_const.indicator hBfull_meas)
  rw [lintegral_indicator_one hBfull_meas] at hdis
  have hinner_eq (y : BlockExt N a K → ℝ) :
      ∫⁻ u, B_full.indicator (1 : (Fin N → ℝ) → ℝ≥0∞) (blockMerge (le_of_lt hN) u y)
          ∂(goeCondBlockMeasure ha hN y) =
        goeCondBlockMeasure ha hN y B_u := by
    have heq :
        (fun u ↦ B_full.indicator (1 : (Fin N → ℝ) → ℝ≥0∞)
          (blockMerge (le_of_lt hN) u y)) =
          B_u.indicator (1 : (Fin K → ℝ) → ℝ≥0∞) := by
      ext u
      have hiff : blockMerge (le_of_lt hN) u y ∈ B_full ↔ u ∈ B_u := by
        simp [B_full, blockMerge_blockIdx]
      by_cases hu : u ∈ B_u
      · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu]; rfl
      · rw [Set.indicator_of_notMem (mt hiff.mp hu), Set.indicator_of_notMem hu]
    rw [heq, lintegral_indicator_one hB_meas]
  simp_rw [hinner_eq] at hdis
  have hBfull_le : goeEigenvalueMeasure N B_full ≤ ENNReal.ofReal p0 := by
    have hsubB : B_full ⊆ (fullRigidEvent N τ)ᶜ := fun x hx ↦ hB_sub x hx
    calc goeEigenvalueMeasure N B_full
        ≤ goeEigenvalueMeasure N (fullRigidEvent N τ)ᶜ := measure_mono hsubB
      _ = ENNReal.ofReal ((goeEigenvalueMeasure N).real (fullRigidEvent N τ)ᶜ) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal p0 := ENNReal.ofReal_le_ofReal hfull
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ y ∈ extRigidEvent N a K τ,
      ENNReal.ofReal (2 * p0) < goeCondBlockMeasure ha hN y B_u := fun y hy ↦ by
    have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy.1
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) (hnone y hy))).mpr (hnone y hy)
  have hlow : ENNReal.ofReal (2 * p0) * (goeExtMarginal N a K) (extRigidEvent N a K τ) ≤
      ∫⁻ y in extRigidEvent N a K τ, goeCondBlockMeasure ha hN y B_u
        ∂(goeExtMarginal N a K) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (measurableSet_extRigidEvent N a K τ) fun y hy ↦ (hlt_all y hy).le
  have hstrict : ENNReal.ofReal p0 <
      ∫⁻ y in extRigidEvent N a K τ, goeCondBlockMeasure ha hN y B_u
        ∂(goeExtMarginal N a K) := by
    have hpos_ext : (goeExtMarginal N a K) (extRigidEvent N a K τ) ≠ 0 :=
      (lt_of_lt_of_le (by norm_num) hExt_ge).ne'
    have hf : ∀ y ∈ extRigidEvent N a K τ,
        ENNReal.ofReal (2 * p0) < goeCondBlockMeasure ha hN y B_u := hlt_all
    by_contra hle_p
    have hle_p' : ∫⁻ y in extRigidEvent N a K τ, goeCondBlockMeasure ha hN y B_u
        ∂(goeExtMarginal N a K) ≤ ENNReal.ofReal p0 := not_lt.mp hle_p
    have hhalf_eq : ENNReal.ofReal (2 * p0) * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal p0 := by
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hsub_int : ∫⁻ y in extRigidEvent N a K τ,
        (goeCondBlockMeasure ha hN y B_u - ENNReal.ofReal (2 * p0))
        ∂(goeExtMarginal N a K) = 0 := by
      have h2 : ENNReal.ofReal p0 ≤
          ENNReal.ofReal (2 * p0) * (goeExtMarginal N a K) (extRigidEvent N a K τ) := by
        rw [← hhalf_eq]
        exact mul_le_mul' le_rfl hExt_ge
      have heq_int : ∫⁻ y in extRigidEvent N a K τ, goeCondBlockMeasure ha hN y B_u
          ∂(goeExtMarginal N a K) =
          ∫⁻ _y in extRigidEvent N a K τ, ENNReal.ofReal (2 * p0)
            ∂(goeExtMarginal N a K) := by
        rw [setLIntegral_const]
        exact le_antisymm (hle_p'.trans h2) hlow
      have hfin : ∫⁻ _y in extRigidEvent N a K τ, ENNReal.ofReal (2 * p0)
          ∂(goeExtMarginal N a K) ≠ ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have hadd := lintegral_add_right
        (μ := (goeExtMarginal N a K).restrict (extRigidEvent N a K τ))
        (f := fun y ↦ goeCondBlockMeasure ha hN y B_u - ENNReal.ofReal (2 * p0))
        (g := fun _ ↦ ENNReal.ofReal (2 * p0)) measurable_const
      have hcongr : ∫⁻ y in extRigidEvent N a K τ,
          (goeCondBlockMeasure ha hN y B_u - ENNReal.ofReal (2 * p0) +
            ENNReal.ofReal (2 * p0)) ∂(goeExtMarginal N a K) =
          ∫⁻ y in extRigidEvent N a K τ, goeCondBlockMeasure ha hN y B_u
            ∂(goeExtMarginal N a K) :=
        setLIntegral_congr_fun (measurableSet_extRigidEvent N a K τ) fun y hy ↦
          tsub_add_cancel_of_le (hlt_all y hy).le
      rw [hcongr, heq_int] at hadd
      have hcancel : ∫⁻ y in extRigidEvent N a K τ,
          (goeCondBlockMeasure ha hN y B_u - ENNReal.ofReal (2 * p0))
          ∂(goeExtMarginal N a K) +
          ∫⁻ _y in extRigidEvent N a K τ, ENNReal.ofReal (2 * p0) ∂(goeExtMarginal N a K) =
          0 + ∫⁻ _y in extRigidEvent N a K τ, ENNReal.ofReal (2 * p0)
            ∂(goeExtMarginal N a K) := by
        rw [zero_add]; exact hadd.symm
      exact (ENNReal.add_left_inj hfin).mp hcancel
    have hgt_zero : ∀ y ∈ extRigidEvent N a K τ,
        0 < goeCondBlockMeasure ha hN y B_u - ENNReal.ofReal (2 * p0) := fun y hy ↦
      tsub_pos_of_lt (hf y hy)
    have h_ae : ∀ᵐ y ∂((goeExtMarginal N a K).restrict (extRigidEvent N a K τ)),
        goeCondBlockMeasure ha hN y B_u - ENNReal.ofReal (2 * p0) = 0 := by
      have hmeas_g : AEMeasurable (fun y ↦ goeCondBlockMeasure ha hN y B_u)
          ((goeExtMarginal N a K).restrict (extRigidEvent N a K τ)) := by
        have hmeas_int : Measurable (fun y ↦ goeCondBlockMeasure ha hN y B_u) := by
          have : (fun y ↦ goeCondBlockMeasure ha hN y B_u) = fun y ↦
              (condBlockZ ha hN y)⁻¹ *
                ∫⁻ u in B_u, condBlockWeight ha hN y u ∂volume := by
            funext y
            rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
              withDensity_apply _ hB_meas, Measure.restrict_restrict hB_meas,
              ← lintegral_indicator (hB_meas.inter (isOpen_blockChamber _ _ _).measurableSet),
              ← lintegral_indicator hB_meas]
            congr 1; refine lintegral_congr fun u ↦ ?_
            set Ωy := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
            by_cases hu : u ∈ B_u
            · by_cases hc : u ∈ Ωy
              · have h1 : u ∈ B_u ∩ Ωy := ⟨hu, hc⟩
                rw [Set.indicator_of_mem h1, Set.indicator_of_mem hu]
              · have h1 : u ∉ B_u ∩ Ωy := fun h ↦ hc h.2
                rw [Set.indicator_of_notMem h1, Set.indicator_of_mem hu,
                  condBlockWeight_of_not_mem ha hN hc]
            · have h1 : u ∉ B_u ∩ Ωy := fun h ↦ hu h.1
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hu]
          have hwt_meas : Measurable (fun p : (BlockExt N a K → ℝ) × (Fin K → ℝ) ↦
              condBlockWeight ha hN p.1 p.2) := by
            have hpoly : Measurable (fun p : (BlockExt N a K → ℝ) × (Fin K → ℝ) ↦
                Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.2 j) ^ 2) *
                  (∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.2 q.1.2 - p.2 q.1.1)) *
                  ∏ j : Fin K, ∏ r : BlockExt N a K,
                    (if r.1.val < a then p.2 j - p.1 r else p.1 r - p.2 j)) := by
              refine (((Real.continuous_exp.comp
                (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
                  ((continuous_apply j).comp continuous_snd).pow 2))).mul
                (continuous_finsetProd _ fun q _ ↦
                  ((continuous_apply q.1.2).comp continuous_snd).sub
                    ((continuous_apply q.1.1).comp continuous_snd))).mul
                (continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun r _ ↦ by
                  split_ifs
                  · exact ((continuous_apply j).comp continuous_snd).sub
                      ((continuous_apply r).comp continuous_fst)
                  · exact ((continuous_apply r).comp continuous_fst).sub
                      ((continuous_apply j).comp continuous_snd))).measurable
            have hset : IsOpen {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) |
                p.2 ∈ blockChamber K (p.1 (blockLeftIdx ha hN)) (p.1 (blockRightIdx hN))} := by
              have h1 :
                  IsOpen {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) | StrictMono p.2} := by
                have : {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) | StrictMono p.2} =
                    ⋂ (q : {ij : Fin K × Fin K // ij.1 < ij.2}),
                      {p | p.2 q.1.1 < p.2 q.1.2} := by
                  ext p; simp [StrictMono]
                rw [this]
                exact isOpen_iInter_of_finite fun q ↦
                  isOpen_lt ((continuous_apply q.1.1).comp continuous_snd)
                    ((continuous_apply q.1.2).comp continuous_snd)
              have h2 : IsOpen {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) |
                  ∀ j : Fin K, p.1 (blockLeftIdx ha hN) < p.2 j ∧
                    p.2 j < p.1 (blockRightIdx hN)} := by
                have : {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) |
                    ∀ j : Fin K, p.1 (blockLeftIdx ha hN) < p.2 j ∧
                      p.2 j < p.1 (blockRightIdx hN)} =
                    ⋂ j : Fin K,
                      ({p | p.1 (blockLeftIdx ha hN) < p.2 j} ∩
                        {p | p.2 j < p.1 (blockRightIdx hN)}) := by
                  ext p; simp
                rw [this]
                exact isOpen_iInter_of_finite fun j ↦
                  (isOpen_lt ((continuous_apply (blockLeftIdx ha hN)).comp continuous_fst)
                    ((continuous_apply j).comp continuous_snd)).inter
                  (isOpen_lt ((continuous_apply j).comp continuous_snd)
                    ((continuous_apply (blockRightIdx hN)).comp continuous_fst))
              have hset_eq : {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) |
                  p.2 ∈ blockChamber K (p.1 (blockLeftIdx ha hN))
                    (p.1 (blockRightIdx hN))} =
                  {p | StrictMono p.2} ∩
                    {p | ∀ j : Fin K, p.1 (blockLeftIdx ha hN) < p.2 j ∧
                      p.2 j < p.1 (blockRightIdx hN)} := by
                ext p; simp only [Set.mem_inter_iff]
                change p.2 ∈ blockChamber K _ _ ↔ _
                rw [blockChamber_def]; rfl
              rw [hset_eq]
              exact h1.inter h2
            have heq_w : (fun p : (BlockExt N a K → ℝ) × (Fin K → ℝ) ↦
                condBlockWeight ha hN p.1 p.2) =
                {p | p.2 ∈ blockChamber K (p.1 (blockLeftIdx ha hN))
                  (p.1 (blockRightIdx hN))}.indicator (fun p ↦ ENNReal.ofReal
                    (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.2 j) ^ 2) *
                      (∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.2 q.1.2 - p.2 q.1.1)) *
                      ∏ j : Fin K, ∏ r : BlockExt N a K,
                        (if r.1.val < a then p.2 j - p.1 r else p.1 r - p.2 j))) := by
              ext ⟨y, u⟩
              by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
              · have hmem : (y, u) ∈ {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) |
                    p.2 ∈ blockChamber K (p.1 (blockLeftIdx ha hN))
                      (p.1 (blockRightIdx hN))} := hu
                rw [condBlockWeight_def, Set.indicator_of_mem hu, Set.indicator_of_mem hmem]
              · have hnot : (y, u) ∉ {p : (BlockExt N a K → ℝ) × (Fin K → ℝ) |
                    p.2 ∈ blockChamber K (p.1 (blockLeftIdx ha hN))
                      (p.1 (blockRightIdx hN))} := hu
                rw [condBlockWeight_of_not_mem ha hN hu, Set.indicator_of_notMem hnot]
            rw [heq_w]
            exact (ENNReal.continuous_ofReal.measurable.comp hpoly).indicator hset.measurableSet
          have hZ_meas : Measurable (condBlockZ ha hN) := by
            have heqZ :
                condBlockZ ha hN = fun y ↦ ∫⁻ u, condBlockWeight ha hN y u ∂volume := by
              funext y
              rw [condBlockZ_def, ← lintegral_indicator
                (isOpen_blockChamber K (y (blockLeftIdx ha hN))
                  (y (blockRightIdx hN))).measurableSet]
              refine lintegral_congr fun u ↦ ?_
              by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
              · rw [Set.indicator_of_mem hu]
              · rw [Set.indicator_of_notMem hu, condBlockWeight_of_not_mem ha hN hu]
            rw [heqZ]
            exact hwt_meas.lintegral_prod_right'
          rw [this]
          exact hZ_meas.inv.mul (hwt_meas.lintegral_prod_right' (ν := volume.restrict B_u))
        exact hmeas_int.aemeasurable
      exact (lintegral_eq_zero_iff' (hmeas_g.sub aemeasurable_const)).mp hsub_int
    have hcontra :
        ∀ᵐ y ∂((goeExtMarginal N a K).restrict (extRigidEvent N a K τ)), False := by
      filter_upwards [h_ae, ae_restrict_mem (measurableSet_extRigidEvent N a K τ)] with y hy0 hym
      exact (hgt_zero y hym).ne' hy0
    rw [ae_iff] at hcontra
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hcontra
    exact hpos_ext hcontra
  have hle_all : ∫⁻ y in extRigidEvent N a K τ, goeCondBlockMeasure ha hN y B_u
      ∂(goeExtMarginal N a K) ≤ ENNReal.ofReal p0 := by
    calc ∫⁻ y in extRigidEvent N a K τ, goeCondBlockMeasure ha hN y B_u
          ∂(goeExtMarginal N a K)
        ≤ ∫⁻ y, goeCondBlockMeasure ha hN y B_u ∂(goeExtMarginal N a K) :=
          setLIntegral_le_lintegral _ _
      _ = goeEigenvalueMeasure N B_full := hdis.symm
      _ ≤ ENNReal.ofReal p0 := hBfull_le
  exact not_lt_of_ge hle_all hstrict

private lemma far_sep_of_nonnear {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ : ℝ} (hκ'_pos : 0 < κ')
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (haK_hi : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    {y z : BlockExt N a K → ℝ}
    (hy : y ∈ extRigidEvent N a K τ) (hz : z ∈ extRigidEvent N a K τ)
    (hL_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) ∧
      ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (hR_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) ∧
      ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (hΔ_invN : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) +
      3 * bulkRigidityScale N κ' τ + Real.pi / (N : ℝ) ≤ κ' / 2)
    (r : BlockExt N a K)
    (hnot : ¬((κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
      (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))) :
    (r.1.val < a →
      κ' / 2 + 2 * bulkRigidityScale N κ' τ ≤ z (blockLeftIdx ha hN) - y r ∧
      κ' / 2 + 2 * bulkRigidityScale N κ' τ ≤ z (blockLeftIdx ha hN) - z r) ∧
    (¬r.1.val < a →
      κ' / 2 + 2 * bulkRigidityScale N κ' τ ≤ y r - z (blockRightIdx hN) ∧
      κ' / 2 + 2 * bulkRigidityScale N κ' τ ≤ z r - z (blockRightIdx hN)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκN_pos : 0 < κ' * (N : ℝ) := mul_pos hκ'_pos hN_pos
  have hzL_bd := (abs_le.mp (((extRigidEvent_def N a K τ ▸ hz).2 (blockLeftIdx ha hN)).trans
    (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hL_bulk.1 hL_bulk.2))).1
  have hzR_bd := (abs_le.mp (((extRigidEvent_def N a K τ ▸ hz).2 (blockRightIdx hN)).trans
    (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hR_bulk.1 hR_bulk.2))).2
  have hyr_bd := abs_le.mp
    (((extRigidEvent_def N a K τ ▸ hy).2 r).trans (rigidityTol_le_global hN1 τ r.1))
  have hzr_bd := abs_le.mp
    (((extRigidEvent_def N a K τ ▸ hz).2 r).trans (rigidityTol_le_global hN1 τ r.1))
  constructor
  · intro hr_lt
    have hr_small : (r.1.val + 1 : ℝ) < (κ' / 2) * (N : ℝ) := by
      rcases not_and_or.mp hnot with h | h
      · exact not_le.mp h
      · exfalso
        have : (r.1.val + 1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hr_lt
        linarith [haK_hi, hκN_pos, Nat.cast_nonneg (α := ℝ) K]
    have hgap := classicalIncLoc_sub_ge hN1 (a := r.1) (b := (blockLeftIdx ha hN).1)
      (by rw [Fin.le_def, blockLeftIdx_def]; dsimp; omega)
    have hsub_ge : (κ' / 2) * (N : ℝ) - 1 ≤
        (((blockLeftIdx ha hN).1.val - r.1.val : ℕ) : ℝ) := by
      rw [blockLeftIdx_def]; dsimp
      rw [Nat.cast_sub (by omega : r.1.val ≤ a - 1), Nat.cast_sub ha, Nat.cast_one]
      linarith [ha_lo, hr_small]
    have hγ_gap : κ' - Real.pi / (N : ℝ) ≤
        classicalIncLoc N (blockLeftIdx ha hN).1 - classicalIncLoc N r.1 := by
      have hpi_κ : κ' ≤ Real.pi * (κ' / 2) := by nlinarith [Real.pi_gt_three, hκ'_pos]
      calc κ' - Real.pi / (N : ℝ)
          ≤ Real.pi * ((κ' / 2) * (N : ℝ) - 1) / (N : ℝ) := by
            have : Real.pi * (κ' / 2) - Real.pi / (N : ℝ) =
                Real.pi * ((κ' / 2) * (N : ℝ) - 1) / (N : ℝ) := by field_simp [hN_pos.ne']
            linarith
        _ ≤ Real.pi * (((blockLeftIdx ha hN).1.val - r.1.val : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_ge Real.pi_pos.le)
              hN_pos.le
        _ ≤ _ := hgap
    exact ⟨by linarith, by linarith⟩
  · intro hr_ge
    have hr_aK : a + K ≤ r.1.val := r.2.resolve_left hr_ge
    have hr_big : (1 - κ' / 2) * (N : ℝ) < (r.1.val + 1 : ℝ) := by
      rcases not_and_or.mp hnot with h | h
      · exfalso
        have : (a : ℝ) ≤ (r.1.val : ℝ) := by exact_mod_cast (by omega : a ≤ r.1.val)
        linarith [ha_lo, hκN_pos]
      · exact not_le.mp h
    have hgap := classicalIncLoc_sub_ge hN1 (a := (blockRightIdx hN).1) (b := r.1)
      (by rw [Fin.le_def, blockRightIdx_def]; dsimp; exact hr_aK)
    have hsub_ge : (κ' / 2) * (N : ℝ) - 1 ≤
        ((r.1.val - (blockRightIdx hN).1.val : ℕ) : ℝ) := by
      rw [blockRightIdx_def]; dsimp
      rw [Nat.cast_sub hr_aK, Nat.cast_add]; linarith [haK_hi, hr_big]
    have hγ_gap : κ' - Real.pi / (N : ℝ) ≤
        classicalIncLoc N r.1 - classicalIncLoc N (blockRightIdx hN).1 := by
      have hpi_κ : κ' ≤ Real.pi * (κ' / 2) := by nlinarith [Real.pi_gt_three, hκ'_pos]
      calc κ' - Real.pi / (N : ℝ)
          ≤ Real.pi * ((κ' / 2) * (N : ℝ) - 1) / (N : ℝ) := by
            have : Real.pi * (κ' / 2) - Real.pi / (N : ℝ) =
                Real.pi * ((κ' / 2) * (N : ℝ) - 1) / (N : ℝ) := by field_simp [hN_pos.ne']
            linarith
        _ ≤ Real.pi * ((r.1.val - (blockRightIdx hN).1.val : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_ge Real.pi_pos.le)
              hN_pos.le
        _ ≤ _ := hgap
    exact ⟨by linarith, by linarith⟩

private lemma condBlock_upper_tail_j {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ D : ℝ} (hκ'_pos : 0 < κ')
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (haK_hi : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    {y z : BlockExt N a K → ℝ}
    (hy : y ∈ extRigidEvent N a K τ) (hz : z ∈ extRigidEvent N a K τ)
    (hL_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) ∧
      ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (hR_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) ∧
      ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (hΔ_pos : 0 < bulkRigidityScale N κ' τ)
    (hΔ_invN : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) +
      3 * bulkRigidityScale N κ' τ + Real.pi / (N : ℝ) ≤ κ' / 2)
    (hM_le : (K : ℝ) * (z (blockRightIdx hN) - z (blockLeftIdx ha hN)) *
      ((N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) +
        2 * bulkRigidityScale N κ' τ)) / (κ' / 2) ^ 2 ≤ 1 / 4)
    (hexp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2)
    {y_up z_plus : BlockExt N a K → ℝ}
    (hy_up_def : ∀ r, y_up r = max (y r) (z r + 2 * bulkRigidityScale N κ' τ))
    (hz_plus_def : ∀ r, z_plus r = z r + 2 * bulkRigidityScale N κ' τ)
    (hy_up_ch : y_up ∈ extWeylChamber N a K) (hz_plus_ch : z_plus ∈ extWeylChamber N a K)
    (hy_up_eq_near : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → y_up r = z_plus r)
    (hy_up_L : y_up (blockLeftIdx ha hN) = z_plus (blockLeftIdx ha hN))
    (hy_up_R : y_up (blockRightIdx hN) = z_plus (blockRightIdx hN))
    (hsum_up : ∑ r : BlockExt N a K, |y_up r - z_plus r| ≤
      (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * bulkRigidityScale N κ' τ))
    (hz_prob : (goeCondBlockMeasure ha hN z).real
      {u : Fin K → ℝ | ∃ j : Fin K, bulkRigidityScale N κ' τ <
        |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      2 * (N : ℝ) ^ (-D))
    (j : Fin K) :
    (goeCondBlockMeasure ha hN y).real
      {u | classicalIncLoc N (blockIdx (le_of_lt hN) j) +
        3 * bulkRigidityScale N κ' τ < u j} ≤
      4 * (N : ℝ) ^ (-D) := by
  set Δ := bulkRigidityScale N κ' τ
  set γj := classicalIncLoc N (blockIdx (le_of_lt hN) j)
  have h1 := goeCondBlockMeasure_holley_upper_le ha hN
    (extRigidEvent_def N a K τ ▸ hy).1 hy_up_ch
    (fun r ↦ by rw [hy_up_def r]; exact le_max_left _ _) j (γj + 3 * Δ)
  have hS : MeasurableSet {u : Fin K → ℝ | γj + 3 * Δ < u j} :=
    (isOpen_lt continuous_const (continuous_apply j)).measurableSet
  have hfar_up : ∀ r : BlockExt N a K, y_up r ≠ z_plus r →
      (r.1.val < a → κ' / 2 ≤ y_up (blockLeftIdx ha hN) - y_up r ∧
        κ' / 2 ≤ y_up (blockLeftIdx ha hN) - z_plus r) ∧
      (¬r.1.val < a → κ' / 2 ≤ y_up r - y_up (blockRightIdx hN) ∧
        κ' / 2 ≤ z_plus r - y_up (blockRightIdx hN)) := fun r hne ↦ by
    have hnot : ¬((κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
        (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :=
      fun h ↦ hne (hy_up_eq_near r h.1 h.2)
    have hy_up_gt : y r > z r + 2 * Δ := by
      by_contra hle
      exact hne (by rw [hy_up_def r, hz_plus_def r, max_eq_right (not_lt.mp hle)])
    have hy_up_eq : y_up r = y r := by rw [hy_up_def r, max_eq_left hy_up_gt.le]
    rw [hy_up_L, hy_up_R, hy_up_eq, hz_plus_def (blockLeftIdx ha hN),
      hz_plus_def (blockRightIdx hN), hz_plus_def r]
    have hsep := far_sep_of_nonnear ha hN hκ'_pos ha_lo haK_hi hy hz hL_bulk hR_bulk
      hΔ_invN r hnot
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · obtain ⟨ha1, ha2⟩ := hsep.1 hr
      exact ⟨by linarith only [ha1, hΔ_pos], by linarith only [ha2, hΔ_pos]⟩
    · obtain ⟨hb1, hb2⟩ := hsep.2 hr
      exact ⟨by linarith only [hb1, hΔ_pos], by linarith only [hb2, hΔ_pos]⟩
  have h2 := goeCondBlockMeasure_real_le_exp_osc ha hN hy_up_ch hz_plus_ch
    hy_up_L hy_up_R (d := κ' / 2) (by positivity) hfar_up hS
  have hdiff_width : y_up (blockRightIdx hN) - y_up (blockLeftIdx ha hN) =
      z (blockRightIdx hN) - z (blockLeftIdx ha hN) := by
    rw [hy_up_R, hy_up_L, hz_plus_def, hz_plus_def]; ring
  have hM_up_le : (K : ℝ) * (y_up (blockRightIdx hN) - y_up (blockLeftIdx ha hN)) *
      (∑ r : BlockExt N a K, |y_up r - z_plus r|) / (κ' / 2) ^ 2 ≤ 1 / 4 := by
    rw [hdiff_width]
    have hzLR_nn : 0 ≤ z (blockRightIdx hN) - z (blockLeftIdx ha hN) :=
      sub_nonneg.mpr ((extWeylChamber_def N a K ▸ (extRigidEvent_def N a K τ ▸ hz).1)
        (blockLeftIdx ha hN) (blockRightIdx hN)
        (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)).le
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_up (mul_nonneg (Nat.cast_nonneg K) hzLR_nn))
      (by positivity)).trans hM_le
  have h2' : (goeCondBlockMeasure ha hN y_up).real {u | γj + 3 * Δ < u j} ≤
      2 * (goeCondBlockMeasure ha hN z_plus).real {u | γj + 3 * Δ < u j} := by
    have hexp2 : Real.exp (2 * ((K : ℝ) *
        (y_up (blockRightIdx hN) - y_up (blockLeftIdx ha hN)) *
        (∑ r : BlockExt N a K, |y_up r - z_plus r|) / (κ' / 2) ^ 2)) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith only [hM_up_le])).trans hexp_half_le_two
    exact h2.trans (mul_le_mul_of_nonneg_right hexp2 measureReal_nonneg)
  have h3 : (goeCondBlockMeasure ha hN z_plus).real {u | γj + 3 * Δ < u j} ≤
      (goeCondBlockMeasure ha hN z).real {u | γj + Δ < u j} := by
    have hz_eq : z_plus = fun r ↦ z r + 2 * Δ := funext hz_plus_def
    rw [hz_eq]
    have hsh := goeCondBlockMeasure_shift_upper_le ha hN
      (extRigidEvent_def N a K τ ▸ hz).1 (c := 2 * Δ) (by positivity) j (γj + Δ)
    simpa [add_assoc, (by ring : γj + Δ + 2 * Δ = γj + 3 * Δ)] using hsh
  have h4 : (goeCondBlockMeasure ha hN z).real {u | γj + Δ < u j} ≤
      (goeCondBlockMeasure ha hN z).real
        {u : Fin K → ℝ | ∃ j : Fin K, Δ <
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
    have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN (extRigidEvent_def N a K τ ▸ hz).1
    refine measureReal_mono fun u hu ↦ ⟨j, ?_⟩
    have : Δ < u j - γj := by change γj + Δ < u j at hu; linarith only [hu, hΔ_pos]
    exact lt_of_lt_of_le this (le_abs_self _)
  linarith only [h1, h2', h3, h4, hz_prob]

private lemma condBlock_lower_tail_j {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ D : ℝ} (hκ'_pos : 0 < κ')
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (haK_hi : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    {y z : BlockExt N a K → ℝ}
    (hy : y ∈ extRigidEvent N a K τ) (hz : z ∈ extRigidEvent N a K τ)
    (hL_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) ∧
      ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (hR_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) ∧
      ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (hΔ_pos : 0 < bulkRigidityScale N κ' τ)
    (hΔ_invN : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) +
      3 * bulkRigidityScale N κ' τ + Real.pi / (N : ℝ) ≤ κ' / 2)
    (hM_le : (K : ℝ) * (z (blockRightIdx hN) - z (blockLeftIdx ha hN)) *
      ((N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) +
        2 * bulkRigidityScale N κ' τ)) / (κ' / 2) ^ 2 ≤ 1 / 4)
    (hexp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2)
    {y_lo z_minus : BlockExt N a K → ℝ}
    (hy_lo_def : ∀ r, y_lo r = min (y r) (z r - 2 * bulkRigidityScale N κ' τ))
    (hz_minus_def : ∀ r, z_minus r = z r - 2 * bulkRigidityScale N κ' τ)
    (hy_lo_ch : y_lo ∈ extWeylChamber N a K) (hz_minus_ch : z_minus ∈ extWeylChamber N a K)
    (hy_lo_eq_near : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → y_lo r = z_minus r)
    (hy_lo_L : y_lo (blockLeftIdx ha hN) = z_minus (blockLeftIdx ha hN))
    (hy_lo_R : y_lo (blockRightIdx hN) = z_minus (blockRightIdx hN))
    (hsum_lo : ∑ r : BlockExt N a K, |y_lo r - z_minus r| ≤
      (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * bulkRigidityScale N κ' τ))
    (hz_prob : (goeCondBlockMeasure ha hN z).real
      {u : Fin K → ℝ | ∃ j : Fin K, bulkRigidityScale N κ' τ <
        |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      2 * (N : ℝ) ^ (-D))
    (j : Fin K) :
    (goeCondBlockMeasure ha hN y).real
      {u | u j < classicalIncLoc N (blockIdx (le_of_lt hN) j) -
        3 * bulkRigidityScale N κ' τ} ≤
      4 * (N : ℝ) ^ (-D) := by
  set Δ := bulkRigidityScale N κ' τ
  set γj := classicalIncLoc N (blockIdx (le_of_lt hN) j)
  have h1 := goeCondBlockMeasure_holley_lower_le ha hN hy_lo_ch
    (extRigidEvent_def N a K τ ▸ hy).1
    (fun r ↦ by rw [hy_lo_def r]; exact min_le_left _ _) j (γj - 3 * Δ)
  have hS : MeasurableSet {u : Fin K → ℝ | u j < γj - 3 * Δ} :=
    (isOpen_lt (continuous_apply j) continuous_const).measurableSet
  have hfar_lo : ∀ r : BlockExt N a K, y_lo r ≠ z_minus r →
      (r.1.val < a → κ' / 2 ≤ y_lo (blockLeftIdx ha hN) - y_lo r ∧
        κ' / 2 ≤ y_lo (blockLeftIdx ha hN) - z_minus r) ∧
      (¬r.1.val < a → κ' / 2 ≤ y_lo r - y_lo (blockRightIdx hN) ∧
        κ' / 2 ≤ z_minus r - y_lo (blockRightIdx hN)) := fun r hne ↦ by
    have hnot : ¬((κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
        (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :=
      fun h ↦ hne (hy_lo_eq_near r h.1 h.2)
    have hy_lo_lt : y r < z r - 2 * Δ := by
      by_contra hge
      exact hne (by rw [hy_lo_def r, hz_minus_def r, min_eq_right (not_lt.mp hge)])
    have hy_lo_eq : y_lo r = y r := by rw [hy_lo_def r, min_eq_left hy_lo_lt.le]
    rw [hy_lo_L, hy_lo_R, hy_lo_eq, hz_minus_def (blockLeftIdx ha hN),
      hz_minus_def (blockRightIdx hN), hz_minus_def r]
    have hsep := far_sep_of_nonnear ha hN hκ'_pos ha_lo haK_hi hy hz hL_bulk hR_bulk
      hΔ_invN r hnot
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · obtain ⟨ha1, ha2⟩ := hsep.1 hr
      exact ⟨by linarith only [ha1, hΔ_pos], by linarith only [ha2, hΔ_pos]⟩
    · obtain ⟨hb1, hb2⟩ := hsep.2 hr
      exact ⟨by linarith only [hb1, hΔ_pos], by linarith only [hb2, hΔ_pos]⟩
  have h2 := goeCondBlockMeasure_real_le_exp_osc ha hN hy_lo_ch hz_minus_ch
    hy_lo_L hy_lo_R (d := κ' / 2) (by positivity) hfar_lo hS
  have hdiff_width : y_lo (blockRightIdx hN) - y_lo (blockLeftIdx ha hN) =
      z (blockRightIdx hN) - z (blockLeftIdx ha hN) := by
    rw [hy_lo_R, hy_lo_L, hz_minus_def, hz_minus_def]; ring
  have hM_lo_le : (K : ℝ) * (y_lo (blockRightIdx hN) - y_lo (blockLeftIdx ha hN)) *
      (∑ r : BlockExt N a K, |y_lo r - z_minus r|) / (κ' / 2) ^ 2 ≤ 1 / 4 := by
    rw [hdiff_width]
    have hzLR_nn : 0 ≤ z (blockRightIdx hN) - z (blockLeftIdx ha hN) :=
      sub_nonneg.mpr ((extWeylChamber_def N a K ▸ (extRigidEvent_def N a K τ ▸ hz).1)
        (blockLeftIdx ha hN) (blockRightIdx hN)
        (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)).le
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_lo (mul_nonneg (Nat.cast_nonneg K) hzLR_nn))
      (by positivity)).trans hM_le
  have h2' : (goeCondBlockMeasure ha hN y_lo).real {u | u j < γj - 3 * Δ} ≤
      2 * (goeCondBlockMeasure ha hN z_minus).real {u | u j < γj - 3 * Δ} := by
    have hexp2 : Real.exp (2 * ((K : ℝ) *
        (y_lo (blockRightIdx hN) - y_lo (blockLeftIdx ha hN)) *
        (∑ r : BlockExt N a K, |y_lo r - z_minus r|) / (κ' / 2) ^ 2)) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith only [hM_lo_le])).trans hexp_half_le_two
    exact h2.trans (mul_le_mul_of_nonneg_right hexp2 measureReal_nonneg)
  have h3 : (goeCondBlockMeasure ha hN z_minus).real {u | u j < γj - 3 * Δ} ≤
      (goeCondBlockMeasure ha hN z).real {u | u j < γj - Δ} := by
    have hz_eq : z_minus = fun r ↦ z r - 2 * Δ := funext hz_minus_def
    rw [hz_eq]
    have hsh := goeCondBlockMeasure_shift_lower_le ha hN
      (extRigidEvent_def N a K τ ▸ hz).1 (c := 2 * Δ) (by positivity) j (γj - Δ)
    simpa [(by ring : γj - Δ - 2 * Δ = γj - 3 * Δ)] using hsh
  have h4 : (goeCondBlockMeasure ha hN z).real {u | u j < γj - Δ} ≤
      (goeCondBlockMeasure ha hN z).real
        {u : Fin K → ℝ | ∃ j : Fin K, Δ <
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
    have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN (extRigidEvent_def N a K τ ▸ hz).1
    refine measureReal_mono fun u hu ↦ ⟨j, ?_⟩
    have : Δ < -(u j - γj) := by change u j < γj - Δ at hu; linarith only [hu, hΔ_pos]
    exact lt_of_lt_of_le this (neg_le_abs _)
  linarith only [h1, h2', h3, h4, hz_prob]

/-- **Uniform conditional block rigidity (arbitrary polynomial decay)**: for `κ' ∈ (0, 1/2)`,
`τ ∈ (0, 1/100]`, and `D ≥ 5`, there exists `N₀` depending only on `(κ', τ, D)` such that
for every `N ≥ N₀`, every bulk block `[a, a + K)` with `κ' * N ≤ a + 1`,
`a + K ≤ (1 - κ') * N`, `K ≤ N^{1/4}`, and EVERY rigid exterior configuration
`y ∈ extRigidEvent N a K τ`,
`σ_y(∃ j, |u_j - γ_{a+j}| > 3 * bulkRigidityScale N κ' τ) ≤ N^{-(D - 5)}`. -/
theorem uniform_condBlock_rigidity_pow {κ' τ D : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) (hD : 5 ≤ D) :
    ∃ N₀ : ℕ, ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
      N₀ ≤ N →
      κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
      (a + K : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
      ∀ y ∈ extRigidEvent N a K τ,
        (goeCondBlockMeasure ha hN y).real
          {u : Fin K → ℝ | ∃ j : Fin K,
            3 * bulkRigidityScale N κ' τ <
              |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
          (N : ℝ) ^ (-(D - 5)) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
  have hτ_le6 : τ ≤ 1 / 6 := le_trans hτ_le (by norm_num)
  obtain ⟨N_rig, hN_rig⟩ := goeEigenvalueMeasure_fullRigidEvent_compl_le hτ_pos hτ_le6
    (D := D) (by linarith)
  set C_Δ : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  have hCΔ_pos : 0 < C_Δ := by positivity
  set C_sp : ℝ := 2 * Real.pi / Real.sqrt (κ' / 2)
  have hCsp_pos : 0 < C_sp := by positivity
  -- Thresholds for asymptotic bounds
  obtain ⟨N_far, hN_far⟩ := PaperLib.Probability.exists_nat_le_rpow
    (σ := (1 / 2 : ℝ)) (by norm_num) ((80 + 8 * C_Δ + 4 * Real.pi) / κ')
  set C_osc : ℝ := (2 * C_sp + 2 * C_Δ) * (80 + 2 * C_Δ) / (κ' / 2) ^ 2
  obtain ⟨N_osc, hN_osc⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (1 / 8 : ℝ)) (by norm_num) (4 * C_osc)
  refine ⟨max 4 (max N_rig (max N_far (max N_osc (Nat.ceil (4 / κ') + 10)))),
    fun N a K ha hN hN_ge ha_lo haK_hi hK_le y hy ↦ ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN_ge
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_ge_rig : N_rig ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_ge_far : N_far ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge
  have hN_ge_osc : N_osc ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge
  have hN_ge_inv : 4 / κ' + 10 ≤ (N : ℝ) := by
    have h1 : Nat.ceil (4 / κ') + 10 ≤ N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge
    have h2 : (Nat.ceil (4 / κ') : ℝ) + 10 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (4 / κ')]
  by_cases hK0 : K = 0
  · subst hK0
    have hemp : {u : Fin 0 → ℝ | ∃ j : Fin 0,
        3 * bulkRigidityScale N κ' τ <
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} = ∅ := by
      ext u; simp
    rw [hemp, measureReal_empty]
    positivity
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  set Δ : ℝ := bulkRigidityScale N κ' τ
  have hΔ_eq : Δ = C_Δ * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [Δ, C_Δ]; rw [bulkRigidityScale_def]
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  -- Anchor rigid configuration z ∈ extRigidEvent
  set B_u : Set (Fin K → ℝ) :=
    {u : Fin K → ℝ | ∃ j : Fin K, Δ < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}
  have hB_meas : MeasurableSet B_u := by
    have : B_u = ⋃ j : Fin K,
        {u | Δ < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
      ext u; simp [B_u]
    rw [this]
    exact MeasurableSet.iUnion fun j ↦
      (isOpen_lt continuous_const
        ((continuous_apply j).sub continuous_const).abs).measurableSet
  have hB_sub : ∀ x : Fin N → ℝ, (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∈ B_u →
      x ∉ fullRigidEvent N τ := fun x hx hfull ↦ by
    obtain ⟨j, hj⟩ := hx
    have htol := hfull.2 (blockIdx (le_of_lt hN) j)
    have hjL : (κ' / 2) * (N : ℝ) ≤ ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) := by
      rw [blockIdx_def]; dsimp
      have : (a + 1 : ℝ) ≤ ((a + j.val : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : a + 1 ≤ a + j.val + 1)
      linarith [mul_pos hκ'_pos hN_pos]
    have hjR : ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
      rw [blockIdx_def]; dsimp
      have h1 : ((a + j.val : ℕ) : ℝ) + 1 ≤ (a + K : ℝ) := by
        have : a + j.val + 1 ≤ a + K := by omega
        have hcast : ((a + j.val + 1 : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at hcast
        simpa [Nat.cast_add] using hcast
      linarith [mul_pos hκ'_pos hN_pos]
    have hle := rigidityTol_le_bulkRigidityScale (τ := τ) hN1 hκ'_pos hjL hjR
    exact not_lt_of_ge (htol.trans hle) hj
  obtain ⟨z, hz, hz_prob⟩ :=
    exists_rigid_anchor ha hN (by linarith) hN2 (hN_rig N hN_ge_rig) B_u hB_meas hB_sub
  -- Check near indices include blockLeftIdx and blockRightIdx
  have hL_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) ∧
      ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
    rw [blockLeftIdx_def]; dsimp
    have h1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub ha, Nat.cast_one]; ring
    rw [h1]
    have h2 : (a : ℝ) ≤ (a + K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hκN : 2 ≤ (κ' / 2) * (N : ℝ) := by
      have : 4 / κ' ≤ (N : ℝ) := by linarith
      have := (div_le_iff₀ hκ'_pos).mp this
      linarith
    exact ⟨by linarith, by linarith⟩
  have hR_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) ∧
      ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
    rw [blockRightIdx_def]; dsimp
    rw [Nat.cast_add]
    have hκN : 2 ≤ (κ' / 2) * (N : ℝ) := by
      have : 4 / κ' ≤ (N : ℝ) := by linarith
      have := (div_le_iff₀ hκ'_pos).mp this
      linarith
    have haK : (a : ℝ) ≤ (a + K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
    exact ⟨by linarith, by linarith⟩
  -- For any near index r, |y r - z r| ≤ 2 * Δ
  have hnear_diff (r : BlockExt N a K)
      (hrL : (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ))
      (hrR : (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :
      |y r - z r| ≤ 2 * Δ := by
    have htol := rigidityTol_le_bulkRigidityScale (τ := τ) hN1 hκ'_pos hrL hrR
    have hyr : |y r - classicalIncLoc N r.1| ≤ Δ := (hy.2 r).trans htol
    have hzr : |z r - classicalIncLoc N r.1| ≤ Δ := (hz.2 r).trans htol
    calc |y r - z r| = |(y r - classicalIncLoc N r.1) - (z r - classicalIncLoc N r.1)| := by
          congr 1; ring
      _ ≤ |y r - classicalIncLoc N r.1| + |z r - classicalIncLoc N r.1| := abs_sub _ _
      _ ≤ Δ + Δ := add_le_add hyr hzr
      _ = 2 * Δ := by ring
  -- Useful width and tail estimates
  have hN_pow_neg : (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])
  have hΔ_small : Δ ≤ C_Δ * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hΔ_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])) hCΔ_pos.le
  have hΔ_invN :
      40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * Δ + Real.pi / (N : ℝ) ≤ κ' / 2 := by
    have hinv_le : (1 : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hfar_bd := hN_far N hN_ge_far
    have hN_half_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hprod : (80 + 8 * C_Δ + 4 * Real.pi) * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ κ' := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ hN_half_pos]
      have htmp := (div_le_iff₀ hκ'_pos).mp hfar_bd
      linarith only [htmp]
    calc 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * Δ + Real.pi / (N : ℝ)
        ≤ 40 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + 3 * (C_Δ * (N : ℝ) ^ (-(1 / 2 : ℝ))) +
            Real.pi * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hpi : Real.pi / (N : ℝ) ≤ Real.pi * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hinv_le Real.pi_pos.le
          have h40 := mul_le_mul_of_nonneg_left hN_pow_neg (by norm_num : (0 : ℝ) ≤ 40)
          linarith only [h40, hΔ_small, hpi]
      _ = (40 + 3 * C_Δ + Real.pi) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ ((80 + 8 * C_Δ + 4 * Real.pi) / 2) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
          linarith only [Real.pi_pos, hCΔ_pos]
      _ ≤ κ' / 2 := by linarith only [hprod]
  have hwidth : z (blockRightIdx hN) - z (blockLeftIdx ha hN) ≤
      (2 * C_sp + 2 * C_Δ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hle_γ := classicalIncLoc_sub_le_bulk hN1 hκ2_mem
      (a := (blockLeftIdx ha hN).1) (b := (blockRightIdx hN).1)
      (by rw [Fin.le_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
      hL_bulk.1 hR_bulk.2
    have hsub_val : (((blockRightIdx hN).1.val - (blockLeftIdx ha hN).1.val : ℕ) : ℝ) =
        (K : ℝ) + 1 := by
      rw [blockLeftIdx_def, blockRightIdx_def]; dsimp
      have : a + K - (a - 1) = K + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hsub_val] at hle_γ
    have hK1_le : (K : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
      linarith only [hK_le, h1]
    have hzL := (hz.2 (blockLeftIdx ha hN)).trans
      (rigidityTol_le_bulkRigidityScale (τ := τ) hN1 hκ'_pos hL_bulk.1 hL_bulk.2)
    have hzR := (hz.2 (blockRightIdx hN)).trans
      (rigidityTol_le_bulkRigidityScale (τ := τ) hN1 hκ'_pos hR_bulk.1 hR_bulk.2)
    have hΔ_le : Δ ≤ C_Δ * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [hΔ_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])) hCΔ_pos.le
    have hsp_le :
        C_sp * ((K : ℝ) + 1) / (N : ℝ) ≤ 2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      calc C_sp * ((K : ℝ) + 1) / (N : ℝ)
          ≤ C_sp * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK1_le hCsp_pos.le) hN_pos.le
        _ = 2 * C_sp * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ))) := by
            rw [Real.rpow_neg_one]; ring
        _ = 2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have hL_bd := abs_le.mp hzL
    have hR_bd := abs_le.mp hzR
    have htri : z (blockRightIdx hN) - z (blockLeftIdx ha hN) ≤
        (classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N (blockLeftIdx ha hN).1) +
          2 * Δ := by linarith only [hL_bd.1, hR_bd.2]
    dsimp only [C_sp] at hsp_le ⊢
    linarith only [htri, hle_γ, hsp_le, hΔ_le]
  have hM_le : (K : ℝ) * (z (blockRightIdx hN) - z (blockLeftIdx ha hN)) *
      ((N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ)) /
        (κ' / 2) ^ 2 ≤ 1 / 4 := by
    have hΔ_le_g : Δ ≤ C_Δ * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) := by
      rw [hΔ_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only)) hCΔ_pos.le
    have hsum_le : (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) ≤
        (80 + 2 * C_Δ) * (N : ℝ) ^ (1 / 3 + 4 * τ) := by
      calc (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ)
          ≤ (N : ℝ) * ((80 + 2 * C_Δ) * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hΔ_le_g]) hN_pos.le
        _ = (80 + 2 * C_Δ) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ)) := by
            rw [Real.rpow_one]; ring
        _ = (80 + 2 * C_Δ) * (N : ℝ) ^ (1 / 3 + 4 * τ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hzLR_nn : 0 ≤ z (blockRightIdx hN) - z (blockLeftIdx ha hN) :=
      sub_nonneg.mpr ((extWeylChamber_def N a K ▸ hz.1) (blockLeftIdx ha hN) (blockRightIdx hN)
        (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)).le
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) *
        (N : ℝ) ^ (1 / 3 + 4 * τ) ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])
    have hosc_bd := hN_osc N hN_ge_osc
    have hCosc_eq : C_osc * (N : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
      linarith only [hosc_bd]
    calc (K : ℝ) * (z (blockRightIdx hN) - z (blockLeftIdx ha hN)) *
          ((N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ)) / (κ' / 2) ^ 2
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((2 * C_sp + 2 * C_Δ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) *
            ((80 + 2 * C_Δ) * (N : ℝ) ^ (1 / 3 + 4 * τ)) / (κ' / 2) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul (mul_le_mul hK_le hwidth hzLR_nn (by positivity))
            hsum_le (by positivity) (by positivity)
      _ = C_osc * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) *
            (N : ℝ) ^ (1 / 3 + 4 * τ)) := by dsimp only [C_osc]; ring
      _ ≤ C_osc * (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by dsimp only [C_osc]; positivity)
      _ ≤ 1 / 4 := hCosc_eq
  have hexp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith only [Real.exp_one_lt_d9]
    nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
  -- Sandwich y from above with y_up = y ⊔ (z + 2Δ) and below with y_lo = y ⊓ (z - 2Δ)
  have hy_ch := extWeylChamber_def N a K ▸ hy.1
  have hz_ch := extWeylChamber_def N a K ▸ hz.1
  let y_up : BlockExt N a K → ℝ := fun r ↦ max (y r) (z r + 2 * Δ)
  have hy_up_ch : y_up ∈ extWeylChamber N a K := by
    rw [extWeylChamber_def]
    exact fun p q hpq ↦
      max_lt (lt_of_lt_of_le (hy_ch p q hpq) (le_max_left _ _))
        (lt_of_lt_of_le (by linarith only [hz_ch p q hpq]) (le_max_right _ _))
  let z_plus : BlockExt N a K → ℝ := fun r ↦ z r + 2 * Δ
  have hz_plus_ch : z_plus ∈ extWeylChamber N a K := by
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ by linarith only [hz_ch p q hpq]
  have hy_up_eq_near (r : BlockExt N a K)
      (hrL : (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ))
      (hrR : (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :
      y_up r = z_plus r := by
    have hdiff := (abs_le.mp (hnear_diff r hrL hrR)).2
    exact max_eq_right (by linarith only [hdiff])
  have hy_up_L : y_up (blockLeftIdx ha hN) = z_plus (blockLeftIdx ha hN) :=
    hy_up_eq_near _ hL_bulk.1 hL_bulk.2
  have hy_up_R : y_up (blockRightIdx hN) = z_plus (blockRightIdx hN) :=
    hy_up_eq_near _ hR_bulk.1 hR_bulk.2
  have hsum_up : ∑ r : BlockExt N a K, |y_up r - z_plus r| ≤
      (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) := by
    have hterm (r : BlockExt N a K) :
        |y_up r - z_plus r| ≤ 80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ := by
      have hyr := (hy.2 r).trans (rigidityTol_le_global hN1 τ r.1)
      have hzr := (hz.2 r).trans (rigidityTol_le_global hN1 τ r.1)
      rcases le_total (y r) (z r + 2 * Δ) with h | h
      · rw [show y_up r = z_plus r from max_eq_right h, sub_self, abs_zero]
        positivity
      · rw [show y_up r = y r from max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        have h1 := abs_le.mp hyr
        have h2 := abs_le.mp hzr
        linarith only [h1.2, h2.1, hΔ_pos]
    calc ∑ r : BlockExt N a K, |y_up r - z_plus r|
        ≤ ∑ _r : BlockExt N a K, (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = ((Fintype.card (BlockExt N a K) : ℕ) : ℝ) *
            (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : Fintype.card (BlockExt N a K) ≤ N := by
            have := Fintype.card_subtype_le (fun k : Fin N ↦ k.val < a ∨ a + K ≤ k.val)
            simpa [Fintype.card_fin] using this
          exact_mod_cast hcard
  let y_lo : BlockExt N a K → ℝ := fun r ↦ min (y r) (z r - 2 * Δ)
  have hy_lo_ch : y_lo ∈ extWeylChamber N a K := by
    rw [extWeylChamber_def]
    exact fun p q hpq ↦
      lt_min (lt_of_le_of_lt (min_le_left _ _) (hy_ch p q hpq))
        (lt_of_le_of_lt (min_le_right _ _) (by linarith only [hz_ch p q hpq]))
  let z_minus : BlockExt N a K → ℝ := fun r ↦ z r - 2 * Δ
  have hz_minus_ch : z_minus ∈ extWeylChamber N a K := by
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ by linarith only [hz_ch p q hpq]
  have hy_lo_eq_near (r : BlockExt N a K)
      (hrL : (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ))
      (hrR : (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :
      y_lo r = z_minus r := by
    have hdiff := (abs_le.mp (hnear_diff r hrL hrR)).1
    exact min_eq_right (by linarith only [hdiff])
  have hy_lo_L : y_lo (blockLeftIdx ha hN) = z_minus (blockLeftIdx ha hN) :=
    hy_lo_eq_near _ hL_bulk.1 hL_bulk.2
  have hy_lo_R : y_lo (blockRightIdx hN) = z_minus (blockRightIdx hN) :=
    hy_lo_eq_near _ hR_bulk.1 hR_bulk.2
  have hsum_lo : ∑ r : BlockExt N a K, |y_lo r - z_minus r| ≤
      (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) := by
    have hterm (r : BlockExt N a K) :
        |y_lo r - z_minus r| ≤ 80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ := by
      have hyr := (hy.2 r).trans (rigidityTol_le_global hN1 τ r.1)
      have hzr := (hz.2 r).trans (rigidityTol_le_global hN1 τ r.1)
      rcases le_total (y r) (z r - 2 * Δ) with h | h
      · rw [show y_lo r = y r from min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        have h1 := abs_le.mp hyr
        have h2 := abs_le.mp hzr
        linarith only [h1.1, h2.2, hΔ_pos]
      · rw [show y_lo r = z_minus r from min_eq_right h, sub_self, abs_zero]
        positivity
    calc ∑ r : BlockExt N a K, |y_lo r - z_minus r|
        ≤ ∑ _r : BlockExt N a K, (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = ((Fintype.card (BlockExt N a K) : ℕ) : ℝ) *
            (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (80 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 2 * Δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : Fintype.card (BlockExt N a K) ≤ N := by
            have := Fintype.card_subtype_le (fun k : Fin N ↦ k.val < a ∨ a + K ≤ k.val)
            simpa [Fintype.card_fin] using this
          exact_mod_cast hcard
  -- Coordinatewise upper and lower tail bounds
  have hup_j (j : Fin K) :
      (goeCondBlockMeasure ha hN y).real
        {u | classicalIncLoc N (blockIdx (le_of_lt hN) j) + 3 * Δ < u j} ≤
      4 * (N : ℝ) ^ (-D) :=
    condBlock_upper_tail_j ha hN hκ'_pos ha_lo haK_hi hy hz hL_bulk hR_bulk hΔ_pos
      hΔ_invN hM_le hexp_half_le_two (fun _ ↦ rfl) (fun _ ↦ rfl) hy_up_ch hz_plus_ch
      hy_up_eq_near hy_up_L hy_up_R hsum_up hz_prob j
  have hlo_j (j : Fin K) :
      (goeCondBlockMeasure ha hN y).real
        {u | u j < classicalIncLoc N (blockIdx (le_of_lt hN) j) - 3 * Δ} ≤
      4 * (N : ℝ) ^ (-D) :=
    condBlock_lower_tail_j ha hN hκ'_pos ha_lo haK_hi hy hz hL_bulk hR_bulk hΔ_pos
      hΔ_invN hM_le hexp_half_le_two (fun _ ↦ rfl) (fun _ ↦ rfl) hy_lo_ch hz_minus_ch
      hy_lo_eq_near hy_lo_L hy_lo_R hsum_lo hz_prob j
  -- Final union bound over j : Fin K
  have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy.1
  have hunion : {u : Fin K → ℝ | ∃ j : Fin K,
      3 * Δ < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} =
      ⋃ j ∈ (Finset.univ : Finset (Fin K)),
        ({u | classicalIncLoc N (blockIdx (le_of_lt hN) j) + 3 * Δ < u j} ∪
          {u | u j < classicalIncLoc N (blockIdx (le_of_lt hN) j) - 3 * Δ}) := by
    ext u
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    change (∃ j : Fin K, 3 * Δ < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|) ↔
      ∃ j : Fin K, classicalIncLoc N (blockIdx (le_of_lt hN) j) + 3 * Δ < u j ∨
        u j < classicalIncLoc N (blockIdx (le_of_lt hN) j) - 3 * Δ
    simp only [lt_abs]
    constructor
    · rintro ⟨j, hj | hj⟩
      · exact ⟨j, Or.inl (by linarith only [hj])⟩
      · exact ⟨j, Or.inr (by linarith only [hj])⟩
    · rintro ⟨j, hj | hj⟩
      · exact ⟨j, Or.inl (by linarith only [hj])⟩
      · exact ⟨j, Or.inr (by linarith only [hj])⟩
  rw [hunion]
  calc (goeCondBlockMeasure ha hN y).real
        (⋃ j ∈ (Finset.univ : Finset (Fin K)), _)
      ≤ ∑ j : Fin K, (goeCondBlockMeasure ha hN y).real
          ({u | classicalIncLoc N (blockIdx (le_of_lt hN) j) + 3 * Δ < u j} ∪
            {u | u j < classicalIncLoc N (blockIdx (le_of_lt hN) j) - 3 * Δ}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j : Fin K, ((goeCondBlockMeasure ha hN y).real
            {u | classicalIncLoc N (blockIdx (le_of_lt hN) j) + 3 * Δ < u j} +
          (goeCondBlockMeasure ha hN y).real
            {u | u j < classicalIncLoc N (blockIdx (le_of_lt hN) j) - 3 * Δ}) :=
        Finset.sum_le_sum fun j _ ↦ measureReal_union_le _ _
    _ ≤ ∑ _j : Fin K, (4 * (N : ℝ) ^ (-D) + 4 * (N : ℝ) ^ (-D)) :=
        Finset.sum_le_sum fun j _ ↦ add_le_add (hup_j j) (hlo_j j)
    _ = (K : ℝ) * (8 * (N : ℝ) ^ (-D)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (8 * (N : ℝ) ^ (-D)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 8 * (N : ℝ) ^ (1 / 4 - D) := by
        rw [mul_left_comm, ← Real.rpow_add hN_pos]; rfl
    _ ≤ (N : ℝ) ^ (-(D - 5)) := by
        have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        have h8 : (8 : ℝ) ≤ (N : ℝ) ^ (4 + 3 / 4 : ℝ) := by
          calc (8 : ℝ) ≤ 4 ^ (2 : ℝ) := by norm_num
            _ ≤ (N : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
            _ ≤ (N : ℝ) ^ (4 + 3 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        calc 8 * (N : ℝ) ^ (1 / 4 - D)
            ≤ (N : ℝ) ^ (4 + 3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 - D) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (N : ℝ) ^ (-(D - 5)) := by
              rw [← Real.rpow_add hN_pos]; congr 1; ring

/-- **Uniform conditional block rigidity**: for `κ' ∈ (0, 1/2)` and `τ ∈ (0, 1/100]`, there
exists `N₀` depending only on `(κ', τ)` such that for every `N ≥ N₀`, every bulk block
`[a, a + K)` with `κ' * N ≤ a + 1`, `a + K ≤ (1 - κ') * N`, `K ≤ N^{1/4}`, and EVERY rigid
exterior configuration `y ∈ extRigidEvent N a K τ`,
`σ_y(∃ j, |u_j - γ_{a+j}| > 3 * bulkRigidityScale N κ' τ) ≤ N^{-95}`. -/
theorem uniform_condBlock_rigidity {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) :
    ∃ N₀ : ℕ, ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
      N₀ ≤ N →
      κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
      (a + K : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
      ∀ y ∈ extRigidEvent N a K τ,
        (goeCondBlockMeasure ha hN y).real
          {u : Fin K → ℝ | ∃ j : Fin K,
            3 * bulkRigidityScale N κ' τ <
              |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
          (N : ℝ) ^ (-(95 : ℝ)) := by
  simpa [show (-(100 - 5 : ℝ)) = (-(95 : ℝ)) by norm_num] using
    uniform_condBlock_rigidity_pow (D := 100) hκ' hτ_pos hτ_le (by norm_num)

end ProbabilityTheory
