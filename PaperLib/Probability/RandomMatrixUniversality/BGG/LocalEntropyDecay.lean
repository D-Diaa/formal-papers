/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.MatrixOUFlow
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Fast Local Entropy Decay for the Matrix Ornstein-Uhlenbeck Flow

This module establishes the Erdős--Yau--Yin / Erdős--Schlein--Yau local relaxation entropy and
Fisher information decay bounds for the symmetrized matrix Ornstein-Uhlenbeck flow
`symmOUDensity N t μ₀` and its reduced eigenvalue density `ouEigDensity N t μ₀`:

1. **Rigidity transfer from `BulkRigidity.eigenvalue_rigidity_of_subgaussian_pi`**:
   - For GOE: `∫ x, ∑ k, (x k - γ_k)^2 ∂(goeEigenvalueMeasure N) ≤ N^{-1 + 9 τ}`.
   - For OU-evolved ensembles at `s > 0`:
     `((ouCoordMeasure N s μ₀).map eig).real (fullRigidEvent N τ)ᶜ ≤ N^{-D}` and
     `∫ x, (∑ k, (x k - γ_k)^2) * ouEigDensity N s μ₀ x ∂μ ≤ N^{-1 + 9 τ}`.
2. **Localized normalization bound**:
   `-Real.log (localizedZ N A).toReal ≤ (A / 2) * ∫ x, ∑ k, (x k - γ_k)^2 ∂μ`.
3. **Localized LSI inequality**:
   For `A > 0` and `s > 0`, applying `WeylLocalized.goeLocalizedMeasure_lsi_density` to
   `g(x) := ouEigDensity N s μ₀ x * (localizedZ N A).toReal * exp (W x)` gives
   `H_mat(p̃_s) ≤ (1 / A) * I_mat(p̃_s) + (A / 2) * R_f(s) + (A / 2) * R_GOE`.
4. **Grönwall ODE decay at `A = N^{111/100}` and `t₀ = N^{-1/10}`**:
   - `matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) ≤ 2 * N^{11/100 + 9 τ}`
   - `matrixFisherInfo N (symmOUDensity N t₀ μ₀) ≤ 8 * N^{121/100 + 9 τ}`
   - `∫ sqGradNorm g_{t₀} / g_{t₀} ∂μ ≤ 8 * N^{121/100 + 9 τ}`
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Elementary Exponential & Rigidity Transfer Helpers -/

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp
  have h1 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
    linarith
  have h2 : x / 2 ≤ x / (1 + x) :=
    div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
  exact h2.trans h1

private lemma exp_neg_le_pow_inv {u : ℝ} (hu : 0 < u) (k : ℕ) (hk : 1 ≤ k) :
    Real.exp (-u) ≤ ((k : ℝ) / u) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hbase : u / (k : ℝ) ≤ Real.exp (u / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (u / (k : ℝ))]
  have hpow : (u / (k : ℝ)) ^ k ≤ Real.exp u := by
    calc (u / (k : ℝ)) ^ k ≤ (Real.exp (u / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) hbase k
      _ = Real.exp ((k : ℝ) * (u / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp u := by congr 1; field_simp [hk_pos.ne']
  rw [Real.exp_neg]
  calc (Real.exp u)⁻¹ ≤ ((u / (k : ℝ)) ^ k)⁻¹ := inv_anti₀ (by positivity) hpow
    _ = ((k : ℝ) / u) ^ k := by rw [← inv_pow, inv_div]

private lemma map_complexIncreasingEigenvalues_ouEntry {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ}
    (ht : 0 < t) (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    (Measure.pi fun p ↦ ouFlowEntryMeasure N t p (μ₀ p)).map
        (fun u i ↦
          (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)) =
      (goeEigenvalueMeasure N).withDensity
        (fun x ↦ ENNReal.ofReal (ouEigDensity N t μ₀ x)) := by
  let ev : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → Fin N → ℝ :=
    fun u i ↦
      (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)
  let eig : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → Fin N → ℝ :=
    fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hcomp : ev = eig ∘ (upperEquivSymCoord N) := by
    funext u i
    have hmat := symMatrixOfUpper_eq_map_realSymOfCoord u
    have hEq := realIncreasingEigenvalues_eq_complex
      (realSymOfCoord (upperEquivSymCoord N u)) (isHermitian_realSymOfCoord _)
      (by rw [← hmat]; exact isHermitian_symMatrixOfUpper u) i
    dsimp only [ev, eig, Function.comp_apply]
    rw [hEq]; congr 1
  change (Measure.pi fun p ↦ ouFlowEntryMeasure N t p (μ₀ p)).map ev = _
  rw [hcomp, ← Measure.map_map (continuous_realIncreasingEigenvalues N).measurable
    (upperEquivSymCoord N).measurable, ← ouCoordMeasure_def]
  exact map_realIncreasingEigenvalues_ouCoord hN ht μ₀ hbd

private lemma sum_sq_sub_classicalIncLoc_rev {N : ℕ}
    (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    ∑ k : Fin N,
        ((isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm) -
          classicalIncLoc N k) ^ 2 =
      ∑ k : Fin N,
        ((isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k) ^ 2 := by
  have hterm : ∀ k : Fin N,
      ((isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm) -
        classicalIncLoc N k) ^ 2 =
      ((isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k.rev) ^ 2 := fun k ↦ by
    rw [classicalIncLoc_def]
  simp_rw [hterm]
  exact Equiv.sum_comp Fin.revPerm (fun k : Fin N ↦
    ((isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
      semicircleClassicalLocation N k) ^ 2)

/-- `L²` eigenvalue rigidity expectation bound for `goeEigenvalueMeasure N`. -/
theorem goeEigenvalueMeasure_rigidity_sq_integral_le {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Integrable (fun x : Fin N → ℝ ↦ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2)
        (goeEigenvalueMeasure N) ∧
      ∫ x, ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2 ∂(goeEigenvalueMeasure N) ≤
        (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
  obtain ⟨N₀, hN₀⟩ := eigenvalue_rigidity_of_subgaussian_pi
    (c₁ := 1) (c₂ := 2) (c₃ := 1) (C_K := 2)
    zero_lt_one (by norm_num) zero_le_one (by norm_num) hτ_pos hτ_le zero_lt_one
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
  obtain ⟨_, _, _, _, hint_pi, hle_pi⟩ := hN₀ N ((le_max_right _ _).trans hN)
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
    (by rw [Real.coe_toNNReal _ (by positivity)]; field_simp [hN_pos.ne']; exact le_rfl)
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
  let Q : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2
  have hQ_cont : Continuous Q :=
    continuous_finsetSum _ fun k _ ↦ ((continuous_apply k).sub continuous_const).pow 2
  have hQ_comp : (fun u ↦ Q (ev u)) = fun u ↦ ∑ k : Fin N,
      ((isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k) ^ 2 :=
    funext sum_sq_sub_classicalIncLoc_rev
  rw [← map_complexIncreasingEigenvalues_goeEntry hN1]
  have hint_map : Integrable Q ((Measure.pi (goeEntryMeasure N)).map ev) :=
    (integrable_map_measure hQ_cont.aestronglyMeasurable hev_meas.aemeasurable).mpr
      (by simpa only [Function.comp_def, hQ_comp] using hint_pi)
  refine ⟨hint_map, ?_⟩
  rw [integral_map hev_meas.aemeasurable hQ_cont.aestronglyMeasurable]
  simpa only [hQ_comp] using hle_pi

/-- Transfer of `BulkRigidity.eigenvalue_rigidity_of_subgaussian_pi` to the OU-evolved eigenvalue
law `(goeEigenvalueMeasure N).withDensity (ofReal ∘ ouEigDensity N s μ₀)` at time `s > 0`:
gives both the `fullRigidEvent N τ` complement tail bound `≤ N^{-D}` and the `L²` rigidity
expectation bound `∫ (∑ (x_k - γ_k)^2) * ouEigDensity ≤ N^{-1 + 9τ}`. -/
theorem ouEigDensity_rigidity_and_tail_of_subgaussian {c₁ c₂ c₃ C_K τ D : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hCK : 0 < C_K)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hD_pos : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ {s B₀ : ℝ} (_hs : 0 < s)
        (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ p, IsProbabilityMeasure (μ₀ p)],
        (∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) →
        let μ_s := fun p ↦ ouFlowEntryMeasure N s p (μ₀ p)
        (∀ p, HasSubgaussianMGF id (Real.toNNReal (C_K / (N : ℝ))) (μ_s p)) →
        (∀ p, ∫ y, y ∂(μ_s p) = 0) →
        (∀ i j : Fin N, i ≠ j →
          c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) →
        (∀ i j : Fin N, ∫ y, y ^ 2 ∂(μ_s (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        ((ouCoordMeasure N s μ₀).map
            (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c)
              (isHermitian_realSymOfCoord c))).real (fullRigidEvent N τ)ᶜ ≤
            (N : ℝ) ^ (-D) ∧
        Integrable (fun x : Fin N → ℝ ↦
            (∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2) * ouEigDensity N s μ₀ x)
          (goeEigenvalueMeasure N) ∧
        ∫ x, (∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2) * ouEigDensity N s μ₀ x
            ∂(goeEigenvalueMeasure N) ≤
          (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
  obtain ⟨N₀, hN₀⟩ :=
    eigenvalue_rigidity_of_subgaussian_pi hc₁ hc₂ hc₃ hCK hτ_pos hτ_le hD_pos
  refine ⟨max 1 N₀, fun N hN {s B₀} hs μ₀ _ hbd hsub hmean hlo hhi hrow ↦ ?_⟩
  let μ_s := fun p ↦ ouFlowEntryMeasure N s p (μ₀ p)
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN1
  obtain ⟨Ω_rig, hΩ_meas, hΩ_prob, hΩ_all, hint_pi, hle_pi⟩ :=
    hN₀ N ((le_max_right _ _).trans hN) μ_s (K := Real.toNNReal (C_K / (N : ℝ)))
      hsub hmean hlo hhi hrow
      (by rw [Real.coe_toNNReal _ (by positivity)]; field_simp [hN_pos.ne']; exact le_rfl)
  let ev : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → Fin N → ℝ :=
    fun u i ↦
      (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)
  let eig : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → Fin N → ℝ :=
    fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hev_meas : Measurable ev := by
    have hcomp : ev = eig ∘ (upperEquivSymCoord N) := by
      funext u i
      have hmat := symMatrixOfUpper_eq_map_realSymOfCoord u
      have hEq := realIncreasingEigenvalues_eq_complex
        (realSymOfCoord (upperEquivSymCoord N u)) (isHermitian_realSymOfCoord _)
        (by rw [← hmat]; exact isHermitian_symMatrixOfUpper u) i
      dsimp only [ev, eig, Function.comp_apply]
      rw [hEq]; congr 1
    rw [hcomp]
    exact (continuous_realIncreasingEigenvalues N).measurable.comp
      (upperEquivSymCoord N).measurable
  let ν : Measure (Fin N → ℝ) := (goeEigenvalueMeasure N).withDensity
    (fun x ↦ ENNReal.ofReal (ouEigDensity N s μ₀ x))
  have hν_eq_pi : (Measure.pi μ_s).map ev = ν :=
    map_complexIncreasingEigenvalues_ouEntry hN1 hs μ₀ hbd
  have hν_eq_coord : (ouCoordMeasure N s μ₀).map eig = ν :=
    map_realIncreasingEigenvalues_ouCoord hN1 hs μ₀ hbd
  have hprob_ν : IsProbabilityMeasure ν := by
    rw [← hν_eq_pi]
    exact ⟨by
      rw [Measure.map_apply hev_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hch_zero : ν (dysonWeylChamber N)ᶜ = 0 := by
    dsimp only [ν]
    rw [withDensity_apply _ (isOpen_dysonWeylChamber N).measurableSet.compl]
    have hgoe0 : (goeEigenvalueMeasure N) (dysonWeylChamber N)ᶜ = 0 := by
      rw [← map_realIncreasingEigenvalues_goeCoord hN1,
        Measure.map_apply (continuous_realIncreasingEigenvalues N).measurable
          (isOpen_dysonWeylChamber N).measurableSet.compl]
      exact goeCoordMeasure_realIncreasingEigenvalues_not_mem_chamber hN1
    rw [Measure.restrict_eq_zero.mpr hgoe0, lintegral_zero_measure]
  set R_tol : Set (Fin N → ℝ) :=
    {x | ∀ k : Fin N, |x k - classicalIncLoc N k| ≤ rigidityTol N τ k}
  have hR_meas : MeasurableSet R_tol := by
    have : R_tol = ⋂ k : Fin N, {x | |x k - classicalIncLoc N k| ≤ rigidityTol N τ k} := by
      ext x; simp [R_tol]
    rw [this]
    exact MeasurableSet.iInter fun k ↦
      (isClosed_le ((continuous_apply k).sub continuous_const).abs continuous_const).measurableSet
  have hsub_rig : Ω_rig ⊆ ev ⁻¹' R_tol := fun u hu k ↦ by
    have hk := (hΩ_all u hu).1 k.rev
    have htol : rigidityTol N τ k =
        40 * (N : ℝ) ^ (4 * τ) *
          ((min (k.rev.val + 1) (N - k.rev.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [← rigidityTol_rev N τ k, rigidityTol_def]
    change |ev u k - classicalIncLoc N k| ≤ rigidityTol N τ k
    rw [classicalIncLoc_def, htol]
    exact hk
  have htail : ν.real (fullRigidEvent N τ)ᶜ ≤ (N : ℝ) ^ (-D) := by
    have hcompl_le : ν (fullRigidEvent N τ)ᶜ ≤ ν R_tolᶜ := by
      rw [fullRigidEvent_def, Set.compl_inter]
      calc ν ((dysonWeylChamber N)ᶜ ∪ R_tolᶜ) ≤ ν (dysonWeylChamber N)ᶜ + ν R_tolᶜ :=
              measure_union_le _ _
        _ = ν R_tolᶜ := by rw [hch_zero, zero_add]
    have hmap_eq : ν R_tolᶜ = (Measure.pi μ_s) (ev ⁻¹' R_tolᶜ) := by
      rw [← hν_eq_pi, Measure.map_apply hev_meas hR_meas.compl]
    calc ν.real (fullRigidEvent N τ)ᶜ
        ≤ ν.real R_tolᶜ := by
          rw [Measure.real_def, Measure.real_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) hcompl_le
      _ = (Measure.pi μ_s).real (ev ⁻¹' R_tolᶜ) := by
          rw [Measure.real_def, hmap_eq, Measure.real_def]
      _ ≤ (Measure.pi μ_s).real Ω_rigᶜ :=
          measureReal_mono (Set.compl_subset_compl.mpr hsub_rig)
      _ ≤ (N : ℝ) ^ (-D) := hΩ_prob
  let Q : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2
  have hQ_cont : Continuous Q :=
    continuous_finsetSum _ fun k _ ↦ ((continuous_apply k).sub continuous_const).pow 2
  have hQ_comp : (fun u ↦ Q (ev u)) = fun u ↦ ∑ k : Fin N,
      ((isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k) ^ 2 :=
    funext sum_sq_sub_classicalIncLoc_rev
  have hint_Q_ν : Integrable Q ν := by
    rw [← hν_eq_pi]
    exact (integrable_map_measure hQ_cont.aestronglyMeasurable hev_meas.aemeasurable).mpr
      (by simpa only [Function.comp_def, hQ_comp] using hint_pi)
  have hf_meas : Measurable (fun x ↦ ENNReal.ofReal (ouEigDensity N s μ₀ x)) :=
    ENNReal.measurable_ofReal.comp (contDiff_ouEigDensity hN1 hs μ₀ hbd).continuous.measurable
  have hf_lt : ∀ᵐ x ∂(goeEigenvalueMeasure N),
      ENNReal.ofReal (ouEigDensity N s μ₀ x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have htoR : ∀ x,
      (ENNReal.ofReal (ouEigDensity N s μ₀ x)).toReal = ouEigDensity N s μ₀ x :=
    fun x ↦ ENNReal.toReal_ofReal (ouEigDensity_nonneg _ _ _ _)
  have hint_mul :
      Integrable (fun x ↦ Q x * ouEigDensity N s μ₀ x) (goeEigenvalueMeasure N) := by
    have h1 := (integrable_withDensity_iff hf_meas hf_lt).mp hint_Q_ν
    exact h1.congr (ae_of_all _ fun x ↦ by dsimp only; rw [htoR x])
  have hint_eq :
      ∫ x, Q x * ouEigDensity N s μ₀ x ∂(goeEigenvalueMeasure N) = ∫ x, Q x ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt Q]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, htoR x, mul_comm]
  refine ⟨by rwa [hν_eq_coord], hint_mul, ?_⟩
  rw [hint_eq, ← hν_eq_pi, integral_map hev_meas.aemeasurable hQ_cont.aestronglyMeasurable]
  simpa only [hQ_comp] using hle_pi

/-! ## Section 2: Localized Partition Bound and Localized LSI -/

/-- Elementary Jensen bound for the localized partition function `localizedZ N A`:
`-log (localizedZ N A).toReal ≤ (A / 2) * ∫ ∑ (x_k - γ_k)^2 dμ`. -/
theorem neg_log_localizedZ_le {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 ≤ A)
    (hQ_int : Integrable (fun x : Fin N → ℝ ↦ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2)
      (goeEigenvalueMeasure N)) :
    -Real.log (localizedZ N A).toReal ≤
      (A / 2) * ∫ x, ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2
        ∂(goeEigenvalueMeasure N) := by
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN
  let W : (Fin N → ℝ) → ℝ :=
    fun x ↦ (A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2
  have hW_int : Integrable W (goeEigenvalueMeasure N) := hQ_int.const_mul (A / 2)
  set m : ℝ := ∫ x, W x ∂(goeEigenvalueMeasure N)
  have hm_eq : m = (A / 2) *
      ∫ x, ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2 ∂(goeEigenvalueMeasure N) :=
    integral_const_mul _ _
  have hW_cont : Continuous W :=
    continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).sub continuous_const).pow 2)
  have hexp_int : Integrable (fun x ↦ Real.exp (-W x)) (goeEigenvalueMeasure N) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp hW_cont.neg).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by
      have hsq : 0 ≤ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have : 0 ≤ W x := mul_nonneg (by positivity) hsq
      linarith)
  have hZ_eq : (localizedZ N A).toReal = ∫ x, Real.exp (-W x) ∂(goeEigenvalueMeasure N) := by
    rw [localizedZ_def]
    have heq : (fun x : Fin N → ℝ ↦ ENNReal.ofReal
        (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))) =
        fun x ↦ ENNReal.ofReal (Real.exp (-W x)) :=
      funext fun x ↦ by dsimp only [W]; congr 2; ring
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hexp_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  have hpt : ∀ x, Real.exp (-m) * (1 + m - W x) ≤ Real.exp (-W x) := fun x ↦ by
    have h1 : 1 + (m - W x) ≤ Real.exp (m - W x) := by linarith [Real.add_one_le_exp (m - W x)]
    calc Real.exp (-m) * (1 + m - W x) = Real.exp (-m) * (1 + (m - W x)) := by ring
      _ ≤ Real.exp (-m) * Real.exp (m - W x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-W x) := by rw [← Real.exp_add]; congr 1; ring
  have hlin_int : Integrable (fun x ↦ Real.exp (-m) * (1 + m - W x)) (goeEigenvalueMeasure N) :=
    ((integrable_const (1 + m)).sub hW_int).const_mul (Real.exp (-m))
  have hge : Real.exp (-m) ≤ (localizedZ N A).toReal := by
    rw [hZ_eq]
    calc Real.exp (-m) = ∫ x, Real.exp (-m) * (1 + m - W x) ∂(goeEigenvalueMeasure N) := by
            rw [integral_const_mul, integral_sub (integrable_const (1 + m)) hW_int,
              integral_const, probReal_univ, smul_eq_mul]
            dsimp only [m]; ring
      _ ≤ ∫ x, Real.exp (-W x) ∂(goeEigenvalueMeasure N) :=
          integral_mono hlin_int hexp_int hpt
  have hlog := Real.log_le_log (Real.exp_pos (-m)) hge
  rw [Real.log_exp] at hlog
  linarith [hm_eq]

private lemma fderiv_localizedWeight {N : ℕ} (A : ℝ) (x : Fin N → ℝ) (k : Fin N) :
    fderiv ℝ (fun y : Fin N → ℝ ↦ (A / 2) * ∑ j : Fin N, (y j - classicalIncLoc N j) ^ 2)
        x (Pi.single k 1) =
      A * (x k - classicalIncLoc N k) := by
  have hterm : ∀ j : Fin N,
      HasFDerivAt (fun y : Fin N → ℝ ↦ (y j - classicalIncLoc N j) ^ 2)
        ((2 * (x j - classicalIncLoc N j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) x :=
    fun j ↦ by
      have hproj : HasFDerivAt (fun y : Fin N → ℝ ↦ y j - classicalIncLoc N j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) x :=
        (hasFDerivAt_id x |> fun hid ↦
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt).comp x hid).sub_const _
      have hsq := (hasDerivAt_pow 2 (x j - classicalIncLoc N j)).comp_hasFDerivAt x hproj
      refine hsq.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
  have hsum : HasFDerivAt (fun y : Fin N → ℝ ↦ ∑ j : Fin N, (y j - classicalIncLoc N j) ^ 2)
      (∑ j : Fin N, (2 * (x j - classicalIncLoc N j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) x := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦ hterm j
    exact h
  have hall := hsum.const_mul (A / 2)
  rw [hall.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]; ring
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Localized logarithmic Sobolev inequality comparing `matrixEntropy` and `matrixFisherInfo`
of `symmOUDensity N s μ₀`:
`H_mat(p̃_s) ≤ (1 / A) * I_mat(p̃_s) + (A / 2) * R_f(s) + (A / 2) * R_GOE`. -/
theorem matrixEntropy_le_localized_fisher {N : ℕ} (hN : 1 ≤ N) {A s B₀ : ℝ}
    (hA : 0 < A) (hs : 0 < s)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (hQ_goe : Integrable (fun x : Fin N → ℝ ↦ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2)
      (goeEigenvalueMeasure N))
    (hQ_f : Integrable (fun x : Fin N → ℝ ↦
        (∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2) * ouEigDensity N s μ₀ x)
      (goeEigenvalueMeasure N)) :
    matrixEntropy N (symmOUDensity N s μ₀) ≤
      (1 / A) * matrixFisherInfo N (symmOUDensity N s μ₀) +
        (A / 2) * ∫ x, (∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2) * ouEigDensity N s μ₀ x
          ∂(goeEigenvalueMeasure N) +
        (A / 2) * ∫ x, ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2
          ∂(goeEigenvalueMeasure N) := by
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN
  let μ := goeEigenvalueMeasure N
  let ω := goeLocalizedMeasure N A
  let f := ouEigDensity N s μ₀
  let Q : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2
  let W : (Fin N → ℝ) → ℝ := fun x ↦ (A / 2) * Q x
  let ψ : (Fin N → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  obtain ⟨hZ_pos, hZ_le⟩ := localizedZ_pos_and_le_one hN hA.le
  have hZ_ne : localizedZ N A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hZ_le
  have hZ_rpos : 0 < (localizedZ N A).toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_ne
  have hZ_inv_ne0 : (localizedZ N A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hZ_ne
  have hZ_inv_net : (localizedZ N A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hZ_pos.ne'
  have hψ_meas : Measurable (fun x : Fin N → ℝ ↦ ENNReal.ofReal (ψ x)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
          ((continuous_apply k).sub continuous_const).pow 2)).neg).measurable
  have hψ_lt : ∀ᵐ x ∂μ, ENNReal.ofReal (ψ x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hω_eq :
      ω = (localizedZ N A)⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (ψ x)) := by
    dsimp only [ω, μ, ψ, W, Q]
    rw [goeLocalizedMeasure_def]
    congr 2; funext x; congr 2; ring
  have htoR_ψ : ∀ x, (ENNReal.ofReal (ψ x)).toReal = ψ x :=
    fun x ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hint_ω_iff : ∀ h : (Fin N → ℝ) → ℝ,
      Integrable h ω ↔ Integrable (fun x ↦ h x * ψ x) μ := fun h ↦ by
    rw [hω_eq, integrable_smul_measure hZ_inv_ne0 hZ_inv_net,
      integrable_withDensity_iff hψ_meas hψ_lt]
    exact ⟨fun hi ↦ hi.congr (ae_of_all _ fun x ↦ by dsimp only; rw [htoR_ψ x]),
      fun hi ↦ hi.congr (ae_of_all _ fun x ↦ by dsimp only; rw [htoR_ψ x])⟩
  have hval_ω : ∀ h : (Fin N → ℝ) → ℝ,
      ∫ x, h x ∂ω = (localizedZ N A).toReal⁻¹ * ∫ x, ψ x * h x ∂μ := fun h ↦ by
    rw [hω_eq, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hψ_meas hψ_lt h]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, htoR_ψ x])
  let Z : ℝ := (localizedZ N A).toReal
  let g : (Fin N → ℝ) → ℝ := fun x ↦ f x * Z * Real.exp (W x)
  have hf_c1 : ContDiff ℝ 1 f := contDiff_ouEigDensity hN hs μ₀ hbd
  have hW_c1 : ContDiff ℝ 1 W := by
    have hQ_c1 : ContDiff ℝ 1 Q :=
      ContDiff.sum fun k _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).contDiff.sub
          contDiff_const).pow 2
    exact contDiff_const.mul hQ_c1
  have hg_c1 : ContDiff ℝ 1 g := (hf_c1.mul contDiff_const).mul (Real.contDiff_exp.comp hW_c1)
  have hg_pos : ∀ x, 0 < g x := fun x ↦
    mul_pos (mul_pos (ouEigDensity_pos hN hs μ₀ hbd x) hZ_rpos) (Real.exp_pos _)
  have hf_int : Integrable f μ := by
    refine (integrable_const (ouMatrixUpperBound N B₀ s)).mono'
      hf_c1.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (ouEigDensity_nonneg _ _ _ _)]
    exact ouEigDensity_le hN hs μ₀ hbd x
  have hg_int : Integrable g ω := by
    rw [hint_ω_iff]
    have heq : (fun x ↦ g x * ψ x) = fun x ↦ Z * f x := funext fun x ↦ by
      dsimp only [g, ψ]
      calc f x * Z * Real.exp (W x) * Real.exp (-W x)
          = Z * f x * (Real.exp (W x) * Real.exp (-W x)) := by ring
        _ = Z * f x * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = Z * f x := mul_one _
    rw [heq]; exact hf_int.const_mul Z
  have hg_prob : ∫ x, g x ∂ω = 1 := by
    rw [hval_ω]
    have heq : (fun x ↦ ψ x * g x) = fun x ↦ Z * f x := funext fun x ↦ by
      dsimp only [g, ψ]
      calc Real.exp (-W x) * (f x * Z * Real.exp (W x))
          = Z * f x * (Real.exp (-W x) * Real.exp (W x)) := by ring
        _ = Z * f x * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = Z * f x := mul_one _
    rw [heq, integral_const_mul, integral_ouEigDensity_eq_one hN hs μ₀ hbd]
    dsimp only [Z]; field_simp [hZ_rpos.ne']
  have hflf_int : Integrable (fun x ↦ f x * Real.log (f x)) μ := by
    let eig := fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
    have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
    have hcont : Continuous (fun x ↦ f x * Real.log (f x)) :=
      hf_c1.continuous.mul (hf_c1.continuous.log fun x ↦ (ouEigDensity_pos hN hs μ₀ hbd x).ne')
    rw [show μ = (goeCoordMeasure N).map eig from (map_realIncreasingEigenvalues_goeCoord hN).symm]
    refine (integrable_map_measure hcont.aestronglyMeasurable hm_eig.aemeasurable).mpr ?_
    have heq : (fun c ↦ f (eig c) * Real.log (f (eig c))) =
        fun c ↦ symmOUDensity N s μ₀ c * Real.log (symmOUDensity N s μ₀ c) :=
      funext fun c ↦ by
        dsimp only [f, eig]
        rw [← symmOUDensity_eq_ouEigDensity_eigs N s μ₀ c]
    change Integrable (fun c ↦ f (eig c) * Real.log (f (eig c))) (goeCoordMeasure N)
    rw [heq]
    set M := ouMatrixUpperBound N B₀ s
    set st := 1 - Real.exp (-s)
    set Cl := (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
      (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st)
    set Dl := (N : ℝ) / (2 * st)
    have hpc := (contDiff_symmOUDensity hN hs μ₀ hbd).continuous
    refine (((integrable_const Cl).add ((integrable_symFrobSq_goe N).const_mul Dl)).const_mul
        M).mono'
      (hpc.mul (hpc.log fun c ↦ (symmOUDensity_pos hN hs μ₀ hbd c).ne')).aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
    exact mul_le_mul (symmOUDensity_le hN hs μ₀ hbd c)
      (abs_log_symmOUDensity_le hN hs μ₀ hbd c) (abs_nonneg _)
      (ouMatrixUpperBound_pos hs N B₀).le
  have hWf_int : Integrable (fun x ↦ W x * f x) μ := by
    have heq : (fun x ↦ W x * f x) = fun x ↦ (A / 2) * (Q x * f x) :=
      funext fun x ↦ by dsimp only [W]; ring
    rw [heq]; exact hQ_f.const_mul (A / 2)
  have hlog_g : ∀ x, Real.log (g x) = Real.log (f x) + Real.log Z + W x := fun x ↦ by
    dsimp only [g]
    have hfp := ouEigDensity_pos hN hs μ₀ hbd x
    rw [Real.log_mul (mul_pos hfp hZ_rpos).ne' (Real.exp_pos _).ne',
      Real.log_mul hfp.ne' hZ_rpos.ne', Real.log_exp]
  have hgent_int : Integrable (fun x ↦ g x * Real.log (g x)) ω := by
    rw [hint_ω_iff]
    have heq : (fun x ↦ g x * Real.log (g x) * ψ x) =
        fun x ↦ Z * (f x * Real.log (f x) + Real.log Z * f x + W x * f x) := funext fun x ↦ by
      rw [hlog_g x]
      have hexp : Real.exp (W x) * ψ x = 1 := by
        dsimp only [ψ]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc g x * (Real.log (f x) + Real.log Z + W x) * ψ x
          = (f x * Z * (Real.exp (W x) * ψ x)) * (Real.log (f x) + Real.log Z + W x) := by
            dsimp only [g]; ring
        _ = Z * (f x * Real.log (f x) + Real.log Z * f x + W x * f x) := by
            rw [hexp, mul_one]; ring
    rw [heq]
    exact ((hflf_int.add (hf_int.const_mul (Real.log Z))).add hWf_int).const_mul Z
  have hgent_val : ∫ x, g x * Real.log (g x) ∂ω =
      matrixEntropy N (symmOUDensity N s μ₀) + Real.log Z +
        (A / 2) * ∫ x, Q x * f x ∂μ := by
    rw [hval_ω]
    have heq : (fun x ↦ ψ x * (g x * Real.log (g x))) =
        fun x ↦ Z * (f x * Real.log (f x) + Real.log Z * f x + W x * f x) := funext fun x ↦ by
      rw [hlog_g x]
      have hexp : Real.exp (-W x) * Real.exp (W x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc ψ x * (g x * (Real.log (f x) + Real.log Z + W x))
          = (f x * Z * (Real.exp (-W x) * Real.exp (W x))) *
              (Real.log (f x) + Real.log Z + W x) := by dsimp only [g, ψ]; ring
        _ = Z * (f x * Real.log (f x) + Real.log Z * f x + W x * f x) := by
            rw [hexp, mul_one]; ring
    rw [heq, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hZ_rpos.ne', one_mul]
    rw [integral_add (f := fun x ↦ f x * Real.log (f x) + Real.log Z * f x)
          (g := fun x ↦ W x * f x) (hflf_int.add (hf_int.const_mul (Real.log Z))) hWf_int,
      integral_add (f := fun x ↦ f x * Real.log (f x)) (g := fun x ↦ Real.log Z * f x)
          hflf_int (hf_int.const_mul (Real.log Z)),
      integral_const_mul (Real.log Z), integral_ouEigDensity_eq_one hN hs μ₀ hbd, mul_one,
      integral_ouEigDensity_mul_log_eq hN hs μ₀ hbd]
    have hWf_eq : ∫ x, W x * f x ∂μ = (A / 2) * ∫ x, Q x * f x ∂μ := by
      have : (fun x ↦ W x * f x) = fun x ↦ (A / 2) * (Q x * f x) :=
        funext fun x ↦ by dsimp only [W]; ring
      rw [this, integral_const_mul]
    rw [hWf_eq]
  have hfish_pt : ∀ x, (sqGradNorm g x / g x) * ψ x ≤
      Z * (2 * (sqGradNorm f x / f x) + 2 * A ^ 2 * (Q x * f x)) := fun x ↦ by
    have hfp := ouEigDensity_pos hN hs μ₀ hbd x
    have hfd_f := (hf_c1.differentiable (by norm_num) x).hasFDerivAt
    have hfd_W := (hW_c1.differentiable (by norm_num) x).hasFDerivAt
    have hfd_exp : HasFDerivAt (fun y ↦ Real.exp (W y))
        (Real.exp (W x) • fderiv ℝ W x) x :=
      (Real.hasDerivAt_exp (W x)).comp_hasFDerivAt x hfd_W
    have hfd_g : HasFDerivAt g
        ((Z * Real.exp (W x)) • fderiv ℝ f x +
          (f x * Z * Real.exp (W x)) • fderiv ℝ W x) x := by
      have hm := (hfd_f.mul_const Z).mul hfd_exp
      refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hexp : Real.exp (W x) * ψ x = 1 := by
      dsimp only [ψ]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [sqGradNorm_def, sqGradNorm_def, hfd_g.fderiv]
    have hterm_le : ∀ k : Fin N,
        (((Z * Real.exp (W x)) • fderiv ℝ f x +
            (f x * Z * Real.exp (W x)) • fderiv ℝ W x) (Pi.single k 1)) ^ 2 ≤
          2 * (Z * Real.exp (W x)) ^ 2 *
            ((fderiv ℝ f x (Pi.single k 1)) ^ 2 +
              (f x * A * (x k - classicalIncLoc N k)) ^ 2) := fun k ↦ by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hWk : fderiv ℝ W x (Pi.single k 1) = A * (x k - classicalIncLoc N k) :=
        fderiv_localizedWeight A x k
      rw [hWk]
      set u := fderiv ℝ f x (Pi.single k 1)
      set v := f x * A * (x k - classicalIncLoc N k)
      have heq : Z * Real.exp (W x) * u + f x * Z * Real.exp (W x) *
          (A * (x k - classicalIncLoc N k)) = (Z * Real.exp (W x)) * (u + v) := by
        dsimp only [v]; ring
      rw [heq, mul_pow]
      have huv : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
      calc (Z * Real.exp (W x)) ^ 2 * (u + v) ^ 2
          ≤ (Z * Real.exp (W x)) ^ 2 * (2 * (u ^ 2 + v ^ 2)) :=
            mul_le_mul_of_nonneg_left huv (sq_nonneg _)
        _ = 2 * (Z * Real.exp (W x)) ^ 2 * (u ^ 2 + v ^ 2) := by ring
    have hsum_le : ∑ k : Fin N,
          (((Z * Real.exp (W x)) • fderiv ℝ f x +
            (f x * Z * Real.exp (W x)) • fderiv ℝ W x) (Pi.single k 1)) ^ 2 ≤
        2 * (Z * Real.exp (W x)) ^ 2 *
          ((∑ k : Fin N, (fderiv ℝ f x (Pi.single k 1)) ^ 2) +
            f x ^ 2 * A ^ 2 * Q x) := by
      calc ∑ k : Fin N, _
          ≤ ∑ k : Fin N, 2 * (Z * Real.exp (W x)) ^ 2 *
              ((fderiv ℝ f x (Pi.single k 1)) ^ 2 +
                (f x * A * (x k - classicalIncLoc N k)) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = 2 * (Z * Real.exp (W x)) ^ 2 *
              ∑ k : Fin N, ((fderiv ℝ f x (Pi.single k 1)) ^ 2 +
                (f x * A * (x k - classicalIncLoc N k)) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (Z * Real.exp (W x)) ^ 2 *
              ((∑ k : Fin N, (fderiv ℝ f x (Pi.single k 1)) ^ 2) +
                f x ^ 2 * A ^ 2 * Q x) := by
            rw [Finset.sum_add_distrib]
            congr 2; dsimp only [Q]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hg_pos_x : 0 < g x := hg_pos x
    calc (∑ k : Fin N, _) / g x * ψ x
        ≤ (2 * (Z * Real.exp (W x)) ^ 2 *
            ((∑ k : Fin N, (fderiv ℝ f x (Pi.single k 1)) ^ 2) +
              f x ^ 2 * A ^ 2 * Q x)) / g x * ψ x :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hsum_le hg_pos_x.le) (Real.exp_pos _).le
      _ = Z * (2 * ((∑ k : Fin N, (fderiv ℝ f x (Pi.single k 1)) ^ 2) / f x) +
            2 * A ^ 2 * (Q x * f x)) := by
          have hg_def : g x = f x * Z * Real.exp (W x) := rfl
          rw [hg_def]
          have h1 : (2 * (Z * Real.exp (W x)) ^ 2 *
              ((∑ k : Fin N, (fderiv ℝ f x (Pi.single k 1)) ^ 2) +
                f x ^ 2 * A ^ 2 * Q x)) / (f x * Z * Real.exp (W x)) * ψ x =
              (Real.exp (W x) * ψ x) * (Z * (2 *
                ((∑ k : Fin N, (fderiv ℝ f x (Pi.single k 1)) ^ 2) / f x) +
                2 * A ^ 2 * (Q x * f x))) := by
            field_simp [hfp.ne', hZ_rpos.ne', (Real.exp_pos (W x)).ne']
          rw [h1, hexp, one_mul]
  obtain ⟨hfish_f_int, hfish_f_le⟩ := integral_sqGradNorm_div_ouEigDensity_le hN hs μ₀ hbd
  have hfish_rhs_int : Integrable (fun x ↦
      Z * (2 * (sqGradNorm f x / f x) + 2 * A ^ 2 * (Q x * f x))) μ :=
    ((hfish_f_int.const_mul 2).add (hQ_f.const_mul (2 * A ^ 2))).const_mul Z
  have hsq_g_cont : Continuous (sqGradNorm g) := by
    have heq : sqGradNorm g = fun x ↦ ∑ k : Fin N, (fderiv ℝ g x (Pi.single k 1)) ^ 2 :=
      funext fun x ↦ sqGradNorm_def _ x
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦
      ((hg_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
  have hfish_g_int : Integrable (fun x ↦ sqGradNorm g x / g x) ω := by
    rw [hint_ω_iff]
    refine hfish_rhs_int.mono'
      ((hsq_g_cont.div hg_c1.continuous fun x ↦ (hg_pos x).ne').mul
        (Real.continuous_exp.comp (hW_c1.continuous.neg))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (by
        rw [sqGradNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (hg_pos x).le) (Real.exp_pos _).le)]
    exact hfish_pt x
  have hfish_g_le : ∫ x, sqGradNorm g x / g x ∂ω ≤
      2 * (∫ x, sqGradNorm f x / f x ∂μ) + 2 * A ^ 2 * (∫ x, Q x * f x ∂μ) := by
    rw [hval_ω]
    have hmul_int : Integrable (fun x ↦ ψ x * (sqGradNorm g x / g x)) μ := by
      have h1 := (hint_ω_iff (fun x ↦ sqGradNorm g x / g x)).mp hfish_g_int
      exact h1.congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hm := integral_mono hmul_int hfish_rhs_int fun x ↦ by
      rw [mul_comm]; exact hfish_pt x
    rw [integral_const_mul, integral_add (hfish_f_int.const_mul 2) (hQ_f.const_mul (2 * A ^ 2)),
      integral_const_mul, integral_const_mul] at hm
    have h1 := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hZ_rpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hZ_rpos.ne', one_mul] at h1
    exact h1
  have hlsi := goeLocalizedMeasure_lsi_density hN hA.le hg_c1 hg_pos hg_prob
    hg_int hgent_int hfish_g_int
  have hcoeff : 1 / (2 * ((N : ℝ) / 2 + A)) ≤ 1 / (2 * A) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; linarith)
  have hfish_nn : 0 ≤ ∫ x, sqGradNorm g x / g x ∂ω :=
    integral_nonneg fun x ↦ div_nonneg (by
      rw [sqGradNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg_pos x).le
  have hstep : matrixEntropy N (symmOUDensity N s μ₀) + Real.log Z +
      (A / 2) * ∫ x, Q x * f x ∂μ ≤
      (1 / A) * (∫ x, sqGradNorm f x / f x ∂μ) + A * (∫ x, Q x * f x ∂μ) := by
    calc matrixEntropy N (symmOUDensity N s μ₀) + Real.log Z + (A / 2) * ∫ x, Q x * f x ∂μ
        = ∫ x, g x * Real.log (g x) ∂ω := hgent_val.symm
      _ ≤ (1 / (2 * ((N : ℝ) / 2 + A))) * ∫ x, sqGradNorm g x / g x ∂ω := hlsi
      _ ≤ (1 / (2 * A)) * ∫ x, sqGradNorm g x / g x ∂ω :=
          mul_le_mul_of_nonneg_right hcoeff hfish_nn
      _ ≤ (1 / (2 * A)) * (2 * (∫ x, sqGradNorm f x / f x ∂μ) +
            2 * A ^ 2 * (∫ x, Q x * f x ∂μ)) :=
          mul_le_mul_of_nonneg_left hfish_g_le (by positivity)
      _ = (1 / A) * (∫ x, sqGradNorm f x / f x ∂μ) + A * (∫ x, Q x * f x ∂μ) := by
          field_simp [hA.ne']
  have hZ_bd := neg_log_localizedZ_le hN hA.le hQ_goe
  have hmat_le : (1 / A) * (∫ x, sqGradNorm f x / f x ∂μ) ≤
      (1 / A) * matrixFisherInfo N (symmOUDensity N s μ₀) :=
    mul_le_mul_of_nonneg_left hfish_f_le (by positivity)
  linarith

/-! ## Section 3: Fast Grönwall Entropy Decay & Sharp Fisher Bound at `t₀ = N^{-1/10}` -/

/-- Main fast entropy and Fisher information decay theorem for the symmetrized matrix OU flow
at `t₀ := N^{-1/10}` under uniform sub-Gaussian Wigner hypotheses on `(0, t₀]`:
- `matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) ≤ 2 * N^{11/100 + 9τ}`
- `matrixFisherInfo N (symmOUDensity N t₀ μ₀) ≤ 8 * N^{121/100 + 9τ}`
- `∫ sqGradNorm g_{t₀} / g_{t₀} ∂μ ≤ 8 * N^{121/100 + 9τ}`
- `((ouCoordMeasure N t₀ μ₀).map eig).real (fullRigidEvent N τ)ᶜ ≤ N^{-100}`. -/
theorem local_entropy_and_fisher_decay {c₁ c₂ c₃ B₀ C_K τ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hB₀ : 0 < B₀)
    (hCK : 0 < C_K) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
      ∀ (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ p, IsProbabilityMeasure (μ₀ p)],
        (∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) →
        (∀ s : ℝ, 0 < s → s ≤ t₀ →
          let μ_s := fun p ↦ ouFlowEntryMeasure N s p (μ₀ p)
          (∀ p, HasSubgaussianMGF id (Real.toNNReal (C_K / (N : ℝ))) (μ_s p)) ∧
          (∀ p, ∫ y, y ∂(μ_s p) = 0) ∧
          (∀ i j : Fin N, i ≠ j →
            c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) ∧
          (∀ i j : Fin N, ∫ y, y ^ 2 ∂(μ_s (upperIdx i j)) ≤ c₂ / (N : ℝ)) ∧
          (∀ i : Fin N,
            |∑ j : Fin N, (∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))) →
        matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) ≤
          2 * (N : ℝ) ^ (11 / 100 + 9 * τ) ∧
        matrixFisherInfo N (symmOUDensity N t₀ μ₀) ≤
          8 * (N : ℝ) ^ (121 / 100 + 9 * τ) ∧
        (Integrable
            (fun x ↦ sqGradNorm (ouEigDensity N t₀ μ₀) x / ouEigDensity N t₀ μ₀ x)
            (goeEigenvalueMeasure N) ∧
          ∫ x, sqGradNorm (ouEigDensity N t₀ μ₀) x / ouEigDensity N t₀ μ₀ x
              ∂(goeEigenvalueMeasure N) ≤
            8 * (N : ℝ) ^ (121 / 100 + 9 * τ)) ∧
        ((ouCoordMeasure N t₀ μ₀).map
            (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c)
              (isHermitian_realSymOfCoord c))).real (fullRigidEvent N τ)ᶜ ≤
          (N : ℝ) ^ (-(100 : ℝ)) := by
  have hτ6 : τ ≤ 1 / 6 := by linarith
  obtain ⟨N_goe, hN_goe⟩ := goeEigenvalueMeasure_rigidity_sq_integral_le hτ_pos hτ6
  obtain ⟨N_ou, hN_ou⟩ := ouEigDensity_rigidity_and_tail_of_subgaussian
    hc₁ hc₂ hc₃ hCK hτ_pos hτ6 (D := 100) (by norm_num)
  set C_exp : ℝ := (800 : ℝ) ^ 400 * (8 + B₀ ^ 2)
  obtain ⟨N_exp, hN_exp⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (1 : ℝ)) zero_lt_one C_exp
  refine ⟨max 2 (max N_goe (max N_ou N_exp)), fun N hN μ₀ _ hbd hsub_all ↦ ?_⟩
  let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have hN1 : 1 ≤ N := by omega
  have hN_ge2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_goe_le : N_goe ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_ou_le : N_ou ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_exp_le : N_exp ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
  have ht₀_le1 : t₀ ≤ 1 := by
    dsimp only [t₀]
    exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hN_ge1 (by norm_num)).trans (by simp)
  obtain ⟨hQ_goe_int, hQ_goe_le⟩ := hN_goe N hN_goe_le
  set A : ℝ := (N : ℝ) ^ (111 / 100 : ℝ)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hN_pos _
  set α : ℝ := A / (N : ℝ)
  have hα_eq : α = (N : ℝ) ^ (11 / 100 : ℝ) := by
    dsimp only [α, A]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
    congr 1; norm_num
  set B_target : ℝ := A * (N : ℝ) ^ (-(1 : ℝ) + 9 * τ)
  have hB_eq : B_target = (N : ℝ) ^ (11 / 100 + 9 * τ) := by
    dsimp only [B_target, A]
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hB_ge1 : (1 : ℝ) ≤ B_target := by
    rw [hB_eq]; exact Real.one_le_rpow hN_ge1 (by positivity)
  have hode_step : ∀ s ∈ Set.Icc (t₀ / 4) (3 * t₀ / 4),
      α * (matrixEntropy N (symmOUDensity N s μ₀) - B_target) ≤
        (1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N s μ₀) := by
    intro s hs_mem
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_mem.1
    have hs_le : s ≤ t₀ := hs_mem.2.trans (by linarith)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsub_all s hs_pos hs_le
    obtain ⟨_, hQ_f_int, hQ_f_le⟩ := hN_ou N hN_ou_le hs_pos μ₀ hbd h1 h2 h3 h4 h5
    have hlsi := matrixEntropy_le_localized_fisher hN1 hA_pos hs_pos μ₀ hbd hQ_goe_int hQ_f_int
    have hsum_R : matrixEntropy N (symmOUDensity N s μ₀) ≤
        (1 / A) * matrixFisherInfo N (symmOUDensity N s μ₀) + B_target := by
      have hA_nn : 0 ≤ A / 2 := by positivity
      have hR1 := mul_le_mul_of_nonneg_left hQ_f_le hA_nn
      have hR2 := mul_le_mul_of_nonneg_left hQ_goe_le hA_nn
      dsimp only [B_target]
      linarith
    have hmulA : A * (matrixEntropy N (symmOUDensity N s μ₀) - B_target) ≤
        matrixFisherInfo N (symmOUDensity N s μ₀) := by
      have hsub : matrixEntropy N (symmOUDensity N s μ₀) - B_target ≤
          (1 / A) * matrixFisherInfo N (symmOUDensity N s μ₀) := by linarith
      have h := mul_le_mul_of_nonneg_left hsub hA_pos.le
      have hsimp : A * ((1 / A) * matrixFisherInfo N (symmOUDensity N s μ₀)) =
          matrixFisherInfo N (symmOUDensity N s μ₀) := by field_simp [hA_pos.ne']
      linarith
    have hdivN := div_le_div_of_nonneg_right hmulA hN_pos.le
    dsimp only [α]
    calc (A / (N : ℝ)) * (matrixEntropy N (symmOUDensity N s μ₀) - B_target)
        = (A * (matrixEntropy N (symmOUDensity N s μ₀) - B_target)) / (N : ℝ) := by ring
      _ ≤ matrixFisherInfo N (symmOUDensity N s μ₀) / (N : ℝ) := hdivN
      _ = (1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N s μ₀) := by ring
  let φ : ℝ → ℝ := fun s ↦ Real.exp (α * s) *
    (matrixEntropy N (symmOUDensity N s μ₀) - B_target)
  have hφ_deriv : ∀ s ∈ Set.Icc (t₀ / 4) (3 * t₀ / 4),
      HasDerivAt φ (Real.exp (α * s) *
        (α * (matrixEntropy N (symmOUDensity N s μ₀) - B_target) -
          (1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N s μ₀))) s := by
    intro s hs_mem
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_mem.1
    have h1 : HasDerivAt (fun r ↦ α * r) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    have h2 : HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s :=
      (Real.hasDerivAt_exp (α * s)).comp s h1
    have h3 : HasDerivAt (fun r ↦ matrixEntropy N (symmOUDensity N r μ₀) - B_target)
        (-(1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N s μ₀)) s :=
      (hasDerivAt_matrixEntropy_symmOUDensity hN1 hs_pos μ₀ hbd).sub_const B_target
    exact (h2.mul h3).congr_deriv (by ring)
  have hφ_anti := antitoneOn_of_deriv_nonpos (convex_Icc (t₀ / 4) (3 * t₀ / 4))
    (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hmem := interior_subset hs
      rw [(hφ_deriv s hmem).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hode_step s hmem)))
  have hφ_le := hφ_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith : t₀ / 4 ≤ 3 * t₀ / 4)
  dsimp only [φ] at hφ_le
  have hmul_exp := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(α * (3 * t₀ / 4)))).le
  have hH_decay : matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) ≤
      B_target + Real.exp (-(α * (t₀ / 2))) *
        matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) := by
    have hl : Real.exp (-(α * (3 * t₀ / 4))) *
        (Real.exp (α * (3 * t₀ / 4)) *
          (matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) - B_target)) =
        matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) - B_target := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hr : Real.exp (-(α * (3 * t₀ / 4))) *
        (Real.exp (α * (t₀ / 4)) *
          (matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) - B_target)) =
        Real.exp (-(α * (t₀ / 2))) *
          (matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) - B_target) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hl, hr] at hmul_exp
    have hdrop : Real.exp (-(α * (t₀ / 2))) *
        (matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) - B_target) ≤
        Real.exp (-(α * (t₀ / 2))) * matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) := by
      have : 0 ≤ Real.exp (-(α * (t₀ / 2))) * B_target := by positivity
      linarith
    linarith
  have ht4_pos : 0 < t₀ / 4 := by positivity
  have hH_init :
      matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) ≤ (8 + B₀ ^ 2) * (N : ℝ) ^ 3 := by
    have h1 : matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) ≤
        (N : ℝ) ^ 2 * (|Real.log (1 - Real.exp (-(t₀ / 4)))| + B₀ ^ 2) := by
      rw [matrixEntropy_def]
      exact integral_symmOUDensity_mul_log_le hN1 ht4_pos μ₀ hbd
    have hlow : t₀ / 8 ≤ 1 - Real.exp (-(t₀ / 4)) := by
      have h := one_sub_exp_neg_ge_half ht4_pos.le (by linarith)
      linarith
    have hlog_neg : Real.log (1 - Real.exp (-(t₀ / 4))) ≤ 0 :=
      Real.log_nonpos (by linarith [ht₀_pos]) (by linarith [Real.exp_pos (-(t₀ / 4))])
    have habs_log : |Real.log (1 - Real.exp (-(t₀ / 4)))| ≤ 8 * (N : ℝ) := by
      rw [abs_of_nonpos hlog_neg]
      have hl1 : -Real.log (1 - Real.exp (-(t₀ / 4))) ≤ Real.log (8 / t₀) := by
        have h := Real.log_le_log (by positivity : 0 < t₀ / 8) hlow
        have : Real.log (8 / t₀) = -Real.log (t₀ / 8) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have hl2 : Real.log (8 / t₀) ≤ 8 / t₀ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hinv_t : 1 / t₀ ≤ (N : ℝ) := by
        dsimp only [t₀]
        rw [one_div, ← Real.rpow_neg hN_pos.le, neg_neg]
        calc (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      have : 8 / t₀ = 8 * (1 / t₀) := by ring
      linarith
    calc matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀)
        ≤ (N : ℝ) ^ 2 * (8 * (N : ℝ) + B₀ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
      _ ≤ (N : ℝ) ^ 2 * ((8 + B₀ ^ 2) * (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have : B₀ ^ 2 ≤ B₀ ^ 2 * (N : ℝ) := le_mul_of_one_le_right (sq_nonneg B₀) hN_ge1
          linarith
      _ = (8 + B₀ ^ 2) * (N : ℝ) ^ 3 := by ring
  have hexp_term :
      Real.exp (-(α * (t₀ / 2))) * matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀) ≤ 1 := by
    have hu_eq : α * (t₀ / 2) = (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) := by
      rw [hα_eq]
      dsimp only [t₀]
      calc (N : ℝ) ^ (11 / 100 : ℝ) * ((N : ℝ) ^ (-(1 / 10 : ℝ)) / 2)
          = (1 / 2 : ℝ) *
              ((N : ℝ) ^ (11 / 100 : ℝ) * (N : ℝ) ^ (-(1 / 10 : ℝ))) := by ring
        _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have hu_pos : 0 < α * (t₀ / 2) := by rw [hu_eq]; positivity
    have hexp_bd : Real.exp (-(α * (t₀ / 2))) ≤ (800 : ℝ) ^ 400 / (N : ℝ) ^ 4 := by
      have h1 := exp_neg_le_pow_inv hu_pos 400 (by norm_num)
      rw [hu_eq] at h1
      have hpow_N : ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (400 : ℕ) = (N : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
          show (1 / 100 : ℝ) * ((400 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hfrac : ((400 : ℕ) : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) =
          (800 : ℝ) / (N : ℝ) ^ (1 / 100 : ℝ) := by push_cast; ring
      have hsimp :
          (((400 : ℕ) : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ))) ^ (400 : ℕ) =
          (800 : ℝ) ^ (400 : ℕ) / (N : ℝ) ^ (4 : ℕ) := by
        rw [hfrac, div_pow, hpow_N]
      rw [hsimp] at h1
      rw [hu_eq]; exact h1
    have hC_le : C_exp ≤ (N : ℝ) := by
      have h := hN_exp N hN_exp_le
      rwa [Real.rpow_one] at h
    calc Real.exp (-(α * (t₀ / 2))) * matrixEntropy N (symmOUDensity N (t₀ / 4) μ₀)
        ≤ ((800 : ℝ) ^ 400 / (N : ℝ) ^ 4) * ((8 + B₀ ^ 2) * (N : ℝ) ^ 3) :=
          mul_le_mul hexp_bd hH_init
            (matrixEntropy_symmOUDensity_nonneg hN1 ht4_pos μ₀ hbd) (by positivity)
      _ = C_exp / (N : ℝ) := by dsimp only [C_exp]; field_simp [hN_pos.ne']
      _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hC_le hN_pos.le
      _ = 1 := div_self hN_pos.ne'
  have hH_final : matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) ≤
      2 * (N : ℝ) ^ (11 / 100 + 9 * τ) := by
    rw [← hB_eq]; linarith [hH_decay, hexp_term, hB_ge1]
  have hI_final : matrixFisherInfo N (symmOUDensity N t₀ μ₀) ≤
      8 * (N : ℝ) ^ (121 / 100 + 9 * τ) := by
    have h1 := matrixFisherInfo_symmOUDensity_le_div hN1 (t₀ := 3 * t₀ / 4) (t := t₀)
      (by positivity) (by linarith) μ₀ hbd
    have hdt : t₀ - 3 * t₀ / 4 = t₀ / 4 := by ring
    rw [hdt] at h1
    have hcoef : (N : ℝ) / (t₀ / 4) = 4 * (N : ℝ) ^ (11 / 10 : ℝ) := by
      dsimp only [t₀]
      calc (N : ℝ) / ((N : ℝ) ^ (-(1 / 10 : ℝ)) / 4)
          = 4 * ((N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹) := by
            rw [Real.rpow_one]; ring
        _ = 4 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by
            rw [← Real.rpow_neg hN_pos.le, neg_neg]
        _ = 4 * (N : ℝ) ^ (11 / 10 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    rw [hcoef] at h1
    calc matrixFisherInfo N (symmOUDensity N t₀ μ₀)
        ≤ (4 * (N : ℝ) ^ (11 / 10 : ℝ)) *
            matrixEntropy N (symmOUDensity N (3 * t₀ / 4) μ₀) := h1
      _ ≤ (4 * (N : ℝ) ^ (11 / 10 : ℝ)) * (2 * (N : ℝ) ^ (11 / 100 + 9 * τ)) :=
          mul_le_mul_of_nonneg_left hH_final (by positivity)
      _ = 8 * ((N : ℝ) ^ (11 / 10 : ℝ) * (N : ℝ) ^ (11 / 100 + 9 * τ)) := by ring
      _ = 8 * (N : ℝ) ^ (121 / 100 + 9 * τ) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  obtain ⟨hfish_int, hfish_le⟩ :=
    integral_sqGradNorm_div_ouEigDensity_le hN1 ht₀_pos μ₀ hbd
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := hsub_all t₀ ht₀_pos le_rfl
  obtain ⟨htail, _, _⟩ := hN_ou N hN_ou_le ht₀_pos μ₀ hbd ht1 ht2 ht3 ht4 ht5
  exact ⟨hH_final, hI_final, ⟨hfish_int, hfish_le.trans hI_final⟩, htail⟩

end ProbabilityTheory
