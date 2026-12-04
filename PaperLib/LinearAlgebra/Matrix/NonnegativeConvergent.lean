/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix
import PaperLib.LinearAlgebra.Matrix.SmallGain
import PaperLib.LinearAlgebra.Matrix.Substochastic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Nonnegative Matrices Convergent to Zero

This module develops the theory of real square matrices convergent to zero
(`PaperLib.Matrix.IsConvergentToZero`), defined by the strict spectral-radius bound
`spectralRadius ℂ (M.map Complex.ofReal) < 1`, together with the four-way characterization for
entrywise nonnegative matrices, all proved unconditionally under standard Lean axioms:

1. `M` is convergent to zero (`spectralRadius ℂ (M.map Complex.ofReal) < 1`);
2. the matrix powers `M ^ k` converge to `0` as `k → ∞`;
3. `1 - M` is invertible and the Neumann series `∑' k, M ^ k` converges to `(1 - M)⁻¹`;
4. `1 - M` is invertible and `(1 - M)⁻¹` is entrywise nonnegative.

We also establish closure under transposition and entrywise nonnegative domination, the Neumann
lower bound `1 + M ≤ (1 - M)⁻¹`, and non-degenerate `2 × 2` concrete examples separating
convergent and non-convergent nonnegative matrices.

## Main definitions

* `PaperLib.Matrix.IsConvergentToZero`: predicate `spectralRadius ℂ (M.map Complex.ofReal) < 1`
  for a real square matrix `M : Matrix n n ℝ`.

## Main results

* `PaperLib.Matrix.isConvergentToZero_def`, `PaperLib.Matrix.isConvergentToZero_iff`:
  definitional and equivalence characterizations of `PaperLib.Matrix.IsConvergentToZero`.
* `PaperLib.Matrix.isConvergentToZero_zero`, `PaperLib.Matrix.IsConvergentToZero.transpose`,
  `PaperLib.Matrix.isConvergentToZero_transpose_iff`,
  `PaperLib.Matrix.isConvergentToZero_of_entrywise_le_of_nonneg`: zero matrix, transposition
  invariance, and entrywise nonnegative domination.
* `PaperLib.Matrix.isConvergentToZero_of_tendsto_pow`,
  `PaperLib.Matrix.IsConvergentToZero.tendsto_pow`,
  `PaperLib.Matrix.isConvergentToZero_iff_tendsto_pow`,
  `PaperLib.Matrix.IsConvergentToZero.tendsto_mulVec_pow`: equivalence with `M ^ k → 0` and
  vector orbit decay `M ^ k *ᵥ v → 0`.
* `PaperLib.Matrix.IsConvergentToZero.isUnit_one_sub`,
  `PaperLib.Matrix.IsConvergentToZero.hasSum_pow_inv_one_sub`,
  `PaperLib.Matrix.IsConvergentToZero.inv_one_sub_eq_tsum`,
  `PaperLib.Matrix.IsConvergentToZero.inv_one_sub_nonneg`,
  `PaperLib.Matrix.IsConvergentToZero.inv_one_sub_ge_one_add`: invertibility of `1 - M`, Neumann
  series convergence, nonnegativity of `(1 - M)⁻¹`, and the lower bound `1 + M ≤ (1 - M)⁻¹`.
* `PaperLib.Matrix.isConvergentToZero_of_inv_one_sub_nonneg`,
  `PaperLib.Matrix.isConvergentToZero_iff_isUnit_and_inv_nonneg_of_nonneg`,
  `PaperLib.Matrix.isConvergentToZero_tfae_of_nonneg`: Perron–Frobenius converse and Varga's
  four-way `TFAE` characterization for entrywise nonnegative matrices.
* `PaperLib.Matrix.exists_isConvergentToZero_fin_two`,
  `PaperLib.Matrix.not_isConvergentToZero_one_fin_two`: concrete `2 × 2` separation witnesses.

## References

* R. S. Varga, *Matrix Iterative Analysis*, 2nd ed., Springer Series in Computational
  Mathematics, vol. 27, Springer, 2000, doi:10.1007/978-3-642-05156-2, ISBN 978-3-642-05154-8.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Society for
  Industrial and Applied Mathematics, 1994, doi:10.1137/1.9781611971262, ISBN 978-0-89871-321-3.

## Tags

nonnegative matrix, convergent matrix, spectral radius, Neumann series, Perron-Frobenius
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Definition and Perron-root bridge -/

section Definition

variable {n : Type*} [Fintype n]

/-- A real square matrix `M` is *convergent to zero* when the spectral radius of its
complexification `M.map Complex.ofReal` is strictly less than `1`. -/
@[expose]
noncomputable def IsConvergentToZero (M : Matrix n n ℝ) : Prop :=
  spectralRadius ℂ (M.map (↑) : Matrix n n ℂ) < 1

/-- Definitional characterization of `PaperLib.Matrix.IsConvergentToZero`. -/
lemma isConvergentToZero_def (M : Matrix n n ℝ) :
    IsConvergentToZero M ↔ spectralRadius ℂ (M.map (↑) : Matrix n n ℂ) < 1 :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsConvergentToZero`. -/
lemma isConvergentToZero_iff {M : Matrix n n ℝ} :
    IsConvergentToZero M ↔ spectralRadius ℂ (M.map (↑) : Matrix n n ℂ) < 1 :=
  Iff.rfl

private lemma isConvergentToZero_iff_perronRoot_lt_one (M : Matrix n n ℝ) :
    IsConvergentToZero M ↔ M.perronRoot < 1 := by
  rw [isConvergentToZero_iff, ← spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

/-- The zero matrix is convergent to zero. -/
@[simp]
theorem isConvergentToZero_zero : IsConvergentToZero (0 : Matrix n n ℝ) := by
  classical
  rw [isConvergentToZero_iff_perronRoot_lt_one]
  let _ : NormedRing (Matrix n n ℂ) := _root_.Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, _root_.Matrix.map_zero _ Complex.ofReal_zero,
    gelfandRadius_zero]
  exact zero_lt_one

/-- Transposition preserves convergence to zero. -/
theorem IsConvergentToZero.transpose {M : Matrix n n ℝ} (hM : IsConvergentToZero M) :
    IsConvergentToZero Mᵀ := by
  rw [isConvergentToZero_iff_perronRoot_lt_one, perronRoot_transpose]
  exact (isConvergentToZero_iff_perronRoot_lt_one M).mp hM

/-- A real square matrix `M` is convergent to zero if and only if `Mᵀ` is convergent to zero. -/
@[simp]
theorem isConvergentToZero_transpose_iff {M : Matrix n n ℝ} :
    IsConvergentToZero Mᵀ ↔ IsConvergentToZero M :=
  ⟨fun h ↦ by simpa using h.transpose, IsConvergentToZero.transpose⟩

/-- **Entrywise nonnegative comparison**: if `0 ≤ A ≤ B` entrywise and `B` is convergent to zero,
then `A` is convergent to zero. -/
theorem isConvergentToZero_of_entrywise_le_of_nonneg {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (hB : IsConvergentToZero B) :
    IsConvergentToZero A := by
  rw [isConvergentToZero_iff_perronRoot_lt_one] at hB ⊢
  exact (perronRoot_le_of_entrywise_le hA hAB).trans_lt hB

end Definition

/-! ### 2. Power convergence, Neumann series, and nonnegative TFAE -/

section PowersAndTFAE

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}

private lemma linfty_opNorm_map_ofReal_le (A : Matrix n n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ i : n, ∑ j, |A i j| ≤ c) :
    let _ : NormedRing (Matrix n n ℂ) := _root_.Matrix.linftyOpNormedRing
    ‖(A.map (↑) : Matrix n n ℂ)‖ ≤ c := by
  intro _
  rw [linfty_opNorm_def]
  have hsup :
      (Finset.univ.sup fun i ↦ ∑ j, ‖(A.map (↑) : Matrix n n ℂ) i j‖₊) ≤ c.toNNReal := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hc]
    calc ∑ j : n, ‖(A.map (↑) : Matrix n n ℂ) i j‖
        = ∑ j : n, |A i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ c := hrow i
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ hc)

/-- If the matrix powers `M ^ k` converge to `0` as `k → ∞`, then `M` is convergent to zero. -/
theorem isConvergentToZero_of_tendsto_pow
    (htend : Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0)) :
    IsConvergentToZero M := by
  rw [isConvergentToZero_iff_perronRoot_lt_one]
  let _ : NormedRing (Matrix n n ℂ) := _root_.Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := _root_.Matrix.linftyOpNormedAlgebra
  let ε : ℝ := ((Fintype.card n : ℝ) + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hentry : ∀ p : n × n, ∀ᶠ k : ℕ in Filter.atTop, |(M ^ k) p.1 p.2| < ε := by
    intro p
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (M ^ k) p.1 p.2) Filter.atTop (nhds 0) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend p.1) p.2)
    simpa [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hlim ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hentry)
  have hN1 : ‖(M.map (↑) : Matrix n n ℂ) ^ (N + 1)‖ < 1 := by
    have hbound : (Fintype.card n : ℝ) * ε < 1 := by
      dsimp [ε]
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    refine lt_of_le_of_lt ?_ hbound
    have hmap_pow :
        (M.map (↑) : Matrix n n ℂ) ^ (N + 1) = ((M ^ (N + 1)).map (↑) : Matrix n n ℂ) :=
      (_root_.Matrix.map_pow M Complex.ofRealHom (N + 1)).symm
    rw [hmap_pow]
    refine linfty_opNorm_map_ofReal_le (M ^ (N + 1)) (by positivity) fun i ↦ ?_
    calc ∑ j : n, |(M ^ (N + 1)) i j|
        ≤ ∑ _j : n, ε :=
          Finset.sum_le_sum fun j _ ↦ (hN (N + 1) (Nat.le_succ N) (i, j)).le
      _ = (Fintype.card n : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [perronRoot_eq_gelfandRadius]
  calc gelfandRadius (M.map (↑) : Matrix n n ℂ)
      ≤ ‖(M.map (↑) : Matrix n n ℂ) ^ (N + 1)‖ ^ ((N + 1 : ℕ) : ℝ)⁻¹ :=
        gelfandRadius_le_norm_pow (M.map (↑) : Matrix n n ℂ) (Nat.succ_ne_zero N)
    _ < 1 :=
        Real.rpow_lt_one (norm_nonneg _) hN1 (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N)))

/-- If `M` is convergent to zero, then its powers `M ^ k` converge to `0` as `k → ∞`. -/
theorem IsConvergentToZero.tendsto_pow (hM : IsConvergentToZero M) :
    Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_zero_of_perronRoot_lt_one ((isConvergentToZero_iff_perronRoot_lt_one M).mp hM)

/-- A real square matrix is convergent to zero if and only if its powers converge to `0`. -/
theorem isConvergentToZero_iff_tendsto_pow :
    IsConvergentToZero M ↔ Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) :=
  ⟨IsConvergentToZero.tendsto_pow, isConvergentToZero_of_tendsto_pow⟩

/-- If `M` is convergent to zero, then `(M ^ k) *ᵥ v → 0` as `k → ∞` for every vector `v`. -/
theorem IsConvergentToZero.tendsto_mulVec_pow (hM : IsConvergentToZero M) (v : n → ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ (M ^ k) *ᵥ v) Filter.atTop (nhds 0) := by
  simpa only [Function.comp_def, id_eq, zero_mulVec] using
    (Continuous.matrix_mulVec continuous_id (continuous_const (y := v))).continuousAt.tendsto.comp
      hM.tendsto_pow

/-- If `M` is convergent to zero, then `1 - M` is invertible. -/
theorem IsConvergentToZero.isUnit_one_sub (hM : IsConvergentToZero M) :
    IsUnit (1 - M) :=
  isUnit_one_sub_of_perronRoot_lt_one ((isConvergentToZero_iff_perronRoot_lt_one M).mp hM)

/-- If `M` is convergent to zero, then the Neumann series `∑' k, M ^ k` converges to
`(1 - M)⁻¹`. -/
theorem IsConvergentToZero.hasSum_pow_inv_one_sub (hM : IsConvergentToZero M) :
    HasSum (fun k : ℕ ↦ M ^ k) (1 - M)⁻¹ :=
  hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    ((isConvergentToZero_iff_perronRoot_lt_one M).mp hM)

/-- If `M` is convergent to zero, then `(1 - M)⁻¹ = ∑' k, M ^ k`. -/
theorem IsConvergentToZero.inv_one_sub_eq_tsum (hM : IsConvergentToZero M) :
    (1 - M)⁻¹ = ∑' k : ℕ, M ^ k :=
  hM.hasSum_pow_inv_one_sub.tsum_eq.symm

/-- If `M` is entrywise nonnegative and convergent to zero, then `(1 - M)⁻¹` is entrywise
nonnegative. -/
theorem IsConvergentToZero.inv_one_sub_nonneg (hM : IsConvergentToZero M)
    (hnn : ∀ i j, 0 ≤ M i j) : ∀ i j, 0 ≤ (1 - M)⁻¹ i j :=
  inv_one_sub_nonneg_of_perronRoot_lt_one hnn
    ((isConvergentToZero_iff_perronRoot_lt_one M).mp hM)

/-- For an entrywise nonnegative matrix `M` convergent to zero, `(1 - M)⁻¹` dominates `1 + M`
entrywise. -/
theorem IsConvergentToZero.inv_one_sub_ge_one_add (hM : IsConvergentToZero M)
    (hnn : ∀ i j, 0 ≤ M i j) : ∀ i j, (1 + M) i j ≤ (1 - M)⁻¹ i j := by
  intro i j
  have hsum : HasSum (fun k : ℕ ↦ (M ^ k) i j) ((1 - M)⁻¹ i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp hM.hasSum_pow_inv_one_sub i) j
  have hle := hsum.summable.sum_le_tsum (Finset.range 2) fun k _ ↦ pow_apply_nonneg hnn k i j
  rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle
  simpa [pow_zero, pow_one] using hle

/-- If `M` is entrywise nonnegative, `1 - M` is invertible, and `(1 - M)⁻¹` is entrywise
nonnegative, then `M` is convergent to zero. -/
theorem isConvergentToZero_of_inv_one_sub_nonneg (hnn : ∀ i j, 0 ≤ M i j)
    (hunit : IsUnit (1 - M)) (hinv : ∀ i j, 0 ≤ (1 - M)⁻¹ i j) :
    IsConvergentToZero M := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [isConvergentToZero_iff_perronRoot_lt_one, perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  · obtain ⟨r, _, hspec, v, hv0, hvne, hMv⟩ := exists_mulVec_eq_smul_of_nonneg hnn
    have hsub_v : (1 - M) *ᵥ v = (1 - r) • v := by
      rw [sub_mulVec, one_mulVec, hMv, sub_smul, one_smul]
    have hmul_one : (1 - M)⁻¹ * (1 - M) = 1 :=
      nonsing_inv_mul (1 - M) ((isUnit_iff_isUnit_det _).mp hunit)
    have hv_eq : v = (1 - r) • ((1 - M)⁻¹ *ᵥ v) := by
      calc v = 1 *ᵥ v := (one_mulVec v).symm
        _ = ((1 - M)⁻¹ * (1 - M)) *ᵥ v := by rw [hmul_one]
        _ = (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ v) := (mulVec_mulVec _ _ _).symm
        _ = (1 - M)⁻¹ *ᵥ ((1 - r) • v) := by rw [hsub_v]
        _ = (1 - r) • ((1 - M)⁻¹ *ᵥ v) := mulVec_smul _ _ _
    have hex : ∃ i₀ : n, 0 < v i₀ := by
      by_contra hall
      push Not at hall
      exact hvne (funext fun i ↦ le_antisymm (hall i) (hv0 i))
    obtain ⟨i₀, hi₀⟩ := hex
    have hnonneg_mulVec : 0 ≤ ((1 - M)⁻¹ *ᵥ v) i₀ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv i₀ j) (hv0 j)
    have hprod : 0 < (1 - r) * ((1 - M)⁻¹ *ᵥ v) i₀ := by
      have hi_eq := congrFun hv_eq i₀
      simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
      linarith
    have hr_lt : r < 1 := by
      have hpos : 0 < 1 - r := pos_of_mul_pos_left hprod hnonneg_mulVec
      linarith
    rw [isConvergentToZero_iff, hspec, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt

/-- An entrywise nonnegative matrix `M` is convergent to zero if and only if `1 - M` is a unit
with entrywise nonnegative inverse `(1 - M)⁻¹`. -/
theorem isConvergentToZero_iff_isUnit_and_inv_nonneg_of_nonneg (hnn : ∀ i j, 0 ≤ M i j) :
    IsConvergentToZero M ↔ IsUnit (1 - M) ∧ ∀ i j, 0 ≤ (1 - M)⁻¹ i j :=
  ⟨fun hM ↦ ⟨hM.isUnit_one_sub, hM.inv_one_sub_nonneg hnn⟩,
    fun ⟨hunit, hinv⟩ ↦ isConvergentToZero_of_inv_one_sub_nonneg hnn hunit hinv⟩

/-- **Characterizations of nonnegative matrices convergent to zero**: for an entrywise nonnegative
real square matrix `M`, the following four conditions are equivalent:
1. `M` is convergent to zero (`spectralRadius ℂ (M.map Complex.ofReal) < 1`);
2. `M ^ k → 0` as `k → ∞`;
3. `1 - M` is invertible and the Neumann series `∑' k, M ^ k` converges to `(1 - M)⁻¹`;
4. `1 - M` is invertible and `(1 - M)⁻¹` is entrywise nonnegative. -/
theorem isConvergentToZero_tfae_of_nonneg (hnn : ∀ i j, 0 ≤ M i j) :
    List.TFAE
      [ IsConvergentToZero M,
        Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0),
        IsUnit (1 - M) ∧ HasSum (fun k : ℕ ↦ M ^ k) (1 - M)⁻¹,
        IsUnit (1 - M) ∧ ∀ i j, 0 ≤ (1 - M)⁻¹ i j ] := by
  tfae_have 1 → 2 := IsConvergentToZero.tendsto_pow
  tfae_have 2 → 1 := isConvergentToZero_of_tendsto_pow
  tfae_have 1 → 3 := fun hM ↦ ⟨hM.isUnit_one_sub, hM.hasSum_pow_inv_one_sub⟩
  tfae_have 3 → 4 := by
    rintro ⟨hunit, hsum⟩
    refine ⟨hunit, fun i j ↦ ?_⟩
    rw [← (Pi.hasSum.mp (Pi.hasSum.mp hsum i) j).tsum_eq]
    exact tsum_nonneg fun k ↦ pow_apply_nonneg hnn k i j
  tfae_have 4 → 1 := by
    rintro ⟨hunit, hinv⟩
    exact isConvergentToZero_of_inv_one_sub_nonneg hnn hunit hinv
  tfae_finish

end PowersAndTFAE

/-! ### 3. Non-degenerate `2 × 2` concrete examples -/

section Examples

/-- There exists a nonzero entrywise nonnegative `2 × 2` matrix convergent to zero. -/
theorem exists_isConvergentToZero_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ M i j) ∧ IsConvergentToZero M ∧ M ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := of ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  refine ⟨M, fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [M]
  · rw [isConvergentToZero_iff_perronRoot_lt_one]
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := _root_.Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := _root_.Matrix.linftyOpNormedAlgebra
    rw [perronRoot_eq_gelfandRadius]
    have hnorm : ‖(M.map (↑) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 2 := by
      refine linfty_opNorm_map_ofReal_le M (by norm_num) fun i ↦ ?_
      fin_cases i <;>
        · simp only [Fin.sum_univ_two, M, of_apply]
          norm_num
    exact (gelfandRadius_le_norm _).trans_lt (hnorm.trans_lt (by norm_num))
  · intro h0
    have h00 : M 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [M] at h00

/-- The `2 × 2` identity matrix is not convergent to zero. -/
theorem not_isConvergentToZero_one_fin_two :
    ¬ IsConvergentToZero (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h1
  have hu := h1.isUnit_one_sub
  rw [sub_self] at hu
  exact not_isUnit_zero hu

end Examples

end PaperLib.Matrix
