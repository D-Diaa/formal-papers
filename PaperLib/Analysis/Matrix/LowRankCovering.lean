/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.RankRIP
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Frobenius Covering Numbers for Bounded Low-Rank Matrix Balls

Volumetric covering-number upper bounds for the set of real matrices of bounded rank and bounded
Frobenius norm (`Matrix.lowRankFrobeniusBall`), following the SVD-factorization net construction of
Candès and Plan (2011).

## Main declarations

- `Matrix.lowRankFrobeniusBall` (`lowRankFrobeniusBall_def`, `mem_lowRankFrobeniusBall`,
  `lowRankFrobeniusBall_zero_radius`, `lowRankFrobeniusBall_zero_rank`): set of `m × n` real
  matrices of rank at most `r` and Frobenius norm at most `ρ`.
- `Matrix.exists_finset_isCover_Icc`: deterministic explicit `ε`-net for a compact real interval
  `Set.Icc a b` of size at most `⌊(b - a) / (2 * ε)⌋₊ + 1`.
- `Matrix.exists_finset_isCover_lowRankUnitFrobeniusBall`,
  `Matrix.coveringNumber_lowRankUnitFrobeniusBall_le`: Candès–Plan `(7 / ε) ^ (r * (m + n + 1))`
  Frobenius covering bound on the rank-`≤ r` unit Frobenius ball for `0 < ε ≤ 1`.
- `Matrix.exists_finset_isCover_lowRankFrobeniusBall_of_split`,
  `Matrix.exists_finset_isCover_lowRankFrobeniusBall`,
  `Matrix.coveringNumber_lowRankFrobeniusBall_le`: parameterized and
  `(10 * ρ / ε) ^ (r * (m + n + 1) + 1)` Frobenius covering bounds on `lowRankFrobeniusBall`
  for `0 < ε ≤ ρ`.
- Concrete witnesses: `Matrix.exists_lowRankFrobeniusBall_fin_two`.
-/

public section

open Metric Set
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Bounded Low-Rank Matrix Balls -/

section Defs

/-- Set of real `m × n` matrices with rank at most `r` and Frobenius norm at most `ρ`. -/
@[expose]
def lowRankFrobeniusBall (m n : Type*) [Fintype m] [Fintype n] (r : ℕ) (ρ : ℝ) :
    Set (Matrix m n ℝ) :=
  {M : Matrix m n ℝ | M.rank ≤ r ∧ ‖M‖ ≤ ρ}

/-- Definitional expansion of `Matrix.lowRankFrobeniusBall`. -/
theorem lowRankFrobeniusBall_def (m n : Type*) [Fintype m] [Fintype n] (r : ℕ) (ρ : ℝ) :
    lowRankFrobeniusBall m n r ρ = {M : Matrix m n ℝ | M.rank ≤ r ∧ ‖M‖ ≤ ρ} := rfl

@[simp, grind =]
theorem mem_lowRankFrobeniusBall {m n : Type*} [Fintype m] [Fintype n] {r : ℕ} {ρ : ℝ}
    {M : Matrix m n ℝ} :
    M ∈ lowRankFrobeniusBall m n r ρ ↔ M.rank ≤ r ∧ ‖M‖ ≤ ρ := Iff.rfl

/-- Scaling a matrix in the unit rank-`≤ r` Frobenius ball by `t ∈ [0, ρ]` lands in
`lowRankFrobeniusBall m n r ρ`. -/
theorem smul_mem_lowRankFrobeniusBall {m n : Type*} [Fintype m] [Fintype n] {r : ℕ} {ρ t : ℝ}
    (ht0 : 0 ≤ t) (htρ : t ≤ ρ) {M : Matrix m n ℝ} (hM : M ∈ lowRankFrobeniusBall m n r 1) :
    t • M ∈ lowRankFrobeniusBall m n r ρ := by
  refine ⟨?_, ?_⟩
  · by_cases ht : t = 0
    · simp [ht]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ht)]
      exact hM.1
  · rw [norm_smul, Real.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_right ht0 hM.2).trans htρ

/-- For `ρ = 0`, the rank-`≤ r` Frobenius ball collapses to `{0}`. -/
@[simp]
theorem lowRankFrobeniusBall_zero_radius (m n : Type*) [Fintype m] [Fintype n] (r : ℕ) :
    lowRankFrobeniusBall m n r 0 = {0} := by
  ext M
  simp only [mem_lowRankFrobeniusBall, mem_singleton_iff]
  constructor
  · rintro ⟨_, hM⟩
    exact norm_le_zero_iff.mp hM
  · rintro rfl
    simp

/-- For `r = 0` and `0 ≤ ρ`, the rank-`≤ 0` Frobenius ball collapses to `{0}`. -/
@[simp]
theorem lowRankFrobeniusBall_zero_rank (m n : Type*) [Fintype m] [Fintype n] {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    lowRankFrobeniusBall m n 0 ρ = {0} := by
  ext M
  simp only [mem_lowRankFrobeniusBall, Nat.le_zero, mem_singleton_iff]
  constructor
  · rintro ⟨hr, _⟩
    classical
    rw [Matrix.rank, Submodule.finrank_eq_zero] at hr
    have hmv : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp hr
    ext i j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using
      congrFun (LinearMap.congr_fun hmv (Pi.single j 1)) i
  · rintro rfl
    simp [hρ]

end Defs

/-! ### 2. Deterministic Interval Covering Net -/

/-- Explicit midpoint covering net for a closed real interval `Set.Icc a b` of size at most
`⌊(b - a) / (2 * ε)⌋₊ + 1`. -/
theorem exists_finset_isCover_Icc (a b : ℝ) (hab : a ≤ b) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ N : Finset ℝ, (N : Set ℝ) ⊆ Set.Icc a b ∧ IsCover ε (Set.Icc a b) N ∧
      (N.card : ℝ) ≤ (b - a) / (2 * (ε : ℝ)) + 1 := by
  classical
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  let K : ℕ := Nat.floor ((b - a) / (2 * (ε : ℝ))) + 1
  let f : Fin K → ℝ := fun k ↦ min b (a + (2 * (k : ℝ) + 1) * ε)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.coe_image, Set.mem_image] at hy
    rcases hy with ⟨k, _, rfl⟩
    refine ⟨le_min hab ?_, min_le_left _ _⟩
    have : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * ε := by positivity
    linarith
  · intro y hy
    have hq_nn : 0 ≤ (y - a) / (2 * (ε : ℝ)) := div_nonneg (sub_nonneg.mpr hy.1) (by positivity)
    let j : ℕ := Nat.floor ((y - a) / (2 * (ε : ℝ)))
    have hj_le : j ≤ Nat.floor ((b - a) / (2 * (ε : ℝ))) :=
      Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 a) (by positivity))
    have hjK : j < K := Nat.lt_succ_of_le hj_le
    let jf : Fin K := ⟨j, hjK⟩
    refine ⟨f jf, Finset.mem_image_of_mem f (Finset.mem_univ jf), ?_⟩
    have hj_lo : (j : ℝ) ≤ (y - a) / (2 * (ε : ℝ)) := Nat.floor_le hq_nn
    have hj_hi : (y - a) / (2 * (ε : ℝ)) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy_lo : a + 2 * (j : ℝ) * ε ≤ y := by
      have h1 : (j : ℝ) * (2 * (ε : ℝ)) ≤ y - a := (le_div_iff₀ (by positivity)).mp hj_lo
      linarith
    have hy_hi : y ≤ a + 2 * ((j : ℝ) + 1) * ε := by
      have h1 : y - a < ((j : ℝ) + 1) * (2 * (ε : ℝ)) := (div_lt_iff₀ (by positivity)).mp hj_hi
      linarith
    have hmid : |y - (a + (2 * (j : ℝ) + 1) * ε)| ≤ ε := by
      rw [abs_le]; constructor <;> linarith
    change edist y (min b (a + (2 * (j : ℝ) + 1) * ε)) ≤ ε
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_coe]
    refine (abs_le.mpr ?_)
    rcases le_total b (a + (2 * (j : ℝ) + 1) * ε) with hb | hb
    · rw [min_eq_left hb]
      have hby : 0 ≤ b - y := sub_nonneg.mpr hy.2
      have hpy : b - y ≤ (a + (2 * (j : ℝ) + 1) * ε) - y := sub_le_sub_right hb y
      have hlim := (abs_le.mp hmid).2
      constructor <;> linarith
    · rw [min_eq_right hb]
      exact abs_le.mp hmid
  · have hcard : (Finset.univ.image f).card ≤ K :=
      Finset.card_image_le.trans_eq (Finset.card_fin K)
    have hK_le : (K : ℝ) ≤ (b - a) / (2 * (ε : ℝ)) + 1 := by
      dsimp [K]
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) (mul_pos two_pos hεpos).le)) le_rfl
    exact (Nat.cast_le.mpr hcard).trans hK_le

/-! ### 3. Candès–Plan Low-Rank Unit-Ball Net -/

section Helpers

private abbrev ColL2Inf (m r : ℕ) := PiLp ⊤ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin m))

private lemma colL2Inf_finrank (m r : ℕ) :
    Module.finrank ℝ (ColL2Inf m r) = r * m := by
  let e : ColL2Inf m r ≃ₗ[ℝ] (Fin r → EuclideanSpace ℝ (Fin m)) :=
    (WithLp.linearEquiv ⊤ ℝ (Fin r → EuclideanSpace ℝ (Fin m)))
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
    finrank_euclideanSpace_fin, smul_eq_mul]

private noncomputable def colL2InfToMatrix {m r : ℕ} (u : ColL2Inf m r) :
    Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i k ↦ (u k).ofLp i

private noncomputable def matrixToColL2Inf {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    ColL2Inf m r :=
  WithLp.toLp ⊤ fun k ↦ WithLp.toLp 2 fun i ↦ U i k

private lemma norm_colL2Inf_col_le {m r : ℕ} (u : ColL2Inf m r) (k : Fin r) :
    ‖u k‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u k

private lemma norm_colL2Inf_le_one_of_orthonormal {m r : ℕ} {u : ColL2Inf m r}
    (hu : (colL2InfToMatrix u)ᵀ * colL2InfToMatrix u = 1) : ‖u‖ ≤ 1 := by
  rw [PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin r) with hr | _
  · simp
  · refine ciSup_le fun k ↦ ?_
    have hsq : ‖u k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hdiag := congrFun (congrFun hu k) k
      simpa [colL2InfToMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq]
        using hdiag
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (le_of_eq hsq)

private lemma frobenius_norm_mul_diag_le {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (s : EuclideanSpace ℝ (Fin r)) :
    ‖U * Matrix.diagonal s.ofLp‖ ≤ ‖matrixToColL2Inf U‖ * ‖s‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hswap : (∑ i : Fin m, ∑ j : Fin r,
      (U * Matrix.diagonal s.ofLp) i j * (U * Matrix.diagonal s.ofLp) i j) =
      ∑ k : Fin r, s.ofLp k ^ 2 * ∑ i : Fin m, U i k ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_diagonal]; ring
  rw [hswap]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol : ∑ i : Fin m, U i k ^ 2 ≤ ‖matrixToColL2Inf U‖ ^ 2 := by
    have hk := norm_colL2Inf_col_le (matrixToColL2Inf U) k
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hk 2
    rwa [EuclideanSpace.real_norm_sq_eq] at hsq
  calc s.ofLp k ^ 2 * ∑ i : Fin m, U i k ^ 2
      ≤ s.ofLp k ^ 2 * ‖matrixToColL2Inf U‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hcol (sq_nonneg _)
    _ = ‖matrixToColL2Inf U‖ ^ 2 * s.ofLp k ^ 2 := mul_comm _ _

private lemma frobenius_norm_diag_eq {r : ℕ} (s : EuclideanSpace ℝ (Fin r)) :
    ‖(Matrix.diagonal s.ofLp : Matrix (Fin r) (Fin r) ℝ)‖ = ‖s‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diagonal_apply]
  have : (∑ j : Fin r, (if i = j then s.ofLp i else 0) * if i = j then s.ofLp i else 0) =
      s.ofLp i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact this

private lemma matrix_mul_diagonal_mul_transpose_apply {p q t : ℕ}
    (X : Matrix (Fin p) (Fin q) ℝ) (d : Fin q → ℝ) (Y : Matrix (Fin t) (Fin q) ℝ)
    (a : Fin p) (b : Fin t) :
    (X * Matrix.diagonal d * Yᵀ) a b = ∑ k : Fin q, X a k * d k * Y b k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma exists_svd_trunc_factor {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank ≤ r) (hA : ‖A‖ ≤ 1) :
    ∃ (U : Matrix (Fin m) (Fin (min r (min m n))) ℝ)
      (s : EuclideanSpace ℝ (Fin (min r (min m n))))
      (V : Matrix (Fin n) (Fin (min r (min m n))) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ ‖s‖ ≤ 1 ∧ A = U * Matrix.diagonal s.ofLp * Vᵀ := by
  let r' := min r (min m n)
  let D := Matrix.canonicalThinSVD A
  have hD : D.IsOrderedThinSVD A := Matrix.isOrderedThinSVD_canonicalThinSVD A
  let inc : Fin r' → Fin (min m n) := Fin.castLE (min_le_right r (min m n))
  let U : Matrix (Fin m) (Fin r') ℝ := D.U.submatrix id inc
  let V : Matrix (Fin n) (Fin r') ℝ := D.V.submatrix id inc
  let s : EuclideanSpace ℝ (Fin r') := WithLp.toLp 2 (D.s ∘ inc)
  have hU : Uᵀ * U = 1 := by
    ext k₁ k₂
    have hdot := hD.1.dotProduct_col_U (inc k₁) (inc k₂)
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply,
      Fin.ext_iff, inc] using hdot
  have hV : Vᵀ * V = 1 := by
    ext k₁ k₂
    have hdot := hD.1.dotProduct_col_V (inc k₁) (inc k₂)
    simpa [V, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply,
      Fin.ext_iff, inc] using hdot
  have hzero : ∀ k : Fin (min m n), r' ≤ (k : ℕ) → D.s k = 0 := by
    intro k hk
    have hnot : ¬ 0 < D.s k := by
      rw [hD.singularValues_pos_iff_lt_rank k]
      intro hlt
      have hk1 : (k : ℕ) < min m n := k.isLt
      have hk2 : (k : ℕ) < r := hlt.trans_le hr
      exact not_lt_of_ge hk (lt_min hk2 hk1)
    exact le_antisymm (not_lt.mp hnot) (hD.1.2.2.1 k)
  have hs_norm : ‖s‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum_le : ∑ k : Fin r', (s.ofLp k) ^ 2 ≤ ∑ k : Fin (min m n), (D.s k) ^ 2 := by
      have h1 : (∑ k : Fin r', (D.s (inc k)) ^ 2) =
          ∑ j ∈ Finset.univ.map ⟨inc, Fin.castLE_injective _⟩, (D.s j) ^ 2 := by
        rw [Finset.sum_map]; rfl
      refine h1.symm ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ sq_nonneg _)
    have hsum_eq : ∑ k : Fin (min m n), (D.s k) ^ 2 = ‖A‖ ^ 2 := by
      rw [hD.1.sum_sq_eq_sum_sq_entries, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact hsum_le.trans (hsum_eq.trans_le (sq_le_one_iff₀ (norm_nonneg _) |>.mpr hA))
  have hA_eq : A = U * Matrix.diagonal s.ofLp * Vᵀ := by
    rw [hD.1.2.2.2, CompactSVD.eval_def]
    ext i j
    rw [matrix_mul_diagonal_mul_transpose_apply, matrix_mul_diagonal_mul_transpose_apply]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ inc k) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective _ h) ?_ ?_
    · intro k _ hne
      by_cases hk : (k : ℕ) < r'
      · refine ⟨⟨k, hk⟩, Finset.mem_univ _, ?_, ?_⟩
        · simpa [U, V, s, inc] using hne
        · rfl
      · have hz := hzero k (not_lt.mp hk)
        exfalso; apply hne
        rw [hz, mul_zero, zero_mul]
    · intro k _ _
      rfl
  exact ⟨U, s, V, hU, hV, hs_norm, hA_eq⟩

private lemma exists_finset_isCover_lowRankUnitFrobeniusBall_fin (m n r : ℕ)
    {ε : ℝ≥0} (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) :
    ∃ N : Finset (Matrix (Fin m) (Fin n) ℝ),
      (N : Set _) ⊆ lowRankFrobeniusBall (Fin m) (Fin n) r 1 ∧
      IsCover ε (lowRankFrobeniusBall (Fin m) (Fin n) r 1) N ∧
      (N.card : ℝ) ≤ (7 / (ε : ℝ)) ^ (r * (m + n + 1)) := by
  classical
  let r' := min r (min m n)
  let η : ℝ≥0 := ε / 3
  have hη0 : η ≠ 0 := div_ne_zero hε0 (by norm_num)
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε0)
  let AU : Set (ColL2Inf m r') := {u | (colL2InfToMatrix u)ᵀ * colL2InfToMatrix u = 1}
  let AV : Set (ColL2Inf n r') := {v | (colL2InfToMatrix v)ᵀ * colL2InfToMatrix v = 1}
  let AS : Set (EuclideanSpace ℝ (Fin r')) := closedBall 0 (1 : ℝ≥0)
  have hAU_sub : AU ⊆ closedBall (0 : ColL2Inf m r') (1 : ℝ≥0) := fun u hu ↦ by
    simpa [mem_closedBall, dist_zero_right] using norm_colL2Inf_le_one_of_orthonormal hu
  have hAV_sub : AV ⊆ closedBall (0 : ColL2Inf n r') (1 : ℝ≥0) := fun v hv ↦ by
    simpa [mem_closedBall, dist_zero_right] using norm_colL2Inf_le_one_of_orthonormal hv
  obtain ⟨NU, hNU_sub, hNU_cov, hNU_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hη0 hAU_sub
  obtain ⟨NV, hNV_sub, hNV_cov, hNV_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hη0 hAV_sub
  obtain ⟨NS, hNS_sub, hNS_cov, hNS_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hη0 (subset_refl AS)
  let prod : ColL2Inf m r' × EuclideanSpace ℝ (Fin r') × ColL2Inf n r' →
      Matrix (Fin m) (Fin n) ℝ :=
    fun p ↦ colL2InfToMatrix p.1 * Matrix.diagonal p.2.1.ofLp * (colL2InfToMatrix p.2.2)ᵀ
  let N : Finset (Matrix (Fin m) (Fin n) ℝ) := (NU ×ˢ (NS ×ˢ NV)).image prod
  refine ⟨N, ?_, ?_, ?_⟩
  · intro M hM
    rw [Finset.coe_image, Set.mem_image] at hM
    rcases hM with ⟨⟨u, s, v⟩, hmem, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product] at hmem
    have hu_orth : (colL2InfToMatrix u)ᵀ * colL2InfToMatrix u = 1 := hNU_sub hmem.1
    have hs_ball : ‖s‖ ≤ 1 := by
      simpa [AS, mem_closedBall, dist_zero_right] using hNS_sub hmem.2.1
    have hv_orth : (colL2InfToMatrix v)ᵀ * colL2InfToMatrix v = 1 := hNV_sub hmem.2.2
    refine ⟨?_, ?_⟩
    · have hr1 : (colL2InfToMatrix u * Matrix.diagonal s.ofLp *
          (colL2InfToMatrix v)ᵀ).rank ≤ (colL2InfToMatrix u * Matrix.diagonal s.ofLp).rank :=
        Matrix.rank_mul_le_left _ _
      have hr2 : (colL2InfToMatrix u * Matrix.diagonal s.ofLp).rank ≤ r' :=
        (Matrix.rank_mul_le_right _ _).trans (by
          simpa using (Matrix.diagonal s.ofLp).rank_le_card_width)
      exact hr1.trans (hr2.trans (min_le_left _ _))
    · rw [Matrix.frobenius_norm_mul_transpose_of_transpose_mul_self hv_orth,
        Matrix.frobenius_norm_mul_left_of_transpose_mul_self hu_orth,
        frobenius_norm_diag_eq]
      exact hs_ball
  · intro A ⟨hArank, hAnorm⟩
    obtain ⟨U, s, V, hU, hV, hs_norm, hA_eq⟩ := exists_svd_trunc_factor hArank hAnorm
    let u0 : ColL2Inf m r' := matrixToColL2Inf U
    let v0 : ColL2Inf n r' := matrixToColL2Inf V
    have hu0_mat : colL2InfToMatrix u0 = U := by ext i k; rfl
    have hv0_mat : colL2InfToMatrix v0 = V := by ext i k; rfl
    have hu0 : u0 ∈ AU := show (colL2InfToMatrix u0)ᵀ * colL2InfToMatrix u0 = 1 by
      rw [hu0_mat]; exact hU
    have hv0 : v0 ∈ AV := show (colL2InfToMatrix v0)ᵀ * colL2InfToMatrix v0 = 1 by
      rw [hv0_mat]; exact hV
    have hs0 : s ∈ AS := by simpa [AS, mem_closedBall, dist_zero_right] using hs_norm
    obtain ⟨u', hu'_mem, hu'_dist⟩ := hNU_cov hu0
    obtain ⟨s', hs'_mem, hs'_dist⟩ := hNS_cov hs0
    obtain ⟨v', hv'_mem, hv'_dist⟩ := hNV_cov hv0
    refine ⟨prod ⟨u', s', v'⟩,
      Finset.mem_image_of_mem prod (Finset.mk_mem_product hu'_mem
        (Finset.mk_mem_product hs'_mem hv'_mem)), ?_⟩
    have hu'_orth : (colL2InfToMatrix u')ᵀ * colL2InfToMatrix u' = 1 := hNU_sub hu'_mem
    have hs'_norm : ‖s'‖ ≤ 1 := by
      simpa [AS, mem_closedBall, dist_zero_right] using hNS_sub hs'_mem
    have hdu : ‖u0 - u'‖ ≤ η := by
      rw [← dist_eq_norm, ← ENNReal.ofReal_le_coe, ← edist_dist]
      exact hu'_dist
    have hds : ‖s - s'‖ ≤ η := by
      rw [← dist_eq_norm, ← ENNReal.ofReal_le_coe, ← edist_dist]
      exact hs'_dist
    have hdv : ‖v0 - v'‖ ≤ η := by
      rw [← dist_eq_norm, ← ENNReal.ofReal_le_coe, ← edist_dist]
      exact hv'_dist
    have hA' : A = colL2InfToMatrix u0 * Matrix.diagonal s.ofLp * (colL2InfToMatrix v0)ᵀ := by
      rw [hu0_mat, hv0_mat]; exact hA_eq
    have hdecomp : A - prod ⟨u', s', v'⟩ =
        colL2InfToMatrix (u0 - u') * Matrix.diagonal s.ofLp * (colL2InfToMatrix v0)ᵀ +
        colL2InfToMatrix u' * Matrix.diagonal (s - s').ofLp * (colL2InfToMatrix v0)ᵀ +
        colL2InfToMatrix u' * Matrix.diagonal s'.ofLp * (colL2InfToMatrix (v0 - v'))ᵀ := by
      rw [hA']
      dsimp [prod]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, matrix_mul_diagonal_mul_transpose_apply,
        colL2InfToMatrix, Matrix.of_apply, PiLp.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (u0.ofLp k).ofLp i * s.ofLp k * (v0.ofLp k).ofLp j -
          (u'.ofLp k).ofLp i * s'.ofLp k * (v'.ofLp k).ofLp j =
        ((u0.ofLp k).ofLp i - (u'.ofLp k).ofLp i) * s.ofLp k * (v0.ofLp k).ofLp j +
          (u'.ofLp k).ofLp i * (s.ofLp k - s'.ofLp k) * (v0.ofLp k).ofLp j +
          (u'.ofLp k).ofLp i * s'.ofLp k * ((v0.ofLp k).ofLp j - (v'.ofLp k).ofLp j)
      ring
    have hnorm1 : ‖colL2InfToMatrix (u0 - u') * Matrix.diagonal s.ofLp *
        (colL2InfToMatrix v0)ᵀ‖ ≤ η := by
      rw [Matrix.frobenius_norm_mul_transpose_of_transpose_mul_self hv0]
      refine (frobenius_norm_mul_diag_le _ _).trans ?_
      have hu_eq : matrixToColL2Inf (colL2InfToMatrix (u0 - u')) = u0 - u' := rfl
      rw [hu_eq]
      exact (mul_le_mul hdu hs_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hnorm2 : ‖colL2InfToMatrix u' * Matrix.diagonal (s - s').ofLp *
        (colL2InfToMatrix v0)ᵀ‖ ≤ η := by
      rw [Matrix.frobenius_norm_mul_transpose_of_transpose_mul_self hv0,
        Matrix.frobenius_norm_mul_left_of_transpose_mul_self hu'_orth,
        frobenius_norm_diag_eq]
      exact hds
    have hnorm3 : ‖colL2InfToMatrix u' * Matrix.diagonal s'.ofLp *
        (colL2InfToMatrix (v0 - v'))ᵀ‖ ≤ η := by
      rw [Matrix.mul_assoc, Matrix.frobenius_norm_mul_left_of_transpose_mul_self hu'_orth]
      have ht : ‖Matrix.diagonal s'.ofLp * (colL2InfToMatrix (v0 - v'))ᵀ‖ =
          ‖colL2InfToMatrix (v0 - v') * Matrix.diagonal s'.ofLp‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
        ring
      rw [ht]
      refine (frobenius_norm_mul_diag_le _ _).trans ?_
      have hv_eq : matrixToColL2Inf (colL2InfToMatrix (v0 - v')) = v0 - v' := rfl
      rw [hv_eq]
      exact (mul_le_mul hdv hs'_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have htri : ‖A - prod ⟨u', s', v'⟩‖ ≤ ε := by
      calc ‖A - prod ⟨u', s', v'⟩‖
          ≤ ‖colL2InfToMatrix (u0 - u') * Matrix.diagonal s.ofLp * (colL2InfToMatrix v0)ᵀ +
              colL2InfToMatrix u' * Matrix.diagonal (s - s').ofLp * (colL2InfToMatrix v0)ᵀ‖ +
            ‖colL2InfToMatrix u' * Matrix.diagonal s'.ofLp * (colL2InfToMatrix (v0 - v'))ᵀ‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ ≤ ‖colL2InfToMatrix (u0 - u') * Matrix.diagonal s.ofLp * (colL2InfToMatrix v0)ᵀ‖ +
            ‖colL2InfToMatrix u' * Matrix.diagonal (s - s').ofLp * (colL2InfToMatrix v0)ᵀ‖ +
            ‖colL2InfToMatrix u' * Matrix.diagonal s'.ofLp * (colL2InfToMatrix (v0 - v'))ᵀ‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ η + η + η := add_le_add (add_le_add hnorm1 hnorm2) hnorm3
        _ = ε := by dsimp [η]; ring
    change edist A (prod ⟨u', s', v'⟩) ≤ ε
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe]
    exact htri
  · have hbase : (1 + 2 * (1 : ℝ≥0) / η : ℝ) ≤ 7 / (ε : ℝ) := by
      have h1 : (ε : ℝ) ≤ 1 := hε1
      have hrew : (1 + 2 * ((1 : ℝ≥0) : ℝ) / (η : ℝ)) = 1 + 6 / (ε : ℝ) := by
        dsimp [η]; field_simp [hεpos.ne']; ring
      rw [hrew, show (7 / (ε : ℝ)) = 1 / (ε : ℝ) + 6 / (ε : ℝ) by ring]
      gcongr
      exact (one_le_div hεpos).mpr h1
    have hbase_nn : (0 : ℝ) ≤ 1 + 2 * (1 : ℝ≥0) / η := by positivity
    have hdimU := colL2Inf_finrank m r'
    have hdimV := colL2Inf_finrank n r'
    have hdimS : Module.finrank ℝ (EuclideanSpace ℝ (Fin r')) = r' := finrank_euclideanSpace_fin
    have hcard_le : (N.card : ℝ) ≤ (NU.card : ℝ) * ((NS.card : ℝ) * (NV.card : ℝ)) := by
      have h1 : N.card ≤ NU.card * (NS.card * NV.card) :=
        Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_product])
      exact_mod_cast h1
    have h7_ge_one : (1 : ℝ) ≤ 7 / (ε : ℝ) :=
      (one_le_div hεpos).mpr (le_trans hε1 (by norm_num))
    calc (N.card : ℝ)
        ≤ (NU.card : ℝ) * ((NS.card : ℝ) * (NV.card : ℝ)) := hcard_le
      _ ≤ (7 / (ε : ℝ)) ^ (r' * m) * ((7 / (ε : ℝ)) ^ r' * (7 / (ε : ℝ)) ^ (r' * n)) := by
          gcongr
          · exact hNU_card.trans (by rw [hdimU]; exact pow_le_pow_left₀ hbase_nn hbase _)
          · exact hNS_card.trans (by rw [hdimS]; exact pow_le_pow_left₀ hbase_nn hbase _)
          · exact hNV_card.trans (by rw [hdimV]; exact pow_le_pow_left₀ hbase_nn hbase _)
      _ = (7 / (ε : ℝ)) ^ (r' * (m + n + 1)) := by
          rw [← pow_add, ← pow_add, show r' * m + (r' + r' * n) = r' * (m + n + 1) by ring]
      _ ≤ (7 / (ε : ℝ)) ^ (r * (m + n + 1)) :=
          pow_le_pow_right₀ h7_ge_one (Nat.mul_le_mul_right _ (min_le_left _ _))

end Helpers

/-! ### 4. Main Low-Rank Frobenius Covering Theorems -/

section Covering

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Candès–Plan unit-ball Frobenius covering lemma**: for every finite index types `m, n`,
rank `r`, and scale `0 < ε ≤ 1`, the rank-`≤ r` unit Frobenius ball admits an `ε`-net inside
itself of cardinality at most `(7 / ε) ^ (r * (card m + card n + 1))`. -/
theorem exists_finset_isCover_lowRankUnitFrobeniusBall {r : ℕ} {ε : ℝ≥0} (hε0 : ε ≠ 0)
    (hε1 : ε ≤ 1) :
    ∃ N : Finset (Matrix m n ℝ),
      (N : Set _) ⊆ lowRankFrobeniusBall m n r 1 ∧
      IsCover ε (lowRankFrobeniusBall m n r 1) N ∧
      (N.card : ℝ) ≤ (7 / (ε : ℝ)) ^ (r * (Fintype.card m + Fintype.card n + 1)) := by
  classical
  let em := (Fintype.equivFin m).symm
  let en := (Fintype.equivFin n).symm
  let Φ : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ → Matrix m n ℝ :=
    fun M ↦ M.submatrix (Fintype.equivFin m) (Fintype.equivFin n)
  have hΦ_zero : Φ 0 = 0 := by ext i j; simp [Φ]
  have hΦ_iso : Isometry Φ := by
    refine Isometry.of_dist_eq fun A B ↦ ?_
    simp only [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    rw [← Fintype.sum_equiv (Fintype.equivFin m) _ _ fun i ↦
      Fintype.sum_equiv (Fintype.equivFin n) _ _ fun j ↦ rfl]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Φ]
  have hΦ_ball : Φ '' lowRankFrobeniusBall (Fin (Fintype.card m)) (Fin (Fintype.card n)) r 1 =
      lowRankFrobeniusBall m n r 1 := by
    ext M
    simp only [Set.mem_image, mem_lowRankFrobeniusBall]
    constructor
    · rintro ⟨A, ⟨hAr, hAn⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · calc (Φ A).rank ≤ A.rank := Matrix.rank_submatrix_le _ _ _
          _ ≤ r := hAr
      · have hnorm_eq : ‖Φ A‖ = ‖A‖ := by
          rw [← dist_zero_right (Φ A), ← hΦ_zero, hΦ_iso.dist_eq A 0, dist_zero_right]
        rwa [hnorm_eq]
    · intro ⟨hMr, hMn⟩
      refine ⟨M.submatrix em en, ⟨?_, ?_⟩, ?_⟩
      · exact (Matrix.rank_submatrix_le _ _ _).trans hMr
      · have heq : Φ (M.submatrix em en) = M := by
          ext i j; simp [Φ, em, en]
        calc ‖M.submatrix em en‖ = ‖Φ (M.submatrix em en)‖ := by
              rw [← dist_zero_right (M.submatrix em en), ← dist_zero_right (Φ (M.submatrix em en)),
                ← hΦ_zero, hΦ_iso.dist_eq]
          _ = ‖M‖ := by rw [heq]
          _ ≤ 1 := hMn
      · ext i j; simp [Φ, em, en]
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
    exists_finset_isCover_lowRankUnitFrobeniusBall_fin (Fintype.card m) (Fintype.card n) r hε0 hε1
  refine ⟨N₀.image Φ, ?_, ?_, ?_⟩
  · rw [← hΦ_ball, Finset.coe_image]
    exact Set.image_mono hN₀_sub
  · rw [← hΦ_ball, Finset.coe_image]
    exact (hΦ_iso.isCover_image_iff _).mpr hN₀_cov
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hN₀_card

/-- Covering-number bound for the rank-`≤ r` unit Frobenius ball at scale `0 < ε ≤ 1`. -/
theorem coveringNumber_lowRankUnitFrobeniusBall_le {r : ℕ} {ε : ℝ≥0} (hε0 : ε ≠ 0)
    (hε1 : ε ≤ 1) :
    (coveringNumber ε (lowRankFrobeniusBall m n r 1) : ℝ≥0∞) ≤
      ENNReal.ofReal ((7 / (ε : ℝ)) ^ (r * (Fintype.card m + Fintype.card n + 1))) := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_lowRankUnitFrobeniusBall (m := m) (n := n) (r := r) hε0 hε1
  have hcov : (coveringNumber ε (lowRankFrobeniusBall m n r 1) : ℝ≥0∞) ≤
      ((↑N : Set (Matrix m n ℝ)).encard : ℝ≥0∞) :=
    ENat.toENNReal_le.mpr (hN_cov.coveringNumber_le_encard hN_sub)
  have hcast : ((↑N : Set (Matrix m n ℝ)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (N.card : ℝ) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp
  exact hcov.trans (hcast.trans (ENNReal.ofReal_le_ofReal hN_card))

/-- Split-scale covering lemma for `lowRankFrobeniusBall m n r ρ` (`0 < ρ`): combining an
`ε₁`-net `N₁` of the unit rank-`≤ r` ball (`⊆ lowRankFrobeniusBall m n r 1`) and an `ε₂`-net `N₂`
of `Icc 0 ρ` (`⊆ Icc 0 ρ`) produces an `(ε₂ + ρ * ε₁)`-net inside `lowRankFrobeniusBall m n r ρ`
of size at most `N₂.card * N₁.card`. -/
theorem exists_finset_isCover_lowRankFrobeniusBall_of_split {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {ε₁ ε₂ : ℝ≥0} {N₁ : Finset (Matrix m n ℝ)} {N₂ : Finset ℝ}
    (hN₁_sub : (N₁ : Set _) ⊆ lowRankFrobeniusBall m n r 1)
    (hN₁_cov : IsCover ε₁ (lowRankFrobeniusBall m n r 1) N₁)
    (hN₂_sub : (N₂ : Set ℝ) ⊆ Set.Icc 0 ρ)
    (hN₂_cov : IsCover ε₂ (Set.Icc 0 ρ) N₂) :
    ∃ N : Finset (Matrix m n ℝ),
      (N : Set _) ⊆ lowRankFrobeniusBall m n r ρ ∧
      IsCover (ε₂ + ⟨ρ, hρ.le⟩ * ε₁) (lowRankFrobeniusBall m n r ρ) N ∧
      N.card ≤ N₂.card * N₁.card := by
  classical
  let ρnn : ℝ≥0 := ⟨ρ, hρ.le⟩
  let N := (N₂ ×ˢ N₁).image fun p : ℝ × Matrix m n ℝ ↦ p.1 • p.2
  refine ⟨N, ?_, ?_, ?_⟩
  · intro X hX
    rw [Finset.coe_image, Set.mem_image] at hX
    rcases hX with ⟨⟨t, M⟩, hmem, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product] at hmem
    have ht := hN₂_sub hmem.1
    exact smul_mem_lowRankFrobeniusBall ht.1 ht.2 (hN₁_sub hmem.2)
  · intro M ⟨hMr, hMn⟩
    by_cases hM0 : M = 0
    · obtain ⟨t', ht'_mem, ht'_dist⟩ := hN₂_cov ⟨le_rfl, hρ.le⟩
      have h0_unit : (0 : Matrix m n ℝ) ∈ lowRankFrobeniusBall m n r 1 := by simp
      obtain ⟨M', hM'_mem, _⟩ := hN₁_cov h0_unit
      refine ⟨t' • M', Finset.mem_image_of_mem _ (Finset.mk_mem_product ht'_mem hM'_mem), ?_⟩
      have hM'_norm : ‖M'‖ ≤ 1 := (hN₁_sub hM'_mem).2
      have ht'_abs : |t'| ≤ ε₂ := by
        rw [← abs_neg, ← zero_sub t', ← Real.dist_eq, ← ENNReal.ofReal_le_coe, ← edist_dist]
        exact ht'_dist
      have hsub : ‖M - t' • M'‖ ≤ (ε₂ : ℝ) + ρ * (ε₁ : ℝ) := by
        rw [hM0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hM'_norm).trans
          (ht'_abs.trans (le_add_of_nonneg_right (by positivity)))
      change edist M (t' • M') ≤ ↑(ε₂ + ρnn * ε₁)
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe]
      exact hsub
    · have hMpos : 0 < ‖M‖ := norm_pos_iff.mpr hM0
      let t : ℝ := ‖M‖
      let M₀ : Matrix m n ℝ := t⁻¹ • M
      have ht_mem : t ∈ Set.Icc 0 ρ := ⟨hMpos.le, hMn⟩
      have hM₀_mem : M₀ ∈ lowRankFrobeniusBall m n r 1 := by
        refine ⟨?_, ?_⟩
        · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hMpos.ne'))]
          exact hMr
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le),
            inv_mul_cancel₀ hMpos.ne']
      obtain ⟨t', ht'_mem, ht'_dist⟩ := hN₂_cov ht_mem
      obtain ⟨M', hM'_mem, hM'_dist⟩ := hN₁_cov hM₀_mem
      refine ⟨t' • M', Finset.mem_image_of_mem _ (Finset.mk_mem_product ht'_mem hM'_mem), ?_⟩
      have ht'_bounds : t' ∈ Set.Icc 0 ρ := hN₂_sub ht'_mem
      have hM₀_norm : ‖M₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le), inv_mul_cancel₀ hMpos.ne']
      have hM_eq : M = t • M₀ := by simp [M₀, t, smul_smul, hMpos.ne']
      have ht_err : |t - t'| ≤ ε₂ := by
        rw [← Real.dist_eq, ← ENNReal.ofReal_le_coe, ← edist_dist]
        exact ht'_dist
      have hM_err : ‖M₀ - M'‖ ≤ ε₁ := by
        rw [← dist_eq_norm, ← ENNReal.ofReal_le_coe, ← edist_dist]
        exact hM'_dist
      have htri : ‖M - t' • M'‖ ≤ (ε₂ : ℝ) + ρ * (ε₁ : ℝ) := by
        calc ‖M - t' • M'‖
            = ‖(t - t') • M₀ + t' • (M₀ - M')‖ := by
              rw [hM_eq]; congr 1; simp [sub_smul, smul_sub]
          _ ≤ ‖(t - t') • M₀‖ + ‖t' • (M₀ - M')‖ := norm_add_le _ _
          _ = |t - t'| * ‖M₀‖ + |t'| * ‖M₀ - M'‖ := by
              rw [norm_smul (t - t') M₀, norm_smul t' (M₀ - M'), Real.norm_eq_abs,
                Real.norm_eq_abs]
          _ ≤ (ε₂ : ℝ) * 1 + ρ * (ε₁ : ℝ) := by
              rw [hM₀_norm, abs_of_nonneg ht'_bounds.1]
              exact add_le_add (by linarith) (mul_le_mul ht'_bounds.2 hM_err (norm_nonneg _) hρ.le)
          _ = (ε₂ : ℝ) + ρ * (ε₁ : ℝ) := by ring
      change edist M (t' • M') ≤ ↑(ε₂ + ρnn * ε₁)
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe]
      exact htri
  · exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

/-- **Frobenius covering bound for `lowRankFrobeniusBall m n r ρ`**: for `0 < ε ≤ ρ`, the set
of `m × n` real matrices with rank at most `r` and Frobenius norm at most `ρ` admits an `ε`-net
of size at most `(10 * ρ / ε) ^ (r * (card m + card n + 1) + 1)`. -/
theorem exists_finset_isCover_lowRankFrobeniusBall {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {ε : ℝ≥0} (hε0 : ε ≠ 0) (hερ : (ε : ℝ) ≤ ρ) :
    ∃ N : Finset (Matrix m n ℝ),
      (N : Set _) ⊆ lowRankFrobeniusBall m n r ρ ∧
      IsCover ε (lowRankFrobeniusBall m n r ρ) N ∧
      (N.card : ℝ) ≤ (10 * ρ / (ε : ℝ)) ^ (r * (Fintype.card m + Fintype.card n + 1) + 1) := by
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε0)
  let ε₁ : ℝ≥0 := ⟨5 * (ε : ℝ) / (6 * ρ), by positivity⟩
  let ε₂ : ℝ≥0 := ⟨(ε : ℝ) / 6, by positivity⟩
  have hε₁_ne : ε₁ ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero]
    change 5 * (ε : ℝ) / (6 * ρ) ≠ 0; positivity
  have hε₁_le : ε₁ ≤ 1 := by
    change 5 * (ε : ℝ) / (6 * ρ) ≤ 1
    rw [div_le_one (by positivity)]; linarith
  have hε₂_ne : ε₂ ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero]
    change (ε : ℝ) / 6 ≠ 0; positivity
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ :=
    exists_finset_isCover_lowRankUnitFrobeniusBall (m := m) (n := n) (r := r) hε₁_ne hε₁_le
  obtain ⟨N₂, hN₂_sub, hN₂_cov, hN₂_card⟩ :=
    exists_finset_isCover_Icc 0 ρ hρ.le hε₂_ne
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_lowRankFrobeniusBall_of_split hρ hN₁_sub hN₁_cov hN₂_sub hN₂_cov
  have hsum : ε₂ + ⟨ρ, hρ.le⟩ * ε₁ = ε := by
    ext; change (ε : ℝ) / 6 + ρ * (5 * (ε : ℝ) / (6 * ρ)) = (ε : ℝ)
    field_simp [hρ.ne']; ring
  rw [hsum] at hN_cov
  have hN₁_le :
      (N₁.card : ℝ) ≤ (10 * ρ / (ε : ℝ)) ^ (r * (Fintype.card m + Fintype.card n + 1)) := by
    refine hN₁_card.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    change 7 / (5 * (ε : ℝ) / (6 * ρ)) ≤ 10 * ρ / (ε : ℝ)
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hεpos]
    nlinarith [hρ, hεpos]
  have hN₂_le : (N₂.card : ℝ) ≤ 10 * ρ / (ε : ℝ) := by
    refine hN₂_card.trans ?_
    have h1 : (1 : ℝ) ≤ ρ / (ε : ℝ) := (one_le_div hεpos).mpr hερ
    change (ρ - 0) / (2 * ((ε : ℝ) / 6)) + 1 ≤ 10 * ρ / (ε : ℝ)
    rw [show (ρ - 0) / (2 * ((ε : ℝ) / 6)) + 1 = 3 * (ρ / (ε : ℝ)) + 1 by
      field_simp [hεpos.ne']; ring,
      show 10 * ρ / (ε : ℝ) = 10 * (ρ / (ε : ℝ)) by ring]
    linarith
  refine ⟨N, hN_sub, hN_cov, ?_⟩
  calc (N.card : ℝ) ≤ (N₂.card : ℝ) * (N₁.card : ℝ) := by exact_mod_cast hN_card
    _ ≤ (10 * ρ / (ε : ℝ)) * (10 * ρ / (ε : ℝ)) ^ (r * (Fintype.card m + Fintype.card n + 1)) :=
        mul_le_mul hN₂_le hN₁_le (by positivity) (by positivity)
    _ = (10 * ρ / (ε : ℝ)) ^ (r * (Fintype.card m + Fintype.card n + 1) + 1) := by
        rw [pow_succ']

/-- Covering-number corollary of `Matrix.exists_finset_isCover_lowRankFrobeniusBall`. -/
theorem coveringNumber_lowRankFrobeniusBall_le {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {ε : ℝ≥0} (hε0 : ε ≠ 0) (hερ : (ε : ℝ) ≤ ρ) :
    (coveringNumber ε (lowRankFrobeniusBall m n r ρ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((10 * ρ / (ε : ℝ)) ^ (r * (Fintype.card m + Fintype.card n + 1) + 1)) := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_lowRankFrobeniusBall (m := m) (n := n) (r := r) hρ hε0 hερ
  have hcov : (coveringNumber ε (lowRankFrobeniusBall m n r ρ) : ℝ≥0∞) ≤
      ((↑N : Set (Matrix m n ℝ)).encard : ℝ≥0∞) :=
    ENat.toENNReal_le.mpr (hN_cov.coveringNumber_le_encard hN_sub)
  have hcast : ((↑N : Set (Matrix m n ℝ)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (N.card : ℝ) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp
  exact hcov.trans (hcast.trans (ENNReal.ofReal_le_ofReal hN_card))

end Covering

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-degenerate rank-`1` witness on `Fin 2 × Fin 2`: a rank-`1` matrix in
`lowRankFrobeniusBall (Fin 2) (Fin 2) 1 1` together with a strictly larger-rank exclusion and
covering number bound at scale `1 / 2`. -/
theorem exists_lowRankFrobeniusBall_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A ∈ lowRankFrobeniusBall (Fin 2) (Fin 2) 1 1 ∧
      B ∉ lowRankFrobeniusBall (Fin 2) (Fin 2) 1 1 ∧
      (coveringNumber (1 / 2 : ℝ≥0) (lowRankFrobeniusBall (Fin 2) (Fin 2) 1 1) : ℝ≥0∞) ≤
        ENNReal.ofReal ((7 / ((1 / 2 : ℝ≥0) : ℝ)) ^ (1 * (2 + 2 + 1))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA : A ∈ lowRankFrobeniusBall (Fin 2) (Fin 2) 1 1 := by
    refine ⟨?_, ?_⟩
    · have hcol : ∀ x : Fin 2 → ℝ, A.mulVec x = x 0 • (![1, 0] : Fin 2 → ℝ) := fun x ↦ by
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
      rw [Matrix.rank]
      have hle : LinearMap.range A.mulVecLin ≤ Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)} := by
        rintro _ ⟨x, rfl⟩
        rw [Matrix.mulVecLin_apply, hcol x]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hfin : Module.finrank ℝ (Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)}) = 1 :=
        finrank_span_singleton (by intro h; have := congrFun h 0; norm_num at this)
      exact (Submodule.finrank_mono hle).trans_eq hfin
    · rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      norm_num [Fin.sum_univ_two, A]
  have hB : B ∉ lowRankFrobeniusBall (Fin 2) (Fin 2) 1 1 := by
    intro ⟨hBr, _⟩
    have h2 : B.rank = 2 := by simp [B]
    omega
  refine ⟨A, B, hA, hB, ?_⟩
  simpa using coveringNumber_lowRankUnitFrobeniusBall_le (m := Fin 2) (n := Fin 2) (r := 1)
    (ε := 1 / 2) (by norm_num) (by norm_num)

end Matrix
