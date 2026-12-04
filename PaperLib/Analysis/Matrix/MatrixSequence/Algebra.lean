/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MatrixSequence.Defs

import PaperLib.Analysis.Matrix.MatrixSequence.Approximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Sequences: Algebraic Closure, Sparsely Unbounded `*-`Algebra, and Zero-Distribution Ideal

Develops the algebraic and structural theory of approximating classes of sequences (`a.c.s.`),
sparsely unbounded (`s.u.`) and sparsely vanishing (`s.v.`) matrix sequences, and zero-distributed
matrix sequences (`{A_N} ~_σ 0`) over `[RCLike 𝕜]`, covering SVD threshold splitting, equivalent
characterizations of sparse unboundedness, algebraic closure of `Matrix.IsACS` under linear
combinations, conjugate transposition, and products of sparsely unbounded sequences, consequences
of singular-value distributions, the unital `*-`subalgebra `Matrix.sparselyUnboundedStarSubalgebra`,
and the two-sided ideal `Matrix.zeroSingularValueDistribIdeal`.

## Main declarations

- `Matrix.exists_rank_add_norm_le_of_singularValueCountGt`,
  `Matrix.singularValueCountGt_le_rank_of_add_norm_le`.
- `Matrix.isSparselyUnbounded_iff_limsup`, `Matrix.isSparselyUnbounded_iff_rank_add_norm`.
- `Matrix.IsACS.add`, `Matrix.IsACS.neg`, `Matrix.IsACS.sub`, `Matrix.IsACS.smul`,
  `Matrix.IsACS.conjTranspose`, `Matrix.IsACS.mul`.
- `Matrix.HasSingularValueDistrib.eventually_pos_dim`,
  `Matrix.HasSingularValueDistrib.isSparselyUnbounded`,
  `Matrix.HasSingularValueDistrib.isSparselyVanishing_iff`.
- `Matrix.IsSparselyUnbounded.zero`, `Matrix.IsSparselyUnbounded.one`,
  `Matrix.IsSparselyUnbounded.add`, `Matrix.IsSparselyUnbounded.neg`,
  `Matrix.IsSparselyUnbounded.smul`, `Matrix.IsSparselyUnbounded.conjTranspose`,
  `Matrix.IsSparselyUnbounded.mul`, `Matrix.sparselyUnboundedStarSubalgebra`,
  `Matrix.mem_sparselyUnboundedStarSubalgebra`.
- `Matrix.isZeroSingularValueDistrib_iff_isACS_zero`,
  `Matrix.IsZeroSingularValueDistrib.zero`,
  `Matrix.IsZeroSingularValueDistrib.isSparselyUnbounded`,
  `Matrix.IsZeroSingularValueDistrib.add`, `Matrix.IsZeroSingularValueDistrib.neg`,
  `Matrix.IsZeroSingularValueDistrib.smul`, `Matrix.IsZeroSingularValueDistrib.conjTranspose`,
  `Matrix.IsZeroSingularValueDistrib.mul_left_of_isSparselyUnbounded`,
  `Matrix.IsZeroSingularValueDistrib.mul_right_of_isSparselyUnbounded`,
  `Matrix.zeroSingularValueDistribIdeal`, `Matrix.mem_zeroSingularValueDistribIdeal`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open CompactlySupportedContinuousMap
  (tentMap tentMap_apply tentMap_nonneg tentMap_le_one tentMap_self tentMap_eq_zero_of_le_dist)
open scoped BigOperators CompactlySupported ENNReal Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. SVD Threshold Splitting -/

section SVDSplitting

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **SVD threshold splitting**: for every square matrix `A : Matrix (Fin n) (Fin n) 𝕜` and
threshold `M ≥ 0`, there exist `A_hat` and `A_tilde` such that `A = A_hat + A_tilde`,
`A_hat.rank ≤ singularValueCountGt A M`, and `‖A_tilde‖ ≤ M`. -/
theorem exists_rank_add_norm_le_of_singularValueCountGt {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) {M : ℝ} (hM : 0 ≤ M) :
    ∃ A_hat A_tilde : Matrix (Fin n) (Fin n) 𝕜,
      A = A_hat + A_tilde ∧ A_hat.rank ≤ singularValueCountGt A M ∧ ‖A_tilde‖ ≤ M := by
  classical
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let σ : Fin n → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let σ_gt : Fin n → 𝕜 := fun i ↦ if M < σ i then (σ i : 𝕜) else 0
  let σ_le : Fin n → 𝕜 := fun i ↦ if M < σ i then 0 else (σ i : 𝕜)
  refine ⟨(U : Matrix (Fin n) (Fin n) 𝕜) * diagonal σ_gt * (V : Matrix (Fin n) (Fin n) 𝕜),
    (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal σ_le * (V : Matrix (Fin n) (Fin n) 𝕜), ?_, ?_, ?_⟩
  · have hdiag : diagonal (fun i : Fin n ↦ (σ i : 𝕜)) = diagonal σ_gt + diagonal σ_le := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, Matrix.add_apply, σ_gt, σ_le]; split_ifs <;> simp
      · simp [diagonal_apply_ne _ hij]
    rw [hA]
    change (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i : Fin n ↦ (σ i : 𝕜)) *
      (V : Matrix (Fin n) (Fin n) 𝕜) = _
    rw [hdiag, mul_add, add_mul]
  · refine ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans ?_
    rw [singularValueCountGt_def]
    refine rank_le_card_of_support_subset (diagonal σ_gt)
      (Finset.univ.filter fun i : Fin n ↦ M < σ i) fun i hi ↦ ?_
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hnot
    exact hi (by ext j; simp [Matrix.row_apply, diagonal_apply, σ_gt, hnot])
  · rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ ?_
    dsimp [σ_le]; split_ifs with hi
    · simp [hM]
    · rw [RCLike.norm_ofReal, abs_of_nonneg ((toEuclideanLin A).singularValues_nonneg i)]
      exact not_lt.mp hi

/-- **Converse SVD threshold bound**: if `A = A_hat + A_tilde` with `‖A_tilde‖ ≤ M`, then the
number of singular values of `A` strictly greater than `M` is at most `A_hat.rank`. -/
theorem singularValueCountGt_le_rank_of_add_norm_le {n : ℕ}
    {A A_hat A_tilde : Matrix (Fin n) (Fin n) 𝕜} {M : ℝ}
    (hEq : A = A_hat + A_tilde) (hnorm : ‖A_tilde‖ ≤ M) :
    singularValueCountGt A M ≤ A_hat.rank := by
  rw [singularValueCountGt_def]
  let S := Finset.univ.filter fun j : Fin n ↦ M < A.toEuclideanLin.singularValues j
  have hsub : ∀ j ∈ S, (j : ℕ) < A_hat.rank := fun j hj ↦ by
    have hj_gt : M < A.toEuclideanLin.singularValues j := (Finset.mem_filter.mp hj).2
    by_contra! hge
    have hsv := singularValues_add_rank_le (A := A) (B := 0) (R := A_hat) (N_mat := A_tilde)
      (by rw [zero_add, hEq]) le_rfl hnorm ((j : ℕ) - A_hat.rank)
    have hsv' : A.toEuclideanLin.singularValues j ≤ M := by
      simpa [Nat.sub_add_cancel hge] using hsv
    linarith
  let ι : S → Fin A_hat.rank := fun j ↦ ⟨j.1.1, hsub j.1 j.2⟩
  have hinj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (Fin.ext (show (ι a).val = (ι b).val from congrArg Fin.val hab))
  simpa using Fintype.card_le_of_injective ι hinj

end SVDSplitting

/-! ### 2. Equivalent Characterizations of Sparsely Unbounded Sequences -/

section SparselyUnboundedEquiv

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma singularValueCountGt_div_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (M : ℝ) :
    0 ≤ (singularValueCountGt A M : ℝ) / (n : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma singularValueCountGt_div_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (M : ℝ) :
    (singularValueCountGt A M : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr ?_)
    rw [singularValueCountGt_def]
    exact (Finset.card_filter_le _ _).trans (by simp)

private lemma isBoundedUnder_singularValueCountGt_div (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (M : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ (singularValueCountGt (A N) M : ℝ) / (d N : ℝ)) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun N ↦ singularValueCountGt_div_le_one (A N) M)⟩

private lemma isCoboundedUnder_singularValueCountGt_div (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (M : ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ (singularValueCountGt (A N) M : ℝ) / (d N : ℝ)) :=
  ⟨0, fun _ ha ↦
    let ⟨N, hN⟩ := (eventually_map.mp ha).exists
    (singularValueCountGt_div_nonneg (A N) M).trans hN⟩

/-- Equivalence between `Matrix.IsSparselyUnbounded` and vanishing of the `limsup` of singular-value
tail proportions as `M → ∞`. -/
theorem isSparselyUnbounded_iff_limsup (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsSparselyUnbounded d A ↔
      Tendsto (fun M : ℝ ↦
        Filter.limsup (fun N : ℕ ↦ (singularValueCountGt (A N) M : ℝ) / (d N : ℝ)) atTop)
        atTop (𝓝 0) := by
  rw [isSparselyUnbounded_def]
  let L : ℝ → ℝ := fun M ↦
    Filter.limsup (fun N : ℕ ↦ (singularValueCountGt (A N) M : ℝ) / (d N : ℝ)) atTop
  have hL_nonneg (M : ℝ) : 0 ≤ L M :=
    Filter.le_limsup_of_le (isBoundedUnder_singularValueCountGt_div d A M) fun _ hb ↦
      let ⟨N, hN⟩ := hb.exists
      (singularValueCountGt_div_nonneg (A N) M).trans hN
  refine ⟨fun ⟨r, hr, hM⟩ ↦ squeeze_zero' (Eventually.of_forall hL_nonneg) ?_ hr, fun hL ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM_pos
    obtain ⟨n_M, hn_M⟩ := hM M hM_pos
    exact Filter.limsup_le_of_le (isCoboundedUnder_singularValueCountGt_div d A M)
      (eventually_atTop.mpr ⟨n_M, hn_M⟩)
  · refine ⟨fun M ↦ L M + M⁻¹, by simpa using hL.add tendsto_inv_atTop_zero, fun M hM_pos ↦ ?_⟩
    obtain ⟨n_M, hn_M⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
      (lt_add_of_pos_right (L M) (inv_pos.mpr hM_pos))
      (isBoundedUnder_singularValueCountGt_div d A M))
    exact ⟨n_M, fun N hN ↦ (hn_M N hN).le⟩

/-- Equivalence between `Matrix.IsSparselyUnbounded` and low-rank plus bounded-norm matrix
splittings `A N = A_hat + A_tilde` with `A_hat.rank ≤ r M * d N` and `‖A_tilde‖ ≤ M`. -/
theorem isSparselyUnbounded_iff_rank_add_norm (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsSparselyUnbounded d A ↔
      ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ M : ℝ, 0 < M → ∃ n_M : ℕ, ∀ N ≥ n_M,
          ∃ A_hat A_tilde : Matrix (Fin (d N)) (Fin (d N)) 𝕜,
            A N = A_hat + A_tilde ∧ (A_hat.rank : ℝ) ≤ r M * (d N : ℝ) ∧ ‖A_tilde‖ ≤ M := by
  rw [isSparselyUnbounded_def]
  constructor
  · rintro ⟨r, hr, hM⟩
    refine ⟨fun M ↦ max 0 (r M),
      by simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hr, fun M hM_pos ↦ ?_⟩
    obtain ⟨n_M, hn_M⟩ := hM M hM_pos
    refine ⟨n_M, fun N hN ↦ ?_⟩
    obtain ⟨A_hat, A_tilde, hEq, hrank, hnorm⟩ :=
      exists_rank_add_norm_le_of_singularValueCountGt (A N) hM_pos.le
    refine ⟨A_hat, A_tilde, hEq, ?_, hnorm⟩
    rcases Nat.eq_zero_or_pos (d N) with hd0 | hd_pos
    · simp [Nat.eq_zero_of_le_zero ((rank_le_width A_hat).trans_eq hd0), hd0]
    · exact (Nat.cast_le.mpr hrank).trans
        ((div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mp ((hn_M N hN).trans (le_max_right _ _)))
  · rintro ⟨r, hr, hsplit⟩
    refine ⟨fun M ↦ max 0 (r M),
      by simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hr, fun M hM_pos ↦ ?_⟩
    obtain ⟨n_M, hn_M⟩ := hsplit M hM_pos
    refine ⟨n_M, fun N hN ↦ ?_⟩
    obtain ⟨A_hat, A_tilde, hEq, hrank, hnorm⟩ := hn_M N hN
    have hcnt := singularValueCountGt_le_rank_of_add_norm_le hEq hnorm
    rcases Nat.eq_zero_or_pos (d N) with hd0 | hd_pos
    · simp [hd0]
    · have hd_real : (0 : ℝ) < d N := Nat.cast_pos.mpr hd_pos
      exact ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt) hd_real.le).trans
        ((div_le_iff₀ hd_real).mpr hrank)).trans (le_max_right _ _)

end SparselyUnboundedEquiv

/-! ### 3. Algebraic Closure Properties of `IsACS` -/

section ACSAlgebra

private lemma rank_smul_le {𝕜 : Type*} [Field 𝕜] {m n : Type*} [Fintype n]
    (α : 𝕜) (R : Matrix m n 𝕜) : (α • R).rank ≤ R.rank := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · exact (rank_smul_of_mem_nonZeroDivisors R (mem_nonZeroDivisors_of_ne_zero hα)).le

private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ → ℕ}

/-- Sum of two approximating classes of sequences is an approximating class of sequences for the
sum. -/
theorem IsACS.add {B B' : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A A' : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hB : IsACS d B A) (hB' : IsACS d B' A') :
    IsACS d (fun m N ↦ B m N + B' m N) (fun N ↦ A N + A' N) := by
  rw [isACS_def] at hB hB' ⊢
  rcases hB with ⟨c, ω, hc, hω, hev⟩; rcases hB' with ⟨c', ω', hc', hω', hev'⟩
  refine ⟨fun m ↦ c m + c' m, fun m ↦ ω m + ω' m,
    by simpa using hc.add hc', by simpa using hω.add hω', ?_⟩
  filter_upwards [hev, hev'] with m ⟨n_m, hn⟩ ⟨n'_m, hn'⟩
  refine ⟨max n_m n'_m, fun N hN ↦ ?_⟩
  obtain ⟨R, N_mat, hEq, hR, hN_op⟩ := hn N ((le_max_left _ _).trans_lt hN)
  obtain ⟨R', N'_mat, hEq', hR', hN'_op⟩ := hn' N ((le_max_right _ _).trans_lt hN)
  refine ⟨R + R', N_mat + N'_mat, by rw [hEq, hEq']; abel, ?_,
    (norm_add_le _ _).trans (add_le_add hN_op hN'_op)⟩
  have hcast : ((R + R').rank : ℝ) ≤ (R.rank : ℝ) + (R'.rank : ℝ) := by
    exact_mod_cast rank_add_le R R'
  linarith [show (d N : ℝ) * c m + (d N : ℝ) * c' m = (d N : ℝ) * (c m + c' m) by ring]

/-- Negation preserves `Matrix.IsACS`. -/
theorem IsACS.neg {B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} (hB : IsACS d B A) :
    IsACS d (fun m N ↦ -B m N) (fun N ↦ -A N) := by
  rw [isACS_def] at hB ⊢; rcases hB with ⟨c, ω, hc, hω, hev⟩
  refine ⟨c, ω, hc, hω, hev.mono fun m ⟨n_m, hn⟩ ↦ ⟨n_m, fun N hN ↦ ?_⟩⟩
  obtain ⟨R, N_mat, hEq, hR, hN_op⟩ := hn N hN
  exact ⟨-R, -N_mat, by rw [hEq]; abel, by simpa [rank_neg] using hR,
    by simpa [norm_neg] using hN_op⟩

/-- Difference of two approximating classes of sequences is an approximating class of sequences for
the difference. -/
theorem IsACS.sub {B B' : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A A' : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hB : IsACS d B A) (hB' : IsACS d B' A') :
    IsACS d (fun m N ↦ B m N - B' m N) (fun N ↦ A N - A' N) := by
  simpa only [sub_eq_add_neg] using hB.add hB'.neg

/-- Scalar multiplication preserves `Matrix.IsACS`. -/
theorem IsACS.smul (α : 𝕜) {B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} (hB : IsACS d B A) :
    IsACS d (fun m N ↦ α • B m N) (fun N ↦ α • A N) := by
  rw [isACS_def] at hB ⊢; rcases hB with ⟨c, ω, hc, hω, hev⟩
  refine ⟨c, fun m ↦ ‖α‖ * |ω m|, hc, by simpa using tendsto_const_nhds.mul hω.abs,
    hev.mono fun m ⟨n_m, hn⟩ ↦ ⟨n_m, fun N hN ↦ ?_⟩⟩
  obtain ⟨R, N_mat, hEq, hR, hN_op⟩ := hn N hN
  refine ⟨α • R, α • N_mat, by rw [hEq, smul_add, smul_add],
    (Nat.cast_le.mpr (rank_smul_le α R)).trans hR, ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hN_op.trans (le_abs_self _)) (norm_nonneg α)

/-- Conjugate transposition preserves `Matrix.IsACS`. -/
theorem IsACS.conjTranspose {B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} (hB : IsACS d B A) :
    IsACS d (fun m N ↦ (B m N)ᴴ) (fun N ↦ (A N)ᴴ) := by
  rw [isACS_def] at hB ⊢; rcases hB with ⟨c, ω, hc, hω, hev⟩
  refine ⟨c, ω, hc, hω, hev.mono fun m ⟨n_m, hn⟩ ↦ ⟨n_m, fun N hN ↦ ?_⟩⟩
  obtain ⟨R, N_mat, hEq, hR, hN_op⟩ := hn N hN
  exact ⟨Rᴴ, N_matᴴ, by rw [hEq, conjTranspose_add, conjTranspose_add],
    by simpa [rank_conjTranspose_of_field] using hR,
    by simpa [l2_opNorm_conjTranspose] using hN_op⟩

/-- **Product of approximating classes of sequences**: if `{B_{N,m}}` is an a.c.s. for `{A_N}`,
`{B'_{N,m}}` is an a.c.s. for `{A'_N}`, and both `{A_N}` and `{A'_N}` are sparsely unbounded, then
`{B_{N,m} B'_{N,m}}` is an a.c.s. for `{A_N A'_N}`. -/
theorem IsACS.mul {B B' : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A A' : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hB : IsACS d B A) (hB' : IsACS d B' A')
    (hA_su : IsSparselyUnbounded d A) (hA'_su : IsSparselyUnbounded d A') :
    IsACS d (fun m N ↦ B m N * B' m N) (fun N ↦ A N * A' N) := by
  rw [isACS_def] at hB hB' ⊢
  rcases hB with ⟨c, ω, hc, hω, hev⟩; rcases hB' with ⟨c', ω', hc', hω', hev'⟩
  obtain ⟨r, hr, hA_split⟩ := (isSparselyUnbounded_iff_rank_add_norm d A).mp hA_su
  obtain ⟨r', hr', hA'_split⟩ := (isSparselyUnbounded_iff_rank_add_norm d A').mp hA'_su
  let δ : ℕ → ℝ := fun m ↦ max |ω m| |ω' m| + 1 / ((m : ℝ) + 1)
  have hδ_pos (m : ℕ) : 0 < δ m :=
    add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (le_max_left _ _)) (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hmax : Tendsto (fun m ↦ max |ω m| |ω' m|) atTop (𝓝 0) := by
      simpa using hω.abs.max hω'.abs
    simpa [δ] using hmax.add tendsto_one_div_nat_add_one
  have hsqrt_tend : Tendsto (fun m ↦ Real.sqrt (δ m)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hδ_tend
  let M_seq : ℕ → ℝ := fun m ↦ (Real.sqrt (δ m))⁻¹
  have hM_pos (m : ℕ) : 0 < M_seq m := inv_pos.mpr (Real.sqrt_pos.mpr (hδ_pos m))
  have hM_atTop : Tendsto M_seq atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt_tend
        (Eventually.of_forall fun m ↦ Real.sqrt_pos.mpr (hδ_pos m)))
  let c_tot : ℕ → ℝ := fun m ↦ r (M_seq m) + r' (M_seq m) + c m + 2 * c' m
  let ω_tot : ℕ → ℝ := fun m ↦ 2 * Real.sqrt (δ m) + δ m ^ 2
  have hc_tot : Tendsto c_tot atTop (𝓝 0) := by
    have h2c' : Tendsto (fun m ↦ 2 * c' m) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hc'
    simpa [c_tot] using (((hr.comp hM_atTop).add (hr'.comp hM_atTop)).add hc).add h2c'
  have hω_tot : Tendsto ω_tot atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ 2 * Real.sqrt (δ m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt_tend
    have h2 : Tendsto (fun m ↦ δ m ^ 2) atTop (𝓝 0) := by simpa using hδ_tend.pow 2
    simpa [ω_tot] using h1.add h2
  refine ⟨c_tot, ω_tot, hc_tot, hω_tot, ?_⟩
  filter_upwards [hev, hev'] with m ⟨n_m, hn⟩ ⟨n'_m, hn'⟩
  obtain ⟨nA, hnA⟩ := hA_split (M_seq m) (hM_pos m)
  obtain ⟨nA', hnA'⟩ := hA'_split (M_seq m) (hM_pos m)
  refine ⟨max (max n_m n'_m) (max nA nA'), fun N hN ↦ ?_⟩
  obtain ⟨R, N_mat, hEq, hR, hN_op⟩ :=
    hn N (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hN)
  obtain ⟨R', N'_mat, hEq', hR', hN'_op⟩ :=
    hn' N (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hN)
  obtain ⟨A_hat, A_tilde, hA_eq, hA_rank, hA_norm⟩ :=
    hnA N ((((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN).le)
  obtain ⟨A'_hat, A'_tilde, hA'_eq, hA'_rank, hA'_norm⟩ :=
    hnA' N ((((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN).le)
  let R_tot : Matrix (Fin (d N)) (Fin (d N)) 𝕜 :=
    A_hat * (R' + N'_mat) + A_tilde * R' + R * B' m N + N_mat * (A'_hat - R')
  let N_tot : Matrix (Fin (d N)) (Fin (d N)) 𝕜 := A_tilde * N'_mat + N_mat * (A'_tilde - N'_mat)
  refine ⟨R_tot, N_tot, ?_, ?_, ?_⟩
  · have hB'_sub : (A'_hat - R') + (A'_tilde - N'_mat) = B' m N := by
      rw [show (A'_hat - R') + (A'_tilde - N'_mat) = (A'_hat + A'_tilde) - R' - N'_mat by abel,
        ← hA'_eq, hEq']; abel
    have hN_sum : N_mat * (A'_hat - R') + N_mat * (A'_tilde - N'_mat) = N_mat * B' m N := by
      rw [← mul_add, hB'_sub]
    have hA_sum : A_hat * (R' + N'_mat) + A_tilde * R' + A_tilde * N'_mat =
        A N * (R' + N'_mat) := by
      rw [add_assoc, ← mul_add, ← add_mul, ← hA_eq]
    have hrearr : B m N * B' m N + R_tot + N_tot =
        (B m N * B' m N + R * B' m N + (N_mat * (A'_hat - R') + N_mat * (A'_tilde - N'_mat))) +
          (A_hat * (R' + N'_mat) + A_tilde * R' + A_tilde * N'_mat) := by dsimp [R_tot, N_tot]; abel
    rw [hrearr, hN_sum, hA_sum, ← add_mul, ← add_mul, ← hEq, ← mul_add, ← add_assoc, ← hEq']
  · have hr4 : (N_mat * (A'_hat - R')).rank ≤ A'_hat.rank + R'.rank :=
      (rank_mul_le_right _ _).trans
        (by rw [sub_eq_add_neg]; exact (rank_add_le _ _).trans (by simp [rank_neg]))
    have hrank_nat : R_tot.rank ≤ A_hat.rank + R'.rank + R.rank + (A'_hat.rank + R'.rank) :=
      (rank_add_le _ _).trans (Nat.add_le_add ((rank_add_le _ _).trans (Nat.add_le_add
        ((rank_add_le _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _)))
        (rank_mul_le_left _ _))) hr4)
    have hcast : (R_tot.rank : ℝ) ≤
        ((A_hat.rank + R'.rank + R.rank + (A'_hat.rank + R'.rank) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hrank_nat
    push_cast at hcast
    have hsum_eq : (d N : ℝ) * r (M_seq m) + (d N : ℝ) * r' (M_seq m) +
        (d N : ℝ) * c m + 2 * ((d N : ℝ) * c' m) = (d N : ℝ) * c_tot m := by dsimp [c_tot]; ring
    linarith [show r (M_seq m) * (d N : ℝ) = (d N : ℝ) * r (M_seq m) by ring,
      show r' (M_seq m) * (d N : ℝ) = (d N : ℝ) * r' (M_seq m) by ring]
  · have hN_le : ‖N_mat‖ ≤ δ m := by
      have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      dsimp [δ]; linarith [hN_op.trans (le_abs_self _), le_max_left |ω m| |ω' m|]
    have hN'_le : ‖N'_mat‖ ≤ δ m := by
      have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      dsimp [δ]; linarith [hN'_op.trans (le_abs_self _), le_max_right |ω m| |ω' m|]
    have hMδ : M_seq m * δ m = Real.sqrt (δ m) := by
      dsimp [M_seq]
      nth_rw 2 [← Real.mul_self_sqrt (hδ_pos m).le]
      exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hδ_pos m)).ne' _
    have hn1 : ‖A_tilde * N'_mat‖ ≤ Real.sqrt (δ m) :=
      (l2_opNorm_mul _ _).trans
        ((mul_le_mul hA_norm hN'_le (norm_nonneg _) (hM_pos m).le).trans_eq hMδ)
    have hn2 : ‖N_mat * (A'_tilde - N'_mat)‖ ≤ Real.sqrt (δ m) + δ m ^ 2 :=
      (l2_opNorm_mul _ _).trans ((mul_le_mul hN_le
        ((norm_sub_le _ _).trans (add_le_add hA'_norm hN'_le)) (norm_nonneg _)
        (hδ_pos m).le).trans_eq (by rw [mul_add, mul_comm (δ m) (M_seq m), hMδ, sq]))
    exact (norm_add_le _ _).trans ((add_le_add hn1 hn2).trans_eq (by dsimp [ω_tot]; ring))

end ACSAlgebra

/-! ### 4. Singular-Value Distributions Imply `s.u.` and Characterize `s.v.` -/

section DistribConsequences

private lemma svMean_fin_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (F : ℝ → ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    svMean F M = (∑ i : Fin n, F (M.toEuclideanLin.singularValues i)) / (n : ℝ) := by
  rw [svMean_def]; congr 1
  · exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i ↦ by simp
  · rw [Fintype.card_fin]

private lemma singularValueCountGt_div_le_one_sub_svMean_tentMap {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) 𝕜) {M : ℝ} (hM : 0 < M) :
    (singularValueCountGt A M : ℝ) / (n : ℝ) ≤ 1 - svMean (tentMap (0 : ℝ) hM) A := by
  rw [le_sub_iff_add_le, svMean_fin_eq, singularValueCountGt_def, Finset.card_filter, Nat.cast_sum,
    ← add_div, ← Finset.sum_add_distrib]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine (div_le_one (Nat.cast_pos.mpr hn)).mpr
    ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp))
  split_ifs with hi
  · have hdist : M ≤ dist (A.toEuclideanLin.singularValues i) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (A.toEuclideanLin.singularValues_nonneg i)]
      exact hi.le
    rw [tentMap_eq_zero_of_le_dist _ hM hdist, add_zero]
  · rw [zero_add]; exact tentMap_le_one _ _ _

private lemma tendsto_setIntegral_max_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} (hKtop : μ K < ⊤) {h : Ω → ℂ}
    (hm : AEStronglyMeasurable h (μ.restrict K))
    {s : ℝ → ℝ} (hs : ∀ᶠ M in atTop, 0 ≤ s M) {f : Ω → ℝ}
    (hlim : ∀ᵐ x ∂(μ.restrict K), Tendsto (fun M ↦ max 0 (1 - ‖h x‖ * s M)) atTop (𝓝 (f x))) :
    Tendsto (fun M ↦ ∫ x in K, max 0 (1 - ‖h x‖ * s M) ∂μ) atTop (𝓝 (∫ x in K, f x ∂μ)) := by
  have hfin : Fact (μ K < ⊤) := ⟨hKtop⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) hlim
  · exact hs.mono fun M _ ↦ (continuous_const.max
      (continuous_const.sub (continuous_id.mul continuous_const))).comp_aestronglyMeasurable hm.norm
  · refine hs.mono fun M hMs ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (mul_nonneg (norm_nonneg _) hMs))

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} {K : Set Ω} {d : ℕ → ℕ}
  {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {h : Ω → ℂ}

/-- Any matrix sequence possessing a singular-value distribution `{A_N} ~_σ (h, K)` eventually has
strictly positive matrix dimensions `0 < d N`. -/
theorem HasSingularValueDistrib.eventually_pos_dim (hdist : HasSingularValueDistrib μ K d A h) :
    ∀ᶠ N in atTop, 0 < d N := by
  rw [hasSingularValueDistrib_def] at hdist; rcases hdist with ⟨hK0, hKtop, hm, hF⟩
  let ν : Measure Ω := μ.restrict K
  have hexR : ∃ R : ℕ, 0 < ν {x : Ω | ‖h x‖ < (R : ℝ) + 1} := by
    by_contra! hall
    have huniv_eq : (Set.univ : Set Ω) = ⋃ R : ℕ, {x : Ω | ‖h x‖ < (R : ℝ) + 1} := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨R, hR⟩ := exists_nat_gt ‖h x‖; exact ⟨R, hR.trans (lt_add_one _)⟩
    have huniv0 : ν Set.univ = 0 :=
      huniv_eq ▸ measure_iUnion_null fun R ↦ nonpos_iff_eq_zero.mp (hall R)
    exact (by simpa [ν] using hK0 : 0 < ν Set.univ).ne' huniv0
  obtain ⟨R, hR_pos⟩ := hexR
  let ε : ℝ := 2 * ((R : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let F : C_c(ℝ, ℝ) := tentMap (0 : ℝ) hε
  have hsupp : {x : Ω | ‖h x‖ < (R : ℝ) + 1} ⊆ Function.support (fun x ↦ F ‖h x‖) := fun x hx ↦ by
    rw [Function.mem_support]
    have hlt : dist ‖h x‖ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hx' : ‖h x‖ < (R : ℝ) + 1 := hx; dsimp [ε]; linarith
    exact (lt_of_lt_of_le (sub_pos.mpr ((div_lt_one hε).mpr hlt)) (le_max_right 0 _)).ne'
  have hint_pos : 0 < ∫ x in K, F ‖h x‖ ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ tentMap_nonneg 0 hε ‖h x‖)
      (integrableOn_comp_compactlySupported hKtop.ne hm.norm F)]
    exact hR_pos.trans_le (measure_mono hsupp)
  have hlim_pos : 0 < (μ.real K)⁻¹ * ∫ x in K, F ‖h x‖ ∂μ :=
    mul_pos (inv_pos.mpr (ENNReal.toReal_pos hK0.ne' hKtop.ne)) hint_pos
  refine ((hF F).eventually (lt_mem_nhds hlim_pos)).mono fun N hpos ↦ ?_
  rcases Nat.eq_zero_or_pos (d N) with hd0 | hd_pos
  · have : IsEmpty (Fin (d N)) := by rw [hd0]; infer_instance
    rw [svMean_isEmpty] at hpos; exact (lt_irrefl 0 hpos).elim
  · exact hd_pos

/-- Every matrix sequence possessing a singular-value distribution `{A_N} ~_σ (h, K)` is sparsely
unbounded. -/
theorem HasSingularValueDistrib.isSparselyUnbounded (hdist : HasSingularValueDistrib μ K d A h) :
    IsSparselyUnbounded d A := by
  have hd_pos := hdist.eventually_pos_dim
  rw [hasSingularValueDistrib_def] at hdist; rcases hdist with ⟨hK0, hKtop, hm, hF⟩
  have hfin : Fact (μ K < ⊤) := ⟨hKtop⟩
  have hμ_real_pos : 0 < μ.real K := ENNReal.toReal_pos hK0.ne' hKtop.ne
  let r : ℝ → ℝ := fun M ↦ (1 - (μ.real K)⁻¹ * ∫ x in K, max 0 (1 - ‖h x‖ * M⁻¹) ∂μ) + M⁻¹
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hint_tend := tendsto_setIntegral_max_one_sub hKtop hm (s := fun M ↦ M⁻¹)
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hM ↦ inv_nonneg.mpr hM.le) (f := fun _ ↦ 1)
      (ae_of_all _ fun x ↦ by
        have hdiv := (tendsto_const_nhds (x := ‖h x‖)).mul tendsto_inv_atTop_zero
        rw [mul_zero] at hdiv
        simpa using (tendsto_const_nhds (x := (0 : ℝ))).max
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv))
    rw [show ∫ _x in K, (1 : ℝ) ∂μ = μ.real K by simp] at hint_tend
    have hmul : Tendsto (fun M : ℝ ↦ (μ.real K)⁻¹ * ∫ x in K, max 0 (1 - ‖h x‖ * M⁻¹) ∂μ) atTop
        (𝓝 1) := by
      simpa [inv_mul_cancel₀ hμ_real_pos.ne'] using
        (tendsto_const_nhds (x := (μ.real K)⁻¹)).mul hint_tend
    simpa [r] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hmul).add tendsto_inv_atTop_zero
  rw [isSparselyUnbounded_def]; refine ⟨r, hr_tend, fun M hM ↦ ?_⟩
  let g : C_c(ℝ, ℝ) := tentMap (0 : ℝ) hM
  have hg_eq (x : Ω) : g ‖h x‖ = max 0 (1 - ‖h x‖ * M⁻¹) := by simp [g, div_eq_mul_inv]
  have hmean_tend : Tendsto (fun N ↦ 1 - svMean g (A N)) atTop
      (𝓝 (1 - (μ.real K)⁻¹ * ∫ x in K, max 0 (1 - ‖h x‖ * M⁻¹) ∂μ)) := by
    simpa [hg_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hF g)
  obtain ⟨n_M, hn_M⟩ := eventually_atTop.mp (hd_pos.and
    (hmean_tend.eventually (gt_mem_nhds (lt_add_of_pos_right _ (inv_pos.mpr hM)))))
  exact ⟨n_M, fun N hN ↦
    (singularValueCountGt_div_le_one_sub_svMean_tentMap (hn_M N hN).1 (A N) hM).trans
      (hn_M N hN).2.le⟩

private lemma ae_ne_zero_of_isSparselyVanishing (hdist : HasSingularValueDistrib μ K d A h)
    (hsv : IsSparselyVanishing d A) : ∀ᵐ x ∂(μ.restrict K), h x ≠ 0 := by
  have hd_pos := hdist.eventually_pos_dim
  rw [hasSingularValueDistrib_def] at hdist; rcases hdist with ⟨hK0, hKtop, hm, hF⟩
  have hμ_real_pos : 0 < μ.real K := ENNReal.toReal_pos hK0.ne' hKtop.ne
  rw [isSparselyVanishing_def] at hsv; rcases hsv with ⟨r, hr, hM_sv⟩
  have hbound (M : ℝ) (hM : 0 < M) :
      (μ.real K)⁻¹ * ∫ x in K, max 0 (1 - ‖h x‖ * M) ∂μ ≤ r M := by
    have hη : 0 < 1 / M := one_div_pos.mpr hM
    let g : C_c(ℝ, ℝ) := tentMap (0 : ℝ) hη
    have hg_eq (x : Ω) : g ‖h x‖ = max 0 (1 - ‖h x‖ * M) := by simp [g, div_inv_eq_mul]
    obtain ⟨n_M, hn_M⟩ := hM_sv M hM
    have hev_le : ∀ᶠ N in atTop, svMean g (A N) ≤ r M := by
      filter_upwards [hd_pos, eventually_ge_atTop n_M] with N hdN hN
      refine (?_ : svMean g (A N) ≤
          (singularValueCountLt (A N) (1 / M) : ℝ) / (d N : ℝ)).trans (hn_M N hN)
      rw [svMean_fin_eq, singularValueCountLt_def, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      split_ifs with hi
      · exact tentMap_le_one 0 hη _
      · have hdist_ge : 1 / M ≤ dist ((A N).toEuclideanLin.singularValues i) 0 := by
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg ((A N).toEuclideanLin.singularValues_nonneg i)]
          exact not_lt.mp hi
        exact (tentMap_eq_zero_of_le_dist 0 hη hdist_ge).le
    exact le_of_tendsto (by simpa [hg_eq] using hF g) hev_le
  let f₀ : Ω → ℝ := fun x ↦ if h x = 0 then 1 else 0
  have hpt_tend (x : Ω) : Tendsto (fun M : ℝ ↦ max 0 (1 - ‖h x‖ * M)) atTop (𝓝 (f₀ x)) := by
    dsimp [f₀]; by_cases hx : h x = 0
    · simp [hx]
    · simp only [hx, ite_false]
      have hnorm_pos : 0 < ‖h x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 / ‖h x‖)).mono fun M hM ↦ ?_)
      have hge := mul_le_mul_of_nonneg_left hM hnorm_pos.le
      rw [mul_one_div_cancel hnorm_pos.ne'] at hge
      exact (max_eq_left (sub_nonpos.mpr hge)).symm
  have hfin : Fact (μ K < ⊤) := ⟨hKtop⟩
  have hf₀_meas : AEStronglyMeasurable f₀ (μ.restrict K) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k : ℕ ↦ fun x : Ω ↦ max 0 (1 - ‖h x‖ * ((k : ℝ) + 1)))
      (fun _ ↦ (continuous_const.max
        (continuous_const.sub (continuous_id.mul continuous_const))).comp_aestronglyMeasurable
        hm.norm)
      (ae_of_all _ fun x ↦
        (hpt_tend x).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hf₀_int : Integrable f₀ (μ.restrict K) :=
    Integrable.of_bound hf₀_meas 1 (ae_of_all _ fun x ↦ by dsimp [f₀]; split_ifs <;> simp)
  have hint_tend := (tendsto_const_nhds (x := (μ.real K)⁻¹)).mul
    (tendsto_setIntegral_max_one_sub hKtop hm
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hM ↦ hM.le) (ae_of_all _ hpt_tend))
  have hlim_le : (μ.real K)⁻¹ * ∫ x in K, f₀ x ∂μ ≤ 0 :=
    le_of_tendsto_of_tendsto hint_tend hr
      ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ hbound M hM)
  have hf₀_nonneg : 0 ≤ f₀ := fun x ↦ by dsimp [f₀]; split_ifs <;> norm_num
  have hint_zero : ∫ x in K, f₀ x ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg hf₀_nonneg)
    by_contra! hpos; linarith [mul_pos (inv_pos.mpr hμ_real_pos) hpos]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf₀_nonneg hf₀_int).mp hint_zero] with x hx h0
  have hf1 : f₀ x = 1 := by simp [f₀, h0]
  rw [Pi.zero_apply, hf1] at hx; exact one_ne_zero hx

private lemma isSparselyVanishing_of_ae_ne_zero (hdist : HasSingularValueDistrib μ K d A h)
    (hne : ∀ᵐ x ∂(μ.restrict K), h x ≠ 0) : IsSparselyVanishing d A := by
  have hd_pos := hdist.eventually_pos_dim
  rw [hasSingularValueDistrib_def] at hdist; rcases hdist with ⟨_, hKtop, hm, hF⟩
  let r : ℝ → ℝ := fun M ↦ 2 * ((μ.real K)⁻¹ * ∫ x in K, max 0 (1 - ‖h x‖ * (M / 2)) ∂μ) + M⁻¹
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hint_tend := tendsto_setIntegral_max_one_sub hKtop hm (s := fun M ↦ M / 2)
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hM ↦ (half_pos hM).le) (f := fun _ ↦ 0)
      (hne.mono fun x hx ↦ by
        have hnorm_pos : 0 < ‖h x‖ := norm_pos_iff.mpr hx
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop (2 / ‖h x‖)).mono fun M hM ↦ ?_)
        have hge := mul_le_mul_of_nonneg_left hM hnorm_pos.le
        rw [show ‖h x‖ * (2 / ‖h x‖) = 2 by field_simp [hnorm_pos.ne']] at hge
        exact (max_eq_left (sub_nonpos.mpr (by linarith))).symm)
    rw [integral_zero] at hint_tend
    have hmul : Tendsto
        (fun M : ℝ ↦ 2 * ((μ.real K)⁻¹ * ∫ x in K, max 0 (1 - ‖h x‖ * (M / 2)) ∂μ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (μ.real K)⁻¹)).mul hint_tend)
    simpa [r] using hmul.add tendsto_inv_atTop_zero
  rw [isSparselyVanishing_def]; refine ⟨r, hr_tend, fun M hM ↦ ?_⟩
  have hε : 0 < 2 / M := div_pos two_pos hM
  let g : C_c(ℝ, ℝ) := tentMap (0 : ℝ) hε
  have hg_eq (x : Ω) : g ‖h x‖ = max 0 (1 - ‖h x‖ * (M / 2)) := by
    simp only [g, tentMap_apply, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    congr 2; field_simp [hM.ne']
  have hmean_tend : Tendsto (fun N ↦ 2 * svMean g (A N)) atTop
      (𝓝 (2 * ((μ.real K)⁻¹ * ∫ x in K, max 0 (1 - ‖h x‖ * (M / 2)) ∂μ))) := by
    simpa [hg_eq] using (tendsto_const_nhds (x := (2 : ℝ))).mul (hF g)
  obtain ⟨n_M, hn_M⟩ := eventually_atTop.mp (hd_pos.and
    (hmean_tend.eventually (gt_mem_nhds (lt_add_of_pos_right _ (inv_pos.mpr hM)))))
  refine ⟨n_M, fun N hN ↦ (?_ : (singularValueCountLt (A N) (1 / M) : ℝ) / (d N : ℝ) ≤
      2 * svMean g (A N)).trans (hn_M N hN).2.le⟩
  rw [svMean_fin_eq, mul_div_assoc', Finset.mul_sum, singularValueCountLt_def, Finset.card_filter,
    Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs with hi
  · have hdiv_le : dist ((A N).toEuclideanLin.singularValues i) 0 / (2 / M) ≤ 1 / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((A N).toEuclideanLin.singularValues_nonneg i),
        div_le_iff₀ hε]
      exact hi.le.trans_eq (by ring)
    have hg_ge : 1 / 2 ≤ g ((A N).toEuclideanLin.singularValues i) := by
      rw [tentMap_apply]
      exact (by linarith : 1 / 2 ≤ 1 - dist ((A N).toEuclideanLin.singularValues i) 0 / (2 / M)
        ).trans (le_max_right 0 _)
    linarith
  · exact mul_nonneg zero_le_two (tentMap_nonneg 0 hε _)

/-- For any matrix sequence with singular-value distribution `{A_N} ~_σ (h, K)`, `{A_N}` is
sparsely vanishing if and only if `h x ≠ 0` for `μ.restrict K`-almost every `x`. -/
theorem HasSingularValueDistrib.isSparselyVanishing_iff
    (hdist : HasSingularValueDistrib μ K d A h) :
    IsSparselyVanishing d A ↔ ∀ᵐ x ∂(μ.restrict K), h x ≠ 0 :=
  ⟨ae_ne_zero_of_isSparselyVanishing hdist, isSparselyVanishing_of_ae_ne_zero hdist⟩

end DistribConsequences

/-! ### 5. The `*-`Subalgebra of Sparsely Unbounded Matrix Sequences -/

section SparselyUnboundedAlgebra

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The zero matrix sequence is sparsely unbounded. -/
theorem IsSparselyUnbounded.zero (d : ℕ → ℕ) :
    IsSparselyUnbounded d (fun N ↦ (0 : Matrix (Fin (d N)) (Fin (d N)) 𝕜)) := by
  rw [isSparselyUnbounded_iff_rank_add_norm]
  exact ⟨0, tendsto_const_nhds, fun M hM ↦ ⟨0, fun _ _ ↦ ⟨0, 0, by simp [hM.le]⟩⟩⟩

/-- The identity matrix sequence is sparsely unbounded. -/
theorem IsSparselyUnbounded.one (d : ℕ → ℕ) :
    IsSparselyUnbounded d (fun N ↦ (1 : Matrix (Fin (d N)) (Fin (d N)) 𝕜)) := by
  rw [isSparselyUnbounded_iff_rank_add_norm]
  let r : ℝ → ℝ := fun M ↦ if M < 1 then 1 else 0
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun M hM ↦ by simp [r, not_lt.mpr hM])
  refine ⟨r, hr, fun M hM ↦ ⟨0, fun _ _ ↦ ?_⟩⟩
  by_cases hlt : M < 1
  · exact ⟨1, 0, by simp, by simp [r, hlt], by simp [hM.le]⟩
  · exact ⟨0, 1, by simp, by simp [r, hlt], l2_opNorm_one_le.trans (not_lt.mp hlt)⟩

/-- Sum of two sparsely unbounded matrix sequences is sparsely unbounded. -/
theorem IsSparselyUnbounded.add {d : ℕ → ℕ} {A B : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsSparselyUnbounded d A) (hB : IsSparselyUnbounded d B) :
    IsSparselyUnbounded d (fun N ↦ A N + B N) := by
  rw [isSparselyUnbounded_iff_rank_add_norm] at hA hB ⊢
  rcases hA with ⟨rA, hrA, hAs⟩; rcases hB with ⟨rB, hrB, hBs⟩
  have hhalf : Tendsto (fun M : ℝ ↦ M / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  refine ⟨fun M ↦ rA (M / 2) + rB (M / 2),
    by simpa using (hrA.comp hhalf).add (hrB.comp hhalf), fun M hM ↦ ?_⟩
  obtain ⟨nA, hnA⟩ := hAs (M / 2) (half_pos hM); obtain ⟨nB, hnB⟩ := hBs (M / 2) (half_pos hM)
  refine ⟨max nA nB, fun N hN ↦ ?_⟩
  obtain ⟨A_hat, A_tilde, hAEq, hAr, hAn⟩ := hnA N ((le_max_left _ _).trans hN)
  obtain ⟨B_hat, B_tilde, hBEq, hBr, hBn⟩ := hnB N ((le_max_right _ _).trans hN)
  refine ⟨A_hat + B_hat, A_tilde + B_tilde, by rw [hAEq, hBEq]; abel, ?_,
    (norm_add_le _ _).trans ((add_le_add hAn hBn).trans_eq (add_halves M))⟩
  have hcast : ((A_hat + B_hat).rank : ℝ) ≤ (A_hat.rank : ℝ) + (B_hat.rank : ℝ) := by
    exact_mod_cast rank_add_le A_hat B_hat
  linarith [show rA (M / 2) * (d N : ℝ) + rB (M / 2) * (d N : ℝ) =
    (rA (M / 2) + rB (M / 2)) * (d N : ℝ) by ring]

/-- Negation preserves sparse unboundedness. -/
theorem IsSparselyUnbounded.neg {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsSparselyUnbounded d A) : IsSparselyUnbounded d (fun N ↦ -A N) := by
  rw [isSparselyUnbounded_iff_rank_add_norm] at hA ⊢; rcases hA with ⟨r, hr, hAs⟩
  refine ⟨r, hr, fun M hM ↦ ?_⟩
  obtain ⟨n_M, hn_M⟩ := hAs M hM
  refine ⟨n_M, fun N hN ↦ ?_⟩
  obtain ⟨A_hat, A_tilde, hEq, hrank, hnorm⟩ := hn_M N hN
  exact ⟨-A_hat, -A_tilde, by rw [hEq]; abel,
    by simpa [rank_neg] using hrank, by simpa [norm_neg] using hnorm⟩

/-- Scalar multiplication preserves sparse unboundedness. -/
theorem IsSparselyUnbounded.smul {d : ℕ → ℕ} (α : 𝕜) {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsSparselyUnbounded d A) : IsSparselyUnbounded d (fun N ↦ α • A N) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simpa [zero_smul] using IsSparselyUnbounded.zero (𝕜 := 𝕜) d
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    rw [isSparselyUnbounded_iff_rank_add_norm] at hA ⊢; rcases hA with ⟨r, hr, hAs⟩
    refine ⟨fun M ↦ r (M / ‖α‖), hr.comp (tendsto_id.atTop_div_const hα_pos), fun M hM ↦ ?_⟩
    obtain ⟨n_M, hn_M⟩ := hAs (M / ‖α‖) (div_pos hM hα_pos)
    refine ⟨n_M, fun N hN ↦ ?_⟩
    obtain ⟨A_hat, A_tilde, hEq, hrank, hnorm⟩ := hn_M N hN
    refine ⟨α • A_hat, α • A_tilde, by rw [hEq, smul_add],
      (Nat.cast_le.mpr (rank_smul_le α A_hat)).trans hrank, ?_⟩
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hnorm hα_pos.le).trans_eq (mul_div_cancel₀ M hα_pos.ne')

/-- Conjugate transposition preserves sparse unboundedness. -/
theorem IsSparselyUnbounded.conjTranspose {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsSparselyUnbounded d A) : IsSparselyUnbounded d (fun N ↦ (A N)ᴴ) := by
  rw [isSparselyUnbounded_def] at hA ⊢; simpa only [singularValueCountGt_conjTranspose] using hA

/-- Product of two sparsely unbounded matrix sequences is sparsely unbounded. -/
theorem IsSparselyUnbounded.mul {d : ℕ → ℕ} {A B : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsSparselyUnbounded d A) (hB : IsSparselyUnbounded d B) :
    IsSparselyUnbounded d (fun N ↦ A N * B N) := by
  rw [isSparselyUnbounded_iff_rank_add_norm] at hA hB ⊢
  rcases hA with ⟨rA, hrA, hAs⟩; rcases hB with ⟨rB, hrB, hBs⟩
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦
      (le_max_right 0 b).trans
        ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le (Real.sqrt_le_sqrt hx))⟩
  refine ⟨fun M ↦ rA (Real.sqrt M) + rB (Real.sqrt M),
    by simpa using (hrA.comp hsqrt_atTop).add (hrB.comp hsqrt_atTop), fun M hM ↦ ?_⟩
  have hs_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  obtain ⟨nA, hnA⟩ := hAs (Real.sqrt M) hs_pos; obtain ⟨nB, hnB⟩ := hBs (Real.sqrt M) hs_pos
  refine ⟨max nA nB, fun N hN ↦ ?_⟩
  obtain ⟨A_hat, A_tilde, hAEq, hAr, hAn⟩ := hnA N ((le_max_left _ _).trans hN)
  obtain ⟨B_hat, B_tilde, hBEq, hBr, hBn⟩ := hnB N ((le_max_right _ _).trans hN)
  refine ⟨A_hat * B N + A_tilde * B_hat, A_tilde * B_tilde, by
      rw [hAEq, add_mul]; nth_rw 2 [hBEq]; rw [mul_add, add_assoc], ?_,
    (l2_opNorm_mul _ _).trans
      ((mul_le_mul hAn hBn (norm_nonneg _) hs_pos.le).trans_eq (Real.mul_self_sqrt hM.le))⟩
  have hcast : ((A_hat * B N + A_tilde * B_hat).rank : ℝ) ≤
      (A_hat.rank : ℝ) + (B_hat.rank : ℝ) := by
    exact_mod_cast (rank_add_le _ _).trans
      (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))
  linarith [show rA (Real.sqrt M) * (d N : ℝ) + rB (Real.sqrt M) * (d N : ℝ) =
    (rA (Real.sqrt M) + rB (Real.sqrt M)) * (d N : ℝ) by ring]

/-- The unital `*-`subalgebra of sparsely unbounded matrix sequences in
`∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜`. -/
@[expose] def sparselyUnboundedStarSubalgebra (d : ℕ → ℕ) :
    StarSubalgebra 𝕜 (∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) where
  carrier := {A | IsSparselyUnbounded d A}
  mul_mem' hA hB := hA.mul hB
  one_mem' := IsSparselyUnbounded.one d
  add_mem' hA hB := hA.add hB
  zero_mem' := IsSparselyUnbounded.zero d
  algebraMap_mem' α := by
    change IsSparselyUnbounded d (fun N ↦ algebraMap 𝕜 (Matrix (Fin (d N)) (Fin (d N)) 𝕜) α)
    simp_rw [Algebra.algebraMap_eq_smul_one]
    exact (IsSparselyUnbounded.one d).smul α
  star_mem' hA := hA.conjTranspose

/-- Membership in `Matrix.sparselyUnboundedStarSubalgebra` is `Matrix.IsSparselyUnbounded`. -/
@[simp, grind =]
theorem mem_sparselyUnboundedStarSubalgebra {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} :
    A ∈ sparselyUnboundedStarSubalgebra d ↔ IsSparselyUnbounded d A :=
  Iff.rfl

end SparselyUnboundedAlgebra

/-! ### 6. The Two-Sided Ideal of Zero-Distributed Matrix Sequences -/

section ZeroDistribIdeal

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ → ℕ}

private lemma isACS_zero_of_isZeroSingularValueDistrib
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} (hA : IsZeroSingularValueDistrib d A) :
    IsACS d (fun _ _ ↦ 0) A := by
  have hd_pos := ((isZeroSingularValueDistrib_def d A).mp hA).eventually_pos_dim
  rw [isZeroSingularValueDistrib_iff] at hA
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε_pos (m : ℕ) : 0 < ε m := by positivity
  rw [isACS_def]
  refine ⟨ε, ε, tendsto_one_div_nat_add_one, tendsto_one_div_nat_add_one,
    Eventually.of_forall fun m ↦ ?_⟩
  let g : C_c(ℝ, ℝ) := tentMap (0 : ℝ) (hε_pos m)
  have hg_tend : Tendsto (fun N ↦ 1 - svMean g (A N)) atTop (𝓝 0) := by
    have h1 := hA g; rw [tentMap_self] at h1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  obtain ⟨n_m, hn_m⟩ := eventually_atTop.mp
    (hd_pos.and (hg_tend.eventually (gt_mem_nhds (hε_pos m))))
  refine ⟨n_m, fun N hN ↦ ?_⟩
  obtain ⟨hdN, hmeanN⟩ := hn_m N hN.le
  have hcnt : (singularValueCountGt (A N) (ε m) : ℝ) / (d N : ℝ) ≤ ε m :=
    (singularValueCountGt_div_le_one_sub_svMean_tentMap hdN (A N) (hε_pos m)).trans hmeanN.le
  obtain ⟨A_hat, A_tilde, hEq, hrank, hnorm⟩ :=
    exists_rank_add_norm_le_of_singularValueCountGt (A N) (hε_pos m).le
  refine ⟨A_hat, A_tilde, by rw [zero_add, hEq], ?_, hnorm⟩
  have hmul := (div_le_iff₀ (Nat.cast_pos.mpr hdN)).mp hcnt
  exact (Nat.cast_le.mpr hrank).trans (by linarith)

private lemma isZeroSingularValueDistrib_of_isACS_zero_of_eventually_pos
    (hd_pos : ∀ᶠ N in atTop, 0 < d N) {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hacs : IsACS d (fun _ _ ↦ 0) A) : IsZeroSingularValueDistrib d A := by
  rw [isZeroSingularValueDistrib_iff]
  intro F; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨M_F, L_F, hM_F, hL_F, hpert⟩ :=
    abs_svMean_sub_le_of_rank_le (𝕜 := 𝕜) F (by positivity : 0 < δ / 3)
  rw [isACS_def] at hacs; rcases hacs with ⟨c, ω, hc, hω, hev⟩
  have hc_ev : ∀ᶠ m in atTop, M_F * c m < δ / 3 :=
    ((tendsto_const_nhds (x := M_F)).mul hc).eventually
      (by rw [mul_zero]; exact gt_mem_nhds (by positivity : 0 < δ / 3))
  have hω_ev : ∀ᶠ m in atTop, L_F * ω m < δ / 3 :=
    ((tendsto_const_nhds (x := L_F)).mul hω).eventually
      (by rw [mul_zero]; exact gt_mem_nhds (by positivity : 0 < δ / 3))
  obtain ⟨m, ⟨n_m, hn_m⟩, hcm, hωm⟩ := (hev.and (hc_ev.and hω_ev)).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hd_pos
  refine ⟨max (n_m + 1) N₀, fun N hN ↦ ?_⟩
  have hdN : 0 < d N := hN₀ N ((le_max_right _ _).trans hN)
  have hd_real : (0 : ℝ) < d N := Nat.cast_pos.mpr hdN
  obtain ⟨R, N_mat, hEq, hR, hN_op⟩ := hn_m N (by omega)
  have hdiff := hpert hdN hEq (le_refl R.rank) (le_refl ‖N_mat‖)
  rw [show svMean F (0 : Matrix (Fin (d N)) (Fin (d N)) 𝕜) = F 0 by
    rw [svMean_fin_eq]; simp [hd_real.ne']] at hdiff
  have hM_term : M_F * ((R.rank : ℝ) / (d N : ℝ)) ≤ M_F * c m :=
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hd_real).mpr (by simpa [mul_comm] using hR)) hM_F
  have hL_term : L_F * ‖N_mat‖ ≤ L_F * ω m := mul_le_mul_of_nonneg_left hN_op hL_F
  rw [Real.dist_eq]; linarith

/-- For matrix sequences of growing dimension `d N → ∞`, `{A_N} ~_σ 0` if and only if the constant
zero double sequence is an approximating class of sequences for `{A_N}`. -/
theorem isZeroSingularValueDistrib_iff_isACS_zero
    (hd : Tendsto d atTop atTop) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsZeroSingularValueDistrib d A ↔ IsACS d (fun _ _ ↦ 0) A :=
  ⟨isACS_zero_of_isZeroSingularValueDistrib,
    isZeroSingularValueDistrib_of_isACS_zero_of_eventually_pos (hd.eventually_gt_atTop 0)⟩

/-- The zero matrix sequence is zero-distributed whenever `d N → ∞`. -/
theorem IsZeroSingularValueDistrib.zero (hd : Tendsto d atTop atTop) :
    IsZeroSingularValueDistrib d (fun N ↦ (0 : Matrix (Fin (d N)) (Fin (d N)) 𝕜)) :=
  (isZeroSingularValueDistrib_iff_isACS_zero hd _).mpr (isACS_self d _)

/-- Every zero-distributed matrix sequence (`{A_N} ~_σ 0`) is sparsely unbounded. -/
theorem IsZeroSingularValueDistrib.isSparselyUnbounded
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} (hA : IsZeroSingularValueDistrib d A) :
    IsSparselyUnbounded d A :=
  ((isZeroSingularValueDistrib_def d A).mp hA).isSparselyUnbounded

private lemma of_acs_zero {A B : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsZeroSingularValueDistrib d A) (hB : IsACS d (fun _ _ ↦ 0) B) :
    IsZeroSingularValueDistrib d B :=
  isZeroSingularValueDistrib_of_isACS_zero_of_eventually_pos
    ((isZeroSingularValueDistrib_def d A).mp hA).eventually_pos_dim hB

/-- Sum of two zero-distributed matrix sequences is zero-distributed. -/
theorem IsZeroSingularValueDistrib.add {A B : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsZeroSingularValueDistrib d A) (hB : IsZeroSingularValueDistrib d B) :
    IsZeroSingularValueDistrib d (fun N ↦ A N + B N) :=
  of_acs_zero hA (by
    simpa only [add_zero] using
      (isACS_zero_of_isZeroSingularValueDistrib hA).add
        (isACS_zero_of_isZeroSingularValueDistrib hB))

/-- Negation preserves zero singular-value distribution. -/
theorem IsZeroSingularValueDistrib.neg {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsZeroSingularValueDistrib d A) : IsZeroSingularValueDistrib d (fun N ↦ -A N) :=
  of_acs_zero hA (by simpa only [neg_zero] using (isACS_zero_of_isZeroSingularValueDistrib hA).neg)

/-- Scalar multiplication preserves zero singular-value distribution. -/
theorem IsZeroSingularValueDistrib.smul (α : 𝕜) {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsZeroSingularValueDistrib d A) : IsZeroSingularValueDistrib d (fun N ↦ α • A N) :=
  of_acs_zero hA
    (by simpa only [smul_zero] using (isACS_zero_of_isZeroSingularValueDistrib hA).smul α)

/-- Conjugate transposition preserves zero singular-value distribution. -/
theorem IsZeroSingularValueDistrib.conjTranspose {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsZeroSingularValueDistrib d A) : IsZeroSingularValueDistrib d (fun N ↦ (A N)ᴴ) := by
  rw [isZeroSingularValueDistrib_iff] at hA ⊢
  exact fun F ↦ by simpa only [svMean_conjTranspose] using hA F

/-- Left multiplication of a zero-distributed matrix sequence by a sparsely unbounded sequence
yields a zero-distributed sequence. -/
theorem IsZeroSingularValueDistrib.mul_left_of_isSparselyUnbounded
    {A B : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsZeroSingularValueDistrib d A) (hB : IsSparselyUnbounded d B) :
    IsZeroSingularValueDistrib d (fun N ↦ B N * A N) :=
  of_acs_zero hA (by
    simpa only [mul_zero] using (isACS_self d B).mul
      (isACS_zero_of_isZeroSingularValueDistrib hA) hB hA.isSparselyUnbounded)

/-- Right multiplication of a zero-distributed matrix sequence by a sparsely unbounded sequence
yields a zero-distributed sequence. -/
theorem IsZeroSingularValueDistrib.mul_right_of_isSparselyUnbounded
    {A B : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hA : IsZeroSingularValueDistrib d A) (hB : IsSparselyUnbounded d B) :
    IsZeroSingularValueDistrib d (fun N ↦ A N * B N) :=
  of_acs_zero hA (by
    simpa only [zero_mul] using
      (isACS_zero_of_isZeroSingularValueDistrib hA).mul (isACS_self d B)
        hA.isSparselyUnbounded hB)

/-- The two-sided ideal of zero-distributed matrix sequences (`{A_N} ~_σ 0`) inside the
`*-`subalgebra `Matrix.sparselyUnboundedStarSubalgebra d` when `d N → ∞`. -/
def zeroSingularValueDistribIdeal (hd : Tendsto d atTop atTop) :
    TwoSidedIdeal (sparselyUnboundedStarSubalgebra (𝕜 := 𝕜) d) :=
  TwoSidedIdeal.mk'
    {x | IsZeroSingularValueDistrib d (x : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)}
    (IsZeroSingularValueDistrib.zero hd)
    (fun hx hy ↦ hx.add hy)
    (fun hx ↦ hx.neg)
    (fun {x y} (hy : IsZeroSingularValueDistrib d (y : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)) ↦
      hy.mul_left_of_isSparselyUnbounded x.2)
    (fun {x y} (hx : IsZeroSingularValueDistrib d (x : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)) ↦
      hx.mul_right_of_isSparselyUnbounded y.2)

/-- Membership in `Matrix.zeroSingularValueDistribIdeal` is `Matrix.IsZeroSingularValueDistrib`. -/
@[simp, grind =]
theorem mem_zeroSingularValueDistribIdeal (hd : Tendsto d atTop atTop)
    {x : sparselyUnboundedStarSubalgebra (𝕜 := 𝕜) d} :
    x ∈ zeroSingularValueDistribIdeal hd ↔
      IsZeroSingularValueDistrib d (x : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) := by
  simp [zeroSingularValueDistribIdeal]

end ZeroDistribIdeal

end Matrix
