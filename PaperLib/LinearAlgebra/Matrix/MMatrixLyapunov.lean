module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Diagonal Lyapunov Stability Criteria for M-Matrices and Reachable Z-Matrices

This module develops diagonal Lyapunov characterizations for real nonsingular M-matrices,
positive-semidefinite diagonal Lyapunov stability for singular M-matrices admitting a strictly
positive superharmonic vector, and Taussky-type reachable weak row diagonal dominance criteria for
Z-matrices:

1. **Berman–Plemmons diagonal Lyapunov stability**: every real nonsingular M-matrix `A` admits a
   strictly positive diagonal scaling `d` such that `diagonal d * A + Aᵀ * diagonal d` is positive
   definite (and coercively bounded below by `ε • 1` for some `ε > 0`), and conversely a real
   Z-matrix admitting such a positive diagonal scaling is a nonsingular M-matrix.
2. **Semidefinite diagonal Lyapunov stability for M-matrices**: if `A` is an M-matrix admitting
   `x > 0` with `A *ᵥ x ≥ 0`, then there exists `d ≥ 0` (nonzero when `ι` is nonempty,
   `Nonempty ι → ∃ i, 0 < d i`) such that `diagonal d * A + Aᵀ * diagonal d` is positive
   semidefinite.
3. **Reachable Z-matrix criterion**: a real Z-matrix with nonnegative row sums (`0 ≤ ∑ j, A i j`)
   for which every index is reachable from a strictly dominant row along negative
   off-diagonal edges is a nonsingular M-matrix.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses separating diagonal
   Lyapunov stability from unweighted symmetrization `A + Aᵀ`, singular M-matrix `PosSemidef`
   diagonal Lyapunov stability from `PosDef`, and reachable row dominance from weak row
   dominance without reachability.

## Main declarations

* `Matrix.IsNonsingularMMatrix.exists_pos_diagonal_mul_add_transpose_posDef`,
  `Matrix.IsNonsingularMMatrix.exists_pos_diagonal_mul_add_transpose_posDef_and_posSemidef`.
* `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_exists_pos_diagonal`,
  `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_exists_pos_diagonal_sub`.
* `Matrix.IsMMatrix.exists_posSemidef_diagonal_mul_add_transpose`.
* `Matrix.isNonsingularMMatrix_of_isZMatrix_of_rowSum_nonneg_of_reachable`.
* `Matrix.exists_isNonsingularMMatrix_lyapunov_not_uniform_twoByTwo`,
  `Matrix.exists_isSingularMMatrix_posSemidef_diagonal_mul_add_transpose_twoByTwo`,
  `Matrix.exists_isZMatrix_rowSum_nonneg_not_isNonsingularMMatrix_twoByTwo`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Nonsingular M-matrix diagonal Lyapunov theorem -/

section NonsingularLyapunov

section QuadHelpers

variable {ι : Type*} [Fintype ι]

private lemma isZMatrix_diagonal_mul_add_transpose [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d * A + Aᵀ * diagonal d).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  change (diagonal d * A) i j + (Aᵀ * diagonal d) i j ≤ 0
  rw [diagonal_mul, mul_diagonal, transpose_apply]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hd i) (hZ.offDiag_nonpos hij))
    (mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij.symm) (hd j))

private lemma isSymm_diagonal_mul_add_transpose [DecidableEq ι] (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (diagonal d * A + Aᵀ * diagonal d).IsSymm := by
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, diagonal_transpose,
    transpose_transpose, add_comm]

private lemma dotProduct_mulVec_eq_sum_diag_add_offDiag {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (x : ι → ℝ) :
    x ⬝ᵥ (S *ᵥ x) =
      ∑ i, (S *ᵥ v) i * v i * (x i / v i) ^ 2 +
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          (-S i j) * v i * v j * (x i / v i - x j / v j) ^ 2 := by
  let y : ι → ℝ := fun i ↦ x i / v i
  have hxy : ∀ i, x i = v i * y i := fun i ↦ (mul_div_cancel₀ (x i) (hv i).ne').symm
  have hS_symm : ∀ i j, S j i = S i j := fun i j ↦ by simpa using congr_fun₂ hS i j
  have hleft : x ⬝ᵥ (S *ᵥ x) = ∑ i, ∑ j, S i j * v i * v j * (y i * y j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hxy i, hxy j]; ring
  have hdiag_sum : ∑ i, (S *ᵥ v) i * v i * (x i / v i) ^ 2 =
      ∑ i, ∑ j, S i j * v i * v j * y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [y]; ring
  have hquad_id : ∀ i j : ι,
      S i j * v i * v j * y i ^ 2 +
        (1 / 2 : ℝ) * ((-S i j) * v i * v j * (y i - y j) ^ 2) =
      S i j * v i * v j * (y i * y j) +
        (1 / 2 : ℝ) * (S i j * v i * v j * y i ^ 2 - S i j * v i * v j * y j ^ 2) := fun i j ↦ by
    ring
  have hswap_zero :
      ∑ i : ι, ∑ j : ι, (S i j * v i * v j * y i ^ 2 - S i j * v i * v j * y j ^ 2) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have heq : (∑ i : ι, ∑ j : ι, S i j * v i * v j * y j ^ 2) =
        ∑ i : ι, ∑ j : ι, S i j * v i * v j * y i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hS_symm j i]; ring
    linarith
  rw [hleft, hdiag_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm :
      (∑ i : ι, ∑ j : ι,
        (S i j * v i * v j * y i ^ 2 +
          (1 / 2 : ℝ) * ((-S i j) * v i * v j * (x i / v i - x j / v j) ^ 2))) =
      (∑ i : ι, ∑ j : ι, S i j * v i * v j * (y i * y j)) +
        (1 / 2 : ℝ) *
          ∑ i : ι, ∑ j : ι, (S i j * v i * v j * y i ^ 2 - S i j * v i * v j * y j ^ 2) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hquad_id i j
  rw [hterm, hswap_zero, mul_zero, add_zero]

private lemma posDef_of_isSymm_of_isZMatrix_of_pos_mulVec {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (hSZ : S.IsZMatrix) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hSv : ∀ i, 0 < (S *ᵥ v) i) : S.PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr hS, fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_eq_sum_diag_add_offDiag hS hv x]
  have h1 : 0 < ∑ i, (S *ᵥ v) i * v i * (x i / v i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (mul_nonneg (hSv i).le (hv i).le) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact mul_pos (mul_pos (hSv i₀) (hv i₀)) (sq_pos_of_ne_zero (div_ne_zero hi₀ (hv i₀).ne'))
  have h2 : 0 ≤ (1 / 2 : ℝ) *
      ∑ i, ∑ j, (-S i j) * v i * v j * (x i / v i - x j / v j) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (hSZ.offDiag_nonpos hij))
        (hv i).le) (hv j).le) (sq_nonneg _)
  linarith

private lemma posSemidef_of_isSymm_of_isZMatrix_of_nonneg_mulVec {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (hSZ : S.IsZMatrix) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hSv : ∀ i, 0 ≤ (S *ᵥ v) i) : S.PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr hS, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_eq_sum_diag_add_offDiag hS hv x]
  have h1 : 0 ≤ ∑ i, (S *ᵥ v) i * v i * (x i / v i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hSv i) (hv i).le) (sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) *
      ∑ i, ∑ j, (-S i j) * v i * v j * (x i / v i - x j / v j) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (hSZ.offDiag_nonpos hij))
        (hv i).le) (hv j).le) (sq_nonneg _)
  linarith

end QuadHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_pos_vecMul_pos_of_isNonsingularMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ j, 0 < (u ᵥ* A) j := by
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := isNonsingularMMatrix_iff.mp hA
  have hN_abs : N.entrywiseAbs = N := entrywiseAbs_eq_self_of_isEntrywiseNonneg hN
  have hρ_abs : perronRoot N.entrywiseAbs < α := by simpa [hN_abs] using hρ
  obtain ⟨u, hu, huN⟩ := exists_pos_vecMul_lt_of_perronRoot_lt (M := N) (γ := α) hρ_abs
  refine ⟨u, hu, fun j ↦ ?_⟩
  have hj : (u ᵥ* N) j < α * u j := by simpa [hN_abs] using huN j
  have heq : (u ᵥ* (α • (1 : Matrix ι ι ℝ) - N)) j = α * u j - (u ᵥ* N) j := by
    simp [vecMul_sub, vecMul_smul, vecMul_one]
  linarith

private lemma exists_pos_mulVec_pos_of_isNonsingularMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A *ᵥ v) i := by
  have hAT : Aᵀ.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hA.isZMatrix.transpose, hA.isPMatrix.transpose⟩
  obtain ⟨v, hv, hvAT⟩ := exists_pos_vecMul_pos_of_isNonsingularMMatrix hAT
  refine ⟨v, hv, fun i ↦ ?_⟩
  simpa [vecMul_transpose] using hvAT i

/-- **Coercive diagonal Lyapunov stability for nonsingular M-matrices**: every real nonsingular
M-matrix `A` admits `d > 0` and `ε > 0` such that `(diagonal d * A + Aᵀ * diagonal d - ε • 1)` is
positive semidefinite (in particular, `diagonal d * A + Aᵀ * diagonal d` is positive definite). -/
theorem IsNonsingularMMatrix.exists_pos_diagonal_mul_add_transpose_posDef_and_posSemidef
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    ∃ (d : ι → ℝ) (ε : ℝ),
      (∀ i, 0 < d i) ∧ 0 < ε ∧
        (diagonal d * A + Aᵀ * diagonal d).PosDef ∧
        (diagonal d * A + Aᵀ * diagonal d - ε • (1 : Matrix ι ι ℝ)).PosSemidef := by
  obtain ⟨u, hu, huA⟩ := exists_pos_vecMul_pos_of_isNonsingularMMatrix hA
  obtain ⟨v, hv, hAv⟩ := exists_pos_mulVec_pos_of_isNonsingularMMatrix hA
  let d : ι → ℝ := fun i ↦ u i / v i
  have hd : ∀ i, 0 < d i := fun i ↦ div_pos (hu i) (hv i)
  let S : Matrix ι ι ℝ := diagonal d * A + Aᵀ * diagonal d
  have hS : S.IsSymm := isSymm_diagonal_mul_add_transpose A d
  have hSZ : S.IsZMatrix := isZMatrix_diagonal_mul_add_transpose hA.isZMatrix fun i ↦ (hd i).le
  have hdv : diagonal d *ᵥ v = u := by
    ext i; simp [d, mulVec_diagonal, div_mul_cancel₀ _ (hv i).ne']
  have hSv : ∀ i, 0 < (S *ᵥ v) i := fun i ↦ by
    have heq : (S *ᵥ v) i = d i * (A *ᵥ v) i + (u ᵥ* A) i := by
      change ((diagonal d * A + Aᵀ * diagonal d) *ᵥ v) i = d i * (A *ᵥ v) i + (u ᵥ* A) i
      rw [add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, hdv, mulVec_diagonal,
        mulVec_transpose]
    rw [heq]
    exact add_pos (mul_pos (hd i) (hAv i)) (huA i)
  have hPD : S.PosDef := posDef_of_isSymm_of_isZMatrix_of_pos_mulVec hS hSZ hv hSv
  rcases isEmpty_or_nonempty ι with _ | hne
  · refine ⟨d, 1, hd, zero_lt_one, hPD, ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨isHermitian_iff_isSymm.mpr (hS.sub (isSymm_one.smul 1)), fun x ↦ by simp [dotProduct]⟩
  · let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (S *ᵥ v) i / v i
    have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      div_pos (hSv i) (hv i)
    have hSε_symm : (S - ε • (1 : Matrix ι ι ℝ)).IsSymm :=
      hS.sub (isSymm_one.smul ε)
    have hSε_Z : (S - ε • (1 : Matrix ι ι ℝ)).IsZMatrix := by
      rw [isZMatrix_iff]
      intro i j hij
      change S i j - ε * (1 : Matrix ι ι ℝ) i j ≤ 0
      rw [Matrix.one_apply_ne hij, mul_zero, sub_zero]
      exact hSZ.offDiag_nonpos hij
    have hSε_v : ∀ i, 0 ≤ ((S - ε • (1 : Matrix ι ι ℝ)) *ᵥ v) i := fun i ↦ by
      have hle : ε ≤ (S *ᵥ v) i / v i := Finset.inf'_le _ (Finset.mem_univ i)
      have hmul : ε * v i ≤ (S *ᵥ v) i := (le_div_iff₀ (hv i)).mp hle
      simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    exact ⟨d, ε, hd, hε, hPD,
      posSemidef_of_isSymm_of_isZMatrix_of_nonneg_mulVec hSε_symm hSε_Z hv hSε_v⟩

/-- **Diagonal Lyapunov stability for nonsingular M-matrices**: every real nonsingular M-matrix
`A : Matrix ι ι ℝ` admits a strictly positive diagonal weight vector `d` such that
`diagonal d * A + Aᵀ * diagonal d` is positive definite. -/
theorem IsNonsingularMMatrix.exists_pos_diagonal_mul_add_transpose_posDef {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * A + Aᵀ * diagonal d).PosDef := by
  obtain ⟨d, _, hd, _, hPD, _⟩ := hA.exists_pos_diagonal_mul_add_transpose_posDef_and_posSemidef
  exact ⟨d, hd, hPD⟩

private lemma det_pos_of_posDef_diagonal_mul_add_transpose {B : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hPD : (diagonal d * B + Bᵀ * diagonal d).PosDef) : 0 < B.det := by
  let M : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • (1 : Matrix ι ι ℝ) + t • B
  have hcont : Continuous fun t : ℝ ↦ (M t).det :=
    (continuous_matrix fun _ _ ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).matrix_det
  have h0 : 0 < (M 0).det := by simp [M]
  have hM1 : M 1 = B := by ext i j; simp [M]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht hdet ↦ by
    obtain ⟨x, hx, hMx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    have hx_d : 0 < x ⬝ᵥ (diagonal d *ᵥ x) := by
      have hdpd : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd
      simpa using hdpd.dotProduct_mulVec_pos hx
    have hx_B : 0 < x ⬝ᵥ ((diagonal d * B + Bᵀ * diagonal d) *ᵥ x) := by
      simpa using hPD.dotProduct_mulVec_pos hx
    have htr : x ⬝ᵥ ((Bᵀ * diagonal d) *ᵥ x) = x ⬝ᵥ ((diagonal d * B) *ᵥ x) := by
      rw [show Bᵀ * diagonal d = (diagonal d * B)ᵀ by rw [transpose_mul, diagonal_transpose],
        dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    have hx_dB : 0 < x ⬝ᵥ ((diagonal d * B) *ᵥ x) := by
      rw [add_mulVec, dotProduct_add, htr] at hx_B; linarith
    have hzero : x ⬝ᵥ ((diagonal d * M t) *ᵥ x) = 0 := by
      rw [← mulVec_mulVec, hMx, mulVec_zero, dotProduct_zero]
    have hexpand : x ⬝ᵥ ((diagonal d * M t) *ᵥ x) =
        (1 - t) * (x ⬝ᵥ (diagonal d *ᵥ x)) + t * (x ⬝ᵥ ((diagonal d * B) *ᵥ x)) := by
      have hfac : diagonal d * M t = (1 - t) • diagonal d + t • (diagonal d * B) := by
        simp only [M, mul_add]
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
      rw [hfac, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hzero] at hexpand
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · linarith
    · have h1 : 0 ≤ (1 - t) * (x ⬝ᵥ (diagonal d *ᵥ x)) :=
        mul_nonneg (sub_nonneg.mpr ht.2) hx_d.le
      have h2 : 0 < t * (x ⬝ᵥ ((diagonal d * B) *ᵥ x)) := mul_pos htpos hx_dB
      linarith
  by_contra hle; push Not at hle
  have h1 : (M 1).det ≤ 0 := by rwa [hM1]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    ⟨h1, h0.le⟩
  exact hne t ht ht0

private lemma isNonsingularMMatrix_of_isZMatrix_of_posDef_diagonal_mul_add_transpose
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hPD : (diagonal d * A + Aᵀ * diagonal d).PosDef) : A.IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hZ, ?_⟩
  rw [isPMatrix_iff]
  intro s _
  rw [principalMinor_def]
  let As : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  let ds : s → ℝ := fun i ↦ d i.1
  have hds : ∀ i : s, 0 < ds i := fun i ↦ hd i.1
  have hsub : (diagonal d * A + Aᵀ * diagonal d).submatrix
      (Subtype.val : s → ι) Subtype.val =
      diagonal ds * As + Asᵀ * diagonal ds := by
    ext i j
    simp [As, ds]
  have hPDs : (diagonal ds * As + Asᵀ * diagonal ds).PosDef := by
    rw [← hsub]
    exact hPD.submatrix Subtype.val_injective
  exact det_pos_of_posDef_diagonal_mul_add_transpose hds hPDs

/-- **Diagonal Lyapunov characterization of nonsingular M-matrices**: a real square matrix
`A : Matrix ι ι ℝ` is a nonsingular M-matrix if and only if `A` is a Z-matrix and there exists a
strictly positive vector `d : ι → ℝ` such that `diagonal d * A + Aᵀ * diagonal d` is positive
definite. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_exists_pos_diagonal {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔
      A.IsZMatrix ∧ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * A + Aᵀ * diagonal d).PosDef := by
  refine ⟨fun hA ↦ ⟨hA.isZMatrix, hA.exists_pos_diagonal_mul_add_transpose_posDef⟩, ?_⟩
  rintro ⟨hZ, d, hd, hPD⟩
  exact isNonsingularMMatrix_of_isZMatrix_of_posDef_diagonal_mul_add_transpose hZ hd hPD

/-- **Coercive diagonal Lyapunov characterization of nonsingular M-matrices**: `A` is a nonsingular
M-matrix if and only if `A` is a Z-matrix and there exist `d > 0` and `ε > 0` such that
`diagonal d * A + Aᵀ * diagonal d - ε • 1` is positive semidefinite. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_exists_pos_diagonal_sub {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔
      A.IsZMatrix ∧ ∃ (d : ι → ℝ) (ε : ℝ), (∀ i, 0 < d i) ∧ 0 < ε ∧
        (diagonal d * A + Aᵀ * diagonal d - ε • (1 : Matrix ι ι ℝ)).PosSemidef := by
  constructor
  · intro hA
    obtain ⟨d, ε, hd, hε, _, hPSD⟩ :=
      hA.exists_pos_diagonal_mul_add_transpose_posDef_and_posSemidef
    exact ⟨hA.isZMatrix, d, ε, hd, hε, hPSD⟩
  · rintro ⟨hZ, d, ε, hd, hε, hPSD⟩
    have hPD : (diagonal d * A + Aᵀ * diagonal d).PosDef := by
      have heq : diagonal d * A + Aᵀ * diagonal d =
          (diagonal d * A + Aᵀ * diagonal d - ε • (1 : Matrix ι ι ℝ)) +
            ε • (1 : Matrix ι ι ℝ) := by
        abel
      rw [heq]
      exact PosDef.posSemidef_add hPSD (PosDef.one.smul hε)
    exact isNonsingularMMatrix_of_isZMatrix_of_posDef_diagonal_mul_add_transpose hZ hd hPD

end NonsingularLyapunov

/-! ### 2. Semidefinite diagonal Lyapunov stability for M-matrices -/

section MMatrixSemidef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Semidefinite diagonal Lyapunov stability for M-matrices**: if `A : Matrix ι ι ℝ` is an
M-matrix admitting a strictly positive superharmonic vector `x` (`∀ i, 0 < x i` and
`∀ i, 0 ≤ (A *ᵥ x) i`), then there exists a nonnegative vector `d : ι → ℝ` (with `∃ i, 0 < d i`
whenever `ι` is nonempty, so `d ≠ 0`) such that `diagonal d * A + Aᵀ * diagonal d` is positive
semidefinite. -/
theorem IsMMatrix.exists_posSemidef_diagonal_mul_add_transpose {A : Matrix ι ι ℝ}
    (hA : A.IsMMatrix) (hx : ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 ≤ (A *ᵥ x) i) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (Nonempty ι → ∃ i, 0 < d i) ∧
      (diagonal d * A + Aᵀ * diagonal d).PosSemidef := by
  obtain ⟨v, hv, hAv⟩ := hx
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hAn : ∀ n : ℕ, (A + ε n • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix := fun n ↦
    (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hA).2 (ε n) (hε_pos n)
  let An : ℕ → Matrix ι ι ℝ := fun n ↦ A + ε n • (1 : Matrix ι ι ℝ)
  have hAnT_pos : ∀ n : ℕ, (An n)ᵀ.IsNonsingularMMatrix := fun n ↦
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨(hAn n).isZMatrix.transpose, (hAn n).isPMatrix.transpose⟩
  let u_raw : ℕ → ι → ℝ := fun n ↦ (An n)ᵀ⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))
  have hu_raw_pos : ∀ n i, 0 < u_raw n i := fun n i ↦ by
    obtain ⟨α, N, _, hN, hρ, hEq⟩ := isNonsingularMMatrix_iff.mp (hAnT_pos n)
    have hpw : u_raw n i = perronWeight N α i := by
      dsimp only [u_raw]
      rw [perronWeight_def, hEq]
    rw [hpw]
    exact perronWeight_pos hN hρ i
  have hAu_raw : ∀ n, (An n)ᵀ *ᵥ u_raw n = fun _ ↦ (1 : ℝ) := fun n ↦ by
    have hdet : IsUnit (An n)ᵀ.det := (Matrix.isUnit_iff_isUnit_det _).mp (hAnT_pos n).isUnit
    change (An n)ᵀ *ᵥ ((An n)ᵀ⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rcases isEmpty_or_nonempty ι with hemp | hne
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun h ↦ absurd h (not_nonempty_iff.mpr hemp), ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨isHermitian_iff_isSymm.mpr (isSymm_diagonal_mul_add_transpose A _),
      fun w ↦ by simp [dotProduct]⟩
  · let denom : ℕ → ℝ := fun n ↦ ∑ i : ι, u_raw n i
    have hdenom_pos : ∀ n : ℕ, 0 < denom n := fun n ↦
      Finset.sum_pos (fun i _ ↦ hu_raw_pos n i) Finset.univ_nonempty
    let u : ℕ → ι → ℝ := fun n i ↦ u_raw n i / denom n
    have hu_mem : ∀ n : ℕ, u n ∈ Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := fun n i _ ↦ by
      refine ⟨div_nonneg (hu_raw_pos n i).le (hdenom_pos n).le, (div_le_one (hdenom_pos n)).mpr ?_⟩
      exact Finset.single_le_sum (fun j _ ↦ (hu_raw_pos n j).le) (Finset.mem_univ i)
    have hcomp : IsCompact (Set.pi (Set.univ : Set ι) fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨u₀, hu₀_mem, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hu_mem
    have hu₀_nonneg : ∀ i, 0 ≤ u₀ i := fun i ↦ (hu₀_mem i (Set.mem_univ i)).1
    have hu₀_sum : ∑ i : ι, u₀ i = 1 := by
      have hsum_n : ∀ n : ℕ, ∑ i : ι, u n i = 1 := fun n ↦ by
        simp only [u, ← Finset.sum_div]
        exact div_self (hdenom_pos n).ne'
      have hlim_sum : Tendsto (fun n ↦ ∑ i : ι, u (φ n) i) atTop (𝓝 (∑ i : ι, u₀ i)) :=
        tendsto_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).continuousAt.tendsto.comp hlim
      exact tendsto_nhds_unique hlim_sum (by simp [hsum_n])
    have hu₀_vecMul : ∀ j, 0 ≤ (u₀ ᵥ* A) j := fun j ↦ by
      have hAn_u : ∀ n, 0 < (u (φ n) ᵥ* An (φ n)) j := fun n ↦ by
        have heq : (u (φ n) ᵥ* An (φ n)) j = (1 : ℝ) / denom (φ n) := by
          have h1 := congrFun (hAu_raw (φ n)) j
          rw [mulVec_transpose] at h1
          simp only [u, vecMul, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [show ∑ i, u_raw (φ n) i * An (φ n) i j = (u_raw (φ n) ᵥ* An (φ n)) j from rfl, h1]
        rw [heq]
        exact one_div_pos.mpr (hdenom_pos (φ n))
      have hAn_lim : Tendsto (fun n ↦ (u (φ n) ᵥ* An (φ n)) j) atTop (𝓝 ((u₀ ᵥ* A) j)) := by
        have hε_lim : Tendsto (fun n ↦ ε (φ n)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        have hAn_mat : Tendsto (fun n ↦ An (φ n)) atTop (𝓝 A) := by
          have : Tendsto (fun n ↦ A + ε (φ n) • (1 : Matrix ι ι ℝ)) atTop
              (𝓝 (A + (0 : ℝ) • (1 : Matrix ι ι ℝ))) :=
            tendsto_const_nhds.add (hε_lim.smul tendsto_const_nhds)
          simpa [An] using this
        have hAn_ij : ∀ i : ι, Tendsto (fun n ↦ An (φ n) i j) atTop (𝓝 (A i j)) := fun i ↦
          ((continuous_apply j : Continuous fun f : ι → ℝ ↦ f j).comp
            (continuous_apply i : Continuous fun M : Matrix ι ι ℝ ↦ M i)).continuousAt.tendsto.comp
              hAn_mat
        have hterm : ∀ i : ι, Tendsto (fun n ↦ u (φ n) i * An (φ n) i j) atTop
            (𝓝 (u₀ i * A i j)) := fun i ↦
          ((continuous_apply i).continuousAt.tendsto.comp hlim).mul (hAn_ij i)
        simpa [vecMul, dotProduct] using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
      exact ge_of_tendsto hAn_lim (Filter.Eventually.of_forall fun n ↦ (hAn_u n).le)
    let d : ι → ℝ := fun i ↦ u₀ i / v i
    have hd : ∀ i, 0 ≤ d i := fun i ↦ div_nonneg (hu₀_nonneg i) (hv i).le
    have hu₀_pos : ∃ i : ι, 0 < u₀ i := by
      by_contra h
      push Not at h
      have h0 : ∑ i : ι, u₀ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i
      linarith
    have hd_pos : Nonempty ι → ∃ i : ι, 0 < d i := fun _ ↦
      let ⟨i, hi⟩ := hu₀_pos
      ⟨i, div_pos hi (hv i)⟩
    let S : Matrix ι ι ℝ := diagonal d * A + Aᵀ * diagonal d
    have hS : S.IsSymm := isSymm_diagonal_mul_add_transpose A d
    have hSZ : S.IsZMatrix := isZMatrix_diagonal_mul_add_transpose hA.isZMatrix hd
    have hdv : diagonal d *ᵥ v = u₀ := by
      ext i; simp [d, mulVec_diagonal, div_mul_cancel₀ _ (hv i).ne']
    have hSv : ∀ i, 0 ≤ (S *ᵥ v) i := fun i ↦ by
      have heq : (S *ᵥ v) i = d i * (A *ᵥ v) i + (u₀ ᵥ* A) i := by
        change ((diagonal d * A + Aᵀ * diagonal d) *ᵥ v) i = d i * (A *ᵥ v) i + (u₀ ᵥ* A) i
        rw [add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, hdv, mulVec_diagonal,
          mulVec_transpose]
      rw [heq]
      exact add_nonneg (mul_nonneg (hd i) (hAv i)) (hu₀_vecMul i)
    exact ⟨d, hd, hd_pos, posSemidef_of_isSymm_of_isZMatrix_of_nonneg_mulVec hS hSZ hv hSv⟩

end MMatrixSemidef

/-! ### 3. Reachable weak row diagonally dominant Z-matrices -/

section ReachableZMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma rowDomMargin_eq_rowSum_of_isZMatrix_of_diag_nonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) (i : ι) :
    A.rowDomMargin i = ∑ j, A i j := by
  rw [rowDomMargin_def, offDiagRowSum_def, Real.norm_of_nonneg (hdiag i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i), sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Real.norm_of_nonpos (hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm), neg_neg]

private lemma reflTransGen_submatrix_or_exit {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hrow : ∀ i, 0 ≤ ∑ j, A i j) (s : Finset ι) {k i : ι}
    (hpath : Relation.ReflTransGen A.OffDiagAdj i k) (hi : i ∈ s) :
    (∃ r : s, Relation.ReflTransGen (A.submatrix (Subtype.val : s → ι) Subtype.val).OffDiagAdj
        ⟨i, hi⟩ r ∧
      (A.submatrix (Subtype.val : s → ι) Subtype.val).offDiagRowSum r <
        ‖(A.submatrix (Subtype.val : s → ι) Subtype.val) r r‖) ∨
    (∃ hk : k ∈ s,
      Relation.ReflTransGen (A.submatrix (Subtype.val : s → ι) Subtype.val).OffDiagAdj
        ⟨i, hi⟩ ⟨k, hk⟩) := by
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hdiag : ∀ x, 0 ≤ A x x := fun x ↦ by
    have hx := hrow x
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A x j) (Finset.mem_univ x)] at hx
    have hoff : ∑ j ∈ Finset.univ.erase x, A x j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm
    linarith
  induction hpath with
  | refl => exact Or.inr ⟨hi, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    rcases ih with hdone | ⟨hb, hpath_b⟩
    · exact Or.inl hdone
    · by_cases hc : c ∈ s
      · refine Or.inr ⟨hc, hpath_b.tail ?_⟩
        rw [offDiagAdj_iff]
        exact ⟨fun h ↦ hbc.1 (congrArg Subtype.val h), hbc.2⟩
      · refine Or.inl ⟨⟨b, hb⟩, hpath_b, ?_⟩
        have hbc_lt : A b c < 0 := lt_of_le_of_ne (hZ.offDiag_nonpos hbc.1) hbc.2
        have hdiag_b : ‖B ⟨b, hb⟩ ⟨b, hb⟩‖ = A b b := by
          simp [B, Real.norm_of_nonneg (hdiag b)]
        have hoff_b : B.offDiagRowSum ⟨b, hb⟩ + (-A b c) ≤ A.offDiagRowSum b := by
          rw [offDiagRowSum_def, offDiagRowSum_def]
          have hinj : Function.Injective (Subtype.val : s → ι) := Subtype.val_injective
          have hmap_eq : ∑ y ∈ Finset.univ.erase (⟨b, hb⟩ : s), ‖B ⟨b, hb⟩ y‖ =
              ∑ z ∈ (Finset.univ.erase (⟨b, hb⟩ : s)).map ⟨Subtype.val, hinj⟩, ‖A b z‖ := by
            rw [Finset.sum_map]; rfl
          rw [hmap_eq]
          have hdisj : c ∉ (Finset.univ.erase (⟨b, hb⟩ : s)).map ⟨Subtype.val, hinj⟩ := by
            intro hmem
            rcases Finset.mem_map.mp hmem with ⟨y, _, rfl⟩
            exact hc y.2
          have hsub : insert c ((Finset.univ.erase (⟨b, hb⟩ : s)).map ⟨Subtype.val, hinj⟩) ⊆
              Finset.univ.erase b := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_erase.mpr ⟨hbc.1.symm, Finset.mem_univ _⟩
            · rcases Finset.mem_map.mp hz' with ⟨y, hy, rfl⟩
              exact Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩
          have hadd := Finset.sum_insert (f := fun z : ι ↦ ‖A b z‖) hdisj
          have hnorm_bc : ‖A b c‖ = -A b c := Real.norm_of_nonpos hbc_lt.le
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ι ↦ ‖A b z‖) hsub
            fun (_ : ι) _ _ ↦ norm_nonneg _
          rw [hadd, hnorm_bc] at hle
          linarith
        have hdom_b : A.offDiagRowSum b ≤ A b b := by
          have := rowDomMargin_eq_rowSum_of_isZMatrix_of_diag_nonneg hZ hdiag b
          rw [rowDomMargin_def, Real.norm_of_nonneg (hdiag b)] at this
          linarith [hrow b]
        rw [hdiag_b]
        linarith

private lemma isRowDiagDominant_submatrix_of_isZMatrix_of_rowSum_nonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hrow : ∀ i, 0 ≤ ∑ j, A i j) (s : Finset ι) :
    (A.submatrix (Subtype.val : s → ι) Subtype.val).IsRowDiagDominant := by
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hdiag : ∀ x, 0 ≤ A x x := fun x ↦ by
    have hx := hrow x
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A x j) (Finset.mem_univ x)] at hx
    have hoff : ∑ j ∈ Finset.univ.erase x, A x j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm
    linarith
  intro x
  have hsub_off : B.offDiagRowSum x ≤ A.offDiagRowSum x.1 := by
    rw [offDiagRowSum_def, offDiagRowSum_def]
    have hinj : Function.Injective (Subtype.val : s → ι) := Subtype.val_injective
    have hmap : ∑ y ∈ Finset.univ.erase x, ‖B x y‖ =
        ∑ z ∈ (Finset.univ.erase x).map ⟨Subtype.val, hinj⟩, ‖A x.1 z‖ := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦ norm_nonneg _
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩
  have hdom_x : A.offDiagRowSum x.1 ≤ ‖A x.1 x.1‖ := by
    rw [← sub_nonneg, ← rowDomMargin_def,
      rowDomMargin_eq_rowSum_of_isZMatrix_of_diag_nonneg hZ hdiag x.1]
    exact hrow x.1
  exact hsub_off.trans hdom_x

/-- **Taussky reachable Z-matrix criterion**: a real Z-matrix `A` with nonnegative row sums
(`∀ i, 0 ≤ ∑ j, A i j`) such that every index `i` is reachable from some strictly row-dominant
index `k` (`0 < ∑ j, A k j`) via a chain of negative off-diagonal entries `A b a < 0` is a
nonsingular M-matrix. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_rowSum_nonneg_of_reachable {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hrow : ∀ i, 0 ≤ ∑ j, A i j)
    (hreach : ∀ i : ι, ∃ k : ι,
      0 < ∑ j, A k j ∧ Relation.ReflTransGen (fun a b ↦ A b a < 0) k i) :
    A.IsNonsingularMMatrix := by
  have hdiag : ∀ i, 0 ≤ A i i := fun i ↦ by
    have hi := hrow i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)] at hi
    have hoff : ∑ j ∈ Finset.univ.erase i, A i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm
    linarith
  have hreach_adj : ∀ i : ι, ∃ k : ι,
      Relation.ReflTransGen A.OffDiagAdj i k ∧ A.offDiagRowSum k < ‖A k k‖ := by
    intro i
    obtain ⟨k, hk_pos, hpath⟩ := hreach i
    have hpath_adj : Relation.ReflTransGen A.OffDiagAdj i k := by
      clear hk_pos
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        have hne : c ≠ b := fun hcb ↦ by subst hcb; linarith [hdiag c]
        exact Relation.ReflTransGen.head (offDiagAdj_iff.mpr ⟨hne, hbc.ne⟩) ih
    refine ⟨k, hpath_adj, ?_⟩
    have hm := rowDomMargin_eq_rowSum_of_isZMatrix_of_diag_nonneg hZ hdiag k
    rw [rowDomMargin_def] at hm
    linarith
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hZ, ?_⟩
  rw [isPMatrix_iff]
  intro s _
  rw [principalMinor_def]
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hBdom : B.IsRowDiagDominant :=
    isRowDiagDominant_submatrix_of_isZMatrix_of_rowSum_nonneg hZ hrow s
  have hB_diag : ∀ x : s, 0 ≤ B x x := fun x ↦ hdiag x.1
  have hBreach : ∀ x : s, ∃ r : s, Relation.ReflTransGen B.OffDiagAdj x r ∧
      B.offDiagRowSum r < ‖B r r‖ := by
    intro x
    obtain ⟨k, hpath, hstrict⟩ := hreach_adj x.1
    rcases reflTransGen_submatrix_or_exit hZ hrow s hpath x.2 with hdone | ⟨hk, hpath_k⟩
    · exact hdone
    · refine ⟨⟨k, hk⟩, hpath_k, ?_⟩
      have hoff_le : B.offDiagRowSum ⟨k, hk⟩ ≤ A.offDiagRowSum k := by
        rw [offDiagRowSum_def, offDiagRowSum_def]
        have hinj : Function.Injective (Subtype.val : s → ι) := Subtype.val_injective
        have hmap : ∑ y ∈ Finset.univ.erase (⟨k, hk⟩ : s), ‖B ⟨k, hk⟩ y‖ =
            ∑ z ∈ (Finset.univ.erase (⟨k, hk⟩ : s)).map ⟨Subtype.val, hinj⟩, ‖A k z‖ := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦ norm_nonneg _
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩
      exact hoff_le.trans_lt hstrict
  let M : ℝ → Matrix s s ℝ := fun t ↦ (1 - t) • (1 : Matrix s s ℝ) + t • B
  have hcont : Continuous fun t : ℝ ↦ (M t).det :=
    (continuous_matrix fun _ _ ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).matrix_det
  have h0 : 0 < (M 0).det := by simp [M]
  have hM1 : M 1 = B := by ext x y; simp [M]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [hM1]
      exact det_ne_zero_of_isRowDiagDominant_of_reachable hBdom hBreach
    · have hMt_dom : (M t).IsStrictlyRowDiagDominant := fun x ↦ by
        have hdiag_t : (M t) x x = (1 - t) + t * B x x := by
          change (1 - t) * (1 : Matrix s s ℝ) x x + t * B x x = (1 - t) + t * B x x
          rw [one_apply_eq, mul_one]
        have hdiag_nn : 0 ≤ (M t) x x := by
          rw [hdiag_t]
          exact add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (hB_diag x))
        have hoff_t : (M t).offDiagRowSum x = t * B.offDiagRowSum x := by
          rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          change ‖(1 - t) * (1 : Matrix s s ℝ) x y + t * B x y‖ = t * ‖B x y‖
          rw [one_apply_ne hxy, mul_zero, zero_add, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg ht.1, Real.norm_eq_abs]
        rw [Real.norm_eq_abs, abs_of_nonneg hdiag_nn, hdiag_t, hoff_t]
        have hmul : t * B.offDiagRowSum x ≤ t * ‖B x x‖ :=
          mul_le_mul_of_nonneg_left (hBdom x) ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg (hB_diag x)] at hmul
        linarith
      exact hMt_dom.det_ne_zero
  by_contra hle; push Not at hle
  have h1 : (M 1).det ≤ 0 := by rwa [hM1]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    ⟨h1, h0.le⟩
  exact hne t ht ht0

end ReachableZMatrix

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finTwo_proper_nonempty_eq {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Non-vacuity witness: `![![2, -1], ![-3, 2]]` is a nonsingular M-matrix that fails
`(A + Aᵀ).PosDef`, yet admits a positive diagonal scaling `d = ![3, 1]` making
`diagonal d * A + Aᵀ * diagonal d` positive definite. -/
theorem exists_isNonsingularMMatrix_lyapunov_not_uniform_twoByTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      A.IsNonsingularMMatrix ∧ ¬ (A + Aᵀ).PosDef ∧
        (∀ i, 0 < d i) ∧ (diagonal d * A + Aᵀ * diagonal d).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-3, 2]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hP : A.IsPMatrix := by
    rw [isPMatrix_iff]; intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu; rw [principalMinor_univ, det_fin_two]; norm_num [A]
    · rcases finTwo_proper_nonempty_eq hs hsu with rfl | rfl <;> simp [principalMinor_singleton, A]
  have hM : A.IsNonsingularMMatrix := isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩
  have hnot : ¬ (A + Aᵀ).PosDef := fun hpd ↦ by
    have hdet := hpd.det_pos
    rw [det_fin_two] at hdet
    norm_num [A] at hdet
  let d : Fin 2 → ℝ := ![3, 1]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hPD : (diagonal d * A + Aᵀ * diagonal d).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_diagonal_mul_add_transpose A d), fun x hx ↦ ?_⟩
    have hq : star x ⬝ᵥ ((diagonal d * A + Aᵀ * diagonal d) *ᵥ x) =
        12 * (x 0 - (1 / 2 : ℝ) * x 1) ^ 2 + x 1 ^ 2 := by
      simp [A, d, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
      rw [hx1]
      nlinarith [sq_pos_of_ne_zero hx0]
    · nlinarith [sq_nonneg (x 0 - (1 / 2 : ℝ) * x 1), sq_pos_of_ne_zero hx1]
  exact ⟨A, d, hM, hnot, hd, hPD⟩

/-- Sharpness witness for `Matrix.IsMMatrix.exists_posSemidef_diagonal_mul_add_transpose`:
`![![1, -1], ![-1, 1]]` is a singular M-matrix with positive superharmonic vector `![1, 1]` and
positive diagonal scaling `![1, 1]` making `diagonal d * A + Aᵀ * diagonal d` positive semidefinite
(though not positive definite). -/
theorem exists_isSingularMMatrix_posSemidef_diagonal_mul_add_transpose_twoByTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      A.IsSingularMMatrix ∧ (∀ i, 0 < d i) ∧
        (diagonal d * A + Aᵀ * diagonal d).PosSemidef ∧
        ¬ (diagonal d * A + Aᵀ * diagonal d).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hker : A *ᵥ ![1, 1] = 0 := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hpos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hsing : A.IsSingularMMatrix :=
    hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨_, hpos, hker⟩
  let d : Fin 2 → ℝ := fun _ ↦ 1
  have hPSD : (diagonal d * A + Aᵀ * diagonal d).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_diagonal_mul_add_transpose A d), fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ ((diagonal d * A + Aᵀ * diagonal d) *ᵥ x) = 2 * (x 0 - x 1) ^ 2 := by
      simp [A, d, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hnotPD : ¬ (diagonal d * A + Aᵀ * diagonal d).PosDef := fun hpd ↦ by
    have hdet := hpd.det_pos
    rw [det_fin_two] at hdet
    norm_num [A, d, diagonal_mul, mul_diagonal] at hdet
  exact ⟨A, d, hsing, fun _ ↦ zero_lt_one, hPSD, hnotPD⟩

/-- Sharpness witness for `Matrix.isNonsingularMMatrix_of_isZMatrix_of_rowSum_nonneg_of_reachable`:
the block-diagonal matrix `![![1, 0], ![0, 0]]` is a Z-matrix with nonnegative row sums where index
`0` has positive row sum, yet index `1` is not reachable from `0` and the matrix fails
`IsNonsingularMMatrix`. -/
theorem exists_isZMatrix_rowSum_nonneg_not_isNonsingularMMatrix_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsZMatrix ∧ (∀ i, 0 ≤ ∑ j, A i j) ∧ (0 < ∑ j, A 0 j) ∧ ¬ A.IsNonsingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hrow : ∀ i : Fin 2, 0 ≤ ∑ j, A i j := fun i ↦ by
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  have h0 : 0 < ∑ j, A 0 j := by norm_num [A, Fin.sum_univ_two]
  have hnot : ¬ A.IsNonsingularMMatrix := fun hns ↦ by
    have h11 := hns.isPMatrix.diag_pos 1
    norm_num [A] at h11
  exact ⟨A, hZ, hrow, h0, hnot⟩

end Witnesses

end Matrix
