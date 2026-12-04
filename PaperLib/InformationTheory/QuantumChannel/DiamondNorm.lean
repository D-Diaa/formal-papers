module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNorm
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
import PaperLib.InformationTheory.QuantumChannel.KrausStinespring
import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNormSDP
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Singular-Value Perturbation, Trace-Norm Contractivity, and the Quantum Channel Diamond Norm

Singular-value rank and Weyl perturbation inequalities, Schatten-`1` identities and identification
with `Matrix.traceNorm`, and the induced trace norm (`QuantumChannel.inducedTraceNorm`) over an
`RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), together with `ℂ`-linear quantum-channel (`IsCPTP`)
trace-norm contractivity, arbitrary-ancilla stabilization, general submultiplicativity,
tensor-stabilization invariance, and two-qubit transpose separation built on
`PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.{Defs,DiamondNorm,DiamondNormSDP}` under
standard Lean axioms.

## Main declarations

- **Singular-value rank, Weyl perturbation, and Schatten-`1` identities (`namespace Matrix`)**:
  `Matrix.singularValues_toEuclideanLin_eq_zero_iff_rank_le`,
  `Matrix.singularValues_toEuclideanLin_pos_iff_lt_rank`,
  `Matrix.ncard_singularValues_pos_eq_rank`, `Matrix.card_filter_singularValues_pos_eq_rank`,
  `Matrix.abs_singularValues_toEuclideanLin_sub_le_opNorm`,
  `Matrix.abs_singularValues_toEuclideanLin_sub_le_schattenNorm_one`,
  `Matrix.ncard_singularValues_gt_le_rank_of_opNorm_le`,
  `Matrix.card_filter_singularValues_gt_le_rank_of_opNorm_le`,
  `Matrix.ncard_singularValues_gt_le_rank_of_schattenNorm_one_le`,
  `Matrix.card_filter_singularValues_gt_le_rank_of_schattenNorm_one_le`,
  `Matrix.ncard_singularValues_gt_le_rank`, `Matrix.card_filter_singularValues_gt_le_rank`,
  `Matrix.schattenNorm_one_of_posSemidef`, `Matrix.schattenNorm_one_blockDilation`,
  `Matrix.schattenNorm_one_vecMulVec`,
  `Matrix.exists_orthonormal_eq_sum_singularValues_smul_vecMulVec`,
  `Matrix.schattenNorm_one_transpose`, `Matrix.schattenNorm_one_eq_traceNorm`.
- **Trace-norm contractivity and induced trace norm (`namespace QuantumChannel`)**:
  `QuantumChannel.IsCPTP.schattenNorm_one_apply_le`,
  `QuantumChannel.inducedTraceNorm`, `QuantumChannel.inducedTraceNorm_def`,
  `QuantumChannel.inducedTraceNorm_nonneg`, `QuantumChannel.le_inducedTraceNorm_of_le_one`,
  `QuantumChannel.inducedTraceNorm_le_iff`,
  `QuantumChannel.schattenNorm_one_apply_le_inducedTraceNorm`,
  `QuantumChannel.inducedTraceNorm_le_of_forall_le`, `QuantumChannel.inducedTraceNorm_zero`,
  `QuantumChannel.inducedTraceNorm_eq_zero_iff`, `QuantumChannel.inducedTraceNorm_smul`,
  `QuantumChannel.inducedTraceNorm_neg`, `QuantumChannel.inducedTraceNorm_add_le`,
  `QuantumChannel.inducedTraceNorm_sub_le`, `QuantumChannel.inducedTraceNorm_comp_le`,
  `QuantumChannel.IsCPTP.inducedTraceNorm_le_one`, `QuantumChannel.IsCPTP.inducedTraceNorm_eq_one`.
- **Diamond norm, ancilla stabilization, and transpose separation (`namespace QuantumChannel`)**:
  `QuantumChannel.diamondNorm_eq_inducedTraceNorm`,
  `QuantumChannel.tensorId_kronecker_one_mul_mul`,
  `QuantumChannel.schattenNorm_one_tensorId_apply_le`,
  `QuantumChannel.inducedTraceNorm_tensorId_le_diamondNorm`,
  `QuantumChannel.schattenNorm_one_apply_le_diamondNorm`,
  `QuantumChannel.inducedTraceNorm_le_diamondNorm`, `QuantumChannel.diamondNorm_eq_iSup_nat`,
  `QuantumChannel.diamondNorm_sub_le`, `QuantumChannel.diamondNorm_comp_le_general`,
  `QuantumChannel.diamondNorm_tensorId_le`, `QuantumChannel.diamondNorm_tensorId`,
  `QuantumChannel.IsCPTP.diamondNorm_le_one`,
  `QuantumChannel.diamondNorm_comp_sub_comp_le_of_isCPTP`,
  `QuantumChannel.inducedTraceNorm_transposeMap`,
  `QuantumChannel.inducedTraceNorm_transposeMap_fin_two`,
  `QuantumChannel.exists_inducedTraceNorm_lt_diamondNorm_fin_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator ENNReal

/-! ### 1. Singular-Value Rank, Weyl Perturbation, and Schatten-`1` Identities -/

namespace Matrix

section SingularValueRankAndPerturbation

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The `k`-th decreasing singular value of `A : Matrix m n 𝕜` vanishes if and only if
`A.rank ≤ k`. -/
theorem singularValues_toEuclideanLin_eq_zero_iff_rank_le (A : Matrix m n 𝕜) (k : ℕ) :
    A.toEuclideanLin.singularValues k = 0 ↔ A.rank ≤ k := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- The `k`-th decreasing singular value of `A : Matrix m n 𝕜` is strictly positive if and only if
`k < A.rank`. -/
theorem singularValues_toEuclideanLin_pos_iff_lt_rank (A : Matrix m n 𝕜) (k : ℕ) :
    0 < A.toEuclideanLin.singularValues k ↔ k < A.rank :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦
      ((singularValues_toEuclideanLin_eq_zero_iff_rank_le A k).mpr hle).not_gt h,
    fun h ↦ lt_of_le_of_ne (A.toEuclideanLin.singularValues_nonneg k) fun h0 ↦
      ((singularValues_toEuclideanLin_eq_zero_iff_rank_le A k).mp h0.symm).not_gt h⟩

/-- The number of strictly positive singular values of `A : Matrix m n 𝕜` equals `A.rank`. -/
theorem ncard_singularValues_pos_eq_rank (A : Matrix m n 𝕜) :
    {k : ℕ | 0 < A.toEuclideanLin.singularValues k}.ncard = A.rank := by
  have hset : {k : ℕ | 0 < A.toEuclideanLin.singularValues k} = ↑(Finset.range A.rank) := by
    ext k
    simp [singularValues_toEuclideanLin_pos_iff_lt_rank]
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

/-- Filtering `Fin (Fintype.card n)` by strictly positive singular values has cardinality
`A.rank`. -/
theorem card_filter_singularValues_pos_eq_rank (A : Matrix m n 𝕜) :
    (Finset.univ.filter fun k : Fin (Fintype.card n) ↦
      0 < A.toEuclideanLin.singularValues k).card = A.rank := by
  have hle : A.rank ≤ Fintype.card n := A.rank_le_card_width
  have himg : Finset.image Fin.val
      (Finset.univ.filter fun k : Fin (Fintype.card n) ↦
        0 < A.toEuclideanLin.singularValues k) = Finset.range A.rank := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      singularValues_toEuclideanLin_pos_iff_lt_rank, Finset.mem_range]
    exact ⟨fun ⟨_, hk, hval⟩ ↦ hval ▸ hk, fun hr ↦ ⟨⟨r, hr.trans_le hle⟩, hr, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma abs_max_zero_sub_max_zero_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    exact ⟨by linarith [le_abs_self (x - y), neg_abs_le (x - y)],
      by linarith [le_abs_self (x - y), neg_abs_le (x - y)]⟩
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    exact ⟨by linarith [le_abs_self (x - y), neg_abs_le (x - y)],
      by linarith [le_abs_self (x - y), neg_abs_le (x - y)]⟩
  · simp [max_eq_left hx, max_eq_left hy]

/-- **Mirsky–Weyl singular-value perturbation inequality**: for rectangular matrices
`A B : Matrix m n 𝕜` and every index `k : ℕ`,
`|σ_k(A) - σ_k(B)| ≤ ‖A - B‖` in Euclidean operator norm. -/
theorem abs_singularValues_toEuclideanLin_sub_le_opNorm (A B : Matrix m n 𝕜) (k : ℕ) :
    |A.toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤ ‖A - B‖ := by
  classical
  rcases lt_or_ge k (Fintype.card (m ⊕ n)) with hk | hk
  · let k' : Fin (Fintype.card (m ⊕ n)) := ⟨k, hk⟩
    rw [← max_eigenvalues₀_blockDilation_zero_eq_singularValues A k',
      ← max_eigenvalues₀_blockDilation_zero_eq_singularValues B k']
    have hsub : blockDilation A - blockDilation B = blockDilation (A - B) := by
      ext (i | i) (j | j) <;> simp
    calc
      |max ((isHermitian_blockDilation A).eigenvalues₀ k') 0 -
          max ((isHermitian_blockDilation B).eigenvalues₀ k') 0|
        ≤ |(isHermitian_blockDilation A).eigenvalues₀ k' -
            (isHermitian_blockDilation B).eigenvalues₀ k'| :=
          abs_max_zero_sub_max_zero_le _ _
      _ ≤ ‖blockDilation A - blockDilation B‖ :=
          (isHermitian_blockDilation A).abs_eigenvalues₀_sub_le_norm
            (isHermitian_blockDilation B) k'
      _ = ‖A - B‖ := by rw [hsub, l2_opNorm_blockDilation]
  · have hkn : Fintype.card n ≤ k := by
      rw [Fintype.card_sum] at hk
      omega
    rw [A.toEuclideanLin.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace]),
      B.toEuclideanLin.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace]),
      sub_self, abs_zero]
    exact norm_nonneg _

/-- Singular-value perturbation bounded by the Schatten-`1` (trace/nuclear) norm:
`|σ_k(A) - σ_k(B)| ≤ schattenNorm 1 (A - B)`. -/
theorem abs_singularValues_toEuclideanLin_sub_le_schattenNorm_one (A B : Matrix m n 𝕜) (k : ℕ) :
    |A.toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤
      schattenNorm 1 (A - B) :=
  (abs_singularValues_toEuclideanLin_sub_le_opNorm A B k).trans
    (l2_opNorm_le_schattenNorm one_pos (A - B))

/-- **Perturbed singular-value threshold rank bound**: if `‖A - B‖ ≤ δ`, the number of singular
values of `A` strictly exceeding `δ` is at most `B.rank`. -/
theorem ncard_singularValues_gt_le_rank_of_opNorm_le {A B : Matrix m n 𝕜} {δ : ℝ}
    (hAB : ‖A - B‖ ≤ δ) :
    {k : ℕ | δ < A.toEuclideanLin.singularValues k}.ncard ≤ B.rank := by
  rw [← ncard_singularValues_pos_eq_rank B]
  have hfin : {k : ℕ | 0 < B.toEuclideanLin.singularValues k}.Finite := by
    refine (Finset.range B.rank).finite_toSet.subset fun k hk ↦ ?_
    simpa [singularValues_toEuclideanLin_pos_iff_lt_rank] using hk
  refine Set.ncard_le_ncard (fun k hk ↦ ?_) hfin
  simp only [Set.mem_ofPred_eq] at hk ⊢
  have hpert := (abs_singularValues_toEuclideanLin_sub_le_opNorm A B k).trans hAB
  linarith [(abs_le.mp hpert).2]

/-- `Fin`-indexed version of `Matrix.ncard_singularValues_gt_le_rank_of_opNorm_le`: if
`‖A - B‖ ≤ δ`, then at most `B.rank` indices `k : Fin (Fintype.card n)` satisfy `δ < σ_k(A)`. -/
theorem card_filter_singularValues_gt_le_rank_of_opNorm_le {A B : Matrix m n 𝕜} {δ : ℝ}
    (hAB : ‖A - B‖ ≤ δ) :
    (Finset.univ.filter fun k : Fin (Fintype.card n) ↦
      δ < A.toEuclideanLin.singularValues k).card ≤ B.rank := by
  rw [← card_filter_singularValues_pos_eq_rank B]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  have hpert := (abs_singularValues_toEuclideanLin_sub_le_opNorm A B k).trans hAB
  linarith [(abs_le.mp hpert).2]

/-- Perturbed singular-value threshold rank bound under a Schatten-`1` error bound
`schattenNorm 1 (A - B) ≤ δ`. -/
theorem ncard_singularValues_gt_le_rank_of_schattenNorm_one_le {A B : Matrix m n 𝕜} {δ : ℝ}
    (hAB : schattenNorm 1 (A - B) ≤ δ) :
    {k : ℕ | δ < A.toEuclideanLin.singularValues k}.ncard ≤ B.rank :=
  ncard_singularValues_gt_le_rank_of_opNorm_le
    ((l2_opNorm_le_schattenNorm one_pos (A - B)).trans hAB)

/-- `Fin`-indexed threshold rank bound under `schattenNorm 1 (A - B) ≤ δ`. -/
theorem card_filter_singularValues_gt_le_rank_of_schattenNorm_one_le {A B : Matrix m n 𝕜} {δ : ℝ}
    (hAB : schattenNorm 1 (A - B) ≤ δ) :
    (Finset.univ.filter fun k : Fin (Fintype.card n) ↦
      δ < A.toEuclideanLin.singularValues k).card ≤ B.rank :=
  card_filter_singularValues_gt_le_rank_of_opNorm_le
    ((l2_opNorm_le_schattenNorm one_pos (A - B)).trans hAB)

/-- For any nonnegative threshold `0 ≤ ε`, at most `A.rank` singular values of `A` strictly exceed
`ε`. -/
theorem ncard_singularValues_gt_le_rank (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    {k : ℕ | ε < A.toEuclideanLin.singularValues k}.ncard ≤ A.rank := by
  rw [← ncard_singularValues_pos_eq_rank A]
  have hfin : {k : ℕ | 0 < A.toEuclideanLin.singularValues k}.Finite := by
    refine (Finset.range A.rank).finite_toSet.subset fun k hk ↦ ?_
    simpa [singularValues_toEuclideanLin_pos_iff_lt_rank] using hk
  exact Set.ncard_le_ncard (fun k hk ↦ lt_of_le_of_lt hε hk) hfin

/-- `Fin`-indexed threshold rank bound: for `0 ≤ ε`, at most `A.rank` indices
`k : Fin (Fintype.card n)` satisfy `ε < σ_k(A)`. -/
theorem card_filter_singularValues_gt_le_rank (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    (Finset.univ.filter fun k : Fin (Fintype.card n) ↦
      ε < A.toEuclideanLin.singularValues k).card ≤ A.rank := by
  rw [← card_filter_singularValues_pos_eq_rank A]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_le_of_lt hε hk

end SingularValueRankAndPerturbation

section SchattenOneIdentities

private lemma schattenNorm_one_eq_tauCeti_schatten {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) :
    schattenNorm 1 Y =
      TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜
        (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) 1 Y.toEuclideanLin := by
  simpa using schattenNorm_eq_tauCeti_schatten (p := (1 : ℝ≥0∞)) ENNReal.one_ne_top Y

/-- For a positive semidefinite matrix `A : Matrix n n 𝕜`, the Schatten-`1` norm equals
`RCLike.re A.trace`. -/
theorem schattenNorm_one_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    schattenNorm 1 A = RCLike.re A.trace := by
  rw [schattenNorm_one]
  conv_rhs => rw [hA.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  refine Fintype.sum_equiv
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _ fun k ↦ ?_
  rw [RCLike.ofReal_re, hA.isHermitian.eigenvalues_apply_equivOfCardEq,
    singularValues_toEuclideanLin_of_posSemidef hA k]

/-- The Schatten-`1` norm of the Jordan–Wielandt block dilation `blockDilation X` is twice the
Schatten-`1` norm of `X`. -/
theorem schattenNorm_one_blockDilation {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n 𝕜) :
    schattenNorm 1 (blockDilation X) = 2 * schattenNorm 1 X := by
  rw [schattenNorm_one_eq_tauCeti_schatten (blockDilation X),
    schattenNorm_one_eq_tauCeti_schatten X, TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    TauCeti.UnitarilyInvariantSeminorm.schatten_one]
  exact nuclear_toEuclideanLin_blockDilation X

private lemma schattenNorm_one_eq_schattenNorm_two_of_rank_le_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n 𝕜} (hA : A.rank ≤ 1) :
    schattenNorm 1 A = schattenNorm 2 A := by
  refine (sq_eq_sq₀ (schattenNorm_nonneg 1 A) (schattenNorm_nonneg 2 A)).mp ?_
  rw [schattenNorm_one, schattenNorm_two_sq]
  rcases isEmpty_or_nonempty n with hn | hn
  · have h0 : IsEmpty (Fin (Fintype.card n)) := by simp [Fintype.card_eq_zero]
    simp
  · let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
    have hzero : ∀ i : Fin (Fintype.card n), i ≠ i₀ → A.toEuclideanLin.singularValues i = 0 := by
      intro i hi
      have hpos : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr fun hval ↦ hi (Fin.ext hval)
      exact (singularValues_toEuclideanLin_eq_zero_iff_rank_le A i).mpr (hA.trans hpos)
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hzero i hi)
        (fun h ↦ absurd (Finset.mem_univ i₀) h),
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hzero i hi]; simp)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]

/-- The Schatten-`1` norm of a rank-one outer product `vecMulVec u (star v)` equals the product of
Euclidean vector norms `‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖`. -/
theorem schattenNorm_one_vecMulVec {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (u : m → 𝕜) (v : n → 𝕜) :
    schattenNorm 1 (vecMulVec u (star v)) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [schattenNorm_one_eq_schattenNorm_two_of_rank_le_one (rank_vecMulVec_le u (star v))]
  refine (sq_eq_sq₀ (schattenNorm_nonneg 2 _) (by positivity)).mp ?_
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul_sum]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply,
    Pi.star_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hnorm : star (u i * star (v j)) * (u i * star (v j)) =
      ((‖u i‖ ^ 2 * ‖v j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [star_mul, star_star]
    calc
      v j * star (u i) * (u i * star (v j))
        = (u i * star (u i)) * (v j * star (v j)) := by ring
      _ = ((‖u i‖ ^ 2 : ℝ) : 𝕜) * ((‖v j‖ ^ 2 : ℝ) : 𝕜) := by
          rw [RCLike.star_def, RCLike.mul_conj, RCLike.mul_conj, RCLike.ofReal_pow,
            RCLike.ofReal_pow]
      _ = ((‖u i‖ ^ 2 * ‖v j‖ ^ 2 : ℝ) : 𝕜) := (RCLike.ofReal_mul _ _).symm
  rw [hnorm, RCLike.ofReal_re]

/-- **Matrix singular-value outer-product decomposition**: every `X : Matrix m n 𝕜` decomposes as
`∑ i, (σ_i(X) : 𝕜) • vecMulVec (w i).ofLp (star (v i).ofLp)` for orthonormal families `v` and `w`,
with `∑ i, σ_i(X) = schattenNorm 1 X`. -/
theorem exists_orthonormal_eq_sum_singularValues_smul_vecMulVec {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n 𝕜) :
    ∃ (v : Fin (min (Fintype.card n) (Fintype.card m)) → EuclideanSpace 𝕜 n)
      (w : Fin (min (Fintype.card n) (Fintype.card m)) → EuclideanSpace 𝕜 m),
      Orthonormal 𝕜 v ∧ Orthonormal 𝕜 w ∧
      X = ∑ i : Fin (min (Fintype.card n) (Fintype.card m)),
        ((X.toEuclideanLin.singularValues i : ℝ) : 𝕜) •
          vecMulVec (w i).ofLp (star (v i).ofLp) ∧
      (∑ i : Fin (min (Fintype.card n) (Fintype.card m)),
        X.toEuclideanLin.singularValues i) = schattenNorm 1 X := by
  obtain ⟨v₀, w₀, hv₀, hw₀, hX₀⟩ :=
    X.toEuclideanLin.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hcard : min (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))
      (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)) = min (Fintype.card n) (Fintype.card m) := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace]
  let e := finCongr hcard
  refine ⟨v₀ ∘ e.symm, w₀ ∘ e.symm, hv₀.comp _ e.symm.injective, hw₀.comp _ e.symm.injective,
    ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    conv_lhs => rw [hX₀]
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    have hval : ((e i : Fin (min (Fintype.card n) (Fintype.card m))) : ℕ) = (i : ℕ) := rfl
    simp only [Function.comp_apply, Equiv.symm_apply_apply, map_smul, hval]
    congr 1
    exact (Matrix.toEuclideanLin.apply_symm_apply _).symm.trans
      (congrArg Matrix.toEuclideanLin (InnerProductSpace.symm_toEuclideanLin_rankOne (w₀ i) (v₀ i)))
  · rw [schattenNorm_one]
    have hmin : min (Fintype.card n) (Fintype.card m) ≤ Fintype.card n := min_le_left _ _
    let emb : Fin (min (Fintype.card n) (Fintype.card m)) ↪ Fin (Fintype.card n) :=
      Fin.castLEEmb hmin
    have hmap : (∑ i : Fin (min (Fintype.card n) (Fintype.card m)),
        X.toEuclideanLin.singularValues i) =
        ∑ k ∈ Finset.univ.map emb, X.toEuclideanLin.singularValues k := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    by_contra hne
    have hlt := lt_min_card_of_singularValues_ne_zero hne
    have hlt' : (k : ℕ) < min (Fintype.card n) (Fintype.card m) := by
      rw [min_comm]
      exact hlt
    exact hk (Finset.mem_map.mpr ⟨⟨k, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma schattenNorm_one_sum_le {𝕜 m n ι : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (s : Finset ι) (f : ι → Matrix m n 𝕜) :
    schattenNorm 1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, schattenNorm 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schattenNorm_zero one_pos]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenNorm_add_le le_rfl (f a) _).trans (add_le_add le_rfl ih)

private lemma schattenNorm_one_transpose_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n 𝕜) :
    schattenNorm 1 Xᵀ ≤ schattenNorm 1 X := by
  obtain ⟨v, w, hv, hw, hX, hsum⟩ := exists_orthonormal_eq_sum_singularValues_smul_vecMulVec X
  have htr : Xᵀ = ∑ i : Fin (min (Fintype.card n) (Fintype.card m)),
      ((X.toEuclideanLin.singularValues i : ℝ) : 𝕜) •
        vecMulVec (star (v i).ofLp) (star (star (w i).ofLp)) := by
    conv_lhs => rw [hX]
    rw [transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [transpose_smul]
    congr 1
    ext a b
    simp [vecMulVec_apply, mul_comm]
  rw [htr, ← hsum]
  refine (schattenNorm_one_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hnorm_v : ‖WithLp.toLp 2 (star (v i).ofLp)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hv1 : ‖v i‖ ^ 2 = 1 := by rw [hv.1 i, one_pow]
    simpa [EuclideanSpace.norm_sq_eq] using hv1
  have hnorm_w : ‖WithLp.toLp 2 (star (w i).ofLp)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hw1 : ‖w i‖ ^ 2 = 1 := by rw [hw.1 i, one_pow]
    simpa [EuclideanSpace.norm_sq_eq] using hw1
  rw [schattenNorm_smul one_pos, schattenNorm_one_vecMulVec, hnorm_v, hnorm_w, mul_one, mul_one,
    RCLike.norm_ofReal, abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg i)]

/-- Matrix transposition preserves the Schatten-`1` norm:
`schattenNorm 1 Xᵀ = schattenNorm 1 X`. -/
@[simp]
theorem schattenNorm_one_transpose {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n 𝕜) :
    schattenNorm 1 Xᵀ = schattenNorm 1 X :=
  le_antisymm (schattenNorm_one_transpose_le X)
    (by simpa only [transpose_transpose] using schattenNorm_one_transpose_le Xᵀ)

/-- The Schatten-`1` norm of `A : Matrix m n 𝕜` equals `A.traceNorm`. -/
theorem schattenNorm_one_eq_traceNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    schattenNorm 1 A = A.traceNorm := by
  rw [schattenNorm_one, traceNorm_eq_sum_singularValues]

end SchattenOneIdentities

end Matrix

/-! ### 2. Trace-Norm Contractivity and Induced Trace Norm -/

namespace QuantumChannel

open PaperLib.QuantumChannel

section TraceNormContractivity

private lemma sum_norm_mulVec_sq_of_sum_conjTranspose_mul_eq_one {𝕜 m n α : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype α]
    {K : α → Matrix n m 𝕜} (hK : ∑ r : α, (K r)ᴴ * K r = 1) (u : m → 𝕜) :
    ∑ r : α, ‖WithLp.toLp 2 (K r *ᵥ u)‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
  have hterm (r : α) :
      ‖WithLp.toLp 2 (K r *ᵥ u)‖ ^ 2 = RCLike.re (star u ⬝ᵥ (((K r)ᴴ * K r) *ᵥ u)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (WithLp.toLp 2 (K r *ᵥ u)),
      EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    congr 1
    simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_dot : ∑ r : α, star u ⬝ᵥ (((K r)ᴴ * K r) *ᵥ u) =
      star u ⬝ᵥ ((∑ r : α, (K r)ᴴ * K r) *ᵥ u) := by
    simp only [dotProduct, mulVec, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm, ← map_sum, hsum_dot, hK, one_mulVec]
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (WithLp.toLp 2 u),
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma schattenNorm_one_krausChannel_vecMulVec_le {α : Type*} [Fintype α]
    {K : α → Matrix n m ℂ} (hK : ∑ r : α, (K r)ᴴ * K r = 1) (u v : m → ℂ) :
    schattenNorm 1 (Matrix.krausChannel K (vecMulVec u (star v))) ≤
      ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hact : Matrix.krausChannel K (vecMulVec u (star v)) =
      ∑ r : α, vecMulVec (K r *ᵥ u) (star (K r *ᵥ v)) := by
    rw [Matrix.krausChannel_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  rw [hact]
  refine (Matrix.schattenNorm_one_sum_le _ _).trans ?_
  simp_rw [schattenNorm_one_vecMulVec]
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun r ↦ ‖WithLp.toLp 2 (K r *ᵥ u)‖) (fun r ↦ ‖WithLp.toLp 2 (K r *ᵥ v)‖)).trans_eq ?_
  rw [sum_norm_mulVec_sq_of_sum_conjTranspose_mul_eq_one hK u,
    sum_norm_mulVec_sq_of_sum_conjTranspose_mul_eq_one hK v, mul_pow]

/-- **Trace-norm contractivity of quantum channels**: every quantum channel
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` (`IsCPTP Φ`) satisfies
`schattenNorm 1 (Φ X) ≤ schattenNorm 1 X` for all matrices `X : Matrix m m ℂ`. -/
theorem IsCPTP.schattenNorm_one_apply_le {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTP Φ) (X : Matrix m m ℂ) :
    schattenNorm 1 (Φ X) ≤ schattenNorm 1 X := by
  obtain ⟨K, rfl, hK⟩ := exists_kraus_of_isCPTP hΦ
  obtain ⟨v, w, hv, hw, hX, hsum⟩ := exists_orthonormal_eq_sum_singularValues_smul_vecMulVec X
  conv_lhs => rw [hX]
  rw [map_sum, ← hsum]
  refine (Matrix.schattenNorm_one_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, schattenNorm_smul one_pos, RCLike.norm_ofReal,
    abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg i)]
  have h1 := schattenNorm_one_krausChannel_vecMulVec_le hK (w i).ofLp (v i).ofLp
  simp only [WithLp.toLp_ofLp, hv.1 i, hw.1 i, mul_one] at h1
  exact mul_le_of_le_one_right (X.toEuclideanLin.singularValues_nonneg i) h1

end TraceNormContractivity

section InducedTraceNorm

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The induced Schatten-`1` (trace) norm `‖Φ‖_{1 → 1}` of a linear superoperator
`Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜`, defined as the supremum of `schattenNorm 1 (Φ X)` over
`schattenNorm 1 X ≤ 1`. -/
def inducedTraceNorm (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : ℝ :=
  sSup { schattenNorm 1 (Φ X) | (X : Matrix m m 𝕜) (_ : schattenNorm 1 X ≤ 1) }

/-- Definitional expansion of `QuantumChannel.inducedTraceNorm`. -/
theorem inducedTraceNorm_def (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    inducedTraceNorm Φ =
      sSup { schattenNorm 1 (Φ X) | (X : Matrix m m 𝕜) (_ : schattenNorm 1 X ≤ 1) } := by
  rfl

private lemma zero_mem_inducedTraceNorm_set (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    (0 : ℝ) ∈ { schattenNorm 1 (Φ X) | (X : Matrix m m 𝕜) (_ : schattenNorm 1 X ≤ 1) } :=
  ⟨0, (schattenNorm_zero one_pos).trans_le zero_le_one, by simp [schattenNorm_zero one_pos]⟩

private lemma bddAbove_inducedTraceNorm_set (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    BddAbove { schattenNorm 1 (Φ X) | (X : Matrix m m 𝕜) (_ : schattenNorm 1 X ≤ 1) } := by
  refine ⟨∑ i : m, ∑ j : m, schattenNorm 1 (Φ (Matrix.single i j 1)), ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hX_eq : X = ∑ i : m, ∑ j : m, X i j • Matrix.single i j (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext x y
    simp [Matrix.single_apply]
  conv_lhs => rw [hX_eq]
  rw [map_sum]
  refine (Matrix.schattenNorm_one_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_sum]
  refine (Matrix.schattenNorm_one_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_smul, schattenNorm_smul one_pos]
  have hentry : ‖X i j‖ ≤ 1 :=
    (norm_apply_le_l2_opNorm X i j).trans ((l2_opNorm_le_schattenNorm one_pos X).trans hX)
  exact mul_le_of_le_one_left (schattenNorm_nonneg 1 _) hentry

/-- The induced trace norm is nonnegative. -/
theorem inducedTraceNorm_nonneg (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    0 ≤ inducedTraceNorm Φ :=
  le_csSup (bddAbove_inducedTraceNorm_set Φ) (zero_mem_inducedTraceNorm_set Φ)

/-- Every matrix `X` in the unit Schatten-`1` ball satisfies
`schattenNorm 1 (Φ X) ≤ inducedTraceNorm Φ`. -/
theorem le_inducedTraceNorm_of_le_one {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    {X : Matrix m m 𝕜} (hX : schattenNorm 1 X ≤ 1) :
    schattenNorm 1 (Φ X) ≤ inducedTraceNorm Φ :=
  le_csSup (bddAbove_inducedTraceNorm_set Φ) ⟨X, hX, rfl⟩

/-- Upper-bound characterization of `QuantumChannel.inducedTraceNorm`. -/
theorem inducedTraceNorm_le_iff {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} {r : ℝ} :
    inducedTraceNorm Φ ≤ r ↔
      ∀ X : Matrix m m 𝕜, schattenNorm 1 X ≤ 1 → schattenNorm 1 (Φ X) ≤ r :=
  ⟨fun h _ hX ↦ (le_inducedTraceNorm_of_le_one hX).trans h,
    fun h ↦ csSup_le ⟨0, zero_mem_inducedTraceNorm_set Φ⟩
      (by rintro _ ⟨X, hX, rfl⟩; exact h X hX)⟩

/-- Fundamental operator-norm inequality for `QuantumChannel.inducedTraceNorm`:
`schattenNorm 1 (Φ X) ≤ inducedTraceNorm Φ * schattenNorm 1 X`. -/
theorem schattenNorm_one_apply_le_inducedTraceNorm (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (X : Matrix m m 𝕜) :
    schattenNorm 1 (Φ X) ≤ inducedTraceNorm Φ * schattenNorm 1 X := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp [schattenNorm_zero one_pos]
  · set s := schattenNorm 1 X
    have hs : 0 < s := lt_of_le_of_ne (schattenNorm_nonneg 1 X)
      (Ne.symm ((schattenNorm_eq_zero_iff one_pos).not.mpr hX))
    let Y : Matrix m m 𝕜 := ((s : 𝕜))⁻¹ • X
    have hY : schattenNorm 1 Y ≤ 1 := by
      rw [schattenNorm_smul one_pos, norm_inv, RCLike.norm_ofReal, abs_of_pos hs,
        inv_mul_cancel₀ hs.ne']
    have hΦY := le_inducedTraceNorm_of_le_one (Φ := Φ) hY
    rw [map_smul, schattenNorm_smul one_pos, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hs, inv_mul_le_iff₀ hs, mul_comm] at hΦY
    exact hΦY

/-- Bounding `inducedTraceNorm Φ` from a homogeneous trace-norm inequality. -/
theorem inducedTraceNorm_le_of_forall_le {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ X : Matrix m m 𝕜, schattenNorm 1 (Φ X) ≤ r * schattenNorm 1 X) :
    inducedTraceNorm Φ ≤ r :=
  inducedTraceNorm_le_iff.mpr fun X hX ↦ (h X).trans (mul_le_of_le_one_right hr hX)

/-- The induced trace norm of the zero superoperator is `0`. -/
@[simp]
theorem inducedTraceNorm_zero :
    inducedTraceNorm (0 : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) = 0 :=
  le_antisymm (inducedTraceNorm_le_iff.mpr fun _ _ ↦ by simp [schattenNorm_zero one_pos])
    (inducedTraceNorm_nonneg 0)

/-- Definiteness of `QuantumChannel.inducedTraceNorm`: `inducedTraceNorm Φ = 0 ↔ Φ = 0`. -/
@[simp]
theorem inducedTraceNorm_eq_zero_iff {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    inducedTraceNorm Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ inducedTraceNorm_zero⟩
  ext X a b
  have h0 : schattenNorm 1 (Φ X) ≤ 0 := by
    simpa [h] using schattenNorm_one_apply_le_inducedTraceNorm Φ X
  have hΦX : Φ X = 0 :=
    (schattenNorm_eq_zero_iff one_pos).mp (le_antisymm h0 (schattenNorm_nonneg 1 _))
  simp [hΦX]

/-- Positive homogeneity of `QuantumChannel.inducedTraceNorm`. -/
theorem inducedTraceNorm_smul (c : 𝕜) (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    inducedTraceNorm (c • Φ) = ‖c‖ * inducedTraceNorm Φ := by
  refine le_antisymm ?_ ?_
  · refine inducedTraceNorm_le_of_forall_le
      (mul_nonneg (norm_nonneg c) (inducedTraceNorm_nonneg Φ)) fun X ↦ ?_
    rw [LinearMap.smul_apply, schattenNorm_smul one_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (schattenNorm_one_apply_le_inducedTraceNorm Φ X)
      (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have h1 := schattenNorm_one_apply_le_inducedTraceNorm (c • Φ)
      have hle : inducedTraceNorm Φ ≤ ‖c‖⁻¹ * inducedTraceNorm (c • Φ) := by
        refine inducedTraceNorm_le_of_forall_le
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) (inducedTraceNorm_nonneg _)) fun X ↦ ?_
        have hx := h1 X
        rw [LinearMap.smul_apply, schattenNorm_smul one_pos] at hx
        rwa [mul_assoc, le_inv_mul_iff₀ (norm_pos_iff.mpr hc)]
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg c)).trans_eq
        (mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc) _)

/-- Negation invariance of `QuantumChannel.inducedTraceNorm`. -/
@[simp]
theorem inducedTraceNorm_neg (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    inducedTraceNorm (-Φ) = inducedTraceNorm Φ := by
  simpa [show (-1 : 𝕜) • Φ = -Φ from neg_one_smul 𝕜 Φ] using inducedTraceNorm_smul (-1 : 𝕜) Φ

/-- Triangle inequality for `QuantumChannel.inducedTraceNorm`. -/
theorem inducedTraceNorm_add_le (Φ Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    inducedTraceNorm (Φ + Ψ) ≤ inducedTraceNorm Φ + inducedTraceNorm Ψ := by
  refine inducedTraceNorm_le_of_forall_le
    (add_nonneg (inducedTraceNorm_nonneg Φ) (inducedTraceNorm_nonneg Ψ)) fun X ↦ ?_
  rw [LinearMap.add_apply, add_mul]
  exact (schattenNorm_add_le le_rfl (Φ X) (Ψ X)).trans
    (add_le_add (schattenNorm_one_apply_le_inducedTraceNorm Φ X)
      (schattenNorm_one_apply_le_inducedTraceNorm Ψ X))

/-- Triangle inequality for superoperator differences under `QuantumChannel.inducedTraceNorm`. -/
theorem inducedTraceNorm_sub_le (Φ Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    inducedTraceNorm (Φ - Ψ) ≤ inducedTraceNorm Φ + inducedTraceNorm Ψ := by
  simpa [sub_eq_add_neg] using inducedTraceNorm_add_le Φ (-Ψ)

/-- Submultiplicativity of `QuantumChannel.inducedTraceNorm` under superoperator composition. -/
theorem inducedTraceNorm_comp_le [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n 𝕜 →ₗ[𝕜] Matrix p p 𝕜) (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    inducedTraceNorm (Ψ ∘ₗ Φ) ≤ inducedTraceNorm Ψ * inducedTraceNorm Φ := by
  refine inducedTraceNorm_le_of_forall_le
    (mul_nonneg (inducedTraceNorm_nonneg Ψ) (inducedTraceNorm_nonneg Φ)) fun X ↦ ?_
  rw [LinearMap.comp_apply, mul_assoc]
  exact (schattenNorm_one_apply_le_inducedTraceNorm Ψ (Φ X)).trans
    (mul_le_mul_of_nonneg_left (schattenNorm_one_apply_le_inducedTraceNorm Φ X)
      (inducedTraceNorm_nonneg Ψ))

end InducedTraceNorm

section CPTPInducedTraceNorm

/-- Every quantum channel (`IsCPTP`) has induced trace norm at most `1`. -/
theorem IsCPTP.inducedTraceNorm_le_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTP Φ) :
    inducedTraceNorm Φ ≤ 1 :=
  inducedTraceNorm_le_iff.mpr fun X hX ↦ (IsCPTP.schattenNorm_one_apply_le hΦ X).trans hX

/-- On a nonempty input index type `m`, every quantum channel (`IsCPTP`) has induced trace norm
equal to `1`. -/
theorem IsCPTP.inducedTraceNorm_eq_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTP Φ) :
    inducedTraceNorm Φ = 1 := by
  refine le_antisymm (IsCPTP.inducedTraceNorm_le_one hΦ) ?_
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let e₀ : m → ℂ := Pi.single i₀ 1
  let ρ : Matrix m m ℂ := vecMulVec e₀ (star e₀)
  have hnorm : ‖WithLp.toLp 2 e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [e₀, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [e₀]
  have hρ_norm : schattenNorm 1 ρ ≤ 1 := by
    rw [schattenNorm_one_vecMulVec, hnorm, mul_one]
  have hρ_pos : ρ.PosSemidef := by
    simpa [ρ, star_star] using posSemidef_vecMulVec_self_star e₀
  have hρ_tr : ρ.trace = 1 := by
    rw [trace, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [ρ, e₀, vecMulVec_apply, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [ρ, e₀, vecMulVec_apply]
  have hΦρ_norm : schattenNorm 1 (Φ ρ) = 1 := by
    rw [schattenNorm_one_of_posSemidef (hΦ.posSemidef hρ_pos),
      hΦ.isTracePreserving.apply ρ, hρ_tr, RCLike.one_re]
  exact hΦρ_norm ▸ le_inducedTraceNorm_of_le_one hρ_norm

end CPTPInducedTraceNorm

/-! ### 3. Diamond Norm, Ancilla Stabilization, and Submultiplicativity -/

section DiamondNorm

private lemma schattenNorm_one_mul_mul_le {𝕜 l₁ l₂ k₁ k₂ : Type*} [RCLike 𝕜]
    [Fintype l₁] [Fintype l₂] [DecidableEq l₂] [Fintype k₁] [DecidableEq k₁]
    [Fintype k₂] [DecidableEq k₂]
    (C : Matrix l₁ k₁ 𝕜) (Z : Matrix k₁ k₂ 𝕜) (D : Matrix k₂ l₂ 𝕜) :
    schattenNorm 1 (C * Z * D) ≤ ‖C‖ * schattenNorm 1 Z * ‖D‖ := by
  have hmul : (C * Z * D).toEuclideanLin =
      C.toEuclideanLin ∘ₗ Z.toEuclideanLin ∘ₗ D.toEuclideanLin := by
    ext x i
    simp [toLpLin_apply, mulVec_mulVec]
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [Matrix.schattenNorm_one_eq_tauCeti_schatten (C * Z * D),
    Matrix.schattenNorm_one_eq_tauCeti_schatten Z, hmul]
  calc
    TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1
        (C.toEuclideanLin ∘ₗ Z.toEuclideanLin ∘ₗ D.toEuclideanLin)
      ≤ ‖C‖ * TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1
          (Z.toEuclideanLin ∘ₗ D.toEuclideanLin) :=
        TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_left 1
          C.toEuclideanLin (Z.toEuclideanLin ∘ₗ D.toEuclideanLin) C.l2_opNorm_mulVec
    _ ≤ ‖C‖ * (TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1 Z.toEuclideanLin * ‖D‖) := by
        gcongr
        rw [mul_comm]
        exact TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right 1
          Z.toEuclideanLin D.toEuclideanLin (norm_nonneg D) D.l2_opNorm_mulVec
    _ = ‖C‖ * TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ 1 Z.toEuclideanLin * ‖D‖ := by
        ring

private lemma schattenNorm_one_mul_mul_le_of_opNorm_le_one {𝕜 l₁ l₂ k₁ k₂ : Type*} [RCLike 𝕜]
    [Fintype l₁] [Fintype l₂] [DecidableEq l₂] [Fintype k₁] [DecidableEq k₁]
    [Fintype k₂] [DecidableEq k₂]
    {C : Matrix l₁ k₁ 𝕜} {D : Matrix k₂ l₂ 𝕜} (hC : ‖C‖ ≤ 1) (hD : ‖D‖ ≤ 1)
    (Z : Matrix k₁ k₂ 𝕜) :
    schattenNorm 1 (C * Z * D) ≤ schattenNorm 1 Z := by
  have hZ : 0 ≤ schattenNorm 1 Z := schattenNorm_nonneg 1 Z
  calc
    schattenNorm 1 (C * Z * D) ≤ ‖C‖ * schattenNorm 1 Z * ‖D‖ :=
      schattenNorm_one_mul_mul_le C Z D
    _ ≤ (1 * schattenNorm 1 Z) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC hZ) hD (norm_nonneg D) (by positivity)
    _ = schattenNorm 1 Z := by ring

private lemma l2_opNorm_one_le {𝕜 : Type*} [RCLike 𝕜] (q : Type*) [Fintype q] [DecidableEq q] :
    ‖(1 : Matrix q q 𝕜)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have h1 : (1 : Matrix q q 𝕜).toEuclideanLin x = x := by
    ext i
    simp
  change ‖(1 : Matrix q q 𝕜).toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [h1, one_mul]

private lemma exists_contractive_kronecker_factorization {𝕜 m κ : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype κ] (u : κ × m → 𝕜) :
    ∃ (W : Matrix κ m 𝕜) (u' : m × m → 𝕜),
      ‖W‖ ≤ 1 ∧ ‖WithLp.toLp 2 u'‖ ≤ ‖WithLp.toLp 2 u‖ ∧
        u = (W ⊗ₖ (1 : Matrix m m 𝕜)) *ᵥ u' := by
  let B : Matrix κ m 𝕜 := Matrix.of fun i a ↦ u (i, a)
  obtain ⟨v, w, hv, hw, hB, -⟩ := exists_orthonormal_eq_sum_singularValues_smul_vecMulVec B
  let r := min (Fintype.card m) (Fintype.card κ)
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let W : Matrix κ m 𝕜 := Matrix.of fun i b ↦
    if h : (em b : ℕ) < r then (w ⟨em b, h⟩).ofLp i else 0
  let u' : m × m → 𝕜 := fun p ↦
    if h : (em p.1 : ℕ) < r then
      ((B.toEuclideanLin.singularValues (em p.1) : ℝ) : 𝕜) * star ((v ⟨em p.1, h⟩).ofLp p.2)
    else 0
  have hW_norm : ‖W‖ ≤ 1 := by
    classical
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖W.toEuclideanLin x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2
    rw [one_mul, ← inner_self_eq_norm_sq (𝕜 := 𝕜) (W.toEuclideanLin x),
      ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      show Wᴴ.toEuclideanLin (W.toEuclideanLin x) = (Wᴴ * W).toEuclideanLin x by
        ext b; exact congrFun (mulVec_mulVec x.ofLp Wᴴ W) b]
    have hgram : ∀ b₁ b₂ : m,
        (Wᴴ * W) b₁ b₂ = if b₁ = b₂ ∧ (em b₁ : ℕ) < r then 1 else 0 := by
      intro b₁ b₂
      rw [Matrix.mul_apply]
      by_cases h₁ : (em b₁ : ℕ) < r <;> by_cases h₂ : (em b₂ : ℕ) < r
      · simp only [W, Matrix.of_apply, conjTranspose_apply, h₁, h₂, ↓reduceDIte]
        have hon := orthonormal_iff_ite.mp hw ⟨em b₁, h₁⟩ ⟨em b₂, h₂⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hon
        have heq : (⟨em b₁, h₁⟩ : Fin r) = ⟨em b₂, h₂⟩ ↔ b₁ = b₂ :=
          ⟨fun h ↦ em.injective (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)),
            fun h ↦ by subst h; rfl⟩
        simpa [dotProduct, Pi.star_apply, heq] using hon
      · have hne : b₁ ≠ b₂ := by rintro rfl; exact h₂ h₁
        simp [W, h₁, h₂, hne]
      · simp [W, h₁, h₂]
      · simp [W, h₁, h₂]
    have hinner : RCLike.re ⟪(Wᴴ * W).toEuclideanLin x, x⟫_𝕜 =
        ∑ b : m, (if (em b : ℕ) < r then (1 : ℝ) else 0) * ‖x.ofLp b‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [toLpLin_apply, mulVec, dotProduct, hgram, Pi.star_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single b
        (fun b' _ hb' ↦ by simp [hb'.symm])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)]
      by_cases hb : (em b : ℕ) < r
      · simp only [hb, and_self, ↓reduceIte, one_mul]
        rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      · simp [hb]
    rw [hinner, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    split_ifs <;> linarith [sq_nonneg ‖x.ofLp b‖]
  have hu'_norm : ‖WithLp.toLp 2 u'‖ ≤ ‖WithLp.toLp 2 u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hrow (b : m) :
        ∑ a : m, ‖u' (b, a)‖ ^ 2 ≤ B.toEuclideanLin.singularValues (em b) ^ 2 := by
      by_cases hb : (em b : ℕ) < r
      · simp only [u', hb, ↓reduceDIte, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (B.toEuclideanLin.singularValues_nonneg _), norm_star, mul_pow,
          ← Finset.mul_sum]
        have hv1 : ∑ a : m, ‖(v ⟨em b, hb⟩).ofLp a‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, hv.1 ⟨em b, hb⟩, one_pow]
        rw [hv1, mul_one]
      · simp only [u', hb, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]
        exact sq_nonneg _
    calc
      ∑ b : m, ∑ a : m, ‖u' (b, a)‖ ^ 2
        ≤ ∑ b : m, B.toEuclideanLin.singularValues (em b) ^ 2 :=
          Finset.sum_le_sum fun b _ ↦ hrow b
      _ = ∑ k : Fin (Fintype.card m), B.toEuclideanLin.singularValues k ^ 2 :=
          Fintype.sum_equiv em _ _ fun _ ↦ rfl
      _ = RCLike.re (Bᴴ * B).trace := by
          rw [← schattenNorm_two_sq, schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
      _ = ‖WithLp.toLp 2 u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
          simp only [B, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
            map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hfact : u = (W ⊗ₖ (1 : Matrix m m 𝕜)) *ᵥ u' := by
    ext ⟨i, a⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    trans ∑ b : m, W i b * u' (b, a)
    · change B i a = _
      conv_lhs => rw [hB]
      rw [Matrix.sum_apply]
      symm
      rw [← em.symm.sum_comp]
      have hmin : r ≤ Fintype.card m := min_le_left _ _
      let emb : Fin r ↪ Fin (Fintype.card m) := Fin.castLEEmb hmin
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.map emb Finset.univ))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl : ((emb l : Fin (Fintype.card m)) : ℕ) < r := l.isLt
        simp only [W, u', Matrix.of_apply, Equiv.apply_symm_apply, hl, ↓reduceDIte,
          Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
        have hemb : (⟨(emb l : ℕ), hl⟩ : Fin r) = l := Fin.ext rfl
        rw [hemb]
        change (w l).ofLp i *
            (((B.toEuclideanLin.singularValues (l : ℕ) : ℝ) : 𝕜) * star ((v l).ofLp a)) =
          ((B.toEuclideanLin.singularValues (l : ℕ) : ℝ) : 𝕜) *
            ((w l).ofLp i * star ((v l).ofLp a))
        ring
      · intro k _ hk
        have hnot : ¬ (k : ℕ) < r := fun hlt ↦
          hk (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [W, u', hnot]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single a
        (fun a' _ ha' ↦ by simp [ha'.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      simp
  exact ⟨W, u', hW_norm, hu'_norm, hfact⟩

private lemma schattenNorm_one_submatrix_equiv {𝕜 α₁ α₂ β₁ β₂ : Type*} [RCLike 𝕜]
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) (A : Matrix α₂ β₂ 𝕜) :
    schattenNorm 1 (A.submatrix e₁ e₂) = schattenNorm 1 A := by
  rw [Matrix.schattenNorm_one_eq_traceNorm, Matrix.schattenNorm_one_eq_traceNorm,
    Matrix.traceNorm_submatrix_equiv]

section DiamondNormWithDecidableEq

variable {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Identification of `PaperLib.QuantumChannel.diamondNorm` with the induced Schatten-`1` norm of
`tensorId m Φ`. -/
theorem diamondNorm_eq_inducedTraceNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm Φ = inducedTraceNorm (tensorId m Φ) := by
  rw [diamondNorm_def, inducedTraceNorm_def]
  congr 1
  ext r
  simp [Matrix.schattenNorm_one_eq_traceNorm, eq_comm]

/-- Bimodule equivariance of `PaperLib.QuantumChannel.tensorId` with respect to operators acting
solely on the ancilla factor. -/
theorem tensorId_kronecker_one_mul_mul {κ₁ κ₂ : Type*} [Fintype κ₂]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (W₁ : Matrix κ₁ κ₂ ℂ) (Y : Matrix (κ₂ × m) (κ₂ × m) ℂ) (W₂ : Matrix κ₁ κ₂ ℂ) :
    tensorId κ₁ Φ ((W₁ ⊗ₖ (1 : Matrix m m ℂ)) * Y * (W₂ ⊗ₖ (1 : Matrix m m ℂ))ᴴ) =
      (W₁ ⊗ₖ (1 : Matrix n n ℂ)) * tensorId κ₂ Φ Y * (W₂ ⊗ₖ (1 : Matrix n n ℂ))ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hblock :
      (Matrix.of fun x y : m ↦
        ((W₁ ⊗ₖ (1 : Matrix m m ℂ)) * Y * (W₂ ⊗ₖ (1 : Matrix m m ℂ))ᴴ) (i, x) (j, y)) =
        ∑ r : κ₂, ∑ s : κ₂,
          (W₁ i r * star (W₂ j s)) • Matrix.of (fun x y : m ↦ Y (r, x) (s, y)) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
      Matrix.one_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hcollapse :
        (∑ s : κ₂, ∑ y' : m,
          (∑ r : κ₂, ∑ x' : m, (W₁ i r * if x = x' then 1 else 0) * Y (r, x') (s, y')) *
            star (W₂ j s * if y = y' then 1 else 0)) =
          ∑ s : κ₂, (∑ r : κ₂, W₁ i r * Y (r, x) (s, y)) * star (W₂ j s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'.symm])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'.symm])
        (fun hx ↦ absurd (Finset.mem_univ x) hx)]
      simp
    rw [hcollapse]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [tensorId_apply, hblock, map_sum, Matrix.sum_apply]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  symm
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    conjTranspose_apply, tensorId_apply]
  have hcollapse₂ :
      (∑ s : κ₂, ∑ b' : n,
        (∑ r : κ₂, ∑ a' : n,
          (W₁ i r * if a = a' then 1 else 0) *
            Φ (Matrix.of fun x y : m ↦ Y (r, x) (s, y)) a' b') *
          star (W₂ j s * if b = b' then 1 else 0)) =
        ∑ s : κ₂,
          (∑ r : κ₂, W₁ i r * Φ (Matrix.of fun x y : m ↦ Y (r, x) (s, y)) a b) *
            star (W₂ j s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'.symm])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp only [↓reduceIte, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp
  rw [hcollapse₂]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- **Ancilla stabilization of the diamond norm**: for every finite ancilla type `κ`, every
`ℂ`-linear superoperator `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`, and every bipartite matrix
`X : Matrix (κ × m) (κ × m) ℂ`,
`schattenNorm 1 (tensorId κ Φ X) ≤ diamondNorm Φ * schattenNorm 1 X`. -/
theorem schattenNorm_one_tensorId_apply_le [Fintype κ] [DecidableEq κ]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix (κ × m) (κ × m) ℂ) :
    schattenNorm 1 (tensorId κ Φ X) ≤ diamondNorm Φ * schattenNorm 1 X := by
  have hrank1 : ∀ u v : κ × m → ℂ,
      schattenNorm 1 (tensorId κ Φ (vecMulVec u (star v))) ≤
        diamondNorm Φ * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
    intro u v
    obtain ⟨W₁, u', hW₁, hu', hu_eq⟩ := exists_contractive_kronecker_factorization (m := m) u
    obtain ⟨W₂, v', hW₂, hv', hv_eq⟩ := exists_contractive_kronecker_factorization (m := m) v
    have houter : vecMulVec u (star v) =
        (W₁ ⊗ₖ (1 : Matrix m m ℂ)) * vecMulVec u' (star v') *
          (W₂ ⊗ₖ (1 : Matrix m m ℂ))ᴴ := by
      rw [hu_eq, hv_eq, mul_vecMulVec, vecMulVec_mul, star_mulVec]
    have hnorm₁ : ‖W₁ ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [l2_opNorm_kronecker]
      exact (mul_le_of_le_one_right (norm_nonneg W₁) (l2_opNorm_one_le n)).trans hW₁
    have hnorm₂ : ‖(W₂ ⊗ₖ (1 : Matrix n n ℂ))ᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose, l2_opNorm_kronecker]
      exact (mul_le_of_le_one_right (norm_nonneg W₂) (l2_opNorm_one_le n)).trans hW₂
    rw [houter, tensorId_kronecker_one_mul_mul]
    calc
      schattenNorm 1
          ((W₁ ⊗ₖ (1 : Matrix n n ℂ)) * tensorId m Φ (vecMulVec u' (star v')) *
            (W₂ ⊗ₖ (1 : Matrix n n ℂ))ᴴ)
        ≤ schattenNorm 1 (tensorId m Φ (vecMulVec u' (star v'))) :=
          schattenNorm_one_mul_mul_le_of_opNorm_le_one hnorm₁ hnorm₂ _
      _ ≤ diamondNorm Φ * schattenNorm 1 (vecMulVec u' (star v')) := by
          rw [diamondNorm_eq_inducedTraceNorm]
          exact schattenNorm_one_apply_le_inducedTraceNorm (tensorId m Φ) _
      _ = diamondNorm Φ * (‖WithLp.toLp 2 u'‖ * ‖WithLp.toLp 2 v'‖) := by
          rw [schattenNorm_one_vecMulVec]
      _ ≤ diamondNorm Φ * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
          have hd : 0 ≤ diamondNorm Φ := diamondNorm_nonneg Φ
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hu' hv' (norm_nonneg _) (norm_nonneg _)) hd
  obtain ⟨v, w, hv, hw, hX, hsum⟩ := exists_orthonormal_eq_sum_singularValues_smul_vecMulVec X
  conv_lhs => rw [hX]
  rw [map_sum, ← hsum, Finset.mul_sum]
  refine (Matrix.schattenNorm_one_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, schattenNorm_smul one_pos, RCLike.norm_ofReal,
    abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg i)]
  have h1 := hrank1 (w i).ofLp (v i).ofLp
  simp only [WithLp.toLp_ofLp, hv.1 i, hw.1 i, mul_one] at h1
  calc
    X.toEuclideanLin.singularValues i *
        schattenNorm 1 (tensorId κ Φ (vecMulVec (w i).ofLp (star (v i).ofLp)))
      ≤ X.toEuclideanLin.singularValues i * diamondNorm Φ :=
        mul_le_mul_of_nonneg_left h1 (X.toEuclideanLin.singularValues_nonneg i)
    _ = diamondNorm Φ * X.toEuclideanLin.singularValues i := mul_comm _ _

/-- For every finite ancilla type `κ`, `inducedTraceNorm (tensorId κ Φ) ≤ diamondNorm Φ`. -/
theorem inducedTraceNorm_tensorId_le_diamondNorm [Fintype κ] [DecidableEq κ]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    inducedTraceNorm (tensorId κ Φ) ≤ diamondNorm Φ :=
  inducedTraceNorm_le_of_forall_le (diamondNorm_nonneg Φ) (schattenNorm_one_tensorId_apply_le Φ)

/-- Without ancilla, `schattenNorm 1 (Φ X) ≤ diamondNorm Φ * schattenNorm 1 X`. -/
theorem schattenNorm_one_apply_le_diamondNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix m m ℂ) :
    schattenNorm 1 (Φ X) ≤ diamondNorm Φ * schattenNorm 1 X := by
  rw [Matrix.schattenNorm_one_eq_traceNorm, Matrix.schattenNorm_one_eq_traceNorm]
  exact traceNorm_apply_le_diamondNorm_mul Φ X

/-- The induced trace norm is bounded above by the diamond norm:
`inducedTraceNorm Φ ≤ diamondNorm Φ`. -/
theorem inducedTraceNorm_le_diamondNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    inducedTraceNorm Φ ≤ diamondNorm Φ :=
  inducedTraceNorm_le_of_forall_le (diamondNorm_nonneg Φ) (schattenNorm_one_apply_le_diamondNorm Φ)

private lemma inducedTraceNorm_tensorId_le_of_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (e : κ₁ ≃ κ₂) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    inducedTraceNorm (tensorId κ₁ Φ) ≤ inducedTraceNorm (tensorId κ₂ Φ) := by
  let fM : κ₂ × m ≃ κ₁ × m := e.symm.prodCongr (Equiv.refl m)
  let fN : κ₁ × n ≃ κ₂ × n := e.prodCongr (Equiv.refl n)
  refine inducedTraceNorm_le_of_forall_le (inducedTraceNorm_nonneg _) fun X ↦ ?_
  have heq : (tensorId κ₂ Φ (X.submatrix fM fM)).submatrix fN fN = tensorId κ₁ Φ X := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [fM, fN]
  rw [← heq, schattenNorm_one_submatrix_equiv fN fN]
  exact (schattenNorm_one_apply_le_inducedTraceNorm (tensorId κ₂ Φ) _).trans_eq
    (by rw [schattenNorm_one_submatrix_equiv fM fM])

private lemma inducedTraceNorm_tensorId_congr {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (e : κ₁ ≃ κ₂) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    inducedTraceNorm (tensorId κ₁ Φ) = inducedTraceNorm (tensorId κ₂ Φ) :=
  le_antisymm (inducedTraceNorm_tensorId_le_of_equiv e Φ)
    (inducedTraceNorm_tensorId_le_of_equiv e.symm Φ)

/-- Supremum characterization of the diamond norm over finite ancilla dimensions `Fin k`:
`diamondNorm Φ = ⨆ k : ℕ, inducedTraceNorm (tensorId (Fin k) Φ)`. -/
theorem diamondNorm_eq_iSup_nat (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm Φ = ⨆ k : ℕ, inducedTraceNorm (tensorId (Fin k) Φ) := by
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ inducedTraceNorm (tensorId (Fin k) Φ)) :=
    ⟨diamondNorm Φ, by rintro _ ⟨k, rfl⟩; exact inducedTraceNorm_tensorId_le_diamondNorm Φ⟩
  refine le_antisymm ?_ (ciSup_le fun k ↦ inducedTraceNorm_tensorId_le_diamondNorm Φ)
  have heq : diamondNorm Φ = inducedTraceNorm (tensorId (Fin (Fintype.card m)) Φ) :=
    (diamondNorm_eq_inducedTraceNorm Φ).trans
      (inducedTraceNorm_tensorId_congr (Fintype.equivFin m) Φ)
  rw [heq]
  exact le_ciSup hbdd (Fintype.card m)

end DiamondNormWithDecidableEq

section DiamondNormGeneral

variable {m n p κ : Type*} [Fintype m] [Fintype n]

/-- Triangle inequality for superoperator differences under
`PaperLib.QuantumChannel.diamondNorm`. -/
theorem diamondNorm_sub_le (Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (Φ - Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  rw [sub_eq_add_neg]
  exact (diamondNorm_add_le Φ (-Ψ)).trans_eq (by rw [diamondNorm_neg])

/-- **Submultiplicativity of the diamond norm** under general composable superoperators:
`diamondNorm (Ψ ∘ₗ Φ) ≤ diamondNorm Ψ * diamondNorm Φ`. -/
theorem diamondNorm_comp_le_general [Fintype p]
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (Ψ ∘ₗ Φ) ≤ diamondNorm Ψ * diamondNorm Φ := by
  classical
  rw [diamondNorm_eq_inducedTraceNorm, tensorId_comp, diamondNorm_eq_inducedTraceNorm Φ]
  exact (inducedTraceNorm_comp_le (tensorId m Ψ) (tensorId m Φ)).trans
    (mul_le_mul_of_nonneg_right (inducedTraceNorm_tensorId_le_diamondNorm Ψ)
      (inducedTraceNorm_nonneg _))

/-- Left ancilla stabilization contracts the diamond norm:
`diamondNorm (tensorId κ Φ) ≤ diamondNorm Φ`. -/
theorem diamondNorm_tensorId_le [Fintype κ]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (tensorId κ Φ) ≤ diamondNorm Φ := by
  classical
  rw [diamondNorm_eq_inducedTraceNorm]
  refine inducedTraceNorm_le_of_forall_le (diamondNorm_nonneg Φ) fun X ↦ ?_
  let eM : ((κ × m) × κ) × m ≃ (κ × m) × (κ × m) := Equiv.prodAssoc (κ × m) κ m
  let eN : (κ × m) × (κ × n) ≃ ((κ × m) × κ) × n := (Equiv.prodAssoc (κ × m) κ n).symm
  have heq : (tensorId ((κ × m) × κ) Φ (X.submatrix eM eM)).submatrix eN eN =
      tensorId (κ × m) (tensorId κ Φ) X := by
    ext ⟨p, ⟨i, a⟩⟩ ⟨q, ⟨j, b⟩⟩
    simp [eM, eN]
  rw [← heq, schattenNorm_one_submatrix_equiv eN eN]
  exact (schattenNorm_one_tensorId_apply_le Φ (X.submatrix eM eM)).trans_eq
    (by rw [schattenNorm_one_submatrix_equiv eM eM])

/-- On any nonempty finite ancilla type `κ`, left ancilla stabilization preserves the diamond norm:
`diamondNorm (tensorId κ Φ) = diamondNorm Φ`. -/
@[simp]
theorem diamondNorm_tensorId [Fintype κ] [Nonempty κ]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (tensorId κ Φ) = diamondNorm Φ := by
  classical
  refine le_antisymm (diamondNorm_tensorId_le Φ) ?_
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [diamondNorm_eq_inducedTraceNorm Φ]
  refine inducedTraceNorm_le_of_forall_le (diamondNorm_nonneg (tensorId κ Φ)) fun X ↦ ?_
  let Y : Matrix (m × (κ × m)) (m × (κ × m)) ℂ :=
    Matrix.of fun p q ↦ if p.2.1 = k₀ ∧ q.2.1 = k₀ then X (p.1, p.2.2) (q.1, q.2.2) else 0
  let P₁ : Matrix (m × (κ × m)) (m × m) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2.1 = k₀ ∧ p.2.2 = q.2 then 1 else 0
  have hY : Y = P₁ * X * P₁ᴴ := by
    ext ⟨i₁, k₁, x₁⟩ ⟨i₂, k₂, x₂⟩
    simp only [Y, P₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply]
    by_cases hk : k₁ = k₀ ∧ k₂ = k₀
    · rcases hk with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, true_and]
      rw [Fintype.sum_eq_single i₂ (fun j hj ↦ by simp [hj.symm]),
        Fintype.sum_eq_single x₂ (fun y hy ↦ by simp [hy.symm])]
      simp only [and_self, ↓reduceIte, star_one, mul_one]
      rw [Fintype.sum_eq_single i₁ (fun j hj ↦ by simp [hj.symm]),
        Fintype.sum_eq_single x₁ (fun y hy ↦ by simp [hy.symm])]
      simp
    · have hk' : ¬ (k₁ = k₀ ∧ k₂ = k₀) := hk
      simp only [hk', ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun y₂ _ ↦ ?_
      by_cases hk₂ : k₂ = k₀
      · simp [show k₁ ≠ k₀ from fun h₁ ↦ hk ⟨h₁, hk₂⟩]
      · simp [hk₂]
  have hP₁ : ‖P₁‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖P₁.toEuclideanLin z‖ ^ 2 ≤ (1 * ‖z‖) ^ 2
    rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single k₀
      (fun k hk ↦ Finset.sum_eq_zero fun x _ ↦ by simp [P₁, toLpLin_apply, mulVec, dotProduct, hk])]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hent : (P₁.toEuclideanLin z).ofLp (i, (k₀, x)) = z.ofLp (i, x) := by
      simp only [P₁, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
        WithLp.ofLp_toLp]
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [hj.symm]),
        Fintype.sum_eq_single x (fun y hy ↦ by simp [hy.symm])]
      simp
    rw [hent]
  let Q₁ : Matrix (m × n) (m × (κ × n)) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 ∧ q.2.1 = k₀ ∧ p.2 = q.2.2 then 1 else 0
  have hQ₁ : ‖Q₁‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖Q₁.toEuclideanLin z‖ ^ 2 ≤ (1 * ‖z‖) ^ 2
    rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hslice : ∑ a : n, ‖(Q₁.toEuclideanLin z).ofLp (i, a)‖ ^ 2 =
        ∑ a : n, ‖z.ofLp (i, (k₀, a))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hent : (Q₁.toEuclideanLin z).ofLp (i, a) = z.ofLp (i, (k₀, a)) := by
        simp only [Q₁, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
          WithLp.ofLp_toLp]
        rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [hj.symm]),
          Fintype.sum_eq_single k₀ (fun k hk ↦ by simp [hk]),
          Fintype.sum_eq_single a (fun b hb ↦ by simp [hb.symm])]
        simp
      rw [hent]
    rw [hslice]
    exact Finset.single_le_sum
      (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg ‖z.ofLp (i, (k, a))‖) (Finset.mem_univ k₀)
  have hproj : Q₁ * tensorId m (tensorId κ Φ) Y * Q₁ᴴ = tensorId m Φ X := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [Q₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply]
    rw [Fintype.sum_eq_single i₂ (fun j hj ↦ by simp [hj.symm]),
      Fintype.sum_eq_single k₀ (fun k hk ↦ by simp [hk]),
      Fintype.sum_eq_single a₂ (fun b hb ↦ by simp [hb.symm])]
    simp only [and_self, ↓reduceIte, star_one, mul_one]
    rw [Fintype.sum_eq_single i₁ (fun j hj ↦ by simp [hj.symm]),
      Fintype.sum_eq_single k₀ (fun k hk ↦ by simp [hk]),
      Fintype.sum_eq_single a₁ (fun b hb ↦ by simp [hb.symm])]
    simp only [and_self, ↓reduceIte, one_mul, tensorId_apply]
    have hblk : (Matrix.of fun x y : m ↦
        (Matrix.of fun p q : κ × m ↦ Y (i₁, p) (i₂, q)) (k₀, x) (k₀, y)) =
        Matrix.of fun x y : m ↦ X (i₁, x) (i₂, y) := by ext x y; simp [Y]
    rw [hblk]
  have hY_norm : schattenNorm 1 Y ≤ schattenNorm 1 X :=
    hY ▸ schattenNorm_one_mul_mul_le_of_opNorm_le_one hP₁ (by rwa [l2_opNorm_conjTranspose]) X
  rw [← hproj]
  calc
    schattenNorm 1 (Q₁ * tensorId m (tensorId κ Φ) Y * Q₁ᴴ)
      ≤ schattenNorm 1 (tensorId m (tensorId κ Φ) Y) :=
        schattenNorm_one_mul_mul_le_of_opNorm_le_one hQ₁ (by rwa [l2_opNorm_conjTranspose]) _
    _ ≤ diamondNorm (tensorId κ Φ) * schattenNorm 1 Y :=
        schattenNorm_one_tensorId_apply_le (tensorId κ Φ) Y
    _ ≤ diamondNorm (tensorId κ Φ) * schattenNorm 1 X :=
        mul_le_mul_of_nonneg_left hY_norm (diamondNorm_nonneg (tensorId κ Φ))

/-- Every quantum channel (`IsCPTP`) has diamond norm at most `1`. -/
theorem IsCPTP.diamondNorm_le_one {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCPTP Φ) :
    diamondNorm Φ ≤ 1 := by
  classical
  rw [diamondNorm_eq_inducedTraceNorm]
  exact IsCPTP.inducedTraceNorm_le_one (hΦ.tensorId m)

/-- **Telescoping diamond-norm bound for channel compositions**: if `Ψ₁` and `Φ₂` are quantum
channels (`IsCPTP`), then
`diamondNorm (Ψ₂ ∘ₗ Φ₂ - Ψ₁ ∘ₗ Φ₁) ≤ diamondNorm (Ψ₂ - Ψ₁) + diamondNorm (Φ₂ - Φ₁)`. -/
theorem diamondNorm_comp_sub_comp_le_of_isCPTP [Fintype p]
    {Ψ₁ Ψ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ} {Φ₁ Φ₂ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ₁ : IsCPTP Ψ₁) (hΦ₂ : IsCPTP Φ₂) :
    diamondNorm (Ψ₂ ∘ₗ Φ₂ - Ψ₁ ∘ₗ Φ₁) ≤ diamondNorm (Ψ₂ - Ψ₁) + diamondNorm (Φ₂ - Φ₁) := by
  have htel : Ψ₂ ∘ₗ Φ₂ - Ψ₁ ∘ₗ Φ₁ = (Ψ₂ - Ψ₁) ∘ₗ Φ₂ + Ψ₁ ∘ₗ (Φ₂ - Φ₁) := by
    ext X a b
    simp [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  rw [htel]
  calc
    diamondNorm ((Ψ₂ - Ψ₁) ∘ₗ Φ₂ + Ψ₁ ∘ₗ (Φ₂ - Φ₁))
      ≤ diamondNorm ((Ψ₂ - Ψ₁) ∘ₗ Φ₂) + diamondNorm (Ψ₁ ∘ₗ (Φ₂ - Φ₁)) :=
        diamondNorm_add_le _ _
    _ ≤ diamondNorm (Ψ₂ - Ψ₁) * diamondNorm Φ₂ + diamondNorm Ψ₁ * diamondNorm (Φ₂ - Φ₁) :=
        add_le_add (diamondNorm_comp_le_general _ _) (diamondNorm_comp_le_general _ _)
    _ ≤ diamondNorm (Ψ₂ - Ψ₁) * 1 + 1 * diamondNorm (Φ₂ - Φ₁) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (IsCPTP.diamondNorm_le_one hΦ₂) (diamondNorm_nonneg _))
          (mul_le_mul_of_nonneg_right (IsCPTP.diamondNorm_le_one hΨ₁) (diamondNorm_nonneg _))
    _ = diamondNorm (Ψ₂ - Ψ₁) + diamondNorm (Φ₂ - Φ₁) := by ring

end DiamondNormGeneral

end DiamondNorm

/-! ### 4. Two-Qubit Transpose Separation Witness (`inducedTraceNorm = 1` vs `2 ≤ diamondNorm`) -/

section TransposeSeparation

/-- On any nonempty finite index type `m` over `ℂ`, matrix transposition (`transposeMap m`) has
induced trace norm equal to `1`. -/
theorem inducedTraceNorm_transposeMap {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    inducedTraceNorm (transposeMap m) = 1 := by
  refine le_antisymm ?_ ?_
  · exact inducedTraceNorm_le_iff.mpr fun X hX ↦ by
      simpa [PaperLib.QuantumChannel.transposeMap_apply] using hX
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    let e₀ : m → ℂ := Pi.single i₀ 1
    let ρ : Matrix m m ℂ := vecMulVec e₀ (star e₀)
    have hnorm : ‖WithLp.toLp 2 e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [e₀, hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [e₀]
    have hρ : schattenNorm 1 ρ = 1 := by
      rw [schattenNorm_one_vecMulVec, hnorm, mul_one]
    have hTρ : schattenNorm 1 (transposeMap m ρ) = 1 := by
      rw [PaperLib.QuantumChannel.transposeMap_apply, schattenNorm_one_transpose, hρ]
    exact hTρ ▸ le_inducedTraceNorm_of_le_one hρ.le

/-- Over `ℂ`, the `2 × 2` transpose map has induced trace norm `1`. -/
theorem inducedTraceNorm_transposeMap_fin_two :
    inducedTraceNorm (transposeMap (Fin 2)) = 1 :=
  inducedTraceNorm_transposeMap

/-- Separation witness on `Fin 2`: there exists a Hermitian-preserving, trace-preserving,
non-completely-positive `ℂ`-linear superoperator with induced trace norm `1` and diamond norm at
least `2`. -/
theorem exists_inducedTraceNorm_lt_diamondNorm_fin_two :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsHermitianPreserving Φ ∧ IsTracePreserving Φ ∧ ¬ IsCompletelyPositive Φ ∧
        inducedTraceNorm Φ = 1 ∧ 2 ≤ diamondNorm Φ :=
  ⟨transposeMap (Fin 2),
    transposeMap_isHermitianPreserving_isTracePreserving_not_isCompletelyPositive.1,
    transposeMap_isHermitianPreserving_isTracePreserving_not_isCompletelyPositive.2.1,
    transposeMap_isHermitianPreserving_isTracePreserving_not_isCompletelyPositive.2.2,
    inducedTraceNorm_transposeMap_fin_two,
    diamondNorm_transposeMap_fin_two.ge⟩

end TransposeSeparation

end QuantumChannel
