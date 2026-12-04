module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.FactorDistance
public import PaperLib.Probability.RandomMatrix.Hermitization
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Instances.Matrix

/-!
# Right Unitary Procrustes Perturbation, Measurable Thin SVD, and Balanced Gram Bounds

This module extends `PaperLib.Analysis.Matrix.UnitaryProcrustes.FactorDistance` with right unitary
Procrustes PSD alignment for arbitrary minimizers, continuity and Borel measurability of
`PaperLib.Matrix.rightProcrustesDist`, Borel-measurable thin singular value decomposition selection,
the Rayleigh-quotient form of the Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016, Lemma 5.4)
Gram-to-Procrustes comparison (`PaperLib.Matrix.rightProcrustesDist_sq_le_gram_sub_sq`), Hermitian
modulus Frobenius contraction, and the Cai–Wang–Wei (2018, eq. (23)) balanced-factor Gram
comparison over `[RCLike 𝕜]` (`𝕜 ∈ {ℝ, ℂ}`), proved entirely under standard Lean axioms.

## Main declarations

- **Right unitary Procrustes PSD alignment & regularity**:
  `PaperLib.Matrix.posSemidef_conjTranspose_mul_of_unitaryProcrustes`,
  `PaperLib.Matrix.isHermitian_conjTranspose_mul_of_unitaryProcrustes`,
  `PaperLib.Matrix.abs_schattenNorm_one_sub_le_sqrt_card_mul_matrixFrobNorm`,
  `PaperLib.Matrix.continuous_schattenNorm_one`,
  `PaperLib.Matrix.continuous_rightProcrustesDist`,
  `PaperLib.Matrix.measurable_rightProcrustesDist`.
- **Thin SVD & Borel-measurable thin SVD selection**:
  `PaperLib.Matrix.exists_thin_svd`, `PaperLib.Matrix.exists_measurable_thin_svd`,
  `PaperLib.Matrix.thinSVDU`, `PaperLib.Matrix.thinSVDV`, `PaperLib.Matrix.thinSVDU_def`,
  `PaperLib.Matrix.thinSVDV_def`, `PaperLib.Matrix.thinSVDU_spec`,
  `PaperLib.Matrix.measurable_thinSVDU`, `PaperLib.Matrix.measurable_thinSVDV`.
- **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016) Gram-to-Procrustes comparison**:
  `PaperLib.Matrix.rightProcrustesDist_sq_le_gram_sub_sq`.
- **Hermitian modulus contraction & Cai–Wang–Wei (2018) balanced Gram comparison**:
  `PaperLib.Matrix.matrixFrobNorm_cfcAbs_sub_le_of_isHermitian`,
  `PaperLib.Matrix.fromBlocks_balanced_gram_eq_cfcAbs_add_hermitize`,
  `PaperLib.Matrix.balancedSVDGram_sub_sq_le`.
- **Sharpness separation (`Fin 2`)**:
  `PaperLib.Matrix.exists_nonHermitian_matrixFrobNorm_cfcAbs_sub_gt`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory PaperLib.Matrix Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.Matrix

/-! ### 1. Right Unitary Procrustes PSD Alignment and Regularity -/

section RightUnitaryProcrustes

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k] [DecidableEq k]

/-- **PSD alignment at any right Procrustes minimizer**: for ANY `Q ∈ unitaryGroup k 𝕜` attaining
`matrixFrobNorm (A - B * Q) ^ 2 = rightProcrustesDist A B ^ 2`, the cross-Gram matrix
`(B * Q)ᴴ * A` is positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_of_unitaryProcrustes (A B : Matrix m k 𝕜)
    {Q : Matrix k k 𝕜} (hQ : Q ∈ unitaryGroup k 𝕜)
    (hmin : matrixFrobNorm (A - B * Q) ^ 2 = rightProcrustesDist A B ^ 2) :
    ((B * Q)ᴴ * A).PosSemidef := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hexp : matrixFrobNorm (A - B * Q) ^ 2 =
      matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 - 2 * RCLike.re (Aᴴ * B * Q).trace := by
    open scoped Matrix.Norms.Frobenius in
    rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm,
      matrixFrobNorm_eq_frobenius_norm]
    exact frobenius_sub_mul_unitary_sq_eq A B hQmul
  have hrp_sq : rightProcrustesDist A B ^ 2 =
      matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 - 2 * schattenNorm 1 (Bᴴ * A) := by
    open scoped Matrix.Norms.Frobenius in
    rw [rightProcrustesDist_sq, matrixFrobNorm_eq_frobenius_norm,
      matrixFrobNorm_eq_frobenius_norm]
  rw [hexp, hrp_sq] at hmin
  have htr : RCLike.re ((Bᴴ * A)ᴴ * Q).trace = schattenNorm 1 (Bᴴ * A) := by
    have h1 : Aᴴ * B * Q = (Bᴴ * A)ᴴ * Q := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    linarith [congrArg id hmin, congrArg (fun M ↦ RCLike.re M.trace) h1]
  obtain ⟨U, V, σ, hσ, hSVD⟩ := exists_unitary_svd (Bᴴ * A)
  let Q' : unitaryGroup k 𝕜 := ⟨Q, hQ⟩
  have hdiag1 := (re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd hσ hSVD Q').mp htr
  let W : unitaryGroup k 𝕜 := star U * Q' * V
  have hW_coe : (W : Matrix k k 𝕜) =
      (U : Matrix k k 𝕜)ᴴ * Q * (V : Matrix k k 𝕜) := rfl
  have hWstar_mem : ((star W : unitaryGroup k 𝕜) : Matrix k k 𝕜) ∈ unitaryGroup k 𝕜 := (star W).2
  have hWstar_col (i : k) : ∑ j : k, ‖(W : Matrix k k 𝕜)ᴴ j i‖ ^ 2 = 1 := by
    have hii := congrFun (congrFun (mem_unitaryGroup_iff'.mp hWstar_mem) i) i
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq,
      RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow] at hii
    have hre := congrArg RCLike.re hii
    simpa only [map_sum, RCLike.ofReal_re, RCLike.one_re, Unitary.coe_star,
      star_eq_conjTranspose] using hre
  have hWmulD : (W : Matrix k k 𝕜)ᴴ * diagonal (fun i ↦ (σ i : 𝕜)) =
      diagonal (fun i ↦ (σ i : 𝕜)) := by
    ext j i
    rw [Matrix.mul_diagonal]
    simp only [diagonal_apply]
    split_ifs with hji
    · subst hji
      rcases eq_or_lt_of_le (hσ j) with hj0 | hjpos
      · simp [← hj0]
      · have hWjj : (W : Matrix k k 𝕜) j j = 1 := by simpa [hW_coe] using hdiag1 j hjpos
        simp [conjTranspose_apply, hWjj]
    · rcases eq_or_lt_of_le (hσ i) with hi0 | hipos
      · simp [← hi0]
      · have hWii : (W : Matrix k k 𝕜) i i = 1 := by simpa [hW_coe] using hdiag1 i hipos
        have hsum := hWstar_col i
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ ‖(W : Matrix k k 𝕜)ᴴ l i‖ ^ 2)
          (Finset.mem_univ i)] at hsum
        have hdiag_norm : ‖(W : Matrix k k 𝕜)ᴴ i i‖ ^ 2 = 1 := by
          simp [conjTranspose_apply, hWii]
        rw [hdiag_norm] at hsum
        have hrest : ∑ l ∈ Finset.univ.erase i, ‖(W : Matrix k k 𝕜)ᴴ l i‖ ^ 2 = 0 := by linarith
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hrest j
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        have hWji : (W : Matrix k k 𝕜)ᴴ j i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
        rw [hWji, zero_mul]
  have hUUh : (U : Matrix k k 𝕜) * (U : Matrix k k 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  have hVVh : (V : Matrix k k 𝕜) * (V : Matrix k k 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.2
  have hQeq : Q = (U : Matrix k k 𝕜) * (W : Matrix k k 𝕜) * (V : Matrix k k 𝕜)ᴴ := by
    calc Q = ((U : Matrix k k 𝕜) * (U : Matrix k k 𝕜)ᴴ) * Q *
          ((V : Matrix k k 𝕜) * (V : Matrix k k 𝕜)ᴴ) := by
          rw [hUUh, hVVh, Matrix.one_mul, Matrix.mul_one]
      _ = (U : Matrix k k 𝕜) * (W : Matrix k k 𝕜) * (V : Matrix k k 𝕜)ᴴ := by
          rw [hW_coe]; simp only [Matrix.mul_assoc]
  have hQh : Qᴴ = (V : Matrix k k 𝕜) * (W : Matrix k k 𝕜)ᴴ * (U : Matrix k k 𝕜)ᴴ := by
    rw [hQeq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hUhU : (U : Matrix k k 𝕜)ᴴ * (U : Matrix k k 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  have hprod : (B * Q)ᴴ * A =
      (V : Matrix k k 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix k k 𝕜)ᴴ := by
    calc (B * Q)ᴴ * A
        = Qᴴ * (Bᴴ * A) := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = ((V : Matrix k k 𝕜) * (W : Matrix k k 𝕜)ᴴ * (U : Matrix k k 𝕜)ᴴ) *
            ((U : Matrix k k 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix k k 𝕜)ᴴ) := by
          rw [hQh, hSVD]
      _ = (V : Matrix k k 𝕜) * ((W : Matrix k k 𝕜)ᴴ *
            (((U : Matrix k k 𝕜)ᴴ * (U : Matrix k k 𝕜)) * diagonal (fun i ↦ (σ i : 𝕜)))) *
            (V : Matrix k k 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix k k 𝕜) * ((W : Matrix k k 𝕜)ᴴ * diagonal (fun i ↦ (σ i : 𝕜))) *
            (V : Matrix k k 𝕜)ᴴ := by
          rw [hUhU, Matrix.one_mul]
      _ = (V : Matrix k k 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix k k 𝕜)ᴴ := by
          rw [hWmulD]
  rw [hprod]
  exact (posSemidef_diagonal_iff.mpr fun i ↦
    RCLike.ofReal_nonneg.mpr (hσ i)).mul_mul_conjTranspose_same (V : Matrix k k 𝕜)

/-- At any right Procrustes minimizer `Q ∈ unitaryGroup k 𝕜`, `(B * Q)ᴴ * (A - B * Q)` is
Hermitian. -/
theorem isHermitian_conjTranspose_mul_of_unitaryProcrustes (A B : Matrix m k 𝕜)
    {Q : Matrix k k 𝕜} (hQ : Q ∈ unitaryGroup k 𝕜)
    (hmin : matrixFrobNorm (A - B * Q) ^ 2 = rightProcrustesDist A B ^ 2) :
    ((B * Q)ᴴ * (A - B * Q)).IsHermitian := by
  rw [Matrix.mul_sub]
  exact (posSemidef_conjTranspose_mul_of_unitaryProcrustes A B hQ hmin).isHermitian.sub
    (posSemidef_conjTranspose_mul_self (B * Q)).isHermitian

/-- Lipschitz bound for `schattenNorm 1`:
`|schattenNorm 1 A - schattenNorm 1 B| ≤ √|k| * matrixFrobNorm (A - B)`. -/
theorem abs_schattenNorm_one_sub_le_sqrt_card_mul_matrixFrobNorm (A B : Matrix m k 𝕜) :
    |schattenNorm 1 A - schattenNorm 1 B| ≤
      Real.sqrt (Fintype.card k : ℝ) * matrixFrobNorm (A - B) := by
  have htri (X Y : Matrix m k 𝕜) :
      schattenNorm 1 X - schattenNorm 1 Y ≤ schattenNorm 1 (X - Y) := by
    have h := schattenNorm_add_le (le_refl (1 : ℝ)) Y (X - Y)
    rw [add_sub_cancel] at h
    linarith
  have hsymm : schattenNorm 1 (B - A) = schattenNorm 1 (A - B) := by
    rw [← neg_sub A B, ← neg_one_smul 𝕜 (A - B), schattenNorm_smul zero_lt_one, norm_neg,
      norm_one, one_mul]
  have habs : |schattenNorm 1 A - schattenNorm 1 B| ≤ schattenNorm 1 (A - B) := by
    refine abs_sub_le_iff.mpr ⟨htri A B, ?_⟩
    rw [← hsymm]
    exact htri B A
  have hrk : Real.sqrt ((A - B).rank : ℝ) ≤ Real.sqrt (Fintype.card k : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (A - B).rank_le_card_width)
  have hbound :
      schattenNorm 1 (A - B) ≤ Real.sqrt (Fintype.card k : ℝ) * matrixFrobNorm (A - B) := by
    rw [← matrixNuclearNorm_eq_schattenNorm_one]
    exact (matrixNuclearNorm_le_sqrt_rank_mul_matrixFrobNorm (A - B)).trans
      (mul_le_mul_of_nonneg_right hrk (matrixFrobNorm_nonneg _))
  exact habs.trans hbound

/-- Continuity of `schattenNorm 1 : Matrix m k 𝕜 → ℝ`. -/
theorem continuous_schattenNorm_one :
    Continuous (schattenNorm 1 : Matrix m k 𝕜 → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hfrob : Tendsto (fun B : Matrix m k 𝕜 ↦ Real.sqrt (Fintype.card k : ℝ) *
      matrixFrobNorm (B - A)) (𝓝 A) (𝓝 0) := by
    have hcont : Continuous (fun B : Matrix m k 𝕜 ↦
        Real.sqrt (Fintype.card k : ℝ) * matrixFrobNorm (B - A)) :=
      continuous_const.mul (continuous_matrixFrobNorm.comp (continuous_id.sub continuous_const))
    simpa [sub_self, matrixFrobNorm_zero] using (hcont.continuousAt (x := A)).tendsto
  filter_upwards [hfrob (Metric.ball_mem_nhds 0 hε)] with B hB
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (matrixFrobNorm_nonneg _))] at hB
  rw [Real.dist_eq]
  exact (abs_schattenNorm_one_sub_le_sqrt_card_mul_matrixFrobNorm B A).trans_lt hB

/-- Joint continuity of `Matrix.rightProcrustesDist` on `Matrix m k 𝕜 × Matrix m k 𝕜`. -/
@[fun_prop]
theorem continuous_rightProcrustesDist :
    Continuous (fun p : Matrix m k 𝕜 × Matrix m k 𝕜 ↦ rightProcrustesDist p.1 p.2) := by
  have hmul : Continuous (fun p : Matrix m k 𝕜 × Matrix m k 𝕜 ↦ p.2ᴴ * p.1) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply]
    fun_prop
  have hsq :
      Continuous (fun p : Matrix m k 𝕜 × Matrix m k 𝕜 ↦ rightProcrustesDist p.1 p.2 ^ 2) := by
    have heq : (fun p : Matrix m k 𝕜 × Matrix m k 𝕜 ↦ rightProcrustesDist p.1 p.2 ^ 2) =
        fun p ↦ matrixFrobNorm p.1 ^ 2 + matrixFrobNorm p.2 ^ 2 -
          2 * schattenNorm 1 (p.2ᴴ * p.1) := by
      ext p
      open scoped Matrix.Norms.Frobenius in
      rw [rightProcrustesDist_sq, matrixFrobNorm_eq_frobenius_norm,
        matrixFrobNorm_eq_frobenius_norm]
    rw [heq]
    exact ((continuous_matrixFrobNorm.comp continuous_fst).pow 2).add
      ((continuous_matrixFrobNorm.comp continuous_snd).pow 2) |>.sub
      (continuous_const.mul (continuous_schattenNorm_one.comp hmul))
  simpa only [Real.sqrt_sq (rightProcrustesDist_nonneg _ _)] using hsq.sqrt

/-- Joint Borel measurability of `Matrix.rightProcrustesDist` on
`Matrix m k 𝕜 × Matrix m k 𝕜`. -/
@[fun_prop]
theorem measurable_rightProcrustesDist :
    Measurable (fun p : Matrix m k 𝕜 × Matrix m k 𝕜 ↦ rightProcrustesDist p.1 p.2) :=
  continuous_rightProcrustesDist.measurable

end RightUnitaryProcrustes

/-! ### 2. Thin SVD and Borel-Measurable Thin SVD Selection -/

section ThinSVD

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Thin singular value decomposition**: every matrix `A : Matrix m n 𝕜` of rank `≤ r` (with
`r ≤ |m|` and `r ≤ |n|`) factors as `U * diagonal σ_r * Vᴴ` with `Uᴴ * U = 1` and `Vᴴ * V = 1`. -/
theorem exists_thin_svd (A : Matrix m n 𝕜) {r : ℕ} (hA : A.rank ≤ r)
    (hm : r ≤ Fintype.card m) (hn : r ≤ Fintype.card n) :
    ∃ (U : Matrix m (Fin r) 𝕜) (V : Matrix n (Fin r) 𝕜),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      A = U * diagonal (fun i : Fin r ↦ (A.toEuclideanLin.singularValues i : 𝕜)) * Vᴴ := by
  let T := A.toEuclideanLin
  have hm' : r ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := by simpa [finrank_euclideanSpace] using hm
  have hn' : r ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by simpa [finrank_euclideanSpace] using hn
  let v := T.rightSingularBasis
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let idxM (i : Fin r) : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)) :=
    ⟨i, i.isLt.trans_le hm'⟩
  let idxN (i : Fin r) : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    ⟨i, i.isLt.trans_le hn'⟩
  let U : Matrix m (Fin r) 𝕜 := Matrix.of fun a i ↦ (w (idxM i)).ofLp a
  let V : Matrix n (Fin r) 𝕜 := Matrix.of fun b i ↦ (v (idxN i)).ofLp b
  refine ⟨U, V, ?_, ?_, ?_⟩
  · ext i j
    have hinner : (Uᴴ * U) i j = ⟪w (idxM i), w (idxM j)⟫_𝕜 := by
      simp [U, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp w.orthonormal]
    simp [idxM, Fin.ext_iff, Matrix.one_apply]
  · ext i j
    have hinner : (Vᴴ * V) i j = ⟪v (idxN i), v (idxN j)⟫_𝕜 := by
      simp [V, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp v.orthonormal]
    simp [idxN, Fin.ext_iff, Matrix.one_apply]
  · ext a b
    have hAb : (T (EuclideanSpace.single b 1)).ofLp a = A a b := by
      simp [T, toEuclideanLin, toLpLin_apply, Matrix.mulVec_single, EuclideanSpace.single]
    rw [← hAb, T.apply_eq_sum_singularValues_smul (EuclideanSpace.single b 1)]
    have hsum_lp :
        (∑ j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
            ((T.singularValues j : ℝ) : 𝕜) •
              ⟪v j, EuclideanSpace.single b 1⟫_𝕜 • T.leftSingularVector j).ofLp a =
          ∑ j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
            (T.singularValues j : 𝕜) * star ((v j).ofLp b) * (T.leftSingularVector j).ofLp a := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv_inner : ⟪v j, EuclideanSpace.single b 1⟫_𝕜 = star ((v j).ofLp b) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, hv_inner, smul_eq_mul, mul_assoc]
    rw [hsum_lp]
    have hidxN_inj : Function.Injective idxN := fun i j hij ↦ by
      simpa [idxN, Fin.ext_iff] using hij
    have hsplit :
        (∑ j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
            (T.singularValues j : 𝕜) * star ((v j).ofLp b) * (T.leftSingularVector j).ofLp a) =
          ∑ i : Fin r,
            (T.singularValues i : 𝕜) * star ((v (idxN i)).ofLp b) *
              (w (idxM i)).ofLp a := by
      have hsub :
          (∑ j ∈ Finset.univ.image idxN,
              (T.singularValues j : 𝕜) * star ((v j).ofLp b) *
                (T.leftSingularVector j).ofLp a) =
            ∑ j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
              (T.singularValues j : 𝕜) * star ((v j).ofLp b) *
                (T.leftSingularVector j).ofLp a := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hnotlt : ¬ (j : ℕ) < r := fun hlt ↦
          hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hzero : T.singularValues j = 0 := by
          rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
            ← A.rank_eq_finrank_range_toEuclideanLin]
          exact hA.trans (Nat.le_of_not_lt hnotlt)
        simp [hzero]
      rw [← hsub, Finset.sum_image fun i _ j _ hij ↦ hidxN_inj hij]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hσ : T.singularValues i = 0
      · simp [idxN, hσ]
      · have hleft : w (idxM i) = T.leftSingularVector (idxN i) := hw (idxN i) (idxM i) rfl hσ
        simp [idxN, hleft]
    rw [hsplit]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, U, V, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma continuous_singularValues_toEuclideanLin (i : ℕ) :
    Continuous (fun A : Matrix m n 𝕜 ↦ A.toEuclideanLin.singularValues i) := by
  by_cases hi : i < min (Fintype.card n) (Fintype.card m)
  · rw [continuous_iff_continuousAt]
    intro A
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hfrob : Tendsto (fun B : Matrix m n 𝕜 ↦ matrixFrobNorm (B - A)) (𝓝 A) (𝓝 0) := by
      have hcont : Continuous (fun B : Matrix m n 𝕜 ↦ matrixFrobNorm (B - A)) :=
        continuous_matrixFrobNorm.comp (continuous_id.sub continuous_const)
      simpa [sub_self, matrixFrobNorm_zero] using (hcont.continuousAt (x := A)).tendsto
    filter_upwards [hfrob (Metric.ball_mem_nhds 0 hε)] with B hB
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (matrixFrobNorm_nonneg _)] at hB
    have hhw := sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq B A
      (k := min (Fintype.card n) (Fintype.card m))
    have hterm : (B.toEuclideanLin.singularValues i - A.toEuclideanLin.singularValues i) ^ 2 ≤
        matrixFrobNorm (B - A) ^ 2 := by
      have hsingle := Finset.single_le_sum
        (f := fun k : Fin (min (Fintype.card n) (Fintype.card m)) ↦
          (B.toEuclideanLin.singularValues k - A.toEuclideanLin.singularValues k) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ ⟨i, hi⟩)
      rw [matrixFrobNorm_eq_frobenius_norm]
      exact hsingle.trans hhw
    have habs : |B.toEuclideanLin.singularValues i - A.toEuclideanLin.singularValues i| ≤
        matrixFrobNorm (B - A) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (matrixFrobNorm_nonneg _)]
      exact Real.sqrt_le_sqrt hterm
    rw [Real.dist_eq]
    exact habs.trans_lt hB
  · have hconst : (fun A : Matrix m n 𝕜 ↦ A.toEuclideanLin.singularValues i) = fun _ ↦ 0 := by
      ext A
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← A.rank_eq_finrank_range_toEuclideanLin]
      have hle : min (Fintype.card n) (Fintype.card m) ≤ i := Nat.le_of_not_lt hi
      exact (le_min A.rank_le_card_width A.rank_le_card_height).trans hle
    rw [hconst]
    exact continuous_const

private lemma continuous_matrix_mul {a b c : Type*} [Fintype b] :
    Continuous (fun q : Matrix a b 𝕜 × Matrix b c 𝕜 ↦ q.1 * q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

private lemma continuous_matrix_conjTranspose {a b : Type*} :
    Continuous (fun A : Matrix a b 𝕜 ↦ Aᴴ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_id))

/-- **Borel-measurable thin SVD selection**: for `r ≤ |m|` and `r ≤ |n|`, there exist Borel
measurable maps `U : Matrix m n 𝕜 → Matrix m (Fin r) 𝕜` and `V : Matrix m n 𝕜 → Matrix n (Fin r) 𝕜`
yielding a valid thin SVD for every matrix `A` with `A.rank ≤ r`. -/
theorem exists_measurable_thin_svd (r : ℕ) (hm : r ≤ Fintype.card m) (hn : r ≤ Fintype.card n) :
    ∃ (U : Matrix m n 𝕜 → Matrix m (Fin r) 𝕜) (V : Matrix m n 𝕜 → Matrix n (Fin r) 𝕜),
      Measurable U ∧ Measurable V ∧
      ∀ A : Matrix m n 𝕜, A.rank ≤ r →
        (U A)ᴴ * U A = 1 ∧ (V A)ᴴ * V A = 1 ∧
        A = U A * diagonal (fun i : Fin r ↦ (A.toEuclideanLin.singularValues i : 𝕜)) * (V A)ᴴ := by
  classical
  let Z := {A : Matrix m n 𝕜 // A.rank ≤ r}
  let X := Matrix m (Fin r) 𝕜 × Matrix n (Fin r) 𝕜
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Matrix m (Fin r) 𝕜) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyMetrizableSpace (m → Fin r → 𝕜))
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Matrix n (Fin r) 𝕜) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyMetrizableSpace (n → Fin r → 𝕜))
  have : PolishSpace X := PolishSpace.mk
  have : SigmaCompactSpace X := inferInstance
  let M : Z → Set X := fun A ↦
    {p : X | p.1ᴴ * p.1 = 1 ∧ p.2ᴴ * p.2 = 1 ∧
      A.1 = p.1 * diagonal (fun i : Fin r ↦ (A.1.toEuclideanLin.singularValues i : 𝕜)) * p.2ᴴ}
  have hcont_diag : Continuous (fun A : Z ↦
      diagonal (fun i : Fin r ↦ (A.1.toEuclideanLin.singularValues i : 𝕜))) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      exact RCLike.continuous_ofReal.comp
        ((continuous_singularValues_toEuclideanLin (m := m) (n := n) (𝕜 := 𝕜) i).comp
          continuous_subtype_val)
    · simpa only [diagonal_apply_ne _ hij] using continuous_const
  have hgraph : IsClosed {q : Z × X | q.2 ∈ M q.1} := by
    have h1 : IsClosed {q : Z × X | q.2.1ᴴ * q.2.1 = 1} :=
      isClosed_eq
        (continuous_matrix_mul.comp
          ((continuous_matrix_conjTranspose.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_fst.comp continuous_snd)))
        continuous_const
    have h2 : IsClosed {q : Z × X | q.2.2ᴴ * q.2.2 = 1} :=
      isClosed_eq
        (continuous_matrix_mul.comp
          ((continuous_matrix_conjTranspose.comp (continuous_snd.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))
        continuous_const
    have h3 : IsClosed {q : Z × X | q.1.1 = q.2.1 *
        diagonal (fun i : Fin r ↦ (q.1.1.toEuclideanLin.singularValues i : 𝕜)) * q.2.2ᴴ} := by
      refine isClosed_eq (continuous_subtype_val.comp continuous_fst) ?_
      have hleft : Continuous (fun q : Z × X ↦ q.2.1 *
          diagonal (fun i : Fin r ↦ (q.1.1.toEuclideanLin.singularValues i : 𝕜))) :=
        continuous_matrix_mul.comp ((continuous_fst.comp continuous_snd).prodMk
          (hcont_diag.comp continuous_fst))
      exact continuous_matrix_mul.comp
        (hleft.prodMk (continuous_matrix_conjTranspose.comp (continuous_snd.comp continuous_snd)))
    exact h1.inter (h2.inter h3)
  have hclosed (A : Z) : IsClosed (M A) :=
    hgraph.preimage (continuous_const.prodMk continuous_id)
  have hne (A : Z) : (M A).Nonempty := by
    obtain ⟨U, V, hU, hV, hAV⟩ := exists_thin_svd A.1 A.2 hm hn
    exact ⟨(U, V), hU, hV, hAV⟩
  have hK {K : Set X} (hK : IsCompact K) : IsClosed {A : Z | (M A ∩ K).Nonempty} := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hc : IsClosed {q : Z × K | (q.2 : X) ∈ M q.1} :=
      hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨p, hpM, hpK⟩ ↦ ⟨p, hpK, hpM⟩, fun ⟨p, hpK, hpM⟩ ↦ ⟨p, hpM, hpK⟩⟩
  have hMmeas (U : Set X) (hU : IsOpen U) : MeasurableSet {A : Z | (M A ∩ U).Nonempty} := by
    let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    set K : ℕ → ℕ → Set X := fun k j ↦ C k ∩ compactCovering X j
    have hKc (k j : ℕ) : IsCompact (K k j) :=
      (isCompact_compactCovering X j).inter_left (hCc k)
    have hKU : {A : Z | (M A ∩ U).Nonempty} =
        ⋃ k, ⋃ j, {A : Z | (M A ∩ K k j).Nonempty} := by
      ext A
      simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, ← Set.nonempty_iUnion, ← Set.inter_iUnion,
        iUnion_compactCovering, Set.inter_univ, ← hCU]
    rw [hKU]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun j ↦ (hK (hKc k j)).measurableSet
  obtain ⟨f, hf_meas, hf_mem⟩ := TauCeti.exists_measurable_forall_mem hclosed hne hMmeas
  let s : Set (Matrix m n 𝕜) := {A | A.rank ≤ r}
  have hs_meas : MeasurableSet s := (isClosed_setOfPred_rank_le r).measurableSet
  let g : Matrix m n 𝕜 → X := fun A ↦ if h : A.rank ≤ r then f ⟨A, h⟩ else 0
  have hg_meas : Measurable g := by
    intro t ht
    have hpre : g ⁻¹' t = (Subtype.val '' (f ⁻¹' t)) ∪ (if (0 : X) ∈ t then sᶜ else ∅) := by
      ext A
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      by_cases hA : A.rank ≤ r
      · by_cases h0 : (0 : X) ∈ t <;> simp [g, s, hA, h0]
      · by_cases h0 : (0 : X) ∈ t <;> simp [g, s, hA, h0]
    rw [hpre]
    refine (MeasurableSet.subtype_image hs_meas (hf_meas ht)).union ?_
    by_cases h0 : (0 : X) ∈ t
    · simp [h0, hs_meas.compl]
    · simp [h0]
  refine ⟨fun A ↦ (g A).1, fun A ↦ (g A).2, measurable_fst.comp hg_meas,
    measurable_snd.comp hg_meas, fun A hA ↦ ?_⟩
  have h := hf_mem ⟨A, hA⟩
  simpa [g, M, hA] using h

end ThinSVD

section ThinSVDDefs

/-- Canonical Borel-measurable left thin singular factor `U : Matrix m (Fin r) 𝕜` of
`A : Matrix m n 𝕜` at target rank `r`. -/
def thinSVDU (r : ℕ) (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : Matrix m (Fin r) 𝕜 :=
  if h : r ≤ Fintype.card m ∧ r ≤ Fintype.card n then
    (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose A
  else 0

/-- Definitional expansion of `Matrix.thinSVDU`. -/
theorem thinSVDU_def (r : ℕ) (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    thinSVDU r m n 𝕜 A =
      if h : r ≤ Fintype.card m ∧ r ≤ Fintype.card n then
        (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose A
      else 0 := by rfl

/-- Canonical Borel-measurable right thin singular factor `V : Matrix n (Fin r) 𝕜` of
`A : Matrix m n 𝕜` at target rank `r`. -/
def thinSVDV (r : ℕ) (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : Matrix n (Fin r) 𝕜 :=
  if h : r ≤ Fintype.card m ∧ r ≤ Fintype.card n then
    (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose_spec.choose A
  else 0

/-- Definitional expansion of `Matrix.thinSVDV`. -/
theorem thinSVDV_def (r : ℕ) (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    thinSVDV r m n 𝕜 A =
      if h : r ≤ Fintype.card m ∧ r ≤ Fintype.card n then
        (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose_spec.choose A
      else 0 := by rfl

/-- Specification of `Matrix.thinSVDU` and `Matrix.thinSVDV`: whenever `A.rank ≤ r`, `r ≤ |m|`,
and `r ≤ |n|`, both have orthonormal columns and reconstruct `A`. -/
theorem thinSVDU_spec {r : ℕ} {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : A.rank ≤ r) (hm : r ≤ Fintype.card m) (hn : r ≤ Fintype.card n) :
    (thinSVDU r m n 𝕜 A)ᴴ * thinSVDU r m n 𝕜 A = 1 ∧
    (thinSVDV r m n 𝕜 A)ᴴ * thinSVDV r m n 𝕜 A = 1 ∧
    A = thinSVDU r m n 𝕜 A *
      diagonal (fun i : Fin r ↦ (A.toEuclideanLin.singularValues i : 𝕜)) *
      (thinSVDV r m n 𝕜 A)ᴴ := by
  have h : r ≤ Fintype.card m ∧ r ≤ Fintype.card n := ⟨hm, hn⟩
  rw [thinSVDU_def, thinSVDV_def, dite_eq_left_of_eq_true (eq_true h),
    dite_eq_left_of_eq_true (eq_true h)]
  exact
    (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose_spec.choose_spec.2.2
      A hA

/-- Borel measurability of `Matrix.thinSVDU r m n 𝕜`. -/
@[fun_prop]
theorem measurable_thinSVDU (r : ℕ) (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] : Measurable (thinSVDU r m n 𝕜) := by
  by_cases h : r ≤ Fintype.card m ∧ r ≤ Fintype.card n
  · have hfun : thinSVDU r m n 𝕜 =
        (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose := by
      ext A; simp [thinSVDU_def, h]
    rw [hfun]
    exact
      (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose_spec.choose_spec.1
  · have hfun : thinSVDU r m n 𝕜 = 0 := by ext A; simp [thinSVDU_def, h]
    rw [hfun]
    exact measurable_const

/-- Borel measurability of `Matrix.thinSVDV r m n 𝕜`. -/
@[fun_prop]
theorem measurable_thinSVDV (r : ℕ) (m n 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] : Measurable (thinSVDV r m n 𝕜) := by
  by_cases h : r ≤ Fintype.card m ∧ r ≤ Fintype.card n
  · have hfun : thinSVDV r m n 𝕜 =
        (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose_spec.choose := by
      ext A; simp [thinSVDV_def, h]
    rw [hfun]
    exact
      (exists_measurable_thin_svd (𝕜 := 𝕜) (m := m) (n := n) r h.1 h.2).choose_spec.choose_spec.2.1
  · have hfun : thinSVDV r m n 𝕜 = 0 := by ext A; simp [thinSVDV_def, h]
    rw [hfun]
    exact measurable_const

end ThinSVDDefs

/-! ### 3. Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016) Gram-to-Procrustes Bound -/

section TuGramBound

/-- **Rayleigh-quotient form of Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016, Lemma 5.4)**:
with exact sharp constant `2 * (√2 - 1)`, for any `X Y : Matrix m r 𝕜` where `Y` satisfies the
lower singular bound `σ_min ^ 2 * ‖v‖₂² ≤ ‖Y v‖₂²`,
`2 * (Real.sqrt 2 - 1) * σ_min ^ 2 * rightProcrustesDist X Y ^ 2 ≤
  matrixFrobNorm (X * Xᴴ - Y * Yᴴ) ^ 2`. -/
theorem rightProcrustesDist_sq_le_gram_sub_sq {𝕜 m r : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype r] [DecidableEq r] (X Y : Matrix m r 𝕜) {σ_min : ℝ}
    (hY : ∀ v : r → 𝕜, σ_min ^ 2 * (∑ i, ‖v i‖ ^ 2) ≤ ∑ j, ‖(Y *ᵥ v) j‖ ^ 2) :
    2 * (Real.sqrt 2 - 1) * σ_min ^ 2 * rightProcrustesDist X Y ^ 2 ≤
      matrixFrobNorm (X * Xᴴ - Y * Yᴴ) ^ 2 := by
  classical
  by_cases hr : IsEmpty r
  · have hX0 : X = 0 := by ext i j; exact isEmptyElim j
    have hY0 : Y = 0 := by ext i j; exact isEmptyElim j
    rw [hX0, hY0, rightProcrustesDist_self, zero_pow two_ne_zero, mul_zero]
    exact sq_nonneg _
  · rw [not_isEmpty_iff] at hr
    let i₀ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 r)) :=
      ⟨Fintype.card r - 1, by
        simpa [finrank_euclideanSpace] using Nat.sub_lt Fintype.card_pos one_pos⟩
    let u : EuclideanSpace 𝕜 r := Y.toEuclideanLin.rightSingularBasis i₀
    have hu_sq : ∑ i : r, ‖u.ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq u,
        Y.toEuclideanLin.rightSingularBasis.norm_eq_one i₀, one_pow]
    have hYu_sq : ∑ j : m, ‖(Y *ᵥ u.ofLp) j‖ ^ 2 =
        Y.toEuclideanLin.singularValues (Fintype.card r - 1) ^ 2 := by
      have hnorm : ‖Y.toEuclideanLin u‖ ^ 2 = ∑ j : m, ‖(Y *ᵥ u.ofLp) j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [toEuclideanLin, toLpLin_apply]
      rw [← hnorm]
      dsimp only [u]
      rw [Y.toEuclideanLin.norm_apply_rightSingularBasis i₀]
    have hσ_le : σ_min ^ 2 ≤ (Y * Yᴴ).toEuclideanLin.singularValues (Fintype.card r - 1) := by
      rw [singularValues_mul_conjTranspose, ← hYu_sq]
      simpa [hu_sq] using hY u.ofLp
    have hconst_nn : 0 ≤ 2 * (Real.sqrt 2 - 1) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hmul : 2 * (Real.sqrt 2 - 1) * σ_min ^ 2 * rightProcrustesDist X Y ^ 2 ≤
        2 * (Real.sqrt 2 - 1) * (Y * Yᴴ).toEuclideanLin.singularValues (Fintype.card r - 1) *
          rightProcrustesDist X Y ^ 2 := by
      rw [mul_assoc (2 * (Real.sqrt 2 - 1)), mul_assoc (2 * (Real.sqrt 2 - 1))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hσ_le (sq_nonneg _)) hconst_nn
    rw [matrixFrobNorm_eq_frobenius_norm]
    exact hmul.trans (tu_factor_distance_sq_le X Y)

end TuGramBound

/-! ### 4. Hermitian Modulus Contraction and Cai–Wang–Wei (2018) Balanced Gram Bound -/

section BalancedGram

attribute [local instance] Classical.decEq

/-- **Hermitian modulus Frobenius contraction**: for any Hermitian matrices
`H₁ H₂ : Matrix n n 𝕜`, `matrixFrobNorm (CFC.abs H₁ - CFC.abs H₂) ≤ matrixFrobNorm (H₁ - H₂)`. -/
theorem matrixFrobNorm_cfcAbs_sub_le_of_isHermitian {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {H₁ H₂ : Matrix n n 𝕜} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    matrixFrobNorm (CFC.abs H₁ - CFC.abs H₂) ≤ matrixFrobNorm (H₁ - H₂) := by
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  have hexp_herm (A B : Matrix n n 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian) :
      matrixFrobNorm (A - B) ^ 2 =
        matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 - 2 * RCLike.re (A * B).trace := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul A,
      matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul B, conjTranspose_sub, hA.eq, hB.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      trace_mul_comm B A, map_sub, map_sub, map_sub]
    ring
  have hnorm_abs (H : Matrix n n 𝕜) : matrixFrobNorm (CFC.abs H) ^ 2 = matrixFrobNorm H ^ 2 := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, (isHermitian_abs H).eq,
      Matrix.abs_mul_self]
  have hcross : RCLike.re (H₁ * H₂).trace ≤ RCLike.re (CFC.abs H₁ * CFC.abs H₂).trace := by
    have h1_id : cfc (fun x : ℝ ↦ x) H₁ = H₁ := cfc_id ℝ H₁ h₁.isSelfAdjoint
    have h2_id : cfc (fun x : ℝ ↦ x) H₂ = H₂ := cfc_id ℝ H₂ h₂.isSelfAdjoint
    have htr_id : RCLike.re (H₁ * H₂).trace = ∑ i, ∑ j, h₁.eigenvalues i * h₂.eigenvalues j *
        ‖⟪h₁.eigenvectorBasis i, h₂.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
      have h := h₁.re_trace_cfc_mul_cfc h₂ (fun x ↦ x) (fun x ↦ x)
      rwa [h1_id, h2_id] at h
    have htr_abs : RCLike.re (CFC.abs H₁ * CFC.abs H₂).trace =
        ∑ i, ∑ j, |h₁.eigenvalues i| * |h₂.eigenvalues j| *
          ‖⟪h₁.eigenvectorBasis i, h₂.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
      simpa only [h₁.abs_eq_cfc_abs, h₂.abs_eq_cfc_abs] using
        h₁.re_trace_cfc_mul_cfc h₂ abs abs
    rw [htr_id, htr_abs]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (le_abs_self _).trans_eq (abs_mul _ _)
  rw [hexp_herm (CFC.abs H₁) (CFC.abs H₂) (isHermitian_abs H₁) (isHermitian_abs H₂),
    hexp_herm H₁ H₂ h₁ h₂, hnorm_abs H₁, hnorm_abs H₂]
  linarith

private lemma cfcAbs_hermitize_eq_fromBlocks {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r]
    {L : Matrix m r 𝕜} {R : Matrix n r 𝕜} {A : Matrix m n 𝕜}
    (hA : A = L * Rᴴ) (hbal : Lᴴ * L = Rᴴ * R) :
    CFC.abs (hermitize A) = fromBlocks (L * Lᴴ) 0 0 (R * Rᴴ) := by
  let B : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks (L * Lᴴ) 0 0 (R * Rᴴ)
  have hB_psd : B.PosSemidef := by
    have hfac : B = fromBlocks L 0 0 R * (fromBlocks L 0 0 R)ᴴ := by
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [B]
    rw [hfac]
    exact posSemidef_self_mul_conjTranspose (fromBlocks L 0 0 R)
  have hB_sq : B * B = (hermitize A)ᴴ * hermitize A := by
    have hL : L * Lᴴ * (L * Lᴴ) = A * Aᴴ := by
      calc L * Lᴴ * (L * Lᴴ) = L * (Lᴴ * L) * Lᴴ := by simp only [Matrix.mul_assoc]
        _ = L * (Rᴴ * R) * Lᴴ := by rw [hbal]
        _ = (L * Rᴴ) * (L * Rᴴ)ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = A * Aᴴ := by rw [← hA]
    have hR : R * Rᴴ * (R * Rᴴ) = Aᴴ * A := by
      calc R * Rᴴ * (R * Rᴴ) = R * (Rᴴ * R) * Rᴴ := by simp only [Matrix.mul_assoc]
        _ = R * (Lᴴ * L) * Rᴴ := by rw [hbal]
        _ = (L * Rᴴ)ᴴ * (L * Rᴴ) := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Aᴴ * A := by rw [← hA]
    calc B * B = fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A) := by
          simp only [B, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
            hL, hR]
      _ = hermitize A ^ 2 := (hermitize_sq A).symm
      _ = (hermitize A)ᴴ * hermitize A := by rw [sq, (isHermitian_hermitize A).eq]
  exact CFC.sqrt_unique hB_sq hB_psd.nonneg

/-- **Balanced SVD Gram identity (Cai–Wang–Wei 2018)**: if `L : Matrix m r 𝕜` and
`R : Matrix n r 𝕜` satisfy `A = L * Rᴴ` and the balance condition `Lᴴ * L = Rᴴ * R`, then for
`M := fromRows L R : Matrix (m ⊕ n) r 𝕜`, `M * Mᴴ = CFC.abs (hermitize A) + hermitize A`. -/
theorem fromBlocks_balanced_gram_eq_cfcAbs_add_hermitize {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r]
    {L : Matrix m r 𝕜} {R : Matrix n r 𝕜} {A : Matrix m n 𝕜}
    (hA : A = L * Rᴴ) (hbal : Lᴴ * L = Rᴴ * R) :
    fromRows L R * (fromRows L R)ᴴ = CFC.abs (hermitize A) + hermitize A := by
  have habs := cfcAbs_hermitize_eq_fromBlocks hA hbal
  have hM : fromRows L R * (fromRows L R)ᴴ = fromBlocks (L * Lᴴ) A Aᴴ (R * Rᴴ) := by
    have hconj : (fromRows L R)ᴴ = fromCols Lᴴ Rᴴ := by
      ext k (i | j) <;> simp
    rw [hconj, fromRows_mul_fromCols, ← hA, hA, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [habs, hM, hermitize_def, fromBlocks_add]
  simp

private lemma matrixFrobNorm_hermitize_sq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    matrixFrobNorm (hermitize A) ^ 2 = 2 * matrixFrobNorm A ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]
  exact frobenius_norm_hermitize_sq A

private lemma matrixFrobNorm_fromBlocks_diag_add_hermitize_sq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (B₁ : Matrix m m 𝕜) (B₂ : Matrix n n 𝕜) (C : Matrix m n 𝕜) :
    matrixFrobNorm (fromBlocks B₁ 0 0 B₂ + hermitize C) ^ 2 =
      matrixFrobNorm (fromBlocks B₁ 0 0 B₂) ^ 2 + matrixFrobNorm (hermitize C) ^ 2 := by
  simp only [matrixFrobNorm_sq, Fintype.sum_sum_type, Matrix.add_apply, hermitize_inl_inl,
    hermitize_inl_inr, hermitize_inr_inl, hermitize_inr_inr, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, add_zero,
    zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Finset.sum_add_distrib]
  ring

/-- **Cai–Wang–Wei (2018, eq. (23)) balanced-factor Gram comparison**: if `L₁, R₁` balance
`A₁ = L₁ * R₁ᴴ` (`L₁ᴴ * L₁ = R₁ᴴ * R₁`) and `L₂, R₂` balance `A₂ = L₂ * R₂ᴴ`
(`L₂ᴴ * L₂ = R₂ᴴ * R₂`), then setting `M₁ = fromRows L₁ R₁` and `M₂ = fromRows L₂ R₂`,
`matrixFrobNorm (M₁ * M₁ᴴ - M₂ * M₂ᴴ) ^ 2 ≤ 4 * matrixFrobNorm (A₁ - A₂) ^ 2`. -/
theorem balancedSVDGram_sub_sq_le {𝕜 m n r₁ r₂ : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype r₁] [Fintype r₂]
    {L₁ : Matrix m r₁ 𝕜} {R₁ : Matrix n r₁ 𝕜} {A₁ : Matrix m n 𝕜}
    (hA₁ : A₁ = L₁ * R₁ᴴ) (hbal₁ : L₁ᴴ * L₁ = R₁ᴴ * R₁)
    {L₂ : Matrix m r₂ 𝕜} {R₂ : Matrix n r₂ 𝕜} {A₂ : Matrix m n 𝕜}
    (hA₂ : A₂ = L₂ * R₂ᴴ) (hbal₂ : L₂ᴴ * L₂ = R₂ᴴ * R₂) :
    matrixFrobNorm (fromRows L₁ R₁ * (fromRows L₁ R₁)ᴴ -
        fromRows L₂ R₂ * (fromRows L₂ R₂)ᴴ) ^ 2 ≤
      4 * matrixFrobNorm (A₁ - A₂) ^ 2 := by
  classical
  rw [fromBlocks_balanced_gram_eq_cfcAbs_add_hermitize hA₁ hbal₁,
    fromBlocks_balanced_gram_eq_cfcAbs_add_hermitize hA₂ hbal₂]
  have hdiff :
      (CFC.abs (hermitize A₁) + hermitize A₁) - (CFC.abs (hermitize A₂) + hermitize A₂) =
        (CFC.abs (hermitize A₁) - CFC.abs (hermitize A₂)) + hermitize (A₁ - A₂) := by
    rw [hermitize_sub]; abel
  have hdiag : CFC.abs (hermitize A₁) - CFC.abs (hermitize A₂) =
      fromBlocks (L₁ * L₁ᴴ - L₂ * L₂ᴴ) 0 0 (R₁ * R₁ᴴ - R₂ * R₂ᴴ) := by
    rw [cfcAbs_hermitize_eq_fromBlocks hA₁ hbal₁, cfcAbs_hermitize_eq_fromBlocks hA₂ hbal₂,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  have hsplit_sq :
      matrixFrobNorm ((CFC.abs (hermitize A₁) + hermitize A₁) -
          (CFC.abs (hermitize A₂) + hermitize A₂)) ^ 2 =
        matrixFrobNorm (CFC.abs (hermitize A₁) - CFC.abs (hermitize A₂)) ^ 2 +
          matrixFrobNorm (hermitize (A₁ - A₂)) ^ 2 := by
    rw [hdiff, hdiag]
    exact matrixFrobNorm_fromBlocks_diag_add_hermitize_sq _ _ _
  have hcontr : matrixFrobNorm (CFC.abs (hermitize A₁) - CFC.abs (hermitize A₂)) ^ 2 ≤
      matrixFrobNorm (hermitize (A₁ - A₂)) ^ 2 := by
    rw [hermitize_sub]
    exact pow_le_pow_left₀ (matrixFrobNorm_nonneg _)
      (matrixFrobNorm_cfcAbs_sub_le_of_isHermitian (isHermitian_hermitize A₁)
        (isHermitian_hermitize A₂)) 2
  rw [hsplit_sq]
  calc matrixFrobNorm (CFC.abs (hermitize A₁) - CFC.abs (hermitize A₂)) ^ 2 +
        matrixFrobNorm (hermitize (A₁ - A₂)) ^ 2
      ≤ matrixFrobNorm (hermitize (A₁ - A₂)) ^ 2 + matrixFrobNorm (hermitize (A₁ - A₂)) ^ 2 :=
        add_le_add hcontr le_rfl
    _ = 4 * matrixFrobNorm (A₁ - A₂) ^ 2 := by
        rw [matrixFrobNorm_hermitize_sq (A₁ - A₂)]
        ring

end BalancedGram

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

/-- Concrete `ℂ` non-vacuity witness verifying `rightProcrustesDist_sq_le_gram_sub_sq` on
non-diagonal complex rank-2 matrices and `balancedSVDGram_sub_sq_le` on non-diagonal complex
rank-1 matrices. -/
private theorem unitaryProcrustes_gram_perturbation_witness :
    ∃ (X Y : Matrix (Fin 2) (Fin 2) ℂ) (σ_min : ℝ)
      (L₁ R₁ L₂ R₂ : Matrix (Fin 2) (Fin 1) ℂ),
      0 < σ_min ∧ X.rank = 2 ∧ Y.rank = 2 ∧
      (∀ v : Fin 2 → ℂ, σ_min ^ 2 * (∑ i, ‖v i‖ ^ 2) ≤ ∑ j, ‖(Y *ᵥ v) j‖ ^ 2) ∧
      0 < rightProcrustesDist X Y ^ 2 ∧
      2 * (Real.sqrt 2 - 1) * σ_min ^ 2 * rightProcrustesDist X Y ^ 2 ≤
        matrixFrobNorm (X * Xᴴ - Y * Yᴴ) ^ 2 ∧
      L₁ᴴ * L₁ = R₁ᴴ * R₁ ∧ L₂ᴴ * L₂ = R₂ᴴ * R₂ ∧
      (L₁ * R₁ᴴ).rank = 1 ∧ (L₂ * R₂ᴴ).rank = 1 ∧
      L₁ * R₁ᴴ ≠ L₂ * R₂ᴴ ∧
      matrixFrobNorm (fromRows L₁ R₁ * (fromRows L₁ R₁)ᴴ -
        fromRows L₂ R₂ * (fromRows L₂ R₂)ᴴ) ^ 2 ≤
        4 * matrixFrobNorm (L₁ * R₁ᴴ - L₂ * R₂ᴴ) ^ 2 := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![0, 2]]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![Complex.I, 1]]
  let L₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![Complex.I]]
  let R₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![Complex.I], ![1]]
  let L₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  let R₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![-Complex.I]]
  have hY_bound : ∀ v : Fin 2 → ℂ,
      Real.sqrt 2 ^ 2 * (∑ i, ‖v i‖ ^ 2) ≤ ∑ j, ‖(Y *ᵥ v) j‖ ^ 2 := by
    intro v
    have hYsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hYhY : Yᴴ * Y = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hsum : ∑ j : Fin 2, ‖(Y *ᵥ v) j‖ ^ 2 = 2 * ∑ i : Fin 2, ‖v i‖ ^ 2 := by
      have hc : ((∑ j : Fin 2, ‖(Y *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) =
          ((2 * ∑ i : Fin 2, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        have hl : ((∑ j : Fin 2, ‖(Y *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) = star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
          simp [dotProduct, RCLike.conj_mul, Complex.ofReal_pow]
        have hr : ((2 * ∑ i : Fin 2, ‖v i‖ ^ 2 : ℝ) : ℂ) = 2 * (star v ⬝ᵥ v) := by
          simp [dotProduct, RCLike.conj_mul, Complex.ofReal_pow]
        rw [hl, hr]
        calc star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)
            = (star v ᵥ* Yᴴ) ⬝ᵥ (Y *ᵥ v) := by rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star v ⬝ᵥ (Yᴴ *ᵥ (Y *ᵥ v)) := (Matrix.dotProduct_mulVec (star v) Yᴴ (Y *ᵥ v)).symm
          _ = star v ⬝ᵥ ((Yᴴ * Y) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = 2 * (star v ⬝ᵥ v) := by
              rw [hYhY, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact_mod_cast hc
    rw [hYsq, hsum]
  refine ⟨X, Y, Real.sqrt 2, L₁, R₁, L₂, R₂, by positivity, ?_, ?_, hY_bound, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have hdet : X.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [X]
    simpa using X.rank_of_isUnit ((X.isUnit_iff_isUnit_det).mpr hdet.isUnit)
  · have hdet : Y.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [Y]
    simpa using Y.rank_of_isUnit ((Y.isUnit_iff_isUnit_det).mpr hdet.isUnit)
  · by_contra hle
    have h0 : rightProcrustesDist X Y ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (sq_nonneg _)
    obtain ⟨Q, _, hmin⟩ := exists_unitary_posSemidef_conjTranspose_mul_sq X Y
    let Qm : Matrix (Fin 2) (Fin 2) ℂ := Q
    have hXQ : X = Y * Qm := by
      have hmin_zero :
          @norm (Matrix (Fin 2) (Fin 2) ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
            (X - Y * Qm) ^ 2 = 0 := by
        rw [hmin, ← rightProcrustesDist_sq, h0]
      have hfn : matrixFrobNorm (X - Y * Qm) = 0 := by
        rw [matrixFrobNorm_eq_frobenius_norm]
        exact sq_eq_zero_iff.mp hmin_zero
      exact sub_eq_zero.mp (matrixFrobNorm_eq_zero_iff.mp hfn)
    have hQmul : Qm * Qmᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Q.property
    have hgram : X * Xᴴ = Y * Yᴴ := by
      calc X * Xᴴ = (Y * Qm) * (Y * Qm)ᴴ := by rw [hXQ]
        _ = Y * (Qm * Qmᴴ) * Yᴴ := by simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = Y * Yᴴ := by rw [hQmul, Matrix.mul_one]
    have h01 := congrFun (congrFun hgram 0) 1
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · exact rightProcrustesDist_sq_le_gram_sub_sq X Y hY_bound
  · ext i j; fin_cases i; fin_cases j
    simp [L₁, R₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    simp [L₂, R₂, Matrix.mul_apply, Fin.sum_univ_two]
  · have hle : (L₁ * R₁ᴴ).rank ≤ 1 := by
      simpa using (rank_mul_le_right L₁ R₁ᴴ).trans R₁ᴴ.rank_le_card_height
    have hne : L₁ * R₁ᴴ ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 1
      simp [L₁, R₁, Matrix.mul_apply] at h00
    have hpos : 0 < (L₁ * R₁ᴴ).rank :=
      minPosSingularValue_pos_iff_rank_pos.mp (minPosSingularValue_pos_iff.mpr hne)
    omega
  · have hle : (L₂ * R₂ᴴ).rank ≤ 1 := by
      simpa using (rank_mul_le_right L₂ R₂ᴴ).trans R₂ᴴ.rank_le_card_height
    have hne : L₂ * R₂ᴴ ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 0
      simp [L₂, R₂, Matrix.mul_apply] at h00
    have hpos : 0 < (L₂ * R₂ᴴ).rank :=
      minPosSingularValue_pos_iff_rank_pos.mp (minPosSingularValue_pos_iff.mpr hne)
    omega
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    have hval : (-Complex.I : ℂ) = 1 := by
      simpa [L₁, R₁, L₂, R₂, Matrix.mul_apply] using h00
    have him := congrArg Complex.im hval
    norm_num at him
  · exact balancedSVDGram_sub_sq_le rfl (by
      ext i j; fin_cases i; fin_cases j
      simp [L₁, R₁, Matrix.mul_apply, Fin.sum_univ_two]) rfl (by
      ext i j; fin_cases i; fin_cases j
      simp [L₂, R₂, Matrix.mul_apply, Fin.sum_univ_two])

/-- Concrete `Fin 2` non-normal sharpness witness showing `IsHermitian` is essential in
`matrixFrobNorm_cfcAbs_sub_le_of_isHermitian`: for `A = ![![1, 1], ![0, 0]]` and
`B = ![![1, 0], ![0, 0]]`, `matrixFrobNorm (A - B) < matrixFrobNorm (CFC.abs A - CFC.abs B)`. -/
theorem exists_nonHermitian_matrixFrobNorm_cfcAbs_sub_gt :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ A.IsHermitian ∧ A * Aᴴ ≠ Aᴴ * A ∧
      matrixFrobNorm (A - B) < matrixFrobNorm (CFC.abs A - CFC.abs B) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro hA
    have h01 := congrFun (congrFun hA.eq 0) 1
    simp [A] at h01
  · intro hnorm
    have h00 := congrFun (congrFun hnorm 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · let S : Matrix (Fin 2) (Fin 2) ℂ :=
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 1], ![1, 1]]
    have hS_psd : S.PosSemidef := by
      have hfac : Matrix.of ![![(1 : ℂ), 1], ![1, 1]] = Aᴴ * A := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      rw [show S = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Aᴴ * A) from by rw [← hfac]]
      exact (posSemidef_conjTranspose_mul_self A).smul (by positivity)
    have hS_sq : S * S = Aᴴ * A := by
      have h1 : (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]) * Matrix.of ![![(1 : ℂ), 1], ![1, 1]] =
          (2 : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![1, 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hfac : Matrix.of ![![(1 : ℂ), 1], ![1, 1]] = Aᴴ * A := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      have hSS : S * S = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
          ((Matrix.of ![![(1 : ℂ), 1], ![1, 1]]) * Matrix.of ![![(1 : ℂ), 1], ![1, 1]]) := by
        rw [show S = ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 1], ![1, 1]] from rfl,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hSS, h1, smul_smul, hfac]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hcoef : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2 = 1 := by
        rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have hrt : Real.sqrt 2 ≠ 0 := by positivity
        field_simp
        linarith [hsq]
      rw [hcoef, one_smul]
    have hA_abs : CFC.abs A = S := CFC.sqrt_unique hS_sq hS_psd.nonneg
    have hB_psd : B.PosSemidef := by
      have hfac : B = B * Bᴴ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfac]
      exact posSemidef_self_mul_conjTranspose B
    have hB_abs : CFC.abs B = B := abs_of_posSemidef hB_psd
    have hAB_sq : matrixFrobNorm (A - B) ^ 2 = 1 := by
      rw [matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [A, B]
    have hc_sq : matrixFrobNorm (CFC.abs A - CFC.abs B) ^ 2 = 3 - Real.sqrt 2 := by
      rw [hA_abs, hB_abs, matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h00 : ‖(S - B) 0 0‖ ^ 2 = (1 / Real.sqrt 2 - 1) ^ 2 := by
        simp only [Matrix.sub_apply, S, B, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, smul_eq_mul, mul_one, one_div]
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
      have hrest (i j : Fin 2) (hij : ¬ (i = 0 ∧ j = 0)) :
          ‖(S - B) i j‖ ^ 2 = 1 / 2 := by
        have hB0 : B i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all [B]
        simp only [Matrix.sub_apply, hB0, sub_zero, S, Matrix.smul_apply]
        have h1 : (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]) i j = 1 := by
          fin_cases i <;> fin_cases j <;> rfl
        rw [h1, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          one_div, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [h00, hrest 0 1 (by decide), hrest 1 0 (by decide), hrest 1 1 (by decide)]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hinv_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by simp [one_div, inv_pow, hsq]
      have hrt : Real.sqrt 2 ≠ 0 := by positivity
      have hcross : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
        calc 2 * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) := by
              field_simp
          _ = Real.sqrt 2 := by
              have hsq' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
              rw [hsq']
              ring
      linear_combination hinv_sq - hcross
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine (sq_lt_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
    rw [hAB_sq, hc_sq]
    linarith

end Witnesses

end PaperLib.Matrix

end
