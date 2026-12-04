module

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Orthogonal Polar Factor and Its Fréchet Derivative on the Non-Compact Stiefel Manifold

This module develops the real non-compact Stiefel manifold `Matrix.noncompactStiefelSet m n`
(`{Z : Matrix m n ℝ | Z.rank = Fintype.card n}`), fractional-power and Stiefel bridges for the
canonical polar factor `Matrix.polarFactor`, its Stiefel, row-support, and $\ell_{2,1}$
properties, its $C^\infty$ smoothness and exact Frobenius Fréchet derivative
`Matrix.hasFDerivAt_polarFactor`, and the symmetric trace-pairing cancellation
`Matrix.inner_mul_polarFactorFDerivCLM_of_isSymm`.

## Main declarations

* `Matrix.noncompactStiefelSet`, `Matrix.mem_noncompactStiefelSet_iff_ker_eq_bot`,
  `Matrix.mem_noncompactStiefelSet_iff_mulVecLin_injective`,
  `Matrix.mem_noncompactStiefelSet_iff_posDef`, `Matrix.isOpen_noncompactStiefelSet`,
  `Matrix.stiefelMatrixSet_subset_noncompactStiefelSet`,
  `Matrix.mem_noncompactStiefelSet_of_real_svd`.
* `Matrix.polarFactor_eq_mul_posSemidefRpow`, `Matrix.stiefelPolarFactor_eq_polarFactor`,
  `Matrix.polarFactor_mem_stiefelMatrixSet`, `Matrix.nonzeroRowFinset_polarFactor`,
  `Matrix.rowL2Norm_polarFactor_le_one`, `Matrix.card_le_rowL2L1Norm_polarFactor`,
  `Matrix.rowL2L1Norm_polarFactor_le_sqrt_mul`,
  `Matrix.rowL2L1Norm_eq_rowL2L1Norm_polarFactor_of_range_eq`.
* `Matrix.continuousOn_polarFactor`, `Matrix.contDiffOn_polarFactor`.
* `Matrix.polarDivDiffMatrix`, `Matrix.polarFactorFDerivCLM`,
  `Matrix.hasFDerivAt_polarFactor`, `Matrix.differentiableAt_polarFactor`,
  `Matrix.fderiv_polarFactor`, `Matrix.inner_mul_polarFactorFDerivCLM_of_isSymm`.
* `Matrix.not_isCompact_noncompactStiefelSet_fin2_fin1`,
  `Matrix.hasFDerivAt_polarFactor_fin2_fin1_witness`,
  `Matrix.not_differentiableAt_polarFactor_zero_fin2_fin1`.
-/

public section

open Filter Topology
open scoped ContDiff InnerProductSpace MatrixOrder RealInnerProductSpace

noncomputable section

namespace Matrix

open PaperLib.Matrix (polarFactor polarFactor_def eq_polarFactor
  polarFactor_real_smul_of_pos polarFactor_zero)

/-! ### 1. Non-Compact Stiefel Manifold and Basic Properties -/

section NoncompactStiefel

/-- The real non-compact Stiefel manifold `{Z : Matrix m n ℝ | Z.rank = Fintype.card n}` of
matrices with full column rank. -/
@[expose] def noncompactStiefelSet (m n : Type*) [Fintype n] : Set (Matrix m n ℝ) :=
  {Z : Matrix m n ℝ | Z.rank = Fintype.card n}

/-- Definitional expansion of `Matrix.noncompactStiefelSet`. -/
theorem noncompactStiefelSet_def (m n : Type*) [Fintype n] :
    noncompactStiefelSet m n = {Z : Matrix m n ℝ | Z.rank = Fintype.card n} := rfl

/-- Membership criterion for `Matrix.noncompactStiefelSet`. -/
@[simp, grind =]
theorem mem_noncompactStiefelSet_iff {m n : Type*} [Fintype n] {Z : Matrix m n ℝ} :
    Z ∈ noncompactStiefelSet m n ↔ Z.rank = Fintype.card n := Iff.rfl

/-- A matrix has full column rank iff the kernel of `Z.toEuclideanLin` is trivial. -/
theorem mem_noncompactStiefelSet_iff_ker_eq_bot {m n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix m n ℝ} :
    Z ∈ noncompactStiefelSet m n ↔ LinearMap.ker Z.toEuclideanLin = ⊥ :=
  rank_eq_card_iff_ker_toEuclideanLin_eq_bot Z

section NoncompactStiefelFinite

variable {m n : Type*} [Finite m] [Fintype n]

/-- A matrix has full column rank iff `Z.mulVecLin` is injective. -/
theorem mem_noncompactStiefelSet_iff_mulVecLin_injective {Z : Matrix m n ℝ} :
    Z ∈ noncompactStiefelSet m n ↔ Function.Injective Z.mulVecLin := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rw [mem_noncompactStiefelSet_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hx : Z.toEuclideanLin (WithLp.toLp 2 x) = Z.toEuclideanLin (WithLp.toLp 2 y) := by
      ext i
      simpa [toLpLin_apply] using congrFun hxy i
    exact congrArg WithLp.ofLp (h hx)
  · ext j
    have hx : Z.mulVecLin x.ofLp = Z.mulVecLin y.ofLp := by
      ext i
      simpa [toLpLin_apply] using congrFun (congrArg WithLp.ofLp hxy) i
    exact congrFun (h hx) j

/-- The non-compact Stiefel manifold `Matrix.noncompactStiefelSet m n` is an open subset of
`Matrix m n ℝ`. -/
theorem isOpen_noncompactStiefelSet : IsOpen (noncompactStiefelSet m n) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  have htrans : Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have heq : noncompactStiefelSet m n =
      (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) ⁻¹'
        {A : Matrix n m ℝ | Function.Surjective A.mulVec} := by
    ext Z
    change Z.rank = Fintype.card n ↔ Function.Surjective Zᵀ.mulVec
    rw [mulVec_surjective_iff_rank_eq_card, rank_transpose]
  rw [heq]
  exact isOpen_setOfPred_mulVec_surjective.preimage htrans

end NoncompactStiefelFinite

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix `Z` has full column rank iff its Gram matrix `Zᵀ * Z` is positive definite. -/
theorem mem_noncompactStiefelSet_iff_posDef {Z : Matrix m n ℝ} :
    Z ∈ noncompactStiefelSet m n ↔ (Zᵀ * Z).PosDef := by
  classical
  rw [mem_noncompactStiefelSet_iff_ker_eq_bot, posDef_iff_dotProduct_mulVec]
  have hsymm : (Zᵀ * Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  refine ⟨fun hker ↦ ⟨hsymm, fun x hx ↦ ?_⟩, fun ⟨_, hpos⟩ ↦ ?_⟩
  · have hquad : star x ⬝ᵥ (Zᵀ * Z).mulVec x = (Z.mulVec x) ⬝ᵥ (Z.mulVec x) := by
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hquad]
    have hZx : Z.mulVec x ≠ 0 := fun h0 ↦ by
      have hx0 : WithLp.toLp 2 x ∈ LinearMap.ker Z.toEuclideanLin := by
        rw [LinearMap.mem_ker]
        ext i
        simpa [toLpLin_apply] using congrFun h0 i
      rw [hker, Submodule.mem_bot] at hx0
      exact hx (congrArg WithLp.ofLp hx0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hZx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hpos_x := hpos (x := x.ofLp) (fun h ↦ hx0 (WithLp.ofLp_injective 2 h))
    have hZx : Z.mulVec x.ofLp = 0 := by
      ext i
      simpa [toLpLin_apply] using congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)) i
    have hquad : star x.ofLp ⬝ᵥ (Zᵀ * Z).mulVec x.ofLp = 0 := by
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hZx, dotProduct_zero]
    linarith

/-- Every matrix in the compact Stiefel set `Matrix.stiefelMatrixSet m n` has full column rank. -/
theorem stiefelMatrixSet_subset_noncompactStiefelSet [DecidableEq n] :
    stiefelMatrixSet m n ⊆ noncompactStiefelSet m n := fun Z hZ ↦ by
  rw [mem_noncompactStiefelSet_iff]
  exact (mem_stiefelMatrixSet_iff.mp hZ).rank_eq_card

private lemma posDef_orthogonal_conj_diagonal [DecidableEq n] {d : n → ℝ} (hd : ∀ i, 0 < d i)
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) : (Vᵀ * diagonal d * V).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hsymm : (Vᵀ * diagonal d * V).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  have hVx : V *ᵥ x ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Vᵀ *ᵥ ·) h0
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff' n ℝ).mp hV, one_mulVec, mulVec_zero] at h1
    exact hx h1
  have hquad : star x ⬝ᵥ (Vᵀ * diagonal d * V) *ᵥ x =
      ∑ i : n, d i * ((V *ᵥ x) i) ^ 2 := by
    rw [star_trivial, Matrix.mul_assoc Vᵀ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      ← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hVx
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Any matrix admitting a compact real SVD `Z = U * diagonal s * V` with `U.IsOrthonormalCols`,
`∀ i, 0 < s i`, and `V ∈ orthogonalGroup n ℝ` belongs to `noncompactStiefelSet m n`. -/
theorem mem_noncompactStiefelSet_of_real_svd [DecidableEq n] {Z U : Matrix m n ℝ} {s : n → ℝ}
    {V : Matrix n n ℝ} (hU : U.IsOrthonormalCols) (hs : ∀ i, 0 < s i)
    (hV : V ∈ orthogonalGroup n ℝ) (hZ : Z = U * diagonal s * V) :
    Z ∈ noncompactStiefelSet m n := by
  have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
  have hdiag_sq : diagonal s * diagonal s = diagonal (fun i ↦ s i ^ 2) := by
    rw [diagonal_mul_diagonal]
    congr 1; ext i; exact (sq (s i)).symm
  have hGram : Zᵀ * Z = Vᵀ * diagonal (fun i ↦ s i ^ 2) * V := by
    rw [hZ, transpose_mul, transpose_mul, diagonal_transpose]
    calc
      (Vᵀ * (diagonal s * Uᵀ)) * (U * diagonal s * V)
          = Vᵀ * (diagonal s * (Uᵀ * U) * diagonal s) * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (diagonal s * diagonal s) * V := by rw [hUtU, Matrix.mul_one]
      _ = Vᵀ * diagonal (fun i ↦ s i ^ 2) * V := by rw [hdiag_sq]
  rw [mem_noncompactStiefelSet_iff_posDef, hGram]
  exact posDef_orthogonal_conj_diagonal (fun i ↦ sq_pos_of_pos (hs i)) hV

end NoncompactStiefel

/-! ### 2. Fractional-Power Bridge, Stiefel Properties, and Analytic Regularity -/

section PolarFactorBridge

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma posSemidefRpow_half_mul_neg_half {A : Matrix n n ℝ} (hA : A.PosDef) :
    posSemidefRpow (1 / 2 : ℝ) A * posSemidefRpow (-1 / 2 : ℝ) A = 1 := by
  have hadd : (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 := by norm_num
  rw [posSemidefRpow_mul_posSemidefRpow hA.posSemidef, hadd, posSemidefRpow_zero_of_posDef hA]

private lemma posSemidefRpow_neg_half_mul_half {A : Matrix n n ℝ} (hA : A.PosDef) :
    posSemidefRpow (-1 / 2 : ℝ) A * posSemidefRpow (1 / 2 : ℝ) A = 1 := by
  have hadd : (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by norm_num
  rw [posSemidefRpow_mul_posSemidefRpow hA.posSemidef, hadd, posSemidefRpow_zero_of_posDef hA]

private lemma posSemidefRpow_half_sq {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    posSemidefRpow (1 / 2 : ℝ) A * posSemidefRpow (1 / 2 : ℝ) A = A := by
  have hadd : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  rw [posSemidefRpow_mul_posSemidefRpow hA, hadd, posSemidefRpow_one hA.isHermitian]

/-- **Fractional-power bridge for `PaperLib.Matrix.polarFactor`**: for every real matrix
`Z : Matrix m n ℝ` (singular or full-column-rank), `polarFactor Z` equals
`Z * posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z)` (with `0^(-1/2) = 0`). -/
theorem polarFactor_eq_mul_posSemidefRpow (Z : Matrix m n ℝ) :
    polarFactor Z = Z * posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) := by
  classical
  have hgram_pos : (Zᵀ * Z).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Z
  have hsqrt : CFC.sqrt (Zᵀ * Z) = posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) :=
    CFC.sqrt_unique (posSemidefRpow_half_sq hgram_pos)
      (posSemidefRpow_posSemidef hgram_pos _).nonneg
  have hzero_mul : Z * posSemidefRpow (0 : ℝ) (Zᵀ * Z) = Z := by
    have hvec : ∀ x : n → ℝ, (Z * posSemidefRpow (0 : ℝ) (Zᵀ * Z)) *ᵥ x = Z *ᵥ x := fun x ↦ by
      set w : n → ℝ := x - posSemidefRpow (0 : ℝ) (Zᵀ * Z) *ᵥ x
      have hgram_w : (Zᵀ * Z) *ᵥ w = 0 := by
        have hmul0 : (Zᵀ * Z) * posSemidefRpow (0 : ℝ) (Zᵀ * Z) = Zᵀ * Z := by
          conv_lhs => arg 1; rw [← posSemidefRpow_one hgram_pos.isHermitian]
          rw [posSemidefRpow_mul_posSemidefRpow hgram_pos, add_zero,
            posSemidefRpow_one hgram_pos.isHermitian]
        rw [mulVec_sub, mulVec_mulVec, hmul0, sub_self]
      have hdot : (Z *ᵥ w) ⬝ᵥ (Z *ᵥ w) = 0 := by
        calc
          (Z *ᵥ w) ⬝ᵥ (Z *ᵥ w) = w ⬝ᵥ ((Zᵀ * Z) *ᵥ w) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, ← mulVec_mulVec]
          _ = 0 := by rw [hgram_w, dotProduct_zero]
      have hZw : Z *ᵥ w = 0 := dotProduct_self_eq_zero.mp hdot
      rw [mulVec_sub, sub_eq_zero] at hZw
      rw [← mulVec_mulVec, hZw]
    ext i j
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using
      congrFun (hvec (Pi.single j 1)) i
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [conjTranspose_eq_transpose_of_trivial, hsqrt, Matrix.mul_assoc,
      posSemidefRpow_mul_posSemidefRpow hgram_pos,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, hzero_mul]
  · have hgram_x : (Zᵀ * Z) *ᵥ x = 0 := by rw [← mulVec_mulVec, hx, mulVec_zero]
    have hrx : posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) *ᵥ x = 0 :=
      (posSemidefRpow_mulVec_eq_zero_iff hgram_pos (-1 / 2 : ℝ) x).mpr hgram_x
    rw [← mulVec_mulVec, hrx, mulVec_zero]

/-- `Matrix.stiefelPolarFactor` coincides identically with `PaperLib.Matrix.polarFactor`. -/
theorem stiefelPolarFactor_eq_polarFactor (Z : Matrix m n ℝ) :
    stiefelPolarFactor Z = polarFactor Z := by
  rw [stiefelPolarFactor_def, polarFactor_def]

/-- For `Z ∈ noncompactStiefelSet m n`, `polarFactor Z` lies in `stiefelMatrixSet m n` (has
orthonormal columns). -/
theorem polarFactor_mem_stiefelMatrixSet {Z : Matrix m n ℝ}
    (hZ : Z ∈ noncompactStiefelSet m n) : polarFactor Z ∈ stiefelMatrixSet m n := by
  have hpd : (Zᵀ * Z).PosDef := mem_noncompactStiefelSet_iff_posDef.mp hZ
  have hsymm : (posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z)).IsSymm :=
    isSymm_posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z)
  have hmul : posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) * (Zᵀ * Z) =
      posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) := by
    conv_lhs =>
      arg 2
      rw [← posSemidefRpow_one hpd.isHermitian]
    rw [posSemidefRpow_mul_posSemidefRpow hpd.posSemidef]
    congr 1; norm_num
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, polarFactor_eq_mul_posSemidefRpow,
    transpose_mul, hsymm.eq, Matrix.mul_assoc]
  calc
    posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) * (Zᵀ * (Z * posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z)))
        = (posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) * (Zᵀ * Z)) *
            posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) := by simp only [Matrix.mul_assoc]
    _ = posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) * posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) := by
          rw [hmul]
    _ = 1 := posSemidefRpow_half_mul_neg_half hpd

/-- On `noncompactStiefelSet m n`, `polarFactor Z` has the same nonzero row support as `Z`. -/
theorem nonzeroRowFinset_polarFactor {Z : Matrix m n ℝ}
    (hZ : Z ∈ noncompactStiefelSet m n) :
    (polarFactor Z).nonzeroRowFinset = Z.nonzeroRowFinset := by
  have hpd : (Zᵀ * Z).PosDef := mem_noncompactStiefelSet_iff_posDef.mp hZ
  refine Finset.Subset.antisymm ?_ ?_
  · rw [polarFactor_eq_mul_posSemidefRpow]
    exact nonzeroRowFinset_mul_subset Z _
  · have hZ_eq : Z = polarFactor Z * posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) := by
      rw [polarFactor_eq_mul_posSemidefRpow, Matrix.mul_assoc, posSemidefRpow_neg_half_mul_half hpd,
        Matrix.mul_one]
    conv_lhs => rw [hZ_eq]
    exact nonzeroRowFinset_mul_subset (polarFactor Z) _

/-- Every row of `polarFactor Z` for `Z ∈ noncompactStiefelSet m n` has Euclidean norm at most
`1`. -/
theorem rowL2Norm_polarFactor_le_one {Z : Matrix m n ℝ}
    (hZ : Z ∈ noncompactStiefelSet m n) (i : m) : (polarFactor Z).rowL2Norm i ≤ 1 := by
  classical
  set Q : Matrix m n ℝ := polarFactor Z
  have hQ_orth : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (polarFactor_mem_stiefelMatrixSet hZ)
  have hidem : (Q * Qᵀ) * (Q * Qᵀ) = Q * Qᵀ := by
    rw [Matrix.mul_assoc Q Qᵀ (Q * Qᵀ), ← Matrix.mul_assoc Qᵀ Q Qᵀ, hQ_orth, Matrix.one_mul]
  have hsymm : (Q * Qᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
  let e : m → ℝ := Pi.single i 1
  let v : EuclideanSpace ℝ m := WithLp.toLp 2 e
  have horth : ⟪(Q * Qᵀ).toEuclideanLin v, v - (Q * Qᵀ).toEuclideanLin v⟫_ℝ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    calc
      ⟪(Q * Qᵀ).toEuclideanLin v, v⟫_ℝ
          = ⟪v, (Q * Qᵀ).toEuclideanLin v⟫_ℝ := real_inner_comm _ _
      _ = ⟪(Q * Qᵀ).toEuclideanLin v, (Q * Qᵀ).toEuclideanLin v⟫_ℝ := by
          have hidem_v : (Q * Qᵀ).toEuclideanLin ((Q * Qᵀ).toEuclideanLin v) =
              (Q * Qᵀ).toEuclideanLin v := by
            change (toLpLin 2 2 (Q * Qᵀ) ∘ₗ toLpLin 2 2 (Q * Qᵀ)) v = toLpLin 2 2 (Q * Qᵀ) v
            rw [← toLpLin_mul_same, hidem]
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            conjTranspose_eq_transpose_of_trivial, hsymm.eq, hidem_v, real_inner_comm]
  have hpyth : ‖v‖ ^ 2 =
      ‖(Q * Qᵀ).toEuclideanLin v‖ ^ 2 + ‖v - (Q * Qᵀ).toEuclideanLin v‖ ^ 2 := by
    have hv : v = (Q * Qᵀ).toEuclideanLin v + (v - (Q * Qᵀ).toEuclideanLin v) := by abel
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, horth]; ring
  have he_norm_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v, e, Pi.single_apply]
  have hinner : ‖(Q * Qᵀ).toEuclideanLin v‖ ^ 2 = (Q * Qᵀ) i i := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      hsymm.eq, ← LinearMap.comp_apply, ← toLpLin_mul_same, hidem]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply]
    simp [v, e, mulVec, dotProduct, Pi.single_apply]
  have hdiag_le : (Q * Qᵀ) i i ≤ 1 := by
    nlinarith [sq_nonneg ‖v - (Q * Qᵀ).toEuclideanLin v‖]
  have hsq : Q.rowL2Norm i ^ 2 = (Q * Qᵀ) i i := by
    rw [rowL2Norm_sq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  nlinarith [Q.rowL2Norm_nonneg i]

/-- Lower bound `Fintype.card n ≤ (polarFactor Z).rowL2L1Norm` on `noncompactStiefelSet m n`. -/
theorem card_le_rowL2L1Norm_polarFactor {Z : Matrix m n ℝ}
    (hZ : Z ∈ noncompactStiefelSet m n) :
    (Fintype.card n : ℝ) ≤ (polarFactor Z).rowL2L1Norm := by
  set Q : Matrix m n ℝ := polarFactor Z
  have hQ_orth : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (polarFactor_mem_stiefelMatrixSet hZ)
  have htr : ∑ i : m, Q.rowL2Norm i ^ 2 = Fintype.card n := by
    have htr1 : (Qᵀ * Q).trace = Fintype.card n := by rw [hQ_orth, trace_one]
    rw [← htr1, Matrix.trace]
    simp only [diag_apply, Matrix.mul_apply, transpose_apply, ← sq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Q.rowL2Norm_sq i
  rw [← htr, rowL2L1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 := Q.rowL2Norm_nonneg i
  have h1 := rowL2Norm_polarFactor_le_one hZ i
  nlinarith

/-- Upper bound `(polarFactor Z).rowL2L1Norm ≤ √(|m| * |n|)` on `noncompactStiefelSet m n`. -/
theorem rowL2L1Norm_polarFactor_le_sqrt_mul {Z : Matrix m n ℝ}
    (hZ : Z ∈ noncompactStiefelSet m n) :
    (polarFactor Z).rowL2L1Norm ≤ Real.sqrt (Fintype.card m * Fintype.card n) := by
  set Q : Matrix m n ℝ := polarFactor Z
  have hQ_orth : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (polarFactor_mem_stiefelMatrixSet hZ)
  have hsq_sum : ∑ i : m, Q.rowL2Norm i ^ 2 = Fintype.card n := by
    have htr1 : (Qᵀ * Q).trace = Fintype.card n := by rw [hQ_orth, trace_one]
    rw [← htr1, Matrix.trace]
    simp only [diag_apply, Matrix.mul_apply, transpose_apply, ← sq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Q.rowL2Norm_sq i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ Q.rowL2Norm i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hsq_sum] at hcs
  rw [rowL2L1Norm_def]
  exact Real.le_sqrt_of_sq_le hcs

/-- Any orthonormal-column matrix `B : Matrix m n ℝ` whose columns span the same subspace as
`Z ∈ noncompactStiefelSet m n` has the exact same mixed `(2,1)` norm as `polarFactor Z`. -/
theorem rowL2L1Norm_eq_rowL2L1Norm_polarFactor_of_range_eq {B Z : Matrix m n ℝ}
    (hB : B.IsOrthonormalCols) (hZ : Z ∈ noncompactStiefelSet m n)
    (hrange : LinearMap.range B.mulVecLin = LinearMap.range Z.mulVecLin) :
    B.rowL2L1Norm = (polarFactor Z).rowL2L1Norm := by
  set Q : Matrix m n ℝ := polarFactor Z
  have hQ_orth : Q.IsOrthonormalCols := polarFactor_mem_stiefelMatrixSet hZ
  have hpd : (Zᵀ * Z).PosDef := mem_noncompactStiefelSet_iff_posDef.mp hZ
  have hrange_QZ : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) *ᵥ x, ?_⟩
      change Z.mulVecLin (posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) *ᵥ x) = Q.mulVecLin x
      simp only [mulVecLin_apply, Matrix.mulVec_mulVec, Q, polarFactor_eq_mul_posSemidefRpow]
    · rintro _ ⟨x, rfl⟩
      refine ⟨posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) *ᵥ x, ?_⟩
      change Q.mulVecLin (posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) *ᵥ x) = Z.mulVecLin x
      simp only [mulVecLin_apply, Matrix.mulVec_mulVec, Q, polarFactor_eq_mul_posSemidefRpow,
        Matrix.mul_assoc, posSemidefRpow_neg_half_mul_half hpd, Matrix.mul_one]
  have hrange_BQ : LinearMap.range B.mulVecLin = LinearMap.range Q.mulVecLin :=
    hrange.trans hrange_QZ.symm
  let R : Matrix n n ℝ := Qᵀ * B
  have hQR : Q * R = B := by
    ext i k
    have hk_mem : B.mulVecLin (Pi.single k 1) ∈ LinearMap.range Q.mulVecLin := by
      rw [← hrange_BQ]
      exact LinearMap.mem_range_self _ _
    obtain ⟨y, hy⟩ := hk_mem
    have hy' : Q *ᵥ y = B.col k := by
      simpa [mulVecLin_apply, Matrix.mulVec_single] using hy
    have hQy : R.col k = y := by
      have h1 := congrArg (Qᵀ *ᵥ ·) hy'
      rw [Matrix.mulVec_mulVec, isOrthonormalCols_iff.mp hQ_orth, one_mulVec] at h1
      ext l
      simpa [R, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun h1.symm l
    have hcol_lhs : (Q * R) i k = (Q *ᵥ R.col k) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol_lhs, hQy]
    exact congrFun hy' i
  have hR_orth : R ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff']
    calc
      Rᵀ * R = Rᵀ * (1 : Matrix n n ℝ) * R := by rw [Matrix.mul_one]
      _ = Rᵀ * (Qᵀ * Q) * R := by rw [isOrthonormalCols_iff.mp hQ_orth]
      _ = (Rᵀ * Qᵀ) * (Q * R) := by simp only [Matrix.mul_assoc]
      _ = (Q * R)ᵀ * (Q * R) := by conv_rhs => rw [transpose_mul]
      _ = Bᵀ * B := by rw [hQR]
      _ = 1 := isOrthonormalCols_iff.mp hB
  rw [← hQR, rowL2L1Norm_mul_orthogonal hR_orth]

section Regularity

open scoped Matrix.Norms.Frobenius

/-- `PaperLib.Matrix.polarFactor` is `C^∞` (for every `k : ℕ∞ω`) on `noncompactStiefelSet m n`
under the Frobenius norm. -/
theorem contDiffOn_polarFactor {k : ℕ∞ω} :
    ContDiffOn ℝ k (polarFactor : Matrix m n ℝ → Matrix m n ℝ)
      (noncompactStiefelSet m n) := by
  have hentry_Z : ∀ i j, ContDiff ℝ k (fun Z : Matrix m n ℝ ↦ Z i j) := fun i j ↦
    ({ toFun := fun Z : Matrix m n ℝ ↦ Z i j,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix m n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff
  have hentry_gram : ∀ i j, ContDiffOn ℝ k (fun Z : Matrix m n ℝ ↦ (Zᵀ * Z) i j)
      (noncompactStiefelSet m n) := fun i j ↦ by
    simp only [Matrix.mul_apply, transpose_apply]
    exact (ContDiff.sum fun l _ ↦ (hentry_Z l i).mul (hentry_Z l j)).contDiffOn
  have hrpow_entry : ∀ i j,
      ContDiffOn ℝ k (fun Z : Matrix m n ℝ ↦ posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) i j)
        (noncompactStiefelSet m n) := fun i j ↦
    contDiffOn_posSemidefRpow_apply_of_posDef (-1 / 2 : ℝ) hentry_gram
      (fun Z hZ ↦ mem_noncompactStiefelSet_iff_posDef.mp hZ) i j
  let e : Matrix m n ℝ ≃L[ℝ] (m → n → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun M i j ↦ M i j, invFun := Matrix.of,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcomp : ContDiffOn ℝ k (fun Z : Matrix m n ℝ ↦ e (polarFactor Z))
      (noncompactStiefelSet m n) :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
      change ContDiffOn ℝ k (fun Z : Matrix m n ℝ ↦ polarFactor Z i j)
        (noncompactStiefelSet m n)
      simp only [polarFactor_eq_mul_posSemidefRpow, Matrix.mul_apply]
      exact ContDiffOn.sum fun l _ ↦ (hentry_Z i l).contDiffOn.mul (hrpow_entry l j)
  exact (e.symm.contDiff.comp_contDiffOn hcomp).congr fun _ _ ↦ rfl

/-- `PaperLib.Matrix.polarFactor` is continuous on the non-compact Stiefel manifold. -/
theorem continuousOn_polarFactor :
    ContinuousOn (polarFactor : Matrix m n ℝ → Matrix m n ℝ)
      (noncompactStiefelSet m n) :=
  (contDiffOn_polarFactor (k := 0)).continuousOn

end Regularity

end PolarFactorBridge

/-! ### 3. Fréchet Derivative and Symmetric Pairing Cancellation -/

section PolarDivDiff

variable {n : Type*} [DecidableEq n]

/-- Singular-value sum divided-difference matrix `F(s) i j = (s i + s j)⁻¹` for `i ≠ j` and
`0` on the diagonal `i = j`. -/
@[expose] def polarDivDiffMatrix (s : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (s i + s j)⁻¹

/-- Definitional expansion of `Matrix.polarDivDiffMatrix`. -/
theorem polarDivDiffMatrix_def (s : n → ℝ) :
    polarDivDiffMatrix s = Matrix.of fun i j ↦ if i = j then 0 else (s i + s j)⁻¹ := rfl

/-- Entrywise evaluation of `Matrix.polarDivDiffMatrix`. -/
@[simp, grind =]
theorem polarDivDiffMatrix_apply (s : n → ℝ) (i j : n) :
    polarDivDiffMatrix s i j = if i = j then 0 else (s i + s j)⁻¹ := rfl

/-- Symmetry of `Matrix.polarDivDiffMatrix`: `F(s)ᵀ = F(s)`. -/
@[simp]
theorem polarDivDiffMatrix_transpose (s : n → ℝ) :
    (polarDivDiffMatrix s)ᵀ = polarDivDiffMatrix s := by
  ext i j
  simp only [transpose_apply, polarDivDiffMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, add_comm]

end PolarDivDiff

section PolarDerivative

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Closed-form Fréchet derivative of `Matrix.polarFactor` at `Z = U * diagonal s * V`:
`E ↦ U * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V +
(1 - U * Uᵀ) * E * Vᵀ * diagonal (s⁻¹) * V`. -/
@[expose] def polarFactorFDerivCLM [DecidableEq m] (U : Matrix m n ℝ) (s : n → ℝ)
    (V : Matrix n n ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
  ({ toFun := fun E ↦
       U * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V +
         (1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V
     map_add' := fun E₁ E₂ ↦ by
       have hadm : Uᵀ * (E₁ + E₂) * Vᵀ - V * (E₁ + E₂)ᵀ * U =
           (Uᵀ * E₁ * Vᵀ - V * E₁ᵀ * U) + (Uᵀ * E₂ * Vᵀ - V * E₂ᵀ * U) := by
         rw [transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
         abel
       rw [hadm, hadamard_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
         Matrix.add_mul, Matrix.add_mul]
       abel
     map_smul' := fun c E ↦ by
       have hadm : Uᵀ * (c • E) * Vᵀ - V * (c • E)ᵀ * U =
           c • (Uᵀ * E * Vᵀ - V * Eᵀ * U) := by
         rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
           smul_sub]
       rw [hadm, hadamard_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
         Matrix.smul_mul, Matrix.smul_mul, RingHom.id_apply, smul_add] } :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ).toContinuousLinearMap

/-- Definitional expansion of `Matrix.polarFactorFDerivCLM`. -/
theorem polarFactorFDerivCLM_def [DecidableEq m] (U : Matrix m n ℝ) (s : n → ℝ)
    (V : Matrix n n ℝ) (E : Matrix m n ℝ) :
    polarFactorFDerivCLM U s V E =
      U * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V +
        (1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V := rfl

/-- Evaluation of `Matrix.polarFactorFDerivCLM`. -/
@[simp, grind =]
theorem polarFactorFDerivCLM_apply [DecidableEq m] (U : Matrix m n ℝ) (s : n → ℝ)
    (V : Matrix n n ℝ) (E : Matrix m n ℝ) :
    polarFactorFDerivCLM U s V E =
      U * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V +
        (1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V := rfl

private lemma contDiffOn_posSemidefRpow_gram (t : ℝ) :
    ContDiffOn ℝ 1 (fun X : Matrix m n ℝ ↦ posSemidefRpow t (Xᵀ * X))
      (noncompactStiefelSet m n) := by
  have hentry_Z : ∀ i j, ContDiff ℝ 1 (fun Z : Matrix m n ℝ ↦ Z i j) := fun i j ↦
    ({ toFun := fun Z : Matrix m n ℝ ↦ Z i j,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix m n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff
  have hentry_gram : ∀ i j, ContDiffOn ℝ 1 (fun Z : Matrix m n ℝ ↦ (Zᵀ * Z) i j)
      (noncompactStiefelSet m n) := fun i j ↦ by
    simp only [Matrix.mul_apply, transpose_apply]
    exact (ContDiff.sum fun l _ ↦ (hentry_Z l i).mul (hentry_Z l j)).contDiffOn
  have hrpow_entry : ∀ i j,
      ContDiffOn ℝ 1 (fun Z : Matrix m n ℝ ↦ posSemidefRpow t (Zᵀ * Z) i j)
        (noncompactStiefelSet m n) := fun i j ↦
    contDiffOn_posSemidefRpow_apply_of_posDef t hentry_gram
      (fun Z hZ ↦ mem_noncompactStiefelSet_iff_posDef.mp hZ) i j
  let e : Matrix n n ℝ ≃L[ℝ] (n → n → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun M i j ↦ M i j, invFun := Matrix.of,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcomp : ContDiffOn ℝ 1 (fun Z : Matrix m n ℝ ↦ e (posSemidefRpow t (Zᵀ * Z)))
      (noncompactStiefelSet m n) :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hrpow_entry i j
  exact (e.symm.contDiff.comp_contDiffOn hcomp).congr fun _ _ ↦ rfl

end PolarDerivative

section FrobMatMulHelpers

private noncomputable def frobMatEntryCLM (p q : Type*) (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  { toFun := fun A ↦ A i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j).comp (continuous_apply i) }

@[simp]
private lemma frobMatEntryCLM_apply (p q : Type*) (i : p) (j : q) (A : Matrix p q ℝ) :
    frobMatEntryCLM p q i j A = A i j := rfl

open scoped Matrix.Norms.Frobenius

private lemma differentiableAt_frobMatMul {E p q r : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite p] [Fintype q] [Finite r]
    {f : E → Matrix p q ℝ} {g : E → Matrix q r ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x := by
  let _ : Fintype p := Fintype.ofFinite p
  let _ : Fintype r := Fintype.ofFinite r
  let e : (p → r → ℝ) ≃L[ℝ] Matrix p r ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := Matrix.of, invFun := fun M i j ↦ M i j,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hpi : DifferentiableAt ℝ (fun y i j ↦ (f y * g y) i j) x := by
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have hf_ik : DifferentiableAt ℝ (fun y ↦ f y i k) x :=
      ((frobMatEntryCLM p q i k).differentiableAt).comp x hf
    have hg_kj : DifferentiableAt ℝ (fun y ↦ g y k j) x :=
      ((frobMatEntryCLM q r k j).differentiableAt).comp x hg
    exact hf_ik.mul hg_kj
  exact (e.differentiableAt.comp x hpi).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by ext i j; rfl)

private lemma fderiv_frobMatMul_apply {E p q r : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite p] [Fintype q] [Finite r]
    {f : E → Matrix p q ℝ} {g : E → Matrix q r ℝ} {x h : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x h = f x * fderiv ℝ g x h + fderiv ℝ f x h * g x := by
  let _ : Fintype p := Fintype.ofFinite p
  let _ : Fintype r := Fintype.ofFinite r
  ext i j
  have hpi : ∀ i₀ j₀,
      fderiv ℝ (fun y ↦ (f y * g y) i₀ j₀) x h =
        (f x * fderiv ℝ g x h + fderiv ℝ f x h * g x) i₀ j₀ := fun i₀ j₀ ↦ by
    have hmul : (fun y ↦ (f y * g y) i₀ j₀) = fun y ↦ ∑ k : q, f y i₀ k * g y k j₀ := by
      ext y; simp [Matrix.mul_apply]
    have hcomp_f (k : q) :
        HasFDerivAt (fun y ↦ f y i₀ k) ((frobMatEntryCLM p q i₀ k).comp (fderiv ℝ f x)) x :=
      (frobMatEntryCLM p q i₀ k).hasFDerivAt.comp x hf.hasFDerivAt
    have hcomp_g (k : q) :
        HasFDerivAt (fun y ↦ g y k j₀) ((frobMatEntryCLM q r k j₀).comp (fderiv ℝ g x)) x :=
      (frobMatEntryCLM q r k j₀).hasFDerivAt.comp x hg.hasFDerivAt
    have hsum : HasFDerivAt (fun y ↦ ∑ k ∈ (Finset.univ : Finset q), f y i₀ k * g y k j₀)
        (∑ k ∈ (Finset.univ : Finset q),
          (f x i₀ k • ((frobMatEntryCLM q r k j₀).comp (fderiv ℝ g x)) +
            g x k j₀ • ((frobMatEntryCLM p q i₀ k).comp (fderiv ℝ f x)))) x :=
      HasFDerivAt.fun_sum fun k _ ↦ (hcomp_f k).mul (hcomp_g k)
    rw [hmul, hsum.fderiv]
    simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm]
  have hdiff := differentiableAt_frobMatMul hf hg
  have hentry := (frobMatEntryCLM p r i j).hasFDerivAt.comp x hdiff.hasFDerivAt
  have hev : fderiv ℝ (fun y ↦ (f y * g y) i j) x h = fderiv ℝ (fun y ↦ f y * g y) x h i j :=
    DFunLike.congr_fun hentry.fderiv h
  exact hev.symm.trans (hpi i j)

end FrobMatMulHelpers

section PolarDerivativeMain

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Fréchet derivative of the canonical polar factor on the non-compact Stiefel manifold**:
if `Z = U * diagonal s * V` with `U.IsOrthonormalCols`, `∀ i, 0 < s i`, and `V ∈ orthogonalGroup`,
then `HasFDerivAt polarFactor (polarFactorFDerivCLM U s V) Z` under the Frobenius norm. -/
theorem hasFDerivAt_polarFactor [DecidableEq m] {Z U : Matrix m n ℝ} {s : n → ℝ}
    {V : Matrix n n ℝ} (hU : U.IsOrthonormalCols) (hs : ∀ i, 0 < s i)
    (hV : V ∈ orthogonalGroup n ℝ) (hZ : Z = U * diagonal s * V) :
    HasFDerivAt (polarFactor : Matrix m n ℝ → Matrix m n ℝ)
      (polarFactorFDerivCLM U s V) Z := by
  have hZ_mem : Z ∈ noncompactStiefelSet m n :=
    mem_noncompactStiefelSet_of_real_svd hU hs hV hZ
  let P_fn : Matrix m n ℝ → Matrix n n ℝ := fun X ↦ posSemidefRpow (1 / 2 : ℝ) (Xᵀ * X)
  let S_fn : Matrix m n ℝ → Matrix n n ℝ := fun X ↦ posSemidefRpow (-1 / 2 : ℝ) (Xᵀ * X)
  have hP_diff : DifferentiableAt ℝ P_fn Z :=
    ((contDiffOn_posSemidefRpow_gram (m := m) (n := n) (1 / 2 : ℝ)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_noncompactStiefelSet.mem_nhds hZ_mem)
  have hS_diff : DifferentiableAt ℝ S_fn Z :=
    ((contDiffOn_posSemidefRpow_gram (m := m) (n := n) (-1 / 2 : ℝ)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_noncompactStiefelSet.mem_nhds hZ_mem)
  let idCLM : Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id }
  have hid_diff : DifferentiableAt ℝ idCLM Z := idCLM.differentiableAt
  let transposeCLM : Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
    { toFun := Matrix.transpose
      map_add' := transpose_add
      map_smul' := transpose_smul
      cont := continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j) }
  have ht_diff : DifferentiableAt ℝ transposeCLM Z := transposeCLM.differentiableAt
  have hQ_eq_fun : (polarFactor : Matrix m n ℝ → Matrix m n ℝ) =
      fun X ↦ idCLM X * S_fn X :=
    funext polarFactor_eq_mul_posSemidefRpow
  have hQ_diff : DifferentiableAt ℝ (polarFactor : Matrix m n ℝ → Matrix m n ℝ) Z := by
    rw [hQ_eq_fun]
    exact differentiableAt_frobMatMul hid_diff hS_diff
  have hPP_ev : (fun X ↦ P_fn X * P_fn X) =ᶠ[𝓝 Z] (fun X ↦ Xᵀ * X) := by
    filter_upwards [isOpen_noncompactStiefelSet.mem_nhds hZ_mem] with X hX
    exact posSemidefRpow_half_sq (mem_noncompactStiefelSet_iff_posDef.mp hX).posSemidef
  have hSP_ev : (fun X ↦ S_fn X * P_fn X) =ᶠ[𝓝 Z] (fun _ ↦ (1 : Matrix n n ℝ)) := by
    filter_upwards [isOpen_noncompactStiefelSet.mem_nhds hZ_mem] with X hX
    exact posSemidefRpow_neg_half_mul_half (mem_noncompactStiefelSet_iff_posDef.mp hX)
  have hPP_eq : fderiv ℝ (fun X ↦ P_fn X * P_fn X) Z = fderiv ℝ (fun X ↦ Xᵀ * X) Z :=
    hPP_ev.fderiv_eq
  have hSP_eq : fderiv ℝ (fun X ↦ S_fn X * P_fn X) Z = 0 := by
    rw [hSP_ev.fderiv_eq]; simp
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hV
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
  have hPZ : P_fn Z = Vᵀ * diagonal s * V := by
    have hdiag_sq : diagonal s * diagonal s = diagonal (fun i ↦ s i ^ 2) := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; exact (sq (s i)).symm
    have hGram : Zᵀ * Z = Vᵀ * diagonal (fun i ↦ s i ^ 2) * V := by
      rw [hZ, transpose_mul, transpose_mul, diagonal_transpose]
      calc
        (Vᵀ * (diagonal s * Uᵀ)) * (U * diagonal s * V)
            = Vᵀ * (diagonal s * (Uᵀ * U) * diagonal s) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (diagonal s * diagonal s) * V := by rw [hUtU, Matrix.mul_one]
        _ = Vᵀ * diagonal (fun i ↦ s i ^ 2) * V := by rw [hdiag_sq]
    have hGram_pd : (Zᵀ * Z).PosDef := mem_noncompactStiefelSet_iff_posDef.mp hZ_mem
    have hP_pd : (Vᵀ * diagonal s * V).PosDef := posDef_orthogonal_conj_diagonal hs hV
    have hP_sq : (Vᵀ * diagonal s * V) * (Vᵀ * diagonal s * V) = Zᵀ * Z := by
      rw [hGram]
      calc
        (Vᵀ * diagonal s * V) * (Vᵀ * diagonal s * V)
            = Vᵀ * (diagonal s * (V * Vᵀ) * diagonal s) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * diagonal (fun i ↦ s i ^ 2) * V := by rw [hVVt, Matrix.mul_one, hdiag_sq]
    rw [show P_fn Z = posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) from rfl,
      posSemidefRpow_eq_rpow_of_posDef hGram_pd, ← CFC.sqrt_eq_rpow]
    have h1 : (0 : Matrix n n ℝ) ≤ Zᵀ * Z := nonneg_iff_posSemidef.mpr hGram_pd.posSemidef
    have h2 : (0 : Matrix n n ℝ) ≤ Vᵀ * diagonal s * V := nonneg_iff_posSemidef.mpr hP_pd.posSemidef
    exact (CFC.sqrt_eq_iff (Zᵀ * Z) (Vᵀ * diagonal s * V) h1 h2).mpr hP_sq
  have hSZ : S_fn Z = Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V := by
    have hpd : (Zᵀ * Z).PosDef := mem_noncompactStiefelSet_iff_posDef.mp hZ_mem
    have hdiag_inv : diagonal s * diagonal (fun i ↦ (s i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hs i).ne']
      · simp [hij]
    have hP_mul_S : (Vᵀ * diagonal s * V) * (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V) = 1 := by
      calc
        (Vᵀ * diagonal s * V) * (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V)
            = Vᵀ * (diagonal s * (V * Vᵀ) * diagonal (fun i ↦ (s i)⁻¹)) * V := by
                simp only [Matrix.mul_assoc]
        _ = Vᵀ * 1 * V := by rw [hVVt, Matrix.mul_one, hdiag_inv]
        _ = 1 := by rw [Matrix.mul_one, hVtV]
    have hS_mul_P : (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V) * (Vᵀ * diagonal s * V) = 1 := by
      have hinv : (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V) * (Vᵀ * diagonal s * V) =
          ((Vᵀ * diagonal s * V) * (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V))ᵀ := by
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      rw [hinv, hP_mul_S, transpose_one]
    calc
      S_fn Z = (1 : Matrix n n ℝ) * S_fn Z := (Matrix.one_mul _).symm
      _ = ((Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V) * (Vᵀ * diagonal s * V)) * S_fn Z := by
          rw [hS_mul_P]
      _ = (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V) * (P_fn Z * S_fn Z) := by
          rw [hPZ, Matrix.mul_assoc]
      _ = Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V := by
          rw [show P_fn Z * S_fn Z = posSemidefRpow (1 / 2 : ℝ) (Zᵀ * Z) *
            posSemidefRpow (-1 / 2 : ℝ) (Zᵀ * Z) from rfl,
            posSemidefRpow_half_mul_neg_half hpd, Matrix.mul_one]
  refine hQ_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun E ↦ ?_)
  let dP : Matrix n n ℝ := fderiv ℝ P_fn Z E
  let dS : Matrix n n ℝ := fderiv ℝ S_fn Z E
  have hid_E : fderiv ℝ idCLM Z E = E := DFunLike.congr_fun (idCLM.hasFDerivAt (x := Z)).fderiv E
  have ht_E : fderiv ℝ transposeCLM Z E = Eᵀ :=
    DFunLike.congr_fun (transposeCLM.hasFDerivAt (x := Z)).fderiv E
  have hLyap : P_fn Z * dP + dP * P_fn Z = Zᵀ * E + Eᵀ * Z := by
    have h1 := DFunLike.congr_fun hPP_eq E
    have hLHS : fderiv ℝ (fun y ↦ P_fn y * P_fn y) Z E = P_fn Z * dP + dP * P_fn Z :=
      fderiv_frobMatMul_apply (h := E) hP_diff hP_diff
    have hRHS : fderiv ℝ (fun y : Matrix m n ℝ ↦ yᵀ * y) Z E = Zᵀ * E + Eᵀ * Z := by
      have h2 := fderiv_frobMatMul_apply (h := E) ht_diff hid_diff
      exact h2.trans (congrArg₂ (· + ·) (congrArg (Zᵀ * ·) hid_E) (congrArg (· * Z) ht_E))
    exact hLHS.symm.trans (h1.trans hRHS)
  have hdS_rel : S_fn Z * dP + dS * P_fn Z = 0 := by
    have h1 : fderiv ℝ (fun X ↦ S_fn X * P_fn X) Z E = 0 := by
      simpa using DFunLike.congr_fun hSP_eq E
    have hLHS : fderiv ℝ (fun y ↦ S_fn y * P_fn y) Z E = S_fn Z * dP + dS * P_fn Z :=
      fderiv_frobMatMul_apply (h := E) hS_diff hP_diff
    exact hLHS.symm.trans h1
  have hdS_eq : dS = -(S_fn Z * dP * S_fn Z) := by
    have hmul := congrArg (· * S_fn Z) hdS_rel
    have hPS : P_fn Z * S_fn Z = 1 :=
      posSemidefRpow_half_mul_neg_half (mem_noncompactStiefelSet_iff_posDef.mp hZ_mem)
    rw [Matrix.add_mul, Matrix.mul_assoc dS, hPS, Matrix.mul_one, Matrix.zero_mul,
      add_eq_zero_iff_eq_neg'] at hmul
    simpa [Matrix.mul_assoc] using hmul
  let M : Matrix n n ℝ := V * dP * Vᵀ
  let B₁ : Matrix n n ℝ := Uᵀ * E * Vᵀ
  let B₂ : Matrix n n ℝ := V * Eᵀ * U
  have hLyap_M : diagonal s * M + M * diagonal s = diagonal s * B₁ + B₂ * diagonal s := by
    have hV_conj : V * (P_fn Z * dP + dP * P_fn Z) * Vᵀ =
        diagonal s * M + M * diagonal s := by
      rw [hPZ, Matrix.mul_add, Matrix.add_mul]
      have ht1 : V * ((Vᵀ * diagonal s * V) * dP) * Vᵀ = diagonal s * M := by
        calc
          V * ((Vᵀ * diagonal s * V) * dP) * Vᵀ
              = (V * Vᵀ) * diagonal s * (V * dP * Vᵀ) := by simp only [Matrix.mul_assoc]
          _ = diagonal s * M := by rw [hVVt, Matrix.one_mul]
      have ht2 : V * (dP * (Vᵀ * diagonal s * V)) * Vᵀ = M * diagonal s := by
        calc
          V * (dP * (Vᵀ * diagonal s * V)) * Vᵀ
              = (V * dP * Vᵀ) * diagonal s * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
          _ = M * diagonal s := by rw [hVVt, Matrix.mul_one]
      rw [ht1, ht2]
    have hRHS_conj : V * (Zᵀ * E + Eᵀ * Z) * Vᵀ = diagonal s * B₁ + B₂ * diagonal s := by
      rw [hZ, transpose_mul, transpose_mul, diagonal_transpose, Matrix.mul_add, Matrix.add_mul]
      have ht1 : V * ((Vᵀ * (diagonal s * Uᵀ)) * E) * Vᵀ = diagonal s * B₁ := by
        calc
          V * ((Vᵀ * (diagonal s * Uᵀ)) * E) * Vᵀ
              = (V * Vᵀ) * diagonal s * (Uᵀ * E * Vᵀ) := by simp only [Matrix.mul_assoc]
          _ = diagonal s * B₁ := by rw [hVVt, Matrix.one_mul]
      have ht2 : V * (Eᵀ * (U * diagonal s * V)) * Vᵀ = B₂ * diagonal s := by
        calc
          V * (Eᵀ * (U * diagonal s * V)) * Vᵀ
              = (V * Eᵀ * U) * diagonal s * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
          _ = B₂ * diagonal s := by rw [hVVt, Matrix.mul_one]
      rw [ht1, ht2]
    rw [← hV_conj, ← hRHS_conj, hLyap]
  have hM_entry : ∀ i j : n,
      (s i + s j) * M i j = s i * B₁ i j + B₂ i j * s j := fun i j ↦ by
    have hij := congrFun (congrFun hLyap_M i) j
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal] at hij
    linarith
  have hdiff_entry : B₁ * diagonal (fun i ↦ (s i)⁻¹) - M * diagonal (fun i ↦ (s i)⁻¹) =
      polarDivDiffMatrix s ⊙ (B₁ - B₂) := by
    ext i j
    rw [Matrix.sub_apply, mul_diagonal, mul_diagonal, hadamard_apply, polarDivDiffMatrix_apply,
      Matrix.sub_apply]
    have hsij : s i + s j ≠ 0 := (add_pos (hs i) (hs j)).ne'
    have hsj : s j ≠ 0 := (hs j).ne'
    by_cases hij : i = j
    · subst hij
      have hB2 : B₂ i i = B₁ i i := by
        have htr := congrFun (congrFun (show B₁ᵀ = B₂ by
          simp only [B₁, B₂, transpose_mul, transpose_transpose, Matrix.mul_assoc]) i) i
        simpa [transpose_apply] using htr.symm
      have h2M := hM_entry i i
      rw [hB2] at h2M
      have hMii : M i i = B₁ i i := by nlinarith [hs i]
      simp [hMii]
    · simp only [hij, ↓reduceIte]
      have hMij := hM_entry i j
      field_simp [hsij, hsj]
      linarith
  have hZ_dS : Z * dS = -(U * (M * diagonal (fun i ↦ (s i)⁻¹)) * V) := by
    rw [hdS_eq, hSZ]
    conv_lhs => rw [hZ]
    rw [Matrix.mul_neg]
    congr 1
    have hdiag_inv : diagonal s * diagonal (fun i ↦ (s i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hs i).ne']
      · simp [hij]
    calc
      (U * diagonal s * V) * ((Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V) * dP *
          (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V))
          = U * (diagonal s * (V * Vᵀ) * diagonal (fun i ↦ (s i)⁻¹)) * (V * dP * Vᵀ) *
              diagonal (fun i ↦ (s i)⁻¹) * V := by simp only [Matrix.mul_assoc]
      _ = U * (M * diagonal (fun i ↦ (s i)⁻¹)) * V := by
          rw [hVVt, Matrix.mul_one, hdiag_inv, Matrix.mul_one]
          simp only [M, Matrix.mul_assoc]
  have hE_S : E * S_fn Z =
      U * (B₁ * diagonal (fun i ↦ (s i)⁻¹)) * V +
        (1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V := by
    rw [hSZ]
    have hsplit : E * Vᵀ = U * B₁ + (1 - U * Uᵀ) * E * Vᵀ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
      simp only [B₁, Matrix.mul_assoc]
      abel
    calc
      E * (Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V)
          = (E * Vᵀ) * diagonal (fun i ↦ (s i)⁻¹) * V := by simp only [Matrix.mul_assoc]
      _ = (U * B₁ + (1 - U * Uᵀ) * E * Vᵀ) * diagonal (fun i ↦ (s i)⁻¹) * V := by rw [hsplit]
      _ = U * (B₁ * diagonal (fun i ↦ (s i)⁻¹)) * V +
            (1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have hQ_E : fderiv ℝ (polarFactor : Matrix m n ℝ → Matrix m n ℝ) Z E =
      Z * dS + E * S_fn Z := by
    rw [hQ_eq_fun]
    have h1 := fderiv_frobMatMul_apply (h := E) hid_diff hS_diff
    exact h1.trans (congrArg (Z * dS + · * S_fn Z) hid_E)
  rw [polarFactorFDerivCLM_apply, hQ_E, hE_S, hZ_dS,
    show polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U) =
      B₁ * diagonal (fun i ↦ (s i)⁻¹) - M * diagonal (fun i ↦ (s i)⁻¹) from hdiff_entry.symm,
    Matrix.mul_sub,
    Matrix.sub_mul (U * (B₁ * diagonal fun i ↦ (s i)⁻¹)) (U * (M * diagonal fun i ↦ (s i)⁻¹)) V]
  abel

/-- Differentiability of `PaperLib.Matrix.polarFactor` at any full-column-rank matrix `Z` under
the Frobenius norm. -/
theorem differentiableAt_polarFactor {Z : Matrix m n ℝ}
    (hZ : Z ∈ noncompactStiefelSet m n) :
    DifferentiableAt ℝ (polarFactor : Matrix m n ℝ → Matrix m n ℝ) Z :=
  (contDiffOn_polarFactor.differentiableOn one_ne_zero).differentiableAt
    (isOpen_noncompactStiefelSet.mem_nhds hZ)

/-- Formula for `fderiv ℝ polarFactor Z` at any compact SVD `Z = U * diagonal s * V`. -/
theorem fderiv_polarFactor [DecidableEq m] {Z U : Matrix m n ℝ} {s : n → ℝ} {V : Matrix n n ℝ}
    (hU : U.IsOrthonormalCols) (hs : ∀ i, 0 < s i) (hV : V ∈ orthogonalGroup n ℝ)
    (hZ : Z = U * diagonal s * V) :
    fderiv ℝ (polarFactor : Matrix m n ℝ → Matrix m n ℝ) Z =
      polarFactorFDerivCLM U s V :=
  (hasFDerivAt_polarFactor hU hs hV hZ).fderiv

/-- **Symmetric trace-pairing cancellation**: for any symmetric `D : Matrix m m ℝ`, the
skew-symmetric Hadamard component of `polarFactorFDerivCLM U s V E` vanishes in the Frobenius
inner product against `D * (U * V)`, leaving `⟪(1 - U * Uᵀ) * D * U * diagonal s⁻¹ * V, E⟫`. -/
theorem inner_mul_polarFactorFDerivCLM_of_isSymm [DecidableEq m] {D : Matrix m m ℝ}
    (hD : D.IsSymm) {U : Matrix m n ℝ} {s : n → ℝ} {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (E : Matrix m n ℝ) :
    ⟪D * (U * V), polarFactorFDerivCLM U s V E⟫_ℝ =
      ⟪(1 - U * Uᵀ) * D * U * diagonal (fun i ↦ (s i)⁻¹) * V, E⟫_ℝ := by
  have hreal (X Y : Matrix m n ℝ) : ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      frobenius_inner_eq_trace_conjTranspose_mul X Y
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hskew : ∀ (A B : Matrix n n ℝ), A.IsSymm → Bᵀ = -B →
      (A * (polarDivDiffMatrix s ⊙ B)).trace = 0 := by
    intro A B hA hB
    have hneg : (A * (polarDivDiffMatrix s ⊙ B)).trace =
        -(A * (polarDivDiffMatrix s ⊙ B)).trace := by
      have hH : (polarDivDiffMatrix s ⊙ B)ᵀ = -(polarDivDiffMatrix s ⊙ B) := by
        ext i j
        have hBij : B j i = -B i j := by
          simpa using congrFun (congrFun hB i) j
        simp [transpose_apply, hadamard_apply, hBij, eq_comm, add_comm]
      calc
        (A * (polarDivDiffMatrix s ⊙ B)).trace
            = ((A * (polarDivDiffMatrix s ⊙ B))ᵀ).trace := (trace_transpose _).symm
        _ = ((-(polarDivDiffMatrix s ⊙ B)) * A).trace := by rw [transpose_mul, hA.eq, hH]
        _ = -((polarDivDiffMatrix s ⊙ B) * A).trace := by rw [Matrix.neg_mul, trace_neg]
        _ = -(A * (polarDivDiffMatrix s ⊙ B)).trace := by rw [trace_mul_comm]
    linarith
  have hterm1 :
      ⟪D * (U * V), U * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V⟫_ℝ = 0 := by
    rw [hreal, transpose_mul, transpose_mul, hD.eq]
    have hprod :
        ((Vᵀ * Uᵀ * D) * (U * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V)).trace =
          ((Uᵀ * D * U) * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U))).trace := by
      calc
        ((Vᵀ * Uᵀ * D) * (U * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V)).trace
            = (Vᵀ * ((Uᵀ * D * U) *
                (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U)) * V)).trace := by
                simp only [Matrix.mul_assoc]
        _ = (((Uᵀ * D * U) * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U))) *
              (V * Vᵀ)).trace := by
                rw [trace_mul_comm Vᵀ]; simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * D * U) * (polarDivDiffMatrix s ⊙ (Uᵀ * E * Vᵀ - V * Eᵀ * U))).trace := by
                rw [hVVt, Matrix.mul_one]
    rw [hprod]
    refine hskew (Uᵀ * D * U) (Uᵀ * E * Vᵀ - V * Eᵀ * U) ?_ ?_
    · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hD.eq, Matrix.mul_assoc]
    · simp only [transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_assoc, neg_sub]
  have hterm2 : ⟪D * (U * V), (1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V⟫_ℝ =
      ⟪(1 - U * Uᵀ) * D * U * diagonal (fun i ↦ (s i)⁻¹) * V, E⟫_ℝ := by
    have hS_symm : (1 - U * Uᵀ).IsSymm := by
      rw [IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
    rw [hreal, hreal]
    have hLHS_tr :
        ((D * (U * V))ᵀ * ((1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V)).trace =
          ((Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * Uᵀ * D * (1 - U * Uᵀ)) * E).trace := by
      calc
        ((D * (U * V))ᵀ * ((1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * V)).trace
            = (Vᵀ * (Uᵀ * D * (1 - U * Uᵀ) * E * Vᵀ *
                diagonal (fun i ↦ (s i)⁻¹) * V)).trace := by
                rw [transpose_mul, transpose_mul, hD.eq]; simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * D * (1 - U * Uᵀ) * E * Vᵀ * diagonal (fun i ↦ (s i)⁻¹)) * (V * Vᵀ)).trace := by
                rw [trace_mul_comm Vᵀ]; simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * D * (1 - U * Uᵀ) * E) * (Vᵀ * diagonal (fun i ↦ (s i)⁻¹))).trace := by
                rw [hVVt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((Vᵀ * diagonal (fun i ↦ (s i)⁻¹)) * (Uᵀ * D * (1 - U * Uᵀ) * E)).trace :=
                trace_mul_comm _ _
        _ = ((Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * Uᵀ * D * (1 - U * Uᵀ)) * E).trace := by
                simp only [Matrix.mul_assoc]
    have hRHS_tr :
        (((1 - U * Uᵀ) * D * U * diagonal (fun i ↦ (s i)⁻¹) * V)ᵀ * E).trace =
          ((Vᵀ * diagonal (fun i ↦ (s i)⁻¹) * Uᵀ * D * (1 - U * Uᵀ)) * E).trace := by
      congr 1
      simp only [transpose_mul, diagonal_transpose, hD.eq, hS_symm.eq, Matrix.mul_assoc]
    rw [hLHS_tr, hRHS_tr]
  rw [polarFactorFDerivCLM_apply, inner_add_right, hterm1, zero_add, hterm2]

end PolarDerivativeMain

/-! ### 4. Concrete `Fin 2 × Fin 1` Witnesses -/

section Witnesses

/-- In `Matrix (Fin 2) (Fin 1) ℝ`, `noncompactStiefelSet (Fin 2) (Fin 1)` is not compact (nor
closed: `0` lies in its closure). -/
theorem not_isCompact_noncompactStiefelSet_fin2_fin1 :
    ¬ IsCompact (noncompactStiefelSet (Fin 2) (Fin 1)) := by
  intro hc
  have hclosed : IsClosed (noncompactStiefelSet (Fin 2) (Fin 1)) := hc.isClosed
  have hzero_not : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∉ noncompactStiefelSet (Fin 2) (Fin 1) := by
    simp [mem_noncompactStiefelSet_iff]
  let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have he₀_orth : e₀.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [e₀, Matrix.mul_apply]
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • e₀) atTop
      (𝓝 (0 : Matrix (Fin 2) (Fin 1) ℝ)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.smul (tendsto_const_nhds (x := e₀))
  have hmem : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ • e₀ ∈ noncompactStiefelSet (Fin 2) (Fin 1) := fun k ↦ by
    have hte : ((k : ℝ) + 1)⁻¹ • e₀ =
        e₀ * diagonal (fun _ : Fin 1 ↦ ((k : ℝ) + 1)⁻¹) * (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases j; simp [e₀, Matrix.mul_apply, mul_comm]
    exact mem_noncompactStiefelSet_of_real_svd he₀_orth (fun _ ↦ by positivity)
      (OneMemClass.one_mem _) hte
  exact hzero_not (hclosed.mem_of_tendsto htend (Eventually.of_forall hmem))

/-- Concrete positive Fréchet-derivative witness at
`Z = (1, 0)ᵀ ∈ noncompactStiefelSet (Fin 2) (Fin 1)`:
`polarFactorFDerivCLM Z (fun _ ↦ 1) 1 E = Matrix.of ![![0], ![E 1 0]]`. -/
theorem hasFDerivAt_polarFactor_fin2_fin1_witness :
    open scoped Matrix.Norms.Frobenius in
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    HasFDerivAt (polarFactor : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ)
        (polarFactorFDerivCLM Z (fun _ ↦ 1) 1) Z ∧
      ∀ E : Matrix (Fin 2) (Fin 1) ℝ,
        polarFactorFDerivCLM Z (fun _ ↦ 1) 1 E =
          Matrix.of fun i _ ↦ if i = 1 then E 1 0 else 0 := by
  open scoped Matrix.Norms.Frobenius in
  intro Z
  have hZ_orth : Z.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [Z, Matrix.mul_apply]
  have hZ_eq : Z = Z * diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp
  refine ⟨hasFDerivAt_polarFactor hZ_orth (fun _ ↦ zero_lt_one) (OneMemClass.one_mem _) hZ_eq,
    fun E ↦ ?_⟩
  ext i j; fin_cases j
  have hskew : (Zᵀ * E * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ -
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * Eᵀ * Z) = 0 := by
    ext a b; fin_cases a; fin_cases b
    simp [Z, Matrix.mul_apply]
  rw [polarFactorFDerivCLM_apply, hskew, hadamard_zero, Matrix.mul_zero, Matrix.zero_mul,
    zero_add]
  fin_cases i <;> simp [Z, Matrix.mul_apply]

/-- Negative differentiability witness at the boundary matrix `0 ∉ noncompactStiefelSet`:
`PaperLib.Matrix.polarFactor` is not Fréchet differentiable at `0 : Matrix (Fin 2) (Fin 1) ℝ`. -/
theorem not_differentiableAt_polarFactor_zero_fin2_fin1 :
    open scoped Matrix.Norms.Frobenius in
    ¬ DifferentiableAt ℝ (polarFactor : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      0 := by
  open scoped Matrix.Norms.Frobenius in
  intro hdiff
  have hcont : ContinuousAt
      (polarFactor : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ) 0 :=
    hdiff.continuousAt
  let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hval (t : ℝ) (ht : 0 < t) : polarFactor (t • e₀) = e₀ := by
    have he₀ : e₀.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff]
      ext i j; fin_cases i; fin_cases j; simp [e₀, Matrix.mul_apply]
    rw [polarFactor_real_smul_of_pos ht, ← stiefelPolarFactor_eq_polarFactor,
      stiefelPolarFactor_self he₀]
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • e₀) atTop
      (𝓝 (0 : Matrix (Fin 2) (Fin 1) ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.smul (tendsto_const_nhds (x := e₀))
  have hlim := hcont.tendsto.comp htend
  have hev : (fun n : ℕ ↦ polarFactor ((((n : ℝ) + 1)⁻¹ • e₀) : Matrix (Fin 2) (Fin 1) ℝ)) =
      fun _ ↦ e₀ :=
    funext fun n ↦ hval _ (by positivity)
  rw [Function.comp_def, hev] at hlim
  rw [polarFactor_zero] at hlim
  have heq : e₀ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have h00_e := congrFun (congrFun heq 0) 0
  simp [e₀] at h00_e

end Witnesses

end Matrix
