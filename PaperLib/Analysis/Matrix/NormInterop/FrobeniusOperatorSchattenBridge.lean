module

public import PaperLib.Analysis.Matrix.NormInterop.EuclideanWithLpNormBridge
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.FrobeniusOperatorNorm
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Frobenius, Operator, and Schatten Matrix Norm Interoperability Bridge

This module establishes interoperability bridges between the scalar matrix Euclidean operator norm
`Matrix.l2OpNorm`, the scoped `Matrix.Norms.L2Operator` and `Matrix.Norms.Frobenius` norms, the
matrix Schatten quasinorms `Matrix.schattenNorm`, and the unitarily invariant seminorm hierarchy
`TauCeti.UnitarilyInvariantSeminorm.{opNorm, frobenius, nuclear, schatten}`.

## Main results

- **Euclidean operator norm bridges**: `Matrix.NormInterop.l2OpNorm_eq_toEuclideanLin_opNorm`,
  `l2OpNorm_eq_tauCeti_opNorm`, `l2OpNorm_eq_scoped_l2_opNorm`,
  `l2OpNorm_eq_toEuclideanCLM_opNorm`, `l2OpNorm_eq_schatten_top`,
  `l2OpNorm_eq_singularValues_zero`, and `tendsto_schattenNorm_atTop_l2OpNorm`.
- **Schatten-2 / Frobenius and Schatten-1 / nuclear bridges**:
  `schattenNorm_two_eq_frobenius`, `schattenNorm_two_eq_tauCeti_frobenius`,
  `schattenNorm_two_eq_scoped_frobenius_norm`, `schattenNorm_two_sq_eq_sum_norm_sq`,
  `scoped_frobenius_norm_eq_tauCeti_frobenius`, `schattenNorm_one_eq_nuclear`,
  `schattenNorm_one_eq_re_trace_abs`, and `schattenNorm_one_of_posSemidef`.
- **General Schatten `p ≥ 1` bridges**: `schattenNorm_eq_unitarilyInvariant_bridge` and
  `schattenNorm_ofReal_eq_unitarilyInvariant`.
- **Unitary invariance and ideal inequalities**: `schattenNorm_unitary_mul_unitary`,
  `schattenNorm_mul_le_l2OpNorm_mul_schattenNorm`,
  `schattenNorm_mul_le_schattenNorm_mul_l2OpNorm`, and `schattenNorm_mul_le_mul_schattenNorm`.
- **Matrix Hölder duality**: `norm_trace_conjTranspose_mul_le_schattenNorm_one_mul_l2OpNorm`,
  `norm_trace_conjTranspose_mul_le_l2OpNorm_mul_schattenNorm_one`,
  `norm_trace_conjTranspose_mul_le_schattenNorm_mul`, and
  `norm_trace_conjTranspose_mul_le_schattenNorm_two_mul`.
- **Sharp rank-comparison bounds**: `singularValues_toEuclideanLin_eq_zero_iff_rank_le`,
  `singularValues_toEuclideanLin_eq_zero_of_rank_le`, `l2OpNorm_le_schattenNorm_le_rank_rpow`, and
  `schattenNorm_le_rank_rpow_sub_mul_schattenNorm`.
- **Non-degenerate sharpness witnesses**: rank-1 shift, full-rank identity, general Matrix Hölder
  duality, and nuclear–operator duality equality witnesses on `Fin 2`.
-/

public section

namespace Matrix.NormInterop

open scoped ENNReal InnerProductSpace Matrix ComplexOrder MatrixOrder

/-! ### Section 1: Euclidean `ℓ²` Operator Norm Bridges -/

section L2OpNormBridges

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- `Matrix.l2OpNorm A` coincides with the operator norm of the continuous linear map associated
with `A.toEuclideanLin`. -/
theorem l2OpNorm_eq_toEuclideanLin_opNorm (A : Matrix m n 𝕜) :
    Matrix.l2OpNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
  Matrix.l2OpNorm_def A

/-- `Matrix.l2OpNorm A` coincides with `TauCeti.UnitarilyInvariantSeminorm.opNorm` evaluated at
`A.toEuclideanLin`. -/
theorem l2OpNorm_eq_tauCeti_opNorm (A : Matrix m n 𝕜) :
    Matrix.l2OpNorm A =
      TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        A.toEuclideanLin := by
  rw [l2OpNorm_eq_toEuclideanLin_opNorm, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.l2OpNorm A` coincides with the scoped `Matrix.Norms.L2Operator` norm `‖A‖`. -/
theorem l2OpNorm_eq_scoped_l2_opNorm (A : Matrix m n 𝕜) :
    Matrix.l2OpNorm A = ‖A‖ := by
  rw [Matrix.l2OpNorm_def, Matrix.l2_opNorm_def]

/-- For a square matrix `A : Matrix n n 𝕜`, `Matrix.l2OpNorm A` coincides with the operator norm
of `Matrix.toEuclideanCLM A`. -/
theorem l2OpNorm_eq_toEuclideanCLM_opNorm (A : Matrix n n 𝕜) :
    Matrix.l2OpNorm A = ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_scoped_l2_opNorm, Matrix.l2_opNorm_toEuclideanCLM]

/-- `Matrix.l2OpNorm A` coincides with the `∞`-Schatten seminorm
`TauCeti.UnitarilyInvariantSeminorm.schatten ... ⊤` applied to `A.toEuclideanLin`. -/
theorem l2OpNorm_eq_schatten_top (A : Matrix m n 𝕜) :
    Matrix.l2OpNorm A =
      TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        ⊤ A.toEuclideanLin := by
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_top, l2OpNorm_eq_tauCeti_opNorm]

/-- `Matrix.l2OpNorm A` equals the leading singular value `A.toEuclideanLin.singularValues 0`. -/
theorem l2OpNorm_eq_singularValues_zero (A : Matrix m n 𝕜) :
    Matrix.l2OpNorm A = A.toEuclideanLin.singularValues 0 := by
  rw [l2OpNorm_eq_toEuclideanLin_opNorm,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- As `p → ∞`, the matrix Schatten `p`-quasinorm converges to `Matrix.l2OpNorm A`. -/
theorem tendsto_schattenNorm_atTop_l2OpNorm (A : Matrix m n 𝕜) :
    Filter.Tendsto (fun p : ℝ ↦ Matrix.schattenNorm p A) Filter.atTop
      (nhds (Matrix.l2OpNorm A)) := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_scoped_l2_opNorm]
  exact Matrix.tendsto_schattenNorm_atTop A

end L2OpNormBridges

/-! ### Section 2: Schatten-2 / Frobenius and Schatten-1 / Nuclear Bridges -/

section SchattenFrobeniusNuclearBridges

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The Schatten-2 norm of a matrix equals the square root of `re Tr(Aᴴ * A)`. -/
theorem schattenNorm_two_eq_frobenius (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 2 A = √(RCLike.re (Aᴴ * A).trace) := by
  rw [← Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 A),
    Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]

/-- The Schatten-2 norm of a matrix coincides with `TauCeti.UnitarilyInvariantSeminorm.frobenius`
applied to `A.toEuclideanLin`. -/
theorem schattenNorm_two_eq_tauCeti_frobenius (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 2 A =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        A.toEuclideanLin := by
  have h := Matrix.schattenNorm_eq_tauCeti_schatten (p := (2 : ℝ≥0∞)) (by norm_num) A
  simpa [TauCeti.UnitarilyInvariantSeminorm.schatten_two] using h

/-- The squared Schatten-2 norm of `A` equals the sum of squared entry norms
`∑ i, ∑ j, ‖A i j‖²`. -/
theorem schattenNorm_two_sq_eq_sum_norm_sq (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 2 A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← map_pow, RCLike.ofReal_re]

open scoped Matrix.Norms.Frobenius in
/-- The Schatten-2 norm coincides with the scoped `Matrix.Norms.Frobenius` norm `‖A‖`. -/
theorem schattenNorm_two_eq_scoped_frobenius_norm (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 2 A = ‖A‖ := by
  refine (sq_eq_sq₀ (Matrix.schattenNorm_nonneg 2 A) (norm_nonneg A)).mp ?_
  rw [schattenNorm_two_sq_eq_sum_norm_sq, Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

open scoped Matrix.Norms.Frobenius in
/-- The scoped `Matrix.Norms.Frobenius` norm `‖A‖` coincides with
`TauCeti.UnitarilyInvariantSeminorm.frobenius` applied to `A.toEuclideanLin`. -/
theorem scoped_frobenius_norm_eq_tauCeti_frobenius (A : Matrix m n 𝕜) :
    ‖A‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        A.toEuclideanLin := by
  rw [← schattenNorm_two_eq_scoped_frobenius_norm, schattenNorm_two_eq_tauCeti_frobenius]

/-- The Schatten-1 norm coincides with `TauCeti.UnitarilyInvariantSeminorm.nuclear` applied to
`A.toEuclideanLin`. -/
theorem schattenNorm_one_eq_nuclear (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 1 A =
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        A.toEuclideanLin := by
  have h := Matrix.schattenNorm_eq_tauCeti_schatten (p := (1 : ℝ≥0∞)) (by norm_num) A
  simpa [TauCeti.UnitarilyInvariantSeminorm.schatten_one] using h

/-- For a square matrix `A : Matrix n n 𝕜`, the Schatten-1 norm equals `re Tr(|A|)`. -/
theorem schattenNorm_one_eq_re_trace_abs (A : Matrix n n 𝕜) :
    Matrix.schattenNorm 1 A = RCLike.re (CFC.abs A).trace := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 A, CFC.rpow_one (CFC.abs A) (CFC.abs_nonneg A),
    div_one, Real.rpow_one]

/-- For a positive semidefinite matrix `A : Matrix n n 𝕜`, the Schatten-1 norm equals
`re Tr(A)`. -/
theorem schattenNorm_one_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    Matrix.schattenNorm 1 A = RCLike.re A.trace := by
  rw [schattenNorm_one_eq_re_trace_abs, Matrix.abs_of_posSemidef hA]

end SchattenFrobeniusNuclearBridges

/-! ### Section 3: General Schatten `p ≥ 1` Bridges to `TauCeti.UnitarilyInvariantSeminorm` -/

section GeneralSchattenBridge

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Bridge between `Matrix.schattenNorm p.toReal` and `TauCeti.UnitarilyInvariantSeminorm.schatten`
for any finite exponent `1 ≤ p < ∞`. -/
theorem schattenNorm_eq_unitarilyInvariant_bridge {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : Matrix m n 𝕜) :
    Matrix.schattenNorm p.toReal A =
      TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) p
        A.toEuclideanLin :=
  Matrix.schattenNorm_eq_tauCeti_schatten hp A

/-- Real-exponent bridge between `Matrix.schattenNorm p` and
`TauCeti.UnitarilyInvariantSeminorm.schatten` at `ENNReal.ofReal p` for every `1 ≤ p`. -/
theorem schattenNorm_ofReal_eq_unitarilyInvariant {p : ℝ} (hp : 1 ≤ p) (A : Matrix m n 𝕜) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    Matrix.schattenNorm p A =
      TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (ENNReal.ofReal p) A.toEuclideanLin := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  simpa only [htoReal] using
    schattenNorm_eq_unitarilyInvariant_bridge (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top A

end GeneralSchattenBridge

/-! ### Section 4: Unitary Invariance and Ideal / Submultiplicativity Inequalities -/

section UnitaryInvarianceAndIdeals

variable {𝕜 l m n : Type*} [RCLike 𝕜]

/-- Two-sided unitary invariance of `Matrix.schattenNorm` for every real exponent `p`. -/
theorem schattenNorm_unitary_mul_unitary [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : ℝ) (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) (V : Matrix.unitaryGroup n 𝕜) :
    Matrix.schattenNorm p ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) =
      Matrix.schattenNorm p A := by
  rw [Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul]

/-- Left operator-ideal inequality for Schatten quasinorms: for every `p > 0`,
`‖A * B‖_p ≤ ‖A‖_op * ‖B‖_p`. -/
theorem schattenNorm_mul_le_l2OpNorm_mul_schattenNorm [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    Matrix.schattenNorm p (A * B) ≤ Matrix.l2OpNorm A * Matrix.schattenNorm p B := by
  have hbound : ∀ y : EuclideanSpace 𝕜 m, ‖A.toEuclideanLin y‖ ≤ Matrix.l2OpNorm A * ‖y‖ := by
    intro y
    rw [l2OpNorm_eq_toEuclideanLin_opNorm]
    exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm y
  have hsing : ∀ i : ℕ,
      (A * B).toEuclideanLin.singularValues i ≤
        Matrix.l2OpNorm A * B.toEuclideanLin.singularValues i := by
    intro i
    rw [Matrix.toLpLin_mul_same (p := 2) A B]
    exact LinearMap.singularValues_comp_le A.toEuclideanLin B.toEuclideanLin hbound i
  have hsum_nonneg : 0 ≤ ∑ i : Fin (Fintype.card n), (B.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (B.toEuclideanLin.singularValues_nonneg i) p
  have hsum_le :
      ∑ i : Fin (Fintype.card n), ((A * B).toEuclideanLin.singularValues i) ^ p ≤
        (Matrix.l2OpNorm A) ^ p *
          ∑ i : Fin (Fintype.card n), (B.toEuclideanLin.singularValues i) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Real.mul_rpow (Matrix.l2OpNorm_nonneg A) (B.toEuclideanLin.singularValues_nonneg i)]
    exact Real.rpow_le_rpow ((A * B).toEuclideanLin.singularValues_nonneg i) (hsing i) hp.le
  rw [Matrix.schattenNorm_def, Matrix.schattenNorm_def]
  calc
    (∑ i : Fin (Fintype.card n), ((A * B).toEuclideanLin.singularValues i) ^ p) ^ (1 / p)
        ≤ ((Matrix.l2OpNorm A) ^ p *
            ∑ i : Fin (Fintype.card n), (B.toEuclideanLin.singularValues i) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦
              Real.rpow_nonneg ((A * B).toEuclideanLin.singularValues_nonneg i) p)
            hsum_le (one_div_nonneg.mpr hp.le)
    _ = ((Matrix.l2OpNorm A) ^ p) ^ (1 / p) *
          (∑ i : Fin (Fintype.card n), (B.toEuclideanLin.singularValues i) ^ p) ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg (Matrix.l2OpNorm_nonneg A) p) hsum_nonneg
    _ = Matrix.l2OpNorm A *
          (∑ i : Fin (Fintype.card n), (B.toEuclideanLin.singularValues i) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (Matrix.l2OpNorm_nonneg A), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Right operator-ideal inequality for Schatten quasinorms: for every `p > 0`,
`‖A * B‖_p ≤ ‖A‖_p * ‖B‖_op`. -/
theorem schattenNorm_mul_le_schattenNorm_mul_l2OpNorm [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    Matrix.schattenNorm p (A * B) ≤ Matrix.schattenNorm p A * Matrix.l2OpNorm B := by
  classical
  calc
    Matrix.schattenNorm p (A * B)
        = Matrix.schattenNorm p (A * B)ᴴ := (Matrix.schattenNorm_conjTranspose hp (A * B)).symm
    _ = Matrix.schattenNorm p (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ Matrix.l2OpNorm Bᴴ * Matrix.schattenNorm p Aᴴ :=
          schattenNorm_mul_le_l2OpNorm_mul_schattenNorm hp Bᴴ Aᴴ
    _ = Matrix.l2OpNorm B * Matrix.schattenNorm p A := by
          rw [Matrix.l2OpNorm_conjTranspose, Matrix.schattenNorm_conjTranspose hp]
    _ = Matrix.schattenNorm p A * Matrix.l2OpNorm B := mul_comm _ _

/-- Submultiplicativity of Schatten quasinorms: for every `p > 0`,
`‖A * B‖_p ≤ ‖A‖_p * ‖B‖_p`. -/
theorem schattenNorm_mul_le_mul_schattenNorm [Fintype l] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    Matrix.schattenNorm p (A * B) ≤ Matrix.schattenNorm p A * Matrix.schattenNorm p B := by
  have hle : Matrix.l2OpNorm A ≤ Matrix.schattenNorm p A := by
    open scoped Matrix.Norms.L2Operator in
    rw [l2OpNorm_eq_scoped_l2_opNorm]
    exact Matrix.l2_opNorm_le_schattenNorm hp A
  exact (schattenNorm_mul_le_l2OpNorm_mul_schattenNorm hp A B).trans
    (mul_le_mul_of_nonneg_right hle (Matrix.schattenNorm_nonneg p B))

end UnitaryInvarianceAndIdeals

/-! ### Section 5: Matrix Hölder Duality -/

section MatrixHolderDuality

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma trace_conjTranspose_mul_eq_sum_inner_rightSingularBasis
    (A B : Matrix m n 𝕜) :
    (Aᴴ * B).trace =
      ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        ⟪A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis i),
          B.toEuclideanLin (A.toEuclideanLin.rightSingularBasis i)⟫_𝕜 := by
  classical
  set e := A.toEuclideanLin.rightSingularBasis
  have htr :
      (Aᴴ * B).trace =
        LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n)
          (LinearMap.adjoint A.toEuclideanLin ∘ₗ B.toEuclideanLin) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      show Matrix.toEuclideanLin Aᴴ ∘ₗ Matrix.toEuclideanLin B = Matrix.toEuclideanLin (Aᴴ * B) from
        (Matrix.toLpLin_mul_same (p := 2) Aᴴ B).symm,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq (Aᴴ * B) (EuclideanSpace.basisFun n 𝕜).toBasis).symm
  rw [htr, LinearMap.trace_eq_matrix_trace 𝕜 e.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

/-- Trace duality between the Schatten-1 (nuclear) norm and the Euclidean operator norm:
`‖Tr(Aᴴ * B)‖ ≤ ‖A‖₁ * ‖B‖_op`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm_one_mul_l2OpNorm (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ Matrix.schattenNorm 1 A * Matrix.l2OpNorm B := by
  set T := A.toEuclideanLin
  set S := B.toEuclideanLin
  set e := T.rightSingularBasis
  rw [trace_conjTranspose_mul_eq_sum_inner_rightSingularBasis A B]
  calc
    ‖∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), ⟪T (e i), S (e i)⟫_𝕜‖
        ≤ ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), ‖⟪T (e i), S (e i)⟫_𝕜‖ :=
          norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), ‖T (e i)‖ * ‖S (e i)‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _
    _ ≤ ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
          T.singularValues i * Matrix.l2OpNorm B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [LinearMap.norm_apply_rightSingularBasis]
          have hS : ‖S (e i)‖ ≤ Matrix.l2OpNorm B := by
            rw [l2OpNorm_eq_toEuclideanLin_opNorm]
            have hle := S.toContinuousLinearMap.le_opNorm (e i)
            simpa [e.orthonormal.1 i] using hle
          exact mul_le_mul_of_nonneg_left hS (T.singularValues_nonneg i)
    _ = (∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), T.singularValues i) *
          Matrix.l2OpNorm B := (Finset.sum_mul _ _ _).symm
    _ = Matrix.schattenNorm 1 A * Matrix.l2OpNorm B := by
          rw [Matrix.schattenNorm_one]
          congr 1
          exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp [T]

/-- Symmetric trace duality between the Euclidean operator norm and the Schatten-1 norm:
`‖Tr(Aᴴ * B)‖ ≤ ‖A‖_op * ‖B‖₁`. -/
theorem norm_trace_conjTranspose_mul_le_l2OpNorm_mul_schattenNorm_one (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ Matrix.l2OpNorm A * Matrix.schattenNorm 1 B := by
  have htr : ‖(Aᴴ * B).trace‖ = ‖(Bᴴ * A).trace‖ := by
    have hstar : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [← hstar, norm_star]
  rw [htr, mul_comm]
  exact norm_trace_conjTranspose_mul_le_schattenNorm_one_mul_l2OpNorm B A

/-- General Matrix Hölder duality for conjugate exponents `p.HolderConjugate q` (`1 < p`, `1 < q`,
`1/p + 1/q = 1`): `‖Tr(Aᴴ * B)‖ ≤ ‖A‖_p * ‖B‖_q`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ Matrix.schattenNorm p A * Matrix.schattenNorm q B := by
  set d := Module.finrank 𝕜 (EuclideanSpace 𝕜 n)
  set T := A.toEuclideanLin
  set S := B.toEuclideanLin
  set e := T.rightSingularBasis
  set f := S.rightSingularBasis
  set u := T.leftSingularVector
  set w := S.leftSingularVector
  let P : Fin d → Fin d → ℝ := fun i j ↦ (‖⟪f j, e i⟫_𝕜‖ ^ 2 + ‖⟪u i, w j⟫_𝕜‖ ^ 2) / 2
  have hP_nonneg (i j : Fin d) : 0 ≤ P i j := by
    dsimp [P]; positivity
  have hP_row (i : Fin d) : ∑ j : Fin d, P i j ≤ 1 := by
    have h1 : ∑ j : Fin d, ‖⟪f j, e i⟫_𝕜‖ ^ 2 = 1 := by
      have hparseval := f.sum_sq_norm_inner_right (e i)
      simpa [e.orthonormal.1 i] using hparseval
    have h2 : ∑ j : Fin d, ‖⟪u i, w j⟫_𝕜‖ ^ 2 ≤ 1 := by
      have hcomm : ∑ j : Fin d, ‖⟪u i, w j⟫_𝕜‖ ^ 2 = ∑ j : Fin d, ‖⟪w j, u i⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← inner_conj_symm, RCLike.norm_conj]
      rw [hcomm]
      calc
        ∑ j : Fin d, ‖⟪w j, u i⟫_𝕜‖ ^ 2 ≤ ‖u i‖ ^ 2 :=
          S.sum_norm_inner_leftSingularVector_sq_le (u i)
        _ ≤ 1 ^ 2 := by
          nlinarith [T.norm_leftSingularVector_le_one i, norm_nonneg (u i)]
        _ = 1 := one_pow 2
    calc
      ∑ j : Fin d, P i j
          = ((∑ j : Fin d, ‖⟪f j, e i⟫_𝕜‖ ^ 2) + ∑ j : Fin d, ‖⟪u i, w j⟫_𝕜‖ ^ 2) / 2 := by
            simp only [P, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 + 1) / 2 := by linarith
      _ = 1 := by norm_num
  have hP_col (j : Fin d) : ∑ i : Fin d, P i j ≤ 1 := by
    have h1 : ∑ i : Fin d, ‖⟪f j, e i⟫_𝕜‖ ^ 2 = 1 := by
      have hcomm : ∑ i : Fin d, ‖⟪f j, e i⟫_𝕜‖ ^ 2 = ∑ i : Fin d, ‖⟪e i, f j⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_conj_symm, RCLike.norm_conj]
      rw [hcomm]
      have hparseval := e.sum_sq_norm_inner_right (f j)
      simpa [f.orthonormal.1 j] using hparseval
    have h2 : ∑ i : Fin d, ‖⟪u i, w j⟫_𝕜‖ ^ 2 ≤ 1 := by
      calc
        ∑ i : Fin d, ‖⟪u i, w j⟫_𝕜‖ ^ 2 ≤ ‖w j‖ ^ 2 :=
          T.sum_norm_inner_leftSingularVector_sq_le (w j)
        _ ≤ 1 ^ 2 := by
          nlinarith [S.norm_leftSingularVector_le_one j, norm_nonneg (w j)]
        _ = 1 := one_pow 2
    calc
      ∑ i : Fin d, P i j
          = ((∑ i : Fin d, ‖⟪f j, e i⟫_𝕜‖ ^ 2) + ∑ i : Fin d, ‖⟪u i, w j⟫_𝕜‖ ^ 2) / 2 := by
            simp only [P, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 + 1) / 2 := by linarith
      _ = 1 := by norm_num
  have hinner_expand (i : Fin d) :
      ⟪T (e i), S (e i)⟫_𝕜 =
        ∑ j : Fin d,
          ((T.singularValues i : 𝕜) * (S.singularValues j : 𝕜)) *
            (⟪f j, e i⟫_𝕜 * ⟪u i, w j⟫_𝕜) := by
    rw [T.apply_rightSingularBasis i, S.apply_eq_sum_singularValues_smul (e i), inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_ofReal]
    ring
  have htrace_le :
      ‖(Aᴴ * B).trace‖ ≤
        ∑ x : Fin d × Fin d,
          ((P x.1 x.2) ^ (1 / p) * T.singularValues x.1) *
            ((P x.1 x.2) ^ (1 / q) * S.singularValues x.2) := by
    rw [trace_conjTranspose_mul_eq_sum_inner_rightSingularBasis A B]
    have hnorm_sum :
        ‖∑ i : Fin d, ⟪T (e i), S (e i)⟫_𝕜‖ ≤
          ∑ i : Fin d, ∑ j : Fin d,
            T.singularValues i * S.singularValues j * P i j := by
      calc
        ‖∑ i : Fin d, ⟪T (e i), S (e i)⟫_𝕜‖
            ≤ ∑ i : Fin d, ‖⟪T (e i), S (e i)⟫_𝕜‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d,
              ‖((T.singularValues i : 𝕜) * (S.singularValues j : 𝕜)) *
                (⟪f j, e i⟫_𝕜 * ⟪u i, w j⟫_𝕜)‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [hinner_expand i]
              exact norm_sum_le _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d,
              T.singularValues i * S.singularValues j * P i j := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
                abs_of_nonneg (T.singularValues_nonneg i),
                abs_of_nonneg (S.singularValues_nonneg j)]
              have hamgm : ‖⟪f j, e i⟫_𝕜‖ * ‖⟪u i, w j⟫_𝕜‖ ≤ P i j := by
                dsimp [P]
                nlinarith [sq_nonneg (‖⟪f j, e i⟫_𝕜‖ - ‖⟪u i, w j⟫_𝕜‖)]
              exact mul_le_mul_of_nonneg_left hamgm
                (mul_nonneg (T.singularValues_nonneg i) (S.singularValues_nonneg j))
    refine hnorm_sum.trans_eq ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hP_split : (P i j) ^ (1 / p) * (P i j) ^ (1 / q) = P i j := by
      rcases eq_or_lt_of_le (hP_nonneg i j) with h0 | hpos
      · rw [← h0, Real.zero_rpow (one_div_pos.mpr hpq.pos).ne', zero_mul]
      · rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    calc
      T.singularValues i * S.singularValues j * P i j
          = ((P i j) ^ (1 / p) * (P i j) ^ (1 / q)) *
              (T.singularValues i * S.singularValues j) := by rw [hP_split, mul_comm]
      _ = ((P i j) ^ (1 / p) * T.singularValues i) *
            ((P i j) ^ (1 / q) * S.singularValues j) := by ring
  let fa : Fin d × Fin d → ℝ := fun x ↦ (P x.1 x.2) ^ (1 / p) * T.singularValues x.1
  let fb : Fin d × Fin d → ℝ := fun x ↦ (P x.1 x.2) ^ (1 / q) * S.singularValues x.2
  have hholder := Real.inner_le_Lp_mul_Lq (s := Finset.univ) (f := fa) (g := fb) hpq
  have hfa_nonneg (x : Fin d × Fin d) : 0 ≤ fa x :=
    mul_nonneg (Real.rpow_nonneg (hP_nonneg x.1 x.2) _) (T.singularValues_nonneg x.1)
  have hfb_nonneg (x : Fin d × Fin d) : 0 ≤ fb x :=
    mul_nonneg (Real.rpow_nonneg (hP_nonneg x.1 x.2) _) (S.singularValues_nonneg x.2)
  have hsum_a :
      ∑ x : Fin d × Fin d, |fa x| ^ p ≤
        ∑ i : Fin (Fintype.card n), (T.singularValues i) ^ p := by
    calc
      ∑ x : Fin d × Fin d, |fa x| ^ p
          = ∑ i : Fin d, ∑ j : Fin d, P i j * (T.singularValues i) ^ p := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_of_nonneg (hfa_nonneg (i, j))]
            dsimp [fa]
            rw [Real.mul_rpow (Real.rpow_nonneg (hP_nonneg i j) _) (T.singularValues_nonneg i),
              ← Real.rpow_mul (hP_nonneg i j), one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
      _ = ∑ i : Fin d, (∑ j : Fin d, P i j) * (T.singularValues i) ^ p := by
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : Fin d, 1 * (T.singularValues i) ^ p := by
            refine Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hP_row i)
                (Real.rpow_nonneg (T.singularValues_nonneg i) p)
      _ = ∑ i : Fin (Fintype.card n), (T.singularValues i) ^ p := by
            simp only [one_mul]
            exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp
  have hsum_b :
      ∑ x : Fin d × Fin d, |fb x| ^ q ≤
        ∑ j : Fin (Fintype.card n), (S.singularValues j) ^ q := by
    calc
      ∑ x : Fin d × Fin d, |fb x| ^ q
          = ∑ i : Fin d, ∑ j : Fin d, P i j * (S.singularValues j) ^ q := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_of_nonneg (hfb_nonneg (i, j))]
            dsimp [fb]
            rw [Real.mul_rpow (Real.rpow_nonneg (hP_nonneg i j) _) (S.singularValues_nonneg j),
              ← Real.rpow_mul (hP_nonneg i j), one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
      _ = ∑ j : Fin d, (∑ i : Fin d, P i j) * (S.singularValues j) ^ q := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j : Fin d, 1 * (S.singularValues j) ^ q := by
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hP_col j)
                (Real.rpow_nonneg (S.singularValues_nonneg j) q)
      _ = ∑ j : Fin (Fintype.card n), (S.singularValues j) ^ q := by
            simp only [one_mul]
            exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun j ↦ by simp
  have hpow_a : (∑ x : Fin d × Fin d, |fa x| ^ p) ^ (1 / p) ≤ Matrix.schattenNorm p A := by
    rw [Matrix.schattenNorm_def]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsum_a (one_div_nonneg.mpr hpq.pos.le)
  have hpow_b : (∑ x : Fin d × Fin d, |fb x| ^ q) ^ (1 / q) ≤ Matrix.schattenNorm q B := by
    rw [Matrix.schattenNorm_def]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsum_b (one_div_nonneg.mpr hpq.symm.pos.le)
  calc
    ‖(Aᴴ * B).trace‖ ≤ ∑ x : Fin d × Fin d, fa x * fb x := htrace_le
    _ ≤ (∑ x : Fin d × Fin d, |fa x| ^ p) ^ (1 / p) *
          (∑ x : Fin d × Fin d, |fb x| ^ q) ^ (1 / q) := hholder
    _ ≤ Matrix.schattenNorm p A * Matrix.schattenNorm q B :=
          mul_le_mul hpow_a hpow_b
            (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
            (Matrix.schattenNorm_nonneg p A)

/-- Frobenius / Schatten-2 Cauchy–Schwarz trace inequality:
`‖Tr(Aᴴ * B)‖ ≤ ‖A‖₂ * ‖B‖₂`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm_two_mul (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ Matrix.schattenNorm 2 A * Matrix.schattenNorm 2 B :=
  norm_trace_conjTranspose_mul_le_schattenNorm_mul
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) A B

end MatrixHolderDuality

/-! ### Section 6: Sharp Rank-Comparison Bounds -/

section RankComparisonBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The `i`-th singular value of `A.toEuclideanLin` vanishes if and only if `A.rank ≤ i`. -/
theorem singularValues_toEuclideanLin_eq_zero_iff_rank_le (A : Matrix m n 𝕜) (i : ℕ) :
    A.toEuclideanLin.singularValues i = 0 ↔ A.rank ≤ i := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- Every singular value of `A.toEuclideanLin` at index `i ≥ A.rank` is zero. -/
theorem singularValues_toEuclideanLin_eq_zero_of_rank_le (A : Matrix m n 𝕜) {i : ℕ}
    (hi : A.rank ≤ i) : A.toEuclideanLin.singularValues i = 0 :=
  (singularValues_toEuclideanLin_eq_zero_iff_rank_le A i).mpr hi

private lemma sum_singularValues_eq_sum_fin_rank (A : Matrix m n 𝕜) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ i : Fin (Fintype.card n), f (A.toEuclideanLin.singularValues i) =
      ∑ k : Fin A.rank, f (A.toEuclideanLin.singularValues k) := by
  have hle : A.rank ≤ Fintype.card n := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace
  let s : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun i ↦ (i : ℕ) < A.rank
  have hsub : ∑ i : Fin (Fintype.card n), f (A.toEuclideanLin.singularValues i) =
      ∑ i ∈ s, f (A.toEuclideanLin.singularValues i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
    have hge : A.rank ≤ (i : ℕ) := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hi
    rw [singularValues_toEuclideanLin_eq_zero_of_rank_le A hge, hf]
  rw [hsub]
  symm
  refine Finset.sum_nbij
    (fun k : Fin A.rank ↦ (⟨k.1, lt_of_lt_of_le k.2 hle⟩ : Fin (Fintype.card n))) ?_ ?_ ?_ ?_
  · intro k _
    simp [s, k.2]
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hi
    exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩
  · intro k _
    rfl

/-- Sharp rank-dependent comparison between `Matrix.l2OpNorm` and `Matrix.schattenNorm p`:
for every `p > 0`, `‖A‖_op ≤ ‖A‖_p ≤ (rank A)^(1 / p) * ‖A‖_op`. -/
theorem l2OpNorm_le_schattenNorm_le_rank_rpow {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    Matrix.l2OpNorm A ≤ Matrix.schattenNorm p A ∧
      Matrix.schattenNorm p A ≤ (A.rank : ℝ) ^ (1 / p) * Matrix.l2OpNorm A := by
  refine ⟨?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [l2OpNorm_eq_scoped_l2_opNorm]
    exact Matrix.l2_opNorm_le_schattenNorm hp A
  · rw [Matrix.schattenNorm_def,
      sum_singularValues_eq_sum_fin_rank A (f := fun s ↦ s ^ p) (Real.zero_rpow hp.ne')]
    have hsum_le :
        ∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ p ≤
          (A.rank : ℝ) * (Matrix.l2OpNorm A) ^ p := by
      calc
        ∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ p
            ≤ ∑ _k : Fin A.rank, (Matrix.l2OpNorm A) ^ p := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [l2OpNorm_eq_singularValues_zero]
              exact Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg k)
                (A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)) hp.le
        _ = (A.rank : ℝ) * (Matrix.l2OpNorm A) ^ p := by simp
    calc
      (∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ p) ^ (1 / p)
          ≤ ((A.rank : ℝ) * (Matrix.l2OpNorm A) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun k _ ↦
                Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg k) p)
              hsum_le (one_div_nonneg.mpr hp.le)
      _ = (A.rank : ℝ) ^ (1 / p) * ((Matrix.l2OpNorm A) ^ p) ^ (1 / p) :=
            Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (Matrix.l2OpNorm_nonneg A) p)
      _ = (A.rank : ℝ) ^ (1 / p) * Matrix.l2OpNorm A := by
            rw [← Real.rpow_mul (Matrix.l2OpNorm_nonneg A), mul_one_div_cancel hp.ne',
              Real.rpow_one]

/-- Sharp rank-dependent comparison between two Schatten quasinorms:
for `0 < p ≤ q`, `‖A‖_q ≤ ‖A‖_p ≤ (rank A)^(1 / p - 1 / q) * ‖A‖_q`. -/
theorem schattenNorm_le_rank_rpow_sub_mul_schattenNorm {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (A : Matrix m n 𝕜) :
    Matrix.schattenNorm q A ≤ Matrix.schattenNorm p A ∧
      Matrix.schattenNorm p A ≤ (A.rank : ℝ) ^ (1 / p - 1 / q) * Matrix.schattenNorm q A := by
  refine ⟨Matrix.schattenNorm_anti_left hp hpq A, ?_⟩
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · have hq : 0 < q := hp.trans hlt
    rw [Matrix.schattenNorm_def, Matrix.schattenNorm_def,
      sum_singularValues_eq_sum_fin_rank A (f := fun s ↦ s ^ p) (Real.zero_rpow hp.ne'),
      sum_singularValues_eq_sum_fin_rank A (f := fun s ↦ s ^ q) (Real.zero_rpow hq.ne')]
    set r : ℝ := q / p
    have hr_gt_one : 1 < r := (one_lt_div hp).mpr hlt
    set s : ℝ := r / (r - 1)
    have hrs : r.HolderConjugate s := Real.holderConjugate_iff.mpr ⟨hr_gt_one, by
      have hr0 : r ≠ 0 := (zero_lt_one.trans hr_gt_one).ne'
      have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt_one.ne'
      simp only [s]; field_simp [hr0, hr1]; ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
      (f := fun k : Fin A.rank ↦ (A.toEuclideanLin.singularValues k) ^ p)
      (g := fun _ : Fin A.rank ↦ (1 : ℝ)) hrs
    have hsum_le :
        ∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ p ≤
          (∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ q) ^ (1 / r) *
            (A.rank : ℝ) ^ (1 / s) := by
      have h1 :
          ∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ p * (1 : ℝ) =
            ∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ p := by simp
      have h2 :
          ∑ k : Fin A.rank, |(A.toEuclideanLin.singularValues k) ^ p| ^ r =
            ∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ q := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_of_nonneg (Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg k) p),
          ← Real.rpow_mul (A.toEuclideanLin.singularValues_nonneg k)]
        simp only [r, mul_div_cancel₀ _ hp.ne']
      have h3 : ∑ _k : Fin A.rank, |(1 : ℝ)| ^ s = (A.rank : ℝ) := by simp
      simpa only [h1, h2, h3] using hholder
    have hr_exp : (1 / r) * (1 / p) = 1 / q := by
      simp only [r]; field_simp [hp.ne', hq.ne']
    have hs_exp : (1 / s) * (1 / p) = 1 / p - 1 / q := by
      have hinv : 1 / s = 1 - 1 / r := by
        simpa only [one_div] using eq_sub_of_add_eq' hrs.inv_add_inv_eq_one
      rw [hinv]; simp only [r]; field_simp [hp.ne', hq.ne']
    have hq_nonneg : 0 ≤ ∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ q :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg k) q
    calc
      (∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ p) ^ (1 / p)
          ≤ ((∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ q) ^ (1 / r) *
              (A.rank : ℝ) ^ (1 / s)) ^ (1 / p) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun k _ ↦
                Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg k) p)
              hsum_le (one_div_nonneg.mpr hp.le)
      _ = ((∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ q) ^ (1 / r)) ^ (1 / p) *
            ((A.rank : ℝ) ^ (1 / s)) ^ (1 / p) :=
            Real.mul_rpow (Real.rpow_nonneg hq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (A.rank : ℝ) ^ (1 / p - 1 / q) *
            (∑ k : Fin A.rank, (A.toEuclideanLin.singularValues k) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hq_nonneg, ← Real.rpow_mul (Nat.cast_nonneg _), hr_exp, hs_exp,
              mul_comm]

end RankComparisonBounds

/-! ### Section 7: Non-Degenerate Sharpness Witnesses -/

section SharpnessWitnesses

/-- Rank-1 sharpness witness on `Fin 2`: the nilpotent shift `Matrix.single 0 1 1` has rank `1`,
`l2OpNorm = 1`, and `schattenNorm p = 1` for every `p > 0`, achieving equality in both bounds of
`l2OpNorm_le_schattenNorm_le_rank_rpow`. -/
theorem rank_one_shift_sharpness_witness {p : ℝ} (hp : 0 < p) :
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    N.rank = 1 ∧ Matrix.l2OpNorm N = 1 ∧ Matrix.schattenNorm p N = 1 := by
  intro N
  have hrank : N.rank = 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hrange : LinearMap.range N.toEuclideanLin =
        Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        have hvec : N.toEuclideanLin x = x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
          ext i
          fin_cases i
          · change (N *ᵥ x.ofLp) 0 = _
            simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, EuclideanSpace.single]
          · change (N *ᵥ x.ofLp) 1 = _
            simp [N, Matrix.mulVec, dotProduct, EuclideanSpace.single]
        rw [hvec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℂ), ?_⟩
        ext i
        fin_cases i
        · change (N *ᵥ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp) 0 = _
          simp [N, Matrix.mulVec, dotProduct, EuclideanSpace.single]
        · change (N *ᵥ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp) 1 = _
          simp [N, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    rw [hrange, finrank_span_singleton]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hzero
    simp [EuclideanSpace.single] at h0
  have hop : Matrix.l2OpNorm N = 1 := by
    simp [N]
  have hsch : Matrix.schattenNorm p N = 1 := Matrix.schattenNorm_single_zero_one_fin_two hp
  exact ⟨hrank, hop, hsch⟩

/-- Full-rank sharpness witness on `Fin 2`: the identity matrix `(1 : Matrix (Fin 2) (Fin 2) ℂ)`
has rank `2`, `l2OpNorm = 1`, and `schattenNorm p = 2 ^ (1 / p)` for every `p : ℝ`, achieving
equality in the upper rank bound `(rank A)^(1 / p) * ‖A‖_op` and the reverse Schatten bound
`(rank A)^(1 / p - 1 / q) * ‖A‖_q` for `p > 0`. -/
theorem identity_fin_two_sharpness_witness (p : ℝ) :
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    I₂.rank = 2 ∧ Matrix.l2OpNorm I₂ = 1 ∧ Matrix.schattenNorm p I₂ = (2 : ℝ) ^ (1 / p) := by
  intro I₂
  have hrank : I₂.rank = 2 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hrange : LinearMap.range I₂.toEuclideanLin = ⊤ := by
      have hid : I₂.toEuclideanLin = LinearMap.id := by
        ext x i
        change (I₂ *ᵥ x.ofLp) i = x i
        simp [I₂]
      rw [hid, LinearMap.range_id]
    rw [hrange, finrank_top, finrank_euclideanSpace_fin]
  have hop : Matrix.l2OpNorm I₂ = 1 := by
    simp [I₂]
  have hsch : Matrix.schattenNorm p I₂ = (2 : ℝ) ^ (1 / p) := Matrix.schattenNorm_one_fin_two p
  exact ⟨hrank, hop, hsch⟩

private lemma schattenNorm_diagonal_antitone_fin_two (p : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    Matrix.schattenNorm p (Matrix.diagonal ![Complex.ofReal a, Complex.ofReal b]) =
      (a ^ p + b ^ p) ^ (1 / p) := by
  let d : Fin 2 → ℂ := ![Complex.ofReal a, Complex.ofReal b]
  have hd_norm : ∀ k : Fin 2, ‖d k‖ = ![a, b] k := by
    intro k
    fin_cases k <;> simp [d, abs_of_nonneg ha, abs_of_nonneg hb]
  have hanti : Antitone fun k : Fin 2 ↦ ‖d k‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hsing (k : Fin 2) :
      (Matrix.diagonal d).toEuclideanLin.singularValues k = ![a, b] k := by
    have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℂ) d
      (Equiv.refl (Fin 2)) hanti k
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h
    simpa [hd_norm] using h
  rw [Matrix.schattenNorm_def]
  congr 1
  calc
    ∑ i : Fin (Fintype.card (Fin 2)),
        ((Matrix.diagonal d).toEuclideanLin.singularValues i) ^ p
        = ∑ k : Fin 2, ((Matrix.diagonal d).toEuclideanLin.singularValues k) ^ p :=
          Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _ _ fun _ ↦ rfl
    _ = a ^ p + b ^ p := by simp [Fin.sum_univ_two, hsing]

/-- Non-degenerate Matrix Hölder equality witness on `Fin 2`: for every pair of conjugate exponents
`p.HolderConjugate q`, the distinct-eigenvalue diagonal matrices
`A = diag(2^(1/p), 1)` and `B = diag(2^(1/q), 1)` achieve exact equality
`‖Tr(Aᴴ * B)‖ = 3 = ‖A‖_p * ‖B‖_q` in `norm_trace_conjTranspose_mul_le_schattenNorm_mul`. -/
theorem holder_duality_sharpness_witness_fin_two {p q : ℝ} (hpq : p.HolderConjugate q) :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![Complex.ofReal ((2 : ℝ) ^ (1 / p)), (1 : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![Complex.ofReal ((2 : ℝ) ^ (1 / q)), (1 : ℂ)]
    ‖(Aᴴ * B).trace‖ = 3 ∧
      Matrix.schattenNorm p A = (3 : ℝ) ^ (1 / p) ∧
      Matrix.schattenNorm q B = (3 : ℝ) ^ (1 / q) ∧
      ‖(Aᴴ * B).trace‖ = Matrix.schattenNorm p A * Matrix.schattenNorm q B := by
  intro A B
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have h2p_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p) :=
    Real.one_le_rpow (by norm_num) (one_div_nonneg.mpr hp.le)
  have h2q_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / q) :=
    Real.one_le_rpow (by norm_num) (one_div_nonneg.mpr hq.le)
  have h2_mul : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / q) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), one_div, one_div,
      hpq.inv_add_inv_eq_one, Real.rpow_one]
  have htr : ‖(Aᴴ * B).trace‖ = 3 := by
    have htrace : (Aᴴ * B).trace = (3 : ℂ) := by
      simp only [A, B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
      norm_num
      have hcast : Complex.ofReal ((2 : ℝ) ^ (1 / p)) * Complex.ofReal ((2 : ℝ) ^ (1 / q)) =
          (2 : ℂ) := by
        rw [← Complex.ofReal_mul, h2_mul]
        norm_num
      simp only [one_div] at hcast
      linear_combination hcast
    rw [htrace]
    norm_num
  have hA : Matrix.schattenNorm p A = (3 : ℝ) ^ (1 / p) := by
    have h := schattenNorm_diagonal_antitone_fin_two p (by positivity) zero_le_one h2p_ge
    have hpow : ((2 : ℝ) ^ (1 / p)) ^ p = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hpow, Real.one_rpow, show (2 : ℝ) + 1 = 3 by norm_num] at h
    simpa only [A, Complex.ofReal_one] using h
  have hB : Matrix.schattenNorm q B = (3 : ℝ) ^ (1 / q) := by
    have h := schattenNorm_diagonal_antitone_fin_two q (by positivity) zero_le_one h2q_ge
    have hpow : ((2 : ℝ) ^ (1 / q)) ^ q = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hq.ne', Real.rpow_one]
    rw [hpow, Real.one_rpow, show (2 : ℝ) + 1 = 3 by norm_num] at h
    simpa only [B, Complex.ofReal_one] using h
  have heq : ‖(Aᴴ * B).trace‖ = Matrix.schattenNorm p A * Matrix.schattenNorm q B := by
    rw [htr, hA, hB, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), one_div, one_div,
      hpq.inv_add_inv_eq_one, Real.rpow_one]
  exact ⟨htr, hA, hB, heq⟩

/-- Non-degenerate `(1, ∞)` nuclear–operator duality equality witness on `Fin 2`:
`A = diag(2, 1)` and `B = 1` achieve `‖Tr(Aᴴ * B)‖ = 3 = ‖A‖₁ * ‖B‖_op`. -/
theorem nuclear_opNorm_duality_sharpness_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (1 : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    ‖(Aᴴ * B).trace‖ = 3 ∧
      Matrix.schattenNorm 1 A = 3 ∧
      Matrix.l2OpNorm B = 1 ∧
      ‖(Aᴴ * B).trace‖ = Matrix.schattenNorm 1 A * Matrix.l2OpNorm B := by
  intro A B
  have htr : ‖(Aᴴ * B).trace‖ = 3 := by
    have htrace : (Aᴴ * B).trace = (3 : ℂ) := by
      simp only [A, B, mul_one, Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.diagonal_apply]
      norm_num
    rw [htrace]
    norm_num
  have hA : Matrix.schattenNorm 1 A = 3 := by
    have h := schattenNorm_diagonal_antitone_fin_two 1 (a := 2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [A, show (2 : ℝ) + 1 = 3 by norm_num] using h
  have hB : Matrix.l2OpNorm B = 1 := by simp [B]
  exact ⟨htr, hA, hB, by rw [htr, hA, hB, mul_one]⟩

end SharpnessWitnesses

end Matrix.NormInterop
