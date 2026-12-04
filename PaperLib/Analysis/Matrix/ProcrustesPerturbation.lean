/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.Analysis.Matrix.SparsityNorm
import PaperLib.Statistics.HighDimensional.BasisPursuit

/-!
# Orthogonal Procrustes Alignment and Subspace Perturbation

Universal $\sin \Theta$ subspace distance, Kronecker stability, $(2, \infty)$ projection
perturbation bounds, canonical orthogonal polar alignment `Matrix.orthPolarAlign`, and
Cai--Zhang / Chen--Chi--Fan--Ma orthogonal Procrustes perturbation inequalities for finite real
matrices inside `namespace Matrix`.

## Main declarations

* `Matrix.sinThetaDist`, `Matrix.sinThetaDist_eq_spectralNorm_proj_sub`,
  `Matrix.sinThetaDist_comm`, `Matrix.sinThetaDist_triangle`, `Matrix.sinThetaDist_eq_zero_iff`,
  `Matrix.sinThetaDist_mul_orthogonal_left`, `Matrix.sinThetaDist_mul_orthogonal_right`,
  `Matrix.sinThetaDist_orthogonal_mul`: universal $\sin \Theta$ subspace distance
  $\|(I - U U^\top) V\|_{2 \to 2}$ and its equivalence with $\|U U^\top - V V^\top\|_{2 \to 2}$
  on orthonormal-column matrices, metric properties, and orthogonal invariances.
* `Matrix.spectralNorm_kronecker`, `Matrix.spectralNorm_kronecker_sub_kronecker_le`,
  `Matrix.sinThetaDist_kronecker_le`: spectral Kronecker multiplicativity, Kronecker perturbation,
  and $\sin \Theta$ Kronecker stability.
* `Matrix.maxRowEuclideanNorm_add_le`, `Matrix.maxRowEuclideanNorm_sub_le`,
  `Matrix.maxRowEuclideanNorm_mul_of_transpose_mul_self`,
  `Matrix.maxRowEuclideanNorm_proj_sub_le`:
  row-wise Euclidean norm algebra and $(2, \infty)$ projector perturbation bound.
* `Matrix.orthPolarAlign`, `Matrix.orthPolarAlign_orthogonal`,
  `Matrix.orthPolarAlign_mem_traceMaximizerSet`, `Matrix.isMin_frobenius_mul_orthPolarAlign_sub`:
  canonical orthogonal Procrustes polar alignment minimizing $\|U Q - V\|_{\mathrm{F}}$ over
  orthogonal $Q$.
* `Matrix.spectralNorm_orthPolarAlign_sub_transpose_mul_le`,
  `Matrix.spectralNorm_mul_orthPolarAlign_sub_le`,
  `Matrix.maxRowEuclideanNorm_mul_orthPolarAlign_sub_transpose_mul_le`,
  `Matrix.maxRowEuclideanNorm_proj_sub_le_orthPolarAlign`,
  `Matrix.frobenius_mul_orthPolarAlign_sub_le`,
  `Matrix.frobenius_mul_orthPolarAlign_sub_le_grassmannChordalDist`: Cai--Zhang (2018)
  Proposition 1, Chen--Chi--Fan--Ma Lemma 4.6.3 spectral and $(2, \infty)$ alignment bounds, and
  Frobenius / Grassmann chordal alignment inequalities.
* `Matrix.sinThetaDist_orthPolarAlign_fin_two_witness`,
  `Matrix.sinThetaDist_orthPolarAlign_sharp_fin_three_witness`,
  `Matrix.sinThetaDist_kronecker_strict_fin_two_witness`: explicit finite-dimensional non-vacuity
  and exact sharpness witnesses.
-/

public section

open scoped InnerProductSpace Kronecker

namespace Matrix

/-! ### Private Euclidean Helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin_eq {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma transpose_transpose_mul_self {r : Type*} [Fintype r] [DecidableEq r]
    {Q : Matrix r r ℝ} (hQ : Qᵀ * Q = 1) : (Qᵀ)ᵀ * Qᵀ = 1 := by
  simpa only [transpose_transpose] using mul_eq_one_comm.mp hQ

private lemma spectralNorm_mul_orthogonal {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (A : Matrix m r ℝ) {Q : Matrix r r ℝ} (hQ : Qᵀ * Q = 1) :
    spectralNorm (A * Q) = spectralNorm A := by
  have hQT : (Qᵀ).IsOrthonormalCols := isOrthonormalCols_iff.mpr (transpose_transpose_mul_self hQ)
  simpa only [transpose_transpose] using hQT.spectralNorm_mul_transpose_right A

private lemma spectralNorm_orthogonal_mul {m r : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {Q : Matrix m m ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix m r ℝ) :
    spectralNorm (Q * A) = spectralNorm A :=
  (isOrthonormalCols_iff.mpr hQ).spectralNorm_mul_left A

open scoped Matrix.Norms.L2Operator in
private lemma abs_diagonal_apply_le_spectralNorm {r : Type*} [Fintype r] [DecidableEq r]
    (d : r → ℝ) (i : r) : |d i| ≤ spectralNorm (diagonal d) := by
  rw [spectralNorm_eq_l2OpNorm, l2_opNorm_diagonal]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i

open scoped Matrix.Norms.L2Operator in
private lemma spectralNorm_diagonal_const_of_nonempty {ι : Type*} [Nonempty ι]
    [Fintype ι] [DecidableEq ι] (c : ℝ) :
    spectralNorm (diagonal fun _ : ι ↦ c) = |c| := by
  refine le_antisymm ?_ (abs_diagonal_apply_le_spectralNorm (fun _ ↦ c) (Classical.arbitrary ι))
  rw [spectralNorm_eq_l2OpNorm, l2_opNorm_diagonal, Pi.norm_def, ← Real.norm_eq_abs, ← coe_nnNorm,
    NNReal.coe_le_coe]
  exact Finset.sup_le fun _ _ ↦ le_rfl

private lemma svd_singularValues_le_one {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U V : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    {A B : Matrix r r ℝ} {σ : r → ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hC : Vᵀ * U = A * diagonal σ * Bᵀ) (i : r) : σ i ≤ 1 := by
  classical
  have hVU_le : spectralNorm (Vᵀ * U) ≤ 1 := (spectralNorm_mul_le _ _).trans <| by
    rw [spectralNorm_transpose]
    exact (mul_le_mul hV.spectralNorm_le_one hU.spectralNorm_le_one
      (spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hdiag_eq : diagonal σ = Aᵀ * (Vᵀ * U) * B := by
    rw [hC]; simp only [Matrix.mul_assoc]
    rw [hB, Matrix.mul_one, ← Matrix.mul_assoc Aᵀ A, hA, Matrix.one_mul]
  have hdiag_le : spectralNorm (diagonal σ) ≤ 1 := by
    rwa [hdiag_eq, spectralNorm_mul_orthogonal _ hB,
      spectralNorm_orthogonal_mul (transpose_transpose_mul_self hA)]
  exact (le_abs_self _).trans ((abs_diagonal_apply_le_spectralNorm σ i).trans hdiag_le)

private lemma one_sub_svd_mul_transpose {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hAAt : A * Aᵀ = 1) (hB : Bᵀ * B = 1) (σ : r → ℝ) :
    1 - (A * diagonal σ * Bᵀ) * (A * diagonal σ * Bᵀ)ᵀ =
      A * diagonal (fun i ↦ 1 - σ i ^ 2) * Aᵀ := by
  calc 1 - (A * diagonal σ * Bᵀ) * (A * diagonal σ * Bᵀ)ᵀ
      = A * Aᵀ - A * (diagonal σ * (Bᵀ * B) * diagonal σ) * Aᵀ := by
        rw [hAAt, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
        simp only [Matrix.mul_assoc]
    _ = A * (1 - diagonal σ * diagonal σ) * Aᵀ := by
        rw [hB, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = A * diagonal (fun i ↦ 1 - σ i ^ 2) * Aᵀ := by
        congr 2
        rw [diagonal_mul_diagonal, ← diagonal_one, ← diagonal_sub]
        congr 1; ext i; simp [sq]

private lemma maxRowEuclideanNorm_neg_le {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A : Matrix m n α) :
    (-A).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm := by
  refine (maxRowEuclideanNorm_le_iff _ A.maxRowEuclideanNorm_nonneg).mpr fun i ↦ ?_
  have hsum : ∑ j : n, ‖(-A) i j‖ ^ 2 = ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum]
  exact A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i

private lemma sum_filter_eq_sum_subtype {r : Type*} [Fintype r] {p : r → Prop} [DecidablePred p]
    (f : r → ℝ) : ∑ a ∈ Finset.univ.filter p, f a = ∑ a : {x : r // p x}, f a.1 :=
  Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f

private lemma one_sub_mul_transpose_mul_self_mul {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (V : Matrix m r ℝ) :
    ((1 - U * Uᵀ) * V)ᵀ * ((1 - U * Uᵀ) * V) = Vᵀ * V - (Vᵀ * U) * (Vᵀ * U)ᵀ := by
  have hUUt_sq : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, isOrthonormalCols_iff.mp hU,
      Matrix.one_mul]
  have hidem : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      hUUt_sq, sub_self, sub_zero]
  have hsymm : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  calc ((1 - U * Uᵀ) * V)ᵀ * ((1 - U * Uᵀ) * V)
      = Vᵀ * ((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) * V := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Vᵀ * (1 - U * Uᵀ) * V := by rw [hsymm, hidem]
    _ = Vᵀ * V - (Vᵀ * U) * (Vᵀ * U)ᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]

end PrivateHelpers

/-! ### 1. Universal `sin Θ` Subspace Distance -/

section SinThetaDist

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]

/-- The $\sin \Theta$ spectral subspace distance $\|(I_m - U U^\top) V\|_{2 \to 2}$ between two
matrices `U, V : Matrix m r ℝ`. On orthonormal-column matrices, it equals
`spectralNorm (U * Uᵀ - V * Vᵀ)`. -/
noncomputable def sinThetaDist (U V : Matrix m r ℝ) : ℝ :=
  spectralNorm ((1 - U * Uᵀ) * V)

/-- Definitional expansion of `Matrix.sinThetaDist`. -/
theorem sinThetaDist_def (U V : Matrix m r ℝ) :
    sinThetaDist U V = spectralNorm ((1 - U * Uᵀ) * V) := by rfl

/-- `Matrix.sinThetaDist` is always nonnegative. -/
theorem sinThetaDist_nonneg (U V : Matrix m r ℝ) : 0 ≤ sinThetaDist U V :=
  spectralNorm_nonneg _

/-- The $\sin \Theta$ distance to the zero matrix vanishes. -/
@[simp] theorem sinThetaDist_zero_right (U : Matrix m r ℝ) : sinThetaDist U 0 = 0 := by
  rw [sinThetaDist_def, Matrix.mul_zero, spectralNorm_zero]

/-- For a matrix `U` with orthonormal columns, `sinThetaDist U U = 0`. -/
theorem sinThetaDist_self {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    sinThetaDist U U = 0 := by
  rw [sinThetaDist_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    isOrthonormalCols_iff.mp hU, Matrix.mul_one, sub_self, spectralNorm_zero]

/-- If `U` has orthonormal columns, `sinThetaDist U V ≤ spectralNorm V`. -/
theorem sinThetaDist_le_spectralNorm {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (V : Matrix m r ℝ) : sinThetaDist U V ≤ spectralNorm V := by
  rw [sinThetaDist_def]
  exact (spectralNorm_mul_le _ _).trans <|
    (mul_le_of_le_one_left (spectralNorm_nonneg V)
      hU.spectralNorm_one_sub_mul_transpose_self_le_one)

/-- For any two orthonormal-column matrices `U, V`, `sinThetaDist U V ≤ 1`. -/
theorem sinThetaDist_le_one {U V : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) : sinThetaDist U V ≤ 1 :=
  (sinThetaDist_le_spectralNorm hU V).trans hV.spectralNorm_le_one

/-- **Projection-difference characterization**: for orthonormal-column matrices `U, V`,
`sinThetaDist U V = spectralNorm (U * Uᵀ - V * Vᵀ)`. -/
theorem sinThetaDist_eq_spectralNorm_proj_sub {U V : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    sinThetaDist U V = spectralNorm (U * Uᵀ - V * Vᵀ) := by
  obtain ⟨U_perp, hUp, _, hUsum⟩ := exists_isOrthonormalCols_compl_of_fintype hU
  rw [sinThetaDist_def, show (1 : Matrix m m ℝ) - U * Uᵀ = U_perp * U_perpᵀ from
    (eq_sub_of_add_eq' hUsum).symm, Matrix.mul_assoc, hUp.spectralNorm_mul_left,
    ← spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hV hU hUp hUsum,
    spectralNorm_sub_rev]

/-- Symmetry of `Matrix.sinThetaDist` on orthonormal-column matrices. -/
theorem sinThetaDist_comm {U V : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    sinThetaDist U V = sinThetaDist V U := by
  rw [sinThetaDist_eq_spectralNorm_proj_sub hU hV, sinThetaDist_eq_spectralNorm_proj_sub hV hU,
    spectralNorm_sub_rev]

/-- Triangle inequality for `Matrix.sinThetaDist` on orthonormal-column matrices. -/
theorem sinThetaDist_triangle {U V W : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (hW : W.IsOrthonormalCols) :
    sinThetaDist U W ≤ sinThetaDist U V + sinThetaDist V W := by
  rw [sinThetaDist_eq_spectralNorm_proj_sub hU hW, sinThetaDist_eq_spectralNorm_proj_sub hU hV,
    sinThetaDist_eq_spectralNorm_proj_sub hV hW,
    show U * Uᵀ - W * Wᵀ = (U * Uᵀ - V * Vᵀ) + (V * Vᵀ - W * Wᵀ) by abel]
  exact spectralNorm_add_le _ _

/-- Definiteness of `Matrix.sinThetaDist` up to subspace projection: for orthonormal-column `U, V`,
`sinThetaDist U V = 0 ↔ U * Uᵀ = V * Vᵀ`. -/
theorem sinThetaDist_eq_zero_iff {U V : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    sinThetaDist U V = 0 ↔ U * Uᵀ = V * Vᵀ := by
  rw [sinThetaDist_eq_spectralNorm_proj_sub hU hV, spectralNorm_eq_zero_iff, sub_eq_zero]

/-- Right orthogonal invariance in the first argument: `sinThetaDist (U * Q) V = sinThetaDist U V`
whenever `Qᵀ * Q = 1`. -/
theorem sinThetaDist_mul_orthogonal_left (U V : Matrix m r ℝ) {Q : Matrix r r ℝ}
    (hQ : Qᵀ * Q = 1) : sinThetaDist (U * Q) V = sinThetaDist U V := by
  rw [sinThetaDist_def, sinThetaDist_def, transpose_mul, Matrix.mul_assoc U,
    ← Matrix.mul_assoc Q, mul_eq_one_comm.mp hQ, Matrix.one_mul]

/-- Right orthogonal invariance in the second argument:
`sinThetaDist U (V * Q) = sinThetaDist U V` whenever `Qᵀ * Q = 1`. -/
theorem sinThetaDist_mul_orthogonal_right (U V : Matrix m r ℝ) {Q : Matrix r r ℝ}
    (hQ : Qᵀ * Q = 1) : sinThetaDist U (V * Q) = sinThetaDist U V := by
  rw [sinThetaDist_def, sinThetaDist_def, ← Matrix.mul_assoc, spectralNorm_mul_orthogonal _ hQ]

/-- Left isometric invariance: for any `P : Matrix k m ℝ` with orthonormal columns,
`sinThetaDist (P * U) (P * V) = sinThetaDist U V`. -/
theorem sinThetaDist_orthogonal_mul {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix k m ℝ} (hP : P.IsOrthonormalCols) (U V : Matrix m r ℝ) :
    sinThetaDist (P * U) (P * V) = sinThetaDist U V := by
  rw [sinThetaDist_def, sinThetaDist_def]
  have hid : (1 - (P * U) * (P * U)ᵀ) * (P * V) = P * ((1 - U * Uᵀ) * V) := by
    calc (1 - (P * U) * (P * U)ᵀ) * (P * V)
        = P * V - (P * U * (Uᵀ * Pᵀ)) * (P * V) := by
          rw [Matrix.sub_mul, Matrix.one_mul, transpose_mul]
      _ = P * V - P * (U * (Uᵀ * ((Pᵀ * P) * V))) := by
          simp only [Matrix.mul_assoc]
      _ = P * V - P * (U * Uᵀ * V) := by
          rw [isOrthonormalCols_iff.mp hP, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = P * ((1 - U * Uᵀ) * V) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
  rw [hid, hP.spectralNorm_mul_left]

end SinThetaDist

/-! ### 2. Kronecker Stability and `(2, ∞)` Projection Perturbation -/

section KroneckerAndTwoInf

open scoped Matrix.Norms.L2Operator in
/-- Rectangular spectral-norm multiplicativity for real Kronecker products:
`spectralNorm (A ⊗ₖ B) = spectralNorm A * spectralNorm B`. -/
theorem spectralNorm_kronecker {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r]
    [Fintype s] [DecidableEq n] [DecidableEq s] (A : Matrix m n ℝ) (B : Matrix r s ℝ) :
    spectralNorm (A ⊗ₖ B) = spectralNorm A * spectralNorm B := by
  rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm,
    l2_opNorm_kronecker]

/-- Perturbation bound for Kronecker products in `Matrix.spectralNorm`:
`spectralNorm (A₁ ⊗ₖ B₁ - A₂ ⊗ₖ B₂) ≤ ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖`. -/
theorem spectralNorm_kronecker_sub_kronecker_le {m n r s : Type*} [Fintype m] [Fintype n]
    [Fintype r] [Fintype s] [DecidableEq n] [DecidableEq s]
    (A₁ A₂ : Matrix m n ℝ) (B₁ B₂ : Matrix r s ℝ) :
    spectralNorm (A₁ ⊗ₖ B₁ - A₂ ⊗ₖ B₂) ≤
      spectralNorm (A₁ - A₂) * spectralNorm B₁ + spectralNorm A₂ * spectralNorm (B₁ - B₂) := by
  have hdecomp : A₁ ⊗ₖ B₁ - A₂ ⊗ₖ B₂ = (A₁ - A₂) ⊗ₖ B₁ + A₂ ⊗ₖ (B₁ - B₂) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
    ring
  rw [hdecomp]
  exact (spectralNorm_add_le _ _).trans <| by
    rw [spectralNorm_kronecker, spectralNorm_kronecker]

/-- **Kronecker stability of $\sin \Theta$ distance**: for orthonormal-column matrices
`U₁, V₁` and `U₂, V₂`,
`sinThetaDist (U₁ ⊗ₖ U₂) (V₁ ⊗ₖ V₂) ≤ sinThetaDist U₁ V₁ + sinThetaDist U₂ V₂`. -/
theorem sinThetaDist_kronecker_le {m₁ m₂ r₁ r₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype r₁] [Fintype r₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq r₁] [DecidableEq r₂]
    {U₁ V₁ : Matrix m₁ r₁ ℝ} {U₂ V₂ : Matrix m₂ r₂ ℝ}
    (hU₁ : U₁.IsOrthonormalCols) (hV₁ : V₁.IsOrthonormalCols)
    (hU₂ : U₂.IsOrthonormalCols) (hV₂ : V₂.IsOrthonormalCols) :
    sinThetaDist (U₁ ⊗ₖ U₂) (V₁ ⊗ₖ V₂) ≤ sinThetaDist U₁ V₁ + sinThetaDist U₂ V₂ := by
  rw [sinThetaDist_eq_spectralNorm_proj_sub (kronecker_isOrthonormalCols hU₁ hU₂)
      (kronecker_isOrthonormalCols hV₁ hV₂),
    sinThetaDist_eq_spectralNorm_proj_sub hU₁ hV₁,
    sinThetaDist_eq_spectralNorm_proj_sub hU₂ hV₂,
    transpose_kronecker, transpose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  refine (spectralNorm_kronecker_sub_kronecker_le (U₁ * U₁ᵀ) (V₁ * V₁ᵀ)
    (U₂ * U₂ᵀ) (V₂ * V₂ᵀ)).trans ?_
  have h1 := mul_le_of_le_one_right (spectralNorm_nonneg (U₁ * U₁ᵀ - V₁ * V₁ᵀ))
    hU₂.spectralNorm_mul_transpose_self_le_one
  have h2 := mul_le_of_le_one_left (spectralNorm_nonneg (U₂ * U₂ᵀ - V₂ * V₂ᵀ))
    hV₁.spectralNorm_mul_transpose_self_le_one
  linarith

section MaxRowEuclideanNormAPI

variable {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]

/-- Negating a matrix preserves `Matrix.maxRowEuclideanNorm`. -/
@[simp] theorem maxRowEuclideanNorm_neg (A : Matrix m n α) :
    (-A).maxRowEuclideanNorm = A.maxRowEuclideanNorm :=
  le_antisymm (maxRowEuclideanNorm_neg_le A)
    (by simpa only [neg_neg] using maxRowEuclideanNorm_neg_le (-A))

/-- Symmetry of `Matrix.maxRowEuclideanNorm` under subtraction reversal. -/
theorem maxRowEuclideanNorm_sub_rev (A B : Matrix m n α) :
    (A - B).maxRowEuclideanNorm = (B - A).maxRowEuclideanNorm := by
  rw [← maxRowEuclideanNorm_neg, neg_sub]

/-- Triangle inequality for `Matrix.maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_add_le (A B : Matrix m n α) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  refine (maxRowEuclideanNorm_le_iff _
    (add_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)).mpr fun i ↦ ?_
  rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 ((A + B) i))]
  refine (norm_add_le (WithLp.toLp 2 (A i)) (WithLp.toLp 2 (B i))).trans ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact add_le_add (A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)
    (B.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)

/-- Subtraction triangle inequality for `Matrix.maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_sub_le (A B : Matrix m n α) :
    (A - B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  rw [sub_eq_add_neg]; exact (maxRowEuclideanNorm_add_le A (-B)).trans_eq (by simp)

end MaxRowEuclideanNormAPI

/-- Right multiplication by an orthogonal matrix (`Qᵀ * Q = 1`) preserves
`Matrix.maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_mul_of_transpose_mul_self
    {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (A : Matrix m r ℝ) {Q : Matrix r r ℝ} (hQ : Qᵀ * Q = 1) :
    (A * Q).maxRowEuclideanNorm = A.maxRowEuclideanNorm := by
  have hQ_mem : Q ∈ Matrix.orthogonalGroup r ℝ :=
    (Matrix.mem_orthogonalGroup_iff r ℝ).mpr (mul_eq_one_comm.mp hQ)
  refine le_antisymm
    ((maxRowEuclideanNorm_le_iff_rowL2Norm _ A.maxRowEuclideanNorm_nonneg).mpr fun i ↦ by
      rw [rowL2Norm_mul_orthogonal hQ_mem]; exact A.rowL2Norm_le_maxRowEuclideanNorm i)
    ((maxRowEuclideanNorm_le_iff_rowL2Norm _ (A * Q).maxRowEuclideanNorm_nonneg).mpr fun i ↦ by
      rw [← rowL2Norm_mul_orthogonal hQ_mem A i]
      exact (A * Q).rowL2Norm_le_maxRowEuclideanNorm i)

/-- **$(2, \infty)$ projector perturbation bound**: for any orthonormal-column `V : Matrix m r ℝ`
and orthogonal `W : Matrix r r ℝ` (`Wᵀ * W = 1`),
`(U * Uᵀ - V * Vᵀ).maxRowEuclideanNorm ≤ (U * W - V).maxRowEuclideanNorm +
U.maxRowEuclideanNorm * spectralNorm (U * W - V)`. -/
theorem maxRowEuclideanNorm_proj_sub_le {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] (U : Matrix m r ℝ) {V : Matrix m r ℝ}
    (hV : V.IsOrthonormalCols) {W : Matrix r r ℝ} (hW : Wᵀ * W = 1) :
    (U * Uᵀ - V * Vᵀ).maxRowEuclideanNorm ≤
      (U * W - V).maxRowEuclideanNorm + U.maxRowEuclideanNorm * spectralNorm (U * W - V) := by
  classical
  have hdecomp : U * Uᵀ - V * Vᵀ = (U * W - V) * Vᵀ + (U * W) * (U * W - V)ᵀ := by
    have hUW : (U * W) * (U * W)ᵀ = U * Uᵀ := by
      rw [transpose_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc W, mul_eq_one_comm.mp hW,
        Matrix.one_mul]
    rw [Matrix.sub_mul, transpose_sub, Matrix.mul_sub, hUW]; abel
  rw [hdecomp]
  refine (maxRowEuclideanNorm_add_le _ _).trans ?_
  open scoped Matrix.Norms.L2Operator in
  have h1 : ((U * W - V) * Vᵀ).maxRowEuclideanNorm ≤ (U * W - V).maxRowEuclideanNorm := by
    refine (maxRowEuclideanNorm_mul_le (U * W - V) Vᵀ).trans ?_
    rw [← spectralNorm_eq_l2OpNorm, spectralNorm_transpose]
    exact mul_le_of_le_one_right (maxRowEuclideanNorm_nonneg _) hV.spectralNorm_le_one
  open scoped Matrix.Norms.L2Operator in
  have h2 : ((U * W) * (U * W - V)ᵀ).maxRowEuclideanNorm ≤
      U.maxRowEuclideanNorm * spectralNorm (U * W - V) := by
    refine (maxRowEuclideanNorm_mul_le (U * W) (U * W - V)ᵀ).trans_eq ?_
    rw [maxRowEuclideanNorm_mul_of_transpose_mul_self U hW,
      ← spectralNorm_eq_l2OpNorm, spectralNorm_transpose]
  exact add_le_add h1 h2

end KroneckerAndTwoInf

/-! ### 3. Canonical Orthogonal Polar Alignment and Perturbation Bounds -/

section OrthPolarAlign

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

/-- Canonical orthogonal Procrustes polar alignment `W` of `U` onto `V`, chosen as an orthogonal
matrix (`Wᵀ * W = 1`) belonging to `traceMaximizerSet (Vᵀ * U)` and thus minimizing
`Q ↦ ‖U * Q - V‖_F` over all orthogonal `Q : Matrix r r ℝ`. -/
noncomputable def orthPolarAlign (U V : Matrix m r ℝ) : Matrix r r ℝ :=
  Classical.choose (exists_orthogonal_mem_traceMaximizerSet (Vᵀ * U))

/-- Definitional expansion of `Matrix.orthPolarAlign`. -/
theorem orthPolarAlign_def (U V : Matrix m r ℝ) :
    orthPolarAlign U V = Classical.choose (exists_orthogonal_mem_traceMaximizerSet (Vᵀ * U)) := by
  rfl

/-- `Matrix.orthPolarAlign U V` has orthonormal columns: `Wᵀ * W = 1`. -/
theorem orthPolarAlign_orthogonal (U V : Matrix m r ℝ) :
    (orthPolarAlign U V)ᵀ * orthPolarAlign U V = 1 :=
  (Classical.choose_spec (exists_orthogonal_mem_traceMaximizerSet (Vᵀ * U))).1

/-- `Matrix.orthPolarAlign U V` also satisfies `W * Wᵀ = 1`. -/
theorem orthPolarAlign_mul_transpose (U V : Matrix m r ℝ) :
    orthPolarAlign U V * (orthPolarAlign U V)ᵀ = 1 :=
  mul_eq_one_comm.mp (orthPolarAlign_orthogonal U V)

/-- `Matrix.orthPolarAlign U V` has orthonormal columns (`IsOrthonormalCols`). -/
theorem orthPolarAlign_isOrthonormalCols (U V : Matrix m r ℝ) :
    (orthPolarAlign U V).IsOrthonormalCols :=
  isOrthonormalCols_iff.mpr (orthPolarAlign_orthogonal U V)

/-- `Matrix.orthPolarAlign U V` belongs to `Matrix.orthogonalGroup r ℝ`. -/
theorem orthPolarAlign_mem_orthogonalGroup (U V : Matrix m r ℝ) :
    orthPolarAlign U V ∈ Matrix.orthogonalGroup r ℝ :=
  (Matrix.mem_orthogonalGroup_iff r ℝ).mpr (orthPolarAlign_mul_transpose U V)

/-- `Matrix.orthPolarAlign U V` maximizes `Q ↦ (Vᵀ * U * Q).trace` over contractions. -/
theorem orthPolarAlign_mem_traceMaximizerSet (U V : Matrix m r ℝ) :
    orthPolarAlign U V ∈ traceMaximizerSet (Vᵀ * U) :=
  (Classical.choose_spec (exists_orthogonal_mem_traceMaximizerSet (Vᵀ * U))).2

/-- `Matrix.orthPolarAlign U V` has spectral norm at most `1`. -/
theorem spectralNorm_orthPolarAlign_le_one (U V : Matrix m r ℝ) :
    spectralNorm (orthPolarAlign U V) ≤ 1 :=
  (orthPolarAlign_isOrthonormalCols U V).spectralNorm_le_one

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, squared alignment residual identity for `orthPolarAlign U V`:
`‖U * orthPolarAlign U V - V‖ ^ 2 = ‖U‖ ^ 2 + ‖V‖ ^ 2 - 2 * nuclearNorm (Vᵀ * U)`. -/
theorem frobenius_mul_orthPolarAlign_sub_eq (U V : Matrix m r ℝ) :
    ‖U * orthPolarAlign U V - V‖ ^ 2 = ‖U‖ ^ 2 + ‖V‖ ^ 2 - 2 * nuclearNorm (Vᵀ * U) := by
  rw [norm_sub_rev, (frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet V U
    (orthPolarAlign_orthogonal U V)).mpr (orthPolarAlign_mem_traceMaximizerSet U V), add_comm]

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `orthPolarAlign U V` achieves a Frobenius error no larger than
any orthogonal `Q` (`Qᵀ * Q = 1`). -/
theorem frobenius_mul_orthPolarAlign_sub_le_of_orthogonal (U V : Matrix m r ℝ)
    {Q : Matrix r r ℝ} (hQ : Qᵀ * Q = 1) :
    ‖U * orthPolarAlign U V - V‖ ≤ ‖U * Q - V‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_mul_orthPolarAlign_sub_eq, norm_sub_rev (U * Q) V, add_comm (‖U‖ ^ 2)]
  exact frobenius_sub_mul_sq_ge V U hQ

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `orthPolarAlign U V` is a global minimizer of
`Q ↦ ‖U * Q - V‖` over `{Q : Matrix r r ℝ | Qᵀ * Q = 1}`. -/
theorem isMin_frobenius_mul_orthPolarAlign_sub (U V : Matrix m r ℝ) :
    IsMinOn (fun Q : Matrix r r ℝ ↦ ‖U * Q - V‖) {Q : Matrix r r ℝ | Qᵀ * Q = 1}
      (orthPolarAlign U V) := fun _ hQ ↦
  frobenius_mul_orthPolarAlign_sub_le_of_orthogonal U V hQ

/-- **Cai--Zhang (2018) Proposition 1 (spectral polar alignment error)**: for any
orthonormal-column matrices `U, V : Matrix m r ℝ` (including when `Uᵀ * V` is singular),
`spectralNorm (orthPolarAlign U V - Uᵀ * V) ≤ sinThetaDist U V ^ 2`. -/
theorem spectralNorm_orthPolarAlign_sub_transpose_mul_le [DecidableEq m]
    {U V : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    spectralNorm (orthPolarAlign U V - Uᵀ * V) ≤ sinThetaDist U V ^ 2 := by
  classical
  set W := orthPolarAlign U V
  obtain ⟨A, B, σ, hA, hB, hσ, hC⟩ := exists_real_svd (Vᵀ * U)
  have hAAt : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have hBBt : B * Bᵀ = 1 := mul_eq_one_comm.mp hB
  have hσ_le : ∀ i : r, σ i ≤ 1 := svd_singularValues_le_one hU hV hA hB hC
  set s : ℝ := sinThetaDist U V ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg _
  have hs_diag_eq : s = spectralNorm (diagonal fun i ↦ 1 - σ i ^ 2) := by
    have h1 : ((1 - U * Uᵀ) * V)ᵀ * ((1 - U * Uᵀ) * V) =
        A * diagonal (fun i ↦ 1 - σ i ^ 2) * Aᵀ := by
      rw [one_sub_mul_transpose_mul_self_mul hU V, isOrthonormalCols_iff.mp hV, hC,
        one_sub_svd_mul_transpose hAAt hB σ]
    have hs_eq : s = spectralNorm (((1 - U * Uᵀ) * V)ᵀ * ((1 - U * Uᵀ) * V)) := by
      rw [spectralNorm_transpose_mul_self]; rfl
    rw [hs_eq, h1, (isOrthonormalCols_iff.mpr hA).spectralNorm_mul_transpose_right,
      spectralNorm_orthogonal_mul hA]
  have h1_sub_σ_le (i : r) : 1 - σ i ^ 2 ≤ s := by
    have hle : |1 - σ i ^ 2| ≤ s := by
      rw [hs_diag_eq]
      exact abs_diagonal_apply_le_spectralNorm (fun j ↦ 1 - σ j ^ 2) i
    exact (le_abs_self _).trans hle
  have hconj_eq : W - Uᵀ * V = B * (Bᵀ * W * A - diagonal σ) * Aᵀ := by
    have hUtV : Uᵀ * V = B * diagonal σ * Aᵀ := by
      have hT : Uᵀ * V = (Vᵀ * U)ᵀ := by rw [transpose_mul, transpose_transpose]
      rw [hT, hC, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
        Matrix.mul_assoc]
    rw [hUtV, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hAAt, Matrix.mul_one]
    rw [← Matrix.mul_assoc B Bᵀ, hBBt, Matrix.one_mul]
  rw [hconj_eq, (isOrthonormalCols_iff.mpr hA).spectralNorm_mul_transpose_right,
    spectralNorm_orthogonal_mul hB]
  set P' := Bᵀ * W * A
  let M : Matrix r r ℝ := P' - diagonal σ
  obtain ⟨hact, hnull⟩ :=
    (mem_traceMaximizerSet_iff_of_svd hA hB hσ hC).mp (orthPolarAlign_mem_traceMaximizerSet U V)
  have hact' : ∀ i j : r, 0 < σ i ∨ 0 < σ j → P' i j = if i = j then 1 else 0 := hact
  have hM_apply (i j : r) : M i j = P' i j - diagonal σ i j := Matrix.sub_apply P' (diagonal σ) i j
  refine (spectralNorm_le_iff hs_nn).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs_nn (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp only [toEuclideanLin, toLpLin_apply, Real.norm_eq_abs, sq_abs]
  change ∑ i : r, ((M *ᵥ x.ofLp) i) ^ 2 ≤ ∑ i : r, s ^ 2 * (x.ofLp i) ^ 2
  let K := P'.submatrix (Subtype.val : {i : r // σ i = 0} → r)
    (Subtype.val : {i : r // σ i = 0} → r)
  let x₀ : EuclideanSpace ℝ {i : r // σ i = 0} := WithLp.toLp 2 fun i ↦ x.ofLp i.1
  have hpos_row (i : r) (hi : 0 < σ i) : (M *ᵥ x.ofLp) i = (1 - σ i) * x.ofLp i := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · rw [hM_apply, hact' i i (Or.inl hi), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        diagonal_apply_eq, sub_mul]
    · intro j _ hji
      rw [hM_apply, hact' i j (Or.inl hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm),
        diagonal_apply_ne _ hji.symm, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hzero_row (i : r) (hi : σ i = 0) : (M *ᵥ x.ofLp) i = (K *ᵥ x₀.ofLp) ⟨i, hi⟩ := by
    simp only [mulVec, dotProduct, K, submatrix_apply, x₀]
    rw [← sum_filter_eq_sum_subtype (p := fun j ↦ σ j = 0) (fun j ↦ P' i j * x.ofLp j)]
    have hterm (j : r) : M i j * x.ofLp j = if σ j = 0 then P' i j * x.ofLp j else 0 := by
      rw [hM_apply]
      by_cases hσj : σ j = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσj h)]
        by_cases hij : i = j
        · subst hij; rw [diagonal_apply_eq, hi, sub_zero]
        · rw [diagonal_apply_ne _ hij, sub_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσj)]
        have hjpos : 0 < σ j := lt_of_le_of_ne (hσ j) (Ne.symm hσj)
        have hne : i ≠ j := fun heq ↦ hσj (heq ▸ hi)
        rw [hact' i j (Or.inr hjpos), ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          diagonal_apply_ne _ hne, sub_self, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter]
  have hnull_sum : ∑ a : {i : r // σ i = 0}, ((K *ᵥ x₀.ofLp) a) ^ 2 ≤
      ∑ a : {i : r // σ i = 0}, s ^ 2 * (x.ofLp a.1) ^ 2 := by
    rcases isEmpty_or_nonempty {i : r // σ i = 0} with hemp | ⟨⟨a₀, ha₀⟩⟩
    · simp
    · have h1_le_s : 1 ≤ s := by simpa [ha₀] using h1_sub_σ_le a₀
      have h1_le_s2 : 1 ≤ s ^ 2 := by nlinarith
      have hK_sq : ∑ a : {i : r // σ i = 0}, ((K *ᵥ x₀.ofLp) a) ^ 2 ≤
          ∑ a : {i : r // σ i = 0}, (x.ofLp a.1) ^ 2 := by
        open scoped Matrix.Norms.L2Operator in
        have hle1 : ‖K.toEuclideanLin x₀‖ ≤ ‖x₀‖ := by
          refine (norm_toEuclideanLin_le_spectralNorm K x₀).trans ?_
          rw [spectralNorm_eq_l2OpNorm]
          exact mul_le_of_le_one_left (norm_nonneg _) hnull
        calc ∑ a : {i : r // σ i = 0}, ((K *ᵥ x₀.ofLp) a) ^ 2
            = ∑ a : {i : r // σ i = 0}, ‖(K.toEuclideanLin x₀).ofLp a‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ ↦ by
                simp only [toEuclideanLin, toLpLin_apply, Real.norm_eq_abs, sq_abs]
          _ = ‖K.toEuclideanLin x₀‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
          _ ≤ ‖x₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
          _ = ∑ a : {i : r // σ i = 0}, (x.ofLp a.1) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_congr rfl fun a _ ↦ by
                simp only [x₀, Real.norm_eq_abs, sq_abs]
      refine hK_sq.trans (Finset.sum_le_sum fun a _ ↦ ?_)
      exact le_mul_of_one_le_left (sq_nonneg _) h1_le_s2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ σ i = 0)
        fun i ↦ ((M *ᵥ x.ofLp) i) ^ 2,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ σ i = 0)
        fun i ↦ s ^ 2 * (x.ofLp i) ^ 2]
  refine add_le_add ?_ (Finset.sum_le_sum fun i hi ↦ ?_)
  · rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype]
    exact (Finset.sum_congr rfl fun a _ ↦ by rw [hzero_row a.1 a.2]).le.trans hnull_sum
  · have hne : σ i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hipos : 0 < σ i := lt_of_le_of_ne (hσ i) hne.symm
    have h1_sub : 1 - σ i ≤ s := by
      have hdiff : 1 - σ i ≤ 1 - σ i ^ 2 := by nlinarith [hσ i, hσ_le i]
      exact hdiff.trans (h1_sub_σ_le i)
    have hsq : (1 - σ i) ^ 2 ≤ s ^ 2 := by nlinarith [hσ i, hσ_le i]
    rw [hpos_row i hipos, mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Chen--Chi--Fan--Ma Lemma 4.6.3 (spectral alignment bound)**: for any orthonormal-column
matrices `U, V : Matrix m r ℝ`,
`spectralNorm (U * orthPolarAlign U V - V) ≤ Real.sqrt 2 * sinThetaDist U V`. -/
theorem spectralNorm_mul_orthPolarAlign_sub_le [DecidableEq m]
    {U V : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    spectralNorm (U * orthPolarAlign U V - V) ≤ Real.sqrt 2 * sinThetaDist U V := by
  set W := orthPolarAlign U V
  have hsin_nn : 0 ≤ sinThetaDist U V := sinThetaDist_nonneg U V
  have hsin_le : sinThetaDist U V ≤ 1 := sinThetaDist_le_one hU hV
  have hsin_sq_le : sinThetaDist U V ^ 2 ≤ sinThetaDist U V := by nlinarith
  have hdecomp : U * W - V = U * (W - Uᵀ * V) - (1 - U * Uᵀ) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]; abel
  refine (spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) hsin_nn)).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let a : EuclideanSpace ℝ m := U.toEuclideanLin ((W - Uᵀ * V).toEuclideanLin x)
  let b : EuclideanSpace ℝ m := ((1 - U * Uᵀ) * V).toEuclideanLin x
  have hvec : (U * W - V).toEuclideanLin x = a - b := by
    rw [hdecomp, map_sub, LinearMap.sub_apply, mul_toEuclideanLin_eq]
  have horth : ⟪a, b⟫_ℝ = 0 := by
    dsimp only [a, b]
    rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, ← Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U, isOrthonormalCols_iff.mp hU,
      Matrix.one_mul, sub_self, Matrix.zero_mul, map_zero, LinearMap.zero_apply, inner_zero_right]
  have ha : ‖a‖ ≤ sinThetaDist U V * ‖x‖ := by
    dsimp only [a]
    rw [hU.norm_toEuclideanLin]
    exact (norm_toEuclideanLin_le_spectralNorm _ x).trans <| mul_le_mul_of_nonneg_right
      ((spectralNorm_orthPolarAlign_sub_transpose_mul_le hU hV).trans hsin_sq_le) (norm_nonneg x)
  have hb : ‖b‖ ≤ sinThetaDist U V * ‖x‖ := by
    simpa only [sinThetaDist_def] using norm_toEuclideanLin_le_spectralNorm ((1 - U * Uᵀ) * V) x
  rw [hvec, norm_sub_sq_real, horth, mul_zero, sub_zero, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ha2 : ‖a‖ ^ 2 ≤ (sinThetaDist U V * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 : ‖b‖ ^ 2 ≤ (sinThetaDist U V * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb 2
  linarith

/-- **$(2, \infty)$ polar-projection residual bound**: for orthonormal-column `U, V : Matrix m r ℝ`,
`(U * orthPolarAlign U V - U * (Uᵀ * V)).maxRowEuclideanNorm ≤
U.maxRowEuclideanNorm * sinThetaDist U V ^ 2`. -/
theorem maxRowEuclideanNorm_mul_orthPolarAlign_sub_transpose_mul_le [DecidableEq m]
    {U V : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    (U * orthPolarAlign U V - U * (Uᵀ * V)).maxRowEuclideanNorm ≤
      U.maxRowEuclideanNorm * sinThetaDist U V ^ 2 := by
  rw [← Matrix.mul_sub]
  open scoped Matrix.Norms.L2Operator in
  have h1 : (U * (orthPolarAlign U V - Uᵀ * V)).maxRowEuclideanNorm ≤
      U.maxRowEuclideanNorm * spectralNorm (orthPolarAlign U V - Uᵀ * V) := by
    simpa only [spectralNorm_eq_l2OpNorm] using
      maxRowEuclideanNorm_mul_le U (orthPolarAlign U V - Uᵀ * V)
  exact h1.trans <| mul_le_mul_of_nonneg_left
    (spectralNorm_orthPolarAlign_sub_transpose_mul_le hU hV) U.maxRowEuclideanNorm_nonneg

/-- **$(2, \infty)$ projector perturbation via `orthPolarAlign`**: for orthonormal-column
`U, V : Matrix m r ℝ`,
`(U * Uᵀ - V * Vᵀ).maxRowEuclideanNorm ≤ (U * orthPolarAlign U V - V).maxRowEuclideanNorm +
Real.sqrt 2 * U.maxRowEuclideanNorm * sinThetaDist U V`. -/
theorem maxRowEuclideanNorm_proj_sub_le_orthPolarAlign [DecidableEq m]
    {U V : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    (U * Uᵀ - V * Vᵀ).maxRowEuclideanNorm ≤
      (U * orthPolarAlign U V - V).maxRowEuclideanNorm +
        Real.sqrt 2 * U.maxRowEuclideanNorm * sinThetaDist U V := by
  refine (maxRowEuclideanNorm_proj_sub_le U hV (orthPolarAlign_orthogonal U V)).trans ?_
  have hspec : U.maxRowEuclideanNorm * spectralNorm (U * orthPolarAlign U V - V) ≤
      Real.sqrt 2 * U.maxRowEuclideanNorm * sinThetaDist U V := by
    calc U.maxRowEuclideanNorm * spectralNorm (U * orthPolarAlign U V - V)
        ≤ U.maxRowEuclideanNorm * (Real.sqrt 2 * sinThetaDist U V) :=
          mul_le_mul_of_nonneg_left (spectralNorm_mul_orthPolarAlign_sub_le hU hV)
            U.maxRowEuclideanNorm_nonneg
      _ = Real.sqrt 2 * U.maxRowEuclideanNorm * sinThetaDist U V := by ring
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius orthogonal Procrustes alignment bound** (in `Matrix.Norms.Frobenius` scope):
for orthonormal-column matrices `U, V : Matrix m r ℝ`,
`‖U * orthPolarAlign U V - V‖ ≤ Real.sqrt 2 * ‖(1 - U * Uᵀ) * V‖`. -/
theorem frobenius_mul_orthPolarAlign_sub_le [DecidableEq m]
    {U V : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    ‖U * orthPolarAlign U V - V‖ ≤ Real.sqrt 2 * ‖(1 - U * Uᵀ) * V‖ := by
  classical
  obtain ⟨A, B, σ, hA, hB, hσ, hC⟩ := exists_real_svd (Vᵀ * U)
  have hAAt : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have hσ_le : ∀ i : r, σ i ≤ 1 := svd_singularValues_le_one hU hV hA hB hC
  have hU_sq : ‖U‖ ^ 2 = Fintype.card r := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, isOrthonormalCols_iff.mp hU, trace_one]
  have hV_sq : ‖V‖ ^ 2 = Fintype.card r := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, isOrthonormalCols_iff.mp hV, trace_one]
  have hnuc : nuclearNorm (Vᵀ * U) = ∑ i : r, σ i := by
    rw [hC, nuclearNorm_of_svd hA hB hσ]
  have hLHS_sq : ‖U * orthPolarAlign U V - V‖ ^ 2 = 2 * ∑ i : r, (1 - σ i) := by
    rw [frobenius_mul_orthPolarAlign_sub_eq, hU_sq, hV_sq, hnuc, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hRHS_sq : ‖(1 - U * Uᵀ) * V‖ ^ 2 = ∑ i : r, (1 - σ i ^ 2) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, one_sub_mul_transpose_mul_self_mul hU V,
      isOrthonormalCols_iff.mp hV, hC]
    have htr : (1 - (A * diagonal σ * Bᵀ) * (A * diagonal σ * Bᵀ)ᵀ).trace =
        (diagonal (fun i ↦ 1 - σ i ^ 2)).trace := by
      calc (1 - (A * diagonal σ * Bᵀ) * (A * diagonal σ * Bᵀ)ᵀ).trace
          = (A * diagonal (fun i ↦ 1 - σ i ^ 2) * Aᵀ).trace := by
            rw [one_sub_svd_mul_transpose hAAt hB σ]
        _ = (Aᵀ * A * diagonal (fun i ↦ 1 - σ i ^ 2)).trace := trace_mul_cycle _ _ _
        _ = (diagonal (fun i ↦ 1 - σ i ^ 2)).trace := by rw [hA, Matrix.one_mul]
    rw [htr, trace_diagonal]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hLHS_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hRHS_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  nlinarith [hσ i, hσ_le i]

open scoped Matrix.Norms.Frobenius in
/-- **Grassmann chordal alignment bound** (in `Matrix.Norms.Frobenius` scope): for
orthonormal-column matrices `U, V : Matrix m r ℝ`,
`‖U * orthPolarAlign U V - V‖ ≤ grassmannChordalDist U V`. -/
theorem frobenius_mul_orthPolarAlign_sub_le_grassmannChordalDist
    {U V : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    ‖U * orthPolarAlign U V - V‖ ≤ grassmannChordalDist U V := by
  classical
  have hbridge : ‖(1 - U * Uᵀ) * V‖ = (1 / Real.sqrt 2) * grassmannChordalDist U V := by
    simpa only [orthonormalComplProjMat_def] using
      norm_orthonormalComplProjMat_mul_stiefel (X := U) (Y := V) hU hV
  refine (frobenius_mul_orthPolarAlign_sub_le hU hV).trans_eq ?_
  rw [hbridge, ← mul_assoc, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]

end OrthPolarAlign

/-! ### 4. Non-Vacuity and Exact Sharpness Witnesses -/

section Witnesses

/-- **Interior `Fin 2 × Fin 1` witness**: for `U = [1, 0]ᵀ` and `V = [3/5, 4/5]ᵀ`, both have
orthonormal columns, `sinThetaDist U V = 4/5 ∈ (0, 1)`, `orthPolarAlign U V = 1`,
`spectralNorm (W - Uᵀ * V) = 2/5 < (4/5)^2 = sinThetaDist U V ^ 2`, and
`0 < spectralNorm (U * W - V) < √2 * sinThetaDist U V`. -/
theorem sinThetaDist_orthPolarAlign_fin_two_witness :
    let U : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5
    U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧
      0 < sinThetaDist U V ∧ sinThetaDist U V = 4 / 5 ∧ sinThetaDist U V < 1 ∧
      orthPolarAlign U V = 1 ∧
      spectralNorm (orthPolarAlign U V - Uᵀ * V) = 2 / 5 ∧
      spectralNorm (orthPolarAlign U V - Uᵀ * V) < sinThetaDist U V ^ 2 ∧
      0 < spectralNorm (U * orthPolarAlign U V - V) ∧
      spectralNorm (U * orthPolarAlign U V - V) < Real.sqrt 2 * sinThetaDist U V := by
  intro U V
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hV : V.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsin_sq : sinThetaDist U V ^ 2 = 16 / 25 := by
    rw [sinThetaDist_def, ← spectralNorm_transpose_mul_self,
      one_sub_mul_transpose_mul_self_mul hU V, isOrthonormalCols_iff.mp hV]
    have hdiag : (1 - (Vᵀ * U) * (Vᵀ * U)ᵀ) = diagonal (fun _ : Fin 1 ↦ (16 / 25 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hdiag, spectralNorm_diagonal_const_of_nonempty]
    norm_num
  have hsin : sinThetaDist U V = 4 / 5 := (sq_eq_sq₀ (sinThetaDist_nonneg U V)
    (by norm_num)).mp (hsin_sq.trans (by norm_num))
  have hW : orthPolarAlign U V = 1 := by
    have hW_max := orthPolarAlign_mem_traceMaximizerSet U V
    rw [mem_traceMaximizerSet_iff] at hW_max
    have hVU_svd : Vᵀ * U = (1 : Matrix (Fin 1) (Fin 1) ℝ) *
        diagonal (fun _ : Fin 1 ↦ (3 / 5 : ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
      ext i j; fin_cases i; fin_cases j
      simp [U, V, Matrix.mul_apply]
    have hnuc : nuclearNorm (Vᵀ * U) = 3 / 5 := by
      rw [hVU_svd, nuclearNorm_of_svd (by simp) (by simp) (fun _ ↦ by norm_num)]
      simp
    have htr := hW_max.2
    rw [hnuc] at htr
    have hW00 : orthPolarAlign U V 0 0 = 1 := by
      have htr' : (3 / 5 : ℝ) * orthPolarAlign U V 0 0 = 3 / 5 := by
        simpa [U, V, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using htr
      linarith
    ext i j; fin_cases i; fin_cases j; simpa using hW00
  have hdiff1 : spectralNorm (orthPolarAlign U V - Uᵀ * V) = 2 / 5 := by
    have hdiag : orthPolarAlign U V - Uᵀ * V = diagonal (fun _ : Fin 1 ↦ (2 / 5 : ℝ)) := by
      rw [hW]; ext i j; fin_cases i; fin_cases j
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hdiag, spectralNorm_diagonal_const_of_nonempty]
    norm_num
  have hdiff2_sq : spectralNorm (U * orthPolarAlign U V - V) ^ 2 = 4 / 5 := by
    rw [← spectralNorm_transpose_mul_self, hW, Matrix.mul_one]
    have hdiag : (U - V)ᵀ * (U - V) = diagonal (fun _ : Fin 1 ↦ (4 / 5 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
    rw [hdiag, spectralNorm_diagonal_const_of_nonempty]
    norm_num
  have hdiff2 : spectralNorm (U * orthPolarAlign U V - V) = Real.sqrt (4 / 5) :=
    (sq_eq_sq₀ (spectralNorm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hdiff2_sq.trans (Real.sq_sqrt (by norm_num)).symm)
  refine ⟨hU, hV, ?_, hsin, ?_, hW, hdiff1, ?_, ?_, ?_⟩
  · rw [hsin]; norm_num
  · rw [hsin]; norm_num
  · rw [hdiff1, hsin]; norm_num
  · rw [hdiff2]; positivity
  · rw [hdiff2, hsin]
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num

open scoped Matrix.Norms.Frobenius in
/-- **Exact simultaneous sharpness witness on singular `Fin 3 × Fin 2`**: for
`U = [e₀, e₁]` and `V = [e₀, e₂]`, `Vᵀ * U = diag(1, 0)` is singular (`det = 0`),
`sinThetaDist U V = 1`, and `orthPolarAlign U V` attains exact equality simultaneously in the
Cai--Zhang alignment bound, Chen--Chi--Fan--Ma spectral bound, and Frobenius alignment bound. -/
theorem sinThetaDist_orthPolarAlign_sharp_fin_three_witness :
    let U : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
    let V : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (j = 0 ∧ i = 0) ∨ (j = 1 ∧ i = 2) then (1 : ℝ) else 0
    U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ (Vᵀ * U).det = 0 ∧
      sinThetaDist U V = 1 ∧
      spectralNorm (orthPolarAlign U V - Uᵀ * V) = sinThetaDist U V ^ 2 ∧
      spectralNorm (U * orthPolarAlign U V - V) = Real.sqrt 2 * sinThetaDist U V ∧
      ‖U * orthPolarAlign U V - V‖ = Real.sqrt 2 * ‖(1 - U * Uᵀ) * V‖ ∧
      ‖U * orthPolarAlign U V - V‖ = Real.sqrt 2 := by
  intro U V
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : V.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply]
  have hVU_diag : Vᵀ * U = diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_three]
  have hUtV_diag : Uᵀ * V = diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply]
  have hdet : (Vᵀ * U).det = 0 := by
    rw [hVU_diag, det_diagonal, Fin.prod_univ_two]; norm_num
  have hsin_sq : sinThetaDist U V ^ 2 = 1 := by
    rw [sinThetaDist_def, ← spectralNorm_transpose_mul_self,
      one_sub_mul_transpose_mul_self_mul hU V, isOrthonormalCols_iff.mp hV, hVU_diag]
    have hdiag : (1 - diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) *
        (diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0))ᵀ) =
        diagonal (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    open scoped Matrix.Norms.L2Operator in
    rw [hdiag, spectralNorm_eq_l2OpNorm, l2_opNorm_diagonal, Pi.norm_def,
      show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sup_insert,
      Finset.sup_singleton]
    norm_num
  have hsin : sinThetaDist U V = 1 :=
    (sq_eq_one_iff.mp hsin_sq).resolve_right (by linarith [sinThetaDist_nonneg U V])
  set W := orthPolarAlign U V
  have hW_orth : Wᵀ * W = 1 := orthPolarAlign_orthogonal U V
  have hW_max : W ∈ traceMaximizerSet (Vᵀ * U) := orthPolarAlign_mem_traceMaximizerSet U V
  have hW_act : ∀ i j : Fin 2, (0 < (if i = 0 then (1 : ℝ) else 0) ∨
      0 < (if j = 0 then (1 : ℝ) else 0)) → W i j = if i = j then 1 else 0 := by
    have hsvd := (mem_traceMaximizerSet_iff_of_svd (U := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (V := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (σ := fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      (by simp) (by simp) (fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using hVU_diag)).mp hW_max
    simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using hsvd.1
  have hW00 : W 0 0 = 1 := by simpa using hW_act 0 0 (Or.inl one_pos)
  have hW01 : W 0 1 = 0 := by simpa using hW_act 0 1 (Or.inl one_pos)
  have hW10 : W 1 0 = 0 := by simpa using hW_act 1 0 (Or.inr one_pos)
  have hW11_sq : W 1 1 ^ 2 = 1 := by
    have h11 := congrFun (congrFun hW_orth 1) 1
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, one_apply_eq,
      hW01] at h11
    nlinarith
  have hW11_abs : |W 1 1| = 1 := by rw [← Real.sqrt_sq_eq_abs, hW11_sq, Real.sqrt_one]
  have hspec1 : spectralNorm (W - Uᵀ * V) = 1 := by
    refine le_antisymm
      ((spectralNorm_orthPolarAlign_sub_transpose_mul_le hU hV).trans_eq (by rw [hsin, one_pow])) ?_
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp only [e₁, PiLp.norm_single, norm_one]
    have hnorm : ‖(W - Uᵀ * V).toEuclideanLin e₁‖ = 1 := by
      have hcoord : (W - Uᵀ * V).toEuclideanLin e₁ = EuclideanSpace.single 1 (W 1 1) := by
        ext i; fin_cases i <;> simp [e₁, hUtV_diag, hW01, toLpLin_apply]
      rw [hcoord, PiLp.norm_single, Real.norm_eq_abs, hW11_abs]
    have hle := norm_toEuclideanLin_le_spectralNorm (W - Uᵀ * V) e₁
    rwa [hnorm, he₁, mul_one] at hle
  have hspec2 : spectralNorm (U * W - V) = Real.sqrt 2 := by
    refine le_antisymm
      ((spectralNorm_mul_orthPolarAlign_sub_le hU hV).trans_eq (by rw [hsin, mul_one])) ?_
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp only [e₁, PiLp.norm_single, norm_one]
    have hnorm : ‖(U * W - V).toEuclideanLin e₁‖ = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num), Fin.sum_univ_three]
      simp [e₁, U, V, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, hW01,
        Real.norm_eq_abs, sq_abs, Function.swap]
      linarith
    have hle := norm_toEuclideanLin_le_spectralNorm (U * W - V) e₁
    rwa [hnorm, he₁, mul_one] at hle
  have hfrob_UWV : ‖U * W - V‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by norm_num), frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.trace, Fin.sum_univ_two]
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hW00, hW01, hW10,
      Function.swap]
    nlinarith
  have hfrob_proj : ‖(1 - U * Uᵀ) * V‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, frobenius_norm_sq_eq_trace_transpose_mul_self,
      one_sub_mul_transpose_mul_self_mul hU V, isOrthonormalCols_iff.mp hV, hVU_diag]
    simp [Matrix.trace]
    norm_num
  refine ⟨hU, hV, hdet, hsin, by rw [hspec1, hsin, one_pow],
    by rw [hspec2, hsin, mul_one], ?_, ?_⟩
  · rw [hfrob_UWV, hfrob_proj, mul_one]
  · exact hfrob_UWV

/-- **Strict Kronecker subadditivity witness on `Fin 2 × Fin 1`**: for `U = [1, 0]ᵀ` and
`V = [3/5, 4/5]ᵀ`, `0 < sinThetaDist (U ⊗ₖ U) (V ⊗ₖ V) < sinThetaDist U V + sinThetaDist U V`. -/
theorem sinThetaDist_kronecker_strict_fin_two_witness :
    let U : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5
    0 < sinThetaDist (U ⊗ₖ U) (V ⊗ₖ V) ∧
      sinThetaDist (U ⊗ₖ U) (V ⊗ₖ V) < sinThetaDist U V + sinThetaDist U V := by
  intro U V
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hV : V.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsin_single : sinThetaDist U V = 4 / 5 := by
    have hsq : sinThetaDist U V ^ 2 = 16 / 25 := by
      rw [sinThetaDist_def, ← spectralNorm_transpose_mul_self,
        one_sub_mul_transpose_mul_self_mul hU V, isOrthonormalCols_iff.mp hV]
      have hdiag : (1 - (Vᵀ * U) * (Vᵀ * U)ᵀ) = diagonal (fun _ : Fin 1 ↦ (16 / 25 : ℝ)) := by
        ext i j; fin_cases i; fin_cases j
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      rw [hdiag, spectralNorm_diagonal_const_of_nonempty]
      norm_num
    exact (sq_eq_sq₀ (sinThetaDist_nonneg U V) (by norm_num)).mp (hsq.trans (by norm_num))
  have hkron_sq : sinThetaDist (U ⊗ₖ U) (V ⊗ₖ V) ^ 2 = 544 / 625 := by
    have hUk := kronecker_isOrthonormalCols hU hU
    have hVk := kronecker_isOrthonormalCols hV hV
    rw [sinThetaDist_def, ← spectralNorm_transpose_mul_self,
      one_sub_mul_transpose_mul_self_mul hUk (V ⊗ₖ V), isOrthonormalCols_iff.mp hVk]
    have hdiag : 1 - ((V ⊗ₖ V)ᵀ * (U ⊗ₖ U)) * ((V ⊗ₖ V)ᵀ * (U ⊗ₖ U))ᵀ =
        diagonal (fun _ : Fin 1 × Fin 1 ↦ (544 / 625 : ℝ)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
      rw [transpose_kronecker, ← mul_kronecker_mul]
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hdiag, spectralNorm_diagonal_const_of_nonempty]
    norm_num
  have hkron_pos : 0 < sinThetaDist (U ⊗ₖ U) (V ⊗ₖ V) := by
    have hne : sinThetaDist (U ⊗ₖ U) (V ⊗ₖ V) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hkron_sq; norm_num at hkron_sq
    exact lt_of_le_of_ne (sinThetaDist_nonneg _ _) hne.symm
  have hkron_lt : sinThetaDist (U ⊗ₖ U) (V ⊗ₖ V) < 8 / 5 := by
    refine (sq_lt_sq₀ (sinThetaDist_nonneg _ _) (by norm_num)).mp ?_
    rw [hkron_sq]; norm_num
  exact ⟨hkron_pos, hkron_lt.trans_eq (by rw [hsin_single]; norm_num)⟩

end Witnesses

end Matrix
