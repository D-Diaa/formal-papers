module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Matrix.Normed

/-!
# Vectorized Matrix Differential Calculus and Kronecker Fréchet Identities

This module develops the Fréchet differential calculus of vectorized matrix-valued maps
`x ↦ (A x).vec` on real and complete nontrivially normed spaces using canonical `Matrix.vec`,
Kronecker products `⊗ₖ`, and the Kronecker commutation matrix `Matrix.kroneckerComm`.

Because `Matrix.vec` maps `Matrix m n 𝕜` to the function space `n × m → 𝕜` carrying the canonical
product norm, all vectorized Fréchet derivative rules hold independently of which matrix norm is
selected on `Matrix m n 𝕜`. Compatibility bridges to `Matrix.Norms.Elementwise`,
`Matrix.Norms.Frobenius`, and `Matrix.Norms.Operator` are also provided via `Matrix.vecCLM` and
`Matrix.vecCLE`.

## Main declarations

* Continuous vectorization maps & norm bridges: `Matrix.vecCLM`, `Matrix.vecCLE`,
  `Matrix.vecDiagonalCLM`, `Matrix.hasFDerivAt_vec_iff`, `Matrix.hasFDerivAt_vec_of_entrywise`,
  `Matrix.hasFDerivAt_entry_of_vec`, `Matrix.differentiableAt_vec_iff`,
  `Matrix.hasFDerivAt_vec_iff_matrix`, `Matrix.norm_vecCLM_elementwise`,
  `Matrix.norm_toLp_vecCLM_frobenius`, `Matrix.norm_vecCLM_le_linftyOp`.
* Algebraic Kronecker–vectorization identities: `Matrix.vec_mul_right_eq_kronecker_mulVec`,
  `Matrix.kroneckerComm_mul_kronecker`, `Matrix.kroneckerComm_mul_one_kronecker`,
  `Matrix.vec_transpose_mul_mat_add_mul`, `Matrix.vec_transpose_mul_add_mul_of_isSymm`,
  `Matrix.vec_replicateCol_mulVec`, `Matrix.mulVec_eq_submatrix_kronecker_mulVec`.
* Vectorized Fréchet derivative rules: `Matrix.hasFDerivAt_vec_const`,
  `Matrix.hasFDerivAt_vec_add`, `Matrix.hasFDerivAt_vec_sub`, `Matrix.hasFDerivAt_vec_neg`,
  `Matrix.hasFDerivAt_vec_const_smul`, `Matrix.hasFDerivAt_vec_smul`,
  `Matrix.hasFDerivAt_vec_sum`, `Matrix.hasFDerivAt_vec_transpose`, `Matrix.fderiv_vec_transpose`,
  `Matrix.hasFDerivAt_vec_mul`, `Matrix.hasFDerivAt_vec_mul_const`,
  `Matrix.hasFDerivAt_vec_const_mul`, `Matrix.fderiv_vec_mul`,
  `Matrix.hasFDerivAt_replicateCol_mulVec_const`, `Matrix.hasFDerivAt_mulVec_const`,
  `Matrix.hasFDerivAt_mulVec`, `Matrix.hasFDerivAt_vec_transpose_mul_mul`,
  `Matrix.hasFDerivAt_vec_transpose_mul_mul_of_isSymm`,
  `Matrix.hasFDerivAt_vec_transpose_mul_const_mul_of_isSymm`,
  `Matrix.hasFDerivAt_vec_transpose_mul_self`, `Matrix.hasFDerivAt_vec_inv`,
  `Matrix.hasFDerivAt_vec_inv_of_det_ne_zero`, `Matrix.fderiv_vec_inv`,
  `Matrix.hasFDerivAt_vec_inv_mul`, `Matrix.hasFDerivAt_vec_neg_inv_mul`,
  `Matrix.hasFDerivAt_vec_hadamard`, `Matrix.hasFDerivAt_fun_inv_pi`,
  `Matrix.hasFDerivAt_fun_inv_sq_pi`, `Matrix.hasFDerivAt_fun_zpow_neg_two_pi`,
  `Matrix.hasFDerivAt_vec_diagonal`, `Matrix.hasFDerivAt_vec_inv_diagonal`,
  `Matrix.hasFDerivAt_vec_inv_sq_diagonal`, `Matrix.hasFDerivAt_vec_zpow_neg_two_diagonal`.
* Concrete `Fin 2` witnesses: `Matrix.hasFDerivAt_vec_transpose_mul_mul_finTwo_witness`,
  `Matrix.not_symmetric_congruence_formula_finTwo_witness`,
  `Matrix.hasFDerivAt_vec_neg_inv_mul_finTwo_witness`.
-/

public section

noncomputable section

namespace Matrix

open scoped Kronecker

/-! ### 1. Continuous linear vectorization and entrywise / normed-matrix bridges -/

section ContinuousVec

variable (R m n : Type*) [Semiring R] [TopologicalSpace R]

/-- Column-stacking vectorization `Matrix.vec` bundled as a continuous `R`-linear map
`Matrix m n R →L[R] (n × m → R)` with respect to the product topology. -/
def vecCLM : Matrix m n R →L[R] (n × m → R) where
  toFun A := A.vec
  map_add' := vec_add
  map_smul' := vec_smul
  cont := continuous_pi fun _ ↦ continuous_apply_apply _ _

/-- Column-stacking vectorization `Matrix.vec` bundled as a continuous `R`-linear equivalence
`Matrix m n R ≃L[R] (n × m → R)` with respect to the product topology. -/
def vecCLE : Matrix m n R ≃L[R] (n × m → R) where
  toFun A := A.vec
  invFun v := Matrix.of fun i j ↦ v (j, i)
  map_add' := vec_add
  map_smul' := vec_smul
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply_apply _ _
  continuous_invFun := continuous_matrix fun _ _ ↦ continuous_apply _

/-- Definitional expansion of `Matrix.vecCLM`. -/
theorem vecCLM_def :
    vecCLM R m n =
      { toFun := fun A ↦ A.vec
        map_add' := vec_add
        map_smul' := vec_smul
        cont := continuous_pi fun _ ↦ continuous_apply_apply _ _ } := by
  rfl

/-- The underlying function of `Matrix.vecCLM R m n` is `Matrix.vec`. -/
theorem coe_vecCLM : ⇑(vecCLM R m n) = vec := by rfl

/-- The underlying linear map of `Matrix.vecCLM R m n` equals
`(Matrix.vecLinearEquiv R m n).toLinearMap`. -/
theorem vecCLM_toLinearMap :
    (vecCLM R m n).toLinearMap = (vecLinearEquiv R m n).toLinearMap := by
  ext A ij
  simp [vecLinearEquiv_apply]; rfl

/-- Evaluation of `Matrix.vecCLM R m n A` at `ij : n × m` returns `A ij.2 ij.1`. -/
@[simp, grind =]
theorem vecCLM_apply (A : Matrix m n R) (ij : n × m) : vecCLM R m n A ij = A ij.2 ij.1 := by rfl

/-- Definitional expansion of `Matrix.vecCLE`. -/
theorem vecCLE_def :
    vecCLE R m n =
      { toFun := fun A ↦ A.vec
        invFun := fun v ↦ Matrix.of fun i j ↦ v (j, i)
        map_add' := vec_add
        map_smul' := vec_smul
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_pi fun _ ↦ continuous_apply_apply _ _
        continuous_invFun := continuous_matrix fun _ _ ↦ continuous_apply _ } := by
  rfl

/-- The underlying function of `Matrix.vecCLE R m n` is `Matrix.vec`. -/
theorem coe_vecCLE : ⇑(vecCLE R m n) = vec := by rfl

/-- The underlying function of `(Matrix.vecCLE R m n).symm` unstacks `v` at `(j, i)`. -/
theorem coe_vecCLE_symm : ⇑(vecCLE R m n).symm = fun v i j ↦ v (j, i) := by rfl

/-- Coercing `Matrix.vecCLE R m n` to a continuous linear map yields `Matrix.vecCLM R m n`. -/
theorem vecCLE_toContinuousLinearMap :
    (vecCLE R m n).toContinuousLinearMap = vecCLM R m n := by
  rfl

/-- The underlying linear equivalence of `Matrix.vecCLE R m n` is `Matrix.vecLinearEquiv R m n`. -/
theorem vecCLE_toLinearEquiv :
    (vecCLE R m n).toLinearEquiv = vecLinearEquiv R m n := by
  ext A ij
  simp [vecLinearEquiv_apply]; rfl

/-- Evaluation of `Matrix.vecCLE R m n A` at `ij : n × m` returns `A ij.2 ij.1`. -/
@[simp, grind =]
theorem vecCLE_apply (A : Matrix m n R) (ij : n × m) : vecCLE R m n A ij = A ij.2 ij.1 := by rfl

/-- Evaluation of `(Matrix.vecCLE R m n).symm v` at `(i, j)` returns `v (j, i)`. -/
@[simp, grind =]
theorem vecCLE_symm_apply (v : n × m → R) (i : m) (j : n) :
    (vecCLE R m n).symm v i j = v (j, i) := by
  rfl

end ContinuousVec

section DiagonalVecCLM

variable (R n : Type*) [Semiring R] [TopologicalSpace R] [DecidableEq n]

/-- Continuous linear map sending `v : n → R` to the vectorization `(diagonal v).vec`. -/
def vecDiagonalCLM : (n → R) →L[R] (n × n → R) :=
  ContinuousLinearMap.pi fun ij : n × n ↦
    if ij.1 = ij.2 then ContinuousLinearMap.proj ij.1 else 0

/-- Definitional expansion of `Matrix.vecDiagonalCLM`. -/
theorem vecDiagonalCLM_def :
    vecDiagonalCLM R n =
      ContinuousLinearMap.pi fun ij : n × n ↦
        if ij.1 = ij.2 then ContinuousLinearMap.proj ij.1 else 0 := by
  rfl

/-- Entrywise formula for `Matrix.vecDiagonalCLM R n v`. -/
@[simp, grind =]
theorem vecDiagonalCLM_apply (v : n → R) (ij : n × n) :
    vecDiagonalCLM R n v ij = if ij.1 = ij.2 then v ij.1 else 0 := by
  simp only [vecDiagonalCLM_def, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- `Matrix.vecDiagonalCLM R n v` equals the vectorized diagonal matrix `(diagonal v).vec`. -/
theorem vecDiagonalCLM_eq_vec (v : n → R) :
    vecDiagonalCLM R n v = (diagonal v).vec := by
  ext ⟨j, i⟩
  simp only [vecDiagonalCLM_apply, vec, diagonal_apply]
  split_ifs with h₁ h₂ h₃
  · rw [h₁]
  · exact absurd h₁.symm h₂
  · exact absurd h₃.symm h₁
  · rfl

end DiagonalVecCLM

section EntrywiseFDeriv

variable {𝕜 E m n : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Finite m] [Finite n]

/-- A matrix-valued map `A : E → Matrix m n 𝕜` has vectorized Fréchet derivative `dA` at `x`
if and only if every entry `y ↦ A y i j` has Fréchet derivative `(proj (j, i)).comp dA` at `x`.
-/
theorem hasFDerivAt_vec_iff {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E} :
    HasFDerivAt (fun y ↦ (A y).vec) dA x ↔
      ∀ i j, HasFDerivAt (fun y ↦ A y i j) ((ContinuousLinearMap.proj (j, i)).comp dA) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [hasFDerivAt_pi']
  refine ⟨fun h i j ↦ h (j, i), fun h ij ↦ h ij.2 ij.1⟩

/-- If every entry `y ↦ A y i j` has Fréchet derivative `dA i j` at `x`, then `y ↦ (A y).vec`
has Fréchet derivative `ContinuousLinearMap.pi fun p ↦ dA p.2 p.1` at `x`. -/
theorem hasFDerivAt_vec_of_entrywise {A : E → Matrix m n 𝕜} {dA : m → n → E →L[𝕜] 𝕜} {x : E}
    (hA : ∀ i j, HasFDerivAt (fun y ↦ A y i j) (dA i j) x) :
    HasFDerivAt (fun y ↦ (A y).vec) (ContinuousLinearMap.pi fun p : n × m ↦ dA p.2 p.1) x :=
  hasFDerivAt_vec_iff.mpr fun i j ↦ hA i j

/-- Extracting the entrywise Fréchet derivative from `HasFDerivAt (fun y ↦ (A y).vec) dA x`. -/
theorem hasFDerivAt_entry_of_vec {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) (i : m) (j : n) :
    HasFDerivAt (fun y ↦ A y i j) ((ContinuousLinearMap.proj (j, i)).comp dA) x :=
  hasFDerivAt_vec_iff.mp hA i j

/-- Vectorized differentiability at `x` is equivalent to entrywise differentiability at `x`. -/
theorem differentiableAt_vec_iff {A : E → Matrix m n 𝕜} {x : E} :
    DifferentiableAt 𝕜 (fun y ↦ (A y).vec) x ↔ ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [differentiableAt_pi]
  exact ⟨fun h i j ↦ h (j, i), fun h ij ↦ h ij.2 ij.1⟩

end EntrywiseFDeriv

section MatrixNormBridges

/-- Compatibility between matrix-valued `HasFDerivAt` (under the canonical product topology,
shared by `Matrix.Norms.Elementwise`, `Matrix.Norms.Frobenius`, and `Matrix.Norms.Operator`)
and `Matrix.vec`: `A` has derivative `dA` iff `(A ·).vec` has derivative `(vecCLM 𝕜 m n).comp dA`.
-/
theorem hasFDerivAt_vec_iff_matrix {𝕜 E m n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] Matrix m n 𝕜} {x : E} :
    HasFDerivAt A dA x ↔
      HasFDerivAt (fun y ↦ (A y).vec) ((vecCLM 𝕜 m n).comp dA) x := by
  simp only [HasFDerivAt, hasFDerivAtFilter_iff_isLittleOTVS]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ((vecCLM 𝕜 m n).isBigOTVS_fun_comp.trans_isLittleOTVS h).congr_left fun p ↦ ?_
    simp only [map_sub, ContinuousLinearMap.coe_comp, Function.comp_apply]
    rfl
  · refine ((vecCLE 𝕜 m n).symm.toContinuousLinearMap.isBigOTVS_fun_comp.trans_isLittleOTVS
      h).congr_left fun p ↦ ?_
    simp only [map_sub, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rfl

/-- Under `Matrix.Norms.Elementwise`, `Matrix.vecCLM 𝕜 m n` is an isometric embedding:
`‖vecCLM 𝕜 m n A‖ = ‖A‖`. -/
theorem norm_vecCLM_elementwise {𝕜 m n : Type*} [NontriviallyNormedField 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    open scoped Matrix.Norms.Elementwise in ‖vecCLM 𝕜 m n A‖ = ‖A‖ := by
  open scoped Matrix.Norms.Elementwise in
  rw [coe_vecCLM, ← coe_nnNorm A.vec, ← coe_nnNorm A, NNReal.coe_inj]
  simp only [nnNorm_def, Pi.nnNorm_def, vec]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ⟨j, i⟩ _ ↦ ?_
    exact le_trans (Finset.le_sup (f := fun j' ↦ ‖A i j'‖₊) (Finset.mem_univ j))
      (Finset.le_sup (f := fun i' ↦ Finset.univ.sup fun j' ↦ ‖A i' j'‖₊) (Finset.mem_univ i))
  · refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ ?_
    exact Finset.le_sup (f := fun ij : n × m ↦ ‖A ij.2 ij.1‖₊) (Finset.mem_univ (j, i))

/-- Under `Matrix.Norms.Frobenius`, the `ℓ²`-bundled vectorization `WithLp.toLp 2 (vecCLM 𝕜 m n A)`
preserves the Frobenius norm: `‖WithLp.toLp 2 (vecCLM 𝕜 m n A)‖ = ‖A‖`. -/
theorem norm_toLp_vecCLM_frobenius {𝕜 m n : Type*} [NontriviallyNormedField 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    open scoped Matrix.Norms.Frobenius in
      ‖WithLp.toLp 2 (vecCLM 𝕜 m n A)‖ = ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  congr 1
  simp only [vecCLM_apply, Real.rpow_two, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_comm

/-- Under `Matrix.Norms.Operator`, the supremum norm of `vecCLM 𝕜 m n A` is bounded above by the
`L∞` operator norm `‖A‖`. -/
theorem norm_vecCLM_le_linftyOp {𝕜 m n : Type*} [NontriviallyNormedField 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    open scoped Matrix.Norms.Operator in ‖vecCLM 𝕜 m n A‖ ≤ ‖A‖ := by
  open scoped Matrix.Norms.Operator in
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun ⟨j, i⟩ ↦ ?_
  exact Matrix.norm_apply_le_linfty_opNorm A i j

end MatrixNormBridges

/-! ### 2. Algebraic Kronecker–vectorization and commutation identities -/

section AlgebraicIdentities

/-- Right multiplication vectorizes as `(Bᵀ ⊗ₖ 1) *ᵥ X.vec` over any commutative semiring. -/
theorem vec_mul_right_eq_kronecker_mulVec {R l m n : Type*} [CommSemiring R] [Fintype l]
    [Fintype m] [DecidableEq l] (X : Matrix l m R) (B : Matrix m n R) :
    (X * B).vec = (Bᵀ ⊗ₖ (1 : Matrix l l R)) *ᵥ X.vec := by
  rw [kronecker_mulVec_vec, transpose_transpose, Matrix.one_mul]

/-- Rectangular Kronecker commutation intertwiner:
`kroneckerComm R p m * (A ⊗ₖ B) = (B ⊗ₖ A) * kroneckerComm R q n`. -/
theorem kroneckerComm_mul_kronecker {R m n p q : Type*} [CommSemiring R]
    [Fintype m] [Fintype p] [Fintype n] [Fintype q]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] [DecidableEq q]
    (A : Matrix m n R) (B : Matrix p q R) :
    kroneckerComm R p m * (A ⊗ₖ B) = (B ⊗ₖ A) * kroneckerComm R q n := by
  calc
    kroneckerComm R p m * (A ⊗ₖ B)
        = (kroneckerComm R p m * (A ⊗ₖ B)) * (kroneckerComm R n q * kroneckerComm R q n) := by
          rw [kroneckerComm_mul_self_swap, Matrix.mul_one]
    _ = (kroneckerComm R p m * (A ⊗ₖ B) * kroneckerComm R n q) * kroneckerComm R q n := by
          simp only [Matrix.mul_assoc]
    _ = (B ⊗ₖ A) * kroneckerComm R q n := by
          rw [kroneckerComm_mul_kronecker_mul]

/-- Specialization of `Matrix.kroneckerComm_mul_kronecker` for `1 ⊗ₖ M`:
`kroneckerComm R m m * ((1 : Matrix m m R) ⊗ₖ M) = (M ⊗ₖ 1) * kroneckerComm R n m`. -/
theorem kroneckerComm_mul_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n R) :
    kroneckerComm R m m * ((1 : Matrix m m R) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix m m R)) * kroneckerComm R n m :=
  kroneckerComm_mul_kronecker (1 : Matrix m m R) M

/-- Vectorization of the general congruence variation `Hᵀ * P * A + Aᵀ * P * H`
(without symmetry of `P`). -/
theorem vec_transpose_mul_mat_add_mul {R m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A H : Matrix n m R) (P : Matrix n n R) :
    (Hᵀ * P * A + Aᵀ * P * H).vec =
      (((1 : Matrix m m R) ⊗ₖ (Aᵀ * P)) +
        (((P * A)ᵀ ⊗ₖ (1 : Matrix m m R)) * kroneckerComm R n m)) *ᵥ H.vec := by
  rw [vec_add, add_mulVec, ← mulVec_mulVec, kroneckerComm_mulVec_vec,
    ← vec_mul_right_eq_kronecker_mulVec Hᵀ (P * A), Matrix.mul_assoc Hᵀ P A,
    ← vec_mul_eq_mulVec (Aᵀ * P) H, Matrix.mul_assoc Aᵀ P H, add_comm]

/-- Vectorization of the congruence variation `Hᵀ * P * A + Aᵀ * P * H` when `P` is symmetric:
it collapses to `((kroneckerComm R m m + 1) * (1 ⊗ₖ (Aᵀ * P))) *ᵥ H.vec`. -/
theorem vec_transpose_mul_add_mul_of_isSymm {R m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] (A H : Matrix n m R) {P : Matrix n n R}
    (hP : P.IsSymm) :
    (Hᵀ * P * A + Aᵀ * P * H).vec =
      ((kroneckerComm R m m + 1) * ((1 : Matrix m m R) ⊗ₖ (Aᵀ * P))) *ᵥ H.vec := by
  have htr : Hᵀ * P * A = (Aᵀ * P * H)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP.eq, transpose_transpose, Matrix.mul_assoc]
  rw [htr, vec_add, ← kroneckerComm_mulVec_vec (Aᵀ * P * H)]
  nth_rw 2 [← one_mulVec (Aᵀ * P * H).vec]
  rw [← add_mulVec, ← mulVec_mulVec, ← vec_mul_eq_mulVec (Aᵀ * P) H, Matrix.mul_assoc]

/-- Column-replicated vectorization of `A *ᵥ v`:
`(replicateCol ι (A *ᵥ v)).vec = (replicateRow ι v ⊗ₖ 1) *ᵥ A.vec`. -/
theorem vec_replicateCol_mulVec {R ι m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n R) (v : n → R) :
    (replicateCol ι (A *ᵥ v)).vec = (replicateRow ι v ⊗ₖ (1 : Matrix m m R)) *ᵥ A.vec := by
  rw [kronecker_mulVec_vec, Matrix.one_mul, transpose_replicateRow]
  ext ⟨k, i⟩
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Direct Kronecker row-extraction formula for `A *ᵥ v`:
`A *ᵥ v = ((replicateRow Unit v ⊗ₖ 1).submatrix (Prod.mk ()) id) *ᵥ A.vec`. -/
theorem mulVec_eq_submatrix_kronecker_mulVec {R m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n R) (v : n → R) :
    A *ᵥ v = ((replicateRow Unit v ⊗ₖ (1 : Matrix m m R)).submatrix (Prod.mk ()) id) *ᵥ A.vec := by
  ext i
  have h := congrFun (vec_replicateCol_mulVec (ι := Unit) A v) ((), i)
  simp only [vec, replicateCol_apply, mulVec, dotProduct, Fintype.sum_prod_type] at h ⊢
  exact h

end AlgebraicIdentities

/-! ### 3. Fréchet differential calculus of `Matrix.vec` -/

section LinearAndProduct

variable {𝕜 E ι l m n : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Constant matrix maps have zero vectorized Fréchet derivative. -/
theorem hasFDerivAt_vec_const (C : Matrix m n 𝕜) (x : E) :
    HasFDerivAt (fun _ : E ↦ C.vec) (0 : E →L[𝕜] (n × m → 𝕜)) x :=
  hasFDerivAt_const C.vec x

/-- Vectorized Fréchet derivative of a sum of matrix-valued maps. -/
theorem hasFDerivAt_vec_add [Finite m] [Finite n]
    {A B : E → Matrix m n 𝕜} {dA dB : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x)
    (hB : HasFDerivAt (fun y ↦ (B y).vec) dB x) :
    HasFDerivAt (fun y ↦ (A y + B y).vec) (dA + dB) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  simpa only [vec_add] using! hA.fun_add hB

/-- Vectorized Fréchet derivative of a difference of matrix-valued maps. -/
theorem hasFDerivAt_vec_sub [Finite m] [Finite n]
    {A B : E → Matrix m n 𝕜} {dA dB : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x)
    (hB : HasFDerivAt (fun y ↦ (B y).vec) dB x) :
    HasFDerivAt (fun y ↦ (A y - B y).vec) (dA - dB) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  simpa only [vec_sub] using! hA.fun_sub hB

/-- Vectorized Fréchet derivative of the negation of a matrix-valued map. -/
theorem hasFDerivAt_vec_neg [Finite m] [Finite n]
    {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) :
    HasFDerivAt (fun y ↦ (-A y).vec) (-dA) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  simpa only [vec_neg] using! hA.fun_neg

/-- Vectorized Fréchet derivative of a constant scalar multiple of a matrix-valued map. -/
theorem hasFDerivAt_vec_const_smul [Finite m] [Finite n]
    (c : 𝕜) {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) :
    HasFDerivAt (fun y ↦ (c • A y).vec) (c • dA) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  simpa only [vec_smul] using! hA.const_smul c

/-- Vectorized Fréchet derivative of a scalar-valued function times a matrix-valued map. -/
theorem hasFDerivAt_vec_smul [Finite m] [Finite n]
    {c : E → 𝕜} {A : E → Matrix m n 𝕜} {dc : E →L[𝕜] 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hc : HasFDerivAt c dc x) (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) :
    HasFDerivAt (fun y ↦ (c y • A y).vec) (c x • dA + dc.smulRight (A x).vec) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  simpa only [vec_smul] using! hc.fun_smul hA

/-- Vectorized Fréchet derivative of a finite sum of matrix-valued maps. -/
theorem hasFDerivAt_vec_sum [Finite m] [Finite n]
    (s : Finset ι) {A : ι → E → Matrix m n 𝕜} {dA : ι → E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : ∀ i ∈ s, HasFDerivAt (fun y ↦ (A i y).vec) (dA i) x) :
    HasFDerivAt (fun y ↦ (∑ i ∈ s, A i y).vec) (∑ i ∈ s, dA i) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  simpa only [vec_sum] using! HasFDerivAt.fun_sum hA

variable [CompleteSpace 𝕜]

/-- **Vectorized transpose differential**: if `HasFDerivAt (fun y ↦ (A y).vec) dA x`, then
`HasFDerivAt (fun y ↦ (A y)ᵀ.vec)`
`((kroneckerComm 𝕜 m n).mulVecLin.toContinuousLinearMap.comp dA) x`.
-/
theorem hasFDerivAt_vec_transpose [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) :
    HasFDerivAt (fun y ↦ (A y)ᵀ.vec)
      ((kroneckerComm 𝕜 m n).mulVecLin.toContinuousLinearMap.comp dA) x := by
  have hcomp :
      (fun y ↦ (A y)ᵀ.vec) =
        fun y ↦ (kroneckerComm 𝕜 m n).mulVecLin.toContinuousLinearMap ((A y).vec) := by
    ext y ij
    exact congrFun (kroneckerComm_mulVec_vec (A y)).symm ij
  rw [hcomp]
  exact (kroneckerComm 𝕜 m n).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x hA

/-- Exact `fderiv` identity for matrix transposition:
`fderiv 𝕜 (fun y ↦ (A y)ᵀ.vec) x` equals
`(kroneckerComm 𝕜 m n).mulVecLin.toContinuousLinearMap.comp (fderiv 𝕜 (fun y ↦ (A y).vec) x)`. -/
theorem fderiv_vec_transpose [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : E → Matrix m n 𝕜} {x : E} (hA : DifferentiableAt 𝕜 (fun y ↦ (A y).vec) x) :
    fderiv 𝕜 (fun y ↦ (A y)ᵀ.vec) x =
      (kroneckerComm 𝕜 m n).mulVecLin.toContinuousLinearMap.comp
        (fderiv 𝕜 (fun y ↦ (A y).vec) x) :=
  (hasFDerivAt_vec_transpose hA.hasFDerivAt).fderiv

/-- **Vectorized matrix product differential**:
`d vec(A B) = ((B x)ᵀ ⊗ₖ 1) d vec(A) + (1 ⊗ₖ A x) d vec(B)`. -/
theorem hasFDerivAt_vec_mul [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq n]
    {A : E → Matrix l m 𝕜} {B : E → Matrix m n 𝕜}
    {dA : E →L[𝕜] (m × l → 𝕜)} {dB : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x)
    (hB : HasFDerivAt (fun y ↦ (B y).vec) dB x) :
    HasFDerivAt (fun y ↦ (A y * B y).vec)
      ((((B x)ᵀ ⊗ₖ (1 : Matrix l l 𝕜)).mulVecLin.toContinuousLinearMap.comp dA) +
        (((1 : Matrix n n 𝕜) ⊗ₖ (A x)).mulVecLin.toContinuousLinearMap.comp dB)) x := by
  rw [hasFDerivAt_vec_iff]
  intro i j
  have hsum :
      HasFDerivAt (fun y ↦ ∑ k : m, A y i k * B y k j)
        (∑ k : m,
          (A x i k • ((ContinuousLinearMap.proj (j, k)).comp dB) +
            B x k j • ((ContinuousLinearMap.proj (k, i)).comp dA))) x :=
    HasFDerivAt.fun_sum fun k _ ↦
      (hasFDerivAt_entry_of_vec hA i k).mul (hasFDerivAt_entry_of_vec hB k j)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.add_apply]
  have h1 :
      (((B x)ᵀ ⊗ₖ (1 : Matrix l l 𝕜)) *ᵥ dA v) (j, i) =
        ∑ k : m, B x k j * dA v (k, i) := by
    let dAmat : Matrix l m 𝕜 := Matrix.of fun i' k' ↦ dA v (k', i')
    have hdA : dAmat.vec = dA v := rfl
    have hvec := congrFun (vec_mul_right_eq_kronecker_mulVec dAmat (B x)) (j, i)
    rw [hdA] at hvec
    simpa [dAmat, Matrix.mul_apply, mul_comm] using hvec.symm
  have h2 :
      (((1 : Matrix n n 𝕜) ⊗ₖ (A x)) *ᵥ dB v) (j, i) =
        ∑ k : m, A x i k * dB v (j, k) := by
    let dBmat : Matrix m n 𝕜 := Matrix.of fun k' j' ↦ dB v (j', k')
    have hdB : dBmat.vec = dB v := rfl
    have hvec := congrFun (vec_mul_eq_mulVec (A x) dBmat) (j, i)
    rw [hdB] at hvec
    simpa [dBmat, Matrix.mul_apply] using hvec.symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Vectorized Fréchet derivative of right multiplication by a constant matrix `B`. -/
theorem hasFDerivAt_vec_mul_const [Fintype l] [Fintype m] [DecidableEq l]
    {A : E → Matrix l m 𝕜} {dA : E →L[𝕜] (m × l → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) (B : Matrix m n 𝕜) :
    HasFDerivAt (fun y ↦ (A y * B).vec)
      ((Bᵀ ⊗ₖ (1 : Matrix l l 𝕜)).mulVecLin.toContinuousLinearMap.comp dA) x := by
  have hcomp :
      (fun y ↦ (A y * B).vec) =
        fun y ↦ (Bᵀ ⊗ₖ (1 : Matrix l l 𝕜)).mulVecLin.toContinuousLinearMap ((A y).vec) := by
    ext y ij
    exact congrFun (vec_mul_right_eq_kronecker_mulVec (A y) B) ij
  rw [hcomp]
  exact (Bᵀ ⊗ₖ (1 : Matrix l l 𝕜)).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x hA

/-- Vectorized Fréchet derivative of left multiplication by a constant matrix `C`. -/
theorem hasFDerivAt_vec_const_mul [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix l m 𝕜) {B : E → Matrix m n 𝕜} {dB : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hB : HasFDerivAt (fun y ↦ (B y).vec) dB x) :
    HasFDerivAt (fun y ↦ (C * B y).vec)
      (((1 : Matrix n n 𝕜) ⊗ₖ C).mulVecLin.toContinuousLinearMap.comp dB) x := by
  have hcomp :
      (fun y ↦ (C * B y).vec) =
        fun y ↦ ((1 : Matrix n n 𝕜) ⊗ₖ C).mulVecLin.toContinuousLinearMap ((B y).vec) := by
    ext y ij
    exact congrFun (vec_mul_eq_mulVec C (B y)) ij
  rw [hcomp]
  exact ((1 : Matrix n n 𝕜) ⊗ₖ C).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x hB

/-- Exact `fderiv` identity for vectorized matrix multiplication. -/
theorem fderiv_vec_mul [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq n]
    {A : E → Matrix l m 𝕜} {B : E → Matrix m n 𝕜} {x : E}
    (hA : DifferentiableAt 𝕜 (fun y ↦ (A y).vec) x)
    (hB : DifferentiableAt 𝕜 (fun y ↦ (B y).vec) x) :
    fderiv 𝕜 (fun y ↦ (A y * B y).vec) x =
      (((B x)ᵀ ⊗ₖ (1 : Matrix l l 𝕜)).mulVecLin.toContinuousLinearMap.comp
          (fderiv 𝕜 (fun y ↦ (A y).vec) x)) +
        (((1 : Matrix n n 𝕜) ⊗ₖ (A x)).mulVecLin.toContinuousLinearMap.comp
          (fderiv 𝕜 (fun y ↦ (B y).vec) x)) :=
  (hasFDerivAt_vec_mul hA.hasFDerivAt hB.hasFDerivAt).fderiv

/-- Column-replicated vectorized differential of `y ↦ A y *ᵥ v` for a constant vector `v`:
`d vec(replicateCol ι (A *ᵥ v)) = (replicateRow ι v ⊗ₖ 1) d vec(A)`. -/
theorem hasFDerivAt_replicateCol_mulVec_const [Fintype m] [Fintype n] [DecidableEq m]
    (ι : Type*) {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) (v : n → 𝕜) :
    HasFDerivAt (fun y ↦ (replicateCol ι (A y *ᵥ v)).vec)
      ((replicateRow ι v ⊗ₖ (1 : Matrix m m 𝕜)).mulVecLin.toContinuousLinearMap.comp dA) x := by
  have hcomp :
      (fun y ↦ (replicateCol ι (A y *ᵥ v)).vec) =
        fun y ↦ (replicateRow ι v ⊗ₖ (1 : Matrix m m 𝕜)).mulVecLin.toContinuousLinearMap
          ((A y).vec) := by
    ext y ⟨k, i⟩
    exact congrFun (vec_replicateCol_mulVec (ι := ι) (A y) v) (k, i)
  rw [hcomp]
  exact (replicateRow ι v ⊗ₖ (1 : Matrix m m 𝕜)).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x
    hA

/-- Direct Fréchet derivative of `y ↦ A y *ᵥ v` for a constant vector `v`. -/
theorem hasFDerivAt_mulVec_const [Fintype m] [Fintype n] [DecidableEq m]
    {A : E → Matrix m n 𝕜} {dA : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) (v : n → 𝕜) :
    HasFDerivAt (fun y ↦ A y *ᵥ v)
      (((replicateRow Unit v ⊗ₖ
          (1 : Matrix m m 𝕜)).submatrix (Prod.mk ()) id).mulVecLin.toContinuousLinearMap.comp
        dA) x := by
  have hcomp :
      (fun y ↦ A y *ᵥ v) =
        fun y ↦
          ((replicateRow Unit v ⊗ₖ (1 : Matrix m m 𝕜)).submatrix (Prod.mk ())
            id).mulVecLin.toContinuousLinearMap ((A y).vec) := by
    ext y i
    exact congrFun (mulVec_eq_submatrix_kronecker_mulVec (A y) v) i
  rw [hcomp]
  exact ((replicateRow Unit v ⊗ₖ (1 : Matrix m m 𝕜)).submatrix (Prod.mk ())
    id).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x hA

/-- Product rule for `y ↦ A y *ᵥ v y` in terms of `d vec(A)` and `dv`. -/
theorem hasFDerivAt_mulVec [Fintype m] [Fintype n] [DecidableEq m]
    {A : E → Matrix m n 𝕜} {v : E → n → 𝕜}
    {dA : E →L[𝕜] (n × m → 𝕜)} {dv : E →L[𝕜] (n → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) (hv : HasFDerivAt v dv x) :
    HasFDerivAt (fun y ↦ A y *ᵥ v y)
      ((((replicateRow Unit (v x) ⊗ₖ (1 : Matrix m m 𝕜)).submatrix (Prod.mk ())
          id).mulVecLin.toContinuousLinearMap.comp dA) +
        ((A x).mulVecLin.toContinuousLinearMap.comp dv)) x := by
  rw [hasFDerivAt_pi']
  intro i
  have hsum :
      HasFDerivAt (fun y ↦ ∑ j : n, A y i j * v y j)
        (∑ j : n,
          (A x i j • ((ContinuousLinearMap.proj j).comp dv) +
            v x j • ((ContinuousLinearMap.proj (j, i)).comp dA))) x :=
    HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_entry_of_vec hA i j).mul (hasFDerivAt_pi'.mp hv j)
  refine hsum.congr_fderiv ?_
  ext w
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.add_apply]
  have hleft :
      (((replicateRow Unit (v x) ⊗ₖ (1 : Matrix m m 𝕜)).submatrix (Prod.mk ()) id) *ᵥ dA w) i =
        ∑ j : n, v x j * dA w (j, i) := by
    let dAmat : Matrix m n 𝕜 := Matrix.of fun i' j' ↦ dA w (j', i')
    have hdA : dAmat.vec = dA w := rfl
    have hmv := congrFun (mulVec_eq_submatrix_kronecker_mulVec dAmat (v x)) i
    rw [hdA] at hmv
    simpa [dAmat, mulVec, dotProduct, mul_comm] using hmv.symm
  have hright : ((A x) *ᵥ dv w) i = ∑ j : n, A x i j * dv w j := rfl
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end LinearAndProduct

/-! ### 4. Quadratic congruence differentials -/

section QuadraticCongruence

variable {𝕜 E m n : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype m] [Fintype n] [DecidableEq m]

/-- **General quadratic congruence differential**:
`d vec(Aᵀ * P * A) = ((1_m ⊗ Aᵀ P) + ((P A)ᵀ ⊗ 1_m) K_{n,m}) d vec(A) + (Aᵀ ⊗ Aᵀ) d vec(P)`.
-/
theorem hasFDerivAt_vec_transpose_mul_mul [DecidableEq n]
    {A : E → Matrix n m 𝕜} {P : E → Matrix n n 𝕜}
    {dA : E →L[𝕜] (m × n → 𝕜)} {dP : E →L[𝕜] (n × n → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x)
    (hP : HasFDerivAt (fun y ↦ (P y).vec) dP x) :
    HasFDerivAt (fun y ↦ ((A y)ᵀ * P y * A y).vec)
      (((((1 : Matrix m m 𝕜) ⊗ₖ ((A x)ᵀ * P x)) +
            (((P x * A x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) *
              kroneckerComm 𝕜 n m)).mulVecLin.toContinuousLinearMap.comp dA) +
        (((A x)ᵀ ⊗ₖ (A x)ᵀ).mulVecLin.toContinuousLinearMap.comp dP)) x := by
  have hAt : HasFDerivAt (fun y ↦ (A y)ᵀ.vec)
      ((kroneckerComm 𝕜 n m).mulVecLin.toContinuousLinearMap.comp dA) x :=
    hasFDerivAt_vec_transpose hA
  have hAtP : HasFDerivAt (fun y ↦ ((A y)ᵀ * P y).vec)
      ((((P x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)).mulVecLin.toContinuousLinearMap.comp
          ((kroneckerComm 𝕜 n m).mulVecLin.toContinuousLinearMap.comp dA)) +
        (((1 : Matrix n n 𝕜) ⊗ₖ (A x)ᵀ).mulVecLin.toContinuousLinearMap.comp dP)) x :=
    hasFDerivAt_vec_mul hAt hP
  have hprod := hasFDerivAt_vec_mul hAtP hA
  refine hprod.congr_fderiv ?_
  ext w ij
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec_add, Matrix.add_mulVec,
    Pi.add_apply]
  have hterm1 :
      ((A x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) *ᵥ (((P x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) *ᵥ
          (kroneckerComm 𝕜 n m *ᵥ dA w)) =
        (((P x * A x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) * kroneckerComm 𝕜 n m) *ᵥ dA w := by
    rw [mulVec_mulVec (kroneckerComm 𝕜 n m *ᵥ dA w), ← mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.transpose_mul, mulVec_mulVec]
  have hterm2 :
      ((A x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) *ᵥ (((1 : Matrix n n 𝕜) ⊗ₖ (A x)ᵀ) *ᵥ dP w) =
        ((A x)ᵀ ⊗ₖ (A x)ᵀ) *ᵥ dP w := by
    rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hterm1, hterm2]
  ring

/-- **Symmetric quadratic congruence differential**: when `(P x).IsSymm`,
`d vec(Aᵀ * P * A) = (K_{m,m} + 1)(I_m ⊗ Aᵀ P) d vec(A) + (Aᵀ ⊗ Aᵀ) d vec(P)`. -/
theorem hasFDerivAt_vec_transpose_mul_mul_of_isSymm
    {A : E → Matrix n m 𝕜} {P : E → Matrix n n 𝕜}
    {dA : E →L[𝕜] (m × n → 𝕜)} {dP : E →L[𝕜] (n × n → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x)
    (hP : HasFDerivAt (fun y ↦ (P y).vec) dP x) (hPsym : (P x).IsSymm) :
    HasFDerivAt (fun y ↦ ((A y)ᵀ * P y * A y).vec)
      ((((kroneckerComm 𝕜 m m + 1) *
            ((1 : Matrix m m 𝕜) ⊗ₖ ((A x)ᵀ * P x))).mulVecLin.toContinuousLinearMap.comp dA) +
        (((A x)ᵀ ⊗ₖ (A x)ᵀ).mulVecLin.toContinuousLinearMap.comp dP)) x := by
  classical
  refine (hasFDerivAt_vec_transpose_mul_mul hA hP).congr_fderiv ?_
  ext w ij
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
  have h1 :
      (((1 : Matrix m m 𝕜) ⊗ₖ ((A x)ᵀ * P x)) +
          (((P x * A x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) * kroneckerComm 𝕜 n m)) *ᵥ dA w =
        ((kroneckerComm 𝕜 m m + 1) * ((1 : Matrix m m 𝕜) ⊗ₖ ((A x)ᵀ * P x))) *ᵥ dA w := by
    rw [Matrix.transpose_mul, hPsym.eq, ← kroneckerComm_mul_one_kronecker ((A x)ᵀ * P x),
      Matrix.add_mulVec, add_comm, Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec]
  exact congrFun (congrArg (· + (((A x)ᵀ ⊗ₖ (A x)ᵀ) *ᵥ dP w)) h1) ij

/-- Symmetric quadratic congruence differential with constant symmetric matrix `P`:
`d vec(Aᵀ * P * A) = (K_{m,m} + 1)(I_m ⊗ Aᵀ P) d vec(A)`. -/
theorem hasFDerivAt_vec_transpose_mul_const_mul_of_isSymm
    {A : E → Matrix n m 𝕜} {dA : E →L[𝕜] (m × n → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) {P : Matrix n n 𝕜} (hPsym : P.IsSymm) :
    HasFDerivAt (fun y ↦ ((A y)ᵀ * P * A y).vec)
      (((kroneckerComm 𝕜 m m + 1) *
          ((1 : Matrix m m 𝕜) ⊗ₖ ((A x)ᵀ * P))).mulVecLin.toContinuousLinearMap.comp dA) x := by
  simpa only [ContinuousLinearMap.comp_zero, add_zero] using
    hasFDerivAt_vec_transpose_mul_mul_of_isSymm hA (hasFDerivAt_vec_const P x) hPsym

/-- Gram matrix differential `d vec(Aᵀ * A) = (K_{m,m} + 1)(I_m ⊗ Aᵀ) d vec(A)`. -/
theorem hasFDerivAt_vec_transpose_mul_self
    {A : E → Matrix n m 𝕜} {dA : E →L[𝕜] (m × n → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) :
    HasFDerivAt (fun y ↦ ((A y)ᵀ * A y).vec)
      (((kroneckerComm 𝕜 m m + 1) *
          ((1 : Matrix m m 𝕜) ⊗ₖ (A x)ᵀ)).mulVecLin.toContinuousLinearMap.comp dA) x := by
  classical
  simpa only [Matrix.mul_one] using
    hasFDerivAt_vec_transpose_mul_const_mul_of_isSymm hA (isSymm_one (α := 𝕜) (n := n))

end QuadraticCongruence

/-! ### 5. Matrix inverse, inverse-product gain, Hadamard, and diagonal inverse differentials -/

section InverseAndHadamard

variable {𝕜 E m n : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section InvSection

variable [CompleteSpace 𝕜] [Fintype m] [DecidableEq m]

/-- **Matrix inverse differential**: if `IsUnit (A x)` and `HasFDerivAt (fun y ↦ (A y).vec) dA x`,
then `HasFDerivAt (fun y ↦ (A y)⁻¹.vec)`
`(-(((A x)⁻¹ᵀ ⊗ₖ (A x)⁻¹).mulVecLin.toContinuousLinearMap.comp dA)) x`. -/
theorem hasFDerivAt_vec_inv {A : E → Matrix m m 𝕜} {dA : E →L[𝕜] (m × m → 𝕜)} {x : E}
    (hA_unit : IsUnit (A x)) (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) :
    HasFDerivAt (fun y ↦ (A y)⁻¹.vec)
      (-(((A x)⁻¹ᵀ ⊗ₖ (A x)⁻¹).mulVecLin.toContinuousLinearMap.comp dA)) x := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨u, hu⟩ := hA_unit
  have hL : (vecCLM 𝕜 m m).comp (vecCLE 𝕜 m m).symm.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (m × m → 𝕜) := by
    ext v ij
    simp
  have hA_mat : HasFDerivAt A ((vecCLE 𝕜 m m).symm.toContinuousLinearMap.comp dA) x :=
    (hasFDerivAt_vec_iff_matrix (𝕜 := 𝕜) (A := A)).mpr (by
      simpa only [← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.id_comp] using hA)
  have hinv_at :
      HasFDerivAt Ring.inverse
        (-(ContinuousLinearMap.mulLeftRight 𝕜 (Matrix m m 𝕜) (A x)⁻¹ (A x)⁻¹)) (A x) := by
    simpa only [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
      hasFDerivAt_ringInverse (𝕜 := 𝕜) u
  have hinv_mat :
      HasFDerivAt (fun y ↦ (A y)⁻¹)
        ((-(ContinuousLinearMap.mulLeftRight 𝕜 (Matrix m m 𝕜) (A x)⁻¹ (A x)⁻¹)).comp
          ((vecCLE 𝕜 m m).symm.toContinuousLinearMap.comp dA)) x := by
    simpa only [Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse] using
      hinv_at.comp x hA_mat
  have hinv_vec :
      HasFDerivAt (fun y ↦ (A y)⁻¹.vec)
        ((vecCLM 𝕜 m m).comp
          ((-(ContinuousLinearMap.mulLeftRight 𝕜 (Matrix m m 𝕜) (A x)⁻¹ (A x)⁻¹)).comp
            ((vecCLE 𝕜 m m).symm.toContinuousLinearMap.comp dA))) x :=
    hasFDerivAt_vec_iff_matrix.mp hinv_mat
  refine hinv_vec.congr_fderiv ?_
  ext v ij
  have hkron :=
    congrFun (kronecker_mulVec_vec (A x)⁻¹ ((vecCLE 𝕜 m m).symm (dA v)) (A x)⁻¹ᵀ) ij
  rw [transpose_transpose] at hkron
  change (-((A x)⁻¹ * (vecCLE 𝕜 m m).symm (dA v) * (A x)⁻¹)).vec ij =
    -(((A x)⁻¹ᵀ ⊗ₖ (A x)⁻¹) *ᵥ dA v) ij
  rw [vec_neg, Pi.neg_apply]
  exact congrArg Neg.neg hkron.symm

/-- Matrix inverse differential under `(A x).det ≠ 0`. -/
theorem hasFDerivAt_vec_inv_of_det_ne_zero {A : E → Matrix m m 𝕜} {dA : E →L[𝕜] (m × m → 𝕜)}
    {x : E} (hdet : (A x).det ≠ 0) (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x) :
    HasFDerivAt (fun y ↦ (A y)⁻¹.vec)
      (-(((A x)⁻¹ᵀ ⊗ₖ (A x)⁻¹).mulVecLin.toContinuousLinearMap.comp dA)) x :=
  hasFDerivAt_vec_inv ((Matrix.isUnit_iff_isUnit_det (A x)).mpr (isUnit_iff_ne_zero.mpr hdet)) hA

/-- Exact `fderiv` identity for matrix inversion at a unit `A x`. -/
theorem fderiv_vec_inv {A : E → Matrix m m 𝕜} {x : E} (hA_unit : IsUnit (A x))
    (hA : DifferentiableAt 𝕜 (fun y ↦ (A y).vec) x) :
    fderiv 𝕜 (fun y ↦ (A y)⁻¹.vec) x =
      -(((A x)⁻¹ᵀ ⊗ₖ (A x)⁻¹).mulVecLin.toContinuousLinearMap.comp
        (fderiv 𝕜 (fun y ↦ (A y).vec) x)) :=
  (hasFDerivAt_vec_inv hA_unit hA.hasFDerivAt).fderiv

/-- Inverse-product differential
`d vec(Q⁻¹ * R) = (1_n ⊗ Q⁻¹) ((-(Q⁻¹ R)ᵀ ⊗ 1_m) d vec(Q) + d vec(R))`. -/
theorem hasFDerivAt_vec_inv_mul [Fintype n] [DecidableEq n]
    {Q : E → Matrix m m 𝕜} {R : E → Matrix m n 𝕜}
    {dQ : E →L[𝕜] (m × m → 𝕜)} {dR : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hQ_unit : IsUnit (Q x))
    (hQ : HasFDerivAt (fun y ↦ (Q y).vec) dQ x)
    (hR : HasFDerivAt (fun y ↦ (R y).vec) dR x) :
    HasFDerivAt (fun y ↦ ((Q y)⁻¹ * R y).vec)
      (((1 : Matrix n n 𝕜) ⊗ₖ (Q x)⁻¹).mulVecLin.toContinuousLinearMap.comp
        ((((-(Q x)⁻¹ * R x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)).mulVecLin.toContinuousLinearMap.comp dQ) +
          dR)) x := by
  have hprod := hasFDerivAt_vec_mul (hasFDerivAt_vec_inv hQ_unit hQ) hR
  refine hprod.congr_fderiv ?_
  ext w ij
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec_add, Pi.add_apply,
    FunLike.coe_neg, Pi.neg_apply]
  have hleft :
      ((R x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) *ᵥ (-(((Q x)⁻¹ᵀ ⊗ₖ (Q x)⁻¹) *ᵥ dQ w)) =
        ((1 : Matrix n n 𝕜) ⊗ₖ (Q x)⁻¹) *ᵥ
          (((-(Q x)⁻¹ * R x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)) *ᵥ dQ w) := by
    rw [Matrix.mulVec_neg, mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, ← neg_mulVec]
    symm
    rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.transpose_neg, Matrix.transpose_mul]
    have hneg :
        (-((R x)ᵀ * (Q x)⁻¹ᵀ)) ⊗ₖ (Q x)⁻¹ = -(((R x)ᵀ * (Q x)⁻¹ᵀ) ⊗ₖ (Q x)⁻¹) := by
      ext a b
      simp [kroneckerMap_apply]
    rw [hneg]
  exact congrFun (congrArg (· + (((1 : Matrix n n 𝕜) ⊗ₖ (Q x)⁻¹) *ᵥ dR w)) hleft) ij

/-- **Feedback-gain inverse-product differential** for `Gain = -Q⁻¹ * R`:
`d vec(-Q⁻¹ * R) = -(1_n ⊗ Q⁻¹) ((-(Q⁻¹ R)ᵀ ⊗ 1_m) d vec(Q) + d vec(R))`. -/
theorem hasFDerivAt_vec_neg_inv_mul [Fintype n] [DecidableEq n]
    {Q : E → Matrix m m 𝕜} {R : E → Matrix m n 𝕜}
    {dQ : E →L[𝕜] (m × m → 𝕜)} {dR : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hQ_unit : IsUnit (Q x))
    (hQ : HasFDerivAt (fun y ↦ (Q y).vec) dQ x)
    (hR : HasFDerivAt (fun y ↦ (R y).vec) dR x) :
    HasFDerivAt (fun y ↦ (-(Q y)⁻¹ * R y).vec)
      (-(((1 : Matrix n n 𝕜) ⊗ₖ (Q x)⁻¹).mulVecLin.toContinuousLinearMap.comp
        ((((-(Q x)⁻¹ * R x)ᵀ ⊗ₖ (1 : Matrix m m 𝕜)).mulVecLin.toContinuousLinearMap.comp dQ) +
          dR))) x := by
  have hneg := (hasFDerivAt_vec_inv_mul hQ_unit hQ hR).neg
  simpa only [← vec_neg, Matrix.neg_mul] using! hneg

end InvSection

section HadamardAndDiagonal

/-- **Vectorized Hadamard product differential**:
`d vec(A ⊙ B) = diag(vec B) d vec(A) + diag(vec A) d vec(B)`. -/
theorem hasFDerivAt_vec_hadamard [CompleteSpace 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A B : E → Matrix m n 𝕜} {dA dB : E →L[𝕜] (n × m → 𝕜)} {x : E}
    (hA : HasFDerivAt (fun y ↦ (A y).vec) dA x)
    (hB : HasFDerivAt (fun y ↦ (B y).vec) dB x) :
    HasFDerivAt (fun y ↦ (A y ⊙ B y).vec)
      ((diagonal (B x).vec).mulVecLin.toContinuousLinearMap.comp dA +
        (diagonal (A x).vec).mulVecLin.toContinuousLinearMap.comp dB) x := by
  rw [hasFDerivAt_vec_iff]
  intro i j
  have hmul := (hasFDerivAt_entry_of_vec hA i j).mul (hasFDerivAt_entry_of_vec hB i j)
  refine hmul.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    mulVecLin_apply]
  have hm1 : (diagonal (B x).vec *ᵥ dA w) (j, i) = (B x).vec (j, i) * dA w (j, i) := by
    simp [mulVec_diagonal]
  have hm2 : (diagonal (A x).vec *ᵥ dB w) (j, i) = (A x).vec (j, i) * dB w (j, i) := by
    simp [mulVec_diagonal]
  change A x i j * dB w (j, i) + B x i j * dA w (j, i) =
    (diagonal (B x).vec *ᵥ dA w) (j, i) + (diagonal (A x).vec *ᵥ dB w) (j, i)
  rw [hm1, hm2]
  simp only [vec]
  ring

/-- Pointwise reciprocal differential on `n → 𝕜`:
`d (fun y i ↦ (g y i)⁻¹) = diag(fun i ↦ -((g x i) ^ 2)⁻¹) dg`. -/
theorem hasFDerivAt_fun_inv_pi [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    {g : E → n → 𝕜} {dg : E →L[𝕜] (n → 𝕜)} {x : E}
    (hg : HasFDerivAt g dg x) (hne : ∀ i, g x i ≠ 0) :
    HasFDerivAt (fun y i ↦ (g y i)⁻¹)
      ((diagonal fun i ↦ -((g x i) ^ 2)⁻¹).mulVecLin.toContinuousLinearMap.comp dg) x := by
  rw [hasFDerivAt_pi']
  intro i
  have hi := (hasFDerivAt_inv (hne i)).comp x (hasFDerivAt_pi'.mp hg i)
  refine hi.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec_diagonal]
  ring

/-- Pointwise inverse-square differential on `n → 𝕜`:
`d (fun y i ↦ ((g y i) ^ 2)⁻¹) = diag(fun i ↦ -(2 : 𝕜) * ((g x i) ^ 3)⁻¹) dg`. -/
theorem hasFDerivAt_fun_inv_sq_pi [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    {g : E → n → 𝕜} {dg : E →L[𝕜] (n → 𝕜)} {x : E}
    (hg : HasFDerivAt g dg x) (hne : ∀ i, g x i ≠ 0) :
    HasFDerivAt (fun y i ↦ ((g y i) ^ 2)⁻¹)
      ((diagonal fun i ↦ -(2 : 𝕜) * ((g x i) ^ 3)⁻¹).mulVecLin.toContinuousLinearMap.comp
        dg) x := by
  have hinv := hasFDerivAt_fun_inv_pi hg hne
  rw [hasFDerivAt_pi']
  intro i
  have hi := (hasFDerivAt_pi'.mp hinv i).mul (hasFDerivAt_pi'.mp hinv i)
  have heq : (fun y ↦ ((g y i) ^ 2)⁻¹) = fun y ↦ (g y i)⁻¹ * (g y i)⁻¹ := by
    ext y; rw [sq, mul_inv]
  rw [heq]
  refine hi.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    mulVecLin_apply, mulVec_diagonal]
  have hgi := hne i
  field_simp [hgi]
  ring

/-- Pointwise `(-2 : ℤ)`-power differential on `n → 𝕜`:
`d (fun y i ↦ (g y i) ^ (-2 : ℤ)) = diag(fun i ↦ -(2 : 𝕜) * ((g x i) ^ 3)⁻¹) dg`. -/
theorem hasFDerivAt_fun_zpow_neg_two_pi [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    {g : E → n → 𝕜} {dg : E →L[𝕜] (n → 𝕜)} {x : E}
    (hg : HasFDerivAt g dg x) (hne : ∀ i, g x i ≠ 0) :
    HasFDerivAt (fun y i ↦ (g y i) ^ (-2 : ℤ))
      ((diagonal fun i ↦ -(2 : 𝕜) * ((g x i) ^ 3)⁻¹).mulVecLin.toContinuousLinearMap.comp
        dg) x := by
  have heq : (fun y i ↦ (g y i) ^ (-2 : ℤ)) = fun y i ↦ ((g y i) ^ 2)⁻¹ := by
    ext y i
    exact zpow_negSucc (g y i) 1
  rw [heq]
  exact hasFDerivAt_fun_inv_sq_pi hg hne

/-- Vectorized Fréchet derivative of `y ↦ (diagonal (g y)).vec`. -/
theorem hasFDerivAt_vec_diagonal [Finite n] [DecidableEq n]
    {g : E → n → 𝕜} {dg : E →L[𝕜] (n → 𝕜)} {x : E} (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y ↦ (diagonal (g y)).vec) ((vecDiagonalCLM 𝕜 n).comp dg) x := by
  have := Fintype.ofFinite n
  have hcomp : (fun y ↦ (diagonal (g y)).vec) = fun y ↦ vecDiagonalCLM 𝕜 n (g y) :=
    funext fun y ↦ (vecDiagonalCLM_eq_vec 𝕜 n (g y)).symm
  rw [hcomp]
  exact (vecDiagonalCLM 𝕜 n).hasFDerivAt.comp x hg

/-- Vectorized Fréchet derivative of the diagonal matrix inverse `y ↦ (diagonal (g y))⁻¹.vec`. -/
theorem hasFDerivAt_vec_inv_diagonal [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    {g : E → n → 𝕜} {dg : E →L[𝕜] (n → 𝕜)} {x : E}
    (hg : HasFDerivAt g dg x) (hne : ∀ i, g x i ≠ 0) :
    HasFDerivAt (fun y ↦ (diagonal (g y))⁻¹.vec)
      ((vecDiagonalCLM 𝕜 n).comp
        ((diagonal fun i ↦ -((g x i) ^ 2)⁻¹).mulVecLin.toContinuousLinearMap.comp dg)) x := by
  open scoped Topology in
  have hne_nhds : ∀ᶠ y in 𝓝 x, ∀ i, g y i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      (continuousAt_pi.mp hg.continuousAt i).preimage_mem_nhds (isOpen_ne.mem_nhds (hne i))
  open scoped Topology in
  have hev : (fun y ↦ (diagonal (g y))⁻¹.vec) =ᶠ[𝓝 x]
      fun y ↦ (diagonal fun i ↦ (g y i)⁻¹).vec := by
    filter_upwards [hne_nhds] with y hy
    let u : (n → 𝕜)ˣ :=
      ⟨g y, fun i ↦ (g y i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hy i),
        funext fun i ↦ inv_mul_cancel₀ (hy i)⟩
    have hinv : Ring.inverse (g y) = fun i ↦ (g y i)⁻¹ := by
      change Ring.inverse (u : n → 𝕜) = _
      rw [Ring.inverse_unit u]
      rfl
    rw [Matrix.inv_diagonal, hinv]
  exact (hasFDerivAt_vec_diagonal (hasFDerivAt_fun_inv_pi hg hne)).congr_of_eventuallyEq hev

/-- Vectorized Fréchet derivative of the diagonal inverse square
`y ↦ (diagonal fun i ↦ ((g y i) ^ 2)⁻¹).vec`. -/
theorem hasFDerivAt_vec_inv_sq_diagonal [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    {g : E → n → 𝕜} {dg : E →L[𝕜] (n → 𝕜)} {x : E}
    (hg : HasFDerivAt g dg x) (hne : ∀ i, g x i ≠ 0) :
    HasFDerivAt (fun y ↦ (diagonal fun i ↦ ((g y i) ^ 2)⁻¹).vec)
      ((vecDiagonalCLM 𝕜 n).comp
        ((diagonal fun i ↦ -(2 : 𝕜) * ((g x i) ^ 3)⁻¹).mulVecLin.toContinuousLinearMap.comp dg))
      x :=
  hasFDerivAt_vec_diagonal (hasFDerivAt_fun_inv_sq_pi hg hne)

/-- Vectorized Fréchet derivative of `y ↦ (diagonal fun i ↦ (g y i) ^ (-2 : ℤ)).vec`. -/
theorem hasFDerivAt_vec_zpow_neg_two_diagonal [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    {g : E → n → 𝕜} {dg : E →L[𝕜] (n → 𝕜)} {x : E}
    (hg : HasFDerivAt g dg x) (hne : ∀ i, g x i ≠ 0) :
    HasFDerivAt (fun y ↦ (diagonal fun i ↦ (g y i) ^ (-2 : ℤ)).vec)
      ((vecDiagonalCLM 𝕜 n).comp
        ((diagonal fun i ↦ -(2 : 𝕜) * ((g x i) ^ 3)⁻¹).mulVecLin.toContinuousLinearMap.comp dg))
      x :=
  hasFDerivAt_vec_diagonal (hasFDerivAt_fun_zpow_neg_two_pi hg hne)

end HadamardAndDiagonal

end InverseAndHadamard

/-! ### 6. Concrete `Fin 2` non-vacuity and symmetry-necessity witnesses -/

section FinTwoWitnesses

/-- Concrete `Fin 2` non-diagonal witness verifying the symmetric quadratic congruence formula
for `A t = Matrix.of ![![1 + t, 2 * t], ![-t, 1]]` and `P = Matrix.of ![![2, 1], ![1, 3]]` at
`t = 0`. -/
theorem hasFDerivAt_vec_transpose_mul_mul_finTwo_witness :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![1 + t, 2 * t], ![-t, 1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 3]]
    let dA0 : ℝ →L[ℝ] (Fin 2 × Fin 2 → ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (Matrix.of ![![(1 : ℝ), 2], ![-1, 0]]).vec
    P.IsSymm ∧
      HasFDerivAt (fun t ↦ ((A t)ᵀ * P * A t).vec)
        (((kroneckerComm ℝ (Fin 2) (Fin 2) + 1) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((A 0)ᵀ * P))).mulVecLin.toContinuousLinearMap.comp
          dA0) 0 ∧
        (((kroneckerComm ℝ (Fin 2) (Fin 2) + 1) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((A 0)ᵀ * P))).mulVecLin.toContinuousLinearMap.comp
          dA0) 1 = (Matrix.of ![![(2 : ℝ), 2], ![2, 4]]).vec := by
  intro A P dA0
  have hPsym : P.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hdA : HasFDerivAt (fun t ↦ (A t).vec) dA0 0 := by
    rw [hasFDerivAt_vec_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · refine ((hasFDerivAt_const (1 : ℝ) (0 : ℝ)).add (hasFDerivAt_id (0 : ℝ))).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dA0, flip]
    · refine ((hasFDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dA0, flip]
    · refine (hasFDerivAt_id (0 : ℝ)).neg.congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dA0, flip]
    · refine (hasFDerivAt_const (1 : ℝ) (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dA0, flip]
  have hfd := hasFDerivAt_vec_transpose_mul_const_mul_of_isSymm hdA hPsym
  refine ⟨hPsym, hfd, ?_⟩
  ext ⟨j, i⟩
  fin_cases j <;> fin_cases i <;>
    simp [A, P, dA0, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.one_apply, kroneckerComm_apply, flip] <;> norm_num

/-- Symmetry necessity witness on `Fin 2`: for the non-symmetric matrix
`P = Matrix.of ![![0, 1], ![0, 0]]`, `A = Matrix.of ![![1, 1], ![0, 1]]`, and direction
`H = Matrix.of ![![0, 0], ![1, 0]]`, the true Fréchet derivative of
`t ↦ ((A + t • H)ᵀ * P * (A + t • H)).vec` at `0` differs from the collapsed symmetric formula
`(K_{2,2} + 1)(I_2 ⊗ Aᵀ P) H.vec` at entry `(0, 0)`. -/
theorem not_symmetric_congruence_formula_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    let dA : ℝ →L[ℝ] (Fin 2 × Fin 2 → ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H.vec
    ¬ P.IsSymm ∧
      HasFDerivAt (fun t : ℝ ↦ ((A + t • H)ᵀ * P * (A + t • H)).vec)
        ((((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Aᵀ * P)) +
            (((P * A)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              kroneckerComm ℝ (Fin 2) (Fin 2))).mulVecLin.toContinuousLinearMap.comp dA) 0 ∧
        ((((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Aᵀ * P)) +
            (((P * A)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              kroneckerComm ℝ (Fin 2) (Fin 2))) *ᵥ H.vec) (0, 0) ≠
          (((kroneckerComm ℝ (Fin 2) (Fin 2) + 1) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Aᵀ * P))) *ᵥ H.vec) (0, 0) := by
  intro A P H dA
  have hnotSym : ¬ P.IsSymm := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [P] at h01
  have hline : HasFDerivAt (fun t : ℝ ↦ (A + t • H).vec) dA 0 := by
    have hs : HasFDerivAt (fun t : ℝ ↦ t • H.vec) dA 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const H.vec
    simpa only [vec_add, vec_smul, zero_add] using! (hasFDerivAt_vec_const A (0 : ℝ)).fun_add hs
  have hfd :=
    hasFDerivAt_vec_transpose_mul_mul hline (hasFDerivAt_vec_const P 0)
  have hfd' :
      HasFDerivAt (fun t : ℝ ↦ ((A + t • H)ᵀ * P * (A + t • H)).vec)
        ((((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Aᵀ * P)) +
            (((P * A)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              kroneckerComm ℝ (Fin 2) (Fin 2))).mulVecLin.toContinuousLinearMap.comp dA) 0 := by
    simpa only [ContinuousLinearMap.comp_zero, zero_smul, add_zero] using hfd
  refine ⟨hnotSym, hfd', ?_⟩
  simp [A, P, H, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.one_apply, kroneckerComm_apply]

/-- Concrete `Fin 2` non-diagonal witness for the feedback-gain inverse-product differential
`d vec(-Q⁻¹ * R)` at `t = 0` for `Q t = Matrix.of ![![2 + t, 1], ![1, 2]]` and
`R t = Matrix.of ![![1, t], ![0, 1]]`. -/
theorem hasFDerivAt_vec_neg_inv_mul_finTwo_witness :
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![2 + t, 1], ![1, 2]]
    let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![1, t], ![0, 1]]
    let dQ0 : ℝ →L[ℝ] (Fin 2 × Fin 2 → ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).vec
    let dR0 : ℝ →L[ℝ] (Fin 2 × Fin 2 → ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]).vec
    IsUnit (Q 0) ∧
      HasFDerivAt (fun t ↦ (-(Q t)⁻¹ * R t).vec)
        (-(((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Q 0)⁻¹).mulVecLin.toContinuousLinearMap.comp
          ((((-(Q 0)⁻¹ * R 0)ᵀ ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin.toContinuousLinearMap.comp dQ0) + dR0))) 0 ∧
        (-(((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (Q 0)⁻¹).mulVecLin.toContinuousLinearMap.comp
          ((((-(Q 0)⁻¹ * R 0)ᵀ ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin.toContinuousLinearMap.comp dQ0) + dR0))) 1 =
          (Matrix.of ![![(4 / 9 : ℝ), -8 / 9], ![-2 / 9, 4 / 9]]).vec := by
  intro Q R dQ0 dR0
  have hQdet : (Q 0).det = 3 := by
    simp [Q, Matrix.det_fin_two]
    norm_num
  have hQunit : IsUnit (Q 0) :=
    (Matrix.isUnit_iff_isUnit_det (Q 0)).mpr (by rw [hQdet]; norm_num)
  have hQinv : (Q 0)⁻¹ = Matrix.of ![![(2 / 3 : ℝ), -1 / 3], ![-1 / 3, 2 / 3]] := by
    rw [Matrix.inv_eq_right_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdQ : HasFDerivAt (fun t ↦ (Q t).vec) dQ0 0 := by
    rw [hasFDerivAt_vec_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · refine ((hasFDerivAt_const (2 : ℝ) (0 : ℝ)).add (hasFDerivAt_id (0 : ℝ))).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dQ0, flip]
    · refine (hasFDerivAt_const (1 : ℝ) (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dQ0, flip]
    · refine (hasFDerivAt_const (1 : ℝ) (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dQ0, flip]
    · refine (hasFDerivAt_const (2 : ℝ) (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dQ0, flip]
  have hdR : HasFDerivAt (fun t ↦ (R t).vec) dR0 0 := by
    rw [hasFDerivAt_vec_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · refine (hasFDerivAt_const (1 : ℝ) (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dR0, flip]
    · refine (hasFDerivAt_id (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dR0, flip]
    · refine (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dR0, flip]
    · refine (hasFDerivAt_const (1 : ℝ) (0 : ℝ)).congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring <| by simp [dR0, flip]
  refine ⟨hQunit, hasFDerivAt_vec_neg_inv_mul hQunit hdQ hdR, ?_⟩
  rw [hQinv]
  ext ⟨j, i⟩
  fin_cases j <;> fin_cases i <;>
    simp [R, dQ0, dR0, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.one_apply, flip] <;> norm_num

end FinTwoWitnesses

end Matrix
