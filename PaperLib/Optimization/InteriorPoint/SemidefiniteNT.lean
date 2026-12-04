module

public import PaperLib.Optimization.Conic.CuttingPlane
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricBarrier
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import PaperLib.Optimization.InteriorPoint.StandardFormQP

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Nesterov--Todd Scaling via Cholesky--SVD, Schur Complement Matrices, and DIMACS SDP Measures

This module develops the computational Nesterov--Todd scaling algebra, the symmetric Schur
complement matrix, and the standard primal-max / dual-min semidefinite programming pair with
Mittelmann's DIMACS error measures over `Matrix.SymmFrobenius`:

1. **Cholesky/Gram + SVD Nesterov--Todd scaling (`ntSvdFactor`, `ntSvdScaling`)**:
   explicit scaling factor `ntSvdFactor L_X V σ = L_X * V * diagonal (fun i ↦ (√(σ i))⁻¹)` and
   metric `ntSvdScaling G = G * Gᵀ`, invertibility (`isUnit_ntSvdFactor`), simultaneous diagonal
   congruences `Gᵀ * S * G = diagonal σ` (`ntSvdFactor_transpose_mul_mul`) and
   `G⁻¹ * X * G⁻¹ᵀ = diagonal σ` (`inv_ntSvdFactor_mul_mul_inv_transpose`), positive definiteness
   (`posDef_ntSvdScaling`), quadratic transport `W * S * W = X`
   (`ntSvdScaling_mul_mul_ntSvdScaling`), uniqueness identification with `Matrix.sdpNtMatrixW X S`
   (`ntSvdScaling_eq_sdpNtMatrixW`), and unconditional existence from `X.PosDef` and `S.PosDef`
   (`exists_ntSvdFactor_of_posDef`).
2. **Schur complement matrix & symmetric Kronecker bridge (`sdpSchurMatrix`)**:
   symmetry (`sdpSchurMatrix_isSymm`), quadratic form expansion
   (`dotProduct_sdpSchurMatrix_mulVec`), positive semidefiniteness (`posSemidef_sdpSchurMatrix`),
   positive definiteness under `LinearIndependent ℝ A` (`posDef_sdpSchurMatrix`), and exact
   bridge to `Matrix.symmKronecker` via `Matrix.svec` (`sdpSchurMatrix_eq_svec_symmKronecker`).
3. **Standard primal-max / dual-min SDP pair & DIMACS error measures**:
   linear constraint operator `sdpApply`, adjoint `sdpAdjoint`, adjointness (`inner_sdpApply_eq`),
   feasibility and optimality (`IsSdpMaxPrimalFeasible`, `IsSdpMinDualFeasible`,
   `IsSdpPrimalDualOptimal`), weak duality and gap identity (`sdp_weak_duality`, `sdp_gap_eq`),
   equivalence bridges to `CuttingPlane` (`isSdpMaxPrimalFeasible_iff_matrix`,
   `isSdpMinDualFeasible_iff_matrix`), empty-guarded minimum eigenvalue `symmMinEigenvalue`,
   DIMACS error measures `dimacsErr1`--`dimacsErr6` and `dimacsTol`, nonnegativity, exact
   gap-minus-complementarity decomposition (`sdp_gap_sub_comp_eq`), sharp `|err₅ - err₆|` bound
   (`abs_dimacsErr5_sub_dimacsErr6_le`), zero-tolerance KKT characterization
   (`dimacsTol_eq_zero_iff`), and concrete `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- `Optimization.InteriorPoint.ntSvdFactor`, `Optimization.InteriorPoint.ntSvdScaling`,
  `Optimization.InteriorPoint.isUnit_ntSvdFactor`,
  `Optimization.InteriorPoint.ntSvdFactor_transpose_mul_mul`,
  `Optimization.InteriorPoint.inv_ntSvdFactor_mul_mul_inv_transpose`,
  `Optimization.InteriorPoint.posDef_ntSvdScaling`,
  `Optimization.InteriorPoint.ntSvdScaling_mul_mul_ntSvdScaling`,
  `Optimization.InteriorPoint.ntSvdScaling_eq_sdpNtMatrixW`,
  `Optimization.InteriorPoint.exists_ntSvdFactor_of_posDef`.
- `Optimization.InteriorPoint.sdpSchurMatrix`,
  `Optimization.InteriorPoint.sdpSchurMatrix_isSymm`,
  `Optimization.InteriorPoint.dotProduct_sdpSchurMatrix_mulVec`,
  `Optimization.InteriorPoint.posSemidef_sdpSchurMatrix`,
  `Optimization.InteriorPoint.posDef_sdpSchurMatrix`,
  `Optimization.InteriorPoint.sdpSchurMatrix_eq_svec_symmKronecker`.
- `Optimization.InteriorPoint.sdpApply`, `Optimization.InteriorPoint.sdpAdjoint`,
  `Optimization.InteriorPoint.inner_sdpApply_eq`,
  `Optimization.InteriorPoint.IsSdpMaxPrimalFeasible`,
  `Optimization.InteriorPoint.IsSdpMinDualFeasible`,
  `Optimization.InteriorPoint.IsSdpPrimalDualOptimal`,
  `Optimization.InteriorPoint.sdp_gap_eq`, `Optimization.InteriorPoint.sdp_weak_duality`,
  `Optimization.InteriorPoint.isSdpMaxPrimalFeasible_iff_matrix`,
  `Optimization.InteriorPoint.isSdpMinDualFeasible_iff_matrix`,
  `Optimization.InteriorPoint.symmMinEigenvalue`, `Optimization.InteriorPoint.dimacsErr1`,
  `Optimization.InteriorPoint.dimacsErr2`, `Optimization.InteriorPoint.dimacsErr3`,
  `Optimization.InteriorPoint.dimacsErr4`, `Optimization.InteriorPoint.dimacsErr5`,
  `Optimization.InteriorPoint.dimacsErr6`, `Optimization.InteriorPoint.dimacsTol`,
  `Optimization.InteriorPoint.sdp_gap_sub_comp_eq`,
  `Optimization.InteriorPoint.abs_dimacsErr5_sub_dimacsErr6_le`,
  `Optimization.InteriorPoint.dimacsTol_eq_zero_iff`.
- Witnesses: `Optimization.InteriorPoint.exists_ntSvd_witness_fin_two`,
  `Optimization.InteriorPoint.exists_sdpSchurMatrix_witness_fin_two`,
  `Optimization.InteriorPoint.exists_dimacs_optimal_witness_fin_two`,
  `Optimization.InteriorPoint.exists_dimacs_feasible_nonoptimal_witness_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace Optimization.InteriorPoint

/-! ### 1. Cholesky/Gram + SVD Nesterov--Todd Scaling -/

section NtSvdBasic

variable {n : Type*} [Fintype n]

/-- Cholesky--SVD Nesterov--Todd scaling factor
$G = L_X V \mathrm{diag}(\sigma_i^{-1/2})$ on `Matrix n n ℝ`. -/
noncomputable def ntSvdFactor [DecidableEq n] (L_X V : Matrix n n ℝ) (σ : n → ℝ) :
    Matrix n n ℝ :=
  L_X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)

/-- Definitional formula for `ntSvdFactor`. -/
lemma ntSvdFactor_def [DecidableEq n] (L_X V : Matrix n n ℝ) (σ : n → ℝ) :
    ntSvdFactor L_X V σ = L_X * V * Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) := rfl

/-- Entrywise evaluation of `ntSvdFactor`. -/
@[simp, grind =] lemma ntSvdFactor_apply [DecidableEq n] (L_X V : Matrix n n ℝ) (σ : n → ℝ)
    (i j : n) :
    ntSvdFactor L_X V σ i j = (L_X * V) i j * (Real.sqrt (σ j))⁻¹ := by
  simp [ntSvdFactor_def, Matrix.mul_diagonal]

/-- Nesterov--Todd scaling matrix $W = G G^\top$ formed from a scaling factor `G`. -/
def ntSvdScaling (G : Matrix n n ℝ) : Matrix n n ℝ := G * Gᵀ

/-- Definitional formula for `ntSvdScaling`. -/
lemma ntSvdScaling_def (G : Matrix n n ℝ) : ntSvdScaling G = G * Gᵀ := rfl

/-- Entrywise evaluation of `ntSvdScaling`. -/
@[simp, grind =] lemma ntSvdScaling_apply (G : Matrix n n ℝ) (i j : n) :
    ntSvdScaling G i j = ∑ k : n, G i k * G j k := by
  simp [ntSvdScaling_def, Matrix.mul_apply]

/-- `ntSvdScaling G` is always symmetric. -/
theorem ntSvdScaling_isSymm (G : Matrix n n ℝ) : (ntSvdScaling G).IsSymm := by
  rw [Matrix.IsSymm, ntSvdScaling_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `ntSvdScaling G` is always positive semidefinite. -/
theorem posSemidef_ntSvdScaling (G : Matrix n n ℝ) : (ntSvdScaling G).PosSemidef := by
  have h : ntSvdScaling G = (Gᵀ)ᴴ * Gᵀ := by
    rw [ntSvdScaling_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self Gᵀ

end NtSvdBasic

section NtSvdTheorems

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_of_transpose_mul_eq_one {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) :
    IsUnit V :=
  (Matrix.isUnit_iff_isUnit_det V).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet := congrArg Matrix.det hV
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at hdet
    exact zero_ne_one hdet

private lemma isUnit_diag_inv_sqrt {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) :
    IsUnit (Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (Real.sqrt_pos.mpr (hσ i)).ne'

private lemma diag_inv_sqrt_mul_diag_sqrt {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) =
      1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hσ i)).ne'

private lemma diag_sqrt_mul_diag_inv_sqrt {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) =
      1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hσ i)).ne'

private lemma diag_sqrt_mul_self {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) =
      Matrix.diagonal σ := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hσ i).le

/-- Invertibility of `ntSvdFactor L_X V σ` whenever `X = L_X * L_Xᵀ` is positive definite,
`Vᵀ * V = 1`, and `∀ i, 0 < σ i`. -/
theorem isUnit_ntSvdFactor {X L_X V : Matrix n n ℝ} {σ : n → ℝ}
    (hX : X.PosDef) (hXL : X = L_X * L_Xᵀ) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i) :
    IsUnit (ntSvdFactor L_X V σ) := by
  rw [ntSvdFactor_def]
  exact ((hX.isUnit_of_eq_mul_transpose_self hXL).mul
    (isUnit_of_transpose_mul_eq_one hV)).mul (isUnit_diag_inv_sqrt hσ)

/-- Dual congruence identity: under `S = L_S * L_Sᵀ`, orthogonal `U, V`, `∀ i, 0 < σ i`, and
`L_Sᵀ * L_X = U * diagonal σ * Vᵀ`, the factor `G = ntSvdFactor L_X V σ` scales `S` to
`diagonal σ`: `Gᵀ * S * G = diagonal σ`. -/
theorem ntSvdFactor_transpose_mul_mul {S L_X L_S U V : Matrix n n ℝ} {σ : n → ℝ}
    (hS : S = L_S * L_Sᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hsvd : L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ) :
    (ntSvdFactor L_X V σ)ᵀ * S * ntSvdFactor L_X V σ = Matrix.diagonal σ := by
  let Dinv : Matrix n n ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
  have hLX_LS : L_Xᵀ * L_S = V * Matrix.diagonal σ * Uᵀ := by
    calc L_Xᵀ * L_S = (L_Sᵀ * L_X)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (U * Matrix.diagonal σ * Vᵀ)ᵀ := by rw [hsvd]
      _ = V * Matrix.diagonal σ * Uᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hGt : (ntSvdFactor L_X V σ)ᵀ = Dinv * Vᵀ * L_Xᵀ := by
    rw [ntSvdFactor_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Dinv, Matrix.mul_assoc]
  have hdiag : Dinv * Matrix.diagonal σ * Matrix.diagonal σ * Dinv = Matrix.diagonal σ := by
    simp only [Dinv, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hrt : Real.sqrt (σ i) ≠ 0 := (Real.sqrt_pos.mpr (hσ i)).ne'
    have hsq : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i := Real.mul_self_sqrt (hσ i).le
    calc (Real.sqrt (σ i))⁻¹ * σ i * σ i * (Real.sqrt (σ i))⁻¹
      _ = ((Real.sqrt (σ i))⁻¹ * Real.sqrt (σ i)) * ((Real.sqrt (σ i))⁻¹ * Real.sqrt (σ i)) *
          σ i := by
          calc (Real.sqrt (σ i))⁻¹ * σ i * σ i * (Real.sqrt (σ i))⁻¹
            _ = (Real.sqrt (σ i))⁻¹ * (Real.sqrt (σ i) * Real.sqrt (σ i)) * σ i *
                (Real.sqrt (σ i))⁻¹ := by rw [hsq]
            _ = ((Real.sqrt (σ i))⁻¹ * Real.sqrt (σ i)) *
                ((Real.sqrt (σ i))⁻¹ * Real.sqrt (σ i)) * σ i := by ring
      _ = σ i := by rw [inv_mul_cancel₀ hrt, one_mul, one_mul]
  calc (ntSvdFactor L_X V σ)ᵀ * S * ntSvdFactor L_X V σ
    _ = (Dinv * Vᵀ * L_Xᵀ) * (L_S * L_Sᵀ) * (L_X * V * Dinv) := by
        rw [hGt, hS, ntSvdFactor_def]
    _ = Dinv * Vᵀ * (L_Xᵀ * L_S) * (L_Sᵀ * L_X) * V * Dinv := by
        simp only [Matrix.mul_assoc]
    _ = Dinv * (Vᵀ * V) * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * (Vᵀ * V) *
        Dinv := by
        rw [hLX_LS, hsvd]
        simp only [Matrix.mul_assoc]
    _ = Dinv * Matrix.diagonal σ * Matrix.diagonal σ * Dinv := by
        rw [hV, hU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    _ = Matrix.diagonal σ := hdiag

/-- Primal congruence identity: for positive definite `X = L_X * L_Xᵀ`, orthogonal `V`, and
`∀ i, 0 < σ i`, the factor `G = ntSvdFactor L_X V σ` scales `X` to `diagonal σ`:
`G⁻¹ * X * G⁻¹ᵀ = diagonal σ`. -/
theorem inv_ntSvdFactor_mul_mul_inv_transpose {X L_X V : Matrix n n ℝ} {σ : n → ℝ}
    (hX : X.PosDef) (hXL : X = L_X * L_Xᵀ) (hVl : Vᵀ * V = 1) (hVr : V * Vᵀ = 1)
    (hσ : ∀ i, 0 < σ i) :
    (ntSvdFactor L_X V σ)⁻¹ * X * (ntSvdFactor L_X V σ)⁻¹ᵀ = Matrix.diagonal σ := by
  let D : Matrix n n ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (σ i))
  let Dinv : Matrix n n ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
  have hLX_unit : IsUnit L_X := hX.isUnit_of_eq_mul_transpose_self hXL
  have hLX_det : IsUnit L_X.det := (Matrix.isUnit_iff_isUnit_det L_X).mp hLX_unit
  have hG_inv : (ntSvdFactor L_X V σ)⁻¹ = D * Vᵀ * L_X⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc ntSvdFactor L_X V σ * (D * Vᵀ * L_X⁻¹)
      _ = L_X * V * (Dinv * D) * Vᵀ * L_X⁻¹ := by
          rw [ntSvdFactor_def]; simp only [Dinv, Matrix.mul_assoc]
      _ = L_X * (V * Vᵀ) * L_X⁻¹ := by
          rw [diag_inv_sqrt_mul_diag_sqrt hσ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVr, Matrix.mul_one, Matrix.mul_nonsing_inv L_X hLX_det]
  have hG_invT : (ntSvdFactor L_X V σ)⁻¹ᵀ = L_X⁻¹ᵀ * V * D := by
    rw [hG_inv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hLX_inv_T : L_Xᵀ * L_X⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L_X hLX_det, Matrix.transpose_one]
  calc (ntSvdFactor L_X V σ)⁻¹ * X * (ntSvdFactor L_X V σ)⁻¹ᵀ
    _ = (D * Vᵀ * L_X⁻¹) * (L_X * L_Xᵀ) * (L_X⁻¹ᵀ * V * D) := by
        rw [hG_invT, hG_inv, hXL]
    _ = D * Vᵀ * (L_X⁻¹ * L_X) * (L_Xᵀ * L_X⁻¹ᵀ) * V * D := by
        simp only [Matrix.mul_assoc]
    _ = D * (Vᵀ * V) * D := by
        rw [Matrix.nonsing_inv_mul L_X hLX_det, hLX_inv_T, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal σ := by
        rw [hVl, Matrix.mul_one]
        exact diag_sqrt_mul_self hσ

/-- Any scaling `ntSvdScaling G = G * Gᵀ` built from an invertible matrix `G` is positive
definite. -/
theorem posDef_ntSvdScaling_of_isUnit {G : Matrix n n ℝ} (hG : IsUnit G) :
    (ntSvdScaling G).PosDef := by
  have hGT : IsUnit Gᵀ := (Matrix.isUnit_iff_isUnit_det Gᵀ).mpr <| by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hinj : Function.Injective Gᵀ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hGT
  have h := (Matrix.PosDef.one (n := n) (R := ℝ)).conjTranspose_mul_mul_same hinj
  simpa only [ntSvdScaling_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.mul_one] using h

/-- Positive definiteness of `ntSvdScaling (ntSvdFactor L_X V σ)`. -/
theorem posDef_ntSvdScaling {X L_X V : Matrix n n ℝ} {σ : n → ℝ}
    (hX : X.PosDef) (hXL : X = L_X * L_Xᵀ) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i) :
    (ntSvdScaling (ntSvdFactor L_X V σ)).PosDef :=
  posDef_ntSvdScaling_of_isUnit (isUnit_ntSvdFactor hX hXL hV hσ)

/-- Quadratic Nesterov--Todd transport equation: if `G` is invertible and
`Gᵀ * S * G = G⁻¹ * X * G⁻¹ᵀ`, then `(ntSvdScaling G) * S * (ntSvdScaling G) = X`. -/
theorem ntSvdScaling_mul_mul_ntSvdScaling {X S G : Matrix n n ℝ} (hG : IsUnit G)
    (hscale : Gᵀ * S * G = G⁻¹ * X * G⁻¹ᵀ) :
    ntSvdScaling G * S * ntSvdScaling G = X := by
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGT_inv : G⁻¹ᵀ * Gᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv G hG_det, Matrix.transpose_one]
  calc ntSvdScaling G * S * ntSvdScaling G
    _ = G * (Gᵀ * S * G) * Gᵀ := by
        rw [ntSvdScaling_def]; simp only [Matrix.mul_assoc]
    _ = G * (G⁻¹ * X * G⁻¹ᵀ) * Gᵀ := by rw [hscale]
    _ = (G * G⁻¹) * X * (G⁻¹ᵀ * Gᵀ) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [Matrix.mul_nonsing_inv G hG_det, hGT_inv, Matrix.one_mul, Matrix.mul_one]

/-- Uniqueness identification: if `X.PosDef`, `S.PosDef`, `G` is invertible, and
`Gᵀ * S * G = G⁻¹ * X * G⁻¹ᵀ`, then `ntSvdScaling G` equals the canonical Nesterov--Todd
scaling matrix `Matrix.sdpNtMatrixW X S`. -/
theorem ntSvdScaling_eq_sdpNtMatrixW {X S G : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef)
    (hG : IsUnit G) (hscale : Gᵀ * S * G = G⁻¹ * X * G⁻¹ᵀ) :
    ntSvdScaling G = Matrix.sdpNtMatrixW X S := by
  have hW_psd : (ntSvdScaling G).PosSemidef := (posDef_ntSvdScaling_of_isUnit hG).posSemidef
  have hW_eq : ntSvdScaling G * S * ntSvdScaling G = X :=
    ntSvdScaling_mul_mul_ntSvdScaling hG hscale
  have hNT_psd : (Matrix.sdpNtMatrixW X S).PosSemidef :=
    (Matrix.sdpNtMatrixW_posDef hX hS).posSemidef
  have hNT_eq : Matrix.sdpNtMatrixW X S * S * Matrix.sdpNtMatrixW X S = X :=
    Matrix.sdpNtMatrixW_mul_mul_sdpNtMatrixW hX hS
  obtain ⟨_, _, huniq⟩ := hS.existsUnique_posSemidef_mul_mul hX.posSemidef
  exact (huniq _ ⟨hW_psd, hW_eq⟩).trans (huniq _ ⟨hNT_psd, hNT_eq⟩).symm

/-- Cholesky--SVD specialization of `ntSvdScaling_mul_mul_ntSvdScaling` for
`G = ntSvdFactor L_X V σ`. -/
theorem ntSvdScaling_ntSvdFactor_mul_mul {X S L_X L_S U V : Matrix n n ℝ} {σ : n → ℝ}
    (hX : X.PosDef) (hXL : X = L_X * L_Xᵀ) (hSL : S = L_S * L_Sᵀ)
    (hU : Uᵀ * U = 1) (hVl : Vᵀ * V = 1) (hVr : V * Vᵀ = 1) (hσ : ∀ i, 0 < σ i)
    (hsvd : L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ) :
    ntSvdScaling (ntSvdFactor L_X V σ) * S * ntSvdScaling (ntSvdFactor L_X V σ) = X :=
  ntSvdScaling_mul_mul_ntSvdScaling (isUnit_ntSvdFactor hX hXL hVl hσ) <|
    (ntSvdFactor_transpose_mul_mul hSL hU hVl hσ hsvd).trans
      (inv_ntSvdFactor_mul_mul_inv_transpose hX hXL hVl hVr hσ).symm

/-- Cholesky--SVD specialization of `ntSvdScaling_eq_sdpNtMatrixW` identifying
`ntSvdScaling (ntSvdFactor L_X V σ)` with `Matrix.sdpNtMatrixW X S`. -/
theorem ntSvdScaling_ntSvdFactor_eq_sdpNtMatrixW {X S L_X L_S U V : Matrix n n ℝ} {σ : n → ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (hXL : X = L_X * L_Xᵀ) (hSL : S = L_S * L_Sᵀ)
    (hU : Uᵀ * U = 1) (hVl : Vᵀ * V = 1) (hVr : V * Vᵀ = 1) (hσ : ∀ i, 0 < σ i)
    (hsvd : L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ) :
    ntSvdScaling (ntSvdFactor L_X V σ) = Matrix.sdpNtMatrixW X S :=
  ntSvdScaling_eq_sdpNtMatrixW hX hS (isUnit_ntSvdFactor hX hXL hVl hσ) <|
    (ntSvdFactor_transpose_mul_mul hSL hU hVl hσ hsvd).trans
      (inv_ntSvdFactor_mul_mul_inv_transpose hX hXL hVl hVr hσ).symm

end NtSvdTheorems

section NtSvdExistence

private lemma submatrix_unitary_transpose_mul_self {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (U₀ : Matrix.unitaryGroup m ℝ) (e : n ≃ m) :
    let U : Matrix n n ℝ := (U₀ : Matrix m m ℝ).submatrix e e
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  intro U
  have hU₀l : (U₀ : Matrix m m ℝ)ᵀ * (U₀ : Matrix m m ℝ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp U₀.property
  have hU₀r : (U₀ : Matrix m m ℝ) * (U₀ : Matrix m m ℝ)ᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp U₀.property
  refine ⟨?_, ?_⟩
  · have h1 : Uᵀ * U = ((U₀ : Matrix m m ℝ)ᵀ * (U₀ : Matrix m m ℝ)).submatrix e e := by
      rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul_equiv _ _ e e e]
    rw [h1, hU₀l, Matrix.submatrix_one_equiv]
  · have h1 : U * Uᵀ = ((U₀ : Matrix m m ℝ) * (U₀ : Matrix m m ℝ)ᵀ).submatrix e e := by
      rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul_equiv _ _ e e e]
    rw [h1, hU₀r, Matrix.submatrix_one_equiv]

/-- **Existence of the Cholesky--SVD Nesterov--Todd factorization**: for any positive definite
matrices `X, S : Matrix n n ℝ` on a finite linearly ordered index type `n`, there exist
lower-triangular matrices `L_X, L_S` with nonnegative diagonals (`X = L_X * L_Xᵀ`,
`S = L_S * L_Sᵀ`), orthogonal matrices `U, V`, and strictly positive singular values `σ > 0`
satisfying `L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ`, such that
`ntSvdScaling (ntSvdFactor L_X V σ) = Matrix.sdpNtMatrixW X S`. -/
theorem exists_ntSvdFactor_of_posDef {n : Type*} [Fintype n] [LinearOrder n]
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) :
    ∃ L_X L_S U V : Matrix n n ℝ, ∃ σ : n → ℝ,
      L_X.IsLowerTriangular ∧ (∀ i, 0 ≤ L_X i i) ∧ X = L_X * L_Xᵀ ∧
      L_S.IsLowerTriangular ∧ (∀ i, 0 ≤ L_S i i) ∧ S = L_S * L_Sᵀ ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ i, 0 < σ i) ∧ L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ ∧
      ntSvdScaling (ntSvdFactor L_X V σ) = Matrix.sdpNtMatrixW X S := by
  obtain ⟨L_X, hLX_tri, hLX_diag, hXL⟩ := hX.posSemidef.exists_isLowerTriangular_mul_transpose_self
  obtain ⟨L_S, hLS_tri, hLS_diag, hSL⟩ := hS.posSemidef.exists_isLowerTriangular_mul_transpose_self
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ :=
    (L_Sᵀ * L_X).submatrix e.symm e.symm
  obtain ⟨U₀, V₀, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let σ₀ : Fin (Fintype.card n) → ℝ :=
    fun k ↦ (Matrix.toEuclideanLin A).singularValues (k : ℕ)
  let σ : n → ℝ := fun i ↦ σ₀ (e i)
  let U : Matrix n n ℝ := (U₀ : Matrix _ _ ℝ).submatrix e e
  let V : Matrix n n ℝ := ((V₀ : Matrix _ _ ℝ).submatrix e e)ᵀ
  obtain ⟨hUl, hUr⟩ := submatrix_unitary_transpose_mul_self U₀ e
  obtain ⟨hV₀l, hV₀r⟩ := submatrix_unitary_transpose_mul_self V₀ e
  have hVl : Vᵀ * V = 1 := by simpa only [V, Matrix.transpose_transpose] using hV₀r
  have hVr : V * Vᵀ = 1 := by simpa only [V, Matrix.transpose_transpose] using hV₀l
  have hsvd : L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ := by
    have hD : (Matrix.diagonal σ₀).submatrix e e = Matrix.diagonal σ := by
      ext i j
      simp [σ, Matrix.diagonal_apply]
    have hAsub : A.submatrix e e = L_Sᵀ * L_X := by ext i j; simp [A]
    have hVsub : Vᵀ = (V₀ : Matrix _ _ ℝ).submatrix e e := Matrix.transpose_transpose _
    rw [← hAsub, hA, hVsub, ← Matrix.submatrix_mul_equiv _ _ e e e,
      ← Matrix.submatrix_mul_equiv _ _ e e e]
    exact congrArg (fun M ↦ U * M * (V₀ : Matrix _ _ ℝ).submatrix e e) hD
  have hσ_pos : ∀ i, 0 < σ i := by
    have hLX_unit : IsUnit L_X := hX.isUnit_of_eq_mul_transpose_self hXL
    have hLS_unit : IsUnit L_S := hS.isUnit_of_eq_mul_transpose_self hSL
    have hprod_det : (L_Sᵀ * L_X).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det L_S).mp hLS_unit).ne_zero
        ((Matrix.isUnit_iff_isUnit_det L_X).mp hLX_unit).ne_zero
    rw [hsvd, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hprod_det
    have hprod_ne : ∏ i : n, σ i ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_det)
    intro i
    have hnn : 0 ≤ σ i := (Matrix.toEuclideanLin A).singularValues_nonneg _
    have hne : σ i ≠ 0 := Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
    exact lt_of_le_of_ne hnn hne.symm
  refine ⟨L_X, L_S, U, V, σ, hLX_tri, hLX_diag, hXL, hLS_tri, hLS_diag, hSL,
    hUl, hUr, hVl, hVr, hσ_pos, hsvd, ?_⟩
  exact ntSvdScaling_ntSvdFactor_eq_sdpNtMatrixW hX hS hXL hSL hUl hVl hVr hσ_pos hsvd

end NtSvdExistence

/-! ### 2. Schur Complement Matrix & Symmetric Kronecker Bridge -/

section SdpSchurMatrix

variable {ι m : Type*} [Fintype m]

/-- The Nesterov--Todd Schur complement matrix $M_{ij} = \mathrm{tr}(A_i W A_j W)$ for a family
of symmetric constraint matrices `A : ι → Matrix.SymmFrobenius m` and scaling matrix
`W : Matrix m m ℝ`. -/
def sdpSchurMatrix (A : ι → Matrix.SymmFrobenius m) (W : Matrix m m ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ((A i).toMatrix * W * (A j).toMatrix * W).trace

/-- Definitional formula for `sdpSchurMatrix`. -/
lemma sdpSchurMatrix_def (A : ι → Matrix.SymmFrobenius m) (W : Matrix m m ℝ) :
    sdpSchurMatrix A W =
      Matrix.of fun i j ↦ ((A i).toMatrix * W * (A j).toMatrix * W).trace := rfl

/-- Entry `(i, j)` of `sdpSchurMatrix A W`. -/
@[simp, grind =] lemma sdpSchurMatrix_apply (A : ι → Matrix.SymmFrobenius m) (W : Matrix m m ℝ)
    (i j : ι) :
    sdpSchurMatrix A W i j = ((A i).toMatrix * W * (A j).toMatrix * W).trace := rfl

/-- Symmetry of `sdpSchurMatrix A W` whenever `W` is symmetric. -/
theorem sdpSchurMatrix_isSymm (A : ι → Matrix.SymmFrobenius m) {W : Matrix m m ℝ}
    (hW : W.IsSymm) : (sdpSchurMatrix A W).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, sdpSchurMatrix_apply, sdpSchurMatrix_apply, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hW.eq,
    (A i).transpose_toMatrix, (A j).transpose_toMatrix,
    Matrix.trace_mul_comm ((A i).toMatrix * W * (A j).toMatrix) W]
  simp only [Matrix.mul_assoc]

/-- Quadratic-form trace identity for `sdpSchurMatrix A W`:
`v ⬝ᵥ (sdpSchurMatrix A W *ᵥ v) = (W * M_v * W * M_v).trace` where
`M_v = ∑ i, v i • (A i).toMatrix`. -/
theorem dotProduct_sdpSchurMatrix_mulVec [Fintype ι] (A : ι → Matrix.SymmFrobenius m)
    (W : Matrix m m ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (sdpSchurMatrix A W *ᵥ v) =
      (W * (∑ i : ι, v i • (A i).toMatrix) * W * (∑ i : ι, v i • (A i).toMatrix)).trace := by
  let M : Matrix m m ℝ := ∑ i : ι, v i • (A i).toMatrix
  have hM : (M * W * M * W).trace = (W * M * W * M).trace := by
    have h1 : M * W * M * W = (M * W * M) * W := rfl
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [← hM]
  simp only [dotProduct, Matrix.mulVec, sdpSchurMatrix_apply, Finset.mul_sum]
  have hsum :
      (M * W * M * W).trace =
        ∑ i : ι, ∑ j : ι, v i * (((A i).toMatrix * W * (A j).toMatrix * W).trace * v j) := by
    simp only [M, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hsum.symm

private lemma trace_posSemidef_sandwich_nonneg {W M : Matrix m m ℝ}
    (hW : W.PosSemidef) (hM : M.IsSymm) :
    0 ≤ (W * M * W * M).trace := by
  classical
  open scoped MatrixOrder in
  let R : Matrix m m ℝ := CFC.sqrt W
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian
  have hRR : R * R = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have htr : (W * M * W * M).trace = ((R * M * R)ᴴ * (R * M * R)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR.eq,
      (Matrix.isHermitian_iff_isSymm.mpr hM).eq, ← hRR]
    have h1 : (R * R) * M * (R * R) * M = R * (R * M * R * R * M) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact (Matrix.posSemidef_conjTranspose_mul_self (R * M * R)).trace_nonneg

/-- Positive semidefiniteness of `sdpSchurMatrix A W` whenever `W.PosSemidef`. -/
theorem posSemidef_sdpSchurMatrix [Finite ι] (A : ι → Matrix.SymmFrobenius m)
    {W : Matrix m m ℝ} (hW : W.PosSemidef) :
    (sdpSchurMatrix A W).PosSemidef := by
  cases nonempty_fintype ι
  have hWsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (sdpSchurMatrix_isSymm A hWsymm)) fun v ↦ ?_
  rw [star_trivial, dotProduct_sdpSchurMatrix_mulVec]
  have hMsymm : (∑ i : ι, v i • (A i).toMatrix).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (A i).transpose_toMatrix]
  exact trace_posSemidef_sandwich_nonneg hW hMsymm

/-- Positive definiteness of `sdpSchurMatrix A W` whenever `W.PosDef` and the constraint matrices
`A : ι → Matrix.SymmFrobenius m` are linearly independent over `ℝ`. -/
theorem posDef_sdpSchurMatrix [Finite ι] {A : ι → Matrix.SymmFrobenius m}
    {W : Matrix m m ℝ} (hW : W.PosDef) (hA : LinearIndependent ℝ A) :
    (sdpSchurMatrix A W).PosDef := by
  classical
  cases nonempty_fintype ι
  have hWsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (sdpSchurMatrix_isSymm A hWsymm)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_sdpSchurMatrix_mulVec]
  let M : Matrix m m ℝ := ∑ i : ι, v i • (A i).toMatrix
  have hM_ne : M ≠ 0 := by
    intro h0
    have hsym_eq : ∑ i : ι, v i • A i = 0 := Matrix.SymmFrobenius.toMatrix_injective <| by
      simpa only [M, map_sum, map_smul, map_zero] using h0
    exact hv (funext (Fintype.linearIndependent_iff.mp hA v hsym_eq))
  open scoped MatrixOrder in
  let R : Matrix m m ℝ := CFC.sqrt W
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian
  have hRR : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hR_unit : IsUnit R := by
    have hdet : IsUnit (R * R).det := by
      rw [hRR]; exact (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
    rw [Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_of_mul_isUnit_left hdet)
  have hRMR_ne : R * M * R ≠ 0 := fun h0 ↦ hM_ne <| by
    obtain ⟨uR, huR⟩ := hR_unit
    calc M = (↑uR⁻¹ * ↑uR : Matrix m m ℝ) * M * (↑uR * ↑uR⁻¹) := by
          rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = (↑uR⁻¹ : Matrix m m ℝ) * (R * M * R) * ↑uR⁻¹ := by
          rw [← huR]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (A i).transpose_toMatrix]
  have htr : (W * M * W * M).trace = ((R * M * R)ᴴ * (R * M * R)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR.eq,
      (Matrix.isHermitian_iff_isSymm.mpr hMsymm).eq, ← hRR]
    have h1 : (R * R) * M * (R * R) * M = R * (R * M * R * R * M) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  have hnn := (Matrix.posSemidef_conjTranspose_mul_self (R * M * R)).trace_nonneg
  refine lt_of_le_of_ne hnn fun heq ↦ hRMR_ne ?_
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp heq.symm

/-- Bridge to symmetric Kronecker products: for `Fin d` and symmetric `W`,
`(sdpSchurMatrix A W) i j` equals
`(A i).toMatrix.svec ⬝ᵥ (Matrix.symmKronecker W W *ᵥ (A j).toMatrix.svec)`. -/
theorem sdpSchurMatrix_eq_svec_symmKronecker {d : ℕ} (A : ι → Matrix.SymmFrobenius (Fin d))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) (i j : ι) :
    sdpSchurMatrix A W i j =
      (A i).toMatrix.svec ⬝ᵥ (Matrix.symmKronecker W W *ᵥ (A j).toMatrix.svec) := by
  have hsymm : (W * (A j).toMatrix * Wᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (A j).transpose_toMatrix, Matrix.mul_assoc]
  rw [Matrix.symmKronecker_self_mulVec_svec W (A j).isSymm_toMatrix,
    Matrix.dotProduct_svec_eq_trace_mul (A i).isSymm_toMatrix hsymm, hW.eq, sdpSchurMatrix_apply]
  simp only [Matrix.mul_assoc]

end SdpSchurMatrix

/-! ### 3. Standard Primal-Max / Dual-Min SDP Pair & DIMACS Error Measures -/

section SdpAdjointOnly

variable {n m : Type*}

/-- Adjoint constraint operator $\mathcal{A}^*(X)_i = \langle A_i, X \rangle_F$ mapping
`X : Matrix.SymmFrobenius m` to `n → ℝ`. -/
noncomputable def sdpAdjoint [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (X : Matrix.SymmFrobenius m) : n → ℝ :=
  fun i ↦ inner ℝ (A i) X

/-- Definitional formula for `sdpAdjoint`. -/
lemma sdpAdjoint_def [Fintype m] (A : n → Matrix.SymmFrobenius m) (X : Matrix.SymmFrobenius m) :
    sdpAdjoint A X = fun i ↦ inner ℝ (A i) X := rfl

/-- Coordinate `i` of `sdpAdjoint A X`. -/
@[simp, grind =] lemma sdpAdjoint_apply [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (X : Matrix.SymmFrobenius m) (i : n) :
    sdpAdjoint A X i = inner ℝ (A i) X := rfl

/-- Zero matrix maps to zero under `sdpAdjoint`. -/
@[simp] lemma sdpAdjoint_zero [Fintype m] (A : n → Matrix.SymmFrobenius m) :
    sdpAdjoint A 0 = 0 := by
  ext i; simp

/-- Additivity of `sdpAdjoint`. -/
lemma sdpAdjoint_add [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (X₁ X₂ : Matrix.SymmFrobenius m) :
    sdpAdjoint A (X₁ + X₂) = sdpAdjoint A X₁ + sdpAdjoint A X₂ := by
  ext i; simp [inner_add_right]

/-- Real homogeneity of `sdpAdjoint`. -/
lemma sdpAdjoint_smul [Fintype m] (A : n → Matrix.SymmFrobenius m) (r : ℝ)
    (X : Matrix.SymmFrobenius m) :
    sdpAdjoint A (r • X) = r • sdpAdjoint A X := by
  ext i; simp [inner_smul_right]

/-- Primal feasibility for the primal-max SDP $\max\{\langle B, X \rangle : \mathcal{A}^*(X) = c,\;
X \in \mathbb{S}_+^m\}$. -/
def IsSdpMaxPrimalFeasible [Fintype m] (A : n → Matrix.SymmFrobenius m) (c : n → ℝ)
    (X : Matrix.SymmFrobenius m) : Prop :=
  X ∈ ProperCone.psdCone m ∧ sdpAdjoint A X = c

/-- Definitional equality for `IsSdpMaxPrimalFeasible`. -/
lemma isSdpMaxPrimalFeasible_def [Fintype m] (A : n → Matrix.SymmFrobenius m) (c : n → ℝ)
    (X : Matrix.SymmFrobenius m) :
    IsSdpMaxPrimalFeasible A c X = (X ∈ ProperCone.psdCone m ∧ sdpAdjoint A X = c) := rfl

@[simp, grind =] lemma isSdpMaxPrimalFeasible_iff [Fintype m]
    {A : n → Matrix.SymmFrobenius m} {c : n → ℝ} {X : Matrix.SymmFrobenius m} :
    IsSdpMaxPrimalFeasible A c X ↔ X ∈ ProperCone.psdCone m ∧ sdpAdjoint A X = c := .rfl

/-- Bridge to `CuttingPlane`: `IsSdpMaxPrimalFeasible` coincides with
`Matrix.IsSdpPrimalFeasible`. -/
theorem isSdpMaxPrimalFeasible_iff_matrix [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (c : n → ℝ) (X : Matrix.SymmFrobenius m) :
    IsSdpMaxPrimalFeasible A c X ↔
      Matrix.IsSdpPrimalFeasible (fun i ↦ (A i).toMatrix) c X.toMatrix := by
  rw [isSdpMaxPrimalFeasible_iff, ProperCone.mem_psdCone_iff, Matrix.isSdpPrimalFeasible_iff,
    funext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [sdpAdjoint_apply, Matrix.SymmFrobenius.inner_eq_trace_mul]

end SdpAdjointOnly

section SdpPrimalMaxDualMin

variable {n m : Type*} [Fintype n]

/-- Linear constraint synthesis operator $\mathcal{A}(y) = \sum_{i \in n} y_i A_i$ mapping
`y : n → ℝ` into `Matrix.SymmFrobenius m`. -/
def sdpApply (A : n → Matrix.SymmFrobenius m) (y : n → ℝ) : Matrix.SymmFrobenius m :=
  ∑ i : n, y i • A i

/-- Definitional formula for `sdpApply`. -/
lemma sdpApply_def (A : n → Matrix.SymmFrobenius m) (y : n → ℝ) :
    sdpApply A y = ∑ i : n, y i • A i := rfl

/-- Entrywise evaluation of `(sdpApply A y).toMatrix`. -/
@[simp, grind =] lemma sdpApply_toMatrix_apply (A : n → Matrix.SymmFrobenius m) (y : n → ℝ)
    (j k : m) :
    (sdpApply A y).toMatrix j k = ∑ i : n, y i * (A i).toMatrix j k := by
  simp [sdpApply_def, map_sum, Matrix.sum_apply]

/-- Zero vector maps to zero under `sdpApply`. -/
@[simp] lemma sdpApply_zero (A : n → Matrix.SymmFrobenius m) : sdpApply A 0 = 0 := by
  simp [sdpApply_def]

/-- Additivity of `sdpApply`. -/
lemma sdpApply_add (A : n → Matrix.SymmFrobenius m) (y₁ y₂ : n → ℝ) :
    sdpApply A (y₁ + y₂) = sdpApply A y₁ + sdpApply A y₂ := by
  simp only [sdpApply_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Real homogeneity of `sdpApply`. -/
lemma sdpApply_smul (A : n → Matrix.SymmFrobenius m) (r : ℝ) (y : n → ℝ) :
    sdpApply A (r • y) = r • sdpApply A y := by
  simp only [sdpApply_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- **Adjointness identity**: `inner ℝ (sdpApply A y) X = y ⬝ᵥ sdpAdjoint A X`. -/
theorem inner_sdpApply_eq [Fintype m] (A : n → Matrix.SymmFrobenius m) (y : n → ℝ)
    (X : Matrix.SymmFrobenius m) :
    inner ℝ (sdpApply A y) X = y ⬝ᵥ sdpAdjoint A X := by
  rw [sdpApply_def, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, sdpAdjoint_apply]

/-- Dual feasibility for the dual-min SDP $\min\{c^\top y : \mathcal{A}(y) - B = S,\;
S \in \mathbb{S}_+^m\}$. -/
def IsSdpMinDualFeasible [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) : Prop :=
  S ∈ ProperCone.psdCone m ∧ sdpApply A y - B = S

/-- Definitional equality for `IsSdpMinDualFeasible`. -/
lemma isSdpMinDualFeasible_def [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    IsSdpMinDualFeasible A B y S = (S ∈ ProperCone.psdCone m ∧ sdpApply A y - B = S) := rfl

@[simp, grind =] lemma isSdpMinDualFeasible_iff [Fintype m]
    {A : n → Matrix.SymmFrobenius m} {B : Matrix.SymmFrobenius m} {y : n → ℝ}
    {S : Matrix.SymmFrobenius m} :
    IsSdpMinDualFeasible A B y S ↔ S ∈ ProperCone.psdCone m ∧ sdpApply A y - B = S := .rfl

/-- Joint primal--dual optimality of `(X, y, S)` for the primal-max / dual-min SDP pair. -/
def IsSdpPrimalDualOptimal [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ)
    (S : Matrix.SymmFrobenius m) : Prop :=
  IsSdpMaxPrimalFeasible A c X ∧ IsSdpMinDualFeasible A B y S ∧
    (∀ X', IsSdpMaxPrimalFeasible A c X' → inner ℝ B X' ≤ inner ℝ B X) ∧
    (∀ y' S', IsSdpMinDualFeasible A B y' S' → c ⬝ᵥ y ≤ c ⬝ᵥ y')

/-- Definitional equality for `IsSdpPrimalDualOptimal`. -/
lemma isSdpPrimalDualOptimal_def [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ)
    (S : Matrix.SymmFrobenius m) :
    IsSdpPrimalDualOptimal A B c X y S =
      (IsSdpMaxPrimalFeasible A c X ∧ IsSdpMinDualFeasible A B y S ∧
        (∀ X', IsSdpMaxPrimalFeasible A c X' → inner ℝ B X' ≤ inner ℝ B X) ∧
        (∀ y' S', IsSdpMinDualFeasible A B y' S' → c ⬝ᵥ y ≤ c ⬝ᵥ y')) := rfl

/-- Exact duality-gap identity for feasible primal--dual pairs:
`c ⬝ᵥ y - inner ℝ B X = inner ℝ S X`. -/
theorem sdp_gap_eq [Fintype m] {A : n → Matrix.SymmFrobenius m} {B : Matrix.SymmFrobenius m}
    {c : n → ℝ} {X : Matrix.SymmFrobenius m} {y : n → ℝ} {S : Matrix.SymmFrobenius m}
    (hX : IsSdpMaxPrimalFeasible A c X) (hyS : IsSdpMinDualFeasible A B y S) :
    c ⬝ᵥ y - inner ℝ B X = inner ℝ S X := by
  have h1 : c ⬝ᵥ y = inner ℝ (sdpApply A y) X := by
    rw [inner_sdpApply_eq, hX.2, dotProduct_comm]
  rw [h1, ← hyS.2, inner_sub_left]

/-- **Weak duality** for the primal-max / dual-min SDP pair: `inner ℝ B X ≤ c ⬝ᵥ y`. -/
theorem sdp_weak_duality [Fintype m] {A : n → Matrix.SymmFrobenius m}
    {B : Matrix.SymmFrobenius m} {c : n → ℝ} {X : Matrix.SymmFrobenius m} {y : n → ℝ}
    {S : Matrix.SymmFrobenius m} (hX : IsSdpMaxPrimalFeasible A c X)
    (hyS : IsSdpMinDualFeasible A B y S) :
    inner ℝ B X ≤ c ⬝ᵥ y := by
  have hnn : 0 ≤ inner ℝ S X := ProperCone.inner_nonneg_of_mem_psdCone hyS.1 hX.1
  linarith [sdp_gap_eq hX hyS]

/-- Zero duality gap certifies joint primal--dual optimality `IsSdpPrimalDualOptimal`. -/
theorem isSdpPrimalDualOptimal_of_zero_gap [Fintype m] {A : n → Matrix.SymmFrobenius m}
    {B : Matrix.SymmFrobenius m} {c : n → ℝ} {X : Matrix.SymmFrobenius m} {y : n → ℝ}
    {S : Matrix.SymmFrobenius m} (hX : IsSdpMaxPrimalFeasible A c X)
    (hyS : IsSdpMinDualFeasible A B y S) (hgap : c ⬝ᵥ y = inner ℝ B X) :
    IsSdpPrimalDualOptimal A B c X y S :=
  ⟨hX, hyS, fun _ hX' ↦ (sdp_weak_duality hX' hyS).trans_eq hgap,
    fun _ _ hyS' ↦ hgap.trans_le (sdp_weak_duality hX hyS')⟩

/-- Complementary slackness `X.toMatrix * S.toMatrix = 0` certifies `IsSdpPrimalDualOptimal`. -/
theorem isSdpPrimalDualOptimal_of_mul_eq_zero [Fintype m] {A : n → Matrix.SymmFrobenius m}
    {B : Matrix.SymmFrobenius m} {c : n → ℝ} {X : Matrix.SymmFrobenius m} {y : n → ℝ}
    {S : Matrix.SymmFrobenius m} (hX : IsSdpMaxPrimalFeasible A c X)
    (hyS : IsSdpMinDualFeasible A B y S) (hcs : X.toMatrix * S.toMatrix = 0) :
    IsSdpPrimalDualOptimal A B c X y S := by
  have hinner : inner ℝ S X = 0 := by
    rw [real_inner_comm]
    exact (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX.1 hyS.1).mpr hcs
  have hgap : c ⬝ᵥ y = inner ℝ B X := sub_eq_zero.mp ((sdp_gap_eq hX hyS).trans hinner)
  exact isSdpPrimalDualOptimal_of_zero_gap hX hyS hgap

/-- The matrix slack of `sdpApply A y - B` equals `Matrix.sdpSlack`. -/
theorem toMatrix_sdpApply_sub_eq_sdpSlack (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (y : n → ℝ) :
    (sdpApply A y - B).toMatrix = Matrix.sdpSlack (fun i ↦ (A i).toMatrix) B.toMatrix y := by
  rw [map_sub, sdpApply_def, map_sum, Matrix.sdpSlack_def]
  congr 1

/-- Bridge to `CuttingPlane`: `IsSdpMinDualFeasible` coincides with
`S = sdpApply A y - B` together with `Matrix.IsSdpDualFeasible`. -/
theorem isSdpMinDualFeasible_iff_matrix [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    IsSdpMinDualFeasible A B y S ↔
      S = sdpApply A y - B ∧
        Matrix.IsSdpDualFeasible (fun i ↦ (A i).toMatrix) B.toMatrix y := by
  rw [isSdpMinDualFeasible_iff, ProperCone.mem_psdCone_iff, Matrix.isSdpDualFeasible_iff,
    ← toMatrix_sdpApply_sub_eq_sdpSlack]
  constructor
  · rintro ⟨hS, hEq⟩
    exact ⟨hEq.symm, hEq ▸ hS⟩
  · rintro ⟨rfl, hpsd⟩
    exact ⟨hpsd, rfl⟩

/-- Existence of a PSD slack `S` making `(y, S)` dual feasible is equivalent to
`Matrix.IsSdpDualFeasible`. -/
theorem exists_isSdpMinDualFeasible_iff_matrix [Fintype m] (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (y : n → ℝ) :
    (∃ S, IsSdpMinDualFeasible A B y S) ↔
      Matrix.IsSdpDualFeasible (fun i ↦ (A i).toMatrix) B.toMatrix y := by
  simp only [isSdpMinDualFeasible_iff_matrix]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨sdpApply A y - B, rfl, h⟩⟩

end SdpPrimalMaxDualMin

/-! ### 4. DIMACS Error Measures & Zero-Tolerance Characterization -/

section Dimacs

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma abs_dotProduct_le_vecNorm_mul (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have h1 : |u ⬝ᵥ v| ≤ ∑ i : n, |u i| * |v i| := by
    rw [dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ (abs_mul (u i) (v i)).le
  have h2 : ∑ i : n, |u i| * |v i| ≤
      √(∑ i : n, |u i| ^ 2) * √(∑ i : n, |v i| ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |u i|) (fun i ↦ |v i|)
  have hu : √(∑ i : n, |u i| ^ 2) = vecNorm u := by
    rw [vecNorm_def, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq]
  have hv : √(∑ i : n, |v i| ^ 2) = vecNorm v := by
    rw [vecNorm_def, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq]
  rw [hu, hv] at h2
  exact h1.trans h2

/-- Guarded minimum eigenvalue $\lambda_{\min}(X)$ of `X : Matrix.SymmFrobenius m`, returning `0`
when `m` is empty. -/
noncomputable def symmMinEigenvalue (X : Matrix.SymmFrobenius m) : ℝ :=
  let _ := Classical.propDecidable
  let _ := Classical.decEq m
  if _ : Nonempty m then
    Finset.univ.inf' Finset.univ_nonempty X.isHermitian_toMatrix.eigenvalues
  else 0

/-- Definitional formula for `symmMinEigenvalue`. -/
lemma symmMinEigenvalue_def (X : Matrix.SymmFrobenius m) :
    let _ := Classical.propDecidable
    let _ := Classical.decEq m
    symmMinEigenvalue X =
      if _ : Nonempty m then
        Finset.univ.inf' Finset.univ_nonempty X.isHermitian_toMatrix.eigenvalues
      else 0 := rfl

/-- When `m` is empty, `symmMinEigenvalue X = 0`. -/
@[simp] theorem symmMinEigenvalue_of_isEmpty [IsEmpty m] (X : Matrix.SymmFrobenius m) :
    symmMinEigenvalue X = 0 := by
  let _ := Classical.propDecidable
  rw [symmMinEigenvalue_def]
  split_ifs with h
  · exact False.elim (not_nonempty_iff.mpr ‹IsEmpty m› h)
  · rfl

/-- Every eigenvalue of `X.toMatrix` is at least `symmMinEigenvalue X`. -/
theorem symmMinEigenvalue_le [Nonempty m] [DecidableEq m] (X : Matrix.SymmFrobenius m) (i : m) :
    symmMinEigenvalue X ≤ X.isHermitian_toMatrix.eigenvalues i := by
  let _ := Classical.propDecidable
  rw [symmMinEigenvalue_def]
  split_ifs
  rw [Subsingleton.elim (Classical.decEq m) ‹DecidableEq m›]
  exact Finset.inf'_le X.isHermitian_toMatrix.eigenvalues (Finset.mem_univ i)

/-- On nonempty `m`, `symmMinEigenvalue X` is attained by some eigenvalue of `X.toMatrix`. -/
theorem exists_eigenvalue_eq_symmMinEigenvalue [Nonempty m] [DecidableEq m]
    (X : Matrix.SymmFrobenius m) :
    ∃ i : m, X.isHermitian_toMatrix.eigenvalues i = symmMinEigenvalue X := by
  let _ := Classical.propDecidable
  rw [symmMinEigenvalue_def]
  split_ifs
  rw [Subsingleton.elim (Classical.decEq m) ‹DecidableEq m›]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    X.isHermitian_toMatrix.eigenvalues
  exact ⟨i, hi.symm⟩

/-- `0 ≤ symmMinEigenvalue X` if and only if `X ∈ ProperCone.psdCone m`. -/
theorem symmMinEigenvalue_nonneg_iff (X : Matrix.SymmFrobenius m) :
    0 ≤ symmMinEigenvalue X ↔ X ∈ ProperCone.psdCone m := by
  classical
  rw [ProperCone.mem_psdCone_iff, symmMinEigenvalue_def]
  split_ifs with hm
  · rw [Finset.le_inf'_iff, X.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg]
    exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩
  · have : IsEmpty m := not_nonempty_iff.mp hm
    exact ⟨fun _ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.isHermitian_toMatrix
      fun v ↦ by have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp, fun _ ↦ le_rfl⟩

/-- First DIMACS error measure: normalized primal equality residual
$\mathrm{err}_1 = \lVert \mathcal{A}^*(X) - c \rVert_2 / (1 + \lVert c \rVert_2)$. -/
noncomputable def dimacsErr1 (A : n → Matrix.SymmFrobenius m) (c : n → ℝ)
    (X : Matrix.SymmFrobenius m) : ℝ :=
  vecNorm (sdpAdjoint A X - c) / (1 + vecNorm c)

/-- Definitional formula for `dimacsErr1`. -/
lemma dimacsErr1_def (A : n → Matrix.SymmFrobenius m) (c : n → ℝ) (X : Matrix.SymmFrobenius m) :
    dimacsErr1 A c X = vecNorm (sdpAdjoint A X - c) / (1 + vecNorm c) := rfl

/-- Second DIMACS error measure: normalized primal eigenvalue violation
$\mathrm{err}_2 = \max(0, -\lambda_{\min}(X)) / (1 + \lVert c \rVert_2)$. -/
noncomputable def dimacsErr2 (c : n → ℝ) (X : Matrix.SymmFrobenius m) : ℝ :=
  max 0 (-symmMinEigenvalue X) / (1 + vecNorm c)

/-- Definitional formula for `dimacsErr2`. -/
lemma dimacsErr2_def (c : n → ℝ) (X : Matrix.SymmFrobenius m) :
    dimacsErr2 c X = max 0 (-symmMinEigenvalue X) / (1 + vecNorm c) := rfl

/-- Third DIMACS error measure: normalized dual equality residual
$\mathrm{err}_3 = \lVert \mathcal{A}(y) - B - S \rVert_F / (1 + \lVert B \rVert_F)$. -/
noncomputable def dimacsErr3 (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m)
    (y : n → ℝ) (S : Matrix.SymmFrobenius m) : ℝ :=
  ‖sdpApply A y - B - S‖ / (1 + ‖B‖)

/-- Definitional formula for `dimacsErr3`. -/
lemma dimacsErr3_def (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m) (y : n → ℝ)
    (S : Matrix.SymmFrobenius m) :
    dimacsErr3 A B y S = ‖sdpApply A y - B - S‖ / (1 + ‖B‖) := rfl

/-- Fourth DIMACS error measure: normalized dual eigenvalue violation
$\mathrm{err}_4 = \max(0, -\lambda_{\min}(S)) / (1 + \lVert B \rVert_F)$. -/
noncomputable def dimacsErr4 (B S : Matrix.SymmFrobenius m) : ℝ :=
  max 0 (-symmMinEigenvalue S) / (1 + ‖B‖)

/-- Definitional formula for `dimacsErr4`. -/
lemma dimacsErr4_def (B S : Matrix.SymmFrobenius m) :
    dimacsErr4 B S = max 0 (-symmMinEigenvalue S) / (1 + ‖B‖) := rfl

/-- Fifth DIMACS error measure: normalized duality gap
$\mathrm{err}_5 = (c^\top y - \langle B, X \rangle_F) /
(1 + |\langle B, X \rangle_F| + |c^\top y|)$. -/
noncomputable def dimacsErr5 (B : Matrix.SymmFrobenius m) (c : n → ℝ)
    (X : Matrix.SymmFrobenius m) (y : n → ℝ) : ℝ :=
  (c ⬝ᵥ y - inner ℝ B X) / (1 + |inner ℝ B X| + |c ⬝ᵥ y|)

/-- Definitional formula for `dimacsErr5`. -/
lemma dimacsErr5_def (B : Matrix.SymmFrobenius m) (c : n → ℝ) (X : Matrix.SymmFrobenius m)
    (y : n → ℝ) :
    dimacsErr5 B c X y = (c ⬝ᵥ y - inner ℝ B X) / (1 + |inner ℝ B X| + |c ⬝ᵥ y|) := rfl

/-- Sixth DIMACS error measure: normalized complementary slackness
$\mathrm{err}_6 = \langle S, X \rangle_F / (1 + |\langle B, X \rangle_F| + |c^\top y|)$. -/
noncomputable def dimacsErr6 (B : Matrix.SymmFrobenius m) (c : n → ℝ)
    (X : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) : ℝ :=
  inner ℝ S X / (1 + |inner ℝ B X| + |c ⬝ᵥ y|)

/-- Definitional formula for `dimacsErr6`. -/
lemma dimacsErr6_def (B : Matrix.SymmFrobenius m) (c : n → ℝ) (X : Matrix.SymmFrobenius m)
    (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    dimacsErr6 B c X y S = inner ℝ S X / (1 + |inner ℝ B X| + |c ⬝ᵥ y|) := rfl

/-- Maximum of the six DIMACS error measures $\max(\mathrm{err}_1, \dots, \mathrm{err}_6)$. -/
noncomputable def dimacsTol (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m)
    (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) : ℝ :=
  max (dimacsErr1 A c X)
    (max (dimacsErr2 c X)
      (max (dimacsErr3 A B y S)
        (max (dimacsErr4 B S) (max (dimacsErr5 B c X y) (dimacsErr6 B c X y S)))))

/-- Definitional formula for `dimacsTol`. -/
lemma dimacsTol_def (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m)
    (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    dimacsTol A B c X y S =
      max (dimacsErr1 A c X)
        (max (dimacsErr2 c X)
          (max (dimacsErr3 A B y S)
            (max (dimacsErr4 B S) (max (dimacsErr5 B c X y) (dimacsErr6 B c X y S))))) := rfl

/-- Nonnegativity of `dimacsErr1`. -/
theorem dimacsErr1_nonneg (A : n → Matrix.SymmFrobenius m) (c : n → ℝ)
    (X : Matrix.SymmFrobenius m) : 0 ≤ dimacsErr1 A c X :=
  div_nonneg (vecNorm_nonneg _) (by linarith [vecNorm_nonneg c])

/-- Nonnegativity of `dimacsErr2`. -/
theorem dimacsErr2_nonneg (c : n → ℝ) (X : Matrix.SymmFrobenius m) : 0 ≤ dimacsErr2 c X :=
  div_nonneg (le_max_left _ _) (by linarith [vecNorm_nonneg c])

/-- Nonnegativity of `dimacsErr3`. -/
theorem dimacsErr3_nonneg (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m)
    (y : n → ℝ) (S : Matrix.SymmFrobenius m) : 0 ≤ dimacsErr3 A B y S :=
  div_nonneg (norm_nonneg _) (by linarith [norm_nonneg B])

/-- Nonnegativity of `dimacsErr4`. -/
theorem dimacsErr4_nonneg (B S : Matrix.SymmFrobenius m) : 0 ≤ dimacsErr4 B S :=
  div_nonneg (le_max_left _ _) (by linarith [norm_nonneg B])

/-- Nonnegativity of `dimacsErr6` whenever `X, S ∈ ProperCone.psdCone m`. -/
theorem dimacsErr6_nonneg {B : Matrix.SymmFrobenius m} {c : n → ℝ}
    {X : Matrix.SymmFrobenius m} {y : n → ℝ} {S : Matrix.SymmFrobenius m}
    (hX : X ∈ ProperCone.psdCone m) (hS : S ∈ ProperCone.psdCone m) :
    0 ≤ dimacsErr6 B c X y S :=
  div_nonneg (ProperCone.inner_nonneg_of_mem_psdCone hS hX) (by positivity)

/-- Nonnegativity of `dimacsTol`. -/
theorem dimacsTol_nonneg (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m)
    (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    0 ≤ dimacsTol A B c X y S :=
  (dimacsErr1_nonneg A c X).trans (le_max_left _ _)

/-- Exact identity relating the duality gap minus complementarity to the primal and dual
equality residuals: `c ⬝ᵥ y - inner ℝ B X - inner ℝ S X` equals
`- (y ⬝ᵥ (sdpAdjoint A X - c)) + inner ℝ (sdpApply A y - B - S) X`. -/
theorem sdp_gap_sub_comp_eq (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m)
    (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    c ⬝ᵥ y - inner ℝ B X - inner ℝ S X =
      - (y ⬝ᵥ (sdpAdjoint A X - c)) + inner ℝ (sdpApply A y - B - S) X := by
  rw [dotProduct_sub, inner_sub_left, inner_sub_left, inner_sdpApply_eq, dotProduct_comm c y]
  ring

/-- Normalized `|dimacsErr5 - dimacsErr6|` bound with the shared scaling denominator:
`|dimacsErr5 B c X y - dimacsErr6 B c X y S| ≤ ((1 + vecNorm c) * vecNorm y * dimacsErr1 A c X +
(1 + ‖B‖) * ‖X‖ * dimacsErr3 A B y S) / (1 + |inner ℝ B X| + |c ⬝ᵥ y|)`. -/
theorem abs_dimacsErr5_sub_dimacsErr6_le_div (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ)
    (S : Matrix.SymmFrobenius m) :
    |dimacsErr5 B c X y - dimacsErr6 B c X y S| ≤
      ((1 + vecNorm c) * vecNorm y * dimacsErr1 A c X +
        (1 + ‖B‖) * ‖X‖ * dimacsErr3 A B y S) / (1 + |inner ℝ B X| + |c ⬝ᵥ y|) := by
  set D : ℝ := 1 + |inner ℝ B X| + |c ⬝ᵥ y|
  have hD_pos : 0 < D := by positivity
  have hc_pos : 0 < 1 + vecNorm c := by linarith [vecNorm_nonneg c]
  have hB_pos : 0 < 1 + ‖B‖ := by linarith [norm_nonneg B]
  have hdiff :
      dimacsErr5 B c X y - dimacsErr6 B c X y S =
        (- (y ⬝ᵥ (sdpAdjoint A X - c)) + inner ℝ (sdpApply A y - B - S) X) / D := by
    rw [dimacsErr5_def, dimacsErr6_def, ← sub_div, sdp_gap_sub_comp_eq A B c X y S]
  have hnum :
      |- (y ⬝ᵥ (sdpAdjoint A X - c)) + inner ℝ (sdpApply A y - B - S) X| ≤
        (1 + vecNorm c) * vecNorm y * dimacsErr1 A c X +
          (1 + ‖B‖) * ‖X‖ * dimacsErr3 A B y S := by
    have htri := abs_add_le (- (y ⬝ᵥ (sdpAdjoint A X - c))) (inner ℝ (sdpApply A y - B - S) X)
    rw [abs_neg] at htri
    have h1 : |y ⬝ᵥ (sdpAdjoint A X - c)| ≤ vecNorm y * vecNorm (sdpAdjoint A X - c) :=
      abs_dotProduct_le_vecNorm_mul y (sdpAdjoint A X - c)
    have h2 : |inner ℝ (sdpApply A y - B - S) X| ≤ ‖sdpApply A y - B - S‖ * ‖X‖ :=
      abs_real_inner_le_norm (sdpApply A y - B - S) X
    have he1 : (1 + vecNorm c) * dimacsErr1 A c X = vecNorm (sdpAdjoint A X - c) := by
      rw [dimacsErr1_def, mul_div_cancel₀ _ hc_pos.ne']
    have he3 : (1 + ‖B‖) * dimacsErr3 A B y S = ‖sdpApply A y - B - S‖ := by
      rw [dimacsErr3_def, mul_div_cancel₀ _ hB_pos.ne']
    calc |- (y ⬝ᵥ (sdpAdjoint A X - c)) + inner ℝ (sdpApply A y - B - S) X|
      _ ≤ vecNorm y * vecNorm (sdpAdjoint A X - c) + ‖sdpApply A y - B - S‖ * ‖X‖ := by
          linarith [htri, h1, h2]
      _ = (1 + vecNorm c) * vecNorm y * dimacsErr1 A c X +
          (1 + ‖B‖) * ‖X‖ * dimacsErr3 A B y S := by
          rw [← he1, ← he3]; ring
  rw [hdiff, abs_div, abs_of_pos hD_pos]
  exact div_le_div_of_nonneg_right hnum hD_pos.le

/-- Unscaled `|dimacsErr5 - dimacsErr6|` bound in terms of `dimacsErr1`, `dimacsErr3`,
`vecNorm y`, and `‖X‖`. -/
theorem abs_dimacsErr5_sub_dimacsErr6_le (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ)
    (S : Matrix.SymmFrobenius m) :
    |dimacsErr5 B c X y - dimacsErr6 B c X y S| ≤
      (1 + vecNorm c) * vecNorm y * dimacsErr1 A c X +
        (1 + ‖B‖) * ‖X‖ * dimacsErr3 A B y S := by
  have hD_ge : 1 ≤ 1 + |inner ℝ B X| + |c ⬝ᵥ y| := by
    linarith [abs_nonneg (inner ℝ B X), abs_nonneg (c ⬝ᵥ y)]
  have hnum_nn : 0 ≤ (1 + vecNorm c) * vecNorm y * dimacsErr1 A c X +
      (1 + ‖B‖) * ‖X‖ * dimacsErr3 A B y S := by
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (by linarith [vecNorm_nonneg c]) (vecNorm_nonneg y))
        (dimacsErr1_nonneg A c X)
    · exact mul_nonneg (mul_nonneg (by linarith [norm_nonneg B]) (norm_nonneg X))
        (dimacsErr3_nonneg A B y S)
  exact (abs_dimacsErr5_sub_dimacsErr6_le_div A B c X y S).trans
    (div_le_self hnum_nn hD_ge)

private lemma dimacsErr1_eq_zero_iff (A : n → Matrix.SymmFrobenius m) (c : n → ℝ)
    (X : Matrix.SymmFrobenius m) :
    dimacsErr1 A c X = 0 ↔ sdpAdjoint A X = c := by
  have hc_pos : 0 < 1 + vecNorm c := by linarith [vecNorm_nonneg c]
  rw [dimacsErr1_def, div_eq_zero_iff, or_iff_left hc_pos.ne', vecNorm_eq_zero_iff, sub_eq_zero]

private lemma dimacsErr2_eq_zero_iff (c : n → ℝ) (X : Matrix.SymmFrobenius m) :
    dimacsErr2 c X = 0 ↔ X ∈ ProperCone.psdCone m := by
  have hc_pos : 0 < 1 + vecNorm c := by linarith [vecNorm_nonneg c]
  rw [dimacsErr2_def, div_eq_zero_iff, or_iff_left hc_pos.ne',
    ← symmMinEigenvalue_nonneg_iff, max_eq_left_iff, neg_nonpos]

private lemma dimacsErr3_eq_zero_iff (A : n → Matrix.SymmFrobenius m)
    (B : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    dimacsErr3 A B y S = 0 ↔ sdpApply A y - B = S := by
  have hB_pos : 0 < 1 + ‖B‖ := by linarith [norm_nonneg B]
  rw [dimacsErr3_def, div_eq_zero_iff, or_iff_left hB_pos.ne', norm_eq_zero, sub_eq_zero]

private lemma dimacsErr4_eq_zero_iff (B S : Matrix.SymmFrobenius m) :
    dimacsErr4 B S = 0 ↔ S ∈ ProperCone.psdCone m := by
  have hB_pos : 0 < 1 + ‖B‖ := by linarith [norm_nonneg B]
  rw [dimacsErr4_def, div_eq_zero_iff, or_iff_left hB_pos.ne',
    ← symmMinEigenvalue_nonneg_iff, max_eq_left_iff, neg_nonpos]

/-- **Zero-tolerance DIMACS KKT characterization**: `dimacsTol A B c X y S = 0` holds if and
only if `X` is primal feasible, `(y, S)` is dual feasible, and complementary slackness
`X.toMatrix * S.toMatrix = 0` holds. -/
theorem dimacsTol_eq_zero_iff (A : n → Matrix.SymmFrobenius m) (B : Matrix.SymmFrobenius m)
    (c : n → ℝ) (X : Matrix.SymmFrobenius m) (y : n → ℝ) (S : Matrix.SymmFrobenius m) :
    dimacsTol A B c X y S = 0 ↔
      IsSdpMaxPrimalFeasible A c X ∧ IsSdpMinDualFeasible A B y S ∧
        X.toMatrix * S.toMatrix = 0 := by
  constructor
  · intro htol
    have hle1 : dimacsErr1 A c X ≤ 0 := htol ▸ le_max_left _ _
    have hle2 : dimacsErr2 c X ≤ 0 := htol ▸ (le_max_left _ _).trans (le_max_right _ _)
    have hle3 : dimacsErr3 A B y S ≤ 0 :=
      htol ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hle4 : dimacsErr4 B S ≤ 0 :=
      htol ▸ (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hle6 : dimacsErr6 B c X y S ≤ 0 :=
      htol ▸ (le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have he1 : dimacsErr1 A c X = 0 := le_antisymm hle1 (dimacsErr1_nonneg A c X)
    have he2 : dimacsErr2 c X = 0 := le_antisymm hle2 (dimacsErr2_nonneg c X)
    have he3 : dimacsErr3 A B y S = 0 := le_antisymm hle3 (dimacsErr3_nonneg A B y S)
    have he4 : dimacsErr4 B S = 0 := le_antisymm hle4 (dimacsErr4_nonneg B S)
    have hX : IsSdpMaxPrimalFeasible A c X :=
      ⟨(dimacsErr2_eq_zero_iff c X).mp he2, (dimacsErr1_eq_zero_iff A c X).mp he1⟩
    have hyS : IsSdpMinDualFeasible A B y S :=
      ⟨(dimacsErr4_eq_zero_iff B S).mp he4, (dimacsErr3_eq_zero_iff A B y S).mp he3⟩
    have he6 : dimacsErr6 B c X y S = 0 := le_antisymm hle6 (dimacsErr6_nonneg hX.1 hyS.1)
    have hD_pos : 0 < 1 + |inner ℝ B X| + |c ⬝ᵥ y| := by positivity
    rw [dimacsErr6_def, div_eq_zero_iff, or_iff_left hD_pos.ne', real_inner_comm] at he6
    exact ⟨hX, hyS, (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX.1 hyS.1).mp he6⟩
  · rintro ⟨hX, hyS, hcs⟩
    have he1 : dimacsErr1 A c X = 0 := (dimacsErr1_eq_zero_iff A c X).mpr hX.2
    have he2 : dimacsErr2 c X = 0 := (dimacsErr2_eq_zero_iff c X).mpr hX.1
    have he3 : dimacsErr3 A B y S = 0 := (dimacsErr3_eq_zero_iff A B y S).mpr hyS.2
    have he4 : dimacsErr4 B S = 0 := (dimacsErr4_eq_zero_iff B S).mpr hyS.1
    have hinner : inner ℝ S X = 0 := by
      rw [real_inner_comm]
      exact (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX.1 hyS.1).mpr hcs
    have he6 : dimacsErr6 B c X y S = 0 := by rw [dimacsErr6_def, hinner, zero_div]
    have he5 : dimacsErr5 B c X y = 0 := by
      rw [dimacsErr5_def, sdp_gap_eq hX hyS, hinner, zero_div]
    rw [dimacsTol_def, he1, he2, he3, he4, he5, he6]
    simp

/-- Zero DIMACS tolerance certifies `IsSdpPrimalDualOptimal`. -/
theorem isSdpPrimalDualOptimal_of_dimacsTol_eq_zero {A : n → Matrix.SymmFrobenius m}
    {B : Matrix.SymmFrobenius m} {c : n → ℝ} {X : Matrix.SymmFrobenius m} {y : n → ℝ}
    {S : Matrix.SymmFrobenius m} (htol : dimacsTol A B c X y S = 0) :
    IsSdpPrimalDualOptimal A B c X y S := by
  obtain ⟨hX, hyS, hcs⟩ := (dimacsTol_eq_zero_iff A B c X y S).mp htol
  exact isSdpPrimalDualOptimal_of_mul_eq_zero hX hyS hcs

end Dimacs

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

private lemma symm_mat2 {a b d : ℝ} : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma posDef_of_mul_transpose_fin2 {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hL00 : L 0 0 ≠ 0) (hL11 : L 1 1 ≠ 0) (hL01 : L 0 1 = 0) :
    (L * Lᵀ).PosDef := by
  have hLtri : L.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact hL01
    · simp at hij
    · simp at hij
  have hLunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hLtri, Fin.prod_univ_two,
      isUnit_iff_ne_zero]
    exact mul_ne_zero hL00 hL11
  have hinj : Function.Injective Lᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det L).mp hLunit
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_one] using (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same hinj

/-- **Non-identity Cholesky--SVD NT witness on `Fin 2`**: non-commuting positive definite matrices
`X = [[625, -375], [-375, 2250]]` and `S = [[225, -165], [-165, 265]]` with lower-triangular
factors `L_X, L_S`, orthogonal rotations `U, V`, and `σ = ![225, 900]` satisfy all Cholesky--SVD
identities and `ntSvdScaling (ntSvdFactor L_X V σ) = Matrix.sdpNtMatrixW X S ≠ 1`. -/
theorem exists_ntSvd_witness_fin_two :
    ∃ X S L_X L_S U V : Matrix (Fin 2) (Fin 2) ℝ, ∃ σ : Fin 2 → ℝ,
      X.PosDef ∧ S.PosDef ∧ X ≠ 1 ∧ S ≠ 1 ∧ X * S ≠ S * X ∧
      L_X.IsLowerTriangular ∧ L_S.IsLowerTriangular ∧ X = L_X * L_Xᵀ ∧ S = L_S * L_Sᵀ ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ i, 0 < σ i) ∧ L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ ∧
      (ntSvdFactor L_X V σ)ᵀ * S * ntSvdFactor L_X V σ = Matrix.diagonal σ ∧
      (ntSvdFactor L_X V σ)⁻¹ * X * (ntSvdFactor L_X V σ)⁻¹ᵀ = Matrix.diagonal σ ∧
      ntSvdScaling (ntSvdFactor L_X V σ) * S * ntSvdScaling (ntSvdFactor L_X V σ) = X ∧
      ntSvdScaling (ntSvdFactor L_X V σ) = Matrix.sdpNtMatrixW X S ∧
      Matrix.sdpNtMatrixW X S ≠ 1 := by
  let L_X := mat2 25 0 (-15) 45
  let L_S := mat2 15 0 (-11) 12
  let U := mat2 (3 / 5) (-4 / 5) (4 / 5) (3 / 5)
  let V := mat2 (4 / 5) (-3 / 5) (3 / 5) (4 / 5)
  let σ : Fin 2 → ℝ := ![225, 900]
  let X := L_X * L_Xᵀ
  let S := L_S * L_Sᵀ
  have hX : X.PosDef := posDef_of_mul_transpose_fin2 (by norm_num [L_X, mat2])
    (by norm_num [L_X, mat2]) (by norm_num [L_X, mat2])
  have hS : S.PosDef := posDef_of_mul_transpose_fin2 (by norm_num [L_S, mat2])
    (by norm_num [L_S, mat2]) (by norm_num [L_S, mat2])
  have hX1 : X ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [X, L_X, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hS1 : S ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [S, L_S, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hXS : X * S ≠ S * X := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [X, S, L_X, L_S, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hLX_tri : L_X.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all [L_X, mat2]
  have hLS_tri : L_S.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all [L_S, mat2]
  have hUl : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [U, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hUr : U * Uᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [U, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hVl : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [V, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hVr : V * Vᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [V, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hsvd : L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [L_S, L_X, U, V, σ, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_eq := ntSvdScaling_ntSvdFactor_eq_sdpNtMatrixW hX hS rfl rfl hUl hVl hVr hσ hsvd
  have hW_ne : Matrix.sdpNtMatrixW X S ≠ 1 := fun h1 ↦ by
    have hmul := Matrix.sdpNtMatrixW_mul_mul_sdpNtMatrixW hX hS
    rw [h1, Matrix.one_mul, Matrix.mul_one] at hmul
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmul
    norm_num [X, S, L_X, L_S, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨X, S, L_X, L_S, U, V, σ, hX, hS, hX1, hS1, hXS, hLX_tri, hLS_tri, rfl, rfl,
    hUl, hUr, hVl, hVr, hσ, hsvd,
    ntSvdFactor_transpose_mul_mul rfl hUl hVl hσ hsvd,
    inv_ntSvdFactor_mul_mul_inv_transpose hX rfl hVl hVr hσ,
    ntSvdScaling_ntSvdFactor_mul_mul hX rfl rfl hUl hVl hVr hσ hsvd, hW_eq, hW_ne⟩

/-- **PD Schur matrix witness & linear-independence sharpness on `Fin 2`**: for linearly
independent `A₀ = E₀₀`, `A₁ = E₀₁ + E₁₀` and `W = [[2, 1], [1, 2]] ≻ 0`, `sdpSchurMatrix A W`
is positive definite and equals `[[4, 4], [4, 10]]`, whereas dropping linear independence yields a
PSD non-PD Schur matrix. -/
theorem exists_sdpSchurMatrix_witness_fin_two :
    ∃ (A B : Fin 2 → Matrix.SymmFrobenius (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
      W.PosDef ∧ LinearIndependent ℝ A ∧ ¬ LinearIndependent ℝ B ∧
      (sdpSchurMatrix A W).PosDef ∧
      sdpSchurMatrix A W =
        Matrix.of (fun i j ↦ if i = 0 then (4 : ℝ) else if j = 0 then 4 else 10) ∧
      (sdpSchurMatrix B W).PosSemidef ∧ ¬ (sdpSchurMatrix B W).PosDef := by
  let A : Fin 2 → Matrix.SymmFrobenius (Fin 2) := fun i ↦
    if i = 0 then Matrix.SymmFrobenius.symmSingle 0 0 else Matrix.SymmFrobenius.symmSingle 0 1
  let B : Fin 2 → Matrix.SymmFrobenius (Fin 2) := fun _ ↦ Matrix.SymmFrobenius.symmSingle 0 0
  let W : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 1 1 2
  have hW_symm : W.IsSymm := symm_mat2
  have hW_pd : W.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hW_symm) fun v hv ↦ ?_
    have hsum_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra! hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    have hquad : star v ⬝ᵥ (W *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, W, mat2]
      norm_num; ring
    rw [hquad]
    linarith [sq_nonneg (v 0 + v 1)]
  have hA_li : LinearIndependent ℝ A := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h01_00 : (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 1).toMatrix 0 0 = 0 :=
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inr zero_ne_one) (.inl zero_ne_one)
    have h00_01 : (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix 0 1 = 0 :=
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inr one_ne_zero) (.inr one_ne_zero)
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) hc
    have h01 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 1) hc
    simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, map_add, map_smul,
      map_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, A] at h00 h01
    rw [h01_00, Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left, mul_zero, mul_one,
      add_zero] at h00
    rw [h00_01, Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left, mul_zero, mul_one,
      zero_add] at h01
    fin_cases i
    · exact h00
    · exact h01
  have hB_dep : ¬ LinearIndependent ℝ B := fun h ↦ by
    have hc := Fintype.linearIndependent_iff.mp h ![1, -1]
      (by rw [Fin.sum_univ_two]; simp [B]) 0
    norm_num at hc
  have hM_eq : sdpSchurMatrix A W =
      Matrix.of (fun i j ↦ if i = 0 then (4 : ℝ) else if j = 0 then 4 else 10) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sdpSchurMatrix_apply, A, W, mat2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply] <;> norm_num
  have hB_not_pd : ¬ (sdpSchurMatrix B W).PosDef := fun hpd ↦ by
    have hq := hpd.dotProduct_mulVec_pos (x := ![1, -1]) (fun h0 ↦ by
      have h := congrFun h0 0; norm_num at h)
    have hquad : star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (sdpSchurMatrix B W *ᵥ ![1, -1]) = 0 := by
      simp [star_trivial, dotProduct, Matrix.mulVec, sdpSchurMatrix_apply, B, W, mat2,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    linarith
  exact ⟨A, B, W, hW_pd, hA_li, hB_dep, posDef_sdpSchurMatrix hW_pd hA_li, hM_eq,
    posSemidef_sdpSchurMatrix B hW_pd.posSemidef, hB_not_pd⟩

/-- Constraint operator `A₀ = I₂` for the `Fin 2` DIMACS witnesses. -/
def dimacsWitnessA : Fin 1 → Matrix.SymmFrobenius (Fin 2) :=
  fun _ ↦ Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one

/-- Objective matrix `B = diag(2, 1)` for the `Fin 2` DIMACS witnesses. -/
def dimacsWitnessB : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![2, (1 : ℝ)]) (Matrix.isSymm_diagonal _)

/-- Right-hand side `c = ![1]` for the `Fin 2` DIMACS witnesses. -/
def dimacsWitnessC : Fin 1 → ℝ := fun _ ↦ 1

private lemma diag_mem_psdCone_fin2 {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) :
    Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![d₀, d₁]) (Matrix.isSymm_diagonal _) ∈
      ProperCone.psdCone (Fin 2) := by
  rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> assumption

/-- **Optimal `dimacsTol = 0` witness on `Fin 2`**: for `A₀ = I₂`, `B = diag(2, 1)`, `c = ![1]`,
the pair `X* = diag(1, 0)`, `y* = ![2]`, `S* = diag(0, 1)` attains `dimacsTol = 0` and
`IsSdpPrimalDualOptimal`. -/
theorem exists_dimacs_optimal_witness_fin_two :
    ∃ (X S : Matrix.SymmFrobenius (Fin 2)) (y : Fin 1 → ℝ),
      dimacsTol dimacsWitnessA dimacsWitnessB dimacsWitnessC X y S = 0 ∧
      IsSdpPrimalDualOptimal dimacsWitnessA dimacsWitnessB dimacsWitnessC X y S ∧
      inner ℝ dimacsWitnessB X = 2 ∧ dimacsWitnessC ⬝ᵥ y = 2 := by
  let X := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![1, (0 : ℝ)]) (Matrix.isSymm_diagonal _)
  let S := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![0, (1 : ℝ)]) (Matrix.isSymm_diagonal _)
  let y : Fin 1 → ℝ := ![2]
  have hX : IsSdpMaxPrimalFeasible dimacsWitnessA dimacsWitnessC X := by
    refine ⟨diag_mem_psdCone_fin2 zero_le_one le_rfl, ?_⟩
    ext i; fin_cases i
    simp [sdpAdjoint_apply, Matrix.SymmFrobenius.inner_eq_trace_mul, dimacsWitnessA,
      dimacsWitnessC, X, Matrix.trace, Fin.sum_univ_two]
  have hyS : IsSdpMinDualFeasible dimacsWitnessA dimacsWitnessB y S := by
    refine ⟨diag_mem_psdCone_fin2 le_rfl zero_le_one, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sdpApply_def, dimacsWitnessA, dimacsWitnessB, y, S]
    norm_num
  have hcs : X.toMatrix * S.toMatrix = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, S, Matrix.mul_apply, Fin.sum_univ_two]
  have htol : dimacsTol dimacsWitnessA dimacsWitnessB dimacsWitnessC X y S = 0 :=
    (dimacsTol_eq_zero_iff dimacsWitnessA dimacsWitnessB dimacsWitnessC X y S).mpr ⟨hX, hyS, hcs⟩
  have hobjP : inner ℝ dimacsWitnessB X = 2 := by
    simp [Matrix.SymmFrobenius.inner_eq_trace_mul, dimacsWitnessB, X, Matrix.trace,
      Fin.sum_univ_two]
  have hobjD : dimacsWitnessC ⬝ᵥ y = 2 := by norm_num [dotProduct, dimacsWitnessC, y]
  exact ⟨X, S, y, htol, isSdpPrimalDualOptimal_of_dimacsTol_eq_zero htol, hobjP, hobjD⟩

/-- **Feasible non-optimal & infeasible DIMACS witnesses on `Fin 2`**: on the same problem,
`X₁ = (1/2) I₂`, `y₁ = ![3]`, `S₁ = diag(1, 2)` is strictly feasible with `err₁ = err₂ = err₃ =
err₄ = 0` and `err₅ = err₆ = 3/11 > 0`, whereas `X₂ = diag(1, -1)` violates `psdCone` and yields
`err₂ > 0`. -/
theorem exists_dimacs_feasible_nonoptimal_witness_fin_two :
    ∃ (X₁ S₁ X₂ : Matrix.SymmFrobenius (Fin 2)) (y₁ : Fin 1 → ℝ),
      IsSdpMaxPrimalFeasible dimacsWitnessA dimacsWitnessC X₁ ∧
      IsSdpMinDualFeasible dimacsWitnessA dimacsWitnessB y₁ S₁ ∧
      dimacsErr1 dimacsWitnessA dimacsWitnessC X₁ = 0 ∧
      dimacsErr2 dimacsWitnessC X₁ = 0 ∧
      dimacsErr3 dimacsWitnessA dimacsWitnessB y₁ S₁ = 0 ∧
      dimacsErr4 dimacsWitnessB S₁ = 0 ∧
      dimacsErr5 dimacsWitnessB dimacsWitnessC X₁ y₁ = 3 / 11 ∧
      dimacsErr6 dimacsWitnessB dimacsWitnessC X₁ y₁ S₁ = 3 / 11 ∧
      0 < dimacsTol dimacsWitnessA dimacsWitnessB dimacsWitnessC X₁ y₁ S₁ ∧
      ¬ IsSdpPrimalDualOptimal dimacsWitnessA dimacsWitnessB dimacsWitnessC X₁ y₁ S₁ ∧
      0 < dimacsErr2 dimacsWitnessC X₂ := by
  let X₁ := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![1 / 2, (1 / 2 : ℝ)])
    (Matrix.isSymm_diagonal _)
  let S₁ := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![1, (2 : ℝ)])
    (Matrix.isSymm_diagonal _)
  let X₂ := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![1, (-1 : ℝ)])
    (Matrix.isSymm_diagonal _)
  let y₁ : Fin 1 → ℝ := ![3]
  have hX₁ : IsSdpMaxPrimalFeasible dimacsWitnessA dimacsWitnessC X₁ := by
    refine ⟨diag_mem_psdCone_fin2 (by norm_num) (by norm_num), ?_⟩
    ext i; fin_cases i
    simp [sdpAdjoint_apply, Matrix.SymmFrobenius.inner_eq_trace_mul, dimacsWitnessA,
      dimacsWitnessC, X₁, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hyS₁ : IsSdpMinDualFeasible dimacsWitnessA dimacsWitnessB y₁ S₁ := by
    refine ⟨diag_mem_psdCone_fin2 zero_le_one zero_le_two, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sdpApply_def, dimacsWitnessA, dimacsWitnessB, y₁, S₁] <;> norm_num
  have he1 : dimacsErr1 dimacsWitnessA dimacsWitnessC X₁ = 0 :=
    (dimacsErr1_eq_zero_iff dimacsWitnessA dimacsWitnessC X₁).mpr hX₁.2
  have he2 : dimacsErr2 dimacsWitnessC X₁ = 0 :=
    (dimacsErr2_eq_zero_iff dimacsWitnessC X₁).mpr hX₁.1
  have he3 : dimacsErr3 dimacsWitnessA dimacsWitnessB y₁ S₁ = 0 :=
    (dimacsErr3_eq_zero_iff dimacsWitnessA dimacsWitnessB y₁ S₁).mpr hyS₁.2
  have he4 : dimacsErr4 dimacsWitnessB S₁ = 0 :=
    (dimacsErr4_eq_zero_iff dimacsWitnessB S₁).mpr hyS₁.1
  have hB_X₁ : inner ℝ dimacsWitnessB X₁ = 3 / 2 := by
    simp [Matrix.SymmFrobenius.inner_eq_trace_mul, dimacsWitnessB, X₁, Matrix.trace,
      Fin.sum_univ_two]
    norm_num
  have hc_y₁ : dimacsWitnessC ⬝ᵥ y₁ = 3 := by norm_num [dotProduct, dimacsWitnessC, y₁]
  have he5 : dimacsErr5 dimacsWitnessB dimacsWitnessC X₁ y₁ = 3 / 11 := by
    rw [dimacsErr5_def, hB_X₁, hc_y₁]; norm_num
  have he6 : dimacsErr6 dimacsWitnessB dimacsWitnessC X₁ y₁ S₁ = 3 / 11 := by
    rw [dimacsErr6_def, sdp_gap_eq hX₁ hyS₁ |>.symm, hB_X₁, hc_y₁]; norm_num
  have htol_pos : 0 < dimacsTol dimacsWitnessA dimacsWitnessB dimacsWitnessC X₁ y₁ S₁ := by
    rw [dimacsTol_def, he1, he2, he3, he4, he5, he6]; norm_num
  have hnot_opt : ¬ IsSdpPrimalDualOptimal dimacsWitnessA dimacsWitnessB dimacsWitnessC X₁ y₁ S₁ :=
    fun hopt ↦ by
      obtain ⟨Xstar, _, _, _, hXstar_feas, hBstar, -⟩ := exists_dimacs_optimal_witness_fin_two
      have hle := hopt.2.2.1 Xstar hXstar_feas.1
      linarith [hB_X₁, hBstar]
  have he2_X₂ : 0 < dimacsErr2 dimacsWitnessC X₂ := by
    have hnot : X₂ ∉ ProperCone.psdCone (Fin 2) := by
      rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      intro hpsd
      have h1 := hpsd.diag_nonneg (i := 1)
      norm_num [X₂] at h1
    have hneg : symmMinEigenvalue X₂ < 0 :=
      lt_of_not_ge fun hge ↦ hnot ((symmMinEigenvalue_nonneg_iff X₂).mp hge)
    have hpos : 0 < max 0 (-symmMinEigenvalue X₂) := lt_max_of_lt_right (neg_pos.mpr hneg)
    have hc_pos : 0 < 1 + vecNorm dimacsWitnessC := by linarith [vecNorm_nonneg dimacsWitnessC]
    exact div_pos hpos hc_pos
  exact ⟨X₁, S₁, X₂, y₁, hX₁, hyS₁, he1, he2, he3, he4, he5, he6, htol_pos, hnot_opt, he2_X₂⟩

end Witnesses

end Optimization.InteriorPoint
