module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import PaperLib.LinearAlgebra.Matrix.PartitionedPinv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tikhonov Norm-Squared Expansion, Strict Monotonicity, and Spectral Forms

Exact norm-squared, monotonicity, continuity, and spectral identities for Tikhonov regularization
`A.tikhonovMatrix lam = (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) and
real full singular value decompositions `Matrix.FullSVD`.

## Main declarations

- `Matrix.norm_sq_tikhonovMatrix_toEuclideanLin_eq_sub`,
  `Matrix.norm_sq_pinv_sub_two_mul_le_norm_sq_tikhonovMatrix`,
  `Matrix.mul_norm_sq_sub_norm_sq_tikhonovMatrix_eq`,
  `Matrix.norm_tikhonovMatrix_toEuclideanLin_strictAntiOn`,
  `Matrix.continuousOn_tikhonovMatrix`, `Matrix.existsUnique_tikhonovMatrix_norm_eq`,
  `Matrix.inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_of_ker`,
  `Matrix.re_inner_inv_conjTranspose_mul_self_add_smul_one_le`,
  `Matrix.re_inner_inv_conjTranspose_mul_self_add_smul_one_eq_sum_singularValues`,
  `Matrix.re_inner_inv_conjTranspose_mul_self_add_smul_one_eq_sum_rightSingularBasis`,
  `Matrix.tikhonovExpansion_fin_one_two_witness`,
  `Matrix.re_inner_inv_conjTranspose_mul_self_add_smul_one_sharp_fin_one_two`.
-/

public section

open Filter Set
open scoped Matrix ComplexOrder InnerProductSpace Topology

namespace Matrix

private lemma toEuclideanLin_mul_apply {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_add_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (B : Matrix n n 𝕜) (c : 𝕜) (x : EuclideanSpace 𝕜 n) :
    (B + c • 1).toEuclideanLin x = B.toEuclideanLin x + c • x := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, toEuclideanLin,
    toLpLin_one, LinearMap.id_apply]

/-! ### 1. Exact Global Tikhonov Norm-Squared Expansion -/

section PinvAlgebra

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Penrose relation `(A.pinv * A.pinvᴴ) * (Aᴴ * A) = A.pinv * A`. -/
theorem pinv_mul_conjTranspose_pinv_mul_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    (A.pinv * A.pinvᴴ) * (Aᴴ * A) = A.pinv * A := by
  rw [Matrix.mul_assoc A.pinv, ← Matrix.mul_assoc A.pinvᴴ, ← conjTranspose_mul,
    (isHermitian_mul_pinv A).eq]
  simp only [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- Penrose factorization `(A.pinv * A.pinvᴴ) * Aᴴ = A.pinv`. -/
theorem pinv_mul_conjTranspose_pinv_mul_conjTranspose (A : Matrix m n 𝕜) :
    (A.pinv * A.pinvᴴ) * Aᴴ = A.pinv := by
  rw [Matrix.mul_assoc, ← conjTranspose_mul, (isHermitian_mul_pinv A).eq, ← Matrix.mul_assoc,
    pinv_mul_self_mul_pinv]

end PinvAlgebra

section TikhonovExpansionSection

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The row-space projector `A.pinv * A` fixes `A.pinv.toEuclideanLin b`. -/
theorem pinv_mul_self_toEuclideanLin_pinv (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    (A.pinv * A).toEuclideanLin (A.pinv.toEuclideanLin b) = A.pinv.toEuclideanLin b := by
  rw [← toEuclideanLin_mul_apply, pinv_mul_self_mul_pinv]

/-- For `0 < lam`, the Tikhonov normal operator maps `(A.tikhonovMatrix lam).toEuclideanLin b`
to `(Aᴴ * A).toEuclideanLin (A.pinv.toEuclideanLin b)`. -/
theorem conjTranspose_mul_self_add_smul_one_toEuclideanLin_tikhonovMatrix
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) :
    (Aᴴ * A + (lam : 𝕜) • 1).toEuclideanLin ((A.tikhonovMatrix lam).toEuclideanLin b) =
      (Aᴴ * A).toEuclideanLin (A.pinv.toEuclideanLin b) := by
  have hdetP := (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  conv_lhs =>
    rw [← toEuclideanLin_mul_apply, tikhonovMatrix_def, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdetP, Matrix.one_mul, ← conjTranspose_mul_self_mul_pinv A]
  rw [toEuclideanLin_mul_apply]

omit [DecidableEq m] in
/-- The row-space projector `A.pinv * A` stabilizes `A.tikhonovMatrix lam` on the left. -/
theorem pinv_mul_self_mul_tikhonovMatrix (A : Matrix m n 𝕜) (lam : ℝ) :
    (A.pinv * A) * A.tikhonovMatrix lam = A.tikhonovMatrix lam := by
  rw [tikhonovMatrix_def]
  set M := Aᴴ * A + (lam : 𝕜) • (1 : Matrix n n 𝕜)
  by_cases hdet : IsUnit M.det
  · have hcomm : (A.pinv * A) * M = M * (A.pinv * A) := by
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, pinv_mul_self_mul_conjTranspose,
        conjTranspose_mul_self_mul_pinv]
    rw [← Matrix.mul_assoc, show (A.pinv * A) * M⁻¹ = M⁻¹ * (A.pinv * A) by
        rw [← Matrix.one_mul ((A.pinv * A) * M⁻¹), ← nonsing_inv_mul _ hdet,
          Matrix.mul_assoc M⁻¹, ← Matrix.mul_assoc M, ← hcomm, Matrix.mul_assoc (A.pinv * A),
          mul_nonsing_inv _ hdet, Matrix.mul_one],
      Matrix.mul_assoc, pinv_mul_self_mul_conjTranspose]
  · simp [Matrix.inv_def, Ring.inverse_non_unit _ hdet]

/-- The row-space projector `A.pinv * A` fixes `(A.tikhonovMatrix lam).toEuclideanLin b`. -/
theorem pinv_mul_self_toEuclideanLin_tikhonovMatrix (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (lam : ℝ) :
    (A.pinv * A).toEuclideanLin ((A.tikhonovMatrix lam).toEuclideanLin b) =
      (A.tikhonovMatrix lam).toEuclideanLin b := by
  rw [← toEuclideanLin_mul_apply, pinv_mul_self_mul_tikhonovMatrix]

/-- For `0 < lam`, the Gram image of `x₀ - x_lam` equals `(lam : 𝕜) • x_lam`. -/
theorem conjTranspose_mul_self_toEuclideanLin_pinv_sub_tikhonovMatrix
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) :
    (Aᴴ * A).toEuclideanLin (A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b) =
      (lam : 𝕜) • (A.tikhonovMatrix lam).toEuclideanLin b := by
  have hnorm := conjTranspose_mul_self_add_smul_one_toEuclideanLin_tikhonovMatrix A b hlam
  rw [toEuclideanLin_add_smul_one] at hnorm; rw [map_sub, ← hnorm, add_sub_cancel_left]

/-- The row-space projector `A.pinv * A` fixes the discrepancy `x₀ - x_lam`. -/
theorem pinv_mul_self_toEuclideanLin_pinv_sub_tikhonovMatrix (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (lam : ℝ) :
    (A.pinv * A).toEuclideanLin
        (A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b) =
      A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b := by
  rw [map_sub, pinv_mul_self_toEuclideanLin_tikhonovMatrix, pinv_mul_self_toEuclideanLin_pinv]

/-- For `0 < lam`, `(A.pinv * A.pinvᴴ).toEuclideanLin x_lam = (lam⁻¹ : 𝕜) • (x₀ - x_lam)`. -/
theorem pinv_mul_conjTranspose_pinv_toEuclideanLin_tikhonovMatrix
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) :
    (A.pinv * A.pinvᴴ).toEuclideanLin ((A.tikhonovMatrix lam).toEuclideanLin b) =
      (lam⁻¹ : 𝕜) • (A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b) := by
  set x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
  set d := A.pinv.toEuclideanLin b - x_lam
  rw [show x_lam = (lam⁻¹ : 𝕜) • (Aᴴ * A).toEuclideanLin d by
      rw [conjTranspose_mul_self_toEuclideanLin_pinv_sub_tikhonovMatrix A b hlam, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast hlam.ne'), one_smul],
    map_smul, ← toEuclideanLin_mul_apply, pinv_mul_conjTranspose_pinv_mul_conjTranspose_mul_self,
    pinv_mul_self_toEuclideanLin_pinv_sub_tikhonovMatrix]

/-- **Exact global Tikhonov norm-squared expansion.** -/
theorem norm_sq_tikhonovMatrix_toEuclideanLin_eq_sub
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) :
    ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ ^ 2 =
      ‖A.pinv.toEuclideanLin b‖ ^ 2 -
        2 * lam * ‖A.pinvᴴ.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2 +
        3 * ‖A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b‖ ^ 2 +
        2 * lam *
          ‖A.pinvᴴ.toEuclideanLin
            (A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b)‖ ^ 2 := by
  set x₀ := A.pinv.toEuclideanLin b
  set x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
  set d := x₀ - x_lam
  have hd_eq : d = (lam : 𝕜) • (A.pinv * A.pinvᴴ).toEuclideanLin x_lam := by
    rw [pinv_mul_conjTranspose_pinv_toEuclideanLin_tikhonovMatrix A b hlam, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hlam.ne'), one_smul]
  have hcomp : (A.pinv * A.pinvᴴ).toEuclideanLin x_lam =
      (A.pinvᴴ)ᴴ.toEuclideanLin (A.pinvᴴ.toEuclideanLin x_lam) := by
    rw [toEuclideanLin_mul_apply, conjTranspose_conjTranspose]
  have hx₀ : x₀ = x_lam + d := (add_sub_cancel x_lam x₀).symm
  have hre1 : RCLike.re ⟪x_lam, d⟫_𝕜 = lam * ‖A.pinvᴴ.toEuclideanLin x_lam‖ ^ 2 := by
    rw [hd_eq, inner_smul_right, hcomp, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have hre2 :
      lam * RCLike.re ⟪A.pinvᴴ.toEuclideanLin x_lam, A.pinvᴴ.toEuclideanLin d⟫_𝕜 = ‖d‖ ^ 2 := by
    have hre := congrArg RCLike.re (show ⟪d, d⟫_𝕜 =
        (lam : 𝕜) * ⟪A.pinvᴴ.toEuclideanLin d, A.pinvᴴ.toEuclideanLin x_lam⟫_𝕜 by
      nth_rw 2 [hd_eq]
      rw [inner_smul_right, hcomp, toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right])
    rwa [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      RCLike.re_ofReal_mul, inner_re_symm (𝕜 := 𝕜) (A.pinvᴴ.toEuclideanLin d), eq_comm] at hre
  have hsq1 := hx₀ ▸ norm_add_sq (𝕜 := 𝕜) x_lam d
  have hsq2 := (show A.pinvᴴ.toEuclideanLin x₀ = A.pinvᴴ.toEuclideanLin x_lam +
      A.pinvᴴ.toEuclideanLin d by rw [← map_add, ← hx₀]) ▸
    norm_add_sq (𝕜 := 𝕜) (A.pinvᴴ.toEuclideanLin x_lam) (A.pinvᴴ.toEuclideanLin d)
  rw [hre1] at hsq1; nlinarith

/-- **Global linear-in-`lam` lower bound on the Tikhonov solution norm squared.** -/
theorem norm_sq_pinv_sub_two_mul_le_norm_sq_tikhonovMatrix
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) :
    ‖A.pinv.toEuclideanLin b‖ ^ 2 -
        2 * lam * ‖A.pinvᴴ.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2 ≤
      ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ ^ 2 := by
  have : 0 ≤ 3 * ‖A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b‖ ^ 2 +
      2 * lam * ‖A.pinvᴴ.toEuclideanLin
        (A.pinv.toEuclideanLin b - (A.tikhonovMatrix lam).toEuclideanLin b)‖ ^ 2 := by positivity
  linarith [norm_sq_tikhonovMatrix_toEuclideanLin_eq_sub A b hlam]

end TikhonovExpansionSection

/-! ### 2. Strict Norm Monotonicity, Resolvent Continuity, and Unique Target-Norm Existence -/

section MonotonicityAndIVT

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Equivalence between vanishing of `A.pinv.toEuclideanLin b` and `Aᴴ.toEuclideanLin b`. -/
theorem pinv_toEuclideanLin_eq_zero_iff_conjTranspose
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    A.pinv.toEuclideanLin b = 0 ↔ Aᴴ.toEuclideanLin b = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← conjTranspose_mul_self_mul_pinv A, toEuclideanLin_mul_apply, h, map_zero]
  · rw [← pinv_mul_conjTranspose_pinv_mul_conjTranspose A, toEuclideanLin_mul_apply, h, map_zero]

/-- **Exact two-parameter Tikhonov norm-squared excess identity.** -/
theorem mul_norm_sq_sub_norm_sq_tikhonovMatrix_eq
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (mu - lam) *
        (‖(A.tikhonovMatrix lam).toEuclideanLin b‖ ^ 2 -
          ‖(A.tikhonovMatrix mu).toEuclideanLin b‖ ^ 2) =
      2 *
          ‖A.toEuclideanLin
            ((A.tikhonovMatrix lam).toEuclideanLin b -
              (A.tikhonovMatrix mu).toEuclideanLin b)‖ ^ 2 +
        (lam + mu) *
          ‖(A.tikhonovMatrix lam).toEuclideanLin b -
            (A.tikhonovMatrix mu).toEuclideanLin b‖ ^ 2 := by
  set x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
  set x_mu := (A.tikhonovMatrix mu).toEuclideanLin b
  have h1 := tikhonovObjective_sub_tikhonovMatrix A b hlam x_mu
  have h2 := tikhonovObjective_sub_tikhonovMatrix A b hmu x_lam
  simp only [tikhonovObjective_def] at h1 h2
  rw [norm_sub_rev x_mu x_lam, show ‖A.toEuclideanLin (x_mu - x_lam)‖ =
      ‖A.toEuclideanLin (x_lam - x_mu)‖ by rw [map_sub, map_sub, norm_sub_rev]] at h1
  linarith

/-- **Strict monotonicity of the Tikhonov solution norm** when `A.pinv.toEuclideanLin b ≠ 0`. -/
theorem norm_tikhonovMatrix_toEuclideanLin_strictAntiOn
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (hb : A.pinv.toEuclideanLin b ≠ 0) :
    StrictAntiOn (fun lam : ℝ ↦ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖) (Set.Ioi 0) := by
  intro lam hlam mu hmu hlt
  have hlam' : 0 < lam := Set.mem_Ioi.mp hlam
  have hmu' : 0 < mu := Set.mem_Ioi.mp hmu
  set x_lam := (A.tikhonovMatrix lam).toEuclideanLin b
  set x_mu := (A.tikhonovMatrix mu).toEuclideanLin b
  have hne : x_lam ≠ x_mu := by
    intro heq
    have hL := conjTranspose_mul_self_add_smul_one_toEuclideanLin_tikhonovMatrix A b hlam'
    have hM := conjTranspose_mul_self_add_smul_one_toEuclideanLin_tikhonovMatrix A b hmu'
    rw [toEuclideanLin_add_smul_one] at hL hM
    change (Aᴴ * A).toEuclideanLin x_lam + (lam : 𝕜) • x_lam = _ at hL
    change (Aᴴ * A).toEuclideanLin x_mu + (mu : 𝕜) • x_mu = _ at hM
    rw [← heq] at hM
    have hsmul : ((mu - lam : ℝ) : 𝕜) • x_lam = 0 := by
      simpa only [sub_smul, RCLike.ofReal_sub, add_sub_add_left_eq_sub, sub_self] using
        congrArg₂ (· - ·) hM hL
    rw [(smul_eq_zero.mp hsmul).resolve_left (by exact_mod_cast (sub_pos.mpr hlt).ne'),
      map_zero, smul_zero, add_zero] at hL
    exact hb ((pinv_toEuclideanLin_eq_zero_iff_conjTranspose A b).mpr
      (by rw [← conjTranspose_mul_self_mul_pinv A, toEuclideanLin_mul_apply, ← hL]))
  have hdiff_pos : 0 < ‖x_lam - x_mu‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdiff_sq := pos_of_mul_pos_right (by
      rw [mul_norm_sq_sub_norm_sq_tikhonovMatrix_eq A b hlam' hmu']; positivity
    : 0 < (mu - lam) * (‖x_lam‖ ^ 2 - ‖x_mu‖ ^ 2)) (sub_pos.mpr hlt).le
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **Strict monotonicity of the Tikhonov solution norm** from `Aᴴ.toEuclideanLin b ≠ 0`. -/
theorem norm_tikhonovMatrix_toEuclideanLin_strictAntiOn_of_conjTranspose
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (hb : Aᴴ.toEuclideanLin b ≠ 0) :
    StrictAntiOn (fun lam : ℝ ↦ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖) (Set.Ioi 0) :=
  norm_tikhonovMatrix_toEuclideanLin_strictAntiOn A b
    (by rwa [ne_eq, pinv_toEuclideanLin_eq_zero_iff_conjTranspose])

omit [DecidableEq m] in
/-- **First resolvent identity for the Tikhonov Gram operator.** -/
theorem inv_conjTranspose_mul_self_add_smul_one_sub_inv
    (A : Matrix m n 𝕜) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (Aᴴ * A + (mu : 𝕜) • 1)⁻¹ - (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ =
      ((lam - mu : ℝ) : 𝕜) •
        ((Aᴴ * A + (mu : 𝕜) • 1)⁻¹ * (Aᴴ * A + (lam : 𝕜) • 1)⁻¹) := by
  set M_lam := Aᴴ * A + (lam : 𝕜) • (1 : Matrix n n 𝕜)
  set M_mu := Aᴴ * A + (mu : 𝕜) • (1 : Matrix n n 𝕜)
  have hdetL := (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have hdetM := (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hmu)
  rw [show M_mu⁻¹ - M_lam⁻¹ = M_mu⁻¹ * (M_lam - M_mu) * M_lam⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hdetL,
        Matrix.mul_one, nonsing_inv_mul _ hdetM, Matrix.one_mul],
    show M_lam - M_mu = ((lam - mu : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) by
      simp only [M_lam, M_mu, RCLike.ofReal_sub, sub_smul]; abel,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

omit [DecidableEq m] in
open scoped Matrix.Norms.L2Operator in
/-- **Uniform resolvent spectral-norm bound:** `‖(Aᴴ * A + (lam : 𝕜) • 1)⁻¹‖ ≤ lam⁻¹`. -/
theorem l2_opNorm_inv_conjTranspose_mul_self_add_smul_one_le
    (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    ‖(Aᴴ * A + (lam : 𝕜) • 1)⁻¹‖ ≤ lam⁻¹ := by
  set B := Aᴴ * A
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hBH : B.IsHermitian := hB.isHermitian
  have hinv : (B + (lam : 𝕜) • 1)⁻¹ = Unitary.conjStarAlgAut 𝕜 _ hBH.eigenvectorUnitary
      (diagonal fun j ↦ (((hBH.eigenvalues j + lam : ℝ) : 𝕜))⁻¹) := by
    refine inv_eq_right_inv ?_
    rw [show B + (lam : 𝕜) • 1 = Unitary.conjStarAlgAut 𝕜 _ hBH.eigenvectorUnitary
          (diagonal fun j ↦ ((hBH.eigenvalues j + lam : ℝ) : 𝕜)) by
        rw [show (diagonal fun j ↦ ((hBH.eigenvalues j + lam : ℝ) : 𝕜)) =
            diagonal (RCLike.ofReal ∘ hBH.eigenvalues) + (lam : 𝕜) • 1 by
          ext i j; by_cases hij : i = j <;>
            simp [hij, RCLike.ofReal_add, RCLike.real_smul_eq_coe_mul],
          map_add, map_smul, map_one, ← hBH.spectral_theorem],
      ← map_mul, diagonal_mul_diagonal, ← map_one (Unitary.conjStarAlgAut 𝕜 _ _),
      ← diagonal_one]
    congr 2; funext j; exact mul_inv_cancel₀
      (by exact_mod_cast (add_pos_of_nonneg_of_pos (hB.eigenvalues_nonneg j) hlam).ne')
  rw [hinv, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hlam.le)).2 fun j ↦ ?_
  rw [norm_inv, RCLike.norm_ofReal,
    abs_of_pos (add_pos_of_nonneg_of_pos (hB.eigenvalues_nonneg j) hlam)]
  exact inv_anti₀ hlam (by linarith [hB.eigenvalues_nonneg j])

omit [DecidableEq m] in
/-- Difference formula for the Tikhonov regularized operator for `0 < lam` and `0 < mu`. -/
theorem tikhonovMatrix_sub_tikhonovMatrix
    (A : Matrix m n 𝕜) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    A.tikhonovMatrix mu - A.tikhonovMatrix lam =
      ((lam - mu : ℝ) : 𝕜) • ((Aᴴ * A + (mu : 𝕜) • 1)⁻¹ * A.tikhonovMatrix lam) := by
  simp only [tikhonovMatrix_def, ← Matrix.sub_mul,
    inv_conjTranspose_mul_self_add_smul_one_sub_inv A hlam hmu, Matrix.smul_mul, Matrix.mul_assoc]

private lemma exists_delta_l2_opNorm_tikhonovMatrix_lt (A : Matrix m n 𝕜) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ mu ∈ Set.Ioi 0, dist mu lam₀ < δ →
      (open scoped Matrix.Norms.L2Operator in
        ‖A.tikhonovMatrix mu - A.tikhonovMatrix lam₀‖ < ε) := by
  open scoped Matrix.Norms.L2Operator in
  have hlam₀' : 0 < lam₀ := Set.mem_Ioi.mp hlam₀
  let C : ℝ := (2 / lam₀) * ‖A.tikhonovMatrix lam₀‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨min (lam₀ / 2) (ε / C), lt_min (half_pos hlam₀') (div_pos hε hC),
    fun mu hmu hdist ↦ ?_⟩
  have hmu' : 0 < mu := Set.mem_Ioi.mp hmu
  rw [Real.dist_eq] at hdist
  have hmu_inv : mu⁻¹ ≤ 2 / lam₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hmu' hlam₀']
    linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1]
  rw [tikhonovMatrix_sub_tikhonovMatrix A hlam₀' hmu', norm_smul, RCLike.norm_ofReal,
    abs_sub_comm]
  calc |mu - lam₀| * ‖(Aᴴ * A + (mu : 𝕜) • 1)⁻¹ * A.tikhonovMatrix lam₀‖
      ≤ |mu - lam₀| * (‖(Aᴴ * A + (mu : 𝕜) • 1)⁻¹‖ * ‖A.tikhonovMatrix lam₀‖) := by
          gcongr; exact l2_opNorm_mul _ _
    _ ≤ |mu - lam₀| * ((2 / lam₀) * ‖A.tikhonovMatrix lam₀‖) := by
          gcongr
          exact (l2_opNorm_inv_conjTranspose_mul_self_add_smul_one_le A hmu').trans hmu_inv
    _ ≤ |mu - lam₀| * C := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hC).mp (lt_of_lt_of_le hdist (min_le_right _ _))

omit [DecidableEq n] in
private lemma norm_entry_le_l2_opNorm (M : Matrix n m 𝕜) (i : n) (j : m) :
    open scoped Matrix.Norms.L2Operator in ‖M i j‖ ≤ ‖M‖ := by
  open scoped Matrix.Norms.L2Operator in
  let ej : EuclideanSpace 𝕜 m := WithLp.toLp 2 (Pi.single j (1 : 𝕜))
  have hej : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j (fun k _ hk ↦ by simp [ej, hk]) (by simp)]
    simp [ej]
  have hcoord : ‖M i j‖ ≤ ‖M.toEuclideanLin ej‖ := by
    rw [show M i j = (M.toEuclideanLin ej) i by simp [ej, toEuclideanLin, toLpLin_apply]]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k ↦ ‖(M.toEuclideanLin ej) k‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact hcoord.trans ((l2_opNorm_mulVec M ej).trans_eq (by rw [hej, mul_one]))

omit [DecidableEq m] in
/-- **Continuity of the Tikhonov regularized operator** on `Set.Ioi 0`. -/
theorem continuousOn_tikhonovMatrix (A : Matrix m n 𝕜) :
    ContinuousOn (fun lam : ℝ ↦ A.tikhonovMatrix lam) (Set.Ioi 0) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  change Continuous ((Set.Ioi 0).domRestrict fun lam ↦ A.tikhonovMatrix lam i j)
  rw [← continuousOn_iff_continuous_domRestrict, Metric.continuousOn_iff]
  intro lam₀ hlam₀ ε hε
  obtain ⟨δ, hδ, hlt⟩ := exists_delta_l2_opNorm_tikhonovMatrix_lt A hlam₀ hε
  exact ⟨δ, hδ, fun mu hmu hd ↦ by
    rw [dist_eq_norm]; exact (norm_entry_le_l2_opNorm _ i j).trans_lt (hlt mu hmu hd)⟩

/-- Continuity of `lam ↦ (A.tikhonovMatrix lam).toEuclideanLin b` on `Set.Ioi 0`. -/
theorem continuousOn_tikhonovMatrix_toEuclideanLin (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) :
    ContinuousOn (fun lam : ℝ ↦ (A.tikhonovMatrix lam).toEuclideanLin b) (Set.Ioi 0) := by
  open scoped Matrix.Norms.L2Operator in
  rw [Metric.continuousOn_iff]
  intro lam₀ hlam₀ ε hε
  have hbpos : 0 < ‖b‖ + 1 := by positivity
  obtain ⟨δ, hδ, hlt⟩ := exists_delta_l2_opNorm_tikhonovMatrix_lt A hlam₀ (div_pos hε hbpos)
  refine ⟨δ, hδ, fun mu hmu hdist ↦ ?_⟩
  rw [dist_eq_norm, ← LinearMap.sub_apply, ← map_sub]
  calc ‖(A.tikhonovMatrix mu - A.tikhonovMatrix lam₀).toEuclideanLin b‖
      ≤ ‖A.tikhonovMatrix mu - A.tikhonovMatrix lam₀‖ * ‖b‖ := l2_opNorm_mulVec _ b
    _ ≤ (ε / (‖b‖ + 1)) * ‖b‖ := by gcongr; exact (hlt mu hmu hdist).le
    _ < ε := (mul_lt_mul_of_pos_left (lt_add_one ‖b‖) (div_pos hε hbpos)).trans_eq
        (div_mul_cancel₀ ε hbpos.ne')

/-- Continuity of `lam ↦ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖` on `Set.Ioi 0`. -/
theorem continuousOn_norm_tikhonovMatrix_toEuclideanLin (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) :
    ContinuousOn (fun lam : ℝ ↦ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖) (Set.Ioi 0) :=
  continuous_norm.comp_continuousOn (continuousOn_tikhonovMatrix_toEuclideanLin A b)

/-- **Unique target-norm Tikhonov parameter existence** for `0 < r < ‖x₀‖`. -/
theorem existsUnique_tikhonovMatrix_norm_eq
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) {r : ℝ} (hr0 : 0 < r)
    (hrb : r < ‖A.pinv.toEuclideanLin b‖) :
    ∃! lam : ℝ, 0 < lam ∧ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ = r := by
  let f : ℝ → ℝ := fun lam ↦ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖
  have hanti := norm_tikhonovMatrix_toEuclideanLin_strictAntiOn A b
    fun h0 ↦ by rw [h0, norm_zero] at hrb; exact (hr0.trans hrb).false
  obtain ⟨lam₁, hlam₁_gt, hlam₁_pos⟩ :=
    (((continuous_norm.continuousAt.tendsto.comp
      (tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero A b)).eventually
        (Ioi_mem_nhds hrb)).and eventually_mem_nhdsWithin).exists
  have hlam₁_pos' : 0 < lam₁ := Set.mem_Ioi.mp hlam₁_pos
  let lam₂ : ℝ := max lam₁ ((‖b‖ / (2 * r)) ^ 2 + 1)
  have hle₁₂ : lam₁ ≤ lam₂ := le_max_left _ _
  have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le hlam₁_pos' hle₁₂
  have hlam₂_bound : f lam₂ < r := by
    open scoped Matrix.Norms.L2Operator in
    have h1 : ‖b‖ < Real.sqrt lam₂ * (2 * r) := (div_lt_iff₀ (by positivity)).mp
      (Real.lt_sqrt_of_sq_lt (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)))
    calc f lam₂ ≤ (1 / (2 * Real.sqrt lam₂)) * ‖b‖ := (l2_opNorm_mulVec _ b).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_tikhonovMatrix_le A hlam₂_pos) (norm_nonneg b))
      _ < r := by rw [one_div, inv_mul_lt_iff₀ (by positivity)]; linarith
  have hIcc_sub : Set.Icc lam₁ lam₂ ⊆ Set.Ioi 0 := fun _ hx ↦
    Set.mem_Ioi.mpr (lt_of_lt_of_le hlam₁_pos' hx.1)
  obtain ⟨lam, hlam_Icc, hlam_eq⟩ := intermediate_value_Icc' hle₁₂
    ((continuousOn_norm_tikhonovMatrix_toEuclideanLin A b).mono hIcc_sub)
    ⟨hlam₂_bound.le, hlam₁_gt.le⟩
  exact ⟨lam, ⟨hIcc_sub hlam_Icc, hlam_eq⟩, fun mu ⟨hmu_pos, hmu_eq⟩ ↦
    hanti.injOn hmu_pos (hIcc_sub hlam_Icc) (hmu_eq.trans hlam_eq.symm)⟩

end MonotonicityAndIVT

/-! ### 3. Subspace Ridge Quadratic Form Bounds, Kernel Reductions, and SVD Spectral Sums -/

section SubspaceAndKernel

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Kernel reduction for the Tikhonov Gram inverse.** -/
theorem inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_of_ker
    (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (Aᴴ * A + (lam : 𝕜) • 1)⁻¹.toEuclideanLin x = (lam⁻¹ : 𝕜) • x := by
  classical
  have hdetP := (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have hMx : (Aᴴ * A + (lam : 𝕜) • 1).toEuclideanLin x = (lam : 𝕜) • x := by
    rw [toEuclideanLin_add_smul_one, toEuclideanLin_mul_apply, hx, map_zero, zero_add]
  have hinv : (lam : 𝕜) • (Aᴴ * A + (lam : 𝕜) • 1)⁻¹.toEuclideanLin x = x := by
    rw [← map_smul, ← hMx, ← toEuclideanLin_mul_apply, nonsing_inv_mul _ hdetP,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  simpa only [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hlam.ne' : (lam : 𝕜) ≠ 0), one_smul,
    RCLike.ofReal_inv] using congrArg ((lam : 𝕜)⁻¹ • ·) hinv

/-- **Kernel reduction for the squared Tikhonov Gram inverse.** -/
theorem sq_inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_of_ker
    (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (((Aᴴ * A + (lam : 𝕜) • 1)⁻¹) ^ 2).toEuclideanLin x = ((lam ^ 2)⁻¹ : 𝕜) • x := by
  rw [sq, toEuclideanLin_mul_apply,
    inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_of_ker A hx hlam, map_smul,
    inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_of_ker A hx hlam, smul_smul]
  congr 1; ring

/-- **Unconditional subspace ridge quadratic form bound.** -/
theorem re_inner_inv_conjTranspose_mul_self_add_smul_one_le
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) {lam : ℝ} (hlam : 0 < lam) :
    RCLike.re ⟪x, (Aᴴ * A + (lam : 𝕜) • 1)⁻¹.toEuclideanLin x⟫_𝕜 ≤
      ‖A.pinvᴴ.toEuclideanLin x‖ ^ 2 + lam⁻¹ * ‖(1 - A.pinv * A).toEuclideanLin x‖ ^ 2 := by
  classical
  set R := (Aᴴ * A + (lam : 𝕜) • 1)⁻¹
  set x_par := (A.pinv * A).toEuclideanLin x
  set x_perp := (1 - A.pinv * A).toEuclideanLin x
  have hx_split : x = x_par + x_perp := by
    simp only [x_par, x_perp, ← LinearMap.add_apply, ← map_add, add_sub_cancel, toEuclideanLin,
      toLpLin_one, LinearMap.id_apply]
  have hAx_perp : A.toEuclideanLin x_perp = 0 := by
    dsimp [x_perp]; rw [← toEuclideanLin_mul_apply, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self, map_zero, LinearMap.zero_apply]
  have hRx_perp := inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_of_ker A hAx_perp hlam
  have hRH : R.IsHermitian := (posDef_conjTranspose_mul_self_add_smul_one A hlam).isHermitian.inv
  have hpar_eq : x_par = Aᴴ.toEuclideanLin (A.pinvᴴ.toEuclideanLin x) := by
    dsimp [x_par]
    rw [← toEuclideanLin_mul_apply, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq]
  have horth : ⟪x_par, x_perp⟫_𝕜 = 0 := by
    rw [hpar_eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      hAx_perp, inner_zero_right]
  have hsplit_inner : ⟪x, R.toEuclideanLin x⟫_𝕜 =
      ⟪x_par, R.toEuclideanLin x_par⟫_𝕜 + ⟪x_perp, R.toEuclideanLin x_perp⟫_𝕜 := by
    rw [hx_split, map_add, inner_add_left, inner_add_right, inner_add_right,
      show ⟪x_par, R.toEuclideanLin x_perp⟫_𝕜 = 0 by
        rw [hRx_perp, inner_smul_right, horth, mul_zero],
      show ⟪x_perp, R.toEuclideanLin x_par⟫_𝕜 = 0 by
        rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hRH.eq,
          hRx_perp, inner_smul_left, inner_eq_zero_symm.mp horth, mul_zero],
      add_zero, zero_add]
  have hperp_re : RCLike.re ⟪x_perp, R.toEuclideanLin x_perp⟫_𝕜 = lam⁻¹ * ‖x_perp‖ ^ 2 := by
    rw [hRx_perp, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_inv,
      ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, RCLike.ofReal_re]
  have hpar_bound :
      RCLike.re ⟪x_par, R.toEuclideanLin x_par⟫_𝕜 ≤ ‖A.pinvᴴ.toEuclideanLin x‖ ^ 2 := by
    open scoped Matrix.Norms.L2Operator in
    set z := A.pinvᴴ.toEuclideanLin x
    have hnorm_mid : ‖A * R * Aᴴ‖ ≤ 1 := by
      rw [show A * R * Aᴴ = (A * Aᴴ + (lam : 𝕜) • 1)⁻¹ * (A * Aᴴ) by
        have hdetQ :=
          (isUnit_iff_isUnit_det _).mp (isUnit_self_mul_conjTranspose_add_smul_one A hlam)
        set Q := A * Aᴴ + (lam : 𝕜) • (1 : Matrix m m 𝕜)
        rw [Matrix.mul_assoc, show R * Aᴴ = Aᴴ * Q⁻¹ by
            simpa only [tikhonovMatrix_def] using tikhonovMatrix_eq_conjTranspose_mul_inv A hlam,
          ← Matrix.mul_assoc, show (A * Aᴴ) * Q⁻¹ = Q⁻¹ * (A * Aᴴ) by
            rw [show A * Aᴴ = Q - (lam : 𝕜) • 1 from (add_sub_cancel_right _ _).symm,
              Matrix.sub_mul, Matrix.mul_sub, mul_nonsing_inv _ hdetQ, nonsing_inv_mul _ hdetQ,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]]]
      simpa only [conjTranspose_conjTranspose] using l2_opNorm_inv_add_smul_one_mul_le_one Aᴴ hlam
    calc RCLike.re ⟪x_par, R.toEuclideanLin x_par⟫_𝕜
        = RCLike.re ⟪z, (A * R * Aᴴ).toEuclideanLin z⟫_𝕜 := by
            rw [hpar_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
              ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
              conjTranspose_conjTranspose]
      _ ≤ ‖z‖ * ‖(A * R * Aᴴ).toEuclideanLin z‖ := re_inner_le_norm z _
      _ ≤ ‖z‖ * (‖A * R * Aᴴ‖ * ‖z‖) := by gcongr; exact l2_opNorm_mulVec _ z
      _ ≤ ‖z‖ * (1 * ‖z‖) := by gcongr
      _ = ‖A.pinvᴴ.toEuclideanLin x‖ ^ 2 := by ring
  rw [hsplit_inner, map_add, hperp_re]; linarith

end SubspaceAndKernel

section FullSVDSpectral

private lemma fullSVD_sigmaMatrix_transpose_mul_self {m n : ℕ} (D : FullSVD m n) :
    D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal (fun j : Fin n ↦
      if hj : (j : ℕ) < min m n then D.s ⟨j, hj⟩ ^ 2 else 0) := by
  ext j k; rw [Matrix.mul_apply]
  rcases eq_or_ne j k with rfl | hjk
  · rw [Matrix.diagonal_apply_eq]
    by_cases hj : (j : ℕ) < min m n
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩]
      · simp [FullSVD.sigmaMatrix_apply, sq]
      · intro i _ hi
        simp [FullSVD.sigmaMatrix_apply, show (i : ℕ) ≠ j.1 from fun h ↦ hi (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [FullSVD.sigmaMatrix_apply, show (i : ℕ) ≠ j.1 by omega]
  · rw [Matrix.diagonal_apply_ne _ hjk]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hij : (i : ℕ) = j.1
      · simp [FullSVD.sigmaMatrix_apply,
          show (i : ℕ) ≠ k.1 from fun h ↦ hjk (Fin.ext (hij.symm.trans h))]
      · simp [FullSVD.sigmaMatrix_apply, hij]

private lemma orthogonal_conj_diagonal_mul {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) (a b : Fin n → ℝ) :
    (V * Matrix.diagonal a * Vᵀ) * (V * Matrix.diagonal b * Vᵀ) =
      V * Matrix.diagonal (fun j ↦ a j * b j) * Vᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal a),
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]

private lemma fullSVD_inv_conjTranspose_mul_self_add_smul_one_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : FullSVD m n} (hD : D.IsFullSVD A)
    {lam : ℝ} (hlam : 0 < lam) :
    (Aᴴ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      D.V * Matrix.diagonal (fun j : Fin n ↦
        if hj : (j : ℕ) < min m n then (D.s ⟨j, hj⟩ ^ 2 + lam)⁻¹ else lam⁻¹) * D.Vᵀ := by
  rcases hD with ⟨hUmem, hVmem, _, _, hA⟩
  have hV_right : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVmem
  have hV_left : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem
  let d : Fin n → ℝ := fun j ↦ if hj : (j : ℕ) < min m n then D.s ⟨j, hj⟩ ^ 2 else 0
  have hAtA : Aᴴ * A = D.V * Matrix.diagonal d * D.Vᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, hA, FullSVD.eval_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Uᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hUmem,
      Matrix.one_mul, ← Matrix.mul_assoc D.sigmaMatrixᵀ, fullSVD_sigmaMatrix_transpose_mul_self]
  refine Matrix.inv_eq_right_inv ?_
  rw [show Aᴴ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
        D.V * Matrix.diagonal (fun j ↦ d j + lam) * D.Vᵀ by
      rw [hAtA, show lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
          D.V * Matrix.diagonal (fun _ : Fin n ↦ lam) * D.Vᵀ by
        rw [show Matrix.diagonal (fun _ : Fin n ↦ lam) = lam • 1 by
            ext i j; by_cases hij : i = j <;> simp [hij],
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV_right],
        ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add],
    orthogonal_conj_diagonal_mul hV_left, show (fun j : Fin n ↦ (d j + lam) *
      (if hj : (j : ℕ) < min m n then (D.s ⟨j, hj⟩ ^ 2 + lam)⁻¹ else lam⁻¹)) = fun _ ↦ 1 by
    funext j; by_cases hj : (j : ℕ) < min m n
    · dsimp only [d]; rw [dite_eq_left hj, dite_eq_left hj]
      exact mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) hlam).ne'
    · dsimp only [d]; rw [dite_eq_right hj, dite_eq_right hj, zero_add]
      exact mul_inv_cancel₀ hlam.ne', Matrix.diagonal_one, Matrix.mul_one, hV_right]

private lemma inner_orthogonal_conj_diagonal {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (V * Matrix.diagonal c * Vᵀ).toEuclideanLin x⟫_ℝ =
      ∑ j : Fin n, c j * ⟪WithLp.toLp 2 (fun i ↦ V i j), x⟫_ℝ ^ 2 := by
  rw [show ⟪x, (V * Matrix.diagonal c * Vᵀ).toEuclideanLin x⟫_ℝ =
      ⟪Vᵀ.toEuclideanLin x, (Matrix.diagonal c).toEuclideanLin (Vᵀ.toEuclideanLin x)⟫_ℝ by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial],
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hy_coord : (Vᵀ *ᵥ x.ofLp) j = ⟪WithLp.toLp 2 (fun i ↦ V i j), x⟫_ℝ := by
    simp only [mulVec, dotProduct, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
  simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal,
    RCLike.inner_apply, conj_trivial, hy_coord]; ring

/-- **Kernel membership of trailing right singular vectors in a `FullSVD`.** -/
theorem FullSVD.IsFullSVD.col_V_mem_ker {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : FullSVD m n} (hD : D.IsFullSVD A) {j : Fin n} (hj : min m n ≤ (j : ℕ)) :
    A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ D.V i j)) = 0 := by
  rcases hD with ⟨_, hVmem, _, _, hA⟩
  have hV_col : D.Vᵀ *ᵥ (fun i ↦ D.V i j) = Pi.single j 1 := by
    ext k; simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mulVec,
      dotProduct, Pi.single_apply, eq_comm] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem) k) j
  have hsig : D.sigmaMatrix *ᵥ Pi.single j (1 : ℝ) = 0 := by
    ext i; simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      FullSVD.sigmaMatrix_apply, Pi.zero_apply]
    exact dite_eq_right (by omega)
  ext i; simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, PiLp.zero_apply,
    Pi.zero_apply] using congrFun (show A *ᵥ (fun l ↦ D.V l j) = 0 by
      rw [hA, FullSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV_col, hsig,
        Matrix.mulVec_zero]) i

/-- **Full-SVD spectral sum identity for the Tikhonov resolvent quadratic form.** -/
theorem re_inner_inv_conjTranspose_mul_self_add_smul_one_eq_sum_singularValues
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {D : FullSVD m n} (hD : D.IsFullSVD A)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    RCLike.re ⟪x, (Aᴴ * A + lam • 1)⁻¹.toEuclideanLin x⟫_ℝ =
      ∑ j : Fin n,
        (if hj : (j : ℕ) < min m n then (D.s ⟨j, hj⟩ ^ 2 + lam)⁻¹ else lam⁻¹) *
          ⟪WithLp.toLp 2 (fun i ↦ D.V i j), x⟫_ℝ ^ 2 := by
  change ⟪x, (Aᴴ * A + lam • 1)⁻¹.toEuclideanLin x⟫_ℝ = _
  rw [fullSVD_inv_conjTranspose_mul_self_add_smul_one_eq hD hlam]
  exact inner_orthogonal_conj_diagonal D.V _ x

/-- **Full-SVD spectral sum identity for the squared Tikhonov resolvent quadratic form.** -/
theorem re_inner_sq_inv_conjTranspose_mul_self_add_smul_one_eq_sum_singularValues
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {D : FullSVD m n} (hD : D.IsFullSVD A)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    RCLike.re ⟪x, (((Aᴴ * A + lam • 1)⁻¹) ^ 2).toEuclideanLin x⟫_ℝ =
      ∑ j : Fin n,
        (if hj : (j : ℕ) < min m n then ((D.s ⟨j, hj⟩ ^ 2 + lam) ^ 2)⁻¹ else (lam ^ 2)⁻¹) *
          ⟪WithLp.toLp 2 (fun i ↦ D.V i j), x⟫_ℝ ^ 2 := by
  change ⟪x, (((Aᴴ * A + lam • 1)⁻¹) ^ 2).toEuclideanLin x⟫_ℝ = _
  rw [show ((Aᴴ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) ^ 2 =
        D.V * Matrix.diagonal (fun j : Fin n ↦
          if hj : (j : ℕ) < min m n then ((D.s ⟨j, hj⟩ ^ 2 + lam) ^ 2)⁻¹ else (lam ^ 2)⁻¹) *
          D.Vᵀ by
      rw [sq, fullSVD_inv_conjTranspose_mul_self_add_smul_one_eq hD hlam,
        orthogonal_conj_diagonal_mul ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1)]
      congr 3; funext j; by_cases hj : (j : ℕ) < min m n
      · rw [dite_eq_left hj, dite_eq_left hj, ← sq, inv_pow]
      · rw [dite_eq_right hj, dite_eq_right hj, ← sq, inv_pow],
    inner_orthogonal_conj_diagonal]

/-- **Full-SVD spectral sum identity for `‖(Aᴴ * A + lam • 1)⁻¹.toEuclideanLin x‖ ^ 2`.** -/
theorem norm_sq_inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_eq_sum_singularValues
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {D : FullSVD m n} (hD : D.IsFullSVD A)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    ‖(Aᴴ * A + lam • 1)⁻¹.toEuclideanLin x‖ ^ 2 =
      ∑ j : Fin n,
        (if hj : (j : ℕ) < min m n then ((D.s ⟨j, hj⟩ ^ 2 + lam) ^ 2)⁻¹ else (lam ^ 2)⁻¹) *
          ⟪WithLp.toLp 2 (fun i ↦ D.V i j), x⟫_ℝ ^ 2 := by
  set R := (Aᴴ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
  have hRH : R.IsHermitian := (posDef_conjTranspose_mul_self_add_smul_one A hlam).isHermitian.inv
  rw [show ‖R.toEuclideanLin x‖ ^ 2 = ⟪x, (R ^ 2).toEuclideanLin x⟫_ℝ by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hRH.eq, sq, toEuclideanLin_mul_apply]]
  exact re_inner_sq_inv_conjTranspose_mul_self_add_smul_one_eq_sum_singularValues hD x hlam

/-- **General `RCLike` right-singular-basis spectral sum identity.** -/
theorem re_inner_inv_conjTranspose_mul_self_add_smul_one_eq_sum_rightSingularBasis
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) {lam : ℝ} (hlam : 0 < lam) :
    RCLike.re ⟪x, (Aᴴ * A + (lam : 𝕜) • 1)⁻¹.toEuclideanLin x⟫_𝕜 =
      ∑ j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        (A.toEuclideanLin.singularValues j ^ 2 + lam)⁻¹ *
          ‖⟪A.toEuclideanLin.rightSingularBasis j, x⟫_𝕜‖ ^ 2 := by
  classical
  let v := A.toEuclideanLin.rightSingularBasis
  have hdetP := (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have heig (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      (Aᴴ * A + (lam : 𝕜) • 1).toEuclideanLin (v j) =
        ((A.toEuclideanLin.singularValues j ^ 2 + lam : ℝ) : 𝕜) • v j := by
    have hadj := A.toEuclideanLin.adjoint_comp_self_rightSingularBasis j
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply] at hadj
    rw [toEuclideanLin_add_smul_one, hadj, RCLike.ofReal_add, add_smul]
  have hinv_eig (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      (Aᴴ * A + (lam : 𝕜) • 1)⁻¹.toEuclideanLin (v j) =
        (((A.toEuclideanLin.singularValues j ^ 2 + lam)⁻¹ : ℝ) : 𝕜) • v j := by
    have h2 := congrArg (((A.toEuclideanLin.singularValues j ^ 2 + lam : ℝ) : 𝕜)⁻¹ • ·)
      (show ((A.toEuclideanLin.singularValues j ^ 2 + lam : ℝ) : 𝕜) •
          (Aᴴ * A + (lam : 𝕜) • 1)⁻¹.toEuclideanLin (v j) = v j by
        rw [← map_smul, ← heig j, ← toEuclideanLin_mul_apply, nonsing_inv_mul _ hdetP,
          toEuclideanLin, toLpLin_one, LinearMap.id_apply])
    rwa [smul_smul, inv_mul_cancel₀
        (by exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg _) hlam).ne'),
      one_smul, ← RCLike.ofReal_inv] at h2
  have hrepr : x = ∑ j, ⟪v j, x⟫_𝕜 • v j := (v.sum_repr' x).symm
  have hRx : (Aᴴ * A + (lam : 𝕜) • 1)⁻¹.toEuclideanLin x =
      ∑ j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        ((((A.toEuclideanLin.singularValues j ^ 2 + lam)⁻¹ : ℝ) : 𝕜) * ⟪v j, x⟫_𝕜) • v j := by
    conv_lhs => rw [hrepr]
    simp only [map_sum, map_smul, hinv_eig, smul_smul, mul_comm]
  rw [hRx]; nth_rw 1 [hrepr]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp v.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, RCLike.mul_conj, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

end FullSVDSpectral

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`Fin 1 × Fin 2`) -/

section Witnesses

private lemma finOneTwo_pinv_eq :
    (Matrix.of ![![(1 : ℝ), 0]]).pinv = Matrix.of ![![(1 : ℝ)], ![0]] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ?_)
  have h1 : Matrix.of ![![(1 : ℝ), 0]] * Matrix.of ![![(1 : ℝ)], ![0]] = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨by rw [h1, Matrix.one_mul], by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two], h1 ▸ isHermitian_one,
    IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

private lemma finOneTwo_tikhonov_eq {lam : ℝ} (hlam : 0 < lam) :
    (Matrix.of ![![(1 : ℝ), 0]]).tikhonovMatrix lam = Matrix.of ![![(1 + lam)⁻¹], ![0]] := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  rw [show (Matrix.of ![![(1 : ℝ), 0]]).tikhonovMatrix lam = A.tikhonovMatrix lam from rfl,
    tikhonovMatrix_def]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [show (Aᴴ * A + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.of ![![(1 + lam)⁻¹, 0], ![0, lam⁻¹]] from Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two,
      mul_inv_cancel₀ (by linarith : 1 + lam ≠ 0), mul_inv_cancel₀ hlam.ne'])]
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Concrete `1 × 2` rank-deficient witness for Tikhonov expansion, strict monotonicity, and
unique target-norm attainment.** -/
theorem tikhonovExpansion_fin_one_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    A.pinv = Matrix.of ![![(1 : ℝ)], ![0]] ∧
      ‖A.pinv.toEuclideanLin b‖ = 1 ∧
      (∀ lam : ℝ, 0 < lam → ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ = (1 + lam)⁻¹) ∧
      ‖(A.tikhonovMatrix 1).toEuclideanLin b‖ ^ 2 =
        ‖A.pinv.toEuclideanLin b‖ ^ 2 -
          2 * 1 * ‖A.pinvᴴ.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2 +
          3 * ‖A.pinv.toEuclideanLin b - (A.tikhonovMatrix 1).toEuclideanLin b‖ ^ 2 +
          2 * 1 *
            ‖A.pinvᴴ.toEuclideanLin
              (A.pinv.toEuclideanLin b - (A.tikhonovMatrix 1).toEuclideanLin b)‖ ^ 2 ∧
      StrictAntiOn (fun lam : ℝ ↦ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖) (Set.Ioi 0) ∧
      (∃! lam : ℝ, 0 < lam ∧ ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ = 1 / 2) ∧
      ‖(A.tikhonovMatrix 1).toEuclideanLin b‖ = 1 / 2 := by
  intro A b
  have hx₀_norm : ‖A.pinv.toEuclideanLin b‖ = 1 := by
    rw [show A.pinv.toEuclideanLin b = WithLp.toLp 2 ![(1 : ℝ), 0] by
      rw [finOneTwo_pinv_eq]; ext i; fin_cases i <;> simp [b, toEuclideanLin, toLpLin_apply],
      EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hnorm_lam : ∀ lam : ℝ, 0 < lam →
      ‖(A.tikhonovMatrix lam).toEuclideanLin b‖ = (1 + lam)⁻¹ := fun lam hlam ↦ by
    rw [show (A.tikhonovMatrix lam).toEuclideanLin b = WithLp.toLp 2 ![(1 + lam)⁻¹, 0] by
      rw [finOneTwo_tikhonov_eq hlam]; ext i; fin_cases i <;>
        simp [b, toEuclideanLin, toLpLin_apply], EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq (by linarith : 0 ≤ 1 + lam)]
  exact ⟨finOneTwo_pinv_eq, hx₀_norm, hnorm_lam,
    norm_sq_tikhonovMatrix_toEuclideanLin_eq_sub A b one_pos,
    norm_tikhonovMatrix_toEuclideanLin_strictAntiOn A b
      (fun h0 ↦ by rw [h0, norm_zero] at hx₀_norm; exact zero_ne_one hx₀_norm),
    existsUnique_tikhonovMatrix_norm_eq A b (by norm_num) (by rw [hx₀_norm]; norm_num),
    by rw [hnorm_lam 1 one_pos]; norm_num⟩

/-- **Concrete `1 × 2` sharpness and SVD spectral witness.** -/
theorem re_inner_inv_conjTranspose_mul_self_add_smul_one_sharp_fin_one_two :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let D : FullSVD 1 2 := ⟨1, ![1], 1⟩
    let x_ker : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let x_row : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    D.IsFullSVD A ∧
      A.toEuclideanLin x_ker = 0 ∧
      (∀ lam : ℝ, 0 < lam →
        RCLike.re ⟪x_ker, (Aᴴ * A + lam • 1)⁻¹.toEuclideanLin x_ker⟫_ℝ =
          ‖A.pinvᴴ.toEuclideanLin x_ker‖ ^ 2 +
            lam⁻¹ * ‖(1 - A.pinv * A).toEuclideanLin x_ker‖ ^ 2) ∧
      (∀ lam : ℝ, 0 < lam →
        RCLike.re ⟪x_row, (Aᴴ * A + lam • 1)⁻¹.toEuclideanLin x_row⟫_ℝ <
          ‖A.pinvᴴ.toEuclideanLin x_row‖ ^ 2 +
            lam⁻¹ * ‖(1 - A.pinv * A).toEuclideanLin x_row‖ ^ 2) := by
  intro A D x_ker x_row
  have hD : D.IsFullSVD A := ⟨OneMemClass.one_mem _, OneMemClass.one_mem _,
    fun i ↦ by fin_cases i; simp [D], fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    by rw [FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
       ext i j; fin_cases i; fin_cases j <;> simp [A, D, FullSVD.sigmaMatrix_apply]⟩
  have hAx_ker : A.toEuclideanLin x_ker = 0 := by
    ext i; fin_cases i; simp [A, x_ker, toEuclideanLin, toLpLin_apply]
  refine ⟨hD, hAx_ker, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hinv : (Aᴴ * A + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin x_ker =
        lam⁻¹ • x_ker := by simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      inv_conjTranspose_mul_self_add_smul_one_toEuclideanLin_of_ker A hAx_ker hlam
    have hpinv_ker : A.pinvᴴ.toEuclideanLin x_ker = 0 := by
      rw [finOneTwo_pinv_eq]; ext i; fin_cases i
      simp [x_ker, toEuclideanLin, toLpLin_apply]
    have hperp_ker : (1 - A.pinv * A).toEuclideanLin x_ker = x_ker := by
      rw [finOneTwo_pinv_eq]; ext i
      fin_cases i <;> simp [A, x_ker, toEuclideanLin, toLpLin_apply]
    have hx_ker_norm : ‖x_ker‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [x_ker, Fin.sum_univ_two]
    rw [hinv, inner_smul_right, real_inner_self_eq_norm_sq, hpinv_ker, hperp_ker, hx_ker_norm]
    simp
  · have hlhs : RCLike.re ⟪x_row, (Aᴴ * A + lam • 1)⁻¹.toEuclideanLin x_row⟫_ℝ = (1 + lam)⁻¹ := by
      rw [re_inner_inv_conjTranspose_mul_self_add_smul_one_eq_sum_singularValues hD x_row hlam,
        Fin.sum_univ_two]; simp [D, x_row, PiLp.inner_apply, Fin.sum_univ_two]
    have hpinv_row : ‖A.pinvᴴ.toEuclideanLin x_row‖ = 1 := by
      rw [show A.pinvᴴ.toEuclideanLin x_row = WithLp.toLp 2 ![(1 : ℝ)] by
        rw [finOneTwo_pinv_eq]; ext i; fin_cases i
        simp [x_row, toEuclideanLin, toLpLin_apply],
        EuclideanSpace.norm_eq]; simp
    have hperp_row : (1 - A.pinv * A).toEuclideanLin x_row = 0 := by
      rw [finOneTwo_pinv_eq]; ext i
      fin_cases i <;> simp [A, x_row, toEuclideanLin, toLpLin_apply]
    rw [hlhs, hpinv_row, hperp_row, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_pow]
    exact inv_lt_one_of_one_lt₀ (by linarith)

end Witnesses

end Matrix
