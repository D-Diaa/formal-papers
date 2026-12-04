module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Online Forward Linear Regression, Discounted Forward Regret, and Matrix Sensitivity

Paper-independent theory of the Azoury–Warmuth (2001) $a$-forward online linear regression
algorithm, its exponentially discounted variant, determinant growth bounds, and positive-definite
matrix inverse sensitivity over `EuclideanSpace ℝ ι`:

1. **Definitions**: `forwardSqLoss`, `forwardPrecision`, `forwardCrossVector`, `forwardEstimator`,
   and discounted counterparts `discountedForwardPrecision`, `discountedForwardCrossVector`,
   `discountedForwardEstimator`.
2. **Determinant bounds & sensitivity**: `one_sub_le_neg_log`, `det_smul_one_add_ge_pow`,
   `abs_det_le_factorial_mul_pow`, `det_smul_one_add_le_factorial_mul_pow`,
   `posDef_inv_mulVec_norm_le`, `posDef_inv_mulVec_sub_le`, and
   `posDef_inv_mulVec_sub_le_of_entry_le`.
3. **Regret bounds**: `discountedForward_regret_le_det_ratio`,
   `discountedForward_regret_le_log_det`, `forward_algorithm_regret_le_det_ratio`,
   `forward_algorithm_regret_le_log_det`, and `forward_algorithm_regret_le_of_norm_le`.
4. **Non-vacuity & sharpness witnesses**: `exists_forward_algorithm_nontrivial_witness`,
   `exists_not_posDef_forwardPrecision_zero_reg`, and
   `exists_discountedForward_nontrivial_witness`.
-/

public section

open Filter Finset Matrix Real
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

section PrivateHelpers

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (θ x : EuclideanSpace ℝ ι) : ⟪θ, x⟫_ℝ = θ.ofLp ⬝ᵥ x.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma euclidean_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι]
    (θ : EuclideanSpace ℝ ι) : ‖θ‖ ^ 2 = θ.ofLp ⬝ᵥ θ.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma isSymm_vecMulVec_self {ι : Type*} (u : ι → ℝ) :
    (Matrix.vecMulVec u u).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (u : ι → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

private lemma mulVec_vecMulVec {ι : Type*} [Fintype ι] (u w q : ι → ℝ) :
    Matrix.vecMulVec u w *ᵥ q = (w ⬝ᵥ q) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec v v *ᵥ u) = (u ⬝ᵥ v) ^ 2 := by
  rw [mulVec_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u v, sq]

private lemma quadForm_sub_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM_symm : M.IsSymm) (hM_unit : IsUnit M) (b u : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ u) - 2 * (u ⬝ᵥ b) =
      -(b ⬝ᵥ (M⁻¹ *ᵥ b)) + (u - M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (u - M⁻¹ *ᵥ b)) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  set c := M⁻¹ *ᵥ b
  have hMc : M *ᵥ c = b := by simp [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet]
  have hcu : c ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm.eq, hMc, dotProduct_comm]
  have huc : u ⬝ᵥ (M *ᵥ c) = u ⬝ᵥ b := by rw [hMc]
  have hcc : c ⬝ᵥ (M *ᵥ c) = b ⬝ᵥ c := by rw [hMc, dotProduct_comm]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, huc, hcu, hcc]
  ring

private lemma rankOne_forward_step_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (v z : ι → ℝ) (y₀ : ℝ) :
    let P' := P + Matrix.vecMulVec z z
    let v' := v + y₀ • z
    (y₀ - (P'⁻¹ *ᵥ v) ⬝ᵥ z) ^ 2 -
        (y₀ ^ 2 - v' ⬝ᵥ (P'⁻¹ *ᵥ v') + v ⬝ᵥ (P⁻¹ *ᵥ v)) ≤
      y₀ ^ 2 * (1 - P.det / P'.det) := by
  dsimp only
  set P' := P + Matrix.vecMulVec z z
  set v' := v + y₀ • z
  set s := z ⬝ᵥ (P⁻¹ *ᵥ z)
  set p := v ⬝ᵥ (P⁻¹ *ᵥ z)
  have hs_nn : 0 ≤ s := by simpa using hP.inv.posSemidef.dotProduct_mulVec_nonneg z
  have h1s_pos : 0 < 1 + s := by linarith
  have hdet_P' : P'.det = P.det * (1 + s) := by
    simpa [P', s] using Matrix.det_add_vecMulVec hP.isUnit z z
  have hratio : 1 - P.det / P'.det = s / (1 + s) := by
    rw [hdet_P']; field_simp [hP.det_pos.ne', h1s_pos.ne']; ring
  have hinv_P' : P'⁻¹ = P⁻¹ - (1 + s)⁻¹ • Matrix.vecMulVec (P⁻¹ *ᵥ z) (z ᵥ* P⁻¹) := by
    simpa [P', s] using hP.inv_add_vecMulVec_self_star z
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := hP.inv.isHermitian.isSymm.eq
  have hmul_q : ∀ q : ι → ℝ,
      P'⁻¹ *ᵥ q = P⁻¹ *ᵥ q - ((1 + s)⁻¹ * (q ⬝ᵥ (P⁻¹ *ᵥ z))) • (P⁻¹ *ᵥ z) := by
    intro q
    rw [hinv_P', Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec, smul_smul,
      ← Matrix.mulVec_transpose, hPinv_symm, dotProduct_comm]
  have hP'v : P'⁻¹ *ᵥ v = P⁻¹ *ᵥ v - ((1 + s)⁻¹ * p) • (P⁻¹ *ᵥ z) := hmul_q v
  have hP'z : P'⁻¹ *ᵥ z = (1 + s)⁻¹ • (P⁻¹ *ᵥ z) := by
    have hcoef : (1 : ℝ) - (1 + s)⁻¹ * s = (1 + s)⁻¹ := by field_simp [h1s_pos.ne']; ring
    rw [hmul_q z]
    calc P⁻¹ *ᵥ z - ((1 + s)⁻¹ * (z ⬝ᵥ (P⁻¹ *ᵥ z))) • (P⁻¹ *ᵥ z)
        = ((1 : ℝ) - (1 + s)⁻¹ * s) • (P⁻¹ *ᵥ z) := by rw [sub_smul, one_smul]
      _ = (1 + s)⁻¹ • (P⁻¹ *ᵥ z) := by rw [hcoef]
  have hzv : (P⁻¹ *ᵥ v) ⬝ᵥ z = p := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPinv_symm,
      dotProduct_comm]
  have hpred : (P'⁻¹ *ᵥ v) ⬝ᵥ z = p / (1 + s) := by
    rw [hP'v, sub_dotProduct, smul_dotProduct, smul_eq_mul, hzv, dotProduct_comm (P⁻¹ *ᵥ z) z]
    change p - (1 + s)⁻¹ * p * s = p / (1 + s)
    field_simp [h1s_pos.ne']; ring
  have hvv : v ⬝ᵥ (P'⁻¹ *ᵥ v) = v ⬝ᵥ (P⁻¹ *ᵥ v) - p ^ 2 / (1 + s) := by
    rw [hP'v, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change v ⬝ᵥ (P⁻¹ *ᵥ v) - (1 + s)⁻¹ * p * p = v ⬝ᵥ (P⁻¹ *ᵥ v) - p ^ 2 / (1 + s); ring
  have hvz : v ⬝ᵥ (P'⁻¹ *ᵥ z) = p / (1 + s) := by
    rw [hP'z, dotProduct_smul, smul_eq_mul]; change (1 + s)⁻¹ * p = p / (1 + s); ring
  have hzz : z ⬝ᵥ (P'⁻¹ *ᵥ z) = s / (1 + s) := by
    rw [hP'z, dotProduct_smul, smul_eq_mul]; change (1 + s)⁻¹ * s = s / (1 + s); ring
  have hv'v' : v' ⬝ᵥ (P'⁻¹ *ᵥ v') = v ⬝ᵥ (P⁻¹ *ᵥ v) - p ^ 2 / (1 + s) +
      2 * y₀ * (p / (1 + s)) + y₀ ^ 2 * (s / (1 + s)) := by
    have h2 : z ⬝ᵥ (P'⁻¹ *ᵥ v) = p / (1 + s) := by rw [dotProduct_comm, hpred]
    simp only [v', Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hvv, hvz, h2, hzz]
    ring
  have halg : (y₀ - (P'⁻¹ *ᵥ v) ⬝ᵥ z) ^ 2 -
      (y₀ ^ 2 - v' ⬝ᵥ (P'⁻¹ *ᵥ v') + v ⬝ᵥ (P⁻¹ *ᵥ v)) =
      y₀ ^ 2 * (s / (1 + s)) - p ^ 2 * s / (1 + s) ^ 2 := by
    rw [hpred, hv'v']; field_simp [h1s_pos.ne']; ring
  rw [hratio, halg]
  have hpen : 0 ≤ p ^ 2 * s / (1 + s) ^ 2 := by positivity
  linarith

end PrivateHelpers

section Definitions

section SqLossDefs

variable {ι : Type*} [Fintype ι]

/-- Squared prediction error $(y - \langle \theta, x \rangle)^2$ in `EuclideanSpace ℝ ι`. -/
noncomputable def forwardSqLoss (y : ℝ) (x θ : EuclideanSpace ℝ ι) : ℝ :=
  (y - ⟪θ, x⟫_ℝ) ^ 2

/-- Unfolding formula for `ProbabilityTheory.forwardSqLoss`. -/
lemma forwardSqLoss_def (y : ℝ) (x θ : EuclideanSpace ℝ ι) :
    forwardSqLoss y x θ = (y - ⟪θ, x⟫_ℝ) ^ 2 := by rfl

/-- Application lemma for `ProbabilityTheory.forwardSqLoss`. -/
@[simp, grind =]
lemma forwardSqLoss_apply (y : ℝ) (x θ : EuclideanSpace ℝ ι) :
    forwardSqLoss y x θ = (y - ⟪θ, x⟫_ℝ) ^ 2 := by rfl

/-- Squared prediction loss is always nonnegative. -/
lemma forwardSqLoss_nonneg (y : ℝ) (x θ : EuclideanSpace ℝ ι) :
    0 ≤ forwardSqLoss y x θ :=
  sq_nonneg _

end SqLossDefs

section CrossVectorDefs

variable {ι : Type*}

/-- Feature-target cross vector $v_t = \sum_{q = 0}^{t - 1} y_q x_q \in \mathbb{R}^\iota$. -/
noncomputable def forwardCrossVector (y : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    ι → ℝ :=
  ∑ q ∈ Finset.range t, y q • (x q).ofLp

/-- Unfolding formula for `ProbabilityTheory.forwardCrossVector`. -/
lemma forwardCrossVector_def (y : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    forwardCrossVector y x t = ∑ q ∈ Finset.range t, y q • (x q).ofLp := by rfl

/-- At $t = 0$, the forward cross vector vanishes. -/
@[simp, grind =]
lemma forwardCrossVector_zero (y : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    forwardCrossVector y x 0 = 0 := by simp [forwardCrossVector_def]

/-- One-step update $v_{t+1} = v_t + y_t x_t$. -/
lemma forwardCrossVector_succ (y : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    forwardCrossVector y x (t + 1) = forwardCrossVector y x t + y t • (x t).ofLp := by
  simp only [forwardCrossVector_def, Finset.sum_range_succ]

/-- Exponentially discounted cross vector
$w_t = \sum_{q = 0}^{t - 1} \lambda^{t - 1 - q} y_q x_q \in \mathbb{R}^\iota$. -/
noncomputable def discountedForwardCrossVector (lam : ℝ) (y : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) : ι → ℝ :=
  ∑ q ∈ Finset.range t, (lam ^ (t - 1 - q) * y q) • (x q).ofLp

/-- Unfolding formula for `ProbabilityTheory.discountedForwardCrossVector`. -/
lemma discountedForwardCrossVector_def (lam : ℝ) (y : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    discountedForwardCrossVector lam y x t =
      ∑ q ∈ Finset.range t, (lam ^ (t - 1 - q) * y q) • (x q).ofLp := by rfl

/-- At $t = 0$, the discounted forward cross vector vanishes. -/
@[simp, grind =]
lemma discountedForwardCrossVector_zero (lam : ℝ) (y : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) :
    discountedForwardCrossVector lam y x 0 = 0 := by
  simp [discountedForwardCrossVector_def]

/-- One-step recursion $w_{t+1} = \lambda w_t + y_t x_t$. -/
lemma discountedForwardCrossVector_succ (lam : ℝ) (y : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    discountedForwardCrossVector lam y x (t + 1) =
      lam • discountedForwardCrossVector lam y x t + y t • (x t).ofLp := by
  rw [discountedForwardCrossVector_def, discountedForwardCrossVector_def, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqt : q < t := Finset.mem_range.mp hq
  rw [show t - q = (t - 1 - q) + 1 by omega, pow_succ', mul_assoc, mul_smul]

/-- At $\lambda = 1$, `discountedForwardCrossVector` reduces to `forwardCrossVector`. -/
@[simp, grind =]
lemma discountedForwardCrossVector_one_eq (y : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    discountedForwardCrossVector 1 y x t = forwardCrossVector y x t := by
  simp [discountedForwardCrossVector_def, forwardCrossVector_def]

end CrossVectorDefs

section PrecisionDefs

variable {ι : Type*} [DecidableEq ι]

/-- Precision matrix $V_t = a I_\iota + \sum_{q = 0}^{t - 1} x_q x_q^\top$ of the
$a$-forward online regression algorithm at step $t \in \mathbb{N}$. -/
noncomputable def forwardPrecision (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    Matrix ι ι ℝ :=
  a • (1 : Matrix ι ι ℝ) + ∑ q ∈ Finset.range t, Matrix.vecMulVec (x q).ofLp (x q).ofLp

/-- Unfolding formula for `ProbabilityTheory.forwardPrecision`. -/
lemma forwardPrecision_def (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    forwardPrecision a x t =
      a • (1 : Matrix ι ι ℝ) + ∑ q ∈ Finset.range t, Matrix.vecMulVec (x q).ofLp (x q).ofLp := by
  rfl

/-- At $t = 0$, the forward precision matrix equals $a I_\iota$. -/
@[simp, grind =]
lemma forwardPrecision_zero (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    forwardPrecision a x 0 = a • (1 : Matrix ι ι ℝ) := by simp [forwardPrecision_def]

/-- One-step rank-one update $V_{t+1} = V_t + x_t x_t^\top$. -/
lemma forwardPrecision_succ (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    forwardPrecision a x (t + 1) =
      forwardPrecision a x t + Matrix.vecMulVec (x t).ofLp (x t).ofLp := by
  simp only [forwardPrecision_def, Finset.sum_range_succ]; abel

/-- Exponentially discounted precision matrix
$Z_t = a I_\iota + \sum_{q = 0}^{t - 1} \lambda^{t - 1 - q} x_q x_q^\top$. -/
noncomputable def discountedForwardPrecision (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (t : ℕ) : Matrix ι ι ℝ :=
  a • (1 : Matrix ι ι ℝ) +
    ∑ q ∈ Finset.range t, (lam ^ (t - 1 - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp

/-- Unfolding formula for `ProbabilityTheory.discountedForwardPrecision`. -/
lemma discountedForwardPrecision_def (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    discountedForwardPrecision a lam x t =
      a • (1 : Matrix ι ι ℝ) +
        ∑ q ∈ Finset.range t, (lam ^ (t - 1 - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp := by
  rfl

/-- At $t = 0$, the discounted forward precision matrix equals $a I_\iota$. -/
@[simp, grind =]
lemma discountedForwardPrecision_zero (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    discountedForwardPrecision a lam x 0 = a • (1 : Matrix ι ι ℝ) := by
  simp [discountedForwardPrecision_def]

/-- One-step recursion
$Z_{t+1} = \lambda Z_t + (1 - \lambda) a I_\iota + x_t x_t^\top$. -/
lemma discountedForwardPrecision_succ (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    discountedForwardPrecision a lam x (t + 1) =
      lam • discountedForwardPrecision a lam x t +
        ((1 - lam) * a) • (1 : Matrix ι ι ℝ) +
        Matrix.vecMulVec (x t).ofLp (x t).ofLp := by
  rw [discountedForwardPrecision_def, discountedForwardPrecision_def, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
  have hsum :
      ∑ q ∈ Finset.range t, (lam ^ (t - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp =
        lam • ∑ q ∈ Finset.range t,
          (lam ^ (t - 1 - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqt : q < t := Finset.mem_range.mp hq
    rw [show t - q = (t - 1 - q) + 1 by omega, pow_succ', mul_smul]
  have h1 : a • (1 : Matrix ι ι ℝ) =
      (lam * a) • (1 : Matrix ι ι ℝ) + ((1 - lam) * a) • (1 : Matrix ι ι ℝ) := by
    rw [← add_smul]; congr 1; ring
  rw [hsum, smul_add, smul_smul, h1]; abel

/-- At $\lambda = 1$, `discountedForwardPrecision` reduces to `forwardPrecision`. -/
@[simp, grind =]
lemma discountedForwardPrecision_one_eq (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    discountedForwardPrecision a 1 x t = forwardPrecision a x t := by
  simp [discountedForwardPrecision_def, forwardPrecision_def]

end PrecisionDefs

section EstimatorDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Azoury–Warmuth $a$-forward predictor $\hat{\theta}_t = V_{t+1}^{-1} v_t$ at round $t$. -/
noncomputable def forwardEstimator (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ)
    (t : ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((forwardPrecision a x (t + 1))⁻¹ *ᵥ forwardCrossVector y x t)

/-- Unfolding formula for `ProbabilityTheory.forwardEstimator`. -/
lemma forwardEstimator_def (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) (t : ℕ) :
    forwardEstimator a x y t =
      WithLp.toLp 2 ((forwardPrecision a x (t + 1))⁻¹ *ᵥ forwardCrossVector y x t) := by rfl

/-- Coordinate application lemma for `ProbabilityTheory.forwardEstimator`. -/
@[simp, grind =]
lemma forwardEstimator_apply (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) (t : ℕ)
    (i : ι) :
    forwardEstimator a x y t i =
      ((forwardPrecision a x (t + 1))⁻¹ *ᵥ forwardCrossVector y x t) i := by rfl

/-- At round $t = 0$, the forward predictor is $0$. -/
@[simp, grind =]
lemma forwardEstimator_zero (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) :
    forwardEstimator a x y 0 = 0 := by
  apply WithLp.ofLp_injective 2; simp [forwardEstimator_def]

/-- Discounted forward predictor $\hat{\theta}_t = Z_{t+1}^{-1} (\lambda w_t)$ at round $t$. -/
noncomputable def discountedForwardEstimator (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2
    ((discountedForwardPrecision a lam x (t + 1))⁻¹ *ᵥ
      (lam • discountedForwardCrossVector lam y x t))

/-- Unfolding formula for `ProbabilityTheory.discountedForwardEstimator`. -/
lemma discountedForwardEstimator_def (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (t : ℕ) :
    discountedForwardEstimator a lam x y t =
      WithLp.toLp 2
        ((discountedForwardPrecision a lam x (t + 1))⁻¹ *ᵥ
          (lam • discountedForwardCrossVector lam y x t)) := by rfl

/-- Coordinate application lemma for `ProbabilityTheory.discountedForwardEstimator`. -/
@[simp, grind =]
lemma discountedForwardEstimator_apply (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (t : ℕ) (i : ι) :
    discountedForwardEstimator a lam x y t i =
      ((discountedForwardPrecision a lam x (t + 1))⁻¹ *ᵥ
        (lam • discountedForwardCrossVector lam y x t)) i := by rfl

/-- At round $t = 0$, the discounted forward predictor is $0$. -/
@[simp, grind =]
lemma discountedForwardEstimator_zero (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) :
    discountedForwardEstimator a lam x y 0 = 0 := by
  apply WithLp.ofLp_injective 2; simp [discountedForwardEstimator_def]

/-- At $\lambda = 1$, `discountedForwardEstimator` reduces to `forwardEstimator`. -/
@[simp, grind =]
lemma discountedForwardEstimator_one_eq (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (t : ℕ) :
    discountedForwardEstimator a 1 x y t = forwardEstimator a x y t := by
  simp [discountedForwardEstimator_def, forwardEstimator_def]

end EstimatorDefs

end Definitions

section MatrixAndSensitivity

/-- Elementary logarithmic bound $1 - u \le -\log u$ for $u > 0$. -/
theorem one_sub_le_neg_log {u : ℝ} (hu : 0 < u) : 1 - u ≤ -Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

section DetBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant lower bound $a^{|\iota|} \le \det(a I + B)$ for $a \ge 0$ and $B \succeq 0$. -/
theorem det_smul_one_add_ge_pow {a : ℝ} (ha : 0 ≤ a) {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    a ^ Fintype.card ι ≤ (a • (1 : Matrix ι ι ℝ) + B).det := by
  calc a ^ Fintype.card ι = (a • (1 : Matrix ι ι ℝ)).det := by simp
    _ ≤ (a • (1 : Matrix ι ι ℝ) + B).det :=
      (Matrix.PosDef.one.posSemidef.smul ha).det_le_det_add hB

/-- Factorial determinant bound $|\det M| \le |\iota|! \gamma^{|\iota|}$ when
$|M_{ij}| \le \gamma$. -/
theorem abs_det_le_factorial_mul_pow {γ : ℝ} (M : Matrix ι ι ℝ) (hM : ∀ i j, |M i j| ≤ γ) :
    |M.det| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * γ ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i : ι, |M (σ i) i| := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [abs_mul, Finset.abs_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
    _ ≤ ∑ _σ : Equiv.Perm ι, γ ^ Fintype.card ι := Finset.sum_le_sum fun σ _ ↦ by
      calc ∏ i : ι, |M (σ i) i| ≤ ∏ _i : ι, γ :=
            Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hM (σ i) i)
        _ = γ ^ Fintype.card ι := by simp
    _ = (Nat.factorial (Fintype.card ι) : ℝ) * γ ^ Fintype.card ι := by simp [Fintype.card_perm]

/-- Factorial determinant upper bound $\det(a I + B) \le |\iota|! (a + \beta)^{|\iota|}$ when
$a \ge 0$ and $|B_{ij}| \le \beta$. -/
theorem det_smul_one_add_le_factorial_mul_pow {a β : ℝ} (ha : 0 ≤ a)
    {B : Matrix ι ι ℝ} (hB : ∀ i j, |B i j| ≤ β) :
    (a • (1 : Matrix ι ι ℝ) + B).det ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * (a + β) ^ Fintype.card ι := by
  refine (le_abs_self _).trans (abs_det_le_factorial_mul_pow _ fun i j ↦ ?_)
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hB i j))
  by_cases hij : i = j
  · subst hij; simp [abs_of_nonneg ha]
  · simp [Matrix.one_apply_ne hij, ha]

end DetBounds

section Sensitivity

private lemma posDef_of_sub_smul_one_posSemidef {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hA : (A - α • (1 : Matrix ι ι ℝ)).PosSemidef) :
    A.PosDef := by
  rw [show A = α • (1 : Matrix ι ι ℝ) + (A - α • (1 : Matrix ι ι ℝ)) by abel]
  exact (Matrix.PosDef.one.smul hα).add_posSemidef hA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma minEigenvalue_ge_of_sub_smul_one_posSemidef [Nonempty ι] {A : Matrix ι ι ℝ}
    {α : ℝ} (hα : 0 < α) (hA : (A - α • (1 : Matrix ι ι ℝ)).PosSemidef) :
    α ≤ (posDef_of_sub_smul_one_posSemidef hα hA).isHermitian.minEigenvalue := by
  set hH := (posDef_of_sub_smul_one_posSemidef hα hA).isHermitian
  obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  set v := hH.eigenvectorBasis i₀
  have hv_eig : A *ᵥ v.ofLp = hH.minEigenvalue • v.ofLp := by
    have h1 := hH.mulVec_eigenvectorBasis i₀; rwa [hi₀] at h1
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← euclidean_norm_sq_eq_dotProduct v, hH.eigenvectorBasis.norm_eq_one i₀, one_pow]
  have hquad : 0 ≤ v.ofLp ⬝ᵥ ((A - α • (1 : Matrix ι ι ℝ)) *ᵥ v.ofLp) := by
    simpa using hA.dotProduct_mulVec_nonneg v.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hvv, mul_one] at hquad
  linarith

/-- Norm bound $\|A^{-1} b\|_2 \le M / \alpha$ when $A - \alpha I \succeq 0$ ($\alpha > 0$) and
$\|b\|_2 \le M$. -/
theorem posDef_inv_mulVec_norm_le {A : Matrix ι ι ℝ} {α M : ℝ} (hα : 0 < α)
    (hA : (A - α • (1 : Matrix ι ι ℝ)).PosSemidef) {b : EuclideanSpace ℝ ι} (hb : ‖b‖ ≤ M) :
    ‖WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)‖ ≤ M / α := by
  have hM : 0 ≤ M := (norm_nonneg b).trans hb
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)) 0, norm_zero]; exact div_nonneg hM hα.le
  · set hApd := posDef_of_sub_smul_one_posSemidef hα hA
    have hnorm_inv : ‖A⁻¹‖ ≤ α⁻¹ := by
      rw [hApd.l2_opNorm_inv_eq_inv_minEigenvalue]
      exact inv_anti₀ hα (minEigenvalue_ge_of_sub_smul_one_posSemidef hα hA)
    have hvec : WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp) = Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b := by
      rw [← Matrix.toEuclideanCLM_toLp A⁻¹ b.ofLp, WithLp.toLp_ofLp]
    rw [hvec]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ * ‖b‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm b
      _ = ‖A⁻¹‖ * ‖b‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ α⁻¹ * M := mul_le_mul hnorm_inv hb (norm_nonneg b) (inv_nonneg.mpr hα.le)
      _ = M / α := by rw [div_eq_inv_mul]

/-- **Spectral sensitivity of positive-definite linear systems**: if $A_1 - \alpha I \succeq 0$
and $A_2 - \alpha I \succeq 0$ with $\alpha > 0$, and $\|b_1\|_2, \|b_2\|_2 \le M$, then
$\|A_1^{-1} b_1 - A_2^{-1} b_2\|_2 \le \alpha^{-1} \|b_1 - b_2\|_2 + (M / \alpha^2) \|A_1 - A_2\|$.
-/
theorem posDef_inv_mulVec_sub_le {A₁ A₂ : Matrix ι ι ℝ} {α M : ℝ} (hα : 0 < α)
    (hA₁ : (A₁ - α • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hA₂ : (A₂ - α • (1 : Matrix ι ι ℝ)).PosSemidef)
    {b₁ b₂ : EuclideanSpace ℝ ι} (hb₁ : ‖b₁‖ ≤ M) (hb₂ : ‖b₂‖ ≤ M) :
    ‖WithLp.toLp 2 (A₁⁻¹ *ᵥ b₁.ofLp) - WithLp.toLp 2 (A₂⁻¹ *ᵥ b₂.ofLp)‖ ≤
      α⁻¹ * ‖b₁ - b₂‖ + (M / α ^ 2) * ‖A₁ - A₂‖ := by
  have hM : 0 ≤ M := (norm_nonneg b₁).trans hb₁
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (WithLp.toLp 2 (A₁⁻¹ *ᵥ b₁.ofLp) - WithLp.toLp 2 (A₂⁻¹ *ᵥ b₂.ofLp)) 0,
      norm_zero]; positivity
  · set hA₁pd := posDef_of_sub_smul_one_posSemidef hα hA₁
    set hA₂pd := posDef_of_sub_smul_one_posSemidef hα hA₂
    have hnorm₁ : ‖A₁⁻¹‖ ≤ α⁻¹ := by
      rw [hA₁pd.l2_opNorm_inv_eq_inv_minEigenvalue]
      exact inv_anti₀ hα (minEigenvalue_ge_of_sub_smul_one_posSemidef hα hA₁)
    have hnorm₂ : ‖A₂⁻¹‖ ≤ α⁻¹ := by
      rw [hA₂pd.l2_opNorm_inv_eq_inv_minEigenvalue]
      exact inv_anti₀ hα (minEigenvalue_ge_of_sub_smul_one_posSemidef hα hA₂)
    have hdiff :
        (WithLp.toLp 2 (A₁⁻¹ *ᵥ b₁.ofLp) : EuclideanSpace ℝ ι) -
          WithLp.toLp 2 (A₂⁻¹ *ᵥ b₂.ofLp) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) A₁⁻¹ (b₁ - b₂) +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁⁻¹ - A₂⁻¹) b₂ := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec_sub, Matrix.sub_mulVec]
      abel
    have hinv_diff : ‖A₁⁻¹ - A₂⁻¹‖ ≤ α⁻¹ * ‖A₁ - A₂‖ * α⁻¹ := by
      calc ‖A₁⁻¹ - A₂⁻¹‖ ≤ ‖A₁⁻¹‖ * ‖A₂ - A₁‖ * ‖A₂⁻¹‖ :=
            Matrix.l2_opNorm_inv_sub_inv_le hA₂pd.isUnit hA₁pd.isUnit
        _ = ‖A₁⁻¹‖ * ‖A₁ - A₂‖ * ‖A₂⁻¹‖ := by rw [norm_sub_rev]
        _ ≤ α⁻¹ * ‖A₁ - A₂‖ * α⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hnorm₁ (norm_nonneg _)) hnorm₂
              (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg _))
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A₁⁻¹ (b₁ - b₂)‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A₁⁻¹‖ * ‖b₁ - b₂‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A₁⁻¹).le_opNorm (b₁ - b₂)
        _ = ‖A₁⁻¹‖ * ‖b₁ - b₂‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ α⁻¹ * ‖b₁ - b₂‖ := mul_le_mul_of_nonneg_right hnorm₁ (norm_nonneg _)
    · calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁⁻¹ - A₂⁻¹) b₂‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁⁻¹ - A₂⁻¹)‖ * ‖b₂‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁⁻¹ - A₂⁻¹)).le_opNorm b₂
        _ = ‖A₁⁻¹ - A₂⁻¹‖ * ‖b₂‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ (α⁻¹ * ‖A₁ - A₂‖ * α⁻¹) * M := mul_le_mul hinv_diff hb₂ (norm_nonneg _) (by positivity)
        _ = (M / α ^ 2) * ‖A₁ - A₂‖ := by rw [div_eq_inv_mul, sq, mul_inv]; ring

/-- **Entrywise sensitivity corollary**: under $|A_{1,ij} - A_{2,ij}| \le \varepsilon$
($\varepsilon \ge 0$),
$\|A_1^{-1} b_1 - A_2^{-1} b_2\|_2 \le \alpha^{-1} \|b_1 - b_2\|_2 +
(M / \alpha^2) (|\iota| \varepsilon)$. -/
theorem posDef_inv_mulVec_sub_le_of_entry_le {A₁ A₂ : Matrix ι ι ℝ} {α M ε : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε)
    (hA₁ : (A₁ - α • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hA₂ : (A₂ - α • (1 : Matrix ι ι ℝ)).PosSemidef)
    {b₁ b₂ : EuclideanSpace ℝ ι} (hb₁ : ‖b₁‖ ≤ M) (hb₂ : ‖b₂‖ ≤ M)
    (hentry : ∀ i j, |A₁ i j - A₂ i j| ≤ ε) :
    ‖WithLp.toLp 2 (A₁⁻¹ *ᵥ b₁.ofLp) - WithLp.toLp 2 (A₂⁻¹ *ᵥ b₂.ofLp)‖ ≤
      α⁻¹ * ‖b₁ - b₂‖ + (M / α ^ 2) * ((Fintype.card ι : ℝ) * ε) := by
  have hM : 0 ≤ M := (norm_nonneg b₁).trans hb₁
  have hop : ‖A₁ - A₂‖ ≤ (Fintype.card ι : ℝ) * ε :=
    Matrix.l2_opNorm_le_card_mul_of_entry_le hε fun i j ↦ by
      simpa [Real.norm_eq_abs] using hentry i j
  exact (posDef_inv_mulVec_sub_le hα hA₁ hA₂ hb₁ hb₂).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hop (div_nonneg hM (sq_nonneg α))))

end Sensitivity

end MatrixAndSensitivity

section PrecisionProperties

section Symmetry

variable {ι : Type*} [DecidableEq ι]

/-- Every `forwardPrecision` matrix is symmetric. -/
theorem forwardPrecision_isSymm (a : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (forwardPrecision a x t).IsSymm := by
  rw [forwardPrecision_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ (isSymm_vecMulVec_self (x q).ofLp).eq

/-- Every `discountedForwardPrecision` matrix is symmetric. -/
theorem discountedForwardPrecision_isSymm (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (discountedForwardPrecision a lam x t).IsSymm := by
  rw [discountedForwardPrecision_def, Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.transpose_smul, (isSymm_vecMulVec_self (x q).ofLp).eq]

end Symmetry

section GramPSD

private lemma discountedGram_posSemidef {ι : Type*} [Finite ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (∑ q ∈ Finset.range t,
      (lam ^ (t - 1 - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp).PosSemidef := by
  induction t with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    have hsum :
        ∑ q ∈ Finset.range k, (lam ^ (k - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp =
          lam • ∑ q ∈ Finset.range k,
            (lam ^ (k - 1 - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqk : q < k := Finset.mem_range.mp hq
      rw [show k - q = (k - 1 - q) + 1 by omega, pow_succ', mul_smul]
    rw [hsum]
    exact (ih.smul hlam).add (posSemidef_vecMulVec_self (x k).ofLp)

end GramPSD

section PosDefSection

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- For $a > 0$, `forwardPrecision a x t` is positive definite at every step $t$. -/
theorem forwardPrecision_posDef {a : ℝ} (ha : 0 < a) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (forwardPrecision a x t).PosDef := by
  rw [forwardPrecision_def]
  have hgram : (∑ q ∈ Finset.range t, Matrix.vecMulVec (x q).ofLp (x q).ofLp).PosSemidef := by
    induction t with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ k ih => rw [Finset.sum_range_succ]; exact ih.add (posSemidef_vecMulVec_self (x k).ofLp)
  exact (Matrix.PosDef.one.smul ha).add_posSemidef hgram

/-- For $a > 0$ and $\lambda \ge 0$, `discountedForwardPrecision a lam x t` is positive
definite at every step $t$. -/
theorem discountedForwardPrecision_posDef {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (discountedForwardPrecision a lam x t).PosDef := by
  rw [discountedForwardPrecision_def]
  exact (Matrix.PosDef.one.smul ha).add_posSemidef (discountedGram_posSemidef hlam x t)

end PosDefSection

section DeterminantBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For $a > 0$, $\det(V_t) > 0$. -/
theorem det_forwardPrecision_pos {a : ℝ} (ha : 0 < a) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    0 < (forwardPrecision a x t).det :=
  (forwardPrecision_posDef ha x t).det_pos

/-- Rank-one determinant update $\det(V_{t+1}) = \det(V_t) (1 + x_t^\top V_t^{-1} x_t)$. -/
theorem det_forwardPrecision_succ {a : ℝ} (ha : 0 < a) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (forwardPrecision a x (t + 1)).det =
      (forwardPrecision a x t).det *
        (1 + (x t).ofLp ⬝ᵥ ((forwardPrecision a x t)⁻¹ *ᵥ (x t).ofLp)) := by
  rw [forwardPrecision_succ]
  exact Matrix.det_add_vecMulVec (forwardPrecision_posDef ha x t).isUnit _ _

/-- For $a > 0$ and $\lambda \ge 0$, $\det(Z_t) > 0$. -/
theorem det_discountedForwardPrecision_pos {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    0 < (discountedForwardPrecision a lam x t).det :=
  (discountedForwardPrecision_posDef ha hlam x t).det_pos

/-- Uniform determinant lower bound $a^{|\iota|} \le \det(Z_t)$ for $a \ge 0$ and
$\lambda \ge 0$. -/
theorem pow_card_le_det_discountedForwardPrecision {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    a ^ Fintype.card ι ≤ (discountedForwardPrecision a lam x t).det := by
  rw [discountedForwardPrecision_def]
  exact det_smul_one_add_ge_pow ha (discountedGram_posSemidef hlam x t)

/-- One-step geometric determinant growth $\lambda^{|\iota|} \det(Z_t) \le \det(Z_{t+1})$ for
$a \ge 0$ and $0 \le \lambda \le 1$. -/
theorem pow_card_mul_det_discountedForwardPrecision_le_succ {a lam : ℝ} (ha : 0 ≤ a)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    lam ^ Fintype.card ι * (discountedForwardPrecision a lam x t).det ≤
      (discountedForwardPrecision a lam x (t + 1)).det := by
  have hZt_psd : (discountedForwardPrecision a lam x t).PosSemidef := by
    rw [discountedForwardPrecision_def]
    exact (Matrix.PosDef.one.posSemidef.smul ha).add (discountedGram_posSemidef hlam0 x t)
  have hrem_psd :
      (((1 - lam) * a) • (1 : Matrix ι ι ℝ) +
        Matrix.vecMulVec (x t).ofLp (x t).ofLp).PosSemidef :=
    (Matrix.PosDef.one.posSemidef.smul (mul_nonneg (sub_nonneg.mpr hlam1) ha)).add
      (posSemidef_vecMulVec_self (x t).ofLp)
  rw [discountedForwardPrecision_succ]
  calc lam ^ Fintype.card ι * (discountedForwardPrecision a lam x t).det
      = (lam • discountedForwardPrecision a lam x t).det := by rw [Matrix.det_smul]
    _ ≤ (lam • discountedForwardPrecision a lam x t +
          (((1 - lam) * a) • (1 : Matrix ι ι ℝ) +
            Matrix.vecMulVec (x t).ofLp (x t).ofLp)).det :=
      (hZt_psd.smul hlam0).det_le_det_add hrem_psd
    _ = (lam • discountedForwardPrecision a lam x t + ((1 - lam) * a) • (1 : Matrix ι ι ℝ) +
          Matrix.vecMulVec (x t).ofLp (x t).ofLp).det := by rw [add_assoc]

/-- Horizon-independent determinant upper bound
$\det(Z_t) \le |\iota|! (a + B^2 / (1 - \lambda))^{|\iota|}$ when $0 \le \lambda < 1$ and
$|(x_q)_i| \le B$ for all $q < t$ and $i \in \iota$. -/
theorem det_discountedForwardPrecision_le_of_coord_le {a lam B : ℝ} (ha : 0 ≤ a)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hB : 0 ≤ B)
    {x : ℕ → EuclideanSpace ℝ ι} {t : ℕ} (hx : ∀ q < t, ∀ i, |(x q).ofLp i| ≤ B) :
    (discountedForwardPrecision a lam x t).det ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * (a + B ^ 2 / (1 - lam)) ^ Fintype.card ι := by
  rw [discountedForwardPrecision_def]
  refine det_smul_one_add_le_factorial_mul_pow ha fun i j ↦ ?_
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hgeom : ∑ q ∈ Finset.range t, lam ^ (t - 1 - q) ≤ (1 - lam)⁻¹ := by
    rw [show ∑ q ∈ Finset.range t, lam ^ (t - 1 - q) = ∑ k ∈ Finset.range t, lam ^ k by
      simpa using Finset.sum_range_reflect (fun k ↦ lam ^ k) t, geom_sum_eq hlam1.ne]
    have hpow : 0 ≤ lam ^ t := pow_nonneg hlam0 t
    have hrew : (lam ^ t - 1) / (lam - 1) = (1 - lam ^ t) / (1 - lam) := by
      field_simp [sub_ne_zero.mpr hlam1.ne, h1lam.ne']; ring
    rw [hrew, div_le_iff₀ h1lam, inv_mul_cancel₀ h1lam.ne']; linarith
  calc |(∑ q ∈ Finset.range t, (lam ^ (t - 1 - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp) i j|
      = |∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * ((x q).ofLp i * (x q).ofLp j)| := by
        simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    _ ≤ ∑ q ∈ Finset.range t, |lam ^ (t - 1 - q) * ((x q).ofLp i * (x q).ofLp j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * B ^ 2 := Finset.sum_le_sum fun q hq ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _), abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hx q (Finset.mem_range.mp hq) i) (hx q (Finset.mem_range.mp hq) j)
            (abs_nonneg _) hB) (pow_nonneg hlam0 _)
    _ = (∑ q ∈ Finset.range t, lam ^ (t - 1 - q)) * B ^ 2 := by rw [← Finset.sum_mul]
    _ ≤ (1 - lam)⁻¹ * B ^ 2 := mul_le_mul_of_nonneg_right hgeom (sq_nonneg B)
    _ = B ^ 2 / (1 - lam) := by rw [div_eq_inv_mul]

end DeterminantBounds

end PrecisionProperties

section RegretBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def discountedObj (a lam : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (t : ℕ) (u : EuclideanSpace ℝ ι) : ℝ :=
  a * ‖u‖ ^ 2 + ∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * (y q - ⟪u, x q⟫_ℝ) ^ 2

private lemma discountedObj_min_le {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) (t : ℕ) (u : EuclideanSpace ℝ ι) :
    (∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * y q ^ 2) -
        discountedForwardCrossVector lam y x t ⬝ᵥ
          ((discountedForwardPrecision a lam x t)⁻¹ *ᵥ
            discountedForwardCrossVector lam y x t) ≤
      discountedObj a lam x y t u := by
  set Z := discountedForwardPrecision a lam x t
  set w := discountedForwardCrossVector lam y x t
  have hZ_pd : Z.PosDef := discountedForwardPrecision_posDef ha hlam.le x t
  have hsq_sum :
      ∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * (y q - ⟪u, x q⟫_ℝ) ^ 2 =
        (∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * y q ^ 2) - 2 * (u.ofLp ⬝ᵥ w) +
          u.ofLp ⬝ᵥ ((∑ q ∈ Finset.range t,
            (lam ^ (t - 1 - q)) • Matrix.vecMulVec (x q).ofLp (x q).ofLp) *ᵥ u.ofLp) := by
    have hterm : ∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * (y q - ⟪u, x q⟫_ℝ) ^ 2 =
        ∑ q ∈ Finset.range t, (lam ^ (t - 1 - q) * y q ^ 2 -
          2 * (lam ^ (t - 1 - q) * y q * (u.ofLp ⬝ᵥ (x q).ofLp)) +
          lam ^ (t - 1 - q) * (u.ofLp ⬝ᵥ (x q).ofLp) ^ 2) :=
      Finset.sum_congr rfl fun q _ ↦ by rw [euclidean_inner_eq_dotProduct]; ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      rw [← Finset.mul_sum]
      simp only [w, discountedForwardCrossVector_def, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    · simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, dotProduct_vecMulVec_mulVec]
  have hexp : discountedObj a lam x y t u =
      (∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * y q ^ 2) +
        (u.ofLp ⬝ᵥ (Z *ᵥ u.ofLp) - 2 * (u.ofLp ⬝ᵥ w)) := by
    rw [discountedObj, euclidean_norm_sq_eq_dotProduct, hsq_sum]
    simp only [Z, discountedForwardPrecision_def, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [hexp, quadForm_sub_inv_mulVec (discountedForwardPrecision_isSymm a lam x t)
    hZ_pd.isUnit w u.ofLp]
  have hquad : 0 ≤ (u.ofLp - Z⁻¹ *ᵥ w) ⬝ᵥ (Z *ᵥ (u.ofLp - Z⁻¹ *ᵥ w)) := by
    simpa using hZ_pd.posSemidef.dotProduct_mulVec_nonneg (u.ofLp - Z⁻¹ *ᵥ w)
  linarith

private lemma discountedForward_step_bound {a lam : ℝ} (ha : 0 < a) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) (t : ℕ) :
    let Z := discountedForwardPrecision a lam x
    let w := discountedForwardCrossVector lam y x
    let val : ℕ → ℝ := fun k ↦
      (∑ q ∈ Finset.range k, lam ^ (k - 1 - q) * y q ^ 2) - w k ⬝ᵥ ((Z k)⁻¹ *ᵥ w k)
    (y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2 -
        (val (t + 1) - lam * val t) ≤
      y t ^ 2 * (1 - lam ^ Fintype.card ι * (Z t).det / (Z (t + 1)).det) := by
  dsimp only
  set Z := discountedForwardPrecision a lam x
  set w := discountedForwardCrossVector lam y x
  set tildeZ := lam • Z t + ((1 - lam) * a) • (1 : Matrix ι ι ℝ)
  set tildew := lam • w t
  have hZt_pd : (Z t).PosDef := discountedForwardPrecision_posDef ha hlam0.le x t
  have htildeZ_pd : tildeZ.PosDef := (hZt_pd.smul hlam0).add_posSemidef
    (Matrix.PosDef.one.posSemidef.smul (mul_nonneg (sub_nonneg.mpr hlam1) ha.le))
  have hZ_succ : Z (t + 1) = tildeZ + Matrix.vecMulVec (x t).ofLp (x t).ofLp := by
    simpa [Z, tildeZ] using discountedForwardPrecision_succ a lam x t
  have hw_succ : w (t + 1) = tildew + y t • (x t).ofLp := by
    simpa [w, tildew] using discountedForwardCrossVector_succ lam y x t
  have hrank := rankOne_forward_step_bound htildeZ_pd tildew (x t).ofLp (y t)
  dsimp only at hrank
  rw [← hZ_succ, ← hw_succ] at hrank
  have hinner :
      ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ =
        ((Z (t + 1))⁻¹ *ᵥ tildew) ⬝ᵥ (x t).ofLp :=
    euclidean_inner_eq_dotProduct _ _
  have hval_diff :
      ((∑ q ∈ Finset.range (t + 1), lam ^ (t + 1 - 1 - q) * y q ^ 2) -
          w (t + 1) ⬝ᵥ ((Z (t + 1))⁻¹ *ᵥ w (t + 1))) -
        lam * ((∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * y q ^ 2) -
          w t ⬝ᵥ ((Z t)⁻¹ *ᵥ w t)) =
        y t ^ 2 - w (t + 1) ⬝ᵥ ((Z (t + 1))⁻¹ *ᵥ w (t + 1)) +
          lam * (w t ⬝ᵥ ((Z t)⁻¹ *ᵥ w t)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum_lam :
        ∑ q ∈ Finset.range t, lam ^ (t - q) * y q ^ 2 =
          lam * ∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * y q ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqt : q < t := Finset.mem_range.mp hq
      rw [show t - q = (t - 1 - q) + 1 by omega, pow_succ']; ring
    rw [hsum_lam]; ring
  have hquad_cmp : tildew ⬝ᵥ (tildeZ⁻¹ *ᵥ tildew) ≤ lam * (w t ⬝ᵥ ((Z t)⁻¹ *ᵥ w t)) := by
    rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt
    · simp [tildeZ, tildew]
    · have hdiff_pd : (tildeZ - lam • Z t).PosDef := by
        rw [show tildeZ - lam • Z t = ((1 - lam) * a) • (1 : Matrix ι ι ℝ) by simp [tildeZ]]
        exact Matrix.PosDef.one.smul (mul_pos (sub_pos.mpr hlam_lt) ha)
      have hnonneg :
          0 ≤ tildew ⬝ᵥ ((lam • Z t)⁻¹ *ᵥ tildew) - tildew ⬝ᵥ (tildeZ⁻¹ *ᵥ tildew) := by
        have h := ((hZt_pd.smul hlam0).inv_sub_inv_posDef hdiff_pd).posSemidef
          |>.dotProduct_mulVec_nonneg tildew
        simpa [Matrix.sub_mulVec, dotProduct_sub] using h
      have hlamZ_inv : (lam • Z t)⁻¹ = lam⁻¹ • (Z t)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul,
          Matrix.mul_nonsing_inv (Z t) ((Matrix.isUnit_iff_isUnit_det (Z t)).mp hZt_pd.isUnit)]
      have hscaled : tildew ⬝ᵥ ((lam • Z t)⁻¹ *ᵥ tildew) = lam * (w t ⬝ᵥ ((Z t)⁻¹ *ᵥ w t)) := by
        rw [hlamZ_inv]
        simp only [tildew, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]
        field_simp [hlam0.ne']
      linarith
  have hdet_cmp :
      1 - tildeZ.det / (Z (t + 1)).det ≤
        1 - lam ^ Fintype.card ι * (Z t).det / (Z (t + 1)).det := by
    have htilde_ge : lam ^ Fintype.card ι * (Z t).det ≤ tildeZ.det := by
      have h1 : (lam • Z t).det ≤ tildeZ.det :=
        (hZt_pd.posSemidef.smul hlam0.le).det_le_det_add
          (Matrix.PosDef.one.posSemidef.smul (mul_nonneg (sub_nonneg.mpr hlam1) ha.le))
      simpa [Matrix.det_smul] using h1
    linarith [div_le_div_of_nonneg_right htilde_ge
      (det_discountedForwardPrecision_pos ha hlam0.le x (t + 1)).le]
  rw [hinner, hval_diff]
  calc (y t - ((Z (t + 1))⁻¹ *ᵥ tildew) ⬝ᵥ (x t).ofLp) ^ 2 -
        (y t ^ 2 - w (t + 1) ⬝ᵥ ((Z (t + 1))⁻¹ *ᵥ w (t + 1)) + lam * (w t ⬝ᵥ ((Z t)⁻¹ *ᵥ w t)))
      ≤ (y t - ((Z (t + 1))⁻¹ *ᵥ tildew) ⬝ᵥ (x t).ofLp) ^ 2 -
          (y t ^ 2 - w (t + 1) ⬝ᵥ ((Z (t + 1))⁻¹ *ᵥ w (t + 1)) + tildew ⬝ᵥ (tildeZ⁻¹ *ᵥ tildew)) :=
        by linarith
    _ ≤ y t ^ 2 * (1 - tildeZ.det / (Z (t + 1)).det) := hrank
    _ ≤ y t ^ 2 * (1 - lam ^ Fintype.card ι * (Z t).det / (Z (t + 1)).det) :=
        mul_le_mul_of_nonneg_left hdet_cmp (sq_nonneg (y t))

/-- **Discounted forward algorithm determinant-ratio regret bound**: for $a > 0$,
$0 < \lambda \le 1$, horizon $T \in \mathbb{N}$, and any comparator $\theta \in \mathbb{R}^\iota$,
$$\sum_{t=0}^{T-1} \lambda^{T-1-t}\bigl((y_t - \langle \hat{\theta}_t, x_t \rangle)^2 -
(y_t - \langle \theta, x_t \rangle)^2\bigr) \le a \|\theta\|_2^2 +
\sum_{t=0}^{T-1} \lambda^{T-1-t} y_t^2 \left(1 - \frac{\lambda^{|\iota|}\det Z_t}{\det Z_{t+1}}
\right).$$ -/
theorem discountedForward_regret_le_det_ratio {a lam : ℝ} (ha : 0 < a) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) (T : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    ∑ t ∈ Finset.range T,
        lam ^ (T - 1 - t) *
          ((y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2 -
            (y t - ⟪θ, x t⟫_ℝ) ^ 2) ≤
      a * ‖θ‖ ^ 2 +
        ∑ t ∈ Finset.range T,
          lam ^ (T - 1 - t) *
            (y t ^ 2 *
              (1 - lam ^ Fintype.card ι * (discountedForwardPrecision a lam x t).det /
                (discountedForwardPrecision a lam x (t + 1)).det)) := by
  set Z := discountedForwardPrecision a lam x
  set w := discountedForwardCrossVector lam y x
  set val : ℕ → ℝ := fun t ↦
    (∑ q ∈ Finset.range t, lam ^ (t - 1 - q) * y q ^ 2) - w t ⬝ᵥ ((Z t)⁻¹ *ᵥ w t)
  have hsum_step :
      ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) *
          ((y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2 -
            (val (t + 1) - lam * val t)) ≤
        ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) *
          (y t ^ 2 * (1 - lam ^ Fintype.card ι * (Z t).det / (Z (t + 1)).det)) :=
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
      (discountedForward_step_bound ha hlam0 hlam1 x y t) (pow_nonneg hlam0.le _)
  have htele : ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) * (val (t + 1) - lam * val t) = val T := by
    have hterm :
        ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) * (val (t + 1) - lam * val t) =
          ∑ t ∈ Finset.range T, (lam ^ (T - (t + 1)) * val (t + 1) - lam ^ (T - t) * val t) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.mp ht
      rw [show T - (t + 1) = T - 1 - t by omega, show T - t = (T - 1 - t) + 1 by omega, pow_succ']
      ring
    rw [hterm, Finset.sum_range_sub (fun k ↦ lam ^ (T - k) * val k) T]
    have hval0 : val 0 = 0 := by simp [val, w]
    simp [hval0]
  have hvalT_le := discountedObj_min_le ha hlam0 x y T θ
  rw [discountedObj] at hvalT_le
  have hsplit :
      ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) *
          ((y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2 -
            (val (t + 1) - lam * val t)) =
        (∑ t ∈ Finset.range T,
          lam ^ (T - 1 - t) * (y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2) -
          val T := by
    rw [← htele, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hreg_split :
      ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) *
          ((y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2 -
            (y t - ⟪θ, x t⟫_ℝ) ^ 2) =
        (∑ t ∈ Finset.range T,
          lam ^ (T - 1 - t) * (y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2) -
          ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) * (y t - ⟪θ, x t⟫_ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hreg_split]; rw [hsplit] at hsum_step; linarith

/-- **Discounted forward algorithm log-determinant regret bound**: when $|y_t| \le Y$ for
$t < T$,
$$\sum_{t=0}^{T-1} \lambda^{T-1-t}\bigl((y_t - \langle \hat{\theta}_t, x_t \rangle)^2 -
(y_t - \langle \theta, x_t \rangle)^2\bigr) \le a \|\theta\|_2^2 +
Y^2 \left(\log\frac{\det Z_T}{\det Z_0} + |\iota| (-\log \lambda)
\sum_{t=0}^{T-1} \lambda^{T-1-t}\right).$$ -/
theorem discountedForward_regret_le_log_det {a lam Y : ℝ} (ha : 0 < a) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {x : ℕ → EuclideanSpace ℝ ι} {y : ℕ → ℝ} {T : ℕ}
    (hy : ∀ t < T, |y t| ≤ Y) (θ : EuclideanSpace ℝ ι) :
    ∑ t ∈ Finset.range T,
        lam ^ (T - 1 - t) *
          ((y t - ⟪discountedForwardEstimator a lam x y t, x t⟫_ℝ) ^ 2 -
            (y t - ⟪θ, x t⟫_ℝ) ^ 2) ≤
      a * ‖θ‖ ^ 2 +
        Y ^ 2 *
          (Real.log
              ((discountedForwardPrecision a lam x T).det /
                (discountedForwardPrecision a lam x 0).det) +
            (Fintype.card ι : ℝ) * (-Real.log lam) *
              ∑ t ∈ Finset.range T, lam ^ (T - 1 - t)) := by
  set Z := discountedForwardPrecision a lam x
  set d := Fintype.card ι
  have hdet0_pos : 0 < (Z 0).det := det_discountedForwardPrecision_pos ha hlam0.le x 0
  have hdetT_pos : 0 < (Z T).det := det_discountedForwardPrecision_pos ha hlam0.le x T
  have hterm_log : ∀ t : ℕ, 1 - lam ^ d * (Z t).det / (Z (t + 1)).det ≤
      (Real.log (Z (t + 1)).det - Real.log (Z t).det) + (d : ℝ) * (-Real.log lam) := fun t ↦ by
    have hdet_t := det_discountedForwardPrecision_pos ha hlam0.le x t
    have hdet_s := det_discountedForwardPrecision_pos ha hlam0.le x (t + 1)
    have hlog := one_sub_le_neg_log (by positivity : 0 < lam ^ d * (Z t).det / (Z (t + 1)).det)
    rw [Real.log_div (mul_pos (pow_pos hlam0 d) hdet_t).ne' hdet_s.ne',
      Real.log_mul (pow_pos hlam0 d).ne' hdet_t.ne', Real.log_pow] at hlog
    linarith
  have habel :
      ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) * (Real.log (Z (t + 1)).det - Real.log (Z t).det) ≤
        Real.log ((Z T).det / (Z 0).det) := by
    set ℓ : ℕ → ℝ := fun k ↦ Real.log (Z k).det - Real.log (Z 0).det
    have hℓ_nn : ∀ t : ℕ, 0 ≤ ℓ t := fun t ↦ by
      linarith [Real.log_le_log hdet0_pos
        (by simpa [Z] using pow_card_le_det_discountedForwardPrecision ha.le hlam0.le x t)]
    have htele :
        ∑ t ∈ Finset.range T, (lam ^ (T - (t + 1)) * ℓ (t + 1) - lam ^ (T - t) * ℓ t) = ℓ T := by
      rw [Finset.sum_range_sub (fun k ↦ lam ^ (T - k) * ℓ k) T]; simp [ℓ]
    have hrem_nn : 0 ≤ ∑ t ∈ Finset.range T, (1 - lam) * lam ^ (T - 1 - t) * ℓ t :=
      Finset.sum_nonneg fun t _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam1) (pow_nonneg hlam0.le _)) (hℓ_nn t)
    have hsplit_sum :
        ∑ t ∈ Finset.range T, lam ^ (T - 1 - t) * (Real.log (Z (t + 1)).det - Real.log (Z t).det) =
          (∑ t ∈ Finset.range T, (lam ^ (T - (t + 1)) * ℓ (t + 1) - lam ^ (T - t) * ℓ t)) -
            ∑ t ∈ Finset.range T, (1 - lam) * lam ^ (T - 1 - t) * ℓ t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.mp ht
      rw [show T - (t + 1) = T - 1 - t by omega, show T - t = (T - 1 - t) + 1 by omega, pow_succ']
      dsimp only [ℓ]; ring
    rw [hsplit_sum, htele, Real.log_div hdetT_pos.ne' hdet0_pos.ne']; linarith
  have hpen_sum :
      ∑ t ∈ Finset.range T,
          lam ^ (T - 1 - t) * (y t ^ 2 * (1 - lam ^ d * (Z t).det / (Z (t + 1)).det)) ≤
        Y ^ 2 * (Real.log ((Z T).det / (Z 0).det) +
          (d : ℝ) * (-Real.log lam) * ∑ t ∈ Finset.range T, lam ^ (T - 1 - t)) := by
    have h1 :
        ∑ t ∈ Finset.range T,
            lam ^ (T - 1 - t) * (y t ^ 2 * (1 - lam ^ d * (Z t).det / (Z (t + 1)).det)) ≤
          ∑ t ∈ Finset.range T, Y ^ 2 * (lam ^ (T - 1 - t) *
            ((Real.log (Z (t + 1)).det - Real.log (Z t).det) + (d : ℝ) * (-Real.log lam))) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hyt : y t ^ 2 ≤ Y ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y t)) (hy t (Finset.mem_range.mp ht)) 2
      have hbr_nn : 0 ≤ 1 - lam ^ d * (Z t).det / (Z (t + 1)).det := by
        rw [sub_nonneg, div_le_one (det_discountedForwardPrecision_pos ha hlam0.le x (t + 1))]
        exact pow_card_mul_det_discountedForwardPrecision_le_succ ha.le hlam0.le hlam1 x t
      calc lam ^ (T - 1 - t) * (y t ^ 2 * (1 - lam ^ d * (Z t).det / (Z (t + 1)).det))
          ≤ lam ^ (T - 1 - t) * (Y ^ 2 * (1 - lam ^ d * (Z t).det / (Z (t + 1)).det)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hyt hbr_nn) (pow_nonneg hlam0.le _)
        _ ≤ lam ^ (T - 1 - t) * (Y ^ 2 *
              ((Real.log (Z (t + 1)).det - Real.log (Z t).det) + (d : ℝ) * (-Real.log lam))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hterm_log t) (sq_nonneg Y)) (pow_nonneg hlam0.le _)
        _ = Y ^ 2 * (lam ^ (T - 1 - t) *
              ((Real.log (Z (t + 1)).det - Real.log (Z t).det) + (d : ℝ) * (-Real.log lam))) := by
            ring
    have h2 :
        ∑ t ∈ Finset.range T, Y ^ 2 * (lam ^ (T - 1 - t) *
            ((Real.log (Z (t + 1)).det - Real.log (Z t).det) + (d : ℝ) * (-Real.log lam))) =
          Y ^ 2 * ((∑ t ∈ Finset.range T,
              lam ^ (T - 1 - t) * (Real.log (Z (t + 1)).det - Real.log (Z t).det)) +
            (d : ℝ) * (-Real.log lam) * ∑ t ∈ Finset.range T, lam ^ (T - 1 - t)) := by
      rw [← Finset.mul_sum]; congr 1
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact h1.trans (h2.trans_le
      (mul_le_mul_of_nonneg_left (add_le_add habel le_rfl) (sq_nonneg Y)))
  exact (discountedForward_regret_le_det_ratio ha hlam0 hlam1 x y T θ).trans
    (add_le_add le_rfl hpen_sum)

/-- **Azoury–Warmuth (2001) $a$-forward regret bound (determinant-ratio form)**: for $a > 0$,
horizon $T \in \mathbb{N}$, and any $\theta \in \mathbb{R}^\iota$,
$$\sum_{t=0}^{T-1} \bigl((y_t - \langle \hat{\theta}_t, x_t \rangle)^2 -
(y_t - \langle \theta, x_t \rangle)^2\bigr) \le a \|\theta\|_2^2 +
\sum_{t=0}^{T-1} y_t^2 \left(1 - \frac{\det V_t}{\det V_{t+1}}\right).$$ -/
theorem forward_algorithm_regret_le_det_ratio {a : ℝ} (ha : 0 < a)
    (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → ℝ) (T : ℕ) (θ : EuclideanSpace ℝ ι) :
    ∑ t ∈ Finset.range T,
        ((y t - ⟪forwardEstimator a x y t, x t⟫_ℝ) ^ 2 - (y t - ⟪θ, x t⟫_ℝ) ^ 2) ≤
      a * ‖θ‖ ^ 2 +
        ∑ t ∈ Finset.range T,
          y t ^ 2 *
            (1 - (forwardPrecision a x t).det / (forwardPrecision a x (t + 1)).det) := by
  simpa using discountedForward_regret_le_det_ratio ha zero_lt_one le_rfl x y T θ

/-- **Azoury–Warmuth (2001) $a$-forward regret bound (log-determinant form)**: when $|y_t| \le Y$
for all $t < T$,
$$\sum_{t=0}^{T-1} \bigl((y_t - \langle \hat{\theta}_t, x_t \rangle)^2 -
(y_t - \langle \theta, x_t \rangle)^2\bigr) \le a \|\theta\|_2^2 +
Y^2 \log\frac{\det V_T}{\det V_0}.$$ -/
theorem forward_algorithm_regret_le_log_det {a Y : ℝ} (ha : 0 < a)
    {x : ℕ → EuclideanSpace ℝ ι} {y : ℕ → ℝ} {T : ℕ} (hy : ∀ t < T, |y t| ≤ Y)
    (θ : EuclideanSpace ℝ ι) :
    ∑ t ∈ Finset.range T,
        ((y t - ⟪forwardEstimator a x y t, x t⟫_ℝ) ^ 2 - (y t - ⟪θ, x t⟫_ℝ) ^ 2) ≤
      a * ‖θ‖ ^ 2 +
        Y ^ 2 * Real.log ((forwardPrecision a x T).det / (forwardPrecision a x 0).det) := by
  simpa using discountedForward_regret_le_log_det ha zero_lt_one le_rfl hy θ

private lemma log_det_forwardPrecision_le {a B : ℝ} (ha : 0 < a)
    {x : ℕ → EuclideanSpace ℝ ι} {T : ℕ} (hx : ∀ t < T, ‖x t‖ ≤ B) :
    Real.log ((forwardPrecision a x T).det / (forwardPrecision a x 0).det) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + (T : ℝ) * B ^ 2 / (a * (Fintype.card ι : ℝ))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hdetT : (forwardPrecision a x T).det = 1 := by simp
    simp [hdetT, Fintype.card_eq_zero]
  · set d := Fintype.card ι
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
    have hVT_psd : (forwardPrecision a x T).PosSemidef :=
      (forwardPrecision_posDef ha x T).posSemidef
    have htr : (forwardPrecision a x T).trace ≤ a * (d : ℝ) + (T : ℝ) * B ^ 2 := by
      rw [forwardPrecision_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Matrix.trace_sum, smul_eq_mul]
      have hsum :
          ∑ q ∈ Finset.range T, (Matrix.vecMulVec (x q).ofLp (x q).ofLp).trace ≤
            (T : ℝ) * B ^ 2 := by
        calc ∑ q ∈ Finset.range T, (Matrix.vecMulVec (x q).ofLp (x q).ofLp).trace
            = ∑ q ∈ Finset.range T, ‖x q‖ ^ 2 := Finset.sum_congr rfl fun q _ ↦ by
                rw [Matrix.trace_vecMulVec, euclidean_norm_sq_eq_dotProduct]
          _ ≤ ∑ _q ∈ Finset.range T, B ^ 2 := Finset.sum_le_sum fun q hq ↦
                pow_le_pow_left₀ (norm_nonneg _) (hx q (Finset.mem_range.mp hq)) 2
          _ = (T : ℝ) * B ^ 2 := by simp
      linarith
    have hdiv :
        (forwardPrecision a x T).trace / (d : ℝ) ≤ a * (1 + (T : ℝ) * B ^ 2 / (a * (d : ℝ))) := by
      rw [div_le_iff₀ hd_pos]
      have heq :
          a * (1 + (T : ℝ) * B ^ 2 / (a * (d : ℝ))) * (d : ℝ) = a * (d : ℝ) + (T : ℝ) * B ^ 2 := by
        field_simp [ha.ne', hd_pos.ne']
      linarith
    have hpow : (forwardPrecision a x T).det ≤
        a ^ d * (1 + (T : ℝ) * B ^ 2 / (a * (d : ℝ))) ^ d := by
      calc (forwardPrecision a x T).det ≤ ((forwardPrecision a x T).trace / (d : ℝ)) ^ d :=
            hVT_psd.det_le_trace_div_card_pow
        _ ≤ (a * (1 + (T : ℝ) * B ^ 2 / (a * (d : ℝ)))) ^ d :=
            pow_le_pow_left₀ (div_nonneg hVT_psd.trace_nonneg hd_pos.le) hdiv d
        _ = a ^ d * (1 + (T : ℝ) * B ^ 2 / (a * (d : ℝ))) ^ d := mul_pow _ _ _
    have hdet0 : (forwardPrecision a x 0).det = a ^ d := by simp [forwardPrecision_zero, d]
    have hdet0_pos : 0 < (forwardPrecision a x 0).det := by rw [hdet0]; positivity
    have hratio :
        (forwardPrecision a x T).det / (forwardPrecision a x 0).det ≤
          (1 + (T : ℝ) * B ^ 2 / (a * (d : ℝ))) ^ d := by
      rw [div_le_iff₀ hdet0_pos, hdet0, mul_comm]; exact hpow
    have hlog := Real.log_le_log (div_pos (det_forwardPrecision_pos ha x T) hdet0_pos) hratio
    rwa [Real.log_pow] at hlog

/-- **Closed-form $a$-forward regret bound under bounded features and targets**: when
$\|x_t\|_2 \le B$ and $|y_t| \le Y$ for all $t < T$ ($a > 0$),
$$\sum_{t=0}^{T-1} \bigl((y_t - \langle \hat{\theta}_t, x_t \rangle)^2 -
(y_t - \langle \theta, x_t \rangle)^2\bigr) \le a \|\theta\|_2^2 +
|\iota| Y^2 \log\left(1 + \frac{T B^2}{a |\iota|}\right).$$ -/
theorem forward_algorithm_regret_le_of_norm_le {a B Y : ℝ} (ha : 0 < a)
    {x : ℕ → EuclideanSpace ℝ ι} {y : ℕ → ℝ} {T : ℕ}
    (hx : ∀ t < T, ‖x t‖ ≤ B) (hy : ∀ t < T, |y t| ≤ Y) (θ : EuclideanSpace ℝ ι) :
    ∑ t ∈ Finset.range T,
        ((y t - ⟪forwardEstimator a x y t, x t⟫_ℝ) ^ 2 - (y t - ⟪θ, x t⟫_ℝ) ^ 2) ≤
      a * ‖θ‖ ^ 2 +
        (Fintype.card ι : ℝ) * Y ^ 2 *
          Real.log (1 + (T : ℝ) * B ^ 2 / (a * (Fintype.card ι : ℝ))) := by
  calc
    ∑ t ∈ Finset.range T,
        ((y t - ⟪forwardEstimator a x y t, x t⟫_ℝ) ^ 2 - (y t - ⟪θ, x t⟫_ℝ) ^ 2)
        ≤ a * ‖θ‖ ^ 2 +
            Y ^ 2 * Real.log ((forwardPrecision a x T).det / (forwardPrecision a x 0).det) :=
      forward_algorithm_regret_le_log_det ha hy θ
    _ ≤ a * ‖θ‖ ^ 2 +
          Y ^ 2 * ((Fintype.card ι : ℝ) *
            Real.log (1 + (T : ℝ) * B ^ 2 / (a * (Fintype.card ι : ℝ)))) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (log_det_forwardPrecision_le ha hx) (sq_nonneg Y))
    _ = a * ‖θ‖ ^ 2 +
          (Fintype.card ι : ℝ) * Y ^ 2 *
            Real.log (1 + (T : ℝ) * B ^ 2 / (a * (Fintype.card ι : ℝ))) := by ring

end RegretBounds

section Witnesses

private noncomputable def forwardWitnessVec (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if t % 2 = 0 then ![1, 0] else ![0, 1])

private noncomputable def forwardWitnessTarget : ℕ → ℝ := fun _ ↦ 1

private noncomputable def forwardWitnessComparator : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private lemma forwardWitness_comp_inner (t : ℕ) (ht : t < 2) :
    ⟪forwardWitnessComparator, forwardWitnessVec t⟫_ℝ = 1 := by
  rw [euclidean_inner_eq_dotProduct]
  interval_cases t <;>
    simp [forwardWitnessComparator, forwardWitnessVec, dotProduct, Fin.sum_univ_two]

private lemma forwardWitness_regret_eq :
    (∑ t ∈ Finset.range 2,
      ((forwardWitnessTarget t -
          ⟪forwardEstimator 1 forwardWitnessVec forwardWitnessTarget t,
            forwardWitnessVec t⟫_ℝ) ^ 2 -
        (forwardWitnessTarget t -
          ⟪forwardWitnessComparator, forwardWitnessVec t⟫_ℝ) ^ 2)) = 2 := by
  have hV2 : forwardPrecision 1 forwardWitnessVec 2 = Matrix.diagonal ![2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [forwardPrecision_def, forwardWitnessVec, Finset.sum_range_succ]
    all_goals norm_num
  have hV2_inv : (forwardPrecision 1 forwardWitnessVec 2)⁻¹ = Matrix.diagonal ![2⁻¹, 2⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hV2, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcross1 : forwardCrossVector forwardWitnessTarget forwardWitnessVec 1 = ![1, 0] := by
    ext i; fin_cases i <;> simp [forwardCrossVector_def, forwardWitnessTarget, forwardWitnessVec]
  have hpred1 : ⟪forwardEstimator 1 forwardWitnessVec forwardWitnessTarget 1,
      forwardWitnessVec 1⟫_ℝ = 0 := by
    rw [euclidean_inner_eq_dotProduct]
    change ((forwardPrecision 1 forwardWitnessVec 2)⁻¹ *ᵥ
      forwardCrossVector forwardWitnessTarget forwardWitnessVec 1) ⬝ᵥ
      (forwardWitnessVec 1).ofLp = 0
    rw [hV2_inv, hcross1]
    simp [forwardWitnessVec, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  rw [Finset.sum_range_succ, Finset.sum_range_one, forwardEstimator_zero, inner_zero_left,
    hpred1, forwardWitness_comp_inner 0 (by omega), forwardWitness_comp_inner 1 (by omega)]
  simp [forwardWitnessTarget]; norm_num

/-- **Nontrivial `Fin 2` witness for the $a$-forward algorithm**: on alternating basis vectors
$x_0 = e_0, x_1 = e_1$ with $y_0 = y_1 = 1$, $a = 1$, $T = 2$, and $\theta = (1, 1)$, the
cumulative regret equals $2 > 0$, strictly inside the determinant-ratio upper bound $3$. -/
theorem exists_forward_algorithm_nontrivial_witness :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (y : ℕ → ℝ) (θ : EuclideanSpace ℝ (Fin 2)),
      (∑ t ∈ Finset.range 2,
        ((y t - ⟪forwardEstimator 1 x y t, x t⟫_ℝ) ^ 2 - (y t - ⟪θ, x t⟫_ℝ) ^ 2)) = 2 ∧
      0 < (∑ t ∈ Finset.range 2,
        ((y t - ⟪forwardEstimator 1 x y t, x t⟫_ℝ) ^ 2 - (y t - ⟪θ, x t⟫_ℝ) ^ 2)) ∧
      (∑ t ∈ Finset.range 2,
        ((y t - ⟪forwardEstimator 1 x y t, x t⟫_ℝ) ^ 2 - (y t - ⟪θ, x t⟫_ℝ) ^ 2)) ≤
        1 * ‖θ‖ ^ 2 +
          ∑ t ∈ Finset.range 2,
            y t ^ 2 *
              (1 - (forwardPrecision 1 x t).det / (forwardPrecision 1 x (t + 1)).det) :=
  ⟨forwardWitnessVec, forwardWitnessTarget, forwardWitnessComparator,
    forwardWitness_regret_eq, by linarith [forwardWitness_regret_eq],
    forward_algorithm_regret_le_det_ratio zero_lt_one forwardWitnessVec
      forwardWitnessTarget 2 forwardWitnessComparator⟩

/-- **Sharpness witness for regularization positivity**: at $a = 0$, `forwardPrecision 0 x 0`
fails to be positive definite on `Fin 2`. -/
theorem exists_not_posDef_forwardPrecision_zero_reg :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2), ¬ (forwardPrecision 0 x 0).PosDef := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [forwardPrecision_zero, zero_smul]
  intro hpd
  have hpos := hpd.2 (x := Finsupp.single 0 1) (by simp)
  simp at hpos

/-- **Nontrivial `Fin 2` witness for the discounted forward algorithm**: with $\lambda = 1 / 2$
and $a = 1$ on alternating standard basis vectors, the discounted regret at $T = 2$ equals
$3 / 2 > 0$ and satisfies `discountedForward_regret_le_det_ratio`. -/
theorem exists_discountedForward_nontrivial_witness :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (y : ℕ → ℝ) (θ : EuclideanSpace ℝ (Fin 2)),
      (∑ t ∈ Finset.range 2,
        (1 / 2 : ℝ) ^ (2 - 1 - t) *
          ((y t - ⟪discountedForwardEstimator 1 (1 / 2) x y t, x t⟫_ℝ) ^ 2 -
            (y t - ⟪θ, x t⟫_ℝ) ^ 2)) = 3 / 2 ∧
      (∑ t ∈ Finset.range 2,
        (1 / 2 : ℝ) ^ (2 - 1 - t) *
          ((y t - ⟪discountedForwardEstimator 1 (1 / 2) x y t, x t⟫_ℝ) ^ 2 -
            (y t - ⟪θ, x t⟫_ℝ) ^ 2)) ≤
        1 * ‖θ‖ ^ 2 +
          ∑ t ∈ Finset.range 2,
            (1 / 2 : ℝ) ^ (2 - 1 - t) *
              (y t ^ 2 *
                (1 - (1 / 2 : ℝ) ^ Fintype.card (Fin 2) *
                  (discountedForwardPrecision 1 (1 / 2) x t).det /
                  (discountedForwardPrecision 1 (1 / 2) x (t + 1)).det)) := by
  refine ⟨forwardWitnessVec, forwardWitnessTarget, forwardWitnessComparator, ?_,
    discountedForward_regret_le_det_ratio zero_lt_one (by norm_num) (by norm_num)
      forwardWitnessVec forwardWitnessTarget 2 forwardWitnessComparator⟩
  have hZ2 :
      discountedForwardPrecision 1 (1 / 2) forwardWitnessVec 2 = Matrix.diagonal ![3 / 2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [discountedForwardPrecision_def, forwardWitnessVec, Finset.sum_range_succ]
    all_goals norm_num
  have hZ2_inv :
      (discountedForwardPrecision 1 (1 / 2) forwardWitnessVec 2)⁻¹ =
        Matrix.diagonal ![(3 / 2 : ℝ)⁻¹, 2⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hZ2, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hw1 :
      discountedForwardCrossVector (1 / 2) forwardWitnessTarget forwardWitnessVec 1 = ![1, 0] := by
    ext i; fin_cases i <;>
      simp [discountedForwardCrossVector_def, forwardWitnessTarget, forwardWitnessVec]
  have hpred1 :
      ⟪discountedForwardEstimator 1 (1 / 2) forwardWitnessVec forwardWitnessTarget 1,
        forwardWitnessVec 1⟫_ℝ = 0 := by
    rw [euclidean_inner_eq_dotProduct]
    change ((discountedForwardPrecision 1 (1 / 2) forwardWitnessVec 2)⁻¹ *ᵥ
      ((1 / 2 : ℝ) •
        discountedForwardCrossVector (1 / 2) forwardWitnessTarget forwardWitnessVec 1)) ⬝ᵥ
      (forwardWitnessVec 1).ofLp = 0
    rw [hZ2_inv, hw1]
    simp [forwardWitnessVec, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  rw [Finset.sum_range_succ, Finset.sum_range_one, discountedForwardEstimator_zero,
    inner_zero_left, hpred1, forwardWitness_comp_inner 0 (by omega),
    forwardWitness_comp_inner 1 (by omega)]
  simp [forwardWitnessTarget]; norm_num

end Witnesses

end ProbabilityTheory
