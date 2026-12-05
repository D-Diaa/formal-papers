module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Minimax Filtering and Matrix Differential Riccati Duality

Continuous-time minimax state estimation and matrix differential Riccati duality on canonical
`Matrix` carriers over $\mathbb{R}$: Riccati and minimax (Kalman–Bucy) filter operators, backward
adjoint dynamics, dual LQ cost, ellipsoidal uncertainty sets, block-diagonal decoupling, adjoint
duality, Riccati completion of squares, deterministic minimax bounds with aligned attainment,
probabilistic zero-mean noise MSE bounds with Rademacher attainment on `Bool`, and singleton-horizon
sharpness witnesses.

## Main declarations

- `PaperLib.Matrix.matrixRiccatiRHS`, `PaperLib.Matrix.minimaxFilterRHS`,
  `PaperLib.Matrix.adjointRHS`, `PaperLib.Matrix.optimalAdjointControl`,
  `PaperLib.Matrix.dualQuadraticCost`, `PaperLib.Matrix.InModelEllipsoid`,
  `PaperLib.Matrix.InJointEllipsoid`, `PaperLib.Matrix.rademacherMeasure`,
  `PaperLib.Matrix.isSymm_matrixRiccatiRHS`, `PaperLib.Matrix.matrixRiccatiRHS_zero_obs`,
  `PaperLib.Matrix.minimaxFilterRHS_zero_obs`, `PaperLib.Matrix.matrixRiccatiRHS_blockDiagonal`,
  `PaperLib.Matrix.matrixRiccatiRHS_blockDiagonal'`,
  `PaperLib.Matrix.minimaxFilterRHS_blockDiagonal`,
  `PaperLib.Matrix.minimaxFilterRHS_blockDiagonal'`,
  `PaperLib.Matrix.adjoint_state_duality_identity`,
  `PaperLib.Matrix.adjoint_observation_error_eq`,
  `PaperLib.Matrix.estimation_error_eq_adjoint_pairing`,
  `PaperLib.Matrix.dualQuadraticCost_eq_add_residual`,
  `PaperLib.Matrix.dualQuadraticCost_optimal_eq`, `PaperLib.Matrix.dualQuadraticCost_min_le`,
  `PaperLib.Matrix.dualQuadraticCost_eq_min_iff`,
  `PaperLib.Matrix.quadForm_inv_nonneg`, `PaperLib.Matrix.sq_dotProduct_le_mul_quadForm`,
  `PaperLib.Matrix.sq_integral_dotProduct_le_mul_integral_quadForm`,
  `PaperLib.Matrix.sq_joint_pairing_le_mul_dualQuadraticCost`,
  `PaperLib.Matrix.sq_joint_pairing_attained`,
  `PaperLib.Matrix.integral_sq_sub_eq_add_of_integral_eq_zero`,
  `PaperLib.Matrix.stochastic_minimax_mse_decoupled_le`,
  `PaperLib.Matrix.stochastic_minimax_mse_le`,
  `PaperLib.Matrix.stochastic_minimax_mse_decoupled_attained`,
  `PaperLib.Matrix.stochastic_minimax_mse_attained`,
  `PaperLib.Matrix.not_dualQuadraticCost_eq_min_eqOn_singleton`.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser, 2003, doi:10.1007/978-3-0348-8081-7.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
-/

public section

open MeasureTheory Set _root_.Matrix
open scoped Matrix ENNReal

namespace PaperLib.Matrix

section PrivateHelpers
private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma quadForm_conj_eq {n p : Type*} [Fintype n] [Fintype p]
    (G : Matrix n p ℝ) (S : Matrix p p ℝ) (z : n → ℝ) :
    (Gᵀ *ᵥ z) ⬝ᵥ (S *ᵥ (Gᵀ *ᵥ z)) = z ⬝ᵥ ((G * S * Gᵀ) *ᵥ z) := by
  rw [transpose_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private lemma quadForm_self_energy {s : Type*} [Fintype s] [DecidableEq s]
    {RInv RCov : Matrix s s ℝ} (hInv : RInv * RCov = 1) (u : s → ℝ) (γ : ℝ) :
    (γ • (RCov *ᵥ u)) ⬝ᵥ (RInv *ᵥ (γ • (RCov *ᵥ u))) = γ ^ 2 * (u ⬝ᵥ (RCov *ᵥ u)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_mulVec, hInv, one_mulVec,
    dotProduct_comm]; simp only [smul_eq_mul]; ring

private lemma quadForm_aligned_energy {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {Q QInv : Matrix p p ℝ} (hQInv : Q * QInv = 1) (G : Matrix n p ℝ) (z : n → ℝ) (α : ℝ) :
    (α • (QInv *ᵥ (Gᵀ *ᵥ z))) ⬝ᵥ (Q *ᵥ (α • (QInv *ᵥ (Gᵀ *ᵥ z)))) =
      α ^ 2 * (z ⬝ᵥ ((G * QInv * Gᵀ) *ᵥ z)) := by
  rw [quadForm_self_energy hQInv (Gᵀ *ᵥ z) α, quadForm_conj_eq]

private lemma quadForm_aligned_pairing {n p : Type*} [Fintype n] [Fintype p]
    (QInv : Matrix p p ℝ) (G : Matrix n p ℝ) (z : n → ℝ) (α : ℝ) :
    z ⬝ᵥ (G *ᵥ (α • (QInv *ᵥ (Gᵀ *ᵥ z)))) = α * (z ⬝ᵥ ((G * QInv * Gᵀ) *ᵥ z)) := by
  rw [mulVec_smul, dotProduct_smul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, smul_eq_mul]

private lemma quadForm_nonneg_of_conj {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {Q QInv : Matrix p p ℝ} (hQ : Q.PosSemidef) (hQInv : Q * QInv = 1) (G : Matrix n p ℝ)
    (z : n → ℝ) : 0 ≤ z ⬝ᵥ ((G * QInv * Gᵀ) *ᵥ z) := by
  rw [← quadForm_conj_eq]; have h := posSemidef_quad_nonneg hQ (QInv *ᵥ (Gᵀ *ᵥ z))
  have hQ' : Q *ᵥ (QInv *ᵥ (Gᵀ *ᵥ z)) = Gᵀ *ᵥ z := by rw [mulVec_mulVec, hQInv, one_mulVec]
  rwa [hQ', dotProduct_comm] at h

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma hasDerivAt_quadForm {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {t : ℝ} (hPsymm : (P t).IsSymm)
    (hz : HasDerivAt z dz t) (hP : HasDerivAt P dP t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P τ *ᵥ z τ)) (2 * (dz ⬝ᵥ (P t *ᵥ z t)) + z t ⬝ᵥ (dP *ᵥ z t)) t := by
  have hPz : HasDerivAt (fun τ ↦ P τ *ᵥ z τ) (dP *ᵥ z t + P t *ᵥ dz) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i) j).mul (hasDerivAt_pi.mp hz j)
  convert hasDerivAt_dotProduct hz hPz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hPsymm (z t) dz]; ring

private lemma mulVec_blockDiagonal {κ n m : Type*} [DecidableEq κ] [Fintype κ] [Fintype m]
    (M : κ → Matrix n m ℝ) (x : m × κ → ℝ) (i : n) (k : κ) :
    (blockDiagonal M *ᵥ x) (i, k) = (M k *ᵥ fun j ↦ x (j, k)) i := by
  simp only [mulVec, dotProduct, blockDiagonal_apply, ← Finset.univ_product_univ,
    Finset.sum_product]
  rw [Finset.sum_comm, Finset.sum_eq_single k (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ k) h)]; simp

private lemma mulVec_blockDiagonal' {κ : Type*} {n m : κ → Type*} [DecidableEq κ] [Fintype κ]
    [∀ k, Fintype (m k)] (M : ∀ k, Matrix (n k) (m k) ℝ) (x : (Σ k, m k) → ℝ) (k : κ) (i : n k) :
    (blockDiagonal' M *ᵥ x) ⟨k, i⟩ = (M k *ᵥ fun j ↦ x ⟨k, j⟩) i := by
  simp only [mulVec, dotProduct, blockDiagonal'_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single k (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [dite_eq_right h.symm, zero_mul]) (fun h ↦ absurd (Finset.mem_univ k) h)]; simp

private lemma sq_add_le_mul_add {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : a₁ ^ 2 ≤ b₁ * c₁) (h₂ : a₂ ^ 2 ≤ b₂ * c₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    (a₁ + a₂) ^ 2 ≤ (b₁ + b₂) * (c₁ + c₂) := by
  have hprod : (a₁ * a₂) ^ 2 ≤ (b₁ * c₂) * (b₂ * c₁) := by
    nlinarith [mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg hb₁ hc₁)]
  nlinarith [add_nonneg (mul_nonneg hb₁ hc₂) (mul_nonneg hb₂ hc₁),
    sq_nonneg (b₁ * c₂ - b₂ * c₁), sq_nonneg (b₁ * c₂ + b₂ * c₁ - 2 * (a₁ * a₂))]

private lemma quad_discriminant_le {A B C : ℝ} (hA : 0 ≤ A)
    (hpoly : ∀ t : ℝ, 0 ≤ C + 2 * t * B + t ^ 2 * A) : B ^ 2 ≤ C * A := by
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB; have hneg := hpoly (-(C + 1) / (2 * B)); rw [hA0, mul_zero, add_zero] at hneg
      have : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
      linarith
    simp [hA0, hB0]
  · have hident : A * (C + 2 * (-B / A) * B + (-B / A) ^ 2 * A) = C * A - B ^ 2 := by
      field_simp [hA0]; ring
    linarith [hident ▸ mul_nonneg hA (hpoly (-B / A))]

private lemma quad_shift_expand {k : Type*} [Fintype k] [DecidableEq k] {Q QInv : Matrix k k ℝ}
    (hQsymm : Q.IsSymm) (hQInv : Q * QInv = 1) (v w : k → ℝ) (t : ℝ) :
    (v + t • (QInv *ᵥ w)) ⬝ᵥ (Q *ᵥ (v + t • (QInv *ᵥ w))) =
      v ⬝ᵥ (Q *ᵥ v) + 2 * t * (w ⬝ᵥ v) + t ^ 2 * (w ⬝ᵥ (QInv *ᵥ w)) := by
  have hQv : Q *ᵥ (QInv *ᵥ w) = w := by rw [mulVec_mulVec, hQInv, one_mulVec]
  rw [mulVec_add, mulVec_smul, hQv, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_mulVec_symm hQsymm (QInv *ᵥ w) v, hQv,
    dotProduct_comm v w, dotProduct_comm (QInv *ᵥ w) w]; simp only [smul_eq_mul]; ring

private lemma scale_sq_mul {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    (if x = 0 then (0 : ℝ) else Real.sqrt (ρ / x)) ^ 2 * x = if x = 0 then 0 else ρ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp [hx0, Real.sq_sqrt (div_nonneg hρ hx), div_mul_cancel₀ ρ hx0]

private lemma scale_mul_sq {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    ((if x = 0 then (0 : ℝ) else Real.sqrt (ρ / x)) * x) ^ 2 = ρ * x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte, mul_pow, Real.sq_sqrt (div_nonneg hρ hx)]; field_simp [hx0]
end PrivateHelpers

/-! ### Core operators, Riccati dynamics, and ellipsoidal uncertainty sets -/

section CoreDefs
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]

section RiccatiOp
variable (A : Matrix n n ℝ) (V : Matrix n m ℝ) (QInv : Matrix m m ℝ) (H : Matrix s n ℝ)
  (RInv : Matrix s s ℝ) (P : Matrix n n ℝ)
/-- Continuous-time matrix differential Riccati vector field
`A P + P Aᵀ + V Q⁻¹ Vᵀ - P Hᵀ R⁻¹ H P`. -/
@[expose] def matrixRiccatiRHS : Matrix n n ℝ :=
  A * P + P * Aᵀ + V * QInv * Vᵀ - P * Hᵀ * RInv * H * P

theorem matrixRiccatiRHS_def :
    matrixRiccatiRHS A V QInv H RInv P = A * P + P * Aᵀ + V * QInv * Vᵀ - P * Hᵀ * RInv * H * P :=
  rfl

@[simp, grind =] theorem matrixRiccatiRHS_apply (i j : n) : matrixRiccatiRHS A V QInv H RInv P i j =
    (A * P + P * Aᵀ + V * QInv * Vᵀ - P * Hᵀ * RInv * H * P) i j := rfl
end RiccatiOp

/-- Symmetry preservation of `PaperLib.Matrix.matrixRiccatiRHS` when `P`, `QInv`, and `RInv` are
symmetric. -/
theorem isSymm_matrixRiccatiRHS {A : Matrix n n ℝ} {V : Matrix n m ℝ} {QInv : Matrix m m ℝ}
    {H : Matrix s n ℝ} {RInv : Matrix s s ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hQ : QInv.IsSymm)
    (hR : RInv.IsSymm) : (matrixRiccatiRHS A V QInv H RInv P).IsSymm := by
  rw [matrixRiccatiRHS_def, IsSymm, transpose_sub, transpose_add, transpose_add]
  simp only [transpose_mul, transpose_transpose, hP.eq, hQ.eq, hR.eq, Matrix.mul_assoc]
  rw [add_comm (P * Aᵀ) (A * P)]

/-- Under zero observation (`H = 0`), `PaperLib.Matrix.matrixRiccatiRHS` reduces to
`A P + P Aᵀ + V Q⁻¹ Vᵀ`. -/
@[simp, grind =] theorem matrixRiccatiRHS_zero_obs (A : Matrix n n ℝ) (V : Matrix n m ℝ)
    (QInv : Matrix m m ℝ) (RInv : Matrix s s ℝ) (P : Matrix n n ℝ) :
    matrixRiccatiRHS A V QInv (0 : Matrix s n ℝ) RInv P = A * P + P * Aᵀ + V * QInv * Vᵀ := by
  simp [matrixRiccatiRHS_def]

section FilterOp
variable (A : Matrix n n ℝ) (b : n → ℝ) (P : Matrix n n ℝ) (H : Matrix s n ℝ)
  (RInv : Matrix s s ℝ) (y : s → ℝ) (xHat : n → ℝ)
/-- Continuous-time minimax (Kalman–Bucy) filter vector field `A x̂ + b + P Hᵀ R⁻¹ (y - H x̂)`. -/
@[expose] def minimaxFilterRHS : n → ℝ :=
  A *ᵥ xHat + b + (P * Hᵀ * RInv) *ᵥ (y - H *ᵥ xHat)

theorem minimaxFilterRHS_def :
    minimaxFilterRHS A b P H RInv y xHat = A *ᵥ xHat + b + (P * Hᵀ * RInv) *ᵥ (y - H *ᵥ xHat) :=
  rfl

@[simp, grind =] theorem minimaxFilterRHS_apply (i : n) : minimaxFilterRHS A b P H RInv y xHat i =
    (A *ᵥ xHat) i + b i + ((P * Hᵀ * RInv) *ᵥ (y - H *ᵥ xHat)) i := rfl
end FilterOp

/-- Under zero observation (`H = 0`), `PaperLib.Matrix.minimaxFilterRHS` reduces to `A x̂ + b`. -/
@[simp, grind =] theorem minimaxFilterRHS_zero_obs (A : Matrix n n ℝ) (b : n → ℝ)
    (P : Matrix n n ℝ) (RInv : Matrix s s ℝ) (y : s → ℝ) (xHat : n → ℝ) :
    minimaxFilterRHS A b P (0 : Matrix s n ℝ) RInv y xHat = A *ᵥ xHat + b := by
  simp [minimaxFilterRHS_def]

section AdjointOps
variable (A : Matrix n n ℝ) (P : Matrix n n ℝ) (H : Matrix s n ℝ) (RInv : Matrix s s ℝ)
  (u : s → ℝ) (z : n → ℝ)
/-- Backward adjoint ODE vector field `-(Aᵀ z) + Hᵀ u`. -/
@[expose] def adjointRHS : n → ℝ := -(Aᵀ *ᵥ z) + Hᵀ *ᵥ u

theorem adjointRHS_def : adjointRHS A H u z = -(Aᵀ *ᵥ z) + Hᵀ *ᵥ u := rfl

@[simp, grind =] theorem adjointRHS_apply (i : n) :
    adjointRHS A H u z i = -((Aᵀ *ᵥ z) i) + (Hᵀ *ᵥ u) i := rfl

/-- Optimal Riccati feedback control `û = R⁻¹ H P z` for the dual LQ problem. -/
@[expose] def optimalAdjointControl : s → ℝ := (RInv * H * P) *ᵥ z

theorem optimalAdjointControl_def : optimalAdjointControl P H RInv z = (RInv * H * P) *ᵥ z := rfl

@[simp, grind =] theorem optimalAdjointControl_apply (j : s) :
    optimalAdjointControl P H RInv z j = ((RInv * H * P) *ᵥ z) j := rfl
end AdjointOps

section DualCost
variable (P₀ : Matrix n n ℝ) (V : ℝ → Matrix n m ℝ) (QInv : ℝ → Matrix m m ℝ)
  (RCov : ℝ → Matrix s s ℝ) (t₀ t₁ : ℝ) (z : ℝ → n → ℝ) (u : ℝ → s → ℝ)
/-- Dual LQ cost `z(t₀)ᵀ P₀ z(t₀) + ∫_{t₀}^{t₁} (zᵀ V Q⁻¹ Vᵀ z + uᵀ R u) dτ`. -/
@[expose] noncomputable def dualQuadraticCost : ℝ := z t₀ ⬝ᵥ (P₀ *ᵥ z t₀) +
  ∫ τ in t₀..t₁, (z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) + u τ ⬝ᵥ (RCov τ *ᵥ u τ))

theorem dualQuadraticCost_def : dualQuadraticCost P₀ V QInv RCov t₀ t₁ z u =
    z t₀ ⬝ᵥ (P₀ *ᵥ z t₀) +
      ∫ τ in t₀..t₁, (z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) + u τ ⬝ᵥ (RCov τ *ᵥ u τ)) := rfl
end DualCost

section Ellipsoids
variable (Q₀ : Matrix p p ℝ) (Q : ℝ → Matrix m m ℝ) (RInv : ℝ → Matrix s s ℝ) (t₀ t₁ ρ : ℝ)
  (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : ℝ → s → ℝ)
/-- Ellipsoidal model-error constraint `e₀ᵀ Q₀ e₀ + ∫_{t₀}^{t₁} e(τ)ᵀ Q(τ) e(τ) dτ ≤ ρ` guarded by
`L²` measurability and interval integrability on `[t₀, t₁]`. -/
@[expose] def InModelEllipsoid : Prop :=
  AEStronglyMeasurable e (volume.restrict (uIoc t₀ t₁)) ∧
    IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁ ∧
    e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + ∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ) ≤ ρ

theorem inModelEllipsoid_def : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ↔
    AEStronglyMeasurable e (volume.restrict (uIoc t₀ t₁)) ∧
      IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁ ∧
      e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + ∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ) ≤ ρ := Iff.rfl

@[grind =] theorem inModelEllipsoid_iff : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ↔
    AEStronglyMeasurable e (volume.restrict (uIoc t₀ t₁)) ∧
      IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁ ∧
      e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + ∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ) ≤ ρ := Iff.rfl

/-- Joint ellipsoidal constraint `e₀ᵀ Q₀ e₀ + ∫ eᵀ Q e + ∫ ηᵀ R⁻¹ η ≤ ρ` guarded by `L²`
measurability and interval integrability on `[t₀, t₁]`. -/
@[expose] def InJointEllipsoid : Prop :=
  AEStronglyMeasurable e (volume.restrict (uIoc t₀ t₁)) ∧
    IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁ ∧
    AEStronglyMeasurable η (volume.restrict (uIoc t₀ t₁)) ∧
    IntervalIntegrable (fun τ ↦ η τ ⬝ᵥ (RInv τ *ᵥ η τ)) volume t₀ t₁ ∧
    e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + (∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ)) +
      (∫ τ in t₀..t₁, η τ ⬝ᵥ (RInv τ *ᵥ η τ)) ≤ ρ

theorem inJointEllipsoid_def : InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ e₀ e η ↔
    AEStronglyMeasurable e (volume.restrict (uIoc t₀ t₁)) ∧
      IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁ ∧
      AEStronglyMeasurable η (volume.restrict (uIoc t₀ t₁)) ∧
      IntervalIntegrable (fun τ ↦ η τ ⬝ᵥ (RInv τ *ᵥ η τ)) volume t₀ t₁ ∧
      e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + (∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ)) +
        (∫ τ in t₀..t₁, η τ ⬝ᵥ (RInv τ *ᵥ η τ)) ≤ ρ := Iff.rfl

@[grind =] theorem inJointEllipsoid_iff : InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ e₀ e η ↔
    AEStronglyMeasurable e (volume.restrict (uIoc t₀ t₁)) ∧
      IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁ ∧
      AEStronglyMeasurable η (volume.restrict (uIoc t₀ t₁)) ∧
      IntervalIntegrable (fun τ ↦ η τ ⬝ᵥ (RInv τ *ᵥ η τ)) volume t₀ t₁ ∧
      e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + (∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ)) +
        (∫ τ in t₀..t₁, η τ ⬝ᵥ (RInv τ *ᵥ η τ)) ≤ ρ := Iff.rfl
end Ellipsoids
end CoreDefs

/-! ### Block-diagonal decoupling for distributed filtering -/

section BlockDecoupling
variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- Homogeneous block-diagonal decoupling of `PaperLib.Matrix.matrixRiccatiRHS` across `κ`. -/
theorem matrixRiccatiRHS_blockDiagonal {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
    (A : κ → Matrix n n ℝ) (V : κ → Matrix n m ℝ) (QInv : κ → Matrix m m ℝ)
    (H : κ → Matrix s n ℝ) (RInv : κ → Matrix s s ℝ) (P : κ → Matrix n n ℝ) :
    matrixRiccatiRHS (blockDiagonal A) (blockDiagonal V) (blockDiagonal QInv)
      (blockDiagonal H) (blockDiagonal RInv) (blockDiagonal P) =
      blockDiagonal fun k ↦ matrixRiccatiRHS (A k) (V k) (QInv k) (H k) (RInv k) (P k) := by
  simp only [matrixRiccatiRHS_def, blockDiagonal_transpose, ← blockDiagonal_mul,
    ← blockDiagonal_add, ← blockDiagonal_sub]; rfl

/-- Heterogeneous block-diagonal decoupling of `PaperLib.Matrix.matrixRiccatiRHS` across `κ`. -/
theorem matrixRiccatiRHS_blockDiagonal' {n m s : κ → Type*} [∀ k, Fintype (n k)]
    [∀ k, Fintype (m k)] [∀ k, Fintype (s k)] (A : ∀ k, Matrix (n k) (n k) ℝ)
    (V : ∀ k, Matrix (n k) (m k) ℝ) (QInv : ∀ k, Matrix (m k) (m k) ℝ)
    (H : ∀ k, Matrix (s k) (n k) ℝ) (RInv : ∀ k, Matrix (s k) (s k) ℝ)
    (P : ∀ k, Matrix (n k) (n k) ℝ) :
    matrixRiccatiRHS (blockDiagonal' A) (blockDiagonal' V) (blockDiagonal' QInv)
      (blockDiagonal' H) (blockDiagonal' RInv) (blockDiagonal' P) =
      blockDiagonal' fun k ↦ matrixRiccatiRHS (A k) (V k) (QInv k) (H k) (RInv k) (P k) := by
  simp only [matrixRiccatiRHS_def, blockDiagonal'_transpose, ← blockDiagonal'_mul,
    ← blockDiagonal'_add, ← blockDiagonal'_sub]; rfl

/-- Homogeneous block-diagonal decoupling of `PaperLib.Matrix.minimaxFilterRHS` across `κ`. -/
theorem minimaxFilterRHS_blockDiagonal {n s : Type*} [Fintype n] [Fintype s]
    (A : κ → Matrix n n ℝ) (b : n × κ → ℝ) (P : κ → Matrix n n ℝ) (H : κ → Matrix s n ℝ)
    (RInv : κ → Matrix s s ℝ) (y : s × κ → ℝ) (xHat : n × κ → ℝ) (i : n) (k : κ) :
    minimaxFilterRHS (blockDiagonal A) b (blockDiagonal P) (blockDiagonal H) (blockDiagonal RInv)
      y xHat (i, k) = minimaxFilterRHS (A k) (fun j ↦ b (j, k)) (P k) (H k) (RInv k)
        (fun j ↦ y (j, k)) (fun j ↦ xHat (j, k)) i := by
  simp only [minimaxFilterRHS_apply, blockDiagonal_transpose, ← blockDiagonal_mul]
  rw [mulVec_blockDiagonal A xHat i k,
    mulVec_blockDiagonal (fun l ↦ P l * (H l)ᵀ * RInv l) (y - blockDiagonal H *ᵥ xHat) i k]
  congr 2; funext j; simp only [Pi.sub_apply]; rw [mulVec_blockDiagonal H xHat j k]

/-- Heterogeneous block-diagonal decoupling of `PaperLib.Matrix.minimaxFilterRHS` across `κ`. -/
theorem minimaxFilterRHS_blockDiagonal' {n s : κ → Type*} [∀ k, Fintype (n k)] [∀ k, Fintype (s k)]
    (A : ∀ k, Matrix (n k) (n k) ℝ) (b : (Σ k, n k) → ℝ) (P : ∀ k, Matrix (n k) (n k) ℝ)
    (H : ∀ k, Matrix (s k) (n k) ℝ) (RInv : ∀ k, Matrix (s k) (s k) ℝ) (y : (Σ k, s k) → ℝ)
    (xHat : (Σ k, n k) → ℝ) (k : κ) (i : n k) :
    minimaxFilterRHS (blockDiagonal' A) b (blockDiagonal' P) (blockDiagonal' H)
      (blockDiagonal' RInv) y xHat ⟨k, i⟩ = minimaxFilterRHS (A k) (fun j ↦ b ⟨k, j⟩) (P k) (H k)
        (RInv k) (fun j ↦ y ⟨k, j⟩) (fun j ↦ xHat ⟨k, j⟩) i := by
  simp only [minimaxFilterRHS_apply, blockDiagonal'_transpose, ← blockDiagonal'_mul]
  rw [mulVec_blockDiagonal' A xHat k i,
    mulVec_blockDiagonal' (fun l ↦ P l * (H l)ᵀ * RInv l) (y - blockDiagonal' H *ᵥ xHat) k i]
  congr 2; funext j; simp only [Pi.sub_apply]; rw [mulVec_blockDiagonal' H xHat k j]

end BlockDecoupling

/-! ### Adjoint duality and estimation error representation -/

section AdjointDuality
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]
variable {A P : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {H : ℝ → Matrix s n ℝ}
variable {RInv : ℝ → Matrix s s ℝ} {G₀ : Matrix n p ℝ} {e₀ : p → ℝ} {e : ℝ → m → ℝ}
variable {η yTilde u : ℝ → s → ℝ} {z xTilde xHatTilde x xHat xBar : ℝ → n → ℝ}
variable {ℓ : n → ℝ} {t₀ t₁ : ℝ}

/-- **Adjoint state-observation duality identity.** If `z' = -Aᵀ z + Hᵀ u` with `z(t₁) = ℓ`,
`x̃' = A x̃ + V e` with `x̃(t₀) = G₀ e₀`, and `ỹ = H x̃ + η`, then
`ℓ ⬝ᵥ x̃(t₁) - ∫ u ⬝ᵥ ỹ = z(t₀) ⬝ᵥ (G₀ e₀) + ∫ z ⬝ᵥ (V e) - ∫ u ⬝ᵥ η`. -/
theorem adjoint_state_duality_identity
    (hz : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z (adjointRHS (A τ) (H τ) (u τ) (z τ)) τ) (hz_end : z t₁ = ℓ)
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xTilde (A τ *ᵥ xTilde τ + V τ *ᵥ e τ) τ)
    (hx_init : xTilde t₀ = G₀ *ᵥ e₀) (hy : ∀ τ ∈ uIcc t₀ t₁, yTilde τ = H τ *ᵥ xTilde τ + η τ)
    (hint_uy : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ yTilde τ) volume t₀ t₁)
    (hint_zVe : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁)
    (hint_uη : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ η τ) volume t₀ t₁) :
    ℓ ⬝ᵥ xTilde t₁ - ∫ τ in t₀..t₁, u τ ⬝ᵥ yTilde τ =
      z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) - ∫ τ in t₀..t₁, u τ ⬝ᵥ η τ := by
  have hderiv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun t ↦ z t ⬝ᵥ xTilde t)
      (u τ ⬝ᵥ yTilde τ + z τ ⬝ᵥ (V τ *ᵥ e τ) - u τ ⬝ᵥ η τ) τ := fun τ hτ ↦ by
    convert hasDerivAt_dotProduct (hz τ hτ) (hx τ hτ) using 1
    rw [adjointRHS_def, add_dotProduct, neg_dotProduct, dotProduct_add, hy τ hτ, dotProduct_add,
      transpose_mulVec_dotProduct (A τ), transpose_mulVec_dotProduct (H τ)]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hint_uy.add hint_zVe).sub hint_uη)
  rw [hz_end, hx_init, intervalIntegral.integral_sub (hint_uy.add hint_zVe) hint_uη,
    intervalIntegral.integral_add hint_uy hint_zVe] at hftc; linarith

section OptimalAdjoint
variable (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm) (hRsymm : ∀ τ ∈ uIcc t₀ t₁, (RInv τ).IsSymm)
variable (hz : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z
  (adjointRHS (A τ) (H τ) (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ)) τ)
variable (hz_end : z t₁ = ℓ) (hxHat : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHatTilde
  (minimaxFilterRHS (A τ) 0 (P τ) (H τ) (RInv τ) (yTilde τ) (xHatTilde τ)) τ)
variable (hxHat_init : xHatTilde t₀ = 0) (hint_uy : IntervalIntegrable
  (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ yTilde τ) volume t₀ t₁)
include hPsymm hRsymm hz hz_end hxHat hxHat_init hint_uy

/-- **Optimal adjoint observation pairing.** If `z' = -Aᵀ z + Hᵀ û` with `û = R⁻¹ H P z` and
`z(t₁) = ℓ`, while `x̂̃' = A x̂̃ + P Hᵀ R⁻¹ (ỹ - H x̂̃)` with `x̂̃(t₀) = 0`, then
`∫_{t₀}^{t₁} û(τ) ⬝ᵥ ỹ(τ) dτ = ℓ ⬝ᵥ x̂̃(t₁)`. -/
theorem adjoint_observation_error_eq :
    ∫ τ in t₀..t₁, optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ yTilde τ =
      ℓ ⬝ᵥ xHatTilde t₁ := by
  have hderiv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun t ↦ z t ⬝ᵥ xHatTilde t)
      (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ yTilde τ) τ := fun τ hτ ↦ by
    convert hasDerivAt_dotProduct (hz τ hτ) (hxHat τ hτ) using 1
    rw [adjointRHS_def, minimaxFilterRHS_def, add_zero, add_dotProduct, neg_dotProduct,
      dotProduct_add, transpose_mulVec_dotProduct (A τ), transpose_mulVec_dotProduct (H τ)]
    have hGain (w : s → ℝ) : z τ ⬝ᵥ ((P τ * (H τ)ᵀ * RInv τ) *ᵥ w) =
        optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ w := by
      rw [← transpose_mulVec_dotProduct, optimalAdjointControl_def]
      simp only [transpose_mul, transpose_transpose, (hPsymm τ hτ).eq, (hRsymm τ hτ).eq,
        Matrix.mul_assoc]
    rw [hGain (yTilde τ - H τ *ᵥ xHatTilde τ), dotProduct_sub]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_uy
  rwa [hz_end, hxHat_init, dotProduct_zero, sub_zero] at hftc

/-- **Affine superposition estimation error pairing.** For `x = xBar + x̃` and `x̂ = xBar + x̂̃`,
`ℓ ⬝ᵥ (x(t₁) - x̂(t₁)) = z(t₀) ⬝ᵥ (G₀ e₀) + ∫ z ⬝ᵥ (V e) - ∫ û ⬝ᵥ η`. -/
theorem estimation_error_eq_adjoint_pairing
    (hx_split : x t₁ = xBar t₁ + xTilde t₁) (hxHat_split : xHat t₁ = xBar t₁ + xHatTilde t₁)
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xTilde (A τ *ᵥ xTilde τ + V τ *ᵥ e τ) τ)
    (hx_init : xTilde t₀ = G₀ *ᵥ e₀) (hy : ∀ τ ∈ uIcc t₀ t₁, yTilde τ = H τ *ᵥ xTilde τ + η τ)
    (hint_zVe : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁)
    (hint_uη : IntervalIntegrable
      (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ η τ) volume t₀ t₁) :
    ℓ ⬝ᵥ (x t₁ - xHat t₁) = z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) -
      ∫ τ in t₀..t₁, optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ η τ := by
  rw [hx_split, hxHat_split, add_sub_add_left_eq_sub, dotProduct_sub]
  linarith [adjoint_state_duality_identity hz hz_end hx hx_init hy hint_uy hint_zVe hint_uη,
    adjoint_observation_error_eq hPsymm hRsymm hz hz_end hxHat hxHat_init hint_uy]
end OptimalAdjoint
end AdjointDuality

/-! ### Riccati LQ completion of squares and unique optimality -/

section RiccatiCompletion
variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s] [DecidableEq s]
variable {A P : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {QInv : ℝ → Matrix m m ℝ}
variable {H : ℝ → Matrix s n ℝ} {RCov RInv : ℝ → Matrix s s ℝ}
variable {z : ℝ → n → ℝ} {u : ℝ → s → ℝ} {ℓ : n → ℝ} {t₀ t₁ : ℝ}
variable (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm) (hRInv : ∀ τ ∈ uIcc t₀ t₁, RCov τ * RInv τ = 1)
variable (hP : ∀ τ ∈ uIcc t₀ t₁,
  HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ)
include hPsymm hRInv hP

section GeneralControl
variable (hz : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z (adjointRHS (A τ) (H τ) (u τ) (z τ)) τ)
variable (hz_end : z t₁ = ℓ)
variable (hint_cost : IntervalIntegrable
  (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) + u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁)
variable (hint_res : IntervalIntegrable
  (fun τ ↦ (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) ⬝ᵥ
    (RCov τ *ᵥ (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)))) volume t₀ t₁)
include hz hz_end hint_cost hint_res

/-- **Continuous-time Riccati completion of squares.** Along any symmetric Riccati solution `P`
with `RCov * RInv = 1` and adjoint trajectory `z' = -Aᵀ z + Hᵀ u` with `z(t₁) = ℓ`,
`dualQuadraticCost (P t₀) V QInv RCov t₀ t₁ z u = ℓᵀ P(t₁) ℓ + ∫ (u - û)ᵀ R (u - û)`. -/
theorem dualQuadraticCost_eq_add_residual (hRCovSymm : ∀ τ ∈ uIcc t₀ t₁, (RCov τ).IsSymm) :
    dualQuadraticCost (P t₀) V QInv RCov t₀ t₁ z u = ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) + ∫ τ in t₀..t₁,
      (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) ⬝ᵥ
        (RCov τ *ᵥ (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) := by
  have hderiv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun t ↦ z t ⬝ᵥ (P t *ᵥ z t))
      ((z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) + u τ ⬝ᵥ (RCov τ *ᵥ u τ)) -
        (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) ⬝ᵥ
          (RCov τ *ᵥ (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)))) τ := fun τ hτ ↦ by
    convert hasDerivAt_quadForm (hPsymm τ hτ) (hz τ hτ) (hP τ hτ) using 1
    set uHat := optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)
    have hRuHat : RCov τ *ᵥ uHat = H τ *ᵥ (P τ *ᵥ z τ) := by
      simp only [uHat, optimalAdjointControl_def, mulVec_mulVec, ← Matrix.mul_assoc,
        hRInv τ hτ, Matrix.one_mul]
    have hcross : u τ ⬝ᵥ (RCov τ *ᵥ uHat) = (H τ)ᵀ *ᵥ u τ ⬝ᵥ (P τ *ᵥ z τ) := by
      rw [hRuHat, transpose_mulVec_dotProduct]
    have huHatQuad : uHat ⬝ᵥ (RCov τ *ᵥ uHat) =
        z τ ⬝ᵥ ((P τ * (H τ)ᵀ * RInv τ * H τ * P τ) *ᵥ z τ) := by
      rw [hRuHat]; dsimp only [uHat]
      rw [optimalAdjointControl_def, ← transpose_mulVec_dotProduct (H τ),
        dotProduct_mulVec_symm (hPsymm τ hτ)]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    have hres_expand : (u τ - uHat) ⬝ᵥ (RCov τ *ᵥ (u τ - uHat)) =
        u τ ⬝ᵥ (RCov τ *ᵥ u τ) - 2 * ((H τ)ᵀ *ᵥ u τ ⬝ᵥ (P τ *ᵥ z τ)) +
          z τ ⬝ᵥ ((P τ * (H τ)ᵀ * RInv τ * H τ * P τ) *ᵥ z τ) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_mulVec_symm (hRCovSymm τ hτ) uHat (u τ), hcross, huHatQuad]; ring
    have hA_term : (A τ)ᵀ *ᵥ z τ ⬝ᵥ (P τ *ᵥ z τ) = z τ ⬝ᵥ ((A τ * P τ) *ᵥ z τ) := by
      rw [transpose_mulVec_dotProduct, mulVec_mulVec]
    have hPA_term : z τ ⬝ᵥ ((P τ * (A τ)ᵀ) *ᵥ z τ) = z τ ⬝ᵥ ((A τ * P τ) *ᵥ z τ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec_symm (hPsymm τ hτ), hA_term]
    rw [hres_expand, adjointRHS_def, matrixRiccatiRHS_def, add_dotProduct, neg_dotProduct,
      sub_mulVec, add_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, dotProduct_add,
      hA_term, hPA_term]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cost.sub hint_res)
  rw [hz_end, intervalIntegral.integral_sub hint_cost hint_res] at hftc
  rw [dualQuadraticCost_def]; linarith

/-- Global lower bound for the dual LQ problem when `t₀ ≤ t₁` and `RCov τ` is positive
semidefinite on `[t₀, t₁]`: `ℓᵀ P(t₁) ℓ ≤ dualQuadraticCost (P t₀) V QInv RCov t₀ t₁ z u`. -/
theorem dualQuadraticCost_min_le (ht : t₀ ≤ t₁) (hRCovPSD : ∀ τ ∈ uIcc t₀ t₁, (RCov τ).PosSemidef) :
    ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) ≤ dualQuadraticCost (P t₀) V QInv RCov t₀ t₁ z u := by
  have hRCovSymm : ∀ τ ∈ uIcc t₀ t₁, (RCov τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hRCovPSD τ hτ).isHermitian
  rw [dualQuadraticCost_eq_add_residual hPsymm hRInv hP hz hz_end hint_cost hint_res hRCovSymm]
  have hnn : 0 ≤ ∫ τ in t₀..t₁, (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) ⬝ᵥ
      (RCov τ *ᵥ (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦
      posSemidef_quad_nonneg (hRCovPSD τ (uIcc_of_le ht ▸ hτ)) _
  linarith

/-- Optimality characterization: the dual LQ cost equals `ℓᵀ P(t₁) ℓ` if and only if the
integrated quadratic control residual vanishes. -/
theorem dualQuadraticCost_eq_min_iff (hRCovSymm : ∀ τ ∈ uIcc t₀ t₁, (RCov τ).IsSymm) :
    dualQuadraticCost (P t₀) V QInv RCov t₀ t₁ z u = ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) ↔
      ∫ τ in t₀..t₁, (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) ⬝ᵥ
        (RCov τ *ᵥ (u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) = 0 := by
  rw [dualQuadraticCost_eq_add_residual hPsymm hRInv hP hz hz_end hint_cost hint_res hRCovSymm]
  constructor <;> intro h <;> linarith
end GeneralControl

/-- At the Riccati feedback control `û = R⁻¹ H P z`, the dual LQ cost equals `ℓᵀ P(t₁) ℓ`. -/
theorem dualQuadraticCost_optimal_eq (hRCovSymm : ∀ τ ∈ uIcc t₀ t₁, (RCov τ).IsSymm)
    (hz : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z
      (adjointRHS (A τ) (H τ) (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ)) τ)
    (hz_end : z t₁ = ℓ) (hint_cost : IntervalIntegrable
      (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) +
        optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ
          (RCov τ *ᵥ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) volume t₀ t₁) :
    dualQuadraticCost (P t₀) V QInv RCov t₀ t₁ z
      (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) = ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) := by
  simpa using dualQuadraticCost_eq_add_residual hPsymm hRInv hP hz hz_end hint_cost
    (by simp) hRCovSymm

end RiccatiCompletion

/-! ### Weighted Cauchy–Schwarz and deterministic minimax worst-case error -/

section WeightedCS

/-- Nonnegativity of `wᵀ Q⁻¹ w` when `Q` is positive semidefinite and `Q * QInv = 1`. -/
theorem quadForm_inv_nonneg {k : Type*} [Fintype k] [DecidableEq k] {Q QInv : Matrix k k ℝ}
    (hQ : Q.PosSemidef) (hQInv : Q * QInv = 1) (w : k → ℝ) : 0 ≤ w ⬝ᵥ (QInv *ᵥ w) := by
  have h := posSemidef_quad_nonneg hQ (QInv *ᵥ w)
  rwa [mulVec_mulVec, hQInv, one_mulVec, dotProduct_comm] at h

/-- **Matrix-weighted Cauchy–Schwarz inequality.** If `Q` is positive semidefinite and
`Q * QInv = 1`, then `(w ⬝ᵥ v)² ≤ (v ⬝ᵥ Q v) * (w ⬝ᵥ Q⁻¹ w)`. -/
theorem sq_dotProduct_le_mul_quadForm {k : Type*} [Fintype k] [DecidableEq k]
    {Q QInv : Matrix k k ℝ} (hQ : Q.PosSemidef) (hQInv : Q * QInv = 1) (v w : k → ℝ) :
    (w ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (Q *ᵥ v)) * (w ⬝ᵥ (QInv *ᵥ w)) :=
  quad_discriminant_le (quadForm_inv_nonneg hQ hQInv w) fun t ↦ by
    rw [← quad_shift_expand (isHermitian_iff_isSymm.mp hQ.isHermitian) hQInv v w t]
    exact posSemidef_quad_nonneg hQ _

/-- **Integral matrix-weighted Cauchy–Schwarz inequality.** On `[t₀, t₁]`, if `M τ` is positive
semidefinite with right inverse `MInv τ`, then `(∫ w ⬝ᵥ v)² ≤ (∫ v ⬝ᵥ M v) * (∫ w ⬝ᵥ MInv w)`. -/
theorem sq_integral_dotProduct_le_mul_integral_quadForm {k : Type*} [Fintype k]
    [DecidableEq k] {M MInv : ℝ → Matrix k k ℝ} {v w : ℝ → k → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ∀ τ ∈ Icc t₀ t₁, (M τ).PosSemidef) (hMInv : ∀ τ ∈ Icc t₀ t₁, M τ * MInv τ = 1)
    (hint_wv : IntervalIntegrable (fun τ ↦ w τ ⬝ᵥ v τ) volume t₀ t₁)
    (hint_vMv : IntervalIntegrable (fun τ ↦ v τ ⬝ᵥ (M τ *ᵥ v τ)) volume t₀ t₁)
    (hint_wMw : IntervalIntegrable (fun τ ↦ w τ ⬝ᵥ (MInv τ *ᵥ w τ)) volume t₀ t₁) :
    (∫ τ in t₀..t₁, w τ ⬝ᵥ v τ) ^ 2 ≤
      (∫ τ in t₀..t₁, v τ ⬝ᵥ (M τ *ᵥ v τ)) * (∫ τ in t₀..t₁, w τ ⬝ᵥ (MInv τ *ᵥ w τ)) := by
  refine quad_discriminant_le (intervalIntegral.integral_nonneg ht fun τ hτ ↦
    quadForm_inv_nonneg (hM τ hτ) (hMInv τ hτ) (w τ)) fun t ↦ ?_
  have hnonneg : 0 ≤ ∫ τ in t₀..t₁,
      (v τ ⬝ᵥ (M τ *ᵥ v τ) + 2 * t * (w τ ⬝ᵥ v τ) + t ^ 2 * (w τ ⬝ᵥ (MInv τ *ᵥ w τ))) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ by
      rw [← quad_shift_expand (isHermitian_iff_isSymm.mp (hM τ hτ).isHermitian)
        (hMInv τ hτ) (v τ) (w τ) t]
      exact posSemidef_quad_nonneg (hM τ hτ) _
  rwa [intervalIntegral.integral_add (hint_vMv.add (hint_wv.const_mul (2 * t)))
      (hint_wMw.const_mul (t ^ 2)),
    intervalIntegral.integral_add hint_vMv (hint_wv.const_mul (2 * t)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg

private lemma aligned_model_pairing_eq {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {Q₀Inv : Matrix p p ℝ} {QInv : ℝ → Matrix m m ℝ} {t₀ t₁ : ℝ} (G₀ : Matrix n p ℝ)
    (V : ℝ → Matrix n m ℝ) (z : ℝ → n → ℝ) (α : ℝ) :
    z t₀ ⬝ᵥ (G₀ *ᵥ (α • (Q₀Inv *ᵥ (G₀ᵀ *ᵥ z t₀)))) +
      ∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ (α • (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ)))) =
      α * (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
        ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) := by
  rw [quadForm_aligned_pairing Q₀Inv G₀ (z t₀) α, mul_add, ← intervalIntegral.integral_const_mul]
  exact congrArg (_ + ·) <| intervalIntegral.integral_congr fun τ _ ↦
    quadForm_aligned_pairing (QInv τ) (V τ) (z τ) α

/-- **Exact orthogonal bias-variance decomposition.** On any probability space `(Ω, μ)`, if `Z`
is zero-mean and square-integrable, then `∫ ω, (d - Z ω)² ∂μ = d² + ∫ ω, (Z ω)² ∂μ`. -/
theorem integral_sq_sub_eq_add_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (d : ℝ) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ) (hmean : ∫ ω, Z ω ∂μ = 0) :
    ∫ ω, (d - Z ω) ^ 2 ∂μ = d ^ 2 + ∫ ω, (Z ω) ^ 2 ∂μ := by
  have hexp : (fun ω ↦ (d - Z ω) ^ 2) = fun ω ↦ (d ^ 2 - 2 * d * Z ω) + (Z ω) ^ 2 :=
    funext fun _ ↦ by ring
  have hconst : Integrable (fun _ : Ω ↦ d ^ 2) μ := integrable_const (d ^ 2)
  have hlin : Integrable (fun ω ↦ 2 * d * Z ω) μ := hZ.const_mul (2 * d)
  rw [hexp, integral_add (show Integrable (fun ω ↦ d ^ 2 - 2 * d * Z ω) μ from hconst.sub hlin)
    hZ2, integral_sub hconst hlin, integral_const, probReal_univ, one_smul, integral_const_mul,
    hmean, mul_zero, sub_zero]

/-- Symmetric two-point Rademacher probability measure on `Bool`, assigning mass `1 / 2` to
`true` and `1 / 2` to `false`. -/
@[expose] noncomputable def rademacherMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem rademacherMeasure_def : rademacherMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl

/-- `PaperLib.Matrix.rademacherMeasure` is a probability measure on `Bool`. -/
@[expose] instance instIsProbabilityMeasureRademacherMeasure :
    IsProbabilityMeasure rademacherMeasure where
  measure_univ := by simp [rademacherMeasure_def, ENNReal.inv_two_add_inv_two]

@[simp, grind =] theorem rademacherMeasure_apply {S : Set Bool} (hS : MeasurableSet S) :
    rademacherMeasure S =
      (1 / 2 : ℝ≥0∞) * S.indicator 1 true + (1 / 2 : ℝ≥0∞) * S.indicator 1 false := by
  simp [rademacherMeasure_def, Measure.dirac_apply' _ hS]

/-- Integration against `PaperLib.Matrix.rademacherMeasure` on `Bool` averages `f true` and
`f false`. -/
theorem integral_rademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂rademacherMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [rademacherMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

private lemma aligned_model_energy_eq {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {Q₀ Q₀Inv : Matrix p p ℝ} {Q QInv : ℝ → Matrix m m ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (G₀ : Matrix n p ℝ) (V : ℝ → Matrix n m ℝ) (z : ℝ → n → ℝ) (α : ℝ)
    (hQ₀Inv : Q₀ * Q₀Inv = 1) (hQInv : ∀ τ ∈ Icc t₀ t₁, Q τ * QInv τ = 1) :
    (α • (Q₀Inv *ᵥ (G₀ᵀ *ᵥ z t₀))) ⬝ᵥ (Q₀ *ᵥ (α • (Q₀Inv *ᵥ (G₀ᵀ *ᵥ z t₀)))) +
      ∫ τ in t₀..t₁, (α • (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ))) ⬝ᵥ
        (Q τ *ᵥ (α • (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ)))) =
      α ^ 2 * (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
        ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) := by
  rw [quadForm_aligned_energy hQ₀Inv G₀ (z t₀) α, mul_add, ← intervalIntegral.integral_const_mul]
  exact congrArg (_ + ·) <| intervalIntegral.integral_congr fun τ hτ ↦
    quadForm_aligned_energy (hQInv τ (uIcc_of_le ht ▸ hτ)) (V τ) (z τ) α

private lemma aligned_noise_energy_eq {s : Type*} [Fintype s] [DecidableEq s]
    {RCov RInv : ℝ → Matrix s s ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (u : ℝ → s → ℝ) (γ : ℝ)
    (hRInvRCov : ∀ τ ∈ Icc t₀ t₁, RInv τ * RCov τ = 1) :
    ∫ τ in t₀..t₁, (γ • (RCov τ *ᵥ u τ)) ⬝ᵥ (RInv τ *ᵥ (γ • (RCov τ *ᵥ u τ))) =
      γ ^ 2 * ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun τ hτ ↦
    quadForm_self_energy (hRInvRCov τ (uIcc_of_le ht ▸ hτ)) (u τ) γ
end WeightedCS

section MinimaxGeneric
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]
variable [DecidableEq m] [DecidableEq s] [DecidableEq p]
variable {G₀ : Matrix n p ℝ} {Q₀ Q₀Inv : Matrix p p ℝ} {V : ℝ → Matrix n m ℝ}
variable {Q QInv : ℝ → Matrix m m ℝ} {RCov RInv : ℝ → Matrix s s ℝ}
variable {z : ℝ → n → ℝ} {u : ℝ → s → ℝ} {e₀ : p → ℝ} {e : ℝ → m → ℝ} {η : ℝ → s → ℝ}
variable {t₀ t₁ ρ : ℝ}
variable (ht : t₀ ≤ t₁) (hQ₀ : Q₀.PosSemidef) (hQ₀Inv : Q₀ * Q₀Inv = 1)
variable (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hQInv : ∀ τ ∈ Icc t₀ t₁, Q τ * QInv τ = 1)
include ht hQ₀ hQ₀Inv hQ hQInv

private lemma model_cost_nonneg (G₀ : Matrix n p ℝ) (V : ℝ → Matrix n m ℝ) (z : ℝ → n → ℝ) :
    0 ≤ z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
      ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) :=
  add_nonneg (quadForm_nonneg_of_conj hQ₀ hQ₀Inv G₀ (z t₀))
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦
      quadForm_nonneg_of_conj (hQ τ hτ) (hQInv τ hτ) (V τ) (z τ))

private lemma sq_model_pairing_le_mul_cost (G₀ : Matrix n p ℝ) (V : ℝ → Matrix n m ℝ)
    (z : ℝ → n → ℝ) (e₀ : p → ℝ) (e : ℝ → m → ℝ)
    (hint_zVe : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁)
    (hint_eQe : IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁)
    (hint_zVQ : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) volume t₀ t₁) :
    (z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + ∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) ^ 2 ≤
      (e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + ∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ)) *
        (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
          ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) := by
  have h1 : (z t₀ ⬝ᵥ (G₀ *ᵥ e₀)) ^ 2 ≤
      (e₀ ⬝ᵥ (Q₀ *ᵥ e₀)) * (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀)) := by
    have hcs := sq_dotProduct_le_mul_quadForm hQ₀ hQ₀Inv e₀ (G₀ᵀ *ᵥ z t₀)
    rwa [transpose_mulVec_dotProduct, quadForm_conj_eq] at hcs
  have h2 : (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) ^ 2 ≤
      (∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ)) *
        (∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) := by
    have h_eq1 : (fun τ ↦ (V τ)ᵀ *ᵥ z τ ⬝ᵥ e τ) = fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ) :=
      funext fun τ ↦ transpose_mulVec_dotProduct (V τ) (z τ) (e τ)
    have h_eq2 : (fun τ ↦ (V τ)ᵀ *ᵥ z τ ⬝ᵥ (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ))) =
        fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) :=
      funext fun τ ↦ quadForm_conj_eq (V τ) (QInv τ) (z τ)
    have hcs := sq_integral_dotProduct_le_mul_integral_quadForm ht hQ hQInv
      (h_eq1.symm ▸ hint_zVe) hint_eQe (h_eq2.symm ▸ hint_zVQ)
    rwa [h_eq1, h_eq2] at hcs
  exact sq_add_le_mul_add (quadForm_nonneg_of_conj hQ₀ hQ₀Inv G₀ (z t₀))
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦
      quadForm_nonneg_of_conj (hQ τ hτ) (hQInv τ hτ) (V τ) (z τ))
    h1 h2 (posSemidef_quad_nonneg hQ₀ e₀)
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦ posSemidef_quad_nonneg (hQ τ hτ) (e τ))

variable (hRInvPSD : ∀ τ ∈ Icc t₀ t₁, (RInv τ).PosSemidef)
variable (hRInvRCov : ∀ τ ∈ Icc t₀ t₁, RInv τ * RCov τ = 1)
variable (hint_zVQ : IntervalIntegrable
  (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) volume t₀ t₁)
include hRInvPSD hRInvRCov hint_zVQ

/-- **Joint ellipsoidal Cauchy–Schwarz bound.** For any `(e₀, e, η)` in
`InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ`, the squared adjoint disturbance pairing is at most
`ρ * dualQuadraticCost (G₀ Q₀⁻¹ G₀ᵀ) V QInv RCov t₀ t₁ z u`. -/
theorem sq_joint_pairing_le_mul_dualQuadraticCost
    (hell : InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ e₀ e η)
    (hint_zVe : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁)
    (hint_uη : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ η τ) volume t₀ t₁)
    (hint_uRu : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁) :
    (z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) - ∫ τ in t₀..t₁, u τ ⬝ᵥ η τ) ^ 2 ≤
      ρ * dualQuadraticCost (G₀ * Q₀Inv * G₀ᵀ) V QInv RCov t₀ t₁ z u := by
  obtain ⟨_, hint_eQe, _, hint_ηRη, hell_le⟩ := hell
  have hm := sq_model_pairing_le_mul_cost ht hQ₀ hQ₀Inv hQ hQInv G₀ V z e₀ e
    hint_zVe hint_eQe hint_zVQ
  have hη : (-(∫ τ in t₀..t₁, u τ ⬝ᵥ η τ)) ^ 2 ≤
      (∫ τ in t₀..t₁, η τ ⬝ᵥ (RInv τ *ᵥ η τ)) * (∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ)) := by
    rw [neg_sq]
    exact sq_integral_dotProduct_le_mul_integral_quadForm ht hRInvPSD hRInvRCov
      hint_uη hint_ηRη hint_uRu
  have hc1 := model_cost_nonneg ht hQ₀ hQ₀Inv hQ hQInv G₀ V z
  have hc2 : 0 ≤ ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦
      quadForm_inv_nonneg (hRInvPSD τ hτ) (hRInvRCov τ hτ) (u τ)
  have hcomb := sq_add_le_mul_add hc1 hc2 hm hη
    (add_nonneg (posSemidef_quad_nonneg hQ₀ e₀)
      (intervalIntegral.integral_nonneg ht fun τ hτ ↦ posSemidef_quad_nonneg (hQ τ hτ) (e τ)))
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦ posSemidef_quad_nonneg (hRInvPSD τ hτ) (η τ))
  have hcost_eq : (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
      ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) +
      ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) =
      dualQuadraticCost (G₀ * Q₀Inv * G₀ᵀ) V QInv RCov t₀ t₁ z u := by
    rw [dualQuadraticCost_def, intervalIntegral.integral_add hint_zVQ hint_uRu]; ring
  rw [sub_eq_add_neg]; exact hcomb.trans (by
    rw [hcost_eq]; exact mul_le_mul_of_nonneg_right hell_le (hcost_eq ▸ add_nonneg hc1 hc2))

/-- **Exact deterministic attainment for any adjoint pair `(z, u)`.** For `ρ ≥ 0`, there exist
aligned disturbances `(e₀, e, η)` in `InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ` achieving exact equality
`(z(t₀) ⬝ᵥ (G₀ e₀) + ∫ z ⬝ᵥ (V e) - ∫ u ⬝ᵥ η)² = ρ * dualQuadraticCost (G₀ Q₀⁻¹ G₀ᵀ) V QInv RCov
t₀ t₁ z u`. -/
theorem sq_joint_pairing_attained (hρ : 0 ≤ ρ)
    (he_meas : AEStronglyMeasurable (fun τ ↦ QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ))
      (volume.restrict (uIoc t₀ t₁)))
    (hη_meas : AEStronglyMeasurable (fun τ ↦ RCov τ *ᵥ u τ) (volume.restrict (uIoc t₀ t₁)))
    (hint_uRu : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : ℝ → s → ℝ),
      InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ e₀ e η ∧
      IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁ ∧
      IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ η τ) volume t₀ t₁ ∧
      (z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) -
        ∫ τ in t₀..t₁, u τ ⬝ᵥ η τ) ^ 2 =
        ρ * dualQuadraticCost (G₀ * Q₀Inv * G₀ᵀ) V QInv RCov t₀ t₁ z u := by
  set J := dualQuadraticCost (G₀ * Q₀Inv * G₀ᵀ) V QInv RCov t₀ t₁ z u
  have hJ_split : J = (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
      ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) +
      ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) := by
    dsimp only [J]
    rw [dualQuadraticCost_def, intervalIntegral.integral_add hint_zVQ hint_uRu]; ring
  have hJ_nn : 0 ≤ J := hJ_split ▸ add_nonneg (model_cost_nonneg ht hQ₀ hQ₀Inv hQ hQInv G₀ V z)
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦
      quadForm_inv_nonneg (hRInvPSD τ hτ) (hRInvRCov τ hτ) (u τ))
  set α : ℝ := if J = 0 then 0 else Real.sqrt (ρ / J)
  have hIoc_sub : uIoc t₀ t₁ ⊆ Icc t₀ t₁ := uIoc_of_le ht ▸ Ioc_subset_Icc_self
  refine ⟨α • (Q₀Inv *ᵥ (G₀ᵀ *ᵥ z t₀)), fun τ ↦ α • (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ)),
    fun τ ↦ (-α) • (RCov τ *ᵥ u τ),
    ⟨he_meas.const_smul α,
      (hint_zVQ.const_mul (α ^ 2)).congr fun τ hτ ↦
        (quadForm_aligned_energy (hQInv τ (hIoc_sub hτ)) (V τ) (z τ) α).symm,
      hη_meas.const_smul (-α),
      (hint_uRu.const_mul ((-α) ^ 2)).congr fun τ hτ ↦
        (quadForm_self_energy (hRInvRCov τ (hIoc_sub hτ)) (u τ) (-α)).symm, ?_⟩,
    (hint_zVQ.const_mul α).congr fun τ _ ↦ (quadForm_aligned_pairing (QInv τ) (V τ) (z τ) α).symm,
    (hint_uRu.const_mul (-α)).congr fun τ _ ↦ by simp only [dotProduct_smul, smul_eq_mul], ?_⟩
  · rw [aligned_model_energy_eq ht G₀ V z α hQ₀Inv hQInv,
      aligned_noise_energy_eq ht u (-α) hRInvRCov, neg_sq, ← mul_add, ← hJ_split,
      scale_sq_mul hρ hJ_nn]
    split_ifs <;> [exact hρ; exact le_rfl]
  · rw [aligned_model_pairing_eq G₀ V z α]
    have hp2 : (∫ τ in t₀..t₁, u τ ⬝ᵥ ((-α) • (RCov τ *ᵥ u τ))) =
        -α * ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [dotProduct_smul, smul_eq_mul]
    rw [hp2, neg_mul, sub_neg_eq_add, ← mul_add, ← hJ_split, scale_mul_sq hρ hJ_nn]

/-- **Decoupled probabilistic minimax MSE bound.** On any probability space `(Ω, μ)`, if `(e₀, e)`
lies in `InModelEllipsoid Q₀ Q t₀ t₁ γ₁` and the zero-mean observation noise `η` satisfies
`∫ ω, (∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) ∂μ ≤ γ₂`, then the MSE is bounded by the
`γ₁`-weighted model cost plus the `γ₂`-weighted observation cost. -/
theorem stochastic_minimax_mse_decoupled_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Ω → ℝ → s → ℝ} {γ₁ γ₂ : ℝ}
    (hmodel : InModelEllipsoid Q₀ Q t₀ t₁ γ₁ e₀ e)
    (hnoise_energy : ∫ ω, (∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) ∂μ ≤ γ₂)
    (hmean : ∫ ω, (∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ∂μ = 0)
    (hint_zVe : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁)
    (hint_uRu : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁)
    (hint_uη : ∀ ω, IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ η ω τ) volume t₀ t₁)
    (hint_ηRη : ∀ ω, IntervalIntegrable (fun τ ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) volume t₀ t₁)
    (hZ_int : Integrable (fun ω ↦ ∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) μ)
    (hZ2_int : Integrable (fun ω ↦ (∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ^ 2) μ)
    (hE_int : Integrable (fun ω ↦ ∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) μ) :
    ∫ ω, (z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) -
        ∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ^ 2 ∂μ ≤
      γ₁ * (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
        ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) +
      γ₂ * ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) := by
  obtain ⟨_, hint_eQe, hmodel_le⟩ := hmodel
  rw [integral_sq_sub_eq_add_of_integral_eq_zero _ hZ_int hZ2_int hmean]
  have hd_bound := (sq_model_pairing_le_mul_cost ht hQ₀ hQ₀Inv hQ hQInv G₀ V z e₀ e
    hint_zVe hint_eQe hint_zVQ).trans
    (mul_le_mul_of_nonneg_right hmodel_le (model_cost_nonneg ht hQ₀ hQ₀Inv hQ hQInv G₀ V z))
  have hZ_bound : ∫ ω, (∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ^ 2 ∂μ ≤
      γ₂ * ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) :=
    (integral_mono hZ2_int (hE_int.mul_const _) fun ω ↦
        sq_integral_dotProduct_le_mul_integral_quadForm ht hRInvPSD hRInvRCov
          (hint_uη ω) (hint_ηRη ω) hint_uRu).trans
      ((integral_mul_const _ _).le.trans (mul_le_mul_of_nonneg_right hnoise_energy
        (intervalIntegral.integral_nonneg ht fun τ hτ ↦
          quadForm_inv_nonneg (hRInvPSD τ hτ) (hRInvRCov τ hτ) (u τ))))
  exact add_le_add hd_bound hZ_bound

/-- **Probabilistic minimax MSE bound.** On any probability space `(Ω, μ)`, if `(e₀, e)` lies in
`InModelEllipsoid Q₀ Q t₀ t₁ ρ` and the zero-mean observation noise `η` satisfies
`∫ ω, (∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) ∂μ ≤ ρ`, then the MSE is bounded by
`ρ * dualQuadraticCost (G₀ Q₀⁻¹ G₀ᵀ) V QInv RCov t₀ t₁ z u`. -/
theorem stochastic_minimax_mse_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Ω → ℝ → s → ℝ}
    (hmodel : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e)
    (hnoise_energy : ∫ ω, (∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) ∂μ ≤ ρ)
    (hmean : ∫ ω, (∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ∂μ = 0)
    (hint_zVe : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁)
    (hint_uRu : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁)
    (hint_uη : ∀ ω, IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ η ω τ) volume t₀ t₁)
    (hint_ηRη : ∀ ω, IntervalIntegrable (fun τ ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) volume t₀ t₁)
    (hZ_int : Integrable (fun ω ↦ ∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) μ)
    (hZ2_int : Integrable (fun ω ↦ (∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ^ 2) μ)
    (hE_int : Integrable (fun ω ↦ ∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) μ) :
    ∫ ω, (z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) -
        ∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ^ 2 ∂μ ≤
      ρ * dualQuadraticCost (G₀ * Q₀Inv * G₀ᵀ) V QInv RCov t₀ t₁ z u := by
  refine (stochastic_minimax_mse_decoupled_le ht hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov hint_zVQ
    hmodel hnoise_energy hmean hint_zVe hint_uRu hint_uη hint_ηRη hZ_int hZ2_int hE_int).trans_eq ?_
  rw [dualQuadraticCost_def, intervalIntegral.integral_add hint_zVQ hint_uRu]; ring

/-- **Exact decoupled probabilistic attainment for any adjoint control `u`.** For `γ₁ ≥ 0` and
`γ₂ ≥ 0`, under `PaperLib.Matrix.rademacherMeasure`, there exist `(e₀*, e*)` in
`InModelEllipsoid Q₀ Q t₀ t₁ γ₁` and zero-mean symmetric `±1` observation noise `η` with expected
weighted energy `≤ γ₂` achieving exact equality in
`PaperLib.Matrix.stochastic_minimax_mse_decoupled_le`. -/
theorem stochastic_minimax_mse_decoupled_attained {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (he_meas : AEStronglyMeasurable (fun τ ↦ QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ))
      (volume.restrict (uIoc t₀ t₁)))
    (hint_uRu : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : Bool → ℝ → s → ℝ),
      (∀ τ, ∫ b, η b τ ∂rademacherMeasure = 0) ∧ InModelEllipsoid Q₀ Q t₀ t₁ γ₁ e₀ e ∧
      (∀ b, IntervalIntegrable (fun τ ↦ η b τ ⬝ᵥ (RInv τ *ᵥ η b τ)) volume t₀ t₁) ∧
      ∫ b, (∫ τ in t₀..t₁, η b τ ⬝ᵥ (RInv τ *ᵥ η b τ)) ∂rademacherMeasure ≤ γ₂ ∧
      ∫ b, (z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) -
          ∫ τ in t₀..t₁, u τ ⬝ᵥ η b τ) ^ 2 ∂rademacherMeasure =
        γ₁ * (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
          ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) +
        γ₂ * ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ) := by
  set M := z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
    ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)
  set N := ∫ τ in t₀..t₁, u τ ⬝ᵥ (RCov τ *ᵥ u τ)
  have hM_nn : 0 ≤ M := model_cost_nonneg ht hQ₀ hQ₀Inv hQ hQInv G₀ V z
  have hN_nn : 0 ≤ N := intervalIntegral.integral_nonneg ht fun τ hτ ↦
    quadForm_inv_nonneg (hRInvPSD τ hτ) (hRInvRCov τ hτ) (u τ)
  set α : ℝ := if M = 0 then 0 else Real.sqrt (γ₁ / M)
  set β : ℝ := if N = 0 then 0 else Real.sqrt (γ₂ / N)
  set η : Bool → ℝ → s → ℝ := fun b τ ↦ ((if b then (1 : ℝ) else -1) * β) • (RCov τ *ᵥ u τ)
  have hIoc_sub : uIoc t₀ t₁ ⊆ Icc t₀ t₁ := uIoc_of_le ht ▸ Ioc_subset_Icc_self
  have hnoise_pt (b : Bool) : ∫ τ in t₀..t₁, η b τ ⬝ᵥ (RInv τ *ᵥ η b τ) = β ^ 2 * N := by
    have hsign_sq : ((if b then (1 : ℝ) else -1) * β) ^ 2 = β ^ 2 := by cases b <;> simp
    rw [aligned_noise_energy_eq ht u ((if b then (1 : ℝ) else -1) * β) hRInvRCov, hsign_sq]
  have huη_val (b : Bool) : ∫ τ in t₀..t₁, u τ ⬝ᵥ η b τ = ((if b then (1 : ℝ) else -1) * β) * N :=
    by rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun τ _ ↦
      by simp only [η, dotProduct_smul, smul_eq_mul]
  refine ⟨α • (Q₀Inv *ᵥ (G₀ᵀ *ᵥ z t₀)), fun τ ↦ α • (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ)), η,
    fun τ ↦ ?_, ?_, fun b ↦ ?_, ?_, ?_⟩
  · rw [integral_rademacherMeasure]
    simp only [η, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, neg_smul, smul_neg,
      add_neg_cancel]
  · refine ⟨he_meas.const_smul α, (hint_zVQ.const_mul (α ^ 2)).congr fun τ hτ ↦
      (quadForm_aligned_energy (hQInv τ (hIoc_sub hτ)) (V τ) (z τ) α).symm, ?_⟩
    rw [aligned_model_energy_eq ht G₀ V z α hQ₀Inv hQInv, scale_sq_mul hγ₁ hM_nn]
    split_ifs <;> [exact hγ₁; exact le_rfl]
  · exact (hint_uRu.const_mul (((if b then (1 : ℝ) else -1) * β) ^ 2)).congr fun τ hτ ↦
      (quadForm_self_energy (hRInvRCov τ (hIoc_sub hτ)) (u τ) ((if b then 1 else -1) * β)).symm
  · simp_rw [hnoise_pt]; rw [integral_rademacherMeasure]; simp only [smul_eq_mul]
    have havg : (1 / 2 : ℝ) * (β ^ 2 * N) + (1 / 2 : ℝ) * (β ^ 2 * N) = β ^ 2 * N := by ring
    rw [havg, scale_sq_mul hγ₂ hN_nn]; split_ifs <;> [exact hγ₂; exact le_rfl]
  · simp_rw [aligned_model_pairing_eq G₀ V z α, huη_val]; rw [integral_rademacherMeasure]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, sub_neg_eq_add, smul_eq_mul]
    linear_combination scale_mul_sq hγ₁ hM_nn + scale_mul_sq hγ₂ hN_nn

/-- **Exact probabilistic attainment for any adjoint control `u`.** Under
`PaperLib.Matrix.rademacherMeasure`, there exist `(e₀*, e*)` in `InModelEllipsoid Q₀ Q t₀ t₁ ρ` and
zero-mean symmetric `±1` observation noise `η` with expected weighted energy `≤ ρ` achieving
exact equality in `PaperLib.Matrix.stochastic_minimax_mse_le`. -/
theorem stochastic_minimax_mse_attained (hρ : 0 ≤ ρ)
    (he_meas : AEStronglyMeasurable (fun τ ↦ QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ))
      (volume.restrict (uIoc t₀ t₁)))
    (hint_uRu : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : Bool → ℝ → s → ℝ),
      (∀ τ, ∫ b, η b τ ∂rademacherMeasure = 0) ∧ InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ∧
      ∫ b, (∫ τ in t₀..t₁, η b τ ⬝ᵥ (RInv τ *ᵥ η b τ)) ∂rademacherMeasure ≤ ρ ∧
      ∫ b, (z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) -
          ∫ τ in t₀..t₁, u τ ⬝ᵥ η b τ) ^ 2 ∂rademacherMeasure =
        ρ * dualQuadraticCost (G₀ * Q₀Inv * G₀ᵀ) V QInv RCov t₀ t₁ z u := by
  obtain ⟨e₀, e, η, h0, hm, _, hn, heq⟩ := stochastic_minimax_mse_decoupled_attained ht hQ₀ hQ₀Inv
    hQ hQInv hRInvPSD hRInvRCov hint_zVQ hρ hρ he_meas hint_uRu
  refine ⟨e₀, e, η, h0, hm, hn, heq.trans ?_⟩
  rw [dualQuadraticCost_def, intervalIntegral.integral_add hint_zVQ hint_uRu]; ring

end MinimaxGeneric

/-! ### Nontrivial positive and negative witnesses on `Fin 2` and `Fin 1` -/

section Witnesses

/-- Nontrivial positive and negative witnesses for `PaperLib.Matrix.InModelEllipsoid` on `Fin 2`. -/
private theorem inModelEllipsoid_fin2_witnesses :
    (∃ (e₀ : Fin 2 → ℝ) (e : ℝ → Fin 2 → ℝ),
      InModelEllipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) 0 1 1 e₀ e) ∧
    (∃ (e₀ : Fin 2 → ℝ) (e : ℝ → Fin 2 → ℝ),
      ¬ InModelEllipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) 0 1 1 e₀ e) :=
  ⟨⟨fun _ ↦ (1 / 2 : ℝ), 0, ⟨aestronglyMeasurable_zero, by simp,
     by simp [dotProduct]; norm_num⟩⟩,
   ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun h ↦ by
     have hle := h.2.2; simp [dotProduct] at hle; norm_num at hle⟩⟩

/-- Nontrivial positive and negative witnesses for `PaperLib.Matrix.InJointEllipsoid` on `Fin 2`. -/
private theorem inJointEllipsoid_fin2_witnesses :
    (∃ (e₀ : Fin 2 → ℝ) (e : ℝ → Fin 2 → ℝ) (η : ℝ → Fin 2 → ℝ),
      InJointEllipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) 0 1 1 e₀ e η) ∧
    (∃ (e₀ : Fin 2 → ℝ) (e : ℝ → Fin 2 → ℝ) (η : ℝ → Fin 2 → ℝ),
      ¬ InJointEllipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) 0 1 1 e₀ e η) :=
  ⟨⟨fun _ ↦ (1 / 2 : ℝ), 0, 0, ⟨aestronglyMeasurable_zero, by simp,
     aestronglyMeasurable_zero, by simp, by simp [dotProduct]; norm_num⟩⟩,
   ⟨fun _ ↦ 1, 0, fun _ _ ↦ 1, fun h ↦ by
     have hle := h.2.2.2.2; simp [dotProduct] at hle; norm_num at hle⟩⟩

/-- Sharpness counterexample at a degenerate singleton horizon `t₀ = t₁ = 0`: every control `u`
attains the minimal dual LQ cost `ℓᵀ P(0) ℓ` because the integral over `[0, 0]` vanishes, even when
`u ≠ optimalAdjointControl` on `Icc 0 0`. -/
theorem not_dualQuadraticCost_eq_min_eqOn_singleton :
    dualQuadraticCost 1 0 (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 1) 0 0
      (fun _ ↦ ![1]) (fun _ ↦ (0 : Fin 1 → ℝ)) =
      (![1] : Fin 1 → ℝ) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![1]) ∧
    ¬ EqOn (fun _ : ℝ ↦ (0 : Fin 1 → ℝ))
      (fun _ ↦ optimalAdjointControl (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 ![1]) (Icc 0 0) :=
  ⟨by rw [dualQuadraticCost_def, intervalIntegral.integral_same, add_zero],
   fun h ↦ by
     have h0 := congrFun (h ⟨le_rfl, le_rfl⟩) 0
     simp [mulVec, dotProduct] at h0⟩

end Witnesses

end PaperLib.Matrix
