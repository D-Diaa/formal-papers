module

public import PaperLib.Optimization.Minimax.Filter.LinearODE
public import PaperLib.Optimization.Minimax.Filter.RiccatiFlow

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Loop Optimal Minimax Filtering on Inhomogeneous Linear Systems

Optimal continuous-time deterministic and probabilistic minimax state estimation on inhomogeneous
linear state and filter ODEs over compact intervals `[t₀, t₁]`:

- Guarded stochastic observation-noise ellipsoid (`PaperLib.Matrix.InStochasticNoiseEllipsoid`) with
  joint product measurability, samplewise and pointwise integrability, zero mean, and
  time-integrated expected `R⁻¹`-energy bound `∫_{t₀}^{t₁} E[ηᵀ R⁻¹ η] dτ ≤ ρ`, plus Tonelli swap
  and budget monotonicity helpers.
- Direct inhomogeneous estimation error–adjoint pairing
  (`PaperLib.Matrix.estimation_error_eq_adjoint_pairing_inhomog`) cancelling `b(τ)` pointwise,
  together with internal homogeneous error decomposition
  (`PaperLib.Matrix.exists_inhomogeneous_filter_split`).
- Deterministic minimax worst-case bound (`PaperLib.Matrix.minimax_worst_case_error_le`) and
  trajectory-level attainment (`PaperLib.Matrix.minimax_worst_case_error_attained`) on inhomogeneous
  `(x, x̂)` trajectories, automatically deriving `P(τ)ᵀ = P(τ)` via
  `PaperLib.Matrix.isSymm_of_hasDerivAt_matrixRiccati`.
- Probabilistic minimax MSE bound (`PaperLib.Matrix.stochastic_minimax_mse_optimal_le`) over any
  probability space `(Ω, μ)` and trajectory-level Rademacher attainment
  (`PaperLib.Matrix.stochastic_minimax_mse_optimal_attained`).
- Canonical `PosDef`-weight formulations (`PaperLib.Matrix.minimax_worst_case_error_posDef_le`,
  `PaperLib.Matrix.minimax_worst_case_error_posDef_attained`,
  `PaperLib.Matrix.stochastic_minimax_mse_posDef_le`,
  `PaperLib.Matrix.stochastic_minimax_mse_posDef_attained`) parameterized directly by `Q₀⁻¹`,
  `(Q τ)⁻¹`, and `(R τ)⁻¹`.

## Main declarations

- `PaperLib.Matrix.InStochasticNoiseEllipsoid`,
  `PaperLib.Matrix.InStochasticNoiseEllipsoid.mono_budget`,
  `PaperLib.Matrix.InStochasticNoiseEllipsoid.expected_sample_energy`,
  `PaperLib.Matrix.InStochasticNoiseEllipsoid.integral_intervalIntegral_dotProduct_eq_zero`,
  `PaperLib.Matrix.integrable_rademacherMeasure`, `PaperLib.Matrix.InModelEllipsoid.mono_budget`,
  `PaperLib.Matrix.inModelEllipsoid_inv_smul_iff`: stochastic and model ellipsoid API.
- `PaperLib.Matrix.estimation_error_eq_adjoint_pairing_inhomog`,
  `PaperLib.Matrix.exists_inhomogeneous_filter_split`: direct inhomogeneous estimation error
  duality and nominal split.
- `PaperLib.Matrix.minimax_worst_case_error_le`,
  `PaperLib.Matrix.minimax_worst_case_error_attained`,
  `PaperLib.Matrix.stochastic_minimax_mse_optimal_le`,
  `PaperLib.Matrix.stochastic_minimax_mse_optimal_attained`: closed-loop deterministic and
  probabilistic minimax bounds and trajectory-level attainment.
- `PaperLib.Matrix.minimax_worst_case_error_posDef_le`,
  `PaperLib.Matrix.minimax_worst_case_error_posDef_attained`,
  `PaperLib.Matrix.stochastic_minimax_mse_posDef_le`,
  `PaperLib.Matrix.stochastic_minimax_mse_posDef_attained`: canonical `PosDef`-weight corollaries.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser, 2003, doi:10.1007/978-3-0348-8081-7.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
-/

public section

open MeasureTheory Set _root_.Matrix
open scoped Matrix

namespace PaperLib.Matrix

section PrivateHelpers
private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma isSymm_of_isSymm_mul_eq_one {k : Type*} [Fintype k] [DecidableEq k]
    {M MInv : Matrix k k ℝ} (hM : M.IsSymm) (hMul : M * MInv = 1) : MInv.IsSymm := by
  have h1 : MInvᵀ * M = 1 := by
    calc MInvᵀ * M = MInvᵀ * Mᵀ := by rw [hM.eq]
      _ = (M * MInv)ᵀ := (transpose_mul M MInv).symm
      _ = 1 := by rw [hMul, transpose_one]
  calc MInvᵀ = MInvᵀ * (M * MInv) := by rw [hMul, Matrix.mul_one]
    _ = (MInvᵀ * M) * MInv := (Matrix.mul_assoc _ _ _).symm
    _ = MInv := by rw [h1, Matrix.one_mul]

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

private lemma model_cost_nonneg {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {Q₀ Q₀Inv : Matrix p p ℝ} {Q QInv : ℝ → Matrix m m ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hQ₀ : Q₀.PosSemidef) (hQ₀Inv : Q₀ * Q₀Inv = 1)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hQInv : ∀ τ ∈ Icc t₀ t₁, Q τ * QInv τ = 1)
    (G₀ : Matrix n p ℝ) (V : ℝ → Matrix n m ℝ) (z : ℝ → n → ℝ) :
    0 ≤ z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
      ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) := by
  refine add_nonneg ?_ (intervalIntegral.integral_nonneg ht fun τ hτ ↦ ?_)
  · rw [← quadForm_conj_eq]; exact quadForm_inv_nonneg hQ₀ hQ₀Inv (G₀ᵀ *ᵥ z t₀)
  · rw [← quadForm_conj_eq]; exact quadForm_inv_nonneg (hQ τ hτ) (hQInv τ hτ) ((V τ)ᵀ *ᵥ z τ)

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

private lemma continuousOn_matrix_of_hasDerivAt {a b : Type*} [Finite a] [Finite b]
    {M dM : ℝ → Matrix a b ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt M (dM τ) τ) : ContinuousOn M (Icc t₀ t₁) := by
  have _ := Fintype.ofFinite a; have _ := Fintype.ofFinite b
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j τ hτ ↦ ?_
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hM τ (uIcc_of_le ht ▸ hτ)) i)
    j).continuousAt.continuousWithinAt

private lemma aestronglyMeasurable_uIoc_of_continuousOn {k : Type*} [Finite k] {f : ℝ → k → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hf : ContinuousOn f (Icc t₀ t₁)) :
    AEStronglyMeasurable f (volume.restrict (uIoc t₀ t₁)) := by
  have _ := Fintype.ofFinite k
  exact (hf.mono (uIoc_of_le ht ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
    (uIoc_of_le ht ▸ measurableSet_Ioc)

private lemma integrable_intervalIntegral_of_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {f : ℝ → Ω → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hprod : Integrable (Function.uncurry f) ((volume.restrict (uIoc t₀ t₁)).prod μ)) :
    Integrable (fun ω ↦ ∫ τ in t₀..t₁, f τ ω) μ := by
  have hEq : (fun ω ↦ ∫ τ in t₀..t₁, f τ ω) =
      fun ω ↦ ∫ τ, f τ ω ∂(volume.restrict (uIoc t₀ t₁)) := by
    ext ω; rw [intervalIntegral.integral_of_le ht, uIoc_of_le ht]
  exact hEq ▸ hprod.integral_prod_right

private lemma intervalIntegrable_dotProduct_of_continuousOn {k : Type*} [Fintype k]
    {f g : ℝ → k → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hf : ContinuousOn f (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁)) :
    IntervalIntegrable (fun τ ↦ f τ ⬝ᵥ g τ) volume t₀ t₁ :=
  (uIcc_of_le ht ▸ continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hf).mul
      ((continuous_apply i).comp_continuousOn hg)).intervalIntegrable

private lemma exists_inhomogeneous_state_traj {n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {b : ℝ → n → ℝ} {e : ℝ → m → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : ContinuousOn A (Icc t₀ t₁))
    (hV : ContinuousOn V (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    (he : ContinuousOn e (Icc t₀ t₁)) (x_init : n → ℝ) :
    ∃ x : ℝ → n → ℝ, Continuous x ∧ x t₀ = x_init ∧
      ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ := by
  obtain ⟨x, hx_cont, hx0, hx_deriv⟩ := exists_hasDerivAt_linearODE_init ht hA
    (hb.add (continuousOn_matrix_mulVec hV he)) x_init
  exact ⟨x, hx_cont, hx0, fun τ hτ ↦ by simpa only [Pi.add_apply, add_assoc] using hx_deriv τ hτ⟩

private lemma exists_minimaxFilter_traj {n s : Type*} [Fintype n] [Fintype s]
    {A P : ℝ → Matrix n n ℝ} {H : ℝ → Matrix s n ℝ} {RInv : ℝ → Matrix s s ℝ}
    {b x : ℝ → n → ℝ} {η : ℝ → s → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hP : ContinuousOn P (Icc t₀ t₁))
    (hH : ContinuousOn H (Icc t₀ t₁)) (hRInv : ContinuousOn RInv (Icc t₀ t₁))
    (hb : ContinuousOn b (Icc t₀ t₁)) (hx : ContinuousOn x (Icc t₀ t₁))
    (hη : ContinuousOn η (Icc t₀ t₁)) (x₀ : n → ℝ) :
    ∃ xHat : ℝ → n → ℝ, xHat t₀ = x₀ ∧ ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHat
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (H τ *ᵥ x τ + η τ) (xHat τ)) τ := by
  have hK := continuousOn_matrix_mul
    (continuousOn_matrix_mul hP (continuousOn_matrix_transpose hH)) hRInv
  have hf := hb.add (continuousOn_matrix_mulVec hK ((continuousOn_matrix_mulVec hH hx).add hη))
  obtain ⟨xHat, _, hxHat0, hxHat_deriv⟩ := exists_hasDerivAt_linearODE_init ht
    (hA.sub (continuousOn_matrix_mul hK hH)) hf x₀
  refine ⟨xHat, hxHat0, fun τ hτ ↦ ?_⟩
  have heq : (A τ - P τ * (H τ)ᵀ * RInv τ * H τ) *ᵥ xHat τ +
      (b τ + (P τ * (H τ)ᵀ * RInv τ) *ᵥ (H τ *ᵥ x τ + η τ)) =
      minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (H τ *ᵥ x τ + η τ) (xHat τ) := by
    simp only [minimaxFilterRHS_def, sub_mulVec, mulVec_sub, mulVec_mulVec]; abel
  exact heq ▸ hxHat_deriv τ hτ

end PrivateHelpers

/-! ### 1. Guarded stochastic observation-noise ellipsoid and ellipsoid scaling -/

section StochasticEllipsoid

/-- Every function `Bool → E` into a normed group is integrable against
`PaperLib.Matrix.rademacherMeasure`. -/
theorem integrable_rademacherMeasure {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    Integrable f rademacherMeasure :=
  rademacherMeasure_def ▸ ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- **Guarded stochastic observation-noise ellipsoid.** Zero-mean random observation noise
`η : Ω → ℝ → s → ℝ` on `[t₀, t₁]` with weight `RInv : ℝ → Matrix s s ℝ` and energy budget `ρ`,
guarded by joint product measurability on `(uIoc t₀ t₁) × Ω`, samplewise measurability and
`RInv`-quadratic `IntervalIntegrable`, pointwise `μ`-integrability and zero mean on `Icc t₀ t₁`,
pointwise `μ`-integrability and `IntervalIntegrable` of `τ ↦ ∫ ω, ηᵀ RInv η ∂μ`, and
`∫_{t₀}^{t₁} (∫ ω, η(ω, τ)ᵀ RInv(τ) η(ω, τ) ∂μ) dτ ≤ ρ`. -/
@[expose] def InStochasticNoiseEllipsoid {Ω s : Type*} [MeasurableSpace Ω] [Fintype s]
    (μ : Measure Ω) (RInv : ℝ → Matrix s s ℝ) (t₀ t₁ ρ : ℝ) (η : Ω → ℝ → s → ℝ) : Prop :=
  AEStronglyMeasurable (fun p : ℝ × Ω ↦ η p.2 p.1) ((volume.restrict (uIoc t₀ t₁)).prod μ) ∧
    (∀ ω, AEStronglyMeasurable (η ω) (volume.restrict (uIoc t₀ t₁))) ∧
    (∀ ω, IntervalIntegrable (fun τ ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) volume t₀ t₁) ∧
    (∀ τ ∈ Icc t₀ t₁, Integrable (fun ω ↦ η ω τ) μ) ∧
    (∀ τ ∈ Icc t₀ t₁, ∫ ω, η ω τ ∂μ = 0) ∧
    (∀ τ ∈ Icc t₀ t₁, Integrable (fun ω ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) μ) ∧
    IntervalIntegrable (fun τ ↦ ∫ ω, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ) ∂μ) volume t₀ t₁ ∧
    ∫ τ in t₀..t₁, (∫ ω, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ) ∂μ) ≤ ρ

theorem inStochasticNoiseEllipsoid_def {Ω s : Type*} [MeasurableSpace Ω] [Fintype s]
    (μ : Measure Ω) (RInv : ℝ → Matrix s s ℝ) (t₀ t₁ ρ : ℝ) (η : Ω → ℝ → s → ℝ) :
    InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ η ↔
      AEStronglyMeasurable (fun p : ℝ × Ω ↦ η p.2 p.1) ((volume.restrict (uIoc t₀ t₁)).prod μ) ∧
      (∀ ω, AEStronglyMeasurable (η ω) (volume.restrict (uIoc t₀ t₁))) ∧
      (∀ ω, IntervalIntegrable (fun τ ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) volume t₀ t₁) ∧
      (∀ τ ∈ Icc t₀ t₁, Integrable (fun ω ↦ η ω τ) μ) ∧
      (∀ τ ∈ Icc t₀ t₁, ∫ ω, η ω τ ∂μ = 0) ∧
      (∀ τ ∈ Icc t₀ t₁, Integrable (fun ω ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) μ) ∧
      IntervalIntegrable (fun τ ↦ ∫ ω, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ) ∂μ) volume t₀ t₁ ∧
      ∫ τ in t₀..t₁, (∫ ω, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ) ∂μ) ≤ ρ := Iff.rfl

@[grind =] theorem inStochasticNoiseEllipsoid_iff {Ω s : Type*} [MeasurableSpace Ω]
    [Fintype s] (μ : Measure Ω) (RInv : ℝ → Matrix s s ℝ) (t₀ t₁ ρ : ℝ) (η : Ω → ℝ → s → ℝ) :
    InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ η ↔
      AEStronglyMeasurable (fun p : ℝ × Ω ↦ η p.2 p.1) ((volume.restrict (uIoc t₀ t₁)).prod μ) ∧
      (∀ ω, AEStronglyMeasurable (η ω) (volume.restrict (uIoc t₀ t₁))) ∧
      (∀ ω, IntervalIntegrable (fun τ ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) volume t₀ t₁) ∧
      (∀ τ ∈ Icc t₀ t₁, Integrable (fun ω ↦ η ω τ) μ) ∧
      (∀ τ ∈ Icc t₀ t₁, ∫ ω, η ω τ ∂μ = 0) ∧
      (∀ τ ∈ Icc t₀ t₁, Integrable (fun ω ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) μ) ∧
      IntervalIntegrable (fun τ ↦ ∫ ω, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ) ∂μ) volume t₀ t₁ ∧
      ∫ τ in t₀..t₁, (∫ ω, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ) ∂μ) ≤ ρ := Iff.rfl

/-- Budget monotonicity of `PaperLib.Matrix.InStochasticNoiseEllipsoid`. -/
theorem InStochasticNoiseEllipsoid.mono_budget {Ω s : Type*} [MeasurableSpace Ω] [Fintype s]
    {μ : Measure Ω} {RInv : ℝ → Matrix s s ℝ} {t₀ t₁ ρ₁ ρ₂ : ℝ} {η : Ω → ℝ → s → ℝ}
    (h : InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ₁ η) (hle : ρ₁ ≤ ρ₂) :
    InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ₂ η :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.trans hle⟩

/-- Budget monotonicity of `PaperLib.Matrix.InModelEllipsoid`. -/
theorem InModelEllipsoid.mono_budget {m p : Type*} [Fintype m] [Fintype p]
    {Q₀ : Matrix p p ℝ} {Q : ℝ → Matrix m m ℝ} {t₀ t₁ ρ₁ ρ₂ : ℝ} {e₀ : p → ℝ} {e : ℝ → m → ℝ}
    (h : InModelEllipsoid Q₀ Q t₀ t₁ ρ₁ e₀ e) (hle : ρ₁ ≤ ρ₂) :
    InModelEllipsoid Q₀ Q t₀ t₁ ρ₂ e₀ e :=
  ⟨h.1, h.2.1, h.2.2.trans hle⟩

/-- Rescaling `(Q₀, Q)` by `ρ⁻¹` (`ρ > 0`) identifies budget-`1` and budget-`ρ` model ellipsoids. -/
theorem inModelEllipsoid_inv_smul_iff {m p : Type*} [Fintype m] [Fintype p]
    {Q₀ : Matrix p p ℝ} {Q : ℝ → Matrix m m ℝ} {t₀ t₁ ρ : ℝ} (hρ : 0 < ρ)
    (e₀ : p → ℝ) (e : ℝ → m → ℝ) :
    InModelEllipsoid (ρ⁻¹ • Q₀) (fun τ ↦ ρ⁻¹ • Q τ) t₀ t₁ 1 e₀ e ↔
      InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e := by
  have hfn : (fun τ ↦ e τ ⬝ᵥ ((ρ⁻¹ • Q τ) *ᵥ e τ)) =
      fun τ ↦ ρ⁻¹ * (e τ ⬝ᵥ (Q τ *ᵥ e τ)) := by
    ext τ; simp [_root_.Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h0 : e₀ ⬝ᵥ ((ρ⁻¹ • Q₀) *ᵥ e₀) = ρ⁻¹ * (e₀ ⬝ᵥ (Q₀ *ᵥ e₀)) := by
    simp [_root_.Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor
  · rintro ⟨hmeas, hint, hle⟩
    have hint' : IntervalIntegrable (fun τ ↦ e τ ⬝ᵥ (Q τ *ᵥ e τ)) volume t₀ t₁ :=
      (hint.const_mul ρ).congr fun τ _ ↦ by
        simp [_root_.Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ hρ.ne']
    rw [h0, hfn, intervalIntegral.integral_const_mul, ← mul_add] at hle
    exact ⟨hmeas, hint', by
      have hm := mul_le_mul_of_nonneg_left hle hρ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, mul_one] at hm⟩
  · rintro ⟨hmeas, hint, hle⟩
    refine ⟨hmeas, hfn ▸ hint.const_mul ρ⁻¹, ?_⟩
    rw [h0, hfn, intervalIntegral.integral_const_mul, ← mul_add]
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ.le)
    rwa [inv_mul_cancel₀ hρ.ne'] at hm

/-- **Tonelli swap for `PaperLib.Matrix.InStochasticNoiseEllipsoid`.** When `t₀ ≤ t₁`, `RInv` is
continuous and positive semidefinite on `Icc t₀ t₁`, and `μ` is `SFinite` (in particular any
probability measure), `InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ η` yields `μ`-integrability of the
samplewise energy `ω ↦ ∫_{t₀}^{t₁} η(ω, τ)ᵀ RInv(τ) η(ω, τ) dτ` and the swapped expectation bound
`∫ ω, (∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) ∂μ ≤ ρ`. -/
theorem InStochasticNoiseEllipsoid.expected_sample_energy {Ω s : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] [Fintype s] {RInv : ℝ → Matrix s s ℝ} {t₀ t₁ ρ : ℝ}
    {η : Ω → ℝ → s → ℝ} (ht : t₀ ≤ t₁) (hRInv_cont : ContinuousOn RInv (Icc t₀ t₁))
    (hRInvPSD : ∀ τ ∈ Icc t₀ t₁, (RInv τ).PosSemidef)
    (h : InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ η) :
    Integrable (fun ω ↦ ∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) μ ∧
      ∫ ω, (∫ τ in t₀..t₁, η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)) ∂μ ≤ ρ := by
  set ν := volume.restrict (uIoc t₀ t₁)
  let f : ℝ → Ω → ℝ := fun τ ω ↦ η ω τ ⬝ᵥ (RInv τ *ᵥ η ω τ)
  have hIoc_sub : uIoc t₀ t₁ ⊆ Icc t₀ t₁ := uIoc_of_le ht ▸ Ioc_subset_Icc_self
  have hmeas_Ioc : MeasurableSet (uIoc t₀ t₁) := uIoc_of_le ht ▸ measurableSet_Ioc
  have hRInv_entry_meas : ∀ i j : s,
      AEStronglyMeasurable (fun p : ℝ × Ω ↦ RInv p.1 i j) (ν.prod μ) := fun i j ↦
    (((continuous_matrix_entry i j).comp_continuousOn
      (hRInv_cont.mono hIoc_sub)).aestronglyMeasurable hmeas_Ioc).comp_fst
  have hquad_meas : AEStronglyMeasurable (Function.uncurry f) (ν.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable h.1).mul
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hRInv_entry_meas i j).mul ((continuous_apply j).comp_aestronglyMeasurable h.1))
  have hprod : Integrable (Function.uncurry f) (ν.prod μ) := by
    rw [integrable_prod_iff hquad_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hmeas_Ioc] with τ hτ
      exact h.2.2.2.2.2.1 τ (hIoc_sub hτ)
    · refine (intervalIntegrable_iff.mp h.2.2.2.2.2.2.1).congr ?_
      filter_upwards [ae_restrict_mem hmeas_Ioc] with τ hτ
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ f τ ω := by
        simpa only [f, star_trivial] using
          (hRInvPSD τ (hIoc_sub hτ)).dotProduct_mulVec_nonneg (η ω τ)
      exact (Real.norm_of_nonneg hnn).symm
  refine ⟨integrable_intervalIntegral_of_prod ht hprod, ?_⟩
  rw [← intervalIntegral_integral_swap hprod]
  exact h.2.2.2.2.2.2.2

/-- **Fubini zero-mean identity for `PaperLib.Matrix.InStochasticNoiseEllipsoid`.** Under continuous
`RInv`, `RCov`, and `u` on `Icc t₀ t₁` (`t₀ ≤ t₁`) with `(RInv τ).PosSemidef` and
`RInv τ * RCov τ = 1`, any `η` in `InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ` has zero-mean
time-integrated pairing `∫ ω, (∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ∂μ = 0`. -/
theorem InStochasticNoiseEllipsoid.integral_intervalIntegral_dotProduct_eq_zero {Ω s : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype s] [DecidableEq s]
    {RInv RCov : ℝ → Matrix s s ℝ} {u : ℝ → s → ℝ} {η : Ω → ℝ → s → ℝ} {t₀ t₁ ρ : ℝ}
    (ht : t₀ ≤ t₁) (hRInvPSD : ∀ τ ∈ Icc t₀ t₁, (RInv τ).PosSemidef)
    (hRInvRCov : ∀ τ ∈ Icc t₀ t₁, RInv τ * RCov τ = 1)
    (hRInv_cont : ContinuousOn RInv (Icc t₀ t₁)) (hRCov_cont : ContinuousOn RCov (Icc t₀ t₁))
    (hu_cont : ContinuousOn u (Icc t₀ t₁)) (h : InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ η) :
    ∫ ω, (∫ τ in t₀..t₁, u τ ⬝ᵥ η ω τ) ∂μ = 0 := by
  obtain ⟨hE_int, _⟩ := h.expected_sample_energy ht hRInv_cont hRInvPSD
  have hprod := integrable_prod_dotProduct_of_quadForm ht hRInvPSD hRInvRCov hRInv_cont hRCov_cont
    hu_cont h.1 h.2.2.1 hE_int
  rw [← intervalIntegral_integral_swap hprod, intervalIntegral.integral_of_le ht]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc t₀ t₁ := Ioc_subset_Icc_self hτ
  let proj (i : s) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : s ↦ ℝ) i
  have hproj_int (i : s) : Integrable (fun ω ↦ u τ i * η ω τ i) μ :=
    ((proj i).integrable_comp (h.2.2.2.1 τ hτ')).const_mul (u τ i)
  simp only [dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hproj_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hproj : ∫ ω, η ω τ i ∂μ = (∫ ω, η ω τ ∂μ) i := (proj i).integral_comp_comm (h.2.2.2.1 τ hτ')
  rw [integral_const_mul, hproj, h.2.2.2.2.1 τ hτ', Pi.zero_apply, mul_zero]

end StochasticEllipsoid

/-! ### 2. Inhomogeneous duality -/

section InhomogeneousDuality
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]
variable {A P : ℝ → Matrix n n ℝ} {G₀ : Matrix n p ℝ} {V : ℝ → Matrix n m ℝ}
variable {H : ℝ → Matrix s n ℝ} {RInv : ℝ → Matrix s s ℝ}
variable {z x xHat : ℝ → n → ℝ} {e : ℝ → m → ℝ} {η : ℝ → s → ℝ}
variable {e₀ : p → ℝ} {ℓ : n → ℝ} {t₀ t₁ : ℝ}

/-- **Direct inhomogeneous estimation error–adjoint pairing.** Differentiating
`z(τ) ⬝ᵥ (x(τ) - x̂(τ))` along `x' = A x + b + V e` (`x(t₀) = x₀ + G₀ e₀`), `y = H x + η`, and
`x̂' = A x̂ + b + P Hᵀ R⁻¹ (y - H x̂)` (`x̂(t₀) = x₀`) cancels `b(τ)` pointwise, yielding
`ℓ ⬝ᵥ (x(t₁) - x̂(t₁)) = z(t₀) ⬝ᵥ (G₀ e₀) + ∫ z ⬝ᵥ (V e) - ∫ û ⬝ᵥ η` without pre-split
trajectories. -/
theorem estimation_error_eq_adjoint_pairing_inhomog {b : ℝ → n → ℝ} {y : ℝ → s → ℝ} {x₀ : n → ℝ}
    (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm) (hRsymm : ∀ τ ∈ uIcc t₀ t₁, (RInv τ).IsSymm)
    (hz : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z
      (adjointRHS (A τ) (H τ) (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ)) τ)
    (hz_end : z t₁ = ℓ)
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ)
    (hx_init : x t₀ = x₀ + G₀ *ᵥ e₀)
    (hy : ∀ τ ∈ uIcc t₀ t₁, y τ = H τ *ᵥ x τ + η τ)
    (hxHat : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHat
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (y τ) (xHat τ)) τ)
    (hxHat_init : xHat t₀ = x₀)
    (hint_zVe : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ (V τ *ᵥ e τ)) volume t₀ t₁)
    (hint_uη : IntervalIntegrable
      (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ η τ) volume t₀ t₁) :
    ℓ ⬝ᵥ (x t₁ - xHat t₁) = z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) -
      ∫ τ in t₀..t₁, optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ η τ := by
  have hderiv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun t ↦ z t ⬝ᵥ (x t - xHat t))
      (z τ ⬝ᵥ (V τ *ᵥ e τ) - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ η τ) τ := by
    intro τ hτ
    have hGain (w : s → ℝ) : z τ ⬝ᵥ ((P τ * (H τ)ᵀ * RInv τ) *ᵥ w) =
        optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ w := by
      rw [← transpose_mulVec_dotProduct, optimalAdjointControl_def]
      simp only [transpose_mul, transpose_transpose, (hPsymm τ hτ).eq, (hRsymm τ hτ).eq,
        Matrix.mul_assoc]
    convert hasDerivAt_dotProduct (hz τ hτ) ((hx τ hτ).sub (hxHat τ hτ)) using 1
    simp only [adjointRHS_def, minimaxFilterRHS_def, hy τ hτ, Pi.sub_apply]
    have hobs : H τ *ᵥ x τ + η τ - H τ *ᵥ xHat τ = H τ *ᵥ (x τ - xHat τ) + η τ := by
      rw [mulVec_sub]; abel
    have hdiff : A τ *ᵥ x τ + b τ + V τ *ᵥ e τ -
        (A τ *ᵥ xHat τ + b τ +
          (P τ * (H τ)ᵀ * RInv τ) *ᵥ (H τ *ᵥ x τ + η τ - H τ *ᵥ xHat τ)) =
        A τ *ᵥ (x τ - xHat τ) + V τ *ᵥ e τ -
          (P τ * (H τ)ᵀ * RInv τ) *ᵥ (H τ *ᵥ (x τ - xHat τ) + η τ) := by
      rw [hobs, mulVec_sub (A τ) (x τ) (xHat τ)]; abel
    rw [hdiff, dotProduct_sub (z τ), dotProduct_add (z τ), add_dotProduct, neg_dotProduct,
      transpose_mulVec_dotProduct (A τ), transpose_mulVec_dotProduct (H τ),
      hGain (H τ *ᵥ (x τ - xHat τ) + η τ), dotProduct_add]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_zVe.sub hint_uη)
  rw [hz_end, hx_init, hxHat_init, add_sub_cancel_left,
    intervalIntegral.integral_sub hint_zVe hint_uη] at hftc
  linarith

/-- **Internal homogeneous error split for inhomogeneous linear filters.** Given continuous `A`
and `b` on `Icc t₀ t₁` with `t₀ ≤ t₁`, any solution pair `(x, x̂)` admits a deterministic nominal
trajectory `xBar` solving `xBar' = A xBar + b`, `xBar(t₀) = x₀`, so that `x - xBar` and `x̂ - xBar`
satisfy the homogeneous error equations. -/
theorem exists_inhomogeneous_filter_split {b : ℝ → n → ℝ} {y : ℝ → s → ℝ} (x₀ : n → ℝ)
    (ht : t₀ ≤ t₁) (hA : ContinuousOn A (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ)
    (hx_init : x t₀ = x₀ + G₀ *ᵥ e₀)
    (hy : ∀ τ ∈ uIcc t₀ t₁, y τ = H τ *ᵥ x τ + η τ)
    (hxHat : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHat
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (y τ) (xHat τ)) τ)
    (hxHat_init : xHat t₀ = x₀) :
    ∃ xBar : ℝ → n → ℝ, Continuous xBar ∧ xBar t₀ = x₀ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt xBar (A τ *ᵥ xBar τ + b τ) τ) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt (x - xBar) (A τ *ᵥ (x - xBar) τ + V τ *ᵥ e τ) τ) ∧
      (x - xBar) t₀ = G₀ *ᵥ e₀ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt (xHat - xBar)
        (minimaxFilterRHS (A τ) 0 (P τ) (H τ) (RInv τ) ((H τ *ᵥ (x - xBar) τ) + η τ)
          ((xHat - xBar) τ)) τ) ∧
      (xHat - xBar) t₀ = 0 := by
  obtain ⟨xBar, hxBar_cont, hxBar_init, hxBar_deriv⟩ :=
    exists_hasDerivAt_linearODE_init ht hA hb x₀
  refine ⟨xBar, hxBar_cont, hxBar_init, hxBar_deriv, fun τ hτ ↦ ?_, ?_, fun τ hτ ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply]
    convert (hx τ hτ).sub (hxBar_deriv τ hτ) using 1
    rw [mulVec_sub]; abel
  · simp [hx_init, hxBar_init]
  · simp only [Pi.sub_apply]
    convert (hxHat τ hτ).sub (hxBar_deriv τ hτ) using 1
    simp only [minimaxFilterRHS_def, add_zero, hy τ hτ]
    have hobs : H τ *ᵥ x τ + η τ - H τ *ᵥ xHat τ =
        H τ *ᵥ (x τ - xBar τ) + η τ - H τ *ᵥ (xHat τ - xBar τ) := by
      rw [mulVec_sub, mulVec_sub]; abel
    rw [hobs, mulVec_sub]; abel
  · simp [hxHat_init, hxBar_init]

end InhomogeneousDuality

/-! ### 3. Optimal deterministic and probabilistic minimax filtering -/

section OptimalAdjointData
variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
variable {A P : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {QInv : ℝ → Matrix m m ℝ}
variable {H : ℝ → Matrix s n ℝ} {RCov RInv : ℝ → Matrix s s ℝ} {ℓ : n → ℝ} {t₀ t₁ : ℝ}

private lemma optimalRiccati_internal_adjoint_data (ht : t₀ ≤ t₁)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hV_cont : ContinuousOn V (Icc t₀ t₁))
    (hQInv_cont : ContinuousOn QInv (Icc t₀ t₁)) (hH_cont : ContinuousOn H (Icc t₀ t₁))
    (hRInv_cont : ContinuousOn RInv (Icc t₀ t₁)) (hRCov_cont : ContinuousOn RCov (Icc t₀ t₁))
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ) :
    ∃ z : ℝ → n → ℝ, Continuous z ∧ z t₁ = ℓ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt z
        (adjointRHS (A τ) (H τ) (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ)) τ) ∧
      IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) volume t₀ t₁ ∧
      IntervalIntegrable (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ
        (RCov τ *ᵥ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) volume t₀ t₁ ∧
      ContinuousOn (fun τ ↦ (V τ)ᵀ *ᵥ z τ) (Icc t₀ t₁) ∧
      ContinuousOn (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (Icc t₀ t₁) := by
  obtain ⟨z, hz_cont, hz_end, hz_deriv⟩ :=
    exists_hasDerivAt_closedLoopAdjoint ht hA_cont hH_cont hRInv_cont hP ℓ
  have hz_Icc : ContinuousOn z (Icc t₀ t₁) := hz_cont.continuousOn
  have hVQz_cont := continuousOn_matrix_mul (continuousOn_matrix_mul hV_cont hQInv_cont)
    (continuousOn_matrix_transpose hV_cont)
  have hu_cont : ContinuousOn (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))
      (Icc t₀ t₁) :=
    continuousOn_matrix_mulVec (continuousOn_matrix_mul
      (continuousOn_matrix_mul hRInv_cont hH_cont)
      (continuousOn_matrix_of_hasDerivAt ht hP)) hz_Icc
  exact ⟨z, hz_cont, hz_end, hz_deriv,
    (uIcc_of_le ht ▸ continuousOn_quadForm hVQz_cont hz_Icc).intervalIntegrable,
    (uIcc_of_le ht ▸ continuousOn_quadForm hRCov_cont hu_cont).intervalIntegrable,
    continuousOn_matrix_mulVec (continuousOn_matrix_transpose hV_cont) hz_Icc, hu_cont⟩

end OptimalAdjointData

section OptimalDerivedSymm
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]
variable [DecidableEq m] [DecidableEq s] [DecidableEq p]
variable {G₀ : Matrix n p ℝ} {Q₀ Q₀Inv : Matrix p p ℝ} {V : ℝ → Matrix n m ℝ}
variable {Q QInv : ℝ → Matrix m m ℝ} {RCov RInv : ℝ → Matrix s s ℝ}
variable {A P : ℝ → Matrix n n ℝ} {H : ℝ → Matrix s n ℝ} {t₀ t₁ : ℝ}

private lemma optimalRiccati_derived_symm (ht : t₀ ≤ t₁)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hH_cont : ContinuousOn H (Icc t₀ t₁))
    (hRInv_cont : ContinuousOn RInv (Icc t₀ t₁))
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ)
    (hQ₀ : Q₀.PosSemidef) (hQ₀Inv : Q₀ * Q₀Inv = 1)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hQInv : ∀ τ ∈ Icc t₀ t₁, Q τ * QInv τ = 1)
    (hRInvPSD : ∀ τ ∈ Icc t₀ t₁, (RInv τ).PosSemidef)
    (hRInvRCov : ∀ τ ∈ Icc t₀ t₁, RInv τ * RCov τ = 1) (hP_init : P t₀ = G₀ * Q₀Inv * G₀ᵀ) :
    (∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm) ∧ (∀ τ ∈ uIcc t₀ t₁, (RInv τ).IsSymm) ∧
      (∀ τ ∈ uIcc t₀ t₁, (RCov τ).IsSymm) ∧ ∀ τ ∈ uIcc t₀ t₁, RCov τ * RInv τ = 1 := by
  have hQ₀Inv_symm : Q₀Inv.IsSymm :=
    isSymm_of_isSymm_mul_eq_one (isHermitian_iff_isSymm.mp hQ₀.isHermitian) hQ₀Inv
  have hQInv_symm : ∀ τ ∈ uIcc t₀ t₁, (QInv τ).IsSymm := fun τ hτ ↦
    isSymm_of_isSymm_mul_eq_one
      (isHermitian_iff_isSymm.mp (hQ τ (uIcc_of_le ht ▸ hτ)).isHermitian)
      (hQInv τ (uIcc_of_le ht ▸ hτ))
  have hRsymm : ∀ τ ∈ uIcc t₀ t₁, (RInv τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hRInvPSD τ (uIcc_of_le ht ▸ hτ)).isHermitian
  have hP0_symm : (P t₀).IsSymm := by
    rw [Matrix.IsSymm, hP_init]
    simp only [transpose_mul, transpose_transpose, hQ₀Inv_symm.eq, Matrix.mul_assoc]
  exact ⟨isSymm_of_hasDerivAt_matrixRiccati ht hA_cont hH_cont hRInv_cont hQInv_symm hRsymm
    hP0_symm hP, hRsymm,
    fun τ hτ ↦ isSymm_of_isSymm_mul_eq_one (hRsymm τ hτ) (hRInvRCov τ (uIcc_of_le ht ▸ hτ)),
    fun τ hτ ↦ mul_eq_one_comm.mp (hRInvRCov τ (uIcc_of_le ht ▸ hτ))⟩

end OptimalDerivedSymm

section OptimalTheorems
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]
variable [DecidableEq m] [DecidableEq s] [DecidableEq p]
variable {G₀ : Matrix n p ℝ} {Q₀ Q₀Inv : Matrix p p ℝ} {V : ℝ → Matrix n m ℝ}
variable {Q QInv : ℝ → Matrix m m ℝ} {RCov RInv : ℝ → Matrix s s ℝ}
variable {A P : ℝ → Matrix n n ℝ} {H : ℝ → Matrix s n ℝ}
variable {b : ℝ → n → ℝ} {y η : ℝ → s → ℝ} {x xHat : ℝ → n → ℝ}
variable {e₀ : p → ℝ} {e : ℝ → m → ℝ} {x₀ ℓ : n → ℝ} {t₀ t₁ ρ : ℝ}
variable (ht : t₀ ≤ t₁)
variable (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hV_cont : ContinuousOn V (Icc t₀ t₁))
variable (hQInv_cont : ContinuousOn QInv (Icc t₀ t₁)) (hH_cont : ContinuousOn H (Icc t₀ t₁))
variable (hRInv_cont : ContinuousOn RInv (Icc t₀ t₁)) (hRCov_cont : ContinuousOn RCov (Icc t₀ t₁))
variable (hP : ∀ τ ∈ uIcc t₀ t₁,
  HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ)
variable (hQ₀ : Q₀.PosSemidef) (hQ₀Inv : Q₀ * Q₀Inv = 1)
variable (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hQInv : ∀ τ ∈ Icc t₀ t₁, Q τ * QInv τ = 1)
variable (hRInvPSD : ∀ τ ∈ Icc t₀ t₁, (RInv τ).PosSemidef)
variable (hRInvRCov : ∀ τ ∈ Icc t₀ t₁, RInv τ * RCov τ = 1)
variable (hP_init : P t₀ = G₀ * Q₀Inv * G₀ᵀ)
include ht hA_cont hV_cont hQInv_cont hH_cont hRInv_cont hRCov_cont hP
  hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov hP_init

private lemma optimalRiccati_setup (ℓ : n → ℝ) :
    (∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm) ∧ (∀ τ ∈ uIcc t₀ t₁, (RInv τ).IsSymm) ∧
    ∃ z : ℝ → n → ℝ, Continuous z ∧ z t₁ = ℓ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt z
        (adjointRHS (A τ) (H τ) (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ)) τ) ∧
      IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) volume t₀ t₁ ∧
      IntervalIntegrable (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ
        (RCov τ *ᵥ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) volume t₀ t₁ ∧
      ContinuousOn (fun τ ↦ (V τ)ᵀ *ᵥ z τ) (Icc t₀ t₁) ∧
      ContinuousOn (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (Icc t₀ t₁) ∧
      dualQuadraticCost (G₀ * Q₀Inv * G₀ᵀ) V QInv RCov t₀ t₁ z
        (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) = ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) := by
  obtain ⟨hPsymm, hRsymm, hRCovSymm, hRCovRInv⟩ := optimalRiccati_derived_symm ht hA_cont hH_cont
    hRInv_cont hP hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov hP_init
  obtain ⟨z, hz_cont, hz_end, hz_deriv, hint_zVQ, hint_uRu, hVtz_cont, hu_cont⟩ :=
    optimalRiccati_internal_adjoint_data (ℓ := ℓ) ht hA_cont hV_cont hQInv_cont hH_cont hRInv_cont
      hRCov_cont hP
  refine ⟨hPsymm, hRsymm, z, hz_cont, hz_end, hz_deriv, hint_zVQ, hint_uRu, hVtz_cont, hu_cont, ?_⟩
  rw [← hP_init]
  exact dualQuadraticCost_optimal_eq hPsymm hRCovRInv hP hRCovSymm hz_deriv hz_end
    (hint_zVQ.add hint_uRu)

/-- **Deterministic minimax worst-case estimation error bound (inhomogeneous ODE formulation).**
If `x' = A x + b + V e` (`x(t₀) = x₀ + G₀ e₀`), `y = H x + η`, and
`x̂' = A x̂ + b + P Hᵀ R⁻¹ (y - H x̂)` (`x̂(t₀) = x₀`) for disturbances `(e₀, e, η)` in
`InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ`, then `(ℓ ⬝ᵥ (x(t₁) - x̂(t₁)))² ≤ ρ * (ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ))`. -/
theorem minimax_worst_case_error_le
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ)
    (hx_init : x t₀ = x₀ + G₀ *ᵥ e₀) (hy : ∀ τ ∈ uIcc t₀ t₁, y τ = H τ *ᵥ x τ + η τ)
    (hxHat : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHat
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (y τ) (xHat τ)) τ)
    (hxHat_init : xHat t₀ = x₀) (hell : InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ e₀ e η) :
    (ℓ ⬝ᵥ (x t₁ - xHat t₁)) ^ 2 ≤ ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) := by
  obtain ⟨hPsymm, hRsymm, z, _, hz_end, hz_deriv, hint_zVQ, hint_uRu, hVtz_cont, hu_cont, hopt⟩ :=
    optimalRiccati_setup ht hA_cont hV_cont hQInv_cont hH_cont hRInv_cont hRCov_cont hP
      hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov hP_init ℓ
  have ⟨he_meas, hint_eQe, hη_meas, hint_ηRη, _⟩ := hell
  have hint_zVe := (intervalIntegrable_dotProduct_of_quadForm ht hQ hQInv hQInv_cont hVtz_cont
    he_meas hint_eQe).congr fun τ _ ↦ transpose_mulVec_dotProduct (V τ) (z τ) (e τ)
  have hint_uη := intervalIntegrable_dotProduct_of_quadForm ht hRInvPSD hRInvRCov hRCov_cont
    hu_cont hη_meas hint_ηRη
  rw [estimation_error_eq_adjoint_pairing_inhomog hPsymm hRsymm hz_deriv hz_end hx hx_init hy
    hxHat hxHat_init hint_zVe hint_uη, ← hopt]
  exact sq_joint_pairing_le_mul_dualQuadraticCost (G₀ := G₀) ht hQ₀ hQ₀Inv hQ hQInv hRInvPSD
    hRInvRCov hint_zVQ hell hint_zVe hint_uη hint_uRu

/-- **Exact trajectory-level attainment of the deterministic minimax worst-case bound.**
For `ρ ≥ 0`, continuous `b` on `Icc t₀ t₁`, and any initial state `x₀`, there exist `(e₀, e, η)` in
`InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ` and trajectories `x`, `x̂` solving the inhomogeneous state,
observation, and minimax filter equations on `uIcc t₀ t₁` that attain
`(ℓ ⬝ᵥ (x(t₁) - x̂(t₁)))² = ρ * (ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ))`. -/
theorem minimax_worst_case_error_attained (hρ : 0 ≤ ρ)
    (hb_cont : ContinuousOn b (Icc t₀ t₁)) (x₀ : n → ℝ) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : ℝ → s → ℝ) (x xHat : ℝ → n → ℝ),
      InJointEllipsoid Q₀ Q RInv t₀ t₁ ρ e₀ e η ∧
      x t₀ = x₀ + G₀ *ᵥ e₀ ∧ xHat t₀ = x₀ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHat
        (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (H τ *ᵥ x τ + η τ) (xHat τ)) τ) ∧
      (ℓ ⬝ᵥ (x t₁ - xHat t₁)) ^ 2 = ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) := by
  obtain ⟨hPsymm, hRsymm, z, hz_cont, hz_end, hz_deriv, hint_zVQ, hint_uRu, hVtz_cont, hu_cont,
    hopt⟩ := optimalRiccati_setup ht hA_cont hV_cont hQInv_cont hH_cont hRInv_cont hRCov_cont hP
      hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov hP_init ℓ
  set uHat : ℝ → s → ℝ := fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)
  set J := ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)
  have hJ_split : J = (z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
      ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)) +
      ∫ τ in t₀..t₁, uHat τ ⬝ᵥ (RCov τ *ᵥ uHat τ) := by
    rw [← hopt, dualQuadraticCost_def, intervalIntegral.integral_add hint_zVQ hint_uRu]
    ring
  have hJ_nonneg : 0 ≤ J := hJ_split ▸ add_nonneg (model_cost_nonneg ht hQ₀ hQ₀Inv hQ hQInv G₀ V z)
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦
      quadForm_inv_nonneg (hRInvPSD τ hτ) (hRInvRCov τ hτ) (uHat τ))
  set α : ℝ := if J = 0 then 0 else Real.sqrt (ρ / J)
  set e₀ : p → ℝ := α • (Q₀Inv *ᵥ (G₀ᵀ *ᵥ z t₀))
  set e : ℝ → m → ℝ := fun τ ↦ α • (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ))
  set η : ℝ → s → ℝ := fun τ ↦ (-α) • (RCov τ *ᵥ uHat τ)
  have he_cont : ContinuousOn e (Icc t₀ t₁) :=
    (continuousOn_const (c := α)).smul (continuousOn_matrix_mulVec hQInv_cont hVtz_cont)
  have hη_cont : ContinuousOn η (Icc t₀ t₁) :=
    (continuousOn_const (c := -α)).smul (continuousOn_matrix_mulVec hRCov_cont hu_cont)
  obtain ⟨x, hx_cont, hx_init, hx_deriv'⟩ :=
    exists_inhomogeneous_state_traj ht hA_cont hV_cont hb_cont he_cont (x₀ + G₀ *ᵥ e₀)
  obtain ⟨xHat, hxHat_init, hxHat_deriv'⟩ := exists_minimaxFilter_traj ht hA_cont
    (continuousOn_matrix_of_hasDerivAt ht hP) hH_cont hRInv_cont hb_cont
    hx_cont.continuousOn hη_cont x₀
  have hint_zVe := intervalIntegrable_dotProduct_of_continuousOn ht hz_cont.continuousOn
    (continuousOn_matrix_mulVec hV_cont he_cont)
  have hint_uη := intervalIntegrable_dotProduct_of_continuousOn ht hu_cont hη_cont
  have hpair : ℓ ⬝ᵥ (x t₁ - xHat t₁) = z t₀ ⬝ᵥ (G₀ *ᵥ e₀) +
      (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) - ∫ τ in t₀..t₁, uHat τ ⬝ᵥ η τ :=
    estimation_error_eq_adjoint_pairing_inhomog hPsymm hRsymm hz_deriv hz_end hx_deriv'
      hx_init (fun _ _ ↦ rfl) hxHat_deriv' hxHat_init hint_zVe hint_uη
  have hQ_cont_quad := (hint_zVQ.const_mul (α ^ 2)).congr fun τ hτ ↦
    (quadForm_aligned_energy (hQInv τ (Ioc_subset_Icc_self (uIoc_of_le ht ▸ hτ)))
      (V τ) (z τ) α).symm
  have hR_cont_quad :=
    (uIcc_of_le ht ▸ continuousOn_quadForm hRInv_cont hη_cont).intervalIntegrable (μ := volume)
  refine ⟨e₀, e, η, x, xHat,
    ⟨aestronglyMeasurable_uIoc_of_continuousOn ht he_cont, hQ_cont_quad,
      aestronglyMeasurable_uIoc_of_continuousOn ht hη_cont, hR_cont_quad, ?_⟩,
    hx_init, hxHat_init, hx_deriv', hxHat_deriv', ?_⟩
  · rw [aligned_model_energy_eq ht G₀ V z α hQ₀Inv hQInv,
      aligned_noise_energy_eq ht uHat (-α) hRInvRCov, neg_sq, ← mul_add, ← hJ_split,
      scale_sq_mul hρ hJ_nonneg]
    split_ifs <;> [exact hρ; exact le_rfl]
  · rw [hpair, aligned_model_pairing_eq G₀ V z α]
    have hp2 : (∫ τ in t₀..t₁, uHat τ ⬝ᵥ η τ) =
        -α * ∫ τ in t₀..t₁, uHat τ ⬝ᵥ (RCov τ *ᵥ uHat τ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [η, dotProduct_smul, smul_eq_mul]
    rw [hp2, neg_mul, sub_neg_eq_add, ← mul_add, ← hJ_split, scale_mul_sq hρ hJ_nonneg]

/-- **Optimal probabilistic minimax MSE bound (inhomogeneous ODE formulation).**
Under `InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e`, `InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ η`, and
solutions `x` and `x̂ ω` to the inhomogeneous state and minimax filter equations on `uIcc t₀ t₁`,
the MSE `∫ ω, (ℓ ⬝ᵥ (x(t₁) - x̂(ω, t₁)))² ∂μ` is bounded by `ρ * (ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ))`. -/
theorem stochastic_minimax_mse_optimal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {e₀ : p → ℝ} {e : ℝ → m → ℝ}
    {η : Ω → ℝ → s → ℝ} {y : Ω → ℝ → s → ℝ} {xHat : Ω → ℝ → n → ℝ}
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ)
    (hx_init : x t₀ = x₀ + G₀ *ᵥ e₀)
    (hy : ∀ ω, ∀ τ ∈ uIcc t₀ t₁, y ω τ = H τ *ᵥ x τ + η ω τ)
    (hxHat : ∀ ω, ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (xHat ω)
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (y ω τ) (xHat ω τ)) τ)
    (hxHat_init : ∀ ω, xHat ω t₀ = x₀)
    (hmodel : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e)
    (hnoise : InStochasticNoiseEllipsoid μ RInv t₀ t₁ ρ η) :
    ∫ ω, (ℓ ⬝ᵥ (x t₁ - xHat ω t₁)) ^ 2 ∂μ ≤ ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) := by
  obtain ⟨hPsymm, hRsymm, z, _, hz_end, hz_deriv, hint_zVQ, hint_uRu, hVtz_cont, hu_cont, hopt⟩ :=
    optimalRiccati_setup ht hA_cont hV_cont hQInv_cont hH_cont hRInv_cont hRCov_cont hP
      hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov hP_init ℓ
  have ⟨he_meas, hint_eQe, _⟩ := hmodel
  obtain ⟨hE_int, hnoise_energy⟩ := hnoise.expected_sample_energy ht hRInv_cont hRInvPSD
  have ⟨hη_prod_meas, hη_sample_meas, hint_ηRη, _, _, _, _, _⟩ := hnoise
  set uHat : ℝ → s → ℝ := fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)
  have hint_zVe := (intervalIntegrable_dotProduct_of_quadForm ht hQ hQInv hQInv_cont hVtz_cont
    he_meas hint_eQe).congr fun τ _ ↦ transpose_mulVec_dotProduct (V τ) (z τ) (e τ)
  have hint_uη (ω : Ω) := intervalIntegrable_dotProduct_of_quadForm ht hRInvPSD hRInvRCov
    hRCov_cont hu_cont (hη_sample_meas ω) (hint_ηRη ω)
  have hprod := integrable_prod_dotProduct_of_quadForm ht hRInvPSD hRInvRCov hRInv_cont hRCov_cont
    hu_cont hη_prod_meas hint_ηRη hE_int
  have hZ_int := integrable_intervalIntegral_of_prod ht hprod
  have hZ2_int : Integrable (fun ω ↦ (∫ τ in t₀..t₁, uHat τ ⬝ᵥ η ω τ) ^ 2) μ := by
    set C := ∫ τ in t₀..t₁, uHat τ ⬝ᵥ (RCov τ *ᵥ uHat τ)
    refine (hE_int.mul_const C).mono' ((hZ_int.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_integral_dotProduct_le_mul_integral_quadForm ht hRInvPSD hRInvRCov
      (hint_uη ω) (hint_ηRη ω) hint_uRu
  have hmean := hnoise.integral_intervalIntegral_dotProduct_eq_zero ht hRInvPSD hRInvRCov
    hRInv_cont hRCov_cont hu_cont
  have hω_eq (ω : Ω) := estimation_error_eq_adjoint_pairing_inhomog hPsymm hRsymm hz_deriv hz_end
    hx hx_init (hy ω) (hxHat ω) (hxHat_init ω) hint_zVe (hint_uη ω)
  simp_rw [hω_eq, ← hopt]
  exact stochastic_minimax_mse_le (G₀ := G₀) ht hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov
    hint_zVQ hmodel hnoise_energy hmean hint_zVe hint_uRu hint_uη hint_ηRη hZ_int hZ2_int hE_int

/-- **Exact trajectory-level probabilistic attainment at the optimal Riccati feedback control.**
For `ρ ≥ 0`, continuous `b` on `Icc t₀ t₁`, and any initial state `x₀`, there exist `(e₀*, e*)` in
`InModelEllipsoid Q₀ Q t₀ t₁ ρ`, symmetric `±1` observation noise `η` in
`InStochasticNoiseEllipsoid rademacherMeasure RInv t₀ t₁ ρ`, state trajectory `x`, and filter
trajectories `x̂ : Bool → ℝ → n → ℝ` solving the inhomogeneous ODEs on `uIcc t₀ t₁` that attain
exact MSE `ρ * (ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ))`. -/
theorem stochastic_minimax_mse_optimal_attained (hρ : 0 ≤ ρ)
    (hb_cont : ContinuousOn b (Icc t₀ t₁)) (x₀ : n → ℝ) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : Bool → ℝ → s → ℝ)
      (x : ℝ → n → ℝ) (xHat : Bool → ℝ → n → ℝ),
      InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ∧
      InStochasticNoiseEllipsoid rademacherMeasure RInv t₀ t₁ ρ η ∧
      x t₀ = x₀ + G₀ *ᵥ e₀ ∧ (∀ b', xHat b' t₀ = x₀) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ) ∧
      (∀ b', ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (xHat b')
        (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (RInv τ) (H τ *ᵥ x τ + η b' τ) (xHat b' τ))
        τ) ∧
      ∫ b', (ℓ ⬝ᵥ (x t₁ - xHat b' t₁)) ^ 2 ∂rademacherMeasure = ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) := by
  obtain ⟨hPsymm, hRsymm, z, hz_cont, hz_end, hz_deriv, hint_zVQ, hint_uRu, hVtz_cont, hu_cont,
    hopt⟩ := optimalRiccati_setup ht hA_cont hV_cont hQInv_cont hH_cont hRInv_cont hRCov_cont hP
      hQ₀ hQ₀Inv hQ hQInv hRInvPSD hRInvRCov hP_init ℓ
  set uHat : ℝ → s → ℝ := fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)
  set M := z t₀ ⬝ᵥ ((G₀ * Q₀Inv * G₀ᵀ) *ᵥ z t₀) +
    ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ)
  set N := ∫ τ in t₀..t₁, uHat τ ⬝ᵥ (RCov τ *ᵥ uHat τ)
  have hM_nn : 0 ≤ M := model_cost_nonneg ht hQ₀ hQ₀Inv hQ hQInv G₀ V z
  have hN_nn : 0 ≤ N := intervalIntegral.integral_nonneg ht fun τ hτ ↦
    quadForm_inv_nonneg (hRInvPSD τ hτ) (hRInvRCov τ hτ) (uHat τ)
  set α : ℝ := if M = 0 then 0 else Real.sqrt (ρ / M)
  set β : ℝ := if N = 0 then 0 else Real.sqrt (ρ / N)
  set e₀ : p → ℝ := α • (Q₀Inv *ᵥ (G₀ᵀ *ᵥ z t₀))
  set e : ℝ → m → ℝ := fun τ ↦ α • (QInv τ *ᵥ ((V τ)ᵀ *ᵥ z τ))
  set η : Bool → ℝ → s → ℝ := fun b' τ ↦ ((if b' then (1 : ℝ) else -1) * β) • (RCov τ *ᵥ uHat τ)
  have he_cont := (continuousOn_const (c := α)).smul
    (continuousOn_matrix_mulVec hQInv_cont hVtz_cont)
  have hRCovu_cont := continuousOn_matrix_mulVec hRCov_cont hu_cont
  have hη_cont (b' : Bool) :=
    (continuousOn_const (c := (if b' then (1 : ℝ) else -1) * β)).smul hRCovu_cont
  obtain ⟨x, hx_cont, hx_init, hx_deriv'⟩ :=
    exists_inhomogeneous_state_traj ht hA_cont hV_cont hb_cont he_cont (x₀ + G₀ *ᵥ e₀)
  have hP_cont := continuousOn_matrix_of_hasDerivAt ht hP
  choose xHat hxHat_init hxHat_deriv using fun b' : Bool ↦
    exists_minimaxFilter_traj ht hA_cont hP_cont hH_cont hRInv_cont hb_cont
      hx_cont.continuousOn (hη_cont b') x₀
  have hint_zVe := intervalIntegrable_dotProduct_of_continuousOn ht hz_cont.continuousOn
    (continuousOn_matrix_mulVec hV_cont he_cont)
  have hint_uη (b' : Bool) := intervalIntegrable_dotProduct_of_continuousOn ht hu_cont (hη_cont b')
  have hpair (b' : Bool) : ℓ ⬝ᵥ (x t₁ - xHat b' t₁) = z t₀ ⬝ᵥ (G₀ *ᵥ e₀) +
      (∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ)) - ∫ τ in t₀..t₁, uHat τ ⬝ᵥ η b' τ :=
    estimation_error_eq_adjoint_pairing_inhomog hPsymm hRsymm hz_deriv hz_end hx_deriv'
      hx_init (fun _ _ ↦ rfl) (hxHat_deriv b') (hxHat_init b') hint_zVe (hint_uη b')
  have huη_val (b' : Bool) : ∫ τ in t₀..t₁, uHat τ ⬝ᵥ η b' τ =
      ((if b' then (1 : ℝ) else -1) * β) * N := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [η, dotProduct_smul, smul_eq_mul]
  have hIoc_sub : uIoc t₀ t₁ ⊆ Icc t₀ t₁ := uIoc_of_le ht ▸ Ioc_subset_Icc_self
  have hmodel_ell : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e := by
    refine ⟨aestronglyMeasurable_uIoc_of_continuousOn ht he_cont,
      (hint_zVQ.const_mul (α ^ 2)).congr fun τ hτ ↦
        (quadForm_aligned_energy (hQInv τ (hIoc_sub hτ)) (V τ) (z τ) α).symm, ?_⟩
    rw [aligned_model_energy_eq ht G₀ V z α hQ₀Inv hQInv, scale_sq_mul hρ hM_nn]
    split_ifs <;> [exact hρ; exact le_rfl]
  have hnoise_pt_quad : ∀ τ ∈ Icc t₀ t₁, ∀ b' : Bool,
      η b' τ ⬝ᵥ (RInv τ *ᵥ η b' τ) = β ^ 2 * (uHat τ ⬝ᵥ (RCov τ *ᵥ uHat τ)) := fun τ hτ b' ↦ by
    have hsign_sq : ((if b' then (1 : ℝ) else -1) * β) ^ 2 = β ^ 2 := by cases b' <;> simp
    simpa only [η, hsign_sq] using
      quadForm_self_energy (hRInvRCov τ hτ) (uHat τ) ((if b' then (1 : ℝ) else -1) * β)
  have hnoise_exp_eq : ∀ τ ∈ Icc t₀ t₁,
      (∫ b', η b' τ ⬝ᵥ (RInv τ *ᵥ η b' τ) ∂rademacherMeasure) =
        β ^ 2 * (uHat τ ⬝ᵥ (RCov τ *ᵥ uHat τ)) := fun τ hτ ↦ by
    rw [integral_rademacherMeasure, hnoise_pt_quad τ hτ true, hnoise_pt_quad τ hτ false]
    simp only [smul_eq_mul]; ring
  have hnoise_ell : InStochasticNoiseEllipsoid rademacherMeasure RInv t₀ t₁ ρ η := by
    have hsign_meas : AEStronglyMeasurable
        (fun p : ℝ × Bool ↦ (if p.2 then (1 : ℝ) else -1) * β)
        ((volume.restrict (uIoc t₀ t₁)).prod rademacherMeasure) :=
      ((Measurable.of_discrete (f := fun b' : Bool ↦ (if b' then (1 : ℝ) else -1) * β)).comp
        measurable_snd).aestronglyMeasurable
    refine ⟨hsign_meas.smul ((aestronglyMeasurable_uIoc_of_continuousOn ht hRCovu_cont).comp_fst),
      fun b' ↦ aestronglyMeasurable_uIoc_of_continuousOn ht (hη_cont b'),
      fun b' ↦ (uIcc_of_le ht ▸ continuousOn_quadForm hRInv_cont (hη_cont b')).intervalIntegrable,
      fun _ _ ↦ integrable_rademacherMeasure _,
      fun _ _ ↦ ?_,
      fun _ _ ↦ integrable_rademacherMeasure _,
      (hint_uRu.const_mul (β ^ 2)).congr fun τ hτ ↦ (hnoise_exp_eq τ (hIoc_sub hτ)).symm,
      ?_⟩
    · rw [integral_rademacherMeasure]
      simp only [η, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, neg_smul, smul_neg,
        add_neg_cancel]
    · rw [intervalIntegral.integral_congr fun τ hτ ↦ hnoise_exp_eq τ (uIcc_of_le ht ▸ hτ),
        intervalIntegral.integral_const_mul, scale_sq_mul hρ hN_nn]
      split_ifs <;> [exact hρ; exact le_rfl]
  refine ⟨e₀, e, η, x, xHat, hmodel_ell, hnoise_ell, hx_init, hxHat_init, hx_deriv',
    hxHat_deriv, ?_⟩
  have hp1 : z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + ∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ) = α * M := by
    simpa only [e₀, e] using aligned_model_pairing_eq G₀ V z α
  have hcost_eq : ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) = M + N := by
    rw [← hopt, dualQuadraticCost_def, intervalIntegral.integral_add hint_zVQ hint_uRu]
    ring
  simp_rw [hpair, hp1, huη_val]
  rw [integral_rademacherMeasure, hcost_eq]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, sub_neg_eq_add, smul_eq_mul]
  linear_combination scale_mul_sq hρ hM_nn + scale_mul_sq hρ hN_nn

end OptimalTheorems

/-! ### 4. Canonical `PosDef`-weight minimax theorems -/

section PosDefOptimal
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]
variable [DecidableEq m] [DecidableEq s] [DecidableEq p]
variable {G₀ : Matrix n p ℝ} {Q₀ : Matrix p p ℝ} {V : ℝ → Matrix n m ℝ}
variable {Q : ℝ → Matrix m m ℝ} {R : ℝ → Matrix s s ℝ}
variable {A P : ℝ → Matrix n n ℝ} {H : ℝ → Matrix s n ℝ}
variable {b : ℝ → n → ℝ} {y η : ℝ → s → ℝ} {x xHat : ℝ → n → ℝ}
variable {e₀ : p → ℝ} {e : ℝ → m → ℝ} {x₀ ℓ : n → ℝ} {t₀ t₁ ρ : ℝ}
variable (ht : t₀ ≤ t₁)
variable (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hV_cont : ContinuousOn V (Icc t₀ t₁))
variable (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hH_cont : ContinuousOn H (Icc t₀ t₁))
variable (hR_cont : ContinuousOn R (Icc t₀ t₁))
variable (hQ₀ : Q₀.PosDef) (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef)
variable (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
variable (hP_init : P t₀ = G₀ * Q₀⁻¹ * G₀ᵀ)
variable (hP : ∀ τ ∈ uIcc t₀ t₁,
  HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (Q τ)⁻¹ (H τ) (R τ)⁻¹ (P τ)) τ)

private lemma mul_inv_of_posDef {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℝ}
    (hM : M.PosDef) : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit

private lemma inv_mul_of_posDef {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℝ}
    (hM : M.PosDef) : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM.det_pos.ne'.isUnit

include ht hA_cont hV_cont hQ_cont hH_cont hR_cont hQ₀ hQ hR hP_init hP

/-- **Deterministic minimax worst-case error bound with canonical `PosDef` matrix inverses.** -/
theorem minimax_worst_case_error_posDef_le
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ)
    (hx_init : x t₀ = x₀ + G₀ *ᵥ e₀) (hy : ∀ τ ∈ uIcc t₀ t₁, y τ = H τ *ᵥ x τ + η τ)
    (hxHat : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHat
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (R τ)⁻¹ (y τ) (xHat τ)) τ)
    (hxHat_init : xHat t₀ = x₀)
    (hell : InJointEllipsoid Q₀ Q (fun τ ↦ (R τ)⁻¹) t₀ t₁ ρ e₀ e η) :
    (ℓ ⬝ᵥ (x t₁ - xHat t₁)) ^ 2 ≤ ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) :=
  minimax_worst_case_error_le ht hA_cont hV_cont (continuousOn_posDef_inv hQ_cont hQ) hH_cont
    (continuousOn_posDef_inv hR_cont hR) hR_cont hP hQ₀.posSemidef (mul_inv_of_posDef hQ₀)
    (fun τ hτ ↦ (hQ τ hτ).posSemidef) (fun τ hτ ↦ mul_inv_of_posDef (hQ τ hτ))
    (fun τ hτ ↦ (hR τ hτ).inv.posSemidef) (fun τ hτ ↦ inv_mul_of_posDef (hR τ hτ))
    hP_init hx hx_init hy hxHat hxHat_init hell

/-- **Deterministic minimax worst-case attainment with canonical `PosDef` matrix inverses.** -/
theorem minimax_worst_case_error_posDef_attained (hρ : 0 ≤ ρ)
    (hb_cont : ContinuousOn b (Icc t₀ t₁)) (x₀ : n → ℝ) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : ℝ → s → ℝ) (x xHat : ℝ → n → ℝ),
      InJointEllipsoid Q₀ Q (fun τ ↦ (R τ)⁻¹) t₀ t₁ ρ e₀ e η ∧
      x t₀ = x₀ + G₀ *ᵥ e₀ ∧ xHat t₀ = x₀ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt xHat
        (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (R τ)⁻¹ (H τ *ᵥ x τ + η τ) (xHat τ)) τ) ∧
      (ℓ ⬝ᵥ (x t₁ - xHat t₁)) ^ 2 = ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) :=
  minimax_worst_case_error_attained ht hA_cont hV_cont (continuousOn_posDef_inv hQ_cont hQ) hH_cont
    (continuousOn_posDef_inv hR_cont hR) hR_cont hP hQ₀.posSemidef (mul_inv_of_posDef hQ₀)
    (fun τ hτ ↦ (hQ τ hτ).posSemidef) (fun τ hτ ↦ mul_inv_of_posDef (hQ τ hτ))
    (fun τ hτ ↦ (hR τ hτ).inv.posSemidef) (fun τ hτ ↦ inv_mul_of_posDef (hR τ hτ))
    hP_init hρ hb_cont x₀

/-- **Probabilistic minimax MSE bound with canonical `PosDef` matrix inverses.** -/
theorem stochastic_minimax_mse_posDef_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {e₀ : p → ℝ} {e : ℝ → m → ℝ}
    {η : Ω → ℝ → s → ℝ} {y : Ω → ℝ → s → ℝ} {xHat : Ω → ℝ → n → ℝ}
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ)
    (hx_init : x t₀ = x₀ + G₀ *ᵥ e₀)
    (hy : ∀ ω, ∀ τ ∈ uIcc t₀ t₁, y ω τ = H τ *ᵥ x τ + η ω τ)
    (hxHat : ∀ ω, ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (xHat ω)
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (R τ)⁻¹ (y ω τ) (xHat ω τ)) τ)
    (hxHat_init : ∀ ω, xHat ω t₀ = x₀)
    (hmodel : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e)
    (hnoise : InStochasticNoiseEllipsoid μ (fun τ ↦ (R τ)⁻¹) t₀ t₁ ρ η) :
    ∫ ω, (ℓ ⬝ᵥ (x t₁ - xHat ω t₁)) ^ 2 ∂μ ≤ ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) :=
  stochastic_minimax_mse_optimal_le ht hA_cont hV_cont (continuousOn_posDef_inv hQ_cont hQ) hH_cont
    (continuousOn_posDef_inv hR_cont hR) hR_cont hP hQ₀.posSemidef (mul_inv_of_posDef hQ₀)
    (fun τ hτ ↦ (hQ τ hτ).posSemidef) (fun τ hτ ↦ mul_inv_of_posDef (hQ τ hτ))
    (fun τ hτ ↦ (hR τ hτ).inv.posSemidef) (fun τ hτ ↦ inv_mul_of_posDef (hR τ hτ))
    hP_init hx hx_init hy hxHat hxHat_init hmodel hnoise

/-- **Probabilistic minimax MSE Rademacher attainment with canonical `PosDef` matrix inverses.** -/
theorem stochastic_minimax_mse_posDef_attained (hρ : 0 ≤ ρ)
    (hb_cont : ContinuousOn b (Icc t₀ t₁)) (x₀ : n → ℝ) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : Bool → ℝ → s → ℝ)
      (x : ℝ → n → ℝ) (xHat : Bool → ℝ → n → ℝ),
      InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ∧
      InStochasticNoiseEllipsoid rademacherMeasure (fun τ ↦ (R τ)⁻¹) t₀ t₁ ρ η ∧
      x t₀ = x₀ + G₀ *ᵥ e₀ ∧ (∀ b', xHat b' t₀ = x₀) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ) ∧
      (∀ b', ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (xHat b')
        (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (R τ)⁻¹ (H τ *ᵥ x τ + η b' τ) (xHat b' τ))
        τ) ∧
      ∫ b', (ℓ ⬝ᵥ (x t₁ - xHat b' t₁)) ^ 2 ∂rademacherMeasure = ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) :=
  stochastic_minimax_mse_optimal_attained ht hA_cont hV_cont (continuousOn_posDef_inv hQ_cont hQ)
    hH_cont (continuousOn_posDef_inv hR_cont hR) hR_cont hP hQ₀.posSemidef (mul_inv_of_posDef hQ₀)
    (fun τ hτ ↦ (hQ τ hτ).posSemidef) (fun τ hτ ↦ mul_inv_of_posDef (hQ τ hτ))
    (fun τ hτ ↦ (hR τ hτ).inv.posSemidef) (fun τ hτ ↦ inv_mul_of_posDef (hR τ hτ))
    hP_init hρ hb_cont x₀

end PosDefOptimal

/-! ### 5. Non-degenerate `Fin 2` witness -/

section Witnesses

/-- Non-degenerate `Fin 2` witness verifying that all hypotheses of
`PaperLib.Matrix.minimax_worst_case_error_posDef_le` and
`PaperLib.Matrix.stochastic_minimax_mse_posDef_attained` are jointly consistent with nonzero `A`,
`b`, `V`, `H`, and stationary positive-definite Riccati solution `P = 1`. -/
private theorem minimax_worst_case_error_fin2_witness :
    ∃ (A V H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → Fin 2 → ℝ),
      A ≠ 0 ∧ b ≠ 0 ∧ H ≠ 0 ∧
      ∃ (e₀ : Fin 2 → ℝ) (e : ℝ → Fin 2 → ℝ) (η : ℝ → Fin 2 → ℝ) (x xHat : ℝ → Fin 2 → ℝ),
        InJointEllipsoid 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 1 1 e₀ e η ∧
        x 0 = e₀ ∧ xHat 0 = 0 ∧
        (x 1 0 - xHat 1 0) ^ 2 = (1 : ℝ) ∧
        (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ) ∧
        (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt xHat
          (minimaxFilterRHS (A τ) (b τ) 1 (H τ) 1 (H τ *ᵥ x τ + η τ) (xHat τ)) τ) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rotGenFin2
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ I₂
  let b : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  have hP : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt P (matrixRiccatiRHS (A τ) I₂ I₂⁻¹ I₂ I₂⁻¹ (P τ)) τ := fun τ _ ↦ by
    have hrhs : matrixRiccatiRHS (A τ) I₂ I₂⁻¹ I₂ I₂⁻¹ (P τ) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, P, I₂, rotGenFin2_apply]
    exact hrhs.symm ▸ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const τ _
  obtain ⟨e₀, e, η, x, xHat, hell, hx0, hxHat0, hx_deriv, hxHat_deriv, heq⟩ :=
    minimax_worst_case_error_posDef_attained (G₀ := I₂) (Q₀ := I₂) (Q := fun _ ↦ I₂)
      (R := fun _ ↦ I₂) (A := A) (V := P) (H := P) (P := P) (b := b) (t₀ := 0) (t₁ := 1)
      (ρ := 1) (ℓ := ![1, 0]) zero_le_one continuousOn_const continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const PosDef.one (fun _ _ ↦ PosDef.one)
      (fun _ _ ↦ PosDef.one) (by simp [P, I₂]) hP zero_le_one continuousOn_const 0
  refine ⟨A, P, P, b, ?_, ?_, ?_, e₀, e, η, x, xHat,
    by simpa only [I₂, inv_one] using hell,
    by simpa only [I₂, zero_add, one_mulVec] using hx0, hxHat0, ?_, hx_deriv,
    fun τ hτ ↦ by simpa only [I₂, inv_one] using hxHat_deriv τ hτ⟩
  · intro hA0
    have h01 := congrFun (congrFun (congrFun hA0 0) 0) 1
    simp [A, rotGenFin2_apply] at h01
  · intro hb0
    have h0 := congrFun (congrFun hb0 0) 0
    simp [b] at h0
  · intro hH0
    have h00 := congrFun (congrFun (congrFun hH0 0) 0) 0
    simp [P, I₂] at h00
  · simpa [P, I₂, dotProduct, mulVec, Fin.sum_univ_two] using heq

end Witnesses

end PaperLib.Matrix
