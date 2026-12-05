module

public import PaperLib.Optimization.Minimax.Filter.OptimalFilter

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymmetric Budget Rescaling and Linear-Estimator Minimax Saddle-Point Optimality

Closed-loop minimax optimality of the continuous-time Riccati innovation filter:
- **Asymmetric `ρ`-scaled Riccati minimax theorems:** Pairing
  `PaperLib.Matrix.InModelEllipsoid Q₀ Q t₀ t₁ ρ` (`ρ > 0`) with unit-budget
  `PaperLib.Matrix.InStochasticNoiseEllipsoid` yields exact worst-case MSE `ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ)`
  under `P(t₀) = ρ • (G₀ Q₀⁻¹ G₀ᵀ)` and `V (ρ • Q⁻¹) Vᵀ`.
- **Closed-loop linear-estimator saddle-point lower bounds:** Over **every** continuous linear
  observation weight `u : ℝ → s → ℝ` on `[t₀, t₁]` (with zero exposed adjoint `z` in outer
  signatures), there exist `(e₀, e, η, x̃)` attaining Rademacher MSE `≥ ρ * (ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ))`
  (and `≥ ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ)` in the `ρ`-scaled regime).

## Main declarations

- `PaperLib.Matrix.stochastic_minimax_mse_scaled_posDef_le`,
  `PaperLib.Matrix.stochastic_minimax_mse_scaled_posDef_attained`.
- `PaperLib.Matrix.stochastic_linear_estimator_mse_posDef_ge`,
  `PaperLib.Matrix.stochastic_linear_estimator_scaled_mse_posDef_ge`.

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
private lemma posDef_smul {k : Type*} [Finite k] {M : Matrix k k ℝ} {c : ℝ}
    (hM : M.PosDef) (hc : 0 < c) : (c • M).PosDef := by
  cases nonempty_fintype k; rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsSymm, transpose_smul, (isHermitian_iff_isSymm.mp hM.1).eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos hc (hM.2 hx)

private lemma inv_inv_smul_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} {ρ : ℝ} (hM : M.PosDef) (hρ : 0 < ρ) : (ρ⁻¹ • M)⁻¹ = ρ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  exact Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit

private lemma continuousOn_const_smul_matrix {a b : Type*} {S : Set ℝ} (c : ℝ)
    {M : ℝ → Matrix a b ℝ} (hM : ContinuousOn M S) : ContinuousOn (fun τ ↦ c • M τ) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_const.mul ((continuous_matrix_entry i j).comp_continuousOn hM)

private lemma scaled_riccati_data {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s]
    [Fintype p] [DecidableEq m] [DecidableEq s] [DecidableEq p] {G₀ : Matrix n p ℝ}
    {Q₀ : Matrix p p ℝ} {V : ℝ → Matrix n m ℝ} {Q : ℝ → Matrix m m ℝ} {R : ℝ → Matrix s s ℝ}
    {A P : ℝ → Matrix n n ℝ} {H : ℝ → Matrix s n ℝ} {t₀ t₁ ρ : ℝ} (ht : t₀ ≤ t₁) (hρ : 0 < ρ)
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hQ₀ : Q₀.PosDef)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef) (hP_init : P t₀ = ρ • (G₀ * Q₀⁻¹ * G₀ᵀ))
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (ρ • (Q τ)⁻¹) (H τ) (R τ)⁻¹ (P τ)) τ) :
    ContinuousOn (fun τ ↦ ρ⁻¹ • Q τ) (Icc t₀ t₁) ∧ (ρ⁻¹ • Q₀).PosDef ∧
      (∀ τ ∈ Icc t₀ t₁, (ρ⁻¹ • Q τ).PosDef) ∧ P t₀ = G₀ * (ρ⁻¹ • Q₀)⁻¹ * G₀ᵀ ∧
      ∀ τ ∈ uIcc t₀ t₁,
        HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (ρ⁻¹ • Q τ)⁻¹ (H τ) (R τ)⁻¹ (P τ)) τ :=
  ⟨continuousOn_const_smul_matrix ρ⁻¹ hQ_cont, posDef_smul hQ₀ (inv_pos.mpr hρ),
   fun τ hτ ↦ posDef_smul (hQ τ hτ) (inv_pos.mpr hρ),
   by rw [inv_inv_smul_of_posDef hQ₀ hρ, Matrix.mul_smul, Matrix.smul_mul, hP_init],
   fun τ hτ ↦ inv_inv_smul_of_posDef (hQ τ (uIcc_of_le ht ▸ hτ)) hρ ▸ hP τ hτ⟩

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

private lemma intervalIntegrable_dotProduct_of_continuousOn {k : Type*} [Fintype k]
    {f g : ℝ → k → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hf : ContinuousOn f (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁)) :
    IntervalIntegrable (fun τ ↦ f τ ⬝ᵥ g τ) volume t₀ t₁ :=
  (uIcc_of_le ht ▸ continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hf).mul
      ((continuous_apply i).comp_continuousOn hg)).intervalIntegrable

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

private lemma scale_sq_mul {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    (if x = 0 then (0 : ℝ) else Real.sqrt (ρ / x)) ^ 2 * x = if x = 0 then 0 else ρ := by
  by_cases hx0 : x = 0 <;> simp [hx0, Real.sq_sqrt (div_nonneg hρ hx), div_mul_cancel₀ ρ]

private lemma scale_mul_sq {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    ((if x = 0 then (0 : ℝ) else Real.sqrt (ρ / x)) * x) ^ 2 = ρ * x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte, mul_pow, Real.sq_sqrt (div_nonneg hρ hx)]; field_simp [hx0]
end PrivateHelpers

/-! ### 1. Asymmetric `ρ`-scaled Riccati closed-loop minimax bounds and attainment -/

/-- **Closed-loop `ρ`-scaled probabilistic minimax MSE bound.** Under
`InModelEllipsoid Q₀ Q t₀ t₁ ρ` (`ρ > 0`) and unit-budget
`InStochasticNoiseEllipsoid μ (fun τ ↦ (R τ)⁻¹) t₀ t₁ 1`, the inhomogeneous minimax filter MSE is
at most `ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ)` along `P(t₀) = ρ • (G₀ Q₀⁻¹ G₀ᵀ)`. -/
theorem stochastic_minimax_mse_scaled_posDef_le
    {Ω n m s p : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype n] [Fintype m] [Fintype s] [Fintype p] [DecidableEq m] [DecidableEq s] [DecidableEq p]
    {G₀ : Matrix n p ℝ} {Q₀ : Matrix p p ℝ} {V : ℝ → Matrix n m ℝ} {Q : ℝ → Matrix m m ℝ}
    {R : ℝ → Matrix s s ℝ} {A P : ℝ → Matrix n n ℝ} {H : ℝ → Matrix s n ℝ} {b : ℝ → n → ℝ}
    {e₀ : p → ℝ} {e : ℝ → m → ℝ} {η y : Ω → ℝ → s → ℝ} {x : ℝ → n → ℝ} {xHat : Ω → ℝ → n → ℝ}
    {x₀ ℓ : n → ℝ} {t₀ t₁ ρ : ℝ} (ht : t₀ ≤ t₁) (hρ : 0 < ρ)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hV_cont : ContinuousOn V (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hH_cont : ContinuousOn H (Icc t₀ t₁))
    (hR_cont : ContinuousOn R (Icc t₀ t₁)) (hQ₀ : Q₀.PosDef)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hP_init : P t₀ = ρ • (G₀ * Q₀⁻¹ * G₀ᵀ))
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (ρ • (Q τ)⁻¹) (H τ) (R τ)⁻¹ (P τ)) τ)
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ)
    (hx_init : x t₀ = x₀ + G₀ *ᵥ e₀) (hy : ∀ ω, ∀ τ ∈ uIcc t₀ t₁, y ω τ = H τ *ᵥ x τ + η ω τ)
    (hxHat : ∀ ω, ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (xHat ω)
      (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (R τ)⁻¹ (y ω τ) (xHat ω τ)) τ)
    (hxHat_init : ∀ ω, xHat ω t₀ = x₀) (hmodel : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e)
    (hnoise : InStochasticNoiseEllipsoid μ (fun τ ↦ (R τ)⁻¹) t₀ t₁ 1 η) :
    ∫ ω, (ℓ ⬝ᵥ (x t₁ - xHat ω t₁)) ^ 2 ∂μ ≤ ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) := by
  obtain ⟨hQs_cont, hQ₀s, hQs, hP0, hP'⟩ := scaled_riccati_data ht hρ hQ_cont hQ₀ hQ hP_init hP
  simpa only [one_mul] using stochastic_minimax_mse_posDef_le ht hA_cont hV_cont hQs_cont hH_cont
    hR_cont hQ₀s hQs hR hP0 hP' hx hx_init hy hxHat hxHat_init
    ((inModelEllipsoid_inv_smul_iff hρ e₀ e).mpr hmodel) hnoise

section RademacherOptimality
variable {n m s p : Type*} [Fintype n] [Fintype m] [Fintype s] [Fintype p]
variable [DecidableEq m] [DecidableEq s] [DecidableEq p]
variable {G₀ : Matrix n p ℝ} {Q₀ : Matrix p p ℝ} {V : ℝ → Matrix n m ℝ}
variable {Q : ℝ → Matrix m m ℝ} {R : ℝ → Matrix s s ℝ} {A P : ℝ → Matrix n n ℝ}
variable {H : ℝ → Matrix s n ℝ} {b : ℝ → n → ℝ} {u : ℝ → s → ℝ} {ℓ : n → ℝ} {t₀ t₁ ρ : ℝ}

/-- **Trajectory-level Rademacher attainment for the `ρ`-scaled inhomogeneous minimax filter.** -/
theorem stochastic_minimax_mse_scaled_posDef_attained (ht : t₀ ≤ t₁) (hρ : 0 < ρ)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hb_cont : ContinuousOn b (Icc t₀ t₁))
    (hV_cont : ContinuousOn V (Icc t₀ t₁)) (hQ_cont : ContinuousOn Q (Icc t₀ t₁))
    (hH_cont : ContinuousOn H (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hQ₀ : Q₀.PosDef) (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hP_init : P t₀ = ρ • (G₀ * Q₀⁻¹ * G₀ᵀ))
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (ρ • (Q τ)⁻¹) (H τ) (R τ)⁻¹ (P τ)) τ)
    (x₀ : n → ℝ) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : Bool → ℝ → s → ℝ)
      (x : ℝ → n → ℝ) (xHat : Bool → ℝ → n → ℝ),
      InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ∧
      InStochasticNoiseEllipsoid rademacherMeasure (fun τ ↦ (R τ)⁻¹) t₀ t₁ 1 η ∧
      x t₀ = x₀ + G₀ *ᵥ e₀ ∧ (∀ b', xHat b' t₀ = x₀) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ) ∧
      (∀ b', ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (xHat b')
        (minimaxFilterRHS (A τ) (b τ) (P τ) (H τ) (R τ)⁻¹ (H τ *ᵥ x τ + η b' τ) (xHat b' τ)) τ) ∧
      ∫ b', (ℓ ⬝ᵥ (x t₁ - xHat b' t₁)) ^ 2 ∂rademacherMeasure = ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) := by
  obtain ⟨hQs_cont, hQ₀s, hQs, hP0, hP'⟩ := scaled_riccati_data ht hρ hQ_cont hQ₀ hQ hP_init hP
  obtain ⟨e₀, e, η, x, xHat, hm, hn, hx0, hxHat0, hx_d, hxHat_d, heq⟩ :=
    stochastic_minimax_mse_posDef_attained (ℓ := ℓ) (ρ := 1) ht hA_cont hV_cont hQs_cont hH_cont
      hR_cont hQ₀s hQs hR hP0 hP' zero_le_one hb_cont x₀
  exact ⟨e₀, e, η, x, xHat, (inModelEllipsoid_inv_smul_iff hρ e₀ e).mp hm, hn, hx0, hxHat0, hx_d,
    hxHat_d, by simpa only [one_mul] using heq⟩

/-! ### 2. Closed-loop minimax saddle-point lower bounds over arbitrary linear estimators `u` -/

/-- **Linear-estimator minimax saddle-point lower bound (equal-budget regime).** For **every**
continuous observation weight `u : ℝ → s → ℝ` on `Icc t₀ t₁`, there exist `(e₀, e, η, x̃)` attaining
Rademacher MSE at least `ρ * (ℓ ⬝ᵥ (P(t₁) *ᵥ ℓ))`. -/
theorem stochastic_linear_estimator_mse_posDef_ge (ht : t₀ ≤ t₁) (hρ : 0 ≤ ρ)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hV_cont : ContinuousOn V (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hH_cont : ContinuousOn H (Icc t₀ t₁))
    (hR_cont : ContinuousOn R (Icc t₀ t₁)) (hQ₀ : Q₀.PosDef)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hP_init : P t₀ = G₀ * Q₀⁻¹ * G₀ᵀ)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (Q τ)⁻¹ (H τ) (R τ)⁻¹ (P τ)) τ)
    (hu_cont : ContinuousOn u (Icc t₀ t₁)) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : Bool → ℝ → s → ℝ) (xTilde : ℝ → n → ℝ),
      InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ∧
      InStochasticNoiseEllipsoid rademacherMeasure (fun τ ↦ (R τ)⁻¹) t₀ t₁ ρ η ∧
      xTilde t₀ = G₀ *ᵥ e₀ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt xTilde (A τ *ᵥ xTilde τ + V τ *ᵥ e τ) τ) ∧
      ρ * (ℓ ⬝ᵥ (P t₁ *ᵥ ℓ)) ≤ ∫ b', (ℓ ⬝ᵥ xTilde t₁ -
        ∫ τ in t₀..t₁, u τ ⬝ᵥ (H τ *ᵥ xTilde τ + η b' τ)) ^ 2 ∂rademacherMeasure := by
  obtain ⟨z, hz_cont, hz_end, hz_lin⟩ := exists_hasDerivAt_linearODE_terminal ht
    (continuousOn_matrix_transpose hA_cont).neg
    (continuousOn_matrix_mulVec (continuousOn_matrix_transpose hH_cont) hu_cont) ℓ
  have hz_deriv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z (adjointRHS (A τ) (H τ) (u τ) (z τ)) τ :=
    fun τ hτ ↦ by simpa only [adjointRHS_def, Pi.neg_apply, neg_mulVec] using hz_lin τ hτ
  have hQInv_cont := continuousOn_posDef_inv hQ_cont hQ
  have hRInv_cont := continuousOn_posDef_inv hR_cont hR
  have hQ₀_mul : Q₀ * Q₀⁻¹ = 1 := Matrix.mul_nonsing_inv Q₀ hQ₀.det_pos.ne'.isUnit
  have hQ_mul : ∀ τ ∈ Icc t₀ t₁, Q τ * (Q τ)⁻¹ = 1 :=
    fun τ hτ ↦ Matrix.mul_nonsing_inv (Q τ) (hQ τ hτ).det_pos.ne'.isUnit
  have hRInv_mul : ∀ τ ∈ Icc t₀ t₁, (R τ)⁻¹ * R τ = 1 :=
    fun τ hτ ↦ Matrix.nonsing_inv_mul (R τ) (hR τ hτ).det_pos.ne'.isUnit
  have hR_mul : ∀ τ ∈ uIcc t₀ t₁, R τ * (R τ)⁻¹ = 1 := fun τ hτ ↦
    Matrix.mul_nonsing_inv (R τ) (hR τ (uIcc_of_le ht ▸ hτ)).det_pos.ne'.isUnit
  have hint_zVQ : IntervalIntegrable
      (fun τ ↦ z τ ⬝ᵥ ((V τ * (Q τ)⁻¹ * (V τ)ᵀ) *ᵥ z τ)) volume t₀ t₁ :=
    (uIcc_of_le ht ▸ continuousOn_quadForm (continuousOn_matrix_mul
      (continuousOn_matrix_mul hV_cont hQInv_cont) (continuousOn_matrix_transpose hV_cont))
      hz_cont.continuousOn).intervalIntegrable
  have hint_uRu : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R τ *ᵥ u τ)) volume t₀ t₁ :=
    (uIcc_of_le ht ▸ continuousOn_quadForm hR_cont hu_cont).intervalIntegrable
  set M := z t₀ ⬝ᵥ ((G₀ * Q₀⁻¹ * G₀ᵀ) *ᵥ z t₀) +
    ∫ τ in t₀..t₁, z τ ⬝ᵥ ((V τ * (Q τ)⁻¹ * (V τ)ᵀ) *ᵥ z τ)
  set N := ∫ τ in t₀..t₁, u τ ⬝ᵥ (R τ *ᵥ u τ)
  have hM_nn : 0 ≤ M := add_nonneg
    (quadForm_conj_eq G₀ Q₀⁻¹ (z t₀) ▸ quadForm_inv_nonneg hQ₀.posSemidef hQ₀_mul (G₀ᵀ *ᵥ z t₀))
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦ quadForm_conj_eq (V τ) (Q τ)⁻¹ (z τ) ▸
      quadForm_inv_nonneg (hQ τ hτ).posSemidef (hQ_mul τ hτ) ((V τ)ᵀ *ᵥ z τ))
  have hN_nn : 0 ≤ N := intervalIntegral.integral_nonneg ht fun τ hτ ↦
    quadForm_inv_nonneg (hR τ hτ).inv.posSemidef (hRInv_mul τ hτ) (u τ)
  set α : ℝ := if M = 0 then 0 else Real.sqrt (ρ / M)
  set β : ℝ := if N = 0 then 0 else Real.sqrt (ρ / N)
  set e₀ : p → ℝ := α • (Q₀⁻¹ *ᵥ (G₀ᵀ *ᵥ z t₀))
  set e : ℝ → m → ℝ := fun τ ↦ α • ((Q τ)⁻¹ *ᵥ ((V τ)ᵀ *ᵥ z τ))
  set η : Bool → ℝ → s → ℝ := fun b' τ ↦ ((if b' then (1 : ℝ) else -1) * β) • (R τ *ᵥ u τ)
  have he_cont : ContinuousOn e (Icc t₀ t₁) := (continuousOn_const (c := α)).smul
    (continuousOn_matrix_mulVec hQInv_cont
      (continuousOn_matrix_mulVec (continuousOn_matrix_transpose hV_cont) hz_cont.continuousOn))
  have hRu_cont := continuousOn_matrix_mulVec hR_cont hu_cont
  have hη_cont (b' : Bool) : ContinuousOn (η b') (Icc t₀ t₁) :=
    (continuousOn_const (c := (if b' then (1 : ℝ) else -1) * β)).smul hRu_cont
  obtain ⟨xTilde, hxTilde_cont, hxTilde_init, hxTilde_deriv⟩ := exists_hasDerivAt_linearODE_init ht
    hA_cont (continuousOn_matrix_mulVec hV_cont he_cont) (G₀ *ᵥ e₀)
  have hIoc_sub : uIoc t₀ t₁ ⊆ Icc t₀ t₁ := uIoc_of_le ht ▸ Ioc_subset_Icc_self
  have hmodel_ell : InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e := by
    refine ⟨aestronglyMeasurable_uIoc_of_continuousOn ht he_cont,
      (hint_zVQ.const_mul (α ^ 2)).congr fun τ hτ ↦
        (quadForm_aligned_energy (hQ_mul τ (hIoc_sub hτ)) (V τ) (z τ) α).symm, ?_⟩
    have hE : e₀ ⬝ᵥ (Q₀ *ᵥ e₀) + ∫ τ in t₀..t₁, e τ ⬝ᵥ (Q τ *ᵥ e τ) = α ^ 2 * M := by
      rw [quadForm_aligned_energy hQ₀_mul G₀ (z t₀) α, mul_add,
        ← intervalIntegral.integral_const_mul]
      exact congrArg (_ + ·) <| intervalIntegral.integral_congr fun τ hτ ↦
        quadForm_aligned_energy (hQ_mul τ (uIcc_of_le ht ▸ hτ)) (V τ) (z τ) α
    rw [hE, scale_sq_mul hρ hM_nn]; split_ifs <;> [exact hρ; exact le_rfl]
  have hnoise_exp_eq : ∀ τ ∈ Icc t₀ t₁, (∫ b', η b' τ ⬝ᵥ ((R τ)⁻¹ *ᵥ η b' τ) ∂rademacherMeasure) =
      β ^ 2 * (u τ ⬝ᵥ (R τ *ᵥ u τ)) := fun τ hτ ↦ by
    have hpt (b' : Bool) : η b' τ ⬝ᵥ ((R τ)⁻¹ *ᵥ η b' τ) = β ^ 2 * (u τ ⬝ᵥ (R τ *ᵥ u τ)) := by
      have hsq : ((if b' then (1 : ℝ) else -1) * β) ^ 2 = β ^ 2 := by cases b' <;> simp
      simpa only [η, hsq] using
        quadForm_self_energy (hRInv_mul τ hτ) (u τ) ((if b' then (1 : ℝ) else -1) * β)
    rw [integral_rademacherMeasure, hpt true, hpt false]; simp only [smul_eq_mul]; ring
  have hnoise_ell : InStochasticNoiseEllipsoid rademacherMeasure (fun τ ↦ (R τ)⁻¹) t₀ t₁ ρ η := by
    have hsign_meas : AEStronglyMeasurable (fun p : ℝ × Bool ↦ (if p.2 then (1 : ℝ) else -1) * β)
        ((volume.restrict (uIoc t₀ t₁)).prod rademacherMeasure) :=
      ((Measurable.of_discrete (f := fun b' : Bool ↦ (if b' then (1 : ℝ) else -1) * β)).comp
        measurable_snd).aestronglyMeasurable
    refine ⟨hsign_meas.smul ((aestronglyMeasurable_uIoc_of_continuousOn ht hRu_cont).comp_fst),
      fun b' ↦ aestronglyMeasurable_uIoc_of_continuousOn ht (hη_cont b'),
      fun b' ↦ (uIcc_of_le ht ▸ continuousOn_quadForm hRInv_cont (hη_cont b')).intervalIntegrable,
      fun _ _ ↦ integrable_rademacherMeasure _, fun _ _ ↦ by
        rw [integral_rademacherMeasure]
        simp only [η, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, neg_smul, smul_neg,
          add_neg_cancel],
      fun _ _ ↦ integrable_rademacherMeasure _,
      (hint_uRu.const_mul (β ^ 2)).congr fun τ hτ ↦ (hnoise_exp_eq τ (hIoc_sub hτ)).symm, ?_⟩
    rw [intervalIntegral.integral_congr fun τ hτ ↦ hnoise_exp_eq τ (uIcc_of_le ht ▸ hτ),
      intervalIntegral.integral_const_mul, scale_sq_mul hρ hN_nn]
    split_ifs <;> [exact hρ; exact le_rfl]
  refine ⟨e₀, e, η, xTilde, hmodel_ell, hnoise_ell, hxTilde_init, hxTilde_deriv, ?_⟩
  have hpair (b' : Bool) : ℓ ⬝ᵥ xTilde t₁ - ∫ τ in t₀..t₁, u τ ⬝ᵥ (H τ *ᵥ xTilde τ + η b' τ) =
      α * M - ((if b' then (1 : ℝ) else -1) * β) * N := by
    rw [adjoint_state_duality_identity hz_deriv hz_end hxTilde_deriv hxTilde_init (fun _ _ ↦ rfl)
      (intervalIntegrable_dotProduct_of_continuousOn ht hu_cont
        ((continuousOn_matrix_mulVec hH_cont hxTilde_cont.continuousOn).add (hη_cont b')))
      (intervalIntegrable_dotProduct_of_continuousOn ht hz_cont.continuousOn
        (continuousOn_matrix_mulVec hV_cont he_cont))
      (intervalIntegrable_dotProduct_of_continuousOn ht hu_cont (hη_cont b'))]
    have hp1 : z t₀ ⬝ᵥ (G₀ *ᵥ e₀) + ∫ τ in t₀..t₁, z τ ⬝ᵥ (V τ *ᵥ e τ) = α * M := by
      rw [quadForm_aligned_pairing Q₀⁻¹ G₀ (z t₀) α, mul_add, ← intervalIntegral.integral_const_mul]
      exact congrArg (_ + ·) <| intervalIntegral.integral_congr fun τ _ ↦
        quadForm_aligned_pairing (Q τ)⁻¹ (V τ) (z τ) α
    have hp2 : ∫ τ in t₀..t₁, u τ ⬝ᵥ η b' τ = ((if b' then (1 : ℝ) else -1) * β) * N := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [η, dotProduct_smul, smul_eq_mul]
    rw [hp1, hp2]
  have hmse_eq : ∫ b', (ℓ ⬝ᵥ xTilde t₁ -
        ∫ τ in t₀..t₁, u τ ⬝ᵥ (H τ *ᵥ xTilde τ + η b' τ)) ^ 2 ∂rademacherMeasure =
      ρ * dualQuadraticCost (P t₀) V (fun τ ↦ (Q τ)⁻¹) R t₀ t₁ z u := by
    simp_rw [hpair]; rw [integral_rademacherMeasure, hP_init, dualQuadraticCost_def,
      intervalIntegral.integral_add hint_zVQ hint_uRu]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, sub_neg_eq_add, smul_eq_mul]
    linear_combination scale_mul_sq hρ hM_nn + scale_mul_sq hρ hN_nn
  have hP0_symm : (P t₀).IsSymm := by
    rw [Matrix.IsSymm, hP_init]
    simp only [transpose_mul, transpose_transpose,
      (isHermitian_iff_isSymm.mp hQ₀.inv.isHermitian).eq, Matrix.mul_assoc]
  have hPsymm := isSymm_of_hasDerivAt_matrixRiccati ht hA_cont hH_cont hRInv_cont
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hQ τ (uIcc_of_le ht ▸ hτ)).inv.isHermitian)
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hR τ (uIcc_of_le ht ▸ hτ)).inv.isHermitian) hP0_symm hP
  have huHat_cont := hu_cont.sub (continuousOn_matrix_mulVec
    (continuousOn_matrix_mul (continuousOn_matrix_mul hRInv_cont hH_cont)
      (continuousOn_matrix_of_hasDerivAt ht hP)) hz_cont.continuousOn)
  have hint_res := (uIcc_of_le ht ▸ continuousOn_quadForm hR_cont huHat_cont).intervalIntegrable
    (μ := volume)
  rw [hmse_eq]
  exact mul_le_mul_of_nonneg_left (dualQuadraticCost_min_le hPsymm hR_mul hP hz_deriv hz_end
    (hint_zVQ.add hint_uRu) hint_res ht fun τ hτ ↦ (hR τ (uIcc_of_le ht ▸ hτ)).posSemidef) hρ

/-- **Linear-estimator minimax saddle-point lower bound (`ρ`-scaled asymmetric regime).** -/
theorem stochastic_linear_estimator_scaled_mse_posDef_ge (ht : t₀ ≤ t₁) (hρ : 0 < ρ)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hV_cont : ContinuousOn V (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hH_cont : ContinuousOn H (Icc t₀ t₁))
    (hR_cont : ContinuousOn R (Icc t₀ t₁)) (hQ₀ : Q₀.PosDef)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hP_init : P t₀ = ρ • (G₀ * Q₀⁻¹ * G₀ᵀ))
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (ρ • (Q τ)⁻¹) (H τ) (R τ)⁻¹ (P τ)) τ)
    (hu_cont : ContinuousOn u (Icc t₀ t₁)) :
    ∃ (e₀ : p → ℝ) (e : ℝ → m → ℝ) (η : Bool → ℝ → s → ℝ) (xTilde : ℝ → n → ℝ),
      InModelEllipsoid Q₀ Q t₀ t₁ ρ e₀ e ∧
      InStochasticNoiseEllipsoid rademacherMeasure (fun τ ↦ (R τ)⁻¹) t₀ t₁ 1 η ∧
      xTilde t₀ = G₀ *ᵥ e₀ ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt xTilde (A τ *ᵥ xTilde τ + V τ *ᵥ e τ) τ) ∧
      ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) ≤ ∫ b', (ℓ ⬝ᵥ xTilde t₁ -
        ∫ τ in t₀..t₁, u τ ⬝ᵥ (H τ *ᵥ xTilde τ + η b' τ)) ^ 2 ∂rademacherMeasure := by
  obtain ⟨hQs_cont, hQ₀s, hQs, hP0, hP'⟩ := scaled_riccati_data ht hρ hQ_cont hQ₀ hQ hP_init hP
  obtain ⟨e₀, e, η, xTilde, hm, hn, hx0, hx_d, hge⟩ :=
    stochastic_linear_estimator_mse_posDef_ge (ℓ := ℓ) (ρ := 1) ht zero_le_one hA_cont hV_cont
      hQs_cont hH_cont hR_cont hQ₀s hQs hR hP0 hP' hu_cont
  exact ⟨e₀, e, η, xTilde, (inModelEllipsoid_inv_smul_iff hρ e₀ e).mp hm, hn, hx0, hx_d,
    by simpa only [one_mul] using hge⟩

end RademacherOptimality

/-! ### 3. non-degenerate witnesses on `Fin 2` and `Fin 1` (under standard Lean axioms)-/

section Witnesses

/-- Non-degenerate `Fin 2` witness at `ρ = 4` with `PaperLib.Matrix.rotGenFin2` and nonzero
forcing `b`. -/
private theorem stochastic_minimax_mse_scaled_fin2_witness :
    ∃ (A V H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → Fin 2 → ℝ),
      A ≠ 0 ∧ b ≠ 0 ∧ H ≠ 0 ∧
      ∃ (e₀ : Fin 2 → ℝ) (e : ℝ → Fin 2 → ℝ) (η : Bool → ℝ → Fin 2 → ℝ)
        (x : ℝ → Fin 2 → ℝ) (xHat : Bool → ℝ → Fin 2 → ℝ),
        InModelEllipsoid 1 (fun _ ↦ 1) 0 1 4 e₀ e ∧
        InStochasticNoiseEllipsoid rademacherMeasure (fun _ ↦ 1) 0 1 1 η ∧
        x 0 = e₀ ∧ (∀ b', xHat b' 0 = 0) ∧
        (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt x (A τ *ᵥ x τ + b τ + V τ *ᵥ e τ) τ) ∧
        (∀ b', ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (xHat b')
          (minimaxFilterRHS (A τ) (b τ) ((4 : ℝ) • 1) (H τ) 1 (H τ *ᵥ x τ + η b' τ)
            (xHat b' τ)) τ) ∧
        ∫ b', (x 1 0 - xHat b' 1 0) ^ 2 ∂rademacherMeasure = 4 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rotGenFin2
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 2 : ℝ) • I₂
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (4 : ℝ) • I₂
  let b : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, -1]
  have hP : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt P (matrixRiccatiRHS (A τ) I₂ ((4 : ℝ) • I₂⁻¹) (H τ) I₂⁻¹ (P τ)) τ := fun τ _ ↦ by
    have hrhs : matrixRiccatiRHS (A τ) I₂ ((4 : ℝ) • I₂⁻¹) (H τ) I₂⁻¹ (P τ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, H, P, I₂, rotGenFin2_apply] <;> ring
    exact hrhs.symm ▸ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const τ _
  obtain ⟨e₀, e, η, x, xHat, hm, hn, hx0, hxHat0, hx_d, hxHat_d, heq⟩ :=
    stochastic_minimax_mse_scaled_posDef_attained (G₀ := I₂) (Q₀ := I₂) (Q := fun _ ↦ I₂)
      (R := fun _ ↦ I₂) (A := A) (V := fun _ ↦ I₂) (H := H) (P := P) (b := b)
      (t₀ := 0) (t₁ := 1) (ρ := 4) (ℓ := ![1, 0]) zero_le_one (by norm_num) continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
      PosDef.one (fun _ _ ↦ PosDef.one) (fun _ _ ↦ PosDef.one) (by simp [P, I₂]) hP 0
  refine ⟨A, fun _ ↦ I₂, H, b, ?_, ?_, ?_, e₀, e, η, x, xHat, hm,
    by simpa only [I₂, inv_one] using hn, by simpa only [I₂, zero_add, one_mulVec] using hx0,
    hxHat0, hx_d, fun b' τ hτ ↦ by simpa only [P, I₂, inv_one] using hxHat_d b' τ hτ,
    by simpa [P, I₂, dotProduct, mulVec, Fin.sum_univ_two] using heq⟩
  · intro hA0; have h := congrFun (congrFun (congrFun hA0 0) 0) 1; simp [A, rotGenFin2_apply] at h
  · intro hb0; have h0 := congrFun (congrFun hb0 0) 0; simp [b] at h0
  · intro hH0; have h00 := congrFun (congrFun (congrFun hH0 0) 0) 0; simp [H, I₂] at h00

/-- Strict suboptimality witness on `Fin 1`: `P(τ) = (1 + τ)⁻¹ • 1` achieves optimal terminal
variance `P(1)_{00} = 1 / 2`, whereas zero weight `u = 0` incurs Rademacher MSE `1 > 1 / 2`. -/
private theorem stochastic_linear_estimator_suboptimal_fin1_witness :
    let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦ (1 + τ)⁻¹ • I₁
    P 0 = I₁ ∧ (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt P (matrixRiccatiRHS 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ) I₁⁻¹ I₁ I₁⁻¹ (P τ)) τ) ∧ P 1 0 0 = 1 / 2 ∧
    ∃ (e₀ : Fin 1 → ℝ) (e : ℝ → Fin 1 → ℝ) (η : Bool → ℝ → Fin 1 → ℝ) (xTilde : ℝ → Fin 1 → ℝ),
      InModelEllipsoid I₁ (fun _ ↦ I₁) 0 1 1 e₀ e ∧
      InStochasticNoiseEllipsoid rademacherMeasure (fun _ ↦ I₁⁻¹) 0 1 1 η ∧
      xTilde 0 = I₁ *ᵥ e₀ ∧ (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt xTilde
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ xTilde τ +
          (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ e τ) τ) ∧
      ∫ b', ((![1] : Fin 1 → ℝ) ⬝ᵥ xTilde 1 -
        ∫ τ in (0 : ℝ)..1, (0 : Fin 1 → ℝ) ⬝ᵥ (I₁ *ᵥ xTilde τ + η b' τ)) ^ 2
        ∂rademacherMeasure = 1 ∧ P 1 0 0 < 1 := by
  dsimp only
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦ (1 + τ)⁻¹ • I₁
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun τ hτ ↦ ?_, by simp; norm_num,
    ![1], 0, 0, fun _ ↦ ![1], ⟨aestronglyMeasurable_zero, by simp, by simp [dotProduct, mulVec]⟩,
    ⟨aestronglyMeasurable_zero, fun _ ↦ aestronglyMeasurable_zero, fun _ ↦ by simp,
      fun _ _ ↦ integrable_rademacherMeasure _, fun _ _ ↦ by simp,
      fun _ _ ↦ integrable_rademacherMeasure _, by simp, by simp⟩,
    by simp, fun τ _ ↦ by simpa using hasDerivAt_const τ (![1] : Fin 1 → ℝ),
    by rw [integral_rademacherMeasure]; simp [dotProduct]; norm_num, by simp; norm_num⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ
  have hne : 1 + τ ≠ 0 := by linarith [hτ'.1]
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hfn : (fun s : ℝ ↦ P s 0 0) = fun s ↦ (1 + s)⁻¹ := funext fun _ ↦ by simp [P, I₁]
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 τ := by simpa using (hasDerivAt_id τ).const_add 1
  rw [hfn]; convert hd1.inv hne using 1; simp; field_simp [hne]

end Witnesses

end PaperLib.Matrix
