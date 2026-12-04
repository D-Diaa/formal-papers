module

public import PaperLib.Analysis.FourierRestriction.SokhotskiPlemelj
public import PaperLib.Analysis.FourierRestriction.SurfaceFourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Regularized Resolvent Integrals and Measure-Preserving Shear Coordinates

Defines signed and symmetric regularized resolvent oscillatory integrals near a regular level
hypersurface $M = F^{-1}(0) \subset \mathbb{R}^N$, establishes measure-preserving shear coordinates
$(y, v) \mapsto \xi_0 + Q(y, \phi(y) + v)$ with smooth Hadamard factorization
$F(S(y, v)) = v\,q(y, v)$, and proves local-chart limiting absorption and $O((1+\|x\|)^{-k/2})$
decay for the principal-value limit `EuclideanSpace.shearPVLimit`.

## Main declarations

* `EuclideanSpace.signedResolventOscillatoryIntegral`,
  `EuclideanSpace.symmetricResolventOscillatoryIntegral`,
  `EuclideanSpace.symmetricResolventOscillatoryIntegral_eq_half_add`.
* `EuclideanSpace.shearMap`, `EuclideanSpace.shearHomeomorph`,
  `EuclideanSpace.integral_eq_integral_integral_shearMap`, `EuclideanSpace.shearFactor`,
  `EuclideanSpace.hadamard_shear_factorization`,
  `EuclideanSpace.norm_gradient_eq_normal_mul_sqrt_graph`.
* `EuclideanSpace.shearPVLimit`, `EuclideanSpace.local_shear_limiting_absorption`,
  `EuclideanSpace.local_shear_cauchyPV_decay`.
-/

@[expose] public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace EuclideanSpace

/-! ### Section 1: Regularized Resolvent Oscillatory Integrals -/

section Definitions

variable {N : ℕ}

/-- Regularized signed resolvent oscillatory integral:
$\int_{\mathbb{R}^N} e^{i \langle x, \xi \rangle} \frac{g(\xi)}{F(\xi) - s \varepsilon i}\,d\xi$. -/
noncomputable def signedResolventOscillatoryIntegral
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (g : EuclideanSpace ℝ (Fin N) → ℂ)
    (s ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ /
    ((F ξ : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)

/-- Regularized symmetric real-kernel resolvent oscillatory integral:
$\int_{\mathbb{R}^N} e^{i \langle x, \xi \rangle} g(\xi)
  \frac{F(\xi)}{F(\xi)^2 + \varepsilon^2}\,d\xi$. -/
noncomputable def symmetricResolventOscillatoryIntegral
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (g : EuclideanSpace ℝ (Fin N) → ℂ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ *
    (((F ξ / (F ξ ^ 2 + ε ^ 2) : ℝ) : ℂ))

theorem signedResolventOscillatoryIntegral_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ) (s ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    signedResolventOscillatoryIntegral F g s ε x =
      ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ /
        ((F ξ : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) := rfl

theorem symmetricResolventOscillatoryIntegral_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    symmetricResolventOscillatoryIntegral F g ε x =
      ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ *
        (((F ξ / (F ξ ^ 2 + ε ^ 2) : ℝ) : ℂ)) := rfl

@[simp]
theorem signedResolventOscillatoryIntegral_zero_amp (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (s ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    signedResolventOscillatoryIntegral F 0 s ε x = 0 := by
  simp [signedResolventOscillatoryIntegral_def]

@[simp]
theorem symmetricResolventOscillatoryIntegral_zero_amp (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    symmetricResolventOscillatoryIntegral F 0 ε x = 0 := by
  simp [symmetricResolventOscillatoryIntegral_def]

@[simp]
theorem signedResolventOscillatoryIntegral_const_mul (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (c : ℂ) (g : EuclideanSpace ℝ (Fin N) → ℂ) (s ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    signedResolventOscillatoryIntegral F (fun ξ ↦ c * g ξ) s ε x =
      c * signedResolventOscillatoryIntegral F g s ε x := by
  rw [signedResolventOscillatoryIntegral_def, signedResolventOscillatoryIntegral_def,
    ← integral_const_mul]; congr 1; ext ξ; ring

@[simp]
theorem symmetricResolventOscillatoryIntegral_const_mul (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (c : ℂ) (g : EuclideanSpace ℝ (Fin N) → ℂ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    symmetricResolventOscillatoryIntegral F (fun ξ ↦ c * g ξ) ε x =
      c * symmetricResolventOscillatoryIntegral F g ε x := by
  rw [symmetricResolventOscillatoryIntegral_def, symmetricResolventOscillatoryIntegral_def,
    ← integral_const_mul]; congr 1; ext ξ; ring

@[simp]
theorem signedResolventOscillatoryIntegral_smul (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (c : ℂ) (g : EuclideanSpace ℝ (Fin N) → ℂ) (s ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    signedResolventOscillatoryIntegral F (c • g) s ε x =
      c • signedResolventOscillatoryIntegral F g s ε x :=
  signedResolventOscillatoryIntegral_const_mul F c g s ε x

@[simp]
theorem symmetricResolventOscillatoryIntegral_smul (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (c : ℂ) (g : EuclideanSpace ℝ (Fin N) → ℂ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    symmetricResolventOscillatoryIntegral F (c • g) ε x =
      c • symmetricResolventOscillatoryIntegral F g ε x :=
  symmetricResolventOscillatoryIntegral_const_mul F c g ε x

@[simp]
theorem signedResolventOscillatoryIntegral_neg (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ) (s ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    signedResolventOscillatoryIntegral F (fun ξ ↦ -g ξ) s ε x =
      -signedResolventOscillatoryIntegral F g s ε x := by
  simpa using signedResolventOscillatoryIntegral_const_mul F (-1) g s ε x

@[simp]
theorem symmetricResolventOscillatoryIntegral_neg (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    symmetricResolventOscillatoryIntegral F (fun ξ ↦ -g ξ) ε x =
      -symmetricResolventOscillatoryIntegral F g ε x := by
  simpa using symmetricResolventOscillatoryIntegral_const_mul F (-1) g ε x

private lemma norm_ofReal_sub_mul_I (a b : ℝ) :
    ‖(a : ℂ) - (b : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]

private lemma ofReal_sub_mul_I_ne_zero (a : ℝ) {s ε : ℝ} (hs : s = 1 ∨ s = -1) (hε : ε ≠ 0) :
    (a : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I ≠ 0 := by
  intro h; have hi := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_mul, Complex.zero_im, zero_sub,
    neg_eq_zero] at hi
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at hi
  exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hε hi

private lemma norm_exp_I_inner (x ξ : EuclideanSpace ℝ (Fin N)) :
    ‖Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Integrability of the signed resolvent oscillatory integrand for `ε ≠ 0` and `s ∈ {1, -1}`. -/
theorem integrable_signedResolvent_integrand {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ} {s ε : ℝ} (hF : Continuous F) (hg : Integrable g volume)
    (hε : ε ≠ 0) (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ /
      ((F ξ : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)) volume := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hker : Continuous fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) /
      ((F ξ : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).div
      ((Complex.continuous_ofReal.comp hF).sub continuous_const)
      fun ξ ↦ ofReal_sub_mul_I_ne_zero (F ξ) hs hε
  have hmeas : AEStronglyMeasurable (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ /
      ((F ξ : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)) volume :=
    (hker.aestronglyMeasurable.mul hg.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ by dsimp only [Pi.mul_apply]; ring)
  refine (hg.norm.const_mul |ε|⁻¹).mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [norm_div, norm_mul, norm_exp_I_inner, one_mul,
    show (s : ℂ) * (ε : ℂ) * Complex.I = ((s * ε : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_ofReal_sub_mul_I]
  have hlb : |ε| ≤ Real.sqrt (F ξ ^ 2 + (s * ε) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs ε]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, hs2, one_mul]; linarith [sq_nonneg (F ξ)])
  calc ‖g ξ‖ / Real.sqrt (F ξ ^ 2 + (s * ε) ^ 2)
      ≤ ‖g ξ‖ / |ε| := div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hε) hlb
    _ = |ε|⁻¹ * ‖g ξ‖ := by rw [div_eq_inv_mul]

/-- Integrability of the symmetric real-kernel resolvent integrand for `ε ≠ 0`. -/
theorem integrable_symmetricResolvent_integrand {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ} {ε : ℝ} (hF : Continuous F) (hg : Integrable g volume)
    (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ *
      (((F ξ / (F ξ ^ 2 + ε ^ 2) : ℝ) : ℂ))) volume := by
  have hk_cont : Continuous fun ξ ↦ (((F ξ / (F ξ ^ 2 + ε ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hF.div (by fun_prop) fun ξ ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne')
  have hmeas : AEStronglyMeasurable (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ *
      (((F ξ / (F ξ ^ 2 + ε ^ 2) : ℝ) : ℂ))) volume :=
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).mul hk_cont.aestronglyMeasurable
  refine (hg.norm.const_mul (2 * |ε|)⁻¹).mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, norm_exp_I_inner, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε))]
  have hk_le : |F ξ| / (F ξ ^ 2 + ε ^ 2) ≤ (2 * |ε|)⁻¹ := by
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)),
      inv_mul_eq_div, le_div_iff₀ (mul_pos zero_lt_two (abs_pos.mpr hε))]
    nlinarith [sq_nonneg (|F ξ| - |ε|), sq_abs (F ξ), sq_abs ε]
  calc ‖g ξ‖ * (|F ξ| / (F ξ ^ 2 + ε ^ 2))
      ≤ ‖g ξ‖ * (2 * |ε|)⁻¹ := mul_le_mul_of_nonneg_left hk_le (norm_nonneg _)
    _ = (2 * |ε|)⁻¹ * ‖g ξ‖ := mul_comm _ _

theorem signedResolventOscillatoryIntegral_add {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℂ} {s ε : ℝ} (hF : Continuous F)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) (hε : ε ≠ 0)
    (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℝ (Fin N)) :
    signedResolventOscillatoryIntegral F (fun ξ ↦ g₁ ξ + g₂ ξ) s ε x =
      signedResolventOscillatoryIntegral F g₁ s ε x +
        signedResolventOscillatoryIntegral F g₂ s ε x := by
  rw [signedResolventOscillatoryIntegral_def, signedResolventOscillatoryIntegral_def,
    signedResolventOscillatoryIntegral_def,
    ← integral_add (integrable_signedResolvent_integrand hF hg₁ hε hs x)
      (integrable_signedResolvent_integrand hF hg₂ hε hs x)]
  congr 1; ext ξ; ring

theorem signedResolventOscillatoryIntegral_finset_sum {ι : Type*} (t : Finset ι)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {g : ι → EuclideanSpace ℝ (Fin N) → ℂ} {s ε : ℝ}
    (hF : Continuous F) (hg : ∀ i ∈ t, Integrable (g i) volume) (hε : ε ≠ 0)
    (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℝ (Fin N)) :
    signedResolventOscillatoryIntegral F (fun ξ ↦ ∑ i ∈ t, g i ξ) s ε x =
      ∑ i ∈ t, signedResolventOscillatoryIntegral F (g i) s ε x := by
  rw [signedResolventOscillatoryIntegral_def]; simp_rw [signedResolventOscillatoryIntegral_def]
  rw [← integral_finsetSum t fun i hi ↦ integrable_signedResolvent_integrand hF (hg i hi) hε hs x]
  congr 1; ext ξ; rw [Finset.mul_sum, Finset.sum_div]

theorem symmetricResolventOscillatoryIntegral_finset_sum {ι : Type*} (t : Finset ι)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {g : ι → EuclideanSpace ℝ (Fin N) → ℂ} {ε : ℝ}
    (hF : Continuous F) (hg : ∀ i ∈ t, Integrable (g i) volume) (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    symmetricResolventOscillatoryIntegral F (fun ξ ↦ ∑ i ∈ t, g i ξ) ε x =
      ∑ i ∈ t, symmetricResolventOscillatoryIntegral F (g i) ε x := by
  rw [symmetricResolventOscillatoryIntegral_def]
  simp_rw [symmetricResolventOscillatoryIntegral_def]
  rw [← integral_finsetSum t fun i hi ↦ integrable_symmetricResolvent_integrand hF (hg i hi) hε x]
  congr 1; ext ξ; rw [Finset.mul_sum, Finset.sum_mul]

/-- Exact average identity: $I_{\mathrm{sym}}(x, \varepsilon) =
\frac{1}{2}(I_{+1}(x, \varepsilon) + I_{-1}(x, \varepsilon))$ for every $\varepsilon \ne 0$. -/
theorem symmetricResolventOscillatoryIntegral_eq_half_add {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ} {ε : ℝ} (hF : Continuous F) (hg : Integrable g volume)
    (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin N)) :
    symmetricResolventOscillatoryIntegral F g ε x =
      (1 / 2 : ℂ) * (signedResolventOscillatoryIntegral F g 1 ε x +
        signedResolventOscillatoryIntegral F g (-1) ε x) := by
  rw [symmetricResolventOscillatoryIntegral_def, signedResolventOscillatoryIntegral_def,
    signedResolventOscillatoryIntegral_def,
    ← integral_add (integrable_signedResolvent_integrand hF hg hε (.inl rfl) x)
      (integrable_signedResolvent_integrand hF hg hε (.inr rfl) x), ← integral_const_mul]
  congr 1; ext ξ; rw [← MeasureTheory.half_inv_sub_add_inv_add (F ξ) hε]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, sub_neg_eq_add,
    div_eq_mul_inv]; ring

end Definitions

/-! ### Section 2: Measure-Preserving Shear Coordinates and Hadamard Factorization -/

section ShearCoordinates

/-- Global unit-Jacobian shear map `(y, v) ↦ ξ₀ + Q (appendCoord y (ϕ y + v))`. -/
noncomputable def shearMap {N : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ) : EuclideanSpace ℝ (Fin N) :=
  ξ₀ + Q (appendCoord (N := N) p.1 (ϕ p.1 + p.2))

theorem shearMap_def {N : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ) :
    shearMap ξ₀ Q ϕ p = ξ₀ + Q (appendCoord (N := N) p.1 (ϕ p.1 + p.2)) := rfl

/-- Homeomorphism induced by `shearMap` for continuous `ϕ` (`1 ≤ N`). -/
noncomputable def shearHomeomorph {N : ℕ} (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hϕ : Continuous ϕ) :
    (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin N) where
  toFun := shearMap ξ₀ Q ϕ
  invFun ξ := (dropLastCoord (Q.symm (ξ - ξ₀)),
    (Q.symm (ξ - ξ₀)) ⟨N - 1, by omega⟩ - ϕ (dropLastCoord (Q.symm (ξ - ξ₀))))
  left_inv p := by
    ext
    · simp [shearMap_def, dropLastCoord_appendCoord]
    · simp [shearMap_def, appendCoord_apply_last hN, dropLastCoord_appendCoord]
  right_inv ξ := by
    simp only [shearMap_def, add_sub_cancel, appendCoord_dropLastCoord hN, Q.apply_symm_apply,
      add_sub_cancel]
  continuous_toFun := continuous_const.add (Q.continuous.comp ((appendCoordEquiv hN).continuous.comp
    (continuous_fst.prodMk ((hϕ.comp continuous_fst).add continuous_snd))))
  continuous_invFun := by
    have hq : Continuous fun ξ ↦ Q.symm (ξ - ξ₀) :=
      Q.symm.continuous.comp (continuous_id.sub continuous_const)
    have hdrop : Continuous fun ξ ↦ dropLastCoord (Q.symm (ξ - ξ₀)) :=
      ((appendCoordEquiv hN).symm.continuous.comp hq).fst
    have hlast : Continuous fun ξ ↦ (Q.symm (ξ - ξ₀)) (⟨N - 1, by omega⟩ : Fin N) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) ⟨N - 1, by omega⟩).comp hq
    exact hdrop.prodMk (hlast.sub (hϕ.comp hdrop))

@[simp]
theorem shearHomeomorph_apply {N : ℕ} (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hϕ : Continuous ϕ)
    (p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ) :
    shearHomeomorph hN ξ₀ Q hϕ p = shearMap ξ₀ Q ϕ p := rfl

/-- Smoothness of `shearMap` for smooth $\phi$. -/
theorem shearMap_contDiff {N : ℕ} (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ) :
    ContDiff ℝ ∞ (shearMap ξ₀ Q ϕ) := by
  have hlin : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      appendCoord (N := N) p.1 p.2) :=
    ((appendCoordL2 hN).toContinuousLinearMap.comp
      ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (N - 1)))).symm.toContinuousLinearMap
        |>.comp (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ _ ℝ)
          (ContinuousLinearMap.fst ℝ _ ℝ)))).contDiff
  exact contDiff_const.add (Q.contDiff.comp (hlin.comp (contDiff_fst.prodMk
    ((hϕ.comp contDiff_fst).add contDiff_snd))))

/-- Measure-preserving Fubini identity for `shearMap`. -/
theorem integral_eq_integral_integral_shearMap {N : ℕ} (hN : 1 ≤ N)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH : Integrable H volume) :
    ∫ ξ, H ξ = ∫ y : EuclideanSpace ℝ (Fin (N - 1)), ∫ v : ℝ, H (shearMap ξ₀ Q ϕ (y, v)) := by
  let T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (appendCoordL2 hN).trans Q
  have h1 : ∫ ξ, H ξ = ∫ z, H (ξ₀ + z) := (integral_add_left_eq_self H ξ₀).symm
  have hH_shift : Integrable (fun z ↦ H (ξ₀ + z)) volume := hH.comp_add_left ξ₀
  have h2 : ∫ z, H (ξ₀ + z) =
      ∫ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))), H (ξ₀ + T p) :=
    (T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun z ↦ H (ξ₀ + z))).symm
  have hH_T : Integrable (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ↦ H (ξ₀ + T p))
      volume := (T.measurePreserving.integrable_comp_emb T.toHomeomorph.measurableEmbedding).2
    hH_shift
  have hmp_lp := WithLp.volume_preserving_toLp (U := ℝ) (V := EuclideanSpace ℝ (Fin (N - 1)))
  have hemb_lp : MeasurableEmbedding
      (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin (N - 1)) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (N - 1)))).symm.toHomeomorph.measurableEmbedding
  have h3 : ∫ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))), H (ξ₀ + T p) =
      ∫ q : ℝ × EuclideanSpace ℝ (Fin (N - 1)), H (ξ₀ + T (WithLp.toLp 2 q)) :=
    (hmp_lp.integral_comp hemb_lp (fun p ↦ H (ξ₀ + T p))).symm
  have hH_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin (N - 1)) ↦
      H (ξ₀ + T (WithLp.toLp 2 q))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (hmp_lp.integrable_comp_emb hemb_lp).2 hH_T
  rw [h1, h2, h3, Measure.volume_eq_prod, integral_prod_symm _ hH_prod]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hT_eq : ∀ t : ℝ, H (ξ₀ + T (WithLp.toLp 2 (t, y))) =
      H (ξ₀ + Q (appendCoord (N := N) y t)) := fun t ↦ by simp [T]
  simp_rw [hT_eq]
  simpa [shearMap_def] using (integral_add_left_eq_self
    (fun v : ℝ ↦ H (ξ₀ + Q (appendCoord (N := N) y v))) (ϕ y)).symm

/-- Hadamard integral factor $q(y, v) = \int_0^1 \langle \nabla F(S(y, t v)), e_N \rangle\,dt$. -/
noncomputable def shearFactor {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪∇ F (shearMap ξ₀ Q ϕ (p.1, t * p.2)), Q (appendCoord (N := N) 0 1)⟫_ℝ

theorem shearFactor_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ) :
    shearFactor F ξ₀ Q ϕ p =
      ∫ t in (0 : ℝ)..1,
        ⟪∇ F (shearMap ξ₀ Q ϕ (p.1, t * p.2)), Q (appendCoord (N := N) 0 1)⟫_ℝ := rfl

/-- Smooth Hadamard factorization $F(S(y, v)) = v\,q(y, v)$ along shear coordinates. -/
theorem hadamard_shear_factorization {N : ℕ} (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ)
    {r₁ : ℝ} (hzero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
      F (ξ₀ + Q (appendCoord (N := N) y (ϕ y))) = 0) :
    ContDiff ℝ ∞ (shearFactor F ξ₀ Q ϕ) ∧
    (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∀ v : ℝ,
      F (shearMap ξ₀ Q ϕ (y, v)) = v * shearFactor F ξ₀ Q ϕ (y, v)) ∧
    (∀ y : EuclideanSpace ℝ (Fin (N - 1)),
      shearFactor F ξ₀ Q ϕ (y, 0) =
        ⟪∇ F (ξ₀ + Q (appendCoord (N := N) y (ϕ y))), Q (appendCoord (N := N) 0 1)⟫_ℝ) := by
  let eN : EuclideanSpace ℝ (Fin N) := Q (appendCoord (N := N) 0 1)
  have hS_cd : ContDiff ℝ ∞ (shearMap ξ₀ Q ϕ) := shearMap_contDiff hN ξ₀ Q hϕ
  have hgrad_cd : ContDiff ℝ ∞ (∇ F) := hF.gradient_right (m := ∞) (by simp)
  have hq_cd : ContDiff ℝ ∞ (shearFactor F ξ₀ Q ϕ) := by
    have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) × ℝ ↦
          ⟪∇ F (shearMap ξ₀ Q ϕ (x.1.1, x.2 * x.1.2)), eN⟫_ℝ) :=
      (hgrad_cd.comp (hS_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))))).inner ℝ contDiff_const
    exact hcomp.parametric_intervalIntegral
  refine ⟨hq_cd, fun y hy v ↦ ?_, fun y ↦ by simp [shearFactor, shearMap_def]⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ shearMap ξ₀ Q ϕ (y, t * v)
  have hγ_eq : ∀ t : ℝ, γ t = ξ₀ + Q (appendCoord (N := N) y (ϕ y)) + (t * v) • eN := fun t ↦ by
    simp only [γ, shearMap_def, eN, add_assoc]; congr 1; rw [← map_smul, ← map_add]; congr 1
    ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord_def, hi]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v • eN) t := fun t ↦ by
    rw [show γ = fun t ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y)) + (t * v) • eN from funext hγ_eq]
    exact ((by simpa using (hasDerivAt_id t).mul_const v :
      HasDerivAt (fun t : ℝ ↦ t * v) v t).smul_const eN).const_add _
  have hFγ_deriv : ∀ t : ℝ, HasDerivAt (F ∘ γ) (v * ⟪∇ F (γ t), eN⟫_ℝ) t := fun t ↦ by
    simpa [inner_smul_right, mul_comm] using
      (hF.differentiable (by simp) (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hint : IntervalIntegrable (fun t : ℝ ↦ v * ⟪∇ F (γ t), eN⟫_ℝ) volume 0 1 :=
    (continuous_const.mul ((hgrad_cd.continuous.comp (hS_cd.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)))).inner
      continuous_const)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hFγ_deriv t) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have h0 : (F ∘ γ) 0 = 0 := by simpa [γ, shearMap_def] using hzero y hy
  have h1 : (F ∘ γ) 1 = F (shearMap ξ₀ Q ϕ (y, v)) := by simp [γ]
  rw [h0, h1, sub_zero] at hftc; exact hftc.symm

/-- Surface Jacobian identity
$\|\nabla F\| = \langle \nabla F, e_N \rangle \sqrt{1 + \|\nabla\phi\|^2}$. -/
theorem norm_gradient_eq_normal_mul_sqrt_graph {N : ℕ} (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ)
    {r₁ : ℝ} (hzero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
      F (ξ₀ + Q (appendCoord (N := N) y (ϕ y))) = 0)
    {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁)
    (hq_pos : 0 < ⟪∇ F (ξ₀ + Q (appendCoord (N := N) y (ϕ y))),
      Q (appendCoord (N := N) 0 1)⟫_ℝ) :
    ‖∇ F (ξ₀ + Q (appendCoord (N := N) y (ϕ y)))‖ =
      ⟪∇ F (ξ₀ + Q (appendCoord (N := N) y (ϕ y))), Q (appendCoord (N := N) 0 1)⟫_ℝ *
        Real.sqrt (1 + ‖fderiv ℝ ϕ y‖ ^ 2) := by
  let chart : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ ξ₀ + Q (appendCoord (N := N) z (ϕ z))
  let w : EuclideanSpace ℝ (Fin N) := Q.symm (∇ F (chart y))
  have hw_last : w ⟨N - 1, by omega⟩ = ⟪∇ F (chart y), Q (appendCoord (N := N) 0 1)⟫_ℝ := by
    have h1 : ⟪w, appendCoord (N := N) 0 1⟫_ℝ = w ⟨N - 1, by omega⟩ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
      · simp [appendCoord_apply_last hN]
      · intro i _ hi
        have hlt : i.val < N - 1 := by
          have := i.isLt; have : i.val ≠ N - 1 := fun h ↦ hi (Fin.ext h); omega
        simp [appendCoord_def, hlt]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← h1, ← Q.inner_map_map, Q.apply_symm_apply]
  have hcomp_zero : (F ∘ chart) =ᶠ[𝓝 y] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz; exact hzero z hz
  have hchart_fd : HasFDerivAt chart
      ((Q.toContinuousLinearMap.comp (appendCoordL2 hN).toContinuousLinearMap).comp
        ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (N - 1)))).symm.toContinuousLinearMap
          |>.comp ((fderiv ℝ ϕ y).prod (ContinuousLinearMap.id ℝ _)))) y := by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (N - 1)) ↦ WithLp.toLp 2 (ϕ z, z))
        ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (N - 1)))).symm.toContinuousLinearMap
          |>.comp ((fderiv ℝ ϕ y).prod (ContinuousLinearMap.id ℝ _))) y :=
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (N - 1)))).symm.toContinuousLinearMap
        |>.hasFDerivAt.comp y
          ((hϕ.differentiable (by simp) y).hasFDerivAt.prodMk (hasFDerivAt_id y))
    have h1 := ((Q.toContinuousLinearMap.comp (appendCoordL2 hN).toContinuousLinearMap).hasFDerivAt
      (x := WithLp.toLp 2 (ϕ y, y))).comp y hlin
    simpa [chart, appendCoordL2_toLp] using h1.const_add ξ₀
  have hFchart_fd := (hF.differentiable (by simp) (chart y)).hasGradientAt.hasFDerivAt.comp y
    hchart_fd
  have hfd_zero : fderiv ℝ (F ∘ chart) y = 0 := by rw [hcomp_zero.fderiv_eq]; simp
  have htang : dropLastCoord w = -(w ⟨N - 1, by omega⟩) • ∇ ϕ y := by
    refine ext_inner_right ℝ fun h ↦ ?_
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ ↦ L h)
      (hFchart_fd.fderiv.symm.trans hfd_zero)
    simp only [ContinuousLinearMap.comp_apply, zero_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at h0
    have hstep2 : ⟪w, appendCoord (N := N) h (fderiv ℝ ϕ y h)⟫_ℝ = 0 := by
      rw [← Q.inner_map_map, Q.apply_symm_apply]; simpa [appendCoordL2_toLp] using h0
    have hsplit : ⟪w, appendCoord (N := N) h (fderiv ℝ ϕ y h)⟫_ℝ =
        ⟪dropLastCoord w, h⟫_ℝ + w ⟨N - 1, by omega⟩ * fderiv ℝ ϕ y h := by
      simpa [Q.symm_apply_apply, Q.inner_map_map] using
        inner_add_linearIsometryEquiv_appendCoord hN (Q w) 0 Q h (fderiv ℝ ϕ y h)
    have hgrad_ϕ : fderiv ℝ ϕ y h = ⟪∇ ϕ y, h⟫_ℝ := inner_gradient_left.symm
    rw [hsplit, hgrad_ϕ] at hstep2; rw [inner_smul_left, RCLike.conj_to_real]; linarith
  have hnorm_sq : ‖∇ F (chart y)‖ ^ 2 = (w ⟨N - 1, by omega⟩) ^ 2 * (1 + ‖fderiv ℝ ϕ y‖ ^ 2) := by
    have hwnorm : ‖∇ F (chart y)‖ = ‖w‖ := by simp [w]
    have hdecomp : ‖w‖ ^ 2 = (w ⟨N - 1, by omega⟩) ^ 2 + ‖dropLastCoord w‖ ^ 2 := by
      have h1 : ‖w‖ = ‖(appendCoordL2 hN).symm w‖ := ((appendCoordL2 hN).symm.norm_map w).symm
      rw [h1, WithLp.prod_norm_sq_eq_of_L2]; simp [appendCoordL2_symm_apply]
    have hgrad_norm : ‖∇ ϕ y‖ = ‖fderiv ℝ ϕ y‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hwnorm, hdecomp, htang, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, hgrad_norm]
    ring
  rw [← hw_last] at hq_pos ⊢
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_pos.le]

end ShearCoordinates

/-! ### Section 3: Perturbation Bound and Local Chart Limiting Absorption with Decay -/

section LocalChart

private lemma mul_abs_div_sq_add_sq_le {η v : ℝ} (hη : 0 < η) (hv : v ≠ 0) :
    η * |v| / (v ^ 2 + η ^ 2) ≤ Real.sqrt η / Real.sqrt |v| := by
  set u : ℝ := Real.sqrt |v|; set w : ℝ := Real.sqrt η
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (abs_pos.mpr hv)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hη
  have hu2 : u ^ 2 = |v| := Real.sq_sqrt (abs_nonneg v)
  have hw2 : w ^ 2 = η := Real.sq_sqrt hη.le
  have hu4 : u ^ 4 = v ^ 2 := by calc u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ = |v| ^ 2 := by rw [hu2]
    _ = v ^ 2 := sq_abs v
  have hw4 : w ^ 4 = η ^ 2 := by calc w ^ 4 = (w ^ 2) ^ 2 := by ring
    _ = η ^ 2 := by rw [hw2]
  have hkey : w * u ^ 3 ≤ u ^ 4 + w ^ 4 := by
    rcases le_total w u with hwu | huw
    · have : w * u ^ 3 ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hwu (by positivity)
      nlinarith [pow_nonneg hw_pos.le 4]
    · have : w * u ^ 3 ≤ w * w ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le huw 3) hw_pos.le
      nlinarith [pow_nonneg hu_pos.le 4]
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hη)) hu_pos]
  calc η * |v| * u = w * (w * u ^ 3) := by rw [← hw2, ← hu2]; ring
    _ ≤ w * (u ^ 4 + w ^ 4) := mul_le_mul_of_nonneg_left hkey hw_pos.le
    _ = w * (v ^ 2 + η ^ 2) := by rw [hu4, hw4]

private lemma intervalIntegrable_inv_sqrt_abs {ρ : ℝ} (hρ : 0 < ρ) :
    IntervalIntegrable (fun v : ℝ ↦ (Real.sqrt |v|)⁻¹) volume (-ρ) ρ := by
  have hpos : IntervalIntegrable (fun v : ℝ ↦ (Real.sqrt |v|)⁻¹) volume 0 ρ := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ)
      (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [uIoc_of_le hρ.le] at hv
    rw [abs_of_pos hv.1, Real.sqrt_eq_rpow, ← Real.rpow_neg hv.1.le]
  have hneg : IntervalIntegrable (fun v : ℝ ↦ (Real.sqrt |v|)⁻¹) volume (-ρ) 0 := by
    have h1 := (IntervalIntegrable.iff_comp_neg (f := fun v : ℝ ↦ (Real.sqrt |v|)⁻¹)
      (a := -ρ) (b := 0)).mpr (by simpa using hpos.symm)
    simpa [abs_neg] using h1
  exact hneg.trans hpos

private lemma norm_shear_resolvent_diff_le {q : ℝ → ℝ} {c_q M_q L_q ε s v : ℝ}
    (hcq : 0 < c_q) (hMq : c_q ≤ M_q) (hε : 0 < ε) (hs : s = 1 ∨ s = -1) (hv : v ≠ 0)
    (hq_lb : c_q ≤ q v) (hq0_lb : c_q ≤ q 0) (hq0_ub : q 0 ≤ M_q)
    (hq_lip : |q v - q 0| ≤ L_q * |v|) :
    ‖(q v : ℂ) / (((v * q v : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) -
        (1 : ℂ) / ((v : ℂ) - (s : ℂ) * ((ε / q 0 : ℝ) : ℂ) * Complex.I)‖ ≤
      (L_q * M_q / c_q ^ 2) * (Real.sqrt (ε / M_q) / Real.sqrt |v|) := by
  have hMq_pos : 0 < M_q := hcq.trans_le hMq
  have hq0_pos : 0 < q 0 := hcq.trans_le hq0_lb
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hd1_norm : ‖((v * q v : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I‖ =
      Real.sqrt ((v * q v) ^ 2 + ε ^ 2) := by
    rw [show (s : ℂ) * (ε : ℂ) * Complex.I = ((s * ε : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_ofReal_sub_mul_I, show (s * ε) ^ 2 = ε ^ 2 by rw [mul_pow, hs2, one_mul]]
  have hd2_norm : ‖(v : ℂ) - (s : ℂ) * ((ε / q 0 : ℝ) : ℂ) * Complex.I‖ =
      Real.sqrt (v ^ 2 + (ε / q 0) ^ 2) := by
    rw [show (s : ℂ) * ((ε / q 0 : ℝ) : ℂ) * Complex.I =
        ((s * (ε / q 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_ofReal_sub_mul_I, show (s * (ε / q 0)) ^ 2 = (ε / q 0) ^ 2 by rw [mul_pow, hs2, one_mul]]
  have hd1_ne := ofReal_sub_mul_I_ne_zero (v * q v) hs hε.ne'
  have hd2_ne := ofReal_sub_mul_I_ne_zero v hs (div_pos hε hq0_pos).ne'
  have halg : (q v : ℂ) / (((v * q v : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) -
      (1 : ℂ) / ((v : ℂ) - (s : ℂ) * ((ε / q 0 : ℝ) : ℂ) * Complex.I) =
      ((s : ℂ) * (ε : ℂ) * Complex.I * (((q 0 - q v) / q 0 : ℝ) : ℂ)) /
        ((((v * q v : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) *
          ((v : ℂ) - (s : ℂ) * ((ε / q 0 : ℝ) : ℂ) * Complex.I)) := by
    rw [div_sub_div _ _ hd1_ne hd2_ne]; congr 1
    have hq0_ne : (q 0 : ℂ) ≠ 0 := by exact_mod_cast hq0_pos.ne'
    push_cast; field_simp [hq0_ne]; ring
  rw [halg, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, hs1, one_mul, abs_of_pos hε, abs_div, abs_of_pos hq0_pos, abs_sub_comm,
    hd1_norm, hd2_norm]
  set η : ℝ := ε / M_q; have hη_pos : 0 < η := div_pos hε hMq_pos
  have hd1_lb : c_q * Real.sqrt (v ^ 2 + η ^ 2) ≤ Real.sqrt ((v * q v) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq hcq.le, ← Real.sqrt_mul (sq_nonneg c_q)]; refine Real.sqrt_le_sqrt ?_
    have h1 : c_q ^ 2 * v ^ 2 ≤ (v * q v) ^ 2 := by
      rw [mul_pow, mul_comm (v ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hq_lb) (sq_nonneg _)
    have h2 : c_q ^ 2 * η ^ 2 ≤ ε ^ 2 := by
      have hle : c_q * η ≤ ε := by
        dsimp [η]; rw [mul_div_assoc', div_le_iff₀ hMq_pos, mul_comm ε M_q]
        exact mul_le_mul_of_nonneg_right hMq hε.le
      simpa [mul_pow] using sq_le_sq' (by nlinarith) hle
    linarith
  have hd2_lb : Real.sqrt (v ^ 2 + η ^ 2) ≤ Real.sqrt (v ^ 2 + (ε / q 0) ^ 2) := by
    have hle : η ≤ ε / q 0 := div_le_div_of_nonneg_left hε.le hq0_pos hq0_ub
    exact Real.sqrt_le_sqrt <| add_le_add_right
      (sq_le_sq' (by nlinarith [div_pos hε hq0_pos]) hle) _
  have hden_lb : c_q * (v ^ 2 + η ^ 2) ≤
      Real.sqrt ((v * q v) ^ 2 + ε ^ 2) * Real.sqrt (v ^ 2 + (ε / q 0) ^ 2) := by
    calc c_q * (v ^ 2 + η ^ 2)
        = (c_q * Real.sqrt (v ^ 2 + η ^ 2)) * Real.sqrt (v ^ 2 + η ^ 2) := by
          rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul hd1_lb hd2_lb (by positivity) (by positivity)
  have hL_nn : 0 ≤ L_q :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hq_lip) (abs_pos.mpr hv)
  have hnum_ub : ε * (|q v - q 0| / q 0) ≤ (L_q * M_q / c_q) * (η * |v|) := by
    have h1 : |q v - q 0| / q 0 ≤ L_q * |v| / c_q :=
      (div_le_div_of_nonneg_right hq_lip hq0_pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hL_nn (abs_nonneg v)) hcq hq0_lb)
    calc ε * (|q v - q 0| / q 0) ≤ ε * (L_q * |v| / c_q) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = (L_q * M_q / c_q) * (η * |v|) := by dsimp [η]; field_simp [hMq_pos.ne', hcq.ne']
  calc ε * (|q v - q 0| / q 0) /
        (Real.sqrt ((v * q v) ^ 2 + ε ^ 2) * Real.sqrt (v ^ 2 + (ε / q 0) ^ 2))
      ≤ ((L_q * M_q / c_q) * (η * |v|)) / (c_q * (v ^ 2 + η ^ 2)) :=
        div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
    _ = (L_q * M_q / c_q ^ 2) * (η * |v| / (v ^ 2 + η ^ 2)) := by
        field_simp [hcq.ne', (add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hη_pos)).ne']
    _ ≤ (L_q * M_q / c_q ^ 2) * (Real.sqrt η / Real.sqrt |v|) :=
        mul_le_mul_of_nonneg_left (mul_abs_div_sq_add_sq_le hη_pos hv) (by positivity)

private lemma deriv_prod_snd_eq {E' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E' × ℝ → F} {y : E'} {t : ℝ}
    (hf : DifferentiableAt ℝ f (y, t)) :
    deriv (fun u : ℝ ↦ f (y, u)) t = fderiv ℝ f (y, t) ((0 : E'), (1 : ℝ)) := by
  have h1 : HasFDerivAt (fun u : ℝ ↦ (y, u)) (ContinuousLinearMap.inr ℝ E' ℝ) t :=
    (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
  simpa [Function.comp_def] using (hf.hasFDerivAt.comp t h1).hasDerivAt.deriv

private lemma norm_iteratedFDeriv_prod_fst_slice_le {E' F : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E' × ℝ → F} (hf : ContDiff ℝ ∞ f) (v : ℝ) (j : ℕ) (y : E') :
    ‖iteratedFDeriv ℝ j (fun z : E' ↦ f (z, v)) y‖ ≤ ‖iteratedFDeriv ℝ j f (y, v)‖ := by
  let inl : E' →L[ℝ] E' × ℝ := ContinuousLinearMap.inl ℝ E' ℝ
  have hinl_norm : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simp [inl, Prod.norm_def]
  let fv : E' × ℝ → F := fun p ↦ f (((0 : E'), v) + p)
  have hfv : ContDiff ℝ (j : ℕ) fv := (hf.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have hcomp : (fun z : E' ↦ f (z, v)) = fun z : E' ↦ fv (inl z) := by ext z; simp [fv, inl]
  rw [hcomp]
  refine (inl.norm_iteratedFDeriv_comp_right_le hfv y le_rfl).trans ?_
  rw [show iteratedFDeriv ℝ j fv (inl y) = iteratedFDeriv ℝ j f (y, v) by
    simpa [fv, inl] using iteratedFDeriv_comp_add_left j ((0 : E'), v) (inl y)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hinl_norm)

/-- Split-coordinate norm bound $\|x\| \le \|\mathrm{dropLast}(Q^* x)\| + |(Q^* x)_{N-1}|$. -/
theorem norm_le_norm_dropLastCoord_add_abs_last {N : ℕ} (hN : 1 ≤ N)
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ≤ ‖dropLastCoord (Q.symm x)‖ + |(Q.symm x) ⟨N - 1, by omega⟩| := by
  have h1 : ‖x‖ = ‖(appendCoordL2 hN).symm (Q.symm x)‖ := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  rw [h1]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, appendCoordL2_symm_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  rw [add_sq, sq_abs]
  nlinarith [norm_nonneg (dropLastCoord (Q.symm x)), abs_nonneg ((Q.symm x) ⟨N - 1, by omega⟩)]

/-- Principal-value oscillatory limit in shear coordinates around a local graph chart. -/
noncomputable def shearPVLimit {N : ℕ} (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (A : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → ℂ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  let x' := dropLastCoord (Q.symm x); let xN := (Q.symm x) ⟨N - 1, by omega⟩
  Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) * ∫ y : EuclideanSpace ℝ (Fin (N - 1)),
    Complex.exp (Complex.I * ((⟪x', y⟫_ℝ + xN * ϕ y : ℝ) : ℂ)) *
      cauchyPV (fun v : ℝ ↦ A (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) / (v : ℂ)) 0

theorem shearPVLimit_def {N : ℕ} (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (A : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → ℂ) (x : EuclideanSpace ℝ (Fin N)) :
    shearPVLimit hN ξ₀ Q ϕ A x =
      let x' := dropLastCoord (Q.symm x); let xN := (Q.symm x) ⟨N - 1, by omega⟩
      Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) * ∫ y : EuclideanSpace ℝ (Fin (N - 1)),
        Complex.exp (Complex.I * ((⟪x', y⟫_ℝ + xN * ϕ y : ℝ) : ℂ)) *
          cauchyPV (fun v : ℝ ↦
            A (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) / (v : ℂ)) 0 := rfl

/-- Pointwise limiting absorption ($\varepsilon \to 0^+$) for a shear-chart resolvent integral. -/
theorem local_shear_limiting_absorption {N : ℕ} (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F) {ξ₀ : EuclideanSpace ℝ (Fin N)}
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ_ext : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext)
    {r₂ ρ c_q M_q B_q : ℝ} (hρ_pos : 0 < ρ) (hcq_pos : 0 < c_q) (hMq_ge : c_q ≤ M_q)
    (hBq_nn : 0 ≤ B_q) {q : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → ℝ} (hq_cd : ContDiff ℝ ∞ q)
    (hq_lb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) r₂ ×ˢ Icc (-ρ) ρ, c_q ≤ q p)
    (hq_ub : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) r₂ ×ˢ Icc (-ρ) ρ, q p ≤ M_q)
    (hq_lip : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) r₂, ∀ v ∈ Icc (-ρ) ρ,
      |q (y, v) - q (y, 0)| ≤ B_q * |v|)
    {g : EuclideanSpace ℝ (Fin N) → ℂ} (hg_int : Integrable g volume)
    (hF_had : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₂ ×ˢ Ioo (-ρ) ρ,
      F (shearMap ξ₀ Q ϕ_ext p) = p.2 * q p)
    (hgS_supp : tsupport (g ∘ shearMap ξ₀ Q ϕ_ext) ⊆
      ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₂ ×ˢ Ioo (-ρ) ρ)
    {A : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → ℂ} (hA_cd : ContDiff ℝ ∞ A)
    (hA_def : ∀ p, A p = g (shearMap ξ₀ Q ϕ_ext p) / (q p : ℂ))
    (hA_zero : ∀ p, p ∉ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₂ ×ˢ Ioo (-ρ) ρ → A p = 0)
    (hres_sft : ∀ x : EuclideanSpace ℝ (Fin N),
      surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) x =
        Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) *
          Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ A (y, 0))
            (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun ε ↦ signedResolventOscillatoryIntegral F g s ε x) (𝓝[>] 0)
      (𝓝 (shearPVLimit hN ξ₀ Q ϕ_ext A x + (s : ℂ) * (Real.pi : ℂ) * Complex.I *
        surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) x)) := by
  let E' := EuclideanSpace ℝ (Fin (N - 1)); let S := shearMap ξ₀ Q ϕ_ext
  let box_open : Set (E' × ℝ) := ball (0 : E') r₂ ×ˢ Ioo (-ρ) ρ
  let box_closed : Set (E' × ℝ) := closedBall (0 : E') r₂ ×ˢ Icc (-ρ) ρ
  have hbox_cpt : IsCompact box_closed := (isCompact_closedBall 0 r₂).prod isCompact_Icc
  have hMq_pos : 0 < M_q := hcq_pos.trans_le hMq_ge
  have hA_supp_v : ∀ y : E', Function.support (fun v : ℝ ↦ A (y, v)) ⊆ Icc (-ρ) ρ := fun y v hv ↦ by
    by_contra hnot; exact hv (hA_zero (y, v) fun h ↦ hnot (Ioo_subset_Icc_self h.2))
  have hA_zero_cb : ∀ y : E', y ∉ closedBall (0 : E') r₂ → ∀ v : ℝ, A (y, v) = 0 :=
    fun y hy v ↦ hA_zero (y, v) fun h ↦ hy (ball_subset_closedBall h.1)
  have h01 : ‖((0 : E'), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  obtain ⟨M_A, hMA_nn, hMA⟩ :=
    ((hA_cd.of_le (by simp)).contDiffOn (s := univ)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      (n := (1 : ℕ)) isOpen_univ hbox_cpt (subset_univ _)
  have hA_bd : ∀ y ∈ closedBall (0 : E') r₂, ∀ v ∈ Icc (-ρ) ρ, ‖A (y, v)‖ ≤ M_A :=
    fun y hy v hv ↦ by simpa [norm_iteratedFDeriv_zero] using hMA 0 (by omega) (y, v) ⟨hy, hv⟩
  have hA_vderiv : ∀ y ∈ closedBall (0 : E') r₂, ∀ v ∈ Icc (-ρ) ρ,
      ‖deriv (fun u : ℝ ↦ A (y, u)) v‖ ≤ M_A := fun y hy v hv ↦ by
    rw [deriv_prod_snd_eq (hA_cd.differentiable (by simp) (y, v))]
    exact ((fderiv ℝ A (y, v)).le_opNorm ((0 : E'), (1 : ℝ))).trans (by
      rw [h01, mul_one]; simpa [norm_iteratedFDeriv_one] using hMA 1 le_rfl (y, v) ⟨hy, hv⟩)
  let x' : E' := dropLastCoord (Q.symm x); let xN : ℝ := (Q.symm x) ⟨N - 1, by omega⟩
  let phase_y : E' → ℂ := fun y ↦ Complex.exp (Complex.I * ((⟪x', y⟫_ℝ + xN * ϕ_ext y : ℝ) : ℂ))
  have hphase_y_cont : Continuous phase_y := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.inner continuous_id).add (continuous_const.mul hϕ_ext_cd.continuous))))
  have hphase_y_norm : ∀ y : E', ‖phase_y y‖ = 1 := fun y ↦ by
    dsimp [phase_y]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let b_y : E' → ℝ → ℂ := fun y v ↦ A (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ))
  have hcont_b : ∀ y : E', Continuous (b_y y) := fun y ↦
    (hA_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  let I_y : ℝ → E' → ℂ := fun ε y ↦ phase_y y * ∫ v in (-ρ)..ρ,
    b_y y v * ((q (y, v) : ℂ) / (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I))
  have hrewrite : ∀ ε : ℝ, 0 < ε → signedResolventOscillatoryIntegral F g s ε x =
      Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) * ∫ y : E', I_y ε y := fun ε hε ↦ by
    rw [signedResolventOscillatoryIntegral_def, integral_eq_integral_integral_shearMap hN ξ₀ Q
      ϕ_ext (integrable_signedResolvent_integrand hF.continuous hg_int hε.ne' hs x),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hfac : (fun v : ℝ ↦ Complex.exp (Complex.I * (⟪x, S (y, v)⟫_ℝ : ℂ)) * g (S (y, v)) /
          ((F (S (y, v)) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)) =
        fun v : ℝ ↦ Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) * (phase_y y *
          (b_y y v * ((q (y, v) : ℂ) /
            (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)))) := by
      ext v; by_cases hp : (y, v) ∈ box_open
      · have hqne : (q (y, v) : ℂ) ≠ 0 := by
          exact_mod_cast (hcq_pos.trans_le
            (hq_lb (y, v) ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩)).ne'
        dsimp only [b_y]; rw [hF_had (y, v) hp, hA_def (y, v)]
        dsimp only [S, shearMap_def, phase_y, x', xN]
        rw [inner_add_linearIsometryEquiv_appendCoord hN x ξ₀ Q y (ϕ_ext y + v)]
        have hexp : Complex.exp (Complex.I * ((⟪x, ξ₀⟫_ℝ + ⟪dropLastCoord (Q.symm x), y⟫_ℝ +
            (Q.symm x) ⟨N - 1, by omega⟩ * (ϕ_ext y + v) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * ((⟪dropLastCoord (Q.symm x), y⟫_ℝ +
              (Q.symm x) ⟨N - 1, by omega⟩ * ϕ_ext y : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Q.symm x) ⟨N - 1, by omega⟩ : ℂ) * (v : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; field_simp [hqne]
      · have hg0 : g (S (y, v)) = 0 := image_eq_zero_of_notMem_tsupport (f := g ∘ S)
          (fun h ↦ hp (hgS_supp h))
        dsimp only [S] at hg0; simp [S, b_y, hA_def, hg0]
    change ∫ v : ℝ, _ = _; rw [hfac, integral_const_mul, integral_const_mul]; congr 2
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Icc (-ρ) ρ
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      simp [b_y, show A (y, v) = 0 from by_contra fun hne ↦ hv (hA_supp_v y hne)]
  let L_b : ℝ := M_A * (1 + |xN|)
  have hb_lip : ∀ y ∈ closedBall (0 : E') r₂, ∀ t ∈ Icc (-ρ) ρ,
      ‖b_y y t - b_y y 0‖ ≤ L_b * |t| := fun y hy t ht ↦ by
    have hderiv_le : ∀ u ∈ Icc (-ρ) ρ, ‖deriv (b_y y) u‖ ≤ L_b := fun u hu ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ A (y, v)) (deriv (fun v : ℝ ↦ A (y, v)) u) u :=
        ((hA_cd.differentiable (by simp) (y, u)).comp u
          ((differentiableAt_const y).prodMk differentiableAt_id)).hasDerivAt
      have hl : HasDerivAt (fun v : ℝ ↦ Complex.I * (xN : ℂ) * (v : ℂ))
          (Complex.I * (xN : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (xN : ℂ))
      have hdb : deriv (b_y y) u = _ := (h1.mul hl.cexp).deriv
      have hexp1 : ‖Complex.exp (Complex.I * (xN : ℂ) * (u : ℂ))‖ = 1 := by
        rw [show Complex.I * (xN : ℂ) * (u : ℂ) = ((xN * u : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [hdb]
      calc ‖_ + _‖ ≤ ‖deriv (fun v ↦ A (y, v)) u * Complex.exp (Complex.I * (xN : ℂ) * (u : ℂ))‖ +
            ‖A (y, u) * (Complex.exp (Complex.I * (xN : ℂ) * (u : ℂ)) * (Complex.I * (xN : ℂ)))‖ :=
            norm_add_le _ _
        _ = ‖deriv (fun v ↦ A (y, v)) u‖ + ‖A (y, u)‖ * |xN| := by simp [hexp1, Real.norm_eq_abs]
        _ ≤ M_A + M_A * |xN| := add_le_add (hA_vderiv y hy u hu)
            (mul_le_mul_of_nonneg_right (hA_bd y hy u hu) (abs_nonneg _))
        _ = L_b := by dsimp [L_b]; ring
    have hdiff_b : ∀ u ∈ Icc (-ρ) ρ, DifferentiableAt ℝ (b_y y) u := fun u _ ↦
      ((hA_cd.differentiable (by simp) (y, u)).comp u
        ((differentiableAt_const y).prodMk differentiableAt_id)).mul
        (Complex.differentiableAt_exp.comp u
          ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt))
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le hdiff_b
      hderiv_le (convex_Icc (-ρ) ρ) ⟨by linarith, hρ_pos.le⟩ ht
  have hω_int : IntegrableOn (fun t : ℝ ↦ (L_b * t) / t) (Ioo 0 ρ) volume :=
    (integrableOn_const (C := L_b) (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun t ht ↦ by field_simp [ht.1.ne']) measurableSet_Ioo
  let I_sqrt : ℝ := ∫ v in (-ρ)..ρ, (Real.sqrt |v|)⁻¹
  have hIsqrt_nn : 0 ≤ I_sqrt :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  let C_err : ℝ := M_A * (B_q * M_q / c_q ^ 2) * I_sqrt / Real.sqrt M_q
  have hCerr_nn : 0 ≤ C_err := by positivity
  let I_main : ℝ → E' → ℂ := fun ε y ↦
    ∫ v in (-ρ)..ρ, b_y y v / ((v : ℂ) - (s : ℂ) * ((ε / q (y, 0) : ℝ) : ℂ) * Complex.I)
  have hdiff_bd : ∀ y ∈ closedBall (0 : E') r₂, ∀ ε : ℝ, 0 < ε →
      ‖(∫ v in (-ρ)..ρ, b_y y v * ((q (y, v) : ℂ) /
          (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I))) - I_main ε y‖ ≤
        C_err * Real.sqrt ε := fun y hy ε hε ↦ by
    have hcont_q : Continuous (fun v : ℝ ↦ q (y, v)) :=
      hq_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hq0_pos : 0 < q (y, 0) :=
      hcq_pos.trans_le (hq_lb (y, 0) ⟨hy, ⟨by linarith, hρ_pos.le⟩⟩)
    have hint1 : IntervalIntegrable (fun v : ℝ ↦ b_y y v * ((q (y, v) : ℂ) /
        (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I))) volume (-ρ) ρ :=
      ((hcont_b y).mul ((Complex.continuous_ofReal.comp hcont_q).div
        ((Complex.continuous_ofReal.comp (continuous_id.mul hcont_q)).sub continuous_const)
        fun v ↦ ofReal_sub_mul_I_ne_zero (v * q (y, v)) hs hε.ne')).intervalIntegrable (-ρ) ρ
    have hint2 : IntervalIntegrable (fun v : ℝ ↦ b_y y v /
        ((v : ℂ) - (s : ℂ) * ((ε / q (y, 0) : ℝ) : ℂ) * Complex.I)) volume (-ρ) ρ :=
      ((hcont_b y).div (Complex.continuous_ofReal.sub continuous_const)
        fun v ↦ ofReal_sub_mul_I_ne_zero v hs (div_pos hε hq0_pos).ne').intervalIntegrable (-ρ) ρ
    rw [show (∫ v in (-ρ)..ρ, b_y y v * ((q (y, v) : ℂ) /
          (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I))) - I_main ε y =
        ∫ v in (-ρ)..ρ, b_y y v * ((q (y, v) : ℂ) /
          (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) -
          (1 : ℂ) / ((v : ℂ) - (s : ℂ) * ((ε / q (y, 0) : ℝ) : ℂ) * Complex.I)) by
      dsimp [I_main]; rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    have hpt_ae : ∀ᵐ v ∂volume.restrict (Icc (-ρ) ρ),
        ‖b_y y v * ((q (y, v) : ℂ) /
            (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) -
            (1 : ℂ) / ((v : ℂ) - (s : ℂ) * ((ε / q (y, 0) : ℝ) : ℂ) * Complex.I))‖ ≤
          (M_A * (B_q * M_q / c_q ^ 2) * Real.sqrt (ε / M_q)) * (Real.sqrt |v|)⁻¹ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with v hv0 hv_icc
      have hb_norm : ‖b_y y v‖ ≤ M_A := by
        dsimp [b_y]; rw [norm_mul,
          show Complex.I * (xN : ℂ) * (v : ℂ) = ((xN * v : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hA_bd y hy v hv_icc
      have hdiff := norm_shear_resolvent_diff_le (q := fun u ↦ q (y, u)) hcq_pos hMq_ge hε hs
        (by simpa using hv0) (hq_lb (y, v) ⟨hy, hv_icc⟩)
        (hq_lb (y, 0) ⟨hy, ⟨by linarith, hρ_pos.le⟩⟩)
        (hq_ub (y, 0) ⟨hy, ⟨by linarith, hρ_pos.le⟩⟩) (hq_lip y hy v hv_icc)
      rw [norm_mul]
      calc ‖b_y y v‖ * _ ≤ M_A * ((B_q * M_q / c_q ^ 2) * (Real.sqrt (ε / M_q) / Real.sqrt |v|)) :=
            mul_le_mul hb_norm hdiff (norm_nonneg _) hMA_nn
        _ = _ := by rw [div_eq_mul_inv]; ring
    refine (intervalIntegral.integral_mono_ae_restrict (by linarith)
      (((hint1.sub hint2).congr fun _ _ ↦ by ring).norm)
      ((intervalIntegrable_inv_sqrt_abs hρ_pos).const_mul _) hpt_ae).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, Real.sqrt_div hε.le]; dsimp [C_err, I_sqrt]; ring
  let lim_y : E' → ℂ := fun y ↦ phase_y y *
    (cauchyPV (fun v : ℝ ↦ b_y y v / (v : ℂ)) 0 + (s : ℂ) * (Real.pi : ℂ) * Complex.I * A (y, 0))
  let C_main : ℝ := 2 * Real.pi * ((∫ t in (0 : ℝ)..ρ, (L_b * t) / t) + M_A)
  have hIy_bd : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ y : E',
      ‖I_y ε y‖ ≤ (closedBall (0 : E') r₂).indicator (fun _ ↦ C_main + C_err) y := by
    rintro ε ⟨hε0, hε1⟩ y; by_cases hy : y ∈ closedBall (0 : E') r₂
    · rw [indicator_of_mem hy]; dsimp only [I_y]; rw [norm_mul, hphase_y_norm, one_mul]
      have hq0_pos : 0 < q (y, 0) :=
        hcq_pos.trans_le (hq_lb (y, 0) ⟨hy, ⟨by linarith, hρ_pos.le⟩⟩)
      have hm := @MeasureTheory.norm_integral_div_sub_I_mul_le (b_y y) (fun t ↦ L_b * t)
        0 ρ (ε / q (y, 0)) s hρ_pos (div_pos hε0 hq0_pos) hs
        (hcont_b y).aestronglyMeasurable (by simpa using hb_lip y hy) hω_int
      have hm' : ‖I_main ε y‖ ≤ 2 * Real.pi * ((∫ t in (0 : ℝ)..ρ, L_b * t / t) + ‖b_y y 0‖) := by
        simpa only [I_main, zero_sub, zero_add, Complex.ofReal_zero, sub_zero] using hm
      have hb0_le : ‖b_y y 0‖ ≤ M_A := by
        simpa [b_y] using hA_bd y hy 0 ⟨by linarith, hρ_pos.le⟩
      have hmain_le : ‖I_main ε y‖ ≤ C_main :=
        hm'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb0_le) (by positivity))
      have htri := norm_add_le ((∫ v in (-ρ)..ρ, b_y y v * ((q (y, v) : ℂ) /
        (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I))) - I_main ε y) (I_main ε y)
      rw [sub_add_cancel] at htri
      have hsqrt1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1.le
      linarith [hdiff_bd y hy ε hε0, mul_le_mul_of_nonneg_left hsqrt1 hCerr_nn]
    · rw [indicator_of_notMem hy]; simp [I_y, b_y, hA_zero_cb y hy]
  have hlim_y : ∀ y : E', Tendsto (fun ε ↦ I_y ε y) (𝓝[>] 0) (𝓝 (lim_y y)) := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : E') r₂
    · have hq0_pos : 0 < q (y, 0) :=
        hcq_pos.trans_le (hq_lb (y, 0) ⟨hy, ⟨by linarith, hρ_pos.le⟩⟩)
      have htend0 := @MeasureTheory.tendsto_integral_div_sub_I_mul (b_y y) (fun t ↦ L_b * t)
        0 ρ s hρ_pos hs (hcont_b y).aestronglyMeasurable (by simpa using hb_lip y hy) hω_int
      have hscale : Tendsto (fun ε : ℝ ↦ ε / q (y, 0)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa [zero_div] using
          ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).div_const (q (y, 0)),
          by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact div_pos hε hq0_pos⟩
      have hind : (Icc (-ρ) ρ).indicator (fun τ : ℝ ↦ b_y y τ / (τ : ℂ)) =
          fun v : ℝ ↦ b_y y v / (v : ℂ) := by
        ext v; by_cases hv : v ∈ Icc (-ρ) ρ
        · rw [indicator_of_mem hv]
        · rw [indicator_of_notMem hv]
          simp [b_y, show A (y, v) = 0 from by_contra fun hne ↦ hv (hA_supp_v y hne)]
      have hb0 : b_y y 0 = A (y, 0) := by simp [b_y]
      have htend_main : Tendsto (fun ε : ℝ ↦ I_main ε y) (𝓝[>] 0)
          (𝓝 (cauchyPV (fun v : ℝ ↦ b_y y v / (v : ℂ)) 0 +
            (s : ℂ) * (Real.pi : ℂ) * Complex.I * A (y, 0))) := by
        have hc := htend0.comp hscale
        simp only [zero_sub, zero_add, Complex.ofReal_zero, sub_zero, hb0, hind,
          Function.comp_def] at hc; exact hc
      have htend_err : Tendsto (fun ε : ℝ ↦ (∫ v in (-ρ)..ρ, b_y y v * ((q (y, v) : ℂ) /
          (((v * q (y, v) : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I))) - I_main ε y)
          (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
          (show Tendsto (fun ε : ℝ ↦ C_err * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) by
            simpa using (tendsto_const_nhds.mul
              (Real.continuous_sqrt.tendsto 0)).mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); simpa using hdiff_bd y hy ε hε
      have hsum := htend_err.add htend_main; simp only [sub_add_cancel, zero_add] at hsum
      exact hsum.const_mul (phase_y y)
    · have hzero_y : ∀ ε, I_y ε y = 0 := fun ε ↦ by simp [I_y, b_y, hA_zero_cb y hy]
      have hlim0 : lim_y y = 0 := by
        have hb0 : (fun v : ℝ ↦ b_y y v / (v : ℂ)) = fun _ ↦ 0 := by
          ext v; simp [b_y, hA_zero_cb y hy]
        simp [lim_y, hb0, hA_zero_cb y hy, cauchyPV_const_zero]
      rw [hlim0]; simp_rw [hzero_y]; exact tendsto_const_nhds
  have hdom_int : Integrable ((closedBall (0 : E') r₂).indicator fun _ ↦ C_main + C_err) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall (0 : E') r₂).measure_lt_top.ne)
  have hmeas_Iy_pos : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (I_y ε) volume := fun ε hε ↦ by
    have hcont_int : Continuous (fun p : E' × ℝ ↦ b_y p.1 p.2 * ((q p : ℂ) /
        (((p.2 * q p : ℝ) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I))) :=
      (hA_cd.continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).mul
        ((Complex.continuous_ofReal.comp hq_cd.continuous).div
          ((Complex.continuous_ofReal.comp (continuous_snd.mul hq_cd.continuous)).sub
            continuous_const) fun p ↦ ofReal_sub_mul_I_ne_zero (p.2 * q p) hs hε.ne')
    exact (hphase_y_cont.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_int (-ρ) ρ)).aestronglyMeasurable
  have hconv_y : Tendsto (fun ε ↦ ∫ y : E', I_y ε y) (𝓝[>] 0) (𝓝 (∫ y : E', lim_y y)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hmeas_Iy_pos ε hε)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact .of_forall (hIy_bd ε hε))
      hdom_int (.of_forall hlim_y)
  have hA0_int_y : Integrable (fun y : E' ↦ phase_y y * A (y, 0)) volume :=
    (hphase_y_cont.mul (hA_cd.continuous.comp (continuous_id.prodMk continuous_const)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 r₂) fun y hy ↦ by_contra fun hnot ↦
          hy (by simp [hA_zero_cb y hnot]))
  have hlim_int : Integrable lim_y volume :=
    hdom_int.mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (f := fun ε : ℝ ↦ if 0 < ε then I_y ε else 0)
      (fun ε ↦ by split_ifs with hε; exacts [hmeas_Iy_pos ε hε, aestronglyMeasurable_zero])
      (.of_forall fun y ↦ (hlim_y y).congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); simp [hε])))
      (.of_forall fun y ↦ le_of_tendsto (hlim_y y).norm
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hIy_bd ε hε y))
  have hpv_int : Integrable (fun y : E' ↦ phase_y y *
      cauchyPV (fun v : ℝ ↦ b_y y v / (v : ℂ)) 0) volume := by
    rw [show (fun y : E' ↦ phase_y y * cauchyPV (fun v : ℝ ↦ b_y y v / (v : ℂ)) 0) =
      fun y ↦ lim_y y - ((s : ℂ) * (Real.pi : ℂ) * Complex.I) * (phase_y y * A (y, 0)) by
        ext y; dsimp [lim_y]; ring]
    exact hlim_int.sub (hA0_int_y.const_mul _)
  have hsplit_lim : Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) * ∫ y : E', lim_y y =
      shearPVLimit hN ξ₀ Q ϕ_ext A x + (s : ℂ) * (Real.pi : ℂ) * Complex.I *
        surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) x := by
    rw [show lim_y = fun y : E' ↦ phase_y y * cauchyPV (fun v : ℝ ↦ b_y y v / (v : ℂ)) 0 +
        ((s : ℂ) * (Real.pi : ℂ) * Complex.I) * (phase_y y * A (y, 0)) by
          ext y; dsimp [lim_y]; ring,
      integral_add hpv_int (hA0_int_y.const_mul _), integral_const_mul, mul_add, hres_sft x,
      Microlocal.graphOscillatoryIntegral_def]
    simp only [smul_eq_mul, shearPVLimit, phase_y, b_y, x', xN]; ring
  rw [← hsplit_lim]
  refine (hconv_y.const_mul (Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact (hrewrite ε hε).symm

/-- Far-field oscillatory decay $O((1 + \|x\|)^{-k/2})$ for `shearPVLimit` via smooth cutoff
decomposition and Fubini. -/
theorem local_shear_cauchyPV_decay {N k : ℕ} (hN : 1 ≤ N)
    {ξ₀ : EuclideanSpace ℝ (Fin N)}
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ_ext : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext)
    {r₂ ρ r_sp : ℝ} (hr₂_pos : 0 < r₂) (hρ_pos : 0 < ρ) (hr₂_le_sp : r₂ ≤ r_sp)
    (hsp_bound : ∀ A > 0, ∃ C > 0, ∀ a : EuclideanSpace ℝ (Fin (N - 1)) → ℂ,
      ContDiff ℝ (k : ℕ) a → tsupport a ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) r_sp →
      (∀ j ≤ k, ∀ y : EuclideanSpace ℝ (Fin (N - 1)), ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
      ∀ (x' : EuclideanSpace ℝ (Fin (N - 1))) (xN : ℝ),
        ‖Microlocal.graphOscillatoryIntegral ϕ_ext a x' xN‖ ≤
          C * (1 + ‖x'‖ + |xN|) ^ (-(k : ℝ) / 2))
    {A : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → ℂ} (hA_cd : ContDiff ℝ ∞ A)
    (hA_zero : ∀ p, p ∉ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₂ ×ˢ Ioo (-ρ) ρ → A p = 0) :
    ∃ C > 0,
      (∀ x : EuclideanSpace ℝ (Fin N),
        ‖shearPVLimit hN ξ₀ Q ϕ_ext A x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) ∧
      (∀ x : EuclideanSpace ℝ (Fin N),
        ‖Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ A (y, 0))
            (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩)‖ ≤
          C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) := by
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  let box_closed : Set (E' × ℝ) := closedBall (0 : E') r₂ ×ˢ Icc (-ρ) ρ
  have hbox_cpt : IsCompact box_closed := (isCompact_closedBall 0 r₂).prod isCompact_Icc
  have hA_supp_v : ∀ y : E', Function.support (fun v : ℝ ↦ A (y, v)) ⊆ Icc (-ρ) ρ := fun y v hv ↦ by
    by_contra hnot; exact hv (hA_zero (y, v) fun h ↦ hnot (Ioo_subset_Icc_self h.2))
  have hA_zero_cb : ∀ y : E', y ∉ closedBall (0 : E') r₂ → ∀ v : ℝ, A (y, v) = 0 :=
    fun y hy v ↦ hA_zero (y, v) fun h ↦ hy (ball_subset_closedBall h.1)
  have hA_tsupp_y : ∀ v : ℝ, tsupport (fun y : E' ↦ A (y, v)) ⊆ closedBall (0 : E') r₂ := fun v ↦
    closure_minimal (fun y hy ↦ by_contra fun hnot ↦ hy (hA_zero_cb y hnot v)) isClosed_closedBall
  obtain ⟨η, hη⟩ := MeasureTheory.exists_isEvenUnitCutoff
  let H : E' × ℝ → ℂ := fun p ↦ A p - A (p.1, 0) * (MeasureTheory.cutoffScale η ρ p.2 : ℂ)
  have hH_cd : ContDiff ℝ ∞ H := hA_cd.sub ((hA_cd.comp (contDiff_fst.prodMk contDiff_const)).mul
    (Complex.ofRealCLM.contDiff.comp ((MeasureTheory.cutoffScale_contDiff hη ρ).comp contDiff_snd)))
  have hH_zero : ∀ y : E', H (y, 0) = 0 := fun y ↦ by
    simp [H, MeasureTheory.cutoffScale_eq_one hη hρ_pos
      (by simpa using (half_pos hρ_pos).le : |(0 : ℝ)| ≤ ρ / 2)]
  let B : E' × ℝ → ℂ := fun p ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ H (p.1, t * p.2) ((0 : E'), (1 : ℝ))
  have hB_cd : ContDiff ℝ ∞ B := by
    have hfd_cd : ContDiff ℝ ∞ (fun p : E' × ℝ ↦ fderiv ℝ H p ((0 : E'), (1 : ℝ))) :=
      (ContinuousLinearMap.apply ℝ ℂ ((0 : E'), (1 : ℝ))).contDiff.comp
        (hH_cd.fderiv_right (m := ∞) (by simp))
    exact (hfd_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) _).parametric_intervalIntegral
  have hB_eq_div : ∀ y : E', ∀ v : ℝ, v ≠ 0 → B (y, v) = H (y, v) / (v : ℂ) := fun y v hv ↦ by
    let γ : ℝ → E' × ℝ := fun t ↦ (y, t * v)
    have hHγ : ∀ t : ℝ, HasDerivAt (H ∘ γ) ((v : ℂ) * fderiv ℝ H (y, t * v) ((0 : E'), (1 : ℝ)))
        t := fun t ↦ by
      have hγ : HasDerivAt γ ((0 : E'), v) t := by
        simpa using ((hasFDerivAt_const y t).prodMk
          (((hasDerivAt_id t).mul_const v).hasFDerivAt)).hasDerivAt
      have hc := (hH_cd.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
      rwa [show ((0 : E'), v) = v • ((0 : E'), (1 : ℝ)) by simp, map_smul, Complex.real_smul] at hc
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (v : ℂ) * fderiv ℝ H (y, t * v) ((0 : E'), (1 : ℝ))) volume 0 1 :=
      (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ ((0 : E'), (1 : ℝ))).continuous.comp
        ((hH_cd.fderiv_right (m := ∞) (by simp)).continuous.comp
          (continuous_const.prodMk (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hHγ t) hint
    rw [intervalIntegral.integral_const_mul, show (H ∘ γ) 0 = 0 by simpa [γ] using hH_zero y,
      show (H ∘ γ) 1 = H (y, v) by simp [γ], sub_zero] at hftc
    exact eq_div_of_mul_eq (by exact_mod_cast hv) (by rw [mul_comm]; exact hftc)
  have hB_tsupp_y : ∀ v : ℝ, tsupport (fun y : E' ↦ B (y, v)) ⊆ closedBall (0 : E') r₂ := fun v ↦ by
    refine closure_minimal (fun y hy ↦ by_contra fun hnot ↦ hy ?_) isClosed_closedBall
    have hfd0 : ∀ t : ℝ, fderiv ℝ H (y, t * v) ((0 : E'), (1 : ℝ)) = 0 := fun t ↦ by
      have hev : H =ᶠ[𝓝 (y, t * v)] 0 := by
        filter_upwards [(isClosed_closedBall.isOpen_compl.prod isOpen_univ).mem_nhds
          ⟨hnot, mem_univ _⟩] with z hz
        have hz0 : A z = 0 := hA_zero_cb z.1 hz.1 z.2; simp [H, hz0, hA_zero_cb z.1 hz.1]
      rw [hev.fderiv_eq]; simp
    simp [B, hfd0]
  obtain ⟨M_A0, _, hMA0⟩ :=
    ((hA_cd.of_le (by simp)).contDiffOn (s := univ)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      (n := (k : ℕ)) isOpen_univ hbox_cpt (subset_univ _)
  obtain ⟨M_B, _, hMB⟩ :=
    ((hB_cd.of_le (by simp)).contDiffOn (s := univ)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      (n := (k : ℕ)) isOpen_univ hbox_cpt (subset_univ _)
  let M_jet : ℝ := max M_A0 M_B + 1; have hMjet_pos : 0 < M_jet := by positivity
  obtain ⟨C_sp, hCsp_pos, hCsp⟩ := hsp_bound M_jet hMjet_pos
  have hslice_decay : ∀ (G : E' × ℝ → ℂ), ContDiff ℝ ∞ G →
      (∀ v, tsupport (fun y ↦ G (y, v)) ⊆ closedBall (0 : E') r₂) →
      (∀ j ≤ k, ∀ p ∈ box_closed, ‖iteratedFDeriv ℝ j G p‖ ≤ M_jet) →
      ∀ v ∈ Icc (-ρ) ρ, ∀ x : EuclideanSpace ℝ (Fin N),
        ‖Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ G (y, v))
            (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩)‖ ≤
          C_sp * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := fun G hG_cd hG_supp hG_bd v hv x ↦ by
    have hjet : ∀ j ≤ k, ∀ y : E', ‖iteratedFDeriv ℝ j (fun z : E' ↦ G (z, v)) y‖ ≤ M_jet := by
      intro j hj y; by_cases hy : y ∈ closedBall (0 : E') r₂
      · exact (norm_iteratedFDeriv_prod_fst_slice_le hG_cd v j y).trans (hG_bd j hj (y, v) ⟨hy, hv⟩)
      · have hev : (fun z : E' ↦ G (z, v)) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℂ)) := by
          filter_upwards [(isClosed_tsupport (fun z : E' ↦ G (z, v))).isOpen_compl.mem_nhds
            (fun h ↦ hy (hG_supp v h))] with z hz
          exact image_eq_zero_of_notMem_tsupport (f := fun z : E' ↦ G (z, v)) hz
        rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]; simp [hMjet_pos.le]
    have h1 := hCsp (fun y ↦ G (y, v)) ((hG_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
      (by simp)) ((hG_supp v).trans (closedBall_subset_closedBall hr₂_le_sp)) hjet
      (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩)
    have hnorm := norm_le_norm_dropLastCoord_add_abs_last hN Q x
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)) hCsp_pos.le)
  have hA0_decay := hslice_decay A hA_cd hA_tsupp_y (fun j hj p hp ↦ (hMA0 j hj p hp).trans
    ((le_max_left _ _).trans (by dsimp [M_jet]; linarith))) 0 ⟨by linarith, hρ_pos.le⟩
  have hB_decay := hslice_decay B hB_cd hB_tsupp_y (fun j hj p hp ↦ (hMB j hj p hp).trans
    ((le_max_right _ _).trans (by dsimp [M_jet]; linarith)))
  let C_tot : ℝ := (2 * (Real.pi + 5) + 2 * ρ + 1) * C_sp
  refine ⟨C_tot, by positivity, fun x ↦ ?_, fun x ↦ (hA0_decay x).trans (mul_le_mul_of_nonneg_right
    (by dsimp [C_tot]; nlinarith [Real.pi_pos, hρ_pos, hCsp_pos]) (by positivity))⟩
  let x' : E' := dropLastCoord (Q.symm x); let xN : ℝ := (Q.symm x) ⟨N - 1, by omega⟩
  let phase_y : E' → ℂ := fun y ↦ Complex.exp (Complex.I * ((⟪x', y⟫_ℝ + xN * ϕ_ext y : ℝ) : ℂ))
  let K : ℂ := cauchyPV (fun v : ℝ ↦ (MeasureTheory.cutoffScale η ρ v : ℂ) *
    Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) / (v : ℂ)) 0
  have hpv_decomp : ∀ y : E',
      cauchyPV (fun v : ℝ ↦ A (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) / (v : ℂ)) 0 =
        A (y, 0) * K + ∫ v in (-ρ)..ρ, B (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) :=
    fun y ↦ by
      have hAy_cd : ContDiff ℝ 1 (fun v : ℝ ↦ A (y, v)) :=
        (hA_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      rw [MeasureTheory.cauchyPV_oscillatory_div_of_contDiff_eq hη hρ_pos hAy_cd (hA_supp_v y) xN]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with v hv _
      rw [hB_eq_div y v (by simpa using hv)]
  have hcont_Bprod : Continuous (fun p : E' × ℝ ↦
      phase_y p.1 * (B p * Complex.exp (Complex.I * (xN : ℂ) * (p.2 : ℂ)))) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.inner continuous_fst).add (continuous_const.mul
        (hϕ_ext_cd.continuous.comp continuous_fst)))))).mul
      (hB_cd.continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
  have hInt_prod : Integrable (fun p : E' × ℝ ↦
      phase_y p.1 * (B p * Complex.exp (Complex.I * (xN : ℂ) * (p.2 : ℂ))))
      (volume.prod (volume.restrict (Ioc (-ρ) ρ))) := by
    have hmeas_box : (volume.prod (volume.restrict (Ioc (-ρ) ρ))) box_closed < (⊤ : ℝ≥0∞) := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
      exact ENNReal.mul_lt_top (isCompact_closedBall (0 : E') r₂).measure_lt_top
        ((measure_mono inter_subset_left).trans_lt isCompact_Icc.measure_lt_top)
    obtain ⟨p₀, -, hp₀⟩ := hbox_cpt.exists_isMaxOn ⟨(0, 0),
      ⟨mem_closedBall_self hr₂_pos.le, ⟨by linarith, hρ_pos.le⟩⟩⟩
      (continuous_norm.comp hcont_Bprod).continuousOn
    let M_p : ℝ := ‖phase_y p₀.1 * (B p₀ * Complex.exp (Complex.I * (xN : ℂ) * (p₀.2 : ℂ)))‖
    refine ((integrable_indicator_iff (isClosed_closedBall.measurableSet.prod
      measurableSet_Icc)).mpr (integrableOn_const (C := M_p) hmeas_box.ne)).mono'
      hcont_Bprod.aestronglyMeasurable ?_
    have hae_v : ∀ᵐ p : E' × ℝ ∂(volume.prod (volume.restrict (Ioc (-ρ) ρ))),
        p.2 ∈ Ioc (-ρ) ρ := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
      exact .of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc
    filter_upwards [hae_v] with p hpv; change ‖_‖ ≤ box_closed.indicator (fun _ ↦ M_p) p
    by_cases hy : p.1 ∈ closedBall (0 : E') r₂
    · rw [indicator_of_mem (show p ∈ box_closed from ⟨hy, Ioc_subset_Icc_self hpv⟩)]
      exact hp₀ ⟨hy, Ioc_subset_Icc_self hpv⟩
    · have h0 : B p = 0 := image_eq_zero_of_notMem_tsupport (f := fun y : E' ↦ B (y, p.2))
        (fun h ↦ hy (hB_tsupp_y p.2 h))
      rw [indicator_of_notMem (show p ∉ box_closed from fun h ↦ hy h.1)]; simp [h0]
  have hA0_int_y : Integrable (fun y : E' ↦ K * (phase_y y * A (y, 0))) volume :=
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.inner continuous_id).add
        (continuous_const.mul hϕ_ext_cd.continuous))))).mul
      (hA_cd.continuous.comp (continuous_id.prodMk continuous_const))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 r₂) fun y hy ↦ by_contra fun hnot ↦
          hy (by simp [hA_zero_cb y hnot]))).const_mul K
  have hB_int_y : Integrable (fun y : E' ↦ ∫ v in (-ρ)..ρ,
      phase_y y * (B (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)))) volume := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ)]
    exact hInt_prod.integral_prod_left
  have hLsym_eq : shearPVLimit hN ξ₀ Q ϕ_ext A x = Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) *
      (K * Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ A (y, 0)) x' xN +
        ∫ v in (-ρ)..ρ, Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) *
          Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ B (y, v)) x' xN) := by
    dsimp only [shearPVLimit]; congr 1
    have hrew : (fun y : E' ↦ phase_y y * cauchyPV (fun v : ℝ ↦
          A (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) / (v : ℂ)) 0) =
        fun y : E' ↦ K * (phase_y y * A (y, 0)) + ∫ v in (-ρ)..ρ,
          phase_y y * (B (y, v) * Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ))) := by
      ext y; rw [hpv_decomp y, mul_add, ← intervalIntegral.integral_const_mul]; ring_nf
    change ∫ y : E', phase_y y * _ = _
    rw [hrew, integral_add hA0_int_y hB_int_y, integral_const_mul,
      Microlocal.graphOscillatoryIntegral_def]; simp only [smul_eq_mul]; congr 1
    simp_rw [intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ)]
    rw [MeasureTheory.integral_integral_swap hInt_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    rw [Microlocal.graphOscillatoryIntegral_def, ← integral_const_mul]
    congr 1; ext y; simp only [smul_eq_mul, phase_y]; ring
  rw [hLsym_eq, norm_mul, norm_exp_I_inner, one_mul]
  have hterm1 : ‖K * Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ A (y, 0)) x' xN‖ ≤
      2 * (Real.pi + 5) * (C_sp * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) := by
    rw [norm_mul]
    exact mul_le_mul (MeasureTheory.norm_cauchyPV_cutoffScale_exp_div_le hη hρ_pos xN)
      (hA0_decay x) (norm_nonneg _) (by positivity)
  have hterm2 : ‖∫ v in (-ρ)..ρ, Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) *
      Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ B (y, v)) x' xN‖ ≤
      2 * ρ * (C_sp * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ρ) (b := ρ)
      (f := fun v : ℝ ↦ Complex.exp (Complex.I * (xN : ℂ) * (v : ℂ)) *
        Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ B (y, v)) x' xN)
      (C := C_sp * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) fun v hv ↦ by
        rw [uIoc_of_le (by linarith)] at hv
        rw [norm_mul, show Complex.I * (xN : ℂ) * (v : ℂ) = ((xN * v : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hB_decay v (Ioc_subset_Icc_self hv) x
    rw [show ρ - -ρ = 2 * ρ by ring, abs_of_pos (by positivity)] at hbd
    exact hbd.trans_eq (mul_comm _ _)
  have hsum := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hmono : (2 * (Real.pi + 5) + 2 * ρ) * C_sp * (1 + ‖x‖) ^ (-(k : ℝ) / 2) ≤
      C_tot * (1 + ‖x‖) ^ (-(k : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (by dsimp [C_tot]; nlinarith [hCsp_pos]) (by positivity)
  linarith

end LocalChart

end EuclideanSpace
