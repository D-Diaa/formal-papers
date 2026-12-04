/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.YukawaKernelBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Single-Particle Derivative Bootstrap Machinery and Yukawa Hölder Modulus

Reusable analytic infrastructure for bootstrapping single-particle $C^\infty$ regularity and
iterated derivative bounds from Kato Lipschitz estimates:

* $C^{1, 1/2}$ modulus for Yukawa convolutions of bounded measurable functions.
* Fréchet differentiability from uniform convergence of coordinate difference quotients.
* Remainder estimate and Lipschitz modulus for iterated derivatives of scalar-vector products.
* Truncated particle distance `rDist`, single-particle derivatives `singleDeriv`, and
  `AEStronglyMeasurable` preservation for iterated single-particle derivatives.
* Parametric differentiation of dominated $C^m$ integrals on open balls.

## Main declarations

* `exists_norm_fderiv_yukawaConv_sub_le`: $C^{1, 1/2}$ Hölder modulus for
  `fderiv ℝ (yukawaConv lam g)`.
* `hasFDerivAt_of_coord_diffQuot_tendsto`: Fréchet differentiability from coordinate difference
  quotients and continuous partial derivatives.
* `smul_iteratedFDeriv_sub_lip`: $C^1$ regularity and Lipschitz derivative bound for the product
  commutator $D^m(f_1 \cdot f_2) - f_1 \cdot D^m f_2$.
* `rDist`, `singleDeriv`, `aestronglyMeasurable_indicator_singleDeriv`,
  `aestronglyMeasurable_iteratedFDeriv_of_contDiffOn`: truncated singular distance and measurability
  of single-particle iterated derivatives.
* `contDiffOn_integral_of_dominated_iteratedFDeriv`: $C^m$ regularity and differentiation under
  the integral sign for dominated parametric integrals.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section DerivativeBootstrap

/-! ### $C^{1, 1/2}$ Modulus for Bounded Measurable Yukawa Convolutions -/

/-- Unit coordinate vector `EuclideanSpace.single a 1` in $\mathbb{R}^3$ has norm `1`. -/
theorem norm_euclideanSingle (a : Fin 3) : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [EuclideanSpace.single, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  nlinarith [norm_nonneg (EuclideanSpace.single a (1 : ℝ))]

/-- Uniform $C^{1, 1/2}$ Hölder modulus for `fderiv ℝ (yukawaConv lam g)`
when `‖g‖ ≤ M` a.e. -/
theorem exists_norm_fderiv_yukawaConv_sub_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C > 0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {lam M : ℝ} (_ : 0 < lam) {g : E → F} (_ : AEStronglyMeasurable g volume)
      (_ : ∀ᵐ y, ‖g y‖ ≤ M) (x y : E),
      ‖fderiv ℝ (yukawaConv lam g) x - fderiv ℝ (yukawaConv lam g) y‖ ≤
        C * lam ^ (-1 / 2 : ℝ) * M * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  obtain ⟨C₂, hC₂⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  set C₁' := max C₁ 1; set C₂' := max C₂ 1
  set I_34 := ∫ s in Ioi (0 : ℝ), s ^ (-3 / 4 : ℝ) * Real.exp (-s)
  have hI_nn : 0 ≤ I_34 := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  set K := √(2 * C₁' * C₂') * (I_34 + 1)
  refine ⟨K, by positivity, fun {F} _ _ _ {lam M} hlam {g} hg hM x y ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hM.exists
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hy₀
  obtain ⟨_, _, hYuk⟩ := exists_hasFDerivAt_yukawaConv (E := E)
  have hder := (hYuk hlam hg hM).1
  have hD1 : ∀ {t : ℝ}, 0 < t → ∀ z : E,
      ‖fderiv ℝ (heatKernel t ⋆ g) z‖ ≤ C₁' * t ^ (-1 / 2 : ℝ) * M :=
    fun {t} ht z ↦ by
      rw [← norm_iteratedFDeriv_one]
      have h1 := hC₁ t ht; rw [Nat.cast_one] at h1
      exact (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 1 z).trans
        (mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))) hM0)
  have hD2 : ∀ {t : ℝ}, 0 < t → ∀ z : E,
      ‖fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) z‖ ≤ C₂' * t ^ (-1 : ℝ) * M :=
    fun {t} ht z ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      have h2 := hC₂ t ht
      rw [Nat.cast_ofNat, show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num] at h2
      exact (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 2 z).trans
        (mul_le_mul_of_nonneg_right
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (by positivity))) hM0)
  have hint_D : ∀ u : E, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u)
      (Ioi 0) volume :=
    fun u ↦ ((integrableOn_rpow_mul_exp_Ioi (a := -1 / 2) (c := lam ^ 2) (by norm_num)
      (sq_pos_of_pos hlam)).const_mul (C₁' * M)).mono'
      ((continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
        (aestronglyMeasurable_fderiv_heatKernel_convolution hg M hM u)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (hD1 ht u) (exp_pos _).le).trans_eq (by ring))
  rw [(hder x).fderiv, (hder y).fderiv, ← integral_sub (hint_D x) (hint_D y)]
  have hdiff_t : ∀ {t : ℝ}, 0 < t →
      ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
      √(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ) * t ^ (-3 / 4 : ℝ) :=
    fun {t} ht ↦ by
      have hA1 : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
          2 * C₁' * M * t ^ (-1 / 2 : ℝ) :=
        (norm_sub_le _ _).trans (by linarith [hD1 ht x, hD1 ht y])
      have hA2 : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
          C₂' * M * ‖x - y‖ * t ^ (-1 : ℝ) := by
        have hd_df : Differentiable ℝ (fderiv ℝ (heatKernel t ⋆ g)) :=
          (contDiff_succ_iff_fderiv.mp
            ((contDiff_heatKernel_convolution ht hM).of_le (by simp))).2.2.differentiable
            one_ne_zero
        exact (Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd_df z)
          (fun z _ ↦ hD2 ht z) convex_univ (mem_univ y) (mem_univ x)).trans_eq (by ring)
      have hrpow_t : t ^ (-1 / 2 : ℝ) * t ^ (-1 : ℝ) = (t ^ (-3 / 4 : ℝ)) ^ 2 := by
        rw [sq, ← rpow_add ht, ← rpow_add ht]; congr 1; norm_num
      have hrpow_xy : (‖x - y‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖x - y‖ := by
        rw [sq, ← rpow_add' (norm_nonneg _) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpow_one]
      have hsq : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ^ 2 ≤
          (√(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ) * t ^ (-3 / 4 : ℝ)) ^ 2 := by
        calc _ ≤ (2 * C₁' * M * t ^ (-1 / 2 : ℝ)) *
                (C₂' * M * ‖x - y‖ * t ^ (-1 : ℝ)) := by
              simpa [sq] using mul_le_mul hA1 hA2 (norm_nonneg _) (by positivity)
          _ = (√(2 * C₁' * C₂')) ^ 2 * M ^ 2 * (‖x - y‖ ^ (1 / 2 : ℝ)) ^ 2 *
                (t ^ (-3 / 4 : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), hrpow_xy, ← hrpow_t]; ring
          _ = _ := by ring
      nlinarith [norm_nonneg (fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y),
        show 0 ≤ √(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ) * t ^ (-3 / 4 : ℝ) by
          positivity]
  set c := √(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ)
  have hbound_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * (c * t ^ (-3 / 4 : ℝ))) (Ioi 0) volume :=
    ((integrableOn_rpow_mul_exp_Ioi (a := -3 / 4) (c := lam ^ 2) (by norm_num)
      (sq_pos_of_pos hlam)).const_mul c).congr (ae_of_all _ fun _ ↦ by ring)
  refine (norm_integral_le_of_norm_le hbound_int ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hdiff_t ht) (exp_pos _).le
  · have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (c * t ^ (-3 / 4 : ℝ))) =
        c * ∫ t in Ioi (0 : ℝ), t ^ (-3 / 4 : ℝ) * Real.exp (-lam ^ 2 * t) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hlam_pow : (lam ^ 2) ^ (-((-3 / 4 : ℝ) + 1)) = lam ^ (-1 / 2 : ℝ) := by
      rw [show -((-3 / 4 : ℝ) + 1) = -(1 / 4 : ℝ) by norm_num, ← rpow_natCast lam 2,
        ← rpow_mul hlam.le, Nat.cast_ofNat]; congr 1; norm_num
    rw [heq, integral_rpow_mul_exp_Ioi_eq (sq_pos_of_pos hlam), hlam_pow]
    calc c * (lam ^ (-1 / 2 : ℝ) * I_34) ≤ c * (lam ^ (-1 / 2 : ℝ) * (I_34 + 1)) := by
          gcongr; linarith
      _ = K * lam ^ (-1 / 2 : ℝ) * M * ‖x - y‖ ^ (1 / 2 : ℝ) := by dsimp [K, c]; ring

/-! ### Fréchet Differentiability from Coordinate Difference Quotients -/

/-- Fréchet differentiability of `g : ℝ³ → F` at `u₀` from uniform coordinate
difference-quotient convergence and continuous partial derivatives `g' a` at `u₀`. -/
theorem hasFDerivAt_of_coord_diffQuot_tendsto {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin 3) → F}
    {g' : Fin 3 → EuclideanSpace ℝ (Fin 3) → F} {u₀ : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}
    (hρ : 0 < ρ) (hcont : ∀ a : Fin 3, ContinuousAt (g' a) u₀)
    {η : ℝ → ℝ} (hη_tendsto : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ a : Fin 3, ∀ u ∈ ball u₀ ρ, ∀ t : ℝ, 0 < |t| → |t| < ρ →
      ‖t⁻¹ • (g (u + t • EuclideanSpace.single a (1 : ℝ)) - g u) - g' a u‖ ≤
        η |t|) :
    HasFDerivAt g (∑ a : Fin 3,
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (g' a u₀)) u₀ := by
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] F := ∑ a : Fin 3,
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' a u₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨δ₁, hδ₁, hη_lt⟩ :
      ∃ δ₁ > 0, ∀ r : ℝ, 0 < r → r < δ₁ → η r < ε / 6 := by
    rcases Metric.mem_nhdsWithin_iff.mp (hη_tendsto (Iio_mem_nhds hε6)) with
      ⟨δ₁, hδ₁, hsub⟩
    exact ⟨δ₁, hδ₁, fun r hr0 hr1 ↦
      hsub ⟨by simpa [Real.dist_eq, abs_of_pos hr0] using hr1, hr0⟩⟩
  choose δa hδa_pos hδa using fun a : Fin 3 ↦
    Metric.continuousAt_iff.mp (hcont a) (ε / 6) hε6
  set δ₂ := min (δa 0) (min (δa 1) (δa 2))
  have hδ₂_pos : 0 < δ₂ := lt_min (hδa_pos 0) (lt_min (hδa_pos 1) (hδa_pos 2))
  have hδ₂ : 0 ≤ δ₂ := hδ₂_pos.le
  have hg' : ∀ a : Fin 3, ∀ y ∈ ball u₀ δ₂, ‖g' a y - g' a u₀‖ < ε / 6 :=
    fun a y hy ↦ by
      rw [← dist_eq_norm]; rw [mem_ball] at hy
      fin_cases a
      · exact hδa 0 (hy.trans_le (min_le_left _ _))
      · exact hδa 1 (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      · exact hδa 2 (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  set δ := min (min ρ δ₁) (δ₂ / 2)
  refine Metric.mem_nhds_iff.mpr ⟨δ, by positivity, fun v hv ↦ ?_⟩
  rw [mem_ball_zero_iff] at hv
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a ↦ EuclideanSpace.single a (1 : ℝ)
  let w : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    WithLp.toLp 2 fun a : Fin 3 ↦ if (a : ℕ) < (k : ℕ) then v a else 0
  have hw0 : w 0 = 0 := by ext a; simp [w]
  have hw3 : w 3 = v := by ext a; simp [w, a.isLt]
  have hw_step : ∀ a : Fin 3, w a.succ = w a.castSucc + v a • e a := fun a ↦ by
    ext b; simp only [w, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    by_cases hba : b = a
    · subst hba; simp [Fin.val_castSucc, Fin.val_succ]
    · have hlt : ((b : ℕ) < (a : ℕ) + 1) ↔ ((b : ℕ) < (a : ℕ)) := by
        have : (b : ℕ) ≠ (a : ℕ) := fun h ↦ hba (Fin.ext h); omega
      simp [Fin.val_castSucc, Fin.val_succ, hlt, hba]
  have hw_norm : ∀ k : Fin 4, ‖w k‖ ≤ ‖v‖ := fun k ↦ by
    have hsq : ‖w k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun a _ ↦ by dsimp [w]; split_ifs <;> simp [sq_nonneg]
    nlinarith [norm_nonneg (w k), norm_nonneg v]
  have hstep_le : ∀ a : Fin 3,
      ‖g (u₀ + w a.succ) - g (u₀ + w a.castSucc) - v a • g' a u₀‖ ≤
        (ε / 3) * ‖v‖ := fun a ↦ by
    by_cases hva : v a = 0
    · rw [hw_step a, hva, zero_smul, add_zero, sub_self, zero_smul, sub_self, norm_zero]
      positivity
    · have hva_abs : 0 < |v a| := abs_pos.mpr hva
      have hva_le : |v a| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a
      have hu_mem : u₀ + w a.castSucc ∈ ball u₀ ρ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (hw_norm a.castSucc).trans_lt
          (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hu_mem2 : u₀ + w a.castSucc ∈ ball u₀ δ₂ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (hw_norm a.castSucc).trans_lt
          (hv.trans_le ((min_le_right _ _).trans (half_le_self hδ₂)))
      have hdiff : g (u₀ + w a.succ) - g (u₀ + w a.castSucc) - v a • g' a u₀ =
          v a • ((v a)⁻¹ •
              (g ((u₀ + w a.castSucc) + v a • e a) - g (u₀ + w a.castSucc)) -
            g' a (u₀ + w a.castSucc)) + v a • (g' a (u₀ + w a.castSucc) - g' a u₀) := by
        rw [hw_step a, add_assoc, smul_sub, smul_smul, mul_inv_cancel₀ hva, one_smul, smul_sub]
        abel
      rw [hdiff]
      have h1 : ‖v a • ((v a)⁻¹ •
            (g ((u₀ + w a.castSucc) + v a • e a) - g (u₀ + w a.castSucc)) -
            g' a (u₀ + w a.castSucc))‖ ≤ |v a| * (ε / 6) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hbound a _ hu_mem (v a) hva_abs
          (hva_le.trans_lt (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))))).trans
          (hη_lt _ hva_abs (hva_le.trans_lt
            (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))))).le) (abs_nonneg _)
      have h2 : ‖v a • (g' a (u₀ + w a.castSucc) - g' a u₀)‖ ≤ |v a| * (ε / 6) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg' a _ hu_mem2).le (abs_nonneg _)
      calc ‖_ + _‖ ≤ |v a| * (ε / 6) + |v a| * (ε / 6) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (ε / 3) * |v a| := by ring
        _ ≤ (ε / 3) * ‖v‖ := mul_le_mul_of_nonneg_left hva_le (by positivity)
  have htel : g (u₀ + v) - g u₀ - L v =
      ∑ a : Fin 3, (g (u₀ + w a.succ) - g (u₀ + w a.castSucc) - v a • g' a u₀) := by
    have hL : L v = ∑ a : Fin 3, v a • g' a u₀ := by simp [L, EuclideanSpace.proj]
    have h03 : g (u₀ + v) - g u₀ = g (u₀ + w 3) - g (u₀ + w 0) := by rw [hw0, add_zero, hw3]
    rw [h03, hL, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
    rw [show (Fin.castSucc 2 : Fin 4) = 2 from rfl]; abel
  change ‖g (u₀ + v) - g u₀ - L v‖ ≤ ε * ‖v‖
  rw [htel]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ hstep_le a)).trans_eq
    (by simp; ring)

/-! ### Remainder Estimate for Scalar-Product Iterated Derivatives -/

private lemma init_update_last {m : ℕ} {α : Type*} (inst : DecidableEq (Fin (m + 1)))
    (w : Fin (m + 1) → α) (z : α) :
    Fin.init (@Function.update _ _ inst w (Fin.last m) z) = Fin.init w := by
  ext k
  change (@Function.update _ _ inst w (Fin.last m) z k.castSucc) = w k.castSucc
  dsimp only [Function.update]; split_ifs with h
  · exact absurd h (Fin.castSucc_lt_last k).ne
  · rfl

private lemma update_castSucc_last {m : ℕ} {α : Type*} (inst : DecidableEq (Fin (m + 1)))
    (w : Fin (m + 1) → α) (j : Fin m) (z : α) :
    @Function.update _ _ inst w j.castSucc z (Fin.last m) = w (Fin.last m) := by
  dsimp only [Function.update]; split_ifs with h
  · exact absurd h (Fin.castSucc_lt_last j).ne.symm
  · rfl

private lemma init_update_castSucc {m : ℕ} {α : Type*} (inst : DecidableEq (Fin (m + 1)))
    (w : Fin (m + 1) → α) (j : Fin m) (z : α) :
    Fin.init (@Function.update _ _ inst w j.castSucc z) = Function.update (Fin.init w) j z := by
  ext k; by_cases hk : k = j
  · subst hk
    change (@Function.update _ _ inst w k.castSucc z k.castSucc) =
      Function.update (Fin.init w) k z k
    dsimp only [Function.update]; split_ifs <;> simp_all
  · change (@Function.update _ _ inst w j.castSucc z k.castSucc) =
      Function.update (Fin.init w) j z k
    rw [Function.update_of_ne hk]
    dsimp only [Function.update]; split_ifs with h
    · exact absurd h ((Fin.castSucc_injective m).ne hk)
    · rfl

private def insertLastProjMM (m : ℕ) (a : Fin 3) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) F where
  toFun := fun w ↦ w (Fin.last m) a • M (Fin.init w)
  map_update_add' := fun {inst} w i x y ↦ by
    by_cases hi : i = Fin.last m
    · subst hi; simp only [Function.update_self, init_update_last, PiLp.add_apply, add_smul]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin m, Fin.castSucc j = i :=
        ⟨⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))⟩,
          rfl⟩
      simp only [update_castSucc_last, init_update_castSucc, M.map_update_add, smul_add]
  map_update_smul' := fun {inst} w i c x ↦ by
    by_cases hi : i = Fin.last m
    · subst hi
      simp only [Function.update_self, init_update_last, PiLp.smul_apply, smul_eq_mul, smul_smul,
        RingHom.id_apply]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin m, Fin.castSucc j = i :=
        ⟨⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))⟩,
          rfl⟩
      simp_rw [update_castSucc_last inst, init_update_castSucc inst, RingHom.id_apply]
      rw [M.map_update_smul, smul_comm]

private lemma insertLastProjMM_norm_le (m : ℕ) (a : Fin 3) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F)
    (w : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :
    ‖insertLastProjMM m a M w‖ ≤ ‖M‖ * ∏ i : Fin (m + 1), ‖w i‖ := by
  change ‖w (Fin.last m) a • M (Fin.init w)‖ ≤ ‖M‖ * ∏ i : Fin (m + 1), ‖w i‖
  rw [norm_smul, Real.norm_eq_abs, Fin.prod_univ_castSucc]
  exact (mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w (Fin.last m)) a)
    (M.le_opNorm _) (norm_nonneg _) (norm_nonneg _)).trans_eq (by simp only [Fin.init]; ring)

private def insertLastProj (m : ℕ) (a : Fin 3) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) F :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ MultilinearMap.mkContinuous (insertLastProjMM m a M) ‖M‖
        (insertLastProjMM_norm_le m a M)
      map_add' := fun M₁ M₂ ↦ by
        ext w
        change w (Fin.last m) a • (M₁ + M₂) (Fin.init w) =
          w (Fin.last m) a • M₁ (Fin.init w) + w (Fin.last m) a • M₂ (Fin.init w)
        rw [add_apply, smul_add]
      map_smul' := fun c M ↦ by
        ext w
        change w (Fin.last m) a • (c • M) (Fin.init w) =
          c • (w (Fin.last m) a • M (Fin.init w))
        rw [smul_apply, smul_comm] }
    1 fun M ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact MultilinearMap.mkContinuous_norm_le _ (norm_nonneg M) _

private lemma norm_insertLastProj_apply_le (m : ℕ) (a : Fin 3) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F) :
    ‖insertLastProj m a M‖ ≤ ‖M‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg M) (insertLastProjMM_norm_le m a M)

/-- Coordinate basis expansion of `v : EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidean3_sum_single (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ a : Fin 3, v a • EuclideanSpace.single a (1 : ℝ) := by
  ext b; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]

private lemma iteratedFDeriv_succ_eq_sum_insertLastProj (m : ℕ) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) → F} (hh : ContDiffOn ℝ (m + 1) h (ball 0 ρ))
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ ball 0 ρ) :
    iteratedFDeriv ℝ (m + 1) h u = ∑ a : Fin 3, insertLastProj m a
      (iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ h y (EuclideanSpace.single a (1 : ℝ))) u) := by
  have hcd_fd : ContDiffAt ℝ m (fderiv ℝ h) u :=
    (hh.fderiv_of_isOpen isOpen_ball (by norm_cast)).contDiffAt (isOpen_ball.mem_nhds hu)
  ext w; rw [iteratedFDeriv_succ_apply_right, sum_apply]
  conv_lhs => rw [euclidean3_sum_single (w (Fin.last m)), map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ContinuousLinearMap.map_smul]
  refine congrArg (fun z : F ↦ w (Fin.last m) a • z) ?_
  have hev := (ContinuousLinearMap.apply ℝ F
    (EuclideanSpace.single a (1 : ℝ))).iteratedFDeriv_comp_left hcd_fd (i := m) le_rfl
  exact (congrFun (congrArg DFunLike.coe hev) (Fin.init w)).symm

private def SmulLipProp (m : ℕ) (K : ℝ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ}, 0 < ρ →
    ∀ {f₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {f₂ : EuclideanSpace ℝ (Fin 3) → F},
      ContDiffOn ℝ (m + 2) f₁ (ball 0 ρ) → ContDiffOn ℝ m f₂ (ball 0 ρ) →
      ∀ {A Bnd : ℕ → ℝ}, (∀ a, 0 ≤ A a) → (∀ b, 0 ≤ Bnd b) →
      (∀ a, a ≤ m + 2 → ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ a f₁ u‖ ≤ A a) →
      (∀ b, b ≤ m → ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ b f₂ u‖ ≤ Bnd b) →
      let R : EuclideanSpace ℝ (Fin 3) →
          ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F :=
        fun u ↦
          iteratedFDeriv ℝ m (fun y ↦ f₁ y • f₂ y) u - f₁ u • iteratedFDeriv ℝ m f₂ u
      (ContDiffOn ℝ 1 R (ball 0 ρ) ∧
        (∀ u ∈ ball 0 ρ, ‖fderiv ℝ R u‖ ≤
          K * ∑ j ∈ Finset.Ico 1 (m + 2), A j * Bnd (m + 1 - j))) ∧
      (∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
        (∀ s : ℝ, s • v ∈ ball 0 ρ →
          ‖iteratedFDeriv ℝ m f₂ (s • v) - iteratedFDeriv ℝ m f₂ 0‖ ≤ L₂ * |s|) →
        ∀ s : ℝ, s • v ∈ ball 0 ρ → ‖fderiv ℝ R (s • v) - fderiv ℝ R 0‖ ≤
          K * (‖v‖ * (∑ j ∈ Finset.Ico 2 (m + 3), A j * Bnd (m + 2 - j)) +
            (if m = 0 then 0 else A 1 * L₂)) * |s|)

private lemma smul_iteratedFDeriv_sub_lip_zero : SmulLipProp 0 0 := by
  intro F _ _ ρ _ f₁ f₂ _ _ A Bnd _ _ _ _
  have hR0 : (fun u ↦ iteratedFDeriv ℝ 0 (fun y ↦ f₁ y • f₂ y) u -
      f₁ u • iteratedFDeriv ℝ 0 f₂ u) = fun _ ↦ 0 := by
    ext u w; simp [iteratedFDeriv_zero_apply]
  refine ⟨⟨hR0 ▸ contDiffOn_const, fun u _ ↦ ?_⟩, fun {v L₂} _ _ s _ ↦ ?_⟩
  · change ‖fderiv ℝ _ u‖ ≤ _; simp [hR0]
  · rw [hR0, fderiv_const_apply, fderiv_const_apply, sub_self, norm_zero]; simp

/-- Mean-value bound `‖g (s • v) - g 0‖ ≤ C * ‖v‖ * |s|` on `ball 0 ρ`. -/
theorem mvt_norm_sub_zero_smul_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ C : ℝ} (hρ : 0 < ρ) {g : EuclideanSpace ℝ (Fin 3) → G}
    (hg : ContDiffOn ℝ 1 g (ball 0 ρ)) (hbd : ∀ u ∈ ball 0 ρ, ‖fderiv ℝ g u‖ ≤ C)
    {v : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : s • v ∈ ball 0 ρ) :
    ‖g (s • v) - g 0‖ ≤ C * ‖v‖ * |s| := by
  have hmvt :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) ρ).norm_image_sub_le_of_norm_fderivWithin_le
      (fun u hu ↦ ((hg.differentiableOn one_ne_zero u hu).differentiableAt
        (isOpen_ball.mem_nhds hu)).differentiableWithinAt)
      (fun u hu ↦ by rw [fderivWithin_of_isOpen isOpen_ball hu]; exact hbd u hu)
      (mem_ball_self hρ) hs
  simpa [sub_zero, norm_smul, Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hmvt

private lemma sum_Ico_add_one_le (a c : ℕ) (A Bnd : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hBnd : ∀ k, 0 ≤ Bnd k) :
    (∑ j ∈ Finset.Ico a (c + 1), A j * Bnd (c - j + 1)) ≤
      ∑ j ∈ Finset.Ico a (c + 2), A j * Bnd (c + 1 - j) :=
  (Finset.sum_congr rfl fun j hj ↦ by
    have := (Finset.mem_Ico.mp hj).2; congr 2; omega).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
      fun j _ _ ↦ mul_nonneg (hA j) (hBnd _))

private lemma sum_Ico_shift_eq (a c : ℕ) (A Bnd : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico a (c + 1), A (j + 1) * Bnd (c - j)) =
      ∑ k ∈ Finset.Ico (a + 1) (c + 2), A k * Bnd (c + 1 - k) :=
  Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ have hj' := Finset.mem_Ico.mp hj; Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ have hk' := Finset.mem_Ico.mp hk
      ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ have hj' := Finset.mem_Ico.mp hj; by congr 2; omega)

private lemma sum_Ico_shift_le (a c : ℕ) (A Bnd : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hBnd : ∀ k, 0 ≤ Bnd k) :
    (∑ j ∈ Finset.Ico a (c + 1), A (j + 1) * Bnd (c - j)) ≤
      ∑ k ∈ Finset.Ico a (c + 2), A k * Bnd (c + 1 - k) := by
  rw [sum_Ico_shift_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
    fun k _ _ ↦ mul_nonneg (hA k) (hBnd _)

private lemma sum_Ico_R2_lip_le (m : ℕ) (A Bnd : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hBnd : ∀ k, 0 ≤ Bnd k) {vnorm a1l2 : ℝ}
    (hvn : 0 ≤ vnorm) (h1l2 : 0 ≤ a1l2) :
    vnorm * (∑ j ∈ Finset.Ico 2 (m + 3), A (j + 1) * Bnd (m + 2 - j)) +
        (if m = 0 then 0 else A 2 * (Bnd (m + 1) * vnorm)) ≤
      vnorm * (∑ j ∈ Finset.Ico 2 (m + 4), A j * Bnd (m + 3 - j)) + a1l2 := by
  have hIco : Finset.Ico 2 (m + 4) = insert 2 (Finset.Ico 3 (m + 4)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [sum_Ico_shift_eq 2 (m + 2), hIco, Finset.sum_insert (by simp),
    show m + 3 - 2 = m + 1 by omega, mul_add]
  have hif : (if m = 0 then (0 : ℝ) else A 2 * (Bnd (m + 1) * vnorm)) ≤
      vnorm * (A 2 * Bnd (m + 1)) := by
    split_ifs <;> [exact mul_nonneg hvn (mul_nonneg (hA 2) (hBnd (m + 1)));
      linarith only [show A 2 * (Bnd (m + 1) * vnorm) = vnorm * (A 2 * Bnd (m + 1)) by ring]]
  linarith only [hif, h1l2]

private lemma sum_Ico_two_terms_le {a : ℕ} (m : ℕ) (A Bnd : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hBnd : ∀ k, 0 ≤ Bnd k) :
    A a * Bnd (m + 1) + A (a + 1) * Bnd m ≤
      ∑ j ∈ Finset.Ico a (a + m + 2), A j * Bnd (a + m + 1 - j) := by
  have h1mem : a ∈ Finset.Ico a (a + m + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h2mem : a + 1 ∈ (Finset.Ico a (a + m + 2)).erase a :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h2mem,
    show a + m + 1 - a = m + 1 by omega, show a + m + 1 - (a + 1) = m by omega]
  have hrem : 0 ≤ ∑ j ∈ ((Finset.Ico a (a + m + 2)).erase a).erase (a + 1),
      A j * Bnd (a + m + 1 - j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA j) (hBnd _)
  linarith only [hrem]

/-- If `f` is `ContDiffOn ℝ (m + 1)` on `ball 0 ρ`, then `iteratedFDeriv ℝ m f` is
`ContDiffOn ℝ 1` on `ball 0 ρ`. -/
theorem contDiffOn_iteratedFDeriv_of_succ (m : ℕ) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → F}
    (hf : ContDiffOn ℝ (m + 1) f (ball 0 ρ)) :
    ContDiffOn ℝ 1 (iteratedFDeriv ℝ m f) (ball 0 ρ) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨(hf.differentiableOn_iteratedFDerivWithin (by norm_cast; omega)
      isOpen_ball.uniqueDiffOn).congr
      (fun u hu ↦ (iteratedFDerivWithin_of_isOpen m isOpen_ball hu).symm),
    fun h ↦ absurd h (by simp), ?_⟩
  let L_L := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) F).toContinuousLinearEquiv
  exact (contDiffOn_zero (𝕜 := ℝ)).mpr ((L_L.continuous.comp_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr
      (fun u hu ↦ (iteratedFDerivWithin_of_isOpen _ isOpen_ball hu).symm))).congr
    fun u _ ↦ by ext w x; simp [L_L, iteratedFDeriv_succ_apply_left])

private lemma norm_iteratedFDeriv_eval_dir_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → F} {k m : ℕ} (hk : k ≤ m)
    (hf : ContDiffOn ℝ m (fderiv ℝ f) (ball 0 ρ))
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) {B : ℝ}
    (hB : ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ (k + 1) f u‖ ≤ B)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ ball 0 ρ) :
    ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y e) u‖ ≤ B := by
  let ev : (EuclideanSpace ℝ (Fin 3) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F e
  have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [one_mul]; exact (L.le_opNorm e).trans_eq (by rw [he, mul_one])
  have heq : iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y e) u =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) u) :=
    ev.iteratedFDeriv_comp_left (hf.contDiffAt (isOpen_ball.mem_nhds hu)) (i := k)
      (by exact_mod_cast hk)
  rw [heq]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  calc ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) u‖ ≤ 1 * B :=
        mul_le_mul hev_norm (by rw [norm_iteratedFDeriv_fderiv]; exact hB u hu)
          (norm_nonneg _) zero_le_one
    _ = B := one_mul _

private lemma smulQ_fderiv_bd_and_lip (m : ℕ) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {g₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f₂ : EuclideanSpace ℝ (Fin 3) → F} (hg₁ : ContDiffOn ℝ 2 g₁ (ball 0 ρ))
    (hf₂ : ContDiffOn ℝ (m + 1) f₂ (ball 0 ρ))
    {A₁ A₂ A₃ Bm Bm₁ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hBm : 0 ≤ Bm)
    (hBm₁ : 0 ≤ Bm₁) (h1_bd : ∀ u ∈ ball 0 ρ, ‖g₁ u‖ ≤ A₁)
    (h2_bd : ∀ u ∈ ball 0 ρ, ‖fderiv ℝ g₁ u‖ ≤ A₂)
    (h3_bd : ∀ u ∈ ball 0 ρ, ‖fderiv ℝ (fderiv ℝ g₁) u‖ ≤ A₃)
    (hb0_bd : ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ m f₂ u‖ ≤ Bm)
    (hb1_bd : ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ (m + 1) f₂ u‖ ≤ Bm₁) :
    let Q := fun u ↦ g₁ u • iteratedFDeriv ℝ m f₂ u
    (ContDiffOn ℝ 1 Q (ball 0 ρ) ∧
    (∀ u ∈ ball 0 ρ, ‖fderiv ℝ Q u‖ ≤ A₁ * Bm₁ + A₂ * Bm)) ∧
    (∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
      (∀ s : ℝ, s • v ∈ ball 0 ρ →
        ‖iteratedFDeriv ℝ (m + 1) f₂ (s • v) -
          iteratedFDeriv ℝ (m + 1) f₂ 0‖ ≤ L₂ * |s|) →
      ∀ s : ℝ, s • v ∈ ball 0 ρ →
        ‖fderiv ℝ Q (s • v) - fderiv ℝ Q 0‖ ≤
          (‖v‖ * (2 * A₂ * Bm₁ + A₃ * Bm) + A₁ * L₂) * |s|) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
  have hcd_gm := contDiffOn_iteratedFDeriv_of_succ m hf₂
  have hfdQ : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ,
      fderiv ℝ (fun y ↦ g₁ y • iteratedFDeriv ℝ m f₂ y) u =
        g₁ u • fderiv ℝ (iteratedFDeriv ℝ m f₂) u +
          (fderiv ℝ g₁ u).smulRight (iteratedFDeriv ℝ m f₂ u) := fun u hu ↦
    (((hg₁.differentiableOn (by simp) u hu).differentiableAt
      (isOpen_ball.mem_nhds hu)).hasFDerivAt.smul
      ((hcd_gm.differentiableOn one_ne_zero u hu).differentiableAt
        (isOpen_ball.mem_nhds hu)).hasFDerivAt).fderiv
  have hb_df : ∀ u ∈ ball 0 ρ, ‖fderiv ℝ (iteratedFDeriv ℝ m f₂) u‖ ≤ Bm₁ :=
    fun u hu ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hb1_bd u hu
  refine ⟨⟨(hg₁.of_le (by norm_cast)).smul hcd_gm, fun u hu ↦ ?_⟩,
    fun {v L₂} hL₂ hLip s hs ↦ ?_⟩
  · rw [hfdQ u hu]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans ((add_le_add
      (show ‖g₁ u • (fderiv ℝ (iteratedFDeriv ℝ m f₂) u) w‖ ≤
          A₁ * Bm₁ * ‖w‖ from by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (h1_bd u hu) (((fderiv ℝ _ u).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hb_df u hu) (norm_nonneg _)))
          (norm_nonneg _) hA₁).trans_eq (by ring))
      (show ‖((fderiv ℝ g₁ u) w) • iteratedFDeriv ℝ m f₂ u‖ ≤
          A₂ * Bm * ‖w‖ from by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (((fderiv ℝ g₁ u).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (h2_bd u hu) (norm_nonneg _))) (hb0_bd u hu)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))).trans_eq (by ring))
  · have hg₁_lip := mvt_norm_sub_zero_smul_le hρ (hg₁.of_le (by norm_cast)) h2_bd hs
    have hg₁'_lip := mvt_norm_sub_zero_smul_le hρ
      (hg₁.fderiv_of_isOpen isOpen_ball (by norm_cast)) h3_bd hs
    have hgm_lip := mvt_norm_sub_zero_smul_le hρ hcd_gm hb_df hs
    have hddg2 : ‖fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) -
          fderiv ℝ (iteratedFDeriv ℝ m f₂) 0‖ ≤ L₂ * |s| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
        ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun x ↦ ?_
      have heq : ((fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) -
          fderiv ℝ (iteratedFDeriv ℝ m f₂) 0) w) x =
          (iteratedFDeriv ℝ (m + 1) f₂ (s • v) - iteratedFDeriv ℝ (m + 1) f₂ 0)
            (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) w x) := by
        simp [sub_apply, iteratedFDeriv_succ_apply_left]
      have hprod : ∏ i : Fin (m + 1),
          ‖Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) w x i‖ =
            ‖w‖ * ∏ j : Fin m, ‖x j‖ := by
        rw [Fin.prod_univ_succ]; simp
      rw [heq]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by
        rw [hprod]
        exact (mul_le_mul_of_nonneg_right (hLip s hs) (by positivity)).trans_eq (by ring))
    rw [hfdQ (s • v) hs, hfdQ 0 h0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hsplit_w : ((g₁ (s • v) • fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) +
          (fderiv ℝ g₁ (s • v)).smulRight (iteratedFDeriv ℝ m f₂ (s • v))) -
        (g₁ 0 • fderiv ℝ (iteratedFDeriv ℝ m f₂) 0 +
          (fderiv ℝ g₁ 0).smulRight (iteratedFDeriv ℝ m f₂ 0))) w =
        ((g₁ (s • v) - g₁ 0) • (fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) w) +
          g₁ 0 • ((fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) -
            fderiv ℝ (iteratedFDeriv ℝ m f₂) 0) w)) +
        (((fderiv ℝ g₁ (s • v) - fderiv ℝ g₁ 0) w) •
            (iteratedFDeriv ℝ m f₂ (s • v)) +
          ((fderiv ℝ g₁ 0) w) •
            (iteratedFDeriv ℝ m f₂ (s • v) - iteratedFDeriv ℝ m f₂ 0)) := by
      ext x
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      module
    have hT1 :
        ‖(g₁ (s • v) - g₁ 0) • (fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) w)‖ ≤
        (‖v‖ * (A₂ * Bm₁)) * |s| * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hg₁_lip (((fderiv ℝ _ (s • v)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hb_df (s • v) hs) (norm_nonneg _)))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hT2 : ‖g₁ 0 • ((fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) -
          fderiv ℝ (iteratedFDeriv ℝ m f₂) 0) w)‖ ≤ (A₁ * L₂) * |s| * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (h1_bd 0 h0) (((fderiv ℝ (iteratedFDeriv ℝ m f₂) (s • v) -
        fderiv ℝ (iteratedFDeriv ℝ m f₂) 0).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hddg2 (norm_nonneg _)))
        (norm_nonneg _) hA₁).trans_eq (by ring)
    have hT3 : ‖((fderiv ℝ g₁ (s • v) - fderiv ℝ g₁ 0) w) •
          (iteratedFDeriv ℝ m f₂ (s • v))‖ ≤
        (‖v‖ * (A₃ * Bm)) * |s| * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (((fderiv ℝ g₁ (s • v) - fderiv ℝ g₁ 0).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hg₁'_lip (norm_nonneg _))) (hb0_bd (s • v) hs)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hT4 : ‖((fderiv ℝ g₁ 0) w) •
          (iteratedFDeriv ℝ m f₂ (s • v) - iteratedFDeriv ℝ m f₂ 0)‖ ≤
        (‖v‖ * (A₂ * Bm₁)) * |s| * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (((fderiv ℝ g₁ 0).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (h2_bd 0 h0) (norm_nonneg _))) hgm_lip
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hsplit_w]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
      ((add_le_add (add_le_add hT1 hT2) (add_le_add hT3 hT4)).trans_eq (by ring))

private lemma smul_iteratedFDeriv_sub_lip_step (m : ℕ) {Km : ℝ} (hKm : 0 ≤ Km)
    (ihm : SmulLipProp m Km) : SmulLipProp (m + 1) (6 * Km + 6) := by
  intro F _ _ ρ hρ f₁ f₂ hf₁ hf₂ A Bnd hA hBnd hA_bd hBnd_bd
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a ↦ EuclideanSpace.single a (1 : ℝ)
  let g₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun a y ↦ fderiv ℝ f₁ y (e a)
  let g₂ : Fin 3 → EuclideanSpace ℝ (Fin 3) → F := fun a y ↦ fderiv ℝ f₂ y (e a)
  have hcd_f₁' : ContDiffOn ℝ (m + 2 : ℕ) (fderiv ℝ f₁) (ball 0 ρ) :=
    hf₁.fderiv_of_isOpen isOpen_ball (by norm_cast)
  have hcd_f₂' : ContDiffOn ℝ (m : ℕ) (fderiv ℝ f₂) (ball 0 ρ) :=
    hf₂.fderiv_of_isOpen isOpen_ball (by norm_cast)
  have hcd_g₁ : ∀ a, ContDiffOn ℝ (m + 2 : ℕ) (g₁ a) (ball 0 ρ) := fun a ↦
    (ContinuousLinearMap.apply ℝ ℝ (e a)).contDiff.comp_contDiffOn hcd_f₁'
  have hcd_g₂ : ∀ a, ContDiffOn ℝ (m : ℕ) (g₂ a) (ball 0 ρ) := fun a ↦
    (ContinuousLinearMap.apply ℝ F (e a)).contDiff.comp_contDiffOn hcd_f₂'
  have hg₁_bd :
      ∀ a k, k ≤ m + 2 → ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (g₁ a) u‖ ≤ A (k + 1) :=
    fun a k hk u hu ↦ norm_iteratedFDeriv_eval_dir_le hk hcd_f₁' (norm_euclideanSingle a)
      (fun y hy ↦ hA_bd (k + 1) (by omega) y hy) hu
  have hg₂_bd :
      ∀ a k, k ≤ m → ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (g₂ a) u‖ ≤ Bnd (k + 1) :=
    fun a k hk u hu ↦ norm_iteratedFDeriv_eval_dir_le hk hcd_f₂' (norm_euclideanSingle a)
      (fun y hy ↦ hBnd_bd (k + 1) (by omega) y hy) hu
  have hf₁_le : ContDiffOn ℝ (m + 2 : ℕ) f₁ (ball 0 ρ) :=
    hf₁.of_le (by exact_mod_cast Nat.le_succ _)
  have hf₂_le : ContDiffOn ℝ (m : ℕ) f₂ (ball 0 ρ) :=
    hf₂.of_le (by exact_mod_cast Nat.le_succ _)
  have hcd_gm := contDiffOn_iteratedFDeriv_of_succ m hf₂
  let R₁ := fun a u ↦
    iteratedFDeriv ℝ m (fun y ↦ f₁ y • g₂ a y) u -
      f₁ u • iteratedFDeriv ℝ m (g₂ a) u
  let R₂ := fun a u ↦
    iteratedFDeriv ℝ m (fun y ↦ g₁ a y • f₂ y) u -
      g₁ a u • iteratedFDeriv ℝ m f₂ u
  let Q := fun a u ↦ g₁ a u • iteratedFDeriv ℝ m f₂ u
  have hR1 := fun a ↦ ihm hρ hf₁_le (hcd_g₂ a) hA (fun b ↦ hBnd (b + 1))
    (fun k hk ↦ hA_bd k (by omega)) (hg₂_bd a)
  have hR2 := fun a ↦ ihm hρ (hcd_g₁ a) hf₂_le (fun j ↦ hA (j + 1)) hBnd (hg₁_bd a)
    (fun b hb ↦ hBnd_bd b (by omega))
  have hQ := fun a ↦
    smulQ_fderiv_bd_and_lip m hρ ((hcd_g₁ a).of_le (by norm_cast; omega)) hf₂
      (hA 1) (hA 2) (hA 3) (hBnd m) (hBnd (m + 1))
      (fun u hu ↦ by simpa using hg₁_bd a 0 (by omega) u hu)
      (fun u hu ↦ by rw [← norm_iteratedFDeriv_one]; exact hg₁_bd a 1 (by omega) u hu)
      (fun u hu ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hg₁_bd a 2 (by omega) u hu)
      (fun u hu ↦ hBnd_bd m (Nat.le_succ m) u hu) (fun u hu ↦ hBnd_bd (m + 1) le_rfl u hu)
  have hR_eq : EqOn (fun u ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ f₁ y • f₂ y) u -
        f₁ u • iteratedFDeriv ℝ (m + 1) f₂ u)
      (fun u ↦ ∑ a : Fin 3, insertLastProj m a (R₁ a u + R₂ a u + Q a u)) (ball 0 ρ) :=
    fun u hu ↦ by
      dsimp only
      have hcd_prod : ContDiffOn ℝ (m + 1) (fun y ↦ f₁ y • f₂ y) (ball 0 ρ) :=
        (hf₁.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 1 + 2))).smul hf₂
      rw [iteratedFDeriv_succ_eq_sum_insertLastProj m hcd_prod hu,
        iteratedFDeriv_succ_eq_sum_insertLastProj m hf₂ hu, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hev : EventuallyEq (𝓝 u) (fun y ↦ fderiv ℝ (fun z ↦ f₁ z • f₂ z) y (e a))
          (fun y ↦ f₁ y • g₂ a y + g₁ a y • f₂ y) := by
        filter_upwards [isOpen_ball.mem_nhds hu] with y hy
        have hd1 :=
          (hf₁.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
        have hd2 :=
          (hf₂.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
        have hfd_smul := (hd1.hasFDerivAt.smul hd2.hasFDerivAt).fderiv
        change fderiv ℝ (fun z ↦ f₁ z • f₂ z) y = _ at hfd_smul
        rw [hfd_smul]; simp [g₁, g₂, add_comm]
      have hit_eq :
          iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ (fun z ↦ f₁ z • f₂ z) y (e a)) u =
          iteratedFDeriv ℝ m (fun y ↦ f₁ y • g₂ a y) u +
            iteratedFDeriv ℝ m (fun y ↦ g₁ a y • f₂ y) u := by
        rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
        exact iteratedFDeriv_add_apply
          (((hf₁_le.of_le (by norm_cast; omega)).smul (hcd_g₂ a)).contDiffAt
            (isOpen_ball.mem_nhds hu))
          ((((hcd_g₁ a).of_le (by norm_cast; omega)).smul hf₂_le).contDiffAt
            (isOpen_ball.mem_nhds hu))
      rw [hit_eq, ← map_smul, ← map_sub]; congr 1; dsimp only [R₁, R₂, Q]; abel
  have hfd_eq : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ,
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ (m + 1) (fun z ↦ f₁ z • f₂ z) y -
          f₁ y • iteratedFDeriv ℝ (m + 1) f₂ y) u =
        ∑ a : Fin 3, (insertLastProj m a).comp
          (fderiv ℝ (R₁ a) u + fderiv ℝ (R₂ a) u + fderiv ℝ (Q a) u) := fun u hu ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) hR_eq).fderiv_eq]
    refine (HasFDerivAt.fun_sum fun a _ ↦ (insertLastProj m a).hasFDerivAt.comp u
      ((((((hR1 a).1.1.differentiableOn one_ne_zero u hu).differentiableAt
          (isOpen_ball.mem_nhds hu)).hasFDerivAt.add
        (((hR2 a).1.1.differentiableOn one_ne_zero u hu).differentiableAt
          (isOpen_ball.mem_nhds hu)).hasFDerivAt).add
        (((hQ a).1.1.differentiableOn one_ne_zero u hu).differentiableAt
          (isOpen_ball.mem_nhds hu)).hasFDerivAt))).fderiv
  have hb : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F)
      (w : EuclideanSpace ℝ (Fin 3)) {c : ℝ}, ‖L‖ ≤ c → ‖L w‖ ≤ c * ‖w‖ :=
    fun L w {c} hLc ↦ (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hLc (norm_nonneg w))
  refine ⟨⟨(ContDiffOn.sum fun a _ ↦
      (ContinuousLinearMap.contDiff (insertLastProj m a (F := F))).comp_contDiffOn
        (((hR1 a).1.1.add (hR2 a).1.1).add (hQ a).1.1)).congr (fun u hu ↦ @hR_eq u hu),
      fun u hu ↦ ?_⟩, fun {v L₂} hL₂ hLip s hs ↦ ?_⟩
  · set S := ∑ j ∈ Finset.Ico 1 (m + 3), A j * Bnd (m + 2 - j)
    have hS1 := sum_Ico_add_one_le 1 (m + 1) A Bnd hA hBnd
    have hS2 := sum_Ico_shift_le 1 (m + 1) A Bnd hA hBnd
    have hQ_sum : A 1 * Bnd (m + 1) + A 2 * Bnd m ≤ S := by
      have h := sum_Ico_two_terms_le (a := 1) m A Bnd hA hBnd
      rwa [show 1 + m + 2 = m + 3 by omega, show 1 + m + 1 = m + 2 by omega] at h
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA j) (hBnd _)
    rw [hfd_eq u hu]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [sum_apply]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
      show ‖insertLastProj m a
            ((fderiv ℝ (R₁ a) u + fderiv ℝ (R₂ a) u + fderiv ℝ (Q a) u) w)‖ ≤
          (2 * Km + 2) * S * ‖w‖ from ?_)).trans_eq (by simp; ring)
    refine (norm_insertLastProj_apply_le m a _).trans ?_; rw [add_apply, add_apply]
    have hsum := ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add
        (hb _ w (((hR1 a).1.2 u hu).trans (mul_le_mul_of_nonneg_left hS1 hKm)))
        (hb _ w (((hR2 a).1.2 u hu).trans (mul_le_mul_of_nonneg_left hS2 hKm))))
        (hb _ w (((hQ a).1.2 u hu).trans hQ_sum)))
    calc _ ≤ (2 * Km + 1) * S * ‖w‖ := hsum.trans_eq (by ring)
      _ ≤ (2 * Km + 2) * S * ‖w‖ := by gcongr; linarith
  · have hg₂_lip : ∀ a t, t • v ∈ ball 0 ρ →
        ‖iteratedFDeriv ℝ m (g₂ a) (t • v) -
          iteratedFDeriv ℝ m (g₂ a) 0‖ ≤ L₂ * |t| :=
      fun a t ht ↦ by
        let ev : (EuclideanSpace ℝ (Fin 3) →L[ℝ] F) →L[ℝ] F :=
          ContinuousLinearMap.apply ℝ F (e a)
        have hev_ev : ∀ u ∈ ball 0 ρ, iteratedFDeriv ℝ m (g₂ a) u =
            ev.compContinuousMultilinearMap
              (iteratedFDeriv ℝ m (fderiv ℝ f₂) u) := fun u hu ↦
          ev.iteratedFDeriv_comp_left
            (hcd_f₂'.contDiffAt (isOpen_ball.mem_nhds hu)) (i := m) le_rfl
        rw [hev_ev (t • v) ht, hev_ev 0 h0]
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
        have heq_w :
            (ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ f₂) (t • v)) -
              ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ f₂) 0)) w =
            (iteratedFDeriv ℝ (m + 1) f₂ (t • v) - iteratedFDeriv ℝ (m + 1) f₂ 0)
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) w (e a)) := by
          simp [ev, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
        have hprod : ∏ i : Fin (m + 1),
            ‖Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) w (e a) i‖ =
              ∏ j : Fin m, ‖w j‖ := by
          rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [show ‖e a‖ = 1 from norm_euclideanSingle a, mul_one]
        rw [heq_w]
        exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by
          rw [hprod]
          exact mul_le_mul_of_nonneg_right (hLip t ht)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    have hLip_f2 : ∀ t, t • v ∈ ball 0 ρ →
        ‖iteratedFDeriv ℝ m f₂ (t • v) - iteratedFDeriv ℝ m f₂ 0‖ ≤
          (Bnd (m + 1) * ‖v‖) * |t| :=
      fun t ht ↦ (mvt_norm_sub_zero_smul_le hρ hcd_gm (fun u hu ↦ by
        rw [norm_fderiv_iteratedFDeriv]; exact hBnd_bd (m + 1) le_rfl u hu) ht).trans_eq (by ring)
    rw [hfd_eq (s • v) hs, hfd_eq 0 h0, ← Finset.sum_sub_distrib,
      show (if m + 1 = 0 then (0 : ℝ) else A 1 * L₂) = A 1 * L₂ by simp,
      show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega]
    set S₂ := ∑ j ∈ Finset.Ico 2 (m + 4), A j * Bnd (m + 3 - j)
    set T : ℝ := (‖v‖ * S₂ + A 1 * L₂) * |s|
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA j) (hBnd _)
    have hA1_nn : 0 ≤ A 1 * L₂ := mul_nonneg (hA 1) hL₂
    have hT_nn : 0 ≤ T := by positivity
    have hQ_sum : 2 * A 2 * Bnd (m + 1) + A 3 * Bnd m ≤ 2 * S₂ := by
      have hbase := sum_Ico_two_terms_le (a := 2) m A Bnd hA hBnd
      rw [show 2 + m + 2 = m + 4 by omega, show 2 + m + 1 = m + 3 by omega] at hbase
      linarith [hbase, mul_nonneg (hA 3) (hBnd m)]
    let dR : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F :=
      fun a ↦
        (fderiv ℝ (R₁ a) (s • v) + fderiv ℝ (R₂ a) (s • v) + fderiv ℝ (Q a) (s • v)) -
        (fderiv ℝ (R₁ a) 0 + fderiv ℝ (R₂ a) 0 + fderiv ℝ (Q a) 0)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [sum_apply, show (∑ a : Fin 3, ((insertLastProj m a).comp
          (fderiv ℝ (R₁ a) (s • v) + fderiv ℝ (R₂ a) (s • v) + fderiv ℝ (Q a) (s • v)) -
        (insertLastProj m a).comp
          (fderiv ℝ (R₁ a) 0 + fderiv ℝ (R₂ a) 0 + fderiv ℝ (Q a) 0)) w) =
        ∑ a : Fin 3, insertLastProj m a (dR a w) from Finset.sum_congr rfl fun a _ ↦ by
      rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← map_sub, sub_apply]]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
      show ‖insertLastProj m a (dR a w)‖ ≤ (2 * Km + 2) * T * ‖w‖ from ?_)).trans_eq
      (by simp [T]; ring)
    have hR1_lip : ‖fderiv ℝ (R₁ a) (s • v) - fderiv ℝ (R₁ a) 0‖ ≤ Km * T := by
      have hS := sum_Ico_add_one_le 2 (m + 2) A Bnd hA hBnd
      have hif : (if m = 0 then (0 : ℝ) else A 1 * L₂) ≤ A 1 * L₂ := by
        split_ifs; exacts [hA1_nn, le_rfl]
      exact ((hR1 a).2 hL₂ (hg₂_lip a) s hs).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS (norm_nonneg v)) hif)
          hKm) (abs_nonneg s)).trans_eq (by dsimp [T]; ring))
    have hR2_lip : ‖fderiv ℝ (R₂ a) (s • v) - fderiv ℝ (R₂ a) 0‖ ≤ Km * T :=
      ((hR2 a).2 (mul_nonneg (hBnd (m + 1)) (norm_nonneg v)) hLip_f2 s hs).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sum_Ico_R2_lip_le m A Bnd hA hBnd (norm_nonneg v) hA1_nn) hKm)
          (abs_nonneg s)).trans_eq (by dsimp [T]; ring))
    have hQ_lip : ‖fderiv ℝ (Q a) (s • v) - fderiv ℝ (Q a) 0‖ ≤ 2 * T := by
      have hcoeff : ‖v‖ * (2 * A 2 * Bnd (m + 1) + A 3 * Bnd m) + A 1 * L₂ ≤
          2 * (‖v‖ * S₂ + A 1 * L₂) := by
        linarith [mul_le_mul_of_nonneg_left hQ_sum (norm_nonneg v)]
      exact ((hQ a).2 hL₂ hLip s hs).trans ((mul_le_mul_of_nonneg_right hcoeff
        (abs_nonneg s)).trans_eq (by dsimp [T]; ring))
    have hdiff_w : dR a w = (fderiv ℝ (R₁ a) (s • v) - fderiv ℝ (R₁ a) 0) w +
        (fderiv ℝ (R₂ a) (s • v) - fderiv ℝ (R₂ a) 0) w +
        (fderiv ℝ (Q a) (s • v) - fderiv ℝ (Q a) 0) w := by
      dsimp [dR]; simp only [sub_apply, add_apply]; abel
    refine (norm_insertLastProj_apply_le m a _).trans ?_; rw [hdiff_w]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add (hb _ w hR1_lip) (hb _ w hR2_lip)) (hb _ w hQ_lip)).trans_eq
        (by ring))

/-- $C^1$ regularity, derivative bound, and Lipschitz modulus of the derivative for the
product remainder $R(u) = D^m(f_1 \cdot f_2)(u) - f_1(u) D^m f_2(u)$ on `ball 0 ρ`. -/
theorem smul_iteratedFDeriv_sub_lip (m : ℕ) :
    ∃ K ≥ 0, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ}, 0 < ρ →
      ∀ {f₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {f₂ : EuclideanSpace ℝ (Fin 3) → F},
        ContDiffOn ℝ (m + 2) f₁ (ball 0 ρ) → ContDiffOn ℝ m f₂ (ball 0 ρ) →
        ∀ {A Bnd : ℕ → ℝ}, (∀ a, 0 ≤ A a) → (∀ b, 0 ≤ Bnd b) →
        (∀ a, a ≤ m + 2 → ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ a f₁ u‖ ≤ A a) →
        (∀ b, b ≤ m → ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ b f₂ u‖ ≤ Bnd b) →
        let R : EuclideanSpace ℝ (Fin 3) →
            ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F :=
          fun u ↦
            iteratedFDeriv ℝ m (fun y ↦ f₁ y • f₂ y) u - f₁ u • iteratedFDeriv ℝ m f₂ u
        (ContDiffOn ℝ 1 R (ball 0 ρ) ∧
          (∀ u ∈ ball 0 ρ,
            ‖fderiv ℝ R u‖ ≤ K * ∑ j ∈ Finset.Ico 1 (m + 2), A j * Bnd (m + 1 - j))) ∧
        (∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
          (∀ s : ℝ, s • v ∈ ball 0 ρ →
            ‖iteratedFDeriv ℝ m f₂ (s • v) -
              iteratedFDeriv ℝ m f₂ 0‖ ≤ L₂ * |s|) →
          ∀ s : ℝ, s • v ∈ ball 0 ρ → ‖fderiv ℝ R (s • v) - fderiv ℝ R 0‖ ≤
            K * (‖v‖ * (∑ j ∈ Finset.Ico 2 (m + 3), A j * Bnd (m + 2 - j)) +
              (if m = 0 then 0 else A 1 * L₂)) * |s|) := by
  induction m with
  | zero => exact ⟨0, le_rfl, smul_iteratedFDeriv_sub_lip_zero⟩
  | succ m ih =>
    obtain ⟨Km, hKm, ihm⟩ := ih
    exact ⟨6 * Km + 6, by positivity, smul_iteratedFDeriv_sub_lip_step m hKm ihm⟩

/-! ### Truncated Particle Distance, Single-Particle Derivatives, and Measurability -/

/-- Truncated particle distance $\min(\ell_i(\mathbf{x}), 1)$. -/
def rDist {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (x : Config N) : ℝ :=
  min (particleDist R i x) 1

theorem rDist_def {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (x : Config N) :
    rDist R i x = min (particleDist R i x) 1 := by rw [rDist]

theorem rDist_nonneg {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (x : Config N) :
    0 ≤ rDist R i x :=
  le_min (particleDist_nonneg R i x) zero_le_one

theorem rDist_le_one {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (x : Config N) :
    rDist R i x ≤ 1 :=
  min_le_right _ _

theorem rDist_le_particleDist {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    (x : Config N) : rDist R i x ≤ particleDist R i x :=
  min_le_left _ _

theorem abs_rDist_sub_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    (x y : Config N) : |rDist R i x - rDist R i y| ≤ 2 * ‖x - y‖ := by
  have hmin : ∀ a b : ℝ, min a 1 - min b 1 ≤ |a - b| := fun a b ↦ by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      linarith [le_abs_self (a - b), abs_nonneg (a - b)]
  exact (abs_sub_le_iff.mpr ⟨hmin _ _, by rw [abs_sub_comm]; exact hmin _ _⟩).trans
    (abs_particleDist_sub_le R i x y)

theorem continuous_rDist {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    Continuous (rDist R i) := continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr
  fun ε hε ↦ ⟨ε / 4, by positivity, fun y hy ↦ by
    rw [Real.dist_eq]
    exact (abs_rDist_sub_le R i y x).trans_lt (by rw [dist_eq_norm] at hy; linarith)⟩

/-- Order-`m` single-particle Fréchet derivative of `G` with respect to particle `i` at `x`. -/
def singleDeriv {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Config N → F) (i : Fin N) (m : ℕ) (x : Config N) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F :=
  iteratedFDeriv ℝ m (fun u ↦ G (x + particleEmbed i u)) 0

theorem singleDeriv_def {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Config N → F) (i : Fin N) (m : ℕ) (x : Config N) :
    singleDeriv G i m x = iteratedFDeriv ℝ m (fun u ↦ G (x + particleEmbed i u)) 0 := by
  rw [singleDeriv]

theorem singleDeriv_add_particleEmbed {N : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G : Config N → F) (i : Fin N) (m : ℕ) (x : Config N)
    (u : EuclideanSpace ℝ (Fin 3)) :
    singleDeriv G i m (x + particleEmbed i u) =
      iteratedFDeriv ℝ m (fun v ↦ G (x + particleEmbed i v)) u := by
  have heq : (fun v ↦ G ((x + particleEmbed i u) + particleEmbed i v)) =
      fun v ↦ (fun w ↦ G (x + particleEmbed i w)) (v + u) := by
    ext v; rw [add_assoc, ← particleEmbed_add, add_comm v u]
  rw [singleDeriv_def, heq,
    iteratedFDeriv_comp_add_right (f := fun w ↦ G (x + particleEmbed i w)), zero_add]

/-- Measurability of `{x | 0 < r x}.indicator (singleDeriv G i k)` when `G` is continuous and
$C^m$ in the `i`-th particle on `ball 0 (r x)`. -/
theorem aestronglyMeasurable_indicator_singleDeriv {N : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Config N → F) (i : Fin N)
    (hG : Continuous G) {r : Config N → ℝ} (hr : Continuous r)
    {Lr : ℝ} (hr_lip : ∀ x y, |r x - r y| ≤ Lr * ‖x - y‖) {m : ℕ}
    (hcd : ∀ x, 0 < r x →
      ContDiffOn ℝ m (fun u ↦ G (x + particleEmbed i u)) (ball 0 (r x))) :
    ∀ k ≤ m,
      AEStronglyMeasurable ({x : Config N | 0 < r x}.indicator (singleDeriv G i k)) volume := by
  let U : Set (Config N) := {x | 0 < r x}
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_const hr).measurableSet
  intro k hk
  induction k with
  | zero =>
    let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 3)) F).symm
    rw [show singleDeriv G i 0 = fun x ↦ e0 (G x) by
      ext x w; simp [singleDeriv_def, iteratedFDeriv_zero_apply, e0]]
    exact (e0.continuous.comp hG).aestronglyMeasurable.indicator hU_meas
  | succ k ih =>
    have hIH := ih (Nat.le_of_succ_le hk)
    let Uq : ℕ → Set (Config N) := fun q ↦ {x | (q + 1 : ℝ)⁻¹ < r x}
    let cL := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin 3)) F).symm.toContinuousLinearEquiv
    let p : Fin 3 →
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) F →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) F) :=
      fun a ↦
        ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) _ (EuclideanSpace.proj a)
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a ↦ EuclideanSpace.single a 1
    have hq_meas : ∀ q : ℕ, AEStronglyMeasurable
        ((Uq q).indicator (singleDeriv G i (k + 1))) volume := fun q ↦ by
      have hUq_meas : MeasurableSet (Uq q) := (isOpen_lt continuous_const hr).measurableSet
      let dq : Fin 3 → ℕ → Config N →
          ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) F :=
        fun a n x ↦ (Uq q).indicator (fun y ↦ ((n : ℝ) + 1) •
          (U.indicator (singleDeriv G i k) (y + ((n : ℝ) + 1)⁻¹ • particleEmbed i (e a)) -
            U.indicator (singleDeriv G i k) y)) x
      let approx : ℕ → Config N →
          ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin 3)) F :=
        fun n x ↦ cL (p 0 (dq 0 n x) + (p 1 (dq 1 n x) + p 2 (dq 2 n x)))
      have hae_m : ∀ n : ℕ, AEStronglyMeasurable (approx n) volume := fun n ↦ by
        have hterm : ∀ a : Fin 3,
            AEStronglyMeasurable (fun x ↦ p a (dq a n x)) volume := fun a ↦
          (p a).continuous.comp_aestronglyMeasurable
            (((hIH.comp_quasiMeasurePreserving (measurePreserving_add_right volume
              (((n : ℝ) + 1)⁻¹ • particleEmbed i (e a))).quasiMeasurePreserving).sub
                hIH).const_smul ((n : ℝ) + 1) |>.indicator hUq_meas)
        exact cL.continuous.comp_aestronglyMeasurable ((hterm 0).add ((hterm 1).add (hterm 2)))
      refine aestronglyMeasurable_of_tendsto_ae atTop hae_m (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Uq q
      · have hxq : (q + 1 : ℝ)⁻¹ < r x := hx
        have hrx : 0 < r x := lt_trans (by positivity) hxq
        let f : EuclideanSpace ℝ (Fin 3) → F := fun u ↦ G (x + particleEmbed i u)
        have hdk_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) 0 :=
          ((contDiffOn_iteratedFDeriv_of_succ k
            ((hcd x hrx).of_le (by exact_mod_cast hk))).differentiableOn one_ne_zero 0
            (mem_ball_self hrx)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hrx))
        set L := fderiv ℝ (iteratedFDeriv ℝ k f) 0
        have hsd_eq : singleDeriv G i (k + 1) x = cL L := by
          ext w; rw [← Fin.cons_self_tail w, singleDeriv_def]
          exact iteratedFDeriv_succ_apply_left (Fin.cons (w 0) (Fin.tail w))
        have hL_sum : L = p 0 (L (e 0)) + (p 1 (L (e 1)) + p 2 (L (e 2))) := by
          ext v w; conv_lhs => rw [euclidean3_sum_single v, map_sum, Fin.sum_univ_three]
          simp [p, e, add_assoc]
        have hdq_lim : ∀ a : Fin 3,
            Tendsto (fun n : ℕ ↦ dq a n x) atTop (𝓝 (L (e a))) := fun a ↦ by
          have hder : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ k f (t • e a)) (L (e a)) 0 :=
            (by simpa using hdk_diff.hasFDerivAt :
              HasFDerivAt (iteratedFDeriv ℝ k f) L ((0 : ℝ) • e a)).comp_hasDerivAt 0
                (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e a)))
          have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
              Eventually.of_forall fun n : ℕ ↦ inv_pos.mpr (by positivity)⟩
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((q + 1 : ℝ) * (|Lr| + 1))
          refine (hder.tendsto_slope_zero_right.comp hinv).congr'
            (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hstep_small : Lr * ((n : ℝ) + 1)⁻¹ < r x := by
            have h1 : (q + 1 : ℝ) * (|Lr| + 1) < (n : ℝ) + 1 :=
              lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hn)
            have h2 : |Lr| * ((n : ℝ) + 1)⁻¹ < (q + 1 : ℝ)⁻¹ := by
              rw [mul_inv_lt_iff₀ hn_pos, lt_inv_mul_iff₀ (by positivity : (0 : ℝ) < q + 1)]
              nlinarith [abs_nonneg Lr]
            exact (mul_le_mul_of_nonneg_right
              (le_abs_self Lr) (by positivity)).trans_lt (h2.trans hxq)
          have hx_mem : x + ((n : ℝ) + 1)⁻¹ • particleEmbed i (e a) ∈ U := by
            change 0 < r (x + ((n : ℝ) + 1)⁻¹ • particleEmbed i (e a))
            have hlip := hr_lip (x + ((n : ℝ) + 1)⁻¹ • particleEmbed i (e a)) x
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
              norm_particleEmbed, norm_euclideanSingle a, mul_one] at hlip
            linarith [(abs_sub_le_iff.mp hlip).2, hstep_small]
          dsimp only [dq]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx_mem,
            Set.indicator_of_mem (hrx : x ∈ U), ← particleEmbed_smul,
            singleDeriv_add_particleEmbed, singleDeriv_def]
          simp [f]
        have hterm_lim : ∀ a : Fin 3,
            Tendsto (fun n ↦ p a (dq a n x)) atTop (𝓝 (p a (L (e a)))) :=
          fun a ↦ (p a).continuous.continuousAt.tendsto.comp (hdq_lim a)
        have hsum_lim : Tendsto (fun n ↦ approx n x) atTop (𝓝 (cL L)) := by
          rw [hL_sum]
          exact cL.continuous.continuousAt.tendsto.comp
            ((hterm_lim 0).add ((hterm_lim 1).add (hterm_lim 2)))
        simpa [Set.indicator_of_mem hx, hsd_eq] using hsum_lim
      · simp [approx, dq, Set.indicator_of_notMem hx]
    refine aestronglyMeasurable_of_tendsto_ae atTop hq_meas (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ U
    · obtain ⟨q₀, hq₀⟩ := exists_nat_one_div_lt (show 0 < r x from hx)
      refine tendsto_atTop_of_eventually_const (i₀ := q₀) fun q hq ↦ ?_
      have hxq : x ∈ Uq q := lt_of_le_of_lt (inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hq 1 : (q₀ : ℝ) + 1 ≤ (q : ℝ) + 1))
        (by simpa [one_div] using hq₀)
      rw [Set.indicator_of_mem hxq, Set.indicator_of_mem hx]
    · have hnot : ∀ q, x ∉ Uq q := fun q (hq : (q + 1 : ℝ)⁻¹ < r x) ↦
        hx (lt_trans (by positivity) hq)
      exact tendsto_atTop_of_eventually_const (i₀ := 0) fun q _ ↦ by
        rw [Set.indicator_of_notMem (hnot q), Set.indicator_of_notMem hx]

/-- Measurability of `y ↦ iteratedFDeriv ℝ k (Φ y) u` for families `Φ : Config N → ℝ³ → F`
that are `ContDiffOn ℝ m` on `ball 0 ρ` for every `y : Config N` and measurable in `y` at
every `u ∈ ball 0 ρ`. -/
theorem aestronglyMeasurable_iteratedFDeriv_of_contDiffOn {N : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : Config N → EuclideanSpace ℝ (Fin 3) → F}
    {ρ : ℝ} {m : ℕ} (hcd : ∀ y, ContDiffOn ℝ m (Φ y) (ball 0 ρ))
    (hmeas0 : ∀ u ∈ ball 0 ρ, AEStronglyMeasurable (fun y ↦ Φ y u) volume) :
    ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
      AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ k (Φ y) u) volume := by
  intro k hk
  induction k with
  | zero =>
    intro u hu
    let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 3)) F).symm
    rw [show (fun y ↦ iteratedFDeriv ℝ 0 (Φ y) u) = fun y ↦ e0 (Φ y u) by
      ext y w; simp [iteratedFDeriv_zero_apply, e0]]
    exact e0.continuous.comp_aestronglyMeasurable (hmeas0 u hu)
  | succ k ih =>
    intro u hu
    have hIH := ih (Nat.le_of_succ_le hk)
    let cL := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin 3)) F).symm.toContinuousLinearEquiv
    let p : Fin 3 →
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) F →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) F) :=
      fun a ↦
        ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) _ (EuclideanSpace.proj a)
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a ↦ EuclideanSpace.single a 1
    have hδu : 0 < ρ - ‖u‖ := sub_pos.mpr (mem_ball_zero_iff.mp hu)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδu
    have hstep_mem : ∀ (a : Fin 3) (n : ℕ),
        u + ((n + N₀ : ℕ) + 1 : ℝ)⁻¹ • e a ∈ ball 0 ρ := fun a n ↦ by
      rw [mem_ball_zero_iff]
      have hle : ((n + N₀ : ℕ) + 1 : ℝ)⁻¹ ≤ (N₀ + 1 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N₀ n) 1)
      have h1 : ((n + N₀ : ℕ) + 1 : ℝ)⁻¹ < ρ - ‖u‖ :=
        hle.trans_lt (by simpa [one_div] using hN₀)
      calc ‖u + ((n + N₀ : ℕ) + 1 : ℝ)⁻¹ • e a‖
          ≤ ‖u‖ + ‖((n + N₀ : ℕ) + 1 : ℝ)⁻¹ • e a‖ := norm_add_le _ _
        _ = ‖u‖ + ((n + N₀ : ℕ) + 1 : ℝ)⁻¹ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_euclideanSingle, mul_one]
        _ < ρ := by linarith
    let dq : Fin 3 → ℕ → Config N →
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) F :=
      fun a n y ↦ ((n + N₀ : ℕ) + 1 : ℝ) •
        (iteratedFDeriv ℝ k (Φ y) (u + ((n + N₀ : ℕ) + 1 : ℝ)⁻¹ • e a) -
          iteratedFDeriv ℝ k (Φ y) u)
    let approx : ℕ → Config N →
        ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin 3)) F :=
      fun n y ↦ cL (p 0 (dq 0 n y) + (p 1 (dq 1 n y) + p 2 (dq 2 n y)))
    have hae_m : ∀ n : ℕ, AEStronglyMeasurable (approx n) volume := fun n ↦ by
      have hterm : ∀ a : Fin 3,
          AEStronglyMeasurable (fun y ↦ p a (dq a n y)) volume := fun a ↦
        (p a).continuous.comp_aestronglyMeasurable
          (((hIH _ (hstep_mem a n)).sub (hIH u hu)).const_smul (((n + N₀ : ℕ) + 1 : ℝ)))
      exact cL.continuous.comp_aestronglyMeasurable ((hterm 0).add ((hterm 1).add (hterm 2)))
    refine aestronglyMeasurable_of_tendsto_ae atTop hae_m (ae_of_all _ fun y ↦ ?_)
    have hdk_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (Φ y)) u :=
      ((contDiffOn_iteratedFDeriv_of_succ k
        ((hcd y).of_le (by exact_mod_cast hk))).differentiableOn one_ne_zero u
        hu).differentiableAt (isOpen_ball.mem_nhds hu)
    set L := fderiv ℝ (iteratedFDeriv ℝ k (Φ y)) u
    have hsd_eq : iteratedFDeriv ℝ (k + 1) (Φ y) u = cL L := by
      ext w; rw [← Fin.cons_self_tail w]
      exact iteratedFDeriv_succ_apply_left (Fin.cons (w 0) (Fin.tail w))
    have hL_sum : L = p 0 (L (e 0)) + (p 1 (L (e 1)) + p 2 (L (e 2))) := by
      ext v w; conv_lhs => rw [euclidean3_sum_single v, map_sum, Fin.sum_univ_three]
      simp [p, e, add_assoc]
    have hdq_lim : ∀ a : Fin 3,
        Tendsto (fun n : ℕ ↦ dq a n y) atTop (𝓝 (L (e a))) := fun a ↦ by
      have hder :
          HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ k (Φ y) (u + t • e a)) (L (e a)) 0 :=
        (by simpa using hdk_diff.hasFDerivAt :
          HasFDerivAt (iteratedFDeriv ℝ k (Φ y)) L (u + (0 : ℝ) • e a)).comp_hasDerivAt 0
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e a)).const_add u)
      have hinv : Tendsto (fun n : ℕ ↦ ((n + N₀ : ℕ) + 1 : ℝ)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)).atTop_add
            tendsto_const_nhds),
          Eventually.of_forall fun n : ℕ ↦ inv_pos.mpr (by positivity)⟩
      exact (hder.tendsto_slope_zero_right.comp hinv).congr fun n ↦ by
        simp [dq, inv_inv]
    have hterm_lim : ∀ a : Fin 3,
        Tendsto (fun n ↦ p a (dq a n y)) atTop (𝓝 (p a (L (e a)))) :=
      fun a ↦ (p a).continuous.continuousAt.tendsto.comp (hdq_lim a)
    have hsum_lim : Tendsto (fun n ↦ approx n y) atTop (𝓝 (cL L)) := by
      rw [hL_sum]
      exact cL.continuous.continuousAt.tendsto.comp
        ((hterm_lim 0).add ((hterm_lim 1).add (hterm_lim 2)))
    simpa [hsd_eq] using hsum_lim

/-! ### Parametric Differentiation of Dominated Smooth Integrals -/

/-- Parametric `ContDiffOn ℝ m` regularity and differentiation under the integral sign on
`ball 0 ρ` for dominated `ContDiffOn ℝ m` families `G : Config N → ℝ³ → F`. -/
theorem contDiffOn_integral_of_dominated_iteratedFDeriv {N : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : Config N → EuclideanSpace ℝ (Fin 3) → F} {ρ : ℝ} (m : ℕ)
    (hG : ∀ y, ContDiffOn ℝ m (G y) (ball 0 ρ))
    (hmeas : ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
      AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ k (G y) u) volume)
    {B : ℕ → Config N → ℝ} (hB : ∀ k ≤ m, Integrable (B k) volume)
    (hbound : ∀ k ≤ m, ∀ᵐ y, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (G y) u‖ ≤ B k y) :
    ContDiffOn ℝ m (fun u ↦ ∫ y, G y u) (ball 0 ρ) ∧
      ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
        iteratedFDeriv ℝ k (fun u ↦ ∫ y, G y u) u = ∫ y, iteratedFDeriv ℝ k (G y) u := by
  induction m with
  | zero =>
    let c0 := (continuousMultilinearCurryFin0 ℝ
      (EuclideanSpace ℝ (Fin 3)) F).symm.toContinuousLinearEquiv
    have hmeas0 :
        ∀ u ∈ ball 0 ρ, AEStronglyMeasurable (fun y ↦ G y u) volume := fun u hu ↦ by
      rw [show (fun y ↦ G y u) = fun y ↦ (iteratedFDeriv ℝ 0 (G y) u) Fin.elim0 by
        ext y; simp [iteratedFDeriv_zero_apply]]
      exact (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin 3))
          F Fin.elim0).continuous.comp_aestronglyMeasurable
          (hmeas 0 le_rfl u hu)
    have hcont : ContinuousOn (fun u ↦ ∫ y, G y u) (ball 0 ρ) := fun u₀ hu₀ ↦
      (continuousAt_of_dominated (F := fun u y ↦ G y u) (bound := B 0)
        (eventually_of_mem (isOpen_ball.mem_nhds hu₀) hmeas0)
        (eventually_of_mem (isOpen_ball.mem_nhds hu₀) fun u hu ↦
          (hbound 0 le_rfl).mono fun y hy ↦ by simpa [norm_iteratedFDeriv_zero] using hy u hu)
        (hB 0 le_rfl) (ae_of_all _ fun y ↦ (hG y).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hu₀))).continuousWithinAt
    refine ⟨(contDiffOn_zero (𝕜 := ℝ)).mpr hcont, fun k hk u hu ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    have hint : Integrable (fun y ↦ G y u) volume := (hB 0 le_rfl).mono' (hmeas0 u hu)
      ((hbound 0 le_rfl).mono fun y hy ↦ by simpa [norm_iteratedFDeriv_zero] using hy u hu)
    have h1 : iteratedFDeriv ℝ 0 (fun v ↦ ∫ y, G y v) u =
        c0.toContinuousLinearMap (∫ y, G y u) := by
      ext w; simp [c0, iteratedFDeriv_zero_apply]
    have h2 : ∀ y, iteratedFDeriv ℝ 0 (G y) u = c0.toContinuousLinearMap (G y u) := fun y ↦ by
      ext w; simp [c0, iteratedFDeriv_zero_apply]
    simp_rw [h1, h2]; exact (c0.toContinuousLinearMap.integral_comp_comm hint).symm
  | succ m ih =>
    obtain ⟨ih_cd, ih_eq⟩ := ih (fun y ↦ (hG y).of_le (by exact_mod_cast Nat.le_succ m))
      (fun k hk ↦ hmeas k (Nat.le_succ_of_le hk)) (fun k hk ↦ hB k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hbound k (Nat.le_succ_of_le hk))
    let cL0 := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) F
    let cL :
        ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) F →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F) :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ cL0 M, map_add' := cL0.map_add, map_smul' := cL0.map_smul }
        1 fun M ↦ by rw [one_mul]; exact (cL0.norm_map M).le
    let H : EuclideanSpace ℝ (Fin 3) → F := fun u ↦ ∫ y, G y u
    have hder :
        ∀ u₀ ∈ ball 0 ρ, DifferentiableAt ℝ (iteratedFDeriv ℝ m H) u₀ := fun u₀ hu₀ ↦ by
      have hint_m : Integrable (fun y ↦ iteratedFDeriv ℝ m (G y) u₀) volume :=
        (hB m (Nat.le_succ m)).mono' (hmeas m (Nat.le_succ m) u₀ hu₀)
          ((hbound m (Nat.le_succ m)).mono fun y hy ↦ hy u₀ hu₀)
      have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hu₀)
        (F := fun u y ↦ iteratedFDeriv ℝ m (G y) u)
        (F' := fun u y ↦ cL (iteratedFDeriv ℝ (m + 1) (G y) u))
        (eventually_of_mem (isOpen_ball.mem_nhds hu₀) (hmeas m (Nat.le_succ m))) hint_m
        (cL.continuous.comp_aestronglyMeasurable (hmeas (m + 1) le_rfl u₀ hu₀))
        ((hbound (m + 1) le_rfl).mono fun y hy u hu ↦ by
          change ‖cL0 (iteratedFDeriv ℝ (m + 1) (G y) u)‖ ≤ B (m + 1) y
          rw [LinearIsometryEquiv.norm_map]; exact hy u hu)
        (hB (m + 1) le_rfl) (ae_of_all _ fun y u hu ↦ by
          have hda := ((contDiffOn_iteratedFDeriv_of_succ m (hG y)).differentiableOn one_ne_zero u
            hu).differentiableAt (isOpen_ball.mem_nhds hu)
          have heq : fderiv ℝ (iteratedFDeriv ℝ m (G y)) u =
              cL (iteratedFDeriv ℝ (m + 1) (G y) u) := by
            ext w x; simp [cL, cL0, iteratedFDeriv_succ_apply_left]
          exact heq ▸ hda.hasFDerivAt)
      exact (hfd.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hu₀)
        fun u hu ↦ ih_eq m le_rfl u hu)).differentiableAt
    have hsucc_eq : ∀ u ∈ ball 0 ρ,
        iteratedFDeriv ℝ (m + 1) H u =
          ∫ y, iteratedFDeriv ℝ (m + 1) (G y) u := fun u hu ↦ by
      have hint2 : Integrable (fun y ↦ iteratedFDeriv ℝ (m + 1) (G y) u) volume :=
        (hB (m + 1) le_rfl).mono' (hmeas (m + 1) le_rfl u hu)
          ((hbound (m + 1) le_rfl).mono fun y hy ↦ hy u hu)
      ext w
      rw [← Fin.cons_self_tail w, iteratedFDeriv_succ_apply_left,
        ContinuousMultilinearMap.integral_apply hint2 (Fin.cons (w 0) (Fin.tail w))]
      let ev := ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F (Fin.tail w)
      let P := ∏ j : Fin m, ‖Fin.tail w j‖
      let evalDir : ContinuousMultilinearMap ℝ
            (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) F →L[ℝ]
            (EuclideanSpace ℝ (Fin 3) →L[ℝ] F) :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ ev.comp (cL M)
            map_add' := fun M₁ M₂ ↦ by ext v; simp [map_add]
            map_smul' := fun r M ↦ by ext v; simp [map_smul] }
          P fun M ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
            change ‖M (Fin.cons v (Fin.tail w))‖ ≤ P * ‖M‖ * ‖v‖
            refine (M.le_opNorm _).trans_eq ?_
            rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      have hint_mw : Integrable (fun y ↦ (iteratedFDeriv ℝ m (G y) u) (Fin.tail w)) volume :=
        ev.integrable_comp ((hB m (Nat.le_succ m)).mono' (hmeas m (Nat.le_succ m) u hu)
          ((hbound m (Nat.le_succ m)).mono fun y hy ↦ hy u hu))
      have hfd_w := hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hu)
        (F := fun v y ↦ (iteratedFDeriv ℝ m (G y) v) (Fin.tail w))
        (F' := fun v y ↦ evalDir (iteratedFDeriv ℝ (m + 1) (G y) v))
        (eventually_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦
          ev.continuous.comp_aestronglyMeasurable (hmeas m (Nat.le_succ m) v hv))
        hint_mw (evalDir.continuous.comp_aestronglyMeasurable (hmeas (m + 1) le_rfl u hu))
        ((hbound (m + 1) le_rfl).mono fun y hy v hv ↦
          (evalDir.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hy v hv) (norm_nonneg _)))
        ((hB (m + 1) le_rfl).const_mul ‖evalDir‖) (ae_of_all _ fun y v hv ↦ by
          have hda := ((contDiffOn_iteratedFDeriv_of_succ m (hG y)).differentiableOn one_ne_zero
            v hv).differentiableAt (isOpen_ball.mem_nhds hv)
          refine (ev.hasFDerivAt.comp v hda.hasFDerivAt).congr_fderiv ?_
          ext x; simp [evalDir, ev, cL, cL0, iteratedFDeriv_succ_apply_left])
      have hΦ_der : HasFDerivAt (ev ∘ iteratedFDeriv ℝ m H)
          (∫ a : Config N, evalDir (iteratedFDeriv ℝ (m + 1) (G a) u)) u :=
        hfd_w.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
          change (iteratedFDeriv ℝ m H v) (Fin.tail w) = _
          rw [ih_eq m le_rfl v hv]
          exact ContinuousMultilinearMap.integral_apply ((hB m (Nat.le_succ m)).mono'
            (hmeas m (Nat.le_succ m) v hv) ((hbound m (Nat.le_succ m)).mono fun y hy ↦ hy v hv))
            (Fin.tail w))
      have hfderiv_eq := (ev.hasFDerivAt.comp u (hder u hu).hasFDerivAt).unique hΦ_der
      change (ev.comp (fderiv ℝ (iteratedFDeriv ℝ m H) u)) (w 0) = _
      rw [hfderiv_eq, ContinuousLinearMap.integral_apply (evalDir.integrable_comp hint2) (w 0)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
    have hcont_succ : ContinuousOn (iteratedFDeriv ℝ (m + 1) H) (ball 0 ρ) := fun u₀ hu₀ ↦
      (ContinuousAt.congr (continuousAt_of_dominated
        (F := fun u y ↦ iteratedFDeriv ℝ (m + 1) (G y) u) (bound := B (m + 1))
        (eventually_of_mem (isOpen_ball.mem_nhds hu₀) (hmeas (m + 1) le_rfl))
        (eventually_of_mem (isOpen_ball.mem_nhds hu₀) fun u hu ↦
          (hbound (m + 1) le_rfl).mono fun y hy ↦ hy u hu) (hB (m + 1) le_rfl)
        (ae_of_all _ fun y ↦ ((hG y).continuousOn_iteratedFDerivWithin le_rfl
          isOpen_ball.uniqueDiffOn).continuousAt (isOpen_ball.mem_nhds hu₀) |>.congr
            (eventually_of_mem (isOpen_ball.mem_nhds hu₀) fun u hu ↦
              iteratedFDerivWithin_of_isOpen _ isOpen_ball hu)))
        (eventually_of_mem (isOpen_ball.mem_nhds hu₀) fun u hu ↦
          (hsucc_eq u hu).symm)).continuousWithinAt
    refine ⟨(contDiffOn_iff_continuousOn_differentiableOn isOpen_ball.uniqueDiffOn).mpr
      ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun k hk u hu ↦ ?_⟩
    · rcases eq_or_lt_of_le (by exact_mod_cast hi : i ≤ m + 1) with him | hi_lt
      · exact him ▸ hcont_succ.congr fun u hu ↦
          iteratedFDerivWithin_of_isOpen (m + 1) isOpen_ball hu
      · exact ih_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_iff.mp hi_lt)
          isOpen_ball.uniqueDiffOn
    · rcases eq_or_lt_of_le (by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hi) : i ≤ m)
        with him | hi_lt
      · rw [him]; intro u hu
        exact ((hder u hu).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hu)
          fun v hv ↦ iteratedFDerivWithin_of_isOpen m isOpen_ball hv)).differentiableWithinAt
      · exact ih_cd.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hi_lt)
          isOpen_ball.uniqueDiffOn
    · rcases eq_or_lt_of_le hk with hkm | hk_lt
      · exact hkm ▸ hsucc_eq u hu
      · exact ih_eq k (Nat.lt_succ_iff.mp hk_lt) u hu

end DerivativeBootstrap

end CoulombEigenfunction
