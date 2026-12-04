/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Global $C^{2, 1/2}$ Schauder and Kernel-Difference Estimates for the Yukawa Resolvent

Under standard Lean axioms, regularity and weighted kernel-difference bounds for the Yukawa
resolvent kernel
$G_\lambda$ on a finite-dimensional real inner product space $E$.

## Main declarations

* `integrableOn_exp_mul_heatKernel_Ioi`: pointwise time-integrability of
  $t \mapsto e^{-\lambda^2 t} K_t(z)$ on $(0, \infty)$ for $z \ne 0$.
* `exists_hasFDerivAt_fderiv_yukawaConv`: global $C^{2, 1/2}$ Schauder estimate for the Yukawa
  convolution `G_λ ⋆ g` of a bounded `1/2`-Hölder function `g : E → F` into any real Banach space.
* `exists_integral_exp_abs_yukawaKernel_sub_rpow_mul_weight_le`: unified exponentially weighted
  Yukawa kernel-difference bound for exponent $\alpha \in [0, 1/2]$.

## Source correspondence

standard Lean axioms Layer 3 Yukawa Schauder and kernel-difference regularity supporting Kato
(1957) Lipschitz
regularity and Fournais–Sørensen (2018) single-particle derivative bounds
(cf. Sobolev 2020, Theorem 3.1).
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

/-! ### Global $C^{2, 1/2}$ Schauder Estimate for the Yukawa Resolvent -/

/-- Pointwise time-integrability of `t ↦ e^{-λ² t} K_t(z)` on `(0, ∞)` for `z ≠ 0`. -/
theorem integrableOn_exp_mul_heatKernel_Ioi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam : ℝ} (hlam : 0 < lam) {z : E} (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * heatKernel t z) (Ioi 0) volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * heatKernel t z) (Ioi 0) := by
    refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    simp_rw [heatKernel_apply]
    exact ((continuousOn_const.mul continuousOn_id).rpow_const fun s (hs : s ∈ Ioi (0 : ℝ)) ↦
      Or.inl (mul_pos (mul_pos (by norm_num) pi_pos) hs).ne').mul
      (continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id)
        fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ (mul_pos (by norm_num) hs).ne'))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨m, hm⟩ := exists_nat_gt (d / 2)
    have hr : 0 < ‖z‖ ^ 2 / 4 := by positivity
    set B := (4 * π) ^ (-d / 2) * (Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m
    refine (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos hs0 z).le)]
    have hexp : Real.exp (-‖z‖ ^ 2 / (4 * s)) ≤
        (Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m := by
      have h := pow_div_factorial_le_exp (‖z‖ ^ 2 / (4 * s)) (by positivity) m
      rw [div_le_iff₀ (by positivity)] at h
      rw [show -‖z‖ ^ 2 / (4 * s) = -(‖z‖ ^ 2 / (4 * s)) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀' (exp_pos _)]
      have h2 := mul_le_mul_of_nonneg_left h
        (by positivity : (0 : ℝ) ≤ (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m)
      have h1 : (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m * (‖z‖ ^ 2 / (4 * s)) ^ m = 1 := by
        rw [← mul_pow, ← mul_pow,
          show (‖z‖ ^ 2 / 4)⁻¹ * s * (‖z‖ ^ 2 / (4 * s)) = 1 by field_simp [hr.ne', hs0.ne'],
          one_pow]
      linarith
    have hsp : s ^ (-d / 2) * s ^ m ≤ 1 := by
      rw [← rpow_natCast s m, ← rpow_add hs0]; exact rpow_le_one hs0.le hs.2 (by linarith)
    calc Real.exp (-lam ^ 2 * s) * heatKernel s z
        ≤ 1 * heatKernel s z := by
          gcongr
          · exact (heatKernel_pos hs0 z).le
          · exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam])
      _ = (4 * π) ^ (-d / 2) * (s ^ (-d / 2) * Real.exp (-‖z‖ ^ 2 / (4 * s))) := by
          rw [one_mul, heatKernel_apply, mul_rpow (by positivity) hs0.le]; ring
      _ ≤ B * (s ^ (-d / 2) * s ^ m) := by
          calc _ ≤ (4 * π) ^ (-d / 2) * (s ^ (-d / 2) *
                ((Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m)) := by gcongr
            _ = _ := by dsimp only [B]; ring
      _ ≤ B := mul_le_of_le_one_right (by positivity) hsp
  · have hexp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 1
    refine (hexp.const_mul ((4 * π) ^ (-d / 2))).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos hs0 z).le)]
    have hpow : (4 * π * s) ^ (-d / 2) ≤ (4 * π * 1) ^ (-d / 2) :=
      rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos, mem_Ioi.mp hs])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
    calc Real.exp (-lam ^ 2 * s) * heatKernel s z
        ≤ Real.exp (-lam ^ 2 * s) * (4 * π * s) ^ (-d / 2) :=
          mul_le_mul_of_nonneg_left (heatKernel_le hs0 z) (exp_pos _).le
      _ ≤ Real.exp (-lam ^ 2 * s) * (4 * π * 1) ^ (-d / 2) :=
          mul_le_mul_of_nonneg_left hpow (exp_pos _).le
      _ = _ := by rw [mul_one]; ring

section Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Global $C^{2, 1/2}$ Schauder estimate for the Yukawa convolution**: for bounded `1/2`-Hölder
`g : E → F`, `G_λ ⋆ g` is twice Fréchet differentiable everywhere with
`‖D²(G_λ ⋆ g) x‖ ≤ C (M + λ^{-1/2} H)` and
`‖D²(G_λ ⋆ g) x - D²(G_λ ⋆ g) y‖ ≤ C (λ^{1/2} M + H) ‖x - y‖^{1/2}`. -/
theorem exists_hasFDerivAt_fderiv_yukawaConv :
    ∃ C > 0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {lam M : ℝ} {H : ℝ≥0} (_ : 0 < lam) {g : E → F} (_ : AEStronglyMeasurable g volume)
      (_ : ∀ᵐ y, ‖g y‖ ≤ M) (_ : HolderWith H (1 / 2 : ℝ≥0) g),
      (∀ x : E, HasFDerivAt (fderiv ℝ (yukawaConv lam g))
        (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
          fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x) x) ∧
      (∀ x : E, ‖fderiv ℝ (fderiv ℝ (yukawaConv lam g)) x‖ ≤
        C * (M + lam ^ (-1 / 2 : ℝ) * H)) ∧
      (∀ x y : E, ‖fderiv ℝ (fderiv ℝ (yukawaConv lam g)) x -
        fderiv ℝ (fderiv ℝ (yukawaConv lam g)) y‖ ≤
        C * (lam ^ (1 / 2 : ℝ) * M + H) * ‖x - y‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨_, _, hC₁⟩ := exists_hasFDerivAt_yukawaConv (E := E)
  obtain ⟨C₂, _, hC₂⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := E) 2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨C₃, _, hC₃⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := E) 3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  set I_34 := ∫ s in Ioi (0 : ℝ), s ^ (-3 / 4 : ℝ) * Real.exp (-s)
  have hI34_nn : 0 ≤ I_34 :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  set K₂ := max C₂ 1
  set K₃ := max C₃ 1
  set C := max (K₂ * (I_34 + 1)) (8 * K₂ + 4 * K₃)
  refine ⟨C, by positivity, fun {F} _ _ _ {lam M} {H} hlam {g} hg hM hH ↦ ?_⟩
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  have hM0 : 0 ≤ M := by obtain ⟨y, hy⟩ := hM.exists; exact (norm_nonneg _).trans hy
  obtain ⟨hf1, _, _⟩ := hC₁ hlam hg hM
  have hf1_eq : fderiv ℝ (yukawaConv lam g) = fun u ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u :=
    funext fun u ↦ (hf1 u).fderiv
  have hD2_le : ∀ {t : ℝ}, 0 < t → ∀ u : E,
      ‖fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u‖ ≤ K₂ * t ^ (-3 / 4 : ℝ) * H := fun {t} ht u ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have h1 := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith ht hM hH two_ne_zero u
    have h2 := hC₂ t ht; rw [show ((1 / 2 : ℝ) - (2 : ℕ)) / 2 = -3 / 4 by norm_num] at h2
    calc _ ≤ (H : ℝ) * (C₂ * t ^ (-3 / 4 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left (by simpa using h2) hH0)
      _ ≤ (H : ℝ) * (K₂ * t ^ (-3 / 4 : ℝ)) := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hD3_le : ∀ {t : ℝ}, 0 < t → ∀ u : E,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g))) u‖ ≤
        K₃ * t ^ (-5 / 4 : ℝ) * H := fun {t} ht u ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    have h1 := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith ht hM hH
      (by decide : 3 ≠ 0) u
    have h2 := hC₃ t ht; rw [show ((1 / 2 : ℝ) - (3 : ℕ)) / 2 = -5 / 4 by norm_num] at h2
    calc _ ≤ (H : ℝ) * (C₃ * t ^ (-5 / 4 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left (by simpa using h2) hH0)
      _ ≤ (H : ℝ) * (K₃ * t ^ (-5 / 4 : ℝ)) := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hD2_meas : ∀ u : E, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u)
      (volume.restrict (Ioi 0)) := fun u ↦ by
    have heq : ∀ t : ℝ, fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u =
        continuousMultilinearCurryFin2 ℝ E F (iteratedFDeriv ℝ 2 (heatKernel t ⋆ g) u) :=
      fun t ↦ (continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) _ u).symm
    simp_rw [heq]
    exact (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      ((continuousMultilinearCurryFin2 ℝ E F).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hg M hM 2 u))
  have hbound_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * (K₂ * t ^ (-3 / 4 : ℝ) * H)) (Ioi 0) volume :=
    ((integrableOn_rpow_mul_exp_Ioi (a := -3 / 4) (c := lam ^ 2) (by norm_num)
      (sq_pos_of_pos hlam)).const_mul (K₂ * H)).congr (ae_of_all _ fun _ ↦ by ring)
  have hbound_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (K₂ * t ^ (-3 / 4 : ℝ) * H)) =
      K₂ * I_34 * lam ^ (-1 / 2 : ℝ) * H := by
    have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (K₂ * t ^ (-3 / 4 : ℝ) * H)) =
        K₂ * H * ∫ t in Ioi (0 : ℝ), t ^ (-3 / 4 : ℝ) * Real.exp (-lam ^ 2 * t) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [heq, integral_rpow_mul_exp_Ioi_eq (sq_pos_of_pos hlam),
      show (lam ^ 2) ^ (-((-3 / 4 : ℝ) + 1)) = lam ^ (-1 / 2 : ℝ) by
        rw [← rpow_natCast lam 2, ← rpow_mul hlam.le]; congr 1; norm_num]
    ring
  have hD2_int : ∀ u : E, Integrable
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u)
      (volume.restrict (Ioi 0)) := fun u ↦
    hbound_int.mono' (hD2_meas u) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hD2_le ht u) (exp_pos _).le)
  have hhas2 : ∀ x : E, HasFDerivAt (fderiv ℝ (yukawaConv lam g))
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
        fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x) x := fun x ↦ by
    rw [hf1_eq]
    have hF_meas : ∀ u : E, AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u)
        (volume.restrict (Ioi 0)) := fun u ↦
      (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
        (aestronglyMeasurable_fderiv_heatKernel_convolution hg M hM u)
    have hF_int : Integrable
        (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) x)
        (volume.restrict (Ioi 0)) := by
      obtain ⟨C1', hC1'⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
      refine ((integrableOn_rpow_mul_exp_Ioi (a := -1 / 2) (c := lam ^ 2) (by norm_num)
        (sq_pos_of_pos hlam)).const_mul (max C1' 1 * M)).mono' (hF_meas x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, ← norm_iteratedFDeriv_one]
      have h1 := hC1' t ht; rw [Nat.cast_one] at h1
      have h2 : ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x‖ ≤ max C1' 1 * t ^ (-1 / 2 : ℝ) * M :=
        (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 1 x).trans
          (mul_le_mul_of_nonneg_right
            (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.le _))) hM0)
      calc Real.exp (-lam ^ 2 * t) * ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x‖
          ≤ Real.exp (-lam ^ 2 * t) * (max C1' 1 * t ^ (-1 / 2 : ℝ) * M) :=
            mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ = max C1' 1 * M * (t ^ (-1 / 2 : ℝ) * Real.exp (-lam ^ 2 * t)) := by ring
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      (F' := fun u t ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) u)
      (Eventually.of_forall hF_meas) hF_int (hD2_meas x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hD2_le ht u) (exp_pos _).le)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        exact (((contDiff_heatKernel_convolution ht hM).fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) u).hasFDerivAt.const_smul (Real.exp (-lam ^ 2 * t)))
  refine ⟨hhas2, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [(hhas2 x).fderiv]
    calc _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (K₂ * t ^ (-3 / 4 : ℝ) * H) :=
          norm_integral_le_of_norm_le hbound_int (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (hD2_le ht x) (exp_pos _).le)
      _ = (K₂ * I_34) * (lam ^ (-1 / 2 : ℝ) * H) := by rw [hbound_eq]; ring
      _ ≤ C * (M + lam ^ (-1 / 2 : ℝ) * H) :=
          mul_le_mul ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
            (le_max_left _ _)) (by linarith) (by positivity) (by positivity)
  · by_cases hxy : x = y
    · subst hxy; simp
    · set δ : ℝ := ‖x - y‖
      have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [(hhas2 x).fderiv, (hhas2 y).fderiv, ← integral_sub (hD2_int x) (hD2_int y)]
      have hsub_le : ∀ {t : ℝ}, 0 < t →
          ‖fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x -
            fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) y‖ ≤
          min (2 * K₂ * t ^ (-3 / 4 : ℝ) * H) (K₃ * t ^ (-5 / 4 : ℝ) * H * δ) := fun {t} ht ↦
        le_min ((norm_sub_le _ _).trans (by linarith [hD2_le ht x, hD2_le ht y]))
          (by
            simpa only [δ] using Convex.norm_image_sub_le_of_norm_fderiv_le
              (f := fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)))
              (fun u _ ↦ ((((contDiff_heatKernel_convolution ht hM).fderiv_right
                (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).differentiable
                (by simp)) u)
              (fun u _ ↦ hD3_le ht u) convex_univ (mem_univ y) (mem_univ x))
      have hint_sub : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) •
          (fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x -
            fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) y)) (Ioi 0) volume :=
        ((hD2_int x).sub (hD2_int y)).congr (ae_of_all _ fun _ ↦ (smul_sub _ _ _).symm)
      simp_rw [← smul_sub]
      rw [← Ioc_union_Ioi_eq_Ioi (sq_nonneg δ),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_sub.mono_set Ioc_subset_Ioi_self)
          (hint_sub.mono_set (Ioi_subset_Ioi (sq_nonneg δ)))]
      have hlow : ‖∫ t in Ioc (0 : ℝ) (δ ^ 2), Real.exp (-lam ^ 2 * t) •
            (fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x -
              fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) y)‖ ≤
          8 * K₂ * H * δ ^ (1 / 2 : ℝ) := by
        have hint_p : IntegrableOn (fun t : ℝ ↦ 2 * K₂ * H * t ^ (-3 / 4 : ℝ))
            (Ioc 0 (δ ^ 2)) volume :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -3 / 4)).1.const_mul _
        refine (norm_integral_le_of_norm_le hint_p ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
          calc _ ≤ 1 * (2 * K₂ * t ^ (-3 / 4 : ℝ) * H) :=
                mul_le_mul (exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam, ht.1]))
                  ((hsub_le ht.1).trans (min_le_left _ _)) (norm_nonneg _) zero_le_one
            _ = _ := by ring
        · rw [integral_const_mul, ← intervalIntegral.integral_of_le (sq_nonneg δ),
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3 / 4)),
            zero_rpow (by norm_num : (-3 / 4 : ℝ) + 1 ≠ 0), sub_zero,
            show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, ← rpow_natCast δ 2,
            ← rpow_mul hδ.le, Nat.cast_ofNat, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
          linarith
      have hhigh : ‖∫ t in Ioi (δ ^ 2), Real.exp (-lam ^ 2 * t) •
            (fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x -
              fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) y)‖ ≤
          4 * K₃ * H * δ ^ (1 / 2 : ℝ) := by
        have hint_p : IntegrableOn (fun t : ℝ ↦ K₃ * H * δ * t ^ (-5 / 4 : ℝ))
            (Ioi (δ ^ 2)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1)
            (sq_pos_of_pos hδ)).const_mul _
        refine (norm_integral_le_of_norm_le hint_p ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := (sq_pos_of_pos hδ).trans ht
          rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
          calc _ ≤ 1 * (K₃ * t ^ (-5 / 4 : ℝ) * H * δ) :=
                mul_le_mul (exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam]))
                  ((hsub_le ht0).trans (min_le_right _ _)) (norm_nonneg _) zero_le_one
            _ = _ := by ring
        · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1)
            (sq_pos_of_pos hδ), show (-5 / 4 : ℝ) + 1 = -1 / 4 by norm_num, ← rpow_natCast δ 2,
            ← rpow_mul hδ.le, Nat.cast_ofNat, show (2 : ℝ) * (-1 / 4) = -1 / 2 by norm_num]
          have hδmul : δ * δ ^ (-1 / 2 : ℝ) = δ ^ (1 / 2 : ℝ) := by
            conv_lhs => enter [1]; rw [← rpow_one δ]
            rw [← rpow_add hδ]; congr 1; norm_num
          refine le_of_eq ?_
          calc _ = 4 * K₃ * H * (δ * δ ^ (-1 / 2 : ℝ)) := by ring
            _ = _ := by rw [hδmul]
      calc _ ≤ ‖∫ t in Ioc (0 : ℝ) (δ ^ 2), _‖ + ‖∫ t in Ioi (δ ^ 2), _‖ := norm_add_le _ _
        _ ≤ (8 * K₂ + 4 * K₃) * H * δ ^ (1 / 2 : ℝ) := by linarith
        _ ≤ C * (lam ^ (1 / 2 : ℝ) * M + H) * δ ^ (1 / 2 : ℝ) := by
            have h1 : 8 * K₂ + 4 * K₃ ≤ C := le_max_right _ _
            have h2 : (H : ℝ) ≤ lam ^ (1 / 2 : ℝ) * M + H := by
              linarith [mul_nonneg (rpow_nonneg hlam.le (1 / 2 : ℝ)) hM0]
            gcongr

end Schauder

/-! ### Exponentially Weighted Yukawa Kernel-Difference Bounds -/

/-- **Unified exponentially weighted Yukawa kernel-difference bound** for any exponent
`α ∈ [0, 1/2]`: if `w ≥ 0` is measurable on `E` with `∫ K_t(z - y) w(y) dy ≤ W (π t)^(-1/2)` and
`0 < lam`, `0 ≤ κ`, `4 κ ≤ lam`, then for all `x₁, x₂ : E`:
`∫ e^{κ ‖x₁ - y‖} |G_λ(x₁ - y) - G_λ(x₂ - y)| ‖y - x₁‖^α w(y) dy` is bounded by
`C W e^{κ ‖x₁ - x₂‖} λ^{-1/2} ‖x₁ - x₂‖^{α + 1/2}`.
Specializing `α = 0` yields the `1/2`-Hölder bound and `α = 1/2` yields the Lipschitz bound. -/
theorem exists_integral_exp_abs_yukawaKernel_sub_rpow_mul_weight_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα0 : 0 ≤ α) (hα12 : α ≤ 1 / 2) :
    ∃ C > 0, ∀ {w : E → ℝ} {W lam κ : ℝ},
      Measurable w → (∀ y, 0 ≤ w y) → 0 ≤ W →
      (∀ t > 0, ∀ z : E, Integrable (fun y : E ↦ heatKernel t (z - y) * w y) volume ∧
        (∫ y : E, heatKernel t (z - y) * w y) ≤ W * (π * t) ^ (-1 / 2 : ℝ)) →
      0 < lam → 0 ≤ κ → 4 * κ ≤ lam → ∀ x₁ x₂ : E,
      Integrable (fun y : E ↦
        Real.exp (κ * ‖x₁ - y‖) * |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| *
          ‖y - x₁‖ ^ α * w y) volume ∧
      (∫ y : E, Real.exp (κ * ‖x₁ - y‖) *
        |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| *
          ‖y - x₁‖ ^ α * w y) ≤
        C * W * Real.exp (κ * ‖x₁ - x₂‖) * lam ^ (-1 / 2 : ℝ) * ‖x₁ - x₂‖ ^ (α + 1 / 2) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨D₀, _, hD₀⟩ := exists_norm_rpow_mul_heatKernel_le (E := E) hα0
  obtain ⟨D₁, _, hD₁⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 1
  obtain ⟨D₂, _, hD₂⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 1 hα0
  set I_34 := ∫ s in Ioi (0 : ℝ), s ^ (-3 / 4 : ℝ) * Real.exp (-s)
  have hI34_nn : 0 ≤ I_34 :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  set K_exp : ℝ := (2 : ℝ) ^ (d / 2)
  set M_c : ℝ := 2 * D₀ * (4 * π) ^ (-1 / 2 : ℝ) + (2 * π) ^ (-1 / 2 : ℝ) +
    D₁ * (4 * π) ^ (-1 / 2 : ℝ) + D₂ * (8 * π) ^ (-1 / 2 : ℝ)
  refine ⟨2 * K_exp * M_c * (I_34 + 1), by positivity,
    fun {w W lam κ} hw hwnn hW hwK hlam hκ h4κ x₁ x₂ ↦ ?_⟩
  by_cases hxy : x₁ = x₂
  · subst hxy
    simp only [sub_self, abs_zero, mul_zero, zero_mul, integral_zero, norm_zero]
    exact ⟨integrable_zero _ _ _, mul_nonneg (by positivity) (rpow_nonneg le_rfl _)⟩
  set δ : ℝ := ‖x₁ - x₂‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hrpow_add_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ α ≤ a ^ α + b ^ α := fun a b ha hb ↦ by
    rcases eq_or_lt_of_le hα0 with rfl | hαp
    · simp
    · rcases eq_or_lt_of_le ha with rfl | hap
      · simp [zero_rpow hαp.ne']
      · rcases eq_or_lt_of_le hb with rfl | hbp
        · simp [zero_rpow hαp.ne']
        · have hab : 0 < a + b := add_pos hap hbp
          have ha1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
          have hb1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
          have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
            conv_lhs => rw [← rpow_one (a / (a + b))]
            exact rpow_le_rpow_of_exponent_ge (by positivity) ha1 (by linarith)
          have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
            conv_lhs => rw [← rpow_one (b / (a + b))]
            exact rpow_le_rpow_of_exponent_ge (by positivity) hb1 (by linarith)
          have hsum : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
            have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
            linarith
          rw [div_rpow ha hab.le, div_rpow hb hab.le, ← add_div,
            one_le_div (rpow_pos_of_pos hab α)] at hsum
          exact hsum
  let γ : ℝ → E := fun s ↦ x₂ + s • (x₁ - x₂)
  have hγ_dist : ∀ s ∈ Icc (0 : ℝ) 1, ‖x₁ - γ s‖ ≤ δ := fun s hs ↦ by
    have : x₁ - γ s = (1 - s) • (x₁ - x₂) := by dsimp [γ]; module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
    exact mul_le_of_le_one_left hδ.le (by linarith [hs.1])
  have hKdiff_ftc : ∀ {t : ℝ}, 0 < t → ∀ y : E,
      |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)| ≤
        δ * ∫ s in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ := fun {t} ht y ↦ by
    let φ : ℝ → ℝ := fun s ↦ heatKernel t (γ s - y)
    have hφd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt φ
        ((fderiv ℝ (heatKernel t) (γ s - y)) (x₁ - x₂)) s := fun s _ ↦
      ((contDiff_heatKernel (k := ⊤) t).differentiable (by simp)
        (γ s - y)).hasFDerivAt.comp_hasDerivAt s
        (by simpa [γ] using (((hasDerivAt_id s).smul_const (x₁ - x₂)).const_add x₂).sub_const y)
    have hcont : Continuous (fun s : ℝ ↦ (fderiv ℝ (heatKernel t) (γ s - y)) (x₁ - x₂)) :=
      (((contDiff_heatKernel (k := ⊤) t).continuous_fderiv (by simp)).comp
        (((continuous_const.add (continuous_id.smul continuous_const)).sub
          continuous_const))).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφd (hcont.intervalIntegrable 0 1)
    have hφ1 : φ 1 = heatKernel t (x₁ - y) := by simp [φ, γ]
    have hφ0 : φ 0 = heatKernel t (x₂ - y) := by simp [φ, γ]
    rw [hφ1, hφ0] at hftc
    rw [← hftc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    calc _ ≤ ∫ s in (0 : ℝ)..1, |(fderiv ℝ (heatKernel t) (γ s - y)) (x₁ - x₂)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, ‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ * δ :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
            (((((contDiff_heatKernel (k := ⊤) t).continuous_iteratedFDeriv (by simp)).comp
              (((continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const)).sub
                continuous_const))).norm.mul
              (continuous_const : Continuous fun _ : ℝ ↦ δ)).intervalIntegrable 0 1)
            fun s _ ↦ by
              rw [norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
              exact (fderiv ℝ _ _).le_opNorm _
      _ = δ * ∫ s in (0 : ℝ)..1, ‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ := by
          rw [intervalIntegral.integral_mul_const, mul_comm]
  have hexp_abs : ∀ {c t : ℝ}, 0 < c → c ≤ 4 → 0 < t → ∀ z : E,
      Real.exp (κ * ‖z‖) * Real.exp (-lam ^ 2 * t) * heatKernel (c * t) z ≤
        K_exp * Real.exp (-(lam ^ 2 / 2) * t) * heatKernel (2 * c * t) z :=
      fun {c t} hc hc4 ht z ↦ by
    have h4 : 2 * c * κ ^ 2 ≤ lam ^ 2 / 2 := by
      have : κ ^ 2 ≤ (lam / 4) ^ 2 := pow_le_pow_left₀ hκ (by linarith) 2
      nlinarith
    have hsum : κ * ‖z‖ + -lam ^ 2 * t + -‖z‖ ^ 2 / (4 * (c * t)) ≤
        -(lam ^ 2 / 2) * t + -‖z‖ ^ 2 / (4 * (2 * c * t)) := by
      have h0 : 0 ≤ (‖z‖ - 4 * c * κ * t) ^ 2 / (8 * c * t) := by positivity
      have h1 : (‖z‖ - 4 * c * κ * t) ^ 2 / (8 * c * t) =
          ‖z‖ ^ 2 / (8 * c * t) - κ * ‖z‖ + 2 * c * κ ^ 2 * t := by
        field_simp [hc.ne', ht.ne']; ring
      have h2 : -‖z‖ ^ 2 / (4 * (c * t)) - (-‖z‖ ^ 2 / (4 * (2 * c * t))) =
          -(‖z‖ ^ 2 / (8 * c * t)) := by field_simp [hc.ne', ht.ne']; ring
      nlinarith
    have hpre : (4 * π * (c * t)) ^ (-d / 2) = K_exp * (4 * π * (2 * c * t)) ^ (-d / 2) := by
      rw [show 4 * π * (2 * c * t) = 2 * (4 * π * (c * t)) by ring,
        mul_rpow zero_le_two (by positivity), ← mul_assoc, ← mul_assoc,
        show K_exp * (2 : ℝ) ^ (-d / 2) = 1 by
          dsimp [K_exp]; rw [← rpow_add zero_lt_two]; ring_nf; exact rpow_zero 2,
        one_mul]
    simp only [heatKernel_apply]
    calc _ = (4 * π * (c * t)) ^ (-d / 2) *
            Real.exp (κ * ‖z‖ + -lam ^ 2 * t + -‖z‖ ^ 2 / (4 * (c * t))) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ (4 * π * (c * t)) ^ (-d / 2) *
            Real.exp (-(lam ^ 2 / 2) * t + -‖z‖ ^ 2 / (4 * (2 * c * t))) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsum) (by positivity)
      _ = _ := by rw [hpre, Real.exp_add]; ring
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ y : E, ENNReal.ofReal (Real.exp (κ * ‖x₁ - y‖) *
        (Real.exp (-lam ^ 2 * t) * |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)|) *
        ‖y - x₁‖ ^ α * w y)) ≤
      ENNReal.ofReal (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ) * M_c *
        δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ)) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    by_cases htd : t ≤ δ ^ 2
    · have ht_pow : ∀ {p : ℝ}, 0 ≤ p → t ^ p ≤ δ ^ (2 * p) := fun {p} hp ↦ by
        calc t ^ p ≤ (δ ^ 2) ^ p := rpow_le_rpow ht0.le htd hp
          _ = δ ^ (2 * p) := by rw [← rpow_natCast δ 2, ← rpow_mul hδ.le]; norm_cast
      have hpt : ∀ y : E,
          Real.exp (κ * ‖x₁ - y‖) * (Real.exp (-lam ^ 2 * t) *
            |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)|) * ‖y - x₁‖ ^ α * w y ≤
          K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
            (D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₁ - y) * w y) +
             D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₂ - y) * w y) +
             δ ^ α * (heatKernel (2 * t) (x₂ - y) * w y)) := fun y ↦ by
        have htri : |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)| ≤
            heatKernel t (x₁ - y) + heatKernel t (x₂ - y) := by
          have := abs_sub (heatKernel t (x₁ - y)) (heatKernel t (x₂ - y))
          rwa [abs_of_pos (heatKernel_pos ht0 _), abs_of_pos (heatKernel_pos ht0 _)] at this
        have h1 : Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) * heatKernel t (x₁ - y) *
              ‖y - x₁‖ ^ α ≤
            K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
              (D₀ * t ^ (α / 2) * heatKernel (4 * t) (x₁ - y)) := by
          rw [norm_sub_rev y x₁]
          have hD := hD₀ t ht0 (x₁ - y)
          have habs := hexp_abs (c := 2) zero_lt_two (by norm_num) ht0 (x₁ - y)
          rw [show 2 * 2 * t = 4 * t by ring] at habs
          calc _ = Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) *
                  (‖x₁ - y‖ ^ α * heatKernel t (x₁ - y)) := by ring
            _ ≤ Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) *
                  (D₀ * t ^ (α / 2) * heatKernel (2 * t) (x₁ - y)) := by gcongr
            _ = D₀ * t ^ (α / 2) * (Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) *
                  heatKernel (2 * t) (x₁ - y)) := by ring
            _ ≤ D₀ * t ^ (α / 2) * (K_exp * Real.exp (-(lam ^ 2 / 2) * t) *
                  heatKernel (4 * t) (x₁ - y)) := by gcongr
            _ ≤ D₀ * t ^ (α / 2) * (K_exp * Real.exp (-(lam ^ 2 / 2) * t) *
                  heatKernel (4 * t) (x₁ - y)) * Real.exp (κ * δ) :=
                le_mul_of_one_le_right
                  (mul_nonneg (by positivity) (mul_nonneg (by positivity)
                    (heatKernel_pos (by positivity) _).le))
                  (one_le_exp (by positivity))
            _ = _ := by ring
        have h2 : Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) * heatKernel t (x₂ - y) *
              ‖y - x₁‖ ^ α ≤
            K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
              (D₀ * t ^ (α / 2) * heatKernel (4 * t) (x₂ - y) +
               δ ^ α * heatKernel (2 * t) (x₂ - y)) := by
          have htri_y : ‖x₁ - y‖ ≤ δ + ‖x₂ - y‖ := by
            have : x₁ - y = (x₁ - x₂) + (x₂ - y) := by abel
            rw [this]; exact norm_add_le _ _
          have hex : Real.exp (κ * ‖x₁ - y‖) ≤ Real.exp (κ * δ) * Real.exp (κ * ‖x₂ - y‖) := by
            rw [← Real.exp_add, ← mul_add]
            exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri_y hκ)
          have hna : ‖y - x₁‖ ^ α ≤ δ ^ α + ‖x₂ - y‖ ^ α := by
            rw [norm_sub_rev y x₁]
            exact (rpow_le_rpow (norm_nonneg _) htri_y hα0).trans
              (hrpow_add_le δ ‖x₂ - y‖ hδ.le (norm_nonneg _))
          have hD := hD₀ t ht0 (x₂ - y)
          have habs1 := hexp_abs (c := 1) zero_lt_one (by norm_num) ht0 (x₂ - y)
          rw [one_mul, mul_one] at habs1
          have habs2 := hexp_abs (c := 2) zero_lt_two (by norm_num) ht0 (x₂ - y)
          rw [show 2 * 2 * t = 4 * t by ring] at habs2
          calc _ ≤ (Real.exp (κ * δ) * Real.exp (κ * ‖x₂ - y‖)) * Real.exp (-lam ^ 2 * t) *
                  heatKernel t (x₂ - y) * (δ ^ α + ‖x₂ - y‖ ^ α) := by
                gcongr
                · exact mul_nonneg (by positivity) (heatKernel_pos ht0 _).le
                · exact (heatKernel_pos ht0 _).le
            _ = Real.exp (κ * δ) * (δ ^ α * (Real.exp (κ * ‖x₂ - y‖) *
                  Real.exp (-lam ^ 2 * t) * heatKernel t (x₂ - y)) +
                Real.exp (κ * ‖x₂ - y‖) * Real.exp (-lam ^ 2 * t) *
                  (‖x₂ - y‖ ^ α * heatKernel t (x₂ - y))) := by ring
            _ ≤ Real.exp (κ * δ) * (δ ^ α * (K_exp * Real.exp (-(lam ^ 2 / 2) * t) *
                  heatKernel (2 * t) (x₂ - y)) +
                D₀ * t ^ (α / 2) * (Real.exp (κ * ‖x₂ - y‖) * Real.exp (-lam ^ 2 * t) *
                  heatKernel (2 * t) (x₂ - y))) := by
                have h3 : Real.exp (κ * ‖x₂ - y‖) * Real.exp (-lam ^ 2 * t) *
                    (‖x₂ - y‖ ^ α * heatKernel t (x₂ - y)) ≤
                    D₀ * t ^ (α / 2) * (Real.exp (κ * ‖x₂ - y‖) * Real.exp (-lam ^ 2 * t) *
                      heatKernel (2 * t) (x₂ - y)) := by
                  calc _ ≤ Real.exp (κ * ‖x₂ - y‖) * Real.exp (-lam ^ 2 * t) *
                        (D₀ * t ^ (α / 2) * heatKernel (2 * t) (x₂ - y)) := by gcongr
                    _ = _ := by ring
                gcongr
            _ ≤ Real.exp (κ * δ) * (δ ^ α * (K_exp * Real.exp (-(lam ^ 2 / 2) * t) *
                  heatKernel (2 * t) (x₂ - y)) +
                D₀ * t ^ (α / 2) * (K_exp * Real.exp (-(lam ^ 2 / 2) * t) *
                  heatKernel (4 * t) (x₂ - y))) := by gcongr
            _ = _ := by ring
        calc _ ≤ Real.exp (κ * ‖x₁ - y‖) * (Real.exp (-lam ^ 2 * t) *
                (heatKernel t (x₁ - y) + heatKernel t (x₂ - y))) * ‖y - x₁‖ ^ α * w y := by
              gcongr; exact hwnn y
          _ ≤ _ := by
              have := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (hwnn y)
              linarith
      obtain ⟨hi41, hl41⟩ := hwK (4 * t) (by positivity) x₁
      obtain ⟨hi42, hl42⟩ := hwK (4 * t) (by positivity) x₂
      obtain ⟨hi22, hl22⟩ := hwK (2 * t) (by positivity) x₂
      have hint_rhs : Integrable (fun y : E ↦
          K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
            (D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₁ - y) * w y) +
             D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₂ - y) * w y) +
             δ ^ α * (heatKernel (2 * t) (x₂ - y) * w y))) volume :=
        (((hi41.const_mul _).add (hi42.const_mul _)).add (hi22.const_mul _)).const_mul _
      refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hpt y)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (add_nonneg (add_nonneg
          (mul_nonneg (by positivity)
            (mul_nonneg (heatKernel_pos (by positivity) _).le (hwnn y)))
          (mul_nonneg (by positivity)
            (mul_nonneg (heatKernel_pos (by positivity) _).le (hwnn y))))
          (mul_nonneg (by positivity)
            (mul_nonneg (heatKernel_pos (by positivity) _).le (hwnn y)))))]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq_rhs : (∫ y : E, K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
            (D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₁ - y) * w y) +
             D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₂ - y) * w y) +
             δ ^ α * (heatKernel (2 * t) (x₂ - y) * w y))) =
          K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
            (D₀ * t ^ (α / 2) * (∫ y : E, heatKernel (4 * t) (x₁ - y) * w y) +
             D₀ * t ^ (α / 2) * (∫ y : E, heatKernel (4 * t) (x₂ - y) * w y) +
             δ ^ α * (∫ y : E, heatKernel (2 * t) (x₂ - y) * w y)) := by
        have hi_a : Integrable (fun y : E ↦
            D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₁ - y) * w y)) volume := hi41.const_mul _
        have hi_b : Integrable (fun y : E ↦
            D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₂ - y) * w y)) volume := hi42.const_mul _
        have hi_c : Integrable (fun y : E ↦
            δ ^ α * (heatKernel (2 * t) (x₂ - y) * w y)) volume := hi22.const_mul _
        have hi_ab : Integrable (fun y : E ↦
            D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₁ - y) * w y) +
            D₀ * t ^ (α / 2) * (heatKernel (4 * t) (x₂ - y) * w y)) volume := hi_a.add hi_b
        rw [integral_const_mul, integral_add hi_ab hi_c, integral_add hi_a hi_b,
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [heq_rhs]
      have h4t : (π * (4 * t)) ^ (-1 / 2 : ℝ) = (4 * π) ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
        rw [show π * (4 * t) = (4 * π) * t by ring, mul_rpow (by positivity) ht0.le]
      have h2t : (π * (2 * t)) ^ (-1 / 2 : ℝ) = (2 * π) ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
        rw [show π * (2 * t) = (2 * π) * t by ring, mul_rpow (by positivity) ht0.le]
      have hp1 : t ^ (α / 2) * t ^ (-1 / 2 : ℝ) = t ^ ((2 * α + 1) / 4) * t ^ (-3 / 4 : ℝ) := by
        rw [← rpow_add ht0, ← rpow_add ht0]; congr 1; ring
      have hp2 : t ^ (-1 / 2 : ℝ) = t ^ (1 / 4 : ℝ) * t ^ (-3 / 4 : ℝ) := by
        rw [← rpow_add ht0]; congr 1; norm_num
      have htp1 : t ^ ((2 * α + 1) / 4) ≤ δ ^ (α + 1 / 2) := by
        have := ht_pow (p := (2 * α + 1) / 4) (by linarith)
        rwa [show 2 * ((2 * α + 1) / 4) = α + 1 / 2 by ring] at this
      have htp2 : δ ^ α * t ^ (1 / 4 : ℝ) ≤ δ ^ (α + 1 / 2) := by
        have := ht_pow (p := 1 / 4) (by norm_num)
        rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at this
        calc δ ^ α * t ^ (1 / 4 : ℝ) ≤ δ ^ α * δ ^ (1 / 2 : ℝ) := by gcongr
          _ = δ ^ (α + 1 / 2) := (rpow_add hδ _ _).symm
      calc _ ≤ K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
              (D₀ * t ^ (α / 2) * (W * (π * (4 * t)) ^ (-1 / 2 : ℝ)) +
               D₀ * t ^ (α / 2) * (W * (π * (4 * t)) ^ (-1 / 2 : ℝ)) +
               δ ^ α * (W * (π * (2 * t)) ^ (-1 / 2 : ℝ))) := by gcongr
        _ = K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ) *
              (2 * D₀ * (4 * π) ^ (-1 / 2 : ℝ) * (t ^ ((2 * α + 1) / 4) * t ^ (-3 / 4 : ℝ)) +
               (2 * π) ^ (-1 / 2 : ℝ) * ((δ ^ α * t ^ (1 / 4 : ℝ)) * t ^ (-3 / 4 : ℝ))) := by
            rw [h4t, h2t, ← hp1, mul_assoc (δ ^ α), ← hp2]; ring
        _ ≤ K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ) *
              (2 * D₀ * (4 * π) ^ (-1 / 2 : ℝ) * (δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ)) +
               (2 * π) ^ (-1 / 2 : ℝ) * (δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ))) := by gcongr
        _ = K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ) *
              (2 * D₀ * (4 * π) ^ (-1 / 2 : ℝ) + (2 * π) ^ (-1 / 2 : ℝ)) *
              δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ) := by ring
        _ ≤ _ := by
            have : 2 * D₀ * (4 * π) ^ (-1 / 2 : ℝ) + (2 * π) ^ (-1 / 2 : ℝ) ≤ M_c := by
              dsimp [M_c]
              linarith [show 0 ≤ D₁ * (4 * π) ^ (-1 / 2 : ℝ) + D₂ * (8 * π) ^ (-1 / 2 : ℝ)
                by positivity]
            gcongr
    · push Not at htd
      have htp_neg : ∀ {p : ℝ}, p ≤ 0 → t ^ p ≤ δ ^ (2 * p) := fun {p} hp ↦ by
        calc t ^ p ≤ (δ ^ 2) ^ p := rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ) htd.le hp
          _ = δ ^ (2 * p) := by rw [← rpow_natCast δ 2, ← rpow_mul hδ.le]; norm_cast
      have hpt : ∀ y : E,
          Real.exp (κ * ‖x₁ - y‖) * (Real.exp (-lam ^ 2 * t) *
            |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)|) * ‖y - x₁‖ ^ α * w y ≤
          ∫ s in Icc (0 : ℝ) 1, K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
            (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (heatKernel (4 * t) (γ s - y) * w y) +
             D₂ * δ * t ^ ((α - 1) / 2) * (heatKernel (8 * t) (γ s - y) * w y)) := fun y ↦ by
        have hfac : 0 ≤ Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) * ‖y - x₁‖ ^ α * w y :=
          mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
            (rpow_nonneg (norm_nonneg _) _)) (hwnn y)
        calc _ = (Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) * ‖y - x₁‖ ^ α * w y) *
                |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)| := by ring
          _ ≤ (Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) * ‖y - x₁‖ ^ α * w y) *
                (δ * ∫ s in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖) :=
              mul_le_mul_of_nonneg_left (hKdiff_ftc ht0 y) hfac
          _ = ∫ s in Icc (0 : ℝ) 1, (Real.exp (κ * ‖x₁ - y‖) * Real.exp (-lam ^ 2 * t) * w y * δ) *
                (‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ * ‖y - x₁‖ ^ α) := by
              rw [← mul_assoc, ← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
          _ ≤ _ := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun s hs ↦ ?_
              · exact (((((contDiff_heatKernel (k := ⊤) t).continuous_iteratedFDeriv (by simp)).comp
                  (((continuous_const.add (continuous_id.smul continuous_const)).sub
                    continuous_const))).norm.mul continuous_const).continuousOn.const_mul
                  _).integrableOn_compact isCompact_Icc
              · refine ((((((contDiff_heatKernel (k := ⊤) (4 * t)).continuous.comp
                  (((continuous_const.add (continuous_id.smul continuous_const)).sub
                    continuous_const))).mul continuous_const).const_mul _).add
                  ((((contDiff_heatKernel (k := ⊤) (8 * t)).continuous.comp
                  (((continuous_const.add (continuous_id.smul continuous_const)).sub
                    continuous_const))).mul continuous_const).const_mul
                  _)).continuousOn.const_mul _).integrableOn_compact isCompact_Icc
              · have htri : ‖x₁ - y‖ ≤ δ + ‖γ s - y‖ := by
                  calc ‖x₁ - y‖ = ‖(x₁ - γ s) + (γ s - y)‖ := by abel_nf
                    _ ≤ ‖x₁ - γ s‖ + ‖γ s - y‖ := norm_add_le _ _
                    _ ≤ δ + ‖γ s - y‖ := by gcongr; exact hγ_dist s hs
                have hex : Real.exp (κ * ‖x₁ - y‖) ≤
                    Real.exp (κ * δ) * Real.exp (κ * ‖γ s - y‖) := by
                  rw [← Real.exp_add, ← mul_add]
                  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hκ)
                have hna : ‖y - x₁‖ ^ α ≤ δ ^ α + ‖γ s - y‖ ^ α := by
                  rw [norm_sub_rev y x₁]
                  exact (rpow_le_rpow (norm_nonneg _) htri hα0).trans
                    (hrpow_add_le δ ‖γ s - y‖ hδ.le (norm_nonneg _))
                have hD1' := hD₁ t ht0 (γ s - y); rw [Nat.cast_one] at hD1'
                have hD2' := hD₂ t ht0 (γ s - y); rw [Nat.cast_one] at hD2'
                have habs2 := hexp_abs (c := 2) zero_lt_two (by norm_num) ht0 (γ s - y)
                rw [show 2 * 2 * t = 4 * t by ring] at habs2
                have habs4 := hexp_abs (c := 4) (by norm_num) le_rfl ht0 (γ s - y)
                rw [show 2 * 4 * t = 8 * t by ring] at habs4
                have hδα1 : δ * δ ^ α = δ ^ (α + 1) := by
                  conv_lhs => enter [1]; rw [← rpow_one δ]
                  rw [← rpow_add hδ, add_comm]
                calc _ ≤ (Real.exp (κ * δ) * Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                        w y * δ) * (‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ *
                          (δ ^ α + ‖γ s - y‖ ^ α)) := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hex (exp_pos _).le) (hwnn y)) hδ.le)
                        (mul_le_mul_of_nonneg_left hna (norm_nonneg _))
                        (mul_nonneg (norm_nonneg _) (rpow_nonneg (norm_nonneg _) _))
                        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le
                          (exp_pos _).le) (exp_pos _).le) (hwnn y)) hδ.le)
                  _ = Real.exp (κ * δ) * w y * (δ * δ ^ α *
                        (Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                          ‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖) +
                      δ * (Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                        (‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ * ‖γ s - y‖ ^ α))) := by ring
                  _ ≤ Real.exp (κ * δ) * w y *
                        (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) *
                          (Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                            heatKernel (2 * t) (γ s - y)) +
                        D₂ * δ * t ^ ((α - 1) / 2) *
                          (Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                            heatKernel (4 * t) (γ s - y))) := by
                      rw [← hδα1]
                      have hA' : Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                            ‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ ≤
                          D₁ * t ^ (-1 / 2 : ℝ) * (Real.exp (κ * ‖γ s - y‖) *
                            Real.exp (-lam ^ 2 * t) * heatKernel (2 * t) (γ s - y)) := by
                        calc _ ≤ Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                              (D₁ * t ^ (-1 / 2 : ℝ) * heatKernel (2 * t) (γ s - y)) := by gcongr
                          _ = _ := by ring
                      have hB' : Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                            (‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ * ‖γ s - y‖ ^ α) ≤
                          D₂ * t ^ ((α - 1) / 2) * (Real.exp (κ * ‖γ s - y‖) *
                            Real.exp (-lam ^ 2 * t) * heatKernel (4 * t) (γ s - y)) := by
                        calc _ ≤ Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                              (D₂ * t ^ ((α - 1) / 2) * heatKernel (4 * t) (γ s - y)) := by gcongr
                          _ = _ := by ring
                      have hcomb : δ * δ ^ α * (Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                              ‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖) +
                            δ * (Real.exp (κ * ‖γ s - y‖) * Real.exp (-lam ^ 2 * t) *
                              (‖iteratedFDeriv ℝ 1 (heatKernel t) (γ s - y)‖ * ‖γ s - y‖ ^ α)) ≤
                          D₁ * (δ * δ ^ α) * t ^ (-1 / 2 : ℝ) * (Real.exp (κ * ‖γ s - y‖) *
                            Real.exp (-lam ^ 2 * t) * heatKernel (2 * t) (γ s - y)) +
                          D₂ * δ * t ^ ((α - 1) / 2) * (Real.exp (κ * ‖γ s - y‖) *
                            Real.exp (-lam ^ 2 * t) * heatKernel (4 * t) (γ s - y)) := by
                        have h1' := mul_le_mul_of_nonneg_left hA' (by positivity : 0 ≤ δ * δ ^ α)
                        have h2' := mul_le_mul_of_nonneg_left hB' hδ.le
                        linarith
                      exact mul_le_mul_of_nonneg_left hcomb (mul_nonneg (exp_pos _).le (hwnn y))
                  _ ≤ Real.exp (κ * δ) * w y *
                        (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) *
                          (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * heatKernel (4 * t) (γ s - y)) +
                        D₂ * δ * t ^ ((α - 1) / 2) *
                          (K_exp * Real.exp (-(lam ^ 2 / 2) * t) *
                            heatKernel (8 * t) (γ s - y))) := by
                      gcongr; exact mul_nonneg (exp_pos _).le (hwnn y)
                  _ = _ := by ring
      have hmeas_ys : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal
          (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
            (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (heatKernel (4 * t) (γ p.2 - p.1) * w p.1) +
             D₂ * δ * t ^ ((α - 1) / 2) * (heatKernel (8 * t) (γ p.2 - p.1) * w p.1)))) := by
        refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
        have hK4 : Measurable (fun p : E × ℝ ↦ heatKernel (4 * t) (γ p.2 - p.1)) := by
          simp only [heatKernel_apply]; fun_prop
        have hK8 : Measurable (fun p : E × ℝ ↦ heatKernel (8 * t) (γ p.2 - p.1)) := by
          simp only [heatKernel_apply]; fun_prop
        exact (measurable_const.mul (hK4.mul (hw.comp measurable_fst))).add
          (measurable_const.mul (hK8.mul (hw.comp measurable_fst)))
      calc _ ≤ ∫⁻ y : E, ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal
              (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
                (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (heatKernel (4 * t) (γ s - y) * w y) +
                 D₂ * δ * t ^ ((α - 1) / 2) * (heatKernel (8 * t) (γ s - y) * w y))) :=
            (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hpt y)).trans
              (lintegral_mono fun _ ↦ TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal)
        _ = ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ y : E, ENNReal.ofReal
              (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
                (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (heatKernel (4 * t) (γ s - y) * w y) +
                 D₂ * δ * t ^ ((α - 1) / 2) * (heatKernel (8 * t) (γ s - y) * w y))) :=
            lintegral_lintegral_swap hmeas_ys.aemeasurable
        _ ≤ ∫⁻ _s in Icc (0 : ℝ) 1, ENNReal.ofReal
              (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ) * M_c *
                δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ)) := by
            refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s _ ↦ ?_)
            obtain ⟨hi4, hl4⟩ := hwK (4 * t) (by positivity) (γ s)
            obtain ⟨hi8, hl8⟩ := hwK (8 * t) (by positivity) (γ s)
            have hint_rhs : Integrable (fun y : E ↦
                K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
                  (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (heatKernel (4 * t) (γ s - y) * w y) +
                   D₂ * δ * t ^ ((α - 1) / 2) * (heatKernel (8 * t) (γ s - y) * w y))) volume :=
              ((hi4.const_mul _).add (hi8.const_mul _)).const_mul _
            rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
              (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (add_nonneg
                (mul_nonneg (by positivity)
                  (mul_nonneg (heatKernel_pos (by positivity) _).le (hwnn y)))
                (mul_nonneg (by positivity)
                  (mul_nonneg (heatKernel_pos (by positivity) _).le (hwnn y)))))]
            refine ENNReal.ofReal_le_ofReal ?_
            have heq_rhs : (∫ y : E, K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
                  (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (heatKernel (4 * t) (γ s - y) * w y) +
                   D₂ * δ * t ^ ((α - 1) / 2) * (heatKernel (8 * t) (γ s - y) * w y))) =
                K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
                  (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) *
                    (∫ y : E, heatKernel (4 * t) (γ s - y) * w y) +
                   D₂ * δ * t ^ ((α - 1) / 2) *
                    (∫ y : E, heatKernel (8 * t) (γ s - y) * w y)) := by
              have hi_a : Integrable (fun y : E ↦
                  D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (heatKernel (4 * t) (γ s - y) * w y))
                  volume := hi4.const_mul _
              have hi_b : Integrable (fun y : E ↦
                  D₂ * δ * t ^ ((α - 1) / 2) * (heatKernel (8 * t) (γ s - y) * w y))
                  volume := hi8.const_mul _
              rw [integral_const_mul, integral_add hi_a hi_b, integral_const_mul,
                integral_const_mul]
            rw [heq_rhs]
            have h4t : (π * (4 * t)) ^ (-1 / 2 : ℝ) =
                (4 * π) ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
              rw [show π * (4 * t) = (4 * π) * t by ring, mul_rpow (by positivity) ht0.le]
            have h8t : (π * (8 * t)) ^ (-1 / 2 : ℝ) =
                (8 * π) ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
              rw [show π * (8 * t) = (8 * π) * t by ring, mul_rpow (by positivity) ht0.le]
            have hp1 : δ ^ (α + 1) * (t ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) ≤
                δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ) := by
              rw [show t ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) = t ^ (-1 / 4 : ℝ) * t ^ (-3 / 4 : ℝ) by
                rw [← rpow_add ht0, ← rpow_add ht0]; congr 1; norm_num]
              have h1 := htp_neg (p := -1 / 4) (by norm_num)
              rw [show (2 : ℝ) * (-1 / 4) = -1 / 2 by norm_num] at h1
              calc _ = (δ ^ (α + 1) * t ^ (-1 / 4 : ℝ)) * t ^ (-3 / 4 : ℝ) := by ring
                _ ≤ (δ ^ (α + 1) * δ ^ (-1 / 2 : ℝ)) * t ^ (-3 / 4 : ℝ) := by gcongr
                _ = δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ) := by
                    rw [← rpow_add hδ]; congr 2; ring
            have hp2 : δ * (t ^ ((α - 1) / 2) * t ^ (-1 / 2 : ℝ)) ≤
                δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ) := by
              rw [show t ^ ((α - 1) / 2) * t ^ (-1 / 2 : ℝ) =
                  t ^ ((2 * α - 1) / 4) * t ^ (-3 / 4 : ℝ) by
                rw [← rpow_add ht0, ← rpow_add ht0]; congr 1; ring]
              have h1 := htp_neg (p := (2 * α - 1) / 4) (by linarith)
              rw [show 2 * ((2 * α - 1) / 4) = α - 1 / 2 by ring] at h1
              calc _ = (δ * t ^ ((2 * α - 1) / 4)) * t ^ (-3 / 4 : ℝ) := by ring
                _ ≤ (δ * δ ^ (α - 1 / 2)) * t ^ (-3 / 4 : ℝ) := by gcongr
                _ = δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ) := by
                    conv_lhs => enter [1, 1]; rw [← rpow_one δ]
                    rw [← rpow_add hδ]; congr 2; ring
            calc _ ≤ K_exp * Real.exp (-(lam ^ 2 / 2) * t) * Real.exp (κ * δ) *
                    (D₁ * δ ^ (α + 1) * t ^ (-1 / 2 : ℝ) * (W * (π * (4 * t)) ^ (-1 / 2 : ℝ)) +
                     D₂ * δ * t ^ ((α - 1) / 2) * (W * (π * (8 * t)) ^ (-1 / 2 : ℝ))) := by gcongr
              _ = K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ) *
                    (D₁ * (4 * π) ^ (-1 / 2 : ℝ) *
                      (δ ^ (α + 1) * (t ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) +
                     D₂ * (8 * π) ^ (-1 / 2 : ℝ) *
                      (δ * (t ^ ((α - 1) / 2) * t ^ (-1 / 2 : ℝ)))) := by
                  rw [h4t, h8t]; ring
              _ ≤ K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ) *
                    (D₁ * (4 * π) ^ (-1 / 2 : ℝ) + D₂ * (8 * π) ^ (-1 / 2 : ℝ)) *
                    δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ) := by
                  have := add_le_add
                    (mul_le_mul_of_nonneg_left hp1
                      (by positivity : 0 ≤ D₁ * (4 * π) ^ (-1 / 2 : ℝ)))
                    (mul_le_mul_of_nonneg_left hp2
                      (by positivity : 0 ≤ D₂ * (8 * π) ^ (-1 / 2 : ℝ)))
                  have h' := mul_le_mul_of_nonneg_left this
                    (by positivity :
                      0 ≤ K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W * Real.exp (κ * δ))
                  linarith
              _ ≤ _ := by
                  have : D₁ * (4 * π) ^ (-1 / 2 : ℝ) + D₂ * (8 * π) ^ (-1 / 2 : ℝ) ≤ M_c := by
                    dsimp [M_c]
                    linarith [show 0 ≤ 2 * D₀ * (4 * π) ^ (-1 / 2 : ℝ) + (2 * π) ^ (-1 / 2 : ℝ)
                      by positivity]
                  gcongr
        _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  -- Tonelli + time integration over `Ioi 0`:
  have hlint : (∫⁻ y : E, ENNReal.ofReal (Real.exp (κ * ‖x₁ - y‖) *
        |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| * ‖y - x₁‖ ^ α * w y)) ≤
      ENNReal.ofReal (2 * K_exp * M_c * (I_34 + 1) * W * Real.exp (κ * δ) *
        lam ^ (-1 / 2 : ℝ) * δ ^ (α + 1 / 2)) := by
    have hE_nt : Nontrivial E := ⟨⟨x₁, x₂, hxy⟩⟩
    have hae : ∀ᵐ y : E ∂volume, y ≠ x₁ ∧ y ≠ x₂ :=
      (by rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton x₁ : ∀ᵐ y, y ≠ x₁).and
      (by rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton x₂ : ∀ᵐ y, y ≠ x₂)
    have hmeas_ty : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal (Real.exp (κ * ‖x₁ - p.1‖) *
        (Real.exp (-lam ^ 2 * p.2) * |heatKernel p.2 (x₁ - p.1) - heatKernel p.2 (x₂ - p.1)|) *
        ‖p.1 - x₁‖ ^ α * w p.1)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hK1 : Measurable (fun p : E × ℝ ↦ heatKernel p.2 (x₁ - p.1)) := by
        simp only [heatKernel_apply]; fun_prop
      have hK2 : Measurable (fun p : E × ℝ ↦ heatKernel p.2 (x₂ - p.1)) := by
        simp only [heatKernel_apply]; fun_prop
      exact (((measurable_exp.comp (measurable_const.mul
          ((continuous_const.sub continuous_id).norm.measurable.comp measurable_fst))).mul
        ((measurable_exp.comp (measurable_const.mul measurable_snd)).mul
          (continuous_abs.measurable.comp (hK1.sub hK2)))).mul
        (((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hα0).measurable.comp
          measurable_fst)).mul (hw.comp measurable_fst)
    have hstep1 : (∫⁻ y : E, ENNReal.ofReal (Real.exp (κ * ‖x₁ - y‖) *
          |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| * ‖y - x₁‖ ^ α * w y)) ≤
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : E, ENNReal.ofReal (Real.exp (κ * ‖x₁ - y‖) *
          (Real.exp (-lam ^ 2 * t) * |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)|) *
          ‖y - x₁‖ ^ α * w y) := by
      rw [← lintegral_lintegral_swap hmeas_ty.aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with y ⟨hy1, hy2⟩
      have hfac : 0 ≤ Real.exp (κ * ‖x₁ - y‖) * ‖y - x₁‖ ^ α * w y :=
        mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (norm_nonneg _) _)) (hwnn y)
      have hY : |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| ≤
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) *
            |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)| := by
        rw [yukawaKernel_def, yukawaKernel_def,
          ← integral_sub (integrableOn_exp_mul_heatKernel_Ioi hlam (sub_ne_zero.mpr hy1.symm))
            (integrableOn_exp_mul_heatKernel_Ioi hlam (sub_ne_zero.mpr hy2.symm))]
        calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel t (x₁ - y) -
                Real.exp (-lam ^ 2 * t) * heatKernel t (x₂ - y)‖
            ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-lam ^ 2 * t) * heatKernel t (x₁ - y) -
                Real.exp (-lam ^ 2 * t) * heatKernel t (x₂ - y)‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) *
                |heatKernel t (x₁ - y) - heatKernel t (x₂ - y)| :=
              setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
                rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      rw [show Real.exp (κ * ‖x₁ - y‖) *
            |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| * ‖y - x₁‖ ^ α * w y =
          (Real.exp (κ * ‖x₁ - y‖) * ‖y - x₁‖ ^ α * w y) *
            |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| by ring]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hY hfac)).trans ?_
      rw [ENNReal.ofReal_mul hfac]
      refine (mul_le_mul_of_nonneg_left
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal (by positivity)).trans_eq ?_
      rw [← lintegral_const_mul'' _ (by
        have hK1 : Measurable (fun t : ℝ ↦ heatKernel t (x₁ - y)) := by
          simp only [heatKernel_apply]; fun_prop
        have hK2 : Measurable (fun t : ℝ ↦ heatKernel t (x₂ - y)) := by
          simp only [heatKernel_apply]; fun_prop
        exact (ENNReal.measurable_ofReal.comp ((measurable_exp.comp
          (measurable_const.mul measurable_id)).mul
          (continuous_abs.measurable.comp (hK1.sub hK2)))).aemeasurable)]
      exact lintegral_congr fun t ↦ by rw [← ENNReal.ofReal_mul hfac]; congr 1; ring
    refine hstep1.trans ((setLIntegral_mono_ae' measurableSet_Ioi
      (ae_of_all _ fun t ht ↦ hslice t ht)).trans ?_)
    set B_c := K_exp * W * Real.exp (κ * δ) * M_c * δ ^ (α + 1 / 2)
    have hint_B : IntegrableOn
        (fun t : ℝ ↦ B_c * (t ^ (-3 / 4 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t)))
        (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_Ioi (a := -3 / 4) (c := lam ^ 2 / 2) (by norm_num)
        (by positivity)).const_mul B_c
    rw [show (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * W *
          Real.exp (κ * δ) * M_c * δ ^ (α + 1 / 2) * t ^ (-3 / 4 : ℝ))) =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (B_c * (t ^ (-3 / 4 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t)))
        from lintegral_congr fun _ ↦ by dsimp [B_c]; congr 1; ring,
      ← ofReal_integral_eq_lintegral_ofReal hint_B (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (by positivity) (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_rpow_mul_exp_Ioi_eq (by positivity : 0 < lam ^ 2 / 2)]
    have hpow : (lam ^ 2 / 2) ^ (-((-3 / 4 : ℝ) + 1)) ≤ 2 * lam ^ (-1 / 2 : ℝ) := by
      rw [show -((-3 / 4 : ℝ) + 1) = -1 / 4 by norm_num, div_eq_mul_inv,
        mul_rpow (sq_nonneg lam) (by positivity), ← rpow_natCast lam 2, ← rpow_mul hlam.le,
        Nat.cast_ofNat, show (2 : ℝ) * (-1 / 4) = -1 / 2 by norm_num, inv_rpow zero_le_two,
        show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, rpow_neg zero_le_two, inv_inv]
      have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
        (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (rpow_one 2)
      nlinarith [rpow_pos_of_pos hlam (-1 / 2 : ℝ)]
    calc B_c * ((lam ^ 2 / 2) ^ (-((-3 / 4 : ℝ) + 1)) * I_34)
        ≤ B_c * (2 * lam ^ (-1 / 2 : ℝ) * (I_34 + 1)) := by gcongr; linarith
      _ = _ := by dsimp [B_c]; ring
  have hmeas_Y : AEStronglyMeasurable
      (fun y : E ↦ |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)|) volume :=
    (((integrable_yukawaKernel (E := E) hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x₁)).sub
      ((integrable_yukawaKernel (E := E) hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x₂))).norm
  have hmeas : AEStronglyMeasurable (fun y : E ↦ Real.exp (κ * ‖x₁ - y‖) *
      |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| * ‖y - x₁‖ ^ α * w y) volume :=
    ((((continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id).norm)).aestronglyMeasurable).mul hmeas_Y).mul
      ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦
        Or.inr hα0).aestronglyMeasurable).mul hw.aestronglyMeasurable
  have hnn : ∀ y : E, 0 ≤ Real.exp (κ * ‖x₁ - y‖) *
      |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| * ‖y - x₁‖ ^ α * w y := fun y ↦
    mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (abs_nonneg _))
      (rpow_nonneg (norm_nonneg _) _)) (hwnn y)
  have hint : Integrable (fun y : E ↦ Real.exp (κ * ‖x₁ - y‖) *
      |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| * ‖y - x₁‖ ^ α * w y) volume :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm ▸ hlint)⟩


end CoulombEigenfunction
