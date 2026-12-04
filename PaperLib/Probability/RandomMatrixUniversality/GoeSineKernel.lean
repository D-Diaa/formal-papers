module

public import PaperLib.Probability.RandomMatrixUniversality.GoeSineLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Uniform Bulk Convergence of Rescaled GOE Matrix Kernels

This module proves locally uniform convergence of the bulk-rescaled finite-`N` GOE `2 × 2` block
matrix kernel entries `(S_N, D_N, I_N^{\text{smooth}})` (both even `N = 2(m+1)` and odd `N = 2m+1`)
to the GOE Dyson sine kernel `(goeSineS, goeSineD, goeSineISmooth)` uniformly over compact bulk
centers `u ∈ [a₀, b₀] ⊂ (-2, 2)` and spectral arguments `s, t ∈ [-R, R]`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Part 1: Bulk coordinates and uniform GUE kernel convergence -/

/-- Bulk inverse-spacing scale `α_N(u) = √(2 N) ρ_sc(u)`. -/
def goeBulkAlpha (N : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u

/-- Bulk-rescaled spectral coordinate `c_N(u) + s / α_N(u)` with `c_N(u) = √(N / 2) u`. -/
def goeBulkCoord (N : ℕ) (u s : ℝ) : ℝ :=
  Real.sqrt ((N : ℝ) / 2) * u + s / goeBulkAlpha N u

/-- Definitional expansion of `ProbabilityTheory.goeBulkAlpha`. -/
theorem goeBulkAlpha_def (N : ℕ) (u : ℝ) :
    goeBulkAlpha N u = Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u := rfl

/-- Definitional expansion of `ProbabilityTheory.goeBulkCoord`. -/
theorem goeBulkCoord_def (N : ℕ) (u s : ℝ) :
    goeBulkCoord N u s = Real.sqrt ((N : ℝ) / 2) * u + s / goeBulkAlpha N u := rfl

@[simp] theorem goeBulkAlpha_zero (u : ℝ) : goeBulkAlpha 0 u = 0 := by
  simp [goeBulkAlpha]

@[simp] theorem goeBulkCoord_zero (N : ℕ) (u : ℝ) :
    goeBulkCoord N u 0 = Real.sqrt ((N : ℝ) / 2) * u := by
  simp [goeBulkCoord]

/-- Relation between `rescaledGueBulkKernel` and `hermiteKernel` via `goeBulkCoord`. -/
theorem rescaledGueBulkKernel_eq_inv_alpha_mul (N : ℕ) (u s t : ℝ) :
    rescaledGueBulkKernel N u s t =
      (goeBulkAlpha N u)⁻¹ * hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) := by
  simp only [rescaledGueBulkKernel_def, goeBulkCoord_def, goeBulkAlpha_def]

/-- Second-argument derivative kernel `∂_y hermiteKernel N x y`. -/
def hermiteKernelDerivSnd (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x * deriv (TauCeti.hermiteFunction j) y

/-- Exact derivative of `t ↦ hermiteKernel N x t` equals `hermiteKernelDerivSnd N x y`. -/
theorem hasDerivAt_hermiteKernel_snd_exact (N : ℕ) (x y : ℝ) :
    HasDerivAt (hermiteKernel N x) (hermiteKernelDerivSnd N x y) y := by
  have heq : hermiteKernel N x = fun t : ℝ ↦
      ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j t :=
    funext fun t ↦ hermiteKernel_def N x t
  rw [heq, hermiteKernelDerivSnd]
  exact HasDerivAt.fun_sum fun j _ ↦
    ((TauCeti.hasDerivAt_hermiteFunction j y).differentiableAt.hasDerivAt).const_mul _

private lemma sin_ge_of_mem_Icc_ker {δ θ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hθ : θ ∈ Icc δ (Real.pi - δ)) : Real.sin δ ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hhalf | hhalf
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2])
      (by linarith [hθ.2])

private lemma abs_sub_le_of_mem_uIcc_ker {a b t : ℝ} (ht : t ∈ Set.uIcc a b) :
    |a - t| ≤ |b - a| := by
  rw [abs_sub_comm a t]
  rcases le_total a b with h | h
  · rw [Set.uIcc_of_le h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [ht.2]
  · rw [Set.uIcc_of_ge h] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [ht.1]

private lemma abs_hermiteBulkPhase_sub_linear_le_ker (N : ℕ) (θ₀ θ : ℝ) :
    |(hermiteBulkPhase N θ - hermiteBulkPhase N θ₀) -
      (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ - θ₀))| ≤
      4 * (N : ℝ) * (θ - θ₀) ^ 2 + (1 / 2) * |θ - θ₀| := by
  let g : ℝ → ℝ := fun t ↦
    hermiteBulkPhase N t - hermiteBulkPhase N θ₀ +
      2 * (N : ℝ) * Real.sin θ₀ ^ 2 * (t - θ₀)
  have hdg : ∀ t : ℝ, HasDerivAt g
      (2 * (N : ℝ) * (Real.sin θ₀ ^ 2 - Real.sin t ^ 2) - 1 / 2) t := fun t ↦ by
    have h1 := (hasDerivAt_hermiteBulkPhase N t).sub_const (hermiteBulkPhase N θ₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (N : ℝ) * Real.sin θ₀ ^ 2 * (s - θ₀))
        (2 * (N : ℝ) * Real.sin θ₀ ^ 2) t := by
      have hid :=
        ((hasDerivAt_id' t).sub_const θ₀).const_mul (2 * (N : ℝ) * Real.sin θ₀ ^ 2)
      simpa using hid
    convert h1.add h2 using 1; ring
  have hbound : ∀ t ∈ Set.uIcc θ₀ θ,
      ‖2 * (N : ℝ) * (Real.sin θ₀ ^ 2 - Real.sin t ^ 2) - 1 / 2‖ ≤
        4 * (N : ℝ) * |θ - θ₀| + 1 / 2 := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have hsin_sum : |Real.sin θ₀ + Real.sin t| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one θ₀, Real.abs_sin_le_one t])
    have hsq_diff : |Real.sin θ₀ ^ 2 - Real.sin t ^ 2| ≤ 2 * |θ - θ₀| := by
      rw [show Real.sin θ₀ ^ 2 - Real.sin t ^ 2 =
        (Real.sin θ₀ - Real.sin t) * (Real.sin θ₀ + Real.sin t) by ring, abs_mul]
      calc _ ≤ |θ - θ₀| * 2 :=
            mul_le_mul ((Real.abs_sin_sub_sin_le θ₀ t).trans (abs_sub_le_of_mem_uIcc_ker ht))
              hsin_sum (abs_nonneg _) (abs_nonneg _)
        _ = 2 * |θ - θ₀| := by ring
    calc |2 * (N : ℝ) * (Real.sin θ₀ ^ 2 - Real.sin t ^ 2) - 1 / 2|
        ≤ |2 * (N : ℝ) * (Real.sin θ₀ ^ 2 - Real.sin t ^ 2)| + |1 / 2| := abs_sub _ _
      _ = 2 * (N : ℝ) * |Real.sin θ₀ ^ 2 - Real.sin t ^ 2| + 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 2 * (N : ℝ) * (2 * |θ - θ₀|) + 1 / 2 := by gcongr
      _ = 4 * (N : ℝ) * |θ - θ₀| + 1 / 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t ↦ 2 * (N : ℝ) * (Real.sin θ₀ ^ 2 - Real.sin t ^ 2) - 1 / 2)
    (s := Set.uIcc θ₀ θ) (x := θ₀) (y := θ) (C := 4 * (N : ℝ) * |θ - θ₀| + 1 / 2)
    (fun t _ ↦ (hdg t).hasDerivWithinAt) hbound (convex_uIcc θ₀ θ)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hg0 : g θ₀ = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hge : g θ = (hermiteBulkPhase N θ - hermiteBulkPhase N θ₀) -
      (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ - θ₀)) := by simp only [g]; ring
  rw [hge] at hmvt
  calc _ ≤ (4 * (N : ℝ) * |θ - θ₀| + 1 / 2) * |θ - θ₀| := hmvt
    _ = 4 * (N : ℝ) * |θ - θ₀| ^ 2 + (1 / 2) * |θ - θ₀| := by ring
    _ = 4 * (N : ℝ) * (θ - θ₀) ^ 2 + (1 / 2) * |θ - θ₀| := by rw [sq_abs]

private lemma abs_cos_sub_linear_le_ker (θ₀ θ : ℝ) :
    |(Real.cos θ - Real.cos θ₀) + Real.sin θ₀ * (θ - θ₀)| ≤ (θ - θ₀) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.cos t - Real.cos θ₀ + Real.sin θ₀ * (t - θ₀)
  have hdg : ∀ t : ℝ, HasDerivAt g (Real.sin θ₀ - Real.sin t) t := fun t ↦ by
    have h1 := (Real.hasDerivAt_cos t).sub_const (Real.cos θ₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin θ₀ * (s - θ₀)) (Real.sin θ₀) t := by
      simpa using ((hasDerivAt_id' t).sub_const θ₀).const_mul (Real.sin θ₀)
    convert h1.add h2 using 1; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t ↦ Real.sin θ₀ - Real.sin t)
    (s := Set.uIcc θ₀ θ) (x := θ₀) (y := θ) (C := |θ - θ₀|)
    (fun t _ ↦ (hdg t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact (Real.abs_sin_sub_sin_le θ₀ t).trans (abs_sub_le_of_mem_uIcc_ker ht))
    (convex_uIcc θ₀ θ) Set.left_mem_uIcc Set.right_mem_uIcc
  have hg0 : g θ₀ = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |(Real.cos θ - Real.cos θ₀) + Real.sin θ₀ * (θ - θ₀)|
      ≤ |θ - θ₀| * |θ - θ₀| := hmvt
    _ = |θ - θ₀| ^ 2 := (sq _).symm
    _ = (θ - θ₀) ^ 2 := sq_abs _

private lemma abs_stdSemicircleDensity_sub_le_ker {u y : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    (hy : y ∈ Icc (-2 : ℝ) 2) :
    |stdSemicircleDensity y - stdSemicircleDensity u| ≤
      |y - u| / (Real.pi * Real.sqrt (4 - u ^ 2) / 2) := by
  have h4u : 0 < 4 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h4y : 0 ≤ 4 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hsu : 0 < Real.sqrt (4 - u ^ 2) := Real.sqrt_pos.mpr h4u
  have hsum_ge : Real.sqrt (4 - u ^ 2) ≤ Real.sqrt (4 - y ^ 2) + Real.sqrt (4 - u ^ 2) := by
    linarith [Real.sqrt_nonneg (4 - y ^ 2)]
  have hprod : (Real.sqrt (4 - y ^ 2) - Real.sqrt (4 - u ^ 2)) *
      (Real.sqrt (4 - y ^ 2) + Real.sqrt (4 - u ^ 2)) = (u - y) * (u + y) := by
    rw [show (Real.sqrt (4 - y ^ 2) - Real.sqrt (4 - u ^ 2)) *
      (Real.sqrt (4 - y ^ 2) + Real.sqrt (4 - u ^ 2)) =
      (Real.sqrt (4 - y ^ 2)) ^ 2 - (Real.sqrt (4 - u ^ 2)) ^ 2 by ring,
      Real.sq_sqrt h4y, Real.sq_sqrt h4u.le]; ring
  have hsum_abs : |u + y| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hy.1, hy.2]
  have hsqrt_diff : |Real.sqrt (4 - y ^ 2) - Real.sqrt (4 - u ^ 2)| ≤
      4 * |y - u| / Real.sqrt (4 - u ^ 2) := by
    rw [le_div_iff₀ hsu]
    calc _ ≤ |Real.sqrt (4 - y ^ 2) - Real.sqrt (4 - u ^ 2)| *
          (Real.sqrt (4 - y ^ 2) + Real.sqrt (4 - u ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |(Real.sqrt (4 - y ^ 2) - Real.sqrt (4 - u ^ 2)) *
          (Real.sqrt (4 - y ^ 2) + Real.sqrt (4 - u ^ 2))| := by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hsu hsum_ge)]
      _ = |u - y| * |u + y| := by rw [hprod, abs_mul]
      _ ≤ |y - u| * 4 := by
          rw [abs_sub_comm u y]; exact mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
      _ = 4 * |y - u| := by ring
  rw [stdSemicircleDensity_def, stdSemicircleDensity_def, ← mul_sub, abs_mul,
    abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), ← div_eq_inv_mul]
  calc _ ≤ (4 * |y - u| / Real.sqrt (4 - u ^ 2)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hsqrt_diff (by positivity)
    _ = |y - u| / (Real.pi * Real.sqrt (4 - u ^ 2) / 2) := by
        field_simp [hsu.ne', Real.pi_ne_zero]; ring

private lemma abs_sineKernel_sub_one_le_ker (s t : ℝ) :
    |sineKernel s t - 1| ≤ Real.pi * |s - t| := by
  by_cases hst : s = t
  · subst hst; simp [sineKernel_self]
  · rw [sineKernel_of_ne hst]
    have hpi_ne : Real.pi * (s - t) ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hst)
    have hsin_diff : |Real.sin (Real.pi * (s - t)) - Real.pi * (s - t)| ≤
        (Real.pi * (s - t)) ^ 2 := by
      let g : ℝ → ℝ := fun x ↦ Real.sin x - x
      have hdg : ∀ x : ℝ, HasDerivAt g (Real.cos x - 1) x := fun x ↦
        (Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := fun x ↦ Real.cos x - 1) (s := Set.uIcc 0 (Real.pi * (s - t)))
        (x := 0) (y := Real.pi * (s - t)) (C := |Real.pi * (s - t)|)
        (fun x _ ↦ (hdg x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, ← Real.cos_zero, abs_sub_comm]
          exact (Real.abs_cos_sub_cos_le 0 x).trans (by
            simpa only [sub_zero] using abs_sub_le_of_mem_uIcc_ker hx))
        (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      calc |Real.sin (Real.pi * (s - t)) - Real.pi * (s - t)|
          ≤ |Real.pi * (s - t)| * |Real.pi * (s - t)| := hmvt
        _ = |Real.pi * (s - t)| ^ 2 := (sq _).symm
        _ = (Real.pi * (s - t)) ^ 2 := sq_abs _
    rw [show Real.sin (Real.pi * (s - t)) / (Real.pi * (s - t)) - 1 =
      (Real.sin (Real.pi * (s - t)) - Real.pi * (s - t)) / (Real.pi * (s - t)) by
        field_simp [hpi_ne], abs_div]
    calc _ ≤ (Real.pi * (s - t)) ^ 2 / |Real.pi * (s - t)| :=
          div_le_div_of_nonneg_right hsin_diff (abs_nonneg _)
      _ = |Real.pi * (s - t)| ^ 2 / |Real.pi * (s - t)| := by rw [sq_abs]
      _ = |Real.pi * (s - t)| := by
          rw [sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hpi_ne)]
      _ = Real.pi * |s - t| := by rw [abs_mul, abs_of_pos Real.pi_pos]

private lemma abs_arccos_sub_le_of_bulk_ker {δθ θ₀ θ : ℝ}
    (hδ0 : 0 < δθ) (hδpi : δθ < Real.pi / 2)
    (hθ₀ : θ₀ ∈ Icc δθ (Real.pi - δθ)) (hθ : θ ∈ Icc δθ (Real.pi - δθ)) :
    |θ - θ₀| ≤ |Real.cos θ - Real.cos θ₀| / Real.sin δθ := by
  have hsinδθ : 0 < Real.sin δθ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  rw [le_div_iff₀ hsinδθ]
  by_cases heq : θ = θ₀
  · subst heq; simp
  · have hpair : ∃ c ∈ Set.uIcc θ₀ θ,
        Real.cos θ - Real.cos θ₀ = (-Real.sin c) * (θ - θ₀) := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hlt
          Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
        refine ⟨c, ?_, ?_⟩
        · rw [Set.uIcc_of_ge hlt.le]; exact ⟨hc.1.le, hc.2.le⟩
        · rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))] at hmv; linarith
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hgt
          Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
        refine ⟨c, ?_, ?_⟩
        · rw [Set.uIcc_of_le hgt.le]; exact ⟨hc.1.le, hc.2.le⟩
        · rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))] at hmv; linarith
    obtain ⟨c, hc, hmv⟩ := hpair
    have hc_mem : c ∈ Icc δθ (Real.pi - δθ) := (Set.uIcc_subset_Icc hθ₀ hθ) hc
    have hsinc_ge : Real.sin δθ ≤ Real.sin c := sin_ge_of_mem_Icc_ker hδ0 hδpi hc_mem
    rw [hmv, abs_mul, abs_neg,
      abs_of_pos (lt_of_lt_of_le hsinδθ hsinc_ge)]
    nlinarith [abs_nonneg (θ - θ₀)]

private lemma phase_diff_sub_pi_le_ker {N : ℕ} {u θ₀ θ₁ θ₂ B_angle s t : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hsin_θ₀_pos : 0 < Real.sin θ₀)
    (hρ_eq : stdSemicircleDensity u = Real.sin θ₀ / Real.pi)
    (hcos1 : Real.cos θ₁ = u / 2 + s / (2 * (N : ℝ) * stdSemicircleDensity u))
    (hcos2 : Real.cos θ₂ = u / 2 + t / (2 * (N : ℝ) * stdSemicircleDensity u))
    (hd1 : |θ₁ - θ₀| ≤ B_angle / (N : ℝ))
    (hd2 : |θ₂ - θ₀| ≤ B_angle / (N : ℝ)) :
    |(hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) - Real.pi * (s - t)| ≤
      (12 * B_angle ^ 2 + B_angle) / (N : ℝ) := by
  have hΦ1 := abs_hermiteBulkPhase_sub_linear_le_ker N θ₀ θ₁
  have hΦ2 := abs_hermiteBulkPhase_sub_linear_le_ker N θ₀ θ₂
  have hc1 := abs_cos_sub_linear_le_ker θ₀ θ₁
  have hc2 := abs_cos_sub_linear_le_ker θ₀ θ₂
  have hcos_diff_12 : Real.cos θ₁ - Real.cos θ₂ =
      (s - t) / (2 * (N : ℝ) * stdSemicircleDensity u) := by
    rw [hcos1, hcos2]; ring
  have hlin_id : -(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ₁ - θ₂) - Real.pi * (s - t) =
      -(2 * (N : ℝ) * Real.sin θ₀) *
        (((Real.cos θ₁ - Real.cos θ₀) + Real.sin θ₀ * (θ₁ - θ₀)) -
          ((Real.cos θ₂ - Real.cos θ₀) + Real.sin θ₀ * (θ₂ - θ₀))) := by
    have hpi : Real.pi * (s - t) =
        2 * (N : ℝ) * Real.sin θ₀ * (Real.cos θ₁ - Real.cos θ₂) := by
      rw [hcos_diff_12, hρ_eq]; field_simp [Real.pi_ne_zero, hNpos.ne', hsin_θ₀_pos.ne']
    linarith
  have hdecomp : (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) - Real.pi * (s - t) =
      ((hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₀) -
        (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ₁ - θ₀))) -
      ((hermiteBulkPhase N θ₂ - hermiteBulkPhase N θ₀) -
        (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ₂ - θ₀))) +
      (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ₁ - θ₂) - Real.pi * (s - t)) := by ring
  rw [hdecomp, hlin_id]
  have hsq1 : (θ₁ - θ₀) ^ 2 ≤ B_angle ^ 2 / (N : ℝ) ^ 2 := by
    rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
  have hsq2 : (θ₂ - θ₀) ^ 2 ≤ B_angle ^ 2 / (N : ℝ) ^ 2 := by
    rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
  have hcos_part : |-(2 * (N : ℝ) * Real.sin θ₀) *
      (((Real.cos θ₁ - Real.cos θ₀) + Real.sin θ₀ * (θ₁ - θ₀)) -
        ((Real.cos θ₂ - Real.cos θ₀) + Real.sin θ₀ * (θ₂ - θ₀)))| ≤
      4 * B_angle ^ 2 / (N : ℝ) := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * Real.sin θ₀)]
    have hsin1 : Real.sin θ₀ ≤ 1 := Real.sin_le_one θ₀
    calc _ ≤ 2 * (N : ℝ) * 1 * ((θ₁ - θ₀) ^ 2 + (θ₂ - θ₀) ^ 2) := by
          gcongr; exact (abs_sub _ _).trans (add_le_add hc1 hc2)
      _ ≤ 2 * (N : ℝ) * (B_angle ^ 2 / (N : ℝ) ^ 2 + B_angle ^ 2 / (N : ℝ) ^ 2) := by
          have := add_le_add hsq1 hsq2; nlinarith
      _ = 4 * B_angle ^ 2 / (N : ℝ) := by field_simp [hNpos.ne']; ring
  have hΦ_part : |((hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₀) -
        (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ₁ - θ₀))) -
      ((hermiteBulkPhase N θ₂ - hermiteBulkPhase N θ₀) -
        (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ₂ - θ₀)))| ≤
      (8 * B_angle ^ 2 + B_angle) / (N : ℝ) := by
    calc _ ≤ (4 * (N : ℝ) * (θ₁ - θ₀) ^ 2 + 1 / 2 * |θ₁ - θ₀|) +
            (4 * (N : ℝ) * (θ₂ - θ₀) ^ 2 + 1 / 2 * |θ₂ - θ₀|) :=
          (abs_sub _ _).trans (add_le_add hΦ1 hΦ2)
      _ ≤ (4 * (N : ℝ) * (B_angle ^ 2 / (N : ℝ) ^ 2) + 1 / 2 * (B_angle / (N : ℝ))) +
          (4 * (N : ℝ) * (B_angle ^ 2 / (N : ℝ) ^ 2) +
            1 / 2 * (B_angle / (N : ℝ))) := by gcongr
      _ = (8 * B_angle ^ 2 + B_angle) / (N : ℝ) := by field_simp [hNpos.ne']; ring
  calc _ ≤ (8 * B_angle ^ 2 + B_angle) / (N : ℝ) + 4 * B_angle ^ 2 / (N : ℝ) :=
        (abs_add_le _ _).trans (add_le_add hΦ_part hcos_part)
    _ = (12 * B_angle ^ 2 + B_angle) / (N : ℝ) := by ring

private lemma abs_deriv_hermiteKernel_snd_le_ker (N : ℕ) (x y : ℝ) :
    |hermiteKernelDerivSnd N x y| ≤
      Real.sqrt (hermiteKernel N x x) *
        Real.sqrt (2 * (N : ℝ) * hermiteKernel (N + 1) y y) := by
  set f : ℕ → ℝ := fun j ↦ TauCeti.hermiteFunction j x
  set g : ℕ → ℝ := fun j ↦ deriv (TauCeti.hermiteFunction j) y
  have hcs : |∑ j ∈ Finset.range N, f j * g j| ^ 2 ≤
      (∑ j ∈ Finset.range N, f j ^ 2) * (∑ j ∈ Finset.range N, g j ^ 2) := by
    rw [sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
  have hfx : ∑ j ∈ Finset.range N, f j ^ 2 = hermiteKernel N x x := by
    rw [hermiteKernel_def]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [f, sq]
  have hKnn : ∀ m : ℕ, ∀ z : ℝ, 0 ≤ hermiteKernel m z z := fun m z ↦ by
    rw [hermiteKernel_def]; exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hgy : ∑ j ∈ Finset.range N, g j ^ 2 ≤ 2 * (N : ℝ) * hermiteKernel (N + 1) y y := by
    have hpt : ∀ j ∈ Finset.range N,
        g j ^ 2 ≤ (j : ℝ) * TauCeti.hermiteFunction (j - 1) y ^ 2 +
          ((j : ℝ) + 1) * TauCeti.hermiteFunction (j + 1) y ^ 2 := fun j _ ↦ by
      have hsq_ab : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
        nlinarith [sq_nonneg (a + b)]
      dsimp only [g]
      rw [TauCeti.deriv_hermiteFunction j y]
      calc (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) y -
              Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) y) ^ 2
          ≤ 2 * ((Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) y) ^ 2 +
              (Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) y) ^ 2) :=
            hsq_ab _ _
        _ = (j : ℝ) * TauCeti.hermiteFunction (j - 1) y ^ 2 +
              ((j : ℝ) + 1) * TauCeti.hermiteFunction (j + 1) y ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hsum1 : ∑ j ∈ Finset.range N, (j : ℝ) * TauCeti.hermiteFunction (j - 1) y ^ 2 ≤
        (N : ℝ) * hermiteKernel (N + 1) y y := by
      cases N with
      | zero => simp [hermiteKernel_def]
      | succ m =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
        calc _ ≤ ∑ k ∈ Finset.range m,
            ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction k y ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.mp hk; omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (sq_nonneg _)
          _ = ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range m, TauCeti.hermiteFunction k y ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((m + 1 : ℕ) : ℝ) * hermiteKernel (m + 2) y y := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [hermiteKernel_def]
              have heq : ∑ k ∈ Finset.range m, TauCeti.hermiteFunction k y ^ 2 =
                  ∑ k ∈ Finset.range m,
                    TauCeti.hermiteFunction k y * TauCeti.hermiteFunction k y :=
                Finset.sum_congr rfl fun k _ ↦ sq _
              rw [heq]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                fun i _ _ ↦ mul_self_nonneg _
    have hsum2 :
        ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * TauCeti.hermiteFunction (j + 1) y ^ 2 ≤
          (N : ℝ) * hermiteKernel (N + 1) y y := by
      calc _ ≤ ∑ j ∈ Finset.range N, (N : ℝ) * TauCeti.hermiteFunction (j + 1) y ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj1 : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
            exact mul_le_mul_of_nonneg_right hj1 (sq_nonneg _)
        _ = (N : ℝ) * ∑ j ∈ Finset.range N, TauCeti.hermiteFunction (j + 1) y ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (N : ℝ) * hermiteKernel (N + 1) y y := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [hermiteKernel_def, Finset.sum_range_succ']
            have h0 : 0 ≤ TauCeti.hermiteFunction 0 y * TauCeti.hermiteFunction 0 y :=
              mul_self_nonneg _
            have hsq : ∑ j ∈ Finset.range N, TauCeti.hermiteFunction (j + 1) y ^ 2 =
                ∑ j ∈ Finset.range N,
                  TauCeti.hermiteFunction (j + 1) y * TauCeti.hermiteFunction (j + 1) y :=
              Finset.sum_congr rfl fun j _ ↦ sq _
            linarith
    calc _ ≤ (∑ j ∈ Finset.range N, (j : ℝ) * TauCeti.hermiteFunction (j - 1) y ^ 2) +
            ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * TauCeti.hermiteFunction (j + 1) y ^ 2 :=
          (Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib
      _ ≤ (N : ℝ) * hermiteKernel (N + 1) y y + (N : ℝ) * hermiteKernel (N + 1) y y :=
          add_le_add hsum1 hsum2
      _ = 2 * (N : ℝ) * hermiteKernel (N + 1) y y := by ring
  rw [hfx] at hcs
  have h2Nnn : 0 ≤ 2 * (N : ℝ) * hermiteKernel (N + 1) y y :=
    mul_nonneg (by positivity) (hKnn (N + 1) y)
  have hsq : |∑ j ∈ Finset.range N, f j * g j| ^ 2 ≤
      (Real.sqrt (hermiteKernel N x x) *
        Real.sqrt (2 * (N : ℝ) * hermiteKernel (N + 1) y y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hKnn N x), Real.sq_sqrt h2Nnn]
    exact hcs.trans (mul_le_mul_of_nonneg_left hgy (hKnn N x))
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma rescaledGueBulkKernel_lip_snd_ker {N : ℕ} {u M_diag R : ℝ}
    (hN : 1 ≤ N) (hρ_pos : 0 < stdSemicircleDensity u) (hM_pos : 0 < M_diag)
    {s t : ℝ} (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R)
    (hKN : hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u s) ≤
      M_diag * Real.sqrt (N : ℝ))
    (hKN1 : ∀ y ∈ Icc (-R) R,
      hermiteKernel (N + 1) (goeBulkCoord N u y) (goeBulkCoord N u y) ≤
        M_diag * Real.sqrt ((N + 1 : ℕ) : ℝ)) :
    |rescaledGueBulkKernel N u s t - rescaledGueBulkKernel N u s s| ≤
      (M_diag / stdSemicircleDensity u ^ 2) * |s - t| := by
  set ρ := stdSemicircleDensity u
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := by positivity
  have hα_pos : 0 < goeBulkAlpha N u := by simp only [goeBulkAlpha]; positivity
  have hbound_y : ∀ y ∈ Set.uIcc s t,
      ‖(goeBulkAlpha N u)⁻¹ * ((goeBulkAlpha N u)⁻¹ *
          hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u y))‖ ≤
        M_diag / ρ ^ 2 := fun y hy ↦ by
    have hy_mem : y ∈ Icc (-R) R := (Set.uIcc_subset_Icc hs ht) hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hα_pos]
    have hsqN1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [show (2 : ℝ) * Real.sqrt (N : ℝ) = Real.sqrt (4 * (N : ℝ)) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]]
      exact Real.sqrt_le_sqrt (by
        push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
    have hprod_le : Real.sqrt (hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u s)) *
        Real.sqrt (2 * (N : ℝ) *
          hermiteKernel (N + 1) (goeBulkCoord N u y) (goeBulkCoord N u y)) ≤
        2 * (N : ℝ) * M_diag := by
      have h1 := Real.sqrt_le_sqrt hKN
      have h2 : Real.sqrt (2 * (N : ℝ) *
          hermiteKernel (N + 1) (goeBulkCoord N u y) (goeBulkCoord N u y)) ≤
          Real.sqrt (4 * (N : ℝ) * M_diag * Real.sqrt (N : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hKy : hermiteKernel (N + 1) (goeBulkCoord N u y) (goeBulkCoord N u y) ≤
            2 * M_diag * Real.sqrt (N : ℝ) :=
          (hKN1 y hy_mem).trans (by nlinarith)
        nlinarith
      calc _ ≤ Real.sqrt (M_diag * Real.sqrt (N : ℝ)) *
            Real.sqrt (4 * (N : ℝ) * M_diag * Real.sqrt (N : ℝ)) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((2 * (N : ℝ) * M_diag) ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1
            linear_combination 4 * (N : ℝ) * M_diag ^ 2 * Real.mul_self_sqrt hNpos.le
        _ = 2 * (N : ℝ) * M_diag := Real.sqrt_sq (by positivity)
    calc _ ≤ (goeBulkAlpha N u)⁻¹ *
          ((goeBulkAlpha N u)⁻¹ * (2 * (N : ℝ) * M_diag)) := by
          gcongr
          exact (abs_deriv_hermiteKernel_snd_le_ker N
            (goeBulkCoord N u s) (goeBulkCoord N u y)).trans hprod_le
      _ = M_diag / ρ ^ 2 := by
          have hsq : Real.sqrt (2 * (N : ℝ)) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
          rw [goeBulkAlpha_def]
          dsimp only [ρ]
          field_simp [hsq2N_pos.ne', hρ_pos.ne']; rw [hsq]
  have hderiv_K : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ rescaledGueBulkKernel N u s z)
      ((goeBulkAlpha N u)⁻¹ * ((goeBulkAlpha N u)⁻¹ *
          hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u y))) y := fun y ↦ by
    have hc : HasDerivAt (goeBulkCoord N u) (goeBulkAlpha N u)⁻¹ y := by
      rw [show goeBulkCoord N u = fun z : ℝ ↦
          Real.sqrt ((N : ℝ) / 2) * u + z * (goeBulkAlpha N u)⁻¹ from
        funext fun z ↦ by rw [goeBulkCoord_def, div_eq_mul_inv z]]
      have h1 := ((hasDerivAt_id' y).mul_const (goeBulkAlpha N u)⁻¹).const_add
        (Real.sqrt ((N : ℝ) / 2) * u)
      simpa using h1
    have hmul := ((hasDerivAt_hermiteKernel_snd_exact N
      (goeBulkCoord N u s) (goeBulkCoord N u y)).comp y hc).const_mul (goeBulkAlpha N u)⁻¹
    have heq : (fun z : ℝ ↦ rescaledGueBulkKernel N u s z) =
        fun z : ℝ ↦ (goeBulkAlpha N u)⁻¹ *
          ((fun w ↦ hermiteKernel N (goeBulkCoord N u s) w) ∘ goeBulkCoord N u) z :=
      funext fun z ↦ rescaledGueBulkKernel_eq_inv_alpha_mul N u s z
    rw [heq]
    exact hmul.congr_deriv (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ rescaledGueBulkKernel N u s z)
    (s := Set.uIcc s t) (x := s) (y := t) (C := M_diag / ρ ^ 2)
    (fun y _ ↦ (hderiv_K y).hasDerivWithinAt) hbound_y (convex_uIcc s t)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t s] at hmvt
  exact hmvt

/-- Uniform bulk convergence of `rescaledGueBulkKernel (n + 1) u s t` to `goeSineS s t`
jointly over compact `u ∈ [a₀, b₀] ⊂ (-2, 2)` and `s, t ∈ [-R, R]`. -/
theorem tendstoUniformlyOn_rescaledGueBulkKernel_uniform {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ rescaledGueBulkKernel (n + 1) q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ goeSineS q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := by
  by_cases hab : a₀ ≤ b₀
  swap
  · have hemp : Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R) = ∅ := by
      ext q; simp [hab]
    rw [hemp]; exact tendstoUniformlyOn_empty
  set M₀ : ℝ := max |a₀| |b₀|
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg a₀) (le_max_left _ _)
  have hM₀_lt : M₀ < 2 :=
    max_lt (abs_lt.mpr ⟨ha₀, by linarith⟩) (abs_lt.mpr ⟨by linarith, hb₀⟩)
  have hu_abs : ∀ u ∈ Icc a₀ b₀, |u| ≤ M₀ := fun u hu ↦
    abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_left |a₀| |b₀|)).1, hu.1],
      by linarith [(abs_le.mp (le_max_right |a₀| |b₀|)).2, hu.2]⟩
  have hρ_min_pos : 0 < stdSemicircleDensity M₀ :=
    stdSemicircleDensity_pos_iff.mpr ⟨by linarith, hM₀_lt⟩
  set ρ_min : ℝ := stdSemicircleDensity M₀
  have hρ_ge : ∀ u ∈ Icc a₀ b₀, ρ_min ≤ stdSemicircleDensity u := fun u hu ↦ by
    dsimp only [ρ_min]
    rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
    have hsq : u ^ 2 ≤ M₀ ^ 2 := by
      rw [← sq_abs u, ← sq_abs M₀, abs_of_nonneg hM₀_nn]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_abs u hu) 2
    gcongr
  set δx : ℝ := (1 - M₀ / 2) / 2
  have hδx0 : 0 < δx := by simp only [δx]; linarith
  have hδx1 : δx < 1 := by simp only [δx]; linarith
  set δθ : ℝ := Real.arccos (1 - δx)
  have hδθ0 : 0 < δθ := by
    have hlt : 1 - δx < 1 := by linarith
    simpa [δθ, Real.arccos_one] using
      Real.strictAntiOn_arccos ⟨by linarith, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  have hδθpi : δθ < Real.pi / 2 := by
    have hpos : (0 : ℝ) < 1 - δx := by linarith
    simpa [δθ, Real.arccos_zero] using
      Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hpos
  have hsinδθ : 0 < Real.sin δθ := Real.sin_pos_of_pos_of_lt_pi hδθ0 (by linarith)
  obtain ⟨Cd, hCd, Nd, _, hdiag⟩ := exists_abs_hermiteKernel_diag_sub_semicircle_le
    (show (0 : ℝ) < δx / 2 by positivity) (by linarith)
  obtain ⟨Co, hCo, No, _, hoff⟩ := exists_abs_hermiteKernel_offDiag_sub_sin_le hδθ0 hδθpi
  set M_diag : ℝ := 2 / Real.pi + Cd
  set L : ℝ := M_diag / ρ_min ^ 2 + Real.pi
  have hM_diag_pos : 0 < M_diag := by positivity
  have hL_pos : 0 < L := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η : ℝ := min 1 (ε / (4 * L))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le : L * η ≤ ε / 4 := by
    calc L * η ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = ε / 4 := by field_simp [hL_pos.ne']
  set B_angle : ℝ := R / (ρ_min * Real.sin δθ)
  set C_off_tot : ℝ := Co / η + Co / ρ_min + (12 * B_angle ^ 2 + B_angle) / (Real.pi * η)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (max (2 * R / (ρ_min * δx)) (4 / δx))
    (max (max ((Cd / (ρ_min * (ε / 4))) ^ 2) (R / (ρ_min ^ 2 * Real.sin δθ * (ε / 4))))
      ((C_off_tot / (ε / 2)) ^ 2)))
  refine Filter.eventually_atTop.mpr ⟨max (max Nd No) (max N₁ 5), fun n hn q hq ↦ ?_⟩
  rcases hq with ⟨hu, hp1, hp2⟩
  set u := q.1
  set s := q.2.1
  set t := q.2.2
  have hu_Ioo : u ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ha₀, hu.1], by linarith [hb₀, hu.2]⟩
  have hρ_pos : 0 < stdSemicircleDensity u := lt_of_lt_of_le hρ_min_pos (hρ_ge u hu)
  have hρ_lb : ρ_min ≤ stdSemicircleDensity u := hρ_ge u hu
  set ρ : ℝ := stdSemicircleDensity u
  set N : ℕ := n + 1
  have hN_ge_Nd : Nd ≤ N := by
    have : Nd ≤ n := le_trans ((le_max_left Nd No).trans (le_max_left _ _)) hn; omega
  have hN_ge_No : No ≤ N := by
    have : No ≤ n := le_trans ((le_max_right Nd No).trans (le_max_left _ _)) hn; omega
  have hN_ge_N1 : N₁ ≤ N := by
    have : N₁ ≤ n := le_trans ((le_max_left N₁ 5).trans (le_max_right _ _)) hn; omega
  have hN_ge_5 : 5 ≤ N := by
    have : 5 ≤ n := le_trans ((le_max_right N₁ 5).trans (le_max_right _ _)) hn; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNgt : max (max (2 * R / (ρ_min * δx)) (4 / δx))
      (max (max ((Cd / (ρ_min * (ε / 4))) ^ 2) (R / (ρ_min ^ 2 * Real.sin δθ * (ε / 4))))
        ((C_off_tot / (ε / 2)) ^ 2)) < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast hN_ge_N1)
  have hsq2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := by positivity
  have hα_pos : 0 < goeBulkAlpha N u := by simp only [goeBulkAlpha]; positivity
  set θ₀ : ℝ := Real.arccos (u / 2)
  have hcos_θ₀ : Real.cos θ₀ = u / 2 :=
    Real.cos_arccos (by linarith [hu_Ioo.1]) (by linarith [hu_Ioo.2])
  have hθ₀_pos : 0 < θ₀ := by
    have hlt : u / 2 < 1 := by linarith [hu_Ioo.2]
    simpa [θ₀, Real.arccos_one] using
      Real.strictAntiOn_arccos ⟨by linarith [hu_Ioo.1], hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    have hgt : -1 < u / 2 := by linarith [hu_Ioo.1]
    simpa [θ₀, Real.arccos_neg_one] using
      Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hgt.le, by linarith [hu_Ioo.2]⟩ hgt
  have hsin_θ₀_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_lt_pi
  have hsqrt4u : Real.sqrt (4 - u ^ 2) = 2 * Real.sin θ₀ := by
    have h4 : 4 - u ^ 2 = (2 * Real.sin θ₀) ^ 2 := by
      have hu_eq : u = 2 * Real.cos θ₀ := by linarith
      rw [hu_eq]; linear_combination -4 * Real.cos_sq_add_sin_sq θ₀
    rw [h4, Real.sqrt_sq (by linarith)]
  have hρ_eq_sin : ρ = Real.sin θ₀ / Real.pi := by
    simp only [ρ, stdSemicircleDensity_def, hsqrt4u]; field_simp [Real.pi_ne_zero]
  have hθ₀_mem : θ₀ ∈ Icc δθ (Real.pi - δθ) := by
    have hu_half : |u / 2| ≤ 1 - δx := by
      rw [abs_div, abs_two]
      have h1 : |u| / 2 ≤ M₀ / 2 := div_le_div_of_nonneg_right (hu_abs u hu) (by norm_num)
      simp only [δx]; linarith
    have hab' := abs_le.mp hu_half
    exact ⟨Real.arccos_le_arccos hab'.2,
      by rw [← Real.arccos_neg (1 - δx)]; exact Real.arccos_le_arccos hab'.1⟩
  have hsin_θ₀_ge : Real.sin δθ ≤ Real.sin θ₀ :=
    sin_ge_of_mem_Icc_ker hδθ0 hδθpi hθ₀_mem
  have hratio_eq : ∀ z : ℝ, goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ)) =
      u / 2 + z / (2 * (N : ℝ) * ρ) := fun z ↦ by
    simp only [goeBulkCoord, goeBulkAlpha, add_div]
    congr 1
    · rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      calc Real.sqrt (N : ℝ) / Real.sqrt 2 * u / (Real.sqrt 2 * Real.sqrt (N : ℝ))
          = u / (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) := by
            field_simp [hs2_ne, hsN_ne]
        _ = u / 2 := by rw [hs2, div_self hsN_ne, mul_one]
    · rw [div_div, show Real.sqrt (2 * (N : ℝ)) * ρ * Real.sqrt (2 * (N : ℝ)) =
        (Real.sqrt (2 * (N : ℝ))) ^ 2 * ρ by ring, Real.sq_sqrt (by positivity)]
  have hshift_le : ∀ z ∈ Icc (-R) R, |z / (2 * (N : ℝ) * ρ)| ≤ δx / 2 := fun z hz ↦ by
    have hN_b : 2 * R / (ρ_min * δx) < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hNgt
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) * ρ),
      div_le_iff₀ (by positivity)]
    have h1 : 2 * R < (N : ℝ) * (ρ_min * δx) := (div_lt_iff₀ (by positivity)).mp hN_b
    have hz' : |z| ≤ R := abs_le.mpr hz
    have h1' : 2 * R < (N : ℝ) * (ρ * δx) := lt_of_lt_of_le h1 (by gcongr)
    nlinarith
  have hbulk_mem : ∀ z ∈ Icc (-R) R,
      |goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx := fun z hz ↦ by
    rw [hratio_eq z]
    have hsh := hshift_le z hz
    have hu_half : |u / 2| ≤ M₀ / 2 := by
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (hu_abs u hu) (by norm_num)
    calc _ ≤ |u / 2| + |z / (2 * (N : ℝ) * ρ)| := abs_add_le _ _
      _ ≤ M₀ / 2 + δx / 2 := add_le_add hu_half hsh
      _ ≤ M₀ / 2 + δx := by linarith
      _ = 1 - δx := by simp only [δx]; ring
  have hbulk_mem_succ : ∀ z ∈ Icc (-R) R,
      |goeBulkCoord N u z / Real.sqrt (2 * ((N + 1 : ℕ) : ℝ))| ≤
        1 - δx / 2 := fun z hz ↦ by
    have hpos_succ : 0 < Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (2 * (N : ℝ)) ≤ Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc |goeBulkCoord N u z / Real.sqrt (2 * ((N + 1 : ℕ) : ℝ))|
        = |goeBulkCoord N u z| / Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) := by
          rw [abs_div, abs_of_pos hpos_succ]
      _ ≤ |goeBulkCoord N u z| / Real.sqrt (2 * (N : ℝ)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hsq2N_pos hle
      _ = |goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ))| := by rw [abs_div, abs_of_pos hsq2N_pos]
      _ ≤ 1 - δx := hbulk_mem z hz
      _ ≤ 1 - δx / 2 := by linarith
  have hKdiag_le : ∀ m : ℕ, Nd ≤ m → ∀ z : ℝ,
      |z / Real.sqrt (2 * (m : ℝ))| ≤ 1 - δx / 2 →
      hermiteKernel m z z ≤ M_diag * Real.sqrt (m : ℝ) := fun m hm z hz ↦ by
    have hm1 : 1 ≤ m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hbd := hdiag m hm z hz
    have hsem_le : stdSemicircleDensity (z / Real.sqrt ((m : ℝ) / 2)) ≤ 1 / Real.pi := by
      simpa [one_div] using stdSemicircleDensity_le_inv_pi (z / Real.sqrt ((m : ℝ) / 2))
    have hmain : Real.sqrt (2 * (m : ℝ)) *
        stdSemicircleDensity (z / Real.sqrt ((m : ℝ) / 2)) ≤
        (2 / Real.pi) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_mul two_pos.le]
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      calc Real.sqrt 2 * Real.sqrt (m : ℝ) * stdSemicircleDensity (z / Real.sqrt ((m : ℝ) / 2))
          ≤ 2 * Real.sqrt (m : ℝ) * (1 / Real.pi) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)) hsem_le
              (stdSemicircleDensity_nonneg _) (by positivity)
        _ = (2 / Real.pi) * Real.sqrt (m : ℝ) := by ring
    have herr : Cd / Real.sqrt (m : ℝ) ≤ Cd * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hmpos), mul_assoc, Real.mul_self_sqrt hmpos.le]
      exact le_mul_of_one_le_right hCd.le (by exact_mod_cast hm1)
    have hab := (abs_le.mp hbd).2
    have hM : M_diag * Real.sqrt (m : ℝ) =
        (2 / Real.pi) * Real.sqrt (m : ℝ) + Cd * Real.sqrt (m : ℝ) := by
      simp only [M_diag]; ring
    linarith
  have hdiag_rescaled : ∀ z ∈ Icc (-R) R, |rescaledGueBulkKernel N u z z - 1| < ε / 2 :=
    fun z hz ↦ by
      rw [rescaledGueBulkKernel_eq_inv_alpha_mul, goeBulkAlpha_def]
      have hbd := hdiag N hN_ge_Nd (goeBulkCoord N u z) ((hbulk_mem z hz).trans (by linarith))
      have harg : goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2) = u + z / ((N : ℝ) * ρ) := by
        have h1 := hratio_eq z
        have hsq : Real.sqrt (2 * (N : ℝ)) = 2 * Real.sqrt ((N : ℝ) / 2) := by
          rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
          have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          calc Real.sqrt 2 * Real.sqrt (N : ℝ)
              = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt 2) := by
                field_simp [hs2_ne]
            _ = 2 * (Real.sqrt (N : ℝ) / Real.sqrt 2) := by rw [hs2]
        rw [hsq] at h1
        calc goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2)
            = 2 * (goeBulkCoord N u z / (2 * Real.sqrt ((N : ℝ) / 2))) := by ring
          _ = 2 * (u / 2 + z / (2 * (N : ℝ) * ρ)) := by rw [h1]
          _ = u + z / ((N : ℝ) * ρ) := by ring
      have hsplit : (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          hermiteKernel N (goeBulkCoord N u z) (goeBulkCoord N u z) - 1 =
          (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
            (hermiteKernel N (goeBulkCoord N u z) (goeBulkCoord N u z) -
              Real.sqrt (2 * (N : ℝ)) *
                stdSemicircleDensity (goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2))) +
          (stdSemicircleDensity (goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2)) - ρ) / ρ := by
        field_simp [hsq2N_pos.ne', hρ_pos.ne']; ring
      dsimp only [ρ] at hsplit ⊢
      rw [hsplit]
      have hterm1 : |(Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          (hermiteKernel N (goeBulkCoord N u z) (goeBulkCoord N u z) -
            Real.sqrt (2 * (N : ℝ)) *
              stdSemicircleDensity (goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2)))| <
          ε / 4 := by
        rw [abs_mul, abs_inv, abs_of_pos (by positivity : 0 < Real.sqrt (2 * (N : ℝ)) * ρ)]
        have hN_cd : (Cd / (ρ_min * (ε / 4))) ^ 2 < (N : ℝ) :=
          lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
            hNgt
        have hsq_cd : Cd / (ρ_min * (ε / 4)) < Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Cd / (ρ_min * (ε / 4)))]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_cd
        have h1 : Cd / (ρ * Real.sqrt (N : ℝ)) < ε / 4 := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : Cd < Real.sqrt (N : ℝ) * (ρ_min * (ε / 4)) :=
            (div_lt_iff₀ (by positivity)).mp hsq_cd
          have h3 : Real.sqrt (N : ℝ) * (ρ_min * (ε / 4)) ≤
              Real.sqrt (N : ℝ) * (ρ * (ε / 4)) := by gcongr
          linarith
        have hsq_ge_1 : (1 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          exact Real.one_le_sqrt.mpr (by linarith)
        calc _ ≤ (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * (Cd / Real.sqrt (N : ℝ)) := by gcongr
          _ ≤ (1 * ρ)⁻¹ * (Cd / Real.sqrt (N : ℝ)) := by gcongr
          _ = Cd / (ρ * Real.sqrt (N : ℝ)) := by ring
          _ < ε / 4 := h1
      have hterm2 :
          |(stdSemicircleDensity (goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2)) - ρ) / ρ| <
          ε / 4 := by
        rw [harg, abs_div, abs_of_pos hρ_pos]
        have hy_mem : u + z / ((N : ℝ) * ρ) ∈ Icc (-2 : ℝ) 2 := by
          have hb := abs_le.mp (hbulk_mem z hz)
          rw [hratio_eq z] at hb
          have h1 : (u + z / ((N : ℝ) * ρ)) / 2 = u / 2 + z / (2 * (N : ℝ) * ρ) := by ring
          constructor <;> linarith
        have hlip := abs_stdSemicircleDensity_sub_le_ker hu_Ioo hy_mem
        rw [hsqrt4u, add_sub_cancel_left, abs_div,
          abs_of_pos (by positivity : 0 < (N : ℝ) * ρ)] at hlip
        have hN_r : R / (ρ_min ^ 2 * Real.sin δθ * (ε / 4)) < (N : ℝ) :=
          lt_of_le_of_lt
            ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hNgt
        have h1 : R < (N : ℝ) * (ρ_min ^ 2 * Real.sin δθ * (ε / 4)) :=
          (div_lt_iff₀ (by positivity)).mp hN_r
        have h2 : (N : ℝ) * (ρ_min ^ 2 * Real.sin δθ * (ε / 4)) ≤
            (N : ℝ) * (ρ ^ 2 * Real.sin θ₀ * (ε / 4)) := by gcongr
        have hz_le : |z| ≤ R := abs_le.mpr hz
        have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        calc _ ≤ ((|z| / ((N : ℝ) * ρ)) / (Real.pi * (2 * Real.sin θ₀) / 2)) / ρ :=
              div_le_div_of_nonneg_right hlip hρ_pos.le
          _ = |z| / (Real.pi * ((N : ℝ) * ρ ^ 2 * Real.sin θ₀)) := by
              field_simp [hNpos.ne', hρ_pos.ne', Real.pi_ne_zero, hsin_θ₀_pos.ne']
          _ ≤ R / (1 * ((N : ℝ) * ρ ^ 2 * Real.sin θ₀)) := by gcongr
          _ = R / ((N : ℝ) * ρ ^ 2 * Real.sin θ₀) := by rw [one_mul]
          _ < ε / 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
      calc _ ≤ _ + _ := abs_add_le _ _
        _ < ε / 4 + ε / 4 := add_lt_add hterm1 hterm2
        _ = ε / 2 := by ring
  rw [Real.dist_eq, goeSineS_def, abs_sub_comm]
  by_cases hnear : |s - t| < η
  · have hK_lip :=
      rescaledGueBulkKernel_lip_snd_ker (by omega : 1 ≤ N) hρ_pos hM_diag_pos hp1 hp2
      (hKdiag_le N hN_ge_Nd (goeBulkCoord N u s) ((hbulk_mem s hp1).trans (by linarith)))
      (fun y hy ↦ hKdiag_le (N + 1) (by omega) (goeBulkCoord N u y) (hbulk_mem_succ y hy))
    have htri : |rescaledGueBulkKernel N u s t - sineKernel s t| ≤
        |rescaledGueBulkKernel N u s t - rescaledGueBulkKernel N u s s| +
        |rescaledGueBulkKernel N u s s - 1| + |sineKernel s t - 1| := by
      have heq : rescaledGueBulkKernel N u s t - sineKernel s t =
          (rescaledGueBulkKernel N u s t - rescaledGueBulkKernel N u s s) +
          (rescaledGueBulkKernel N u s s - 1) - (sineKernel s t - 1) := by ring
      rw [heq]
      have h1 := abs_sub ((rescaledGueBulkKernel N u s t - rescaledGueBulkKernel N u s s) +
        (rescaledGueBulkKernel N u s s - 1)) (sineKernel s t - 1)
      have h2 := abs_add_le (rescaledGueBulkKernel N u s t - rescaledGueBulkKernel N u s s)
        (rescaledGueBulkKernel N u s s - 1)
      linarith
    have hlip_tot : (M_diag / ρ ^ 2) * |s - t| + Real.pi * |s - t| < ε / 4 := by
      calc (M_diag / ρ ^ 2) * |s - t| + Real.pi * |s - t|
          ≤ (M_diag / ρ_min ^ 2) * |s - t| + Real.pi * |s - t| := by gcongr
        _ = L * |s - t| := by simp only [L]; ring
        _ < L * η := mul_lt_mul_of_pos_left hnear hL_pos
        _ ≤ ε / 4 := hη_le
    linarith [hdiag_rescaled s hp1, abs_sineKernel_sub_one_le_ker s t]
  · push Not at hnear
    have hne : s ≠ t := fun heq ↦ by rw [heq, sub_self, abs_zero] at hnear; linarith
    set θ₁ : ℝ := Real.arccos (goeBulkCoord N u s / Real.sqrt (2 * (N : ℝ)))
    set θ₂ : ℝ := Real.arccos (goeBulkCoord N u t / Real.sqrt (2 * (N : ℝ)))
    have hθ_mem : ∀ z ∈ Icc (-R) R,
        Real.arccos (goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ))) ∈
          Icc δθ (Real.pi - δθ) := fun z hz ↦ by
      have hab' := abs_le.mp (hbulk_mem z hz)
      exact ⟨Real.arccos_le_arccos hab'.2,
        by rw [← Real.arccos_neg (1 - δx)]; exact Real.arccos_le_arccos hab'.1⟩
    have hx₁_eq : goeBulkCoord N u s = Real.sqrt (2 * (N : ℝ)) * Real.cos θ₁ := by
      have hab' := abs_le.mp (hbulk_mem s hp1)
      rw [Real.cos_arccos (by linarith) (by linarith)]; field_simp [hsq2N_pos.ne']
    have hx₂_eq : goeBulkCoord N u t = Real.sqrt (2 * (N : ℝ)) * Real.cos θ₂ := by
      have hab' := abs_le.mp (hbulk_mem t hp2)
      rw [Real.cos_arccos (by linarith) (by linarith)]; field_simp [hsq2N_pos.ne']
    have hθ_ne : θ₁ ≠ θ₂ := fun heq ↦ by
      have hxeq : goeBulkCoord N u s = goeBulkCoord N u t := by rw [hx₁_eq, hx₂_eq, heq]
      simp only [goeBulkCoord, add_right_inj] at hxeq
      exact hne ((div_left_inj₀ hα_pos.ne').mp hxeq)
    have hoff_bd := hoff N hN_ge_No θ₁ (hθ_mem s hp1) θ₂ (hθ_mem t hp2) hθ_ne
    dsimp only at hoff_bd
    rw [← hx₁_eq, ← hx₂_eq] at hoff_bd
    have hx_diff : goeBulkCoord N u s - goeBulkCoord N u t = (s - t) / goeBulkAlpha N u := by
      simp only [goeBulkCoord]; ring
    have hscale_sin : (goeBulkAlpha N u)⁻¹ *
        (Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
          (Real.pi * (goeBulkCoord N u s - goeBulkCoord N u t))) =
        Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) / (Real.pi * (s - t)) := by
      rw [hx_diff]; field_simp [hα_pos.ne', Real.pi_ne_zero, sub_ne_zero.mpr hne]
    have hθ_dist : ∀ z ∈ Icc (-R) R,
        |Real.arccos (goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ))) - θ₀| ≤
          B_angle / (N : ℝ) := fun z hz ↦ by
      have h1 := abs_arccos_sub_le_of_bulk_ker hδθ0 hδθpi hθ₀_mem (hθ_mem z hz)
      have hab' := abs_le.mp (hbulk_mem z hz)
      have hcos_s : Real.cos (Real.arccos (goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ)))) -
          Real.cos θ₀ = z / (2 * (N : ℝ) * ρ) := by
        rw [Real.cos_arccos (by linarith) (by linarith), hcos_θ₀, hratio_eq z,
          add_sub_cancel_left]
      rw [hcos_s, abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * ρ)] at h1
      have hz_le : |z| ≤ R := abs_le.mpr hz
      calc |Real.arccos (goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ))) - θ₀|
          ≤ |z| / (2 * (N : ℝ) * ρ) / Real.sin δθ := h1
        _ = |z| / (2 * (N : ℝ) * ρ * Real.sin δθ) := by rw [div_div]
        _ ≤ R / (1 * (N : ℝ) * ρ_min * Real.sin δθ) := by gcongr; norm_num
        _ = B_angle / (N : ℝ) := by simp only [B_angle]; ring
    have hcos1 : Real.cos θ₁ = u / 2 + s / (2 * (N : ℝ) * ρ) := by
      rw [← hratio_eq s, Real.cos_arccos (by linarith [(abs_le.mp (hbulk_mem s hp1)).1])
        (by linarith [(abs_le.mp (hbulk_mem s hp1)).2])]
    have hcos2 : Real.cos θ₂ = u / 2 + t / (2 * (N : ℝ) * ρ) := by
      rw [← hratio_eq t, Real.cos_arccos (by linarith [(abs_le.mp (hbulk_mem t hp2)).1])
        (by linarith [(abs_le.mp (hbulk_mem t hp2)).2])]
    have hphase_gap := phase_diff_sub_pi_le_ker hNpos hsin_θ₀_pos hρ_eq_sin hcos1 hcos2
      (hθ_dist s hp1) (hθ_dist t hp2)
    rw [rescaledGueBulkKernel_eq_inv_alpha_mul, sineKernel_of_ne hne]
    have htri : |(goeBulkAlpha N u)⁻¹ *
          hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) -
        Real.sin (Real.pi * (s - t)) / (Real.pi * (s - t))| ≤
        |(goeBulkAlpha N u)⁻¹ *
          (hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) -
            Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
              (Real.pi * (goeBulkCoord N u s - goeBulkCoord N u t)))| +
        |(Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
            Real.sin (Real.pi * (s - t))) / (Real.pi * (s - t))| := by
      have heq : (goeBulkAlpha N u)⁻¹ *
            hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) -
          Real.sin (Real.pi * (s - t)) / (Real.pi * (s - t)) =
          (goeBulkAlpha N u)⁻¹ *
            (hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) -
              Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
                (Real.pi * (goeBulkCoord N u s - goeBulkCoord N u t))) +
          (Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
            Real.sin (Real.pi * (s - t))) / (Real.pi * (s - t)) := by
        rw [mul_sub (goeBulkAlpha N u)⁻¹, hscale_sin]; ring
      rw [heq]; exact abs_add_le _ _
    have hsqN_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
      calc Real.sqrt (N : ℝ) = 1 * Real.sqrt (N : ℝ) := (one_mul _).symm
        _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hpart1 : |(goeBulkAlpha N u)⁻¹ *
        (hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) -
          Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
            (Real.pi * (goeBulkCoord N u s - goeBulkCoord N u t)))| ≤
        (Co / η + Co / ρ_min) / Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_inv, abs_of_pos hα_pos]
      have hx_abs : |goeBulkCoord N u s - goeBulkCoord N u t| = |s - t| / goeBulkAlpha N u := by
        rw [hx_diff, abs_div, abs_of_pos hα_pos]
      have h1 : 1 / ((N : ℝ) * |goeBulkCoord N u s - goeBulkCoord N u t|) =
          goeBulkAlpha N u / ((N : ℝ) * |s - t|) := by
        rw [hx_abs]; field_simp [hα_pos.ne', hNpos.ne', abs_ne_zero.mpr (sub_ne_zero.mpr hne)]
      have h2 : (goeBulkAlpha N u)⁻¹ * (Co * (1 / ((N : ℝ) *
          |goeBulkCoord N u s - goeBulkCoord N u t|) + 1 / Real.sqrt (N : ℝ))) =
          Co / ((N : ℝ) * |s - t|) +
            Co / (Real.sqrt (2 * (N : ℝ)) * ρ * Real.sqrt (N : ℝ)) := by
        rw [h1]
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        have hstne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
        have hsqNne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        have ha_eq : (goeBulkAlpha N u)⁻¹ *
            (Co * (goeBulkAlpha N u / ((N : ℝ) * |s - t|) + 1 / Real.sqrt (N : ℝ))) =
            Co / ((N : ℝ) * |s - t|) + Co / (goeBulkAlpha N u * Real.sqrt (N : ℝ)) := by
          field_simp [hα_pos.ne', hNne, hstne, hsqNne]
        rwa [goeBulkAlpha_def] at ha_eq
      have hterm_a : Co / ((N : ℝ) * |s - t|) ≤ (Co / η) / Real.sqrt (N : ℝ) := by
        rw [div_div, mul_comm η (Real.sqrt (N : ℝ))]
        have hden : Real.sqrt (N : ℝ) * η ≤ (N : ℝ) * |s - t| :=
          mul_le_mul hsqN_le_N hnear hη_pos.le hNpos.le
        exact div_le_div_of_nonneg_left hCo.le (by positivity) hden
      have hterm_b : Co / (Real.sqrt (2 * (N : ℝ)) * ρ * Real.sqrt (N : ℝ)) ≤
          (Co / ρ_min) / Real.sqrt (N : ℝ) := by
        rw [div_div]
        have hsq_ge_1 : (1 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ 2 * N))
        have hden : ρ_min * Real.sqrt (N : ℝ) ≤
            Real.sqrt (2 * (N : ℝ)) * ρ * Real.sqrt (N : ℝ) := by
          have h1' : ρ_min ≤ 1 * ρ := by linarith
          calc ρ_min * Real.sqrt (N : ℝ) ≤ (1 * ρ) * Real.sqrt (N : ℝ) := by gcongr
            _ ≤ (Real.sqrt (2 * (N : ℝ)) * ρ) * Real.sqrt (N : ℝ) := by gcongr
        exact div_le_div_of_nonneg_left hCo.le (by positivity) hden
      have hmul_le : (goeBulkAlpha N u)⁻¹ *
          |hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) -
            Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
              (Real.pi * (goeBulkCoord N u s - goeBulkCoord N u t))| ≤
          (goeBulkAlpha N u)⁻¹ * (Co * (1 / ((N : ℝ) *
            |goeBulkCoord N u s - goeBulkCoord N u t|) + 1 / Real.sqrt (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hoff_bd (inv_nonneg.mpr hα_pos.le)
      calc _ ≤ (goeBulkAlpha N u)⁻¹ * (Co * (1 / ((N : ℝ) *
              |goeBulkCoord N u s - goeBulkCoord N u t|) + 1 / Real.sqrt (N : ℝ))) := hmul_le
        _ = Co / ((N : ℝ) * |s - t|) +
              Co / (Real.sqrt (2 * (N : ℝ)) * ρ * Real.sqrt (N : ℝ)) := h2
        _ ≤ (Co / η) / Real.sqrt (N : ℝ) + (Co / ρ_min) / Real.sqrt (N : ℝ) :=
            add_le_add hterm_a hterm_b
        _ = (Co / η + Co / ρ_min) / Real.sqrt (N : ℝ) := by ring
    have hpart2 : |(Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
          Real.sin (Real.pi * (s - t))) / (Real.pi * (s - t))| ≤
        ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / Real.sqrt (N : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
      have hsin_le : |Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
          Real.sin (Real.pi * (s - t))| ≤ (12 * B_angle ^ 2 + B_angle) / (N : ℝ) :=
        (Real.abs_sin_sub_sin_le _ _).trans hphase_gap
      have hden_le : Real.pi * η ≤ Real.pi * |s - t| :=
        mul_le_mul_of_nonneg_left hnear Real.pi_pos.le
      calc |Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
            Real.sin (Real.pi * (s - t))| / (Real.pi * |s - t|)
          ≤ ((12 * B_angle ^ 2 + B_angle) / (N : ℝ)) / (Real.pi * η) :=
            div_le_div₀ (by positivity) hsin_le (by positivity) hden_le
        _ = ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / (N : ℝ) := by ring
        _ ≤ ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hNpos) hsqN_le_N
    have hC_N : C_off_tot / Real.sqrt (N : ℝ) < ε / 2 := by
      have hN_c : (C_off_tot / (ε / 2)) ^ 2 < (N : ℝ) :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hNgt
      have hsq_c : C_off_tot / (ε / 2) < Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ C_off_tot / (ε / 2))]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_c
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hNpos)]
      linarith [(div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hsq_c]
    have hsum_part : (Co / η + Co / ρ_min) / Real.sqrt (N : ℝ) +
        ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / Real.sqrt (N : ℝ) =
        C_off_tot / Real.sqrt (N : ℝ) := by
      simp only [C_off_tot]; ring
    exact ((htri.trans (add_le_add hpart1 hpart2)).trans_eq hsum_part).trans_lt
      (hC_N.trans (half_lt_self hε))

end ProbabilityTheory

end
