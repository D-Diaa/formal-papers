module

public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.HermiteKernelBulk

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Bulk Dyson Sine-Kernel Convergence for the GUE

Pure-proof under standard Lean axioms of locally uniform convergence of the bulk-rescaled GUE
Hermite correlation kernel
and `k`-point determinantal correlation functions to Dyson's sine kernel `sineKernel` and
`sineKernelCorrelation`, building on the uniform bulk diagonal and off-diagonal Hermite kernel
asymptotics in `HermiteKernelBulk`.

## Main declarations

* `ProbabilityTheory.rescaledGueBulkKernel`, `ProbabilityTheory.rescaledGueBulkKernel_def`,
  `ProbabilityTheory.rescaledGueBulkKernel_zero`, `ProbabilityTheory.rescaledGueBulkKernel_symm`,
  `ProbabilityTheory.continuous_rescaledGueBulkKernel`,
  `ProbabilityTheory.rescaledGueBulkKernel_eq_gramKernel_rescaleOrtho`: bulk-rescaled GUE Hermite
  correlation kernel around `u ∈ (-2, 2)`.
* `ProbabilityTheory.tendstoUniformlyOn_rescaledGueBulkKernel_sineKernel`: locally uniform
  convergence of `rescaledGueBulkKernel (n + 1) u` to `sineKernel` on compact subsets of `ℝ × ℝ`.
* `ProbabilityTheory.tendstoUniformlyOn_gueBulkDetCorrelation_sineKernel`: locally uniform
  convergence of the `k × k` determinantal correlation functions to `sineKernelCorrelation k` on
  compact subsets of `Fin k → ℝ`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Phase, semicircle, and sine-kernel regularity helpers -/

private lemma sin_ge_of_mem_Icc {δ θ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hθ : θ ∈ Icc δ (Real.pi - δ)) : Real.sin δ ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hhalf | hhalf
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2])
      (by linarith [hθ.2])

private lemma abs_sub_le_of_mem_uIcc {a b t : ℝ} (ht : t ∈ Set.uIcc a b) :
    |a - t| ≤ |b - a| := by
  rw [abs_sub_comm a t]
  rcases le_total a b with h | h
  · rw [Set.uIcc_of_le h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [ht.2]
  · rw [Set.uIcc_of_ge h] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [ht.1]

private lemma abs_hermiteBulkPhase_sub_linear_le (N : ℕ) (θ₀ θ : ℝ) :
    |(hermiteBulkPhase N θ - hermiteBulkPhase N θ₀) -
      (-(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ - θ₀))| ≤
      4 * (N : ℝ) * (θ - θ₀) ^ 2 + (1 / 2) * |θ - θ₀| := by
  let g : ℝ → ℝ := fun t ↦
    hermiteBulkPhase N t - hermiteBulkPhase N θ₀ + 2 * (N : ℝ) * Real.sin θ₀ ^ 2 * (t - θ₀)
  have hdg : ∀ t : ℝ, HasDerivAt g
      (2 * (N : ℝ) * (Real.sin θ₀ ^ 2 - Real.sin t ^ 2) - 1 / 2) t := fun t ↦ by
    have h1 := (hasDerivAt_hermiteBulkPhase N t).sub_const (hermiteBulkPhase N θ₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (N : ℝ) * Real.sin θ₀ ^ 2 * (s - θ₀))
        (2 * (N : ℝ) * Real.sin θ₀ ^ 2) t := by
      simpa using ((hasDerivAt_id' t).sub_const θ₀).const_mul (2 * (N : ℝ) * Real.sin θ₀ ^ 2)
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
            mul_le_mul ((Real.abs_sin_sub_sin_le θ₀ t).trans (abs_sub_le_of_mem_uIcc ht))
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

private lemma abs_cos_sub_linear_le (θ₀ θ : ℝ) :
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
      exact (Real.abs_sin_sub_sin_le θ₀ t).trans (abs_sub_le_of_mem_uIcc ht))
    (convex_uIcc θ₀ θ) Set.left_mem_uIcc Set.right_mem_uIcc
  have hg0 : g θ₀ = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |(Real.cos θ - Real.cos θ₀) + Real.sin θ₀ * (θ - θ₀)|
      ≤ |θ - θ₀| * |θ - θ₀| := hmvt
    _ = |θ - θ₀| ^ 2 := (sq _).symm
    _ = (θ - θ₀) ^ 2 := sq_abs _

private lemma abs_stdSemicircleDensity_sub_le {u y : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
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

private lemma abs_sineKernel_sub_one_le (s t : ℝ) :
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
            simpa only [sub_zero] using abs_sub_le_of_mem_uIcc hx))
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

private lemma abs_arccos_sub_le_of_bulk {δθ θ₀ θ : ℝ} (hδ0 : 0 < δθ) (hδpi : δθ < Real.pi / 2)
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
    have hsinc_ge : Real.sin δθ ≤ Real.sin c := sin_ge_of_mem_Icc hδ0 hδpi hc_mem
    rw [hmv, abs_mul, abs_neg,
      abs_of_pos (lt_of_lt_of_le hsinδθ hsinc_ge)]
    nlinarith [abs_nonneg (θ - θ₀)]

/-! ### Uniform bulk Lipschitz estimate for `hermiteKernel` -/

private lemma hasDerivAt_hermiteKernel_snd (N : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ hermiteKernel N x t)
      (∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x *
        (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) y -
          Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) y)) y := by
  have heq : (fun t : ℝ ↦ hermiteKernel N x t) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range N,
        TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j t :=
    funext fun t ↦ hermiteKernel_def N x t
  rw [heq]
  exact HasDerivAt.fun_sum fun j _ ↦ (TauCeti.hasDerivAt_hermiteFunction j y).const_mul _

private lemma abs_deriv_hermiteKernel_snd_le (N : ℕ) (x y : ℝ) :
    |∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x *
        (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) y -
          Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) y)| ≤
      Real.sqrt (hermiteKernel N x x) *
        Real.sqrt (2 * (N : ℝ) * hermiteKernel (N + 1) y y) := by
  set f : ℕ → ℝ := fun j ↦ TauCeti.hermiteFunction j x
  set g : ℕ → ℝ := fun j ↦
    Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) y -
      Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) y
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
      calc g j ^ 2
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
        calc _ ≤ ∑ k ∈ Finset.range m, ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction k y ^ 2 := by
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
    have hsum2 : ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * TauCeti.hermiteFunction (j + 1) y ^ 2 ≤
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

/-! ### Bulk-rescaled GUE correlation kernel -/

/-- Bulk-rescaled GUE Hermite correlation kernel centered at `u ∈ (-2, 2)`:
`K_{N,u}^{\mathrm{bulk}}(s, t) = (√(2 N) ρ_sc(u))⁻¹ K_N(√(N / 2) u + s / (√(2 N) ρ_sc(u)),
  √(N / 2) u + t / (√(2 N) ρ_sc(u)))`. -/
def rescaledGueBulkKernel (N : ℕ) (u s t : ℝ) : ℝ :=
  (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)⁻¹ *
    hermiteKernel N
      (Real.sqrt ((N : ℝ) / 2) * u + s / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u))
      (Real.sqrt ((N : ℝ) / 2) * u + t / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u))

/-- Definitional expansion of `ProbabilityTheory.rescaledGueBulkKernel`. -/
theorem rescaledGueBulkKernel_def (N : ℕ) (u s t : ℝ) :
    rescaledGueBulkKernel N u s t =
      (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)⁻¹ *
        hermiteKernel N
          (Real.sqrt ((N : ℝ) / 2) * u + s / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u))
          (Real.sqrt ((N : ℝ) / 2) * u + t / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)) :=
  (rfl)

/-- `rescaledGueBulkKernel` vanishes at `N = 0`. -/
@[simp]
theorem rescaledGueBulkKernel_zero (u s t : ℝ) : rescaledGueBulkKernel 0 u s t = 0 := by
  simp [rescaledGueBulkKernel_def]

/-- `rescaledGueBulkKernel` is symmetric in its spectral arguments `s` and `t`. -/
theorem rescaledGueBulkKernel_symm (N : ℕ) (u s t : ℝ) :
    rescaledGueBulkKernel N u s t = rescaledGueBulkKernel N u t s := by
  simp only [rescaledGueBulkKernel_def, hermiteKernel_symm]

/-- `rescaledGueBulkKernel` is jointly continuous in `(s, t)`. -/
@[fun_prop]
theorem continuous_rescaledGueBulkKernel (N : ℕ) (u : ℝ) :
    Continuous (Function.uncurry (rescaledGueBulkKernel N u)) := by
  have heq : Function.uncurry (rescaledGueBulkKernel N u) = fun p : ℝ × ℝ ↦
      (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)⁻¹ *
        ∑ j ∈ Finset.range N,
          TauCeti.hermiteFunction j
            (Real.sqrt ((N : ℝ) / 2) * u +
              p.1 / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)) *
          TauCeti.hermiteFunction j
            (Real.sqrt ((N : ℝ) / 2) * u +
              p.2 / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)) :=
    funext fun p ↦ by simp only [Function.uncurry, rescaledGueBulkKernel_def, hermiteKernel_def]
  rw [heq]
  have hsum : Continuous (fun p : ℝ × ℝ ↦
      ∑ j ∈ Finset.range N,
        TauCeti.hermiteFunction j
          (Real.sqrt ((N : ℝ) / 2) * u +
            p.1 / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)) *
        TauCeti.hermiteFunction j
          (Real.sqrt ((N : ℝ) / 2) * u +
            p.2 / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u))) := by
    have hterm : ∀ j : ℕ, Continuous (fun p : ℝ × ℝ ↦
        TauCeti.hermiteFunction j
          (Real.sqrt ((N : ℝ) / 2) * u +
            p.1 / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)) *
        TauCeti.hermiteFunction j
          (Real.sqrt ((N : ℝ) / 2) * u +
            p.2 / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u))) := fun j ↦
      ((TauCeti.continuous_hermiteFunction j).comp
          (continuous_const.add (continuous_fst.div_const _))).mul
        ((TauCeti.continuous_hermiteFunction j).comp
          (continuous_const.add (continuous_snd.div_const _)))
    fun_prop
  exact continuous_const.mul hsum

/-- Express `rescaledGueBulkKernel` as a Gram kernel of affinely rescaled Hermite functions. -/
theorem rescaledGueBulkKernel_eq_gramKernel_rescaleOrtho {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2) (s t : ℝ) :
    rescaledGueBulkKernel N u s t =
      gramKernel
        (rescaleOrtho (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)
          (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)
          (Real.sqrt ((N : ℝ) / 2) * u)) s t := by
  have hρ : 0 < stdSemicircleDensity u := stdSemicircleDensity_pos_iff.mpr hu
  have hα : 0 < Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u := by
    have : (0 : ℝ) < (N : ℝ) := by positivity
    positivity
  rw [gramKernel_rescaleOrtho _ hα, rescaledGueBulkKernel_def]
  congr 1
  simp only [gramKernel_apply, hermiteKernel_def, div_eq_inv_mul]
  exact (Fin.sum_univ_eq_sum_range
    (fun j ↦ TauCeti.hermiteFunction j _ * TauCeti.hermiteFunction j _) N).symm

/-! ### Locally uniform Dyson sine-kernel limit -/

private lemma rescaledGueBulkKernel_lip_snd {N : ℕ} {u M_diag R : ℝ}
    (hN : 1 ≤ N) (hρ_pos : 0 < stdSemicircleDensity u) (hM_pos : 0 < M_diag)
    {s t : ℝ} (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R)
    (hKN : hermiteKernel N
      (Real.sqrt ((N : ℝ) / 2) * u + s / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u))
      (Real.sqrt ((N : ℝ) / 2) * u + s / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)) ≤
      M_diag * Real.sqrt (N : ℝ))
    (hKN1 : ∀ y ∈ Icc (-R) R, hermiteKernel (N + 1)
      (Real.sqrt ((N : ℝ) / 2) * u + y / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u))
      (Real.sqrt ((N : ℝ) / 2) * u + y / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u)) ≤
      M_diag * Real.sqrt ((N + 1 : ℕ) : ℝ)) :
    |rescaledGueBulkKernel N u s t - rescaledGueBulkKernel N u s s| ≤
      (M_diag / stdSemicircleDensity u ^ 2) * |s - t| := by
  set ρ := stdSemicircleDensity u
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := by positivity
  have hα_pos : 0 < Real.sqrt (2 * (N : ℝ)) * ρ := by positivity
  set coord : ℝ → ℝ := fun y ↦ Real.sqrt ((N : ℝ) / 2) * u + y / (Real.sqrt (2 * (N : ℝ)) * ρ)
  have hbound_y : ∀ y ∈ Set.uIcc s t,
      ‖(Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * ((Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          (∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (coord s) *
            (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) (coord y) -
              Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) (coord y))))‖ ≤
        M_diag / ρ ^ 2 := fun y hy ↦ by
    have hy_mem : y ∈ Icc (-R) R := (Set.uIcc_subset_Icc hs ht) hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hα_pos]
    have hsqN1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [show (2 : ℝ) * Real.sqrt (N : ℝ) = Real.sqrt (4 * (N : ℝ)) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]]
      exact Real.sqrt_le_sqrt (by
        push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
    have hprod_le : Real.sqrt (hermiteKernel N (coord s) (coord s)) *
        Real.sqrt (2 * (N : ℝ) * hermiteKernel (N + 1) (coord y) (coord y)) ≤
        2 * (N : ℝ) * M_diag := by
      have h1 := Real.sqrt_le_sqrt hKN
      have h2 : Real.sqrt (2 * (N : ℝ) * hermiteKernel (N + 1) (coord y) (coord y)) ≤
          Real.sqrt (4 * (N : ℝ) * M_diag * Real.sqrt (N : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hKy : hermiteKernel (N + 1) (coord y) (coord y) ≤ 2 * M_diag * Real.sqrt (N : ℝ) :=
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
    calc _ ≤ (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          ((Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * (2 * (N : ℝ) * M_diag)) := by
          gcongr; exact (abs_deriv_hermiteKernel_snd_le N (coord s) (coord y)).trans hprod_le
      _ = M_diag / ρ ^ 2 := by
          have hsq : Real.sqrt (2 * (N : ℝ)) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
          field_simp [hsq2N_pos.ne', hρ_pos.ne']
          rw [hsq]
  have hderiv_K : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ rescaledGueBulkKernel N u s z)
      ((Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * ((Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          (∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (coord s) *
            (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) (coord y) -
              Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) (coord y))))) y :=
    fun y ↦ by
      have hc : HasDerivAt coord (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ y := by
        simpa [coord, div_eq_inv_mul] using
          ((hasDerivAt_id' y).div_const (Real.sqrt (2 * (N : ℝ)) * ρ)).const_add
            (Real.sqrt ((N : ℝ) / 2) * u)
      have hmul := ((hasDerivAt_hermiteKernel_snd N (coord s) (coord y)).comp y hc).const_mul
        (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹
      have heq : (fun z : ℝ ↦ rescaledGueBulkKernel N u s z) =
          fun z : ℝ ↦ (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
            ((fun w ↦ hermiteKernel N (coord s) w) ∘ coord) z :=
        funext fun z ↦ rescaledGueBulkKernel_def N u s z
      rw [heq]
      exact hmul.congr_deriv (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ rescaledGueBulkKernel N u s z)
    (s := Set.uIcc s t) (x := s) (y := t) (C := M_diag / ρ ^ 2)
    (fun y _ ↦ (hderiv_K y).hasDerivWithinAt) hbound_y (convex_uIcc s t)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t s] at hmvt
  exact hmvt

private lemma phase_diff_sub_pi_le {N : ℕ} {u θ₀ θ₁ θ₂ B_angle s t : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hsin_θ₀_pos : 0 < Real.sin θ₀)
    (hρ_eq : stdSemicircleDensity u = Real.sin θ₀ / Real.pi)
    (hcos1 : Real.cos θ₁ = u / 2 + s / (2 * (N : ℝ) * stdSemicircleDensity u))
    (hcos2 : Real.cos θ₂ = u / 2 + t / (2 * (N : ℝ) * stdSemicircleDensity u))
    (hd1 : |θ₁ - θ₀| ≤ B_angle / (N : ℝ)) (hd2 : |θ₂ - θ₀| ≤ B_angle / (N : ℝ)) :
    |(hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) - Real.pi * (s - t)| ≤
      (12 * B_angle ^ 2 + B_angle) / (N : ℝ) := by
  have hΦ1 := abs_hermiteBulkPhase_sub_linear_le N θ₀ θ₁
  have hΦ2 := abs_hermiteBulkPhase_sub_linear_le N θ₀ θ₂
  have hc1 := abs_cos_sub_linear_le θ₀ θ₁
  have hc2 := abs_cos_sub_linear_le θ₀ θ₂
  have hcos_diff_12 : Real.cos θ₁ - Real.cos θ₂ =
      (s - t) / (2 * (N : ℝ) * stdSemicircleDensity u) := by
    rw [hcos1, hcos2]; ring
  have hlin_id : -(2 * (N : ℝ) * Real.sin θ₀ ^ 2) * (θ₁ - θ₂) - Real.pi * (s - t) =
      -(2 * (N : ℝ) * Real.sin θ₀) *
        (((Real.cos θ₁ - Real.cos θ₀) + Real.sin θ₀ * (θ₁ - θ₀)) -
          ((Real.cos θ₂ - Real.cos θ₀) + Real.sin θ₀ * (θ₂ - θ₀))) := by
    have hpi : Real.pi * (s - t) = 2 * (N : ℝ) * Real.sin θ₀ * (Real.cos θ₁ - Real.cos θ₂) := by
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
          (4 * (N : ℝ) * (B_angle ^ 2 / (N : ℝ) ^ 2) + 1 / 2 * (B_angle / (N : ℝ))) := by gcongr
      _ = (8 * B_angle ^ 2 + B_angle) / (N : ℝ) := by field_simp [hNpos.ne']; ring
  calc _ ≤ (8 * B_angle ^ 2 + B_angle) / (N : ℝ) + 4 * B_angle ^ 2 / (N : ℝ) :=
        (abs_add_le _ _).trans (add_le_add hΦ_part hcos_part)
    _ = (12 * B_angle ^ 2 + B_angle) / (N : ℝ) := by ring

private lemma tendstoUniformlyOn_rescaledGueBulkKernel_Icc {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ rescaledGueBulkKernel (n + 1) u p.1 p.2)
      (Function.uncurry sineKernel) atTop (Icc (-R) R ×ˢ Icc (-R) R) := by
  have hρ_pos : 0 < stdSemicircleDensity u := stdSemicircleDensity_pos_iff.mpr hu
  set ρ : ℝ := stdSemicircleDensity u
  set θ₀ : ℝ := Real.arccos (u / 2)
  have hu2_lt : |u / 2| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have hθ₀_pos : 0 < θ₀ := by
    have hlt : u / 2 < 1 := (abs_lt.mp hu2_lt).2
    simpa [θ₀, Real.arccos_one] using
      Real.strictAntiOn_arccos ⟨by linarith [hu.1], hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    have hgt : -1 < u / 2 := (abs_lt.mp hu2_lt).1
    simpa [θ₀, Real.arccos_neg_one] using
      Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hgt.le, by linarith [hu.2]⟩ hgt
  have hcos_θ₀ : Real.cos θ₀ = u / 2 :=
    Real.cos_arccos (by linarith [hu.1]) (by linarith [hu.2])
  have hsin_θ₀_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_lt_pi
  have hsqrt4u : Real.sqrt (4 - u ^ 2) = 2 * Real.sin θ₀ := by
    have h4 : 4 - u ^ 2 = (2 * Real.sin θ₀) ^ 2 := by
      have hu_eq : u = 2 * Real.cos θ₀ := by linarith
      rw [hu_eq]; linear_combination -4 * Real.cos_sq_add_sin_sq θ₀
    rw [h4, Real.sqrt_sq (by linarith)]
  have hρ_eq_sin : ρ = Real.sin θ₀ / Real.pi := by
    simp only [ρ, stdSemicircleDensity_def, hsqrt4u]; field_simp [Real.pi_ne_zero]
  set δx : ℝ := (1 - |u / 2|) / 2
  have hδx0 : 0 < δx := by simp only [δx]; linarith
  have hδx1 : δx < 1 := by simp only [δx]; linarith [abs_nonneg (u / 2)]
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
  have hθ₀_mem : θ₀ ∈ Icc δθ (Real.pi - δθ) := by
    have hab := abs_le.mp (show |u / 2| ≤ 1 - δx by simp only [δx]; linarith)
    exact ⟨Real.arccos_le_arccos hab.2,
      by rw [← Real.arccos_neg (1 - δx)]; exact Real.arccos_le_arccos hab.1⟩
  obtain ⟨Cd, hCd, Nd, _, hdiag⟩ := exists_abs_hermiteKernel_diag_sub_semicircle_le
    (show (0 : ℝ) < δx / 2 by positivity) (by linarith)
  obtain ⟨Co, hCo, No, _, hoff⟩ := exists_abs_hermiteKernel_offDiag_sub_sin_le hδθ0 hδθpi
  set M_diag : ℝ := 2 / Real.pi + Cd
  set L : ℝ := M_diag / ρ ^ 2 + Real.pi
  have hM_diag_pos : 0 < M_diag := by positivity
  have hL_pos : 0 < L := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η : ℝ := min 1 (ε / (4 * L))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le : L * η ≤ ε / 4 := by
    calc L * η ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = ε / 4 := by field_simp [hL_pos.ne']
  set B_angle : ℝ := R / (ρ * Real.sin δθ)
  set C_off_tot : ℝ := Co / η + Co / ρ + (12 * B_angle ^ 2 + B_angle) / (Real.pi * η)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (max (2 * R / (ρ * δx)) (4 / δx))
    (max (max ((Cd / (ρ * (ε / 4))) ^ 2) (R / (ρ ^ 2 * Real.sin θ₀ * (ε / 4))))
      ((C_off_tot / (ε / 2)) ^ 2)))
  refine Filter.eventually_atTop.mpr ⟨max (max Nd No) (max N₁ 5), fun n hn p hp ↦ ?_⟩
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
  have hNgt : max (max (2 * R / (ρ * δx)) (4 / δx))
      (max (max ((Cd / (ρ * (ε / 4))) ^ 2) (R / (ρ ^ 2 * Real.sin θ₀ * (ε / 4))))
        ((C_off_tot / (ε / 2)) ^ 2)) < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast hN_ge_N1)
  have hsq2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := by positivity
  have hα_pos : 0 < Real.sqrt (2 * (N : ℝ)) * ρ := by positivity
  set coord : ℝ → ℝ := fun s ↦ Real.sqrt ((N : ℝ) / 2) * u + s / (Real.sqrt (2 * (N : ℝ)) * ρ)
  have hratio_eq : ∀ s : ℝ, coord s / Real.sqrt (2 * (N : ℝ)) =
      u / 2 + s / (2 * (N : ℝ) * ρ) := fun s ↦ by
    simp only [coord, add_div]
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
  have hshift_le : ∀ s ∈ Icc (-R) R, |s / (2 * (N : ℝ) * ρ)| ≤ δx / 2 := fun s hs ↦ by
    have hN_b : 2 * R / (ρ * δx) < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hNgt
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) * ρ),
      div_le_iff₀ (by positivity)]
    have h1 : 2 * R < (N : ℝ) * (ρ * δx) := (div_lt_iff₀ (by positivity)).mp hN_b
    have hs' : |s| ≤ R := abs_le.mpr hs
    nlinarith
  have hbulk_mem : ∀ s ∈ Icc (-R) R, |coord s / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx := fun s hs ↦ by
    rw [hratio_eq s]
    have hsh := hshift_le s hs
    calc _ ≤ |u / 2| + |s / (2 * (N : ℝ) * ρ)| := abs_add_le _ _
      _ ≤ |u / 2| + δx / 2 := by linarith
      _ ≤ 1 - δx := by simp only [δx]; linarith
  have hbulk_mem_succ : ∀ s ∈ Icc (-R) R,
      |coord s / Real.sqrt (2 * ((N + 1 : ℕ) : ℝ))| ≤ 1 - δx / 2 := fun s hs ↦ by
    have hpos_succ : 0 < Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (2 * (N : ℝ)) ≤ Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc |coord s / Real.sqrt (2 * ((N + 1 : ℕ) : ℝ))|
        = |coord s| / Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)) := by rw [abs_div, abs_of_pos hpos_succ]
      _ ≤ |coord s| / Real.sqrt (2 * (N : ℝ)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hsq2N_pos hle
      _ = |coord s / Real.sqrt (2 * (N : ℝ))| := by rw [abs_div, abs_of_pos hsq2N_pos]
      _ ≤ 1 - δx := hbulk_mem s hs
      _ ≤ 1 - δx / 2 := by linarith
  have hKdiag_le : ∀ m : ℕ, Nd ≤ m → ∀ z : ℝ,
      |z / Real.sqrt (2 * (m : ℝ))| ≤ 1 - δx / 2 →
      hermiteKernel m z z ≤ M_diag * Real.sqrt (m : ℝ) := fun m hm z hz ↦ by
    have hm1 : 1 ≤ m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hbd := hdiag m hm z hz
    have hsem_le : stdSemicircleDensity (z / Real.sqrt ((m : ℝ) / 2)) ≤ 1 / Real.pi := by
      simpa [one_div] using stdSemicircleDensity_le_inv_pi (z / Real.sqrt ((m : ℝ) / 2))
    have hmain : Real.sqrt (2 * (m : ℝ)) * stdSemicircleDensity (z / Real.sqrt ((m : ℝ) / 2)) ≤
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
        (2 / Real.pi) * Real.sqrt (m : ℝ) + Cd * Real.sqrt (m : ℝ) := by simp only [M_diag]; ring
    linarith
  have hdiag_rescaled : ∀ s ∈ Icc (-R) R, |rescaledGueBulkKernel N u s s - 1| < ε / 2 :=
    fun s hs ↦ by
      rw [rescaledGueBulkKernel_def]
      have hbd := hdiag N hN_ge_Nd (coord s) ((hbulk_mem s hs).trans (by linarith))
      have harg : coord s / Real.sqrt ((N : ℝ) / 2) = u + s / ((N : ℝ) * ρ) := by
        have h1 := hratio_eq s
        have hsq : Real.sqrt (2 * (N : ℝ)) = 2 * Real.sqrt ((N : ℝ) / 2) := by
          rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
          have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          calc Real.sqrt 2 * Real.sqrt (N : ℝ)
              = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt 2) := by
                field_simp [hs2_ne]
            _ = 2 * (Real.sqrt (N : ℝ) / Real.sqrt 2) := by rw [hs2]
        rw [hsq] at h1
        calc coord s / Real.sqrt ((N : ℝ) / 2)
            = 2 * (coord s / (2 * Real.sqrt ((N : ℝ) / 2))) := by ring
          _ = 2 * (u / 2 + s / (2 * (N : ℝ) * ρ)) := by rw [h1]
          _ = u + s / ((N : ℝ) * ρ) := by ring
      have hsplit : (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * hermiteKernel N (coord s) (coord s) - 1 =
          (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
            (hermiteKernel N (coord s) (coord s) -
              Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity (coord s / Real.sqrt ((N : ℝ) / 2))) +
          (stdSemicircleDensity (coord s / Real.sqrt ((N : ℝ) / 2)) - ρ) / ρ := by
        field_simp [hsq2N_pos.ne', hρ_pos.ne']; ring
      rw [hsplit]
      have hterm1 : |(Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          (hermiteKernel N (coord s) (coord s) -
            Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity (coord s / Real.sqrt ((N : ℝ) / 2)))| <
          ε / 4 := by
        rw [abs_mul, abs_inv, abs_of_pos hα_pos]
        have hN_cd : (Cd / (ρ * (ε / 4))) ^ 2 < (N : ℝ) :=
          lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hNgt
        have hsq_cd : Cd / (ρ * (ε / 4)) < Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Cd / (ρ * (ε / 4)))]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_cd
        have h1 : Cd / (ρ * Real.sqrt (N : ℝ)) < ε / 4 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ (by positivity)).mp hsq_cd]
        have hsq_ge_1 : (1 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          exact Real.one_le_sqrt.mpr (by linarith)
        calc _ ≤ (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * (Cd / Real.sqrt (N : ℝ)) := by gcongr
          _ ≤ (1 * ρ)⁻¹ * (Cd / Real.sqrt (N : ℝ)) := by gcongr
          _ = Cd / (ρ * Real.sqrt (N : ℝ)) := by ring
          _ < ε / 4 := h1
      have hterm2 : |(stdSemicircleDensity (coord s / Real.sqrt ((N : ℝ) / 2)) - ρ) / ρ| <
          ε / 4 := by
        rw [harg, abs_div, abs_of_pos hρ_pos]
        have hy_mem : u + s / ((N : ℝ) * ρ) ∈ Icc (-2 : ℝ) 2 := by
          have hb := abs_le.mp (hbulk_mem s hs)
          rw [hratio_eq s] at hb
          have h1 : (u + s / ((N : ℝ) * ρ)) / 2 = u / 2 + s / (2 * (N : ℝ) * ρ) := by ring
          constructor <;> linarith
        have hlip := abs_stdSemicircleDensity_sub_le hu hy_mem
        rw [hsqrt4u, add_sub_cancel_left, abs_div,
          abs_of_pos (by positivity : 0 < (N : ℝ) * ρ)] at hlip
        have hN_r : R / (ρ ^ 2 * Real.sin θ₀ * (ε / 4)) < (N : ℝ) :=
          lt_of_le_of_lt
            ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hNgt
        have h1 : R < (N : ℝ) * (ρ ^ 2 * Real.sin θ₀ * (ε / 4)) :=
          (div_lt_iff₀ (by positivity)).mp hN_r
        have hs_le : |s| ≤ R := abs_le.mpr hs
        have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        calc _ ≤ ((|s| / ((N : ℝ) * ρ)) / (Real.pi * (2 * Real.sin θ₀) / 2)) / ρ :=
              div_le_div_of_nonneg_right hlip hρ_pos.le
          _ = |s| / (Real.pi * ((N : ℝ) * ρ ^ 2 * Real.sin θ₀)) := by
              field_simp [hNpos.ne', hρ_pos.ne', Real.pi_ne_zero, hsin_θ₀_pos.ne']
          _ ≤ R / (1 * ((N : ℝ) * ρ ^ 2 * Real.sin θ₀)) := by gcongr
          _ = R / ((N : ℝ) * ρ ^ 2 * Real.sin θ₀) := by rw [one_mul]
          _ < ε / 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
      calc _ ≤ _ + _ := abs_add_le _ _
        _ < ε / 4 + ε / 4 := add_lt_add hterm1 hterm2
        _ = ε / 2 := by ring
  rw [Real.dist_eq, Function.uncurry, abs_sub_comm]
  by_cases hnear : |p.1 - p.2| < η
  · have hK_lip := rescaledGueBulkKernel_lip_snd (by omega : 1 ≤ N) hρ_pos hM_diag_pos hp.1 hp.2
      (hKdiag_le N hN_ge_Nd (coord p.1) ((hbulk_mem p.1 hp.1).trans (by linarith)))
      (fun y hy ↦ hKdiag_le (N + 1) (by omega) (coord y) (hbulk_mem_succ y hy))
    have htri : |rescaledGueBulkKernel N u p.1 p.2 - sineKernel p.1 p.2| ≤
        |rescaledGueBulkKernel N u p.1 p.2 - rescaledGueBulkKernel N u p.1 p.1| +
        |rescaledGueBulkKernel N u p.1 p.1 - 1| + |sineKernel p.1 p.2 - 1| := by
      have heq : rescaledGueBulkKernel N u p.1 p.2 - sineKernel p.1 p.2 =
          (rescaledGueBulkKernel N u p.1 p.2 - rescaledGueBulkKernel N u p.1 p.1) +
          (rescaledGueBulkKernel N u p.1 p.1 - 1) - (sineKernel p.1 p.2 - 1) := by ring
      rw [heq]
      have h1 := abs_sub ((rescaledGueBulkKernel N u p.1 p.2 - rescaledGueBulkKernel N u p.1 p.1) +
        (rescaledGueBulkKernel N u p.1 p.1 - 1)) (sineKernel p.1 p.2 - 1)
      have h2 := abs_add_le (rescaledGueBulkKernel N u p.1 p.2 - rescaledGueBulkKernel N u p.1 p.1)
        (rescaledGueBulkKernel N u p.1 p.1 - 1)
      linarith
    have hlip_tot : (M_diag / ρ ^ 2) * |p.1 - p.2| + Real.pi * |p.1 - p.2| < ε / 4 := by
      calc (M_diag / ρ ^ 2) * |p.1 - p.2| + Real.pi * |p.1 - p.2|
          = L * |p.1 - p.2| := by simp only [L]; ring
        _ < L * η := mul_lt_mul_of_pos_left hnear hL_pos
        _ ≤ ε / 4 := hη_le
    linarith [hdiag_rescaled p.1 hp.1, abs_sineKernel_sub_one_le p.1 p.2]
  · push Not at hnear
    have hne : p.1 ≠ p.2 := fun heq ↦ by rw [heq, sub_self, abs_zero] at hnear; linarith
    set θ₁ : ℝ := Real.arccos (coord p.1 / Real.sqrt (2 * (N : ℝ)))
    set θ₂ : ℝ := Real.arccos (coord p.2 / Real.sqrt (2 * (N : ℝ)))
    have hθ_mem : ∀ s ∈ Icc (-R) R,
        Real.arccos (coord s / Real.sqrt (2 * (N : ℝ))) ∈ Icc δθ (Real.pi - δθ) := fun s hs ↦ by
      have hab := abs_le.mp (hbulk_mem s hs)
      exact ⟨Real.arccos_le_arccos hab.2,
        by rw [← Real.arccos_neg (1 - δx)]; exact Real.arccos_le_arccos hab.1⟩
    have hx₁_eq : coord p.1 = Real.sqrt (2 * (N : ℝ)) * Real.cos θ₁ := by
      have hab := abs_le.mp (hbulk_mem p.1 hp.1)
      rw [Real.cos_arccos (by linarith) (by linarith)]; field_simp [hsq2N_pos.ne']
    have hx₂_eq : coord p.2 = Real.sqrt (2 * (N : ℝ)) * Real.cos θ₂ := by
      have hab := abs_le.mp (hbulk_mem p.2 hp.2)
      rw [Real.cos_arccos (by linarith) (by linarith)]; field_simp [hsq2N_pos.ne']
    have hθ_ne : θ₁ ≠ θ₂ := fun heq ↦ by
      have hxeq : coord p.1 = coord p.2 := by rw [hx₁_eq, hx₂_eq, heq]
      simp only [coord, add_right_inj] at hxeq
      exact hne ((div_left_inj₀ hα_pos.ne').mp hxeq)
    have hoff_bd := hoff N hN_ge_No θ₁ (hθ_mem p.1 hp.1) θ₂ (hθ_mem p.2 hp.2) hθ_ne
    dsimp only at hoff_bd
    rw [← hx₁_eq, ← hx₂_eq] at hoff_bd
    have hx_diff : coord p.1 - coord p.2 = (p.1 - p.2) / (Real.sqrt (2 * (N : ℝ)) * ρ) := by
      simp only [coord]; ring
    have hscale_sin : (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
        (Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
          (Real.pi * (coord p.1 - coord p.2))) =
        Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) / (Real.pi * (p.1 - p.2)) := by
      rw [hx_diff]; field_simp [hα_pos.ne', Real.pi_ne_zero, sub_ne_zero.mpr hne]
    have hθ_dist : ∀ s ∈ Icc (-R) R,
        |Real.arccos (coord s / Real.sqrt (2 * (N : ℝ))) - θ₀| ≤ B_angle / (N : ℝ) := fun s hs ↦ by
      have h1 := abs_arccos_sub_le_of_bulk hδθ0 hδθpi hθ₀_mem (hθ_mem s hs)
      have hab := abs_le.mp (hbulk_mem s hs)
      have hcos_s : Real.cos (Real.arccos (coord s / Real.sqrt (2 * (N : ℝ)))) - Real.cos θ₀ =
          s / (2 * (N : ℝ) * ρ) := by
        rw [Real.cos_arccos (by linarith) (by linarith), hcos_θ₀, hratio_eq s, add_sub_cancel_left]
      rw [hcos_s, abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * ρ)] at h1
      have hs_le : |s| ≤ R := abs_le.mpr hs
      calc |Real.arccos (coord s / Real.sqrt (2 * (N : ℝ))) - θ₀|
          ≤ |s| / (2 * (N : ℝ) * ρ) / Real.sin δθ := h1
        _ = |s| / (2 * (N : ℝ) * ρ * Real.sin δθ) := by rw [div_div]
        _ ≤ R / (1 * (N : ℝ) * ρ * Real.sin δθ) := by gcongr; norm_num
        _ = B_angle / (N : ℝ) := by simp only [B_angle]; ring
    have hcos1 : Real.cos θ₁ = u / 2 + p.1 / (2 * (N : ℝ) * ρ) := by
      rw [← hratio_eq p.1, Real.cos_arccos (by linarith [(abs_le.mp (hbulk_mem p.1 hp.1)).1])
        (by linarith [(abs_le.mp (hbulk_mem p.1 hp.1)).2])]
    have hcos2 : Real.cos θ₂ = u / 2 + p.2 / (2 * (N : ℝ) * ρ) := by
      rw [← hratio_eq p.2, Real.cos_arccos (by linarith [(abs_le.mp (hbulk_mem p.2 hp.2)).1])
        (by linarith [(abs_le.mp (hbulk_mem p.2 hp.2)).2])]
    have hphase_gap := phase_diff_sub_pi_le hNpos hsin_θ₀_pos hρ_eq_sin hcos1 hcos2
      (hθ_dist p.1 hp.1) (hθ_dist p.2 hp.2)
    rw [rescaledGueBulkKernel_def, sineKernel_of_ne hne]
    have htri : |(Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * hermiteKernel N (coord p.1) (coord p.2) -
        Real.sin (Real.pi * (p.1 - p.2)) / (Real.pi * (p.1 - p.2))| ≤
        |(Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          (hermiteKernel N (coord p.1) (coord p.2) -
            Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
              (Real.pi * (coord p.1 - coord p.2)))| +
        |(Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
            Real.sin (Real.pi * (p.1 - p.2))) / (Real.pi * (p.1 - p.2))| := by
      have heq : (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * hermiteKernel N (coord p.1) (coord p.2) -
          Real.sin (Real.pi * (p.1 - p.2)) / (Real.pi * (p.1 - p.2)) =
          (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
            (hermiteKernel N (coord p.1) (coord p.2) -
              Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
                (Real.pi * (coord p.1 - coord p.2))) +
          (Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
            Real.sin (Real.pi * (p.1 - p.2))) / (Real.pi * (p.1 - p.2)) := by
        rw [mul_sub (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹, hscale_sin]; ring
      rw [heq]; exact abs_add_le _ _
    have hsqN_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
      calc Real.sqrt (N : ℝ) = 1 * Real.sqrt (N : ℝ) := (one_mul _).symm
        _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hpart1 : |(Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
        (hermiteKernel N (coord p.1) (coord p.2) -
          Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
            (Real.pi * (coord p.1 - coord p.2)))| ≤
        (Co / η + Co / ρ) / Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_inv, abs_of_pos hα_pos]
      have hx_abs : |coord p.1 - coord p.2| = |p.1 - p.2| / (Real.sqrt (2 * (N : ℝ)) * ρ) := by
        rw [hx_diff, abs_div, abs_of_pos hα_pos]
      have hterm_a : (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
          (1 / ((N : ℝ) * |coord p.1 - coord p.2|)) ≤ 1 / (η * Real.sqrt (N : ℝ)) := by
        rw [hx_abs]
        have hsimp : (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
            (1 / ((N : ℝ) * (|p.1 - p.2| / (Real.sqrt (2 * (N : ℝ)) * ρ)))) =
            1 / ((N : ℝ) * |p.1 - p.2|) := by
          field_simp [hα_pos.ne', hNpos.ne', abs_ne_zero.mpr (sub_ne_zero.mpr hne)]
        rw [hsimp]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        linarith [mul_le_mul hsqN_le_N hnear hη_pos.le hNpos.le]
      have hterm_b : (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * (1 / Real.sqrt (N : ℝ)) ≤
          1 / (ρ * Real.sqrt (N : ℝ)) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have h1 : 1 ≤ Real.sqrt (2 * (N : ℝ)) := Real.one_le_sqrt.mpr (by linarith)
        calc _ ≤ (1 * ρ)⁻¹ * (1 / Real.sqrt (N : ℝ)) := by gcongr
          _ = 1 / (ρ * Real.sqrt (N : ℝ)) := by ring
      calc _ ≤ (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ *
              (Co * (1 / ((N : ℝ) * |coord p.1 - coord p.2|) + 1 / Real.sqrt (N : ℝ))) := by gcongr
        _ = Co * ((Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * (1 / ((N : ℝ) * |coord p.1 - coord p.2|)) +
              (Real.sqrt (2 * (N : ℝ)) * ρ)⁻¹ * (1 / Real.sqrt (N : ℝ))) := by ring
        _ ≤ Co * (1 / (η * Real.sqrt (N : ℝ)) + 1 / (ρ * Real.sqrt (N : ℝ))) := by gcongr
        _ = (Co / η + Co / ρ) / Real.sqrt (N : ℝ) := by ring
    have hpart2 : |(Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) -
        Real.sin (Real.pi * (p.1 - p.2))) / (Real.pi * (p.1 - p.2))| ≤
        ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / Real.sqrt (N : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
      have hsin_lip := Real.abs_sin_sub_sin_le
        (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) (Real.pi * (p.1 - p.2))
      calc _ ≤ ((12 * B_angle ^ 2 + B_angle) / (N : ℝ)) / (Real.pi * η) :=
            div_le_div₀ (by positivity) (hsin_lip.trans hphase_gap) (by positivity)
              (mul_le_mul_of_nonneg_left hnear Real.pi_pos.le)
        _ = ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / (N : ℝ) := by ring
        _ ≤ ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hNpos) hsqN_le_N
    have hN_off : (C_off_tot / (ε / 2)) ^ 2 < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hNgt
    have hsq_off : C_off_tot / (ε / 2) < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C_off_tot / (ε / 2))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_off
    have hlt_eps : C_off_tot / Real.sqrt (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hNpos)]
      linarith [(div_lt_iff₀ (by positivity)).mp hsq_off]
    calc _ ≤ (Co / η + Co / ρ) / Real.sqrt (N : ℝ) +
              ((12 * B_angle ^ 2 + B_angle) / (Real.pi * η)) / Real.sqrt (N : ℝ) :=
            htri.trans (add_le_add hpart1 hpart2)
      _ = C_off_tot / Real.sqrt (N : ℝ) := by simp only [C_off_tot]; ring
      _ < ε / 2 := hlt_eps
      _ < ε := by linarith

/-- **Locally uniform GUE bulk sine-kernel convergence**: for every bulk energy `u ∈ (-2, 2)` and
every compact subset `K ⊆ ℝ × ℝ`, the bulk-rescaled GUE Hermite correlation kernel
`rescaledGueBulkKernel (n + 1) u` converges uniformly on `K` to Dyson's `sineKernel`. -/
theorem tendstoUniformlyOn_rescaledGueBulkKernel_sineKernel {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ rescaledGueBulkKernel (n + 1) u p.1 p.2)
      (Function.uncurry sineKernel) atTop K := by
  obtain ⟨R, hR_pos, hK_sub⟩ : ∃ R > 0, K ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall ((0 : ℝ), (0 : ℝ))
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun p hp ↦ ?_⟩
    have hball : dist p ((0 : ℝ), (0 : ℝ)) ≤ C := hC hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_le_iff] at hball
    have hC_le : C ≤ max C 1 := le_max_left _ _
    exact ⟨abs_le.mp (hball.1.trans hC_le), abs_le.mp (hball.2.trans hC_le)⟩
  exact (tendstoUniformlyOn_rescaledGueBulkKernel_Icc hu hR_pos).mono hK_sub

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M)
    (hfg : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * M ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hdecomp : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
        (f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) := by ring
    rw [hdecomp]
    have hprod_f : |∏ i ∈ t, f i| ≤ M ^ t.card := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ _i ∈ t, M := by
            gcongr with i hi
            exact hf i (Finset.mem_insert_of_mem hi)
        _ = M ^ t.card := by rw [Finset.prod_const]
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have hfa_diff : |f a - g a| ≤ δ := hfg a (Finset.mem_insert_self a t)
    have hga : |g a| ≤ M := hg a (Finset.mem_insert_self a t)
    have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hfa_diff
    have hterm1 : |(f a - g a) * ∏ i ∈ t, f i| ≤ M ^ t.card * δ := by
      rw [abs_mul]
      calc _ ≤ δ * M ^ t.card := mul_le_mul hfa_diff hprod_f (abs_nonneg _) hδ_nn
        _ = M ^ t.card * δ := mul_comm _ _
    have hterm2 : |g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)| ≤ (t.card : ℝ) * M ^ t.card * δ := by
      rw [abs_mul]
      rcases Nat.eq_zero_or_pos t.card with h0 | hpos
      · rw [Finset.card_eq_zero.mp h0]; simp
      · calc _ ≤ M * ((t.card : ℝ) * M ^ (t.card - 1) * δ) :=
              mul_le_mul hga hih (abs_nonneg _) hM
          _ = (t.card : ℝ) * (M * M ^ (t.card - 1)) * δ := by ring
          _ = (t.card : ℝ) * M ^ t.card * δ := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc _ ≤ |(f a - g a) * ∏ i ∈ t, f i| + |g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)| := abs_add_le _ _
      _ ≤ M ^ t.card * δ + (t.card : ℝ) * M ^ t.card * δ := add_le_add hterm1 hterm2
      _ = ((t.card : ℝ) + 1) * M ^ t.card * δ := by ring

/-- **Locally uniform convergence of bulk GUE `k`-point determinantal correlation functions**: for
every `u ∈ (-2, 2)`, every `k : ℕ`, and every compact subset `K ⊆ Fin k → ℝ`, the `k × k`
determinantal correlation functions `det (K_{n+1, u}^{\mathrm{bulk}}(x_i, x_j))_{i, j}` converge
uniformly on `K` to `sineKernelCorrelation k`. -/
theorem tendstoUniformlyOn_gueBulkDetCorrelation_sineKernel {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    (k : ℕ) {K : Set (Fin k → ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : Fin k → ℝ) ↦ (gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x).det)
      (sineKernelCorrelation k) atTop K := by
  have hK_pair : IsCompact (⋃ i : Fin k, ⋃ j : Fin k, (fun x : Fin k → ℝ ↦ (x i, x j)) '' K) :=
    isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
      hK.image ((continuous_apply i).prodMk (continuous_apply j))
  have hker_unif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_rescaledGueBulkKernel_sineKernel hu hK_pair)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set Ldet : ℝ := ((k.factorial : ℕ) : ℝ) * ((k : ℝ) * (2 : ℝ) ^ (k - 1)) + 1
  have hLdet_pos : 0 < Ldet := by positivity
  set δ : ℝ := min 1 (ε / Ldet)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [hker_unif δ hδ_pos] with n hn x hx
  rw [Real.dist_eq, sineKernelCorrelation_def, Matrix.det_apply, Matrix.det_apply,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, sineKernelMatrix k x (σ i) i -
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin k, gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i| ≤
        (k : ℝ) * (2 : ℝ) ^ (k - 1) * δ := fun σ ↦ by
    rw [← mul_sub, abs_mul,
      show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]
    have hpair : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        |sineKernelMatrix k x (σ i) i -
          gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i| ≤ δ := fun i _ ↦ by
      have hmem : (x (σ i), x i) ∈
          ⋃ a : Fin k, ⋃ b : Fin k, (fun y : Fin k → ℝ ↦ (y a, y b)) '' K :=
        Set.mem_iUnion.mpr ⟨σ i, Set.mem_iUnion.mpr ⟨i, ⟨x, hx, rfl⟩⟩⟩
      simpa only [Real.dist_eq, Function.uncurry, sineKernelMatrix_apply,
        gramKernelMatrix_apply] using (hn (x (σ i), x i) hmem).le
    have hbd_lim : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        |sineKernelMatrix k x (σ i) i| ≤ 2 := fun i _ ↦ by
      simp only [sineKernelMatrix_apply]
      exact (abs_sineKernel_le_one (x (σ i)) (x i)).trans (by norm_num)
    have hbd_fun : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        |gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i| ≤ 2 := fun i hi ↦ by
      have h1 := hpair i hi
      have h2 : |sineKernelMatrix k x (σ i) i| ≤ 1 := by
        simp only [sineKernelMatrix_apply]; exact abs_sineKernel_le_one _ _
      have h3 : δ ≤ 1 := min_le_left _ _
      have h4 := abs_sub_abs_le_abs_sub
        (gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i)
        (sineKernelMatrix k x (σ i) i)
      rw [abs_sub_comm] at h1
      linarith
    simpa only [Finset.card_univ, Fintype.card_fin] using
      abs_prod_sub_prod_le Finset.univ (by norm_num : (0 : ℝ) ≤ 2) hbd_lim hbd_fun hpair
  have hsum_eq :
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ • ∏ i : Fin k, sineKernelMatrix k x (σ i) i -
          Equiv.Perm.sign σ •
            ∏ i : Fin k, gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i) =
      ∑ σ : Equiv.Perm (Fin k),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, sineKernelMatrix k x (σ i) i -
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin k, gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i) :=
    Finset.sum_congr rfl fun σ _ ↦ by simp only [Units.smul_def, zsmul_eq_mul]
  rw [hsum_eq]
  calc |∑ σ : Equiv.Perm (Fin k),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, sineKernelMatrix k x (σ i) i -
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin k, gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin k),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, sineKernelMatrix k x (σ i) i -
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin k, gramKernelMatrix (rescaledGueBulkKernel (n + 1) u) x (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ((k : ℝ) * (2 : ℝ) ^ (k - 1) * δ) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = ((k.factorial : ℕ) : ℝ) * ((k : ℝ) * (2 : ℝ) ^ (k - 1)) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ < Ldet * δ := by
        refine mul_lt_mul_of_pos_right ?_ hδ_pos
        simp only [Ldet]; linarith
    _ ≤ Ldet * (ε / Ldet) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLdet_pos.le
    _ = ε := mul_div_cancel₀ ε hLdet_pos.ne'

end ProbabilityTheory

end
