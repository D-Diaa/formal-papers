/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.KernelDeriv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Intertwining and Schwartz Isomorphism for the 1D Dunkl Transform

Establishes the two algebraic-differential intertwining identities between
`MeasureTheory.dunklDiffOp` and `MeasureTheory.dunklIntegral1D`, and constructs the topological
linear isomorphism `MeasureTheory.dunklSchwartzEquiv` of `𝓢(ℝ, ℂ)` onto itself together with its
compatibility with the unitary `L²` transform `dunklTransform1D`.

## Main declarations

* `MeasureTheory.dunklIntegral1D_dunklDiffOpCLM`,
  `MeasureTheory.dunklDiffOp_dunklIntegral1D`: intertwining identities between `dunklDiffOp` and
  `dunklIntegral1D k` on `𝓢(ℝ, ℂ)`.
* `MeasureTheory.dunklSchwartzCLM`, `MeasureTheory.dunklSchwartzCLM_apply`,
  `MeasureTheory.dunklSchwartzEquiv`, `MeasureTheory.dunklSchwartzEquiv_apply`,
  `MeasureTheory.dunklSchwartzEquiv_symm_apply`, `MeasureTheory.dunklSchwartzEquiv_comp_self`,
  `MeasureTheory.toLp_dunklSchwartzEquiv`: continuous linear isomorphism of `𝓢(ℝ, ℂ)` onto itself
  and agreement with `dunklTransform1D`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Nat Real SchwartzMap

namespace MeasureTheory

/-- **First intertwining identity**: for `-1 / 2 ≤ k`, `f : 𝓢(ℝ, ℂ)`, and `ξ : ℝ`,
`dunklIntegral1D k (dunklDiffOpCLM k f) ξ = Complex.I * (ξ : ℂ) * dunklIntegral1D k f ξ`. -/
theorem dunklIntegral1D_dunklDiffOpCLM {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    dunklIntegral1D k (dunklDiffOpCLM k f) ξ =
      Complex.I * (ξ : ℂ) * dunklIntegral1D k f ξ := by
  let g : ℝ → ℂ := fun x ↦ Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) x
  have hg_cd : ContDiff ℝ 1 g := contDiff_one_dunklKernel1D_right k hk (-Complex.I * (ξ : ℂ))
  have hg₀ : ∀ x : ℝ, ‖g x‖ ≤ 1 := Complex.norm_dunklKernel1D_neg_I_mul_le_one hk ξ
  have hg₁ : ∀ x : ℝ, ‖deriv g x‖ ≤ |ξ| := fun x ↦ by
    have hre : (-Complex.I * (ξ : ℂ)).re = 0 := by simp
    have h1 := norm_iteratedDeriv_dunklKernel1D_right_le hk 1 (-Complex.I * (ξ : ℂ)) hre x
    simpa [g, iteratedDeriv_one] using h1
  have hibp := integral_dunklDiffOp_mul_of_bounded_deriv hk f hg_cd hg₀ hg₁
  have hcongr1 : ∫ x, dunklDiffOp k f x * g x ∂(dunklMeasure1D k) =
      dunklIntegral1D k (dunklDiffOpCLM k f) ξ := by
    rw [dunklIntegral1D_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [dunklDiffOpCLM_apply]
  have hcongr2 : -∫ x, f x * dunklDiffOp k g x ∂(dunklMeasure1D k) =
      Complex.I * (ξ : ℂ) * dunklIntegral1D k f ξ := by
    have hkern : ∀ x : ℝ, f x * dunklDiffOp k g x =
        (-Complex.I * (ξ : ℂ)) * (f x * Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) x) := by
      intro x
      rw [dunklDiffOp_dunklKernel1D k hk (-Complex.I * (ξ : ℂ)) x]
      ring
    simp_rw [hkern]
    rw [integral_const_mul, ← dunklIntegral1D_def]
    ring
  rw [← hcongr1, hibp, hcongr2]


/-! ### 3. Iterated Derivatives and Schwartz Seminorm Bounds for `dunklIntegral1D` -/

private lemma integral_abs_pow_mul_norm_le {k : ℝ} (hk : -1 / 2 ≤ k) (j : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : 𝓢(ℝ, ℂ),
        ∫ x, |x| ^ j * ‖f x‖ ∂(dunklMeasure1D k) ≤
          C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
  obtain ⟨⟨N, hN_int⟩⟩ := hasTemperateGrowth_dunklMeasure1D hk
  let s : Finset (ℕ × ℕ) := Finset.Iic (j + N, 0)
  let C : ℝ := 2 ^ (j + N) * ∫ x : ℝ, (1 + ‖x‖) ^ (-(N : ℝ)) ∂(dunklMeasure1D k)
  refine ⟨s, C, mul_nonneg (by positivity)
    (integral_nonneg fun x ↦ by positivity), fun f ↦ ?_⟩
  have hpow_le : ∀ x : ℝ, |x| ^ j * ‖f x‖ ≤
      (2 ^ (j + N) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) *
        (1 + ‖x‖) ^ (-(N : ℝ)) := by
    intro x
    have h1x_pos : 0 < 1 + |x| := by positivity
    have hinv_eq : (1 + |x|) ^ (N : ℝ) * (1 + |x|) ^ (-(N : ℝ)) = 1 := by
      rw [← Real.rpow_add h1x_pos, add_neg_cancel, Real.rpow_zero]
    have h1x_pow : (1 + |x|) ^ (j + N) =
        ∑ r ∈ Finset.range (j + N + 1), ((j + N).choose r : ℝ) * |x| ^ r := by
      rw [add_comm 1 |x|, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    have hsum_le : (1 + |x|) ^ (j + N) * ‖f x‖ ≤
        2 ^ (j + N) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
      rw [h1x_pow, Finset.sum_mul]
      calc ∑ r ∈ Finset.range (j + N + 1), ((j + N).choose r : ℝ) * |x| ^ r * ‖f x‖
          = ∑ r ∈ Finset.range (j + N + 1), ((j + N).choose r : ℝ) * (|x| ^ r * ‖f x‖) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
        _ ≤ ∑ r ∈ Finset.range (j + N + 1),
              ((j + N).choose r : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
            gcongr with r hr
            have hr_le : r ≤ j + N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hle : schwartzSeminormFamily ℂ ℝ ℂ (r, 0) ≤
                s.sup (schwartzSeminormFamily ℂ ℝ ℂ) :=
              Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
                (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hr_le, le_rfl⟩))
            exact (show |x| ^ r * ‖f x‖ ≤ schwartzSeminormFamily ℂ ℝ ℂ (r, 0) f by
              simpa using f.le_seminorm' ℂ r 0 x).trans (Seminorm.le_def.mp hle f)
        _ = (∑ r ∈ Finset.range (j + N + 1), ((j + N).choose r : ℝ)) *
              (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := (Finset.sum_mul _ _ _).symm
        _ = 2 ^ (j + N) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
            have hbin : ∑ r ∈ Finset.range (j + N + 1), ((j + N).choose r : ℝ) =
                (1 + 1 : ℝ) ^ (j + N) := by
              rw [add_pow]
              simp
            rw [hbin, one_add_one_eq_two]
    calc |x| ^ j * ‖f x‖
        = |x| ^ j * ‖f x‖ * ((1 + |x|) ^ (N : ℝ) * (1 + |x|) ^ (-(N : ℝ))) := by
          rw [hinv_eq, mul_one]
      _ = (|x| ^ j * (1 + |x|) ^ (N : ℝ) * ‖f x‖) * (1 + |x|) ^ (-(N : ℝ)) := by ring
      _ ≤ ((1 + |x|) ^ (j + N) * ‖f x‖) * (1 + |x|) ^ (-(N : ℝ)) := by
          gcongr
          rw [pow_add, Real.rpow_natCast]
          gcongr
          linarith [abs_nonneg x]
      _ ≤ (2 ^ (j + N) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) *
            (1 + ‖x‖) ^ (-(N : ℝ)) := by
          rw [Real.norm_eq_abs]
          gcongr
  have hint_lhs : Integrable (fun x : ℝ ↦ |x| ^ j * ‖f x‖) (dunklMeasure1D k) := by
    refine (hN_int.const_mul (2 ^ (j + N) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f)).mono'
      ((continuous_abs.pow j).aestronglyMeasurable.mul f.continuous.norm.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) j) (norm_nonneg (f x)))]
    exact hpow_le x
  calc ∫ x, |x| ^ j * ‖f x‖ ∂(dunklMeasure1D k)
      ≤ ∫ x, (2 ^ (j + N) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) *
          (1 + ‖x‖) ^ (-(N : ℝ)) ∂(dunklMeasure1D k) :=
        integral_mono hint_lhs
          (hN_int.const_mul (2 ^ (j + N) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f)) hpow_le
    _ = C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
        rw [integral_const_mul]
        dsimp only [C]
        ring

private lemma integrable_abs_pow_mul_norm {k : ℝ} (hk : -1 / 2 ≤ k) (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ |x| ^ j * ‖f x‖) (dunklMeasure1D k) := by
  let _ : (dunklMeasure1D k).HasTemperateGrowth := hasTemperateGrowth_dunklMeasure1D hk
  have hfun : (fun x : ℝ ↦ |x| ^ j * ‖f x‖) = fun x : ℝ ↦ ‖x‖ ^ j * ‖f x‖ := by
    ext x; rw [Real.norm_eq_abs]
  rw [hfun]
  exact f.integrable_pow_mul (dunklMeasure1D k) j


private lemma dunklIntegral1D_contDiff_and_iteratedDeriv {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ContDiff ℝ (n : ℕ∞) (dunklIntegral1D k f) ∧
      ∀ ξ : ℝ, iteratedDeriv n (dunklIntegral1D k f) ξ =
        ∫ x, f x * iteratedDeriv n (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ
          ∂(dunklMeasure1D k) := by
  let K : ℕ → ℝ → ℝ → ℂ := fun m ξ x ↦
    iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ
  let G : ℕ → ℝ → ℂ := fun m ξ ↦ ∫ x, f x * K m ξ x ∂(dunklMeasure1D k)
  have hK_cd : ∀ m : ℕ, ∀ x : ℝ, ContDiff ℝ 1 (fun ξ : ℝ ↦ K m ξ x) :=
    fun m x ↦ contDiff_iteratedDeriv_dunklKernel1D hk m x
  have hG_deriv : ∀ m : ℕ, ∀ ξ : ℝ, HasDerivAt (G m) (G (m + 1) ξ) ξ := by
    intro m ξ
    let F : ℝ → ℝ → ℂ := fun y x ↦ f x * K m y x
    let F' : ℝ → ℝ → ℂ := fun y x ↦ f x * K (m + 1) y x
    let bound : ℝ → ℝ := fun x ↦ |x| ^ (m + 1) * ‖f x‖
    have hF_meas : ∀ᶠ y in 𝓝 ξ, AEStronglyMeasurable (F y) (dunklMeasure1D k) :=
      Eventually.of_forall fun y ↦
        f.continuous.aestronglyMeasurable.mul
          (continuous_iteratedDeriv_dunklKernel1D hk m y).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' ξ) (dunklMeasure1D k) :=
      f.continuous.aestronglyMeasurable.mul
        (continuous_iteratedDeriv_dunklKernel1D hk (m + 1) ξ).aestronglyMeasurable
    have h_bound : ∀ᵐ x ∂(dunklMeasure1D k), ∀ y ∈ (Set.univ : Set ℝ), ‖F' y x‖ ≤ bound x := by
      refine ae_of_all _ fun x y _ ↦ ?_
      dsimp only [F', bound, K]
      rw [norm_mul, mul_comm (|x| ^ (m + 1))]
      exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_dunklKernel1D_le hk (m + 1) y x)
        (norm_nonneg (f x))
    have hF_int : Integrable (F ξ) (dunklMeasure1D k) := by
      refine (integrable_abs_pow_mul_norm hk m f).mono'
        (f.continuous.aestronglyMeasurable.mul
          (continuous_iteratedDeriv_dunklKernel1D hk m ξ).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [F, K]
      rw [norm_mul, mul_comm (|x| ^ m)]
      exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_dunklKernel1D_le hk m ξ x)
        (norm_nonneg (f x))
    have h_diff : ∀ᵐ x ∂(dunklMeasure1D k), ∀ y ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun u ↦ F u x) (F' y x) y := by
      refine ae_of_all _ fun x y _ ↦ ?_
      have hd : HasDerivAt (fun u : ℝ ↦ K m u x) (K (m + 1) y x) y := by
        dsimp only [K]
        rw [iteratedDeriv_succ]
        exact ((hK_cd m x).differentiable one_ne_zero y).hasDerivAt
      simpa [F, F'] using hd.const_mul (f x)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem hF_meas hF_int hF'_meas
      h_bound (integrable_abs_pow_mul_norm hk (m + 1) f) h_diff).2
  have h_aux : ∀ n m : ℕ,
      ContDiff ℝ (n : ℕ∞) (G m) ∧ ∀ ξ : ℝ, iteratedDeriv n (G m) ξ = G (m + n) ξ := by
    intro n
    induction n with
    | zero =>
      intro m
      refine ⟨contDiff_zero.mpr ?_, fun ξ ↦ by simp⟩
      exact continuous_iff_continuousAt.mpr fun ξ ↦ (hG_deriv m ξ).continuousAt
    | succ n ih =>
      intro m
      obtain ⟨hcd, heq⟩ := ih (m + 1)
      have hderiv_fn : deriv (G m) = G (m + 1) := funext fun ξ ↦ (hG_deriv m ξ).deriv
      have hdiff_fn : Differentiable ℝ (G m) := fun ξ ↦ (hG_deriv m ξ).differentiableAt
      refine ⟨contDiff_succ_iff_deriv.mpr
        ⟨hdiff_fn, fun h ↦ absurd h (WithTop.natCast_ne_top n), by rwa [hderiv_fn]⟩, fun ξ ↦ ?_⟩
      rw [iteratedDeriv_succ', hderiv_fn, heq ξ, add_assoc, add_comm 1 n]
  obtain ⟨hcd, heq⟩ := h_aux n 0
  have hG0 : G 0 = dunklIntegral1D k f := by
    ext ξ
    dsimp only [G, K]
    simp only [iteratedDeriv_zero, dunklIntegral1D_def]
  rw [← hG0]
  exact ⟨hcd, fun ξ ↦ by simpa only [zero_add] using heq ξ⟩

private lemma norm_iteratedDeriv_dunklIntegral1D_le {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : 𝓢(ℝ, ℂ)) (n : ℕ) (ξ : ℝ) :
    ‖iteratedDeriv n (dunklIntegral1D k f) ξ‖ ≤
      ∫ x, |x| ^ n * ‖f x‖ ∂(dunklMeasure1D k) := by
  rw [(dunklIntegral1D_contDiff_and_iteratedDeriv hk f n).2 ξ]
  have hint_lhs : Integrable
      (fun x : ℝ ↦ f x * iteratedDeriv n (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ)
      (dunklMeasure1D k) := by
    refine (integrable_abs_pow_mul_norm hk n f).mono'
      (f.continuous.aestronglyMeasurable.mul
        (continuous_iteratedDeriv_dunklKernel1D hk n ξ).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, mul_comm (|x| ^ n)]
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_dunklKernel1D_le hk n ξ x)
      (norm_nonneg (f x))
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono hint_lhs.norm (integrable_abs_pow_mul_norm hk n f) fun x ↦ ?_)
  rw [norm_mul, mul_comm (|x| ^ n)]
  exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_dunklKernel1D_le hk n ξ x)
    (norm_nonneg (f x))

/-- **Second intertwining identity**: for `-1 / 2 ≤ k`, `f : 𝓢(ℝ, ℂ)`, and `ξ : ℝ`,
`dunklDiffOp k (dunklIntegral1D k f) ξ =
  -Complex.I * dunklIntegral1D k (fun x : ℝ ↦ (x : ℂ) * f x) ξ`. -/
theorem dunklDiffOp_dunklIntegral1D {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    dunklDiffOp k (dunklIntegral1D k f) ξ =
      -Complex.I * dunklIntegral1D k (fun x : ℝ ↦ (x : ℂ) * f x) ξ := by
  have hderiv : ∀ y : ℝ, deriv (dunklIntegral1D k f) y =
      ∫ x, f x * deriv (fun u : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) u) y
        ∂(dunklMeasure1D k) := by
    intro y
    have h1 := (dunklIntegral1D_contDiff_and_iteratedDeriv hk f 1).2 y
    simp_rw [iteratedDeriv_one] at h1
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact congr_arg (fun g ↦ f x * deriv g y) (funext fun u ↦ dunklKernel1D_neg_I_mul_symm k u x)
  have hkern_eig : ∀ x y : ℝ,
      f x * dunklDiffOp k (fun u : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) u) y =
        -Complex.I * (((x : ℂ) * f x) *
          Complex.dunklKernel1D k (-Complex.I * (y : ℂ)) (x : ℂ)) := by
    intro x y
    rw [dunklDiffOp_dunklKernel1D k hk (-Complex.I * (x : ℂ)) y, dunklKernel1D_neg_I_mul_symm k y x]
    ring
  by_cases hξ : ξ = 0
  · subst hξ
    rw [dunklDiffOp_zero, hderiv 0, ← integral_const_mul]
    have hcongr : (fun x : ℝ ↦ (2 * (k + 1) : ℂ) *
        (f x * deriv (fun u : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) u) 0)) =
        fun x : ℝ ↦ -Complex.I *
          (((x : ℂ) * f x) * Complex.dunklKernel1D k (-Complex.I * ((0 : ℝ) : ℂ)) (x : ℂ)) := by
      ext x
      rw [← hkern_eig x 0, dunklDiffOp_zero]
      ring
    rw [hcongr, integral_const_mul, dunklIntegral1D_def]
  · rw [dunklDiffOp_of_ne_zero k _ hξ, hderiv ξ]
    have hint1 : Integrable
        (fun x : ℝ ↦ f x * Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) x)
        (dunklMeasure1D k) := by
      refine (f.integrable_dunklMeasure1D hk).norm.mono'
        (f.continuous.aestronglyMeasurable.mul
          ((Complex.continuous_dunklKernel1D_right k (-Complex.I * (ξ : ℂ))).comp
            Complex.continuous_ofReal).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk ξ x)
    have hint2 : Integrable
        (fun x : ℝ ↦ f x * Complex.dunklKernel1D k (-Complex.I * ((-ξ : ℝ) : ℂ)) x)
        (dunklMeasure1D k) := by
      refine (f.integrable_dunklMeasure1D hk).norm.mono'
        (f.continuous.aestronglyMeasurable.mul
          ((Complex.continuous_dunklKernel1D_right k (-Complex.I * ((-ξ : ℝ) : ℂ))).comp
            Complex.continuous_ofReal).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk (-ξ) x)
    have hint_deriv : Integrable
        (fun x : ℝ ↦ f x * deriv (fun u : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) u) ξ)
        (dunklMeasure1D k) := by
      have hsymm : (fun x : ℝ ↦
          f x * deriv (fun u : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) u) ξ) =
          fun x : ℝ ↦ f x *
            iteratedDeriv 1 (fun u : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * u) x) ξ := by
        ext x
        rw [iteratedDeriv_one]
        congr 2
        ext u
        exact (dunklKernel1D_neg_I_mul_symm k u x).symm
      rw [hsymm]
      refine (integrable_abs_pow_mul_norm hk 1 f).mono'
        (f.continuous.aestronglyMeasurable.mul
          (continuous_iteratedDeriv_dunklKernel1D hk 1 ξ).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, pow_one, mul_comm |x|]
      exact mul_le_mul_of_nonneg_left
        (by simpa using norm_iteratedDeriv_dunklKernel1D_le hk 1 ξ x) (norm_nonneg (f x))
    have hsub_int : (dunklIntegral1D k f ξ - dunklIntegral1D k f (-ξ)) / (ξ : ℂ) =
        ∫ x, f x * ((Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (ξ : ℂ) -
          Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) ((-ξ : ℝ) : ℂ)) / (ξ : ℂ))
          ∂(dunklMeasure1D k) := by
      rw [dunklIntegral1D_def, dunklIntegral1D_def, ← integral_sub hint1 hint2, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [dunklKernel1D_neg_I_mul_symm k ξ x, dunklKernel1D_neg_I_mul_symm k (-ξ) x]
      ring
    have hint_quot : Integrable
        (fun x : ℝ ↦ ((k + 1 / 2 : ℝ) : ℂ) * (f x *
          ((Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (ξ : ℂ) -
            Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) ((-ξ : ℝ) : ℂ)) / (ξ : ℂ))))
        (dunklMeasure1D k) := by
      have hcongr : (fun x : ℝ ↦ ((k + 1 / 2 : ℝ) : ℂ) * (f x *
          ((Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (ξ : ℂ) -
            Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) ((-ξ : ℝ) : ℂ)) / (ξ : ℂ)))) =
          fun x : ℝ ↦ (((k + 1 / 2 : ℝ) : ℂ) / (ξ : ℂ)) *
            (f x * Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) x -
             f x * Complex.dunklKernel1D k (-Complex.I * ((-ξ : ℝ) : ℂ)) x) := by
        ext x
        rw [dunklKernel1D_neg_I_mul_symm k ξ x, dunklKernel1D_neg_I_mul_symm k (-ξ) x]
        ring
      rw [hcongr]
      exact (hint1.sub hint2).const_mul _
    rw [hsub_int, ← integral_const_mul, ← integral_add hint_deriv hint_quot]
    have hcongr_sum : (fun x : ℝ ↦
        f x * deriv (fun u : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) u) ξ +
        ((k + 1 / 2 : ℝ) : ℂ) * (f x *
          ((Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (ξ : ℂ) -
            Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) ((-ξ : ℝ) : ℂ)) / (ξ : ℂ)))) =
        fun x : ℝ ↦ -Complex.I *
          (((x : ℂ) * f x) * Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) (x : ℂ)) := by
      ext x
      rw [← hkern_eig x ξ, dunklDiffOp_of_ne_zero k _ hξ]
      ring
    rw [hcongr_sum, integral_const_mul, dunklIntegral1D_def]

private lemma pow_mul_iteratedDeriv_eq_sum :
    ∀ n p : ℕ, n ≤ p →
      ∃ c : Fin (n + 1) → ℂ, ∀ {F : ℝ → ℂ}, ContDiff ℝ ∞ F → ∀ ξ : ℝ,
        (ξ : ℂ) ^ p * iteratedDeriv n F ξ =
          ∑ j : Fin (n + 1),
            c j * iteratedDeriv (j : ℕ) (fun y : ℝ ↦ (y : ℂ) ^ (p - n + (j : ℕ)) * F y) ξ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · intro p _
      refine ⟨fun _ ↦ 1, fun _ ξ ↦ ?_⟩
      simp
    · intro p hnp
      have hcoeff : ∀ i ∈ Finset.Ico 1 (n + 2),
          ∃ c_i : Fin (n + 1) → ℂ, ∀ {F : ℝ → ℂ}, ContDiff ℝ ∞ F → ∀ ξ : ℝ,
            ((n + 1).choose i : ℂ) * (Nat.descFactorial p i : ℂ) *
              (ξ : ℂ) ^ (p - i) * iteratedDeriv (n + 1 - i) F ξ =
              ∑ j : Fin (n + 1),
                c_i j * iteratedDeriv (j : ℕ)
                  (fun y : ℝ ↦ (y : ℂ) ^ (p - (n + 1) + (j : ℕ)) * F y) ξ := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp hi.2
        have hni_lt : n + 1 - i < n + 1 := by omega
        have hni_le_p : n + 1 - i ≤ p - i := by omega
        obtain ⟨d, hd⟩ := ih (n + 1 - i) hni_lt (p - i) hni_le_p
        refine ⟨fun j ↦ if hj : (j : ℕ) ≤ n + 1 - i then
            ((n + 1).choose i : ℂ) * (Nat.descFactorial p i : ℂ) *
              d ⟨j, Nat.lt_succ_of_le hj⟩ else 0, fun {F} hF ξ ↦ ?_⟩
        have hspec := hd hF ξ
        have hexp : ∀ r : ℕ, p - i - (n + 1 - i) + r = p - (n + 1) + r := fun r ↦ by omega
        simp_rw [hexp] at hspec
        rw [mul_assoc, hspec, Finset.mul_sum]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ n + 1 - i)))]
        · refine (Finset.sum_bij
            (M := ℂ)
            (s := (Finset.univ : Finset (Fin (n + 1 - i + 1))))
            (t := Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ n + 1 - i))
            (fun r _ ↦ (⟨r.1, by have := r.isLt; omega⟩ : Fin (n + 1)))
            (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp r.isLt⟩)
            (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j hj ↦
              let ⟨_, hj_le⟩ := Finset.mem_filter.mp hj
              ⟨⟨j.1, Nat.lt_succ_of_le hj_le⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun r _ ↦ by
              have hr : (r : ℕ) ≤ n + 1 - i := Nat.lt_succ_iff.mp r.isLt
              dsimp only
              simp only [hr, ↓reduceDIte]
              ring)).symm
        · intro j _ hj_not
          have hnot : ¬ (j : ℕ) ≤ n + 1 - i := by simpa using hj_not
          simp [hnot]
      choose c_i hc_i using fun i (hi : i ∈ Finset.Ico 1 (n + 2)) ↦ hcoeff i hi
      let c_sub : Fin (n + 1) → ℂ := fun j ↦ ∑ i ∈ (Finset.Ico 1 (n + 2)).attach, c_i i.1 i.2 j
      refine ⟨Fin.snoc (-c_sub) 1, fun {F} hF ξ ↦ ?_⟩
      have hleib :
          iteratedDeriv (n + 1) (fun y : ℝ ↦ (y : ℂ) ^ p * F y) ξ =
            (ξ : ℂ) ^ p * iteratedDeriv (n + 1) F ξ +
              ∑ i ∈ Finset.Ico 1 (n + 2),
                ((n + 1).choose i : ℂ) * (Nat.descFactorial p i : ℂ) *
                  (ξ : ℂ) ^ (p - i) * iteratedDeriv (n + 1 - i) F ξ := by
        have hcd1 : ContDiffAt ℝ (n + 1) (fun y : ℝ ↦ (y : ℂ) ^ p) ξ :=
          (Complex.ofRealCLM.contDiff.pow p).contDiffAt
        have hcd2 : ContDiffAt ℝ (n + 1) F ξ :=
          hF.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((n : ℕ∞) + 1) ≤ ⊤))
        change iteratedDeriv (n + 1) ((fun y : ℝ ↦ (y : ℂ) ^ p) * F) ξ = _
        rw [iteratedDeriv_mul hcd1 hcd2, Finset.sum_range_eq_add_Ico _ (by omega),
          Nat.choose_zero_right,
          Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr (M := ℂ) rfl fun i _ ↦ ?_
        have hpow_d_all : ∀ (j : ℕ) (x : ℝ), iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ p) x =
            (Nat.descFactorial p j : ℂ) * (x : ℂ) ^ (p - j) := by
          intro j
          induction j with
          | zero => intro x; simp
          | succ m ihm =>
            intro x
            have hev : iteratedDeriv m (fun y : ℝ ↦ (y : ℂ) ^ p) =
                fun y : ℝ ↦ (Nat.descFactorial p m : ℂ) * (y : ℂ) ^ (p - m) := funext ihm
            rw [iteratedDeriv_succ, hev]
            have hd : HasDerivAt (fun y : ℝ ↦ (Nat.descFactorial p m : ℂ) * (y : ℂ) ^ (p - m))
                ((Nat.descFactorial p (m + 1) : ℂ) * (x : ℂ) ^ (p - (m + 1))) x := by
              have hp : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (p - m))
                  (((p - m : ℕ) : ℂ) * (x : ℂ) ^ (p - m - 1)) x := by
                simpa using (hasDerivAt_pow (p - m) (x : ℂ)).comp_ofReal
              convert hp.const_mul (Nat.descFactorial p m : ℂ) using 1
              rw [Nat.descFactorial_succ, Nat.sub_sub]
              push_cast
              ring
            exact hd.deriv
        rw [hpow_d_all i ξ]
        ring
      have h1 : (ξ : ℂ) ^ p * iteratedDeriv (n + 1) F ξ =
          iteratedDeriv (n + 1) (fun y : ℝ ↦ (y : ℂ) ^ p * F y) ξ -
            ∑ j : Fin (n + 1), c_sub j *
              iteratedDeriv (j : ℕ) (fun y : ℝ ↦ (y : ℂ) ^ (p - (n + 1) + (j : ℕ)) * F y) ξ := by
        have hsum_swap :
            ∑ i ∈ Finset.Ico 1 (n + 2),
              ((n + 1).choose i : ℂ) * (Nat.descFactorial p i : ℂ) *
                (ξ : ℂ) ^ (p - i) * iteratedDeriv (n + 1 - i) F ξ =
            ∑ j : Fin (n + 1), c_sub j *
              iteratedDeriv (j : ℕ) (fun y : ℝ ↦ (y : ℂ) ^ (p - (n + 1) + (j : ℕ)) * F y) ξ := by
          rw [← Finset.sum_attach (Finset.Ico 1 (n + 2))]
          simp_rw [fun i : {x // x ∈ Finset.Ico 1 (n + 2)} ↦ hc_i i.1 i.2 hF ξ]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [c_sub]
          rw [Finset.sum_mul]
        linear_combination -hleib - hsum_swap
      rw [h1]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last, one_mul,
        Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [Nat.sub_add_cancel hnp]
      ring

private noncomputable def dunklDiffOpPowCLM (k : ℝ) : ℕ → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)
  | 0 => ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)
  | r + 1 => (dunklDiffOpCLM k).comp (dunklDiffOpPowCLM k r)

private lemma pow_mul_dunklIntegral1D {k : ℝ} (hk : -1 / 2 ≤ k) (r : ℕ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (ξ : ℂ) ^ r * dunklIntegral1D k f ξ =
      (-Complex.I) ^ r * dunklIntegral1D k (dunklDiffOpPowCLM k r f) ξ := by
  induction r generalizing f with
  | zero => simp [dunklDiffOpPowCLM]
  | succ r ih =>
    have hI : -Complex.I * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc (ξ : ℂ) ^ (r + 1) * dunklIntegral1D k f ξ
        = (ξ : ℂ) * ((ξ : ℂ) ^ r * dunklIntegral1D k f ξ) := by rw [pow_succ' (ξ : ℂ) r]; ring
      _ = (ξ : ℂ) * ((-Complex.I) ^ r * dunklIntegral1D k (dunklDiffOpPowCLM k r f) ξ) := by
          rw [ih f]
      _ = (-Complex.I) ^ (r + 1) * (Complex.I * (ξ : ℂ) *
            dunklIntegral1D k (dunklDiffOpPowCLM k r f) ξ) := by
          rw [pow_succ (-Complex.I) r]
          linear_combination -((-Complex.I) ^ r * (ξ : ℂ) *
            dunklIntegral1D k (dunklDiffOpPowCLM k r f) ξ) * hI
      _ = (-Complex.I) ^ (r + 1) * dunklIntegral1D k (dunklDiffOpPowCLM k (r + 1) f) ξ := by
          dsimp only [dunklDiffOpPowCLM]
          rw [ContinuousLinearMap.comp_apply,
            dunklIntegral1D_dunklDiffOpCLM hk (dunklDiffOpPowCLM k r f) ξ]

private lemma dunklIntegral1D_seminorm_bound {k : ℝ} (hk : -1 / 2 ≤ k) (m n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓢(ℝ, ℂ)) (ξ : ℝ),
        ‖ξ‖ ^ m * ‖iteratedDeriv n (dunklIntegral1D k f) ξ‖ ≤
          C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
  have hjr_bound : ∀ j r : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : 𝓢(ℝ, ℂ),
        ∫ x, |x| ^ j * ‖dunklDiffOpPowCLM k r f x‖ ∂(dunklMeasure1D k) ≤
          C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
    intro j r
    obtain ⟨s₁, C₁, hC₁_nn, hbd₁⟩ := integral_abs_pow_mul_norm_le hk j
    let q : Seminorm ℂ 𝓢(ℝ, ℂ) :=
      (s₁.sup (schwartzSeminormFamily ℂ ℝ ℂ)).comp (dunklDiffOpPowCLM k r).toLinearMap
    have hq_cont : Continuous q :=
      ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_finsetSup_seminorm s₁).comp
        (dunklDiffOpPowCLM k r).continuous
    obtain ⟨s₂, C₂, _, hbd₂⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q hq_cont
    refine ⟨s₂, C₁ * C₂, mul_nonneg hC₁_nn C₂.coe_nonneg, fun f ↦ ?_⟩
    calc ∫ x, |x| ^ j * ‖dunklDiffOpPowCLM k r f x‖ ∂(dunklMeasure1D k)
        ≤ C₁ * (s₁.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (dunklDiffOpPowCLM k r f) :=
          hbd₁ (dunklDiffOpPowCLM k r f)
      _ = C₁ * q f := rfl
      _ ≤ C₁ * ((C₂ : ℝ) * (s₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) :=
          mul_le_mul_of_nonneg_left (hbd₂ f) hC₁_nn
      _ = (C₁ * C₂) * (s₂.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by ring
  obtain ⟨s₀, C₀, hC₀_nn, hbd₀⟩ := hjr_bound n 0
  obtain ⟨c, hc⟩ := pow_mul_iteratedDeriv_eq_sum n (m + n) (Nat.le_add_left n m)
  choose s_term C_term hC_term_nn hbd_term using fun j : Fin (n + 1) ↦
    hjr_bound (j : ℕ) (m + (j : ℕ))
  let s : Finset (ℕ × ℕ) := s₀ ∪ Finset.univ.biUnion s_term
  let C : ℝ := C₀ + ∑ j : Fin (n + 1), ‖c j‖ * C_term j
  have hS_mono : ∀ {s' : Finset (ℕ × ℕ)} (hs' : s' ⊆ s) (f : 𝓢(ℝ, ℂ)),
      (s'.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f ≤ (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f :=
    fun hs' f ↦ Seminorm.le_def.mp (Finset.sup_mono hs') f
  refine ⟨s, C, add_nonneg hC₀_nn
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hC_term_nn j)),
    fun f ξ ↦ ?_⟩
  by_cases hξ1 : ‖ξ‖ ≤ 1
  · have hle : ‖iteratedDeriv n (dunklIntegral1D k f) ξ‖ ≤
        C₀ * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
      calc ‖iteratedDeriv n (dunklIntegral1D k f) ξ‖
          ≤ ∫ x, |x| ^ n * ‖f x‖ ∂(dunklMeasure1D k) :=
            norm_iteratedDeriv_dunklIntegral1D_le hk f n ξ
        _ = ∫ x, |x| ^ n * ‖dunklDiffOpPowCLM k 0 f x‖ ∂(dunklMeasure1D k) := by
            simp [dunklDiffOpPowCLM]
        _ ≤ C₀ * (s₀.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := hbd₀ f
        _ ≤ C₀ * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
            gcongr; exact hS_mono Finset.subset_union_left f
    calc ‖ξ‖ ^ m * ‖iteratedDeriv n (dunklIntegral1D k f) ξ‖
        ≤ 1 * (C₀ * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg ξ) hξ1) hle (norm_nonneg _) zero_le_one
      _ = C₀ * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := one_mul _
      _ ≤ C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hC_term_nn j)))
            (apply_nonneg _ _)
  · push Not at hξ1
    have hF_smooth : ContDiff ℝ ∞ (dunklIntegral1D k f) :=
      contDiff_infty.2 fun q ↦ (dunklIntegral1D_contDiff_and_iteratedDeriv hk f q).1
    have hpow_le : ‖ξ‖ ^ m ≤ ‖(ξ : ℂ) ^ (m + n)‖ := by
      rw [norm_pow, Complex.norm_real]
      exact pow_le_pow_right₀ hξ1.le (Nat.le_add_right m n)
    have hterm_le : ∀ j : Fin (n + 1),
        ‖c j * iteratedDeriv (j : ℕ)
          (fun y : ℝ ↦ (y : ℂ) ^ (m + n - n + (j : ℕ)) * dunklIntegral1D k f y) ξ‖ ≤
          (‖c j‖ * C_term j) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by
      intro j
      have hexp : m + n - n + (j : ℕ) = m + (j : ℕ) := by omega
      have hfn : (fun y : ℝ ↦
          (y : ℂ) ^ (m + n - n + (j : ℕ)) * dunklIntegral1D k f y) =
          fun y : ℝ ↦ (-Complex.I) ^ (m + (j : ℕ)) *
            dunklIntegral1D k (dunklDiffOpPowCLM k (m + (j : ℕ)) f) y := by
        ext y
        rw [hexp]
        exact pow_mul_dunklIntegral1D hk (m + (j : ℕ)) f y
      rw [hfn, iteratedDeriv_const_mul_field, norm_mul, norm_mul, norm_pow, norm_neg,
        Complex.norm_I, one_pow, one_mul]
      calc ‖c j‖ * ‖iteratedDeriv (j : ℕ)
            (dunklIntegral1D k (dunklDiffOpPowCLM k (m + (j : ℕ)) f)) ξ‖
          ≤ ‖c j‖ * ∫ x, |x| ^ (j : ℕ) * ‖dunklDiffOpPowCLM k (m + (j : ℕ)) f x‖
              ∂(dunklMeasure1D k) := by
            gcongr
            exact norm_iteratedDeriv_dunklIntegral1D_le hk (dunklDiffOpPowCLM k (m + (j : ℕ)) f)
              j ξ
        _ ≤ ‖c j‖ * (C_term j * (s_term j).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
            gcongr
            exact hbd_term j f
        _ ≤ ‖c j‖ * (C_term j * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (hS_mono ((Finset.subset_biUnion_of_mem s_term (Finset.mem_univ j)).trans
                  Finset.subset_union_right) f)
                (hC_term_nn j))
              (norm_nonneg _)
        _ = (‖c j‖ * C_term j) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f := by ring
    calc ‖ξ‖ ^ m * ‖iteratedDeriv n (dunklIntegral1D k f) ξ‖
        ≤ ‖(ξ : ℂ) ^ (m + n)‖ * ‖iteratedDeriv n (dunklIntegral1D k f) ξ‖ := by gcongr
      _ = ‖(ξ : ℂ) ^ (m + n) * iteratedDeriv n (dunklIntegral1D k f) ξ‖ := (norm_mul _ _).symm
      _ = ‖∑ j : Fin (n + 1), c j * iteratedDeriv (j : ℕ)
            (fun y : ℝ ↦ (y : ℂ) ^ (m + n - n + (j : ℕ)) * dunklIntegral1D k f y) ξ‖ := by
          rw [hc hF_smooth ξ]
      _ ≤ ∑ j : Fin (n + 1), ‖c j * iteratedDeriv (j : ℕ)
            (fun y : ℝ ↦ (y : ℂ) ^ (m + n - n + (j : ℕ)) * dunklIntegral1D k f y) ξ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin (n + 1), (‖c j‖ * C_term j) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (∑ j : Fin (n + 1), ‖c j‖ * C_term j) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) f :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀_nn) (apply_nonneg _ _)

/-- Continuous linear endomorphism of `𝓢(ℝ, ℂ)` induced by the 1D Dunkl transform
for `-1 / 2 ≤ k`. -/
def dunklSchwartzCLM (k : ℝ) (hk : -1 / 2 ≤ k) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.mkCLM (fun f : 𝓢(ℝ, ℂ) ↦ dunklIntegral1D k f)
    (fun f g ξ ↦ by
      simp only [dunklIntegral1D_def, add_apply, add_mul]
      have hint_term : ∀ h : 𝓢(ℝ, ℂ), Integrable
          (fun x : ℝ ↦ h x * Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) x)
          (dunklMeasure1D k) := fun h ↦
        (h.integrable_dunklMeasure1D hk).norm.mono'
          (h.continuous.aestronglyMeasurable.mul
            ((Complex.continuous_dunklKernel1D_right k (-Complex.I * (ξ : ℂ))).comp
              Complex.continuous_ofReal).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk ξ x))
      exact integral_add (hint_term f) (hint_term g))
    (fun a f ξ ↦ by
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [dunklIntegral1D_def, dunklIntegral1D_def, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_apply, smul_eq_mul, mul_assoc])
    (fun f ↦ contDiff_infty.2 fun n ↦ (dunklIntegral1D_contDiff_and_iteratedDeriv hk f n).1)
    (fun ⟨m, n⟩ ↦ by
      obtain ⟨s, C, hC, hbd⟩ := dunklIntegral1D_seminorm_bound hk m n
      refine ⟨s, C, hC, fun f ξ ↦ ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hbd f ξ)

/-- Pointwise evaluation of `dunklSchwartzCLM`. -/
@[simp]
theorem dunklSchwartzCLM_apply {k : ℝ} (hk : -1 / 2 ≤ k) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    dunklSchwartzCLM k hk f ξ = dunklIntegral1D k f ξ := by
  unfold dunklSchwartzCLM
  rfl

/-! ### 4. Topological Isomorphism on `𝓢(ℝ, ℂ)` and `L²` Compatibility -/

private noncomputable def dunklSchwartzInvCLM (k : ℝ) (hk : -1 / 2 ≤ k) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv).comp (dunklSchwartzCLM k hk)

private lemma dunklSchwartzInvCLM_apply {k : ℝ} (hk : -1 / 2 ≤ k) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dunklSchwartzInvCLM k hk g x = dunklIntegral1D k g (-x) := by
  simp [dunklSchwartzInvCLM, dunklSchwartzCLM_apply]

private lemma dunklSchwartzInvCLM_comp_dunklSchwartzCLM {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : 𝓢(ℝ, ℂ)) : dunklSchwartzInvCLM k hk (dunklSchwartzCLM k hk f) = f := by
  ext x
  rw [dunklSchwartzInvCLM_apply, dunklIntegral1D_def]
  have hF_int : Integrable (dunklIntegral1D k f) (dunklMeasure1D k) :=
    ((dunklSchwartzCLM k hk f).integrable_dunklMeasure1D hk).congr
      (ae_of_all _ (dunklSchwartzCLM_apply hk f))
  have hinv := PaperLib.MeasureTheory.dunklIntegral1D_inv_of_integrable hk f.continuous
    (f.integrable_dunklMeasure1D hk) (f.memLp_dunklMeasure1D hk 2) hF_int x
  rw [hinv]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have harg : -Complex.I * ((-x : ℝ) : ℂ) = Complex.I * (x : ℂ) := by push_cast; ring
  rw [dunklSchwartzCLM_apply, harg]

private lemma dunklSchwartzCLM_comp_dunklSchwartzInvCLM {k : ℝ} (hk : -1 / 2 ≤ k)
    (g : 𝓢(ℝ, ℂ)) : dunklSchwartzCLM k hk (dunklSchwartzInvCLM k hk g) = g := by
  ext x
  rw [dunklSchwartzCLM_apply, dunklIntegral1D_def]
  rw [← integral_dunklMeasure1D_neg k
    (fun ξ ↦ dunklSchwartzInvCLM k hk g ξ * Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) ξ)]
  have hcongr : (fun ξ : ℝ ↦
      dunklSchwartzInvCLM k hk g (-ξ) *
        Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) ((-ξ : ℝ) : ℂ)) =
      fun ξ : ℝ ↦
        dunklIntegral1D k g ξ * Complex.dunklKernel1D k (Complex.I * (x : ℂ)) (ξ : ℂ) := by
    ext ξ
    rw [dunklSchwartzInvCLM_apply, neg_neg, Complex.ofReal_neg, ← Complex.dunklKernel1D_neg,
      show -(-Complex.I * (x : ℂ)) = Complex.I * (x : ℂ) by ring]
  rw [hcongr]
  have hG_int : Integrable (dunklIntegral1D k g) (dunklMeasure1D k) :=
    ((dunklSchwartzCLM k hk g).integrable_dunklMeasure1D hk).congr
      (ae_of_all _ (dunklSchwartzCLM_apply hk g))
  exact (PaperLib.MeasureTheory.dunklIntegral1D_inv_of_integrable hk g.continuous
    (g.integrable_dunklMeasure1D hk) (g.memLp_dunklMeasure1D hk 2) hG_int x).symm

/-- **Schwartz space isomorphism for the 1D Dunkl transform**: for every `-1 / 2 ≤ k`, the
one-dimensional Dunkl transform defines a continuous linear equivalence `𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ)`
whose inverse is the reflection composition `(R ∘ ℱ_k)`. -/
def dunklSchwartzEquiv (k : ℝ) (hk : -1 / 2 ≤ k) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (dunklSchwartzCLM k hk)
    (dunklSchwartzInvCLM k hk)
    (dunklSchwartzInvCLM_comp_dunklSchwartzCLM hk)
    (dunklSchwartzCLM_comp_dunklSchwartzInvCLM hk)

/-- Pointwise evaluation of `dunklSchwartzEquiv`. -/
@[simp]
theorem dunklSchwartzEquiv_apply {k : ℝ} (hk : -1 / 2 ≤ k) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    dunklSchwartzEquiv k hk f ξ = dunklIntegral1D k f ξ :=
  dunklSchwartzCLM_apply hk f ξ

/-- Pointwise evaluation of the inverse `(dunklSchwartzEquiv k hk).symm`. -/
@[simp]
theorem dunklSchwartzEquiv_symm_apply {k : ℝ} (hk : -1 / 2 ≤ k) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (dunklSchwartzEquiv k hk).symm g x = dunklIntegral1D k g (-x) :=
  dunklSchwartzInvCLM_apply hk g x

/-- Applying `dunklSchwartzEquiv k hk` twice yields reflection: `(ℱ_k² f)(x) = f(-x)`. -/
theorem dunklSchwartzEquiv_comp_self {k : ℝ} (hk : -1 / 2 ≤ k) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dunklSchwartzEquiv k hk (dunklSchwartzEquiv k hk f) x = f (-x) := by
  have h := congr_arg (fun h : 𝓢(ℝ, ℂ) ↦ h (-x)) ((dunklSchwartzEquiv k hk).symm_apply_apply f)
  rw [dunklSchwartzEquiv_symm_apply, neg_neg, ← dunklSchwartzEquiv_apply] at h
  exact h

/-- Compatibility of `dunklSchwartzEquiv` with the unitary `L²(μ_k)` Dunkl transform
`dunklTransform1D`. -/
theorem toLp_dunklSchwartzEquiv {k : ℝ} (hk : -1 / 2 ≤ k) (f : 𝓢(ℝ, ℂ)) :
    ((dunklSchwartzEquiv k hk f).memLp_dunklMeasure1D hk 2).toLp (dunklSchwartzEquiv k hk f) =
      dunklTransform1D k hk ((f.memLp_dunklMeasure1D hk 2).toLp f) := by
  refine Lp.ext ?_
  have hint : Integrable
      ((f.memLp_dunklMeasure1D hk 2).toLp f : ℝ → ℂ) (dunklMeasure1D k) :=
    (f.integrable_dunklMeasure1D hk).congr (f.memLp_dunklMeasure1D hk 2).coeFn_toLp.symm
  filter_upwards [((dunklSchwartzEquiv k hk f).memLp_dunklMeasure1D hk 2).coeFn_toLp,
    PaperLib.MeasureTheory.dunklTransform1D_eq_integral hk
      ((f.memLp_dunklMeasure1D hk 2).toLp f) hint]
    with ξ h1 h2
  rw [h1, dunklSchwartzEquiv_apply, h2, dunklIntegral1D_def, dunklIntegral1D_def]
  exact integral_congr_ae ((f.memLp_dunklMeasure1D hk 2).coeFn_toLp.mono
    fun x hx ↦ by dsimp only; rw [hx])

end MeasureTheory
