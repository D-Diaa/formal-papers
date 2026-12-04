module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Local Lipschitz, Taylor, Divided-Difference, and Contraction Bounds

Shared local analytic estimates on balls and closed intervals used across the convergence proofs for
Steffensen-type methods: convex segment inclusion, Lipschitz perturbation bounds, first- and
second-order $C^2$ Taylor remainder estimates on closed balls, integral slope Lipschitz bounds,
and Q-quadratic contraction convergence.

## Main declarations

- `PaperLib.NumericalAnalysis.uIcc_subset_of_convex`,
  `PaperLib.NumericalAnalysis.mul_div_add_one_le`,
  `PaperLib.NumericalAnalysis.perturbation_norm_le_of_lip`,
  `PaperLib.NumericalAnalysis.closedBall_half_fx_bound`,
  `PaperLib.NumericalAnalysis.sub_eq_integral_fderiv_closedBall`,
  `PaperLib.NumericalAnalysis.lip_of_norm_fderiv_le`,
  `PaperLib.NumericalAnalysis.exists_ball_norm_le_of_continuousAt`,
  `PaperLib.NumericalAnalysis.exists_closedBall_contDiff_bounds`,
  `PaperLib.NumericalAnalysis.dslope_symm`,
  `PaperLib.NumericalAnalysis.dslope_eq_integral_of_contDiffOn_uIcc`,
  `PaperLib.NumericalAnalysis.dslope_sub_dslope_le_of_lip_deriv`,
  `PaperLib.NumericalAnalysis.tendsto_of_quadratic_contraction`,
  `PaperLib.NumericalAnalysis.exists_lip_bound_at`.
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

lemma uIcc_subset_of_convex {s : Set ℝ} (hs : Convex ℝ s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : Set.uIcc a b ⊆ s := by
  have hIcc : ∀ {x y : ℝ}, x ∈ s → y ∈ s → x ≤ y → Set.Icc x y ⊆ s := by
    intro x y hx hy hxy t ht; rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact (le_antisymm ht.2 ht.1) ▸ hx
    · have hpos : 0 < y - x := sub_pos.mpr hlt
      have heq : x + ((t - x) / (y - x)) • (y - x) = t := by
        rw [smul_eq_mul, div_mul_cancel₀ _ hpos.ne', add_sub_cancel]
      exact heq ▸ hs.add_smul_sub_mem hx hy ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le,
        div_le_one_of_le₀ (sub_le_sub_right ht.2 x) hpos.le⟩
  rcases le_total a b with h | h
  · simpa [Set.uIcc_of_le h] using hIcc ha hb h
  · simpa [Set.uIcc_of_ge h] using hIcc hb ha h

lemma mul_div_add_one_le {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hbc : b ≤ c / (a + 1)) : a * b ≤ c := by
  have hpos : a + 1 ≠ 0 := by linarith
  calc a * b ≤ a * (c / (a + 1)) := mul_le_mul_of_nonneg_left hbc ha
    _ ≤ (a + 1) * (c / (a + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc (by linarith))
    _ = c := by field_simp

lemma perturbation_norm_le_of_lip {g : ℝ → ℝ} {r_g G₁ L_f ρ d u : ℝ}
    (hr_g : 0 < r_g) (hG₁ : 0 ≤ G₁) (hL_f : 0 ≤ L_f) (hρ : 0 ≤ ρ)
    (hg0 : g 0 = 0) (hlip_g : ∀ z ∈ Metric.closedBall 0 r_g, |g z - g 0| ≤ G₁ * |z - 0|)
    (hu : |u| ≤ L_f * d) (hd1 : d ≤ r_g / (L_f + 1)) (hd2 : d ≤ ρ / (G₁ * L_f + 1)) :
    |g u| ≤ G₁ * L_f * d ∧ |g u| ≤ ρ := by
  have hu_rg : u ∈ Metric.closedBall (0 : ℝ) r_g := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hu.trans (mul_div_add_one_le hL_f hr_g.le hd1)
  have hgu : |g u| ≤ G₁ * L_f * d := by
    have hg1 := hlip_g u hu_rg; rw [hg0, sub_zero, sub_zero] at hg1
    exact hg1.trans ((mul_le_mul_of_nonneg_left hu hG₁).trans_eq (by ring))
  exact ⟨hgu, hgu.trans (mul_div_add_one_le (mul_nonneg hG₁ hL_f) hρ hd2)⟩

lemma closedBall_half_fx_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {xStar x : E} {ρ₀ r L_f : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hr : r ≤ ρ₀ / 2)
    (hlip : ∀ u v, u ∈ Metric.closedBall xStar ρ₀ → v ∈ Metric.closedBall xStar ρ₀ →
      ‖f v - f u‖ ≤ L_f * ‖v - u‖)
    (hfx : f xStar = 0) (hx : x ∈ Metric.closedBall xStar r) :
    x ∈ Metric.closedBall xStar (ρ₀ / 2) ∧ x ∈ Metric.closedBall xStar ρ₀ ∧
      ‖x - xStar‖ ≤ r ∧ ‖f x‖ ≤ L_f * ‖x - xStar‖ := by
  have hx_rho := Metric.closedBall_subset_closedBall hr hx
  have hx_rho₀ := Metric.closedBall_subset_closedBall (half_le_self hρ₀) hx_rho
  have hx_norm : ‖x - xStar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hfx_bound : ‖f x‖ ≤ L_f * ‖x - xStar‖ := by
    simpa [hfx] using hlip xStar x (Metric.mem_closedBall_self hρ₀) hx_rho₀
  exact ⟨hx_rho, hx_rho₀, hx_norm, hfx_bound⟩

lemma sub_eq_integral_fderiv_closedBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : E → F} {x₀ : E} {r R : ℝ} (hrR : r < R)
    (hφ : ContDiffOn ℝ 1 φ (Metric.ball x₀ R))
    {x y : E} (hx : x ∈ Metric.closedBall x₀ r) (hy : y ∈ Metric.closedBall x₀ r) :
    φ y - φ x = ∫ t in (0 : ℝ)..1, fderiv ℝ φ (x + t • (y - x)) (y - x) := by
  have hmaps : MapsTo (fun t : ℝ ↦ x + t • (y - x))
      (Set.uIcc (0 : ℝ) 1) (Metric.closedBall x₀ r) := fun t ht ↦
    (convex_closedBall x₀ r).add_smul_sub_mem hx hy
      (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht)
  have hftc := intervalIntegral.integral_deriv_of_contDiffOn_uIcc
    (hφ.comp (by fun_prop) (hmaps.mono_right (Metric.closedBall_subset_ball hrR)))
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
  rw [← hftc]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hφd : HasFDerivAt φ (fderiv ℝ φ (x + t • (y - x))) (x + t • (y - x)) :=
    ((hφ.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball hrR (hmaps ht)))).differentiableAt one_ne_zero).hasFDerivAt
  have hld : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) ((0 : E) + (1 : ℝ) • (y - x)) t :=
    (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (y - x))
  rw [zero_add, one_smul] at hld; exact (hφd.comp_hasDerivAt t hld).deriv

lemma lip_of_norm_fderiv_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ψ : E → G} {x₀ : E} {r R M : ℝ} (hrR : r < R) (_hM : 0 ≤ M)
    (hψ : ContDiffOn ℝ 1 ψ (Metric.ball x₀ R))
    (hb : ∀ z ∈ Metric.closedBall x₀ r, ‖fderiv ℝ ψ z‖ ≤ M) :
    ∀ x y, x ∈ Metric.closedBall x₀ r → y ∈ Metric.closedBall x₀ r →
      ‖ψ y - ψ x‖ ≤ M * ‖y - x‖ := by
  intro x y hx hy; rw [sub_eq_integral_fderiv_closedBall hrR hψ hx hy]
  have hle : ∀ t ∈ Ι (0 : ℝ) 1, ‖fderiv ℝ ψ (x + t • (y - x)) (y - x)‖ ≤ M * ‖y - x‖ :=
    fun t ht ↦ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hb _ ((convex_closedBall x₀ r).add_smul_sub_mem hx hy
        (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ Set.uIoc_subset_uIcc ht)))
      (norm_nonneg _))
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hle).trans_eq
    (by simp)

lemma exists_ball_norm_le_of_continuousAt
    {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {ψ : E → F} {x₀ : E} (hψ : ContinuousAt ψ x₀) :
    ∃ R > 0, ∃ M ≥ 0, ∀ z ∈ Metric.ball x₀ R, ‖ψ z‖ ≤ M := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    (hψ.tendsto (Metric.ball_mem_nhds (ψ x₀) zero_lt_one))
  refine ⟨R, hR, ‖ψ x₀‖ + 1, by positivity, fun z hz ↦ ?_⟩
  have h1 := norm_sub_norm_le (ψ z) (ψ x₀)
  have h2 : ‖ψ z - ψ x₀‖ < 1 := by simpa [dist_eq_norm] using hball hz
  linarith

lemma exists_closedBall_contDiff_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : E → F} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) :
    ∃ r > 0, ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ContDiffOn ℝ 2 φ (Metric.ball x₀ (2 * r)) ∧
      (∀ x y, x ∈ Metric.closedBall x₀ r → y ∈ Metric.closedBall x₀ r →
        ‖φ y - φ x‖ ≤ M₁ * ‖y - x‖) ∧
      (∀ x y, x ∈ Metric.closedBall x₀ r → y ∈ Metric.closedBall x₀ r →
        ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ M₂ * ‖y - x‖) ∧
      (∀ x y, x ∈ Metric.closedBall x₀ r → y ∈ Metric.closedBall x₀ r →
        ‖φ y - φ x - fderiv ℝ φ x (y - x)‖ ≤ M₂ * ‖y - x‖ ^ 2) := by
  obtain ⟨u, hu, hφu⟩ := hφ.contDiffOn le_rfl (by simp)
  obtain ⟨R₀, hR₀, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hφ0 : ContDiffOn ℝ 2 φ (Metric.ball x₀ R₀) := hφu.mono hball
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ φ) (Metric.ball x₀ R₀) :=
    hφ0.fderiv_of_isOpen Metric.isOpen_ball le_rfl
  obtain ⟨R₁, hR₁, M₁, hM₁, hb₁⟩ := exists_ball_norm_le_of_continuousAt
    ((hφ0.of_le (by norm_num)).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
      |>.continuousAt (Metric.ball_mem_nhds x₀ hR₀))
  obtain ⟨R₂, hR₂, M₂, hM₂, hb₂⟩ := exists_ball_norm_le_of_continuousAt
    ((hfd_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
      (Metric.ball_mem_nhds x₀ hR₀))
  set r : ℝ := min (R₀ / 3) (min (R₁ / 2) (R₂ / 2)); have hr : 0 < r := by positivity
  have hr2r : r < 2 * r := by linarith
  have h2rR₀ : 2 * r < R₀ := by have h0 : r ≤ R₀ / 3 := min_le_left _ _; linarith
  have hφ_ball : ContDiffOn ℝ 2 φ (Metric.ball x₀ (2 * r)) :=
    hφ0.mono (Metric.ball_subset_ball h2rR₀.le)
  have hφ1 : ContDiffOn ℝ 1 φ (Metric.ball x₀ (2 * r)) := hφ_ball.of_le (by norm_num)
  have hlip1 := lip_of_norm_fderiv_le hr2r hM₁ hφ1 fun z hz ↦ hb₁ z (Metric.closedBall_subset_ball
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hR₁)) hz)
  have hlip2 := lip_of_norm_fderiv_le hr2r hM₂ (hfd_cd.mono (Metric.ball_subset_ball h2rR₀.le))
    fun z hz ↦ hb₂ z (Metric.closedBall_subset_ball
      (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hR₂)) hz)
  refine ⟨r, hr, M₁, hM₁, M₂, hM₂, hφ_ball, hlip1, hlip2, fun x y hx hy ↦ ?_⟩
  have hmaps : MapsTo (fun t : ℝ ↦ x + t • (y - x))
      (Set.uIcc (0 : ℝ) 1) (Metric.closedBall x₀ r) := fun t ht ↦
    (convex_closedBall x₀ r).add_smul_sub_mem hx hy
      (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ φ (x + t • (y - x)) (y - x))
      volume 0 1 := ContinuousOn.intervalIntegrable
    (((hφ1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).comp (by fun_prop)
      (hmaps.mono_right (Metric.closedBall_subset_ball hr2r))).clm_apply continuousOn_const)
  have hconst : ∫ _t in (0 : ℝ)..1, fderiv ℝ φ x (y - x) = fderiv ℝ φ x (y - x) := by simp
  rw [sub_eq_integral_fderiv_closedBall hr2r hφ1 hx hy]; conv_lhs => rhs; rw [← hconst]
  rw [← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
  have hle : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖(fderiv ℝ φ (x + t • (y - x)) - fderiv ℝ φ x) (y - x)‖ ≤ M₂ * ‖y - x‖ ^ 2 := by
    intro t ht; have hmem := hmaps (Set.uIoc_subset_uIcc ht)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    change ‖fderiv ℝ φ (x + t • (y - x)) (y - x) - fderiv ℝ φ x (y - x)‖ ≤ M₂ * ‖y - x‖ ^ 2
    rw [← sub_apply]
    calc ‖(fderiv ℝ φ (x + t • (y - x)) - fderiv ℝ φ x) (y - x)‖
        ≤ ‖fderiv ℝ φ (x + t • (y - x)) - fderiv ℝ φ x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hlip2 x (x + t • (y - x)) hx hmem) (norm_nonneg _)
      _ = M₂ * (t * ‖y - x‖) * ‖y - x‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      _ ≤ M₂ * (1 * ‖y - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) hM₂) (norm_nonneg _)
      _ = M₂ * ‖y - x‖ ^ 2 := by ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hle).trans_eq
    (by simp)

lemma dslope_symm (f : ℝ → ℝ) (a b : ℝ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · rw [dslope_of_ne _ hab.symm, dslope_of_ne _ hab, slope_comm]

lemma dslope_eq_integral_of_contDiffOn_uIcc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.uIcc a b)) :
    dslope f a b = ∫ t in (0 : ℝ)..1, deriv f (a + t * (b - a)) := by
  set u : ℝ := b - a; rcases eq_or_ne u 0 with hu | hu
  · have hba : b = a := sub_eq_zero.mp hu; subst hba; simp [dslope_same, hu]
  · rw [dslope_of_ne f (sub_ne_zero.mp hu), slope_def_field]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (fun y ↦ deriv f y) hu a
    have hfun : (fun t : ℝ ↦ deriv f (a + t * u)) = fun t : ℝ ↦ deriv f (u * t + a) := by
      ext t; ring_nf
    rw [hfun, hcomp, mul_zero, zero_add, mul_one, add_comm u a, add_sub_cancel a b,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc hf, smul_eq_mul, inv_mul_eq_div]

lemma dslope_sub_dslope_le_of_lip_deriv {φ : ℝ → ℝ} {x₀ r R L : ℝ}
    (hrR : r < R) (hL : 0 ≤ L) (hφ : ContDiffOn ℝ 1 φ (Metric.ball x₀ R))
    (hlip : ∀ y z, y ∈ Metric.closedBall x₀ r → z ∈ Metric.closedBall x₀ r →
      |deriv φ y - deriv φ z| ≤ L * |y - z|)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : x₁ ∈ Metric.closedBall x₀ r) (hy₁ : y₁ ∈ Metric.closedBall x₀ r)
    (hx₂ : x₂ ∈ Metric.closedBall x₀ r) (hy₂ : y₂ ∈ Metric.closedBall x₀ r) :
    |dslope φ x₁ y₁ - dslope φ x₂ y₂| ≤ L * max |x₁ - x₂| |y₁ - y₂| := by
  have hmaps1 : MapsTo (fun t : ℝ ↦ x₁ + t * (y₁ - x₁))
      (Set.uIcc (0 : ℝ) 1) (Metric.closedBall x₀ r) := fun t ht ↦ by
    simpa [smul_eq_mul] using (convex_closedBall x₀ r).add_smul_sub_mem hx₁ hy₁
      (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht)
  have hmaps2 : MapsTo (fun t : ℝ ↦ x₂ + t * (y₂ - x₂))
      (Set.uIcc (0 : ℝ) 1) (Metric.closedBall x₀ r) := fun t ht ↦ by
    simpa [smul_eq_mul] using (convex_closedBall x₀ r).add_smul_sub_mem hx₂ hy₂
      (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht)
  have hcd' := hφ.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ deriv φ (x₁ + t * (y₁ - x₁))) volume 0 1 :=
    (hcd'.comp (by fun_prop)
      (hmaps1.mono_right (Metric.closedBall_subset_ball hrR))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ deriv φ (x₂ + t * (y₂ - x₂))) volume 0 1 :=
    (hcd'.comp (by fun_prop)
      (hmaps2.mono_right (Metric.closedBall_subset_ball hrR))).intervalIntegrable
  rw [dslope_eq_integral_of_contDiffOn_uIcc (hφ.mono
      ((uIcc_subset_of_convex (convex_closedBall x₀ r) hx₁ hy₁).trans
        (Metric.closedBall_subset_ball hrR))),
    dslope_eq_integral_of_contDiffOn_uIcc (hφ.mono
      ((uIcc_subset_of_convex (convex_closedBall x₀ r) hx₂ hy₂).trans
        (Metric.closedBall_subset_ball hrR))),
    ← intervalIntegral.integral_sub hint1 hint2]
  have hle : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖deriv φ (x₁ + t * (y₁ - x₁)) - deriv φ (x₂ + t * (y₂ - x₂))‖ ≤
        L * max |x₁ - x₂| |y₁ - y₂| := by
    intro t ht; have hmem1 := hmaps1 (Set.uIoc_subset_uIcc ht)
    have hmem2 := hmaps2 (Set.uIoc_subset_uIcc ht)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hdiff : |(x₁ + t * (y₁ - x₁)) - (x₂ + t * (y₂ - x₂))| ≤ max |x₁ - x₂| |y₁ - y₂| := by
      rw [(by ring : (x₁ + t * (y₁ - x₁)) - (x₂ + t * (y₂ - x₂)) =
        (1 - t) * (x₁ - x₂) + t * (y₁ - y₂))]
      calc |(1 - t) * (x₁ - x₂) + t * (y₁ - y₂)|
          ≤ (1 - t) * |x₁ - x₂| + t * |y₁ - y₂| := (abs_add_le _ _).trans
            (by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_mul, abs_of_nonneg ht.1.le])
        _ ≤ (1 - t) * max |x₁ - x₂| |y₁ - y₂| + t * max |x₁ - x₂| |y₁ - y₂| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1.le)
        _ = max |x₁ - x₂| |y₁ - y₂| := by ring
    exact (hlip _ _ hmem1 hmem2).trans (mul_le_mul_of_nonneg_left hdiff hL)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hle).trans_eq
    (by simp)

lemma tendsto_of_quadratic_contraction
    {E : Type*} [NormedAddCommGroup E]
    {step : E → E} {xStar : E} {r₁ C : ℝ} (hr₁ : 0 < r₁) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Metric.closedBall xStar r₁, ‖step x - xStar‖ ≤ C * ‖x - xStar‖ ^ 2) :
    ∃ r > 0, ∀ x₀ ∈ Metric.closedBall xStar r,
      (∀ n, step^[n] x₀ ∈ Metric.closedBall xStar r) ∧
      (∀ n, ‖step^[n + 1] x₀ - xStar‖ ≤ C * ‖step^[n] x₀ - xStar‖ ^ 2) ∧
      Filter.Tendsto (fun n ↦ step^[n] x₀) Filter.atTop (nhds xStar) := by
  set r : ℝ := min r₁ ((1 / 2 : ℝ) / (C + 1)); have hr : 0 < r := lt_min hr₁ (by positivity)
  have hCr : C * r ≤ 1 / 2 :=
    mul_div_add_one_le (a := C) (b := r) (c := (1 / 2 : ℝ)) hC (by norm_num) (min_le_right _ _)
  refine ⟨r, hr, fun x₀ hx₀ ↦ ?_⟩
  have hstep : ∀ x ∈ Metric.closedBall xStar r,
      step x ∈ Metric.closedBall xStar r ∧ ‖step x - xStar‖ ≤ C * ‖x - xStar‖ ^ 2 ∧
      ‖step x - xStar‖ ≤ (1 / 2 : ℝ) * ‖x - xStar‖ := by
    intro x hx; have hb := hbound x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    have hxr : ‖x - xStar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hhalf : ‖step x - xStar‖ ≤ (1 / 2 : ℝ) * ‖x - xStar‖ :=
      hb.trans ((by ring_nf : C * ‖x - xStar‖ ^ 2 = C * ‖x - xStar‖ * ‖x - xStar‖).symm ▸
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hxr hC).trans hCr) (norm_nonneg _))
    exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, hb, hhalf⟩
  have hinv : ∀ n, step^[n] x₀ ∈ Metric.closedBall xStar r ∧
      ‖step^[n] x₀ - xStar‖ ≤ (1 / 2 : ℝ) ^ n * r := by
    intro n; induction n with
    | zero => simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']; obtain ⟨hmem, _, hhalf⟩ := hstep _ ih.1
      exact ⟨hmem, hhalf.trans ((mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans_eq (by ring))⟩
  refine ⟨fun n ↦ (hinv n).1, fun n ↦ ?_, ?_⟩
  · rw [Function.iterate_succ_apply']; exact (hstep _ (hinv n).1).2.1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hinv n).2)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const r)

lemma exists_lip_bound_at {g : ℝ → ℝ} {z₀ : ℝ} (hg : DifferentiableAt ℝ g z₀) :
    ∃ r > 0, ∃ L ≥ 0, ∀ z ∈ Metric.closedBall z₀ r, |g z - g z₀| ≤ L * |z - z₀| := by
  obtain ⟨C, hs⟩ := hg.hasFDerivAt.isBigO_sub.bound
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ε / 2, half_pos hε, max C 0, le_max_right C 0, fun z hz ↦ ?_⟩
  have hle := hball (Metric.closedBall_subset_ball (half_lt_self hε) hz)
  simp only [Real.norm_eq_abs] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))

end PaperLib.NumericalAnalysis
