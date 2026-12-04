/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.HessianTaylor

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Second-Order Fréchet Taylor Remainders, Local-Extremum Hessians, and Symmetric Differences

Coordinate-free second-order Taylor remainder analysis on real normed vector spaces, second-order
Fermat extremum Hessian comparison, $C^3$ symmetric second-difference approximations, and
three-point quadratic slice interpolants.

## Main declarations

* `ContDiff.taylorRemainder2`, `ContDiff.taylorRemainder2_def`, `ContDiff.taylorRemainder2_apply`,
  `ContDiff.taylorRemainder2_zero_right`, `ContDiff.taylorRemainder2_const`,
  `ContDiff.taylorRemainder2_add`, `ContDiff.taylorRemainder2_smul`,
  `ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2`,
  `ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real`,
  `ContDiff.taylorRemainder2_eq_taylorRemainder_sub`.
* `ContDiff.taylorRemainder2_eq_integral_of_contDiffOn`, `ContDiff.taylorRemainder2_eq_integral`,
  `ContDiff.norm_taylorRemainder2_le_of_contDiffOn`,
  `ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le`,
  `ContDiff.exists_norm_taylorRemainder2_le_of_isCompact`,
  `ContDiff.norm_taylorRemainder2_le_sixth_of_lipschitzWith_fderiv_two`,
  `ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le`,
  `ContDiff.abs_taylorRemainder2_cubic_witness`.
* `ContDiff.second_deriv_nonneg_of_isLocalMin`, `ContDiff.second_deriv_nonpos_of_isLocalMax`,
  `ContDiff.hasDerivAt_fderiv_comp_line`, `ContDiff.fderiv_two_eq_deriv_deriv_comp_line`,
  `ContDiff.fderiv_two_eq_of_comp_line_quadratic`, `ContDiff.fderiv_eq_of_isLocalExtr`,
  `ContDiff.fderiv_two_le_of_isLocalMin_of_differentiableAt`,
  `ContDiff.fderiv_two_le_of_isLocalMin`,
  `ContDiff.fderiv_two_le_of_isLocalMax_of_differentiableAt`,
  `ContDiff.fderiv_two_le_of_isLocalMax`.
* `ContDiff.abs_half_fderiv_two_sub_second_diff_le`,
  `ContDiff.half_fderiv_two_le_second_diff_add_of_norm_fderiv_three_le`,
  `ContDiff.second_diff_le_half_fderiv_two_add_of_norm_fderiv_three_le`,
  `ContDiff.quadSliceInterp`, `ContDiff.quadSliceInterp_def`, `ContDiff.quadSliceInterp_apply`,
  `ContDiff.quadSliceInterp_zero`, `ContDiff.quadSliceInterp_pos_step`,
  `ContDiff.quadSliceInterp_neg_step`, `ContDiff.quadSliceInterp_add`,
  `ContDiff.contDiff_quadSliceInterp`, `ContDiff.hasDerivAt_quadSliceInterp`,
  `ContDiff.deriv_deriv_quadSliceInterp`, `ContDiff.deriv_deriv_quadSliceInterp_zero`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff NNReal

namespace ContDiff

/-! ### 1. Second-order Fréchet Taylor remainder -/

section TaylorRemainder2API

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma contDiffAt_two_eventually_differentiableAt {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)

private lemma contDiffAt_two_differentiableAt_fderiv {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Second-order Fréchet Taylor remainder of `f : E → F` at base point `x` and increment `h`:
`f (x + h) - f x - fderiv ℝ f x h - (1 / 2) • fderiv ℝ (fderiv ℝ f) x h h`. -/
def taylorRemainder2 (f : E → F) (x h : E) : F :=
  f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h

/-- Definitional unfolding of `ContDiff.taylorRemainder2`. -/
theorem taylorRemainder2_def (f : E → F) (x h : E) :
    taylorRemainder2 f x h =
      f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h := by
  rw [taylorRemainder2]

@[simp high, grind =]
theorem taylorRemainder2_zero_right (f : E → F) (x : E) : taylorRemainder2 f x 0 = 0 := by
  simp [taylorRemainder2_def]

@[simp high]
theorem taylorRemainder2_const (c : F) (x h : E) :
    taylorRemainder2 (fun _ : E ↦ c) x h = 0 := by
  have h1 : fderiv ℝ (fun _ : E ↦ c) = fun _ : E ↦ (0 : E →L[ℝ] F) := by ext z v; simp
  rw [taylorRemainder2_def, h1]; simp

@[simp, grind =]
theorem taylorRemainder2_apply (f : E → F) (x h : E) :
    taylorRemainder2 f x h =
      f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h := by
  rw [taylorRemainder2]

/-- Exact second-order Fréchet Taylor expansion identity. -/
theorem eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 (f : E → F) (x h : E) :
    f (x + h) =
      f x + fderiv ℝ f x h + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h +
        taylorRemainder2 f x h := by
  rw [taylorRemainder2_def]; abel

/-- Scalar-valued second-order Fréchet Taylor expansion identity. -/
theorem eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real (f : E → ℝ) (x h : E) :
    f (x + h) =
      f x + fderiv ℝ f x h + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h +
        taylorRemainder2 f x h := by
  rw [eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 f x h, smul_eq_mul]

/-- Bridge between `ContDiff.taylorRemainder2` and `Convex.taylorRemainder`. -/
theorem taylorRemainder2_eq_taylorRemainder_sub (f : E → F) (x h : E) :
    taylorRemainder2 f x h =
      Convex.taylorRemainder f (x + h) x - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h := by
  rw [taylorRemainder2_def, Convex.taylorRemainder_def, add_sub_cancel_left]

/-- Additivity of `ContDiff.taylorRemainder2` for functions that are `C²` at `x`. -/
theorem taylorRemainder2_add {f g : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (h : E) :
    taylorRemainder2 (fun z ↦ f z + g z) x h =
      taylorRemainder2 f x h + taylorRemainder2 g x h := by
  have hfg1 : fderiv ℝ (fun z ↦ f z + g z) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [contDiffAt_two_eventually_differentiableAt hf,
      contDiffAt_two_eventually_differentiableAt hg] with z hfz hgz
    exact fderiv_fun_add hfz hgz
  have h2x : fderiv ℝ (fderiv ℝ (fun z ↦ f z + g z)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
    rw [hfg1.fderiv_eq, fderiv_fun_add (contDiffAt_two_differentiableAt_fderiv hf)
      (contDiffAt_two_differentiableAt_fderiv hg)]
  rw [taylorRemainder2_def, taylorRemainder2_def, taylorRemainder2_def, hfg1.eq_of_nhds, h2x]
  simp only [add_apply, smul_add]; abel

/-- Scalar homogeneity of `ContDiff.taylorRemainder2`. -/
theorem taylorRemainder2_smul (c : ℝ) (f : E → F) (x h : E) :
    taylorRemainder2 (fun z ↦ c • f z) x h = c • taylorRemainder2 f x h := by
  have h1 : fderiv ℝ (fun z ↦ c • f z) = c • fderiv ℝ f :=
    fderiv_const_smul_field (f := f) c
  have h2 : fderiv ℝ (fderiv ℝ (fun z ↦ c • f z)) x = c • fderiv ℝ (fderiv ℝ f) x := by
    rw [h1, fderiv_const_smul_field (f := fderiv ℝ f) c, Pi.smul_apply]
  rw [taylorRemainder2_def, taylorRemainder2_def, h2, h1]
  simp only [Pi.smul_apply, smul_apply, smul_sub, smul_comm c (1 / 2 : ℝ)]

end TaylorRemainder2API

/-! ### 2. Integral representation and quantitative Taylor remainder bounds -/

section TaylorRemainder2Bounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma add_smul_mem_segment_add {x h : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • h ∈ segment ℝ x (x + h) :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩

private lemma integral_one_sub_unit : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  norm_num

private lemma integral_one_sub_mul_id_unit : ∫ t in (0 : ℝ)..1, (1 - t) * t = 1 / 6 := by
  rw [show (fun t : ℝ ↦ (1 - t) * t) = fun t : ℝ ↦ t - t ^ 2 by funext t; ring,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 1)]
  simp only [integral_id, integral_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero]
  norm_num

private lemma norm_bilin_self_le (D : E →L[ℝ] E →L[ℝ] F) (h : E) :
    ‖D h h‖ ≤ ‖D‖ * ‖h‖ ^ 2 := by
  calc ‖D h h‖ ≤ ‖D h‖ * ‖h‖ := (D h).le_opNorm h
    _ ≤ (‖D‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (D.le_opNorm h) (norm_nonneg h)
    _ = ‖D‖ * ‖h‖ ^ 2 := by ring

private lemma continuousOn_hessian_along_increment {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x h : E} (hseg : segment ℝ x (x + h) ⊆ U) :
    ContinuousOn (fun t : ℝ ↦ (1 - t) • fderiv ℝ (fderiv ℝ f) (x + t • h) h h)
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (x + t • h) :=
    (((hf.contDiffAt (hU.mem_nhds (hseg (add_smul_mem_segment_add ht)))).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hev := (ContinuousLinearMap.apply ℝ F h).continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) h).continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun s : ℝ ↦ x + s • h) hcont2 (by fun_prop)))
  exact ((continuousAt_const.sub continuousAt_id).smul hev).continuousWithinAt

/-- **Integral representation of `ContDiff.taylorRemainder2`** on an open set `U` containing
`segment ℝ x (x + h)` for a `C²` map `f : E → F` into a complete normed space `F`. -/
theorem taylorRemainder2_eq_integral_of_contDiffOn [CompleteSpace F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x h : E} (hseg : segment ℝ x (x + h) ⊆ U) :
    taylorRemainder2 f x h =
      ∫ t in (0 : ℝ)..1,
        (1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h) := by
  rw [taylorRemainder2_eq_taylorRemainder_sub,
    Convex.taylorRemainder_eq_integral_fderiv_fderiv hU hf hseg]
  simp only [add_sub_cancel_left]
  have hconst : (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h =
      ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ f) x h h := by
    rw [intervalIntegral.integral_smul_const, integral_one_sub_unit]
  rw [hconst, ← intervalIntegral.integral_sub
    (continuousOn_hessian_along_increment hU hf hseg).intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • fderiv ℝ (fderiv ℝ f) x h h
      ).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun t _ ↦ (smul_sub _ _ _).symm

/-- **Global integral representation of `ContDiff.taylorRemainder2`** for a `C²` map `f : E → F`
into a complete normed space `F`. -/
theorem taylorRemainder2_eq_integral [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 2 f)
    (x h : E) :
    taylorRemainder2 f x h =
      ∫ t in (0 : ℝ)..1,
        (1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h) :=
  taylorRemainder2_eq_integral_of_contDiffOn isOpen_univ hf.contDiffOn (Set.subset_univ _)

/-- **Hessian oscillation bound on an open set**: if `f : E → F` is `C²` on open `U` containing
`segment ℝ x (x + h)` and `‖D²f(x + t • h) - D²f(x)‖ ≤ M` for all `t ∈ [0, 1]`, then
`‖taylorRemainder2 f x h‖ ≤ (1 / 2) * M * ‖h‖ ^ 2`. -/
theorem norm_taylorRemainder2_le_of_contDiffOn [CompleteSpace F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x h : E} (hseg : segment ℝ x (x + h) ⊆ U)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    ‖taylorRemainder2 f x h‖ ≤ (1 / 2 : ℝ) * M * ‖h‖ ^ 2 := by
  rw [taylorRemainder2_eq_integral_of_contDiffOn hU hf hseg]
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖ ≤
        (1 - t) * (M * ‖h‖ ^ 2) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [norm_smul, Real.norm_of_nonneg h1t]
    refine mul_le_mul_of_nonneg_left ?_ h1t
    let D : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x
    have hdiff : fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h = D h h := by
      simp [D]
    rw [hdiff]
    exact (norm_bilin_self_le D h).trans
      (mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (sq_nonneg ‖h‖))
  calc ‖∫ t in (0 : ℝ)..1,
          (1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖
      ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖h‖ ^ 2) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
          ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * (M * ‖h‖ ^ 2)).intervalIntegrable 0 1)
    _ = (1 / 2 : ℝ) * M * ‖h‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const, integral_one_sub_unit]; ring

/-- **Hessian oscillation bound** for a globally `C²` map `f : E → F`: if
`‖D²f(x + t • h) - D²f(x)‖ ≤ M` for all `t ∈ [0, 1]`, then
`‖taylorRemainder2 f x h‖ ≤ (1 / 2) * M * ‖h‖ ^ 2`. -/
theorem norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ 2 f) {x h : E} {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    ‖taylorRemainder2 f x h‖ ≤ (1 / 2 : ℝ) * M * ‖h‖ ^ 2 :=
  norm_taylorRemainder2_le_of_contDiffOn isOpen_univ hf.contDiffOn (Set.subset_univ _) hM

/-- **Compact uniform Peano-Taylor estimate**: on a proper real normed space `E`, for any `C²` map
`f : E → F` into a complete space `F`, compact set `K ⊆ E`, and `ε > 0`, there exists `δ > 0` such
that `‖taylorRemainder2 f x h‖ ≤ ε * ‖h‖ ^ 2` for all `x ∈ K` and `‖h‖ < δ`. -/
theorem exists_norm_taylorRemainder2_le_of_isCompact [ProperSpace E] [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ 2 f) {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ h : E, ‖h‖ < δ → ‖taylorRemainder2 f x h‖ ≤ ε * ‖h‖ ^ 2 := by
  have hK'_cpt : IsCompact (Metric.cthickening (1 : ℝ) K) := hK.cthickening
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have huc : UniformContinuousOn (fderiv ℝ (fderiv ℝ f)) (Metric.cthickening (1 : ℝ) K) :=
    hK'_cpt.uniformContinuousOn_of_continuous hcont2.continuousOn
  obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (2 * ε) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun x hx h hh ↦ ?_⟩
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 * ε := fun t ht ↦ by
    have hdist : dist (x + t • h) x ≤ ‖h‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have hx' : x ∈ Metric.cthickening (1 : ℝ) K :=
      Metric.mem_cthickening_of_dist_le x x 1 K hx (by simp)
    have hxt' : x + t • h ∈ Metric.cthickening (1 : ℝ) K :=
      Metric.mem_cthickening_of_dist_le (x + t • h) x 1 K hx
        (hdist.trans (hh.le.trans (min_le_right δ₀ 1)))
    have hspec := hδ₀_uc (x + t • h) hxt' x hx' (hdist.trans_lt (hh.trans_le (min_le_left δ₀ 1)))
    rw [dist_eq_norm] at hspec
    exact hspec.le
  calc ‖taylorRemainder2 f x h‖
      ≤ (1 / 2 : ℝ) * (2 * ε) * ‖h‖ ^ 2 :=
        norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le hf hM
    _ = ε * ‖h‖ ^ 2 := by ring

/-- **Sharp cubic remainder bound under Lipschitz Hessian**: if `f : E → F` is `C²` with complete
`F` and `fderiv ℝ (fderiv ℝ f)` is `M₃`-Lipschitz, then
`‖taylorRemainder2 f x h‖ ≤ (1 / 6) * M₃ * ‖h‖ ^ 3`. -/
theorem norm_taylorRemainder2_le_sixth_of_lipschitzWith_fderiv_two [CompleteSpace F] {f : E → F}
    {M₃ : ℝ≥0} (hf : ContDiff ℝ 2 f) (hL : LipschitzWith M₃ (fderiv ℝ (fderiv ℝ f))) (x h : E) :
    ‖taylorRemainder2 f x h‖ ≤ (1 / 6 : ℝ) * M₃ * ‖h‖ ^ 3 := by
  rw [taylorRemainder2_eq_integral hf x h]
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖ ≤
        (1 - t) * t * ((M₃ : ℝ) * ‖h‖ ^ 3) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [norm_smul, Real.norm_of_nonneg h1t]
    let D : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x
    have hdiff : fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h = D h h := by
      simp [D]
    rw [hdiff]
    have hD : ‖D‖ ≤ (M₃ : ℝ) * (t * ‖h‖) := by
      have hdist := hL.dist_le_mul (x + t • h) x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le] at hdist
      exact hdist
    have hDhh : ‖D h h‖ ≤ t * ((M₃ : ℝ) * ‖h‖ ^ 3) :=
      (norm_bilin_self_le D h).trans <|
        (mul_le_mul_of_nonneg_right hD (sq_nonneg ‖h‖)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hDhh h1t).trans_eq (by ring)
  calc ‖∫ t in (0 : ℝ)..1,
          (1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖
      ≤ ∫ t in (0 : ℝ)..1, (1 - t) * t * ((M₃ : ℝ) * ‖h‖ ^ 3) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
          ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * t * ((M₃ : ℝ) * ‖h‖ ^ 3)
            ).intervalIntegrable 0 1)
    _ = (1 / 6 : ℝ) * M₃ * ‖h‖ ^ 3 := by
        rw [intervalIntegral.integral_mul_const, integral_one_sub_mul_id_unit]; ring

/-- **Sharp cubic remainder bound under bounded third Fréchet derivative**: if `f : E → F` is `C³`
with complete `F` and `‖D³f(z)‖ ≤ M₃` everywhere, then
`‖taylorRemainder2 f x h‖ ≤ (1 / 6) * M₃ * ‖h‖ ^ 3`. -/
theorem norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le [CompleteSpace F] {f : E → F}
    {M₃ : ℝ} (hf : ContDiff ℝ 3 f)
    (hM₃ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃) (x h : E) :
    ‖taylorRemainder2 f x h‖ ≤ (1 / 6 : ℝ) * M₃ * ‖h‖ ^ 3 := by
  let M : ℝ≥0 := ⟨M₃, (norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)).trans (hM₃ x)⟩
  have hdiff2 : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero
  have hLip : LipschitzWith M (fderiv ℝ (fderiv ℝ f)) :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff2 fun z ↦ by
      rw [← NNReal.coe_le_coe]
      exact hM₃ z
  exact norm_taylorRemainder2_le_sixth_of_lipschitzWith_fderiv_two
    (hf.of_le (by norm_num)) hLip x h

/-- **Sharpness witness for the `1 / 6` constant**: the cubic `t ↦ (1 / 6) * t ^ 3` attains
`|taylorRemainder2 f 0 h| = (1 / 6) * |h| ^ 3` for every `h : ℝ`. -/
theorem abs_taylorRemainder2_cubic_witness (h : ℝ) :
    |taylorRemainder2 (fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ 3) 0 h| = (1 / 6 : ℝ) * |h| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ (1 / 6 : ℝ) * t ^ 3
  have hf1 : ∀ t : ℝ, HasDerivAt f ((1 / 2 : ℝ) * t ^ 2) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ) using 1; ring
  have hfderiv1 : fderiv ℝ f = fun t : ℝ ↦
      ((1 / 2 : ℝ) * t ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
    funext t; ext
    simp [(hf1 t).hasFDerivAt.fderiv]
  have hfderiv2_zero : fderiv ℝ (fderiv ℝ f) 0 = 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ) using 1; norm_num
    have hderiv0 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2) • ContinuousLinearMap.id ℝ ℝ)
        (0 : ℝ →L[ℝ] ℝ) 0 := by simpa using hp.smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [hfderiv1, hderiv0.hasFDerivAt.fderiv]; simp
  have hrem : taylorRemainder2 f 0 h = (1 / 6 : ℝ) * h ^ 3 := by
    rw [taylorRemainder2_def, hfderiv2_zero, hfderiv1]; simp [f]
  rw [hrem, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 6), abs_pow]

end TaylorRemainder2Bounds

/-! ### 3. Second-order Fermat extremum Hessian comparison -/

section LocalExtremumHessian

private lemma hasDerivAt_quadratic (c₀ c₁ c₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2) (c₁ + 2 * c₂ * t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) c₁ t := by
    simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
  have hd2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (2 * c₂ * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul c₂ using 1; ring
  exact hd1.fun_add hd2

/-- **1D second-derivative Fermat test (local minimum)**: if `f : ℝ → ℝ` is differentiable near
`x₀`, `deriv f` is differentiable at `x₀`, and `f` attains a local minimum at `x₀`, then
`0 ≤ deriv (deriv f) x₀`. -/
theorem second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hf₁ : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x) (hf₂ : DifferentiableAt ℝ (deriv f) x₀)
    (hmin : IsLocalMin f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hlt
  push Not at hlt
  have hderiv0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hslope : Tendsto (slope (deriv f) x₀) (𝓝[≠] x₀) (𝓝 (deriv (deriv f) x₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hf₂.hasDerivAt
  have hneg_ev : ∀ᶠ x in 𝓝[>] x₀, deriv f x < 0 := by
    have hle : 𝓝[>] x₀ ≤ 𝓝[≠] x₀ := nhdsWithin_mono x₀ fun _ hy ↦ ne_of_gt hy
    filter_upwards [(hslope.mono_left hle).eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with
      x hx hxgt
    have hpos : 0 < x - x₀ := sub_pos.mpr hxgt
    rw [slope_def_field, hderiv0, sub_zero, div_lt_iff₀ hpos, zero_mul] at hx
    exact hx
  obtain ⟨δ₁, hδ₁, hdiff_ball⟩ := Metric.eventually_nhds_iff.mp hf₁
  obtain ⟨δ₂, hδ₂, hmin_ball⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨δ₃, hδ₃, hneg_Ioo⟩ := Metric.mem_nhdsWithin_iff.mp hneg_ev
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let x : ℝ := x₀ + δ / 2
  have hxgt : x₀ < x := by dsimp [x]; linarith
  have hdiff_Icc : ∀ z ∈ Set.Icc x₀ x, DifferentiableAt ℝ f z := fun z hz ↦ by
    apply hdiff_ball
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    have h1 : z - x₀ ≤ δ / 2 := by dsimp [x] at hz; linarith [hz.2]
    linarith [min_le_left δ₁ (min δ₂ δ₃)]
  have hneg_on : ∀ z ∈ Set.Ioo x₀ x, deriv f z < 0 := fun z hz ↦ by
    refine hneg_Ioo ⟨?_, hz.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
    have h1 : z - x₀ < δ / 2 := by dsimp [x] at hz; linarith [hz.2]
    linarith [(min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)]
  have hfx : f x₀ ≤ f x := by
    apply hmin_ball
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxgt)]
    have h1 : x - x₀ = δ / 2 := by dsimp [x]; ring
    linarith [(min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃)]
  obtain ⟨c, hc, hslope_eq⟩ := exists_deriv_eq_slope f hxgt
    (fun z hz ↦ (hdiff_Icc z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hdiff_Icc z (Set.Ioo_subset_Icc_self hz)).differentiableWithinAt)
  have hnonneg : 0 ≤ (f x - f x₀) / (x - x₀) :=
    div_nonneg (sub_nonneg.mpr hfx) (sub_pos.mpr hxgt).le
  linarith [hneg_on c hc]

/-- **1D second-derivative Fermat test (local maximum)**: if `f : ℝ → ℝ` is differentiable near
`x₀`, `deriv f` is differentiable at `x₀`, and `f` attains a local maximum at `x₀`, then
`deriv (deriv f) x₀ ≤ 0`. -/
theorem second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf₁ : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x) (hf₂ : DifferentiableAt ℝ (deriv f) x₀)
    (hmax : IsLocalMax f x₀) : deriv (deriv f) x₀ ≤ 0 := by
  have hneg_deriv : deriv (-f) = fun y ↦ -deriv f y := funext fun _ ↦ deriv.neg
  have hnn := second_deriv_nonneg_of_isLocalMin (hf₁.mono fun _ hx ↦ hx.neg)
    (by rw [hneg_deriv]; exact hf₂.neg) hmax.neg
  rw [hneg_deriv] at hnn
  have h2 : deriv (fun y ↦ -deriv f y) x₀ = -deriv (deriv f) x₀ := deriv.neg
  linarith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of the directional first derivative `s ↦ fderiv ℝ f (x₀ + s • d) d` along an affine
line. -/
theorem hasDerivAt_fderiv_comp_line {f : E → F} {x₀ d : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (x₀ + t • d)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x₀ + s • d) d)
      (fderiv ℝ (fderiv ℝ f) (x₀ + t • d) d d) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x₀
  simpa [Function.comp_def] using
    (ContinuousLinearMap.apply ℝ F d).hasFDerivAt.comp_hasDerivAt t
      (hf.hasFDerivAt.comp_hasDerivAt t hline)

/-- Identification of the second derivative of the 1D slice `s ↦ f (x₀ + s • d)` with the
directional second Fréchet derivative `fderiv ℝ (fderiv ℝ f) (x₀ + t • d) d d`. -/
theorem fderiv_two_eq_deriv_deriv_comp_line {f : E → F} {x₀ d : E} {t : ℝ}
    (hf₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (x₀ + s • d))
    (hf₂ : DifferentiableAt ℝ (fderiv ℝ f) (x₀ + t • d)) :
    fderiv ℝ (fderiv ℝ f) (x₀ + t • d) d d =
      deriv (deriv (fun s : ℝ ↦ f (x₀ + s • d))) t := by
  have hev : deriv (fun s : ℝ ↦ f (x₀ + s • d)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ fderiv ℝ f (x₀ + s • d) d :=
    hf₁.mono fun _ hs ↦ hs.deriv_comp_add_smul
  rw [hev.deriv_eq, (hasDerivAt_fderiv_comp_line hf₂).deriv]

/-- **Directional Hessian of a locally quadratic slice**: if `ψ : E → ℝ` is `C²` at `x₀` and
`ψ (x₀ + t • d) = c₀ + c₁ * t + c₂ * t ^ 2` for `t` near `0`, then
`fderiv ℝ (fderiv ℝ ψ) x₀ d d = 2 * c₂`. -/
theorem fderiv_two_eq_of_comp_line_quadratic {ψ : E → ℝ} {x₀ d : E} {c₀ c₁ c₂ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x₀)
    (hline : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (x₀ + t • d) = c₀ + c₁ * t + c₂ * t ^ 2) :
    fderiv ℝ (fderiv ℝ ψ) x₀ d d = 2 * c₂ := by
  have h0 : Tendsto (fun s : ℝ ↦ x₀ + s • d) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
    have hc : ContinuousAt (fun s : ℝ ↦ x₀ + s • d) 0 := (by fun_prop : Continuous _).continuousAt
    simpa only [ContinuousAt, zero_smul, add_zero] using hc
  have h2 := fderiv_two_eq_deriv_deriv_comp_line
    (h0.eventually (contDiffAt_two_eventually_differentiableAt hψ))
    (by simpa using contDiffAt_two_differentiableAt_fderiv hψ)
  simp only [zero_smul, add_zero] at h2
  have heq : (fun t : ℝ ↦ ψ (x₀ + t • d)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 :=
    hline
  have hderiv_poly : deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2) =
      fun t : ℝ ↦ c₁ + 2 * c₂ * t := funext fun t ↦ (hasDerivAt_quadratic c₀ c₁ c₂ t).deriv
  have hpoly2 : HasDerivAt (fun t : ℝ ↦ c₁ + 2 * c₂ * t) (2 * c₂) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂)).const_add c₁
  rw [h2, heq.deriv.deriv_eq, hderiv_poly, hpoly2.deriv]

/-- **First-order Fermat equality at a local extremum of `u - ψ`**: if `u` and `ψ` are Fréchet
differentiable at `x₀` and `u - ψ` attains a local extremum at `x₀`, then
`fderiv ℝ u x₀ = fderiv ℝ ψ x₀`. -/
theorem fderiv_eq_of_isLocalExtr {u ψ : E → ℝ} {x₀ : E}
    (hu : DifferentiableAt ℝ u x₀) (hψ : DifferentiableAt ℝ ψ x₀)
    (hextr : IsLocalExtr (fun x ↦ u x - ψ x) x₀) :
    fderiv ℝ u x₀ = fderiv ℝ ψ x₀ := by
  have hzero : fderiv ℝ (fun x ↦ u x - ψ x) x₀ = 0 := hextr.fderiv_eq_zero
  rw [fderiv_fun_sub hu hψ, sub_eq_zero] at hzero
  exact hzero

/-- **Multivariate Hessian comparison at a local minimum** under minimal differentiability
hypotheses: if `u - ψ` attains a local minimum at `x₀`, `u` and `ψ` are differentiable near `x₀`,
and `fderiv ℝ u`, `fderiv ℝ ψ` are differentiable at `x₀`, then
`fderiv ℝ (fderiv ℝ ψ) x₀ d d ≤ fderiv ℝ (fderiv ℝ u) x₀ d d` for all `d : E`. -/
theorem fderiv_two_le_of_isLocalMin_of_differentiableAt {u ψ : E → ℝ} {x₀ : E}
    (hu₁ : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ u x) (hu₂ : DifferentiableAt ℝ (fderiv ℝ u) x₀)
    (hψ₁ : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ ψ x) (hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x₀)
    (hmin : IsLocalMin (fun x ↦ u x - ψ x) x₀) :
    ∀ d : E, fderiv ℝ (fderiv ℝ ψ) x₀ d d ≤ fderiv ℝ (fderiv ℝ u) x₀ d d := by
  intro d
  let g : ℝ → ℝ := fun t ↦ u (x₀ + t • d) - ψ (x₀ + t • d)
  have h0 : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
    have hc : ContinuousAt (fun t : ℝ ↦ x₀ + t • d) 0 := (by fun_prop : Continuous _).continuousAt
    simpa only [ContinuousAt, zero_smul, add_zero] using hc
  have hu_line := h0.eventually hu₁
  have hψ_line := h0.eventually hψ₁
  have hg_diff₁ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t := by
    filter_upwards [hu_line, hψ_line] with t hut hψt
    have hlt : DifferentiableAt ℝ (fun s : ℝ ↦ x₀ + s • d) t := by fun_prop
    exact (hut.comp t hlt).sub (hψt.comp t hlt)
  have hg_deriv_ev : deriv g =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ u (x₀ + t • d) d - fderiv ℝ ψ (x₀ + t • d) d := by
    filter_upwards [hu_line, hψ_line] with t hut hψt
    have hlt : DifferentiableAt ℝ (fun s : ℝ ↦ x₀ + s • d) t := by fun_prop
    have hd1 : HasDerivAt (fun s : ℝ ↦ u (x₀ + s • d)) (fderiv ℝ u (x₀ + t • d) d) t := by
      rw [← hut.deriv_comp_add_smul]; exact (hut.comp t hlt).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ ψ (x₀ + s • d)) (fderiv ℝ ψ (x₀ + t • d) d) t := by
      rw [← hψt.deriv_comp_add_smul]; exact (hψt.comp t hlt).hasDerivAt
    exact (hd1.fun_sub hd2).deriv
  have hg_deriv2 : HasDerivAt (deriv g)
      (fderiv ℝ (fderiv ℝ u) x₀ d d - fderiv ℝ (fderiv ℝ ψ) x₀ d d) 0 := by
    have hdu := hasDerivAt_fderiv_comp_line (t := (0 : ℝ)) (d := d) (by simpa using hu₂)
    have hdψ := hasDerivAt_fderiv_comp_line (t := (0 : ℝ)) (d := d) (by simpa using hψ₂)
    simpa using (hdu.fun_sub hdψ).congr_of_eventuallyEq hg_deriv_ev
  have hg_min : IsLocalMin g 0 := by
    simpa only [IsLocalMin, IsMinFilter, g, zero_smul, add_zero] using h0.eventually hmin
  have hnn := second_deriv_nonneg_of_isLocalMin hg_diff₁ hg_deriv2.differentiableAt hg_min
  rw [hg_deriv2.deriv] at hnn
  linarith

/-- **Multivariate Hessian comparison at a local minimum** for `C²` functions: if `u` and `ψ` are
`C²` at `x₀` and `u - ψ` attains a local minimum at `x₀`, then
`fderiv ℝ (fderiv ℝ ψ) x₀ d d ≤ fderiv ℝ (fderiv ℝ u) x₀ d d` for all `d : E`. -/
theorem fderiv_two_le_of_isLocalMin {u ψ : E → ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ 2 u x₀) (hψ : ContDiffAt ℝ 2 ψ x₀)
    (hmin : IsLocalMin (fun x ↦ u x - ψ x) x₀) :
    ∀ d : E, fderiv ℝ (fderiv ℝ ψ) x₀ d d ≤ fderiv ℝ (fderiv ℝ u) x₀ d d :=
  fderiv_two_le_of_isLocalMin_of_differentiableAt
    (contDiffAt_two_eventually_differentiableAt hu) (contDiffAt_two_differentiableAt_fderiv hu)
    (contDiffAt_two_eventually_differentiableAt hψ) (contDiffAt_two_differentiableAt_fderiv hψ) hmin

/-- **Multivariate Hessian comparison at a local maximum** under minimal differentiability
hypotheses: if `u - ψ` attains a local maximum at `x₀`, then
`fderiv ℝ (fderiv ℝ u) x₀ d d ≤ fderiv ℝ (fderiv ℝ ψ) x₀ d d` for all `d : E`. -/
theorem fderiv_two_le_of_isLocalMax_of_differentiableAt {u ψ : E → ℝ} {x₀ : E}
    (hu₁ : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ u x) (hu₂ : DifferentiableAt ℝ (fderiv ℝ u) x₀)
    (hψ₁ : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ ψ x) (hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x₀)
    (hmax : IsLocalMax (fun x ↦ u x - ψ x) x₀) :
    ∀ d : E, fderiv ℝ (fderiv ℝ u) x₀ d d ≤ fderiv ℝ (fderiv ℝ ψ) x₀ d d :=
  fderiv_two_le_of_isLocalMin_of_differentiableAt hψ₁ hψ₂ hu₁ hu₂
    (hmax.mono fun _ hx ↦ by linarith)

/-- **Multivariate Hessian comparison at a local maximum** for `C²` functions: if `u` and `ψ` are
`C²` at `x₀` and `u - ψ` attains a local maximum at `x₀`, then
`fderiv ℝ (fderiv ℝ u) x₀ d d ≤ fderiv ℝ (fderiv ℝ ψ) x₀ d d` for all `d : E`. -/
theorem fderiv_two_le_of_isLocalMax {u ψ : E → ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ 2 u x₀) (hψ : ContDiffAt ℝ 2 ψ x₀)
    (hmax : IsLocalMax (fun x ↦ u x - ψ x) x₀) :
    ∀ d : E, fderiv ℝ (fderiv ℝ u) x₀ d d ≤ fderiv ℝ (fderiv ℝ ψ) x₀ d d :=
  fderiv_two_le_of_isLocalMax_of_differentiableAt
    (contDiffAt_two_eventually_differentiableAt hu) (contDiffAt_two_differentiableAt_fderiv hu)
    (contDiffAt_two_eventually_differentiableAt hψ) (contDiffAt_two_differentiableAt_fderiv hψ) hmax

end LocalExtremumHessian

/-! ### 4. Symmetric second differences and 1D quadratic slice interpolants -/

section SymmetricSecondDiffAndQuadSlice

private lemma sixth_mul_cube_le {C₃ h r : ℝ} (hC₃ : 0 ≤ C₃) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hh : 0 < h) : (1 / 6 : ℝ) * C₃ * r ^ 3 * h ≤ (1 / 6 : ℝ) * C₃ * h := by
  have hr3 : r ^ 3 ≤ 1 := (pow_le_pow_left₀ hr0 hr1 3).trans_eq (one_pow 3)
  calc (1 / 6 : ℝ) * C₃ * r ^ 3 * h ≤ (1 / 6 : ℝ) * C₃ * 1 * h := by gcongr
    _ = (1 / 6 : ℝ) * C₃ * h := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sharp $C^3$ symmetric second-difference error estimate**: if `u : E → ℝ` is `C³` with
`‖D³u(z)‖ ≤ C₃` everywhere and `h > 0`, then
`|(1 / 2) * D²u(x₀)(d, d) - (u(x₀ + h • d) + u(x₀ - h • d) - 2 * u(x₀)) / (2 * h ^ 2)|`
is at most `(1 / 6) * C₃ * ‖d‖ ^ 3 * h`. -/
theorem abs_half_fderiv_two_sub_second_diff_le {u : E → ℝ} {C₃ : ℝ}
    (hu : ContDiff ℝ 3 u)
    (hC₃ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ C₃)
    (x₀ d : E) {h : ℝ} (hh : 0 < h) :
    |(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) x₀ d d -
        (u (x₀ + h • d) + u (x₀ - h • d) - 2 * u x₀) / (2 * h ^ 2)| ≤
      (1 / 6 : ℝ) * C₃ * ‖d‖ ^ 3 * h := by
  have hpos := eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real u x₀ (h • d)
  have hneg := eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real u x₀ (-(h • d))
  rw [← sub_eq_add_neg] at hneg
  have hsum : u (x₀ + h • d) + u (x₀ - h • d) - 2 * u x₀ =
      h ^ 2 * fderiv ℝ (fderiv ℝ u) x₀ d d +
        taylorRemainder2 u x₀ (h • d) + taylorRemainder2 u x₀ (-(h • d)) := by
    rw [hpos, hneg]
    simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul]
    ring
  have hident : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) x₀ d d -
      (u (x₀ + h • d) + u (x₀ - h • d) - 2 * u x₀) / (2 * h ^ 2) =
      -(taylorRemainder2 u x₀ (h • d) + taylorRemainder2 u x₀ (-(h • d))) / (2 * h ^ 2) := by
    rw [hsum]; field_simp [hh.ne']; ring
  have hr1 : |taylorRemainder2 u x₀ (h • d)| ≤ (1 / 6 : ℝ) * C₃ * (h * ‖d‖) ^ 3 := by
    simpa [Real.norm_eq_abs, norm_smul, abs_of_pos hh] using
      norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le hu hC₃ x₀ (h • d)
  have hr2 : |taylorRemainder2 u x₀ (-(h • d))| ≤ (1 / 6 : ℝ) * C₃ * (h * ‖d‖) ^ 3 := by
    simpa [Real.norm_eq_abs, norm_neg, norm_smul, abs_of_pos hh] using
      norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le hu hC₃ x₀ (-(h • d))
  rw [hident, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * h ^ 2)]
  calc |taylorRemainder2 u x₀ (h • d) + taylorRemainder2 u x₀ (-(h • d))| / (2 * h ^ 2)
      ≤ (|taylorRemainder2 u x₀ (h • d)| + |taylorRemainder2 u x₀ (-(h • d))|) / (2 * h ^ 2) := by
        gcongr; exact abs_add_le _ _
    _ ≤ ((1 / 6 : ℝ) * C₃ * (h * ‖d‖) ^ 3 + (1 / 6 : ℝ) * C₃ * (h * ‖d‖) ^ 3) / (2 * h ^ 2) := by
        gcongr
    _ = (1 / 6 : ℝ) * C₃ * ‖d‖ ^ 3 * h := by field_simp [hh.ne']; ring

/-- One-sided upper bound on `(1 / 2) * D²u(x₀)(d, d)` by the symmetric second difference plus
`(1 / 6) * C₃ * h` for directions `‖d‖ ≤ 1`. -/
theorem half_fderiv_two_le_second_diff_add_of_norm_fderiv_three_le {u : E → ℝ} {C₃ : ℝ}
    (hu : ContDiff ℝ 3 u)
    (hC₃ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ C₃)
    (x₀ : E) {d : E} (hd : ‖d‖ ≤ 1) {h : ℝ} (hh : 0 < h) :
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) x₀ d d ≤
      (u (x₀ + h • d) + u (x₀ - h • d) - 2 * u x₀) / (2 * h ^ 2) + (1 / 6 : ℝ) * C₃ * h := by
  have hC₃_nn : 0 ≤ C₃ := (norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀)).trans (hC₃ x₀)
  have hupper := (abs_le.mp (abs_half_fderiv_two_sub_second_diff_le hu hC₃ x₀ d hh)).2
  linarith [sixth_mul_cube_le hC₃_nn (norm_nonneg d) hd hh]

/-- One-sided upper bound on the symmetric second difference by `(1 / 2) * D²u(x₀)(d, d)` plus
`(1 / 6) * C₃ * h` for directions `‖d‖ ≤ 1`. -/
theorem second_diff_le_half_fderiv_two_add_of_norm_fderiv_three_le {u : E → ℝ} {C₃ : ℝ}
    (hu : ContDiff ℝ 3 u)
    (hC₃ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ C₃)
    (x₀ : E) {d : E} (hd : ‖d‖ ≤ 1) {h : ℝ} (hh : 0 < h) :
    (u (x₀ + h • d) + u (x₀ - h • d) - 2 * u x₀) / (2 * h ^ 2) ≤
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) x₀ d d + (1 / 6 : ℝ) * C₃ * h := by
  have hC₃_nn : 0 ≤ C₃ := (norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀)).trans (hC₃ x₀)
  have hlower := (abs_le.mp (abs_half_fderiv_two_sub_second_diff_le hu hC₃ x₀ d hh)).1
  linarith [sixth_mul_cube_le hC₃_nn (norm_nonneg d) hd hh]

/-- Three-point quadratic slice interpolant of `w : E → ℝ` along `t ↦ x₀ + t • d` with step `h`
and curvature shift `2 * ε`: agrees with `w x₀` at `t = 0` and with `w (x₀ ± h • d) + ε * h ^ 2`
at `t = ±h` when `h ≠ 0`. -/
def quadSliceInterp (w : E → ℝ) (x₀ d : E) (h ε t : ℝ) : ℝ :=
  w x₀ + ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h)) * t +
    (1 / 2 : ℝ) * ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * t ^ 2

/-- Definitional unfolding of `ContDiff.quadSliceInterp`. -/
theorem quadSliceInterp_def (w : E → ℝ) (x₀ d : E) (h ε t : ℝ) :
    quadSliceInterp w x₀ d h ε t =
      w x₀ + ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h)) * t +
        (1 / 2 : ℝ) * ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * t ^ 2 := by
  rw [quadSliceInterp]

@[simp high, grind =]
theorem quadSliceInterp_zero (w : E → ℝ) (x₀ d : E) (h ε : ℝ) :
    quadSliceInterp w x₀ d h ε 0 = w x₀ := by
  simp [quadSliceInterp_def]

@[simp, grind =]
theorem quadSliceInterp_apply (w : E → ℝ) (x₀ d : E) (h ε t : ℝ) :
    quadSliceInterp w x₀ d h ε t =
      w x₀ + ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h)) * t +
        (1 / 2 : ℝ) * ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * t ^ 2 := by
  rw [quadSliceInterp]

/-- Evaluation of `ContDiff.quadSliceInterp` at the positive step `t = h` (`h ≠ 0`). -/
theorem quadSliceInterp_pos_step (w : E → ℝ) (x₀ d : E) {h : ℝ} (hh : h ≠ 0) (ε : ℝ) :
    quadSliceInterp w x₀ d h ε h = w (x₀ + h • d) + ε * h ^ 2 := by
  rw [quadSliceInterp_def]; field_simp [hh]; ring

/-- Evaluation of `ContDiff.quadSliceInterp` at the negative step `t = -h` (`h ≠ 0`). -/
theorem quadSliceInterp_neg_step (w : E → ℝ) (x₀ d : E) {h : ℝ} (hh : h ≠ 0) (ε : ℝ) :
    quadSliceInterp w x₀ d h ε (-h) = w (x₀ - h • d) + ε * h ^ 2 := by
  rw [quadSliceInterp_def]; field_simp [hh]; ring

/-- Taylor expansion of `ContDiff.quadSliceInterp` around any base point `t₀`. -/
theorem quadSliceInterp_add (w : E → ℝ) (x₀ d : E) (h ε t₀ s : ℝ) :
    quadSliceInterp w x₀ d h ε (t₀ + s) =
      quadSliceInterp w x₀ d h ε t₀ +
        ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h) +
          ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * t₀) * s +
        (1 / 2 : ℝ) * ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * s ^ 2 := by
  rw [quadSliceInterp_def, quadSliceInterp_def]; ring

/-- `ContDiff.quadSliceInterp` is `C^m` in `t` for every smoothness order `m`. -/
theorem contDiff_quadSliceInterp {m : WithTop ℕ∞} (w : E → ℝ) (x₀ d : E) (h ε : ℝ) :
    ContDiff ℝ m (quadSliceInterp w x₀ d h ε) := by
  rw [show quadSliceInterp w x₀ d h ε = fun t : ℝ ↦
      w x₀ + ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h)) * t +
        (1 / 2 : ℝ) * ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * t ^ 2 from
    funext fun t ↦ quadSliceInterp_def w x₀ d h ε t]
  fun_prop

/-- First derivative of `ContDiff.quadSliceInterp` at `t`. -/
theorem hasDerivAt_quadSliceInterp (w : E → ℝ) (x₀ d : E) (h ε t : ℝ) :
    HasDerivAt (quadSliceInterp w x₀ d h ε)
      ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h) +
        ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * t) t := by
  rw [show quadSliceInterp w x₀ d h ε = fun s : ℝ ↦
      w x₀ + ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h)) * s +
        (1 / 2 : ℝ) * ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε) * s ^ 2 from
    funext fun s ↦ quadSliceInterp_def w x₀ d h ε s]
  convert hasDerivAt_quadratic (w x₀) ((w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h))
    ((1 / 2 : ℝ) * ((w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε)) t using 1
  ring

/-- Second derivative of `ContDiff.quadSliceInterp` at any `t : ℝ`. -/
theorem deriv_deriv_quadSliceInterp (w : E → ℝ) (x₀ d : E) (h ε t : ℝ) :
    deriv (deriv (quadSliceInterp w x₀ d h ε)) t =
      (w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε := by
  let c₁ : ℝ := (w (x₀ + h • d) - w (x₀ - h • d)) / (2 * h)
  let c₂ : ℝ := (w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε
  have h1 : deriv (quadSliceInterp w x₀ d h ε) = fun s : ℝ ↦ c₁ + c₂ * s :=
    funext fun s ↦ (hasDerivAt_quadSliceInterp w x₀ d h ε s).deriv
  have h2 : HasDerivAt (fun s : ℝ ↦ c₁ + c₂ * s) c₂ t := by
    simpa using ((hasDerivAt_id t).const_mul c₂).const_add c₁
  rw [h1, h2.deriv]

/-- Second derivative of `ContDiff.quadSliceInterp` evaluated at `t = 0`. -/
theorem deriv_deriv_quadSliceInterp_zero (w : E → ℝ) (x₀ d : E) (h ε : ℝ) :
    deriv (deriv (quadSliceInterp w x₀ d h ε)) 0 =
      (w (x₀ + h • d) + w (x₀ - h • d) - 2 * w x₀) / h ^ 2 + 2 * ε :=
  deriv_deriv_quadSliceInterp w x₀ d h ε 0

end SymmetricSecondDiffAndQuadSlice

end ContDiff
