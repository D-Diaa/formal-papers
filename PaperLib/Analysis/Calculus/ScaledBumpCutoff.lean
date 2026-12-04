/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Scaled Radial Bump Cutoffs on Finite-Dimensional Euclidean Space

This module defines a canonical radial $C^\infty$ cutoff family on `EuclideanSpace ℝ (Fin d)`
by rescaling a unit radial bump function centered at the origin with inner radius `1` and outer
radius `2`, together with uniform inverse-radius bounds on its Lipschitz constant and first- and
second-order coordinate partial derivatives for radii `R ≥ 1`.

## Main definitions

* `PaperLib.Analysis.unitBump`: canonical radial smooth bump function centered at `0` on
  `EuclideanSpace ℝ (Fin d)` with inner radius `1` and outer radius `2`.
* `PaperLib.Analysis.scaledBump`: rescaled radial smooth bump cutoff `x ↦ unitBump d (R⁻¹ • x)`
  on `EuclideanSpace ℝ (Fin d)`.

## Main results

* `PaperLib.Analysis.unitBump_rIn`, `PaperLib.Analysis.unitBump_rOut`,
  `PaperLib.Analysis.scaledBump_apply`: radius and evaluation equations for `unitBump` and
  `scaledBump`.
* `PaperLib.Analysis.unitBump_deriv_bounds`: uniform global bounds on the first Fréchet derivative
  and second-order coordinate partial derivatives of `unitBump d`.
* `PaperLib.Analysis.scaledBump_nonneg`, `PaperLib.Analysis.scaledBump_le_one`,
  `PaperLib.Analysis.scaledBump_eq_one_of_norm_le`,
  `PaperLib.Analysis.scaledBump_eq_zero_of_notMem_ball`,
  `PaperLib.Analysis.contDiff_scaledBump`: range, unit-ball plateau, exterior vanishing, and
  arbitrary-order smoothness of `scaledBump R`.
* `PaperLib.Analysis.abs_scaledBump_sub_le`,
  `PaperLib.Analysis.abs_fderiv_scaledBump_single_le`,
  `PaperLib.Analysis.abs_second_fderiv_scaledBump_single_le`: quantitative `O(R⁻¹)` Lipschitz,
  first-order, and second-order coordinate derivative estimates.
* `PaperLib.Analysis.scaledBump_props`: combined summary of range, support, $C^2$-regularity,
  Lipschitz, and coordinate derivative estimates for `R ≥ 1`.

## References

* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  DOI: 10.1007/978-3-540-34514-5.
-/

public section

namespace PaperLib.Analysis

/-- Canonical radial smooth bump function on `EuclideanSpace ℝ (Fin d)` centered at `0`
with inner radius `1` and outer radius `2`. -/
@[expose] noncomputable def unitBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Inner radius of `unitBump d` equals `1`. -/
@[simp, grind =] lemma unitBump_rIn (d : ℕ) : (unitBump d).rIn = 1 := rfl

/-- Outer radius of `unitBump d` equals `2`. -/
@[simp, grind =] lemma unitBump_rOut (d : ℕ) : (unitBump d).rOut = 2 := rfl

/-- Rescaled radial smooth bump cutoff `x ↦ unitBump d (R⁻¹ • x)` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def scaledBump {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unitBump d (R⁻¹ • x)

/-- Evaluation formula for `scaledBump`. -/
@[simp, grind =] lemma scaledBump_apply {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledBump R x = unitBump d (R⁻¹ • x) := rfl

private lemma fderiv_scaledBump {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (scaledBump R) y = R⁻¹ • fderiv ℝ (fun z ↦ unitBump d z) (R⁻¹ • y) := by
  have hunit : DifferentiableAt ℝ (fun z ↦ unitBump d z) (R⁻¹ • y) :=
    (((unitBump d).contDiff (n := 1)).differentiable (by simp)) (R⁻¹ • y)
  have hcomp :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ unitBump d (R⁻¹ • x))
        ((fderiv ℝ (fun z ↦ unitBump d z) (R⁻¹ • y)).comp
          (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y :=
    hunit.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul R⁻¹)
  change fderiv ℝ (fun x ↦ unitBump d (R⁻¹ • x)) y = _
  rw [hcomp.fderiv]
  ext v
  simp

private lemma fderiv_unitBump_eq_zero_of_lt_norm {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : 2 < ‖y‖) : fderiv ℝ (fun z ↦ unitBump d z) y = 0 := by
  have hopen : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ :=
    Metric.isClosed_closedBall.isOpen_compl
  have hy_mem : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hev : (fun z ↦ unitBump d z) =ᶠ[nhds y] fun _ ↦ 0 := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hy_mem) fun z hz ↦ ?_
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    refine (unitBump d).zero_of_le_dist ?_
    simpa [unitBump_rOut, dist_zero_right] using hz.le
  simp [hev.fderiv_eq]

private lemma fderiv_unitBump_hasCompactSupport (d : ℕ) :
    HasCompactSupport (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun z ↦ unitBump d z) y) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  exact fderiv_unitBump_eq_zero_of_lt_norm hy

/-- Uniform global bounds on the first Fréchet derivative operator norm and second-order
coordinate partial derivatives of `unitBump d` on `EuclideanSpace ℝ (Fin d)`. -/
theorem unitBump_deriv_bounds (d : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y, ‖fderiv ℝ (fun z ↦ unitBump d z) y‖ ≤ M₁) ∧
      (∀ y (j k : Fin d),
        |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ unitBump d w) z (EuclideanSpace.single k 1))
          y (EuclideanSpace.single j 1)| ≤ M₂) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin d) ↦ unitBump d z) :=
    (unitBump d).contDiff
  have hcont1 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun z ↦ unitBump d z) y) :=
    hsmooth.continuous_fderiv (by simp)
  have hcpt1 : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun z ↦ unitBump d z) y) :=
    fderiv_unitBump_hasCompactSupport d
  obtain ⟨x₁, hx₁⟩ := hcont1.norm.exists_forall_ge_of_hasCompactSupport hcpt1.norm
  have h2_each : ∀ k : Fin d, ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ unitBump d w) z (EuclideanSpace.single k 1)) y‖ ≤ C := by
    intro k
    let gk : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      fderiv ℝ (fun w ↦ unitBump d w) z (EuclideanSpace.single k 1)
    have hgk_smooth : ContDiff ℝ (⊤ : ℕ∞) gk :=
      (hsmooth.fderiv_right (by simp)).clm_apply contDiff_const
    have hgk_cont : Continuous (fderiv ℝ gk) := hgk_smooth.continuous_fderiv (by simp)
    have hgk_cpt : HasCompactSupport (fderiv ℝ gk) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ?_
      intro y hy
      have hopen : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hev : gk =ᶠ[nhds y] fun _ ↦ 0 := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ ?_
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
        simp [gk, fderiv_unitBump_eq_zero_of_lt_norm hz]
      simp [hev.fderiv_eq]
    obtain ⟨xk, hxk⟩ := hgk_cont.norm.exists_forall_ge_of_hasCompactSupport hgk_cpt.norm
    exact ⟨‖fderiv ℝ gk xk‖, hxk⟩
  choose C₂ hC₂ using h2_each
  refine ⟨‖fderiv ℝ (fun z ↦ unitBump d z) x₁‖, ∑ k : Fin d, max (C₂ k) 0, norm_nonneg _,
    Finset.sum_nonneg fun k _ ↦ le_max_right _ _, hx₁, ?_⟩
  intro y j k
  have hle :=
    (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ unitBump d w) z (EuclideanSpace.single k 1)) y).le_opNorm
      (EuclideanSpace.single j (1 : ℝ))
  have hsingle : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hsingle, mul_one] at hle
  exact (hle.trans (hC₂ k y)).trans
    ((le_max_left (C₂ k) 0).trans
      (Finset.single_le_sum (fun m _ ↦ le_max_right (C₂ m) 0) (Finset.mem_univ k)))

/-- `scaledBump R y` is nonnegative. -/
theorem scaledBump_nonneg {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scaledBump R y :=
  (unitBump d).nonneg' _

/-- `scaledBump R y` is bounded above by `1`. -/
theorem scaledBump_le_one {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    scaledBump R y ≤ 1 :=
  (unitBump d).le_one

/-- `scaledBump R y = 1` on the closed ball of radius `R > 0`. -/
theorem scaledBump_eq_one_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ R) : scaledBump R y = 1 := by
  rw [scaledBump_apply]
  refine (unitBump d).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, unitBump_rIn, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hR.le)]
  calc
    R⁻¹ * ‖y‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hR.le)
    _ = 1 := inv_mul_cancel₀ hR.ne'

/-- `scaledBump R y = 0` outside the open ball `Metric.ball 0 (2 * R)` for `R > 0`. -/
theorem scaledBump_eq_zero_of_notMem_ball {d : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Metric.ball 0 (2 * R)) : scaledBump R y = 0 := by
  rw [scaledBump_apply]
  refine (unitBump d).zero_of_le_dist ?_
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
  rw [dist_zero_right, unitBump_rOut, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  calc
    2 = R⁻¹ * (2 * R) := by field_simp
    _ ≤ R⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hR.le)

/-- `scaledBump R` is `ContDiff ℝ n` for every regularity order `n : ℕ∞` and every `R : ℝ`. -/
theorem contDiff_scaledBump {d : ℕ} (n : ℕ∞) (R : ℝ) :
    ContDiff ℝ n (scaledBump (d := d) R) :=
  ((unitBump d).contDiff (n := n)).comp (contDiff_id.const_smul R⁻¹)

/-- Global Lipschitz estimate for `scaledBump R` with Lipschitz constant `M₁ / R` for `R > 0`. -/
theorem abs_scaledBump_sub_le {d : ℕ} {M₁ R : ℝ} (hR : 0 < R)
    (h1 : ∀ y, ‖fderiv ℝ (fun z ↦ unitBump d z) y‖ ≤ M₁)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |scaledBump R y₁ - scaledBump R y₂| ≤ (M₁ / R) * ‖y₁ - y₂‖ := by
  have hdiff : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ unitBump d z) :=
    ((unitBump d).contDiff (n := 1)).differentiable (by simp)
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ h1 z) (Set.mem_univ (R⁻¹ • y₂)) (Set.mem_univ (R⁻¹ • y₁))
  change |unitBump d (R⁻¹ • y₁) - unitBump d (R⁻¹ • y₂)| ≤ _
  rw [← Real.norm_eq_abs]
  refine hmvt.trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  ring

/-- Uniform `O(R⁻¹)` bound on first-order coordinate partial derivatives of `scaledBump R` for
`R > 0`. -/
theorem abs_fderiv_scaledBump_single_le {d : ℕ} {M₁ R : ℝ} (hR : 0 < R)
    (h1 : ∀ y, ‖fderiv ℝ (fun z ↦ unitBump d z) y‖ ≤ M₁)
    (y : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |fderiv ℝ (scaledBump R) y (EuclideanSpace.single k 1)| ≤ M₁ / R := by
  rw [fderiv_scaledBump]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  have hinv : |R⁻¹| = R⁻¹ := abs_of_nonneg (inv_nonneg.mpr hR.le)
  have hle : |fderiv ℝ (fun z ↦ unitBump d z) (R⁻¹ • y) (EuclideanSpace.single k 1)| ≤ M₁ := by
    have hnorm := (fderiv ℝ (fun z ↦ unitBump d z) (R⁻¹ • y)).le_opNorm
      (EuclideanSpace.single k (1 : ℝ))
    have hsingle : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      simp [PiLp.norm_single]
    rw [hsingle, mul_one, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (h1 (R⁻¹ • y))
  rw [hinv]
  calc
    R⁻¹ * |fderiv ℝ (fun z ↦ unitBump d z) (R⁻¹ • y) (EuclideanSpace.single k 1)| ≤ R⁻¹ * M₁ :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hR.le)
    _ = M₁ / R := by ring

/-- Uniform `O(R⁻¹)` bound on second-order coordinate partial derivatives of `scaledBump R` for
`R ≥ 1`. -/
theorem abs_second_fderiv_scaledBump_single_le {d : ℕ} {M₂ R : ℝ} (hR : 1 ≤ R)
    (h2 : ∀ y (j k : Fin d),
      |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ unitBump d w) z (EuclideanSpace.single k 1))
        y (EuclideanSpace.single j 1)| ≤ M₂)
    (y : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    |fderiv ℝ (fun z ↦ fderiv ℝ (scaledBump R) z (EuclideanSpace.single k 1))
      y (EuclideanSpace.single j 1)| ≤ M₂ / R := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let gk : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    fderiv ℝ (fun w ↦ unitBump d w) z (EuclideanSpace.single k 1)
  have hgk_smooth : ContDiff ℝ 1 gk :=
    (((unitBump d).contDiff (n := 2)).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hgk_diff : DifferentiableAt ℝ gk (R⁻¹ • y) :=
    (hgk_smooth.differentiable one_ne_zero) (R⁻¹ • y)
  have hcomp :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ R⁻¹ * gk (R⁻¹ • z))
        (R⁻¹ • ((fderiv ℝ gk (R⁻¹ • y)).comp
          (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) y :=
    (hgk_diff.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul R⁻¹)).const_mul R⁻¹
  have heq :
      (fun z ↦ fderiv ℝ (scaledBump R) z (EuclideanSpace.single k 1)) =
        fun z ↦ R⁻¹ * gk (R⁻¹ • z) := by
    ext z
    simp [gk, fderiv_scaledBump]
  rw [heq, hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, abs_mul]
  have hinv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  have hinv_abs : |R⁻¹| = R⁻¹ := abs_of_nonneg hinv_nn
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (h2 (R⁻¹ • y) j k)
  have hinv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  rw [hinv_abs]
  calc
    R⁻¹ * (R⁻¹ * |fderiv ℝ gk (R⁻¹ • y) (EuclideanSpace.single j 1)|)
        ≤ R⁻¹ * (R⁻¹ * M₂) := by
          gcongr
          exact h2 (R⁻¹ • y) j k
    _ = (R⁻¹ * R⁻¹) * M₂ := by ring
    _ ≤ (1 * R⁻¹) * M₂ := by gcongr
    _ = M₂ / R := by ring

/-- Combined quantitative properties of the rescaled radial cutoff `scaledBump R` for `R ≥ 1`. -/
theorem scaledBump_props {d : ℕ} {M₁ M₂ : ℝ}
    (h1 : ∀ y, ‖fderiv ℝ (fun z ↦ unitBump d z) y‖ ≤ M₁)
    (h2 : ∀ y (j k : Fin d),
      |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ unitBump d w) z (EuclideanSpace.single k 1))
        y (EuclideanSpace.single j 1)| ≤ M₂)
    {R : ℝ} (hR : 1 ≤ R) :
    (∀ (y : EuclideanSpace ℝ (Fin d)), 0 ≤ scaledBump R y ∧ scaledBump R y ≤ 1) ∧
    (∀ (y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ R → scaledBump R y = 1) ∧
    (∀ (y : EuclideanSpace ℝ (Fin d)), y ∉ Metric.ball 0 (2 * R) → scaledBump R y = 0) ∧
    ContDiff ℝ 2 (scaledBump (d := d) R) ∧
    (∀ (y₁ y₂ : EuclideanSpace ℝ (Fin d)),
      |scaledBump R y₁ - scaledBump R y₂| ≤ (M₁ / R) * ‖y₁ - y₂‖) ∧
    (∀ y (k : Fin d), |fderiv ℝ (scaledBump R) y (EuclideanSpace.single k 1)| ≤ M₁ / R) ∧
    (∀ y (j k : Fin d),
      |fderiv ℝ (fun z ↦ fderiv ℝ (scaledBump R) z (EuclideanSpace.single k 1))
        y (EuclideanSpace.single j 1)| ≤ M₂ / R) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨fun y ↦ ⟨scaledBump_nonneg R y, scaledBump_le_one R y⟩,
    fun y hy ↦ scaledBump_eq_one_of_norm_le hR_pos hy,
    fun y hy ↦ scaledBump_eq_zero_of_notMem_ball hR_pos hy,
    contDiff_scaledBump 2 R,
    fun y₁ y₂ ↦ abs_scaledBump_sub_le hR_pos h1 y₁ y₂,
    fun y k ↦ abs_fderiv_scaledBump_single_le hR_pos h1 y k,
    fun y j k ↦ abs_second_fderiv_scaledBump_single_le hR h2 y j k⟩

example :
    scaledBump 1 (0 : EuclideanSpace ℝ (Fin 1)) = 1 ∧
      scaledBump 1 (EuclideanSpace.single (0 : Fin 1) 3) = 0 := by
  refine ⟨scaledBump_eq_one_of_norm_le zero_lt_one (by simp),
    scaledBump_eq_zero_of_notMem_ball zero_lt_one ?_⟩
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (3 : ℝ)‖ = 3 := by
    simp [PiLp.norm_single]
  rw [Metric.mem_ball, dist_zero_right, hnorm]
  norm_num

end PaperLib.Analysis
