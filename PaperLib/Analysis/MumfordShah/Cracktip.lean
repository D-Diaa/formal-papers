/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The Planar Mumford–Shah Cracktip Pair

Formalization of the Bonnet–David / De Giorgi cracktip pair `(u_*, K_*)` in the complex plane `ℂ`,
given by the nonpositive real half-line `K_* = (-∞, 0] × {0}` and the harmonic square-root
function `u_*(r cos θ, r sin θ) = √(2 / π) √r sin(θ / 2)` for `r > 0`, `-π < θ < π`.

## Main declarations

- `MeasureTheory.cracktipSet`: the crack set `Complex.slitPlaneᶜ = {z : ℂ | z.im = 0 ∧ z.re ≤ 0}`,
  together with `cracktipSet_eq_nonpos_real` and `isClosed_cracktipSet`.
- `MeasureTheory.cracktipFun`: the cracktip function
  `z ↦ Real.sqrt (2 / Real.pi) * (z ^ (1 / 2 : ℂ)).im`, together with polar formulas
  `cracktipFun_eq_polar` and `cracktipFun_polar_cos_sin`.
- `MeasureTheory.contDiffOn_cracktipFun`, `MeasureTheory.hasFDerivAt_cracktipFun`,
  `MeasureTheory.norm_fderiv_cracktipFun_sq`: smoothness on `cracktipSetᶜ`, explicit real Fréchet
  derivative, and exact gradient identity `‖∇u_*(z)‖² = (2π‖z‖)⁻¹`.
- `MeasureTheory.isNormalizedSet_cracktipSet`,
  `MeasureTheory.hausdorffMeasure_cracktipSet_inter_ball`,
  `MeasureTheory.dirichletEnergyOn_cracktipFun_ball`,
  `MeasureTheory.mumfordShahEnergy_cracktip_ball`, `MeasureTheory.isMSAdmissible_cracktip`:
  normalization, exact ball energy calculations `∫_{B_R \ K_*} ‖∇u_*‖² = R` and
  `μH[1] (K_* ∩ B_R) = R`, and Mumford–Shah admissibility.
- `MeasureTheory.cracktip_selfSimilar`: invariance of `(u_*, K_*)` under Mumford–Shah rescaling
  centered at `0` at any scale `r > 0`.
- Positive and negative witnesses: `cracktipFun_one`, `cracktipFun_I`, `zero_mem_cracktipSet`,
  `neg_one_mem_cracktipSet`, `one_notMem_cracktipSet`, `I_notMem_cracktipSet`.
-/

public section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal MeasureTheory NNReal

/-! ### Cracktip set and function definitions -/

/-- The planar cracktip crack set `K_* = (-∞, 0] × {0} ⊆ ℂ`, defined as the complement of the
principal complex slit plane `Complex.slitPlane`. -/
def cracktipSet : Set ℂ :=
  Complex.slitPlaneᶜ

/-- Definitional unfolding of `MeasureTheory.cracktipSet`. -/
theorem cracktipSet_def : cracktipSet = Complex.slitPlaneᶜ := by
  rfl

@[simp, grind =]
theorem mem_cracktipSet_iff {z : ℂ} : z ∈ cracktipSet ↔ z.im = 0 ∧ z.re ≤ 0 := by
  rw [cracktipSet_def, mem_compl_iff, Complex.mem_slitPlane_iff]
  push Not
  exact and_comm

@[simp]
theorem cracktipSet_compl : cracktipSetᶜ = Complex.slitPlane := by
  rw [cracktipSet_def, compl_compl]

/-- The cracktip set coincides with the nonpositive real axis `{z : ℂ | z.im = 0 ∧ z.re ≤ 0}`. -/
theorem cracktipSet_eq_nonpos_real : cracktipSet = {z : ℂ | z.im = 0 ∧ z.re ≤ 0} := by
  ext z; exact mem_cracktipSet_iff

/-- The cracktip set is closed in `ℂ`. -/
theorem isClosed_cracktipSet : IsClosed cracktipSet := by
  rw [cracktipSet_def]
  exact Complex.isOpen_slitPlane.isClosed_compl

/-- The planar cracktip function `u_*(z) = √(2 / π) Im(z ^ (1 / 2))` on `ℂ`, coinciding in polar
coordinates `z = r e^{iθ}` (`r > 0`, `-π < θ < π`) with `√(2 / π) √r sin(θ / 2)`. -/
noncomputable def cracktipFun (z : ℂ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (z ^ (1 / 2 : ℂ)).im

/-- Definitional unfolding of `MeasureTheory.cracktipFun`. -/
theorem cracktipFun_def :
    cracktipFun = fun z : ℂ ↦ Real.sqrt (2 / Real.pi) * (z ^ (1 / 2 : ℂ)).im := by
  rfl

@[simp, grind =]
theorem cracktipFun_apply (z : ℂ) :
    cracktipFun z = Real.sqrt (2 / Real.pi) * (z ^ (1 / 2 : ℂ)).im := by
  rfl

/-- At the origin, the cracktip function vanishes. -/
theorem cracktipFun_zero : cracktipFun 0 = 0 := by
  rw [cracktipFun_apply, Complex.zero_cpow (by norm_num), Complex.zero_im, mul_zero]

/-! ### Polar coordinate representations -/

/-- Polar representation of `MeasureTheory.cracktipFun` using `Complex.exp`. -/
theorem cracktipFun_eq_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    cracktipFun ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      Real.sqrt (2 / Real.pi) * Real.sqrt r * Real.sin (θ / 2) := by
  have hcos : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
  have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
    rw [hcos]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [cracktipFun_apply, hhalf, Complex.cpow_ofReal_im, hnorm, harg, ← Real.sqrt_eq_rpow,
    mul_assoc, mul_one_div]

/-- Polar representation of `MeasureTheory.cracktipFun` in `(r cos θ, r sin θ)` form. -/
theorem cracktipFun_polar_cos_sin {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    cracktipFun ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      Real.sqrt (2 / Real.pi) * Real.sqrt r * Real.sin (θ / 2) := by
  have hcos : (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hcos]
  exact cracktipFun_eq_polar hr hθ

/-! ### Smoothness and exact gradient norm -/

/-- `MeasureTheory.cracktipFun` is `C^∞` on `cracktipSetᶜ = Complex.slitPlane`. -/
theorem contDiffOn_cracktipFun : ContDiffOn ℝ ⊤ cracktipFun cracktipSetᶜ := by
  rw [cracktipSet_compl]
  intro z hz
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) z :=
    analyticAt_id.cpow analyticAt_const hz
  have hpowR : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) z :=
    hpow.restrictScalars.contDiffAt
  have him : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ (w ^ (1 / 2 : ℂ)).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z hpowR
  have hfun : cracktipFun = fun w : ℂ ↦ Real.sqrt (2 / Real.pi) * (w ^ (1 / 2 : ℂ)).im :=
    cracktipFun_def
  rw [hfun]
  exact (contDiffAt_const.mul him).contDiffWithinAt

/-- Explicit real Fréchet derivative of `MeasureTheory.cracktipFun` away from the crack set. -/
theorem hasFDerivAt_cracktipFun {z : ℂ} (hz : z ∈ cracktipSetᶜ) :
    HasFDerivAt cracktipFun
      (Real.sqrt (2 / Real.pi) •
        (Complex.imCLM.comp
          ((((1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ))) •
            ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) z := by
  rw [cracktipSet_compl] at hz
  have hcpow : HasFDerivAt (fun w : ℂ ↦ w ^ (1 / 2 : ℂ))
      (((1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ))) • ContinuousLinearMap.id ℂ ℂ) z := by
    have h := (hasFDerivAt_id z).cpow (hasFDerivAt_const (1 / 2 : ℂ) z) hz
    rw [smul_zero, add_zero, show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num] at h
    exact h
  have him : HasFDerivAt (fun w : ℂ ↦ (w ^ (1 / 2 : ℂ)).im)
      (Complex.imCLM.comp
        ((((1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ))) •
          ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z :=
    Complex.imCLM.hasFDerivAt.comp z (hcpow.restrictScalars ℝ)
  have hfun : cracktipFun = Real.sqrt (2 / Real.pi) • (fun w : ℂ ↦ (w ^ (1 / 2 : ℂ)).im) := by
    ext w
    simp [cracktipFun_apply, smul_eq_mul]
  rw [hfun]
  exact him.const_smul (Real.sqrt (2 / Real.pi))

/-- Exact squared norm of the gradient of `MeasureTheory.cracktipFun` on `cracktipSetᶜ`:
`‖∇u_*(z)‖² = (2 π ‖z‖)⁻¹`. -/
theorem norm_fderiv_cracktipFun_sq {z : ℂ} (hz : z ∈ cracktipSetᶜ) :
    ‖fderiv ℝ cracktipFun z‖ ^ 2 = (2 * Real.pi * ‖z‖)⁻¹ := by
  have hzslit : z ∈ Complex.slitPlane := cracktipSet_compl ▸ hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hzslit
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set a : ℝ := Real.sqrt (2 / Real.pi)
  set c : ℂ := (1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ))
  set L : ℂ →L[ℝ] ℝ :=
    a • (Complex.imCLM.comp ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))
  have hL : fderiv ℝ cracktipFun z = L := (hasFDerivAt_cracktipFun hz).fderiv
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hLap : ∀ w : ℂ, L w = a * (c * w).im := fun w ↦ by
    simp [L, smul_eq_mul]
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Complex.cpow_def_of_ne_zero hz0]
    exact Complex.exp_ne_zero _
  have hcnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hnorm_le : ‖L‖ ≤ a * ‖c‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (mul_nonneg ha0 (norm_nonneg c)) fun w ↦ ?_
    rw [hLap w, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha0]
    calc
      a * |(c * w).im| ≤ a * ‖c * w‖ := by
        gcongr
        exact Complex.abs_im_le_norm (c * w)
      _ = a * ‖c‖ * ‖w‖ := by rw [norm_mul, mul_assoc]
  have hle_norm : a * ‖c‖ ≤ ‖L‖ := by
    let w₀ : ℂ := Complex.I * star c
    have hw₀ : ‖w₀‖ = ‖c‖ := by
      simp [w₀]
    have hLw₀ : L w₀ = a * ‖c‖ ^ 2 := by
      rw [hLap w₀]
      have hmul : c * w₀ = Complex.I * ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [w₀]
        rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmul, Complex.mul_im]
      simp [-Complex.ofReal_pow]
    have hbound : |L w₀| ≤ ‖L‖ * ‖w₀‖ := L.le_opNorm w₀
    rw [hLw₀, hw₀, abs_of_nonneg (mul_nonneg ha0 (sq_nonneg ‖c‖)), sq, ← mul_assoc] at hbound
    exact le_of_mul_le_mul_right hbound hcnorm_pos
  have hnormL : ‖L‖ = a * ‖c‖ := le_antisymm hnorm_le hle_norm
  have hc_norm : ‖c‖ = (1 / 2 : ℝ) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
    have hhalf : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [show c = (1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ)) from rfl, norm_mul, hhalf,
      Complex.norm_cpow_real]
    norm_num
  have hpow2 : (‖z‖ ^ (-(1 / 2 : ℝ))) ^ 2 = ‖z‖⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hznorm.le]
    norm_num
    exact Real.rpow_neg_one ‖z‖
  rw [hL, hnormL, hc_norm, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpow2]
  field_simp [Real.pi_pos.ne', hznorm.ne']

/-! ### Hausdorff measure, normalization, and Dirichlet energy on balls -/

/-- Exact `1`-dimensional Hausdorff measure of `cracktipSet ∩ Metric.ball 0 R` for any `R : ℝ`. -/
theorem hausdorffMeasure_cracktipSet_inter_ball (R : ℝ) :
    μH[1] (cracktipSet ∩ Metric.ball (0 : ℂ) R) = ENNReal.ofReal R := by
  by_cases hR : 0 < R
  · have heq : cracktipSet ∩ Metric.ball (0 : ℂ) R = Complex.ofReal '' Set.Ioc (-R) 0 := by
      ext z
      simp only [mem_inter_iff, mem_cracktipSet_iff, Metric.mem_ball, dist_zero_right, mem_image,
        mem_Ioc]
      constructor
      · rintro ⟨⟨him, hre⟩, hnorm⟩
        refine ⟨z.re, ⟨?_, hre⟩, Complex.ext rfl him.symm⟩
        have hre_norm : |z.re| < R := by
          simpa [Complex.norm_def, Complex.normSq_apply, him, Real.sqrt_mul_self_eq_abs] using hnorm
        linarith [(abs_lt.mp hre_norm).1]
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨⟨rfl, ht2⟩, ?_⟩
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨ht1, lt_of_le_of_lt ht2 hR⟩
    rw [heq, Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
      MeasureTheory.hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, zero_add]
  · have hle : R ≤ 0 := not_lt.mp hR
    rw [Metric.ball_eq_empty.mpr hle, inter_empty, measure_empty, ENNReal.ofReal_of_nonpos hle]

/-- `MeasureTheory.cracktipSet` is normalized: it is closed and every ball centered at any point
of `cracktipSet` meets it in positive `μH[1]`-measure. -/
theorem isNormalizedSet_cracktipSet : IsNormalizedSet cracktipSet := by
  rw [isNormalizedSet_iff]
  refine ⟨isClosed_cracktipSet, fun x hx r hr ↦ ?_⟩
  rw [mem_cracktipSet_iff] at hx
  have hsub : Complex.ofReal '' Set.Ioc (x.re - r) x.re ⊆ cracktipSet ∩ Metric.ball x r := by
    rintro z ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨mem_cracktipSet_iff.mpr ⟨rfl, ht2.trans hx.2⟩, ?_⟩
    rw [Metric.mem_ball, Complex.dist_eq]
    have hzx : (t : ℂ) - x = ((t - x.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hx.1]
    rw [hzx, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hlen : μH[1] (Complex.ofReal '' Set.Ioc (x.re - r) x.re) = ENNReal.ofReal r := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
      MeasureTheory.hausdorffMeasure_real, Real.volume_Ioc, sub_sub_cancel]
  calc
    0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
    _ = μH[1] (Complex.ofReal '' Set.Ioc (x.re - r) x.re) := hlen.symm
    _ ≤ μH[1] (cracktipSet ∩ Metric.ball x r) := measure_mono hsub

/-- Exact weak Dirichlet energy of `MeasureTheory.cracktipFun` on `Metric.ball 0 R \ cracktipSet`
for every `R : ℝ`: `∫_{B_R \ K_*} ‖∇u_*‖² = R` for `0 ≤ R` (and `0` for `R ≤ 0`). -/
theorem dirichletEnergyOn_cracktipFun_ball (R : ℝ) :
    dirichletEnergyOn (Opens.interior cracktipSetᶜ) cracktipFun
      (Metric.ball (0 : ℂ) R \ cracktipSet) = ENNReal.ofReal R := by
  have hOeq : (Opens.interior cracktipSetᶜ : Set ℂ) = cracktipSetᶜ :=
    isClosed_cracktipSet.isOpen_compl.interior_eq
  have hC1 : ContDiffOn ℝ 1 cracktipFun (Opens.interior cracktipSetᶜ : Set ℂ) := by
    rw [hOeq]; exact contDiffOn_cracktipFun.of_le le_top
  have hsub : Metric.ball (0 : ℂ) R \ cracktipSet ⊆ (Opens.interior cracktipSetᶜ : Set ℂ) := by
    rw [hOeq]; exact sdiff_subset_compl _ _
  rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn hC1 hsub]
  by_cases hR : 0 < R
  · let g : ℂ → ℝ≥0∞ :=
      (Metric.ball (0 : ℂ) R \ cracktipSet).indicator
        (fun z ↦ ENNReal.ofReal (2 * Real.pi * ‖z‖)⁻¹)
    have hm : MeasurableSet (Metric.ball (0 : ℂ) R \ cracktipSet) :=
      measurableSet_ball.diff isClosed_cracktipSet.measurableSet
    have hcongr :
        ∫⁻ z in Metric.ball (0 : ℂ) R \ cracktipSet,
            ENNReal.ofReal (‖fderiv ℝ cracktipFun z‖ ^ 2) ∂volume =
          ∫⁻ z, g z ∂volume := by
      rw [← lintegral_indicator hm]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Metric.ball (0 : ℂ) R \ cracktipSet
      · simp only [g, indicator_of_mem hz]
        rw [norm_fderiv_cracktipFun_sq hz.2]
      · simp [g, hz]
    rw [hcongr, ← Complex.lintegral_comp_polarCoord_symm g]
    let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hS : S ⊆ polarCoord.target := fun _ hp ↦ ⟨hp.1.1, hp.2⟩
    have hpolar :
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) =
          ∫⁻ _ in S, ENNReal.ofReal (2 * Real.pi)⁻¹ := by
      rw [← lintegral_indicator polarCoord.open_target.measurableSet,
        ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine lintegral_congr fun p ↦ ?_
      by_cases hpT : p ∈ polarCoord.target
      · have hp1 : 0 < p.1 := hpT.1
        have hp_src : Complex.polarCoord.symm p ∈ Complex.slitPlane := by
          rw [← Complex.polarCoord_source]
          exact Complex.polarCoord.map_target hpT
        have hp_not_crack : Complex.polarCoord.symm p ∉ cracktipSet := by
          rw [← cracktipSet_compl] at hp_src
          exact hp_src
        have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
        by_cases hpS : p ∈ S
        · have hp_ball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
            rw [Metric.mem_ball, dist_zero_right, hnorm_p]
            exact hpS.1.2
          have hp_diff : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R \ cracktipSet :=
            ⟨hp_ball, hp_not_crack⟩
          rw [indicator_of_mem hpT, indicator_of_mem hpS]
          dsimp only [g]
          rw [indicator_of_mem hp_diff, smul_eq_mul, hnorm_p, ← ENNReal.ofReal_mul hp1.le]
          congr 1
          field_simp [Real.pi_pos.ne', hp1.ne']
        · have hp_not_ball : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
            rw [Metric.mem_ball, dist_zero_right, hnorm_p]
            intro hlt
            exact hpS ⟨⟨hp1, hlt⟩, hpT.2⟩
          have hp_not_diff : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R \ cracktipSet :=
            fun h ↦ hp_not_ball h.1
          rw [indicator_of_mem hpT, indicator_of_notMem hpS]
          dsimp only [g]
          rw [indicator_of_notMem hp_not_diff, smul_zero]
      · have hpS : p ∉ S := fun h ↦ hpT (hS h)
        rw [indicator_of_notMem hpT, indicator_of_notMem hpS]
    rw [hpolar, setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_neg_eq_add, ← two_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne']
  · have hle : R ≤ 0 := not_lt.mp hR
    rw [Metric.ball_eq_empty.mpr hle, empty_sdiff, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos hle]

/-- Exact planar Mumford–Shah energy of the cracktip pair `(cracktipFun, cracktipSet)` on
`Metric.ball 0 R`: `E(u_*, K_*; B_R) = 2 * R` for `0 ≤ R` (and `0` for `R ≤ 0`). -/
theorem mumfordShahEnergy_cracktip_ball (R : ℝ) :
    mumfordShahEnergy cracktipFun cracktipSet (Metric.ball (0 : ℂ) R) =
      ENNReal.ofReal (2 * R) := by
  rw [mumfordShahEnergy_def, dirichletEnergyOn_cracktipFun_ball R,
    hausdorffMeasure_cracktipSet_inter_ball R]
  by_cases hR : 0 ≤ R
  · rw [← ENNReal.ofReal_add hR hR, two_mul]
  · have hlt : R ≤ 0 := le_of_not_ge hR
    rw [ENNReal.ofReal_of_nonpos hlt, ENNReal.ofReal_of_nonpos (by linarith), zero_add]

/-- The cracktip pair `(cracktipFun, cracktipSet)` is Mumford–Shah admissible on `ℂ`. -/
theorem isMSAdmissible_cracktip : IsMSAdmissible cracktipFun cracktipSet := by
  rw [isMSAdmissible_iff]
  refine ⟨isClosed_cracktipSet, ?_, fun B _ hBb ↦ ?_⟩
  · have hU : cracktipSetᶜ ⊆ (Opens.interior cracktipSetᶜ : Set ℂ) := by
      change cracktipSetᶜ ⊆ interior cracktipSetᶜ
      rw [isClosed_cracktipSet.isOpen_compl.interior_eq]
    have hC1 : ContDiffOn ℝ 1 cracktipFun (Opens.interior cracktipSetᶜ : Set ℂ) :=
      (contDiffOn_cracktipFun.of_le le_top).mono interior_subset
    exact hC1.memWkpLoc hU
  · obtain ⟨R, hRB⟩ := hBb.subset_ball (0 : ℂ)
    calc
      mumfordShahEnergy cracktipFun cracktipSet B
        ≤ mumfordShahEnergy cracktipFun cracktipSet (Metric.ball (0 : ℂ) R) :=
          mumfordShahEnergy_mono_set hRB
      _ = ENNReal.ofReal (2 * R) := mumfordShahEnergy_cracktip_ball R
      _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### Self-similarity under Mumford–Shah rescaling -/

/-- `MeasureTheory.cracktipSet` is invariant under dilation at `0` by any `r > 0`. -/
theorem msRescaleSet_cracktipSet {r : ℝ} (hr : 0 < r) :
    msRescaleSet 0 r cracktipSet = cracktipSet := by
  ext z
  simp only [mem_msRescaleSet, zero_add, mem_cracktipSet_iff, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, mul_eq_zero, hr.ne', false_or]
  constructor
  · rintro ⟨him, hre⟩
    exact ⟨him, nonpos_of_mul_nonpos_right hre hr⟩
  · rintro ⟨him, hre⟩
    exact ⟨him, mul_nonpos_of_nonneg_of_nonpos hr.le hre⟩

/-- `MeasureTheory.cracktipFun` is invariant under Mumford–Shah rescaling at `0` by any `r > 0`. -/
theorem msRescaleFun_cracktipFun {r : ℝ} (hr : 0 < r) :
    msRescaleFun 0 r cracktipFun = cracktipFun := by
  ext z
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [msRescaleFun_apply, zero_add, cracktipFun_apply, hhalf, Complex.cpow_ofReal_im,
    norm_mul, Complex.norm_of_nonneg hr.le, Complex.arg_real_mul _ hr,
    Real.mul_rpow hr.le (norm_nonneg z)]
  have hrpow : r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  calc
    r ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt (2 / Real.pi) *
          (r ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) * Real.sin (Complex.arg z * (1 / 2))))
      = Real.sqrt (2 / Real.pi) * (r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) *
          (‖z‖ ^ (1 / 2 : ℝ) * Real.sin (Complex.arg z * (1 / 2))) := by ring
    _ = Real.sqrt (2 / Real.pi) * (‖z‖ ^ (1 / 2 : ℝ) * Real.sin (Complex.arg z * (1 / 2))) := by
        rw [hrpow, mul_one]

/-- **Self-similarity of the cracktip**: for every `r > 0`, the Mumford–Shah rescaling centered at
`0` leaves both `cracktipSet` and `cracktipFun` invariant. -/
theorem cracktip_selfSimilar {r : ℝ} (hr : 0 < r) :
    msRescaleSet 0 r cracktipSet = cracktipSet ∧ msRescaleFun 0 r cracktipFun = cracktipFun :=
  ⟨msRescaleSet_cracktipSet hr, msRescaleFun_cracktipFun hr⟩

/-! ### Positive and negative witnesses -/

/-- Witness: `cracktipFun 1 = 0`. -/
theorem cracktipFun_one : cracktipFun 1 = 0 := by
  have h := cracktipFun_eq_polar one_pos (θ := 0) ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  rw [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, zero_div,
    Real.sin_zero, mul_zero] at h
  exact h

/-- Witness: `cracktipFun Complex.I = Real.sqrt Real.pi⁻¹`. -/
theorem cracktipFun_I : cracktipFun Complex.I = Real.sqrt Real.pi⁻¹ := by
  have hθ : Real.pi / 2 ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h := cracktipFun_polar_cos_sin one_pos hθ
  have hI : ((1 : ℝ) : ℂ) * (Real.cos (Real.pi / 2) + Real.sin (Real.pi / 2) * Complex.I) =
      Complex.I := by
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hI, Real.sqrt_one, mul_one, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.sin_pi_div_four, Real.sqrt_div (by positivity)] at h
  rw [h, Real.sqrt_inv]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [Real.sq_sqrt (by positivity)]

/-- Positive witness: `0 ∈ cracktipSet`. -/
theorem zero_mem_cracktipSet : (0 : ℂ) ∈ cracktipSet := by
  simp

/-- Positive witness: `-1 ∈ cracktipSet`. -/
theorem neg_one_mem_cracktipSet : (-1 : ℂ) ∈ cracktipSet := by
  simp

/-- Negative witness: `1 ∉ cracktipSet`. -/
theorem one_notMem_cracktipSet : (1 : ℂ) ∉ cracktipSet := by
  simp

/-- Negative witness: `Complex.I ∉ cracktipSet`. -/
theorem I_notMem_cracktipSet : Complex.I ∉ cracktipSet := by
  simp

end MeasureTheory
