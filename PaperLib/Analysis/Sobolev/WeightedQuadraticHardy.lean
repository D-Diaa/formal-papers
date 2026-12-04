module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# One-Dimensional Quadratic-Weight Hardy Inequalities and Riccati Multipliers

Pointwise, bounded-interval, and half-line one-dimensional quadratic-weight Hardy inequalities
and smooth Riccati multiplier identities and inequalities on `ℝ`, together with sharpness,
decay-necessity, and Riccati endpoint-obstruction witnesses.

## Main declarations

* `MeasureTheory.riccatiPotential`: pointwise Riccati potential `dμ - μ ^ 2 / W`.
* `MeasureTheory.hasDerivAt_sub_mul_sq`, `MeasureTheory.hasDerivWithinAt_sub_mul_sq`,
  `MeasureTheory.sq_add_two_mul_sub_mul_add_sq`: shifted Hardy derivative and algebraic identities.
* `MeasureTheory.hasDerivAt_mul_sq`, `MeasureTheory.hasDerivWithinAt_mul_sq`,
  `MeasureTheory.riccatiPotential_mul_sq_add_completion`,
  `MeasureTheory.riccatiPotential_mul_sq_le`: pointwise Riccati multiplier identities and bounds.
* `MeasureTheory.intervalIntegral_sq_add_completion_eq`,
  `MeasureTheory.intervalIntegral_sq_add_completion_eq_of_continuousOn`,
  `MeasureTheory.intervalIntegral_sq_le_hardy`,
  `MeasureTheory.intervalIntegral_sq_le_hardy_of_continuousOn`,
  `MeasureTheory.intervalIntegral_sq_le_hardy_of_eq_zero`,
  `MeasureTheory.intervalIntegral_sq_le_hardy_of_contDiffOn`,
  `MeasureTheory.intervalIntegral_riccatiPotential_add_eq`,
  `MeasureTheory.intervalIntegral_riccatiPotential_le`,
  `MeasureTheory.intervalIntegral_riccatiPotential_le_of_contDiffOn`: bounded-interval Hardy
  and Riccati multiplier results on `[b, R]`.
* `MeasureTheory.integrableOn_sq_of_hardy`, `MeasureTheory.integral_Ici_sq_le_hardy`,
  `MeasureTheory.integral_Ioi_sq_le_hardy`, `MeasureTheory.integral_Ici_sq_le_hardy_of_contDiff`,
  `MeasureTheory.integral_Ici_sq_le_hardy_of_eventually_eq_zero`,
  `MeasureTheory.integral_Ici_riccatiPotential_le`,
  `MeasureTheory.integrableOn_and_integral_Ici_riccatiPotential_le`: half-line `[b, ∞)` and
  `(b, ∞)` Hardy and Riccati inequalities.
* `MeasureTheory.exists_smooth_hardy_sharpness`,
  `MeasureTheory.hardy_interval_const_one_violation`,
  `MeasureTheory.not_integrableOn_const_one_sq`,
  `MeasureTheory.eq_zero_on_Icc_of_riccatiPotential_nonneg`,
  `MeasureTheory.eq_zero_on_Icc_of_riccatiPotential_nonneg_of_eq_zero`,
  `MeasureTheory.not_riccatiPotential_nonneg_arch`,
  `MeasureTheory.integral_Ici_inv_sq_mul_sq_le`: sharpness, decay necessity, Riccati endpoint
  obstruction, and active Riccati witnesses.
-/

public section

noncomputable section

open Filter Set intervalIntegral
open scoped Topology

namespace MeasureTheory

/-! ### 1. Pointwise Quadratic Hardy and Riccati Identities -/

section Pointwise

/-- Pointwise Riccati potential `dμ - μ ^ 2 / W` associated to a multiplier derivative `dμ`,
multiplier `μ`, and weight `W`. -/
@[expose] def riccatiPotential (dμ μ W : ℝ) : ℝ := dμ - μ ^ 2 / W

/-- Definitional unfolding of `MeasureTheory.riccatiPotential`. -/
theorem riccatiPotential_def (dμ μ W : ℝ) : riccatiPotential dμ μ W = dμ - μ ^ 2 / W := rfl

@[simp, grind =] theorem riccatiPotential_zero_left (μ W : ℝ) :
    riccatiPotential 0 μ W = -(μ ^ 2 / W) := by simp [riccatiPotential]

@[simp, grind =] theorem riccatiPotential_zero_mid (dμ W : ℝ) :
    riccatiPotential dμ 0 W = dμ := by simp [riccatiPotential]

@[simp, grind =] theorem riccatiPotential_zero_right (dμ μ : ℝ) :
    riccatiPotential dμ μ 0 = dμ := by simp [riccatiPotential]

/-- Product-rule derivative of `s ↦ (s - a) * f s ^ 2` at `r` when `HasDerivAt f df r`. -/
theorem hasDerivAt_sub_mul_sq {f : ℝ → ℝ} {df a r : ℝ} (hf : HasDerivAt f df r) :
    HasDerivAt (fun s ↦ (s - a) * f s ^ 2) (f r ^ 2 + 2 * (r - a) * f r * df) r :=
  (((hasDerivAt_id r).sub_const a).mul (hf.pow 2)).congr_deriv
    (by simp only [id_eq, Pi.pow_apply]; ring)

/-- Restricted-domain product-rule derivative of `t ↦ (t - a) * f t ^ 2` on `s` at `r`. -/
theorem hasDerivWithinAt_sub_mul_sq {f : ℝ → ℝ} {df a r : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f df s r) :
    HasDerivWithinAt (fun t ↦ (t - a) * f t ^ 2) (f r ^ 2 + 2 * (r - a) * f r * df) s r :=
  (((hasDerivWithinAt_id r s).sub_const a).mul (hf.pow 2)).congr_deriv
    (by simp only [id_eq, Pi.pow_apply]; ring)

/-- Pointwise algebraic completion-of-square identity for the shifted Hardy multiplier. -/
theorem sq_add_two_mul_sub_mul_add_sq (a r f df : ℝ) :
    f ^ 2 + (2 * (r - a) * df + f) ^ 2 =
      4 * (r - a) ^ 2 * df ^ 2 + 2 * (f ^ 2 + 2 * (r - a) * f * df) := by ring

/-- Product-rule derivative of `s ↦ μ s * f s ^ 2` at `r`. -/
theorem hasDerivAt_mul_sq {μ f : ℝ → ℝ} {dμ df r : ℝ}
    (hμ : HasDerivAt μ dμ r) (hf : HasDerivAt f df r) :
    HasDerivAt (fun s ↦ μ s * f s ^ 2) (dμ * f r ^ 2 + 2 * μ r * f r * df) r :=
  (hμ.mul (hf.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)

/-- Restricted-domain product-rule derivative of `t ↦ μ t * f t ^ 2` on `s` at `r`. -/
theorem hasDerivWithinAt_mul_sq {μ f : ℝ → ℝ} {dμ df r : ℝ} {s : Set ℝ}
    (hμ : HasDerivWithinAt μ dμ s r) (hf : HasDerivWithinAt f df s r) :
    HasDerivWithinAt (fun t ↦ μ t * f t ^ 2) (dμ * f r ^ 2 + 2 * μ r * f r * df) s r :=
  (hμ.mul (hf.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)

/-- Pointwise algebraic completion-of-square identity for the Riccati potential when `W ≠ 0`. -/
theorem riccatiPotential_mul_sq_add_completion {dμ μ W f df : ℝ} (hW : W ≠ 0) :
    riccatiPotential dμ μ W * f ^ 2 + W * (df + (μ / W) * f) ^ 2 =
      W * df ^ 2 + (dμ * f ^ 2 + 2 * μ * f * df) := by
  rw [riccatiPotential_def]; field_simp [hW]; ring

/-- Pointwise Riccati completion-of-square upper bound when `0 < W`. -/
theorem riccatiPotential_mul_sq_le {dμ μ W f df : ℝ} (hW : 0 < W) :
    riccatiPotential dμ μ W * f ^ 2 ≤ W * df ^ 2 + (dμ * f ^ 2 + 2 * μ * f * df) := by
  have hsq : 0 ≤ W * (df + (μ / W) * f) ^ 2 := mul_nonneg hW.le (sq_nonneg _)
  linarith [riccatiPotential_mul_sq_add_completion (dμ := dμ) (μ := μ) (f := f) (df := df) hW.ne']

end Pointwise

/-! ### 2. Bounded-Interval Quadratic Hardy and Riccati Inequalities -/

section BoundedInterval

/-- Exact bounded-interval completion-of-square identity for the shifted Hardy multiplier under
general `IntervalIntegrable` assumptions. -/
theorem intervalIntegral_sq_add_completion_eq {f df : ℝ → ℝ} {a b R : ℝ}
    (hbR : b ≤ R) (hf_cont : ContinuousOn f (Icc b R))
    (hf_deriv : ∀ r ∈ Ioo b R, HasDerivAt f (df r) r)
    (hdf_int : IntervalIntegrable (fun r ↦ (r - a) ^ 2 * df r ^ 2) volume b R)
    (hcross_int : IntervalIntegrable (fun r ↦ (r - a) * f r * df r) volume b R) :
    (∫ r in b..R, f r ^ 2) + (∫ r in b..R, (2 * (r - a) * df r + f r) ^ 2) +
        2 * (b - a) * f b ^ 2 =
      4 * (∫ r in b..R, (r - a) ^ 2 * df r ^ 2) + 2 * (R - a) * f R ^ 2 := by
  have hf_sq_int : IntervalIntegrable (fun r ↦ f r ^ 2) volume b R :=
    (hf_cont.pow 2).intervalIntegrable_of_Icc hbR
  have hderiv_int :
      IntervalIntegrable (fun r ↦ f r ^ 2 + 2 * (r - a) * f r * df r) volume b R := by
    simpa [mul_assoc] using hf_sq_int.add (hcross_int.const_mul 2)
  have hcomp_int :
      IntervalIntegrable (fun r ↦ (2 * (r - a) * df r + f r) ^ 2) volume b R := by
    have heq : (fun r ↦ (2 * (r - a) * df r + f r) ^ 2) =
        fun r ↦ 4 * ((r - a) ^ 2 * df r ^ 2) + 4 * ((r - a) * f r * df r) + f r ^ 2 := by
      ext r; ring
    rw [heq]
    exact ((hdf_int.const_mul 4).add (hcross_int.const_mul 4)).add hf_sq_int
  have hftc : ∫ r in b..R, (f r ^ 2 + 2 * (r - a) * f r * df r) =
      (R - a) * f R ^ 2 - (b - a) * f b ^ 2 :=
    integral_eq_sub_of_hasDerivAt_of_le hbR
      ((continuousOn_id.sub continuousOn_const).mul (hf_cont.pow 2))
      (fun r hr ↦ hasDerivAt_sub_mul_sq (hf_deriv r hr)) hderiv_int
  have hid :
      (∫ r in b..R, (f r ^ 2 + (2 * (r - a) * df r + f r) ^ 2)) =
        ∫ r in b..R, (4 * ((r - a) ^ 2 * df r ^ 2) +
          2 * (f r ^ 2 + 2 * (r - a) * f r * df r)) :=
    integral_congr fun r _ ↦ by
      simpa [mul_assoc] using sq_add_two_mul_sub_mul_add_sq a r (f r) (df r)
  rw [intervalIntegral.integral_add hf_sq_int hcomp_int,
    intervalIntegral.integral_add (hdf_int.const_mul 4) (hderiv_int.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc] at hid
  linarith

/-- Bounded-interval completion-of-square identity when `df` is continuous on `[b, R]`. -/
theorem intervalIntegral_sq_add_completion_eq_of_continuousOn {f df : ℝ → ℝ} {a b R : ℝ}
    (hbR : b ≤ R) (hf_cont : ContinuousOn f (Icc b R))
    (hf_deriv : ∀ r ∈ Ioo b R, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Icc b R)) :
    (∫ r in b..R, f r ^ 2) + (∫ r in b..R, (2 * (r - a) * df r + f r) ^ 2) +
        2 * (b - a) * f b ^ 2 =
      4 * (∫ r in b..R, (r - a) ^ 2 * df r ^ 2) + 2 * (R - a) * f R ^ 2 :=
  intervalIntegral_sq_add_completion_eq hbR hf_cont hf_deriv
    ((((continuousOn_id.sub continuousOn_const).pow 2).mul
      (hdf_cont.pow 2)).intervalIntegrable_of_Icc hbR)
    ((((continuousOn_id.sub continuousOn_const).mul hf_cont).mul
      hdf_cont).intervalIntegrable_of_Icc hbR)

/-- Bounded-interval quadratic-weight Hardy inequality on `[b, R]` under `IntervalIntegrable`
hypotheses. -/
theorem intervalIntegral_sq_le_hardy {f df : ℝ → ℝ} {a b R : ℝ}
    (hbR : b ≤ R) (hf_cont : ContinuousOn f (Icc b R))
    (hf_deriv : ∀ r ∈ Ioo b R, HasDerivAt f (df r) r)
    (hdf_int : IntervalIntegrable (fun r ↦ (r - a) ^ 2 * df r ^ 2) volume b R)
    (hcross_int : IntervalIntegrable (fun r ↦ (r - a) * f r * df r) volume b R) :
    (∫ r in b..R, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
      4 * (∫ r in b..R, (r - a) ^ 2 * df r ^ 2) + 2 * (R - a) * f R ^ 2 := by
  have hnonneg : 0 ≤ ∫ r in b..R, (2 * (r - a) * df r + f r) ^ 2 :=
    intervalIntegral.integral_nonneg hbR fun _ _ ↦ sq_nonneg _
  linarith [intervalIntegral_sq_add_completion_eq hbR hf_cont hf_deriv hdf_int hcross_int]

/-- Bounded-interval quadratic-weight Hardy inequality on `[b, R]` when `df` is continuous on
`[b, R]`. -/
theorem intervalIntegral_sq_le_hardy_of_continuousOn {f df : ℝ → ℝ} {a b R : ℝ}
    (hbR : b ≤ R) (hf_cont : ContinuousOn f (Icc b R))
    (hf_deriv : ∀ r ∈ Ioo b R, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Icc b R)) :
    (∫ r in b..R, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
      4 * (∫ r in b..R, (r - a) ^ 2 * df r ^ 2) + 2 * (R - a) * f R ^ 2 := by
  have hnonneg : 0 ≤ ∫ r in b..R, (2 * (r - a) * df r + f r) ^ 2 :=
    intervalIntegral.integral_nonneg hbR fun _ _ ↦ sq_nonneg _
  linarith [intervalIntegral_sq_add_completion_eq_of_continuousOn (a := a) hbR hf_cont hf_deriv
    hdf_cont]

/-- Bounded-interval quadratic-weight Hardy inequality on `[b, R]` when `f R = 0`. -/
theorem intervalIntegral_sq_le_hardy_of_eq_zero {f df : ℝ → ℝ} {a b R : ℝ}
    (hbR : b ≤ R) (hf_cont : ContinuousOn f (Icc b R))
    (hf_deriv : ∀ r ∈ Ioo b R, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Icc b R)) (hfR : f R = 0) :
    (∫ r in b..R, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
      4 * (∫ r in b..R, (r - a) ^ 2 * df r ^ 2) := by
  simpa [hfR] using
    intervalIntegral_sq_le_hardy_of_continuousOn (a := a) hbR hf_cont hf_deriv hdf_cont

private lemma contDiffOn_hasDerivAt_derivWithin {g : ℝ → ℝ} {b R : ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc b R)) :
    ∀ r ∈ Ioo b R, HasDerivAt g (derivWithin g (Icc b R) r) r := fun r hr ↦ by
  have hmem : Icc b R ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hdiff : DifferentiableAt ℝ g r :=
    ((hg r ⟨hr.1.le, hr.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt hmem
  rw [derivWithin_of_mem_nhds hmem]; exact hdiff.hasDerivAt

private lemma integral_derivWithin_sq_congr {g : ℝ → ℝ} {W : ℝ → ℝ} {b R : ℝ} (hbR : b ≤ R) :
    ∫ r in b..R, W r * derivWithin g (Icc b R) r ^ 2 =
      ∫ r in b..R, W r * deriv g r ^ 2 := by
  rw [intervalIntegral.integral_of_le hbR, intervalIntegral.integral_of_le hbR]
  refine MeasureTheory.integral_congr_ae ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]

/-- Bounded-interval quadratic-weight Hardy inequality for `ContDiffOn ℝ 1 f (Icc b R)` with
`deriv f`. -/
theorem intervalIntegral_sq_le_hardy_of_contDiffOn {f : ℝ → ℝ} {a b R : ℝ}
    (hbR : b ≤ R) (hf : ContDiffOn ℝ 1 f (Icc b R)) :
    (∫ r in b..R, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
      4 * (∫ r in b..R, (r - a) ^ 2 * deriv f r ^ 2) + 2 * (R - a) * f R ^ 2 := by
  rcases hbR.eq_or_lt with rfl | hlt
  · simp
  have hdf_cont : ContinuousOn (derivWithin f (Icc b R)) (Icc b R) :=
    (hf.derivWithin (m := 0) (uniqueDiffOn_Icc hlt) (by simp)).continuousOn
  have hbound := intervalIntegral_sq_le_hardy_of_continuousOn (a := a) hlt.le hf.continuousOn
    (contDiffOn_hasDerivAt_derivWithin hf) hdf_cont
  rwa [integral_derivWithin_sq_congr hlt.le] at hbound

/-- Exact bounded-interval Riccati multiplier completion-of-square identity under general
`IntervalIntegrable` hypotheses and `W ≠ 0` on `(b, R)`. -/
theorem intervalIntegral_riccatiPotential_add_eq {W μ dμ f df : ℝ → ℝ} {b R : ℝ}
    (hbR : b ≤ R) (hμ_cont : ContinuousOn μ (Icc b R)) (hf_cont : ContinuousOn f (Icc b R))
    (hμ_deriv : ∀ r ∈ Ioo b R, HasDerivAt μ (dμ r) r)
    (hf_deriv : ∀ r ∈ Ioo b R, HasDerivAt f (df r) r)
    (hW_ne : ∀ r ∈ Ioo b R, W r ≠ 0)
    (hpot_int : IntervalIntegrable
      (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) volume b R)
    (hcomp_int : IntervalIntegrable
      (fun r ↦ W r * (df r + (μ r / W r) * f r) ^ 2) volume b R)
    (hWdf_int : IntervalIntegrable (fun r ↦ W r * df r ^ 2) volume b R) :
    (∫ r in b..R, riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) +
        (∫ r in b..R, W r * (df r + (μ r / W r) * f r) ^ 2) =
      (∫ r in b..R, W r * df r ^ 2) + μ R * f R ^ 2 - μ b * f b ^ 2 := by
  have hderiv_int :
      IntervalIntegrable (fun r ↦ dμ r * f r ^ 2 + 2 * μ r * f r * df r) volume b R := by
    refine ((hpot_int.add hcomp_int).sub hWdf_int).congr_ae ?_
    rw [uIoc_of_le hbR, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    linarith [riccatiPotential_mul_sq_add_completion
      (dμ := dμ r) (μ := μ r) (f := f r) (df := df r) (hW_ne r hr)]
  have hftc : ∫ r in b..R, (dμ r * f r ^ 2 + 2 * μ r * f r * df r) =
      μ R * f R ^ 2 - μ b * f b ^ 2 :=
    integral_eq_sub_of_hasDerivAt_of_le hbR (hμ_cont.mul (hf_cont.pow 2))
      (fun r hr ↦ hasDerivAt_mul_sq (hμ_deriv r hr) (hf_deriv r hr)) hderiv_int
  have hsum_eq :
      ∫ r in b..R, (riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2 +
          W r * (df r + (μ r / W r) * f r) ^ 2) =
        ∫ r in b..R, (W r * df r ^ 2 + (dμ r * f r ^ 2 + 2 * μ r * f r * df r)) := by
    rw [intervalIntegral.integral_of_le hbR, intervalIntegral.integral_of_le hbR]
    refine MeasureTheory.integral_congr_ae ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    exact riccatiPotential_mul_sq_add_completion (hW_ne r hr)
  rw [intervalIntegral.integral_add hpot_int hcomp_int,
    intervalIntegral.integral_add hWdf_int hderiv_int, hftc] at hsum_eq
  linarith

private lemma continuousOn_riccatiPotential_mul_sq {W μ dμ f : ℝ → ℝ} {s : Set ℝ}
    (hW_cont : ContinuousOn W s) (hμ_cont : ContinuousOn μ s)
    (hdμ_cont : ContinuousOn dμ s) (hf_cont : ContinuousOn f s)
    (hW_ne : ∀ r ∈ s, W r ≠ 0) :
    ContinuousOn (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) s := by
  have heq : EqOn (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2)
      (fun r ↦ (dμ r - μ r ^ 2 / W r) * f r ^ 2) s := fun r _ ↦ by
    simp only [riccatiPotential_def]
  exact ((hdμ_cont.sub ((hμ_cont.pow 2).div hW_cont hW_ne)).mul (hf_cont.pow 2)).congr heq

/-- Bounded-interval Riccati multiplier inequality on `[b, R]` when `W`, `μ`, `dμ`, `f`, `df` are
continuous on `[b, R]` and `0 < W r` on `[b, R]`. -/
theorem intervalIntegral_riccatiPotential_le {W μ dμ f df : ℝ → ℝ} {b R : ℝ}
    (hbR : b ≤ R) (hW_cont : ContinuousOn W (Icc b R))
    (hμ_cont : ContinuousOn μ (Icc b R)) (hdμ_cont : ContinuousOn dμ (Icc b R))
    (hf_cont : ContinuousOn f (Icc b R)) (hdf_cont : ContinuousOn df (Icc b R))
    (hμ_deriv : ∀ r ∈ Ioo b R, HasDerivAt μ (dμ r) r)
    (hf_deriv : ∀ r ∈ Ioo b R, HasDerivAt f (df r) r)
    (hW_pos : ∀ r ∈ Icc b R, 0 < W r) :
    ∫ r in b..R, riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2 ≤
      (∫ r in b..R, W r * df r ^ 2) + μ R * f R ^ 2 - μ b * f b ^ 2 := by
  have hpot_cont := continuousOn_riccatiPotential_mul_sq hW_cont hμ_cont hdμ_cont hf_cont
    fun r hr ↦ (hW_pos r hr).ne'
  have hcomp_cont : ContinuousOn (fun r ↦ W r * (df r + (μ r / W r) * f r) ^ 2) (Icc b R) :=
    hW_cont.mul ((hdf_cont.add ((hμ_cont.div hW_cont
      fun r hr ↦ (hW_pos r hr).ne').mul hf_cont)).pow 2)
  have hWdf_cont : ContinuousOn (fun r ↦ W r * df r ^ 2) (Icc b R) :=
    hW_cont.mul (hdf_cont.pow 2)
  have hid := intervalIntegral_riccatiPotential_add_eq hbR hμ_cont hf_cont hμ_deriv hf_deriv
    (fun r hr ↦ (hW_pos r (mem_Icc_of_Ioo hr)).ne') (hpot_cont.intervalIntegrable_of_Icc hbR)
    (hcomp_cont.intervalIntegrable_of_Icc hbR) (hWdf_cont.intervalIntegrable_of_Icc hbR)
  have hnonneg : 0 ≤ ∫ r in b..R, W r * (df r + (μ r / W r) * f r) ^ 2 :=
    intervalIntegral.integral_nonneg hbR fun r hr ↦ mul_nonneg (hW_pos r hr).le (sq_nonneg _)
  linarith

/-- Bounded-interval Riccati multiplier inequality on `[b, R]` for `ContDiffOn ℝ 1` functions
`μ` and `f` using `deriv μ` and `deriv f`. -/
theorem intervalIntegral_riccatiPotential_le_of_contDiffOn {W μ f : ℝ → ℝ} {b R : ℝ}
    (hbR : b ≤ R) (hW_cont : ContinuousOn W (Icc b R))
    (hμ : ContDiffOn ℝ 1 μ (Icc b R)) (hf : ContDiffOn ℝ 1 f (Icc b R))
    (hW_pos : ∀ r ∈ Icc b R, 0 < W r) :
    ∫ r in b..R, riccatiPotential (deriv μ r) (μ r) (W r) * f r ^ 2 ≤
      (∫ r in b..R, W r * deriv f r ^ 2) + μ R * f R ^ 2 - μ b * f b ^ 2 := by
  rcases hbR.eq_or_lt with rfl | hlt
  · simp
  have hdμ_cont : ContinuousOn (derivWithin μ (Icc b R)) (Icc b R) :=
    (hμ.derivWithin (m := 0) (uniqueDiffOn_Icc hlt) (by simp)).continuousOn
  have hdf_cont : ContinuousOn (derivWithin f (Icc b R)) (Icc b R) :=
    (hf.derivWithin (m := 0) (uniqueDiffOn_Icc hlt) (by simp)).continuousOn
  have hbound := intervalIntegral_riccatiPotential_le hlt.le hW_cont hμ.continuousOn hdμ_cont
    hf.continuousOn hdf_cont (contDiffOn_hasDerivAt_derivWithin hμ)
    (contDiffOn_hasDerivAt_derivWithin hf) hW_pos
  have hcongr₁ :
      ∫ r in b..R, riccatiPotential (derivWithin μ (Icc b R) r) (μ r) (W r) * f r ^ 2 =
        ∫ r in b..R, riccatiPotential (deriv μ r) (μ r) (W r) * f r ^ 2 := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
    refine MeasureTheory.integral_congr_ae ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  rw [hcongr₁, integral_derivWithin_sq_congr hlt.le] at hbound
  exact hbound

end BoundedInterval

/-! ### 3. Half-Line Quadratic Hardy and Riccati Multiplier Inequalities -/

section HalfLine

private lemma integrableOn_Ici_of_nonneg_interval_bound {g : ℝ → ℝ} {b M : ℝ}
    (hg_nonneg : ∀ r ∈ Ioi b, 0 ≤ g r)
    (hg_loc : ∀ R : ℝ, b ≤ R → IntegrableOn g (Ioc b R) volume)
    (hbound : ∀ᶠ R in atTop, ∫ r in b..R, g r ≤ M) :
    IntegrableOn g (Ici b) volume := by
  have hnorm : ∀ᶠ R in atTop, ∫ r in b..R, ‖g r‖ ≤ M := by
    filter_upwards [hbound, eventually_ge_atTop b] with R hR hbR
    have heq : ∫ r in b..R, ‖g r‖ = ∫ r in b..R, g r := by
      rw [intervalIntegral.integral_of_le hbR, intervalIntegral.integral_of_le hbR]
      refine MeasureTheory.integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun r hr ↦ by rw [Real.norm_of_nonneg (hg_nonneg r hr.1)]
    rwa [heq]
  have hioi : IntegrableOn g (Ioi b) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded M b (fun R ↦ by
      rw [id_eq]
      by_cases hbR : b ≤ R
      · exact hg_loc R hbR
      · rw [Ioc_eq_empty (not_le.mp hbR).not_gt]; exact integrableOn_empty)
      tendsto_id hnorm
  rwa [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]

/-- Automatic half-line `L²` integrability on `[b, ∞)` from finiteness of the quadratic-weight
derivative integral and asymptotic decay `(R - a) * f R ^ 2 → 0`. -/
theorem integrableOn_sq_of_hardy {f df : ℝ → ℝ} {a b : ℝ}
    (hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Ici b))
    (hdf_int : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ici b) volume)
    (hdecay : Tendsto (fun R ↦ (R - a) * f R ^ 2) atTop (𝓝 0)) :
    IntegrableOn (fun r ↦ f r ^ 2) (Ici b) volume := by
  have hf_cont : ContinuousOn f (Ici b) :=
    fun r hr ↦ (hf_deriv r hr).continuousAt.continuousWithinAt
  let Idf : ℝ := ∫ r in Ici b, (r - a) ^ 2 * df r ^ 2
  have hbd : ∀ᶠ R in atTop, ∫ r in b..R, f r ^ 2 ≤ 4 * Idf + 1 - 2 * (b - a) * f b ^ 2 := by
    have h2lim : Tendsto (fun R ↦ 2 * (R - a) * f R ^ 2) atTop (𝓝 0) := by
      simpa [mul_assoc] using hdecay.const_mul 2
    filter_upwards [h2lim.eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop b] with R hR hbR
    have hiv := intervalIntegral_sq_le_hardy_of_continuousOn (a := a) hbR
      (hf_cont.mono Icc_subset_Ici_self) (fun r hr ↦ hf_deriv r hr.1.le)
      (hdf_cont.mono Icc_subset_Ici_self)
    have hmono : ∫ r in b..R, (r - a) ^ 2 * df r ^ 2 ≤ Idf := by
      rw [intervalIntegral.integral_of_le hbR]
      refine setIntegral_mono_set hdf_int
        (ae_of_all _ fun r ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Eventually.of_forall fun _ hx ↦ hx.1.le)
    linarith
  refine integrableOn_Ici_of_nonneg_interval_bound (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ ?_) hbd
  exact ((hf_cont.mono Icc_subset_Ici_self).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Half-line `[b, ∞)` quadratic-weight Hardy inequality with boundary term `2 * (b - a) * f b ^ 2`.
-/
theorem integral_Ici_sq_le_hardy {f df : ℝ → ℝ} {a b : ℝ}
    (hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Ici b))
    (hdf_int : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ici b) volume)
    (hdecay : Tendsto (fun R ↦ (R - a) * f R ^ 2) atTop (𝓝 0)) :
    (∫ r in Ici b, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
      4 * (∫ r in Ici b, (r - a) ^ 2 * df r ^ 2) := by
  have hf_cont : ContinuousOn f (Ici b) :=
    fun r hr ↦ (hf_deriv r hr).continuousAt.continuousWithinAt
  have hf_ioi : IntegrableOn (fun r ↦ f r ^ 2) (Ioi b) volume := by
    simpa [IntegrableOn, restrict_Ioi_eq_restrict_Ici] using
      integrableOn_sq_of_hardy hf_deriv hdf_cont hdf_int hdecay
  have hdf_ioi : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ioi b) volume := by
    rwa [IntegrableOn, restrict_Ioi_eq_restrict_Ici]
  have ht1 : Tendsto (fun R ↦ (∫ r in b..R, f r ^ 2) + 2 * (b - a) * f b ^ 2)
      atTop (𝓝 ((∫ r in Ici b, f r ^ 2) + 2 * (b - a) * f b ^ 2)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    simpa only [id_eq] using (intervalIntegral_tendsto_integral_Ioi b hf_ioi tendsto_id).add_const _
  have ht2 : Tendsto (fun R ↦ 4 * (∫ r in b..R, (r - a) ^ 2 * df r ^ 2) + 2 * (R - a) * f R ^ 2)
      atTop (𝓝 (4 * ∫ r in Ici b, (r - a) ^ 2 * df r ^ 2)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    have h4 : Tendsto (fun R ↦ 4 * ∫ r in b..R, (r - a) ^ 2 * df r ^ 2) atTop
        (𝓝 (4 * ∫ r in Ioi b, (r - a) ^ 2 * df r ^ 2)) := by
      simpa only [id_eq] using
        (intervalIntegral_tendsto_integral_Ioi b hdf_ioi tendsto_id).const_mul 4
    have h2 : Tendsto (fun R ↦ 2 * (R - a) * f R ^ 2) atTop (𝓝 0) := by
      simpa [mul_assoc] using hdecay.const_mul 2
    simpa only [add_zero] using h4.add h2
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [eventually_ge_atTop b] with R hbR
  exact intervalIntegral_sq_le_hardy_of_continuousOn hbR (hf_cont.mono Icc_subset_Ici_self)
    (fun r hr ↦ hf_deriv r hr.1.le) (hdf_cont.mono Icc_subset_Ici_self)

/-- Open half-line `(b, ∞)` quadratic-weight Hardy inequality. -/
theorem integral_Ioi_sq_le_hardy {f df : ℝ → ℝ} {a b : ℝ}
    (hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Ici b))
    (hdf_int : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ioi b) volume)
    (hdecay : Tendsto (fun R ↦ (R - a) * f R ^ 2) atTop (𝓝 0)) :
    (∫ r in Ioi b, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
      4 * (∫ r in Ioi b, (r - a) ^ 2 * df r ^ 2) := by
  have hdf_ici : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ici b) volume := by
    rwa [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
  simpa [restrict_Ioi_eq_restrict_Ici] using
    integral_Ici_sq_le_hardy hf_deriv hdf_cont hdf_ici hdecay

/-- Half-line `[b, ∞)` quadratic-weight Hardy inequality for `ContDiff ℝ 1 f` functions, deducing
`IntegrableOn (fun r ↦ f r ^ 2) (Ici b) volume` automatically. -/
theorem integral_Ici_sq_le_hardy_of_contDiff {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hdf_int : IntegrableOn (fun r ↦ (r - a) ^ 2 * deriv f r ^ 2) (Ici b) volume)
    (hdecay : Tendsto (fun R ↦ (R - a) * f R ^ 2) atTop (𝓝 0)) :
    IntegrableOn (fun r ↦ f r ^ 2) (Ici b) volume ∧
      (∫ r in Ici b, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
        4 * (∫ r in Ici b, (r - a) ^ 2 * deriv f r ^ 2) :=
  have hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (deriv f r) r :=
    fun r _ ↦ (hf.differentiable one_ne_zero r).hasDerivAt
  have hdf_cont : ContinuousOn (deriv f) (Ici b) := (hf.continuous_deriv le_rfl).continuousOn
  ⟨integrableOn_sq_of_hardy hf_deriv hdf_cont hdf_int hdecay,
    integral_Ici_sq_le_hardy hf_deriv hdf_cont hdf_int hdecay⟩

/-- Compact-support half-line `[b, ∞)` quadratic-weight Hardy corollary: vanishing beyond some
`R₀ ≥ b` yields integrability of both `f ^ 2` and `(r - a) ^ 2 * df ^ 2`, decay at `+∞`, and the
Hardy bound automatically. -/
theorem integral_Ici_sq_le_hardy_of_eventually_eq_zero {f df : ℝ → ℝ} {a b : ℝ}
    (hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Ici b))
    (hsupp : ∃ R₀ ≥ b, ∀ r ≥ R₀, f r = 0) :
    IntegrableOn (fun r ↦ f r ^ 2) (Ici b) volume ∧
      IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ici b) volume ∧
      (∫ r in Ici b, f r ^ 2) + 2 * (b - a) * f b ^ 2 ≤
        4 * (∫ r in Ici b, (r - a) ^ 2 * df r ^ 2) := by
  obtain ⟨R₀, hbR₀, hf0⟩ := hsupp
  have hdf_zero : ∀ r ∈ Ioi R₀, df r = 0 := fun r hr ↦ by
    have hev : f =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hf0 s hs.le
    exact (hf_deriv r (hbR₀.trans hr.le)).unique
      ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev)
  have hdf_int : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ici b) volume := by
    have hIcc : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Icc b R₀) volume :=
      (((continuousOn_id.sub continuousOn_const).pow 2).mul
        ((hdf_cont.mono Icc_subset_Ici_self).pow 2)).integrableOn_Icc
    have hIoi : IntegrableOn (fun r ↦ (r - a) ^ 2 * df r ^ 2) (Ioi R₀) volume :=
      (integrableOn_zero (μ := volume) (s := Ioi R₀)).congr_fun
        (fun r hr ↦ by simp [hdf_zero r hr]) measurableSet_Ioi
    refine (hIcc.union hIoi).mono_set fun r hr ↦ ?_
    rcases le_or_gt r R₀ with hrR | hrR
    · exact Or.inl ⟨hr, hrR⟩
    · exact Or.inr hrR
  have hdecay : Tendsto (fun R ↦ (R - a) * f R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop R₀] with R hR
      simp [hf0 R hR]
  exact ⟨integrableOn_sq_of_hardy hf_deriv hdf_cont hdf_int hdecay,
    hdf_int, integral_Ici_sq_le_hardy hf_deriv hdf_cont hdf_int hdecay⟩

/-- Half-line `[b, ∞)` Riccati multiplier inequality assuming integrability of the weighted
potential term `riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2`. -/
theorem integral_Ici_riccatiPotential_le {W μ dμ f df : ℝ → ℝ} {b : ℝ}
    (hW_cont : ContinuousOn W (Ici b)) (hdμ_cont : ContinuousOn dμ (Ici b))
    (hdf_cont : ContinuousOn df (Ici b))
    (hμ_deriv : ∀ r ∈ Ici b, HasDerivAt μ (dμ r) r)
    (hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (df r) r)
    (hW_pos : ∀ r ∈ Ici b, 0 < W r)
    (hWdf_int : IntegrableOn (fun r ↦ W r * df r ^ 2) (Ici b) volume)
    (hpot_int : IntegrableOn
      (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) (Ici b) volume)
    (hdecay : Tendsto (fun R ↦ μ R * f R ^ 2) atTop (𝓝 0)) :
    ∫ r in Ici b, riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2 ≤
      (∫ r in Ici b, W r * df r ^ 2) - μ b * f b ^ 2 := by
  have hμ_cont : ContinuousOn μ (Ici b) :=
    fun r hr ↦ (hμ_deriv r hr).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Ici b) :=
    fun r hr ↦ (hf_deriv r hr).continuousAt.continuousWithinAt
  have hpot_ioi : IntegrableOn
      (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) (Ioi b) volume := by
    rwa [IntegrableOn, restrict_Ioi_eq_restrict_Ici]
  have hWdf_ioi : IntegrableOn (fun r ↦ W r * df r ^ 2) (Ioi b) volume := by
    rwa [IntegrableOn, restrict_Ioi_eq_restrict_Ici]
  have ht1 : Tendsto (fun R ↦ ∫ r in b..R, riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2)
      atTop (𝓝 (∫ r in Ici b, riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi b hpot_ioi tendsto_id
  have ht2 : Tendsto (fun R ↦ (∫ r in b..R, W r * df r ^ 2) + μ R * f R ^ 2 - μ b * f b ^ 2)
      atTop (𝓝 ((∫ r in Ici b, W r * df r ^ 2) - μ b * f b ^ 2)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    have hWlim : Tendsto (fun R ↦ ∫ r in b..R, W r * df r ^ 2) atTop
        (𝓝 (∫ r in Ioi b, W r * df r ^ 2)) := by
      simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi b hWdf_ioi tendsto_id
    simpa only [add_zero] using (hWlim.add hdecay).sub_const (μ b * f b ^ 2)
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [eventually_ge_atTop b] with R hbR
  exact intervalIntegral_riccatiPotential_le hbR (hW_cont.mono Icc_subset_Ici_self)
    (hμ_cont.mono Icc_subset_Ici_self) (hdμ_cont.mono Icc_subset_Ici_self)
    (hf_cont.mono Icc_subset_Ici_self) (hdf_cont.mono Icc_subset_Ici_self)
    (fun r hr ↦ hμ_deriv r hr.1.le) (fun r hr ↦ hf_deriv r hr.1.le)
    (fun r hr ↦ hW_pos r (Icc_subset_Ici_self hr))

/-- Half-line `[b, ∞)` Riccati multiplier inequality when `0 ≤ riccatiPotential (dμ r) (μ r) (W r)`,
deducing integrability of the potential term automatically. -/
theorem integrableOn_and_integral_Ici_riccatiPotential_le {W μ dμ f df : ℝ → ℝ} {b : ℝ}
    (hW_cont : ContinuousOn W (Ici b)) (hdμ_cont : ContinuousOn dμ (Ici b))
    (hdf_cont : ContinuousOn df (Ici b))
    (hμ_deriv : ∀ r ∈ Ici b, HasDerivAt μ (dμ r) r)
    (hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (df r) r)
    (hW_pos : ∀ r ∈ Ici b, 0 < W r)
    (hpot_nonneg : ∀ r ∈ Ici b, 0 ≤ riccatiPotential (dμ r) (μ r) (W r))
    (hWdf_int : IntegrableOn (fun r ↦ W r * df r ^ 2) (Ici b) volume)
    (hdecay : Tendsto (fun R ↦ μ R * f R ^ 2) atTop (𝓝 0)) :
    IntegrableOn (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) (Ici b) volume ∧
      ∫ r in Ici b, riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2 ≤
        (∫ r in Ici b, W r * df r ^ 2) - μ b * f b ^ 2 := by
  have hμ_cont : ContinuousOn μ (Ici b) :=
    fun r hr ↦ (hμ_deriv r hr).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Ici b) :=
    fun r hr ↦ (hf_deriv r hr).continuousAt.continuousWithinAt
  let IW : ℝ := ∫ r in Ici b, W r * df r ^ 2
  have hbd : ∀ᶠ R in atTop,
      ∫ r in b..R, riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2 ≤ IW + 1 - μ b * f b ^ 2 := by
    filter_upwards [hdecay.eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop b] with R hR hbR
    have hiv := intervalIntegral_riccatiPotential_le hbR (hW_cont.mono Icc_subset_Ici_self)
      (hμ_cont.mono Icc_subset_Ici_self) (hdμ_cont.mono Icc_subset_Ici_self)
      (hf_cont.mono Icc_subset_Ici_self) (hdf_cont.mono Icc_subset_Ici_self)
      (fun r hr ↦ hμ_deriv r hr.1.le) (fun r hr ↦ hf_deriv r hr.1.le)
      (fun r hr ↦ hW_pos r (Icc_subset_Ici_self hr))
    have hmono : ∫ r in b..R, W r * df r ^ 2 ≤ IW := by
      rw [intervalIntegral.integral_of_le hbR]
      refine setIntegral_mono_set hWdf_int ?_ (Eventually.of_forall fun _ hx ↦ hx.1.le)
      exact ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦
        mul_nonneg (hW_pos r hr).le (sq_nonneg _)
    linarith
  have hpot_int :
      IntegrableOn (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) (Ici b) volume := by
    refine integrableOn_Ici_of_nonneg_interval_bound
      (fun r hr ↦ mul_nonneg (hpot_nonneg r hr.le) (sq_nonneg _)) (fun _ _ ↦ ?_) hbd
    exact (continuousOn_riccatiPotential_mul_sq (hW_cont.mono Icc_subset_Ici_self)
      (hμ_cont.mono Icc_subset_Ici_self) (hdμ_cont.mono Icc_subset_Ici_self)
      (hf_cont.mono Icc_subset_Ici_self)
      fun r hr ↦ (hW_pos r (Icc_subset_Ici_self hr)).ne').integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  exact ⟨hpot_int, integral_Ici_riccatiPotential_le hW_cont hdμ_cont hdf_cont hμ_deriv hf_deriv
    hW_pos hWdf_int hpot_int hdecay⟩

end HalfLine

/-! ### 4. Sharpness, Decay Necessity, and Riccati Endpoint Obstruction -/

section SharpnessAndObstruction

/-- Sharpness of the constant `4`: for any `a : ℝ` and `c < 4`, there exists a smooth function
`f : ℝ → ℝ` (`ContDiff ℝ ⊤ f`) satisfying both `L²` integrability conditions and asymptotic decay
on `[a, ∞)` such that `c * ∫ r in Ici a, (r - a) ^ 2 * deriv f r ^ 2 < ∫ r in Ici a, f r ^ 2`. -/
theorem exists_smooth_hardy_sharpness (a : ℝ) {c : ℝ} (hc : c < 4) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧
      IntegrableOn (fun r ↦ f r ^ 2) (Ici a) volume ∧
      IntegrableOn (fun r ↦ (r - a) ^ 2 * deriv f r ^ 2) (Ici a) volume ∧
      Tendsto (fun R ↦ (R - a) * f R ^ 2) atTop (𝓝 0) ∧
      c * ∫ r in Ici a, (r - a) ^ 2 * deriv f r ^ 2 < ∫ r in Ici a, f r ^ 2 := by
  let β : ℝ := if c ≤ 0 then 1 / 2 else (1 / 4 + 1 / c) / 2
  have hβ_gt : 1 / 4 < β := by
    by_cases hc0 : c ≤ 0
    · simp [β, hc0]; norm_num
    · have := one_div_lt_one_div_of_lt (lt_of_not_ge hc0) hc
      simp only [β, hc0, ↓reduceIte]; linarith
  have hβ_pos : 0 < β := by linarith
  let f : ℝ → ℝ := fun r ↦ ((r - a) ^ 2 + 1) ^ (-β)
  have hf_smooth : ContDiff ℝ ⊤ f :=
    (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).rpow_const_of_ne
      fun r ↦ by positivity
  have hbase_deriv (r : ℝ) : HasDerivAt (fun s ↦ (s - a) ^ 2 + 1) (2 * (r - a)) r :=
    ((((hasDerivAt_id r).sub_const a).pow 2).add_const 1).congr_deriv (by simp only [id_eq]; ring)
  have hf_deriv (r : ℝ) :
      deriv f r = -2 * β * (r - a) * ((r - a) ^ 2 + 1) ^ (-β - 1) := by
    rw [((hbase_deriv r).rpow_const (p := -β) (Or.inl (by positivity))).deriv]; ring
  have hf_sq (r : ℝ) : f r ^ 2 = ((r - a) ^ 2 + 1) ^ (-(2 * β)) := by
    dsimp [f]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : 0 ≤ (r - a) ^ 2 + 1)]
    congr 1; ring
  have hshift_int : IntegrableOn (fun r ↦ (r - a + 1) ^ (-(4 * β))) (Ici a) volume := by
    have hIoi1 : IntegrableOn (fun y : ℝ ↦ y ^ (-(4 * β))) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hbd : ∀ᶠ R in atTop,
        ∫ r in a..R, (r - a + 1) ^ (-(4 * β)) ≤ ∫ y in Ioi (1 : ℝ), y ^ (-(4 * β)) := by
      filter_upwards [eventually_ge_atTop a] with R haR
      have hcomp : ∫ r in a..R, (r - a + 1) ^ (-(4 * β)) =
          ∫ y in (1 : ℝ)..(R - a + 1), y ^ (-(4 * β)) := by
        have htr := intervalIntegral.integral_comp_add_right
          (a := a) (b := R) (fun y : ℝ ↦ y ^ (-(4 * β))) (1 - a)
        have heq : (fun r ↦ (r - a + 1) ^ (-(4 * β))) =
            fun r ↦ (r + (1 - a)) ^ (-(4 * β)) := by ext r; ring_nf
        rw [heq, htr]; congr 1 <;> ring
      rw [hcomp, intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ R - a + 1)]
      refine setIntegral_mono_set hIoi1 ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        Real.rpow_nonneg (zero_lt_one.trans hy).le _
    refine integrableOn_Ici_of_nonneg_interval_bound
      (fun r hr ↦ Real.rpow_nonneg (by linarith [hr.out]) _) (fun R _ ↦ ?_) hbd
    have hcont : ContinuousOn (fun r ↦ (r - a + 1) ^ (-(4 * β))) (Icc a R) :=
      ((continuousOn_id.sub continuousOn_const).add continuousOn_const).rpow_const
        fun r hr ↦ Or.inl (by simp only [Pi.add_apply, Pi.sub_apply, id_eq]; linarith [hr.1])
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_int : IntegrableOn (fun r ↦ f r ^ 2) (Ici a) volume := by
    refine (hshift_int.const_mul (2 ^ (2 * β))).mono'
      (hf_smooth.continuous.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hrx : 0 ≤ r - a := sub_nonneg.mpr hr
    have hcmp : (r - a + 1) ^ 2 / 2 ≤ (r - a) ^ 2 + 1 := by nlinarith [sq_nonneg (r - a - 1)]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hcmp (by linarith : -(2 * β) ≤ 0)
    have hrhs : ((r - a + 1) ^ 2 / 2) ^ (-(2 * β)) =
        2 ^ (2 * β) * (r - a + 1) ^ (-(4 * β)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by norm_num),
        ← Real.rpow_natCast (r - a + 1) 2, ← Real.rpow_mul (by linarith),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
      ring_nf
    rw [Real.norm_of_nonneg (sq_nonneg _), hf_sq r]; linarith [hpow, hrhs]
  have hdf_int : IntegrableOn (fun r ↦ (r - a) ^ 2 * deriv f r ^ 2) (Ici a) volume := by
    refine (hf_int.const_mul (4 * β ^ 2)).mono'
      (((continuous_id.sub continuous_const).pow 2).mul
        ((hf_smooth.continuous_deriv (by simp)).pow 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r _
    have hpos : 0 < (r - a) ^ 2 + 1 := by positivity
    have hsqp : (((r - a) ^ 2 + 1) ^ (-β - 1)) ^ 2 = ((r - a) ^ 2 + 1) ^ (-2 * β - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; ring_nf
    have hle1 : (r - a) ^ 4 ≤ ((r - a) ^ 2 + 1) ^ 2 := by
      calc (r - a) ^ 4 = ((r - a) ^ 2) ^ 2 := by ring
        _ ≤ ((r - a) ^ 2 + 1) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2
    have hmul : ((r - a) ^ 2 + 1) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 2) = f r ^ 2 := by
      rw [hf_sq r, ← Real.rpow_natCast ((r - a) ^ 2 + 1) 2, ← Real.rpow_add hpos]; ring_nf
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hf_deriv r]
    calc
      (r - a) ^ 2 * (-2 * β * (r - a) * ((r - a) ^ 2 + 1) ^ (-β - 1)) ^ 2
          = 4 * β ^ 2 * ((r - a) ^ 4 * ((r - a) ^ 2 + 1) ^ (-2 * β - 2)) := by
              rw [mul_pow, mul_pow, hsqp]; ring
      _ ≤ 4 * β ^ 2 * (((r - a) ^ 2 + 1) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 2)) := by
            have : 0 ≤ ((r - a) ^ 2 + 1) ^ (-2 * β - 2) := by positivity
            gcongr
      _ = 4 * β ^ 2 * f r ^ 2 := by rw [hmul]
  have hdecay : Tendsto (fun R ↦ (R - a) * f R ^ 2) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun R : ℝ ↦ (R - a) ^ (-(4 * β - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
      (by filter_upwards [eventually_ge_atTop (a + 1)] with R hR
          exact mul_nonneg (by linarith) (sq_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with R hR
    have hRa : 0 < R - a := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hRa)
      (by linarith : (R - a) ^ 2 ≤ (R - a) ^ 2 + 1) (by linarith : -(2 * β) ≤ 0)
    have hrhs : (R - a) * ((R - a) ^ 2) ^ (-(2 * β)) = (R - a) ^ (-(4 * β - 1)) := by
      rw [← Real.rpow_natCast (R - a) 2, ← Real.rpow_mul hRa.le]
      conv_lhs => lhs; rw [← Real.rpow_one (R - a)]
      rw [← Real.rpow_add hRa]; ring_nf
    rw [hf_sq R, ← hrhs]; exact mul_le_mul_of_nonneg_left hpow hRa.le
  have hmid_int :
      IntegrableOn (fun r ↦ (r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 1)) (Ici a) volume := by
    refine hf_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r _
    have hpos : 0 < (r - a) ^ 2 + 1 := by positivity
    have hle := mul_le_mul_of_nonneg_right (by linarith : (r - a) ^ 2 ≤ (r - a) ^ 2 + 1)
      (Real.rpow_nonneg hpos.le (-2 * β - 1))
    have hmul : ((r - a) ^ 2 + 1) * ((r - a) ^ 2 + 1) ^ (-2 * β - 1) = f r ^ 2 := by
      rw [hf_sq r]; conv_lhs => lhs; rw [← Real.rpow_one ((r - a) ^ 2 + 1)]
      rw [← Real.rpow_add hpos]; ring_nf
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le (-2 * β - 1)))]
    linarith [hmul]
  have hibp :
      ∫ r in Ici a, f r ^ 2 =
        4 * β * ∫ r in Ici a, (r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 1) := by
    have hd_all : ∀ r ∈ Ici a,
        HasDerivAt (fun s ↦ (s - a) * f s ^ 2)
          (f r ^ 2 - 4 * β * ((r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 1))) r := fun r _ ↦ by
      have hf2 := (hbase_deriv r).rpow_const (p := -(2 * β)) (Or.inl (by positivity))
      convert ((hasDerivAt_id r).sub_const a).mul hf2 using 1
      · funext s; simp [hf_sq s]
      · simp [hf_sq r]; ring
    have hf_ioi : IntegrableOn (fun r ↦ f r ^ 2) (Ioi a) volume := by
      rwa [IntegrableOn, restrict_Ioi_eq_restrict_Ici]
    have hmid_ioi : IntegrableOn
        (fun r ↦ 4 * β * ((r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 1)))
        (Ioi a) volume := by
      rw [IntegrableOn, restrict_Ioi_eq_restrict_Ici]; exact hmid_int.const_mul _
    have hzero := integral_Ioi_of_hasDerivAt_of_tendsto' hd_all (hf_ioi.sub hmid_ioi) hdecay
    simp only [sub_self, zero_mul] at hzero
    rw [MeasureTheory.integral_sub hf_ioi hmid_ioi, integral_const_mul] at hzero
    rw [← restrict_Ioi_eq_restrict_Ici]; linarith
  have hderiv_le :
      ∫ r in Ici a, (r - a) ^ 2 * deriv f r ^ 2 ≤ β * ∫ r in Ici a, f r ^ 2 := by
    have hmono :
        ∫ r in Ici a, (r - a) ^ 2 * deriv f r ^ 2 ≤
          ∫ r in Ici a, 4 * β ^ 2 * ((r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 1)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun r ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (hmid_int.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r _
      have hpos : 0 < (r - a) ^ 2 + 1 := by positivity
      have hsqp : (((r - a) ^ 2 + 1) ^ (-β - 1)) ^ 2 = ((r - a) ^ 2 + 1) ^ (-2 * β - 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; ring_nf
      have hmul : ((r - a) ^ 2 + 1) * ((r - a) ^ 2 + 1) ^ (-2 * β - 2) =
          ((r - a) ^ 2 + 1) ^ (-2 * β - 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one ((r - a) ^ 2 + 1)]
        rw [← Real.rpow_add hpos]; ring_nf
      rw [hf_deriv r]
      calc
        (r - a) ^ 2 * (-2 * β * (r - a) * ((r - a) ^ 2 + 1) ^ (-β - 1)) ^ 2
            = 4 * β ^ 2 * (r - a) ^ 2 *
                ((r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 2)) := by
                rw [mul_pow, mul_pow, hsqp]; ring
        _ ≤ 4 * β ^ 2 * (r - a) ^ 2 *
              (((r - a) ^ 2 + 1) * ((r - a) ^ 2 + 1) ^ (-2 * β - 2)) := by
              have : 0 ≤ 4 * β ^ 2 * (r - a) ^ 2 := by positivity
              have : (r - a) ^ 2 ≤ (r - a) ^ 2 + 1 := by linarith
              have : 0 ≤ ((r - a) ^ 2 + 1) ^ (-2 * β - 2) := Real.rpow_nonneg hpos.le _
              gcongr
        _ = 4 * β ^ 2 * ((r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 1)) := by
              rw [hmul]; ring
    rw [integral_const_mul] at hmono
    have hfactor : 4 * β ^ 2 * ∫ r in Ici a, (r - a) ^ 2 * ((r - a) ^ 2 + 1) ^ (-2 * β - 1) =
        β * ∫ r in Ici a, f r ^ 2 := by rw [hibp]; ring
    linarith
  have hf_int_pos : 0 < ∫ r in Ici a, f r ^ 2 := by
    have hiv_pos : 0 < ∫ r in a..(a + 1), f r ^ 2 :=
      intervalIntegral.integral_pos (by linarith) (hf_smooth.continuous.pow 2).continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨a, ⟨le_rfl, by linarith⟩, by dsimp [f]; positivity⟩
    have hsub : ∫ r in a..(a + 1), f r ^ 2 ≤ ∫ r in Ici a, f r ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hf_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hr ↦ hr.1.le)
    linarith
  refine ⟨f, hf_smooth, hf_int, hdf_int, hdecay, ?_⟩
  by_cases hc0 : c ≤ 0
  · have hdn : 0 ≤ ∫ r in Ici a, (r - a) ^ 2 * deriv f r ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [mul_nonpos_of_nonpos_of_nonneg hc0 hdn]
  · have hcpos : 0 < c := lt_of_not_ge hc0
    have hcβ : c * β < 1 := by
      have hinv := one_div_lt_one_div_of_lt hcpos hc
      exact (lt_div_iff₀' hcpos).mp (by simp only [β, hc0, ↓reduceIte]; linarith)
    calc c * ∫ r in Ici a, (r - a) ^ 2 * deriv f r ^ 2
        ≤ c * (β * ∫ r in Ici a, f r ^ 2) := mul_le_mul_of_nonneg_left hderiv_le hcpos.le
      _ = (c * β) * ∫ r in Ici a, f r ^ 2 := by ring
      _ < 1 * ∫ r in Ici a, f r ^ 2 := mul_lt_mul_of_pos_right hcβ hf_int_pos
      _ = ∫ r in Ici a, f r ^ 2 := one_mul _

/-- Necessity of asymptotic decay: the constant function `1` has zero derivative everywhere yet
violates the decay-free bounded-interval Hardy bound on every nondegenerate `[b, R]`. -/
theorem hardy_interval_const_one_violation {a b R : ℝ} (hbR : b < R) :
    ¬ Tendsto (fun r ↦ (r - a) * ((fun _ : ℝ ↦ (1 : ℝ)) r) ^ 2) atTop (𝓝 0) ∧
      4 * ∫ r in b..R, (r - a) ^ 2 * deriv (fun _ : ℝ ↦ (1 : ℝ)) r ^ 2 <
        ∫ r in b..R, ((fun _ : ℝ ↦ (1 : ℝ)) r) ^ 2 := by
  refine ⟨fun hlim ↦ ?_, by simp [hbR]⟩
  have hev : ∀ᶠ r in atTop, r - a < 1 := by
    simpa using hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨r, hr1, hr2⟩ := (hev.and (eventually_ge_atTop (a + 1))).exists
  linarith

/-- Negative half-line witness: the constant function `1` has `(r - a) ^ 2 * (1') ^ 2 = 0`
integrable on `[b, ∞)` yet `1 ^ 2` fails to be integrable on `[b, ∞)`. -/
theorem not_integrableOn_const_one_sq (b : ℝ) :
    ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ 2) (Ici b) volume := by
  intro hint
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi b) volume := by
    simpa [IntegrableOn, restrict_Ioi_eq_restrict_Ici] using hint
  simp [integrableOn_const_iff] at h1

/-- General Riccati endpoint obstruction: on `[b, R]`, if `μ` is continuous on `[b, R]`,
differentiable on `(b, R)` with derivative `dμ`, `0 < W r` and
`0 ≤ riccatiPotential (dμ r) (μ r) (W r)` on `(b, R)`, and `0 ≤ μ b`, `μ R ≤ 0`, then `μ` vanishes
identically on `[b, R]`. -/
theorem eq_zero_on_Icc_of_riccatiPotential_nonneg {W μ dμ : ℝ → ℝ} {b R : ℝ}
    (hbR : b ≤ R) (hμ_cont : ContinuousOn μ (Icc b R))
    (hμ_deriv : ∀ r ∈ Ioo b R, HasDerivAt μ (dμ r) r)
    (hW_pos : ∀ r ∈ Ioo b R, 0 < W r)
    (hpot_nonneg : ∀ r ∈ Ioo b R, 0 ≤ riccatiPotential (dμ r) (μ r) (W r))
    (hb_nonneg : 0 ≤ μ b) (hR_nonpos : μ R ≤ 0) :
    ∀ r ∈ Icc b R, μ r = 0 := by
  have hdμ_nonneg : ∀ r ∈ interior (Icc b R), 0 ≤ dμ r := fun r hr ↦ by
    rw [interior_Icc] at hr
    have hpot := hpot_nonneg r hr
    rw [riccatiPotential_def] at hpot
    have hsq : 0 ≤ μ r ^ 2 / W r := div_nonneg (sq_nonneg _) (hW_pos r hr).le
    linarith
  have hmono : MonotoneOn μ (Icc b R) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b R) hμ_cont
      (fun r hr ↦ (hμ_deriv r (interior_Icc (a := b) (b := R) ▸ hr)).hasDerivWithinAt)
      hdμ_nonneg
  intro r hr
  linarith [hmono ⟨le_rfl, hbR⟩ hr hr.1, hmono hr ⟨hbR, le_rfl⟩ hr.2]

/-- Exact endpoint-vanishing Riccati obstruction (`μ b = 0`, `μ R = 0` forces `μ = 0` on `[b, R]`),
stated directly with `0 ≤ dμ r - μ r ^ 2 / W r`. -/
theorem eq_zero_on_Icc_of_riccatiPotential_nonneg_of_eq_zero {W μ dμ : ℝ → ℝ} {b R : ℝ}
    (hbR : b ≤ R) (hμ_cont : ContinuousOn μ (Icc b R))
    (hμ_deriv : ∀ r ∈ Ioo b R, HasDerivAt μ (dμ r) r)
    (hW_pos : ∀ r ∈ Ioo b R, 0 < W r)
    (hpot_nonneg : ∀ r ∈ Ioo b R, 0 ≤ dμ r - μ r ^ 2 / W r)
    (hb_zero : μ b = 0) (hR_zero : μ R = 0) :
    ∀ r ∈ Icc b R, μ r = 0 :=
  eq_zero_on_Icc_of_riccatiPotential_nonneg hbR hμ_cont hμ_deriv hW_pos
    (fun r hr ↦ by simpa [riccatiPotential_def] using hpot_nonneg r hr) hb_zero.ge hR_zero.le

/-- Concrete negative witness for the Riccati endpoint obstruction: `μ r = r * (1 - r)` vanishes at
both `0` and `1` and is positive at `1 / 2`, hence cannot have nonnegative Riccati potential with
weight `W = 1` across `(0, 1)`. -/
theorem not_riccatiPotential_nonneg_arch :
    let μ : ℝ → ℝ := fun r ↦ r * (1 - r)
    μ 0 = 0 ∧ μ 1 = 0 ∧
      ¬ (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ riccatiPotential (deriv μ r) (μ r) 1) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun hpot ↦ ?_⟩
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (deriv (fun r : ℝ ↦ r * (1 - r)) r) r :=
    fun r _ ↦
      ((hasDerivAt_id r).mul ((hasDerivAt_id r).const_sub 1)).differentiableAt.hasDerivAt
  have hhalf := eq_zero_on_Icc_of_riccatiPotential_nonneg (W := fun _ ↦ 1) zero_le_one
    (by fun_prop) hd (fun _ _ ↦ zero_lt_one) hpot (by norm_num) (by norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at hhalf

/-- Concrete active Riccati witness recovering the classical `(4 * r ^ 2)⁻¹` Hardy inequality on
`[b, ∞)` (`0 < b`) from the Riccati multiplier `μ r = -(2 * r)⁻¹` and weight `W = 1`. -/
theorem integral_Ici_inv_sq_mul_sq_le {f df : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf_deriv : ∀ r ∈ Ici b, HasDerivAt f (df r) r)
    (hdf_cont : ContinuousOn df (Ici b))
    (hdf_int : IntegrableOn (fun r ↦ df r ^ 2) (Ici b) volume)
    (hdecay : Tendsto (fun R ↦ -(2 * R)⁻¹ * f R ^ 2) atTop (𝓝 0)) :
    IntegrableOn (fun r ↦ (4 * r ^ 2)⁻¹ * f r ^ 2) (Ici b) volume ∧
      ∫ r in Ici b, (4 * r ^ 2)⁻¹ * f r ^ 2 ≤
        (∫ r in Ici b, df r ^ 2) + (2 * b)⁻¹ * f b ^ 2 := by
  let W : ℝ → ℝ := fun _ ↦ 1
  let μ : ℝ → ℝ := fun r ↦ -(2 * r)⁻¹
  let dμ : ℝ → ℝ := fun r ↦ (2 * r ^ 2)⁻¹
  have hμ_deriv : ∀ r ∈ Ici b, HasDerivAt μ (dμ r) r := fun r hr ↦ by
    have hr0 : 2 * r ≠ 0 := by linarith [hb.trans_le hr]
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
    convert (h2.inv hr0).neg using 1
    dsimp [dμ]; field_simp [(hb.trans_le hr).ne']
  have hpot_eq (r : ℝ) (hr : 0 < r) :
      riccatiPotential (dμ r) (μ r) (W r) = (4 * r ^ 2)⁻¹ := by
    rw [riccatiPotential_def]; dsimp [W, μ, dμ]; field_simp [hr.ne']; ring
  have hdμ_cont : ContinuousOn dμ (Ici b) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).inv₀ fun r hr ↦
      (mul_pos two_pos (sq_pos_of_pos (hb.trans_le hr))).ne'
  have hric := integrableOn_and_integral_Ici_riccatiPotential_le (W := W) (μ := μ) (dμ := dμ)
    continuousOn_const hdμ_cont hdf_cont hμ_deriv hf_deriv (fun _ _ ↦ zero_lt_one)
    (fun r hr ↦ by rw [hpot_eq r (hb.trans_le hr)]; positivity)
    (by simpa [W] using hdf_int) hdecay
  have hcongr_int :
      (fun r ↦ riccatiPotential (dμ r) (μ r) (W r) * f r ^ 2) =ᶠ[ae (volume.restrict (Ici b))]
        fun r ↦ (4 * r ^ 2)⁻¹ * f r ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    rw [hpot_eq r (hb.trans_le hr)]
  refine ⟨hric.1.congr_fun_ae hcongr_int, ?_⟩
  rw [← integral_congr_ae hcongr_int]
  have hbd : (∫ r in Ici b, W r * df r ^ 2) - μ b * f b ^ 2 =
      (∫ r in Ici b, df r ^ 2) + (2 * b)⁻¹ * f b ^ 2 := by
    dsimp [W, μ]; simp only [one_mul, neg_mul, sub_neg_eq_add]
  linarith [hric.2, hbd]

end SharpnessAndObstruction

end MeasureTheory
