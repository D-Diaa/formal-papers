/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Perron.Barrier

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.PDE.Perron.Regular

/-!
# Planar Perron Barriers and Punctured-Disk Non-Regularity

This module constructs two fundamental classes of planar Perron barriers on open subsets of `ℂ` and
establishes the sharpness of continuum-based regularity criteria at isolated boundary punctures:

1. **Universal cube-root slit barrier (`PaperLib.Complex.slitCubeRootBarrier`)**: the globally
   continuous function `ζ ↦ ‖ζ‖ ^ (1 / 3) * cos (arccos (ζ.re / ‖ζ‖) / 3)` on `ℂ`, which satisfies
   the global pinching bounds `(1 / 2) * ‖ζ‖ ^ (1 / 3) ≤ slitCubeRootBarrier ζ ≤ ‖ζ‖ ^ (1 / 3)` and
   agrees on `Complex.slitPlane` with the harmonic real part `(ζ ^ ((1 / 3 : ℝ) : ℂ)).re` of the
   principal complex cube root. Composing with a rigid similarity map around an exterior line
   segment yields `PaperLib.Complex.exists_isBarrier_of_disjoint_segment`.
2. **Affine disk and sphere barrier (`PaperLib.Complex.isBarrier_sq_sub_re_conj_mul`)**: for any
   domain `Ω ⊆ Metric.ball c R` (`R > 0`) and boundary point `ξ ∈ Metric.sphere c R`, the affine
   harmonic function `z ↦ R ^ 2 - (star (ξ - c) * (z - c)).re` is a Perron barrier for `Ω` at `ξ`,
   proving Dirichlet regularity of every boundary point of an open disk
   (`PaperLib.Complex.forall_mem_frontier_ball_exists_isBarrier`).
3. **Punctured-disk non-regularity**
   (`PaperLib.Complex.not_exists_isBarrier_punctured_ball_center`): on the punctured unit disk
   `Ω = Metric.ball 0 1 \ {0}`, the puncture `0` lies in `frontier Ω` yet admits no Perron barrier,
   demonstrating that non-degenerate exterior continua cannot be shrunk to isolated points in two
   dimensions.

## Main definitions

* `PaperLib.Complex.slitCubeRootBarrier`: universal continuous cube-root barrier on `ℂ`.

## Main results

* `PaperLib.Complex.slitCubeRootBarrier_def`: defining formula for
  `PaperLib.Complex.slitCubeRootBarrier`.
* `PaperLib.Complex.slitCubeRootBarrier_zero`: evaluation of `PaperLib.Complex.slitCubeRootBarrier`
  at `0`.
* `PaperLib.Complex.half_mul_rpow_le_slitCubeRootBarrier`: global lower bound by
  `(1 / 2) * ‖ζ‖ ^ (1 / 3)`.
* `PaperLib.Complex.slitCubeRootBarrier_le_rpow`: global upper bound on `|slitCubeRootBarrier ζ|`.
* `PaperLib.Complex.slitCubeRootBarrier_pos`: strict positivity away from `0`.
* `PaperLib.Complex.continuous_slitCubeRootBarrier`: continuity of
  `PaperLib.Complex.slitCubeRootBarrier` on `ℂ`.
* `PaperLib.Complex.slitCubeRootBarrier_eq_re_cpow`: agreement with `(ζ ^ ((1 / 3 : ℝ) : ℂ)).re`
  on `Complex.slitPlane`.
* `PaperLib.Complex.harmonicOnNhd_slitCubeRootBarrier`: harmonicity on `Complex.slitPlane`.
* `PaperLib.Complex.exists_isBarrier_of_disjoint_segment`: existence of a Perron barrier at any
  exterior point admitting a short exterior line segment disjoint from `Ω`.
* `PaperLib.Complex.isBarrier_sq_sub_re_conj_mul`: explicit affine Perron barrier on subsets of an
  open disk at points of the bounding circle.
* `PaperLib.Complex.forall_mem_frontier_ball_exists_isBarrier`: every frontier point of an open
  disk in `ℂ` admits a Perron barrier.
* `PaperLib.Complex.not_exists_isBarrier_punctured_ball_center`: the center `0` belongs to the
  frontier of `Metric.ball (0 : ℂ) 1 \ {0}` and admits no Perron barrier.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI: `10.1007/978-3-642-61798-0`.
* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995,
  DOI: `10.1017/cbo9780511623776`.
-/

public section

open Complex Filter InnerProductSpace Metric Set Topology

namespace PaperLib.Complex

/-! ### Universal continuous cube-root slit barrier -/

/-- Universal continuous cube-root barrier `‖ζ‖ ^ (1 / 3) * cos (arccos (ζ.re / ‖ζ‖) / 3)` on `ℂ`,
which extends `(ζ ^ ((1 / 3 : ℝ) : ℂ)).re` continuously across the negative real axis. -/
noncomputable def slitCubeRootBarrier (ζ : ℂ) : ℝ :=
  ‖ζ‖ ^ (1 / 3 : ℝ) * Real.cos (Real.arccos (ζ.re / ‖ζ‖) / 3)

/-- Defining formula for `PaperLib.Complex.slitCubeRootBarrier`. -/
theorem slitCubeRootBarrier_def (ζ : ℂ) :
    slitCubeRootBarrier ζ = ‖ζ‖ ^ (1 / 3 : ℝ) * Real.cos (Real.arccos (ζ.re / ‖ζ‖) / 3) := by
  rfl

/-- `PaperLib.Complex.slitCubeRootBarrier` vanishes at the origin. -/
@[simp, grind =]
theorem slitCubeRootBarrier_zero : slitCubeRootBarrier 0 = 0 := by
  rw [slitCubeRootBarrier_def, norm_zero, Real.zero_rpow (by positivity), zero_mul]

/-- Global lower bound `(1 / 2) * ‖ζ‖ ^ (1 / 3) ≤ slitCubeRootBarrier ζ` on `ℂ`. -/
theorem half_mul_rpow_le_slitCubeRootBarrier (ζ : ℂ) :
    (1 / 2 : ℝ) * ‖ζ‖ ^ (1 / 3 : ℝ) ≤ slitCubeRootBarrier ζ := by
  rw [slitCubeRootBarrier_def]
  have h0 : 0 ≤ Real.arccos (ζ.re / ‖ζ‖) / 3 :=
    div_nonneg (Real.arccos_nonneg _) (by positivity)
  have h1 : Real.arccos (ζ.re / ‖ζ‖) / 3 ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by positivity)
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (Real.arccos (ζ.re / ‖ζ‖) / 3) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨h0, h1.trans (div_le_self Real.pi_pos.le (by norm_num))⟩
      ⟨div_nonneg Real.pi_pos.le (by positivity), div_le_self Real.pi_pos.le (by norm_num)⟩ h1
  have hrpow : 0 ≤ ‖ζ‖ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg ζ) _
  nlinarith

/-- Global upper bound `|slitCubeRootBarrier ζ| ≤ ‖ζ‖ ^ (1 / 3)` on `ℂ`. -/
theorem slitCubeRootBarrier_le_rpow (ζ : ℂ) :
    |slitCubeRootBarrier ζ| ≤ ‖ζ‖ ^ (1 / 3 : ℝ) := by
  rw [slitCubeRootBarrier_def, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ζ) (1 / 3 : ℝ))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg ζ) _) (Real.abs_cos_le_one _)

/-- Away from `0`, `PaperLib.Complex.slitCubeRootBarrier` is strictly positive. -/
theorem slitCubeRootBarrier_pos {ζ : ℂ} (hζ : ζ ≠ 0) : 0 < slitCubeRootBarrier ζ := by
  have hrpow : 0 < ‖ζ‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hζ) _
  linarith [half_mul_rpow_le_slitCubeRootBarrier ζ]

/-- `PaperLib.Complex.slitCubeRootBarrier` is continuous on all of `ℂ`. -/
@[continuity, fun_prop]
theorem continuous_slitCubeRootBarrier : Continuous slitCubeRootBarrier := by
  rw [continuous_iff_continuousAt]
  intro ζ
  have hrpow_cont : Continuous fun w : ℂ ↦ ‖w‖ ^ (1 / 3 : ℝ) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [ContinuousAt, slitCubeRootBarrier_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (f := fun w ↦ ‖slitCubeRootBarrier w‖) (g := fun w ↦ ‖w‖ ^ (1 / 3 : ℝ))
      (fun _ ↦ norm_nonneg _)
      (fun w ↦ (Real.norm_eq_abs _).trans_le (slitCubeRootBarrier_le_rpow w)) ?_
    simpa [Real.zero_rpow (by positivity : (1 / 3 : ℝ) ≠ 0)] using hrpow_cont.tendsto (0 : ℂ)
  · have hdiv : ContinuousAt (fun w : ℂ ↦ w.re / ‖w‖) ζ :=
      continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hζ)
    exact hrpow_cont.continuousAt.mul
      (Real.continuous_cos.continuousAt.comp ((hdiv.arccos).div_const 3))

/-- On `Complex.slitPlane`, `PaperLib.Complex.slitCubeRootBarrier ζ` equals the real part of the
principal complex cube root `ζ ^ ((1 / 3 : ℝ) : ℂ)`. -/
theorem slitCubeRootBarrier_eq_re_cpow {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    slitCubeRootBarrier ζ = (ζ ^ ((1 / 3 : ℝ) : ℂ)).re := by
  have hζ0 : ζ ≠ 0 := slitPlane_ne_zero hζ
  have harg_lt : |ζ.arg| < Real.pi :=
    abs_lt.mpr ⟨neg_pi_lt_arg ζ, lt_of_le_of_ne (arg_le_pi ζ) (slitPlane_arg_ne_pi hζ)⟩
  have harccos : Real.arccos (ζ.re / ‖ζ‖) = |ζ.arg| := by
    rw [← cos_arg hζ0, ← Real.cos_abs]
    exact Real.arccos_cos (abs_nonneg _) harg_lt.le
  have hcos : Real.cos (Real.arccos (ζ.re / ‖ζ‖) / 3) = Real.cos (ζ.arg / 3) := by
    have habs : |ζ.arg| / 3 = |ζ.arg / 3| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3)]
    rw [harccos, habs, Real.cos_abs]
  rw [slitCubeRootBarrier_def, hcos, cpow_def_of_ne_zero hζ0, exp_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hζ0)]
  congr 2
  · simp [log_re]
  · simp [log_im, div_eq_mul_inv]

/-- `PaperLib.Complex.slitCubeRootBarrier` is harmonic on `Complex.slitPlane`. -/
theorem harmonicOnNhd_slitCubeRootBarrier :
    HarmonicOnNhd slitCubeRootBarrier Complex.slitPlane := by
  intro ζ hζ
  have heq : slitCubeRootBarrier =ᶠ[𝓝 ζ] fun w : ℂ ↦ (w ^ ((1 / 3 : ℝ) : ℂ)).re := by
    filter_upwards [isOpen_slitPlane.mem_nhds hζ] with w hw
    exact slitCubeRootBarrier_eq_re_cpow hw
  exact (harmonicAt_congr_nhds heq).2 ((analyticAt_id.cpow analyticAt_const hζ).harmonicAt_re)

/-! ### Exterior-segment Perron barrier -/

/-- **Exterior-segment Perron barrier.** Let `Ω ⊆ ℂ` be open, `ξ ∉ Ω`, `v ≠ 0`, and `ρ > 0`. If
the half-open exterior segment `{ξ + t * v | t ∈ (0, ρ]}` is disjoint from `Ω`, then `ξ` admits a
Perron barrier relative to `Ω`. -/
theorem exists_isBarrier_of_disjoint_segment {Ω : Set ℂ} {ξ v : ℂ} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hξ : ξ ∉ Ω) (hv : v ≠ 0) (hρ : 0 < ρ)
    (hseg : ∀ t ∈ Set.Ioc (0 : ℝ) ρ, ξ + (t : ℂ) * v ∉ Ω) :
    ∃ w : ℂ → ℝ, TauCeti.IsBarrier Ω ξ w := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : ℂ := (‖v‖ : ℂ)⁻¹ * v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, hv_pos.ne']
  have hu_ne : u ≠ 0 := by
    rw [← norm_ne_zero_iff, hu_norm]
    exact one_ne_zero
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
      ofReal_one]
  let r : ℝ := ρ * ‖v‖
  have hr : 0 < r := mul_pos hρ hv_pos
  let φ : ℂ → ℂ := fun z ↦ -(star u) * (z - ξ)
  let w₀ : ℂ → ℝ := fun z ↦ slitCubeRootBarrier (φ z)
  have hφ_slit : ∀ z ∈ Ω ∩ ball ξ r, φ z ∈ Complex.slitPlane := by
    intro z ⟨hzΩ, hzr⟩
    by_contra hz_not
    rw [mem_slitPlane_iff] at hz_not
    push Not at hz_not
    obtain ⟨hre, him⟩ := hz_not
    let s : ℝ := -(φ z).re
    have hs_nonneg : 0 ≤ s := neg_nonneg.mpr hre
    have hneg_φ : -φ z = (s : ℂ) := by
      apply Complex.ext
      · simp [s]
      · simp [him]
    have hz_eq : z - ξ = (s : ℂ) * u := by
      calc
        z - ξ = 1 * (z - ξ) := (one_mul _).symm
        _ = (u * star u) * (z - ξ) := by rw [hu_mul]
        _ = u * (-φ z) := by simp [φ, mul_assoc]
        _ = (s : ℂ) * u := by rw [hneg_φ, mul_comm]
    have hs_eq_norm : s = ‖z - ξ‖ := by
      rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nonneg, hu_norm, mul_one]
    have hs_lt : s < r := by
      simpa [hs_eq_norm, dist_eq_norm] using mem_ball.mp hzr
    rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
    · have hzx : z = ξ := sub_eq_zero.mp (by simp [hz_eq, ← hs0])
      exact hξ (hzx ▸ hzΩ)
    · let t : ℝ := s / ‖v‖
      have ht_mem : t ∈ Set.Ioc (0 : ℝ) ρ :=
        ⟨div_pos hs_pos hv_pos, (div_le_iff₀ hv_pos).mpr hs_lt.le⟩
      have htv : ξ + (t : ℂ) * v = z := by
        have hmul : (t : ℂ) * v = (s : ℂ) * u := by
          simp [t, u, div_eq_mul_inv, mul_assoc]
        rw [hmul, ← hz_eq, add_sub_cancel]
      exact hseg t ht_mem (htv ▸ hzΩ)
  have hw₀_harm : HarmonicOnNhd w₀ (Ω ∩ ball ξ r) := by
    intro z hz
    have hφ_an : AnalyticAt ℂ φ z :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    have hφ_cont : ContinuousAt φ z := hφ_an.continuousAt
    have heq : w₀ =ᶠ[𝓝 z] fun y : ℂ ↦ (φ y ^ ((1 / 3 : ℝ) : ℂ)).re := by
      filter_upwards [hφ_cont.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (hφ_slit z hz))]
        with y hy
      exact slitCubeRootBarrier_eq_re_cpow hy
    exact (harmonicAt_congr_nhds heq).2 ((hφ_an.cpow analyticAt_const (hφ_slit z hz)).harmonicAt_re)
  have hw₀_bar : TauCeti.IsBarrier (Ω ∩ ball ξ r) ξ w₀ := by
    refine ⟨hw₀_harm.neg.subharmonicOn, ?_, ?_, fun z _ hzξ ↦ ?_⟩
    · exact (continuous_slitCubeRootBarrier.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    · simp [w₀, φ]
    · exact slitCubeRootBarrier_pos
        (mul_ne_zero (neg_ne_zero.mpr (star_ne_zero.mpr hu_ne)) (sub_ne_zero.mpr hzξ))
  exact hw₀_bar.exists_isBarrier_of_inter hΩ (ball_mem_nhds ξ hr)

/-! ### Sphere and disk affine Perron barrier -/

/-- **Affine Perron barrier on subsets of a disk.** For `R > 0`, any `Ω ⊆ Metric.ball c R`, and any
boundary circle point `ξ ∈ Metric.sphere c R`, the affine harmonic function
`z ↦ R ^ 2 - (star (ξ - c) * (z - c)).re` is a Perron barrier for `Ω` at `ξ`. -/
theorem isBarrier_sq_sub_re_conj_mul {c ξ : ℂ} {R : ℝ} {Ω : Set ℂ}
    (hR : 0 < R) (hΩ : Ω ⊆ Metric.ball c R) (hξ : ξ ∈ Metric.sphere c R) :
    TauCeti.IsBarrier Ω ξ (fun z : ℂ ↦ R ^ 2 - (star (ξ - c) * (z - c)).re) := by
  let w : ℂ → ℝ := fun z ↦ R ^ 2 - (star (ξ - c) * (z - c)).re
  have hξR : ‖ξ - c‖ = R := mem_sphere_iff_norm.mp hξ
  have hid : ∀ z : ℂ, 2 * w z = ‖z - ξ‖ ^ 2 + (R ^ 2 - ‖z - c‖ ^ 2) := by
    intro z
    have hR2 : R ^ 2 = ‖ξ - c‖ ^ 2 := by rw [hξR]
    dsimp only [w]
    rw [hR2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.star_def, Complex.normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
    ring
  have hw_harm : HarmonicOnNhd (-w) Ω := by
    intro z _
    have han : AnalyticAt ℂ (fun y : ℂ ↦ star (ξ - c) * (y - c)) z :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    have hneg : -w = fun y : ℂ ↦ (star (ξ - c) * (y - c)).re - R ^ 2 := by
      ext y
      simp [w]
    rw [hneg]
    exact han.harmonicAt_re.sub (harmonicAt_const _)
  have hcl : closure Ω ⊆ closedBall c R :=
    (closure_mono hΩ).trans (closure_ball c hR.ne').subset
  refine ⟨hw_harm.subharmonicOn, ?_, ?_, fun z hz hzξ ↦ ?_⟩
  · exact (continuous_const.sub
      (continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
  · have hξ0 : 2 * w ξ = 0 := by simpa [hξR] using hid ξ
    linarith [hξ0]
  · have hzc : ‖z - c‖ ≤ R := mem_closedBall_iff_norm.mp (hcl hz)
    have hzc2 : ‖z - c‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (z - c)]) hzc
    have hzξ_pos : 0 < ‖z - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzξ))
    linarith [hid z]

/-- Every boundary point of an open disk `Metric.ball c R` (`R > 0`) in `ℂ` admits a Perron
barrier. -/
theorem forall_mem_frontier_ball_exists_isBarrier (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∀ ξ ∈ frontier (Metric.ball c R),
      ∃ w : ℂ → ℝ, TauCeti.IsBarrier (Metric.ball c R) ξ w := by
  rw [frontier_ball c hR.ne']
  exact fun ξ hξ ↦ ⟨_, isBarrier_sq_sub_re_conj_mul hR Subset.rfl hξ⟩

/-! ### Punctured-disk non-regularity sharpness -/

/-- **Punctured-disk non-regularity.** On the punctured unit disk `Ω = Metric.ball 0 1 \ {0}`, the
center `0` belongs to `frontier Ω` yet admits no Perron barrier relative to `Ω`. -/
theorem not_exists_isBarrier_punctured_ball_center :
    (0 : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1 \ {0}) ∧
      ¬ ∃ w : ℂ → ℝ, TauCeti.IsBarrier (Metric.ball (0 : ℂ) 1 \ {0}) 0 w := by
  let Ω : Set ℂ := ball (0 : ℂ) 1 \ {0}
  have hΩ_open : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset sdiff_subset
  have h0_cl : (0 : ℂ) ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := min (ε / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
    have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hr_lt_one : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨(r : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]
      exact hr_lt_one
    · exact mem_compl_singleton_iff.mpr (ofReal_ne_zero.mpr hr_pos.ne')
    · rw [dist_zero_left, Complex.norm_of_nonneg hr_pos.le]
      exact hr_lt_ε
  have hcl : closure Ω = closedBall (0 : ℂ) 1 := by
    refine Subset.antisymm
      (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
    rcases eq_or_ne z 0 with rfl | hz0
    · exact h0_cl
    · exact subset_closure ⟨hz, hz0⟩
  have hfr : frontier Ω = sphere (0 : ℂ) 1 ∪ {0} := by
    rw [hΩ_open.frontier_eq, hcl]
    ext z
    simp only [Ω, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_singleton_iff,
      mem_union, mem_sphere_zero_iff_norm]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · simp only [hz0, not_false_eq_true, and_true, or_false, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have h0_fr : (0 : ℂ) ∈ frontier Ω := by
    rw [hfr]
    exact Or.inr rfl
  refine ⟨h0_fr, ?_⟩
  rintro ⟨w₀, hw₀⟩
  have hreg : ∀ ξ ∈ frontier Ω, ∃ w : ℂ → ℝ, TauCeti.IsBarrier Ω ξ w := by
    intro ξ hξ
    rw [hfr] at hξ
    rcases hξ with hξ_sph | rfl
    · exact ⟨_, isBarrier_sq_sub_re_conj_mul zero_lt_one sdiff_subset hξ_sph⟩
    · exact ⟨w₀, hw₀⟩
  let g : ℂ → ℝ := fun z ↦ 1 - ‖z‖
  have hg_cont : ContinuousOn g (frontier Ω) :=
    (continuous_const.sub continuous_norm).continuousOn
  obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ_open hΩ_bdd hreg hg_cont
  have hu0 : u 0 = 1 := by
    simpa [g] using hu_fr h0_fr
  have hu_sph : ∀ z ∈ sphere (0 : ℂ) 1, u z = 0 := by
    intro z hz
    have hzf : z ∈ frontier Ω := by
      rw [hfr]
      exact Or.inl hz
    simpa [g, mem_sphere_zero_iff_norm.mp hz] using hu_fr hzf
  have hu_cont_cb : ContinuousOn u (closedBall (0 : ℂ) 1) := hcl ▸ hu_cont
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu_cont_cb
  have hu_nonpos : ∀ z ∈ Ω, u z ≤ 0 := by
    intro z hz
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    have hzn_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have hlog_pos : 0 < Real.log (2 / ‖z‖) :=
      Real.log_pos ((one_lt_div hzn_pos).mpr (by linarith))
    have hbound : ∀ δ : ℝ, 0 < δ → u z ≤ δ * Real.log (2 / ‖z‖) := by
      intro δ hδ
      let K : ℝ := |M| + 1
      let r : ℝ := min (‖z‖ / 2) (2 * Real.exp (-K / δ))
      have hr_pos : 0 < r := lt_min (half_pos hzn_pos) (mul_pos two_pos (Real.exp_pos _))
      have hr_lt_z : r < ‖z‖ := (min_le_left _ _).trans_lt (half_lt_self hzn_pos)
      let A : Set ℂ := ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r
      have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
      have hA_bdd : Bornology.IsBounded A := isBounded_ball.subset sdiff_subset
      have hA_sub : A ⊆ Ω := fun y hy ↦
        ⟨hy.1, fun hy0 ↦ hy.2 (hy0 ▸ mem_closedBall_self hr_pos.le)⟩
      have hA_cl : closure A ⊆ closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r :=
        closure_minimal
          (fun y hy ↦ ⟨ball_subset_closedBall hy.1, fun hyb ↦ hy.2 (ball_subset_closedBall hyb)⟩)
          (isClosed_closedBall.sdiff isOpen_ball)
      have hA_ne : ∀ y ∈ closure A, y ≠ 0 := fun y hy hy0 ↦
        (hA_cl hy).2 (hy0 ▸ mem_ball_self hr_pos)
      let Φ : ℂ → ℝ := fun y ↦ δ * Real.log (2 / ‖y‖)
      have hΦ_harm : HarmonicOnNhd Φ A := by
        intro y hy
        have hy0 : y ≠ 0 := (hA_sub hy).2
        have hfn : Φ =ᶠ[𝓝 y] fun x : ℂ ↦ (-δ) • Real.log ‖x‖ + δ * Real.log 2 := by
          filter_upwards [isOpen_ne.mem_nhds hy0] with x hx
          dsimp only [Φ]
          rw [Real.log_div two_ne_zero (norm_ne_zero_iff.mpr hx), smul_eq_mul]
          ring
        exact (harmonicAt_congr_nhds hfn).2
          (((analyticAt_id.harmonicAt_log_norm hy0).const_smul (c := -δ)).add (harmonicAt_const _))
      have hΦ_cont : ContinuousOn Φ (closure A) :=
        continuousOn_const.mul ((continuousOn_const.div continuous_norm.continuousOn
          fun y hy ↦ norm_ne_zero_iff.mpr (hA_ne y hy)).log fun y hy ↦
            div_ne_zero two_ne_zero (norm_ne_zero_iff.mpr (hA_ne y hy)))
      have hle_fr : ∀ y ∈ frontier A, u y ≤ Φ y := by
        intro y hy
        rw [hA_open.frontier_eq] at hy
        obtain ⟨hy_cl, hy_notA⟩ := hy
        have hy_cb := hA_cl hy_cl
        have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy_cb.1
        have hyr : r ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy_cb.2)
        have hor : ‖y‖ = 1 ∨ ‖y‖ = r := by
          by_cases hlt1 : ‖y‖ < 1
          · refine Or.inr (le_antisymm ?_ hyr)
            by_contra! hr_lt
            exact hy_notA ⟨mem_ball_zero_iff.mpr hlt1,
              by simpa [mem_closedBall_zero_iff] using hr_lt⟩
          · exact Or.inl (le_antisymm hy1 (not_lt.mp hlt1))
        rcases hor with hy_eq1 | hy_eqr
        · rw [hu_sph y (mem_sphere_zero_iff_norm.mpr hy_eq1)]
          dsimp only [Φ]
          rw [hy_eq1, div_one]
          exact mul_nonneg hδ.le (Real.log_nonneg one_le_two)
        · have huy : u y ≤ K := by
            have hMy : ‖u y‖ ≤ M := hM y hy_cb.1
            rw [Real.norm_eq_abs] at hMy
            linarith [le_abs_self (u y), le_abs_self M]
          have hexp_le : Real.exp (K / δ) ≤ 2 / r := by
            have hr_le : r ≤ 2 * Real.exp (-K / δ) := min_le_right _ _
            rw [le_div_iff₀ hr_pos]
            calc
              Real.exp (K / δ) * r ≤ Real.exp (K / δ) * (2 * Real.exp (-K / δ)) :=
                mul_le_mul_of_nonneg_left hr_le (Real.exp_pos _).le
              _ = 2 * Real.exp (K / δ + -K / δ) := by
                rw [Real.exp_add]
                ring
              _ = 2 := by
                have hsum : K / δ + -K / δ = 0 := by ring
                rw [hsum, Real.exp_zero, mul_one]
          have hK_le : K ≤ Φ y := by
            dsimp only [Φ]
            rw [hy_eqr, ← div_le_iff₀' hδ, ← Real.log_exp (K / δ)]
            exact Real.log_le_log (Real.exp_pos _) hexp_le
          exact huy.trans hK_le
      have hzA : z ∈ closure A := subset_closure
        ⟨hz.1, by simpa [mem_closedBall_zero_iff] using hr_lt_z⟩
      exact (hu_harm.mono hA_sub).subharmonicOn.le_of_le_frontier hA_open hA_bdd
        (hu_cont_cb.mono (hA_cl.trans sdiff_subset)) hΦ_harm hΦ_cont hle_fr z hzA
    by_contra! huz_pos
    have hspec := hbound (u z / 2 / Real.log (2 / ‖z‖)) (by positivity)
    rw [div_mul_cancel₀ _ hlog_pos.ne'] at hspec
    linarith
  have hneBot : (𝓝[Ω] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
  have htend : Tendsto u (𝓝[Ω] 0) (𝓝 (u 0)) :=
    (hu_cont 0 h0_cl).tendsto.mono_left (nhdsWithin_mono 0 subset_closure)
  have hu0_nonpos : u 0 ≤ 0 :=
    le_of_tendsto htend (eventually_nhdsWithin_of_forall hu_nonpos)
  linarith [hu0, hu0_nonpos]

end PaperLib.Complex
