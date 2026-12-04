module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial, Angular, and Off-Center Logarithmic Integrals on Punctured Disks

This module develops planar Lebesgue integration over concentric and off-center punctured disks in
`ℂ` under standard Lean axioms. Passing to polar coordinates around the origin yields general
radial reduction formulas, closed-form power-law and logarithmic area integrals, and angular
vanishing of nonzero integer harmonic modes. Translating to an arbitrary interior puncture `z : ℂ`
(`‖z‖ < R`, `0 < r`, `r ≤ R - ‖z‖`) and combining polar radial integration with Euclid's
intersecting chords identity yields the exact off-center inverse-square area integral.

## Main declarations

* `Complex.puncturedDisk`, `Complex.closedPuncturedDisk`: open punctured disk
  `Metric.ball c R \ Metric.closedBall z r` and closed punctured disk
  `Metric.closedBall c R \ Metric.ball z r`, with measurability and planar Lebesgue a.e. equality
  `Complex.closedPuncturedDisk_ae_eq_puncturedDisk`.
* `Complex.integral_puncturedDisk_radial`, `Complex.integral_puncturedDisk_radial_interval`:
  reduction of radial area integrals on `puncturedDisk 0 R 0 r` to one-dimensional integrals with
  factor `2 * Real.pi`.
* `Complex.integral_puncturedDisk_norm_rpow_of_ne`,
  `Complex.integral_puncturedDisk_norm_rpow_neg_two`,
  `Complex.integral_puncturedDisk_inv_norm_sq_origin`,
  `Complex.integral_puncturedDisk_inv_norm_pow_four`,
  `Complex.integral_puncturedDisk_even_shifted_rpow`: closed-form radial power-law and logarithmic
  integrals on concentric punctured disks.
* `Complex.integral_puncturedDisk_rpow_mul_phase_zpow_eq_zero`,
  `Complex.integral_puncturedDisk_zpow_mul_conj_zpow_eq_zero`: angular vanishing of nonzero
  integer harmonic modes `(w / ‖w‖) ^ k` (`k ≠ 0`) and mixed powers `w ^ m * conj w ^ n`
  (`m ≠ n`).
* `Complex.chordDist`, `Complex.chordDist_pos`, `Complex.sub_norm_le_chordDist`,
  `Complex.chordDist_mul_add_pi`, `Complex.norm_add_mul_exp_lt_iff_lt_chordDist`: directional
  chord distance from an interior point `z` to `{w : ‖w‖ = R}`, ray boundary characterization, and
  the intersecting chords identity.
* `Complex.integral_puncturedDisk_inv_norm_sq`,
  `Complex.integral_closedPuncturedDisk_inv_norm_sq`: exact off-center inverse-square area
  integral `(2 * Real.pi)⁻¹ * ∫ w in puncturedDisk 0 R z r, (‖w - z‖ ^ 2)⁻¹ =
  Real.log (R / r) + (1 / 2) * Real.log (1 - ‖z‖ ^ 2 / R ^ 2)`.
-/

public section

namespace Complex

open MeasureTheory Metric Set

/-! ### Open and closed punctured disks -/

/-- The open punctured disk `B(c, R) \ closedBall(z, r)` in `ℂ`. -/
noncomputable def puncturedDisk (c : ℂ) (R : ℝ) (z : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball c R \ Metric.closedBall z r

/-- The closed punctured disk `closedBall(c, R) \ B(z, r)` in `ℂ`. -/
noncomputable def closedPuncturedDisk (c : ℂ) (R : ℝ) (z : ℂ) (r : ℝ) : Set ℂ :=
  Metric.closedBall c R \ Metric.ball z r

/-- Definitional unfolding of `Complex.puncturedDisk`. -/
theorem puncturedDisk_def (c : ℂ) (R : ℝ) (z : ℂ) (r : ℝ) :
    puncturedDisk c R z r = Metric.ball c R \ Metric.closedBall z r := by
  rfl

/-- Definitional unfolding of `Complex.closedPuncturedDisk`. -/
theorem closedPuncturedDisk_def (c : ℂ) (R : ℝ) (z : ℂ) (r : ℝ) :
    closedPuncturedDisk c R z r = Metric.closedBall c R \ Metric.ball z r := by
  rfl

@[simp]
theorem mem_puncturedDisk {c : ℂ} {R : ℝ} {z : ℂ} {r : ℝ} {w : ℂ} :
    w ∈ puncturedDisk c R z r ↔ dist w c < R ∧ r < dist w z := by
  simp [puncturedDisk]

@[simp]
theorem mem_closedPuncturedDisk {c : ℂ} {R : ℝ} {z : ℂ} {r : ℝ} {w : ℂ} :
    w ∈ closedPuncturedDisk c R z r ↔ dist w c ≤ R ∧ r ≤ dist w z := by
  simp [closedPuncturedDisk]

/-- Every open punctured disk in `ℂ` is Borel measurable. -/
theorem measurableSet_puncturedDisk (c : ℂ) (R : ℝ) (z : ℂ) (r : ℝ) :
    MeasurableSet (puncturedDisk c R z r) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet

/-- Every closed punctured disk in `ℂ` is Borel measurable. -/
theorem measurableSet_closedPuncturedDisk (c : ℂ) (R : ℝ) (z : ℂ) (r : ℝ) :
    MeasurableSet (closedPuncturedDisk c R z r) :=
  Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet

/-- The closed and open punctured disks with the same centers and radii agree up to a set of
planar Lebesgue measure zero, since their difference lies in the union of two circles. -/
theorem closedPuncturedDisk_ae_eq_puncturedDisk (c : ℂ) (R : ℝ) (z : ℂ) (r : ℝ) :
    closedPuncturedDisk c R z r =ᵐ[MeasureTheory.volume] puncturedDisk c R z r := by
  rw [Filter.eventuallyEqSet_iff, ae_iff]
  have hsub :
      {w : ℂ | ¬ (w ∈ closedPuncturedDisk c R z r ↔ w ∈ puncturedDisk c R z r)} ⊆
        Metric.sphere c R ∪ Metric.sphere z r := by
    intro w hw
    simp only [mem_ofPred_eq, mem_closedPuncturedDisk, mem_puncturedDisk, mem_union,
      Metric.mem_sphere] at hw ⊢
    by_cases hR : dist w c = R
    · exact Or.inl hR
    · right
      have hr : dist w z = r := by
        by_contra hne
        apply hw
        constructor
        · rintro ⟨hc, hz⟩
          exact ⟨lt_of_le_of_ne hc hR, lt_of_le_of_ne' hz hne⟩
        · rintro ⟨hc, hz⟩
          exact ⟨hc.le, hz.le⟩
      exact hr
  exact measure_mono_null hsub
    (measure_union_null (Measure.addHaar_sphere volume c R) (Measure.addHaar_sphere volume z r))

/-! ### Polar coordinate helpers -/

private lemma polarCoord_symm_eq_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma continuous_complexPolarCoord_symm : Continuous Complex.polarCoord.symm := by
  rw [funext polarCoord_symm_eq_mul_exp]
  fun_prop

private lemma setIntegral_comp_polarCoord_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set ℂ} (hs : MeasurableSet s) (f : ℂ → E) :
    (∫ w in s, f w) =
      ∫ p in (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩ Complex.polarCoord.symm ⁻¹' s,
        p.1 • f (Complex.polarCoord.symm p) := by
  rw [← MeasureTheory.integral_indicator hs, ← Complex.integral_comp_polarCoord_symm]
  have hpre : MeasurableSet (Complex.polarCoord.symm ⁻¹' s) :=
    hs.preimage continuous_complexPolarCoord_symm.measurable
  change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
    p.1 • s.indicator f (Complex.polarCoord.symm p)) = _
  rw [← MeasureTheory.setIntegral_indicator hpre]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun p _ ↦ ?_
  by_cases hp : Complex.polarCoord.symm p ∈ s
  · have hp' : p ∈ Complex.polarCoord.symm ⁻¹' s := hp
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
  · have hp' : p ∉ Complex.polarCoord.symm ⁻¹' s := hp
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp', smul_zero]

private lemma polarPreimage_puncturedDisk_origin {r R : ℝ} (hr : 0 < r) :
    (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
        Complex.polarCoord.symm ⁻¹' puncturedDisk 0 R 0 r =
      Set.Ioo r R ×ˢ Set.Ioo (-Real.pi) Real.pi := by
  ext ⟨ρ, θ⟩
  simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_preimage, mem_puncturedDisk,
    dist_zero_right, Complex.norm_polarCoord_symm]
  constructor
  · rintro ⟨⟨hρ0, hθ⟩, hR, hrρ⟩
    rw [abs_of_pos hρ0] at hR hrρ
    exact ⟨⟨hrρ, hR⟩, hθ⟩
  · rintro ⟨⟨hrρ, hR⟩, hθ⟩
    have hρ0 : 0 < ρ := hr.trans hrρ
    rw [abs_of_pos hρ0]
    exact ⟨⟨hρ0, hθ⟩, hR, hrρ⟩

/-! ### Concentric punctured-disk radial and angular integrals -/

/-- Interval-integral form of `Complex.integral_puncturedDisk_radial` over `r..R` for `0 < r` and
`r ≤ R`. -/
theorem integral_puncturedDisk_radial_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (g : ℝ → E) :
    (∫ w in puncturedDisk 0 R 0 r, g ‖w‖) = (2 * Real.pi) • ∫ ρ in r..R, ρ • g ρ := by
  rw [setIntegral_comp_polarCoord_symm (measurableSet_puncturedDisk 0 R 0 r),
    polarPreimage_puncturedDisk_origin hr]
  have hcongr :
      (∫ p in Set.Ioo r R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • g ‖Complex.polarCoord.symm p‖) =
        ∫ p in Set.Ioo r R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • g p.1 := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [Complex.norm_polarCoord_symm, abs_of_pos (hr.trans hp.1.1)]
  rw [hcongr]
  change (∫ p, (fun ρ : ℝ ↦ ρ • g ρ) p.1 ∂(volume.prod volume).restrict
    (Set.Ioo r R ×ˢ Set.Ioo (-Real.pi) Real.pi)) = _
  rw [← Measure.prod_restrict, MeasureTheory.integral_fun_fst (fun ρ : ℝ ↦ ρ • g ρ),
    intervalIntegral.integral_of_le hrR, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  congr 1
  rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- Polar reduction of any radial area integral on `puncturedDisk 0 R 0 r` (`0 < r ≤ R`) to a
one-dimensional integral over `Set.Ioo r R` multiplied by `2 * Real.pi`. -/
theorem integral_puncturedDisk_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (g : ℝ → E) :
    (∫ w in puncturedDisk 0 R 0 r, g ‖w‖) =
      (2 * Real.pi) • ∫ ρ in Set.Ioo r R, ρ • g ρ := by
  rw [integral_puncturedDisk_radial_interval hr hrR, intervalIntegral.integral_of_le hrR,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Area integral of `‖w‖ ^ p` (`p ≠ -2`) over the concentric punctured disk
`puncturedDisk 0 R 0 r` (`0 < r ≤ R`). -/
theorem integral_puncturedDisk_norm_rpow_of_ne {r R p : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hp : p ≠ -2) :
    (∫ w in puncturedDisk 0 R 0 r, ‖w‖ ^ p) =
      2 * Real.pi * ((R ^ (p + 2) - r ^ (p + 2)) / (p + 2)) := by
  rw [integral_puncturedDisk_radial_interval hr hrR (fun ρ ↦ ρ ^ p), smul_eq_mul]
  congr 1
  have hcongr :
      (∫ ρ in r..R, ρ • ρ ^ p) = ∫ ρ in r..R, ρ ^ (p + 1) := by
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [Set.uIcc_of_le hrR] at hρ
    have hρ0 : 0 < ρ := hr.trans_le hρ.1
    rw [smul_eq_mul, Real.rpow_add hρ0 p 1, Real.rpow_one, mul_comm]
  rw [hcongr]
  have hp1 : p + 1 ≠ -1 := by
    intro h
    apply hp
    linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc r R := by
    rw [Set.uIcc_of_le hrR]
    intro hmem
    linarith [hmem.1]
  rw [integral_rpow (Or.inr ⟨hp1, h0⟩)]
  ring_nf

/-- Logarithmic area integral of `‖w‖ ^ (-2 : ℝ)` over the concentric punctured disk
`puncturedDisk 0 R 0 r` (`0 < r ≤ R`). -/
theorem integral_puncturedDisk_norm_rpow_neg_two {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ w in puncturedDisk 0 R 0 r, ‖w‖ ^ (-2 : ℝ)) = 2 * Real.pi * Real.log (R / r) := by
  rw [integral_puncturedDisk_radial_interval hr hrR (fun ρ ↦ ρ ^ (-2 : ℝ)), smul_eq_mul]
  congr 1
  have hcongr :
      (∫ ρ in r..R, ρ • ρ ^ (-2 : ℝ)) = ∫ ρ in r..R, ρ⁻¹ := by
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [Set.uIcc_of_le hrR] at hρ
    have hρ0 : 0 < ρ := hr.trans_le hρ.1
    calc
      ρ • ρ ^ (-2 : ℝ) = ρ ^ (1 : ℝ) * ρ ^ (-2 : ℝ) := by
        rw [smul_eq_mul, Real.rpow_one]
      _ = ρ ^ ((1 : ℝ) + (-2 : ℝ)) := (Real.rpow_add hρ0 1 (-2)).symm
      _ = ρ ^ (-1 : ℝ) := by norm_num
      _ = ρ⁻¹ := Real.rpow_neg_one ρ
  rw [hcongr, integral_inv_of_pos hr (hr.trans_le hrR)]

/-- Normalized logarithmic area integral of `(‖w‖ ^ 2)⁻¹` over `puncturedDisk 0 R 0 r`
(`0 < r ≤ R`). -/
theorem integral_puncturedDisk_inv_norm_sq_origin {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (2 * Real.pi)⁻¹ * (∫ w in puncturedDisk 0 R 0 r, (‖w‖ ^ 2)⁻¹) = Real.log (R / r) := by
  have hcongr :
      (∫ w in puncturedDisk 0 R 0 r, (‖w‖ ^ 2)⁻¹) =
        ∫ w in puncturedDisk 0 R 0 r, ‖w‖ ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_puncturedDisk 0 R 0 r) fun w hw ↦ ?_
    rw [Real.rpow_neg (norm_nonneg w), Real.rpow_two]
  rw [hcongr, integral_puncturedDisk_norm_rpow_neg_two hr hrR, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Normalized area integral of `(‖w‖ ^ 4)⁻¹` over `puncturedDisk 0 R 0 r` (`0 < r ≤ R`). -/
theorem integral_puncturedDisk_inv_norm_pow_four {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (2 * Real.pi)⁻¹ * (∫ w in puncturedDisk 0 R 0 r, (‖w‖ ^ 4)⁻¹) =
      1 / (2 * r ^ 2) - 1 / (2 * R ^ 2) := by
  have hR : 0 < R := hr.trans_le hrR
  have hcongr :
      (∫ w in puncturedDisk 0 R 0 r, (‖w‖ ^ 4)⁻¹) =
        ∫ w in puncturedDisk 0 R 0 r, ‖w‖ ^ (-4 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_puncturedDisk 0 R 0 r) fun w _ ↦ ?_
    rw [Real.rpow_neg (norm_nonneg w)]
    norm_cast
  rw [hcongr, integral_puncturedDisk_norm_rpow_of_ne hr hrR (by norm_num), ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hpow : (-4 : ℝ) + 2 = -2 := by norm_num
  rw [hpow, Real.rpow_neg hR.le, Real.rpow_neg hr.le, Real.rpow_two, Real.rpow_two]
  ring

private lemma integral_exp_int_mul_I_Ioo_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp (((k : ℂ) * Complex.I) * θ)) = 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hc : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, Complex.ofReal_neg]
  have hper :
      Complex.exp ((k : ℂ) * Complex.I * Real.pi) =
        Complex.exp ((k : ℂ) * Complex.I * (-Real.pi)) := by
    have harg :
        (k : ℂ) * Complex.I * (Real.pi : ℂ) =
          (k : ℂ) * Complex.I * (-(Real.pi : ℂ)) + k * (2 * Real.pi * Complex.I) := by
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self, zero_div]

/-- Angular vanishing of radial-times-harmonic integrands `‖w‖ ^ p * (w / ‖w‖) ^ k` over
`puncturedDisk 0 R 0 r` (`0 < r ≤ R`) for every nonzero integer spin `k : ℤ`. -/
theorem integral_puncturedDisk_rpow_mul_phase_zpow_eq_zero {r R p : ℝ} {k : ℤ} (hr : 0 < r)
    (hrR : r ≤ R) (hk : k ≠ 0) :
    (∫ w in puncturedDisk 0 R 0 r, ((‖w‖ ^ p : ℝ) : ℂ) * (w / ‖w‖) ^ k) = 0 := by
  rw [setIntegral_comp_polarCoord_symm (measurableSet_puncturedDisk 0 R 0 r),
    polarPreimage_puncturedDisk_origin hr]
  have hcongr :
      (∫ q in Set.Ioo r R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        q.1 • (((‖Complex.polarCoord.symm q‖ ^ p : ℝ) : ℂ) *
          (Complex.polarCoord.symm q / ‖Complex.polarCoord.symm q‖) ^ k)) =
        ∫ q in Set.Ioo r R ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((q.1 : ℂ) * ((q.1 ^ p : ℝ) : ℂ)) *
            Complex.exp (((k : ℂ) * Complex.I) * q.2) := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
    have hρ : 0 < q.1 := hr.trans hq.1.1
    have hρc : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    rw [Complex.norm_polarCoord_symm, abs_of_pos hρ, polarCoord_symm_eq_mul_exp,
      mul_div_cancel_left₀ _ hρc, ← Complex.exp_int_mul, Complex.real_smul]
    ring_nf
  rw [hcongr]
  change (∫ q in Set.Ioo r R ×ˢ Set.Ioo (-Real.pi) Real.pi,
    ((q.1 : ℂ) * ((q.1 ^ p : ℝ) : ℂ)) *
      Complex.exp (((k : ℂ) * Complex.I) * q.2) ∂volume.prod volume) = 0
  rw [MeasureTheory.setIntegral_prod_mul (fun ρ : ℝ ↦ (ρ : ℂ) * ((ρ ^ p : ℝ) : ℂ))
      (fun θ : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * θ)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR,
    integral_exp_int_mul_I_Ioo_eq_zero hk, mul_zero]

/-- Angular vanishing of mixed monomial powers `w ^ m * (starRingEnd ℂ w) ^ n` over
`puncturedDisk 0 R 0 r` (`0 < r ≤ R`) whenever `m ≠ n` (`m n : ℤ`). -/
theorem integral_puncturedDisk_zpow_mul_conj_zpow_eq_zero {r R : ℝ} {m n : ℤ} (hr : 0 < r)
    (hrR : r ≤ R) (hmn : m ≠ n) :
    (∫ w in puncturedDisk 0 R 0 r, w ^ m * (starRingEnd ℂ w) ^ n) = 0 := by
  have hcongr :
      (∫ w in puncturedDisk 0 R 0 r, w ^ m * (starRingEnd ℂ w) ^ n) =
        ∫ w in puncturedDisk 0 R 0 r,
          ((‖w‖ ^ ((m + n : ℤ) : ℝ) : ℝ) : ℂ) * (w / ‖w‖) ^ (m - n) := by
    refine setIntegral_congr_fun (measurableSet_puncturedDisk 0 R 0 r) fun w hw ↦ ?_
    simp only [mem_puncturedDisk, dist_zero_right] at hw
    have hnw : 0 < ‖w‖ := hr.trans hw.2
    have hnwc : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw.ne'
    have hw0 : w ≠ 0 := norm_pos_iff.mp hnw
    let u : ℂ := w / ‖w‖
    have hu0 : u ≠ 0 := div_ne_zero hw0 hnwc
    have hw_eq : w = (‖w‖ : ℂ) * u := (mul_div_cancel₀ w hnwc).symm
    have hconj_eq : starRingEnd ℂ w = (‖w‖ : ℂ) * u⁻¹ := by
      apply mul_right_cancel₀ hw0
      calc
        starRingEnd ℂ w * w = w * starRingEnd ℂ w := mul_comm _ _
        _ = (‖w‖ : ℂ) ^ 2 := Complex.mul_conj' w
        _ = (‖w‖ : ℂ) * ((‖w‖ : ℂ) / w) * w := by
          rw [mul_assoc, div_mul_cancel₀ _ hw0, sq]
        _ = (‖w‖ : ℂ) * u⁻¹ * w := by rw [inv_div]
    calc
      w ^ m * (starRingEnd ℂ w) ^ n
          = ((‖w‖ : ℂ) * u) ^ m * ((‖w‖ : ℂ) * u⁻¹) ^ n :=
            congrArg₂ (· * ·) (congrArg (· ^ m) hw_eq) (congrArg (· ^ n) hconj_eq)
      _ = ((‖w‖ : ℂ) ^ m * u ^ m) * ((‖w‖ : ℂ) ^ n * u ^ (-n)) := by
          rw [mul_zpow, mul_zpow, inv_zpow, zpow_neg]
      _ = ((‖w‖ : ℂ) ^ m * (‖w‖ : ℂ) ^ n) * (u ^ m * u ^ (-n)) := by ring
      _ = (‖w‖ : ℂ) ^ (m + n) * u ^ (m - n) := by
          rw [← zpow_add₀ hnwc, ← zpow_add₀ hu0, sub_eq_add_neg]
      _ = ((‖w‖ ^ ((m + n : ℤ) : ℝ) : ℝ) : ℂ) * u ^ (m - n) := by
          rw [Real.rpow_intCast, Complex.ofReal_zpow]
  rw [hcongr]
  exact integral_puncturedDisk_rpow_mul_phase_zpow_eq_zero hr hrR (sub_ne_zero.mpr hmn)

/-- Normalized spin-zero area integral of `‖w‖ ^ (2 * (a - 2))` (`a ≠ 1`) over
`puncturedDisk 0 R 0 r` (`0 < r ≤ R`). -/
theorem integral_puncturedDisk_even_shifted_rpow {r R a : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ha : a ≠ 1) :
    (2 * Real.pi)⁻¹ * (∫ w in puncturedDisk 0 R 0 r, ‖w‖ ^ (2 * (a - 2))) =
      (R ^ (2 * (a - 1)) - r ^ (2 * (a - 1))) / (2 * (a - 1)) := by
  have hp : 2 * (a - 2) ≠ -2 := by
    intro h
    apply ha
    linarith
  rw [integral_puncturedDisk_norm_rpow_of_ne hr hrR hp, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hexp : 2 * (a - 2) + 2 = 2 * (a - 1) := by ring
  rw [hexp]

/-! ### Off-center chord distance and intersecting chords identity -/

/-- Directional chord distance from an interior point `z : ℂ` to the circle `{w : ‖w‖ = R}` along
the ray `z + ρ * exp (θ * I)` (`ρ > 0`). -/
noncomputable def chordDist (z : ℂ) (R θ : ℝ) : ℝ :=
  -((starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re) +
    Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + ((starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re) ^ 2)

/-- Definitional unfolding of `Complex.chordDist`. -/
theorem chordDist_def (z : ℂ) (R θ : ℝ) :
    chordDist z R θ =
      -((starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re) +
        Real.sqrt (R ^ 2 - ‖z‖ ^ 2 +
          ((starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re) ^ 2) := by
  rfl

private lemma abs_re_conj_mul_exp_le_norm (z : ℂ) (θ : ℝ) :
    |(starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re| ≤ ‖z‖ := by
  calc
    |(starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re|
        ≤ ‖starRingEnd ℂ z * Complex.exp (θ * Complex.I)‖ := Complex.abs_re_le_norm _
    _ = ‖starRingEnd ℂ z‖ * ‖Complex.exp (θ * Complex.I)‖ := norm_mul _ _
    _ = ‖z‖ := by rw [RingHomIsometric.norm_map, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_sq_add_mul_exp (z : ℂ) (ρ θ : ℝ) :
    ‖z + (ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 =
      (ρ + (starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re) ^ 2 +
        ‖z‖ ^ 2 - ((starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re) ^ 2 := by
  have hu : (Complex.exp (θ * Complex.I)).re ^ 2 + (Complex.exp (θ * Complex.I)).im ^ 2 = 1 := by
    have h1 : Complex.normSq (Complex.exp (θ * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    simpa [Complex.normSq_apply, sq] using h1
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, conj_re, conj_im, neg_mul, sub_neg_eq_add]
  linear_combination ρ ^ 2 * hu

/-- When `‖z‖ < R`, the chord distance `chordDist z R θ` is bounded below by the radial clearance
`R - ‖z‖`. -/
theorem sub_norm_le_chordDist {z : ℂ} {R : ℝ} (hz : ‖z‖ < R) (θ : ℝ) :
    R - ‖z‖ ≤ chordDist z R θ := by
  let b : ℝ := (starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re
  have hb : b ≤ ‖z‖ := (le_abs_self b).trans (abs_re_conj_mul_exp_le_norm z θ)
  have hR : 0 ≤ R - ‖z‖ := sub_nonneg.mpr hz.le
  have hsq : (R + b - ‖z‖) ^ 2 ≤ R ^ 2 - ‖z‖ ^ 2 + b ^ 2 := by
    have hdiff :
        (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) - (R + b - ‖z‖) ^ 2 = 2 * (‖z‖ - b) * (R - ‖z‖) := by ring
    have hnonneg : 0 ≤ 2 * (‖z‖ - b) * (R - ‖z‖) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb)) hR
    linarith
  have hle : R + b - ‖z‖ ≤ Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) := by
    calc
      R + b - ‖z‖ ≤ |R + b - ‖z‖| := le_abs_self _
      _ = Real.sqrt ((R + b - ‖z‖) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) := Real.sqrt_le_sqrt hsq
  change R - ‖z‖ ≤ -b + Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2)
  linarith

/-- When `‖z‖ < R`, the chord distance `chordDist z R θ` is strictly positive in every direction
`θ`. -/
theorem chordDist_pos {z : ℂ} {R : ℝ} (hz : ‖z‖ < R) (θ : ℝ) :
    0 < chordDist z R θ :=
  (sub_pos.mpr hz).trans_le (sub_norm_le_chordDist hz θ)

/-- **Intersecting Chords Theorem**: for any point `z` in the closed disk `‖z‖ ≤ R`, the product
of opposite directional chord distances `chordDist z R θ` and `chordDist z R (θ + Real.pi)`
equals `R ^ 2 - ‖z‖ ^ 2`. -/
theorem chordDist_mul_add_pi {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (θ : ℝ) :
    chordDist z R θ * chordDist z R (θ + Real.pi) = R ^ 2 - ‖z‖ ^ 2 := by
  let b : ℝ := (starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re
  have hexp :
      Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hb_pi :
      (starRingEnd ℂ z * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)).re = -b := by
    rw [hexp, mul_neg, neg_re]
  have hD : 0 ≤ R ^ 2 - ‖z‖ ^ 2 + b ^ 2 := by
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    nlinarith [sq_nonneg b]
  rw [chordDist_def, chordDist_def, hb_pi]
  change (-b + Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2)) *
      (-(-b) + Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + (-b) ^ 2)) = R ^ 2 - ‖z‖ ^ 2
  have hneg_sq : (-b) ^ 2 = b ^ 2 := neg_sq b
  rw [neg_neg, hneg_sq]
  calc
    (-b + Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2)) * (b + Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2))
        = (Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2)) ^ 2 - b ^ 2 := by ring
    _ = (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) - b ^ 2 := by rw [Real.sq_sqrt hD]
    _ = R ^ 2 - ‖z‖ ^ 2 := by ring

/-- Ray boundary characterization: for `‖z‖ < R` and `0 < ρ`, the point
`z + ρ * Complex.exp (θ * Complex.I)` lies in the open disk `Metric.ball 0 R` if and only if
`ρ < chordDist z R θ`. -/
theorem norm_add_mul_exp_lt_iff_lt_chordDist {z : ℂ} {R ρ : ℝ} (hz : ‖z‖ < R) (hρ : 0 < ρ)
    (θ : ℝ) :
    ‖z + (ρ : ℂ) * Complex.exp (θ * Complex.I)‖ < R ↔ ρ < chordDist z R θ := by
  let b : ℝ := (starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re
  let D : ℝ := R ^ 2 - ‖z‖ ^ 2 + b ^ 2
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hz
  have hsq_z : ‖z‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg z) (by decide)
  have hbD : b ^ 2 < D := by dsimp [D]; linarith
  have hD0 : 0 ≤ D := le_trans (sq_nonneg b) hbD.le
  have habs_b : |b| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hbD
  have hsq_iff :
      ‖z + (ρ : ℂ) * Complex.exp (θ * Complex.I)‖ < R ↔
        ‖z + (ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 < R ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hR0]
  rw [hsq_iff, norm_sq_add_mul_exp]
  change (ρ + b) ^ 2 + ‖z‖ ^ 2 - b ^ 2 < R ^ 2 ↔ ρ < -b + Real.sqrt D
  constructor
  · intro hlt
    have hlt' : (ρ + b) ^ 2 < D := by dsimp [D]; linarith
    have hle : ρ + b ≤ Real.sqrt ((ρ + b) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]
      exact le_abs_self _
    have hlt_sqrt : Real.sqrt ((ρ + b) ^ 2) < Real.sqrt D :=
      Real.sqrt_lt_sqrt (sq_nonneg _) hlt'
    linarith
  · intro hlt
    have hupper : ρ + b < Real.sqrt D := by linarith
    have hlower : -Real.sqrt D < ρ + b := by
      have hnb : -|b| ≤ b := neg_abs_le b
      linarith
    have habs : |ρ + b| < Real.sqrt D := abs_lt.mpr ⟨hlower, hupper⟩
    have hsq_lt : (ρ + b) ^ 2 < D := by
      calc
        (ρ + b) ^ 2 = |ρ + b| ^ 2 := (sq_abs _).symm
        _ < (Real.sqrt D) ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg _) (by decide)
        _ = D := Real.sq_sqrt hD0
    dsimp [D] at hsq_lt
    linarith

/-! ### Off-center logarithmic area integral -/

private lemma continuous_chordDist (z : ℂ) (R : ℝ) : Continuous (chordDist z R) := by
  unfold chordDist
  fun_prop

private lemma chordDist_le_add_norm {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (θ : ℝ) :
    chordDist z R θ ≤ R + ‖z‖ := by
  let b : ℝ := (starRingEnd ℂ z * Complex.exp (θ * Complex.I)).re
  have hb : -‖z‖ ≤ b := by
    have h := abs_re_conj_mul_exp_le_norm z θ
    linarith [(abs_le.mp h).1]
  have hR : 0 ≤ R + b + ‖z‖ := by
    have h0 : 0 ≤ R := (norm_nonneg z).trans hz
    linarith
  have hsq : R ^ 2 - ‖z‖ ^ 2 + b ^ 2 ≤ (R + b + ‖z‖) ^ 2 := by
    have hdiff :
        (R + b + ‖z‖) ^ 2 - (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) = 2 * (R + ‖z‖) * (‖z‖ + b) := by ring
    have hnonneg : 0 ≤ 2 * (R + ‖z‖) * (‖z‖ + b) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [norm_nonneg z])) (by linarith)
    linarith
  have hsqrt : Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) ≤ R + b + ‖z‖ := by
    calc
      Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) ≤ Real.sqrt ((R + b + ‖z‖) ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = |R + b + ‖z‖| := Real.sqrt_sq_eq_abs _
      _ = R + b + ‖z‖ := abs_of_nonneg hR
  change -b + Real.sqrt (R ^ 2 - ‖z‖ ^ 2 + b ^ 2) ≤ R + ‖z‖
  linarith

private lemma setIntegral_puncturedDisk_translate {z : ℂ} {r R : ℝ} :
    (∫ w in puncturedDisk 0 R z r, (‖w - z‖ ^ 2)⁻¹) =
      ∫ u in puncturedDisk (-z) R 0 r, (‖u‖ ^ 2)⁻¹ := by
  rw [← MeasureTheory.integral_indicator (measurableSet_puncturedDisk 0 R z r),
    ← MeasureTheory.integral_add_right_eq_self _ z,
    ← MeasureTheory.integral_indicator (measurableSet_puncturedDisk (-z) R 0 r)]
  congr 1
  ext u
  have hmem : u + z ∈ puncturedDisk 0 R z r ↔ u ∈ puncturedDisk (-z) R 0 r := by
    simp [mem_puncturedDisk, dist_eq_norm, sub_neg_eq_add]
  by_cases hu : u ∈ puncturedDisk (-z) R 0 r
  · have huz : u + z ∈ puncturedDisk 0 R z r := hmem.mpr hu
    simp [hu, huz]
  · have huz : u + z ∉ puncturedDisk 0 R z r := mt hmem.mp hu
    simp [hu, huz]

private lemma polarPreimage_puncturedDisk_neg_center {z : ℂ} {r R : ℝ} (hz : ‖z‖ < R)
    (hr : 0 < r) :
    (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
        Complex.polarCoord.symm ⁻¹' puncturedDisk (-z) R 0 r =
      {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ r < p.1 ∧ p.1 < chordDist z R p.2} := by
  ext ⟨ρ, θ⟩
  simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_preimage, mem_puncturedDisk,
    dist_eq_norm, sub_zero, sub_neg_eq_add, Complex.norm_polarCoord_symm, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hρ0, hθ⟩, hball, hrρ⟩
    rw [abs_of_pos hρ0] at hrρ
    rw [polarCoord_symm_eq_mul_exp, add_comm _ z,
      norm_add_mul_exp_lt_iff_lt_chordDist hz hρ0 θ] at hball
    exact ⟨hθ, hrρ, hball⟩
  · rintro ⟨hθ, hrρ, hchord⟩
    have hρ0 : 0 < ρ := hr.trans hrρ
    refine ⟨⟨hρ0, hθ⟩, ?_, ?_⟩
    · rw [polarCoord_symm_eq_mul_exp, add_comm _ z]
      exact (norm_add_mul_exp_lt_iff_lt_chordDist hz hρ0 θ).mpr hchord
    · rwa [abs_of_pos hρ0]

private lemma integral_log_chordDist_div_Ioo {z : ℂ} {r R : ℝ} (hz : ‖z‖ < R) (hr : 0 < r) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.log (chordDist z R θ / r)) =
      Real.pi * Real.log ((R ^ 2 - ‖z‖ ^ 2) / r ^ 2) := by
  let f : ℝ → ℝ := fun θ ↦ Real.log (chordDist z R θ / r)
  have hf_cont : Continuous f := by
    refine Continuous.log ?_ fun θ ↦ (div_pos (chordDist_pos hz θ) hr).ne'
    exact (continuous_chordDist z R).div_const r
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  change (∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ) = _
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-Real.pi) 0) (hf_cont.intervalIntegrable 0 Real.pi)]
  have hshift : (∫ θ in (-Real.pi)..0, f θ) = ∫ φ in 0..Real.pi, f (φ - Real.pi) := by
    simp
  have hf_sub : IntervalIntegrable (fun φ ↦ f (φ - Real.pi)) volume 0 Real.pi :=
    (hf_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 Real.pi
  rw [hshift, ← intervalIntegral.integral_add hf_sub (hf_cont.intervalIntegrable 0 Real.pi)]
  have hconst :
      (∫ φ in 0..Real.pi, f (φ - Real.pi) + f φ) =
        ∫ _ in 0..Real.pi, Real.log ((R ^ 2 - ‖z‖ ^ 2) / r ^ 2) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp [f]
    have h1 : 0 < chordDist z R (φ - Real.pi) / r :=
      div_pos (chordDist_pos hz (φ - Real.pi)) hr
    have h2 : 0 < chordDist z R φ / r := div_pos (chordDist_pos hz φ) hr
    rw [← Real.log_mul h1.ne' h2.ne']
    congr 1
    have hprod := chordDist_mul_add_pi hz.le (φ - Real.pi)
    rw [sub_add_cancel] at hprod
    calc
      chordDist z R (φ - Real.pi) / r * (chordDist z R φ / r)
          = (chordDist z R (φ - Real.pi) * chordDist z R φ) / r ^ 2 := by ring
      _ = (R ^ 2 - ‖z‖ ^ 2) / r ^ 2 := by rw [hprod]
  rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Exact off-center logarithmic area integral: for `‖z‖ < R`, `0 < r`, and `r ≤ R - ‖z‖`, the
normalized area integral of `(‖w - z‖ ^ 2)⁻¹` over `puncturedDisk 0 R z r` equals
`Real.log (R / r) + (1 / 2) * Real.log (1 - ‖z‖ ^ 2 / R ^ 2)`. -/
theorem integral_puncturedDisk_inv_norm_sq {z : ℂ} {r R : ℝ} (hz : ‖z‖ < R) (hr : 0 < r)
    (hrR : r ≤ R - ‖z‖) :
    (2 * Real.pi)⁻¹ * (∫ w in puncturedDisk 0 R z r, (‖w - z‖ ^ 2)⁻¹) =
      Real.log (R / r) + (1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2 / R ^ 2) := by
  let U : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ r < p.1 ∧ p.1 < chordDist z R p.2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-Real.pi) Real.pi} :=
      isOpen_Ioo.preimage continuous_snd
    have h2 : IsOpen {p : ℝ × ℝ | r < p.1} := isOpen_lt continuous_const continuous_fst
    have h3 : IsOpen {p : ℝ × ℝ | p.1 < chordDist z R p.2} :=
      isOpen_lt continuous_fst ((continuous_chordDist z R).comp continuous_snd)
    exact h1.inter (h2.inter h3)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  rw [setIntegral_puncturedDisk_translate,
    setIntegral_comp_polarCoord_symm (measurableSet_puncturedDisk (-z) R 0 r),
    polarPreimage_puncturedDisk_neg_center hz hr]
  have hcongr_polar :
      (∫ p in U, p.1 • (‖Complex.polarCoord.symm p‖ ^ 2)⁻¹) =
        ∫ p in U, p.1 * (p.1 ^ 2)⁻¹ := by
    refine setIntegral_congr_fun hU_meas fun p hp ↦ ?_
    rw [Complex.norm_polarCoord_symm, abs_of_pos (hr.trans hp.2.1), smul_eq_mul]
  rw [hcongr_polar, ← MeasureTheory.integral_indicator hU_meas]
  let Q : Set (ℝ × ℝ) := Set.Ioo r (R + ‖z‖) ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hUQ : U ⊆ Q := by
    rintro ⟨ρ, θ⟩ ⟨hθ, hrρ, hchord⟩
    exact ⟨⟨hrρ, hchord.trans_le (chordDist_le_add_norm hz.le θ)⟩, hθ⟩
  have hInt :
      Integrable (U.indicator fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2)⁻¹) (volume.prod volume) := by
    have hQ_fin : (volume.prod volume) Q < ⊤ := by
      dsimp [Q]
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
    have hdom : Integrable (Q.indicator fun _ : ℝ × ℝ ↦ r⁻¹) (volume.prod volume) :=
      (integrableOn_const hQ_fin.ne).integrable_indicator hQ_meas
    have hmeas :
        AEStronglyMeasurable (U.indicator fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2)⁻¹)
          (volume.prod volume) := by
      have hm : Measurable fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2)⁻¹ := by fun_prop
      exact hm.stronglyMeasurable.aestronglyMeasurable.indicator hU_meas
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ U
    · have hpQ : p ∈ Q := hUQ hp
      have hρ : r < p.1 := hp.2.1
      have hρ0 : 0 < p.1 := hr.trans hρ
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpQ, Real.norm_eq_abs]
      have hinv : p.1 * (p.1 ^ 2)⁻¹ = p.1⁻¹ := by field_simp [hρ0.ne']
      rw [hinv, abs_of_pos (inv_pos.mpr hρ0)]
      exact inv_anti₀ hr hρ.le
    · rw [Set.indicator_of_notMem hp, norm_zero]
      by_cases hpQ : p ∈ Q
      · rw [Set.indicator_of_mem hpQ]
        exact inv_nonneg.mpr hr.le
      · rw [Set.indicator_of_notMem hpQ]
  change (2 * Real.pi)⁻¹ *
    (∫ p, U.indicator (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2)⁻¹) p ∂volume.prod volume) = _
  rw [MeasureTheory.integral_prod_symm _ hInt]
  have houter :
      (∫ θ, ∫ ρ, U.indicator (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2)⁻¹) (ρ, θ)) =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.log (chordDist z R θ / r) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1
    ext θ
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hθ]
      have hslice :
          (fun ρ : ℝ ↦ U.indicator (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2)⁻¹) (ρ, θ)) =
            (Set.Ioo r (chordDist z R θ)).indicator fun ρ : ℝ ↦ ρ * (ρ ^ 2)⁻¹ := by
        ext ρ
        by_cases hρ : ρ ∈ Set.Ioo r (chordDist z R θ)
        · have hpU : (ρ, θ) ∈ U := ⟨hθ, hρ.1, hρ.2⟩
          simp [hpU, hρ]
        · have hpU : (ρ, θ) ∉ U := fun h ↦ hρ ⟨h.2.1, h.2.2⟩
          simp [hpU, hρ]
      have hr_le : r ≤ chordDist z R θ := hrR.trans (sub_norm_le_chordDist hz θ)
      rw [hslice, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_le]
      have hinv :
          (∫ ρ in r..chordDist z R θ, ρ * (ρ ^ 2)⁻¹) = ∫ ρ in r..chordDist z R θ, ρ⁻¹ := by
        refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
        rw [Set.uIcc_of_le hr_le] at hρ
        have hρ0 : (ρ : ℝ) ≠ 0 := (hr.trans_le hρ.1).ne'
        field_simp [hρ0]
      rw [hinv, integral_inv_of_pos hr (chordDist_pos hz θ)]
    · rw [Set.indicator_of_notMem hθ]
      have hzero :
          (fun ρ : ℝ ↦ U.indicator (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2)⁻¹) (ρ, θ)) = 0 := by
        ext ρ
        have hpU : (ρ, θ) ∉ U := fun h ↦ hθ h.1
        simp [hpU]
      simp [hzero]
  rw [houter, integral_log_chordDist_div_Ioo hz hr]
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hz
  have hRr : 0 < R / r := div_pos hR0 hr
  have hsq_z : ‖z‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg z) (by decide)
  have h1z : 0 < 1 - ‖z‖ ^ 2 / R ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hR0)]
    exact hsq_z
  have hfac :
      (R ^ 2 - ‖z‖ ^ 2) / r ^ 2 = (R / r) ^ 2 * (1 - ‖z‖ ^ 2 / R ^ 2) := by
    field_simp [hR0.ne', hr.ne']
  have hpi : (2 * Real.pi)⁻¹ * (Real.pi * Real.log ((R ^ 2 - ‖z‖ ^ 2) / r ^ 2)) =
      (1 / 2 : ℝ) * Real.log ((R ^ 2 - ‖z‖ ^ 2) / r ^ 2) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi, hfac, Real.log_mul (sq_pos_of_pos hRr).ne' h1z.ne', Real.log_pow]
  push_cast
  ring

/-- Closed-punctured-disk counterpart of `Complex.integral_puncturedDisk_inv_norm_sq` for
`‖z‖ < R`, `0 < r`, and `r ≤ R - ‖z‖`. -/
theorem integral_closedPuncturedDisk_inv_norm_sq {z : ℂ} {r R : ℝ} (hz : ‖z‖ < R) (hr : 0 < r)
    (hrR : r ≤ R - ‖z‖) :
    (2 * Real.pi)⁻¹ * (∫ w in closedPuncturedDisk 0 R z r, (‖w - z‖ ^ 2)⁻¹) =
      Real.log (R / r) + (1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2 / R ^ 2) := by
  rw [MeasureTheory.setIntegral_congr_set (closedPuncturedDisk_ae_eq_puncturedDisk 0 R z r),
    integral_puncturedDisk_inv_norm_sq hz hr hrR]

end Complex
