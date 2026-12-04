module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Linear-Fractional Fano Lineshapes and Coupled Zero-Pole Asymptotics

This module develops the one-variable analytic theory of linear-fractional Fano lineshapes
$T(\omega) = (\omega - z)/(\omega - p)$ and squared-modulus response profiles
$R(\omega) = |T(\omega)|^2 = (\omega - z)^2 / ((\omega - \mathrm{Re}\,p)^2 + (\mathrm{Im}\,p)^2)$
for real transmission zeros $z \in \mathbb{R}$ and off-axis complex poles
$p \in \mathbb{C} \setminus \mathbb{R}$:

1. **Complex linear-fractional Fano factor and squared modulus**:
   `PaperLib.Complex.fanoLineFactor`, `PaperLib.Complex.fanoLineResponse`, exact equality
   `‖fanoLineFactor z p ω‖ ^ 2 = fanoLineResponse z p ω` away from the pole, nonnegativity, and zero
   characterization.
2. **Exact derivative and global extremizers**: `PaperLib.Complex.hasDerivAt_fanoLineResponse`,
   global peak frequency `PaperLib.Complex.fanoPeakFreq`, peak value
   `PaperLib.Complex.fanoPeakVal`, global maximum bound
   `PaperLib.Complex.fanoLineResponse_le_fanoPeakVal`, `PaperLib.Complex.isMaxOn_fanoPeakFreq`,
   `PaperLib.Complex.isMinOn_zero`, and uniqueness of both global extremizers.
3. **Center-frequency-to-bandwidth ratio**: `PaperLib.Complex.fanoCenterBandwidthRatio` and exact
   Q-factor algebraic identities at `(fanoPeakFreq z p, z)`.
4. **Sharpness witnesses**: unboundedness when `p.im = 0` (`p.re ≠ z`) and unattained supremum `1`
   when `p.re = z` (`p.im ≠ 0`).
5. **Non-commuting limits of coupled zero-pole Fano factors**: vanishing limit along the zero
   curve `ω = z(θ)` versus nonzero iterated limit `Δ → 0` of `θ → 0`.

## Main declarations

* `PaperLib.Complex.fanoLineFactor`, `PaperLib.Complex.fanoLineFactor_def`,
  `PaperLib.Complex.fanoLineFactor_apply`, `PaperLib.Complex.fanoLineFactor_zero`,
  `PaperLib.Complex.fanoLineFactor_eq_zero_iff`.
* `PaperLib.Complex.fanoLineResponse`, `PaperLib.Complex.fanoLineResponse_def`,
  `PaperLib.Complex.fanoLineResponse_apply`, `PaperLib.Complex.fanoLineResponse_eq_norm_sq`,
  `PaperLib.Complex.fanoLineResponse_nonneg`, `PaperLib.Complex.fanoLineResponse_zero`,
  `PaperLib.Complex.fanoLineResponse_eq_zero_iff`.
* `PaperLib.Complex.hasDerivAt_fanoLineResponse`,
  `PaperLib.Complex.differentiable_fanoLineResponse`,
  `PaperLib.Complex.continuous_fanoLineResponse`, `PaperLib.Complex.fanoPeakFreq`,
  `PaperLib.Complex.fanoPeakFreq_def`, `PaperLib.Complex.fanoPeakVal`,
  `PaperLib.Complex.fanoPeakVal_def`, `PaperLib.Complex.fanoLineResponse_le_fanoPeakVal`,
  `PaperLib.Complex.fanoLineResponse_fanoPeakFreq`,
  `PaperLib.Complex.fanoLineResponse_eq_fanoPeakVal_iff`,
  `PaperLib.Complex.isMaxOn_fanoPeakFreq`, `PaperLib.Complex.eq_fanoPeakFreq_of_isMaxOn`,
  `PaperLib.Complex.isMinOn_zero`, `PaperLib.Complex.eq_zero_of_isMinOn`,
  `PaperLib.Complex.deriv_fanoLineResponse_eq_zero_iff`,
  `PaperLib.Complex.eq_zero_or_fanoPeakFreq_of_isLocalExtr`.
* `PaperLib.Complex.fanoCenterBandwidthRatio`, `PaperLib.Complex.fanoCenterBandwidthRatio_def`,
  `PaperLib.Complex.fanoCenterBandwidthRatio_apply`, `PaperLib.Complex.fanoPeakFreq_add_zero`,
  `PaperLib.Complex.abs_fanoPeakFreq_sub_zero`,
  `PaperLib.Complex.fanoCenterBandwidthRatio_fanoPeakFreq`,
  `PaperLib.Complex.abs_fanoCenterBandwidthRatio_fanoPeakFreq`.
* `PaperLib.Complex.not_bddAbove_fanoLineResponse_of_im_eq_zero`,
  `PaperLib.Complex.tendsto_fanoLineResponse_atTop`,
  `PaperLib.Complex.fanoLineResponse_lt_one_of_re_eq`,
  `PaperLib.Complex.isLUB_range_fanoLineResponse_of_re_eq`,
  `PaperLib.Complex.not_exists_isMaxOn_of_re_eq`.
* `PaperLib.Complex.fanoFactor_tendsto_zero_along_zeroCurve`,
  `PaperLib.Complex.fanoFactor_tendsto_iterated`,
  `PaperLib.Complex.fanoFactor_noncommuting_limits`.
-/

public section

namespace PaperLib.Complex

open _root_.Complex
open Filter
open scoped Topology

private lemma fano_denom_pos {p : ℂ} (hp : p.im ≠ 0) (ω : ℝ) :
    0 < (ω - p.re) ^ 2 + p.im ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hp)

private lemma fano_denom_ne_zero {p : ℂ} (hp : p.im ≠ 0) (ω : ℝ) :
    (ω - p.re) ^ 2 + p.im ^ 2 ≠ 0 :=
  (fano_denom_pos hp ω).ne'

private lemma ofReal_sub_ne_zero_of {p : ℂ} {ω : ℝ} (h : ω ≠ p.re ∨ p.im ≠ 0) :
    (ω : ℂ) - p ≠ 0 := by
  intro heq
  have hre := congr_arg Complex.re heq
  have him := congr_arg Complex.im heq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re,
    Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at hre him
  rcases h with h1 | h2
  · exact h1 (sub_eq_zero.mp hre)
  · exact h2 him

/-! ### 1. Complex linear-fractional Fano factor and squared modulus -/

section FanoFactor

/-- Complex linear-fractional Fano factor `((ω : ℂ) - z) / ((ω : ℂ) - p)` with real zero `z`
and complex pole `p`. -/
noncomputable def fanoLineFactor (z : ℝ) (p : ℂ) (ω : ℝ) : ℂ :=
  ((ω : ℂ) - z) / ((ω : ℂ) - p)

/-- Unapplied definitional identity for `PaperLib.Complex.fanoLineFactor`. -/
theorem fanoLineFactor_def (z : ℝ) (p : ℂ) :
    fanoLineFactor z p = fun ω : ℝ ↦ ((ω : ℂ) - z) / ((ω : ℂ) - p) := by
  rfl

/-- Evaluation formula for `PaperLib.Complex.fanoLineFactor`. -/
@[simp, grind =]
theorem fanoLineFactor_apply (z : ℝ) (p : ℂ) (ω : ℝ) :
    fanoLineFactor z p ω = ((ω : ℂ) - z) / ((ω : ℂ) - p) := by
  rfl

/-- The Fano factor vanishes at `ω = z`. -/
theorem fanoLineFactor_zero (z : ℝ) (p : ℂ) :
    fanoLineFactor z p z = 0 := by
  rw [fanoLineFactor_apply, sub_self, zero_div]

/-- Away from the pole (`ω ≠ p.re ∨ p.im ≠ 0`), `fanoLineFactor z p ω = 0` iff `ω = z`. -/
theorem fanoLineFactor_eq_zero_iff {z : ℝ} {p : ℂ} {ω : ℝ} (h : ω ≠ p.re ∨ p.im ≠ 0) :
    fanoLineFactor z p ω = 0 ↔ ω = z := by
  rw [fanoLineFactor_apply, div_eq_zero_iff]
  constructor
  · rintro (hz | hp0)
    · exact Complex.ofReal_injective (sub_eq_zero.mp hz)
    · exact absurd hp0 (ofReal_sub_ne_zero_of h)
  · intro hω
    subst hω
    exact Or.inl (sub_self _)

/-- Squared-modulus Fano lineshape `(ω - z) ^ 2 / ((ω - p.re) ^ 2 + p.im ^ 2)`. -/
noncomputable def fanoLineResponse (z : ℝ) (p : ℂ) (ω : ℝ) : ℝ :=
  (ω - z) ^ 2 / ((ω - p.re) ^ 2 + p.im ^ 2)

/-- Unapplied definitional identity for `PaperLib.Complex.fanoLineResponse`. -/
theorem fanoLineResponse_def (z : ℝ) (p : ℂ) :
    fanoLineResponse z p = fun ω : ℝ ↦ (ω - z) ^ 2 / ((ω - p.re) ^ 2 + p.im ^ 2) := by
  rfl

/-- Evaluation formula for `PaperLib.Complex.fanoLineResponse`. -/
@[simp, grind =]
theorem fanoLineResponse_apply (z : ℝ) (p : ℂ) (ω : ℝ) :
    fanoLineResponse z p ω = (ω - z) ^ 2 / ((ω - p.re) ^ 2 + p.im ^ 2) := by
  rfl

/-- Away from the pole, `‖fanoLineFactor z p ω‖ ^ 2 = fanoLineResponse z p ω`. -/
theorem fanoLineResponse_eq_norm_sq {z : ℝ} {p : ℂ} {ω : ℝ} (h : ω ≠ p.re ∨ p.im ≠ 0) :
    ‖fanoLineFactor z p ω‖ ^ 2 = fanoLineResponse z p ω := by
  have hne : ‖(ω : ℂ) - p‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (ofReal_sub_ne_zero_of h))
  rw [fanoLineFactor_apply, fanoLineResponse_apply, norm_div, div_pow]
  have hnum : ‖(ω : ℂ) - (z : ℂ)‖ ^ 2 = (ω - z) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hden : ‖(ω : ℂ) - p‖ ^ 2 = (ω - p.re) ^ 2 + p.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  have hden_ne : (ω - p.re) ^ 2 + p.im ^ 2 ≠ 0 := hden ▸ hne
  rw [div_eq_div_iff hne hden_ne, hnum, hden]

/-- Nonnegativity of `PaperLib.Complex.fanoLineResponse`. -/
theorem fanoLineResponse_nonneg (z : ℝ) (p : ℂ) (ω : ℝ) :
    0 ≤ fanoLineResponse z p ω := by
  rw [fanoLineResponse_apply]
  exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The Fano response vanishes at `ω = z`. -/
theorem fanoLineResponse_zero (z : ℝ) (p : ℂ) :
    fanoLineResponse z p z = 0 := by
  rw [fanoLineResponse_apply, sub_self, zero_pow two_ne_zero, zero_div]

/-- For an off-axis pole (`p.im ≠ 0`), `fanoLineResponse z p ω = 0` iff `ω = z`. -/
theorem fanoLineResponse_eq_zero_iff {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (ω : ℝ) :
    fanoLineResponse z p ω = 0 ↔ ω = z := by
  rw [fanoLineResponse_apply, div_eq_zero_iff]
  constructor
  · rintro (hz | hden)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · exact absurd hden (fano_denom_ne_zero hp ω)
  · intro hω
    subst hω
    exact Or.inl (by rw [sub_self, zero_pow two_ne_zero])

end FanoFactor

/-! ### 2. Calculus and global extremizers of `PaperLib.Complex.fanoLineResponse` -/

section Extremizers

/-- Exact derivative of `PaperLib.Complex.fanoLineResponse z p` for an off-axis pole
`p.im ≠ 0`. -/
theorem hasDerivAt_fanoLineResponse {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (ω : ℝ) :
    HasDerivAt (fanoLineResponse z p)
      (2 * (ω - z) * ((z - p.re) * ω + (Complex.normSq p - p.re * z)) /
        ((ω - p.re) ^ 2 + p.im ^ 2) ^ 2) ω := by
  have hnum : HasDerivAt (fun t : ℝ ↦ (t - z) ^ 2) (2 * (ω - z)) ω := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - z) 1 ω := (hasDerivAt_id' ω).sub_const z
    have hm := HasDerivAt.fun_mul h1 h1
    simp only [← sq, one_mul, mul_one, ← two_mul] at hm
    exact hm
  have hden : HasDerivAt (fun t : ℝ ↦ (t - p.re) ^ 2 + p.im ^ 2) (2 * (ω - p.re)) ω := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - p.re) 1 ω := (hasDerivAt_id' ω).sub_const p.re
    have hm := (HasDerivAt.fun_mul h1 h1).add_const (p.im ^ 2)
    simp only [← sq, one_mul, mul_one, ← two_mul] at hm
    exact hm
  have hq := hnum.fun_div hden (fano_denom_ne_zero hp ω)
  have hfun : (fun t : ℝ ↦ (t - z) ^ 2 / ((t - p.re) ^ 2 + p.im ^ 2)) =
      fanoLineResponse z p :=
    (fanoLineResponse_def z p).symm
  rw [hfun] at hq
  have hval : (2 * (ω - z) * ((ω - p.re) ^ 2 + p.im ^ 2) -
        (ω - z) ^ 2 * (2 * (ω - p.re))) / ((ω - p.re) ^ 2 + p.im ^ 2) ^ 2 =
      2 * (ω - z) * ((z - p.re) * ω + (Complex.normSq p - p.re * z)) /
        ((ω - p.re) ^ 2 + p.im ^ 2) ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  simpa only [hval] using hq

/-- Differentiability of `PaperLib.Complex.fanoLineResponse z p` for `p.im ≠ 0`. -/
theorem differentiable_fanoLineResponse (z : ℝ) {p : ℂ} (hp : p.im ≠ 0) :
    Differentiable ℝ (fanoLineResponse z p) :=
  fun ω ↦ (hasDerivAt_fanoLineResponse hp ω).differentiableAt

/-- Continuity of `PaperLib.Complex.fanoLineResponse z p` for `p.im ≠ 0`. -/
theorem continuous_fanoLineResponse (z : ℝ) {p : ℂ} (hp : p.im ≠ 0) :
    Continuous (fanoLineResponse z p) :=
  (differentiable_fanoLineResponse z hp).continuous

/-- Global peak frequency `(p.re * z - Complex.normSq p) / (z - p.re)` of the Fano lineshape
(valid for `p.im ≠ 0` and `p.re ≠ z`). -/
noncomputable def fanoPeakFreq (z : ℝ) (p : ℂ) : ℝ :=
  (p.re * z - Complex.normSq p) / (z - p.re)

/-- Definitional formula for `PaperLib.Complex.fanoPeakFreq`. -/
theorem fanoPeakFreq_def (z : ℝ) (p : ℂ) :
    fanoPeakFreq z p = (p.re * z - Complex.normSq p) / (z - p.re) := by
  rfl

/-- Global peak value `1 + (z - p.re) ^ 2 / p.im ^ 2` of the Fano lineshape. -/
noncomputable def fanoPeakVal (z : ℝ) (p : ℂ) : ℝ :=
  1 + (z - p.re) ^ 2 / p.im ^ 2

/-- Definitional formula for `PaperLib.Complex.fanoPeakVal`. -/
theorem fanoPeakVal_def (z : ℝ) (p : ℂ) :
    fanoPeakVal z p = 1 + (z - p.re) ^ 2 / p.im ^ 2 := by
  rfl

private lemma fanoPeakVal_sub_fanoLineResponse (z : ℝ) {p : ℂ} (hp : p.im ≠ 0) (ω : ℝ) :
    fanoPeakVal z p - fanoLineResponse z p ω =
      ((z - p.re) * (ω - p.re) + p.im ^ 2) ^ 2 /
        (p.im ^ 2 * ((ω - p.re) ^ 2 + p.im ^ 2)) := by
  rw [fanoPeakVal_def, fanoLineResponse_apply]
  have hp2 : p.im ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hd : (ω - p.re) ^ 2 + p.im ^ 2 ≠ 0 := fano_denom_ne_zero hp ω
  field_simp [hp2, hd]
  ring

/-- Global upper bound `fanoLineResponse z p ω ≤ fanoPeakVal z p` for `p.im ≠ 0`. -/
theorem fanoLineResponse_le_fanoPeakVal {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (ω : ℝ) :
    fanoLineResponse z p ω ≤ fanoPeakVal z p := by
  have hdiff : 0 ≤ fanoPeakVal z p - fanoLineResponse z p ω := by
    rw [fanoPeakVal_sub_fanoLineResponse z hp ω]
    exact div_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  linarith

/-- Attainment of the peak value at `fanoPeakFreq z p` when `p.im ≠ 0` and `p.re ≠ z`. -/
theorem fanoLineResponse_fanoPeakFreq {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (hpz : p.re ≠ z) :
    fanoLineResponse z p (fanoPeakFreq z p) = fanoPeakVal z p := by
  have hzp : z - p.re ≠ 0 := sub_ne_zero.mpr hpz.symm
  have hlin : (z - p.re) * (fanoPeakFreq z p - p.re) + p.im ^ 2 = 0 := by
    rw [fanoPeakFreq_def, Complex.normSq_apply]
    field_simp [hzp]
    ring
  have hdiff := fanoPeakVal_sub_fanoLineResponse z hp (fanoPeakFreq z p)
  rw [hlin, zero_pow two_ne_zero, zero_div] at hdiff
  linarith

/-- Uniqueness characterization of the global maximum: `fanoLineResponse z p ω = fanoPeakVal z p`
if and only if `ω = fanoPeakFreq z p` (for `p.im ≠ 0` and `p.re ≠ z`). -/
theorem fanoLineResponse_eq_fanoPeakVal_iff {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (hpz : p.re ≠ z)
    (ω : ℝ) :
    fanoLineResponse z p ω = fanoPeakVal z p ↔ ω = fanoPeakFreq z p := by
  constructor
  · intro heq
    have hdiff := fanoPeakVal_sub_fanoLineResponse z hp ω
    rw [heq, sub_self] at hdiff
    have hden_pos : 0 < p.im ^ 2 * ((ω - p.re) ^ 2 + p.im ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hp) (fano_denom_pos hp ω)
    have hnum_zero : (z - p.re) * (ω - p.re) + p.im ^ 2 = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiff.symm).resolve_right hden_pos.ne')
    have hzp : z - p.re ≠ 0 := sub_ne_zero.mpr hpz.symm
    rw [fanoPeakFreq_def, Complex.normSq_apply, eq_div_iff hzp]
    linarith
  · intro hω
    subst hω
    exact fanoLineResponse_fanoPeakFreq hp hpz

/-- `fanoPeakFreq z p` is a global maximizer of `fanoLineResponse z p` on `ℝ` when `p.im ≠ 0`
and `p.re ≠ z`. -/
theorem isMaxOn_fanoPeakFreq {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (hpz : p.re ≠ z) :
    IsMaxOn (fanoLineResponse z p) Set.univ (fanoPeakFreq z p) := by
  intro ω _
  change fanoLineResponse z p ω ≤ fanoLineResponse z p (fanoPeakFreq z p)
  rw [fanoLineResponse_fanoPeakFreq hp hpz]
  exact fanoLineResponse_le_fanoPeakVal hp ω

/-- Uniqueness of the global maximizer: any global maximizer of `fanoLineResponse z p` on `ℝ`
equals `fanoPeakFreq z p` (when `p.im ≠ 0` and `p.re ≠ z`). -/
theorem eq_fanoPeakFreq_of_isMaxOn {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (hpz : p.re ≠ z)
    {ω : ℝ} (hmax : IsMaxOn (fanoLineResponse z p) Set.univ ω) :
    ω = fanoPeakFreq z p := by
  have hge : fanoLineResponse z p (fanoPeakFreq z p) ≤ fanoLineResponse z p ω :=
    hmax (Set.mem_univ (fanoPeakFreq z p))
  rw [fanoLineResponse_fanoPeakFreq hp hpz] at hge
  have hle : fanoLineResponse z p ω ≤ fanoPeakVal z p := fanoLineResponse_le_fanoPeakVal hp ω
  exact (fanoLineResponse_eq_fanoPeakVal_iff hp hpz ω).mp (le_antisymm hle hge)

/-- `z` is a global minimizer of `fanoLineResponse z p` on `ℝ`. -/
theorem isMinOn_zero (z : ℝ) (p : ℂ) :
    IsMinOn (fanoLineResponse z p) Set.univ z := by
  intro ω _
  change fanoLineResponse z p z ≤ fanoLineResponse z p ω
  rw [fanoLineResponse_zero]
  exact fanoLineResponse_nonneg z p ω

/-- Uniqueness of the global minimizer: for `p.im ≠ 0`, any global minimizer of
`fanoLineResponse z p` on `ℝ` equals `z`. -/
theorem eq_zero_of_isMinOn {z : ℝ} {p : ℂ} (hp : p.im ≠ 0)
    {ω : ℝ} (hmin : IsMinOn (fanoLineResponse z p) Set.univ ω) :
    ω = z := by
  have hle : fanoLineResponse z p ω ≤ fanoLineResponse z p z := hmin (Set.mem_univ z)
  rw [fanoLineResponse_zero] at hle
  have hge : 0 ≤ fanoLineResponse z p ω := fanoLineResponse_nonneg z p ω
  exact (fanoLineResponse_eq_zero_iff hp ω).mp (le_antisymm hle hge)

/-- Critical-point characterization: for `p.im ≠ 0` and `p.re ≠ z`, the derivative vanishes
precisely at `z` and `fanoPeakFreq z p`. -/
theorem deriv_fanoLineResponse_eq_zero_iff {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (hpz : p.re ≠ z)
    (ω : ℝ) :
    deriv (fanoLineResponse z p) ω = 0 ↔ ω = z ∨ ω = fanoPeakFreq z p := by
  rw [(hasDerivAt_fanoLineResponse hp ω).deriv, div_eq_zero_iff]
  have hden : ((ω - p.re) ^ 2 + p.im ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (fano_denom_ne_zero hp ω)
  have hzp : z - p.re ≠ 0 := sub_ne_zero.mpr hpz.symm
  constructor
  · rintro (hnum | hden0)
    · rcases mul_eq_zero.mp hnum with h2 | hlin
      · rcases mul_eq_zero.mp h2 with htwo | hz
        · norm_num at htwo
        · exact Or.inl (sub_eq_zero.mp hz)
      · right
        rw [fanoPeakFreq_def, eq_div_iff hzp]
        linarith
    · exact absurd hden0 hden
  · rintro (rfl | rfl)
    · exact Or.inl (by ring)
    · left
      rw [fanoPeakFreq_def]
      field_simp [hzp]
      ring

/-- Every local extremizer of `fanoLineResponse z p` (`p.im ≠ 0`, `p.re ≠ z`) is either `z` or
`fanoPeakFreq z p`. -/
theorem eq_zero_or_fanoPeakFreq_of_isLocalExtr {z : ℝ} {p : ℂ} (hp : p.im ≠ 0) (hpz : p.re ≠ z)
    {ω : ℝ} (hext : IsLocalExtr (fanoLineResponse z p) ω) :
    ω = z ∨ ω = fanoPeakFreq z p :=
  (deriv_fanoLineResponse_eq_zero_iff hp hpz ω).mp (IsLocalExtr.deriv_eq_zero hext)

end Extremizers

/-! ### 3. Center-frequency-to-bandwidth ratio (Q-factor geometry) -/

section CenterBandwidthRatio

/-- Signed center-frequency-to-bandwidth ratio `((ωmax + ωmin) / 2) / |ωmax - ωmin|`. -/
noncomputable def fanoCenterBandwidthRatio (ωmax ωmin : ℝ) : ℝ :=
  ((ωmax + ωmin) / 2) / |ωmax - ωmin|

/-- Unapplied definitional identity for `PaperLib.Complex.fanoCenterBandwidthRatio`. -/
theorem fanoCenterBandwidthRatio_def (ωmax : ℝ) :
    fanoCenterBandwidthRatio ωmax = fun ωmin : ℝ ↦ ((ωmax + ωmin) / 2) / |ωmax - ωmin| := by
  rfl

/-- Evaluation formula for `PaperLib.Complex.fanoCenterBandwidthRatio`. -/
@[simp, grind =]
theorem fanoCenterBandwidthRatio_apply (ωmax ωmin : ℝ) :
    fanoCenterBandwidthRatio ωmax ωmin = ((ωmax + ωmin) / 2) / |ωmax - ωmin| := by
  rfl

/-- Sum of peak and zero frequencies when `p.re ≠ z`. -/
theorem fanoPeakFreq_add_zero {z : ℝ} {p : ℂ} (hpz : p.re ≠ z) :
    fanoPeakFreq z p + z = (z ^ 2 - Complex.normSq p) / (z - p.re) := by
  have hzp : z - p.re ≠ 0 := sub_ne_zero.mpr hpz.symm
  rw [fanoPeakFreq_def]
  field_simp [hzp]
  ring

private lemma fanoPeakFreq_sub_zero {z : ℝ} {p : ℂ} (hpz : p.re ≠ z) :
    fanoPeakFreq z p - z = -Complex.normSq ((z : ℂ) - p) / (z - p.re) := by
  have hzp : z - p.re ≠ 0 := sub_ne_zero.mpr hpz.symm
  rw [fanoPeakFreq_def, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  field_simp [hzp]
  ring

/-- Distance between the peak and zero frequencies when `p.re ≠ z`. -/
theorem abs_fanoPeakFreq_sub_zero {z : ℝ} {p : ℂ} (hpz : p.re ≠ z) :
    |fanoPeakFreq z p - z| = Complex.normSq ((z : ℂ) - p) / |z - p.re| := by
  rw [fanoPeakFreq_sub_zero hpz, abs_div, abs_neg,
    abs_of_nonneg (Complex.normSq_nonneg _)]

/-- Exact signed center-frequency-to-bandwidth ratio between `fanoPeakFreq z p` and `z`. -/
theorem fanoCenterBandwidthRatio_fanoPeakFreq {z : ℝ} {p : ℂ} (hpz : p.re ≠ z) :
    fanoCenterBandwidthRatio (fanoPeakFreq z p) z =
      ((z - p.re) / |z - p.re|) *
        ((z ^ 2 - Complex.normSq p) / (2 * Complex.normSq ((z : ℂ) - p))) := by
  have hzp : z - p.re ≠ 0 := sub_ne_zero.mpr hpz.symm
  have hnsq_pos : 0 < Complex.normSq ((z : ℂ) - p) := by
    rw [Complex.normSq_pos]
    exact ofReal_sub_ne_zero_of (Or.inl hpz.symm)
  rw [fanoCenterBandwidthRatio_apply, fanoPeakFreq_add_zero hpz, abs_fanoPeakFreq_sub_zero hpz]
  have habs : |z - p.re| ≠ 0 := abs_ne_zero.mpr hzp
  have hsq : |z - p.re| * |z - p.re| = (z - p.re) * (z - p.re) := by
    rw [← sq, ← sq, sq_abs]
  field_simp [hzp, hnsq_pos.ne', habs]
  linear_combination (z ^ 2 - Complex.normSq p) * hsq

/-- Modulus of the center-frequency-to-bandwidth ratio between `fanoPeakFreq z p` and `z`. -/
theorem abs_fanoCenterBandwidthRatio_fanoPeakFreq {z : ℝ} {p : ℂ} (hpz : p.re ≠ z) :
    |fanoCenterBandwidthRatio (fanoPeakFreq z p) z| =
      |z ^ 2 - Complex.normSq p| / (2 * Complex.normSq ((z : ℂ) - p)) := by
  have hzp : z - p.re ≠ 0 := sub_ne_zero.mpr hpz.symm
  have hsign : |((z - p.re) / |z - p.re|)| = 1 := by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hzp)]
  rw [fanoCenterBandwidthRatio_fanoPeakFreq hpz, abs_mul, hsign, one_mul, abs_div,
    abs_of_nonneg (mul_nonneg zero_le_two (Complex.normSq_nonneg _))]

end CenterBandwidthRatio

/-! ### 4. Sharpness witnesses when pole hypotheses fail -/

section Sharpness

/-- When `p.im = 0` and `p.re ≠ z`, `fanoLineResponse z p` is unbounded above on `ℝ`. -/
theorem not_bddAbove_fanoLineResponse_of_im_eq_zero {z : ℝ} {p : ℂ}
    (hp_im : p.im = 0) (hpz : p.re ≠ z) :
    ¬ BddAbove (Set.range (fanoLineResponse z p)) := by
  intro ⟨M, hM⟩
  set R : ℝ := max M 0 + 1
  have hR1 : 1 ≤ R := by
    simp only [R]
    linarith [le_max_right M 0]
  have hMR : M < R := by
    simp only [R]
    linarith [le_max_left M 0]
  set d : ℝ := |p.re - z|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hpz)
  set ε : ℝ := d / (2 * (R + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ d / 2 := by
    have hdenom : 4 ≤ 2 * (R + 1) := by linarith
    calc
      ε = d / (2 * (R + 1)) := rfl
      _ ≤ d / 4 := div_le_div_of_nonneg_left hd_pos.le (by norm_num) hdenom
      _ ≤ d / 2 := by linarith
  have hnum_abs : d / 2 ≤ |(p.re + ε) - z| := by
    have htri := abs_sub_abs_le_abs_sub (p.re - z) (-ε)
    have heq1 : (p.re - z) - (-ε) = (p.re + ε) - z := by ring
    rw [heq1, abs_neg, abs_of_pos hε_pos] at htri
    linarith
  have hnum_sq : d ^ 2 / 4 ≤ ((p.re + ε) - z) ^ 2 := by
    have hsq : (d / 2) ^ 2 ≤ |(p.re + ε) - z| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnum_abs 2
    rw [sq_abs] at hsq
    linarith
  have hresp : (R + 1) ^ 2 ≤ fanoLineResponse z p (p.re + ε) := by
    rw [fanoLineResponse_apply, hp_im, zero_pow two_ne_zero, add_zero, add_sub_cancel_left]
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    rw [le_div_iff₀ hε2_pos]
    have hε_sq : (R + 1) ^ 2 * ε ^ 2 = d ^ 2 / 4 := by
      simp only [ε]
      field_simp
      ring
    linarith
  have hleM : fanoLineResponse z p (p.re + ε) ≤ M := hM ⟨p.re + ε, rfl⟩
  have hR_lt : R < (R + 1) ^ 2 := by nlinarith
  linarith

/-- As `ω → +∞`, `fanoLineResponse z p ω → 1`. -/
theorem tendsto_fanoLineResponse_atTop (z : ℝ) (p : ℂ) :
    Tendsto (fanoLineResponse z p) atTop (𝓝 1) := by
  have hinv_z : Tendsto (fun ω : ℝ ↦ (1 : ℝ) - z / ω) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hinv_z
  have hinv_re : Tendsto (fun ω : ℝ ↦ (1 : ℝ) - p.re / ω) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hinv_re
  have hinv_im : Tendsto (fun ω : ℝ ↦ p.im / ω) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum : Tendsto (fun ω : ℝ ↦ (1 - z / ω) ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using hinv_z.pow 2
  have hden : Tendsto (fun ω : ℝ ↦ (1 - p.re / ω) ^ 2 + (p.im / ω) ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow, zero_pow two_ne_zero, add_zero] using (hinv_re.pow 2).add (hinv_im.pow 2)
  have hquot : Tendsto
      ((fun ω : ℝ ↦ (1 - z / ω) ^ 2) / (fun ω : ℝ ↦ (1 - p.re / ω) ^ 2 + (p.im / ω) ^ 2))
      atTop (𝓝 1) := by
    simpa only [div_one] using hnum.div hden one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  rw [Pi.div_apply, fanoLineResponse_apply]
  have hω0 : ω ≠ 0 := hω.ne'
  field_simp [hω0]

/-- When `p.re = z` and `p.im ≠ 0`, `fanoLineResponse z p ω < 1` strictly for every `ω : ℝ`. -/
theorem fanoLineResponse_lt_one_of_re_eq {z : ℝ} {p : ℂ}
    (hp_re : p.re = z) (hp_im : p.im ≠ 0) (ω : ℝ) :
    fanoLineResponse z p ω < 1 := by
  have hdiff := fanoPeakVal_sub_fanoLineResponse z hp_im ω
  have hval : fanoPeakVal z p = 1 := by
    rw [fanoPeakVal_def, hp_re, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
  rw [hval, hp_re, sub_self, zero_mul, zero_add] at hdiff
  have hp4 : 0 < (p.im ^ 2) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 2 hp_im)
  have hden : 0 < p.im ^ 2 * ((ω - z) ^ 2 + p.im ^ 2) := by
    rw [← hp_re]
    exact mul_pos (sq_pos_of_ne_zero hp_im) (fano_denom_pos hp_im ω)
  have hpos : 0 < 1 - fanoLineResponse z p ω := by
    rw [hdiff]
    exact div_pos hp4 hden
  linarith

/-- When `p.re = z` and `p.im ≠ 0`, `1` is the least upper bound of
`Set.range (fanoLineResponse z p)`. -/
theorem isLUB_range_fanoLineResponse_of_re_eq {z : ℝ} {p : ℂ}
    (hp_re : p.re = z) (hp_im : p.im ≠ 0) :
    IsLUB (Set.range (fanoLineResponse z p)) 1 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact (fanoLineResponse_lt_one_of_re_eq hp_re hp_im ω).le
  · intro b hb
    by_contra hlt
    push Not at hlt
    have hlt' : 0 < 1 - b := sub_pos.mpr hlt
    have hev := (tendsto_fanoLineResponse_atTop z p).eventually
      (Metric.ball_mem_nhds (1 : ℝ) hlt')
    obtain ⟨ω, hω⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
    have hlt_b : b < fanoLineResponse z p ω := by
      have hdist := Real.dist_eq (fanoLineResponse z p ω) 1
      have habs : |fanoLineResponse z p ω - 1| < 1 - b := by
        simpa only [Metric.mem_ball, hdist] using hω.1
      linarith [(abs_lt.mp habs).1]
    have hle_b : fanoLineResponse z p ω ≤ b := hb ⟨ω, rfl⟩
    linarith

/-- When `p.re = z` and `p.im ≠ 0`, `fanoLineResponse z p` attains no global maximum on `ℝ`. -/
theorem not_exists_isMaxOn_of_re_eq {z : ℝ} {p : ℂ}
    (hp_re : p.re = z) (hp_im : p.im ≠ 0) :
    ¬ ∃ ω : ℝ, IsMaxOn (fanoLineResponse z p) Set.univ ω := by
  rintro ⟨ω₀, hmax⟩
  have hlub := isLUB_range_fanoLineResponse_of_re_eq hp_re hp_im
  have h1_le : 1 ≤ fanoLineResponse z p ω₀ := by
    refine hlub.2 ?_
    rintro _ ⟨ω, rfl⟩
    exact hmax (Set.mem_univ ω)
  have hlt1 := fanoLineResponse_lt_one_of_re_eq hp_re hp_im ω₀
  linarith

end Sharpness

/-! ### 5. Non-commuting limits of coupled zero-pole Fano factors -/

section NoncommutingLimits

/-- Along the zero curve `ω = z θ` where `z θ ≠ p θ` near `0`, the Fano factor tends to `0`. -/
theorem fanoFactor_tendsto_zero_along_zeroCurve (fanoCoeff : ℂ) {z p : ℝ → ℂ}
    (hzp : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), z θ ≠ p θ) :
    Tendsto (fun θ ↦ fanoCoeff * ((z θ - z θ) / (z θ - p θ))) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hzp] with θ hθ
  have hq : (z θ - z θ) / (z θ - p θ) = 0 :=
    (div_eq_iff (sub_ne_zero.mpr hθ)).mpr (by rw [zero_mul, sub_self])
  rw [hq, mul_zero]

/-- Iterated limit of the coupled zero-pole Fano factor when `z θ → 0` and `p θ → 0`: for every
nonzero detuning `Δ ≠ 0`, the `θ → 0` limit is `c`, and taking `Δ → 0` along `𝓝[≠] 0` yields
`c`. -/
theorem fanoFactor_tendsto_iterated (c : ℂ) {z p : ℝ → ℂ}
    (hz : Tendsto z (𝓝 (0 : ℝ)) (𝓝 0)) (hp : Tendsto p (𝓝 (0 : ℝ)) (𝓝 0)) :
    (∀ Δ : ℂ, Δ ≠ 0 →
      Tendsto (fun θ ↦ c * (Δ - z θ) / (Δ - p θ)) (𝓝 (0 : ℝ)) (𝓝 c)) ∧
    (∀ L : ℂ → ℂ,
      (∀ Δ : ℂ, Δ ≠ 0 → Tendsto (fun θ ↦ c * (Δ - z θ) / (Δ - p θ)) (𝓝 (0 : ℝ)) (𝓝 (L Δ))) →
      Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 c)) := by
  have hpoint : ∀ Δ : ℂ, Δ ≠ 0 →
      Tendsto (fun θ ↦ c * (Δ - z θ) / (Δ - p θ)) (𝓝 (0 : ℝ)) (𝓝 c) := by
    intro Δ hΔ
    have hnum : Tendsto (fun θ ↦ c * (Δ - z θ)) (𝓝 (0 : ℝ)) (𝓝 (c * (Δ - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hz)
    rw [sub_zero] at hnum
    have hden : Tendsto (fun θ ↦ Δ - p θ) (𝓝 (0 : ℝ)) (𝓝 (Δ - 0)) :=
      tendsto_const_nhds.sub hp
    rw [sub_zero] at hden
    have hdiv : Tendsto ((fun θ ↦ c * (Δ - z θ)) / fun θ ↦ Δ - p θ) (𝓝 (0 : ℝ)) (𝓝 c) := by
      simpa only [mul_div_cancel_right₀ c hΔ] using hnum.div hden hΔ
    exact hdiv.congr fun θ ↦ by rw [Pi.div_apply]
  refine ⟨hpoint, fun L hL ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔ0 : Δ ≠ 0 := hΔ
  exact tendsto_nhds_unique (hpoint Δ hΔ0) (hL Δ hΔ0)

/-- Non-commutativity of the zero-curve limit (`0`) and the iterated detuning-first limit (`c`)
whenever `c ≠ 0`. -/
theorem fanoFactor_noncommuting_limits {c : ℂ} (hc : c ≠ 0) {z p : ℝ → ℂ}
    (hz : Tendsto z (𝓝 (0 : ℝ)) (𝓝 0)) (hp : Tendsto p (𝓝 (0 : ℝ)) (𝓝 0))
    (hzp : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), z θ ≠ p θ) {ℓ₀ ℓ₁ : ℂ} {L : ℂ → ℂ}
    (h0 : Tendsto (fun θ ↦ c * ((z θ - z θ) / (z θ - p θ))) (𝓝[≠] (0 : ℝ)) (𝓝 ℓ₀))
    (hL : ∀ Δ : ℂ, Δ ≠ 0 → Tendsto (fun θ ↦ c * (Δ - z θ) / (Δ - p θ)) (𝓝 (0 : ℝ)) (𝓝 (L Δ)))
    (h1 : Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 ℓ₁)) :
    ℓ₀ = 0 ∧ ℓ₁ = c ∧ ℓ₀ ≠ ℓ₁ := by
  have hℓ₀ : ℓ₀ = 0 :=
    tendsto_nhds_unique h0 (fanoFactor_tendsto_zero_along_zeroCurve c hzp)
  have hiter := (fanoFactor_tendsto_iterated c hz hp).2 L hL
  have hℓ₁ : ℓ₁ = c := tendsto_nhds_unique h1 hiter
  refine ⟨hℓ₀, hℓ₁, ?_⟩
  rw [hℓ₀, hℓ₁]
  exact hc.symm

/-- Concrete coupled zero-pole witness (`z θ = θ`, `p θ = i θ`, `c = 1`) jointly satisfying
the hypotheses of `PaperLib.Complex.fanoFactor_noncommuting_limits`. -/
private theorem fanoFactor_noncommuting_witness :
    ∃ (z p : ℝ → ℂ) (c : ℂ), c ≠ 0 ∧ Tendsto z (𝓝 (0 : ℝ)) (𝓝 0) ∧
      Tendsto p (𝓝 (0 : ℝ)) (𝓝 0) ∧ (∀ᶠ θ in 𝓝[≠] (0 : ℝ), z θ ≠ p θ) ∧
      Tendsto (fun θ ↦ c * ((z θ - z θ) / (z θ - p θ))) (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
      (∀ Δ : ℂ, Δ ≠ 0 →
        Tendsto (fun θ ↦ c * (Δ - z θ) / (Δ - p θ)) (𝓝 (0 : ℝ)) (𝓝 c)) := by
  let z : ℝ → ℂ := fun θ ↦ (θ : ℂ)
  let p : ℝ → ℂ := fun θ ↦ Complex.I * (θ : ℂ)
  have hz : Tendsto z (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
  have hp : Tendsto p (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul hz
  have hzp : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), z θ ≠ p θ := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    intro heq
    have him := congr_arg Complex.im heq
    simp only [z, p, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, one_mul, zero_add] at him
    exact hθ him.symm
  refine ⟨z, p, 1, one_ne_zero, hz, hp, hzp,
    fanoFactor_tendsto_zero_along_zeroCurve 1 hzp,
    (fanoFactor_tendsto_iterated 1 hz hp).1⟩

end NoncommutingLimits

end PaperLib.Complex
