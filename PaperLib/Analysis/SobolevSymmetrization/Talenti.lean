/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
public import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Talenti's Sharp Critical Sobolev Inequality

Sharp critical Sobolev inequality on bounded open subsets `Ω ⊆ ℝⁿ` for `1 < p < n` (critical
exponent `q = n p / (n - p)`), explicit Talenti bubble extremal, and critical potential identity:

1. **Talenti bubble, radial PDE, and sharp critical constant**: `talentiBubbleProfile`,
   `talentiBubble`, `talentiPotentialProfile`, `talentiBubbleLqIntegral`,
   `talentiBubbleGradIntegral`, `talentiConstant`, exact derivative and radial `p`-Laplacian flux
   identity, and `K_Tal^p * ‖V_v‖_{L^{n/p}(ℝⁿ)} = 1`.
2. **Talenti's sharp critical Sobolev inequality**: `eLpNorm_value_le_talentiConstant_mul` on
   `W^{1,p}_0(Ω)` via Schwarz symmetrization (`PolyaSzego`), 1D monotone transport (weighted
   AM–GM, integration by parts, Hölder's inequality), test-function density, and Fatou's lemma.

## Main declarations

* `TauCeti.talentiBubbleProfile`, `TauCeti.talentiBubble`, `TauCeti.talentiPotentialProfile`,
  `TauCeti.talentiBubbleLqIntegral`, `TauCeti.talentiBubbleGradIntegral`,
  `TauCeti.talentiConstant`.
* `TauCeti.hasDerivAt_talentiBubbleProfile`, `TauCeti.deriv_talentiBubbleProfile`,
  `TauCeti.hasDerivAt_talentiRadialFlux`, `TauCeti.integrableOn_talentiBubbleLq`,
  `TauCeti.integrableOn_talentiBubbleGrad`, `TauCeti.talentiBubbleLqIntegral_pos`,
  `TauCeti.talentiBubbleGradIntegral_pos`, `TauCeti.talentiBubbleGradIntegral_eq`,
  `TauCeti.talentiConstant_pos`, `TauCeti.talentiConstant_rpow_mul_potential_eq_one`.
* `TauCeti.eLpNorm_value_le_talentiConstant_mul`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Talenti Bubble, Radial PDE, and Sharp Critical Constant -/

section TalentiBubble

/-- Radial profile `v(r) = (1 + r ^ (p / (p - 1))) ^ ((p - n) / p)` of the Talenti bubble. -/
def talentiBubbleProfile (n : ℕ) (p r : ℝ) : ℝ :=
  (1 + r ^ (p / (p - 1))) ^ ((p - (n : ℝ)) / p)

/-- Definitional formula for `talentiBubbleProfile`. -/
theorem talentiBubbleProfile_def (n : ℕ) (p r : ℝ) :
    talentiBubbleProfile n p r = (1 + r ^ (p / (p - 1))) ^ ((p - (n : ℝ)) / p) := by rfl

/-- The Talenti bubble `x ↦ talentiBubbleProfile n p ‖x‖` on `ℝⁿ`. -/
def talentiBubble (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  talentiBubbleProfile n p ‖x‖

/-- Definitional formula for `talentiBubble`. -/
theorem talentiBubble_def (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    talentiBubble n p x = talentiBubbleProfile n p ‖x‖ := by rfl

/-- Radial critical potential `V_v(r) = n ((n - p) / (p - 1))^{p - 1} (1 + r^{p'})^{-p}`
satisfying `-Δ_p v = V_v v^{p - 1}` for the Talenti bubble `v`. -/
def talentiPotentialProfile (n : ℕ) (p r : ℝ) : ℝ :=
  (n : ℝ) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) * (1 + r ^ (p / (p - 1))) ^ (-p)

/-- Definitional formula for `talentiPotentialProfile`. -/
theorem talentiPotentialProfile_def (n : ℕ) (p r : ℝ) :
    talentiPotentialProfile n p r =
      (n : ℝ) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) * (1 + r ^ (p / (p - 1))) ^ (-p) := by rfl

/-- Weighted radial `L^q` integral `I_q = ∫_0^∞ v(r)^q r^{n-1} dr` (`q = n p / (n - p)`). -/
def talentiBubbleLqIntegral (n : ℕ) (p : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)

/-- Definitional formula for `talentiBubbleLqIntegral`. -/
theorem talentiBubbleLqIntegral_def (n : ℕ) (p : ℝ) :
    talentiBubbleLqIntegral n p =
      ∫ r in Ioi (0 : ℝ),
        talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1) := by rfl

/-- Weighted radial `L^p` gradient energy `I_grad = ∫_0^∞ |v'(r)|^p r^{n-1} dr`. -/
def talentiBubbleGradIntegral (n : ℕ) (p : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), |deriv (talentiBubbleProfile n p) r| ^ p * r ^ (n - 1)

/-- Definitional formula for `talentiBubbleGradIntegral`. -/
theorem talentiBubbleGradIntegral_def (n : ℕ) (p : ℝ) :
    talentiBubbleGradIntegral n p =
      ∫ r in Ioi (0 : ℝ), |deriv (talentiBubbleProfile n p) r| ^ p * r ^ (n - 1) := by rfl

/-- **Talenti's sharp critical Sobolev constant**
`K_Tal(n, p) = (ω_n I_q)^{1/q} / (ω_n I_grad)^{1/p}` (`1 < p < n`, `q = n p / (n - p)`). -/
def talentiConstant (n : ℕ) (p : ℝ) : ℝ :=
  let ω := (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  (ω * talentiBubbleLqIntegral n p) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
    (ω * talentiBubbleGradIntegral n p) ^ (1 / p)

/-- Definitional formula for `talentiConstant`. -/
theorem talentiConstant_def (n : ℕ) (p : ℝ) :
    talentiConstant n p =
      ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
          talentiBubbleLqIntegral n p) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
        ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
          talentiBubbleGradIntegral n p) ^ (1 / p) := by rfl

private lemma nat_pos_of_one_lt_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) : 0 < n := by
  exact_mod_cast (zero_lt_one.trans (hp1.trans hpn))

private lemma sphereArea_pos {n : ℕ} (hn : 0 < n) :
    0 < (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact mul_pos (Nat.cast_pos.mpr hn)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)

private lemma one_add_rpow_pos {p r : ℝ} (hr : 0 ≤ r) : 0 < 1 + r ^ (p / (p - 1)) := by
  linarith [Real.rpow_nonneg hr (p / (p - 1))]

private lemma continuousOn_one_add_rpow_rpow {p s : ℝ} (hp1 : 1 < p) :
    ContinuousOn (fun r : ℝ ↦ (1 + r ^ (p / (p - 1))) ^ s) (Ici 0) :=
  (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦
    Or.inr (div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1)).le)).rpow_const
    fun _ hr ↦ Or.inl (one_add_rpow_pos hr).ne'

private lemma one_add_rpow_rpow_le {p s r : ℝ} (hr : 0 < r) (hs : s ≤ 0) :
    (1 + r ^ (p / (p - 1))) ^ s ≤ r ^ (p / (p - 1) * s) := by
  have hrp := Real.rpow_pos_of_pos hr (p / (p - 1))
  rw [Real.rpow_mul hr.le]; exact Real.rpow_le_rpow_of_nonpos hrp (by linarith) hs

private lemma pow_mul_rpow_p'_sub_one {n : ℕ} {p r : ℝ} (hn : 0 < n) (hp1 : 1 < p) (hr : 0 < r) :
    r ^ n * r ^ (p / (p - 1) - 1) = r ^ (n - 1) * r ^ (p / (p - 1)) := by
  have h1 : r ^ n = r ^ (n - 1) * r := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [h1, mul_assoc, ← Real.rpow_one_add' hr.le
    (by have := div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1); linarith), add_sub_cancel]

/-- Positivity of `talentiBubbleProfile n p r` for `0 ≤ r`. -/
theorem talentiBubbleProfile_pos (n : ℕ) (p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 < talentiBubbleProfile n p r := Real.rpow_pos_of_pos (one_add_rpow_pos hr) _

/-- At `r = 0`, `talentiBubbleProfile n p 0 = 1` for `1 < p`. -/
@[simp, grind =]
theorem talentiBubbleProfile_zero (n : ℕ) {p : ℝ} (hp1 : 1 < p) :
    talentiBubbleProfile n p 0 = 1 := by
  simp [talentiBubbleProfile,
    Real.zero_rpow (div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1)).ne']

/-- Exact derivative of the Talenti bubble profile at every `r > 0` for `1 < p`. -/
theorem hasDerivAt_talentiBubbleProfile {n : ℕ} {p r : ℝ} (hp1 : 1 < p) (hr : 0 < r) :
    HasDerivAt (talentiBubbleProfile n p) (-(((n : ℝ) - p) / (p - 1)) * r ^ (p / (p - 1) - 1) *
      (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) r := by
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1
  refine (((by simpa using (Real.hasDerivAt_rpow_const (p := p / (p - 1))
    (Or.inl hr.ne')).const_add 1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (p / (p - 1)))
      ((p / (p - 1)) * r ^ (p / (p - 1) - 1)) r)).rpow_const (p := (p - (n : ℝ)) / p)
    (Or.inl (one_add_rpow_pos hr.le).ne')).congr_deriv ?_
  rw [show (p - (n : ℝ)) / p - 1 = -(n : ℝ) / p by field_simp [hp0.ne']; ring]
  field_simp [hp0.ne', hp1_pos.ne']; ring

/-- Formula for `deriv (talentiBubbleProfile n p) r` at every `r > 0` for `1 < p`. -/
theorem deriv_talentiBubbleProfile {n : ℕ} {p r : ℝ} (hp1 : 1 < p) (hr : 0 < r) :
    deriv (talentiBubbleProfile n p) r = -(((n : ℝ) - p) / (p - 1)) * r ^ (p / (p - 1) - 1) *
      (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) :=
  (hasDerivAt_talentiBubbleProfile hp1 hr).deriv

/-- Exact radial `p`-Laplacian flux derivative identity `-(r^{n-1} |v'|^{p-2} v')' = V_v v^{p-1}
r^{n-1}` for the Talenti bubble at every `r > 0` (`1 < p < n`). -/
theorem hasDerivAt_talentiRadialFlux {n : ℕ} {p r : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ -((((n : ℝ) - p) / (p - 1)) ^ (p - 1)) * t ^ n *
        (1 + t ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p))
      (-(talentiPotentialProfile n p r *
        talentiBubbleProfile n p r ^ (p - 1) * r ^ (n - 1))) r := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hp1_pos := sub_pos.mpr hp1; have hbp : 0 < 1 + r ^ (p / (p - 1)) := one_add_rpow_pos hr.le
  set p' : ℝ := p / (p - 1); set α : ℝ := -(n : ℝ) * (p - 1) / p
  set c : ℝ := (((n : ℝ) - p) / (p - 1)) ^ (p - 1)
  refine ((((by simpa [Nat.cast_sub hn] using hasDerivAt_pow n r :
      HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * r ^ (n - 1)) r).const_mul (-c)).mul
    ((by simpa using (Real.hasDerivAt_rpow_const (p := p') (Or.inl hr.ne')).const_add 1 :
      HasDerivAt (fun t : ℝ ↦ 1 + t ^ p') (p' * r ^ (p' - 1)) r).rpow_const (p := α)
      (Or.inl hbp.ne')))).congr_deriv ?_
  have hαp' : α * p' = -(n : ℝ) := by dsimp only [α, p']; field_simp [hp0.ne', hp1_pos.ne']
  have hrhs : talentiPotentialProfile n p r * talentiBubbleProfile n p r ^ (p - 1) * r ^ (n - 1) =
      c * (n : ℝ) * (1 + r ^ p') ^ (α - 1) * r ^ (n - 1) := by
    rw [talentiPotentialProfile_def, talentiBubbleProfile_def, ← Real.rpow_mul hbp.le]
    have hmul : (1 + r ^ p') ^ (-p) * (1 + r ^ p') ^ ((p - (n : ℝ)) / p * (p - 1)) =
        (1 + r ^ p') ^ (α - 1) := by
      rw [← Real.rpow_add hbp]; congr 1; dsimp only [α]; field_simp [hp0.ne']; ring
    dsimp only [c, p']; linear_combination c * (n : ℝ) * r ^ (n - 1) * hmul
  rw [hrhs, show (1 + r ^ p') ^ α = (1 + r ^ p') ^ (α - 1) * (1 + r ^ p') by
    rw [← Real.rpow_add_one hbp.ne']; ring_nf]
  linear_combination -(c * (1 + r ^ p') ^ (α - 1)) * (r ^ n * r ^ (p' - 1)) * hαp' +
    c * (n : ℝ) * (1 + r ^ p') ^ (α - 1) * pow_mul_rpow_p'_sub_one hn hp1 hr

private lemma talentiBubbleProfile_rpow_q {n : ℕ} {p r : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hr : 0 ≤ r) :
    talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) =
      (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) := by
  rw [talentiBubbleProfile_def, ← Real.rpow_mul (one_add_rpow_pos hr).le]
  congr 1; field_simp [(zero_lt_one.trans hp1).ne', (sub_pos.mpr hpn).ne']; ring

private lemma abs_deriv_talentiBubbleProfile_rpow_p {n : ℕ} {p r : ℝ} (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) (hr : 0 < r) :
    |deriv (talentiBubbleProfile n p) r| ^ p * r ^ (n - 1) =
      (((n : ℝ) - p) / (p - 1)) ^ p * r ^ (p / (p - 1)) *
        (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) * r ^ (n - 1) := by
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1; have hnp := sub_pos.mpr hpn
  have hbp := one_add_rpow_pos (p := p) hr.le
  rw [deriv_talentiBubbleProfile hp1 hr, show -(((n : ℝ) - p) / (p - 1)) * r ^ (p / (p - 1) - 1) *
      (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
      -((((n : ℝ) - p) / (p - 1)) * r ^ (p / (p - 1) - 1) *
        (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) by ring,
    abs_neg, abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le, ← Real.rpow_mul hbp.le,
    show (p / (p - 1) - 1) * p = p / (p - 1) by field_simp [hp1_pos.ne']; ring,
    show -(n : ℝ) / p * p = -(n : ℝ) by field_simp [hp0.ne']]

private lemma integrableOn_Ioi_of_continuousOn_Ici_tail {f : ℝ → ℝ} {C s : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hs : s < -1) (hC : ∀ r ≥ 1, ‖f r‖ ≤ C * r ^ s) :
    IntegrableOn f (Ioi 0) volume := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact IntegrableOn.union
    (((hf.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self)
    (((integrableOn_Ioi_rpow_of_lt hs zero_lt_one).const_mul C).mono'
      ((hf.mono (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ hC r hr.le))

/-- Integrability of the weighted critical radial `L^q` integrand of the Talenti bubble on
`(0, ∞)` for `1 < p < n`. -/
theorem integrableOn_talentiBubbleLq {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    IntegrableOn (fun r : ℝ ↦
      talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) (Ioi 0) volume := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp1_pos := sub_pos.mpr hp1
  refine (integrableOn_Ioi_of_continuousOn_Ici_tail (f := fun r : ℝ ↦
      (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) * r ^ (n - 1))
    ((continuousOn_one_add_rpow_rpow (s := -(n : ℝ)) hp1).mul (continuous_pow (n - 1)).continuousOn)
    (C := 1) (s := -1 - (n : ℝ) / (p - 1))
    (by linarith [div_pos (Nat.cast_pos.mpr hn) hp1_pos]) fun r hr ↦ ?_).congr_fun
    (fun r hr ↦ by dsimp only; rw [talentiBubbleProfile_rpow_q hp1 hpn hr.out.le]) measurableSet_Ioi
  have hr_pos := zero_lt_one.trans_le hr; have hbp := one_add_rpow_pos (p := p) hr_pos.le
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  calc (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) * r ^ (n - 1)
      ≤ r ^ (p / (p - 1) * -(n : ℝ)) * r ^ (n - 1) :=
        mul_le_mul_of_nonneg_right (one_add_rpow_rpow_le hr_pos (by simp)) (by positivity)
    _ = r ^ (-1 - (n : ℝ) / (p - 1)) := by
        rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr_pos, Nat.cast_sub hn, Nat.cast_one]
        congr 1; field_simp [hp1_pos.ne']; ring

/-- Integrability of the weighted radial gradient `L^p` energy integrand of the Talenti bubble on
`(0, ∞)` for `1 < p < n`. -/
theorem integrableOn_talentiBubbleGrad {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    IntegrableOn (fun r : ℝ ↦ |deriv (talentiBubbleProfile n p) r| ^ p * r ^ (n - 1))
      (Ioi 0) volume := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp1_pos := sub_pos.mpr hp1
  have hpp := div_pos (zero_lt_one.trans hp1) hp1_pos
  set C : ℝ := (((n : ℝ) - p) / (p - 1)) ^ p
  have hC_nn : 0 ≤ C := by dsimp only [C]; have := sub_pos.mpr hpn; positivity
  refine (integrableOn_Ioi_of_continuousOn_Ici_tail (f := fun r : ℝ ↦
      C * r ^ (p / (p - 1)) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) * r ^ (n - 1))
    (((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hpp.le)).mul
      (continuousOn_one_add_rpow_rpow (s := -(n : ℝ)) hp1)).mul
      (continuous_pow (n - 1)).continuousOn)
    (C := C) (s := -(((n : ℝ) - 1) / (p - 1)))
    (by have : 1 < ((n : ℝ) - 1) / (p - 1) := (one_lt_div hp1_pos).mpr (by linarith); linarith)
    fun r hr ↦ ?_).congr_fun
    (fun r hr ↦ (abs_deriv_talentiBubbleProfile_rpow_p hp1 hpn hr).symm) measurableSet_Ioi
  have hr_pos := zero_lt_one.trans_le hr; have hbp := one_add_rpow_pos (p := p) hr_pos.le
  rw [Real.norm_of_nonneg (by positivity)]
  calc C * r ^ (p / (p - 1)) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) * r ^ (n - 1)
      ≤ C * r ^ (p / (p - 1)) * r ^ (p / (p - 1) * -(n : ℝ)) * r ^ (n - 1) := by
        gcongr; exact one_add_rpow_rpow_le hr_pos (by simp)
    _ = C * r ^ (-(((n : ℝ) - 1) / (p - 1))) := by
        rw [← Real.rpow_natCast r (n - 1), mul_assoc C, mul_assoc C, ← Real.rpow_add hr_pos,
          ← Real.rpow_add hr_pos, Nat.cast_sub hn, Nat.cast_one]
        congr 2; field_simp [hp1_pos.ne']; ring

/-- Strict positivity of `talentiBubbleLqIntegral n p` for `1 < p < n`. -/
theorem talentiBubbleLqIntegral_pos {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    0 < talentiBubbleLqIntegral n p := by
  rw [talentiBubbleLqIntegral_def,
    setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_talentiBubbleLq hp1 hpn)]
  · exact lt_of_lt_of_le (by simp) (measure_mono (s := Ioi (0 : ℝ)) fun r hr ↦
      ⟨(mul_pos (Real.rpow_pos_of_pos (talentiBubbleProfile_pos n p hr.out.le) _)
        (pow_pos hr.out (n - 1))).ne', hr⟩)
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (talentiBubbleProfile_pos n p hr.out.le).le _)
        (pow_nonneg hr.out.le _)

private lemma integral_Ioi_eq_of_hasDerivAt_sub {F g₁ g₂ : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF0 : F 0 = 0) (hF_top : Tendsto F atTop (𝓝 0)) (hg₁ : IntegrableOn g₁ (Ioi 0) volume)
    (hg₂ : IntegrableOn g₂ (Ioi 0) volume)
    (hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (g₁ r - g₂ r) r) :
    ∫ r in Ioi (0 : ℝ), g₁ r = ∫ r in Ioi (0 : ℝ), g₂ r := by
  have hint0 : ∫ r in Ioi (0 : ℝ), (g₁ r - g₂ r) = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (hF_cont 0 self_mem_Ici) hderiv (hg₁.sub hg₂) hF_top,
      hF0, sub_zero]
  rw [integral_sub hg₁ hg₂] at hint0; linarith

/-- Exact proportionality `I_grad = n ((n - p) / (p - 1))^{p - 1} * I_q` obtained by testing the
radial `p`-Laplacian PDE of the Talenti bubble against `v` itself. -/
theorem talentiBubbleGradIntegral_eq {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    talentiBubbleGradIntegral n p =
      (n : ℝ) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) * talentiBubbleLqIntegral n p := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1; have hnp := sub_pos.mpr hpn
  set c : ℝ := (((n : ℝ) - p) / (p - 1)) ^ (p - 1); set C₀ : ℝ := (n : ℝ) * c
  set Φ : ℝ → ℝ := fun r ↦ -c * r ^ n * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p)
  set F : ℝ → ℝ := fun r ↦ Φ r * talentiBubbleProfile n p r
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun r : ℝ ↦ c * r ^ (-(((n : ℝ) - p) / (p - 1)))) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos := zero_lt_one.trans_le hr; have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
      have hbp := one_add_rpow_pos (p := p) hr_pos.le
      rw [show F r = -(c * r ^ n * (1 + r ^ (p / (p - 1))) ^ (1 - (n : ℝ))) by
        dsimp only [F, Φ, talentiBubbleProfile]; rw [mul_assoc, ← Real.rpow_add hbp,
          show -(n : ℝ) * (p - 1) / p + (p - (n : ℝ)) / p = 1 - (n : ℝ) by
            field_simp [hp0.ne']; ring]; ring,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      calc c * r ^ n * (1 + r ^ (p / (p - 1))) ^ (1 - (n : ℝ))
          ≤ c * r ^ n * r ^ (p / (p - 1) * (1 - (n : ℝ))) := by
            gcongr; exact one_add_rpow_rpow_le hr_pos (by linarith)
        _ = c * r ^ (-(((n : ℝ) - p) / (p - 1))) := by
            rw [mul_assoc, ← Real.rpow_natCast r n, ← Real.rpow_add hr_pos]
            congr 2; field_simp [hp1_pos.ne']; ring)
      (by simpa using (tendsto_rpow_neg_atTop (div_pos hnp hp1_pos)).const_mul c)
  rw [talentiBubbleGradIntegral_def, talentiBubbleLqIntegral_def, ← integral_const_mul]
  refine integral_Ioi_eq_of_hasDerivAt_sub
    ((((continuousOn_const.mul (continuous_pow n).continuousOn).mul
      (continuousOn_one_add_rpow_rpow hp1)).mul (continuousOn_one_add_rpow_rpow hp1)))
    (by simp [zero_pow hn.ne']) hF_top (integrableOn_talentiBubbleGrad hp1 hpn)
    ((integrableOn_talentiBubbleLq hp1 hpn).const_mul C₀) fun r hr ↦ ?_
  refine ((hasDerivAt_talentiRadialFlux hp1 hpn hr).mul
    (hasDerivAt_talentiBubbleProfile (n := n) hp1 hr)).congr_deriv ?_
  have hbp := one_add_rpow_pos (p := p) hr.out.le; have hv := talentiBubbleProfile_pos n p hr.out.le
  have ht1 : talentiPotentialProfile n p r * talentiBubbleProfile n p r ^ (p - 1) *
      r ^ (n - 1) * talentiBubbleProfile n p r =
      C₀ * (talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) := by
    rw [talentiBubbleProfile_rpow_q hp1 hpn hr.out.le, talentiPotentialProfile_def]
    have hmul : (1 + r ^ (p / (p - 1))) ^ (-p) *
        (talentiBubbleProfile n p r ^ (p - 1) * talentiBubbleProfile n p r) =
        (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add_one hv.ne', sub_add_cancel, talentiBubbleProfile_def,
        ← Real.rpow_mul hbp.le, div_mul_cancel₀ _ hp0.ne', ← Real.rpow_add hbp]; congr 1; ring
    dsimp only [C₀, c]; linear_combination C₀ * r ^ (n - 1) * hmul
  have ht2 : Φ r * (-(((n : ℝ) - p) / (p - 1)) * r ^ (p / (p - 1) - 1) *
      (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) =
      |deriv (talentiBubbleProfile n p) r| ^ p * r ^ (n - 1) := by
    rw [abs_deriv_talentiBubbleProfile_rpow_p hp1 hpn hr]
    have hc_eq : c * (((n : ℝ) - p) / (p - 1)) = (((n : ℝ) - p) / (p - 1)) ^ p := by
      dsimp only [c]; rw [← Real.rpow_add_one (div_pos hnp hp1_pos).ne', sub_add_cancel]
    have hb_eq : (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p) *
        (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) = (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add hbp]; congr 1; field_simp [hp0.ne']; ring
    dsimp only [Φ]
    calc _ = (c * (((n : ℝ) - p) / (p - 1))) * (r ^ n * r ^ (p / (p - 1) - 1)) *
            ((1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p) *
              (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) := by ring
      _ = _ := by rw [hc_eq, pow_mul_rpow_p'_sub_one hn hp1 hr, hb_eq]; ring
  linarith

/-- Strict positivity of `talentiBubbleGradIntegral n p` for `1 < p < n`. -/
theorem talentiBubbleGradIntegral_pos {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    0 < talentiBubbleGradIntegral n p := by
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (nat_pos_of_one_lt_lt hp1 hpn)
  have := sub_pos.mpr hp1; have := sub_pos.mpr hpn; have := talentiBubbleLqIntegral_pos hp1 hpn
  rw [talentiBubbleGradIntegral_eq hp1 hpn]; positivity

/-- Strict positivity of `talentiConstant n p` for `1 < p < n`. -/
theorem talentiConstant_pos {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    0 < talentiConstant n p := by
  have := sphereArea_pos (nat_pos_of_one_lt_lt hp1 hpn)
  have := talentiBubbleLqIntegral_pos hp1 hpn; have := talentiBubbleGradIntegral_pos hp1 hpn
  rw [talentiConstant_def]; positivity

/-- **Exact critical potential identity for the Talenti bubble**:
`K_Tal(n, p)^p * (ω_n * ∫_0^∞ V_v(r)^{n/p} r^{n-1} dr)^{p/n} = 1` for `1 < p < n`. -/
theorem talentiConstant_rpow_mul_potential_eq_one {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) :
    (talentiConstant n p) ^ p *
      ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioi (0 : ℝ), talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1)) ^
          (p / (n : ℝ)) = 1 := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1; have hnp := sub_pos.mpr hpn
  set ω : ℝ := (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  set C₀ : ℝ := (n : ℝ) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1)
  set I_q : ℝ := talentiBubbleLqIntegral n p
  have hω_pos := sphereArea_pos hn; have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hIq_pos := talentiBubbleLqIntegral_pos hp1 hpn
  have hIg_pos := talentiBubbleGradIntegral_pos hp1 hpn
  have hpot_int : ∫ r in Ioi (0 : ℝ),
      talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1) = C₀ ^ ((n : ℝ) / p) * I_q := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r ↦ C₀ ^ ((n : ℝ) / p) *
        (talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1))) fun r hr ↦ by
      have hbp := one_add_rpow_pos (p := p) hr.out.le; dsimp only
      rw [talentiBubbleProfile_rpow_q hp1 hpn hr.out.le, talentiPotentialProfile_def,
        Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hbp.le _), ← Real.rpow_mul hbp.le,
        show -p * ((n : ℝ) / p) = -(n : ℝ) by field_simp [hp0.ne']]; ring,
      integral_const_mul, ← talentiBubbleLqIntegral_def]
  rw [hpot_int, talentiConstant_def]
  change ((ω * I_q) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
      (ω * talentiBubbleGradIntegral n p) ^ (1 / p)) ^ p *
      (ω * (C₀ ^ ((n : ℝ) / p) * I_q)) ^ (p / (n : ℝ)) = 1
  rw [Real.div_rpow (Real.rpow_nonneg (mul_pos hω_pos hIq_pos).le _)
      (Real.rpow_nonneg (mul_pos hω_pos hIg_pos).le _),
    ← Real.rpow_mul (mul_pos hω_pos hIq_pos).le, ← Real.rpow_mul (mul_pos hω_pos hIg_pos).le,
    one_div_mul_cancel hp0.ne', Real.rpow_one,
    show 1 / ((n : ℝ) * p / ((n : ℝ) - p)) * p = 1 - p / (n : ℝ) by
      field_simp [hn_pos.ne', hp0.ne', hnp.ne'],
    show ω * (C₀ ^ ((n : ℝ) / p) * I_q) = C₀ ^ ((n : ℝ) / p) * (ω * I_q) by ring,
    Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _) (mul_pos hω_pos hIq_pos).le,
    ← Real.rpow_mul hC₀_pos.le,
    show (n : ℝ) / p * (p / (n : ℝ)) = 1 by field_simp [hn_pos.ne', hp0.ne'], Real.rpow_one,
    talentiBubbleGradIntegral_eq hp1 hpn]
  have hcomb : (ω * I_q) ^ (1 - p / (n : ℝ)) * (ω * I_q) ^ (p / (n : ℝ)) = ω * I_q := by
    rw [← Real.rpow_add (mul_pos hω_pos hIq_pos), sub_add_cancel, Real.rpow_one]
  calc _ = C₀ * ((ω * I_q) ^ (1 - p / (n : ℝ)) * (ω * I_q) ^ (p / (n : ℝ))) /
             (ω * (C₀ * I_q)) := by ring
    _ = (C₀ * (ω * I_q)) / (C₀ * (ω * I_q)) := by rw [hcomb]; ring
    _ = 1 := div_self (by positivity)

end TalentiBubble

/-! ### 2. Talenti's Sharp Critical Sobolev Inequality via 1D Monotone Transport -/

section TalentiInequality

private lemma talentiBubble_alpha_integral_eq {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    let α := ((n : ℝ) - 1) * p / ((n : ℝ) - p)
    IntegrableOn (fun r : ℝ ↦ talentiBubbleProfile n p r ^ α * r ^ (n - 1)) (Ioi 0) volume ∧
      ∫ r in Ioi (0 : ℝ), talentiBubbleProfile n p r ^ α * r ^ (n - 1) =
        (α / (n : ℝ)) * ((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * talentiBubbleGradIntegral n p := by
  intro α
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1; have hnp := sub_pos.mpr hpn
  have hvα : ∀ r ≥ 0, talentiBubbleProfile n p r ^ α =
      (1 + r ^ (p / (p - 1))) ^ (1 - (n : ℝ)) := fun r hr ↦ by
    rw [talentiBubbleProfile_def, ← Real.rpow_mul (one_add_rpow_pos hr).le]
    congr 1; dsimp only [α]; field_simp [hp0.ne', hnp.ne']; ring
  have hv_int : IntegrableOn (fun r : ℝ ↦ talentiBubbleProfile n p r ^ α * r ^ (n - 1))
      (Ioi 0) volume :=
    (integrableOn_Ioi_of_continuousOn_Ici_tail (f := fun r : ℝ ↦
        (1 + r ^ (p / (p - 1))) ^ (1 - (n : ℝ)) * r ^ (n - 1))
      ((continuousOn_one_add_rpow_rpow hp1).mul (continuous_pow (n - 1)).continuousOn)
      (C := 1) (s := -(((n : ℝ) - 1) / (p - 1)))
      (by have : 1 < ((n : ℝ) - 1) / (p - 1) := (one_lt_div hp1_pos).mpr (by linarith); linarith)
      fun r hr ↦ by
        have hr_pos := zero_lt_one.trans_le hr; have hbp := one_add_rpow_pos (p := p) hr_pos.le
        rw [Real.norm_of_nonneg (by positivity), one_mul]
        calc (1 + r ^ (p / (p - 1))) ^ (1 - (n : ℝ)) * r ^ (n - 1)
            ≤ r ^ (p / (p - 1) * (1 - (n : ℝ))) * r ^ (n - 1) := by
              gcongr; exact one_add_rpow_rpow_le hr_pos (by linarith)
          _ = r ^ (-(((n : ℝ) - 1) / (p - 1))) := by
              rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr_pos, Nat.cast_sub hn,
                Nat.cast_one]; congr 1; field_simp [hp1_pos.ne']; ring).congr_fun
      (fun r hr ↦ by dsimp only; rw [hvα r hr.out.le]) measurableSet_Ioi
  refine ⟨hv_int, ?_⟩
  set K : ℝ := α * ((p - 1) / ((n : ℝ) - p)) ^ (p - 1)
  set F : ℝ → ℝ := fun r ↦ (1 + r ^ (p / (p - 1))) ^ (1 - (n : ℝ)) * r ^ n
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun r : ℝ ↦ r ^ (-(((n : ℝ) - p) / (p - 1)))) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos := zero_lt_one.trans_le hr; have hbp := one_add_rpow_pos (p := p) hr_pos.le
      rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]
      calc F r ≤ r ^ (p / (p - 1) * (1 - (n : ℝ))) * r ^ n := by
            dsimp only [F]; gcongr; exact one_add_rpow_rpow_le hr_pos (by linarith)
        _ = r ^ (-(((n : ℝ) - p) / (p - 1))) := by
            rw [← Real.rpow_natCast r n, ← Real.rpow_add hr_pos]
            congr 1; field_simp [hp1_pos.ne']; ring)
      (tendsto_rpow_neg_atTop (div_pos hnp hp1_pos))
  have hEq : (n : ℝ) * (∫ r in Ioi (0 : ℝ), talentiBubbleProfile n p r ^ α * r ^ (n - 1)) =
      K * talentiBubbleGradIntegral n p := by
    rw [← integral_const_mul, talentiBubbleGradIntegral_def, ← integral_const_mul]
    refine integral_Ioi_eq_of_hasDerivAt_sub
      ((continuousOn_one_add_rpow_rpow hp1).mul (continuous_pow n).continuousOn)
      (by simp [zero_pow hn.ne']) hF_top (hv_int.const_mul (n : ℝ))
      ((integrableOn_talentiBubbleGrad hp1 hpn).const_mul K) fun r hr ↦ ?_
    refine (((by simpa using (Real.hasDerivAt_rpow_const (p := p / (p - 1))
        (Or.inl hr.out.ne')).const_add 1 :
        HasDerivAt (fun t : ℝ ↦ 1 + t ^ (p / (p - 1)))
          ((p / (p - 1)) * r ^ (p / (p - 1) - 1)) r).rpow_const (p := 1 - (n : ℝ))
      (Or.inl (one_add_rpow_pos hr.out.le).ne')).mul
      (by simpa [Nat.cast_sub hn] using hasDerivAt_pow n r)).congr_deriv ?_
    rw [hvα r hr.out.le, abs_deriv_talentiBubbleProfile_rpow_p hp1 hpn hr,
      show (1 - (n : ℝ)) - 1 = -(n : ℝ) by ring]
    have hcoeff : K * (((n : ℝ) - p) / (p - 1)) ^ p = ((n : ℝ) - 1) * (p / (p - 1)) := by
      have hinv : ((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * (((n : ℝ) - p) / (p - 1)) ^ p =
          ((n : ℝ) - p) / (p - 1) := by
        rw [show (p - 1) / ((n : ℝ) - p) = (((n : ℝ) - p) / (p - 1))⁻¹ by rw [inv_div],
          Real.inv_rpow (div_pos hnp hp1_pos).le, ← Real.rpow_neg (div_pos hnp hp1_pos).le,
          ← Real.rpow_add (div_pos hnp hp1_pos), show -(p - 1) + p = 1 by ring, Real.rpow_one]
      dsimp only [K, α]; rw [mul_assoc, hinv]; field_simp [hnp.ne', hp1_pos.ne']
    calc _ = (n : ℝ) * ((1 + r ^ (p / (p - 1))) ^ (1 - (n : ℝ)) * r ^ (n - 1)) -
            (((n : ℝ) - 1) * (p / (p - 1))) * (r ^ n * r ^ (p / (p - 1) - 1)) *
              (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ)) := by ring
      _ = _ := by rw [← hcoeff, pow_mul_rpow_p'_sub_one hn hp1 hr]; ring
  dsimp only [K] at hEq ⊢
  calc _ = ((n : ℝ) * ∫ r in Ioi (0 : ℝ), talentiBubbleProfile n p r ^ α * r ^ (n - 1)) /
            (n : ℝ) := by field_simp [hn_pos.ne']
    _ = _ := by rw [hEq]; ring

private lemma deriv_nonpos_of_antitoneOn {g : ℝ → ℝ} {a b r : ℝ}
    (hg : AntitoneOn g (Icc a b)) (hr : r ∈ Ioo a b) (hd : DifferentiableAt ℝ g r) :
    deriv g r ≤ 0 := by
  have hs := ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono r (s := Ioi r) fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ slope_def_field g r t
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT hr.2] with t ht
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hg ⟨hr.1.le, hr.2.le⟩ ⟨(hr.1.trans ht.1).le, ht.2.le⟩ ht.1.le))
    (sub_pos.mpr ht.1).le

private lemma integrableOn_deriv_rpow_of_lipschitzOn {n : ℕ} {p R : ℝ} {K : ℝ≥0} {g : ℝ → ℝ}
    (hp0 : 0 < p) (hR : 0 < R) (hg_lip : LipschitzOnWith K g (Icc 0 R)) :
    IntegrableOn (fun r : ℝ ↦ |deriv g r| ^ p * r ^ (n - 1)) (Ioc 0 R) volume := by
  have hac := (hg_lip.mono (by rw [uIcc_of_le hR.le])).absolutelyContinuousOnInterval
  refine (integrableOn_const (C := (K : ℝ) ^ p * R ^ (n - 1)) (by simp)).mono'
    (((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
      (hac.intervalIntegrable_deriv.aestronglyMeasurable.mono_set Subset.rfl)).mul
      (continuous_pow (n - 1)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton R)),
    ae_restrict_of_ae hac.ae_differentiableAt] with r hr hrR hdiff
  have hsub : |deriv g r| ≤ (K : ℝ) := by
    have hd := hdiff (by rw [uIcc_of_le hR.le]; exact ⟨hr.1.le, hr.2⟩)
    have hs := ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).congr
      fun t ↦ slope_def_field g r t).abs
    refine le_of_tendsto hs ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hr.1, lt_of_le_of_ne hr.2 hrR⟩),
      self_mem_nhdsWithin] with t ht hne
    have hd' := hg_lip.dist_le_mul t ⟨ht.1.le, ht.2.le⟩ r ⟨hr.1.le, hr.2⟩
    rw [Real.dist_eq, Real.dist_eq] at hd'
    change |(g t - g r) / (t - r)| ≤ (K : ℝ)
    rwa [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.1.le _))]
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hsub hp0.le)
    (pow_le_pow_left₀ hr.1.le hr.2 _) (pow_nonneg hr.1.le _) (Real.rpow_nonneg K.coe_nonneg _)

private lemma strictMonoOn_integral_of_pos {f : ℝ → ℝ} {s : Set ℝ}
    (hs_conv : Convex ℝ s) (hf_cont : ContinuousOn f s)
    (hf_pos : ∀ x y, x ∈ s → y ∈ s → x < y → ∀ t ∈ Ioo x y, 0 < f t)
    (hf_nn : ∀ t ∈ s, 0 ≤ f t) (a : ℝ) (ha : a ∈ s) :
    StrictMonoOn (fun r : ℝ ↦ ∫ t in a..r, f t) s := fun x hx y hy hxy ↦ by
  have hsub : (∫ t in a..y, f t) - (∫ t in a..x, f t) = ∫ t in x..y, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.mono (hs_conv.ordConnected.uIcc_subset ha hx)).intervalIntegrable
      (hf_cont.mono (hs_conv.ordConnected.uIcc_subset hx hy)).intervalIntegrable]; ring
  have hpos : 0 < ∫ t in x..y, f t := by
    rw [intervalIntegral.integral_of_le hxy.le, setIntegral_pos_iff_support_of_nonneg_ae _
      (((hf_cont.mono (hs_conv.ordConnected.out hx hy)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)]
    · exact lt_of_lt_of_le (by simp [hxy]) (measure_mono fun t (ht : t ∈ Ioo x y) ↦
        ⟨(hf_pos x y hx hy hxy t ht).ne', ⟨ht.1, ht.2.le⟩⟩)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        hf_nn t (hs_conv.ordConnected.out hx hy ⟨ht.1.le, ht.2⟩)
  linarith

private lemma continuousOn_primitive_Icc {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (Icc 0 b) := by
  simpa [uIcc_of_le hb] using intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 0) (b := b) (by rw [uIcc_of_le hb]; exact hf.integrableOn_compact isCompact_Icc)

private lemma talenti_1d_finite_M {n : ℕ} {p R₀ M : ℝ} {K : ℝ≥0} {g : ℝ → ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hR₀ : 0 < R₀) (hM : 0 < M)
    (hg_pos : ∀ r ∈ Ico 0 R₀, 0 < g r) (hg_zero : g R₀ = 0)
    (hg_anti : AntitoneOn g (Icc 0 R₀)) (hg_lip : LipschitzOnWith K g (Icc 0 R₀))
    (hg_norm : ∫ r in Ioc 0 R₀, g r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1) =
      ∫ s in (0 : ℝ)..M, talentiBubbleProfile n p s ^ ((n : ℝ) * p / ((n : ℝ) - p)) *
        s ^ (n - 1)) :
    let α := ((n : ℝ) - 1) * p / ((n : ℝ) - p)
    ∫ s in (0 : ℝ)..M, talentiBubbleProfile n p s ^ α * s ^ (n - 1) ≤
      (α / (n : ℝ)) * ((p - 1) / ((n : ℝ) - p)) ^ (p - 1) *
        talentiBubbleGradIntegral n p ^ ((p - 1) / p) *
        (∫ r in Ioc 0 R₀, |deriv g r| ^ p * r ^ (n - 1)) ^ (1 / p) := by
  intro α
  have hn := nat_pos_of_one_lt_lt hp1 hpn
  have hn2 : 2 ≤ n := by exact_mod_cast (show 1 < n by exact_mod_cast (hp1.trans hpn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1; have hnp := sub_pos.mpr hpn
  set p' : ℝ := p / (p - 1); set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hpp := div_pos hp0 hp1_pos; have hq_pos := div_pos (mul_pos hn_pos hp0) hnp
  have hα_gt1 : 1 < α := by dsimp only [α]; rw [one_lt_div hnp]; nlinarith
  have hα_pos := zero_lt_one.trans hα_gt1
  set v := talentiBubbleProfile n p; set I_g := talentiBubbleGradIntegral n p
  set E_g : ℝ := ∫ r in Ioc 0 R₀, |deriv g r| ^ p * r ^ (n - 1)
  have hIg_pos := talentiBubbleGradIntegral_pos hp1 hpn
  have hEg_int := integrableOn_deriv_rpow_of_lipschitzOn (n := n) hp0 hR₀ hg_lip
  have hEg_nn : 0 ≤ E_g := setIntegral_nonneg measurableSet_Ioc fun r hr ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.1.le _)
  have hg_cont := hg_lip.continuousOn
  have hg_ac_all := (hg_lip.mono (by rw [uIcc_of_le hR₀.le])).absolutelyContinuousOnInterval
  have hg_nn : ∀ r ∈ Icc 0 R₀, 0 ≤ g r := fun r hr ↦
    (eq_or_lt_of_le hr.2).elim (fun h ↦ by simp [h, hg_zero]) fun h ↦ (hg_pos r ⟨hr.1, h⟩).le
  set φ_g : ℝ → ℝ := fun t ↦ g t ^ q * t ^ (n - 1); set φ_v : ℝ → ℝ := fun t ↦ v t ^ q * t ^ (n - 1)
  set F_g : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, φ_g t
  set F_v : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, φ_v t
  have hφv_pos : ∀ s > 0, 0 < φ_v s := fun s hs ↦
    mul_pos (Real.rpow_pos_of_pos (talentiBubbleProfile_pos n p hs.le) _) (pow_pos hs _)
  have hφg_cont : ContinuousOn φ_g (Icc 0 R₀) :=
    (hg_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul (continuous_pow (n - 1)).continuousOn
  have hφv_cont : ContinuousOn φ_v (Ici 0) :=
    ((continuousOn_one_add_rpow_rpow hp1).rpow_const
      fun s hs ↦ Or.inl (talentiBubbleProfile_pos n p hs).ne').mul
      (continuous_pow (n - 1)).continuousOn
  have hFg_strict : StrictMonoOn F_g (Icc 0 R₀) := strictMonoOn_integral_of_pos
    (convex_Icc 0 R₀) hφg_cont (fun _ _ hx hy _ t ht ↦ mul_pos (Real.rpow_pos_of_pos
      (hg_pos t ⟨hx.1.trans ht.1.le, ht.2.trans_le hy.2⟩) _) (pow_pos (hx.1.trans_lt ht.1) _))
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (hg_nn t ht) _) (pow_nonneg ht.1 _)) 0 ⟨le_rfl, hR₀.le⟩
  have hFv_strict : StrictMonoOn F_v (Ici 0) := strictMonoOn_integral_of_pos
    (convex_Ici 0) hφv_cont (fun _ _ hx _ _ t ht ↦ mul_pos (Real.rpow_pos_of_pos
      (talentiBubbleProfile_pos n p (hx.out.trans ht.1.le)) _) (pow_pos (hx.out.trans_lt ht.1) _))
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (talentiBubbleProfile_pos n p ht.out).le _)
      (pow_nonneg ht.out _)) 0 self_mem_Ici
  have hFg_cont := continuousOn_primitive_Icc hR₀.le hφg_cont
  have hFv_cont := continuousOn_primitive_Icc hM.le (hφv_cont.mono Icc_subset_Ici_self)
  have hFg0 : F_g 0 = 0 := by simp [F_g]
  have hFv0 : F_v 0 = 0 := by simp [F_v]
  have hFgR : F_g R₀ = F_v M := by
    dsimp only [F_g, F_v, φ_g, φ_v, v]; rw [intervalIntegral.integral_of_le hR₀.le]; exact hg_norm
  have hT_ex : ∀ r ∈ Icc 0 R₀, ∃ s ∈ Icc 0 M, F_v s = F_g r := fun r hr ↦
    intermediate_value_Icc hM.le hFv_cont ⟨by
      change F_v 0 ≤ F_g r; rw [hFv0, ← hFg0]; exact hFg_strict.monotoneOn ⟨le_rfl, hR₀.le⟩ hr hr.1,
      by change F_g r ≤ F_v M; rw [← hFgR]; exact hFg_strict.monotoneOn hr ⟨hR₀.le, le_rfl⟩ hr.2⟩
  let T : ℝ → ℝ := fun r ↦ if hr : r ∈ Icc 0 R₀ then Classical.choose (hT_ex r hr) else 0
  have hT_mem : ∀ r ∈ Icc 0 R₀, T r ∈ Icc 0 M := fun r hr ↦ by
    simp only [T, hr, ↓reduceDIte]; exact (Classical.choose_spec (hT_ex r hr)).1
  have hT_eq : ∀ r ∈ Icc 0 R₀, F_v (T r) = F_g r := fun r hr ↦ by
    simp only [T, hr, ↓reduceDIte]; exact (Classical.choose_spec (hT_ex r hr)).2
  have hT_strict_Icc : StrictMonoOn T (Icc 0 R₀) := fun x hx y hy hxy ↦ by
    by_contra hle; push Not at hle
    have h1 := hFv_strict.monotoneOn (hT_mem y hy).1 (hT_mem x hx).1 hle
    change F_v (T y) ≤ F_v (T x) at h1; rw [hT_eq y hy, hT_eq x hx] at h1
    exact h1.not_gt (hFg_strict hx hy hxy)
  have hT0 : T 0 = 0 := hFv_strict.injOn (hT_mem 0 ⟨le_rfl, hR₀.le⟩).1 self_mem_Ici
    ((hT_eq 0 ⟨le_rfl, hR₀.le⟩).trans (hFg0.trans hFv0.symm))
  have hTR : T R₀ = M := hFv_strict.injOn (hT_mem R₀ ⟨hR₀.le, le_rfl⟩).1 hM.le
    ((hT_eq R₀ ⟨hR₀.le, le_rfl⟩).trans hFgR)
  have hT_pos : ∀ r ∈ Ioo 0 R₀, 0 < T r := fun r hr ↦
    hT0 ▸ hT_strict_Icc ⟨le_rfl, hR₀.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
  have hT_strict : StrictMonoOn T (Ioo 0 R₀) := hT_strict_Icc.mono Ioo_subset_Icc_self
  have hT_cont_Icc : ContinuousOn T (Icc 0 R₀) := fun r hr ↦
      Metric.tendsto_nhds.mpr fun ε hε ↦ by
    have hlo_nhds : {t ∈ Icc 0 R₀ | T r - ε < T t} ∈ 𝓝[Icc 0 R₀] r := by
      by_cases h0 : T r - ε < 0
      · exact Filter.mem_of_superset self_mem_nhdsWithin
          fun t ht ↦ ⟨ht, h0.trans_le (hT_mem t ht).1⟩
      · push Not at h0
        have hlt : F_v (T r - ε) < F_g r := hT_eq r hr ▸ hFv_strict h0 (hT_mem r hr).1 (by linarith)
        filter_upwards [self_mem_nhdsWithin, hFg_cont r hr (Ioi_mem_nhds hlt)] with t ht hFt
        refine ⟨ht, by_contra fun hle ↦ ?_⟩
        change F_v (T r - ε) < F_g t at hFt; rw [← hT_eq t ht] at hFt
        exact hFt.not_ge (hFv_strict.monotoneOn (hT_mem t ht).1 h0 (not_lt.mp hle))
    have hhi_nhds : {t ∈ Icc 0 R₀ | T t < T r + ε} ∈ 𝓝[Icc 0 R₀] r := by
      have hpos : 0 ≤ T r + ε := by linarith [(hT_mem r hr).1, hε]
      have hlt : F_g r < F_v (T r + ε) := hT_eq r hr ▸ hFv_strict (hT_mem r hr).1 hpos (by linarith)
      filter_upwards [self_mem_nhdsWithin, hFg_cont r hr (Iio_mem_nhds hlt)] with t ht hFt
      refine ⟨ht, by_contra fun hle ↦ ?_⟩
      change F_g t < F_v (T r + ε) at hFt; rw [← hT_eq t ht] at hFt
      exact hFt.not_ge (hFv_strict.monotoneOn hpos (hT_mem t ht).1 (not_lt.mp hle))
    filter_upwards [hlo_nhds, hhi_nhds] with t ⟨_, h1⟩ ⟨_, h2⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hT_cont : ContinuousOn T (Ioo 0 R₀) := hT_cont_Icc.mono Ioo_subset_Icc_self
  set T' : ℝ → ℝ := fun r ↦ φ_g r / φ_v (T r)
  have hT'_cont : ContinuousOn T' (Ioo 0 R₀) :=
    ((hφg_cont.mono Ioo_subset_Icc_self).div (hφv_cont.comp hT_cont fun r hr ↦ (hT_pos r hr).le)
      fun r hr ↦ (hφv_pos (T r) (hT_pos r hr)).ne')
  have hT_deriv : ∀ r ∈ Ioo 0 R₀, HasDerivAt T (T' r) r := fun r hr ↦ by
    have hFg_d : HasDerivAt F_g (φ_g r) r := intervalIntegral.integral_hasDerivAt_right
      ((hφg_cont.mono (by rw [uIcc_of_le hr.1.le]; exact Icc_subset_Icc_right hr.2.le))
        |>.intervalIntegrable)
      ((hφg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hφg_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hFv_d : HasDerivAt F_v (φ_v (T r)) (T r) := intervalIntegral.integral_hasDerivAt_right
      ((hφv_cont.mono (by rw [uIcc_of_le (hT_pos r hr).le]; exact Icc_subset_Ici_self))
        |>.intervalIntegrable)
      ((hφv_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter
        isOpen_Ioi (T r) (hT_pos r hr))
      (hφv_cont.continuousAt (Ici_mem_nhds (hT_pos r hr)))
    have hT_tend : Tendsto T (𝓝[≠] r) (𝓝[≠] (T r)) := tendsto_nhdsWithin_iff.mpr
      ⟨(hT_cont.continuousAt (isOpen_Ioo.mem_nhds hr)).tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr), self_mem_nhdsWithin]
            with t ht hne
           exact (lt_or_gt_of_ne hne).elim (fun h ↦ (hT_strict ht hr h).ne)
             fun h ↦ (hT_strict hr ht h).ne'⟩
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hasDerivAt_iff_tendsto_slope.mp hFg_d).div
      ((hasDerivAt_iff_tendsto_slope.mp hFv_d).comp hT_tend)
        (hφv_pos (T r) (hT_pos r hr)).ne').congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr), self_mem_nhdsWithin] with t ht hne
    have hTne : T t - T r ≠ 0 := sub_ne_zero.mpr ((lt_or_gt_of_ne hne).elim
      (fun h ↦ (hT_strict ht hr h).ne) fun h ↦ (hT_strict hr ht h).ne')
    have hFne : F_g t - F_g r ≠ 0 := sub_ne_zero.mpr ((lt_or_gt_of_ne hne).elim
      (fun h ↦ (hFg_strict ⟨ht.1.le, ht.2.le⟩ ⟨hr.1.le, hr.2.le⟩ h).ne)
      fun h ↦ (hFg_strict ⟨hr.1.le, hr.2.le⟩ ⟨ht.1.le, ht.2.le⟩ h).ne')
    change slope F_g r t / slope F_v (T r) (T t) = slope T r t
    rw [slope_def_field, slope_def_field, slope_def_field, hT_eq t ⟨ht.1.le, ht.2.le⟩,
      hT_eq r ⟨hr.1.le, hr.2.le⟩]; field_simp [sub_ne_zero.mpr hne, hTne, hFne]
  set H : ℝ → ℝ := fun r ↦ r ^ (n - 1) * T r
  set H' : ℝ → ℝ := fun r ↦ ((n - 1 : ℕ) : ℝ) * r ^ (n - 2) * T r + r ^ (n - 1) * T' r
  have hvα_cont : ContinuousOn (fun s : ℝ ↦ v s ^ α * s ^ (n - 1)) (Ici 0) :=
    ((continuousOn_one_add_rpow_rpow hp1).rpow_const
      fun s hs ↦ Or.inl (talentiBubbleProfile_pos n p hs).ne').mul
      (continuous_pow (n - 1)).continuousOn
  set C₁ : ℝ := (α / (n : ℝ)) * ((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * I_g ^ ((p - 1) / p) *
    E_g ^ (1 / p)
  have hIcc_bound : ∀ {a b : ℝ}, 0 < a → a < b → b < R₀ →
      ∫ s in (T a)..(T b), v s ^ α * s ^ (n - 1) ≤
        (1 / (n : ℝ)) * (g b ^ α * b ^ (n - 1) * T b) + C₁ := by
    intro a b ha hab hb
    have hab_sub : Icc a b ⊆ Ioo 0 R₀ := fun r hr ↦ ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩
    have hH_deriv : ∀ r ∈ Icc a b, HasDerivAt H (H' r) r := fun r hr ↦
      (by simpa [Nat.sub_sub] using hasDerivAt_pow (n - 1) r :
        HasDerivAt (fun t : ℝ ↦ t ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) r).mul
        (hT_deriv r (hab_sub hr))
    have hH'_cont : ContinuousOn H' (Icc a b) :=
      (((continuousOn_const.mul (continuous_pow (n - 2)).continuousOn).mul
        (hT_cont.mono hab_sub)).add
        ((continuous_pow (n - 1)).continuousOn.mul (hT'_cont.mono hab_sub)))
    have hamgm : ∀ r ∈ Icc a b,
        v (T r) ^ α * (T r) ^ (n - 1) * T' r ≤ (1 / (n : ℝ)) * (g r ^ α * H' r) := fun r hr ↦ by
      have hrm := hab_sub hr; have hr_pos := hrm.1
      have hgr_pos := hg_pos r ⟨hr_pos.le, hrm.2⟩; have hTr_pos := hT_pos r hrm
      have hvr_pos := talentiBubbleProfile_pos n p hTr_pos.le
      have hT'r_pos : 0 < T' r := div_pos
        (mul_pos (Real.rpow_pos_of_pos hgr_pos _) (pow_pos hr_pos _)) (hφv_pos (T r) hTr_pos)
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := ((n : ℝ) - 1) / (n : ℝ))
        (w₂ := 1 / (n : ℝ)) (p₁ := T r / r) (p₂ := T' r) (div_nonneg (by linarith) hn_pos.le)
        (div_nonneg zero_le_one hn_pos.le) (div_nonneg hTr_pos.le hr_pos.le) hT'r_pos.le
        (by field_simp [hn_pos.ne']; ring)
      have hT'_id : (T r / r) ^ ((n : ℝ) - 1) * T' r = (g r / v (T r)) ^ q := by
        dsimp only [T', φ_g, φ_v, v]
        rw [Real.div_rpow hTr_pos.le hr_pos.le, Real.div_rpow hgr_pos.le hvr_pos.le,
          show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
          Real.rpow_natCast, Real.rpow_natCast]; field_simp [hr_pos.ne', hTr_pos.ne', hvr_pos.ne']
      rw [show (T r / r) ^ (((n : ℝ) - 1) / (n : ℝ)) * T' r ^ (1 / (n : ℝ)) =
          (g r / v (T r)) ^ (q / (n : ℝ)) by
        rw [show ((n : ℝ) - 1) / (n : ℝ) = ((n : ℝ) - 1) * (1 / (n : ℝ)) by ring,
          Real.rpow_mul (div_nonneg hTr_pos.le hr_pos.le),
          ← Real.mul_rpow (Real.rpow_nonneg (div_nonneg hTr_pos.le hr_pos.le) _) hT'r_pos.le,
          hT'_id, ← Real.rpow_mul (div_nonneg hgr_pos.le hvr_pos.le), mul_one_div]] at hgm
      have hmul := mul_le_mul_of_nonneg_left hgm
        (mul_nonneg (Real.rpow_nonneg hgr_pos.le α) (pow_nonneg hr_pos.le (n - 1)))
      have hq_split : α + q / (n : ℝ) = q := by
        dsimp only [α, q]; field_simp [hn_pos.ne', hnp.ne']; ring
      have hT'_eq : g r ^ q * r ^ (n - 1) = v (T r) ^ q * (T r) ^ (n - 1) * T' r := by
        dsimp only [T', φ_g, φ_v, v]; field_simp [(hφv_pos (T r) hTr_pos).ne']
      have hlhs_eq : g r ^ α * r ^ (n - 1) * (g r / v (T r)) ^ (q / (n : ℝ)) =
          v (T r) ^ α * (T r) ^ (n - 1) * T' r := by
        rw [Real.div_rpow hgr_pos.le hvr_pos.le]
        calc _ = (g r ^ α * g r ^ (q / (n : ℝ))) * r ^ (n - 1) / v (T r) ^ (q / (n : ℝ)) := by ring
          _ = (v (T r) ^ q / v (T r) ^ (q / (n : ℝ))) * (T r) ^ (n - 1) * T' r := by
              rw [← Real.rpow_add hgr_pos, hq_split, hT'_eq]; ring
          _ = _ := by rw [← Real.rpow_sub hvr_pos, show q - q / (n : ℝ) = α by linarith]
      have hrhs_eq : g r ^ α * r ^ (n - 1) *
          (((n : ℝ) - 1) / (n : ℝ) * (T r / r) + 1 / (n : ℝ) * T' r) =
          (1 / (n : ℝ)) * (g r ^ α * H' r) := by
        have hr_red : r ^ (n - 1) / r = r ^ (n - 2) := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hr_pos.ne']
        dsimp only [H']; rw [Nat.cast_sub hn, Nat.cast_one]
        linear_combination ((n : ℝ) - 1) / (n : ℝ) * g r ^ α * T r * hr_red
      linarith
    have hT_deriv_ab : ∀ r ∈ uIcc a b, HasDerivAt T (T' r) r := fun r hr ↦
      hT_deriv r (hab_sub (by rwa [uIcc_of_le hab.le] at hr))
    have hT'_cont_ab : ContinuousOn T' (uIcc a b) :=
      hT'_cont.mono (by rw [uIcc_of_le hab.le]; exact hab_sub)
    have hlhs_int : ∫ r in a..b, v (T r) ^ α * (T r) ^ (n - 1) * T' r =
        ∫ s in (T a)..(T b), v s ^ α * s ^ (n - 1) :=
      intervalIntegral.integral_comp_mul_deriv' hT_deriv_ab hT'_cont_ab (hvα_cont.mono (by
        rintro _ ⟨r, hr, rfl⟩; rw [uIcc_of_le hab.le] at hr; exact (hT_pos r (hab_sub hr)).le))
    have hgb_pos := hg_pos b ⟨(ha.trans hab).le, hb⟩
    have hgα_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ g r ^ α) a b :=
      ((convex_Icc (g b) (g a)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (C := ⟨α * g a ^ (α - 1), by have := hg_pos a ⟨ha.le, hab.trans hb⟩; positivity⟩)
        (fun x hx ↦ (Real.hasDerivAt_rpow_const (p := α)
          (Or.inl (hgb_pos.trans_le hx.1).ne')).hasDerivWithinAt) fun x hx ↦ by
          change ‖α * x ^ (α - 1)‖ ≤ α * g a ^ (α - 1)
          rw [Real.norm_of_nonneg (by have := hgb_pos.trans_le hx.1; positivity)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hgb_pos.trans_le hx.1).le hx.2 (by linarith)) hα_pos.le)
        |>.comp_absolutelyContinuousOnInterval (fun r hr ↦ by
          rw [uIcc_of_le hab.le] at hr
          exact ⟨hg_anti ⟨(ha.trans_le hr.1).le, hr.2.trans hb.le⟩ ⟨(ha.trans hab).le, hb.le⟩ hr.2,
            hg_anti ⟨ha.le, (hab.trans hb).le⟩ ⟨(ha.trans_le hr.1).le, hr.2.trans hb.le⟩ hr.1⟩)
        ((hg_lip.mono (by rw [uIcc_of_le hab.le]; exact Icc_subset_Icc ha.le hb.le))
          |>.absolutelyContinuousOnInterval)
    have hH_ac : AbsolutelyContinuousOnInterval H a b := by
      obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hH'_cont
      exact (show LipschitzOnWith ⟨max M₁ 0, le_max_right _ _⟩ H (uIcc a b) by
        rw [uIcc_of_le hab.le]
        exact (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun r hr ↦ (hH_deriv r hr).hasDerivWithinAt) fun r hr ↦
            by exact_mod_cast (hM₁ r hr).trans (le_max_left M₁ 0)).absolutelyContinuousOnInterval
    have hrhs_ibp : ∫ r in a..b, g r ^ α * H' r ≤
        g b ^ α * b ^ (n - 1) * T b +
          α * ∫ r in Ioc a b, g r ^ (α - 1) * |deriv g r| * (r ^ (n - 1) * T r) := by
      rw [← intervalIntegral.integral_congr (f := fun r ↦ g r ^ α * deriv H r) (fun r hr ↦ by
          dsimp only; rw [uIcc_of_le hab.le] at hr; rw [(hH_deriv r hr).deriv]),
        hgα_ac.integral_mul_deriv_eq_deriv_mul hH_ac,
        intervalIntegral.integral_congr_ae (g := fun r ↦ -(α * g r ^ (α - 1) * |deriv g r| * H r))
          (hg_ac_all.ae_differentiableAt.mono fun r hdiff hr ↦ by
            rw [uIoc_of_le hab.le] at hr
            have hd := hdiff (by
              rw [uIcc_of_le hR₀.le]; exact ⟨ha.le.trans hr.1.le, hr.2.trans hb.le⟩)
            rw [(((hd.hasDerivAt).rpow_const (Or.inl (hg_pos r ⟨ha.le.trans hr.1.le,
              hr.2.trans_lt hb⟩).ne')).congr_deriv (by ring) :
                HasDerivAt (fun t : ℝ ↦ g t ^ α) (α * g r ^ (α - 1) * deriv g r) r).deriv,
              abs_of_nonpos
                (deriv_nonpos_of_antitoneOn hg_anti ⟨ha.trans hr.1, hr.2.trans_lt hb⟩ hd)]
            ring),
        intervalIntegral.integral_neg, sub_neg_eq_add, intervalIntegral.integral_of_le hab.le,
        show ∫ r in Ioc a b, α * g r ^ (α - 1) * |deriv g r| * H r =
            α * ∫ r in Ioc a b, g r ^ (α - 1) * |deriv g r| * (r ^ (n - 1) * T r) from by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by dsimp only [H]; ring]
      have := mul_nonneg (Real.rpow_nonneg (hg_pos a ⟨ha.le, hab.trans hb⟩).le α)
        (mul_nonneg (pow_nonneg ha.le (n - 1)) (hT_pos a ⟨ha, hab.trans hb⟩).le)
      dsimp only [H] at this ⊢; linarith
    have hholder : ∫ r in Ioc a b, g r ^ (α - 1) * |deriv g r| * (r ^ (n - 1) * T r) ≤
        E_g ^ (1 / p) * (((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * I_g ^ ((p - 1) / p)) := by
      have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp1, by
        dsimp only [p']; field_simp [hp0.ne', hp1_pos.ne']; ring⟩
      set A : ℝ → ℝ := fun r ↦ |deriv g r| * r ^ (((n - 1 : ℕ) : ℝ) / p)
      set B : ℝ → ℝ := fun r ↦ g r ^ (α - 1) * T r * r ^ (((n - 1 : ℕ) : ℝ) / p')
      have hA_pow : EqOn (fun r : ℝ ↦ A r ^ p) (fun r : ℝ ↦ |deriv g r| ^ p * r ^ (n - 1))
          (Ioc a b) := fun r hr ↦ by
        dsimp only [A]; rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (ha.trans hr.1).le _),
          ← Real.rpow_mul (ha.trans hr.1).le, div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
      have hB_pow : EqOn (fun r : ℝ ↦ B r ^ p') (fun r : ℝ ↦ φ_g r * T r ^ p') (Ioc a b) := by
        intro r hr; have hr_pos := ha.trans hr.1
        have hgr_pos := hg_pos r ⟨hr_pos.le, hr.2.trans_lt hb⟩
        have hTr_pos := hT_pos r (hab_sub ⟨hr.1.le, hr.2⟩); dsimp only [B, φ_g]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hgr_pos.le _) hTr_pos.le, ← Real.rpow_mul hgr_pos.le,
          ← Real.rpow_mul hr_pos.le,
          show (α - 1) * p' = q by dsimp only [α, p', q]; field_simp [hp1_pos.ne', hnp.ne']; ring,
          div_mul_cancel₀ _ hpp.ne', Real.rpow_natCast]; ring
      have hA_mem : MemLp A (ENNReal.ofReal p) (volume.restrict (Ioc a b)) := by
        have hAm : AEStronglyMeasurable A (volume.restrict (Ioc a b)) :=
          (continuous_abs.comp_aestronglyMeasurable
            (hg_ac_all.intervalIntegrable_deriv.1.aestronglyMeasurable.mono_set
              (Ioc_subset_Ioc ha.le hb.le))).mul
            ((continuousOn_id.rpow_const fun r (hr : r ∈ Ioc a b) ↦
              Or.inl (ha.trans hr.1).ne').aestronglyMeasurable measurableSet_Ioc)
        rw [← integrable_norm_rpow_iff hAm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0.le]
        exact (hEg_int.mono_set (Ioc_subset_Ioc ha.le hb.le)).congr_fun (fun r hr ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg (ha.trans hr.1).le _))]; exact (hA_pow hr).symm) measurableSet_Ioc
      have hB_mem : MemLp B (ENNReal.ofReal p') (volume.restrict (Ioc a b)) := by
        have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
        have hBc : ContinuousOn B (Icc a b) :=
          (((hg_cont.mono (Icc_subset_Icc ha.le hb.le)).rpow_const fun r hr ↦
            Or.inl (hg_pos r ⟨ha.le.trans hr.1, hr.2.trans_lt hb⟩).ne').mul
            (hT_cont.mono hab_sub)).mul
            (continuousOn_id.rpow_const fun r hr ↦ Or.inl (ha.trans_le hr.1).ne')
        obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
        exact MemLp.of_bound
          ((hBc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M₁
          ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hM₁ r ⟨hr.1.le, hr.2⟩)
      have hhol := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hp_conj
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
          mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (ha.trans hr.1).le _))
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
          have := (hg_pos r ⟨(ha.trans hr.1).le, hr.2.trans_lt hb⟩).le
          have := (hT_pos r (hab_sub ⟨hr.1.le, hr.2⟩)).le; have := (ha.trans hr.1).le
          dsimp only [B]; positivity) hA_mem hB_mem
      have hA_le : ∫ r in Ioc a b, A r ^ p ≤ E_g := by
        rw [setIntegral_congr_fun measurableSet_Ioc hA_pow]
        exact setIntegral_mono_set hEg_int ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.1.le _))
          (Eventually.of_forall (Ioc_subset_Ioc ha.le hb.le))
      have hB_le : ∫ r in Ioc a b, B r ^ p' ≤ ((p - 1) / ((n : ℝ) - p)) ^ p * I_g := by
        have hJ2_pt : EqOn (fun s : ℝ ↦ φ_v s * s ^ p')
            (fun s : ℝ ↦ ((p - 1) / ((n : ℝ) - p)) ^ p *
              (|deriv (talentiBubbleProfile n p) s| ^ p * s ^ (n - 1))) (Ioi 0) := fun s hs ↦ by
          dsimp only [φ_v, v]
          rw [talentiBubbleProfile_rpow_q hp1 hpn hs.out.le,
            abs_deriv_talentiBubbleProfile_rpow_p hp1 hpn hs]
          have hcan : ((p - 1) / ((n : ℝ) - p)) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p = 1 := by
            rw [← Real.mul_rpow (div_pos hp1_pos hnp).le (div_pos hnp hp1_pos).le,
              show (p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / (p - 1)) = 1 by
                field_simp [hp1_pos.ne', hnp.ne'], Real.one_rpow]
          linear_combination -(s ^ p' * (1 + s ^ p') ^ (-(n : ℝ)) * s ^ (n - 1)) * hcan
        have hch : ∫ r in a..b, φ_g r * T r ^ p' = ∫ s in (T a)..(T b), φ_v s * s ^ p' := by
          rw [intervalIntegral.integral_congr (g := fun r ↦ (φ_v (T r) * T r ^ p') * T' r)
            fun r hr ↦ by rw [uIcc_of_le hab.le] at hr; dsimp only [T']
                          field_simp [(hφv_pos (T r) (hT_pos r (hab_sub hr))).ne']]
          exact intervalIntegral.integral_comp_mul_deriv' (g := fun s ↦ φ_v s * s ^ p')
            hT_deriv_ab hT'_cont_ab ((hφv_cont.mul (continuousOn_id.rpow_const fun _ _ ↦
              Or.inr hpp.le)).mono (by rintro _ ⟨r, hr, rfl⟩; rw [uIcc_of_le hab.le] at hr
                                       exact (hT_pos r (hab_sub hr)).le))
        rw [setIntegral_congr_fun measurableSet_Ioc hB_pow,
          ← intervalIntegral.integral_of_le hab.le, hch,
          intervalIntegral.integral_of_le (hT_strict ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab).le,
          ← show ∫ s in Ioi (0 : ℝ), φ_v s * s ^ p' = ((p - 1) / ((n : ℝ) - p)) ^ p * I_g from by
            rw [setIntegral_congr_fun measurableSet_Ioi hJ2_pt, integral_const_mul,
              ← talentiBubbleGradIntegral_def]]
        exact setIntegral_mono_set
          (IntegrableOn.congr_fun ((integrableOn_talentiBubbleGrad hp1 hpn).const_mul _)
            hJ2_pt.symm measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
            mul_nonneg (hφv_pos s hs).le (Real.rpow_nonneg hs.out.le _))
          (Eventually.of_forall fun _ hx ↦ (hT_pos a ⟨ha, hab.trans hb⟩).trans hx.1)
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun r ↦ A r * B r) fun r hr ↦ by
          have hsp : r ^ (((n - 1 : ℕ) : ℝ) / p) * r ^ (((n - 1 : ℕ) : ℝ) / p') = r ^ (n - 1) := by
            rw [← Real.rpow_add (ha.trans hr.1), div_eq_mul_inv, div_eq_mul_inv, ← mul_add,
              hp_conj.inv_add_inv_eq_one, mul_one, Real.rpow_natCast]
          dsimp only [A, B]; linear_combination (g r ^ (α - 1) * |deriv g r| * T r) * hsp.symm,
        ← show (((p - 1) / ((n : ℝ) - p)) ^ p * I_g) ^ (1 / p') =
            ((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * I_g ^ ((p - 1) / p) from by
          rw [Real.mul_rpow (Real.rpow_nonneg (div_pos hp1_pos hnp).le _) hIg_pos.le,
            ← Real.rpow_mul (div_pos hp1_pos hnp).le,
            show p * (1 / p') = p - 1 by dsimp only [p']; field_simp [hp0.ne', hp1_pos.ne'],
            show 1 / p' = (p - 1) / p by dsimp only [p']; rw [one_div_div]]]
      have hB_nn : 0 ≤ ∫ r in Ioc a b, B r ^ p' :=
        setIntegral_nonneg measurableSet_Ioc fun r hr ↦ by
          have := (hg_pos r ⟨(ha.trans hr.1).le, hr.2.trans_lt hb⟩).le
          have := (hT_pos r (hab_sub ⟨hr.1.le, hr.2⟩)).le; have := (ha.trans hr.1).le
          dsimp only [B]; positivity
      exact hhol.trans (mul_le_mul
        (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
          Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (ha.trans hr.1).le _)) _)
          hA_le (one_div_nonneg.mpr hp0.le))
        (Real.rpow_le_rpow hB_nn hB_le (one_div_nonneg.mpr hpp.le))
        (Real.rpow_nonneg hB_nn _) (Real.rpow_nonneg hEg_nn _))
    have hint_mono : ∫ r in a..b, v (T r) ^ α * (T r) ^ (n - 1) * T' r ≤
        (1 / (n : ℝ)) * ∫ r in a..b, g r ^ α * H' r := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab.le
        (((hvα_cont.comp (hT_cont.mono hab_sub) fun r hr ↦ (hT_pos r (hab_sub hr)).le).mul
          (hT'_cont.mono hab_sub)).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
        ((continuousOn_const.mul (((hg_cont.mono
          (Icc_subset_Icc ha.le hb.le)).rpow_const fun r hr ↦
          Or.inl (hg_pos r ⟨ha.le.trans hr.1, hr.2.trans_lt hb⟩).ne').mul hH'_cont)).mono
          (by rw [uIcc_of_le hab.le])).intervalIntegrable hamgm
    rw [← hlhs_int]
    calc _ ≤ (1 / (n : ℝ)) * ∫ r in a..b, g r ^ α * H' r := hint_mono
      _ ≤ (1 / (n : ℝ)) * (g b ^ α * b ^ (n - 1) * T b +
            α * (E_g ^ (1 / p) * (((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * I_g ^ ((p - 1) / p)))) :=
          mul_le_mul_of_nonneg_left
            (hrhs_ibp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hholder hα_pos.le)))
            (by positivity)
      _ = _ := by dsimp only [C₁]; ring
  have hnhds0 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 R₀] 0 := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hR₀) fun _ h ↦ ⟨h.1.le, h.2.le⟩))
  have hnhdsR : 𝓝[<] R₀ ≤ 𝓝[Icc 0 R₀] R₀ := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀) fun _ h ↦ ⟨h.1.le, h.2.le⟩))
  have hT_lim0 : Tendsto T (𝓝[>] 0) (𝓝[Icc 0 M] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [hT0] using (hT_cont_Icc 0 ⟨le_rfl, hR₀.le⟩).tendsto.mono_left hnhds0,
      Filter.mem_of_superset (Ioo_mem_nhdsGT hR₀) fun a ha ↦ hT_mem a ⟨ha.1.le, ha.2.le⟩⟩
  have hT_limR : Tendsto T (𝓝[<] R₀) (𝓝[Icc 0 M] M) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [hTR] using (hT_cont_Icc R₀ ⟨hR₀.le, le_rfl⟩).tendsto.mono_left hnhdsR,
      Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀) fun b hb ↦ hT_mem b ⟨hb.1.le, hb.2.le⟩⟩
  have hbdry_lim : Tendsto (fun b : ℝ ↦ g b ^ α * b ^ (n - 1) * T b) (𝓝[<] R₀) (𝓝 0) := by
    have hg_limR : Tendsto g (𝓝[<] R₀) (𝓝 0) := by
      simpa only [hg_zero] using (hg_cont R₀ ⟨hR₀.le, le_rfl⟩).tendsto.mono_left hnhdsR
    have h1 : Tendsto (fun b : ℝ ↦ g b ^ α) (𝓝[<] R₀) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hα_pos.ne'] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le).tendsto 0).comp hg_limR
    simpa using (h1.mul (((continuous_pow (n - 1)).tendsto R₀).mono_left nhdsWithin_le_nhds)).mul
      (hT_limR.mono_right nhdsWithin_le_nhds)
  have hprim_cont := continuousOn_primitive_Icc hM.le (hvα_cont.mono Icc_subset_Ici_self)
  have hIoc_bound : ∀ b ∈ Ioo 0 R₀,
      ∫ s in (0 : ℝ)..(T b), v s ^ α * s ^ (n - 1) ≤
        (1 / (n : ℝ)) * (g b ^ α * b ^ (n - 1) * T b) + C₁ := fun b hb ↦ by
    refine le_of_tendsto ((show Tendsto (fun a : ℝ ↦
        (∫ s in (0 : ℝ)..(T b), v s ^ α * s ^ (n - 1)) -
          ∫ s in (0 : ℝ)..(T a), v s ^ α * s ^ (n - 1))
        (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..(T b), v s ^ α * s ^ (n - 1))) by
      simpa using tendsto_const_nhds.sub
        ((hprim_cont 0 ⟨le_rfl, hM.le⟩).tendsto.comp hT_lim0)).congr'
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hb.1) fun a ha ↦ ?_))
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hb.1) fun a ha ↦ hIcc_bound ha.1 ha.2 hb.2)
    have hTa := hT_mem a ⟨ha.1.le, (ha.2.trans hb.2).le⟩
    change (∫ s in (0 : ℝ)..(T b), v s ^ α * s ^ (n - 1)) -
        ∫ s in (0 : ℝ)..(T a), v s ^ α * s ^ (n - 1) = ∫ s in (T a)..(T b), v s ^ α * s ^ (n - 1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hvα_cont.mono (by rw [uIcc_of_le hTa.1]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hvα_cont.mono (by
        rw [uIcc_of_le (hT_strict ⟨ha.1, ha.2.trans hb.2⟩ hb ha.2).le]
        exact fun _ hx ↦ hTa.1.trans hx.1)).intervalIntegrable)]; ring
  exact le_of_tendsto_of_tendsto ((hprim_cont M ⟨hM.le, le_rfl⟩).tendsto.comp hT_limR)
    (by simpa using (hbdry_lim.const_mul (1 / (n : ℝ))).add_const C₁)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀) hIoc_bound)

private lemma talenti_1d_lipschitz {n : ℕ} {p R : ℝ} {K : ℝ≥0} {g : ℝ → ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hR : 0 < R)
    (hg_nn : ∀ r, 0 ≤ g r) (hg_anti : Antitone g) (hg_lip : LipschitzOnWith K g (Ici 0))
    (hg_zero : ∀ r, R ≤ r → g r = 0) :
    (∫ r in Ioc 0 R, g r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) ^
        (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤
      (talentiBubbleLqIntegral n p ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
          talentiBubbleGradIntegral n p ^ (1 / p)) *
        (∫ r in Ioc 0 R, |deriv g r| ^ p * r ^ (n - 1)) ^ (1 / p) := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1; have hnp := sub_pos.mpr hpn
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p); set α : ℝ := ((n : ℝ) - 1) * p / ((n : ℝ) - p)
  have hq_pos := div_pos (mul_pos hn_pos hp0) hnp
  have hα_pos : 0 < α := div_pos (mul_pos (by linarith) hp0) hnp
  set J : ℝ := ∫ r in Ioc 0 R, g r ^ q * r ^ (n - 1)
  set E : ℝ := ∫ r in Ioc 0 R, |deriv g r| ^ p * r ^ (n - 1)
  set I_q := talentiBubbleLqIntegral n p; set I_g := talentiBubbleGradIntegral n p
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioc fun r hr ↦
    mul_nonneg (Real.rpow_nonneg (hg_nn r) _) (pow_nonneg hr.1.le _)
  have hE_nn : 0 ≤ E := setIntegral_nonneg measurableSet_Ioc fun r hr ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.1.le _)
  have hIq_pos := talentiBubbleLqIntegral_pos hp1 hpn
  have hIg_pos := talentiBubbleGradIntegral_pos hp1 hpn
  rcases eq_or_lt_of_le hJ_nn with hJ0 | hJ_pos
  · rw [← hJ0, Real.zero_rpow (one_div_pos.mpr hq_pos).ne']; positivity
  have hg_cont : ContinuousOn g (Icc 0 R) := hg_lip.continuousOn.mono Icc_subset_Ici_self
  set Z : Set ℝ := Icc 0 R ∩ g ⁻¹' {0}; set R₀ : ℝ := sInf Z
  have hZ_bdd : BddBelow Z := ⟨0, fun _ hr ↦ hr.1.1⟩
  have hR₀_mem : R₀ ∈ Z := (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨R, ⟨hR.le, le_rfl⟩, hg_zero R le_rfl⟩ hZ_bdd
  have hR₀_le : R₀ ≤ R := hR₀_mem.1.2
  have hR₀_pos : 0 < R₀ := lt_of_le_of_ne hR₀_mem.1.1 fun h ↦ by
    have hg0 : g 0 = 0 := by simpa [← h] using hR₀_mem.2
    linarith [show J = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
      rw [le_antisymm ((hg_anti hr.1.le).trans_eq hg0) (hg_nn r), Real.zero_rpow hq_pos.ne',
        zero_mul]]
  have hg_pos : ∀ r ∈ Ico 0 R₀, 0 < g r := fun r hr ↦ lt_of_le_of_ne (hg_nn r) fun h0 ↦
    (csInf_le hZ_bdd ⟨⟨hr.1, hr.2.le.trans hR₀_le⟩, h0.symm⟩).not_gt hr.2
  have hJ_R₀ : ∫ r in Ioc 0 R₀, g r ^ q * r ^ (n - 1) = J := by
    have hint : IntegrableOn (fun r : ℝ ↦ g r ^ q * r ^ (n - 1)) (Ioc 0 R) volume :=
      (((hg_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
        (continuous_pow (n - 1)).continuousOn).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    dsimp only [J]; rw [(Ioc_union_Ioc_eq_Ioc hR₀_pos.le hR₀_le).symm,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right hR₀_le))
        (hint.mono_set (Ioc_subset_Ioc_left hR₀_pos.le)),
      setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioc R₀ R) ↦ by
        rw [le_antisymm ((hg_anti hr.1.le).trans_eq hR₀_mem.2) (hg_nn r),
          Real.zero_rpow hq_pos.ne', zero_mul], add_zero]
  set C₀ : ℝ := (α / (n : ℝ)) * ((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * I_g ^ ((p - 1) / p)
  set F_v : ℝ → ℝ := fun M ↦ ∫ s in (0 : ℝ)..M, talentiBubbleProfile n p s ^ q * s ^ (n - 1)
  have hM_bound : ∀ M > 0, ∫ s in (0 : ℝ)..M, talentiBubbleProfile n p s ^ α * s ^ (n - 1) ≤
      C₀ * ((F_v M / J) ^ (1 / q) * E ^ (1 / p)) := fun M hM ↦ by
    have hFvM_pos : 0 < F_v M := by
      dsimp only [F_v]; rw [intervalIntegral.integral_of_le hM.le,
        setIntegral_pos_iff_support_of_nonneg_ae _
          ((integrableOn_talentiBubbleLq hp1 hpn).mono_set Ioc_subset_Ioi_self)]
      · exact lt_of_lt_of_le (by simp [hM]) (measure_mono (s := Ioo 0 M) fun s hs ↦
          ⟨(mul_pos (Real.rpow_pos_of_pos (talentiBubbleProfile_pos n p hs.1.le) _)
            (pow_pos hs.1 _)).ne', ⟨hs.1, hs.2.le⟩⟩)
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (talentiBubbleProfile_pos n p hs.1.le).le _)
            (pow_nonneg hs.1.le _)
    set c : ℝ := (F_v M / J) ^ (1 / q)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hFvM_pos hJ_pos) _
    set gs : ℝ → ℝ := fun r ↦ c * g r
    have hgs_lip : LipschitzOnWith (Real.toNNReal c * K) gs (Icc 0 R₀) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        have hd := hg_lip.dist_le_mul x hx.1 y hy.1
        simp only [gs, Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal c hc_pos.le] at hd ⊢
        rw [← mul_sub, abs_mul, abs_of_pos hc_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left hd hc_pos.le
    have hgs_norm : ∫ r in Ioc 0 R₀, gs r ^ q * r ^ (n - 1) = F_v M := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun r ↦ c ^ q * (g r ^ q * r ^ (n - 1)))
          fun r _ ↦ by dsimp only [gs]; rw [Real.mul_rpow hc_pos.le (hg_nn r), mul_assoc],
        integral_const_mul, hJ_R₀]
      dsimp only [c]; rw [← Real.rpow_mul (div_pos hFvM_pos hJ_pos).le,
        one_div_mul_cancel hq_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hJ_pos.ne']
    have hstep := talenti_1d_finite_M hp1 hpn hR₀_pos hM (fun r hr ↦ mul_pos hc_pos (hg_pos r hr))
      (by simp [show g R₀ = 0 from hR₀_mem.2])
      (fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (hg_anti hxy) hc_pos.le) hgs_lip hgs_norm
    have hle : ∫ r in Ioc 0 R₀, |deriv gs r| ^ p * r ^ (n - 1) ≤ c ^ p * E := by
      rw [setIntegral_congr_fun measurableSet_Ioc
          (g := fun r ↦ c ^ p * (|deriv g r| ^ p * r ^ (n - 1))) fun r _ ↦ by
            rw [show deriv gs r = c * deriv g r from deriv_const_mul_field c, abs_mul,
              abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _), mul_assoc],
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
        (integrableOn_deriv_rpow_of_lipschitzOn (n := n) hp0 hR (hg_lip.mono Icc_subset_Ici_self))
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.1.le _))
        (Eventually.of_forall (Ioc_subset_Ioc_right hR₀_le))) (Real.rpow_nonneg hc_pos.le _)
    have hpow := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.1.le _)) hle
      (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) hE_nn, ← Real.rpow_mul hc_pos.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
    exact hstep.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  obtain ⟨hvα_int, hvα_eq⟩ := talentiBubble_alpha_integral_eq hp1 hpn
  have hlim := le_of_tendsto_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi 0 hvα_int tendsto_id)
    ((((continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hq_pos).le).tendsto _).comp
      ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_talentiBubbleLq hp1 hpn)
        tendsto_id).div_const J)).mul_const (E ^ (1 / p)) |>.const_mul C₀)
    (Filter.mem_of_superset (eventually_gt_atTop 0) hM_bound)
  rw [hvα_eq] at hlim
  have hcan : I_g ^ (1 / p) ≤ (I_q / J) ^ (1 / q) * E ^ (1 / p) := le_of_mul_le_mul_left (by
    calc C₀ * I_g ^ (1 / p) = (α / (n : ℝ)) * ((p - 1) / ((n : ℝ) - p)) ^ (p - 1) * I_g := by
          dsimp only [C₀]; rw [mul_assoc, ← Real.rpow_add hIg_pos,
            show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
      _ ≤ _ := hlim) (by dsimp only [C₀]; positivity)
  rw [Real.div_rpow hIq_pos.le hJ_pos.le, div_mul_eq_mul_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hJ_pos _)] at hcan
  have hIgp_pos : 0 < I_g ^ (1 / p) := Real.rpow_pos_of_pos hIg_pos _
  calc J ^ (1 / q) = (I_g ^ (1 / p) * J ^ (1 / q)) / I_g ^ (1 / p) := by field_simp [hIgp_pos.ne']
    _ ≤ (I_q ^ (1 / q) * E ^ (1 / p)) / I_g ^ (1 / p) := by gcongr
    _ = _ := by ring

private lemma memLp_radial_of_continuousOn {n : ℕ} {R : ℝ} (q : ℝ≥0∞) {g : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc 0 R)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) q (volume.restrict (ball 0 R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  exact MemLp.of_bound ((hgc.comp continuous_norm.continuousOn fun x hx ↦
    ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩).aestronglyMeasurable measurableSet_ball) M
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
      hM ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩)

private lemma eLpNorm_radial_of_continuousOn {n : ℕ} {q R : ℝ} (hn : 0 < n) (hq : 0 < q)
    {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc 0 R)) (hgnn : ∀ r ∈ Icc 0 R, 0 ≤ g r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖) :
    eLpNorm f (ENNReal.ofReal q) (volume.restrict (ball 0 R)) =
      ENNReal.ofReal (((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioc 0 R, g r ^ q * r ^ (n - 1)) ^ (1 / q)) := by
  rw [eLpNorm_congr_ae hf, (memLp_radial_of_continuousOn (ENNReal.ofReal q) hgc)
      |>.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ← one_div]
  congr 2
  rw [setIntegral_congr_fun measurableSet_ball (g := fun x ↦ g ‖x‖ ^ q) fun x hx ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hgnn ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩)],
    setIntegral_fun_norm_ball hn R (fun r ↦ g r ^ q)]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _

private lemma eLpNorm_gradient_eq_of_radial_lipschitz {n : ℕ} {p R : ℝ}
    (hn : 0 < n) (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hR : 0 < R)
    {B : Opens (EuclideanSpace ℝ (Fin n))} (hB : (B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg_lip : LipschitzOnWith K g (Icc 0 R)) (hg_zero : g R = 0)
    (w : W1p volume B (ENNReal.ofReal p))
    (hw_val : W1p.value w =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖) :
    eLpNorm (W1p.gradient w) (ENNReal.ofReal p)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) =
      ENNReal.ofReal (((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ r in Ioc 0 R, |deriv g r| ^ p * r ^ (n - 1)) ^ (1 / p)) := by
  have hB_eq : B = ⟨ball 0 R, isOpen_ball⟩ := Opens.ext hB; subst hB_eq
  have hg_deriv_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasDerivAt g (deriv g r) r := by
    have hac := (hg_lip.mono (by rw [uIcc_of_le hR.le])).absolutelyContinuousOnInterval
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hac.ae_differentiableAt]
      with r hr hdiff
    exact (hdiff (by rw [uIcc_of_le hR.le]; exact ⟨hr.1.le, hr.2.le⟩)).hasDerivAt
  let wRad := PDE.radialW1p0OfLipschitz hn hR (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    hg_lip hg_zero hg_deriv_ae
  have hw_eq : w = (wRad : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
      (ENNReal.ofReal p)) :=
    W1p.ext_value (Lp.ext (hw_val.trans
      (PDE.value_radialW1p0OfLipschitz_ae hn hR ENNReal.ofReal_ne_top hg_lip hg_zero
        hg_deriv_ae).symm))
  have hE := PDE.integral_norm_gradient_rpow_radialW1p0OfLipschitz (p := ENNReal.ofReal p)
    hn hR ENNReal.ofReal_ne_top hg_lip hg_zero hg_deriv_ae
  rw [ENNReal.toReal_ofReal hp0.le] at hE
  rw [hw_eq, (Lp.memLp _).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, ← one_div]
  exact congrArg (fun x ↦ ENNReal.ofReal (x ^ (1 / p))) hE

private lemma eLpNorm_restrict_congr_set {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s t : Set α} (h : s = t) (f : α → E) (p : ℝ≥0∞) :
    eLpNorm f p (μ.restrict s) = eLpNorm f p (μ.restrict t) := by subst h; rfl

private lemma eLpNorm_value_le_talentiConstant_mul_ofTestFunction {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓓(Ω, ℝ)) :
    eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) φ))
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
      ENNReal.ofReal (talentiConstant n p) *
        eLpNorm (W1p.gradient (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) φ))
          (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp0 := zero_lt_one.trans hp1
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hq_pos := div_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hpn)
  rcases eq_empty_or_nonempty (Ω : Set (EuclideanSpace ℝ (Fin n))) with hΩ_empty | hΩ_ne
  · simp [hΩ_empty]
  have hp1_e : (1 : ℝ≥0∞) < ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hR_pos := symmetrizedRadius_pos volume (Ω.isOpen.measure_pos volume hΩ_ne)
    hΩ.measure_lt_top.ne
  have hball_eq := symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ.measure_lt_top.ne
  obtain ⟨K, g, hg_nn, hg_anti, hg_lip, hg_zero, huS_val⟩ :=
    W1p0.exists_lipschitz_radial_profile_ofTestFunction (μ := volume) hΩ hp1_e hp_top φ
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ,
      symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))) = R := ⟨_, rfl⟩
  rw [hR_def] at hR_pos hball_eq hg_zero
  obtain ⟨uS, huS_q, huS_ps, huS_ae⟩ :
      ∃ uS : W1p volume (symmetrizedBallOpens volume Ω) (ENNReal.ofReal p),
        eLpNorm (W1p.value uS) (ENNReal.ofReal q)
          (volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))) =
        eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) φ))
          (ENNReal.ofReal q) (volume.restrict Ω) ∧
        eLpNorm (W1p.gradient uS) (ENNReal.ofReal p)
          (volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))) ≤
        eLpNorm (W1p.gradient (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) φ))
          (ENNReal.ofReal p) (volume.restrict Ω) ∧
        W1p.value uS
          =ᵐ[volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))]
          fun x ↦ g ‖x‖ :=
    ⟨(W1p0.schwarzSymmetrization hΩ hp1_e hp_top
        ⟨W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) φ,
          W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : W1p volume _ _),
      W1p0.eLpNorm_value_schwarzSymmetrization hΩ hp1_e hp_top _ _,
      W1p0.eLpNorm_gradient_schwarzSymmetrization_le hΩ hp1_e hp_top _, huS_val⟩
  have hval_ae : W1p.value uS =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖ := by
    simpa [hball_eq] using huS_ae
  set ω : ℝ := (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω := sphereArea_pos hn
  have huφ_q : eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) φ))
      (ENNReal.ofReal q) (volume.restrict Ω) =
      ENNReal.ofReal ((ω * ∫ r in Ioc 0 R, g r ^ q * r ^ (n - 1)) ^ (1 / q)) := by
    rw [← huS_q, hball_eq]
    exact eLpNorm_radial_of_continuousOn hn hq_pos (hg_lip.continuousOn.mono Icc_subset_Ici_self)
      (fun r _ ↦ hg_nn r) hval_ae
  have huS_grad := eLpNorm_gradient_eq_of_radial_lipschitz hn hp0 hR_pos
    ((coe_symmetrizedBallOpens volume Ω).trans hball_eq) (hg_lip.mono Icc_subset_Ici_self)
    (hg_zero R le_rfl) uS hval_ae
  have hps := (eLpNorm_restrict_congr_set (coe_symmetrizedBallOpens volume Ω) _ _).trans_le huS_ps
  have hreal_le : (ω * ∫ r in Ioc 0 R, g r ^ q * r ^ (n - 1)) ^ (1 / q) ≤
      talentiConstant n p * (ω * ∫ r in Ioc 0 R, |deriv g r| ^ p * r ^ (n - 1)) ^ (1 / p) := by
    have h1d := talenti_1d_lipschitz hp1 hpn hR_pos hg_nn hg_anti hg_lip hg_zero
    rw [talentiConstant_def, Real.mul_rpow hω_pos.le (setIntegral_nonneg measurableSet_Ioc
        fun r hr ↦ mul_nonneg (Real.rpow_nonneg (hg_nn r) _) (pow_nonneg hr.1.le _)),
      Real.mul_rpow hω_pos.le (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.1.le _)),
      Real.mul_rpow hω_pos.le (talentiBubbleLqIntegral_pos hp1 hpn).le,
      Real.mul_rpow hω_pos.le (talentiBubbleGradIntegral_pos hp1 hpn).le]
    calc _ ≤ ω ^ (1 / q) * ((talentiBubbleLqIntegral n p ^ (1 / q) /
            talentiBubbleGradIntegral n p ^ (1 / p)) *
            (∫ r in Ioc 0 R, |deriv g r| ^ p * r ^ (n - 1)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left h1d (Real.rpow_nonneg hω_pos.le _)
      _ = (ω ^ (1 / q) * talentiBubbleLqIntegral n p ^ (1 / q)) /
            (ω ^ (1 / p) * talentiBubbleGradIntegral n p ^ (1 / p)) *
            (ω ^ (1 / p) * (∫ r in Ioc 0 R, |deriv g r| ^ p * r ^ (n - 1)) ^ (1 / p)) := by
          field_simp [(Real.rpow_pos_of_pos hω_pos (1 / p)).ne']
  rw [huφ_q]
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans
    ((ENNReal.ofReal_mul (talentiConstant_pos hp1 hpn).le).trans_le
      (huS_grad.symm ▸ mul_le_mul_right hps _))

/-- **Talenti's sharp critical Sobolev inequality in `W^{1,p}_0(Ω)`**: for `1 < p < n`,
critical exponent `q = n p / (n - p)`, a bounded open set `Ω ⊆ ℝⁿ`, and any
`u ∈ W^{1,p}_0(Ω)`, `‖u‖_{L^q(Ω)} ≤ K_Tal(n, p) * ‖∇ u‖_{L^p(Ω)}`. -/
theorem eLpNorm_value_le_talentiConstant_mul {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω (ENNReal.ofReal p)) :
    eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
      ENNReal.ofReal (talentiConstant n p) *
        eLpNorm (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)))
          (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hq_pos := div_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hpn)
  obtain ⟨v_seq, hv_range, hv_lim⟩ := mem_closure_iff_seq_limit.1
    (show (u : W1p volume Ω (ENNReal.ofReal p)) ∈
        closure (range (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p))) by
      rw [← coe_w1p0Submodule]; exact u.2)
  choose φ hφ using hv_range
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto _).comp hv_lim)).exists_seq_tendsto_ae
  have hfatou : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x‖ₑ ^ q ≤
      liminf (fun k ↦ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.value (v_seq (ψ k)) x‖ₑ ^ q) atTop := by
    rw [lintegral_congr_ae (hψ_ae.mono fun x hx ↦ (((ENNReal.continuous_rpow_const.tendsto _).comp
      (continuous_eNorm.tendsto _)).comp hx).liminf_eq.symm)]
    exact lintegral_liminf_le' fun _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const q
  have hstep_k : ∀ k : ℕ,
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value (v_seq (ψ k)) x‖ₑ ^ q ≤
        (ENNReal.ofReal (talentiConstant n p) *
          eLpNorm (W1p.gradient (v_seq (ψ k))) (ENNReal.ofReal p) (volume.restrict Ω)) ^ q := by
    intro k
    have hpow := ENNReal.rpow_le_rpow
      (hφ (ψ k) ▸ eLpNorm_value_le_talentiConstant_mul_ofTestFunction hp1 hpn hΩ (φ (ψ k)))
      hq_pos.le
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
      ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
  have hgrad_lim : Tendsto (fun k ↦ eLpNorm (W1p.gradient (v_seq (ψ k))) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop
      (𝓝 (eLpNorm (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p))) (ENNReal.ofReal p)
        (volume.restrict Ω))) := by
    simpa only [Function.comp_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
      W1p.gradientL_apply] using (ENNReal.continuous_ofReal.tendsto _).comp
        (((W1p.gradientL.continuous.norm.tendsto _).comp hv_lim).comp hψ_mono.tendsto_atTop)
  have hliminf_le := hfatou.trans ((liminf_le_liminf (.of_forall hstep_k)).trans_eq
    (((ENNReal.continuous_rpow_const.tendsto _).comp
      (ENNReal.Tendsto.const_mul hgrad_lim (Or.inr ENNReal.ofReal_ne_top))).liminf_eq))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hq_pos.le]
  have hfinal := ENNReal.rpow_le_rpow hliminf_le (one_div_nonneg.mpr hq_pos.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hfinal

end TalentiInequality


end TauCeti
