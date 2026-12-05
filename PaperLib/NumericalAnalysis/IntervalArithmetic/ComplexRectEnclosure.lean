/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexInterval

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative Width, Radius, Hausdorff Metric, and Centered-Form Bridges for Complex Rectangles

`NNReal`-valued (`ℝ≥0`) width, radius, magnitude, mignitude, Hausdorff metric, midpoint-radius
equivalence, disc-conversion, and quadratic `O(w²)` centered-form polynomial enclosure bridges for
`NumericalAnalysis.RealInterval`, `NumericalAnalysis.ComplexRectInterval`, and
`NumericalAnalysis.ComplexDiscInterval`. All results are proved under standard Lean axioms.

## Main declarations

- **Real-axis section**: `ofRealInterval_mem_iff_reMem_imZero`, `ofRealInterval_injective`,
  `ofRealInterval_mem_ofReal_iff`, `ofRealInterval_{singleton,add,neg,sub,conj,mul}`.
- **Real `ℝ≥0` invariants & Hausdorff metric**: `realNNWid`, `realNNRad`, `realNNMag`,
  `realNNMig`, `realNNHausdorff`, `exists_mem_abs_eq_realNNMig`, `realNNHausdorff_coe_eq_mid_rad`.
- **Complex `ℝ≥0` invariants, Hausdorff metric & disc bridge**: `complexRectMid`,
  `complexRectNNWid`, `complexRectNNRad`, `complexRectNNMag`, `complexRectNNMig`,
  `complexRectNNHausdorff`, `complexDiscNNRad`, `complexDiscNNMag`,
  `complexRect_width_subadditive_mulBound`, `complexRectNNMag_mul_le`,
  `complexRectNNMig_le_norm_and_norm_le_mag`, `complexDiscNNRad_toComplexDisc_le`,
  `complexDiscNNRad_mul_le`.
- **Midpoint-radius equivalence**: `complexRectMidpointRadiusNNRealEquiv` with membership, width,
  and operation-transport APIs.
- **Centered forms & `O(w²)` polynomial convergence**: `centeredDelta`, `centeredMul`,
  `evalComplexPoly`, `taylorLinearAndRem`, `complexRectLinearPoly`, `complexRectCenteredPoly`,
  `mem_complexRectCenteredPoly`, `complexRectCenteredPoly_wid_le`,
  `complexRectCenteredPoly_hausdorff_le`, `complexRectCenteredPoly_uniform_quad_bound`.

## References

- G. Alefeld and J. Herzberger, *Introduction to Interval Computations*, Academic Press,
  New York, 1983, ISBN 978-0-12-049820-8, MR0710787, Zbl 0552.65041.
- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*,
  Society for Industrial and Applied Mathematics (SIAM), 2009, doi:10.1137/1.9780898717716.
-/

public section

open NumericalAnalysis

namespace PaperLib.NumericalAnalysis.IntervalArithmetic

noncomputable section

/-! ### Private auxiliary lemmas -/

private lemma nnreal_max_eq_zero_iff (a b : NNReal) : max a b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left a b) (by positivity),
      le_antisymm (h ▸ le_max_right a b) (by positivity)⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb, max_self]⟩

private lemma max_abs_sub_add_eq_add_abs (u v : ℝ) : max |u - v| |u + v| = |u| + |v| := by
  refine le_antisymm (max_le (by simpa [sub_eq_add_neg, abs_neg] using abs_add_le u (-v))
    (abs_add_le u v)) ?_
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · exact (show |u + v| = |u| + |v| by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hu, abs_of_nonneg hv]) ▸ le_max_right _ _
  · exact (show |u - v| = |u| + |v| by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hu, abs_of_nonpos hv]; ring) ▸ le_max_left _ _
  · exact (show |u - v| = |u| + |v| by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos hu, abs_of_nonneg hv]; ring) ▸ le_max_left _ _
  · exact (show |u + v| = |u| + |v| by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos hu, abs_of_nonpos hv]; ring) ▸ le_max_right _ _

private lemma realInterval_mul_singleton_zero (I : RealInterval) :
    I.mul (RealInterval.singleton 0) = RealInterval.singleton 0 := by
  ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]

private lemma realInterval_singleton_zero_mul (I : RealInterval) :
    (RealInterval.singleton 0).mul I = RealInterval.singleton 0 := by
  ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]

private lemma complexRect_add_singleton_zero (Z : ComplexRectInterval) :
    Z.add (ComplexRectInterval.singleton 0) = Z := by ext <;> simp

private lemma complexRect_mul_singleton_zero (Z : ComplexRectInterval) :
    Z.mul (ComplexRectInterval.singleton 0) = ComplexRectInterval.singleton 0 := by
  ext <;> simp [ComplexRectInterval.mul_re, ComplexRectInterval.mul_im,
    realInterval_mul_singleton_zero]

private lemma complexRect_singleton_mul_singleton (z w : ℂ) :
    (ComplexRectInterval.singleton z).mul (ComplexRectInterval.singleton w) =
      ComplexRectInterval.singleton (z * w) := by
  ext <;> simp [ComplexRectInterval.mul_re, ComplexRectInterval.mul_im,
    RealInterval.mul_lo, RealInterval.mul_hi, Complex.mul_re, Complex.mul_im]

/-! ### Section 1: Real-Axis Section Exactness -/

/-- Exact characterization of complex membership in `ComplexRectInterval.ofRealInterval I`. -/
theorem ofRealInterval_mem_iff_reMem_imZero (I : RealInterval) (z : ℂ) :
    (ComplexRectInterval.ofRealInterval I).mem z ↔ I.mem z.re ∧ z.im = 0 :=
  ComplexRectInterval.mem_ofRealInterval_iff I z

/-- The real-axis embedding `ComplexRectInterval.ofRealInterval` is injective. -/
theorem ofRealInterval_injective : Function.Injective ComplexRectInterval.ofRealInterval :=
  fun _ _ h ↦ congrArg ComplexRectInterval.re h

/-- Real-number membership in `ofRealInterval I` is equivalent to membership in `I`. -/
@[simp] theorem ofRealInterval_mem_ofReal_iff (I : RealInterval) (x : ℝ) :
    (ComplexRectInterval.ofRealInterval I).mem (x : ℂ) ↔ I.mem x := by
  rw [ofRealInterval_mem_iff_reMem_imZero, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨And.left, fun hx ↦ ⟨hx, rfl⟩⟩

/-- `ofRealInterval` maps real singletons to complex singletons. -/
@[simp] theorem ofRealInterval_singleton (x : ℝ) :
    ComplexRectInterval.ofRealInterval (RealInterval.singleton x) =
      ComplexRectInterval.singleton (x : ℂ) := by ext <;> simp

/-- `ofRealInterval` preserves interval addition exactly. -/
theorem ofRealInterval_add (I J : RealInterval) :
    ComplexRectInterval.ofRealInterval (I.add J) =
      (ComplexRectInterval.ofRealInterval I).add (ComplexRectInterval.ofRealInterval J) := by
  ext <;> simp

/-- `ofRealInterval` preserves interval negation exactly. -/
theorem ofRealInterval_neg (I : RealInterval) :
    ComplexRectInterval.ofRealInterval I.neg = (ComplexRectInterval.ofRealInterval I).neg := by
  ext <;> simp

/-- `ofRealInterval` preserves interval subtraction exactly. -/
theorem ofRealInterval_sub (I J : RealInterval) :
    ComplexRectInterval.ofRealInterval (I.sub J) =
      (ComplexRectInterval.ofRealInterval I).sub (ComplexRectInterval.ofRealInterval J) := by
  ext <;> simp

/-- Real-axis intervals are fixed by complex rectangular conjugation. -/
@[simp] theorem ofRealInterval_conj (I : RealInterval) :
    (ComplexRectInterval.ofRealInterval I).conj = ComplexRectInterval.ofRealInterval I := by
  ext <;> simp

/-- `ofRealInterval` preserves interval multiplication exactly. -/
theorem ofRealInterval_mul (I J : RealInterval) :
    ComplexRectInterval.ofRealInterval (I.mul J) =
      (ComplexRectInterval.ofRealInterval I).mul (ComplexRectInterval.ofRealInterval J) := by
  ext <;> simp [realInterval_mul_singleton_zero, realInterval_singleton_zero_mul]

/-! ### Section 2: `ℝ≥0`-Valued Real Interval Invariants and Hausdorff Metric -/

/-- Nonnegative width `I.hi - I.lo` of a `RealInterval` in `NNReal`. -/
def realNNWid (I : RealInterval) : NNReal := ⟨I.wid, I.wid_nonneg⟩

/-- Definitional formula for `realNNWid`. -/
theorem realNNWid_def (I : RealInterval) : realNNWid I = ⟨I.wid, I.wid_nonneg⟩ := by
  unfold realNNWid; rfl

/-- Coercion of `realNNWid I` to `ℝ` equals `I.wid`. -/
@[simp] theorem realNNWid_coe (I : RealInterval) : (realNNWid I : ℝ) = I.wid := by
  rw [realNNWid_def]; rfl

/-- Nonnegative radius `(I.hi - I.lo) / 2` of a `RealInterval` in `NNReal`. -/
def realNNRad (I : RealInterval) : NNReal := ⟨I.rad, I.rad_nonneg⟩

/-- Definitional formula for `realNNRad`. -/
theorem realNNRad_def (I : RealInterval) : realNNRad I = ⟨I.rad, I.rad_nonneg⟩ := by
  unfold realNNRad; rfl

/-- Coercion of `realNNRad I` to `ℝ` equals `I.rad`. -/
@[simp] theorem realNNRad_coe (I : RealInterval) : (realNNRad I : ℝ) = I.rad := by
  rw [realNNRad_def]; rfl

/-- Nonnegative magnitude `max |I.lo| |I.hi|` of a `RealInterval` in `NNReal`. -/
def realNNMag (I : RealInterval) : NNReal := ⟨I.abs.hi, le_trans I.abs_lo_nonneg I.abs.le⟩

/-- Definitional formula for `realNNMag`. -/
theorem realNNMag_def (I : RealInterval) :
    realNNMag I = ⟨I.abs.hi, le_trans I.abs_lo_nonneg I.abs.le⟩ := by unfold realNNMag; rfl

/-- Coercion of `realNNMag I` to `ℝ` equals `I.abs.hi`. -/
@[simp] theorem realNNMag_coe (I : RealInterval) : (realNNMag I : ℝ) = I.abs.hi := by
  rw [realNNMag_def]; rfl

/-- Nonnegative mignitude `min_{x ∈ I} |x| = max 0 (max I.lo (-I.hi))` in `NNReal`. -/
def realNNMig (I : RealInterval) : NNReal := ⟨I.abs.lo, I.abs_lo_nonneg⟩

/-- Definitional formula for `realNNMig`. -/
theorem realNNMig_def (I : RealInterval) : realNNMig I = ⟨I.abs.lo, I.abs_lo_nonneg⟩ := by
  unfold realNNMig; rfl

/-- Coercion of `realNNMig I` to `ℝ` equals `I.abs.lo`. -/
@[simp] theorem realNNMig_coe (I : RealInterval) : (realNNMig I : ℝ) = I.abs.lo := by
  rw [realNNMig_def]; rfl

/-- `NNReal`-valued Hausdorff distance `max |I.lo - J.lo| |I.hi - J.hi|` on `RealInterval`. -/
def realNNHausdorff (I J : RealInterval) : NNReal :=
  ⟨max |I.lo - J.lo| |I.hi - J.hi|, le_trans (abs_nonneg _) (le_max_left _ _)⟩

/-- Definitional formula for `realNNHausdorff`. -/
theorem realNNHausdorff_def (I J : RealInterval) :
    realNNHausdorff I J =
      ⟨max |I.lo - J.lo| |I.hi - J.hi|, le_trans (abs_nonneg _) (le_max_left _ _)⟩ := by
  unfold realNNHausdorff; rfl

/-- Coercion of `realNNHausdorff I J` to `ℝ`. -/
@[simp] theorem realNNHausdorff_coe (I J : RealInterval) :
    (realNNHausdorff I J : ℝ) = max |I.lo - J.lo| |I.hi - J.hi| := by
  rw [realNNHausdorff_def]; rfl

/-- Width of a singleton real interval is zero. -/
@[simp] theorem realNNWid_singleton (x : ℝ) : realNNWid (RealInterval.singleton x) = 0 := by
  ext; simp

/-- Radius of a singleton real interval is zero. -/
@[simp] theorem realNNRad_singleton (x : ℝ) : realNNRad (RealInterval.singleton x) = 0 := by
  ext; simp

/-- Radius of `RealInterval.ofMidRad` recovers the `NNReal` radius parameter. -/
@[simp] theorem realNNRad_ofMidRad (m : ℝ) (r : NNReal) :
    realNNRad (RealInterval.ofMidRad m r r.coe_nonneg) = r := by ext; simp

/-- Real interval width equals twice its radius in `NNReal`. -/
theorem realNNWid_eq_two_mul_realNNRad (I : RealInterval) : realNNWid I = 2 * realNNRad I := by
  ext; simpa only [realNNWid_coe, NNReal.coe_mul, NNReal.coe_ofNat, realNNRad_coe] using
    I.wid_eq_two_mul_rad

/-- Width is additive under real interval addition. -/
@[simp] theorem realNNWid_add (I J : RealInterval) :
    realNNWid (I.add J) = realNNWid I + realNNWid J := by
  ext; simp only [realNNWid_coe, NNReal.coe_add, RealInterval.wid_def, RealInterval.add_lo,
    RealInterval.add_hi]; ring

/-- Width is additive under real interval subtraction. -/
@[simp] theorem realNNWid_sub (I J : RealInterval) :
    realNNWid (I.sub J) = realNNWid I + realNNWid J := by
  ext; simp only [realNNWid_coe, NNReal.coe_add, RealInterval.wid_def, RealInterval.sub_lo,
    RealInterval.sub_hi]; ring

/-- Radius is additive under real interval addition. -/
@[simp] theorem realNNRad_add (I J : RealInterval) :
    realNNRad (I.add J) = realNNRad I + realNNRad J := by
  ext; simpa only [realNNRad_coe, NNReal.coe_add] using I.rad_add J

/-- Radius is invariant under real interval negation. -/
@[simp] theorem realNNRad_neg (I : RealInterval) : realNNRad I.neg = realNNRad I := by
  ext; simpa only [realNNRad_coe] using I.rad_neg

/-- Real coercion of `realNNMag I` equals `max |I.lo| |I.hi|`. -/
theorem realNNMag_coe_eq_max_abs (I : RealInterval) : (realNNMag I : ℝ) = max |I.lo| |I.hi| := by
  rw [realNNMag_coe, I.abs_hi_eq_max_abs]

/-- Real coercion of `realNNMag I` equals `|I.mid| + I.rad`. -/
theorem realNNMag_coe_eq_abs_mid_add_rad (I : RealInterval) :
    (realNNMag I : ℝ) = |I.mid| + I.rad := by rw [realNNMag_coe, I.abs_hi_eq_abs_mid_add_rad]

/-- Magnitude is subadditive under real interval addition. -/
theorem realNNMag_add_le (I J : RealInterval) :
    realNNMag (I.add J) ≤ realNNMag I + realNNMag J := by
  change (realNNMag (I.add J) : ℝ) ≤ (realNNMag I : ℝ) + (realNNMag J : ℝ)
  rw [realNNMag_coe_eq_abs_mid_add_rad, realNNMag_coe_eq_abs_mid_add_rad,
    realNNMag_coe_eq_abs_mid_add_rad, RealInterval.mid_add, RealInterval.rad_add]
  linarith [abs_add_le I.mid J.mid]

/-- Magnitude is subadditive under real interval subtraction. -/
theorem realNNMag_sub_le (I J : RealInterval) :
    realNNMag (I.sub J) ≤ realNNMag I + realNNMag J := by
  change (realNNMag (I.sub J) : ℝ) ≤ (realNNMag I : ℝ) + (realNNMag J : ℝ)
  rw [realNNMag_coe_eq_abs_mid_add_rad, realNNMag_coe_eq_abs_mid_add_rad,
    realNNMag_coe_eq_abs_mid_add_rad, RealInterval.mid_sub, RealInterval.rad_sub]
  linarith [abs_sub I.mid J.mid]

/-- Radius of a real interval is bounded by its magnitude. -/
theorem realNNRad_le_realNNMag (I : RealInterval) : realNNRad I ≤ realNNMag I := by
  change (realNNRad I : ℝ) ≤ (realNNMag I : ℝ)
  rw [realNNRad_coe, realNNMag_coe_eq_abs_mid_add_rad]; linarith [abs_nonneg I.mid]

/-- Magnitude is strictly multiplicative under real interval multiplication. -/
theorem realNNMag_mul (I J : RealInterval) : realNNMag (I.mul J) = realNNMag I * realNNMag J := by
  ext; change (realNNMag (I.mul J) : ℝ) = (realNNMag I : ℝ) * (realNNMag J : ℝ)
  set M : ℝ := (realNNMag I : ℝ) * (realNNMag J : ℝ)
  have hc : ∀ {a b : ℝ}, I.mem a → J.mem b → -M ≤ a * b ∧ a * b ≤ M := fun ha hb ↦
    abs_le.mp <| by
      rw [abs_mul]
      exact mul_le_mul (I.abs_le_of_mem ha) (J.abs_le_of_mem hb)
        (abs_nonneg _) (realNNMag I).coe_nonneg
  refine le_antisymm ?_ ?_
  · rw [realNNMag_coe, RealInterval.abs_hi, RealInterval.mul_lo, RealInterval.mul_hi]
    exact max_le (neg_le.mp <| le_min (le_min (hc I.mem_lo J.mem_lo).1 (hc I.mem_lo J.mem_hi).1)
        (le_min (hc I.mem_hi J.mem_lo).1 (hc I.mem_hi J.mem_hi).1))
      (max_le (max_le (hc I.mem_lo J.mem_lo).2 (hc I.mem_lo J.mem_hi).2)
        (max_le (hc I.mem_hi J.mem_lo).2 (hc I.mem_hi J.mem_hi).2))
  · have hex : ∀ K : RealInterval, ∃ x, K.mem x ∧ |x| = (realNNMag K : ℝ) := fun K ↦ by
      rw [realNNMag_coe_eq_max_abs]
      rcases max_choice |K.lo| |K.hi| with h | h
      · exact ⟨K.lo, K.mem_lo, h.symm⟩
      · exact ⟨K.hi, K.mem_hi, h.symm⟩
    obtain ⟨a, ha, ha_eq⟩ := hex I; obtain ⟨b, hb, hb_eq⟩ := hex J
    calc M = |a * b| := by dsimp [M]; rw [← ha_eq, ← hb_eq, abs_mul]
      _ ≤ (realNNMag (I.mul J) : ℝ) := by
        rw [realNNMag_coe]; exact (I.mul J).abs_le_of_mem (RealInterval.mem_mul ha hb)

/-- Width bound for real interval multiplication in `NNReal`. -/
theorem realNNWid_mul_le (I J : RealInterval) :
    realNNWid (I.mul J) ≤ realNNMag I * realNNWid J + realNNWid I * realNNMag J := by
  change (realNNWid (I.mul J) : ℝ) ≤
    (realNNMag I : ℝ) * (realNNWid J : ℝ) + (realNNWid I : ℝ) * (realNNMag J : ℝ)
  simp only [realNNWid_coe, realNNMag_coe, RealInterval.wid_eq_two_mul_rad]
  linarith [I.rad_mul_le_abs J]

/-- Mignitude bounds `|x|` from below for every `x ∈ I`. -/
theorem realNNMig_le_abs_of_mem {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (realNNMig I : ℝ) ≤ |x| := by rw [realNNMig_coe]; exact (RealInterval.mem_abs hx).1

/-- Mignitude of `I` vanishes iff `0 ∈ I`. -/
theorem realNNMig_eq_zero_iff (I : RealInterval) : realNNMig I = 0 ↔ I.mem 0 := by
  rw [← NNReal.coe_inj, realNNMig_coe, NNReal.coe_zero, RealInterval.abs_lo, RealInterval.mem_def]
  constructor
  · intro h
    have hle : max I.lo (-I.hi) ≤ 0 := by linarith [le_max_right (0 : ℝ) (max I.lo (-I.hi))]
    exact ⟨le_trans (le_max_left _ _) hle, by linarith [le_trans (le_max_right I.lo (-I.hi)) hle]⟩
  · intro ⟨h1, h2⟩; exact max_eq_left (max_le h1 (by linarith))

/-- Attainment of mignitude: every `RealInterval` contains a point `x` with `|x| = realNNMig I`. -/
theorem exists_mem_abs_eq_realNNMig (I : RealInterval) :
    ∃ x : ℝ, I.mem x ∧ |x| = (realNNMig I : ℝ) := by
  rw [realNNMig_coe, RealInterval.abs_lo]
  rcases lt_or_ge 0 I.lo with hlo | hlo
  · exact ⟨I.lo, I.mem_lo, by
      rw [max_eq_left (by linarith [I.le] : -I.hi ≤ I.lo), max_eq_right hlo.le, abs_of_pos hlo]⟩
  · rcases lt_or_ge I.hi 0 with hhi | hhi
    · exact ⟨I.hi, I.mem_hi, by
        rw [max_eq_right (by linarith [I.le] : I.lo ≤ -I.hi), max_eq_right (by linarith),
          abs_of_neg hhi]⟩
    · exact ⟨0, ⟨hlo, hhi⟩, by rw [abs_zero, max_eq_left (max_le hlo (by linarith))]⟩

/-- Mignitude is always bounded above by magnitude. -/
theorem realNNMig_le_realNNMag (I : RealInterval) : realNNMig I ≤ realNNMag I := by
  change (realNNMig I : ℝ) ≤ (realNNMag I : ℝ); rw [realNNMig_coe, realNNMag_coe]; exact I.abs.le

/-- Hausdorff distance from an interval to itself is zero. -/
@[simp] theorem realNNHausdorff_self (I : RealInterval) : realNNHausdorff I I = 0 := by ext; simp

/-- Hausdorff distance vanishes iff the two real intervals are equal. -/
theorem realNNHausdorff_eq_zero_iff (I J : RealInterval) : realNNHausdorff I J = 0 ↔ I = J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ realNNHausdorff_self I⟩
  have h' : max |I.lo - J.lo| |I.hi - J.hi| = 0 := by
    simpa only [← NNReal.coe_inj, realNNHausdorff_coe, NNReal.coe_zero] using h
  exact RealInterval.ext
    (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h' ▸ le_max_left _ _) (abs_nonneg _))))
    (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h' ▸ le_max_right _ _) (abs_nonneg _))))

/-- Hausdorff distance on `RealInterval` is symmetric. -/
theorem realNNHausdorff_comm (I J : RealInterval) :
    realNNHausdorff I J = realNNHausdorff J I := by
  ext; simp only [realNNHausdorff_coe, abs_sub_comm]

/-- Hausdorff distance on `RealInterval` satisfies the triangle inequality. -/
theorem realNNHausdorff_triangle (I J K : RealInterval) :
    realNNHausdorff I K ≤ realNNHausdorff I J + realNNHausdorff J K := by
  change (realNNHausdorff I K : ℝ) ≤ (realNNHausdorff I J : ℝ) + (realNNHausdorff J K : ℝ)
  rw [realNNHausdorff_coe, realNNHausdorff_coe, realNNHausdorff_coe]
  exact max_le
    (le_trans (abs_sub_le I.lo J.lo K.lo) (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans (abs_sub_le I.hi J.hi K.hi) (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Exact midpoint-radius representation of the real interval Hausdorff metric:
`d_H(I, J) = |I.mid - J.mid| + |I.rad - J.rad|`. -/
theorem realNNHausdorff_coe_eq_mid_rad (I J : RealInterval) :
    (realNNHausdorff I J : ℝ) = |I.mid - J.mid| + |I.rad - J.rad| := by
  rw [realNNHausdorff_coe, I.lo_eq_mid_sub_rad, J.lo_eq_mid_sub_rad,
    I.hi_eq_mid_add_rad, J.hi_eq_mid_add_rad,
    show I.mid - I.rad - (J.mid - J.rad) = (I.mid - J.mid) - (I.rad - J.rad) by ring,
    show I.mid + I.rad - (J.mid + J.rad) = (I.mid - J.mid) + (I.rad - J.rad) by ring]
  exact max_abs_sub_add_eq_add_abs (I.mid - J.mid) (I.rad - J.rad)

/-- Hausdorff distance on `RealInterval` is invariant under negation. -/
theorem realNNHausdorff_neg (I J : RealInterval) :
    realNNHausdorff I.neg J.neg = realNNHausdorff I J := by
  ext; simp only [realNNHausdorff_coe, RealInterval.neg_lo, RealInterval.neg_hi]
  rw [show |-I.hi - -J.hi| = |I.hi - J.hi| by rw [← abs_neg]; ring_nf,
    show |-I.lo - -J.lo| = |I.lo - J.lo| by rw [← abs_neg]; ring_nf, max_comm]

/-- Hausdorff distance is subadditive under real interval addition. -/
theorem realNNHausdorff_add_le (I₁ I₂ J₁ J₂ : RealInterval) :
    realNNHausdorff (I₁.add I₂) (J₁.add J₂) ≤
      realNNHausdorff I₁ J₁ + realNNHausdorff I₂ J₂ := by
  change (realNNHausdorff (I₁.add I₂) (J₁.add J₂) : ℝ) ≤
    (realNNHausdorff I₁ J₁ : ℝ) + (realNNHausdorff I₂ J₂ : ℝ)
  simp only [realNNHausdorff_coe, RealInterval.add_lo, RealInterval.add_hi]
  exact max_le
    (le_trans (by simpa [sub_add_sub_comm] using abs_add_le (I₁.lo - J₁.lo) (I₂.lo - J₂.lo))
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans (by simpa [sub_add_sub_comm] using abs_add_le (I₁.hi - J₁.hi) (I₂.hi - J₂.hi))
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Adding a perturbation `E` shifts a real interval by `realNNMag E` in Hausdorff distance. -/
theorem realNNHausdorff_add_right_eq_realNNMag (I E : RealInterval) :
    realNNHausdorff (I.add E) I = realNNMag E := by
  ext; rw [realNNHausdorff_coe, realNNMag_coe_eq_max_abs, RealInterval.add_lo,
    RealInterval.add_hi, add_sub_cancel_left, add_sub_cancel_left]

/-! ### Section 3: `ℝ≥0`-Valued Complex Rectangular Invariants, Hausdorff Metric & Disc Bridge -/

/-- Complex midpoint `⟨Z.re.mid, Z.im.mid⟩` of a `ComplexRectInterval`. -/
def complexRectMid (Z : ComplexRectInterval) : ℂ := ⟨Z.re.mid, Z.im.mid⟩

/-- Definitional formula for `complexRectMid`. -/
theorem complexRectMid_def (Z : ComplexRectInterval) :
    complexRectMid Z = ⟨Z.re.mid, Z.im.mid⟩ := by unfold complexRectMid; rfl

/-- Real part of `complexRectMid Z`. -/
@[simp] theorem complexRectMid_re (Z : ComplexRectInterval) : (complexRectMid Z).re = Z.re.mid := by
  rw [complexRectMid_def]

/-- Imaginary part of `complexRectMid Z`. -/
@[simp] theorem complexRectMid_im (Z : ComplexRectInterval) : (complexRectMid Z).im = Z.im.mid := by
  rw [complexRectMid_def]

/-- Nonnegative `ℓ₁`-width `realNNWid Z.re + realNNWid Z.im` of a `ComplexRectInterval`. -/
def complexRectNNWid (Z : ComplexRectInterval) : NNReal := realNNWid Z.re + realNNWid Z.im

/-- Definitional formula for `complexRectNNWid`. -/
theorem complexRectNNWid_def (Z : ComplexRectInterval) :
    complexRectNNWid Z = realNNWid Z.re + realNNWid Z.im := by unfold complexRectNNWid; rfl

/-- Coercion of `complexRectNNWid Z` to `ℝ`. -/
@[simp] theorem complexRectNNWid_coe (Z : ComplexRectInterval) :
    (complexRectNNWid Z : ℝ) = Z.re.wid + Z.im.wid := by
  rw [complexRectNNWid_def, NNReal.coe_add, realNNWid_coe, realNNWid_coe]

/-- Nonnegative `ℓ₁`-radius `realNNRad Z.re + realNNRad Z.im` of a `ComplexRectInterval`. -/
def complexRectNNRad (Z : ComplexRectInterval) : NNReal := realNNRad Z.re + realNNRad Z.im

/-- Definitional formula for `complexRectNNRad`. -/
theorem complexRectNNRad_def (Z : ComplexRectInterval) :
    complexRectNNRad Z = realNNRad Z.re + realNNRad Z.im := by unfold complexRectNNRad; rfl

/-- Coercion of `complexRectNNRad Z` to `ℝ`. -/
@[simp] theorem complexRectNNRad_coe (Z : ComplexRectInterval) :
    (complexRectNNRad Z : ℝ) = Z.re.rad + Z.im.rad := by
  rw [complexRectNNRad_def, NNReal.coe_add, realNNRad_coe, realNNRad_coe]

/-- Nonnegative `ℓ₁`-magnitude `realNNMag Z.re + realNNMag Z.im` of a `ComplexRectInterval`. -/
def complexRectNNMag (Z : ComplexRectInterval) : NNReal := realNNMag Z.re + realNNMag Z.im

/-- Definitional formula for `complexRectNNMag`. -/
theorem complexRectNNMag_def (Z : ComplexRectInterval) :
    complexRectNNMag Z = realNNMag Z.re + realNNMag Z.im := by unfold complexRectNNMag; rfl

/-- Coercion of `complexRectNNMag Z` to `ℝ`. -/
@[simp] theorem complexRectNNMag_coe (Z : ComplexRectInterval) :
    (complexRectNNMag Z : ℝ) = Z.re.abs.hi + Z.im.abs.hi := by
  rw [complexRectNNMag_def, NNReal.coe_add, realNNMag_coe, realNNMag_coe]

/-- Nonnegative `ℓ∞`-mignitude `max (realNNMig Z.re) (realNNMig Z.im)` of a rectangle. -/
def complexRectNNMig (Z : ComplexRectInterval) : NNReal :=
  max (realNNMig Z.re) (realNNMig Z.im)

/-- Definitional formula for `complexRectNNMig`. -/
theorem complexRectNNMig_def (Z : ComplexRectInterval) :
    complexRectNNMig Z = max (realNNMig Z.re) (realNNMig Z.im) := by unfold complexRectNNMig; rfl

/-- Coercion of `complexRectNNMig Z` to `ℝ`. -/
@[simp] theorem complexRectNNMig_coe (Z : ComplexRectInterval) :
    (complexRectNNMig Z : ℝ) = max Z.re.abs.lo Z.im.abs.lo := by
  rw [complexRectNNMig_def, NNReal.coe_max, realNNMig_coe, realNNMig_coe]

/-- `NNReal`-valued product Hausdorff metric on `ComplexRectInterval`. -/
def complexRectNNHausdorff (Z W : ComplexRectInterval) : NNReal :=
  max (realNNHausdorff Z.re W.re) (realNNHausdorff Z.im W.im)

/-- Definitional formula for `complexRectNNHausdorff`. -/
theorem complexRectNNHausdorff_def (Z W : ComplexRectInterval) :
    complexRectNNHausdorff Z W =
      max (realNNHausdorff Z.re W.re) (realNNHausdorff Z.im W.im) := by
  unfold complexRectNNHausdorff; rfl

/-- Coercion of `complexRectNNHausdorff Z W` to `ℝ`. -/
@[simp] theorem complexRectNNHausdorff_coe (Z W : ComplexRectInterval) :
    (complexRectNNHausdorff Z W : ℝ) =
      max (realNNHausdorff Z.re W.re : ℝ) (realNNHausdorff Z.im W.im : ℝ) := by
  rw [complexRectNNHausdorff_def, NNReal.coe_max]

/-- Nonnegative radius of a `ComplexDiscInterval` in `NNReal`. -/
def complexDiscNNRad (D : ComplexDiscInterval) : NNReal := ⟨D.rad, D.rad_nonneg⟩

/-- Definitional formula for `complexDiscNNRad`. -/
theorem complexDiscNNRad_def (D : ComplexDiscInterval) :
    complexDiscNNRad D = ⟨D.rad, D.rad_nonneg⟩ := by unfold complexDiscNNRad; rfl

/-- Coercion of `complexDiscNNRad D` to `ℝ`. -/
@[simp] theorem complexDiscNNRad_coe (D : ComplexDiscInterval) :
    (complexDiscNNRad D : ℝ) = D.rad := by rw [complexDiscNNRad_def]; rfl

/-- Nonnegative disc magnitude `‖D.mid‖ + D.rad` of a `ComplexDiscInterval` in `NNReal`. -/
def complexDiscNNMag (D : ComplexDiscInterval) : NNReal :=
  ⟨‖D.mid‖ + D.rad, add_nonneg (norm_nonneg _) D.rad_nonneg⟩

/-- Definitional formula for `complexDiscNNMag`. -/
theorem complexDiscNNMag_def (D : ComplexDiscInterval) :
    complexDiscNNMag D = ⟨‖D.mid‖ + D.rad, add_nonneg (norm_nonneg _) D.rad_nonneg⟩ := by
  unfold complexDiscNNMag; rfl

/-- Coercion of `complexDiscNNMag D` to `ℝ`. -/
@[simp] theorem complexDiscNNMag_coe (D : ComplexDiscInterval) :
    (complexDiscNNMag D : ℝ) = ‖D.mid‖ + D.rad := by rw [complexDiscNNMag_def]; rfl

/-- Midpoint of a complex singleton rectangle. -/
@[simp] theorem complexRectMid_singleton (z : ℂ) :
    complexRectMid (ComplexRectInterval.singleton z) = z := by apply Complex.ext <;> simp

/-- Midpoint is additive under complex rectangular addition. -/
theorem complexRectMid_add (Z W : ComplexRectInterval) :
    complexRectMid (Z.add W) = complexRectMid Z + complexRectMid W := by
  apply Complex.ext <;> simp [RealInterval.mid_add]

/-- Midpoint commutes with complex rectangular negation. -/
theorem complexRectMid_neg (Z : ComplexRectInterval) :
    complexRectMid Z.neg = -complexRectMid Z := by
  apply Complex.ext <;> simp [RealInterval.mid_neg]

/-- Midpoint commutes with complex rectangular subtraction. -/
theorem complexRectMid_sub (Z W : ComplexRectInterval) :
    complexRectMid (Z.sub W) = complexRectMid Z - complexRectMid W := by
  apply Complex.ext <;> simp [RealInterval.mid_sub]

/-- Midpoint commutes with complex rectangular conjugation. -/
theorem complexRectMid_conj (Z : ComplexRectInterval) :
    complexRectMid Z.conj = starRingEnd ℂ (complexRectMid Z) := by
  apply Complex.ext <;> simp [RealInterval.mid_neg]

/-- Width of a complex singleton rectangle is zero. -/
@[simp] theorem complexRectNNWid_singleton (z : ℂ) :
    complexRectNNWid (ComplexRectInterval.singleton z) = 0 := by simp [complexRectNNWid_def]

/-- Complex rectangular width equals twice the complex rectangular radius. -/
theorem complexRectNNWid_eq_two_mul_rad (Z : ComplexRectInterval) :
    complexRectNNWid Z = 2 * complexRectNNRad Z := by
  rw [complexRectNNWid_def, complexRectNNRad_def, realNNWid_eq_two_mul_realNNRad,
    realNNWid_eq_two_mul_realNNRad, mul_add]

/-- Width is additive under complex rectangular addition. -/
@[simp] theorem complexRectNNWid_add (Z W : ComplexRectInterval) :
    complexRectNNWid (Z.add W) = complexRectNNWid Z + complexRectNNWid W := by
  simp only [complexRectNNWid_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im,
    realNNWid_add]; ring

/-- Width is additive under complex rectangular subtraction. -/
@[simp] theorem complexRectNNWid_sub (Z W : ComplexRectInterval) :
    complexRectNNWid (Z.sub W) = complexRectNNWid Z + complexRectNNWid W := by
  simp only [complexRectNNWid_def, ComplexRectInterval.sub_re, ComplexRectInterval.sub_im,
    realNNWid_sub]; ring

/-- Complex rectangular radius is at most its width. -/
theorem complexRectNNRad_le_wid (Z : ComplexRectInterval) :
    complexRectNNRad Z ≤ complexRectNNWid Z := by
  rw [complexRectNNWid_eq_two_mul_rad, two_mul]; exact le_add_self

/-- Complex rectangular radius is at most its magnitude. -/
theorem complexRectNNRad_le_mag (Z : ComplexRectInterval) :
    complexRectNNRad Z ≤ complexRectNNMag Z := by
  rw [complexRectNNRad_def, complexRectNNMag_def]
  exact add_le_add (realNNRad_le_realNNMag Z.re) (realNNRad_le_realNNMag Z.im)

/-- Complex rectangular width is at most twice its magnitude. -/
theorem complexRectNNWid_le_two_mul_mag (Z : ComplexRectInterval) :
    complexRectNNWid Z ≤ 2 * complexRectNNMag Z := by
  rw [complexRectNNWid_eq_two_mul_rad]
  exact mul_le_mul_of_nonneg_left (complexRectNNRad_le_mag Z) (by positivity)

/-- Magnitude of the singleton midpoint is at most the magnitude of the rectangle. -/
theorem complexRectNNMag_singleton_mid_le (Z : ComplexRectInterval) :
    complexRectNNMag (ComplexRectInterval.singleton (complexRectMid Z)) ≤ complexRectNNMag Z := by
  change (complexRectNNMag (ComplexRectInterval.singleton (complexRectMid Z)) : ℝ) ≤
    (complexRectNNMag Z : ℝ)
  rw [complexRectNNMag_def, complexRectNNMag_def, NNReal.coe_add, NNReal.coe_add,
    ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
    realNNMag_coe_eq_max_abs, realNNMag_coe_eq_max_abs,
    realNNMag_coe_eq_abs_mid_add_rad, realNNMag_coe_eq_abs_mid_add_rad]
  simp only [RealInterval.singleton_lo, RealInterval.singleton_hi, max_self,
    complexRectMid_re, complexRectMid_im]
  linarith [Z.re.rad_nonneg, Z.im.rad_nonneg]

/-- Magnitude is subadditive under complex rectangular addition. -/
theorem complexRectNNMag_add_le (Z W : ComplexRectInterval) :
    complexRectNNMag (Z.add W) ≤ complexRectNNMag Z + complexRectNNMag W := by
  calc complexRectNNMag (Z.add W) = realNNMag (Z.re.add W.re) + realNNMag (Z.im.add W.im) := by
        rw [complexRectNNMag_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im]
    _ ≤ (realNNMag Z.re + realNNMag W.re) + (realNNMag Z.im + realNNMag W.im) :=
        add_le_add (realNNMag_add_le Z.re W.re) (realNNMag_add_le Z.im W.im)
    _ = complexRectNNMag Z + complexRectNNMag W := by simp only [complexRectNNMag_def]; ring

/-- Submultiplicativity of `complexRectNNMag` under complex rectangular multiplication. -/
theorem complexRectNNMag_mul_le (Z W : ComplexRectInterval) :
    complexRectNNMag (Z.mul W) ≤ complexRectNNMag Z * complexRectNNMag W := by
  have hre : realNNMag (Z.mul W).re ≤
      realNNMag Z.re * realNNMag W.re + realNNMag Z.im * realNNMag W.im := by
    rw [ComplexRectInterval.mul_re]
    simpa only [realNNMag_mul] using realNNMag_sub_le (Z.re.mul W.re) (Z.im.mul W.im)
  have him : realNNMag (Z.mul W).im ≤
      realNNMag Z.re * realNNMag W.im + realNNMag Z.im * realNNMag W.re := by
    rw [ComplexRectInterval.mul_im]
    simpa only [realNNMag_mul] using realNNMag_add_le (Z.re.mul W.im) (Z.im.mul W.re)
  calc complexRectNNMag (Z.mul W) = realNNMag (Z.mul W).re + realNNMag (Z.mul W).im :=
        complexRectNNMag_def _
    _ ≤ _ := add_le_add hre him
    _ = complexRectNNMag Z * complexRectNNMag W := by simp only [complexRectNNMag_def]; ring

/-- Multiplication width bound for complex rectangular intervals in `NNReal`. -/
theorem complexRectNNWid_mul_le (Z W : ComplexRectInterval) :
    complexRectNNWid (Z.mul W) ≤
      complexRectNNMag Z * complexRectNNWid W + complexRectNNWid Z * complexRectNNMag W := by
  calc
    complexRectNNWid (Z.mul W) =
        (realNNWid (Z.re.mul W.re) + realNNWid (Z.im.mul W.im)) +
        (realNNWid (Z.re.mul W.im) + realNNWid (Z.im.mul W.re)) := by
      simp only [complexRectNNWid_def, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im,
        realNNWid_sub, realNNWid_add]
    _ ≤ _ := add_le_add (add_le_add (realNNWid_mul_le Z.re W.re) (realNNWid_mul_le Z.im W.im))
        (add_le_add (realNNWid_mul_le Z.re W.im) (realNNWid_mul_le Z.im W.re))
    _ = complexRectNNMag Z * complexRectNNWid W + complexRectNNWid Z * complexRectNNMag W := by
      simp only [complexRectNNWid_def, complexRectNNMag_def]; ring

/-- Combined width subadditivity for `add` and `sub` together with the multiplication width bound
for `ComplexRectInterval`. -/
theorem complexRect_width_subadditive_mulBound (Z W : ComplexRectInterval) :
    complexRectNNWid (Z.add W) ≤ complexRectNNWid Z + complexRectNNWid W ∧
    complexRectNNWid (Z.sub W) ≤ complexRectNNWid Z + complexRectNNWid W ∧
    complexRectNNWid (Z.mul W) ≤
      complexRectNNMag Z * complexRectNNWid W + complexRectNNWid Z * complexRectNNMag W :=
  ⟨(complexRectNNWid_add Z W).le, (complexRectNNWid_sub Z W).le, complexRectNNWid_mul_le Z W⟩

/-- Two-sided Euclidean norm enclosure `(complexRectNNMig Z : ℝ) ≤ ‖z‖ ≤ (complexRectNNMag Z : ℝ)`
for any `z ∈ Z`. -/
theorem complexRectNNMig_le_norm_and_norm_le_mag {Z : ComplexRectInterval} {z : ℂ}
    (hz : Z.mem z) :
    (complexRectNNMig Z : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (complexRectNNMag Z : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [complexRectNNMig_coe]
    exact max_le (le_trans (realNNMig_le_abs_of_mem hz.1) (Complex.abs_re_le_norm z))
      (le_trans (realNNMig_le_abs_of_mem hz.2) (Complex.abs_im_le_norm z))
  · rw [complexRectNNMag_coe]
    exact le_trans (Complex.norm_le_abs_re_add_abs_im z)
      (add_le_add (Z.re.abs_le_of_mem hz.1) (Z.im.abs_le_of_mem hz.2))

/-- Complex rectangular mignitude vanishes iff `0 ∈ Z`. -/
theorem complexRectNNMig_eq_zero_iff (Z : ComplexRectInterval) :
    complexRectNNMig Z = 0 ↔ Z.mem 0 := by
  rw [complexRectNNMig_def, nnreal_max_eq_zero_iff, realNNMig_eq_zero_iff, realNNMig_eq_zero_iff,
    ComplexRectInterval.mem_def, Complex.zero_re, Complex.zero_im]

/-- Complex rectangular Hausdorff distance from a rectangle to itself is zero. -/
@[simp] theorem complexRectNNHausdorff_self (Z : ComplexRectInterval) :
    complexRectNNHausdorff Z Z = 0 := by simp [complexRectNNHausdorff_def]

/-- Complex rectangular Hausdorff distance vanishes iff the two rectangles are equal. -/
theorem complexRectNNHausdorff_eq_zero_iff (Z W : ComplexRectInterval) :
    complexRectNNHausdorff Z W = 0 ↔ Z = W := by
  rw [complexRectNNHausdorff_def, nnreal_max_eq_zero_iff, realNNHausdorff_eq_zero_iff,
    realNNHausdorff_eq_zero_iff]
  exact ⟨fun ⟨hre, him⟩ ↦ ComplexRectInterval.ext hre him, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Complex rectangular Hausdorff distance is symmetric. -/
theorem complexRectNNHausdorff_comm (Z W : ComplexRectInterval) :
    complexRectNNHausdorff Z W = complexRectNNHausdorff W Z := by
  simp only [complexRectNNHausdorff_def, realNNHausdorff_comm]

/-- Complex rectangular Hausdorff distance satisfies the triangle inequality. -/
theorem complexRectNNHausdorff_triangle (Z W U : ComplexRectInterval) :
    complexRectNNHausdorff Z U ≤ complexRectNNHausdorff Z W + complexRectNNHausdorff W U := by
  rw [complexRectNNHausdorff_def, complexRectNNHausdorff_def, complexRectNNHausdorff_def]
  exact max_le
    (le_trans (realNNHausdorff_triangle Z.re W.re U.re)
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans (realNNHausdorff_triangle Z.im W.im U.im)
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- `ofRealInterval` is an isometric embedding for the `NNReal` Hausdorff metrics. -/
@[simp] theorem complexRectNNHausdorff_ofRealInterval (I J : RealInterval) :
    complexRectNNHausdorff (ComplexRectInterval.ofRealInterval I)
      (ComplexRectInterval.ofRealInterval J) = realNNHausdorff I J := by
  simp [complexRectNNHausdorff_def]

/-- Complex rectangular Hausdorff distance is subadditive under addition. -/
theorem complexRectNNHausdorff_add_le (Z₁ Z₂ W₁ W₂ : ComplexRectInterval) :
    complexRectNNHausdorff (Z₁.add Z₂) (W₁.add W₂) ≤
      complexRectNNHausdorff Z₁ W₁ + complexRectNNHausdorff Z₂ W₂ := by
  rw [complexRectNNHausdorff_def, complexRectNNHausdorff_def, complexRectNNHausdorff_def]
  exact max_le
    (le_trans (realNNHausdorff_add_le Z₁.re Z₂.re W₁.re W₂.re)
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans (realNNHausdorff_add_le Z₁.im Z₂.im W₁.im W₂.im)
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Adding a perturbation `E` shifts `Z` in Hausdorff distance by at most `complexRectNNMag E`. -/
theorem complexRectNNHausdorff_add_right_le_mag (Z E : ComplexRectInterval) :
    complexRectNNHausdorff (Z.add E) Z ≤ complexRectNNMag E := by
  rw [complexRectNNHausdorff_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im,
    realNNHausdorff_add_right_eq_realNNMag, realNNHausdorff_add_right_eq_realNNMag,
    complexRectNNMag_def]
  exact max_le le_self_add le_add_self

/-- Disc-conversion radius bound: the circumscribing disc radius of `Z` is bounded by
`complexRectNNRad Z`. -/
theorem complexDiscNNRad_toComplexDisc_le (Z : ComplexRectInterval) :
    complexDiscNNRad Z.toComplexDisc ≤ complexRectNNRad Z := by
  change (complexDiscNNRad Z.toComplexDisc : ℝ) ≤ (complexRectNNRad Z : ℝ)
  rw [complexDiscNNRad_coe, complexRectNNRad_coe, ComplexRectInterval.toComplexDisc_rad]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg Z.re.rad_nonneg Z.im.rad_nonneg, by
    nlinarith [Z.re.rad_nonneg, Z.im.rad_nonneg]⟩

/-- Real-valued form of the disc-conversion radius bound. -/
theorem complexRect_toComplexDisc_rad_le (Z : ComplexRectInterval) :
    Z.toComplexDisc.rad ≤ (complexRectNNRad Z : ℝ) := by
  simpa only [complexDiscNNRad_coe] using
    NNReal.coe_le_coe.mpr (complexDiscNNRad_toComplexDisc_le Z)

/-- Disc magnitude is strictly multiplicative under Rump's complex disc multiplication. -/
theorem complexDiscNNMag_mul (D E : ComplexDiscInterval) :
    complexDiscNNMag (D.mul E) = complexDiscNNMag D * complexDiscNNMag E := by
  ext; simp only [complexDiscNNMag_coe, NNReal.coe_mul, ComplexDiscInterval.mul_mid,
    ComplexDiscInterval.mul_rad, norm_mul]; ring

/-- Submultiplicative complex disc product radius bound in `NNReal`. -/
theorem complexDiscNNRad_mul_le (D E : ComplexDiscInterval) :
    complexDiscNNRad (D.mul E) ≤
      complexDiscNNMag D * complexDiscNNRad E + complexDiscNNRad D * complexDiscNNMag E := by
  change (complexDiscNNRad (D.mul E) : ℝ) ≤
    (complexDiscNNMag D : ℝ) * (complexDiscNNRad E : ℝ) +
    (complexDiscNNRad D : ℝ) * (complexDiscNNMag E : ℝ)
  simp only [complexDiscNNRad_coe, complexDiscNNMag_coe, ComplexDiscInterval.mul_rad]
  nlinarith [D.rad_nonneg, E.rad_nonneg]

/-! ### Section 4: Midpoint-Radius `ℝ≥0` Bidirectional Equivalence -/

/-- Bidirectional equivalence between `ComplexRectInterval` and midpoint-radius triples
`ℂ × (NNReal × NNReal)`. -/
def complexRectMidpointRadiusNNRealEquiv : ComplexRectInterval ≃ ℂ × (NNReal × NNReal) where
  toFun Z := (complexRectMid Z, (realNNRad Z.re, realNNRad Z.im))
  invFun p :=
    ⟨RealInterval.ofMidRad p.1.re p.2.1 p.2.1.coe_nonneg,
     RealInterval.ofMidRad p.1.im p.2.2 p.2.2.coe_nonneg⟩
  left_inv Z := by
    ext
    · simpa only [complexRectMid_re, realNNRad_coe, RealInterval.ofMidRad_lo] using
        Z.re.lo_eq_mid_sub_rad.symm
    · simpa only [complexRectMid_re, realNNRad_coe, RealInterval.ofMidRad_hi] using
        Z.re.hi_eq_mid_add_rad.symm
    · simpa only [complexRectMid_im, realNNRad_coe, RealInterval.ofMidRad_lo] using
        Z.im.lo_eq_mid_sub_rad.symm
    · simpa only [complexRectMid_im, realNNRad_coe, RealInterval.ofMidRad_hi] using
        Z.im.hi_eq_mid_add_rad.symm
  right_inv := fun ⟨m, r₁, r₂⟩ ↦ Prod.ext (Complex.ext (by simp) (by simp))
    (Prod.ext (realNNRad_ofMidRad m.re r₁) (realNNRad_ofMidRad m.im r₂))

/-- Definitional formula for `complexRectMidpointRadiusNNRealEquiv`. -/
theorem complexRectMidpointRadiusNNRealEquiv_def (Z : ComplexRectInterval) :
    complexRectMidpointRadiusNNRealEquiv Z =
      (complexRectMid Z, (realNNRad Z.re, realNNRad Z.im)) := by
  unfold complexRectMidpointRadiusNNRealEquiv; rfl

/-- Forward application of `complexRectMidpointRadiusNNRealEquiv`. -/
@[simp] theorem complexRectMidpointRadiusNNRealEquiv_apply (Z : ComplexRectInterval) :
    complexRectMidpointRadiusNNRealEquiv Z =
      (complexRectMid Z, (realNNRad Z.re, realNNRad Z.im)) :=
  complexRectMidpointRadiusNNRealEquiv_def Z

/-- Inverse application of `complexRectMidpointRadiusNNRealEquiv`. -/
@[simp] theorem complexRectMidpointRadiusNNRealEquiv_symm_apply (m : ℂ) (r₁ r₂ : NNReal) :
    complexRectMidpointRadiusNNRealEquiv.symm (m, (r₁, r₂)) =
      ⟨RealInterval.ofMidRad m.re r₁ r₁.coe_nonneg,
       RealInterval.ofMidRad m.im r₂ r₂.coe_nonneg⟩ := by
  unfold complexRectMidpointRadiusNNRealEquiv; rfl

/-- Membership characterization for a rectangle constructed from midpoint-radius coordinates. -/
theorem complexRect_mem_midpointRadius_symm_iff (m : ℂ) (r₁ r₂ : NNReal) (z : ℂ) :
    (complexRectMidpointRadiusNNRealEquiv.symm (m, (r₁, r₂))).mem z ↔
      |z.re - m.re| ≤ (r₁ : ℝ) ∧ |z.im - m.im| ≤ (r₂ : ℝ) := by
  rw [complexRectMidpointRadiusNNRealEquiv_symm_apply, ComplexRectInterval.mem_mk,
    RealInterval.mem_ofMidRad_iff, RealInterval.mem_ofMidRad_iff]

/-- Membership characterization of `Z` in terms of `complexRectMidpointRadiusNNRealEquiv Z`. -/
theorem complexRect_mem_iff_midpointRadius (Z : ComplexRectInterval) (z : ℂ) :
    Z.mem z ↔
      |z.re - (complexRectMidpointRadiusNNRealEquiv Z).1.re| ≤
          ((complexRectMidpointRadiusNNRealEquiv Z).2.1 : ℝ) ∧
      |z.im - (complexRectMidpointRadiusNNRealEquiv Z).1.im| ≤
          ((complexRectMidpointRadiusNNRealEquiv Z).2.2 : ℝ) := by
  rw [complexRectMidpointRadiusNNRealEquiv_apply, ComplexRectInterval.mem_def,
    RealInterval.mem_iff_abs_sub_mid_le_rad, RealInterval.mem_iff_abs_sub_mid_le_rad,
    complexRectMid_re, complexRectMid_im, realNNRad_coe, realNNRad_coe]

/-- Width identity for a rectangle constructed from midpoint-radius coordinates. -/
theorem complexRect_width_midpointRadius_symm (m : ℂ) (r₁ r₂ : NNReal) :
    complexRectNNWid (complexRectMidpointRadiusNNRealEquiv.symm (m, (r₁, r₂))) =
      2 * (r₁ + r₂) := by
  rw [complexRectNNWid_eq_two_mul_rad, complexRectNNRad_def,
    complexRectMidpointRadiusNNRealEquiv_symm_apply, realNNRad_ofMidRad, realNNRad_ofMidRad]

/-- Width of `Z` in terms of the radius coordinates of `complexRectMidpointRadiusNNRealEquiv`. -/
theorem complexRect_width_eq_two_mul_midpointRadius (Z : ComplexRectInterval) :
    complexRectNNWid Z =
      2 * ((complexRectMidpointRadiusNNRealEquiv Z).2.1 +
        (complexRectMidpointRadiusNNRealEquiv Z).2.2) := by
  rw [complexRectMidpointRadiusNNRealEquiv_apply, complexRectNNWid_eq_two_mul_rad,
    complexRectNNRad_def]

/-- Exact transport of addition across `complexRectMidpointRadiusNNRealEquiv`. -/
theorem complexRectMidpointRadiusNNRealEquiv_add (Z W : ComplexRectInterval) :
    complexRectMidpointRadiusNNRealEquiv (Z.add W) =
      ((complexRectMidpointRadiusNNRealEquiv Z).1 + (complexRectMidpointRadiusNNRealEquiv W).1,
       ((complexRectMidpointRadiusNNRealEquiv Z).2.1 +
          (complexRectMidpointRadiusNNRealEquiv W).2.1,
        (complexRectMidpointRadiusNNRealEquiv Z).2.2 +
          (complexRectMidpointRadiusNNRealEquiv W).2.2)) := by
  simp only [complexRectMidpointRadiusNNRealEquiv_apply, complexRectMid_add,
    ComplexRectInterval.add_re, ComplexRectInterval.add_im, realNNRad_add]

/-- Exact transport of negation across `complexRectMidpointRadiusNNRealEquiv`. -/
theorem complexRectMidpointRadiusNNRealEquiv_neg (Z : ComplexRectInterval) :
    complexRectMidpointRadiusNNRealEquiv Z.neg =
      (-(complexRectMidpointRadiusNNRealEquiv Z).1,
       (complexRectMidpointRadiusNNRealEquiv Z).2) := by
  simp only [complexRectMidpointRadiusNNRealEquiv_apply, complexRectMid_neg,
    ComplexRectInterval.neg_re, ComplexRectInterval.neg_im, realNNRad_neg]

/-- Exact transport of conjugation across `complexRectMidpointRadiusNNRealEquiv`. -/
theorem complexRectMidpointRadiusNNRealEquiv_conj (Z : ComplexRectInterval) :
    complexRectMidpointRadiusNNRealEquiv Z.conj =
      (starRingEnd ℂ (complexRectMidpointRadiusNNRealEquiv Z).1,
       (complexRectMidpointRadiusNNRealEquiv Z).2) := by
  simp only [complexRectMidpointRadiusNNRealEquiv_apply, complexRectMid_conj,
    ComplexRectInterval.conj_re, ComplexRectInterval.conj_im, realNNRad_neg]

/-! ### Section 5: Centered Form Enclosures & `O(w²)` Quadratic Convergence for Polynomials -/

/-- Centered perturbation rectangle `Z - singleton (mid Z)` around the origin. -/
def centeredDelta (Z : ComplexRectInterval) : ComplexRectInterval :=
  Z.sub (ComplexRectInterval.singleton (complexRectMid Z))

/-- Definitional formula for `centeredDelta`. -/
theorem centeredDelta_def (Z : ComplexRectInterval) :
    centeredDelta Z = Z.sub (ComplexRectInterval.singleton (complexRectMid Z)) := by
  unfold centeredDelta; rfl

/-- Real-part interval of `centeredDelta Z`. -/
@[simp] theorem centeredDelta_re (Z : ComplexRectInterval) :
    (centeredDelta Z).re = Z.re.sub (RealInterval.singleton Z.re.mid) := by
  rw [centeredDelta_def, ComplexRectInterval.sub_re, ComplexRectInterval.singleton_re,
    complexRectMid_re]

/-- Imaginary-part interval of `centeredDelta Z`. -/
@[simp] theorem centeredDelta_im (Z : ComplexRectInterval) :
    (centeredDelta Z).im = Z.im.sub (RealInterval.singleton Z.im.mid) := by
  rw [centeredDelta_def, ComplexRectInterval.sub_im, ComplexRectInterval.singleton_im,
    complexRectMid_im]

/-- The midpoint of `centeredDelta Z` is identically `0`. -/
@[simp] theorem centeredDelta_mid (Z : ComplexRectInterval) :
    complexRectMid (centeredDelta Z) = 0 := by
  rw [centeredDelta_def, complexRectMid_sub, complexRectMid_singleton, sub_self]

/-- The width of `centeredDelta Z` equals the width of `Z`. -/
@[simp] theorem centeredDelta_wid (Z : ComplexRectInterval) :
    complexRectNNWid (centeredDelta Z) = complexRectNNWid Z := by
  rw [centeredDelta_def, complexRectNNWid_sub, complexRectNNWid_singleton, add_zero]

/-- The magnitude of `centeredDelta Z` equals the radius of `Z`. -/
@[simp] theorem centeredDelta_mag (Z : ComplexRectInterval) :
    complexRectNNMag (centeredDelta Z) = complexRectNNRad Z := by
  ext; rw [complexRectNNMag_def, complexRectNNRad_def, NNReal.coe_add, NNReal.coe_add,
    realNNMag_coe_eq_abs_mid_add_rad, realNNMag_coe_eq_abs_mid_add_rad,
    centeredDelta_re, centeredDelta_im, RealInterval.mid_sub, RealInterval.mid_sub,
    RealInterval.rad_sub, RealInterval.rad_sub, RealInterval.mid_singleton,
    RealInterval.mid_singleton, RealInterval.rad_singleton, RealInterval.rad_singleton,
    sub_self, sub_self, abs_zero, zero_add, add_zero, zero_add, add_zero,
    realNNRad_coe, realNNRad_coe]

/-- Soundness of centering: `z ∈ Z` implies `z - mid Z ∈ centeredDelta Z`. -/
theorem centeredDelta_mem {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) :
    (centeredDelta Z).mem (z - complexRectMid Z) := by
  rw [centeredDelta_def]
  exact ComplexRectInterval.mem_sub hz ((ComplexRectInterval.mem_singleton _ _).mpr rfl)

/-- Recombining `singleton (mid Z)` with `centeredDelta Z` recovers `Z` identically. -/
@[simp] theorem centeredDelta_add_singleton_mid (Z : ComplexRectInterval) :
    (ComplexRectInterval.singleton (complexRectMid Z)).add (centeredDelta Z) = Z := by
  ext <;> simp [RealInterval.add_lo, RealInterval.add_hi, RealInterval.sub_lo, RealInterval.sub_hi]

/-- First-order linearization `m_Z m_W + m_Z Δ_W + m_W Δ_Z` of centered multiplication. -/
def centeredMulLinear (Z W : ComplexRectInterval) : ComplexRectInterval :=
  let mZ := ComplexRectInterval.singleton (complexRectMid Z)
  let mW := ComplexRectInterval.singleton (complexRectMid W)
  ((mZ.mul mW).add (mZ.mul (centeredDelta W))).add (mW.mul (centeredDelta Z))

/-- Definitional formula for `centeredMulLinear`. -/
theorem centeredMulLinear_def (Z W : ComplexRectInterval) :
    centeredMulLinear Z W =
      (((ComplexRectInterval.singleton (complexRectMid Z)).mul
          (ComplexRectInterval.singleton (complexRectMid W))).add
        ((ComplexRectInterval.singleton (complexRectMid Z)).mul (centeredDelta W))).add
        ((ComplexRectInterval.singleton (complexRectMid W)).mul (centeredDelta Z)) := by
  unfold centeredMulLinear; rfl

/-- Centered multiplication enclosure `m_Z m_W + m_Z Δ_W + m_W Δ_Z + Δ_Z Δ_W`. -/
def centeredMul (Z W : ComplexRectInterval) : ComplexRectInterval :=
  (centeredMulLinear Z W).add ((centeredDelta Z).mul (centeredDelta W))

/-- Definitional formula for `centeredMul`. -/
theorem centeredMul_def (Z W : ComplexRectInterval) :
    centeredMul Z W = (centeredMulLinear Z W).add ((centeredDelta Z).mul (centeredDelta W)) := by
  unfold centeredMul; rfl

/-- Soundness of centered multiplication: `z ∈ Z` and `w ∈ W` imply `z * w ∈ centeredMul Z W`. -/
theorem centeredMul_mem {Z W : ComplexRectInterval} {z w : ℂ}
    (hz : Z.mem z) (hw : W.mem w) : (centeredMul Z W).mem (z * w) := by
  rw [show z * w = ((complexRectMid Z * complexRectMid W +
      complexRectMid Z * (w - complexRectMid W)) +
      complexRectMid W * (z - complexRectMid Z)) +
      (z - complexRectMid Z) * (w - complexRectMid W) by ring,
    centeredMul_def, centeredMulLinear_def]
  have hmZ := (ComplexRectInterval.mem_singleton (complexRectMid Z) _).mpr rfl
  have hmW := (ComplexRectInterval.mem_singleton (complexRectMid W) _).mpr rfl
  exact ComplexRectInterval.mem_add
    (ComplexRectInterval.mem_add
      (ComplexRectInterval.mem_add (ComplexRectInterval.mem_mul hmZ hmW)
        (ComplexRectInterval.mem_mul hmZ (centeredDelta_mem hw)))
      (ComplexRectInterval.mem_mul hmW (centeredDelta_mem hz)))
    (ComplexRectInterval.mem_mul (centeredDelta_mem hz) (centeredDelta_mem hw))

/-- Quadratic bound on the width of the centered remainder product `Δ_Z Δ_W`. -/
theorem centeredDelta_mul_wid_le (Z W : ComplexRectInterval) :
    complexRectNNWid ((centeredDelta Z).mul (centeredDelta W)) ≤
      complexRectNNWid Z * complexRectNNWid W := by
  have h := complexRectNNWid_mul_le (centeredDelta Z) (centeredDelta W)
  rw [centeredDelta_mag, centeredDelta_mag, centeredDelta_wid, centeredDelta_wid] at h
  have h2 : (2 : NNReal) * (complexRectNNRad Z * complexRectNNWid W +
      complexRectNNWid Z * complexRectNNRad W) =
      (2 : NNReal) * (complexRectNNWid Z * complexRectNNWid W) := by
    rw [mul_add, ← mul_assoc, ← complexRectNNWid_eq_two_mul_rad,
      show (2 : NNReal) * (complexRectNNWid Z * complexRectNNRad W) =
        complexRectNNWid Z * (2 * complexRectNNRad W) by ring,
      ← complexRectNNWid_eq_two_mul_rad]; ring
  exact (mul_left_cancel₀ (by norm_num : (2 : NNReal) ≠ 0) h2) ▸ h

/-- Excess-width bound for centered multiplication. -/
theorem centeredMul_wid_le (Z W : ComplexRectInterval) :
    complexRectNNWid (centeredMul Z W) ≤
      complexRectNNWid (centeredMulLinear Z W) + complexRectNNWid Z * complexRectNNWid W := by
  rw [centeredMul_def, complexRectNNWid_add]
  exact add_le_add_right (centeredDelta_mul_wid_le Z W) _

/-- Truncated-difference form of the quadratic excess-width bound for centered multiplication. -/
theorem centeredMul_excess_wid_le (Z W : ComplexRectInterval) :
    complexRectNNWid (centeredMul Z W) - complexRectNNWid (centeredMulLinear Z W) ≤
      complexRectNNWid Z * complexRectNNWid W :=
  tsub_le_iff_left.mpr (centeredMul_wid_le Z W)

/-- Horner evaluation of a complex polynomial given by little-endian coefficient list `coeffs`. -/
def evalComplexPoly : List ℂ → ℂ → ℂ
  | [], _ => 0
  | a :: as, z => a + z * evalComplexPoly as z

/-- Evaluation of the zero polynomial `[]`. -/
@[simp] theorem evalComplexPoly_nil (z : ℂ) : evalComplexPoly [] z = 0 := by rfl

/-- Horner recurrence for `evalComplexPoly (a :: as) z`. -/
@[simp] theorem evalComplexPoly_cons (a : ℂ) (as : List ℂ) (z : ℂ) :
    evalComplexPoly (a :: as) z = a + z * evalComplexPoly as z := by rfl

/-- Recursive Taylor split `(p(m), p'(m), R)` of a complex polynomial around center `m` with
perturbation enclosure `Δ`, satisfying `p(m + δ) = p₀ + p₁ δ + r δ²` for some `r ∈ R`. -/
def taylorLinearAndRem : List ℂ → ℂ → ComplexRectInterval → ℂ × ℂ × ComplexRectInterval
  | [], _, _ => (0, 0, ComplexRectInterval.singleton 0)
  | a :: as, m, Δ =>
    let q := taylorLinearAndRem as m Δ
    (a + m * q.1, q.1 + m * q.2.1,
      (ComplexRectInterval.singleton q.2.1).add
        (((ComplexRectInterval.singleton m).add Δ).mul q.2.2))

/-- Base case of `taylorLinearAndRem` on the empty coefficient list. -/
@[simp] theorem taylorLinearAndRem_nil (m : ℂ) (Δ : ComplexRectInterval) :
    taylorLinearAndRem [] m Δ = (0, 0, ComplexRectInterval.singleton 0) := by rfl

/-- Recursive step of `taylorLinearAndRem` on `a :: as`. -/
@[simp] theorem taylorLinearAndRem_cons (a : ℂ) (as : List ℂ) (m : ℂ) (Δ : ComplexRectInterval) :
    taylorLinearAndRem (a :: as) m Δ =
      let q := taylorLinearAndRem as m Δ
      (a + m * q.1, q.1 + m * q.2.1,
        (ComplexRectInterval.singleton q.2.1).add
          (((ComplexRectInterval.singleton m).add Δ).mul q.2.2)) := by rfl

/-- Exact second-order Taylor remainder soundness for `taylorLinearAndRem`. -/
theorem taylorLinearAndRem_sound (coeffs : List ℂ) (m : ℂ) (Δ : ComplexRectInterval)
    {δ : ℂ} (hδ : Δ.mem δ) :
    ∃ r : ℂ, (taylorLinearAndRem coeffs m Δ).2.2.mem r ∧
      evalComplexPoly coeffs (m + δ) =
        (taylorLinearAndRem coeffs m Δ).1 + (taylorLinearAndRem coeffs m Δ).2.1 * δ +
          r * (δ * δ) := by
  induction coeffs with
  | nil => exact ⟨0, by rw [taylorLinearAndRem_nil]
                        exact (ComplexRectInterval.mem_singleton 0 0).mpr rfl, by simp⟩
  | cons a as ih =>
    obtain ⟨rQ, hrQ_mem, hrQ_eq⟩ := ih
    set q := taylorLinearAndRem as m Δ
    refine ⟨q.2.1 + (m + δ) * rQ, ?_, ?_⟩
    · rw [taylorLinearAndRem_cons]
      exact ComplexRectInterval.mem_add ((ComplexRectInterval.mem_singleton q.2.1 _).mpr rfl)
        (ComplexRectInterval.mem_mul
          (ComplexRectInterval.mem_add ((ComplexRectInterval.mem_singleton m _).mpr rfl) hδ)
          hrQ_mem)
    · rw [evalComplexPoly_cons, hrQ_eq, taylorLinearAndRem_cons]; dsimp only; ring

/-- First-order centered linearization `p(m) + p'(m) Δ` of a complex polynomial on `Z`. -/
def complexRectLinearPoly (coeffs : List ℂ) (Z : ComplexRectInterval) : ComplexRectInterval :=
  let t := taylorLinearAndRem coeffs (complexRectMid Z) (centeredDelta Z)
  (ComplexRectInterval.singleton t.1).add
    ((ComplexRectInterval.singleton t.2.1).mul (centeredDelta Z))

/-- Definitional formula for `complexRectLinearPoly`. -/
theorem complexRectLinearPoly_def (coeffs : List ℂ) (Z : ComplexRectInterval) :
    complexRectLinearPoly coeffs Z =
      let t := taylorLinearAndRem coeffs (complexRectMid Z) (centeredDelta Z)
      (ComplexRectInterval.singleton t.1).add
        ((ComplexRectInterval.singleton t.2.1).mul (centeredDelta Z)) := by
  unfold complexRectLinearPoly; rfl

/-- Second-order centered polynomial enclosure `p(m) + p'(m) Δ + R Δ²` on `Z`. -/
def complexRectCenteredPoly (coeffs : List ℂ) (Z : ComplexRectInterval) : ComplexRectInterval :=
  let Δ := centeredDelta Z
  let R := (taylorLinearAndRem coeffs (complexRectMid Z) Δ).2.2
  (complexRectLinearPoly coeffs Z).add (R.mul (Δ.mul Δ))

/-- Definitional formula for `complexRectCenteredPoly`. -/
theorem complexRectCenteredPoly_def (coeffs : List ℂ) (Z : ComplexRectInterval) :
    complexRectCenteredPoly coeffs Z =
      (complexRectLinearPoly coeffs Z).add
        ((taylorLinearAndRem coeffs (complexRectMid Z) (centeredDelta Z)).2.2.mul
          ((centeredDelta Z).mul (centeredDelta Z))) := by
  unfold complexRectCenteredPoly; rfl

/-- Soundness of the centered polynomial enclosure: `z ∈ Z` implies
`evalComplexPoly coeffs z ∈ complexRectCenteredPoly coeffs Z`. -/
theorem mem_complexRectCenteredPoly (coeffs : List ℂ) {Z : ComplexRectInterval} {z : ℂ}
    (hz : Z.mem z) :
    (complexRectCenteredPoly coeffs Z).mem (evalComplexPoly coeffs z) := by
  set m := complexRectMid Z; set Δ := centeredDelta Z
  have hδ : Δ.mem (z - m) := centeredDelta_mem hz
  obtain ⟨r, hr_mem, hr_eq⟩ := taylorLinearAndRem_sound coeffs m Δ hδ
  rw [show z = m + (z - m) by ring, hr_eq, complexRectCenteredPoly_def, complexRectLinearPoly_def]
  exact ComplexRectInterval.mem_add
    (ComplexRectInterval.mem_add ((ComplexRectInterval.mem_singleton _ _).mpr rfl)
      (ComplexRectInterval.mem_mul ((ComplexRectInterval.mem_singleton _ _).mpr rfl) hδ))
    (ComplexRectInterval.mem_mul hr_mem (ComplexRectInterval.mem_mul hδ hδ))

private lemma centeredDelta_sq_mag_le (Z : ComplexRectInterval) :
    complexRectNNMag ((centeredDelta Z).mul (centeredDelta Z)) ≤ (complexRectNNWid Z) ^ 2 := by
  calc complexRectNNMag ((centeredDelta Z).mul (centeredDelta Z))
        ≤ complexRectNNMag (centeredDelta Z) * complexRectNNMag (centeredDelta Z) :=
        complexRectNNMag_mul_le _ _
    _ = complexRectNNRad Z * complexRectNNRad Z := by rw [centeredDelta_mag]
    _ ≤ complexRectNNWid Z * complexRectNNWid Z :=
        mul_le_mul' (complexRectNNRad_le_wid Z) (complexRectNNRad_le_wid Z)
    _ = (complexRectNNWid Z) ^ 2 := (sq _).symm

/-- Excess-width `O(w²)` convergence bound for centered complex polynomial evaluation. -/
theorem complexRectCenteredPoly_wid_le (coeffs : List ℂ) (Z : ComplexRectInterval) :
    let R := (taylorLinearAndRem coeffs (complexRectMid Z) (centeredDelta Z)).2.2
    complexRectNNWid (complexRectCenteredPoly coeffs Z) ≤
      complexRectNNWid (complexRectLinearPoly coeffs Z) +
        (complexRectNNWid R + complexRectNNMag R) * (complexRectNNWid Z) ^ 2 := by
  dsimp only; set Δ := centeredDelta Z
  set R := (taylorLinearAndRem coeffs (complexRectMid Z) Δ).2.2
  rw [complexRectCenteredPoly_def, complexRectNNWid_add]
  refine add_le_add_right ?_ _
  calc complexRectNNWid (R.mul (Δ.mul Δ))
        ≤ complexRectNNMag R * complexRectNNWid (Δ.mul Δ) +
          complexRectNNWid R * complexRectNNMag (Δ.mul Δ) := complexRectNNWid_mul_le R (Δ.mul Δ)
    _ ≤ complexRectNNMag R * (complexRectNNWid Z) ^ 2 +
        complexRectNNWid R * (complexRectNNWid Z) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (by rw [sq]; exact centeredDelta_mul_wid_le Z Z)
          (by positivity)) (mul_le_mul_of_nonneg_left (centeredDelta_sq_mag_le Z) (by positivity))
    _ = (complexRectNNWid R + complexRectNNMag R) * (complexRectNNWid Z) ^ 2 := by ring

/-- Hausdorff `O(w²)` convergence bound between centered polynomial evaluation and its
first-order linearization. -/
theorem complexRectCenteredPoly_hausdorff_le (coeffs : List ℂ) (Z : ComplexRectInterval) :
    let R := (taylorLinearAndRem coeffs (complexRectMid Z) (centeredDelta Z)).2.2
    complexRectNNHausdorff (complexRectCenteredPoly coeffs Z) (complexRectLinearPoly coeffs Z) ≤
      complexRectNNMag R * (complexRectNNWid Z) ^ 2 := by
  dsimp only; set Δ := centeredDelta Z
  set R := (taylorLinearAndRem coeffs (complexRectMid Z) Δ).2.2
  rw [complexRectCenteredPoly_def]
  calc complexRectNNHausdorff ((complexRectLinearPoly coeffs Z).add (R.mul (Δ.mul Δ)))
          (complexRectLinearPoly coeffs Z)
        ≤ complexRectNNMag (R.mul (Δ.mul Δ)) := complexRectNNHausdorff_add_right_le_mag _ _
    _ ≤ complexRectNNMag R * complexRectNNMag (Δ.mul Δ) := complexRectNNMag_mul_le R (Δ.mul Δ)
    _ ≤ complexRectNNMag R * (complexRectNNWid Z) ^ 2 :=
        mul_le_mul_of_nonneg_left (centeredDelta_sq_mag_le Z) (by positivity)

private lemma complexRectNNMag_singleton_add_le (z w : ℂ) :
    complexRectNNMag (ComplexRectInterval.singleton (z + w)) ≤
      complexRectNNMag (ComplexRectInterval.singleton z) +
        complexRectNNMag (ComplexRectInterval.singleton w) := by
  rw [show ComplexRectInterval.singleton (z + w) =
      (ComplexRectInterval.singleton z).add (ComplexRectInterval.singleton w) by
    ext <;> simp [Complex.add_re, Complex.add_im]]
  exact complexRectNNMag_add_le _ _

private lemma complexRectNNMag_singleton_mul_le (z w : ℂ) :
    complexRectNNMag (ComplexRectInterval.singleton (z * w)) ≤
      complexRectNNMag (ComplexRectInterval.singleton z) *
        complexRectNNMag (ComplexRectInterval.singleton w) := by
  rw [← complexRect_singleton_mul_singleton]; exact complexRectNNMag_mul_le _ _

private lemma taylorLinearAndRem_uniform_bounds (coeffs : List ℂ) (M : NNReal) :
    ∃ B₀ B₁ B_R : NNReal, ∀ (m : ℂ) (Δ : ComplexRectInterval),
      complexRectNNMag (ComplexRectInterval.singleton m) ≤ M →
      complexRectNNMag ((ComplexRectInterval.singleton m).add Δ) ≤ M →
      complexRectNNMag (ComplexRectInterval.singleton (taylorLinearAndRem coeffs m Δ).1) ≤ B₀ ∧
      complexRectNNMag (ComplexRectInterval.singleton (taylorLinearAndRem coeffs m Δ).2.1) ≤ B₁ ∧
      complexRectNNMag (taylorLinearAndRem coeffs m Δ).2.2 ≤ B_R := by
  induction coeffs with
  | nil =>
    have h0 : complexRectNNMag (ComplexRectInterval.singleton 0) = 0 := by ext; simp
    exact ⟨0, 0, 0, fun _ _ _ _ ↦ ⟨h0.le, h0.le, h0.le⟩⟩
  | cons a as ih =>
    obtain ⟨B₀, B₁, B_R, hB⟩ := ih
    refine ⟨complexRectNNMag (ComplexRectInterval.singleton a) + M * B₀,
      B₀ + M * B₁, B₁ + M * B_R, fun m Δ hm hS ↦ ?_⟩
    obtain ⟨hq0, hq1, hqR⟩ := hB m Δ hm hS; simp only [taylorLinearAndRem_cons]
    exact ⟨le_trans (complexRectNNMag_singleton_add_le a _)
        (add_le_add_right (le_trans (complexRectNNMag_singleton_mul_le m _)
          (mul_le_mul' hm hq0)) _),
      le_trans (complexRectNNMag_singleton_add_le _ _)
        (add_le_add hq0 (le_trans (complexRectNNMag_singleton_mul_le m _) (mul_le_mul' hm hq1))),
      le_trans (complexRectNNMag_add_le _ _)
        (add_le_add hq1 (le_trans (complexRectNNMag_mul_le _ _) (mul_le_mul' hS hqR)))⟩

/-- Uniform `O(w²)` quadratic convergence bound for centered complex polynomial evaluation over
every bounded domain `complexRectNNMag Z ≤ M`. -/
theorem complexRectCenteredPoly_uniform_quad_bound (coeffs : List ℂ) (M : NNReal) :
    ∃ C : NNReal, ∀ Z : ComplexRectInterval, complexRectNNMag Z ≤ M →
      complexRectNNWid (complexRectCenteredPoly coeffs Z) ≤
          complexRectNNWid (complexRectLinearPoly coeffs Z) + C * (complexRectNNWid Z) ^ 2 ∧
      complexRectNNHausdorff (complexRectCenteredPoly coeffs Z)
          (complexRectLinearPoly coeffs Z) ≤ C * (complexRectNNWid Z) ^ 2 := by
  obtain ⟨_, _, B_R, hB⟩ := taylorLinearAndRem_uniform_bounds coeffs M
  refine ⟨3 * B_R, fun Z hZM ↦ ?_⟩
  set R := (taylorLinearAndRem coeffs (complexRectMid Z) (centeredDelta Z)).2.2
  have hR : complexRectNNMag R ≤ B_R :=
    (hB (complexRectMid Z) (centeredDelta Z) (le_trans (complexRectNNMag_singleton_mid_le Z) hZM)
      (by simpa only [centeredDelta_add_singleton_mid] using hZM)).2.2
  have hR_sum : complexRectNNWid R + complexRectNNMag R ≤ 3 * B_R := by
    calc complexRectNNWid R + complexRectNNMag R
          ≤ 2 * complexRectNNMag R + complexRectNNMag R :=
          add_le_add_left (complexRectNNWid_le_two_mul_mag R) _
      _ = 3 * complexRectNNMag R := by ring
      _ ≤ 3 * B_R := mul_le_mul_of_nonneg_left hR (by positivity)
  have hR_le_3 : complexRectNNMag R ≤ 3 * B_R :=
    le_trans hR (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by norm_num : (1 : NNReal) ≤ 3) (by positivity))
  exact ⟨le_trans (complexRectCenteredPoly_wid_le coeffs Z)
      (add_le_add_right (mul_le_mul_of_nonneg_right hR_sum (by positivity)) _),
    le_trans (complexRectCenteredPoly_hausdorff_le coeffs Z)
      (mul_le_mul_of_nonneg_right hR_le_3 (by positivity))⟩

/-! ### Section 6: Non-Vacuity & Separation Witnesses -/

/-- Concrete non-vacuity and zero-separation witness for a dyadic rational complex rectangle
enclosing `⟨√2, 5/16⟩`. -/
private theorem sqrtTwoDyadic_complexRect_witness :
    let Z : ComplexRectInterval :=
      (⟨⟨45 / 32, 46 / 32, by norm_num⟩, ⟨1 / 4, 3 / 8, by norm_num⟩⟩ :
        RatComplexRect).toComplexRectInterval
    Z.mem ⟨Real.sqrt 2, 5 / 16⟩ ∧
    complexRectNNWid Z = (5 / 32 : NNReal) ∧
    0 < complexRectNNMig Z ∧
    (Z.mul Z).mem (⟨Real.sqrt 2, 5 / 16⟩ * ⟨Real.sqrt 2, 5 / 16⟩) ∧
    ¬ Z.mem (0 : ℂ) := by
  intro Z
  have hmem : Z.mem ⟨Real.sqrt 2, 5 / 16⟩ := by
    rw [ComplexRectInterval.mem_def, RealInterval.mem_def, RealInterval.mem_def]
    refine ⟨?_, by simp only [Z, RatComplexRect.toComplexRectInterval_im,
      RealInterval.ofRatInterval_lo, RealInterval.ofRatInterval_hi]; norm_num⟩
    have hlo : (45 / 32 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hhi : Real.sqrt 2 ≤ (46 / 32 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa [Z, RatComplexRect.toComplexRectInterval_re, RealInterval.ofRatInterval_lo,
      RealInterval.ofRatInterval_hi] using And.intro hlo hhi
  have hwid : complexRectNNWid Z = (5 / 32 : NNReal) := by
    ext; simp only [Z, complexRectNNWid_coe, RealInterval.wid_def,
      RatComplexRect.toComplexRectInterval_re, RatComplexRect.toComplexRectInterval_im,
      RealInterval.ofRatInterval_lo, RealInterval.ofRatInterval_hi]; norm_num
  have hmig : 0 < complexRectNNMig Z := by
    change (0 : ℝ) < (complexRectNNMig Z : ℝ); rw [complexRectNNMig_coe]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < (45 / 32 : ℝ))
      (le_trans ?_ (le_max_left _ _))
    rw [RealInterval.abs_lo]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [Z, RatComplexRect.toComplexRectInterval_re, RealInterval.ofRatInterval_lo]; norm_num
  exact ⟨hmem, hwid, hmig, ComplexRectInterval.mem_mul hmem hmem,
    by rw [← complexRectNNMig_eq_zero_iff]; exact ne_of_gt hmig⟩

/-- Concrete quadratic centered-form excess-width and Hausdorff witness for `p(z) = z²` on the
dyadic rectangle `[1, 9/8] × [0, 1/8]`. -/
private theorem complexRectCenteredPoly_quad_excess_witness :
    let Z : ComplexRectInterval :=
      (⟨⟨1, 9 / 8, by norm_num⟩, ⟨0, 1 / 8, by norm_num⟩⟩ :
        RatComplexRect).toComplexRectInterval
    (complexRectCenteredPoly [0, 0, 1] Z).mem (evalComplexPoly [0, 0, 1] ⟨17 / 16, 1 / 16⟩) ∧
    complexRectNNWid Z = (1 / 4 : NNReal) ∧
    complexRectNNWid (complexRectCenteredPoly [0, 0, 1] Z) ≤
      complexRectNNWid (complexRectLinearPoly [0, 0, 1] Z) + (1 / 16 : NNReal) ∧
    complexRectNNHausdorff (complexRectCenteredPoly [0, 0, 1] Z)
      (complexRectLinearPoly [0, 0, 1] Z) ≤ (1 / 16 : NNReal) := by
  intro Z
  have hmem : Z.mem ⟨17 / 16, 1 / 16⟩ := by
    rw [ComplexRectInterval.mem_def, RealInterval.mem_def, RealInterval.mem_def]
    simp only [Z, RatComplexRect.toComplexRectInterval_re,
      RatComplexRect.toComplexRectInterval_im, RealInterval.ofRatInterval_lo,
      RealInterval.ofRatInterval_hi]; norm_num
  have hwid : complexRectNNWid Z = (1 / 4 : NNReal) := by
    ext; simp only [Z, complexRectNNWid_coe, RealInterval.wid_def,
      RatComplexRect.toComplexRectInterval_re, RatComplexRect.toComplexRectInterval_im,
      RealInterval.ofRatInterval_lo, RealInterval.ofRatInterval_hi]; norm_num
  have hR_eq :
      (taylorLinearAndRem [0, 0, 1] (complexRectMid Z) (centeredDelta Z)).2.2 =
        ComplexRectInterval.singleton 1 := by
    simp only [taylorLinearAndRem_cons, taylorLinearAndRem_nil, mul_zero, add_zero, zero_add,
      mul_one, complexRect_mul_singleton_zero, complexRect_add_singleton_zero]
  have hR_wid : complexRectNNWid
      (taylorLinearAndRem [0, 0, 1] (complexRectMid Z) (centeredDelta Z)).2.2 = 0 := by
    rw [hR_eq, complexRectNNWid_singleton]
  have hR_mag : complexRectNNMag
      (taylorLinearAndRem [0, 0, 1] (complexRectMid Z) (centeredDelta Z)).2.2 = 1 := by
    rw [hR_eq]; ext; simp
  have hsq : ((1 / 4 : NNReal) ^ 2 : NNReal) = (1 / 16 : NNReal) := by ext; norm_num
  have hwid_b := complexRectCenteredPoly_wid_le [0, 0, 1] Z
  dsimp only at hwid_b; rw [hR_wid, hR_mag, zero_add, one_mul, hwid, hsq] at hwid_b
  have hhaus_b := complexRectCenteredPoly_hausdorff_le [0, 0, 1] Z
  dsimp only at hhaus_b; rw [hR_mag, one_mul, hwid, hsq] at hhaus_b
  exact ⟨mem_complexRectCenteredPoly [0, 0, 1] hmem, hwid, hwid_b, hhaus_b⟩

end

end PaperLib.NumericalAnalysis.IntervalArithmetic
