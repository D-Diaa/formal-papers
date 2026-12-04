module

public import PaperLib.Probability.StochasticCalculus.DupireCalculus.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous Path Concatenation, Time Reversal, and Shifted Functionals

Foundational operations and transfer theorems for shifting, reversing, and continuously splicing
càdlàg paths in Dupire's functional calculus on `[0, T]`:

1. **Continuous shifted concatenation (`contConcat`)**:
   `(η ⊕_s z)(r) := η(r)` for `r ≤ s` and `η(s) + (z(r - s) - z(0))` for `r > s`, together with
   its `min`/`max` representation, stopping identities, vertical perturbation commutation
   (`vertPerturb_contConcat_pos`, `contConcat_vertPerturb_zero`), and associativity.
2. **Shift-restriction, time-reversal, and shifted functionals**:
   `pathShiftRestrict s x u := x (s + u)`, `pathTimeReverse t x u := x (t - u)`, reconstruction
   `contConcat s x (pathShiftRestrict s x) = x`, reversal identities, and the shifted
   concatenated functional `shiftConcatFunctional s η F u z := F (s + u) (contConcat s η z)`.
3. **Regularity and Dupire derivative transfer**:
   preservation of `ContinuousOn`, `IsCadlagIcc`, `2`-Lipschitz bounds in `supDistIcc` and
   `stoppedPathDist`, and transfer of `IsNonAnticipative`, `IsStoppedContinuous`,
   `IsLeftStoppedContinuous`, `IsContinuousAtFixedTimes`, `IsBoundednessPreserving`,
   `HasHorizDerivOn` on `[0, T - s)`, and `HasVertDerivOn` on `(0, T - s]` (together with zero
   vertical derivative at `r = 0`).

## Main declarations

* `ProbabilityTheory.contConcat`, `ProbabilityTheory.pathShiftRestrict`,
  `ProbabilityTheory.pathTimeReverse`, `ProbabilityTheory.shiftConcatFunctional`.
* `ProbabilityTheory.ContinuousOn.contConcat`, `ProbabilityTheory.IsCadlagIcc.contConcat`,
  `ProbabilityTheory.ContinuousOn.pathShiftRestrict`,
  `ProbabilityTheory.IsCadlagIcc.pathShiftRestrict`,
  `ProbabilityTheory.ContinuousOn.pathTimeReverse`,
  `ProbabilityTheory.IsCadlagIcc.pathTimeReverse_of_continuousOn`.
* `ProbabilityTheory.supDistIcc_contConcat_le`, `ProbabilityTheory.stoppedPathDist_contConcat_le`.
* `ProbabilityTheory.IsNonAnticipative.shiftConcatFunctional`,
  `ProbabilityTheory.IsStoppedContinuous.shiftConcatFunctional`,
  `ProbabilityTheory.IsLeftStoppedContinuous.shiftConcatFunctional`,
  `ProbabilityTheory.IsContinuousAtFixedTimes.shiftConcatFunctional`,
  `ProbabilityTheory.IsBoundednessPreserving.shiftConcatFunctional`,
  `ProbabilityTheory.HasHorizDerivOn.shiftConcatFunctional`,
  `ProbabilityTheory.HasVertDerivOn.shiftConcatFunctional_of_pos`,
  `ProbabilityTheory.hasVertDerivAt_shiftConcatFunctional_zero`.
-/

public section

noncomputable section

open Bornology Filter Set TopologicalSpace Metric
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Continuous Shifted Concatenation -/

section ContinuousConcatenation

variable {E : Type*} [AddGroup E]

/-- Continuous shifted concatenation `η ⊕_s z` of a past path `η` up to time `s` and a
future increment path `r ↦ z r - z 0` after time `s`. -/
def contConcat (s : ℝ) (η z : ℝ → E) : ℝ → E :=
  fun r ↦ if r ≤ s then η r else η s + (z (r - s) - z 0)

theorem contConcat_def (s : ℝ) (η z : ℝ → E) :
    contConcat s η z = fun r ↦ if r ≤ s then η r else η s + (z (r - s) - z 0) := by
  rfl

@[simp, grind =]
theorem contConcat_apply (s : ℝ) (η z : ℝ → E) (r : ℝ) :
    contConcat s η z r = if r ≤ s then η r else η s + (z (r - s) - z 0) := by
  rfl

theorem contConcat_eq_left {s r : ℝ} (hrs : r ≤ s) (η z : ℝ → E) :
    contConcat s η z r = η r := by
  simp [contConcat_apply, hrs]

theorem contConcat_eq_right {s r : ℝ} (hsr : s < r) (η z : ℝ → E) :
    contConcat s η z r = η s + (z (r - s) - z 0) := by
  simp [contConcat_apply, not_le.mpr hsr]

/-- Minimum-maximum representation of continuous shifted concatenation. -/
theorem contConcat_eq_min_max (s : ℝ) (η z : ℝ → E) (r : ℝ) :
    contConcat s η z r = η (min r s) + (z (max (r - s) 0) - z 0) := by
  rcases le_or_gt r s with hrs | hsr
  · rw [contConcat_eq_left hrs, min_eq_left hrs, max_eq_right (sub_nonpos.mpr hrs), sub_self,
      add_zero]
  · rw [contConcat_eq_right hsr, min_eq_right hsr.le, max_eq_left (sub_nonneg.mpr hsr.le)]

/-- Concatenation at `s = 0` with `z 0 = 0` shifts `z` by `η 0` on `[0, ∞)`. -/
theorem contConcat_zero_eq {η z : ℝ → E} (hz : z 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    contConcat 0 η z r = η 0 + z r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [contConcat_eq_left le_rfl, hz, add_zero]
  · rw [contConcat_eq_right hpos, sub_zero, hz, sub_zero]

/-- Concatenation at `s = 0` of paths vanishing at `0` recovers `z` on `[0, ∞)`. -/
theorem contConcat_zero_left {η z : ℝ → E} (hη : η 0 = 0) (hz : z 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    contConcat 0 η z r = z r := by
  rw [contConcat_zero_eq hz hr, hη, zero_add]

@[simp]
theorem contConcat_const_right (s : ℝ) (η : ℝ → E) (c : E) :
    contConcat s η (fun _ ↦ c) = stopPath s η := by
  ext r
  rcases le_or_gt r s with hrs | hsr
  · rw [contConcat_eq_left hrs, stopPath_eq_of_ge hrs]
  · rw [contConcat_eq_right hsr, sub_self, add_zero, stopPath_eq_of_le hsr.le]

/-- Stopping `contConcat s η z` at a time `r ≤ s` yields `stopPath r η`. -/
theorem stopPath_contConcat_of_le {s r : ℝ} (hrs : r ≤ s) (η z : ℝ → E) :
    stopPath r (contConcat s η z) = stopPath r η := by
  ext u
  rw [stopPath_apply, contConcat_eq_left ((min_le_right u r).trans hrs), stopPath_apply]

/-- Stopping `contConcat s η z` at `s + u` for `0 ≤ u` equals `contConcat s η (stopPath u z)`. -/
theorem stopPath_add_contConcat {s u : ℝ} (hu : 0 ≤ u) (η z : ℝ → E) :
    stopPath (s + u) (contConcat s η z) = contConcat s η (stopPath u z) := by
  ext r
  rcases le_or_gt r s with hrs | hsr
  · rw [stopPath_eq_of_ge (hrs.trans (le_add_of_nonneg_right hu)), contConcat_eq_left hrs,
      contConcat_eq_left hrs]
  · rw [contConcat_eq_right hsr, stopPath_apply, stopPath_apply, stopPath_eq_of_ge hu]
    rcases le_or_gt r (s + u) with hrsu | hsur
    · rw [min_eq_left hrsu, contConcat_eq_right hsr, min_eq_left (sub_le_iff_le_add'.mpr hrsu)]
    · rw [min_eq_right hsur.le, min_eq_right (le_sub_iff_add_le'.mpr hsur.le)]
      rcases eq_or_lt_of_le hu with rfl | hupos
      · rw [add_zero, contConcat_eq_left le_rfl, sub_self, add_zero]
      · rw [contConcat_eq_right (lt_add_of_pos_right s hupos), add_sub_cancel_left]

/-- Stopping `contConcat s η z` at a time `t ≥ s` equals
`contConcat s η (stopPath (t - s) z)`. -/
theorem stopPath_contConcat_of_ge {s t : ℝ} (hst : s ≤ t) (η z : ℝ → E) :
    stopPath t (contConcat s η z) = contConcat s η (stopPath (t - s) z) := by
  have h := stopPath_add_contConcat (s := s) (sub_nonneg.mpr hst) η z
  rwa [add_sub_cancel] at h

/-- A vertical jump at time `0` in `z` cancels in `contConcat s η (vertPerturb 0 e z)`,
reducing to `stopPath s η`. -/
@[simp]
theorem contConcat_vertPerturb_zero (s : ℝ) (e : E) (η z : ℝ → E) :
    contConcat s η (vertPerturb 0 e z) = stopPath s η := by
  ext r
  rcases le_or_gt r s with hrs | hsr
  · rw [contConcat_eq_left hrs, stopPath_eq_of_ge hrs]
  · have h0 : (0 : ℝ) ≤ r - s := sub_nonneg.mpr hsr.le
    rw [contConcat_eq_right hsr, vertPerturb_eq_right h0, vertPerturb_eq_right le_rfl, sub_self,
      add_zero, stopPath_eq_of_le hsr.le]

end ContinuousConcatenation

section ContinuousConcatenationComm

variable {E : Type*} [AddCommGroup E]

/-- For `0 < u`, vertical perturbation of `z` at `u` commutes with `contConcat s η`. -/
theorem vertPerturb_contConcat_pos {s u : ℝ} (hu : 0 < u) (e : E) (η z : ℝ → E) :
    vertPerturb (s + u) e (contConcat s η z) = contConcat s η (vertPerturb u e z) := by
  ext r
  rcases lt_or_ge r (s + u) with hrsu | hsur
  · rw [vertPerturb_eq_left hrsu]
    rcases le_or_gt r s with hrs | hsr
    · rw [contConcat_eq_left hrs, contConcat_eq_left hrs]
    · rw [contConcat_eq_right hsr, contConcat_eq_right hsr,
        vertPerturb_eq_left (sub_lt_iff_lt_add'.mpr hrsu), vertPerturb_eq_left hu]
  · have hsr : s < r := (lt_add_of_pos_right s hu).trans_le hsur
    rw [vertPerturb_eq_right hsur, contConcat_eq_right (lt_add_of_pos_right s hu),
      add_sub_cancel_left, contConcat_eq_right hsr,
      vertPerturb_eq_right (le_sub_iff_add_le'.mpr hsur), vertPerturb_eq_left hu]
    abel

/-- For `s < t`, vertical perturbation at `t` commutes with `contConcat s η`. -/
theorem vertPerturb_contConcat_of_lt {s t : ℝ} (hst : s < t) (e : E) (η z : ℝ → E) :
    vertPerturb t e (contConcat s η z) = contConcat s η (vertPerturb (t - s) e z) := by
  have h := vertPerturb_contConcat_pos (s := s) (sub_pos.mpr hst) e η z
  rwa [add_sub_cancel] at h

/-- Associativity of continuous shifted concatenation for nonnegative second shift `s₂ ≥ 0`. -/
theorem contConcat_assoc {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (η z₁ z₂ : ℝ → E) :
    contConcat (s₁ + s₂) (contConcat s₁ η z₁) z₂ = contConcat s₁ η (contConcat s₂ z₁ z₂) := by
  ext r
  rcases le_or_gt r s₁ with hrs₁ | hs₁r
  · rw [contConcat_eq_left (hrs₁.trans (le_add_of_nonneg_right hs₂)),
      contConcat_eq_left hrs₁, contConcat_eq_left hrs₁]
  · rcases le_or_gt r (s₁ + s₂) with hrs₁₂ | hs₁₂r
    · rw [contConcat_eq_left hrs₁₂, contConcat_eq_right hs₁r, contConcat_eq_right hs₁r,
        contConcat_eq_left (sub_le_iff_le_add'.mpr hrs₁₂), contConcat_eq_left hs₂]
    · rw [contConcat_eq_right hs₁₂r, contConcat_eq_right hs₁r,
        contConcat_eq_right (lt_sub_iff_add_lt'.mpr hs₁₂r), contConcat_eq_left hs₂]
      have hmid : contConcat s₁ η z₁ (s₁ + s₂) = η s₁ + (z₁ s₂ - z₁ 0) := by
        rcases eq_or_lt_of_le hs₂ with rfl | hs₂pos
        · rw [add_zero, contConcat_eq_left le_rfl, sub_self, add_zero]
        · rw [contConcat_eq_right (lt_add_of_pos_right s₁ hs₂pos), add_sub_cancel_left]
      rw [hmid, sub_sub, add_comm s₁ s₂, sub_add_eq_sub_sub]
      abel

end ContinuousConcatenationComm

/-! ### 2. Shift-Restriction, Time-Reversal, and Shifted Functionals -/

section ShiftAndReversal

variable {E : Type*}

/-- Shift-restriction of a path `x` starting at time `s`, given by `u ↦ x (s + u)`. -/
def pathShiftRestrict (s : ℝ) (x : ℝ → E) : ℝ → E :=
  fun u ↦ x (s + u)

theorem pathShiftRestrict_def (s : ℝ) (x : ℝ → E) :
    pathShiftRestrict s x = fun u ↦ x (s + u) := by
  rfl

@[simp, grind =]
theorem pathShiftRestrict_apply (s : ℝ) (x : ℝ → E) (u : ℝ) :
    pathShiftRestrict s x u = x (s + u) := by
  rfl

@[simp]
theorem pathShiftRestrict_zero (x : ℝ → E) :
    pathShiftRestrict 0 x = x := by
  ext u
  simp [pathShiftRestrict_apply]

/-- Composing shift-restrictions adds the shift times. -/
theorem pathShiftRestrict_add (s₁ s₂ : ℝ) (x : ℝ → E) :
    pathShiftRestrict s₂ (pathShiftRestrict s₁ x) = pathShiftRestrict (s₁ + s₂) x := by
  ext u
  simp [pathShiftRestrict_apply, add_assoc]

/-- Evaluating the shift-restriction of `contConcat s η z` at `u ≥ 0`. -/
theorem pathShiftRestrict_contConcat_of_nonneg [AddGroup E] {s u : ℝ} (hu : 0 ≤ u)
    (η z : ℝ → E) :
    pathShiftRestrict s (contConcat s η z) u = η s + (z u - z 0) := by
  rw [pathShiftRestrict_apply]
  rcases eq_or_lt_of_le hu with rfl | hpos
  · rw [add_zero, contConcat_eq_left le_rfl, sub_self, add_zero]
  · rw [contConcat_eq_right (lt_add_of_pos_right s hpos), add_sub_cancel_left]

/-- Reconstructing `x` by continuously concatenating `x` and its shift-restriction at `s`. -/
@[simp]
theorem contConcat_pathShiftRestrict [AddCommGroup E] (s : ℝ) (x : ℝ → E) :
    contConcat s x (pathShiftRestrict s x) = x := by
  ext r
  rcases le_or_gt r s with hrs | hsr
  · rw [contConcat_eq_left hrs]
  · rw [contConcat_eq_right hsr, pathShiftRestrict_apply, pathShiftRestrict_apply,
      add_zero, show s + (r - s) = r by ring]
    abel

/-- Reconstructing `x` by continuously concatenating `stopPath s x` and
`pathShiftRestrict s x`. -/
@[simp]
theorem contConcat_stopPath_pathShiftRestrict [AddCommGroup E] (s : ℝ) (x : ℝ → E) :
    contConcat s (stopPath s x) (pathShiftRestrict s x) = x := by
  ext r
  rcases le_or_gt r s with hrs | hsr
  · rw [contConcat_eq_left hrs, stopPath_eq_of_ge hrs]
  · rw [contConcat_eq_right hsr, stopPath_eq_of_ge le_rfl, pathShiftRestrict_apply,
      pathShiftRestrict_apply, add_zero, show s + (r - s) = r by ring]
    abel

/-- Time-reversal of a path `x` about horizon `t`, given by `u ↦ x (t - u)`. -/
def pathTimeReverse (t : ℝ) (x : ℝ → E) : ℝ → E :=
  fun u ↦ x (t - u)

theorem pathTimeReverse_def (t : ℝ) (x : ℝ → E) :
    pathTimeReverse t x = fun u ↦ x (t - u) := by
  rfl

@[simp, grind =]
theorem pathTimeReverse_apply (t : ℝ) (x : ℝ → E) (u : ℝ) :
    pathTimeReverse t x u = x (t - u) := by
  rfl

@[simp]
theorem pathTimeReverse_pathTimeReverse (t : ℝ) (x : ℝ → E) :
    pathTimeReverse t (pathTimeReverse t x) = x := by
  ext u
  simp [pathTimeReverse_apply]

/-- Time-reversing the shift-restriction at `s` about `t - s` recovers time-reversal about `t`. -/
theorem pathTimeReverse_pathShiftRestrict (s t : ℝ) (x : ℝ → E) :
    pathTimeReverse (t - s) (pathShiftRestrict s x) = pathTimeReverse t x := by
  ext u
  simp only [pathTimeReverse_apply, pathShiftRestrict_apply]
  congr 1
  ring

/-- Shift-restricting time-reversal about `t` at `s` equals time-reversal about `t - s`. -/
theorem pathShiftRestrict_pathTimeReverse (s t : ℝ) (x : ℝ → E) :
    pathShiftRestrict s (pathTimeReverse t x) = pathTimeReverse (t - s) x := by
  ext u
  simp only [pathShiftRestrict_apply, pathTimeReverse_apply]
  congr 1
  ring

/-- Reversing `stopPath t x` agrees with `pathTimeReverse t x` on `[0, ∞)`. -/
theorem pathTimeReverse_stopPath_eqOn (t : ℝ) (x : ℝ → E) :
    EqOn (pathTimeReverse t (stopPath t x)) (pathTimeReverse t x) (Ici 0) := by
  intro u hu
  rw [pathTimeReverse_apply, pathTimeReverse_apply, stopPath_eq_of_ge (sub_le_self t hu)]

/-- Time-reversing the spliced decomposition `contConcat s (stopPath s x) (pathShiftRestrict s x)`
coincides on `[0, t]` with `pathTimeReverse (t - s) (pathShiftRestrict s x)`. -/
theorem pathTimeReverse_sub_eqOn [AddCommGroup E] (s t : ℝ) (x : ℝ → E) :
    EqOn (pathTimeReverse t (contConcat s (stopPath s x) (pathShiftRestrict s x)))
      (pathTimeReverse (t - s) (pathShiftRestrict s x)) (Icc 0 t) := by
  intro u _
  rw [contConcat_stopPath_pathShiftRestrict, pathTimeReverse_pathShiftRestrict]

/-- Shifted concatenated functional `(u, z) ↦ F (s + u) (contConcat s η z)`. -/
def shiftConcatFunctional {G : Type*} [AddGroup E] (s : ℝ) (η : ℝ → E)
    (F : ℝ → (ℝ → E) → G) : ℝ → (ℝ → E) → G :=
  fun u z ↦ F (s + u) (contConcat s η z)

theorem shiftConcatFunctional_def {G : Type*} [AddGroup E] (s : ℝ) (η : ℝ → E)
    (F : ℝ → (ℝ → E) → G) :
    shiftConcatFunctional s η F = fun u z ↦ F (s + u) (contConcat s η z) := by
  rfl

@[simp, grind =]
theorem shiftConcatFunctional_apply {G : Type*} [AddGroup E] (s : ℝ) (η : ℝ → E)
    (F : ℝ → (ℝ → E) → G) (u : ℝ) (z : ℝ → E) :
    shiftConcatFunctional s η F u z = F (s + u) (contConcat s η z) := by
  rfl

/-- Evaluating `shiftConcatFunctional s η F` on a stopped path `stopPath r z` for `r ≥ 0`. -/
theorem shiftConcatFunctional_stopPath {G : Type*} [AddGroup E] (s : ℝ) (η : ℝ → E)
    (F : ℝ → (ℝ → E) → G) (u : ℝ) {r : ℝ} (hr : 0 ≤ r) (z : ℝ → E) :
    shiftConcatFunctional s η F u (stopPath r z) =
      F (s + u) (stopPath (s + r) (contConcat s η z)) := by
  rw [shiftConcatFunctional_apply, stopPath_add_contConcat hr]

/-- Evaluating `shiftConcatFunctional s η F` on a vertical perturbation at `r > 0`. -/
theorem shiftConcatFunctional_vertPerturb_pos {G : Type*} [AddCommGroup E] (s : ℝ) (η : ℝ → E)
    (F : ℝ → (ℝ → E) → G) {r : ℝ} (hr : 0 < r) (e : E) (z : ℝ → E) :
    shiftConcatFunctional s η F r (vertPerturb r e z) =
      F (s + r) (vertPerturb (s + r) e (contConcat s η z)) := by
  rw [shiftConcatFunctional_apply, vertPerturb_contConcat_pos hr]

/-- Evaluating `shiftConcatFunctional s η F` on a vertical perturbation at `r = 0`. -/
theorem shiftConcatFunctional_vertPerturb_zero {G : Type*} [AddGroup E] (s : ℝ) (η : ℝ → E)
    (F : ℝ → (ℝ → E) → G) (e : E) (z : ℝ → E) :
    shiftConcatFunctional s η F 0 (vertPerturb 0 e z) = F (s + 0) (stopPath s η) := by
  rw [shiftConcatFunctional_apply, contConcat_vertPerturb_zero]

end ShiftAndReversal

/-! ### 3. Regularity Preservation and Metric Estimates -/

section RegularityTransfer

variable {E : Type*}

/-- Continuous shifted concatenation of continuous paths on `[0, s]` and `[0, u]` is
continuous on `[0, s + u]`. -/
theorem ContinuousOn.contConcat [TopologicalSpace E] [AddGroup E] [ContinuousAdd E]
    [ContinuousSub E] {s u : ℝ} {η z : ℝ → E}
    (hη : ContinuousOn η (Icc 0 s)) (hz : ContinuousOn z (Icc 0 u)) :
    ContinuousOn (ProbabilityTheory.contConcat s η z) (Icc 0 (s + u)) := by
  have hsub : Icc (0 : ℝ) (s + u) ⊆ Icc 0 s ∪ Icc s (s + u) := fun r hr ↦ by
    rcases le_total r s with hrs | hsr
    · exact Or.inl ⟨hr.1, hrs⟩
    · exact Or.inr ⟨hsr, hr.2⟩
  refine ContinuousOn.mono ?_ hsub
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hη.congr fun r hr ↦ contConcat_eq_left hr.2 η z
  · have hcomp : ContinuousOn (fun r : ℝ ↦ z (r - s)) (Icc s (s + u)) :=
      hz.comp (continuousOn_id.sub continuousOn_const)
        fun _ hr ↦ ⟨sub_nonneg.mpr hr.1, sub_le_iff_le_add'.mpr hr.2⟩
    have hshift : ContinuousOn (fun r : ℝ ↦ η s + (z (r - s) - z 0)) (Icc s (s + u)) :=
      continuousOn_const.add (hcomp.sub continuousOn_const)
    refine hshift.congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr.1 with rfl | hsr
    · dsimp only
      rw [contConcat_eq_left le_rfl, sub_self, sub_self, add_zero]
    · exact contConcat_eq_right hsr η z

/-- Restricting a càdlàg path on `[0, T]` to a subinterval `[0, t]` with `t ≤ T` remains
càdlàg on `[0, t]`. -/
theorem IsCadlagIcc.mono [TopologicalSpace E] {t T : ℝ} (htT : t ≤ T) {x : ℝ → E}
    (hx : IsCadlagIcc T x) : IsCadlagIcc t x := by
  let ι : Icc (0 : ℝ) t → Icc (0 : ℝ) T := fun u ↦ ⟨u.1, u.2.1, u.2.2.trans htT⟩
  have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
  constructor
  · intro a
    have hmaps : MapsTo ι (Ioi a) (Ioi (ι a)) := fun u hu ↦ Subtype.coe_lt_coe.mp hu
    have hcomp := (hx.isRightContinuous (ι a)).comp hι_cont.continuousWithinAt hmaps
    simpa only [Function.comp_def, ι] using hcomp
  · intro a
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (ι a)
    have hmaps : MapsTo ι (Iio a) (Iio (ι a)) := fun u hu ↦ Subtype.coe_lt_coe.mp hu
    have htend : Tendsto ι (𝓝[<] a) (𝓝[<] (ι a)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hι_cont.continuousWithinAt,
        eventually_nhdsWithin_of_forall hmaps⟩
    exact ⟨l, hl.comp htend⟩

/-- Continuous shifted concatenation of a càdlàg path `η` on `[0, T]` at `s ∈ [0, T]` with a
càdlàg path `z` on `[0, T - s]` is càdlàg on `[0, T]`. -/
theorem IsCadlagIcc.contConcat [TopologicalSpace E] [AddGroup E] [ContinuousAdd E]
    [ContinuousSub E] {T s : ℝ} (hs : s ∈ Icc 0 T) {η z : ℝ → E}
    (hη : IsCadlagIcc T η) (hz : IsCadlagIcc (T - s) z) :
    IsCadlagIcc T (ProbabilityTheory.contConcat s η z) := by
  let g : Icc (0 : ℝ) T → Icc (0 : ℝ) (T - s) := fun u ↦
    ⟨max (u.1 - s) 0, le_max_right _ _, max_le (sub_le_sub_right u.2.2 s) (sub_nonneg.mpr hs.2)⟩
  have hg_cont : Continuous g :=
    ((continuous_subtype_val.sub continuous_const).max continuous_const).subtype_mk _
  let φ : E → E := fun e ↦ η s + (e - z 0)
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.sub continuous_const)
  constructor
  · intro a
    rcases lt_trichotomy a.1 s with has | has | hsa
    · have hopen : IsOpen {u : Icc (0 : ℝ) T | u.1 < s} :=
        isOpen_Iio.preimage continuous_subtype_val
      have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.contConcat s η z u.1) =ᶠ[𝓝[>] a]
          (fun u : Icc (0 : ℝ) T ↦ η u.1) := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds has)] with u hu
        exact contConcat_eq_left (le_of_lt hu) η z
      exact (hη.isRightContinuous a).congr_of_eventuallyEq hev (contConcat_eq_left has.le η z)
    · have hga : g a = ⟨0, left_mem_Icc.mpr (sub_nonneg.mpr hs.2)⟩ := by
        ext; simp [g, has]
      have hmaps : MapsTo g (Ioi a) (Ioi (g a)) := by
        intro u hu
        rw [mem_Ioi, hga, ← Subtype.coe_lt_coe]
        exact lt_max_of_lt_left (sub_pos.mpr (has ▸ Subtype.coe_lt_coe.mpr hu))
      have hrc := (hφ_cont.continuousAt.comp_continuousWithinAt (hz.isRightContinuous (g a))).comp
        hg_cont.continuousWithinAt hmaps
      have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.contConcat s η z u.1) =ᶠ[𝓝[>] a]
          (fun u : Icc (0 : ℝ) T ↦ φ (z (g u).1)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hsu : s < u.1 := has ▸ Subtype.coe_lt_coe.mpr hu
        rw [contConcat_eq_right hsu]
        simp [φ, g, max_eq_left (sub_nonneg.mpr hsu.le)]
      have hval : ProbabilityTheory.contConcat s η z a.1 = φ (z (g a).1) := by
        rw [contConcat_eq_left has.le, has, hga]
        simp [φ]
      exact hrc.congr_of_eventuallyEq hev hval
    · have hopen : IsOpen {u : Icc (0 : ℝ) T | s < u.1} :=
        isOpen_Ioi.preimage continuous_subtype_val
      have hmaps : MapsTo g (Ioi a) (Ioi (g a)) := by
        intro u hu
        rw [mem_Ioi, ← Subtype.coe_lt_coe]
        have hau : a.1 < u.1 := Subtype.coe_lt_coe.mpr hu
        have hsu : s < u.1 := hsa.trans hau
        simp only [g, max_eq_left (sub_nonneg.mpr hsa.le), max_eq_left (sub_nonneg.mpr hsu.le)]
        linarith
      have hrc := (hφ_cont.continuousAt.comp_continuousWithinAt (hz.isRightContinuous (g a))).comp
        hg_cont.continuousWithinAt hmaps
      have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.contConcat s η z u.1) =ᶠ[𝓝[>] a]
          (fun u : Icc (0 : ℝ) T ↦ φ (z (g u).1)) := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hsa)] with u hu
        have hsu : s < u.1 := hu
        rw [contConcat_eq_right hsu]
        simp [φ, g, max_eq_left (sub_nonneg.mpr hsu.le)]
      have hval : ProbabilityTheory.contConcat s η z a.1 = φ (z (g a).1) := by
        rw [contConcat_eq_right hsa]
        simp [φ, g, max_eq_left (sub_nonneg.mpr hsa.le)]
      exact hrc.congr_of_eventuallyEq hev hval
  · intro a
    rcases le_or_gt a.1 s with has | hsa
    · have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.contConcat s η z u.1) =ᶠ[𝓝[<] a]
          (fun u : Icc (0 : ℝ) T ↦ η u.1) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact contConcat_eq_left ((Subtype.coe_lt_coe.mpr hu).le.trans has) η z
      obtain ⟨l, hl⟩ := hη.tendsto_nhdsLT a
      exact ⟨l, hl.congr' hev.symm⟩
    · have hopen : IsOpen {u : Icc (0 : ℝ) T | s < u.1} :=
        isOpen_Ioi.preimage continuous_subtype_val
      have hmem : {u : Icc (0 : ℝ) T | s < u.1} ∈ 𝓝[<] a :=
        nhdsWithin_le_nhds (hopen.mem_nhds hsa)
      obtain ⟨l, hl⟩ := hz.tendsto_nhdsLT (g a)
      refine ⟨φ l, ?_⟩
      have htend_g : Tendsto g (𝓝[<] a) (𝓝[<] (g a)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hg_cont.continuousWithinAt, ?_⟩
        filter_upwards [self_mem_nhdsWithin, hmem] with u hu hsu
        rw [mem_Iio, ← Subtype.coe_lt_coe]
        have hua : u.1 < a.1 := Subtype.coe_lt_coe.mpr hu
        simp only [g, max_eq_left (sub_nonneg.mpr (le_of_lt hsu)),
          max_eq_left (sub_nonneg.mpr hsa.le)]
        linarith
      have hlim : Tendsto (fun u : Icc (0 : ℝ) T ↦ φ (z (g u).1)) (𝓝[<] a) (𝓝 (φ l)) :=
        ((hφ_cont.tendsto l).comp hl).comp htend_g
      refine hlim.congr' ?_
      filter_upwards [hmem] with u hsu
      have hsu' : s < u.1 := hsu
      rw [contConcat_eq_right hsu']
      simp [φ, g, max_eq_left (sub_nonneg.mpr hsu'.le)]

/-- Shift-restriction preserves continuity on `[s, s + u]`. -/
theorem ContinuousOn.pathShiftRestrict [TopologicalSpace E] {s u : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Icc s (s + u))) :
    ContinuousOn (ProbabilityTheory.pathShiftRestrict s x) (Icc 0 u) :=
  hx.comp (continuous_const.add continuous_id).continuousOn fun _ hr ↦
    ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩

/-- Shift-restriction of a càdlàg path on `[0, T]` at `s ∈ [0, T]` is càdlàg on `[0, T - s]`. -/
theorem IsCadlagIcc.pathShiftRestrict [TopologicalSpace E] {T s : ℝ} (hs : s ∈ Icc 0 T)
    {x : ℝ → E} (hx : IsCadlagIcc T x) :
    IsCadlagIcc (T - s) (ProbabilityTheory.pathShiftRestrict s x) := by
  let h : Icc (0 : ℝ) (T - s) → Icc (0 : ℝ) T := fun u ↦
    ⟨s + u.1, add_nonneg hs.1 u.2.1, add_le_of_le_sub_left u.2.2⟩
  have hh_cont : Continuous h := (continuous_const.add continuous_subtype_val).subtype_mk _
  constructor
  · intro a
    have hmaps : MapsTo h (Ioi a) (Ioi (h a)) := by
      intro u hu
      have hau : a.1 < u.1 := Subtype.coe_lt_coe.mpr hu
      change s + a.1 < s + u.1
      linarith
    exact (hx.isRightContinuous (h a)).comp hh_cont.continuousWithinAt hmaps
  · intro a
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (h a)
    have hmaps : MapsTo h (Iio a) (Iio (h a)) := by
      intro u hu
      have hua : u.1 < a.1 := Subtype.coe_lt_coe.mpr hu
      change s + u.1 < s + a.1
      linarith
    have htend : Tendsto h (𝓝[<] a) (𝓝[<] (h a)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hh_cont.continuousWithinAt,
        eventually_nhdsWithin_of_forall hmaps⟩
    exact ⟨l, hl.comp htend⟩

/-- Time-reversal preserves continuity on `[0, t]`. -/
theorem ContinuousOn.pathTimeReverse [TopologicalSpace E] {t : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Icc 0 t)) :
    ContinuousOn (ProbabilityTheory.pathTimeReverse t x) (Icc 0 t) :=
  hx.comp (continuous_const.sub continuous_id).continuousOn fun _ hu ↦
    ⟨sub_nonneg.mpr hu.2, sub_le_self t hu.1⟩

/-- Time-reversal of a continuous path on `[0, t]` is càdlàg on `[0, t]`. -/
theorem IsCadlagIcc.pathTimeReverse_of_continuousOn [TopologicalSpace E] {t : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Icc 0 t)) :
    IsCadlagIcc t (ProbabilityTheory.pathTimeReverse t x) :=
  ContinuousOn.isCadlagIcc (ContinuousOn.pathTimeReverse hx)

/-- Uniform distance bound on `[0, T]` for stopped continuous concatenations: a factor of `2`
accounts for the subtraction of `z₁(0) - z₂(0)` after `s`. -/
theorem supDistIcc_contConcat_le [NormedAddCommGroup E] {T s : ℝ} (hs : s ∈ Icc 0 T)
    {η z₁ z₂ : ℝ → E} (hη : IsCadlagIcc T η)
    (hz₁ : IsCadlagIcc (T - s) z₁) (hz₂ : IsCadlagIcc (T - s) z₂)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc 0 (T - s)) (hr₂ : r₂ ∈ Icc 0 (T - s)) :
    supDistIcc T (stopPath (s + r₁) (contConcat s η z₁))
        (stopPath (s + r₂) (contConcat s η z₂)) ≤
      2 * supDistIcc (T - s) (stopPath r₁ z₁) (stopPath r₂ z₂) := by
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
  rw [stopPath_add_contConcat hr₁.1, stopPath_add_contConcat hr₂.1]
  refine (supDistIcc_le_iff hT ((hη.contConcat hs (hz₁.stopPath r₁)))
    ((hη.contConcat hs (hz₂.stopPath r₂)))).mpr fun u hu ↦ ?_
  rcases le_or_gt u s with hus | hsu
  · rw [contConcat_eq_left hus, contConcat_eq_left hus, sub_self, norm_zero]
    exact mul_nonneg zero_le_two (supDistIcc_nonneg _ _ _)
  · rw [contConcat_eq_right hsu, contConcat_eq_right hsu]
    have heq : (η s + (stopPath r₁ z₁ (u - s) - stopPath r₁ z₁ 0)) -
        (η s + (stopPath r₂ z₂ (u - s) - stopPath r₂ z₂ 0)) =
        (stopPath r₁ z₁ (u - s) - stopPath r₂ z₂ (u - s)) -
          (stopPath r₁ z₁ 0 - stopPath r₂ z₂ 0) := by
      abel
    rw [heq]
    have hus_mem : u - s ∈ Icc 0 (T - s) := ⟨sub_nonneg.mpr hsu.le, sub_le_sub_right hu.2 s⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 (T - s) := left_mem_Icc.mpr hTs
    have h1 := norm_sub_le_supDistIcc (hz₁.stopPath r₁) (hz₂.stopPath r₂) hus_mem
    have h2 := norm_sub_le_supDistIcc (hz₁.stopPath r₁) (hz₂.stopPath r₂) h0_mem
    calc ‖(stopPath r₁ z₁ (u - s) - stopPath r₂ z₂ (u - s)) -
          (stopPath r₁ z₁ 0 - stopPath r₂ z₂ 0)‖
        ≤ ‖stopPath r₁ z₁ (u - s) - stopPath r₂ z₂ (u - s)‖ +
            ‖stopPath r₁ z₁ 0 - stopPath r₂ z₂ 0‖ := norm_sub_le _ _
      _ ≤ 2 * supDistIcc (T - s) (stopPath r₁ z₁) (stopPath r₂ z₂) := by linarith

/-- Stopped-path distance bound `d_∞` on `[0, T]` for shifted continuous concatenations. -/
theorem stoppedPathDist_contConcat_le [NormedAddCommGroup E] {T s : ℝ} (hs : s ∈ Icc 0 T)
    {η z₁ z₂ : ℝ → E} (hη : IsCadlagIcc T η)
    (hz₁ : IsCadlagIcc (T - s) z₁) (hz₂ : IsCadlagIcc (T - s) z₂)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc 0 (T - s)) (hr₂ : r₂ ∈ Icc 0 (T - s)) :
    stoppedPathDist T (s + r₁) (contConcat s η z₁) (s + r₂) (contConcat s η z₂) ≤
      2 * stoppedPathDist (T - s) r₁ z₁ r₂ z₂ := by
  rw [stoppedPathDist_def, stoppedPathDist_def, mul_add]
  have hsup := supDistIcc_contConcat_le hs hη hz₁ hz₂ hr₁ hr₂
  have htime : |(s + r₁) - (s + r₂)| ≤ 2 * |r₁ - r₂| := by
    rw [add_sub_add_left_eq_sub]
    linarith [abs_nonneg (r₁ - r₂)]
  exact add_le_add hsup htime

end RegularityTransfer

/-! ### 4. Dupire Regularity and Derivative Transfer for `shiftConcatFunctional` -/

section NonAnticipativeAndMetricClasses

variable {E G : Type*}

/-- Shifting and concatenating against a fixed càdlàg past `η` preserves non-anticipativity. -/
theorem IsNonAnticipative.shiftConcatFunctional [TopologicalSpace E] [AddGroup E]
    [ContinuousAdd E] [ContinuousSub E] {T s : ℝ} (hs : s ∈ Icc 0 T) {η : ℝ → E}
    (hη : IsCadlagIcc T η) {F : ℝ → (ℝ → E) → G} (hF : IsNonAnticipative T F) :
    IsNonAnticipative (T - s) (shiftConcatFunctional s η F) := by
  intro r hr z₁ z₂ hz₁ hz₂ heq
  rw [shiftConcatFunctional_apply, shiftConcatFunctional_apply]
  have hsr : s + r ∈ Icc 0 T := ⟨add_nonneg hs.1 hr.1, add_le_of_le_sub_left hr.2⟩
  refine hF (s + r) hsr (contConcat s η z₁) (contConcat s η z₂)
    (hη.contConcat hs hz₁) (hη.contConcat hs hz₂) fun u hu ↦ ?_
  rcases le_or_gt u s with hus | hsu
  · rw [contConcat_eq_left hus, contConcat_eq_left hus]
  · have hus_mem : u - s ∈ Icc 0 r := ⟨sub_nonneg.mpr hsu.le, sub_le_iff_le_add'.mpr hu.2⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 r := left_mem_Icc.mpr hr.1
    rw [contConcat_eq_right hsu, contConcat_eq_right hsu, heq hus_mem, heq h0_mem]

variable [NormedAddCommGroup E] [NormedAddCommGroup G]

/-- Shifting and concatenating preserves `IsStoppedContinuous` (`C^{0,0}`). -/
theorem IsStoppedContinuous.shiftConcatFunctional {T s : ℝ} (hs : s ∈ Icc 0 T) {η : ℝ → E}
    (hη : IsCadlagIcc T η) {F : ℝ → (ℝ → E) → G} (hF : IsStoppedContinuous T F) :
    IsStoppedContinuous (T - s) (shiftConcatFunctional s η F) := by
  refine ⟨hF.isNonAnticipative.shiftConcatFunctional hs hη, fun r hr z hz ε hε ↦ ?_⟩
  have hsr : s + r ∈ Icc 0 T := ⟨add_nonneg hs.1 hr.1, add_le_of_le_sub_left hr.2⟩
  obtain ⟨δ, hδ, hball⟩ := hF.2 (s + r) hsr (contConcat s η z) (hη.contConcat hs hz) ε hε
  refine ⟨δ / 2, by positivity, fun r' hr' z' hz' hdist ↦ ?_⟩
  have hsr' : s + r' ∈ Icc 0 T := ⟨add_nonneg hs.1 hr'.1, add_le_of_le_sub_left hr'.2⟩
  have hle := stoppedPathDist_contConcat_le hs hη hz hz' hr hr'
  have hlt : stoppedPathDist T (s + r) (contConcat s η z) (s + r') (contConcat s η z') < δ :=
    hle.trans_lt (by linarith)
  exact hball (s + r') hsr' (contConcat s η z') (hη.contConcat hs hz') hlt

/-- Shifting and concatenating preserves `IsLeftStoppedContinuous` (`C_l^{0,0}`). -/
theorem IsLeftStoppedContinuous.shiftConcatFunctional {T s : ℝ} (hs : s ∈ Icc 0 T) {η : ℝ → E}
    (hη : IsCadlagIcc T η) {F : ℝ → (ℝ → E) → G} (hF : IsLeftStoppedContinuous T F) :
    IsLeftStoppedContinuous (T - s) (ProbabilityTheory.shiftConcatFunctional s η F) := by
  refine ⟨hF.1.shiftConcatFunctional hs hη, fun r hr z hz ε hε ↦ ?_⟩
  have hsr : s + r ∈ Icc 0 T := ⟨add_nonneg hs.1 hr.1, add_le_of_le_sub_left hr.2⟩
  obtain ⟨δ, hδ, hball⟩ := hF.2 (s + r) hsr (contConcat s η z) (hη.contConcat hs hz) ε hε
  refine ⟨δ / 2, by positivity, fun r' hr' z' hz' hr'r hdist ↦ ?_⟩
  have hsr' : s + r' ∈ Icc 0 T := ⟨add_nonneg hs.1 hr'.1, add_le_of_le_sub_left hr'.2⟩
  have hle := stoppedPathDist_contConcat_le hs hη hz hz' hr hr'
  have hlt : stoppedPathDist T (s + r) (contConcat s η z) (s + r') (contConcat s η z') < δ :=
    hle.trans_lt (by linarith)
  exact hball (s + r') hsr' (contConcat s η z') (hη.contConcat hs hz') (by linarith) hlt

/-- Shifting and concatenating preserves continuity at fixed times. -/
theorem IsContinuousAtFixedTimes.shiftConcatFunctional {T s : ℝ} (hs : s ∈ Icc 0 T) {η : ℝ → E}
    (hη : IsCadlagIcc T η) {F : ℝ → (ℝ → E) → G} (hF : IsContinuousAtFixedTimes T F) :
    IsContinuousAtFixedTimes (T - s) (ProbabilityTheory.shiftConcatFunctional s η F) := by
  refine ⟨hF.1.shiftConcatFunctional hs hη, fun r hr z hz ε hε ↦ ?_⟩
  have hsr : s + r ∈ Icc 0 T := ⟨add_nonneg hs.1 hr.1, add_le_of_le_sub_left hr.2⟩
  obtain ⟨δ, hδ, hball⟩ := hF.2 (s + r) hsr (contConcat s η z) (hη.contConcat hs hz) ε hε
  refine ⟨δ / 2, by positivity, fun z' hz' hsup ↦ ?_⟩
  have hle := supDistIcc_contConcat_le hs hη hz hz' hr hr
  have hlt : supDistIcc T (stopPath (s + r) (contConcat s η z))
      (stopPath (s + r) (contConcat s η z')) < δ :=
    hle.trans_lt (by linarith)
  exact hball (contConcat s η z') (hη.contConcat hs hz') hlt

private lemma isCompact_cadlag_range_union_leftLim {s : ℝ} (hs : 0 ≤ s)
    {f : Icc (0 : ℝ) s → E} (hf : IsCadlag f) :
    IsCompact (Set.range f ∪ Set.range f.leftLim) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  have hcov_f : ∀ t, ∃ i, f t ∈ U i := fun t ↦
    mem_iUnion.mp (hcov (Or.inl ⟨t, rfl⟩))
  have hcov_l : ∀ t, ∃ i, f.leftLim t ∈ U i := fun t ↦
    mem_iUnion.mp (hcov (Or.inr ⟨t, rfl⟩))
  let t0 : Icc (0 : ℝ) s := ⟨0, left_mem_Icc.mpr hs⟩
  let i0 : ι := Classical.choose (hcov_l t0)
  have hi0 : f.leftLim t0 ∈ U i0 := Classical.choose_spec (hcov_l t0)
  have hopen_data : ∀ t : Icc (0 : ℝ) s, ∃ (W : Set (Icc (0 : ℝ) s)) (F : Finset ι),
      IsOpen W ∧ t ∈ W ∧ ∀ u ∈ W, f u ∈ (⋃ i ∈ F, U i) ∧ f.leftLim u ∈ (⋃ i ∈ F, U i) := by
    intro t
    let ip : ι := Classical.choose (hcov_f t)
    have hip : f t ∈ U ip := Classical.choose_spec (hcov_f t)
    obtain ⟨εp, hεp, hball_p⟩ := Metric.isOpen_iff.mp (hUo ip) (f t) hip
    obtain ⟨δp, hδp, hrc⟩ := Metric.continuousWithinAt_iff.mp (hf.isRightContinuous t)
      (εp / 2) (by positivity)
    have right_cover : ∀ u : Icc (0 : ℝ) s, t < u → dist u t < δp →
        f u ∈ U ip ∧ f.leftLim u ∈ U ip := by
      intro u htu hdu
      have hfu : f u ∈ U ip := hball_p ((hrc htu hdu).trans (half_lt_self hεp))
      have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htu⟩
      have hopen_t : IsOpen {v : Icc (0 : ℝ) s | t < v} := isOpen_Ioi
      have hopen_ball : IsOpen (Metric.ball t δp) := Metric.isOpen_ball
      have hmem_nhds : {v : Icc (0 : ℝ) s | t < v} ∩ Metric.ball t δp ∈ 𝓝[<] u :=
        nhdsWithin_le_nhds ((hopen_t.inter hopen_ball).mem_nhds ⟨htu, mem_ball.mpr hdu⟩)
      have hle : ∀ᶠ v in 𝓝[<] u, dist (f v) (f t) ≤ εp / 2 := by
        filter_upwards [hmem_nhds] with v hv
        exact (hrc hv.1 (mem_ball.mp hv.2)).le
      have htend : Tendsto (fun v ↦ dist (f v) (f t)) (𝓝[<] u) (𝓝 (dist (f.leftLim u) (f t))) :=
        (hf.tendsto_nhdsLT_leftLim u).dist tendsto_const_nhds
      have hdist_lim : dist (f.leftLim u) (f t) ≤ εp / 2 := le_of_tendsto htend hle
      exact ⟨hfu, hball_p (hdist_lim.trans_lt (half_lt_self hεp))⟩
    rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
    · refine ⟨Metric.ball t δp, {ip, i0}, Metric.isOpen_ball, mem_ball_self hδp, fun u hu ↦ ?_⟩
      rcases eq_or_lt_of_le (show t.1 ≤ u.1 from ht0 ▸ u.2.1) with heq | hlt
      · have hut : u = t := Subtype.ext heq.symm
        have ht_eq : t = t0 := Subtype.ext ht0.symm
        subst hut
        exact ⟨mem_biUnion (by simp) hip, mem_biUnion (by simp) (ht_eq ▸ hi0)⟩
      · have hcov_u := right_cover u hlt (mem_ball.mp hu)
        exact ⟨mem_biUnion (by simp) hcov_u.1, mem_biUnion (by simp) hcov_u.2⟩
    · let im : ι := Classical.choose (hcov_l t)
      have him : f.leftLim t ∈ U im := Classical.choose_spec (hcov_l t)
      obtain ⟨εm, hεm, hball_m⟩ := Metric.isOpen_iff.mp (hUo im) (f.leftLim t) him
      obtain ⟨δm', hδm', hll⟩ := Metric.mem_nhdsWithin_iff.mp
        (hf.tendsto_nhdsLT_leftLim t (Metric.ball_mem_nhds (f.leftLim t) (half_pos hεm)))
      let δm : ℝ := min δm' t.1
      have hδm : 0 < δm := lt_min hδm' htpos
      refine ⟨Metric.ball t (min δp δm), {ip, im}, Metric.isOpen_ball,
        mem_ball_self (lt_min hδp hδm), fun u hu ↦ ?_⟩
      rcases lt_trichotomy u t with hut | rfl | htu
      · have hud : dist u t < δm := (mem_ball.mp hu).trans_le (min_le_right _ _)
        have hu_mem : u ∈ Metric.ball t δm' ∩ Iio t :=
          ⟨mem_ball.mpr (hud.trans_le (min_le_left _ _)), hut⟩
        have hfu : f u ∈ U im := hball_m (lt_trans (hll hu_mem) (half_lt_self hεm))
        have hu0 : t0 < u := by
          rw [← Subtype.coe_lt_coe]
          have hsub : t.1 - u.1 < t.1 := by
            have := hud.trans_le (min_le_right _ _)
            rw [Subtype.dist_eq, Real.dist_eq,
              abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hut)), neg_sub] at this
            exact this
          change (0 : ℝ) < u.1
          linarith
        have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨t0, hu0⟩
        have hopen_lt : IsOpen {v : Icc (0 : ℝ) s | v < t} := isOpen_Iio
        have hopen_ball : IsOpen (Metric.ball t δm') := Metric.isOpen_ball
        have hmem_nhds : {v : Icc (0 : ℝ) s | v < t} ∩ Metric.ball t δm' ∈ 𝓝[<] u :=
          nhdsWithin_le_nhds ((hopen_lt.inter hopen_ball).mem_nhds
            ⟨hut, mem_ball.mpr (hud.trans_le (min_le_left _ _))⟩)
        have hle : ∀ᶠ v in 𝓝[<] u, dist (f v) (f.leftLim t) ≤ εm / 2 := by
          filter_upwards [hmem_nhds] with v hv
          exact le_of_lt (hll ⟨hv.2, hv.1⟩)
        have htend : Tendsto (fun v ↦ dist (f v) (f.leftLim t)) (𝓝[<] u)
            (𝓝 (dist (f.leftLim u) (f.leftLim t))) :=
          (hf.tendsto_nhdsLT_leftLim u).dist tendsto_const_nhds
        have hdist_lim : dist (f.leftLim u) (f.leftLim t) ≤ εm / 2 := le_of_tendsto htend hle
        exact ⟨mem_biUnion (by simp) hfu,
          mem_biUnion (by simp) (hball_m (hdist_lim.trans_lt (half_lt_self hεm)))⟩
      · exact ⟨mem_biUnion (by simp) hip, mem_biUnion (by simp) him⟩
      · have hcov_u := right_cover u htu ((mem_ball.mp hu).trans_le (min_le_left _ _))
        exact ⟨mem_biUnion (by simp) hcov_u.1, mem_biUnion (by simp) hcov_u.2⟩
  let W : Icc (0 : ℝ) s → Set (Icc (0 : ℝ) s) := fun t ↦ Classical.choose (hopen_data t)
  let F : Icc (0 : ℝ) s → Finset ι := fun t ↦
    Classical.choose (Classical.choose_spec (hopen_data t))
  have hspec : ∀ t, IsOpen (W t) ∧ t ∈ W t ∧
      ∀ u ∈ W t, f u ∈ (⋃ i ∈ F t, U i) ∧ f.leftLim u ∈ (⋃ i ∈ F t, U i) :=
    fun t ↦ Classical.choose_spec (Classical.choose_spec (hopen_data t))
  have : CompactSpace (Icc (0 : ℝ) s) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨T₀, hT₀⟩ := isCompact_univ.elim_finite_subcover W (fun t ↦ (hspec t).1)
    fun u _ ↦ mem_iUnion.mpr ⟨u, (hspec u).2.1⟩
  refine ⟨T₀.biUnion F, ?_⟩
  rintro y (⟨u, rfl⟩ | ⟨u, rfl⟩)
  · obtain ⟨t, htT, huW⟩ := mem_iUnion₂.mp (hT₀ (mem_univ u))
    obtain ⟨i, hiF, hyU⟩ := mem_iUnion₂.mp ((hspec t).2.2 u huW).1
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨t, htT, hiF⟩, hyU⟩
  · obtain ⟨t, htT, huW⟩ := mem_iUnion₂.mp (hT₀ (mem_univ u))
    obtain ⟨i, hiF, hyU⟩ := mem_iUnion₂.mp ((hspec t).2.2 u huW).2
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨t, htT, hiF⟩, hyU⟩

/-- Shifting and concatenating preserves boundedness preservation. -/
theorem IsBoundednessPreserving.shiftConcatFunctional {T s : ℝ} (hs : s ∈ Icc 0 T)
    {η : ℝ → E} (hη : IsCadlagIcc T η) {F : ℝ → (ℝ → E) → G}
    (hF : IsBoundednessPreserving T F) :
    IsBoundednessPreserving (T - s) (ProbabilityTheory.shiftConcatFunctional s η F) := by
  refine ⟨hF.1.shiftConcatFunctional hs hη, fun K hK r₀ hr₀ ↦ ?_⟩
  let η₀ : Icc (0 : ℝ) s → E := fun u ↦ η u.1
  have hη₀_cad : IsCadlag η₀ := hη.mono hs.2
  let Kη : Set E := Set.range η₀ ∪ Set.range η₀.leftLim
  have hKη : IsCompact Kη := isCompact_cadlag_range_union_leftLim hs.1 hη₀_cad
  let Kshift : Set E := (fun p : E × E ↦ η s + (p.1 - p.2)) '' (K ×ˢ K)
  have hKshift : IsCompact Kshift :=
    (hK.prod hK).image (continuous_const.add (continuous_fst.sub continuous_snd))
  have hK' : IsCompact (Kη ∪ Kshift) := hKη.union hKshift
  have hsr₀ : s + r₀ ∈ Icc 0 T := ⟨add_nonneg hs.1 hr₀.1, add_le_of_le_sub_left hr₀.2⟩
  obtain ⟨C, hC, hbd⟩ := hF.2 (Kη ∪ Kshift) hK' (s + r₀) hsr₀
  refine ⟨C, hC, fun r hr z hz hmem ↦ ?_⟩
  have hsr : s + r ∈ Icc 0 (s + r₀) := ⟨add_nonneg hs.1 hr.1, by linarith [hr.2]⟩
  refine hbd (s + r) hsr (contConcat s η z) (hη.contConcat hs hz) fun u hu ↦ ?_
  rcases le_or_gt u s with hus | hsu
  · rw [contConcat_eq_left hus]
    exact Or.inl (Or.inl ⟨⟨u, hu.1, hus⟩, rfl⟩)
  · rw [contConcat_eq_right hsu]
    have hus_mem : u - s ∈ Icc 0 r := ⟨sub_nonneg.mpr hsu.le, sub_le_iff_le_add'.mpr hu.2⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 r := left_mem_Icc.mpr hr.1
    exact Or.inr ⟨(z (u - s), z 0), ⟨hmem _ hus_mem, hmem _ h0_mem⟩, rfl⟩

end NonAnticipativeAndMetricClasses

section DupireDerivativeTransfer

variable {E G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Horizontal differentiability on `[0, T)` transfers under `shiftConcatFunctional s η` to
`[0, T - s)`. -/
theorem HasHorizDerivOn.shiftConcatFunctional [TopologicalSpace E] [AddGroup E] [ContinuousAdd E]
    [ContinuousSub E] {T s : ℝ} (hs : s ∈ Icc 0 T) {η : ℝ → E} (hη : IsCadlagIcc T η)
    {F DF : ℝ → (ℝ → E) → G} (hDF : HasHorizDerivOn T F DF) :
    HasHorizDerivOn (T - s) (ProbabilityTheory.shiftConcatFunctional s η F)
      (ProbabilityTheory.shiftConcatFunctional s η DF) := by
  refine ⟨hDF.1.shiftConcatFunctional hs hη, fun r hr z hz ↦ ?_⟩
  have hsr : s + r ∈ Ico 0 T := ⟨add_nonneg hs.1 hr.1, lt_tsub_iff_left.mp hr.2⟩
  have houter := hDF.2 (s + r) hsr (contConcat s η z) (hη.contConcat hs hz)
  have hinner : HasDerivWithinAt (fun u : ℝ ↦ s + u) 1 (Ioi r) r := by
    have hd : HasDerivAt (fun u : ℝ ↦ s + u) (0 + 1) r :=
      (hasDerivAt_const r s).add (hasDerivAt_id r)
    rw [zero_add] at hd
    exact hd.hasDerivWithinAt
  have hmaps : MapsTo (fun u : ℝ ↦ s + u) (Ioi r) (Ioi (s + r)) := fun u hu ↦ by
    change s + r < s + u
    linarith [mem_Ioi.mp hu]
  have hcomp := houter.scomp r hinner hmaps
  rw [one_smul] at hcomp
  dsimp only [Function.comp_def] at hcomp
  have heq : (fun u : ℝ ↦ F (s + u) (stopPath (s + r) (contConcat s η z))) =
      fun u : ℝ ↦ ProbabilityTheory.shiftConcatFunctional s η F u (stopPath r z) := by
    ext u
    rw [shiftConcatFunctional_stopPath s η F u hr.1 z]
  simpa only [heq, shiftConcatFunctional_apply] using hcomp

/-- Canonical horizontal derivative of `shiftConcatFunctional s η F` on `[0, T - s)`. -/
theorem HasHorizDerivOn.horizDeriv_shiftConcatFunctional [TopologicalSpace E] [AddGroup E]
    [ContinuousAdd E] [ContinuousSub E] {T s : ℝ} (hs : s ∈ Icc 0 T) {η : ℝ → E}
    (hη : IsCadlagIcc T η) {F DF : ℝ → (ℝ → E) → G} (hDF : HasHorizDerivOn T F DF)
    {r : ℝ} (hr : r ∈ Ico 0 (T - s)) {z : ℝ → E} (hz : IsCadlagIcc (T - s) z) :
    horizDeriv (T - s) (ProbabilityTheory.shiftConcatFunctional s η F) r z =
      ProbabilityTheory.shiftConcatFunctional s η DF r z :=
  (hDF.shiftConcatFunctional hs hη).horizDeriv_eq hr hz

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At `r = 0`, the vertical derivative of `shiftConcatFunctional s η F` vanishes identically,
because `contConcat s η (vertPerturb 0 e z) = stopPath s η` is independent of `e`. -/
theorem hasVertDerivAt_shiftConcatFunctional_zero (s : ℝ) (η : ℝ → E) (F : ℝ → (ℝ → E) → G)
    (z : ℝ → E) :
    HasVertDerivAt (shiftConcatFunctional s η F) (0 : E →L[ℝ] G) 0 z := by
  rw [hasVertDerivAt_iff]
  have heq : (fun e : E ↦ shiftConcatFunctional s η F 0 (vertPerturb 0 e z)) =
      fun _ : E ↦ F (s + 0) (stopPath s η) := by
    ext e
    exact shiftConcatFunctional_vertPerturb_zero s η F e z
  rw [heq]
  exact hasFDerivAt_const (F (s + 0) (stopPath s η)) 0

@[simp]
theorem vertDeriv_shiftConcatFunctional_zero (s : ℝ) (η : ℝ → E) (F : ℝ → (ℝ → E) → G)
    (z : ℝ → E) :
    vertDeriv (shiftConcatFunctional s η F) 0 z = 0 :=
  (hasVertDerivAt_shiftConcatFunctional_zero s η F z).vertDeriv_eq

/-- For strictly positive times `r ∈ (0, T - s]`, vertical differentiability transfers under
`shiftConcatFunctional s η` to `shiftConcatFunctional s η VF`. -/
theorem HasVertDerivOn.shiftConcatFunctional_of_pos {T s : ℝ} (hs : s ∈ Icc 0 T) {η : ℝ → E}
    (hη : IsCadlagIcc T η) {F : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G}
    (hVF : HasVertDerivOn T F VF) {r : ℝ} (hr : r ∈ Ioc 0 (T - s))
    {z : ℝ → E} (hz : IsCadlagIcc (T - s) z) :
    HasVertDerivAt (shiftConcatFunctional s η F) (shiftConcatFunctional s η VF r z) r z := by
  rw [hasVertDerivAt_iff]
  have hsr : s + r ∈ Icc 0 T := ⟨add_nonneg hs.1 hr.1.le, add_le_of_le_sub_left hr.2⟩
  have heq : (fun e : E ↦ shiftConcatFunctional s η F r (vertPerturb r e z)) =
      fun e : E ↦ F (s + r) (vertPerturb (s + r) e (contConcat s η z)) := by
    ext e
    exact shiftConcatFunctional_vertPerturb_pos s η F hr.1 e z
  rw [heq, shiftConcatFunctional_apply]
  exact hVF.2 (s + r) hsr (contConcat s η z) (hη.contConcat hs hz)

/-- Canonical vertical derivative of `shiftConcatFunctional s η F` at strictly positive times
`r > 0`. -/
theorem vertDeriv_shiftConcatFunctional_of_pos (s : ℝ) (η : ℝ → E) (F : ℝ → (ℝ → E) → G)
    {r : ℝ} (hr : 0 < r) (z : ℝ → E) :
    vertDeriv (shiftConcatFunctional s η F) r z =
      shiftConcatFunctional s η (vertDeriv F) r z := by
  rw [vertDeriv_def, shiftConcatFunctional_apply, vertDeriv_def]
  have heq : (fun e : E ↦ shiftConcatFunctional s η F r (vertPerturb r e z)) =
      fun e : E ↦ F (s + r) (vertPerturb (s + r) e (contConcat s η z)) := by
    ext e
    exact shiftConcatFunctional_vertPerturb_pos s η F hr e z
  rw [heq]

end DupireDerivativeTransfer

end ProbabilityTheory
