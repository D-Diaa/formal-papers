module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalAverage
import TauCeti.Analysis.Fourier.Wirtinger

/-!
# One-Dimensional Neumann–Poincaré Inequality on Bounded Intervals

Derives the sharp one-dimensional Neumann–Poincaré inequality on any bounded interval `[a, b]`
from Wirtinger's periodic inequality (`TauCeti.integral_norm_sub_average_sq_le`) via even reflection
onto `[a, 2b - a]`, under standard Lean axioms.

## Main declarations

* `MeasureTheory.intervalIntegral_sq_sub_average_le_pi_sq`: sharp interval Neumann–Poincaré
  inequality with constant `((b - a) / \pi)^2`.
-/

public section

namespace MeasureTheory

private theorem intervalIntegral_sq_sub_intervalAverage_le_pi_sq {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ∫ x in a..b, (f x - ⨍ y in a..b, f y) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, (f' x) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab; have h2ab : a < 2 * b - a := by linarith
  let F : ℝ → ℝ := fun t ↦ if t ≤ b then f t else f (2 * b - t)
  let F' : ℝ → ℝ := fun t ↦ if t ≤ b then f' t else -f' (2 * b - t)
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hrefl_maps : Set.MapsTo (fun s : ℝ ↦ 2 * b - s) (Set.Icc b (2 * b - a)) (Set.Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrefl_cont : Continuous (fun s : ℝ ↦ 2 * b - s) := continuous_const.sub continuous_id
  have hF_cont : ContinuousOn F (Set.Icc a (2 * b - a)) := by
    have hleft : ContinuousOn F (Set.Icc a b) := hfc.congr fun s hs ↦ by simp [F, hs.2]
    have hright : ContinuousOn F (Set.Icc b (2 * b - a)) := by
      refine (hfc.comp hrefl_cont.continuousOn hrefl_maps).congr fun s hs ↦ ?_
      by_cases hsb : s ≤ b
      · have hseq : s = b := le_antisymm hsb hs.1
        subst hseq; simp only [F, le_refl, ↓reduceIte]; congr 1; ring
      · simp [F, hsb]
    exact (Set.Icc_union_Icc_eq_Icc hab.le (by linarith : b ≤ 2 * b - a)).symm ▸
      hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  have hF_deriv : ∀ t ∈ Set.Ioo a (2 * b - a) \ ({b} : Set ℝ), HasDerivAt F (F' t) t := by
    rintro t ⟨ht, htb⟩; rw [Set.mem_singleton_iff] at htb
    rcases lt_or_gt_of_ne htb with hlt | hgt
    · simpa [F', hlt.le] using (hf t ⟨ht.1.le, hlt.le⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by simp [F, le_of_lt hs])
    · have hcomp := (hf (2 * b - t) ⟨by linarith [ht.2], by linarith⟩).comp t
        ((hasDerivAt_const t (2 * b)).sub (hasDerivAt_id t))
      simpa [F', not_le.mpr hgt, mul_neg, mul_one] using hcomp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by simp [F, not_le.mpr hs])
  have hF'_int : IntervalIntegrable F' volume a (2 * b - a) :=
    ((hf'.intervalIntegrable_of_Icc hab.le).congr fun t ht ↦ by
      rw [Set.uIoc_of_le hab.le] at ht; simp [F', ht.2]).trans
      ((((hf'.comp hrefl_cont.continuousOn hrefl_maps).neg).intervalIntegrable_of_Icc
        (by linarith)).congr fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht; simp [F', not_le.mpr ht.1])
  have hF_ac : AbsolutelyContinuousOnInterval F a (2 * b - a) :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := {b})
      (by simpa [Set.uIcc_of_le h2ab.le] using hF_cont) (Set.countable_singleton b)
      (by simpa [min_eq_left h2ab.le, max_eq_right h2ab.le] using hF_deriv) hF'_int
  have hF_ae : ∀ᵐ t, t ∈ Set.uIoc a (2 * b - a) → HasDerivAt F (F' t) t := by
    rw [ae_iff]; refine measure_mono_null (fun t ht ↦ ?_)
      ((Set.to_countable ({b, 2 * b - a} : Set ℝ)).measure_zero volume)
    push Not at ht; rw [Set.uIoc_of_le h2ab.le] at ht
    by_contra hnot; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact ht.2 (hF_deriv t ⟨⟨ht.1.1, lt_of_le_of_ne ht.1.2 hnot.2⟩, hnot.1⟩)
  have hF_eq : F a = F (2 * b - a) := by simp [F, hab.le, show ¬ (2 * b - a ≤ b) by linarith]
  have hF'_memLp : MemLp F' 2 (volume.restrict (Set.Ioc a (2 * b - a))) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
    refine MemLp.of_bound
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2ab.le).mp hF'_int).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases htb : t ≤ b
    · simp only [F', htb, ↓reduceIte]; exact hM t ⟨ht.1.le, htb⟩
    · simp only [F', htb, ↓reduceIte, norm_neg]
      exact hM (2 * b - t) ⟨by linarith [ht.2], by linarith [not_le.mp htb]⟩
  have hwirt := TauCeti.integral_norm_sub_average_sq_le h2ab hF_ac hF_ae hF_eq hF'_memLp
  have h_even_int : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc a b) →
      ∫ t in a..(2 * b - a), (if t ≤ b then g t else g (2 * b - t)) = 2 * ∫ t in a..b, g t := by
    intro g hg
    have hgL : IntervalIntegrable (fun t ↦ if t ≤ b then g t else g (2 * b - t)) volume a b :=
      (hg.intervalIntegrable_of_Icc hab.le).congr fun t ht ↦ by
        rw [Set.uIoc_of_le hab.le] at ht; simp [ht.2]
    have hgR : IntervalIntegrable (fun t ↦ if t ≤ b then g t else g (2 * b - t))
        volume b (2 * b - a) :=
      ((hg.comp hrefl_cont.continuousOn hrefl_maps).intervalIntegrable_of_Icc (by linarith)).congr
        fun t ht ↦ by rw [Set.uIoc_of_le (by linarith)] at ht; simp [not_le.mpr ht.1]
    have hL : ∫ t in a..b, (if t ≤ b then g t else g (2 * b - t)) = ∫ t in a..b, g t :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
        rw [Set.uIoc_of_le hab.le] at ht; simp [ht.2])
    have hR : ∫ t in b..(2 * b - a), (if t ≤ b then g t else g (2 * b - t)) = ∫ t in a..b, g t := by
      have h1 : ∫ t in b..(2 * b - a), (if t ≤ b then g t else g (2 * b - t)) =
          ∫ t in b..(2 * b - a), g (2 * b - t) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht; simp [not_le.mpr ht.1])
      rw [h1, intervalIntegral.integral_comp_sub_left g (2 * b)]; congr 1 <;> ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hgL hgR, hL, hR]; ring
  have havg : ⨍ y in a..(2 * b - a), F y = ⨍ y in a..b, f y := by
    rw [interval_average_eq, interval_average_eq, smul_eq_mul, smul_eq_mul, h_even_int f hfc,
      show 2 * b - a - a = 2 * (b - a) by ring]; field_simp [hba.ne']
  have hlhs : ∫ x in a..(2 * b - a), ‖F x - ⨍ y in a..(2 * b - a), F y‖ ^ 2 =
      2 * ∫ x in a..b, (f x - ⨍ y in a..b, f y) ^ 2 := by
    rw [havg, show (fun x ↦ ‖F x - ⨍ y in a..b, f y‖ ^ 2) = fun x ↦
        if x ≤ b then (f x - ⨍ y in a..b, f y) ^ 2 else (f (2 * b - x) - ⨍ y in a..b, f y) ^ 2
        from funext fun x ↦ by by_cases hx : x ≤ b <;> simp [F, hx, Real.norm_eq_abs, sq_abs]]
    exact h_even_int (fun t ↦ (f t - ⨍ y in a..b, f y) ^ 2) ((hfc.sub continuousOn_const).pow 2)
  have hrhs : ∫ x in a..(2 * b - a), ‖F' x‖ ^ 2 = 2 * ∫ x in a..b, (f' x) ^ 2 := by
    rw [show (fun x ↦ ‖F' x‖ ^ 2) = fun x ↦ if x ≤ b then (f' x) ^ 2 else (f' (2 * b - x)) ^ 2
        from funext fun x ↦ by by_cases hx : x ≤ b <;> simp [F', hx, Real.norm_eq_abs, sq_abs]]
    exact h_even_int (fun t ↦ (f' t) ^ 2) (hf'.pow 2)
  rw [hlhs, hrhs, show (2 * b - a - a) / (2 * Real.pi) = (b - a) / Real.pi from by
    rw [show 2 * b - a - a = 2 * (b - a) by ring]; field_simp [Real.pi_ne_zero]] at hwirt; linarith

/-- **One-dimensional Neumann–Poincaré inequality on `[a, b]`:** for any continuously
differentiable function `f` with derivative `f'` on `[a, b]`,
`∫ x in a..b, (f x - (b - a)⁻¹ * ∫ y in a..b, f y)^2 ≤ ((b - a) / π)^2 * ∫ x in a..b, (f' x)^2`.
-/
theorem intervalIntegral_sq_sub_average_le_pi_sq {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ∫ x in a..b, (f x - (b - a)⁻¹ * ∫ y in a..b, f y) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, (f' x) ^ 2 := by
  simpa only [interval_average_eq, smul_eq_mul] using
    intervalIntegral_sq_sub_intervalAverage_le_pi_sq hab hf hf'

end MeasureTheory
