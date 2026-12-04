module

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Basic
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Non-Separability of Classical and Distributional Bounded-Variation Spaces

This module constructs quantitative uncountable separated step families and proves non-separability
both for the classical pointwise space `BoundedVariationFun (Set.Icc a b) E` (for any nontrivial
normed additive commutative group `E`) and for the distributional space
`TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` on any nondegenerate real interval `a < b`.

## Main declarations

* `BoundedVariationFun.stepIndicatorBV`,
  `BoundedVariationFun.variation_stepIndicatorBV_le`,
  `BoundedVariationFun.two_mul_norm_le_variation_stepIndicatorBV_sub`,
  `BoundedVariationFun.two_mul_norm_le_norm_stepIndicatorBV_sub`,
  `BoundedVariationFun.not_separableSpace_Icc`: step-indicator family, quantitative `2 * ‖v‖`
  variation/norm separation, and non-separability of classical `BV([a, b]; E)`.
* `TauCeti.BV.memBV_indicator_Ioo`, `TauCeti.BV.stepIooBV`, `TauCeti.BV.coeFn_stepIooBV`,
  `TauCeti.BV.two_le_totalVariationOn_stepIooBV_sub`,
  `TauCeti.BV.two_le_toReal_totalVariationOn_stepIooBV_sub`,
  `TauCeti.BV.two_le_norm_stepIooBV_sub`, `TauCeti.BV.not_separableSpace_Ioo`: open-interval step
  family, quantitative distributional total-variation/norm separation, and non-separability of
  `TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩`.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped ENNReal

private lemma not_separableSpace_of_dist_ge_on_Ioo {X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) (φ : ℝ → X)
    (hsep : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≠ t → 2 * ε ≤ dist (φ s) (φ t)) : False := by
  have : Nonempty X := ⟨φ a⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hex : ∀ s, s ∈ Ioo a b → ∃ y, y ∈ D ∧ dist (φ s) y < ε := fun s _ ↦ by
    obtain ⟨y, hyB, hyD⟩ := hD_dense.inter_open_nonempty (Metric.ball (φ s) ε) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hε)
    exact ⟨y, hyD, Metric.mem_ball'.mp hyB⟩
  choose! p hp_mem hp_dist using hex
  have hmaps : MapsTo p (Ioo a b) D := fun s hs ↦ hp_mem s hs
  have hinj : InjOn p (Ioo a b) := fun s hs t ht hp_eq ↦ by
    by_contra hne
    have hlow : 2 * ε ≤ dist (φ s) (φ t) := hsep s hs t ht hne
    have htri : dist (φ s) (φ t) ≤ dist (φ s) (p s) + dist (p t) (φ t) := by
      rw [← hp_eq]; exact dist_triangle (φ s) (p s) (φ t)
    rw [dist_comm (p t) (φ t)] at htri; linarith [hp_dist s hs, hp_dist t ht]
  exact (Cardinal.Real.Ioo_countable_iff.mp (hmaps.countable_of_injOn hinj hD_count)).not_gt hab

/-! ### Non-separability of classical `BoundedVariationFun` on `[a, b]` -/

namespace BoundedVariationFun

section NonSeparability

variable {E : Type*} [NormedAddCommGroup E]

private lemma eVariationOn_stepIndicator_le (a b t : ℝ) (v : E) :
    eVariationOn (fun x : Icc a b ↦ if (x : ℝ) ≤ t then v else 0) univ ≤ ‖v‖ₑ := by
  let g : Icc a b → E := fun x ↦ if (x : ℝ) ≤ t then v else 0
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  let S : Finset ℕ := (Finset.range n).filter fun i ↦ (u i : ℝ) ≤ t ∧ t < (u (i + 1) : ℝ)
  have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle : (u (i + 1) : ℝ) ≤ (u j : ℝ) := hu (Nat.succ_le_of_lt hij)
      exact absurd ((hi'.2.trans_le hle).trans_le hj'.1) (lt_irrefl t)
    · rfl
    · have hle : (u (j + 1) : ℝ) ≤ (u i : ℝ) := hu (Nat.succ_le_of_lt hji)
      exact absurd ((hj'.2.trans_le hle).trans_le hi'.1) (lt_irrefl t)
  calc
    ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) = ∑ _i ∈ S, ‖v‖ₑ := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun i ↦ (u i : ℝ) ≤ t ∧ t < (u (i + 1) : ℝ))]
      have hzero : ∑ i ∈ (Finset.range n).filter
          (fun i ↦ ¬ ((u i : ℝ) ≤ t ∧ t < (u (i + 1) : ℝ))),
          edist (g (u (i + 1))) (g (u i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot := (Finset.mem_filter.mp hi).2
        by_cases hui : (u i : ℝ) ≤ t
        · simp [g, hui, show (u (i + 1) : ℝ) ≤ t from le_of_not_gt fun hgt ↦ hnot ⟨hui, hgt⟩]
        · have hstep : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
          simp [g, hui, show ¬ (u (i + 1) : ℝ) ≤ t from fun hle ↦ hui (hstep.trans hle)]
      rw [hzero, add_zero]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := (Finset.mem_filter.mp hi).2
      simp [g, hi'.1, not_le_of_gt hi'.2, eDist_eq_eNorm_sub]
    _ = S.card • ‖v‖ₑ := Finset.sum_const _
    _ ≤ 1 • ‖v‖ₑ := by gcongr
    _ = ‖v‖ₑ := one_nsmul _

/-- Left step indicator `x ↦ if (x : ℝ) ≤ t then v else 0` in `BoundedVariationFun (Icc a b) E`. -/
def stepIndicatorBV {a b : ℝ} (t : ℝ) (v : E) : BoundedVariationFun (Icc a b) E :=
  ⟨fun x ↦ if (x : ℝ) ≤ t then v else 0,
    by exact ne_top_of_le_ne_top (eNorm_ne_top (x := v)) (eVariationOn_stepIndicator_le a b t v)⟩

@[simp, grind =] theorem stepIndicatorBV_apply {a b : ℝ} (t : ℝ) (v : E) (x : Icc a b) :
    stepIndicatorBV (a := a) (b := b) t v x = if (x : ℝ) ≤ t then v else 0 := (rfl)

/-- The total variation of `stepIndicatorBV t v` on `Set.Icc a b` is at most `‖v‖`. -/
theorem variation_stepIndicatorBV_le {a b : ℝ} (t : ℝ) (v : E) :
    (stepIndicatorBV (a := a) (b := b) t v).variation ≤ ‖v‖ := by
  rw [variation_def]
  have h := ENNReal.toReal_mono (eNorm_ne_top (x := v)) (eVariationOn_stepIndicator_le a b t v)
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg v)] at h

/-- For distinct interior jump points `s, t ∈ Set.Ioo a b` (`s ≠ t`), the variation of
`stepIndicatorBV s v - stepIndicatorBV t v` on `Set.Icc a b` is at least `2 * ‖v‖`. -/
theorem two_mul_norm_le_variation_stepIndicatorBV_sub {a b s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (hst : s ≠ t) (v : E) :
    2 * ‖v‖ ≤ (stepIndicatorBV (a := a) (b := b) s v - stepIndicatorBV t v).variation := by
  wlog hlt : s < t generalizing s t
  · rw [← variation_neg, neg_sub]
    exact this ht hs hst.symm (lt_of_le_of_ne (le_of_not_gt hlt) hst.symm)
  have hab : a ≤ b := (hs.1.trans (hlt.trans ht.2)).le
  let x₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let x₁ : Icc a b := ⟨t, (hs.1.trans hlt).le, ht.2.le⟩
  let x₂ : Icc a b := ⟨b, hab, le_rfl⟩
  let d := stepIndicatorBV (a := a) (b := b) s v - stepIndicatorBV t v
  have hx₀ : d x₀ = 0 := by simp [d, x₀, hs.1.le, (hs.1.trans hlt).le]
  have hx₁ : d x₁ = -v := by simp [d, x₁, not_le_of_gt hlt]
  have hx₂ : d x₂ = 0 := by simp [d, x₂, not_le_of_gt (hlt.trans ht.2), not_le_of_gt ht.2]
  let p : ℕ → Icc a b := fun i ↦ if i = 0 then x₀ else if i = 1 then x₁ else x₂
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun i ↦ by
    rcases i with _ | _ | i; · exact (hs.1.trans hlt).le
    · exact ht.2.le
    · exact le_rfl
  have hsum := eVariationOn.sum_le (f := d) (s := univ) (n := 2) hp_mono (fun i ↦ mem_univ (p i))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  change edist (d x₁) (d x₀) + edist (d x₂) (d x₁) ≤ eVariationOn d univ at hsum
  rw [hx₀, hx₁, hx₂, edist_dist, edist_dist, dist_zero_right, dist_zero_left, norm_neg,
    ← ENNReal.ofReal_add (norm_nonneg v) (norm_nonneg v), ← two_mul] at hsum
  exact (ENNReal.ofReal_le_iff_le_toReal d.boundedVariationOn).mp hsum

/-- For distinct `s, t ∈ Set.Ioo a b` (`s ≠ t`),
`2 * ‖v‖ ≤ ‖stepIndicatorBV s v - stepIndicatorBV t v‖`. -/
theorem two_mul_norm_le_norm_stepIndicatorBV_sub {a b s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (hst : s ≠ t) (v : E) :
    2 * ‖v‖ ≤ ‖stepIndicatorBV (a := a) (b := b) s v - stepIndicatorBV t v‖ :=
  (two_mul_norm_le_variation_stepIndicatorBV_sub hs ht hst v).trans (variation_le_norm _)

/-- **Non-Separability of Classical `BV([a, b]; E)`**: for `a < b` and `[Nontrivial E]`,
`BoundedVariationFun (Set.Icc a b) E` is not separable. -/
theorem not_separableSpace_Icc {a b : ℝ} (hab : a < b) [Nontrivial E] :
    ¬ TopologicalSpace.SeparableSpace (BoundedVariationFun (Icc a b) E) := by
  intro hsep_inst; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine not_separableSpace_of_dist_ge_on_Ioo hab (norm_pos_iff.mpr hv)
    (fun t ↦ stepIndicatorBV (a := a) (b := b) t v) fun s hs t ht hst ↦ ?_
  rw [dist_eq_norm]; exact two_mul_norm_le_norm_stepIndicatorBV_sub hs ht hst v

end NonSeparability

end BoundedVariationFun

/-! ### Non-separability of distributional `TauCeti.BV` on `(a, b)` -/

namespace TauCeti.BV

private def stepIicReal (t : ℝ) : ℝ → ℝ := fun x ↦ if x ≤ t then 1 else 0

private lemma boundedVariationOn_stepIicReal (t : ℝ) :
    BoundedVariationOn (stepIicReal t) univ := by
  have hmono : MonotoneOn (-stepIicReal t) univ := fun x _ y _ hxy ↦ by
    simp only [Pi.neg_apply, stepIicReal]; split_ifs <;> linarith
  have hbv := hmono.boundedVariationOn (C := 1) fun x _ ↦ by
    simp only [Pi.neg_apply, stepIicReal]; split_ifs <;> norm_num
  rwa [BoundedVariationOn, eVariationOn.neg] at hbv

private lemma memBV_stepIicReal (a b t : ℝ) :
    TauCeti.MemBV MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩ (stepIicReal t) := by
  have hbv := boundedVariationOn_stepIicReal t
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Ioo a b)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint : MeasureTheory.Integrable (stepIicReal t) (MeasureTheory.volume.restrict (Ioo a b)) :=
    MeasureTheory.Integrable.of_bound
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable) 1
      (.of_forall fun x ↦ by simp only [stepIicReal]; split_ifs <;> norm_num)
  exact TauCeti.memBV_iff.mpr ⟨hint, hbv.totalVariationOn_lt_top ⟨Ioo a b, isOpen_Ioo⟩⟩

private lemma rightLim_stepIicReal_sub_eq {s t : ℝ} (hst : s < t) (x : ℝ) :
    (x < s → (stepIicReal s - stepIicReal t).rightLim x = 0) ∧
      (x ∈ Ioo s t → (stepIicReal s - stepIicReal t).rightLim x = -1) ∧
      (t < x → (stepIicReal s - stepIicReal t).rightLim x = 0) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hev : stepIicReal s - stepIicReal t =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [stepIicReal, (mem_Iio.mp hy).le, ((mem_Iio.mp hy).trans hst).le]
    rw [(continuousAt_const.congr hev.symm).continuousWithinAt.rightLim_eq]
    simp [stepIicReal, hx.le, (hx.trans hst).le]
  · have hev : stepIicReal s - stepIicReal t =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      simp [stepIicReal, not_le_of_gt hy.1, hy.2.le]
    rw [(continuousAt_const.congr hev.symm).continuousWithinAt.rightLim_eq]
    simp [stepIicReal, not_le_of_gt hx.1, hx.2.le]
  · have hev : stepIicReal s - stepIicReal t =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hty : t < y := mem_Ioi.mp hy
      simp [stepIicReal, not_le_of_gt (hst.trans hty), not_le_of_gt hty]
    rw [(continuousAt_const.congr hev.symm).continuousWithinAt.rightLim_eq]
    simp [stepIicReal, not_le_of_gt (hst.trans hx), not_le_of_gt hx]

private lemma indicator_Ioo_one_ae_eq (a t : ℝ) :
    (Ioo a t).indicator (1 : ℝ → ℝ) =ᵐ[MeasureTheory.volume]
      stepIicReal (max a t) - stepIicReal a := by
  refine (indicator_ae_eq_of_ae_eq_set MeasureTheory.Ioo_ae_eq_Ioc).trans
    (.of_forall fun x ↦ ?_)
  simp only [indicator_apply, mem_Ioc, Pi.one_apply, Pi.sub_apply, stepIicReal, le_max_iff,
    ← not_le (α := ℝ)]
  by_cases hxa : x ≤ a <;> by_cases hxt : x ≤ t <;> simp [hxa, hxt]

/-- The open-interval indicator `(Set.Ioo a t).indicator 1` belongs to `TauCeti.MemBV` on `(a, b)`
with respect to Lebesgue measure. -/
theorem memBV_indicator_Ioo (a b t : ℝ) :
    TauCeti.MemBV MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩ ((Ioo a t).indicator 1) :=
  (TauCeti.memBV_congr_ae (MeasureTheory.ae_restrict_of_ae (indicator_Ioo_one_ae_eq a t))).mpr
    ((memBV_stepIicReal a b (max a t)).sub (memBV_stepIicReal a b a))

/-- The equivalence class `[(Set.Ioo a t).indicator 1]` of the open-interval step indicator in the
distributional bounded-variation space `TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩`. -/
def stepIooBV (a b t : ℝ) : TauCeti.BV MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩ :=
  ofFunction ((Ioo a t).indicator 1) (memBV_indicator_Ioo a b t)

/-- Defining construction of `stepIooBV a b t` via `TauCeti.BV.ofFunction` applied to
`(Set.Ioo a t).indicator 1`. -/
theorem stepIooBV_def (a b t : ℝ) :
    stepIooBV a b t = ofFunction ((Ioo a t).indicator 1) (memBV_indicator_Ioo a b t) := (rfl)

/-- Any representative of `stepIooBV a b t` agrees almost everywhere on `Set.Ioo a b` with
`(Set.Ioo a t).indicator 1`. -/
theorem coeFn_stepIooBV (a b t : ℝ) :
    ((stepIooBV a b t : TauCeti.BV MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩) : ℝ → ℝ)
      =ᵐ[MeasureTheory.volume.restrict (Ioo a b)] (Ioo a t).indicator 1 :=
  coeFn_ofFunction ((Ioo a t).indicator 1) (memBV_indicator_Ioo a b t)

/-- For distinct jump points `s, t ∈ Set.Ioo a b` (`s ≠ t`), the distributional total variation of
`stepIooBV a b t - stepIooBV a b s` on `(a, b)` is at least `ENNReal.ofReal 2`. -/
theorem two_le_totalVariationOn_stepIooBV_sub {a b s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (hst : s ≠ t) :
    ENNReal.ofReal 2 ≤ TauCeti.totalVariationOn MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩
      ((stepIooBV a b t - stepIooBV a b s :
        TauCeti.BV MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩) : ℝ → ℝ) := by
  wlog hlt : s < t generalizing s t
  · let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
    have hneg : ((stepIooBV a b t - stepIooBV a b s : TauCeti.BV MeasureTheory.volume Ω) : ℝ → ℝ)
        =ᵐ[MeasureTheory.volume.restrict Ω]
        -((stepIooBV a b s - stepIooBV a b t : TauCeti.BV MeasureTheory.volume Ω) : ℝ → ℝ) := by
      rw [← neg_sub (stepIooBV a b s) (stepIooBV a b t)]
      exact coeFn_neg (stepIooBV a b s - stepIooBV a b t)
    rw [TauCeti.totalVariationOn_congr_ae hneg, TauCeti.totalVariationOn_neg]
    exact this ht hs hst.symm (lt_of_le_of_ne (le_of_not_gt hlt) hst.symm)
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hdiff : (Ioo a t).indicator (1 : ℝ → ℝ) - (Ioo a s).indicator 1 =ᵐ[MeasureTheory.volume]
      -(stepIicReal s - stepIicReal t) := by
    refine ((indicator_Ioo_one_ae_eq a t).sub (indicator_Ioo_one_ae_eq a s)).trans
      (.of_forall fun x ↦ ?_)
    rw [max_eq_right ht.1.le, max_eq_right hs.1.le]; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  have hae : ((stepIooBV a b t - stepIooBV a b s : TauCeti.BV MeasureTheory.volume Ω) : ℝ → ℝ)
      =ᵐ[MeasureTheory.volume.restrict Ω] -(stepIicReal s - stepIicReal t) :=
    ((coeFn_sub _ _).trans ((coeFn_stepIooBV a b t).sub (coeFn_stepIooBV a b s))).trans
      (MeasureTheory.ae_restrict_of_ae hdiff)
  have hbv_sub : BoundedVariationOn (stepIicReal s - stepIicReal t) univ :=
    (boundedVariationOn_stepIicReal s).sub (boundedVariationOn_stepIicReal t)
  let x₀ : ℝ := (a + s) / 2
  let x₁ : ℝ := (s + t) / 2
  let x₂ : ℝ := (t + b) / 2
  let p : ℕ → ℝ := fun i ↦ if i = 0 then x₀ else if i = 1 then x₁ else x₂
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun i ↦ by
    rcases i with _ | _ | i
    · change x₀ ≤ x₁; simp only [x₀, x₁]; linarith [hs.1]
    · change x₁ ≤ x₂; simp only [x₁, x₂]; linarith [ht.2]
    · exact le_rfl
  have hp_mem : ∀ i, p i ∈ Ioo a b := fun i ↦ by
    rcases i with _ | _ | i
    · change x₀ ∈ Ioo a b; simp only [x₀]; exact ⟨by linarith [hs.1], by linarith [hs.1, hlt, ht.2]⟩
    · change x₁ ∈ Ioo a b; simp only [x₁]
      exact ⟨by linarith [hs.1, hlt], by linarith [hs.1, hlt, ht.2]⟩
    · change x₂ ∈ Ioo a b; simp only [x₂]; exact ⟨by linarith [hs.1, hlt, ht.2], by linarith [ht.2]⟩
  have hsum := eVariationOn.sum_le (f := (stepIicReal s - stepIicReal t).rightLim) (s := Ioo a b)
    (n := 2) hp_mono hp_mem
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hr0 := (rightLim_stepIicReal_sub_eq hlt x₀).1 (by simp only [x₀]; linarith [hs.1])
  have hr1 := (rightLim_stepIicReal_sub_eq hlt x₁).2.1
    ⟨by simp only [x₁]; linarith, by simp only [x₁]; linarith⟩
  have hr2 := (rightLim_stepIicReal_sub_eq hlt x₂).2.2 (by simp only [x₂]; linarith [ht.2])
  change edist ((stepIicReal s - stepIicReal t).rightLim x₁)
      ((stepIicReal s - stepIicReal t).rightLim x₀) +
    edist ((stepIicReal s - stepIicReal t).rightLim x₂)
      ((stepIicReal s - stepIicReal t).rightLim x₁) ≤ _ at hsum
  rw [hr0, hr1, hr2, edist_dist, edist_dist] at hsum
  norm_num [Real.dist_eq] at hsum
  rw [TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_neg,
    hbv_sub.totalVariationOn_Ioo_eq_eVariationOn_rightLim, ENNReal.ofReal_ofNat]
  exact hsum

/-- Real-valued distributional total variation bound `2 ≤ |D(u_t - u_s)|((a, b)).toReal` for
distinct `s, t ∈ Set.Ioo a b`. -/
theorem two_le_toReal_totalVariationOn_stepIooBV_sub {a b s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (hst : s ≠ t) :
    (2 : ℝ) ≤ (TauCeti.totalVariationOn MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩
      ((stepIooBV a b t - stepIooBV a b s :
        TauCeti.BV MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩) : ℝ → ℝ)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal
    (stepIooBV a b t - stepIooBV a b s).totalVariationOn_lt_top.ne).mp
    (two_le_totalVariationOn_stepIooBV_sub hs ht hst)

/-- For distinct jump points `s, t ∈ Set.Ioo a b` (`s ≠ t`), the distributional `BV` norm satisfies
`2 ≤ ‖stepIooBV a b t - stepIooBV a b s‖`. -/
theorem two_le_norm_stepIooBV_sub {a b s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (hst : s ≠ t) :
    (2 : ℝ) ≤ ‖stepIooBV a b t - stepIooBV a b s‖ := by
  rw [TauCeti.BV.norm_def]
  linarith [two_le_toReal_totalVariationOn_stepIooBV_sub hs ht hst,
    norm_nonneg (stepIooBV a b t - stepIooBV a b s).toL1]

/-- **Non-Separability of Distributional `TauCeti.BV` on `(a, b)`**: for any `a < b` in `ℝ`, the
Banach space `TauCeti.BV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` is not separable. -/
theorem not_separableSpace_Ioo {a b : ℝ} (hab : a < b) :
    ¬ TopologicalSpace.SeparableSpace (TauCeti.BV MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩) := by
  intro hsep_inst
  refine not_separableSpace_of_dist_ge_on_Ioo hab zero_lt_one (stepIooBV a b) fun s hs t ht hst ↦ ?_
  rw [dist_eq_norm, mul_one]; exact two_le_norm_stepIooBV_sub ht hs hst.symm

end TauCeti.BV

end
