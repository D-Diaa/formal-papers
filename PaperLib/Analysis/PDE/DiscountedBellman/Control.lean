/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convex.StrictTangent

/-!
# One-Dimensional Infinite-Horizon Discounted Optimal Control

One-dimensional infinite-horizon discounted optimal control in fixed-frame $(t, x)$ and
moving-frame (similarity) coordinates $(t, s)$ at wave speed $c \in \mathbb{R}$, modeled on
`MemLp α ⊤ (volume.restrict (Ioi 0))`, `intervalIntegral`, `MeasureTheory.integral`, and `sSup`.

## Main declarations

* **Admissible controls**: `IsAdmissibleControl`, `isAdmissibleControl_def`,
  `isAdmissibleControl_iff`, `memLp_restrict_Ioi_iff_shift`, `isAdmissibleControl_const`,
  `isAdmissibleControl_add`, `isAdmissibleControl_neg`, `isAdmissibleControl_sub`,
  `isAdmissibleControl_smul`, `isAdmissibleControl_const_mul`, `isAdmissibleControl_max`,
  `isAdmissibleControl_min`, `isAdmissibleControl_shift`, `isAdmissibleControl_piecewise`,
  `IsAdmissibleControl.comp_continuous`, `IsAdmissibleControl.exists_ae_abs_le`,
  `IsAdmissibleControl.intervalIntegrable`, `not_isAdmissibleControl_id`.
* **Trajectories**: `controlTrajectory`, `similarityTrajectory`,
  `similarityTrajectory_eq_controlTrajectory_sub`, `similarityTrajectory_shift`,
  `similarityTrajectory_congr_ae`, `continuousOn_controlTrajectory`,
  `continuous_controlTrajectory`, `continuousOn_similarityTrajectory`,
  `continuous_similarityTrajectory`, `abs_controlTrajectory_sub_le`,
  `abs_similarityTrajectory_sub_le`, `lipschitzOnWith_similarityTrajectory`,
  `lipschitzWith_similarityTrajectory`, `ae_hasDerivAt_controlTrajectory`,
  `ae_hasDerivAt_similarityTrajectory`.
* **Payoffs & traveling-wave reduction**: `discountedPayoff`, `discountedPayoffSet`,
  `discountedValueFun`, `similarityPayoff`, `similarityPayoffSet`, `similarityValueFun`,
  `IsOptimalSimilarityControl`, `discountedPayoff_travelingWave`,
  `discountedPayoff_travelingWave_zero`, `discountedValueFun_travelingWave`,
  `discountedValueFun_travelingWave_zero`.
* **Integrability, IBP, splitting, DPP & regularity**: `integrableOn_exp_neg_mul_Ioi`,
  `integral_exp_neg_mul_Ioi`, `integral_exp_neg_mul_interval`, `integrableOn_mul_exp_neg_mul_Ioi`,
  `integrableOn_exp_neg_mul_similarityTrajectory_sub`,
  `integrableOn_exp_neg_mul_similarityTrajectory_abs`,
  `integrableOn_similarityPayoff_of_linearGrowth`, `integrableOn_similarityPayoff_of_bounded`,
  `integral_exp_neg_mul_similarityTrajectory_sub_interval`, `integral_exp_neg_mul_sub_const_eq`,
  `similarityPayoff_const_self`, `similarityPayoff_const`, `similarityPayoff_split`,
  `nonempty_similarityPayoffSet`, `bddAbove_similarityPayoffSet`, `le_similarityValueFun`,
  `similarityValueFun_le_iff`, `isOptimalSimilarityControl_iff_eq_valueFun`,
  `similarityValueFun_le_sup_split`, `sup_split_le_similarityValueFun`, `similarityValueFun_dpp`,
  `abs_similarityValueFun_sub_le_of_lipschitz`, `uniformContinuous_similarityValueFun`,
  `continuous_similarityValueFun`, `affine_potential_finite_horizon_identity`,
  `affine_potential_finite_horizon_comparison`,
  `affine_potential_finite_horizon_comparison_eq_iff`.
* **Witnesses**: `similarityValueFun_half_sq_const_one`,
  `isOptimalSimilarityControl_half_sq_const_one_iff`,
  `isOptimalSimilarityControl_half_sq_const_one_zero`,
  `not_isOptimalSimilarityControl_half_sq_const_one_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti.PDE

/-! ### Private measure-theoretic helpers -/

private lemma measurePreserving_add_right_Ioi (t₀ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + t₀)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi t₀)) := by
  have himg : (fun s : ℝ ↦ s + t₀) ⁻¹' Ioi t₀ = Ioi (0 : ℝ) := by ext s; simp
  simpa only [himg] using
    (measurePreserving_add_right volume t₀).restrict_preimage (s := Ioi t₀) measurableSet_Ioi

private lemma measurePreserving_sub_right_Ioi (t₀ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s - t₀)
      (volume.restrict (Ioi t₀)) (volume.restrict (Ioi (0 : ℝ))) := by
  have himg : (fun s : ℝ ↦ s - t₀) ⁻¹' Ioi (0 : ℝ) = Ioi t₀ := by ext s; simp
  simpa only [himg] using
    (measurePreserving_sub_right volume t₀).restrict_preimage (s := Ioi (0 : ℝ)) measurableSet_Ioi

private lemma ioi_ae_eq_ioo_union_ioi {T : ℝ} (hT : 0 ≤ T) :
    (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) T ∪ Ioi T : Set ℝ) := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (t := {T}) (fun t ⟨ht0, hnot⟩ ↦ ?_) Real.volume_singleton,
    measure_mono_null (t := ∅) (fun t ⟨ht, hnot⟩ ↦ ?_) measure_empty⟩
  · simp only [mem_union, mem_Ioo, mem_Ioi, not_or, not_and, not_lt] at hnot
    exact mem_singleton_iff.2 (le_antisymm hnot.2 (hnot.1 ht0))
  · exact ht.elim (fun h ↦ hnot h.1) (fun h ↦ hnot (lt_of_le_of_lt hT h))

private lemma intervalIntegrable_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.2 <| (hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

/-! ### Admissible controls -/

section AdmissibleControls

/-- An admissible infinite-horizon control on $(0, \infty)$ is an essentially bounded measurable
function $\alpha \in L^\infty((0, \infty), \mathbb{R})$. -/
def IsAdmissibleControl (α : ℝ → ℝ) : Prop := MemLp α ⊤ (volume.restrict (Ioi (0 : ℝ)))

theorem isAdmissibleControl_def (α : ℝ → ℝ) :
    IsAdmissibleControl α = MemLp α ⊤ (volume.restrict (Ioi (0 : ℝ))) := rfl

@[simp, grind =]
theorem isAdmissibleControl_iff {α : ℝ → ℝ} :
    IsAdmissibleControl α ↔
      AEStronglyMeasurable α (volume.restrict (Ioi (0 : ℝ))) ∧
        ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), |α t| ≤ M := by
  rw [isAdmissibleControl_def]
  refine ⟨fun h ↦ ?_, fun ⟨hm, M, hM⟩ ↦ memLp_top_of_bound hm M (hM.mono fun _ ht ↦ by
      simpa only [Real.norm_eq_abs] using ht)⟩
  have hne : eLpNormEssSup α (volume.restrict (Ioi (0 : ℝ))) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top h.aestronglyMeasurable]; exact h.eLpNorm_lt_top.ne
  refine ⟨h.aestronglyMeasurable, (eLpNormEssSup α (volume.restrict (Ioi (0 : ℝ)))).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := α) (μ := volume.restrict (Ioi (0 : ℝ)))] with t ht
  simpa only [← Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm] using ht

namespace IsAdmissibleControl
variable {α β f : ℝ → ℝ}

theorem memLp (hα : IsAdmissibleControl α) : MemLp α ⊤ (volume.restrict (Ioi (0 : ℝ))) := hα

theorem aestronglyMeasurable (hα : IsAdmissibleControl α) :
    AEStronglyMeasurable α (volume.restrict (Ioi (0 : ℝ))) := MemLp.aestronglyMeasurable hα

theorem exists_ae_abs_le (hα : IsAdmissibleControl α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), |α t| ≤ M := by
  obtain ⟨_, M, hM⟩ := isAdmissibleControl_iff.1 hα
  exact ⟨max M 0, le_max_right M 0, hM.mono fun _ ht ↦ ht.trans (le_max_left M 0)⟩

theorem of_ae_abs_le (hm : AEStronglyMeasurable α (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hM : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), |α t| ≤ M) : IsAdmissibleControl α :=
  isAdmissibleControl_iff.2 ⟨hm, M, hM⟩

theorem congr_ae (hα : IsAdmissibleControl α)
    (h : α =ᵐ[volume.restrict (Ioi (0 : ℝ))] β) : IsAdmissibleControl β := MemLp.ae_eq h hα

theorem comp_continuous (hα : IsAdmissibleControl α) (hf : Continuous f) :
    IsAdmissibleControl (fun t ↦ f (α t)) := by
  obtain ⟨M, _, hM⟩ := hα.exists_ae_abs_le
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hf.continuousOn
  exact of_ae_abs_le (hf.comp_aestronglyMeasurable hα.aestronglyMeasurable) (M := K) <|
    hM.mono fun _ ht ↦ by simpa only [Real.norm_eq_abs] using hK _ (abs_le.1 ht)

theorem integrableOn_Ioc (hα : IsAdmissibleControl α) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn α (Ioc a b) volume := by
  obtain ⟨M, _, hM⟩ := hα.exists_ae_abs_le
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_le_of_lt ha hx.1
  exact (integrableOn_const (C := M) (by simp)).mono'
    (hα.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))
    ((ae_restrict_of_ae_restrict_of_subset hsub hM).mono fun _ ht ↦ by
      simpa only [Real.norm_eq_abs] using ht)

theorem intervalIntegrable (hα : IsAdmissibleControl α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable α volume a b := by
  rw [intervalIntegrable_iff]
  rcases le_total a b with hab | hba
  · rw [uIoc_of_le hab]; exact hα.integrableOn_Ioc ha
  · rw [uIoc_of_ge hba]; exact hα.integrableOn_Ioc hb

end IsAdmissibleControl

theorem isAdmissibleControl_of_memLp_volume {α : ℝ → ℝ} (hα : MemLp α ⊤ volume) :
    IsAdmissibleControl α := hα.restrict (Ioi (0 : ℝ))

/-- Translation equivalence between $L^\infty((t_0, \infty))$ and `IsAdmissibleControl`. -/
theorem memLp_restrict_Ioi_iff_shift (α : ℝ → ℝ) (t₀ : ℝ) :
    MemLp α ⊤ (volume.restrict (Ioi t₀)) ↔ IsAdmissibleControl (fun s ↦ α (s + t₀)) := by
  rw [isAdmissibleControl_def]
  exact ⟨fun h ↦ h.comp_measurePreserving (measurePreserving_add_right_Ioi t₀), fun h ↦ by
    simpa only [Function.comp_def, sub_add_cancel] using
      h.comp_measurePreserving (measurePreserving_sub_right_Ioi t₀)⟩

theorem isAdmissibleControl_const (c : ℝ) : IsAdmissibleControl (Function.const ℝ c) :=
  IsAdmissibleControl.of_ae_abs_le aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ le_rfl (a := |c|))

theorem isAdmissibleControl_add {α β : ℝ → ℝ} (hα : IsAdmissibleControl α)
    (hβ : IsAdmissibleControl β) : IsAdmissibleControl (fun t ↦ α t + β t) := MemLp.add hα hβ

theorem isAdmissibleControl_neg {α : ℝ → ℝ} (hα : IsAdmissibleControl α) :
    IsAdmissibleControl (fun t ↦ -α t) := MemLp.neg hα

theorem isAdmissibleControl_sub {α β : ℝ → ℝ} (hα : IsAdmissibleControl α)
    (hβ : IsAdmissibleControl β) : IsAdmissibleControl (fun t ↦ α t - β t) := MemLp.sub hα hβ

theorem isAdmissibleControl_smul (r : ℝ) {α : ℝ → ℝ} (hα : IsAdmissibleControl α) :
    IsAdmissibleControl (fun t ↦ r • α t) := MemLp.const_smul hα r

theorem isAdmissibleControl_const_mul (r : ℝ) {α : ℝ → ℝ} (hα : IsAdmissibleControl α) :
    IsAdmissibleControl (fun t ↦ r * α t) := MemLp.const_mul hα r

theorem isAdmissibleControl_max {α β : ℝ → ℝ} (hα : IsAdmissibleControl α)
    (hβ : IsAdmissibleControl β) : IsAdmissibleControl (fun t ↦ max (α t) (β t)) := by
  obtain ⟨M₁, _, h₁⟩ := hα.exists_ae_abs_le; obtain ⟨M₂, _, h₂⟩ := hβ.exists_ae_abs_le
  refine IsAdmissibleControl.of_ae_abs_le (hα.aestronglyMeasurable.sup hβ.aestronglyMeasurable)
    (M := max M₁ M₂) ?_
  filter_upwards [h₁, h₂] with t ha hb
  exact (le_total (α t) (β t)).elim
    (fun h ↦ by rw [max_eq_right h]; exact hb.trans (le_max_right _ _))
    (fun h ↦ by rw [max_eq_left h]; exact ha.trans (le_max_left _ _))

theorem isAdmissibleControl_min {α β : ℝ → ℝ} (hα : IsAdmissibleControl α)
    (hβ : IsAdmissibleControl β) : IsAdmissibleControl (fun t ↦ min (α t) (β t)) := by
  have heq : (fun t ↦ min (α t) (β t)) = fun t ↦ -max (-α t) (-β t) := by
    ext t; rw [max_neg_neg, neg_neg]
  rw [heq]
  exact isAdmissibleControl_neg (isAdmissibleControl_max (isAdmissibleControl_neg hα)
    (isAdmissibleControl_neg hβ))

theorem isAdmissibleControl_shift {α : ℝ → ℝ} (hα : IsAdmissibleControl α) {T : ℝ} (hT : 0 ≤ T) :
    IsAdmissibleControl (fun t ↦ α (t + T)) := by
  rw [← memLp_restrict_Ioi_iff_shift]
  exact hα.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hT) le_rfl)

/-- Piecewise concatenation of admissible controls at $T \ge 0$. -/
theorem isAdmissibleControl_piecewise {α₁ α₂ : ℝ → ℝ} (h₁ : IsAdmissibleControl α₁)
    (h₂ : IsAdmissibleControl α₂) {T : ℝ} (hT : 0 ≤ T) :
    IsAdmissibleControl (fun t ↦ if t < T then α₁ t else α₂ (t - T)) := by
  have h₂_shift : MemLp (fun t ↦ α₂ (t - T)) ⊤ (volume.restrict (Ioi T)) := by
    rw [memLp_restrict_Ioi_iff_shift]; simpa only [add_sub_cancel_right] using h₂
  have hμ : volume.restrict (Ioi (0 : ℝ)) =
      volume.restrict (Ioo (0 : ℝ) T) + volume.restrict (Ioi T) := by
    rw [Measure.restrict_congr_set (ioi_ae_eq_ioo_union_ioi hT)]
    exact Measure.restrict_union
      (disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.le h1.2) measurableSet_Ioi
  have hm1 : MemLp (fun t ↦ if t < T then α₁ t else α₂ (t - T)) ⊤
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (h₁.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).ae_eq <|
      (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ (ite_eq_left ht.2).symm
  have hm2 : MemLp (fun t ↦ if t < T then α₁ t else α₂ (t - T)) ⊤ (volume.restrict (Ioi T)) :=
    h₂_shift.ae_eq <| (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      (ite_eq_right (not_lt.2 ht.le)).symm
  rw [isAdmissibleControl_def, hμ]; exact hm1.add_measure hm2

/-- Negative witness: `id : ℝ → ℝ` is unbounded on $(0, \infty)$, hence not admissible. -/
theorem not_isAdmissibleControl_id : ¬ IsAdmissibleControl (id : ℝ → ℝ) := by
  rw [isAdmissibleControl_iff]; rintro ⟨_, M, hM⟩
  have hle : volume {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ ¬ |t| ≤ M} = 0 := by
    simpa [ae_iff, not_imp] using (ae_restrict_iff' measurableSet_Ioi).1 hM
  have hinc : Ioi (max M 0 + 1) ⊆ {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ ¬ |t| ≤ M} := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_le_of_lt (by linarith [le_max_right M 0]) ht
    exact ⟨ht0, not_le.2 (by rw [abs_of_pos ht0]; linarith [ht.out, le_max_left M 0])⟩
  have hzero := measure_mono_null hinc hle; simp [Real.volume_Ioi] at hzero

end AdmissibleControls

/-! ### Fixed-frame and similarity-frame trajectories -/

section Trajectories

/-- The fixed-frame controlled trajectory $x_\alpha(t) := x_0 + \int_{t_0}^t \alpha(s)\,ds$. -/
def controlTrajectory (t₀ x₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ := x₀ + ∫ s in t₀..t, α s

theorem controlTrajectory_def (t₀ x₀ : ℝ) (α : ℝ → ℝ) :
    controlTrajectory t₀ x₀ α = fun t ↦ x₀ + ∫ s in t₀..t, α s := rfl

@[simp, grind =] theorem controlTrajectory_apply (t₀ x₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    controlTrajectory t₀ x₀ α t = x₀ + ∫ s in t₀..t, α s := rfl

theorem controlTrajectory_self (t₀ x₀ : ℝ) (α : ℝ → ℝ) :
    controlTrajectory t₀ x₀ α t₀ = x₀ := by simp [controlTrajectory_apply]

theorem controlTrajectory_const (t₀ x₀ a t : ℝ) :
    controlTrajectory t₀ x₀ (Function.const ℝ a) t = x₀ + a * (t - t₀) := by
  simp [controlTrajectory_apply, mul_comm]

theorem controlTrajectory_shift_time (t₀ x₀ : ℝ) (α : ℝ → ℝ) (s : ℝ) :
    controlTrajectory t₀ x₀ α (s + t₀) = controlTrajectory 0 x₀ (fun u ↦ α (u + t₀)) s := by
  simp only [controlTrajectory_apply]; congr 1
  rw [intervalIntegral.integral_comp_add_right α t₀ (a := 0) (b := s), zero_add]

theorem controlTrajectory_congr_ae {t₀ : ℝ} {α β : ℝ → ℝ}
    (h : α =ᵐ[volume.restrict (Ioi t₀)] β) (x₀ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    controlTrajectory t₀ x₀ α t = controlTrajectory t₀ x₀ β t := by
  simp only [controlTrajectory_apply]; congr 1
  refine intervalIntegral.integral_congr_ae <|
    ((ae_restrict_iff' measurableSet_Ioi).1 h).mono fun s hs hmem ↦
      hs (by rw [uIoc_of_le ht] at hmem; exact hmem.1)

/-- Lipschitz increment bound for `controlTrajectory` given $|\alpha| \le M$ a.e. on
$(t_0, \infty)$. -/
theorem abs_controlTrajectory_sub_le {t₀ M : ℝ} {α : ℝ → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ioi t₀)))
    (hM : ∀ᵐ s ∂volume.restrict (Ioi t₀), |α s| ≤ M)
    (x₀ : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₀ ≤ t₁) (ht₂ : t₀ ≤ t₂) :
    |controlTrajectory t₀ x₀ α t₂ - controlTrajectory t₀ x₀ α t₁| ≤ M * |t₂ - t₁| := by
  have hshift := (memLp_restrict_Ioi_iff_shift α t₀).1 hα
  have hint : ∀ u, t₀ ≤ u → IntervalIntegrable α volume t₀ u := fun u hu ↦ by
    simpa [sub_add_cancel] using
      (hshift.intervalIntegrable le_rfl (sub_nonneg.2 hu)).comp_sub_right t₀
  have hdiff : controlTrajectory t₀ x₀ α t₂ - controlTrajectory t₀ x₀ α t₁ =
      ∫ s in t₁..t₂, α s := by
    simp only [controlTrajectory_apply, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (hint t₂ ht₂) (hint t₁ ht₁)
  rw [hdiff, ← Real.norm_eq_abs]
  have hbd : ∀ᵐ s ∂volume, s ∈ uIoc t₁ t₂ → ‖α s‖ ≤ M :=
    ((ae_restrict_iff' measurableSet_Ioi).1 hM).mono fun s hs hmem ↦ by
      have hgt : t₀ < s := (le_total t₁ t₂).elim
        (fun h ↦ lt_of_le_of_lt ht₁ (uIoc_of_le h ▸ hmem).1)
        (fun h ↦ lt_of_le_of_lt ht₂ (uIoc_of_ge h ▸ hmem).1)
      simpa only [Real.norm_eq_abs] using hs hgt
  simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hbd

theorem continuousOn_controlTrajectory {t₀ : ℝ} {α : ℝ → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ioi t₀))) (x₀ : ℝ) :
    ContinuousOn (controlTrajectory t₀ x₀ α) (Ici t₀) := by
  obtain ⟨M, hM0, hM⟩ := ((memLp_restrict_Ioi_iff_shift α t₀).1 hα).exists_ae_abs_le
  have hM' : ∀ᵐ s ∂volume.restrict (Ioi t₀), |α s| ≤ M :=
    ((measurePreserving_sub_right_Ioi t₀).quasiMeasurePreserving.ae hM).mono fun _ hs ↦ by
      simpa [sub_add_cancel] using hs
  refine LipschitzOnWith.continuousOn (K := Real.toNNReal M) fun t₂ ht₂ t₁ ht₁ ↦ ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal M hM0, ← ENNReal.ofReal_mul hM0]
  exact ENNReal.ofReal_le_ofReal (abs_controlTrajectory_sub_le hα hM' x₀ ht₁ ht₂)

theorem continuous_controlTrajectory {α : ℝ → ℝ} (hα : MemLp α ⊤ volume) (t₀ x₀ : ℝ) :
    Continuous (controlTrajectory t₀ x₀ α) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (intervalIntegrable_of_locallyIntegrable (hα.locallyIntegrable (by simp))) t₀)

/-- Almost everywhere on $(t_0, \infty)$, `controlTrajectory t₀ x₀ α` has derivative `α t`. -/
theorem ae_hasDerivAt_controlTrajectory {t₀ : ℝ} {α : ℝ → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ioi t₀))) (x₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt (controlTrajectory t₀ x₀ α) (α t) t := by
  have hshift := (memLp_restrict_Ioi_iff_shift α t₀).1 hα
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hcov : ∀ n : ℕ, ∀ᵐ t ∂volume,
      t ∈ uIcc t₀ (t₀ + (n + 1 : ℝ)) → HasDerivAt (controlTrajectory t₀ x₀ α) (α t) t := fun n ↦ by
    have hint : IntervalIntegrable α volume t₀ (t₀ + (n + 1 : ℝ)) := by
      simpa [sub_add_cancel, add_comm t₀] using
        (hshift.intervalIntegrable (a := 0) (b := (n + 1 : ℝ)) le_rfl
          (by positivity)).comp_sub_right t₀
    exact hint.ae_hasDerivAt_integral.mono fun _ ht hmem ↦ (ht hmem t₀ left_mem_uIcc).const_add x₀
  filter_upwards [ae_all_iff.2 hcov] with t ht hgt
  obtain ⟨n, hn⟩ := exists_nat_gt (t - t₀)
  exact ht n (by rw [uIcc_of_le (by linarith)]; exact ⟨hgt.le, by linarith⟩)

/-- Moving-frame (similarity) trajectory $s_\alpha(t) := s_0 + \int_0^t (\alpha(u) - c)\,du$. -/
def similarityTrajectory (c s₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  s₀ + ∫ s in (0 : ℝ)..t, (α s - c)

theorem similarityTrajectory_def (c s₀ : ℝ) (α : ℝ → ℝ) :
    similarityTrajectory c s₀ α = fun t ↦ s₀ + ∫ s in (0 : ℝ)..t, (α s - c) := rfl

@[simp, grind =] theorem similarityTrajectory_apply (c s₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    similarityTrajectory c s₀ α t = s₀ + ∫ s in (0 : ℝ)..t, (α s - c) := rfl

theorem similarityTrajectory_zero (c s₀ : ℝ) (α : ℝ → ℝ) :
    similarityTrajectory c s₀ α 0 = s₀ := by simp [similarityTrajectory_apply]

theorem similarityTrajectory_const (c s₀ a t : ℝ) :
    similarityTrajectory c s₀ (Function.const ℝ a) t = s₀ + (a - c) * t := by
  simp only [similarityTrajectory_apply, Function.const_apply, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]; ring

theorem similarityTrajectory_const_self (c s₀ t : ℝ) :
    similarityTrajectory c s₀ (Function.const ℝ c) t = s₀ := by simp

theorem similarityTrajectory_add_const (c s₀ d : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    similarityTrajectory c (s₀ + d) α t = similarityTrajectory c s₀ α t + d := by
  simp only [similarityTrajectory_apply]; ring

theorem similarityTrajectory_sub_similarityTrajectory (c s₁ s₂ : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    similarityTrajectory c s₁ α t - similarityTrajectory c s₂ α t = s₁ - s₂ := by
  simp only [similarityTrajectory_apply]; ring

theorem similarityTrajectory_eq_controlTrajectory_sub {α : ℝ → ℝ} (hα : IsAdmissibleControl α)
    (c s₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    similarityTrajectory c s₀ α t = controlTrajectory 0 s₀ α t - c * t := by
  simp only [similarityTrajectory_apply, controlTrajectory_apply]
  rw [intervalIntegral.integral_sub (hα.intervalIntegrable le_rfl ht) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t c]; ring

theorem similarityTrajectory_congr_ae {α β : ℝ → ℝ}
    (h : α =ᵐ[volume.restrict (Ioi (0 : ℝ))] β) (c s₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    similarityTrajectory c s₀ α t = similarityTrajectory c s₀ β t :=
  controlTrajectory_congr_ae (h.mono fun _ hs ↦ by simp [hs]) s₀ ht

/-- Semigroup property: $s_\alpha(T + t) = s_{\alpha(\cdot + T)}(t; s_\alpha(T))$. -/
theorem similarityTrajectory_shift {α : ℝ → ℝ} (hα : IsAdmissibleControl α) (c s₀ : ℝ)
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    similarityTrajectory c s₀ α (T + t) =
      similarityTrajectory c (similarityTrajectory c s₀ α T) (fun s ↦ α (s + T)) t := by
  have hαc : IsAdmissibleControl (fun s ↦ α s - c) :=
    isAdmissibleControl_sub hα (isAdmissibleControl_const c)
  simp only [similarityTrajectory_apply, add_assoc]; congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hαc.intervalIntegrable le_rfl hT) (hαc.intervalIntegrable hT (by linarith))]
  congr 1
  rw [intervalIntegral.integral_comp_add_right (fun s ↦ α s - c) T (a := 0) (b := t),
    zero_add, add_comm t T]

theorem abs_similarityTrajectory_sub_le_of_sub_const {α : ℝ → ℝ} (hα : IsAdmissibleControl α)
    {c K : ℝ} (hK : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), |α s - c| ≤ K)
    (s₀ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |similarityTrajectory c s₀ α t₂ - similarityTrajectory c s₀ α t₁| ≤ K * |t₂ - t₁| :=
  abs_controlTrajectory_sub_le (isAdmissibleControl_sub hα (isAdmissibleControl_const c))
    hK s₀ ht₁ ht₂

theorem abs_similarityTrajectory_sub_le {α : ℝ → ℝ} (hα : IsAdmissibleControl α)
    {M : ℝ} (hM : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), |α s| ≤ M)
    (c s₀ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |similarityTrajectory c s₀ α t₂ - similarityTrajectory c s₀ α t₁| ≤
      (M + |c|) * |t₂ - t₁| :=
  abs_similarityTrajectory_sub_le_of_sub_const hα
    (hM.mono fun s hs ↦ by linarith [abs_sub (α s) c]) s₀ ht₁ ht₂

theorem lipschitzOnWith_similarityTrajectory {α : ℝ → ℝ} (hα : IsAdmissibleControl α)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), |α s| ≤ M) (c s₀ : ℝ) :
    LipschitzOnWith (Real.toNNReal (M + |c|)) (similarityTrajectory c s₀ α) (Ici (0 : ℝ)) := by
  have hK0 : 0 ≤ M + |c| := by positivity
  intro t₂ ht₂ t₁ ht₁
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hK0, ← ENNReal.ofReal_mul hK0]
  exact ENNReal.ofReal_le_ofReal (abs_similarityTrajectory_sub_le hα hM c s₀ ht₁ ht₂)

theorem lipschitzWith_similarityTrajectory {α : ℝ → ℝ} (hα : MemLp α ⊤ volume)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ s ∂volume, |α s| ≤ M) (c s₀ : ℝ) :
    LipschitzWith (Real.toNNReal (M + |c|)) (similarityTrajectory c s₀ α) := by
  have hK0 : 0 ≤ M + |c| := by positivity
  have hloc : LocallyIntegrable (fun s ↦ α s - c) volume :=
    (hα.locallyIntegrable (by simp)).sub (locallyIntegrable_const c)
  intro t₂ t₁
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hK0, ← ENNReal.ofReal_mul hK0]
  apply ENNReal.ofReal_le_ofReal
  have hdiff : similarityTrajectory c s₀ α t₂ - similarityTrajectory c s₀ α t₁ =
      ∫ s in t₁..t₂, (α s - c) := by
    simp only [similarityTrajectory_apply, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_locallyIntegrable hloc 0 t₂)
      (intervalIntegrable_of_locallyIntegrable hloc 0 t₁)
  rw [hdiff, ← Real.norm_eq_abs]
  simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (hM.mono fun s hs _ ↦ by rw [Real.norm_eq_abs]; linarith [abs_sub (α s) c])

theorem continuousOn_similarityTrajectory {α : ℝ → ℝ} (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    ContinuousOn (similarityTrajectory c s₀ α) (Ici (0 : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := hα.exists_ae_abs_le
  exact (lipschitzOnWith_similarityTrajectory hα hM0 hM c s₀).continuousOn

theorem continuous_similarityTrajectory {α : ℝ → ℝ} (hα : MemLp α ⊤ volume) (c s₀ : ℝ) :
    Continuous (similarityTrajectory c s₀ α) :=
  continuous_controlTrajectory (hα.sub (memLp_top_const c)) 0 s₀

theorem ae_hasDerivAt_similarityTrajectory {α : ℝ → ℝ} (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (similarityTrajectory c s₀ α) (α t - c) t :=
  ae_hasDerivAt_controlTrajectory (isAdmissibleControl_sub hα (isAdmissibleControl_const c)) s₀

theorem similarityTrajectory_piecewise_left {α₁ α₂ : ℝ → ℝ} (c s₀ T : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    similarityTrajectory c s₀ (fun s ↦ if s < T then α₁ s else α₂ (s - T)) t =
      similarityTrajectory c s₀ α₁ t := by
  simp only [similarityTrajectory_apply]; congr 1
  refine intervalIntegral.integral_congr_ae <| (by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ T).mono
    fun s hs hmem ↦ by
      rw [uIoc_of_le ht0] at hmem
      rw [ite_eq_left (lt_of_le_of_ne (hmem.2.trans htT) hs)]

end Trajectories

/-! ### Discounted payoffs, value functions, and traveling-wave reduction -/

section PayoffsAndValueFunctions

/-- Fixed-frame infinite-horizon discounted payoff starting at $(t_0, x_0)$. -/
def discountedPayoff (lam t₀ x₀ : ℝ) (L : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (α : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi t₀, Real.exp (-lam * (t - t₀)) * (θ t (controlTrajectory t₀ x₀ α t) - L (α t))

theorem discountedPayoff_def (lam t₀ x₀ : ℝ) (L : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) :
    discountedPayoff lam t₀ x₀ L θ = fun α ↦ ∫ t in Ioi t₀,
      Real.exp (-lam * (t - t₀)) * (θ t (controlTrajectory t₀ x₀ α t) - L (α t)) := rfl

@[simp, grind =] theorem discountedPayoff_apply (lam t₀ x₀ : ℝ) (L : ℝ → ℝ) (θ : ℝ → ℝ → ℝ)
    (α : ℝ → ℝ) : discountedPayoff lam t₀ x₀ L θ α = ∫ t in Ioi t₀,
      Real.exp (-lam * (t - t₀)) * (θ t (controlTrajectory t₀ x₀ α t) - L (α t)) := rfl

/-- Achievable fixed-frame discounted payoffs over $\alpha \in L^\infty((t_0, \infty))$. -/
def discountedPayoffSet (lam t₀ x₀ : ℝ) (L : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) : Set ℝ :=
  {y | ∃ α : ℝ → ℝ, MemLp α ⊤ (volume.restrict (Ioi t₀)) ∧
    y = discountedPayoff lam t₀ x₀ L θ α}

theorem discountedPayoffSet_def (lam t₀ x₀ : ℝ) (L : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) :
    discountedPayoffSet lam t₀ x₀ L θ = {y | ∃ α : ℝ → ℝ, MemLp α ⊤ (volume.restrict (Ioi t₀)) ∧
      y = discountedPayoff lam t₀ x₀ L θ α} := rfl

@[simp, grind =] theorem mem_discountedPayoffSet {lam t₀ x₀ : ℝ} {L : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    {y : ℝ} : y ∈ discountedPayoffSet lam t₀ x₀ L θ ↔
      ∃ α : ℝ → ℝ, MemLp α ⊤ (volume.restrict (Ioi t₀)) ∧
        y = discountedPayoff lam t₀ x₀ L θ α := Iff.rfl

/-- Fixed-frame discounted value function $u(t_0, x_0)$. -/
def discountedValueFun (lam t₀ x₀ : ℝ) (L : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) : ℝ :=
  sSup (discountedPayoffSet lam t₀ x₀ L θ)

theorem discountedValueFun_def (lam t₀ : ℝ) :
    discountedValueFun lam t₀ = fun x₀ L θ ↦ sSup (discountedPayoffSet lam t₀ x₀ L θ) := rfl

@[simp, grind =] theorem discountedValueFun_apply (lam t₀ x₀ : ℝ) (L : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) :
    discountedValueFun lam t₀ x₀ L θ = sSup (discountedPayoffSet lam t₀ x₀ L θ) := rfl

/-- Moving-frame (similarity) infinite-horizon discounted payoff $\mathcal{J}_0(s_0, \alpha)$. -/
def similarityPayoff (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) (α : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))

theorem similarityPayoff_def (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) :
    similarityPayoff lam c s₀ L Θ = fun α ↦ ∫ t in Ioi (0 : ℝ),
      Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t)) := rfl

@[simp, grind =] theorem similarityPayoff_apply (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) (α : ℝ → ℝ) :
    similarityPayoff lam c s₀ L Θ α = ∫ t in Ioi (0 : ℝ),
      Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t)) := rfl

/-- Achievable similarity-frame payoffs over $\alpha \in L^\infty((0, \infty))$. -/
def similarityPayoffSet (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) : Set ℝ :=
  {y | ∃ α : ℝ → ℝ, IsAdmissibleControl α ∧ y = similarityPayoff lam c s₀ L Θ α}

theorem similarityPayoffSet_def (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) :
    similarityPayoffSet lam c s₀ L Θ =
      {y | ∃ α : ℝ → ℝ, IsAdmissibleControl α ∧ y = similarityPayoff lam c s₀ L Θ α} := rfl

@[simp, grind =] theorem mem_similarityPayoffSet {lam c s₀ : ℝ} {L Θ : ℝ → ℝ} {y : ℝ} :
    y ∈ similarityPayoffSet lam c s₀ L Θ ↔
      ∃ α : ℝ → ℝ, IsAdmissibleControl α ∧ y = similarityPayoff lam c s₀ L Θ α := Iff.rfl

/-- Similarity-frame discounted value function $\mathcal{V}(s_0)$. -/
def similarityValueFun (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) : ℝ :=
  sSup (similarityPayoffSet lam c s₀ L Θ)

theorem similarityValueFun_def (lam c : ℝ) :
    similarityValueFun lam c = fun s₀ L Θ ↦ sSup (similarityPayoffSet lam c s₀ L Θ) := rfl

@[simp, grind =] theorem similarityValueFun_apply (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) :
    similarityValueFun lam c s₀ L Θ = sSup (similarityPayoffSet lam c s₀ L Θ) := rfl

/-- Optimality predicate for the similarity-frame discounted optimal control problem. -/
def IsOptimalSimilarityControl (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) (α : ℝ → ℝ) : Prop :=
  IsAdmissibleControl α ∧ ∀ β : ℝ → ℝ, IsAdmissibleControl β →
    similarityPayoff lam c s₀ L Θ β ≤ similarityPayoff lam c s₀ L Θ α

theorem isOptimalSimilarityControl_def (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) (α : ℝ → ℝ) :
    IsOptimalSimilarityControl lam c s₀ L Θ α = (IsAdmissibleControl α ∧ ∀ β : ℝ → ℝ,
      IsAdmissibleControl β → similarityPayoff lam c s₀ L Θ β ≤ similarityPayoff lam c s₀ L Θ α) :=
  rfl

@[simp, grind =] theorem isOptimalSimilarityControl_iff {lam c s₀ : ℝ} {L Θ α : ℝ → ℝ} :
    IsOptimalSimilarityControl lam c s₀ L Θ α ↔ IsAdmissibleControl α ∧ ∀ β : ℝ → ℝ,
      IsAdmissibleControl β → similarityPayoff lam c s₀ L Θ β ≤ similarityPayoff lam c s₀ L Θ α :=
  Iff.rfl

/-- Traveling-wave reduction for payoffs. -/
theorem discountedPayoff_travelingWave {t₀ : ℝ} {α : ℝ → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (Ioi t₀))) (lam c x₀ : ℝ) (L Θ : ℝ → ℝ) :
    discountedPayoff lam t₀ x₀ L (fun t x ↦ Θ (x - c * t)) α =
      similarityPayoff lam c (x₀ - c * t₀) L Θ (fun s ↦ α (s + t₀)) := by
  have hshift := (memLp_restrict_Ioi_iff_shift α t₀).1 hα
  rw [discountedPayoff_apply, similarityPayoff_apply,
    ← (measurePreserving_add_right_Ioi t₀).integral_comp (measurableEmbedding_addRight t₀)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have htraj : controlTrajectory t₀ x₀ α (s + t₀) - c * (s + t₀) =
      similarityTrajectory c (x₀ - c * t₀) (fun u ↦ α (u + t₀)) s := by
    rw [controlTrajectory_shift_time,
      similarityTrajectory_eq_controlTrajectory_sub hshift c (x₀ - c * t₀) (mem_Ioi.1 hs).le]
    simp only [controlTrajectory_apply]; ring
  rw [add_sub_cancel_right, htraj]

theorem discountedPayoff_travelingWave_zero {α : ℝ → ℝ} (hα : IsAdmissibleControl α)
    (lam c x₀ : ℝ) (L Θ : ℝ → ℝ) :
    discountedPayoff lam 0 x₀ L (fun t x ↦ Θ (x - c * t)) α =
      similarityPayoff lam c x₀ L Θ α := by
  simpa only [mul_zero, sub_zero, add_zero] using discountedPayoff_travelingWave hα lam c x₀ L Θ

theorem discountedPayoffSet_travelingWave (lam c t₀ x₀ : ℝ) (L Θ : ℝ → ℝ) :
    discountedPayoffSet lam t₀ x₀ L (fun t x ↦ Θ (x - c * t)) =
      similarityPayoffSet lam c (x₀ - c * t₀) L Θ := by
  ext y; simp only [mem_discountedPayoffSet, mem_similarityPayoffSet]
  refine ⟨fun ⟨α, hα, hy⟩ ↦ ⟨fun s ↦ α (s + t₀), (memLp_restrict_Ioi_iff_shift α t₀).1 hα,
      hy.trans (discountedPayoff_travelingWave hα lam c x₀ L Θ)⟩, fun ⟨β, hβ, hy⟩ ↦ ?_⟩
  have hmem : MemLp (fun t ↦ β (t - t₀)) ⊤ (volume.restrict (Ioi t₀)) := by
    rw [memLp_restrict_Ioi_iff_shift]; simpa only [add_sub_cancel_right] using hβ
  refine ⟨fun t ↦ β (t - t₀), hmem, ?_⟩
  rw [discountedPayoff_travelingWave hmem lam c x₀ L Θ]; simpa only [add_sub_cancel_right] using hy

/-- Traveling-wave reduction for value functions: $u(t_0, x_0) = \mathcal{V}(x_0 - c t_0)$. -/
theorem discountedValueFun_travelingWave (lam c t₀ x₀ : ℝ) (L Θ : ℝ → ℝ) :
    discountedValueFun lam t₀ x₀ L (fun t x ↦ Θ (x - c * t)) =
      similarityValueFun lam c (x₀ - c * t₀) L Θ := by
  simp only [discountedValueFun_apply, similarityValueFun_apply, discountedPayoffSet_travelingWave]

theorem discountedValueFun_travelingWave_zero (lam c x₀ : ℝ) (L Θ : ℝ → ℝ) :
    discountedValueFun lam 0 x₀ L (fun t x ↦ Θ (x - c * t)) =
      similarityValueFun lam c x₀ L Θ := by
  simpa only [mul_zero, sub_zero] using discountedValueFun_travelingWave lam c 0 x₀ L Θ

end PayoffsAndValueFunctions

/-! ### Integrability, exponential identities, and integration by parts -/

section IntegrabilityAndIBP

theorem integrableOn_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Ioi t₀) volume := by
  simpa only [neg_mul] using exp_neg_integrableOn_Ioi t₀ hlam

/-- Exact Laplace integral $\int_0^\infty e^{-\lambda t}\,dt = 1 / \lambda$ for $\lambda > 0$. -/
theorem integral_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t)) = 1 / lam := by
  rw [integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.2 hlam) (0 : ℝ), mul_zero, Real.exp_zero,
    neg_div_neg_eq]

/-- Exact finite-horizon integral $\int_0^T e^{-\lambda t}\,dt = (1 - e^{-\lambda T}) / \lambda$. -/
theorem integral_exp_neg_mul_interval {lam : ℝ} (hlam : lam ≠ 0) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t)) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -lam⁻¹ * Real.exp (-lam * s)) (Real.exp (-lam * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * -lam) t :=
      (Real.hasDerivAt_exp (-lam * t)).comp t h1
    have h3 := h2.const_mul (-lam⁻¹)
    rwa [show -lam⁻¹ * (Real.exp (-lam * t) * -lam) = Real.exp (-lam * t) by
      field_simp [hlam]] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T),
    mul_zero, Real.exp_zero]; field_simp [hlam]; ring

private lemma integrableOn_exp_neg_mul_of_adm {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg : IsAdmissibleControl g) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g t) (Ioi (0 : ℝ)) volume := by
  obtain ⟨M, _, hM⟩ := hg.exists_ae_abs_le; have hexp := integrableOn_exp_neg_mul_Ioi hlam 0
  refine (hexp.const_mul M).mono' (hexp.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (hM.mono fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [Real.exp_pos (-lam * t), le_abs_self (M * Real.exp (-lam * t))]

theorem integrableOn_mul_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_exp_neg_mul_Ioi (half_pos hlam) 0).const_mul (2 / lam)).mono'
    ((continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mem_Ioi.1 ht).le (Real.exp_pos _).le)]
  have h1 : t * Real.exp (-((lam / 2) * t)) ≤ 2 / lam := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((lam / 2) * t)] :
      (lam / 2) * t ≤ Real.exp ((lam / 2) * t)) (by positivity : (0 : ℝ) ≤ 2 / lam)
    have hsimp : (2 / lam) * ((lam / 2) * t) = t := by field_simp [hlam.ne']
    linarith
  have hsplit : Real.exp (-lam * t) =
      Real.exp (-(lam / 2) * t) * Real.exp (-((lam / 2) * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t * Real.exp (-lam * t)
      = (t * Real.exp (-((lam / 2) * t))) * Real.exp (-(lam / 2) * t) := by rw [hsplit]; ring
    _ ≤ (2 / lam) * Real.exp (-(lam / 2) * t) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma aestronglyMeasurable_exp_mul_continuousOn {lam : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (0 : ℝ))) :
    AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-lam * t) * f t)
      (volume.restrict (Ioi (0 : ℝ))) :=
  (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf).mono
    Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

theorem integrableOn_exp_neg_mul_similarityTrajectory_sub_abs {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ → ℝ} (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * |similarityTrajectory c s₀ α t - s₀|)
      (Ioi (0 : ℝ)) volume := by
  obtain ⟨M, _, hM⟩ := hα.exists_ae_abs_le
  refine ((integrableOn_mul_exp_neg_mul_Ioi hlam).const_mul (M + |c|)).mono'
    (aestronglyMeasurable_exp_mul_continuousOn
      ((continuousOn_similarityTrajectory hα c s₀).sub continuousOn_const).abs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 := (mem_Ioi.1 ht).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  have hbd := abs_similarityTrajectory_sub_le hα hM c s₀ le_rfl ht0
  rw [similarityTrajectory_zero, sub_zero, abs_of_nonneg ht0] at hbd
  nlinarith [Real.exp_pos (-lam * t)]

theorem integrableOn_exp_neg_mul_similarityTrajectory_sub {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ → ℝ} (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * (similarityTrajectory c s₀ α t - s₀))
      (Ioi (0 : ℝ)) volume :=
  (integrableOn_exp_neg_mul_similarityTrajectory_sub_abs hlam hα c s₀).mono'
    (aestronglyMeasurable_exp_mul_continuousOn
      ((continuousOn_similarityTrajectory hα c s₀).sub continuousOn_const))
    (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])

theorem integrableOn_exp_neg_mul_similarityTrajectory_abs {lam : ℝ} (hlam : 0 < lam)
    {α : ℝ → ℝ} (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * |similarityTrajectory c s₀ α t|)
      (Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_exp_neg_mul_similarityTrajectory_sub_abs hlam hα c s₀).add
      ((integrableOn_exp_neg_mul_Ioi hlam 0).const_mul |s₀|)).mono'
    (aestronglyMeasurable_exp_mul_continuousOn
      (continuousOn_similarityTrajectory hα c s₀).abs) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  dsimp only [Pi.add_apply]
  have htri : |similarityTrajectory c s₀ α t| ≤ |similarityTrajectory c s₀ α t - s₀| + |s₀| :=
    calc |similarityTrajectory c s₀ α t| = |(similarityTrajectory c s₀ α t - s₀) + s₀| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [Real.exp_pos (-lam * t)]

theorem integrableOn_exp_neg_mul_sub_const {lam : ℝ} (hlam : 0 < lam) {α : ℝ → ℝ}
    (hα : IsAdmissibleControl α) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * (α t - c)) (Ioi (0 : ℝ)) volume :=
  integrableOn_exp_neg_mul_of_adm hlam (isAdmissibleControl_sub hα (isAdmissibleControl_const c))

/-- Payoff integrability under linear growth $|\Theta(s)| \le A + B |s|$. -/
theorem integrableOn_similarityPayoff_of_linearGrowth {lam A B : ℝ} (hlam : 0 < lam)
    {L Θ α : ℝ → ℝ} (hL : Continuous L) (hΘ : Continuous Θ)
    (hΘ_lin : ∀ s : ℝ, |Θ s| ≤ A + B * |s|) (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t)))
      (Ioi (0 : ℝ)) volume := by
  have hmaj := ((integrableOn_exp_neg_mul_Ioi hlam 0).const_mul (max A 0)).add
    ((integrableOn_exp_neg_mul_similarityTrajectory_abs hlam hα c s₀).const_mul (max B 0))
  have hΘ_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam * t) * Θ (similarityTrajectory c s₀ α t))
      (Ioi (0 : ℝ)) volume := hmaj.mono' (aestronglyMeasurable_exp_mul_continuousOn
        (hΘ.comp_continuousOn (continuousOn_similarityTrajectory hα c s₀)))
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; dsimp only [Pi.add_apply]
      have hbd := (hΘ_lin (similarityTrajectory c s₀ α t)).trans (add_le_add (le_max_left A 0)
        (mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg _)))
      nlinarith [Real.exp_pos (-lam * t)])
  exact IntegrableOn.congr_fun
    (hΘ_int.sub (integrableOn_exp_neg_mul_of_adm hlam (hα.comp_continuous hL)))
    (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

theorem integrableOn_similarityPayoff_of_bounded {lam M : ℝ} (hlam : 0 < lam)
    {L Θ α : ℝ → ℝ} (hL : Continuous L) (hΘ : Continuous Θ)
    (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t)))
      (Ioi (0 : ℝ)) volume :=
  integrableOn_similarityPayoff_of_linearGrowth hlam hL hΘ
    (A := M) (B := 0) (fun s ↦ by simpa only [zero_mul, add_zero] using hΘ_bdd s) hα c s₀

/-- Finite-horizon integration by parts identity for the similarity trajectory ($T \ge 0$). -/
theorem integral_exp_neg_mul_similarityTrajectory_sub_interval (lam c s₀ : ℝ) {α : ℝ → ℝ}
    (hα : IsAdmissibleControl α) {T : ℝ} (hT : 0 ≤ T) :
    lam * (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (similarityTrajectory c s₀ α t - s₀)) +
        Real.exp (-lam * T) * (similarityTrajectory c s₀ α T - s₀) =
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (α t - c) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-lam * t)
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (α s - c)
  have hint_c : IntervalIntegrable (fun s ↦ α s - c) volume 0 T :=
    (isAdmissibleControl_sub hα (isAdmissibleControl_const c)).intervalIntegrable le_rfl hT
  have hf_ac : AbsolutelyContinuousOnInterval f 0 T :=
    (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    hint_c.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hibp := hf_ac.integral_deriv_mul_eq_sub hg_ac
  have hf_d : ∀ t : ℝ, deriv f t = -lam * Real.exp (-lam * t) := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact ((Real.hasDerivAt_exp (-lam * t)).comp t h1).deriv.trans (by ring)
  have hlhs : (∫ t in (0 : ℝ)..T, deriv f t * g t + f t * deriv g t) =
      ∫ t in (0 : ℝ)..T, (-lam * Real.exp (-lam * t) * g t + Real.exp (-lam * t) * (α t - c)) :=
    intervalIntegral.integral_congr_ae <| hint_c.ae_hasDerivAt_integral.mono fun t ht hmem ↦ by
      rw [hf_d t, (ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).deriv]
  have hcexp : Continuous (fun t : ℝ ↦ Real.exp (-lam * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ -lam * Real.exp (-lam * t) * g t) volume 0 T :=
    ((continuous_const.mul hcexp).continuousOn.mul hg_ac.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (α t - c)) volume 0 T :=
    hint_c.continuousOn_mul hcexp.continuousOn
  have hg_eq : ∀ t : ℝ, g t = similarityTrajectory c s₀ α t - s₀ := fun _ ↦ by
    simp [g, similarityTrajectory_apply]
  have hterm1 : (∫ t in (0 : ℝ)..T, -lam * Real.exp (-lam * t) * g t) =
      -lam * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (similarityTrajectory c s₀ α t - s₀) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; rw [hg_eq t]; ring
  rw [hlhs, intervalIntegral.integral_add hi1 hi2, hterm1, show g 0 = 0 by simp [g],
    mul_zero, sub_zero, hg_eq T] at hibp; linarith

/-- Infinite-horizon integration by parts identity ($\lambda > 0$). -/
theorem integral_exp_neg_mul_sub_const_eq {lam : ℝ} (hlam : 0 < lam) {α : ℝ → ℝ}
    (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    lam * (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (similarityTrajectory c s₀ α t - s₀)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (α t - c) := by
  have htend_s := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (integrableOn_exp_neg_mul_similarityTrajectory_sub hlam hα c s₀) tendsto_id
  have htend_a := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (integrableOn_exp_neg_mul_sub_const hlam hα c) tendsto_id
  obtain ⟨M, _, hM⟩ := hα.exists_ae_abs_le
  have htend_bd : Tendsto
      (fun T : ℝ ↦ Real.exp (-lam * T) * (similarityTrajectory c s₀ α T - s₀)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T ↦ (M + |c|) * (T * Real.exp (-lam * T))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd := abs_similarityTrajectory_sub_le hα hM c s₀ le_rfl hT
      rw [similarityTrajectory_zero, sub_zero, abs_of_nonneg hT] at hbd
      nlinarith [Real.exp_pos (-lam * T)]
    · have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hlam)).const_mul (1 / lam)
      rw [mul_zero] at h
      simpa only [mul_zero] using (h.congr fun T ↦ by
        simp only [Function.comp_apply, pow_one, id_eq]; field_simp [hlam.ne']).const_mul (M + |c|)
  have hev := (eventually_ge_atTop (0 : ℝ)).mono fun _ hT ↦
    integral_exp_neg_mul_similarityTrajectory_sub_interval lam c s₀ hα hT
  simpa only [add_zero] using
    tendsto_nhds_unique (((htend_s.const_mul lam).add htend_bd).congr' hev) htend_a

end IntegrabilityAndIBP

/-! ### Basic payoff evaluations, splitting, and dynamic programming principle -/

section SplittingAndDPP

theorem similarityPayoff_congr_ae {α β : ℝ → ℝ}
    (h : α =ᵐ[volume.restrict (Ioi (0 : ℝ))] β) (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) :
    similarityPayoff lam c s₀ L Θ α = similarityPayoff lam c s₀ L Θ β := by
  simp only [similarityPayoff_apply]
  refine setIntegral_congr_ae measurableSet_Ioi <|
    ((ae_restrict_iff' measurableSet_Ioi).1 h).mono fun _ ht hmem ↦ by
      rw [similarityTrajectory_congr_ae h c s₀ (mem_Ioi.1 hmem).le, ht hmem]

theorem similarityPayoff_const_self {lam : ℝ} (hlam : 0 < lam) (c s₀ : ℝ) (L Θ : ℝ → ℝ) :
    similarityPayoff lam c s₀ L Θ (Function.const ℝ c) = (Θ s₀ - L c) / lam := by
  rw [similarityPayoff_apply,
    show (fun t : ℝ ↦ Real.exp (-lam * t) *
        (Θ (similarityTrajectory c s₀ (Function.const ℝ c) t) - L (Function.const ℝ c t))) =
      fun t : ℝ ↦ (Θ s₀ - L c) * Real.exp (-lam * t) by ext t; simp [mul_comm],
    integral_const_mul, integral_exp_neg_mul_Ioi hlam]; ring

theorem similarityPayoff_const {lam : ℝ} (hlam : 0 < lam) (c s₀ a : ℝ) (L Θ : ℝ → ℝ)
    (hΘ_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * Θ (s₀ + (a - c) * t))
      (Ioi (0 : ℝ)) volume) :
    similarityPayoff lam c s₀ L Θ (Function.const ℝ a) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * Θ (s₀ + (a - c) * t)) - L a / lam := by
  rw [similarityPayoff_apply]
  have hL_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * L a) (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_Ioi hlam 0).const_mul (L a))
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [show (fun t : ℝ ↦ Real.exp (-lam * t) *
        (Θ (similarityTrajectory c s₀ (Function.const ℝ a) t) - L (Function.const ℝ a t))) =
      fun t : ℝ ↦ Real.exp (-lam * t) * Θ (s₀ + (a - c) * t) - Real.exp (-lam * t) * L a by
    ext t; simp only [similarityTrajectory_const, Function.const_apply]; ring,
    integral_sub hΘ_int hL_int]; congr 1
  rw [show (fun t : ℝ ↦ Real.exp (-lam * t) * L a) = fun t ↦ L a * Real.exp (-lam * t) by
      ext t; ring, integral_const_mul, integral_exp_neg_mul_Ioi hlam]; ring

/-- Time-splitting identity (Bellman semigroup decomposition) for `similarityPayoff`. -/
theorem similarityPayoff_split {lam c s₀ T : ℝ} (hT : 0 ≤ T) {L Θ α : ℝ → ℝ}
    (hα : IsAdmissibleControl α)
    (hint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t)))
      (Ioi (0 : ℝ)) volume) :
    similarityPayoff lam c s₀ L Θ α =
      (∫ t in Ioo (0 : ℝ) T,
          Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))) +
        Real.exp (-lam * T) *
          similarityPayoff lam c (similarityTrajectory c s₀ α T) L Θ (fun t ↦ α (t + T)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))
  have hsplit : (∫ t in Ioi (0 : ℝ), g t) =
      (∫ t in Ioo (0 : ℝ) T, g t) + (∫ t in Ioi T, g t) := by
    rw [setIntegral_congr_set (ioi_ae_eq_ioo_union_ioi hT)]
    exact setIntegral_union (disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.le h1.2)
      measurableSet_Ioi (hint.mono_set Ioo_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT))
  rw [similarityPayoff_apply, hsplit]; congr 1
  rw [← (measurePreserving_add_right_Ioi T).integral_comp (measurableEmbedding_addRight T),
    similarityPayoff_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    dsimp only [g]
    rw [show u + T = T + u from add_comm u T,
      similarityTrajectory_shift hα c s₀ hT (mem_Ioi.1 hu).le,
      show T + u = u + T from add_comm T u,
      show -lam * (u + T) = -lam * T + -lam * u by ring, Real.exp_add, mul_assoc]

theorem nonempty_similarityPayoffSet (lam c s₀ : ℝ) (L Θ : ℝ → ℝ) :
    (similarityPayoffSet lam c s₀ L Θ).Nonempty :=
  ⟨_, Function.const ℝ c, isAdmissibleControl_const c, rfl⟩

private lemma similarityPayoff_le_div_of_ge {lam M C_L : ℝ} (hlam : 0 < lam)
    {L Θ α : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (hα : IsAdmissibleControl α) (c s₀ : ℝ) :
    similarityPayoff lam c s₀ L Θ α ≤ (M - C_L) / lam := by
  rw [similarityPayoff_apply]
  calc _ ≤ ∫ t in Ioi (0 : ℝ), (M - C_L) * Real.exp (-lam * t) :=
        setIntegral_mono (integrableOn_similarityPayoff_of_bounded hlam hL hΘ hΘ_bdd hα c s₀)
          ((integrableOn_exp_neg_mul_Ioi hlam 0).const_mul (M - C_L)) fun t ↦ by
            nlinarith [(abs_le.1 (hΘ_bdd (similarityTrajectory c s₀ α t))).2,
              hL_ge (α t), Real.exp_pos (-lam * t)]
    _ = (M - C_L) / lam := by rw [integral_const_mul, integral_exp_neg_mul_Ioi hlam]; ring

theorem bddAbove_similarityPayoffSet_of_ge {lam M C_L : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c s₀ : ℝ) :
    BddAbove (similarityPayoffSet lam c s₀ L Θ) :=
  ⟨(M - C_L) / lam, fun _ ⟨_, hα, hy⟩ ↦
    hy ▸ similarityPayoff_le_div_of_ge hlam hL hL_ge hΘ hΘ_bdd hα c s₀⟩

theorem bddAbove_similarityPayoffSet {lam M : ℝ} (hlam : 0 < lam) {L Θ : ℝ → ℝ}
    (hL : Continuous L) (hL_nn : ∀ a : ℝ, 0 ≤ L a)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c s₀ : ℝ) :
    BddAbove (similarityPayoffSet lam c s₀ L Θ) :=
  bddAbove_similarityPayoffSet_of_ge hlam hL hL_nn hΘ hΘ_bdd c s₀

theorem le_similarityValueFun {lam c s₀ : ℝ} {L Θ α : ℝ → ℝ}
    (hb : BddAbove (similarityPayoffSet lam c s₀ L Θ)) (hα : IsAdmissibleControl α) :
    similarityPayoff lam c s₀ L Θ α ≤ similarityValueFun lam c s₀ L Θ := le_csSup hb ⟨α, hα, rfl⟩

theorem similarityValueFun_le_iff {lam c s₀ v : ℝ} {L Θ : ℝ → ℝ}
    (hb : BddAbove (similarityPayoffSet lam c s₀ L Θ)) :
    similarityValueFun lam c s₀ L Θ ≤ v ↔
      ∀ α : ℝ → ℝ, IsAdmissibleControl α → similarityPayoff lam c s₀ L Θ α ≤ v := by
  rw [similarityValueFun_apply, csSup_le_iff hb (nonempty_similarityPayoffSet lam c s₀ L Θ)]
  exact ⟨fun h α hα ↦ h _ ⟨α, hα, rfl⟩, fun h _ ⟨α, hα, hy⟩ ↦ hy ▸ h α hα⟩

theorem IsOptimalSimilarityControl.eq_similarityValueFun {lam c s₀ : ℝ} {L Θ α : ℝ → ℝ}
    (hopt : IsOptimalSimilarityControl lam c s₀ L Θ α) :
    similarityPayoff lam c s₀ L Θ α = similarityValueFun lam c s₀ L Θ := by
  have hb : BddAbove (similarityPayoffSet lam c s₀ L Θ) :=
    ⟨similarityPayoff lam c s₀ L Θ α, fun _ ⟨β, hβ, hy⟩ ↦ hy ▸ hopt.2 β hβ⟩
  exact le_antisymm (le_similarityValueFun hb hopt.1) ((similarityValueFun_le_iff hb).2 hopt.2)

theorem isOptimalSimilarityControl_iff_eq_valueFun {lam c s₀ : ℝ} {L Θ α : ℝ → ℝ}
    (hb : BddAbove (similarityPayoffSet lam c s₀ L Θ)) :
    IsOptimalSimilarityControl lam c s₀ L Θ α ↔
      IsAdmissibleControl α ∧
        similarityPayoff lam c s₀ L Θ α = similarityValueFun lam c s₀ L Θ :=
  ⟨fun h ↦ ⟨h.1, h.eq_similarityValueFun⟩,
    fun ⟨hα, heq⟩ ↦ ⟨hα, fun _ hβ ↦ heq.symm ▸ le_similarityValueFun hb hβ⟩⟩

section DPP
variable {lam M C_L T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) {L Θ : ℝ → ℝ}
  (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a) (hΘ : Continuous Θ)
  (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c s₀ : ℝ)

include hlam hT hL hL_ge hΘ hΘ_bdd in
/-- First inequality of the Dynamic Programming Principle. -/
theorem similarityValueFun_le_sup_split :
    similarityValueFun lam c s₀ L Θ ≤
      sSup {y | ∃ α : ℝ → ℝ, IsAdmissibleControl α ∧
        y = (∫ t in Ioo (0 : ℝ) T,
              Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))) +
            Real.exp (-lam * T) *
              similarityValueFun lam c (similarityTrajectory c s₀ α T) L Θ} := by
  have hbV : ∀ s : ℝ, BddAbove (similarityPayoffSet lam c s L Θ) :=
    bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ hΘ_bdd c
  have hS_bdd : BddAbove {y | ∃ α : ℝ → ℝ, IsAdmissibleControl α ∧
      y = (∫ t in Ioo (0 : ℝ) T,
            Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))) +
          Real.exp (-lam * T) *
            similarityValueFun lam c (similarityTrajectory c s₀ α T) L Θ} := by
    refine ⟨(M - C_L) / lam, fun _ ⟨α, hα, hy⟩ ↦ hy ▸ ?_⟩
    have hVle := (similarityValueFun_le_iff (hbV (similarityTrajectory c s₀ α T))).2
      fun _ hβ ↦ similarityPayoff_le_div_of_ge hlam hL hL_ge hΘ hΘ_bdd hβ c _
    have hmaj : IntegrableOn (fun t : ℝ ↦ (M - C_L) * Real.exp (-lam * t))
        (Ioi (0 : ℝ)) volume := (integrableOn_exp_neg_mul_Ioi hlam 0).const_mul (M - C_L)
    have h1 : (∫ t in Ioo (0 : ℝ) T,
          Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))) ≤
        (M - C_L) * ((1 - Real.exp (-lam * T)) / lam) := calc
      _ ≤ ∫ t in Ioo (0 : ℝ) T, (M - C_L) * Real.exp (-lam * t) :=
          setIntegral_mono
            ((integrableOn_similarityPayoff_of_bounded hlam hL hΘ hΘ_bdd hα c s₀).mono_set
              Ioo_subset_Ioi_self)
            (hmaj.mono_set Ioo_subset_Ioi_self) fun t ↦ by
              nlinarith [(abs_le.1 (hΘ_bdd (similarityTrajectory c s₀ α t))).2,
                hL_ge (α t), Real.exp_pos (-lam * t)]
      _ = (M - C_L) * ∫ t in Ioc (0 : ℝ) T, Real.exp (-lam * t) := by
          rw [integral_const_mul, integral_Ioc_eq_integral_Ioo]
      _ = _ := by
          rw [← intervalIntegral.integral_of_le hT, integral_exp_neg_mul_interval hlam.ne' T]
    have h2 := mul_le_mul_of_nonneg_left hVle (Real.exp_pos (-lam * T)).le
    have hid : (M - C_L) * ((1 - Real.exp (-lam * T)) / lam) +
        Real.exp (-lam * T) * ((M - C_L) / lam) = (M - C_L) / lam := by field_simp [hlam.ne']; ring
    linarith
  refine (similarityValueFun_le_iff (hbV s₀)).2 fun α hα ↦ ?_
  rw [similarityPayoff_split hT hα
    (integrableOn_similarityPayoff_of_bounded hlam hL hΘ hΘ_bdd hα c s₀)]
  have htail := le_similarityValueFun (hbV (similarityTrajectory c s₀ α T))
    (isAdmissibleControl_shift hα hT)
  exact (show _ ≤ _ by gcongr).trans (le_csSup hS_bdd ⟨α, hα, rfl⟩)

include hlam hT hL hL_ge hΘ hΘ_bdd in
/-- Pointwise horizon-$T$ Bellman inequality for any admissible control $\alpha_1$. -/
theorem split_le_similarityValueFun {α₁ : ℝ → ℝ} (hα₁ : IsAdmissibleControl α₁) :
    (∫ t in Ioo (0 : ℝ) T,
        Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α₁ t) - L (α₁ t))) +
      Real.exp (-lam * T) * similarityValueFun lam c (similarityTrajectory c s₀ α₁ T) L Θ ≤
    similarityValueFun lam c s₀ L Θ := by
  have hb₀ := bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ hΘ_bdd c s₀
  set s₁ := similarityTrajectory c s₀ α₁ T
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hexp_pos : 0 < Real.exp (-lam * T) := Real.exp_pos _
  obtain ⟨_, ⟨α₂, hα₂, rfl⟩, hα₂_gt⟩ := exists_lt_of_lt_csSup
    (nonempty_similarityPayoffSet lam c s₁ L Θ)
    (show similarityValueFun lam c s₁ L Θ - ε / Real.exp (-lam * T) <
      sSup (similarityPayoffSet lam c s₁ L Θ) by
        rw [← similarityValueFun_apply]; linarith [div_pos hε hexp_pos])
  let α : ℝ → ℝ := fun t ↦ if t < T then α₁ t else α₂ (t - T)
  have hα := isAdmissibleControl_piecewise hα₁ hα₂ hT
  have hpay_le := le_similarityValueFun hb₀ hα
  rw [similarityPayoff_split hT hα
    (integrableOn_similarityPayoff_of_bounded hlam hL hΘ hΘ_bdd hα c s₀)] at hpay_le
  have hshift_eq : (fun t ↦ α (t + T)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] α₂ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have hnot : ¬ (t + T < T) := not_lt.2 (by linarith [mem_Ioi.1 ht])
      simp only [α, ite_eq_right hnot, add_sub_cancel_right]
  have htail_eq : similarityPayoff lam c (similarityTrajectory c s₀ α T) L Θ (fun t ↦ α (t + T)) =
      similarityPayoff lam c s₁ L Θ α₂ := by
    rw [similarityTrajectory_piecewise_left c s₀ T hT le_rfl]
    exact similarityPayoff_congr_ae hshift_eq lam c s₁ L Θ
  have hhead_eq : (∫ t in Ioo (0 : ℝ) T,
        Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))) =
      ∫ t in Ioo (0 : ℝ) T,
        Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α₁ t) - L (α₁ t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [similarityTrajectory_piecewise_left c s₀ T ht.1.le ht.2.le]
      simp only [α, ite_eq_left ht.2]
  rw [htail_eq, hhead_eq] at hpay_le
  have hmul := mul_le_mul_of_nonneg_left hα₂_gt.le hexp_pos.le
  rw [mul_sub, mul_div_cancel₀ _ hexp_pos.ne'] at hmul; linarith

include hlam hT hL hL_ge hΘ hΘ_bdd in
theorem sup_split_le_similarityValueFun :
    sSup {y | ∃ α : ℝ → ℝ, IsAdmissibleControl α ∧
      y = (∫ t in Ioo (0 : ℝ) T,
            Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))) +
          Real.exp (-lam * T) *
            similarityValueFun lam c (similarityTrajectory c s₀ α T) L Θ} ≤
      similarityValueFun lam c s₀ L Θ :=
  csSup_le ⟨_, Function.const ℝ c, isAdmissibleControl_const c, rfl⟩ fun _ ⟨_, hα, hy⟩ ↦
    hy ▸ split_le_similarityValueFun hlam hT hL hL_ge hΘ hΘ_bdd c s₀ hα

include hlam hT hL hL_ge hΘ hΘ_bdd in
/-- **Dynamic Programming Principle** (Bellman equation). -/
theorem similarityValueFun_dpp :
    similarityValueFun lam c s₀ L Θ =
      sSup {y | ∃ α : ℝ → ℝ, IsAdmissibleControl α ∧
        y = (∫ t in Ioo (0 : ℝ) T,
              Real.exp (-lam * t) * (Θ (similarityTrajectory c s₀ α t) - L (α t))) +
            Real.exp (-lam * T) *
              similarityValueFun lam c (similarityTrajectory c s₀ α T) L Θ} :=
  le_antisymm (similarityValueFun_le_sup_split hlam hT hL hL_ge hΘ hΘ_bdd c s₀)
    (sup_split_le_similarityValueFun hlam hT hL hL_ge hΘ hΘ_bdd c s₀)

end DPP

end SplittingAndDPP

/-! ### Value function regularity (Lipschitz & uniform continuity) -/

section Regularity

private lemma abs_similarityPayoff_sub_le_of_pointwise {lam δ : ℝ} (hlam : 0 < lam)
    {L Θ α : ℝ → ℝ} {c s₁ s₂ : ℝ}
    (hi1 : IntegrableOn
      (fun t ↦ Real.exp (-lam * t) * (Θ (similarityTrajectory c s₁ α t) - L (α t))) (Ioi 0) volume)
    (hi2 : IntegrableOn
      (fun t ↦ Real.exp (-lam * t) * (Θ (similarityTrajectory c s₂ α t) - L (α t))) (Ioi 0) volume)
    (hδ : ∀ t : ℝ, |Θ (similarityTrajectory c s₁ α t) - Θ (similarityTrajectory c s₂ α t)| ≤ δ) :
    |similarityPayoff lam c s₁ L Θ α - similarityPayoff lam c s₂ L Θ α| ≤ δ / lam := by
  rw [similarityPayoff_apply, similarityPayoff_apply, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  calc _ ≤ ∫ t in Ioi (0 : ℝ),
        ‖Real.exp (-lam * t) * (Θ (similarityTrajectory c s₁ α t) - L (α t)) -
          Real.exp (-lam * t) * (Θ (similarityTrajectory c s₂ α t) - L (α t))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), δ * Real.exp (-lam * t) :=
      setIntegral_mono (hi1.sub hi2).norm ((integrableOn_exp_neg_mul_Ioi hlam 0).const_mul δ)
        fun t ↦ by
          rw [Real.norm_eq_abs, show
            Real.exp (-lam * t) * (Θ (similarityTrajectory c s₁ α t) - L (α t)) -
              Real.exp (-lam * t) * (Θ (similarityTrajectory c s₂ α t) - L (α t)) =
            Real.exp (-lam * t) *
              (Θ (similarityTrajectory c s₁ α t) - Θ (similarityTrajectory c s₂ α t)) by ring,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          nlinarith [hδ t, Real.exp_pos (-lam * t)]
    _ = δ / lam := by rw [integral_const_mul, integral_exp_neg_mul_Ioi hlam]; ring

/-- Payoff sensitivity under a $K$-Lipschitz potential $\Theta$. -/
theorem abs_similarityPayoff_sub_le_of_lipschitz {lam K : ℝ} (hlam : 0 < lam)
    {L Θ α : ℝ → ℝ} (hL : Continuous L) (hΘ_lip : ∀ x y : ℝ, |Θ x - Θ y| ≤ K * |x - y|)
    (hα : IsAdmissibleControl α) (c s₁ s₂ : ℝ) :
    |similarityPayoff lam c s₁ L Θ α - similarityPayoff lam c s₂ L Θ α| ≤
      (K / lam) * |s₁ - s₂| := by
  have hK0 : 0 ≤ K := by
    have h := hΘ_lip 1 0; simp only [sub_zero, abs_one, mul_one] at h
    linarith [abs_nonneg (Θ 1 - Θ 0)]
  have hΘ_cont : Continuous Θ := Metric.continuous_iff.2 fun x ε hε ↦
    ⟨ε / (K + 1), by positivity, fun y hy ↦ by
      rw [Real.dist_eq] at hy ⊢; refine (hΘ_lip y x).trans_lt ?_
      have hmul : K * |y - x| < (K + 1) * (ε / (K + 1)) := by nlinarith [abs_nonneg (y - x)]
      rwa [mul_div_cancel₀ ε (by linarith)] at hmul⟩
  have hlin : ∀ s : ℝ, |Θ s| ≤ |Θ 0| + K * |s| := fun s ↦ by
    have h1 : |Θ s| ≤ |Θ s - Θ 0| + |Θ 0| := by
      simpa [sub_add_cancel] using abs_add_le (Θ s - Θ 0) (Θ 0)
    linarith [show |Θ s - Θ 0| ≤ K * |s| by simpa [sub_zero] using hΘ_lip s 0]
  have hle := abs_similarityPayoff_sub_le_of_pointwise hlam
    (integrableOn_similarityPayoff_of_linearGrowth hlam hL hΘ_cont hlin hα c s₁)
    (integrableOn_similarityPayoff_of_linearGrowth hlam hL hΘ_cont hlin hα c s₂)
    (δ := K * |s₁ - s₂|) fun t ↦ by
      simpa only [similarityTrajectory_sub_similarityTrajectory] using
        hΘ_lip (similarityTrajectory c s₁ α t) (similarityTrajectory c s₂ α t)
  rwa [mul_div_right_comm] at hle

/-- Value function Lipschitz bound: $|\mathcal{V}(s_1) - \mathcal{V}(s_2)| \le
(K / \lambda) |s_1 - s_2|$. -/
theorem abs_similarityValueFun_sub_le_of_lipschitz {lam K : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : Continuous L) (hΘ_lip : ∀ x y : ℝ, |Θ x - Θ y| ≤ K * |x - y|)
    (c s₁ s₂ : ℝ) (hb₁ : BddAbove (similarityPayoffSet lam c s₁ L Θ))
    (hb₂ : BddAbove (similarityPayoffSet lam c s₂ L Θ)) :
    |similarityValueFun lam c s₁ L Θ - similarityValueFun lam c s₂ L Θ| ≤
      (K / lam) * |s₁ - s₂| := by
  have hone : ∀ u v : ℝ, BddAbove (similarityPayoffSet lam c u L Θ) →
      BddAbove (similarityPayoffSet lam c v L Θ) →
      similarityValueFun lam c u L Θ - similarityValueFun lam c v L Θ ≤
        (K / lam) * |u - v| := fun u v hbu hbv ↦ by
    suffices similarityValueFun lam c u L Θ ≤
        similarityValueFun lam c v L Θ + (K / lam) * |u - v| by linarith
    exact (similarityValueFun_le_iff hbu).2 fun α hα ↦ by
      linarith [(abs_le.1 (abs_similarityPayoff_sub_le_of_lipschitz hlam hL hΘ_lip hα c u v)).2,
        le_similarityValueFun hbv hα]
  rw [abs_le]; refine ⟨?_, hone s₁ s₂ hb₁ hb₂⟩
  have := hone s₂ s₁ hb₂ hb₁; rw [abs_sub_comm] at this; linarith

/-- Uniform continuity of `similarityValueFun` for bounded uniformly continuous $\Theta$. -/
theorem uniformContinuous_similarityValueFun {lam M C_L : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ_uc : UniformContinuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    UniformContinuous (fun s₀ : ℝ ↦ similarityValueFun lam c s₀ L Θ) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.1 hΘ_uc (ε * lam / 2) (by positivity)
  refine ⟨δ, hδ, fun {s₁ s₂} hs ↦ ?_⟩
  have hpay : ∀ {u v : ℝ}, dist u v < δ → ∀ {α : ℝ → ℝ}, IsAdmissibleControl α →
      |similarityPayoff lam c u L Θ α - similarityPayoff lam c v L Θ α| ≤ ε / 2 := by
    intro u v huv α hα
    have hle := abs_similarityPayoff_sub_le_of_pointwise hlam
      (integrableOn_similarityPayoff_of_bounded hlam hL hΘ_uc.continuous hΘ_bdd hα c u)
      (integrableOn_similarityPayoff_of_bounded hlam hL hΘ_uc.continuous hΘ_bdd hα c v)
      (δ := ε * lam / 2) fun t ↦ by
        have hdist : dist (similarityTrajectory c u α t) (similarityTrajectory c v α t) < δ := by
          rw [Real.dist_eq, similarityTrajectory_sub_similarityTrajectory]
          rwa [Real.dist_eq] at huv
        exact (Real.dist_eq _ _ ▸ hδ_spec hdist : |Θ _ - Θ _| < ε * lam / 2).le
    rwa [show ε * lam / 2 / lam = ε / 2 by field_simp [hlam.ne']] at hle
  have hb₁ := bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ_uc.continuous hΘ_bdd c s₁
  have hb₂ := bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ_uc.continuous hΘ_bdd c s₂
  have hle1 : similarityValueFun lam c s₁ L Θ ≤ similarityValueFun lam c s₂ L Θ + ε / 2 :=
    (similarityValueFun_le_iff hb₁).2 fun α hα ↦ by
      linarith [(abs_le.1 (hpay hs hα)).2, le_similarityValueFun hb₂ hα]
  have hle2 : similarityValueFun lam c s₂ L Θ ≤ similarityValueFun lam c s₁ L Θ + ε / 2 :=
    (similarityValueFun_le_iff hb₂).2 fun α hα ↦ by
      linarith [(abs_le.1 (hpay (by rwa [dist_comm]) hα)).2, le_similarityValueFun hb₁ hα]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem continuous_similarityValueFun {lam M C_L : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ_uc : UniformContinuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    Continuous (fun s₀ : ℝ ↦ similarityValueFun lam c s₀ L Θ) :=
  (uniformContinuous_similarityValueFun hlam hL hL_ge hΘ_uc hΘ_bdd c).continuous

end Regularity

/-! ### Affine potential finite-horizon comparison -/

section AffineComparison

private lemma convex_tangent_le {L : ℝ → ℝ} (hc : ConvexOn ℝ univ L) {c : ℝ}
    (hd : DifferentiableAt ℝ L c) (a : ℝ) : L c + deriv L c * (a - c) ≤ L a := by
  rcases lt_trichotomy c a with hlt | rfl | hgt
  · have hs := hc.deriv_le_slope (mem_univ c) (mem_univ a) hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hs; linarith
  · simp
  · have hs := hc.slope_le_deriv (mem_univ a) (mem_univ c) hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hs; linarith

private lemma strictConvex_tangent_lt {L : ℝ → ℝ} (hsc : StrictConvexOn ℝ univ L) {c : ℝ}
    (hd : DifferentiableAt ℝ L c) {a : ℝ} (hne : a ≠ c) :
    L c + deriv L c * (a - c) < L a := by
  have hlt := hsc.fderiv_lt_sub_of_mem_closure isOpen_univ
    (by simpa [closure_univ] using hsc.convexOn) (mem_univ c) (by simp) hne.symm hd
  have hfd : fderiv ℝ L c (a - c) = deriv L c * (a - c) := by
    rw [hd.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm]
  linarith

private lemma intervalIntegrable_exp_mul_sub {lam c T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : IsAdmissibleControl g) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (g t - c)) volume 0 T :=
  ((isAdmissibleControl_sub hg (isAdmissibleControl_const c)).intervalIntegrable le_rfl
    hT).continuousOn_mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

/-- Exact finite-horizon Bregman discrepancy identity for $\Theta_{\mathrm{lin}}(s) =
a_0 + \lambda L'(c) s$. -/
theorem affine_potential_finite_horizon_identity {lam : ℝ} (hlam : lam ≠ 0) {L α : ℝ → ℝ}
    (hL : Continuous L) (hα : IsAdmissibleControl α) (a₀ c s₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let Θ_lin : ℝ → ℝ := fun s ↦ a₀ + lam * deriv L c * s
    (Θ_lin s₀ - L c) / lam -
        ((∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
            (Θ_lin (similarityTrajectory c s₀ α t) - L (α t))) +
          Real.exp (-lam * T) * (Θ_lin (similarityTrajectory c s₀ α T) - L c) / lam) =
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (L (α t) - L c - deriv L c * (α t - c)) := by
  intro Θ_lin; set s_α := similarityTrajectory c s₀ α
  have hcexp : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam * t)) (uIcc (0 : ℝ) T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hi_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t)) volume 0 T :=
    hcexp.intervalIntegrable
  have hi_s : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (s_α t - s₀)) volume 0 T :=
    (hcexp.mul (by rw [uIcc_of_le hT]; exact ((continuousOn_similarityTrajectory hα c s₀).mono
      Icc_subset_Ici_self).sub continuousOn_const)).intervalIntegrable
  have hi_L := intervalIntegrable_exp_mul_sub (lam := lam) (c := L c) hT (hα.comp_continuous hL)
  have hi_a := intervalIntegrable_exp_mul_sub (lam := lam) (c := c) hT hα
  have hconst : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ_lin s₀ - L c)) =
      (Θ_lin s₀ - L c) * ((1 - Real.exp (-lam * T)) / lam) := by
    rw [show (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ_lin s₀ - L c)) =
        fun t ↦ (Θ_lin s₀ - L c) * Real.exp (-lam * t) by ext t; ring,
      intervalIntegral.integral_const_mul, integral_exp_neg_mul_interval hlam T]
  have hdecomp : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ_lin (s_α t) - L (α t))) =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ_lin s₀ - L c)) +
      lam * deriv L c * (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (s_α t - s₀)) -
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (L (α t) - L c)) := by
    simp_rw [show ∀ t : ℝ, Real.exp (-lam * t) * (Θ_lin (s_α t) - L (α t)) =
      Real.exp (-lam * t) * (Θ_lin s₀ - L c) +
        (lam * deriv L c) * (Real.exp (-lam * t) * (s_α t - s₀)) -
        Real.exp (-lam * t) * (L (α t) - L c) from fun _ ↦ by simp only [Θ_lin]; ring]
    rw [intervalIntegral.integral_sub
        ((hi_exp.mul_const _).add (hi_s.const_mul (lam * deriv L c))) hi_L,
      intervalIntegral.integral_add (hi_exp.mul_const _) (hi_s.const_mul (lam * deriv L c)),
      intervalIntegral.integral_const_mul]
  have hrhs : (∫ t in (0 : ℝ)..T,
        Real.exp (-lam * t) * (L (α t) - L c - deriv L c * (α t - c))) =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (L (α t) - L c)) -
        deriv L c * (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (α t - c)) := by
    simp_rw [show ∀ t : ℝ, Real.exp (-lam * t) * (L (α t) - L c - deriv L c * (α t - c)) =
      Real.exp (-lam * t) * (L (α t) - L c) -
        deriv L c * (Real.exp (-lam * t) * (α t - c)) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_sub hi_L (hi_a.const_mul (deriv L c)),
      intervalIntegral.integral_const_mul]
  have hibp := integral_exp_neg_mul_similarityTrajectory_sub_interval lam c s₀ hα hT
  have htail : Θ_lin (s_α T) - L c = (Θ_lin s₀ - L c) + lam * deriv L c * (s_α T - s₀) := by
    simp only [Θ_lin]; ring
  rw [hdecomp, hconst, hrhs, htail]
  have hkey : lam * deriv L c * (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (s_α t - s₀)) +
      Real.exp (-lam * T) * (lam * deriv L c * (s_α T - s₀)) / lam =
      deriv L c * (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (α t - c)) := by
    rw [show Real.exp (-lam * T) * (lam * deriv L c * (s_α T - s₀)) / lam =
        deriv L c * (Real.exp (-lam * T) * (s_α T - s₀)) by field_simp [hlam]]
    calc _ = deriv L c * (lam * (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (s_α t - s₀)) +
          Real.exp (-lam * T) * (s_α T - s₀)) := by ring
      _ = _ := by rw [hibp]
  have halg : (Θ_lin s₀ - L c) * ((1 - Real.exp (-lam * T)) / lam) +
      Real.exp (-lam * T) * (Θ_lin s₀ - L c) / lam = (Θ_lin s₀ - L c) / lam := by
    field_simp [hlam]; ring
  rw [show Real.exp (-lam * T) * (Θ_lin s₀ - L c + lam * deriv L c * (s_α T - s₀)) / lam =
      Real.exp (-lam * T) * (Θ_lin s₀ - L c) / lam +
        Real.exp (-lam * T) * (lam * deriv L c * (s_α T - s₀)) / lam by ring]; linarith

/-- **Affine potential finite-horizon comparison** for convex continuous $L$ differentiable at
$c$. -/
theorem affine_potential_finite_horizon_comparison {lam c : ℝ} (hlam : lam ≠ 0) {L α : ℝ → ℝ}
    (hL_conv : ConvexOn ℝ univ L) (hL_cont : Continuous L) (hL_diff : DifferentiableAt ℝ L c)
    (hα : IsAdmissibleControl α) (a₀ s₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let Θ_lin : ℝ → ℝ := fun s ↦ a₀ + lam * deriv L c * s
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
          (Θ_lin (similarityTrajectory c s₀ α t) - L (α t))) +
        Real.exp (-lam * T) * (Θ_lin (similarityTrajectory c s₀ α T) - L c) / lam ≤
      (Θ_lin s₀ - L c) / lam := by
  intro Θ_lin
  have hid := affine_potential_finite_horizon_identity hlam hL_cont hα a₀ c s₀ hT
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T,
      Real.exp (-lam * t) * (L (α t) - L c - deriv L c * (α t - c)) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦
      mul_nonneg (Real.exp_pos _).le (by linarith [convex_tangent_le hL_conv hL_diff (α t)])
  linarith

/-- Strict equality characterization in `affine_potential_finite_horizon_comparison`. -/
theorem affine_potential_finite_horizon_comparison_eq_iff {lam c : ℝ} (hlam : lam ≠ 0)
    {L α : ℝ → ℝ} (hL_sc : StrictConvexOn ℝ univ L) (hL_cont : Continuous L)
    (hL_diff : DifferentiableAt ℝ L c) (hα : IsAdmissibleControl α) (a₀ s₀ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    let Θ_lin : ℝ → ℝ := fun s ↦ a₀ + lam * deriv L c * s
    ((∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
          (Θ_lin (similarityTrajectory c s₀ α t) - L (α t))) +
        Real.exp (-lam * T) * (Θ_lin (similarityTrajectory c s₀ α T) - L c) / lam =
      (Θ_lin s₀ - L c) / lam) ↔
      α =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] Function.const ℝ c := by
  intro Θ_lin
  have hid := affine_potential_finite_horizon_identity hlam hL_cont hα a₀ c s₀ hT
  have hiff0 : ((∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
        (Θ_lin (similarityTrajectory c s₀ α t) - L (α t))) +
      Real.exp (-lam * T) * (Θ_lin (similarityTrajectory c s₀ α T) - L c) / lam =
    (Θ_lin s₀ - L c) / lam) ↔
    (∫ t in Ioc (0 : ℝ) T,
      Real.exp (-lam * t) * (L (α t) - L c - deriv L c * (α t - c))) = 0 := by
    rw [← intervalIntegral.integral_of_le hT]; constructor <;> intro h <;> linarith
  rw [hiff0]
  have hi : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam * t) * (L (α t) - L c - deriv L c * (α t - c)))
      (Ioc (0 : ℝ) T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
      ((intervalIntegrable_exp_mul_sub (lam := lam) (c := L c) hT
        (hα.comp_continuous hL_cont)).sub
        ((intervalIntegrable_exp_mul_sub (lam := lam) (c := c) hT hα).const_mul
          (deriv L c)))).congr_fun (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)]
      (fun t : ℝ ↦ Real.exp (-lam * t) * (L (α t) - L c - deriv L c * (α t - c))) :=
    Eventually.of_forall fun t ↦
      mul_nonneg (Real.exp_pos _).le (by linarith [convex_tangent_le hL_sc.convexOn hL_diff (α t)])
  rw [integral_eq_zero_iff_of_nonneg_ae hnn hi]
  refine ⟨fun hae ↦ hae.mono fun t ht ↦ ?_, fun hae ↦ hae.mono fun t ht ↦ by simp [ht]⟩
  have hgap : L (α t) - L c - deriv L c * (α t - c) = 0 :=
    (mul_eq_zero.1 ht).resolve_left (Real.exp_pos _).ne'
  by_contra hne; linarith [strictConvex_tangent_lt hL_sc hL_diff hne]

end AffineComparison

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Exact value function for constant potential $\Theta \equiv 1$ and $L(a) = a^2 / 2$. -/
theorem similarityValueFun_half_sq_const_one {lam : ℝ} (hlam : 0 < lam) (c s₀ : ℝ) :
    similarityValueFun lam c s₀ (fun a : ℝ ↦ a ^ 2 / 2) (Function.const ℝ 1) = 1 / lam := by
  have hL : Continuous (fun a : ℝ ↦ a ^ 2 / 2) := (continuous_pow 2).div_const 2
  have hΘ : Continuous (Function.const ℝ (1 : ℝ)) := continuous_const
  have hΘ_bdd : ∀ s : ℝ, |Function.const ℝ (1 : ℝ) s| ≤ 1 := fun _ ↦ by norm_num
  have hb := bddAbove_similarityPayoffSet hlam hL (fun _ ↦ by positivity) hΘ hΘ_bdd c s₀
  have h0_pay : similarityPayoff lam c s₀ (fun a : ℝ ↦ a ^ 2 / 2) (Function.const ℝ 1)
      (Function.const ℝ 0) = 1 / lam := by
    rw [similarityPayoff_apply]; simpa [Function.const_apply] using integral_exp_neg_mul_Ioi hlam
  refine le_antisymm ((similarityValueFun_le_iff hb).2 fun α hα ↦ ?_)
    (h0_pay ▸ le_similarityValueFun hb (isAdmissibleControl_const 0))
  rw [similarityPayoff_apply]
  calc _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) :=
        setIntegral_mono (integrableOn_similarityPayoff_of_bounded hlam hL hΘ hΘ_bdd hα c s₀)
          (integrableOn_exp_neg_mul_Ioi hlam 0) fun t ↦ by
            simp only [Function.const_apply]
            nlinarith [sq_nonneg (α t), Real.exp_pos (-lam * t)]
    _ = 1 / lam := integral_exp_neg_mul_Ioi hlam

/-- Optimality characterization for $\Theta \equiv 1$ and $L(a) = a^2 / 2$. -/
theorem isOptimalSimilarityControl_half_sq_const_one_iff {lam : ℝ} (hlam : 0 < lam)
    (c s₀ : ℝ) {α : ℝ → ℝ} (hα : IsAdmissibleControl α) :
    IsOptimalSimilarityControl lam c s₀ (fun a : ℝ ↦ a ^ 2 / 2) (Function.const ℝ 1) α ↔
      α =ᵐ[volume.restrict (Ioi (0 : ℝ))] Function.const ℝ 0 := by
  have hL : Continuous (fun a : ℝ ↦ a ^ 2 / 2) := (continuous_pow 2).div_const 2
  have hΘ : Continuous (Function.const ℝ (1 : ℝ)) := continuous_const
  have hΘ_bdd : ∀ s : ℝ, |Function.const ℝ (1 : ℝ) s| ≤ 1 := fun _ ↦ by norm_num
  have hb := bddAbove_similarityPayoffSet hlam hL (fun _ ↦ by positivity) hΘ hΘ_bdd c s₀
  rw [isOptimalSimilarityControl_iff_eq_valueFun hb,
    similarityValueFun_half_sq_const_one hlam c s₀]
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hae ↦ ⟨hα, by
    rw [similarityPayoff_congr_ae hae, similarityPayoff_apply]
    simpa [Function.const_apply] using integral_exp_neg_mul_Ioi hlam⟩⟩
  have hint_sq := integrableOn_exp_neg_mul_of_adm hlam (hα.comp_continuous hL)
  have hdiff : (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t)) -
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ((α t) ^ 2 / 2)) =
      similarityPayoff lam c s₀ (fun a : ℝ ↦ a ^ 2 / 2) (Function.const ℝ 1) α := by
    rw [similarityPayoff_apply, ← integral_sub (integrableOn_exp_neg_mul_Ioi hlam 0) hint_sq]
    congr 1; ext t; simp only [Function.const_apply]; ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ ↦ Real.exp (-lam * t) * ((α t) ^ 2 / 2)) :=
    Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (by positivity)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_sq).1
    (by linarith [integral_exp_neg_mul_Ioi hlam])
  exact h0.mono fun t ht ↦ sq_eq_zero_iff.1 (by
    linarith [(mul_eq_zero.1 ht).resolve_left (Real.exp_pos _).ne'])

/-- Positive witness: $\alpha \equiv 0$ is optimal for $\Theta \equiv 1$ and $L(a) = a^2 / 2$. -/
theorem isOptimalSimilarityControl_half_sq_const_one_zero {lam : ℝ} (hlam : 0 < lam) (c s₀ : ℝ) :
    IsOptimalSimilarityControl lam c s₀ (fun a : ℝ ↦ a ^ 2 / 2) (Function.const ℝ 1)
      (Function.const ℝ 0) :=
  (isOptimalSimilarityControl_half_sq_const_one_iff hlam c s₀ (isAdmissibleControl_const 0)).2
    EventuallyEq.rfl

/-- Negative witness: $\alpha \equiv 1$ is NOT optimal for $\Theta \equiv 1$ and
$L(a) = a^2 / 2$. -/
theorem not_isOptimalSimilarityControl_half_sq_const_one_one {lam : ℝ} (hlam : 0 < lam)
    (c s₀ : ℝ) :
    ¬ IsOptimalSimilarityControl lam c s₀ (fun a : ℝ ↦ a ^ 2 / 2) (Function.const ℝ 1)
      (Function.const ℝ 1) := by
  intro hopt
  have h := (ae_restrict_iff' measurableSet_Ioi).1
    ((isOptimalSimilarityControl_half_sq_const_one_iff hlam c s₀
      (isAdmissibleControl_const 1)).1 hopt)
  have hset : Ioi (0 : ℝ) ⊆ {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) → (1 : ℝ) = 0)} := fun _ ht h1 ↦ by
    norm_num at h1; exact not_le.2 ht h1
  have hzero : volume (Ioi (0 : ℝ)) = 0 := measure_mono_null hset (by simpa [ae_iff] using h)
  simp [Real.volume_Ioi] at hzero

end Witnesses

end TauCeti.PDE
