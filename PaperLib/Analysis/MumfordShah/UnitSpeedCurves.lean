/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.HalfLineRigidity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Speed $C^1$ Curves, Arc-Length Reparameterization, and Transition Rigidity

Reusable 1-dimensional $C^1$ differential-geometric machinery for planar sets `K ⊆ ℂ` with local
$C^1$ arc structure:

- Openness of $C^1$ regular arc points in `K`
  (`MeasureTheory.IsC1RegularArcPoint.exists_ball_isC1RegularArcPoint`).
- Global $C^1$ extension and unit-speed arc-length reparameterization of regular $C^1$ arcs
  (`MeasureTheory.exists_unitSpeed_reparam`).
- Affine transition rigidity between overlapping unit-speed $C^1$ curves
  (`MeasureTheory.unitSpeed_transition_on_Ioo`, `MeasureTheory.unitSpeed_transition_on_Ioo_symm`).
- Uniqueness of unit-speed $C^1$ curves from a point and unit tangent
  (`MeasureTheory.unitSpeed_unique`), exclusion of reversing self-intersections
  (`MeasureTheory.unitSpeed_no_reverse_self_inter`), and global finite arc-length upper bounds for
  injective unit-speed curves covered by finitely many unit-speed arcs
  (`MeasureTheory.unitSpeed_length_bound`).

## Main declarations

- `MeasureTheory.IsC1RegularArcPoint.exists_ball_isC1RegularArcPoint`
- `MeasureTheory.exists_unitSpeed_reparam`
- `MeasureTheory.UnitSpeedIn`, `MeasureTheory.unitSpeedIn_def`,
  `MeasureTheory.UnitSpeedIn.hasDerivAt`, `MeasureTheory.UnitSpeedIn.continuousOn_deriv`,
  `MeasureTheory.UnitSpeedIn.dist_le`
- `MeasureTheory.unitSpeed_transition_on_Ioo`, `MeasureTheory.unitSpeed_transition_on_Ioo_symm`,
  `MeasureTheory.exists_unitSpeed_chart_of_regular`, `MeasureTheory.unitSpeed_local_match_at`
- `MeasureTheory.unitSpeed_unique`, `MeasureTheory.unitSpeed_no_reverse_self_inter`,
  `MeasureTheory.unitSpeed_length_bound`
- `MeasureTheory.unitSpeedIn_ofReal_unitSegment`: witness on `[0, 1] ⊂ ℂ`.
-/

public section

namespace MeasureTheory

open Filter Metric Set Topology
open scoped ENNReal MeasureTheory

/-! ### Openness of $C^1$ regular arc points -/

private lemma isC1RegularArcPoint_of_arc_slice_Icc {K : Set ℂ} {γ : ℝ → ℂ} {a b t₀ δ ρ : ℝ}
    (hC1 : ContDiffOn ℝ 1 γ (Icc a b)) (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (hsub : γ '' Ioo a b ⊆ K)
    (ht₀ : t₀ ∈ Ioo a b) (hδ : 0 < δ) (hδsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo a b)
    (hρ : 0 < ρ) (hloc : K ∩ ball (γ t₀) ρ ⊆ γ '' Ioo (t₀ - δ) (t₀ + δ)) :
    IsC1RegularArcPoint K (γ t₀) := by
  have hm1_ne : γ (t₀ - δ) ≠ γ t₀ := fun h ↦
    (by linarith : t₀ - δ ≠ t₀)
      (hinj (Ioo_subset_Icc_self (hδsub ⟨le_rfl, by linarith⟩)) (Ioo_subset_Icc_self ht₀) h)
  have hp1_ne : γ (t₀ + δ) ≠ γ t₀ := fun h ↦
    (by linarith : t₀ + δ ≠ t₀)
      (hinj (Ioo_subset_Icc_self (hδsub ⟨by linarith, le_rfl⟩)) (Ioo_subset_Icc_self ht₀) h)
  set r' : ℝ := min ρ (min (dist (γ (t₀ - δ)) (γ t₀)) (dist (γ (t₀ + δ)) (γ t₀)))
  have hr' : 0 < r' := lt_min hρ (lt_min (dist_pos.mpr hm1_ne) (dist_pos.mpr hp1_ne))
  let β : ℝ → ℂ := fun s ↦ γ (t₀ + δ * s)
  have hmaps_Icc : ∀ s ∈ Icc (-1 : ℝ) 1, t₀ + δ * s ∈ Icc (t₀ - δ) (t₀ + δ) :=
    fun s hs ↦ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hmaps_Ioo : ∀ s ∈ Ioo (-1 : ℝ) 1, t₀ + δ * s ∈ Ioo (t₀ - δ) (t₀ + δ) :=
    fun s hs ↦ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine isC1RegularArcPoint_def.2 ⟨hsub ⟨t₀, ht₀, rfl⟩, r', hr', β,
    hC1.comp (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      (fun s hs ↦ Ioo_subset_Icc_self (hδsub (hmaps_Icc s hs))),
    fun s₁ hs₁ s₂ hs₂ h12 ↦ mul_left_cancel₀ hδ.ne' <| add_left_cancel <|
      hinj (Ioo_subset_Icc_self (hδsub (hmaps_Icc s₁ hs₁)))
        (Ioo_subset_Icc_self (hδsub (hmaps_Icc s₂ hs₂))) h12,
    fun s hs ↦ ?_, by simp [β],
    by simp only [β, mul_neg_one, ← sub_eq_add_neg, mem_ball, not_lt]
       exact (min_le_right _ _).trans (min_le_left _ _),
    by simp only [β, mul_one, mem_ball, not_lt]
       exact (min_le_right _ _).trans (min_le_right _ _),
    fun _ ⟨s, hs, h⟩ ↦ h ▸ hsub ⟨t₀ + δ * s, hδsub (Ioo_subset_Icc_self (hmaps_Ioo s hs)), rfl⟩,
    ?_⟩
  · have hu : t₀ + δ * s ∈ Icc a b := Ioo_subset_Icc_self (hδsub (hmaps_Icc s hs))
    have hγdiff : DifferentiableAt ℝ γ (t₀ + δ * s) := by
      by_contra hnd; exact hderiv _ hu (deriv_zero_of_not_differentiableAt hnd)
    have haff : HasDerivAt (fun u : ℝ ↦ t₀ + δ * u) δ s := by
      simpa using ((hasDerivAt_id s).const_mul δ).const_add t₀
    rw [(show HasDerivAt β (δ • deriv γ (t₀ + δ * s)) s by
      simpa [β, Function.comp_def] using hγdiff.hasDerivAt.scomp s haff).deriv]
    exact smul_ne_zero hδ.ne' (hderiv _ hu)
  · rintro z ⟨hzK, hzb⟩
    obtain ⟨t, ht, rfl⟩ := hloc ⟨hzK, ball_subset_ball (min_le_left _ _) hzb⟩
    refine ⟨(t - t₀) / δ, ⟨(lt_div_iff₀ hδ).2 (by linarith [ht.1]),
      (div_lt_iff₀ hδ).2 (by linarith [ht.2])⟩, ?_⟩
    dsimp only [β]; rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]

/-- Every point of `K` in a sufficiently small ball around a $C^1$ regular arc point `x` is also a
$C^1$ regular arc point of `K`. -/
theorem IsC1RegularArcPoint.exists_ball_isC1RegularArcPoint {K : Set ℂ} {x : ℂ}
    (h : IsC1RegularArcPoint K x) :
    ∃ r₀ > 0, ∀ z ∈ K ∩ ball x r₀, IsC1RegularArcPoint K z := by
  rcases isC1RegularArcPoint_def.1 h with ⟨_, r₀, hr₀, γ, hC1, hinj, hderiv, _, _, _, hsub, hloc⟩
  refine ⟨r₀, hr₀, fun z ⟨hzK, hzb⟩ ↦ ?_⟩
  obtain ⟨t₀, ht₀, rfl⟩ := hloc ⟨hzK, hzb⟩
  set δ : ℝ := min ((t₀ - (-1)) / 2) ((1 - t₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos (by linarith [ht₀.1])) (half_pos (by linarith [ht₀.2]))
  have hδsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left ((t₀ - (-1)) / 2) ((1 - t₀) / 2)],
      by linarith [ht.2, min_le_right ((t₀ - (-1)) / 2) ((1 - t₀) / 2)]⟩
  set S : Set ℝ := Icc (-1) (t₀ - δ) ∪ Icc (t₀ + δ) 1
  have hSsub : S ⊆ Icc (-1 : ℝ) 1 := union_subset
    (Icc_subset_Icc le_rfl (by linarith [hδ, ht₀.2]))
    (Icc_subset_Icc (by linarith [hδ, ht₀.1]) le_rfl)
  have hFcl : IsClosed (γ '' S) :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
      (hC1.continuousOn.mono hSsub)).isClosed
  have hnotF : γ t₀ ∉ γ '' S := by
    rintro ⟨t, ht, hEq⟩
    have htt₀ := hinj (hSsub ht) (Ioo_subset_Icc_self ht₀) hEq
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) (γ t₀) ⟨hzb, hnotF⟩
  refine isC1RegularArcPoint_of_arc_slice_Icc hC1 hinj hderiv hsub ht₀ hδ hδsub hρ
    fun w ⟨hwK, hwb⟩ ↦ ?_
  obtain ⟨hwb₀, hwF⟩ := hball hwb
  obtain ⟨t, ht, rfl⟩ := hloc ⟨hwK, hwb₀⟩
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra hle; exact hwF ⟨t, Or.inl ⟨ht.1.le, not_lt.1 hle⟩, rfl⟩
  · by_contra hge; exact hwF ⟨t, Or.inr ⟨not_lt.1 hge, ht.2.le⟩, rfl⟩

/-! ### Global $C^1$ extension and unit-speed arc-length reparameterization -/

private lemma hasDerivAt_of_comp_hasDerivAt {φ h : ℝ → ℝ} {t c d : ℝ}
    (hh_cont : ContinuousAt h t) (hφ : HasDerivAt φ c (h t)) (hc : c ≠ 0)
    (hcomp : HasDerivAt (fun u ↦ φ (h u)) d t) :
    HasDerivAt h (d / c) t := by
  classical
  let q : ℝ → ℝ := fun y ↦ if y = h t then c else slope φ (h t) y
  have hq_tend : Tendsto q (𝓝 (h t)) (𝓝 c) := by
    have h1 : Tendsto q (𝓝[≠] (h t)) (𝓝 c) :=
      (hasDerivAt_iff_tendsto_slope.1 hφ).congr' <|
        eventually_nhdsWithin_of_forall fun y (hy : y ≠ h t) ↦ by simp [q, hy]
    rw [Metric.tendsto_nhds] at h1 ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1 ε hε)
    filter_upwards [Metric.ball_mem_nhds (h t) hδ] with y hy
    by_cases hy0 : y = h t
    · simp [q, hy0, hε]
    · exact hball ⟨hy, hy0⟩
  have hqh : Tendsto (fun u ↦ q (h u)) (𝓝[≠] t) (𝓝 c) :=
    (hq_tend.comp hh_cont).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun u ↦ slope (fun s ↦ φ (h s)) t u / q (h u)) (𝓝[≠] t) (𝓝 (d / c)) :=
    (hasDerivAt_iff_tendsto_slope.1 hcomp).div hqh hc
  refine hasDerivAt_iff_tendsto_slope.2 (hdiv.congr' ?_)
  filter_upwards [hqh.eventually_ne hc, self_mem_nhdsWithin] with u hqne _
  have hprod : φ (h u) - φ (h t) = q (h u) * (h u - h t) := by
    by_cases hhu : h u = h t
    · simp [hhu]
    · simp [q, hhu, slope_def_field]; field_simp [sub_ne_zero.2 hhu]
  simp only [slope_def_field, hprod]
  field_simp [hqne]

private lemma hasDerivAt_of_left_right {f : ℝ → ℂ} {v : ℂ} {t₀ : ℝ}
    (hL : HasDerivWithinAt f v (Iic t₀) t₀) (hR : HasDerivWithinAt f v (Ici t₀) t₀) :
    HasDerivAt f v t₀ := by
  have hunion : Iic t₀ ∪ Ici t₀ = univ := by ext t; simp
  have h := hL.union hR
  rw [hunion, hasDerivWithinAt_univ] at h
  exact h

private lemma exists_global_c1_ext {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hC1 : ContDiffOn ℝ 1 γ (Icc a b)) (hderiv : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ∃ γ' : ℝ → ℂ, ContDiff ℝ 1 γ' ∧ (∀ t ∈ Icc a b, γ' t = γ t) ∧
      (∀ t ∈ Icc a b, deriv γ' t = deriv γ t) ∧ (∀ t : ℝ, deriv γ' t ≠ 0) ∧
      ∃ m > 0, ∀ t : ℝ, m ≤ ‖deriv γ' t‖ := by
  have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ γ t := fun t ht ↦ by
    by_contra hnd; exact hderiv t ht (deriv_zero_of_not_differentiableAt hnd)
  have hderiv_eq : EqOn (derivWithin γ (Icc a b)) (deriv γ) (Icc a b) := fun t ht ↦
    (hdiff t ht).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab) t ht)
  have hderiv_cont : ContinuousOn (deriv γ) (Icc a b) :=
    (hC1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).congr
      (fun t ht ↦ (hderiv_eq ht).symm)
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc a b := fun t ↦
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let v : ℝ → ℂ := fun t ↦ deriv γ (clamp t)
  have hv_cont : Continuous v := hderiv_cont.comp_continuous hclamp_cont hclamp_mem
  have hv_ne : ∀ t : ℝ, v t ≠ 0 := fun t ↦ hderiv (clamp t) (hclamp_mem t)
  let γ' : ℝ → ℂ := fun t ↦
    if t < a then γ a + (t - a) • deriv γ a
    else if t ≤ b then γ t
    else γ b + (t - b) • deriv γ b
  have hγ'_eq : ∀ t ∈ Icc a b, γ' t = γ t := fun t ht ↦ by
    simp only [γ', not_lt.2 ht.1, ht.2, ↓reduceIte]
  have hlin_deriv : ∀ c₀ x₀ : ℝ,
      HasDerivAt (fun u : ℝ ↦ γ c₀ + (u - c₀) • deriv γ c₀) (deriv γ c₀) x₀ := fun c₀ x₀ ↦ by
    simpa using ((hasDerivAt_id x₀).sub_const c₀).smul_const (deriv γ c₀) |>.const_add (γ c₀)
  have hγ'_deriv : ∀ t : ℝ, HasDerivAt γ' (v t) t := fun t ↦ by
    rcases lt_trichotomy t a with hta | hta_eq | hat
    · rw [show v t = deriv γ a by
        simp [v, clamp, min_eq_right (hta.le.trans hab.le), max_eq_left hta.le]]
      refine (hlin_deriv a t).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hta] with u hu; simp [γ', mem_Iio.1 hu]
    · subst hta_eq
      rw [show v t = deriv γ t by simp [v, clamp, min_eq_right hab.le]]
      refine hasDerivAt_of_left_right
        ((hlin_deriv t t).hasDerivWithinAt.congr (fun u hu ↦ by
          rcases eq_or_lt_of_le (mem_Iic.1 hu) with rfl | hut
          · simp [γ', hab.le]
          · simp [γ', hut]) (by simp [γ', hab.le])) ?_
      refine (hdiff t ⟨le_rfl, hab.le⟩).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
        ?_ (hγ'_eq t ⟨le_rfl, hab.le⟩)
      filter_upwards [Icc_mem_nhdsGE hab] with u hu; exact hγ'_eq u hu
    · rcases lt_trichotomy t b with htb | htb_eq | hbt
      · rw [show v t = deriv γ t by simp [v, clamp, min_eq_right htb.le, max_eq_right hat.le]]
        refine (hdiff t ⟨hat.le, htb.le⟩).hasDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hat htb] with u hu; exact hγ'_eq u (Ioo_subset_Icc_self hu)
      · subst htb_eq
        rw [show v t = deriv γ t by simp [v, clamp, max_eq_right hab.le]]
        refine hasDerivAt_of_left_right ?_
          ((hlin_deriv t t).hasDerivWithinAt.congr (fun u hu ↦ by
            rcases eq_or_lt_of_le (mem_Ici.1 hu) with rfl | htu
            · simp [γ', not_lt.2 hab.le]
            · simp [γ', not_lt.2 (hab.le.trans htu.le), not_le.2 htu])
            (by simp [γ', not_lt.2 hab.le]))
        refine (hdiff t ⟨hab.le, le_rfl⟩).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
          ?_ (hγ'_eq t ⟨hab.le, le_rfl⟩)
        filter_upwards [Icc_mem_nhdsLE hab] with u hu; exact hγ'_eq u hu
      · rw [show v t = deriv γ b by simp [v, clamp, min_eq_left hbt.le, max_eq_right hab.le]]
        refine (hlin_deriv b t).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hbt] with u hu
        have hbu : b < u := mem_Ioi.1 hu
        simp [γ', not_lt.2 (hab.le.trans hbu.le), not_le.2 hbu]
  have hderiv_eq_v : deriv γ' = v := funext fun t ↦ (hγ'_deriv t).deriv
  have hγ'_C1 : ContDiff ℝ 1 γ' :=
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hγ'_deriv t).differentiableAt, hderiv_eq_v ▸ hv_cont⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ hderiv_cont.norm
  refine ⟨γ', hγ'_C1, hγ'_eq, fun t ht ↦ ?_, fun t ↦ hderiv_eq_v ▸ hv_ne t,
    ‖deriv γ t₀‖, norm_pos_iff.2 (hderiv t₀ ht₀), fun t ↦ ?_⟩
  · rw [hderiv_eq_v]; simp [v, clamp, min_eq_right ht.2, max_eq_right ht.1]
  · rw [hderiv_eq_v]; exact hmin (hclamp_mem t)

/-- **Unit-Speed Arc-Length Reparameterization.** Every embedded $C^1$ arc `γ : [a, b] → ℂ`
(`a < b`) with nonvanishing derivative admits a globally $C^1$, unit-speed reparameterization
`α : ℝ → ℂ` of length `L > 0` mapping `[0, L]` injectively onto `γ '' [a, b]` with matching
endpoints and interior/half-open images. -/
theorem exists_unitSpeed_reparam {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hC1 : ContDiffOn ℝ 1 γ (Icc a b)) (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ∃ L > 0, ∃ α : ℝ → ℂ,
      ContDiff ℝ 1 α ∧ (∀ u : ℝ, ‖deriv α u‖ = 1) ∧ InjOn α (Icc 0 L) ∧
      α 0 = γ a ∧ α L = γ b ∧
      α '' Icc 0 L = γ '' Icc a b ∧
      α '' Ioo 0 L = γ '' Ioo a b ∧
      α '' Ico 0 L = γ '' Ico a b ∧
      α '' Ioc 0 L = γ '' Ioc a b := by
  obtain ⟨γ', hγ'C1, hγ'eq, _, hγ'ne, m, hmpos, hm⟩ := exists_global_c1_ext hab hC1 hderiv
  have hspd_cont : Continuous (fun t : ℝ ↦ ‖deriv γ' t‖) := hγ'C1.continuous_deriv_one.norm
  let s : ℝ → ℝ := fun t ↦ ∫ u in a..t, ‖deriv γ' u‖
  have hs_deriv : ∀ t : ℝ, HasDerivAt s ‖deriv γ' t‖ t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hspd_cont.intervalIntegrable a t)
      (hspd_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hspd_cont.continuousAt
  have hs_cont : Continuous s := continuous_iff_continuousAt.2 fun t ↦ (hs_deriv t).continuousAt
  have hs_mono : StrictMono s := strictMono_of_deriv_pos fun t ↦ by
    rw [(hs_deriv t).deriv]; exact lt_of_lt_of_le hmpos (hm t)
  have hs_diff_ge : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → m * (t₂ - t₁) ≤ s t₂ - s t₁ := fun t₁ t₂ h12 ↦ by
    have hsub : s t₂ - s t₁ = ∫ u in t₁..t₂, ‖deriv γ' u‖ := by
      rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
        (hspd_cont.intervalIntegrable a t₁) (hspd_cont.intervalIntegrable t₁ t₂)]
    rw [hsub]
    calc m * (t₂ - t₁) = ∫ _ in t₁..t₂, m := by simp [mul_comm]
      _ ≤ ∫ u in t₁..t₂, ‖deriv γ' u‖ :=
        intervalIntegral.integral_mono_on h12 intervalIntegrable_const
          (hspd_cont.intervalIntegrable t₁ t₂) fun u _ ↦ hm u
  have hs_surj : Function.Surjective s := by
    intro y
    have htop : Tendsto s atTop atTop := by
      refine tendsto_atTop_mono' atTop (eventually_ge_atTop a |>.mono fun t ht ↦ ?_)
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := -a))).const_mul_atTop hmpos)
      have h := hs_diff_ge a t ht
      simp only [s, intervalIntegral.integral_same, sub_zero] at h
      simpa [sub_eq_add_neg] using h
    have hbot : Tendsto s atBot atBot := by
      refine tendsto_atBot_mono' atBot (eventually_le_atBot a |>.mono fun t ht ↦ ?_)
        ((tendsto_id.atBot_add (tendsto_const_nhds (x := -a))).const_mul_atBot hmpos)
      have h := hs_diff_ge t a ht
      simp only [s, intervalIntegral.integral_same, zero_sub] at h
      dsimp only [id, s]; linarith
    obtain ⟨t₁, ht₁⟩ := (htop.eventually_ge_atTop y).exists
    obtain ⟨t₀, ht₀⟩ := (hbot.eventually_le_atBot y).exists
    have hle : t₀ ≤ t₁ := by
      by_contra hlt; push Not at hlt
      exact not_lt.2 (ht₀.trans ht₁) (hs_mono hlt)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hs_cont.continuousOn ⟨ht₀, ht₁⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective s hs_mono hs_surj
  let τ : ℝ → ℝ := e.symm
  have hτ_cont : Continuous τ := e.toHomeomorph.symm.continuous
  have hsτ : ∀ u : ℝ, s (τ u) = u := e.apply_symm_apply
  have hτs : ∀ t : ℝ, τ (s t) = t := e.symm_apply_apply
  have hτ_deriv : ∀ u : ℝ, HasDerivAt τ (‖deriv γ' (τ u)‖⁻¹) u := fun u ↦ by
    have h := hasDerivAt_of_comp_hasDerivAt hτ_cont.continuousAt (hs_deriv (τ u))
      (norm_ne_zero_iff.2 (hγ'ne (τ u)))
      ((hasDerivAt_id u).congr_of_eventuallyEq (Eventually.of_forall hsτ))
    simpa [one_div] using h
  let α : ℝ → ℂ := fun u ↦ γ' (τ u)
  have hα_deriv : ∀ u : ℝ, HasDerivAt α (‖deriv γ' (τ u)‖⁻¹ • deriv γ' (τ u)) u := fun u ↦ by
    simpa [α, Function.comp_def] using
      ((hγ'C1.differentiable one_ne_zero (τ u)).hasDerivAt).scomp u (hτ_deriv u)
  have hα_C1 : ContDiff ℝ 1 α := by
    refine contDiff_one_iff_deriv.2 ⟨fun u ↦ (hα_deriv u).differentiableAt, ?_⟩
    rw [show deriv α = fun u ↦ ‖deriv γ' (τ u)‖⁻¹ • deriv γ' (τ u) from
      funext fun u ↦ (hα_deriv u).deriv]
    exact ((hspd_cont.comp hτ_cont).inv₀ fun u ↦ norm_ne_zero_iff.2 (hγ'ne (τ u))).smul
      (hγ'C1.continuous_deriv_one.comp hτ_cont)
  have hα_unit : ∀ u : ℝ, ‖deriv α u‖ = 1 := fun u ↦ by
    rw [(hα_deriv u).deriv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hγ'ne (τ u)))]
  set L : ℝ := s b
  have hsa : s a = 0 := intervalIntegral.integral_same
  have hLpos : 0 < L := hsa ▸ hs_mono hab
  have hτ0 : τ 0 = a := hsa ▸ hτs a
  have hτL : τ L = b := hτs b
  have hτ_mono : StrictMono τ := e.symm.strictMono
  have hτ_Icc : ∀ u ∈ Icc 0 L, τ u ∈ Icc a b := fun u hu ↦
    ⟨hτ0 ▸ hτ_mono.monotone hu.1, hτL ▸ hτ_mono.monotone hu.2⟩
  have hα_eq_γ : ∀ u ∈ Icc 0 L, α u = γ (τ u) := fun u hu ↦ hγ'eq (τ u) (hτ_Icc u hu)
  have himg : ∀ (S₁ S₂ : Set ℝ), S₁ ⊆ Icc 0 L → S₂ ⊆ Icc a b →
      (∀ u, u ∈ S₁ ↔ τ u ∈ S₂) → α '' S₁ = γ '' S₂ := fun S₁ S₂ h1 _ hiff ↦ by
    ext z; simp only [mem_image]; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨τ u, (hiff u).1 hu, (hα_eq_γ u (h1 hu)).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have hst : s t ∈ S₁ := (hiff (s t)).2 (by rwa [hτs t])
      exact ⟨s t, hst, by rw [hα_eq_γ (s t) (h1 hst), hτs t]⟩
  refine ⟨L, hLpos, α, hα_C1, hα_unit,
    fun u₁ hu₁ u₂ hu₂ h12 ↦ e.symm.injective (hinj (hτ_Icc u₁ hu₁) (hτ_Icc u₂ hu₂)
      (by rwa [← hα_eq_γ u₁ hu₁, ← hα_eq_γ u₂ hu₂])),
    by rw [hα_eq_γ 0 ⟨le_rfl, hLpos.le⟩, hτ0],
    by rw [hα_eq_γ L ⟨hLpos.le, le_rfl⟩, hτL],
    himg (Icc 0 L) (Icc a b) subset_rfl subset_rfl fun u ↦ by
      simp only [mem_Icc, ← hτ0, ← hτL, hτ_mono.le_iff_le],
    himg (Ioo 0 L) (Ioo a b) Ioo_subset_Icc_self Ioo_subset_Icc_self fun u ↦ by
      simp only [mem_Ioo, ← hτ0, ← hτL, hτ_mono.lt_iff_lt],
    himg (Ico 0 L) (Ico a b) Ico_subset_Icc_self Ico_subset_Icc_self fun u ↦ by
      simp only [mem_Ico, ← hτ0, ← hτL, hτ_mono.le_iff_le, hτ_mono.lt_iff_lt],
    himg (Ioc 0 L) (Ioc a b) Ioc_subset_Icc_self Ioc_subset_Icc_self fun u ↦ by
      simp only [mem_Ioc, ← hτ0, ← hτL, hτ_mono.lt_iff_lt, hτ_mono.le_iff_le]⟩

/-! ### Unit-speed curves in `M` and local affine transition rigidity -/

/-- A curve `β : ℝ → ℂ` is a **unit-speed $C^1$ curve in `M`** on `(a, b)` if `a < b`, `β` is
$C^1$ on `(a, b)`, `‖deriv β t‖ = 1`, and `β t ∈ M` for all `t ∈ (a, b)`. -/
@[expose] def UnitSpeedIn (M : Set ℂ) (a b : ℝ) (β : ℝ → ℂ) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 β (Ioo a b) ∧ (∀ t ∈ Ioo a b, ‖deriv β t‖ = 1) ∧ ∀ t ∈ Ioo a b, β t ∈ M

/-- Definitional unfolding of `MeasureTheory.UnitSpeedIn`. -/
theorem unitSpeedIn_def {M : Set ℂ} {a b : ℝ} {β : ℝ → ℂ} :
    UnitSpeedIn M a b β ↔
      a < b ∧ ContDiffOn ℝ 1 β (Ioo a b) ∧ (∀ t ∈ Ioo a b, ‖deriv β t‖ = 1) ∧
        ∀ t ∈ Ioo a b, β t ∈ M := Iff.rfl

/-- A unit-speed $C^1$ curve in `M` on `(a, b)` is differentiable at every interior point. -/
theorem UnitSpeedIn.hasDerivAt {M : Set ℂ} {a b : ℝ} {β : ℝ → ℂ}
    (h : UnitSpeedIn M a b β) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt β (deriv β t) t :=
  ((h.2.1.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt

/-- The derivative of a unit-speed $C^1$ curve in `M` on `(a, b)` is continuous on `(a, b)`. -/
theorem UnitSpeedIn.continuousOn_deriv {M : Set ℂ} {a b : ℝ} {β : ℝ → ℂ}
    (h : UnitSpeedIn M a b β) : ContinuousOn (deriv β) (Ioo a b) :=
  h.2.1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

/-- A unit-speed $C^1$ curve in `M` on `(a, b)` is `1`-Lipschitz on `(a, b)`. -/
theorem UnitSpeedIn.dist_le {M : Set ℂ} {a b : ℝ} {β : ℝ → ℂ}
    (h : UnitSpeedIn M a b β) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ‖β s - β t‖ ≤ |s - t| := by
  have hle := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le (f := β) (C := 1)
    (fun u hu ↦ (h.hasDerivAt hu).differentiableAt) (fun u hu ↦ (h.2.2.1 u hu).le) ht hs
  simpa [Real.norm_eq_abs] using hle

/-- **Unit-Speed Transition Rigidity on `(0, L)`.** If a unit-speed $C^1$ curve `β` on `(a, b)`
takes values in the open image `α '' (0, L)` of an embedded unit-speed $C^1$ curve `α`, then `β`
agrees with an affine isometry reparameterization `t ↦ α (σ * t + c)` (`σ = ±1`) on `(a, b)`. -/
theorem unitSpeed_transition_on_Ioo {α β : ℝ → ℂ} {L a b : ℝ}
    (hαC1 : ContDiff ℝ 1 α) (hαu : ∀ u, ‖deriv α u‖ = 1) (hαinj : InjOn α (Icc 0 L))
    (hβC1 : ContDiffOn ℝ 1 β (Ioo a b)) (hβu : ∀ t ∈ Ioo a b, ‖deriv β t‖ = 1)
    (himg : ∀ t ∈ Ioo a b, β t ∈ α '' Ioo 0 L) :
    ∃ (σ c : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ Ioo a b, σ * t + c ∈ Ioo 0 L ∧ β t = α (σ * t + c) ∧
        deriv β t = σ • deriv α (σ * t + c) := by
  classical
  rcases le_or_gt b a with hba | hab
  · refine ⟨1, 0, Or.inl rfl, fun t ht ↦ False.elim (not_lt.2 hba (ht.1.trans ht.2))⟩
  have : CompactSpace (Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) L ≃ₜ α '' Icc 0 L :=
    Continuous.homeoOfEquivCompactToT2 (f := hαinj.bijOn_image.equiv α)
      (hαC1.continuous.continuousOn.mapsToRestrict hαinj.bijOn_image.mapsTo)
  let h : ℝ → ℝ := fun t ↦
    if ht : t ∈ Ioo a b then (e.symm ⟨β t, image_mono Ioo_subset_Icc_self (himg t ht)⟩ : ℝ) else 0
  have hmem : ∀ t ∈ Ioo a b, h t ∈ Ioo 0 L ∧ α (h t) = β t := fun t ht ↦ by
    have hht : h t = (e.symm ⟨β t, image_mono Ioo_subset_Icc_self (himg t ht)⟩ : ℝ) := by
      dsimp [h]; split_ifs; rfl
    have hαh : α (h t) = β t := by
      have h1 := congrArg Subtype.val
        (e.apply_symm_apply ⟨β t, image_mono Ioo_subset_Icc_self (himg t ht)⟩)
      change α (e.symm ⟨β t, image_mono Ioo_subset_Icc_self (himg t ht)⟩ : ℝ) = β t at h1
      rwa [← hht] at h1
    obtain ⟨s, hs, hsβ⟩ := himg t ht
    have hhs : h t = s := hαinj (hht ▸ (e.symm _).2) (Ioo_subset_Icc_self hs) (hαh.trans hsβ.symm)
    exact ⟨hhs ▸ hs, hαh⟩
  have hcont : ContinuousOn h (Ioo a b) := by
    have hcont_sub : Continuous (fun u : Ioo a b ↦
        (e.symm ⟨β u.1, image_mono Ioo_subset_Icc_self (himg u.1 u.2)⟩ : ℝ)) :=
      continuous_subtype_val.comp <| e.symm.continuous.comp <| Continuous.subtype_mk
        (hβC1.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2) _
    intro t ht
    have hht : h t = (e.symm ⟨β t, image_mono Ioo_subset_Icc_self (himg t ht)⟩ : ℝ) := by
      dsimp [h]; split_ifs; rfl
    refine ContinuousAt.continuousWithinAt ?_
    have htend : Tendsto (fun u : Ioo a b ↦
        (e.symm ⟨β u.1, image_mono Ioo_subset_Icc_self (himg u.1 u.2)⟩ : ℝ))
        (𝓝 ⟨t, ht⟩) (𝓝 (h t)) := hht.symm ▸ (hcont_sub.continuousAt (x := ⟨t, ht⟩)).tendsto
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.1 htend ε hε
    obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht
    refine ⟨min δ δ', lt_min hδ hδ', fun u hu ↦ ?_⟩
    have hu_in : u ∈ Ioo a b := hsub (lt_of_lt_of_le hu (min_le_right _ _))
    have hhu : h u = (e.symm ⟨β u, image_mono Ioo_subset_Icc_self (himg u hu_in)⟩ : ℝ) := by
      dsimp [h]; split_ifs; rfl
    rw [hhu]; exact hball (x := ⟨u, hu_in⟩) (lt_of_lt_of_le hu (min_le_left _ _))
  have hderiv_h : ∀ t ∈ Ioo a b, HasDerivAt h (inner ℝ (deriv β t) (deriv α (h t))) t := by
    intro t ht
    set v : ℂ := deriv α (h t)
    let φ : ℝ → ℝ := fun u ↦ inner ℝ v (α u)
    have hφ : HasDerivAt φ 1 (h t) := by
      have h1 : HasDerivAt φ (inner ℝ v (deriv α (h t))) (h t) :=
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt (h t)
          (hαC1.differentiable one_ne_zero (h t)).hasDerivAt
      rwa [real_inner_self_eq_norm_sq, hαu (h t), one_pow] at h1
    have hβdiff : HasDerivAt β (deriv β t) t :=
      ((hβC1.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
    have hcomp : HasDerivAt (fun u ↦ φ (h u)) (inner ℝ (deriv β t) v) t := by
      have h2 : HasDerivAt (fun u ↦ inner ℝ v (β u)) (inner ℝ (deriv β t) v) t := by
        rw [← real_inner_comm (deriv β t) v]
        exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hβdiff
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact congrArg (inner ℝ v) (hmem u hu).2
    simpa [div_one] using hasDerivAt_of_comp_hasDerivAt
      (hcont.continuousAt (Ioo_mem_nhds ht.1 ht.2)) hφ one_ne_zero hcomp
  have hderiv_chain : ∀ t ∈ Ioo a b, deriv h t • deriv α (h t) = deriv β t := fun t ht ↦ by
    have hcomp := ((hαC1.differentiable one_ne_zero (h t)).hasDerivAt).scomp t (hderiv_h t ht)
    have hβd : HasDerivAt β (deriv β t) t :=
      ((hβC1.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
    have heq : (fun u ↦ α (h u)) =ᶠ[𝓝 t] β :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦ (hmem u hu).2
    rw [(hderiv_h t ht).deriv]
    exact hcomp.unique (hβd.congr_of_eventuallyEq heq)
  have hderiv_pm : ∀ t ∈ Ioo a b, deriv h t = 1 ∨ deriv h t = -1 := fun t ht ↦ by
    have hnorm := congrArg norm (hderiv_chain t ht)
    rw [norm_smul, Real.norm_eq_abs, hαu (h t), hβu t ht, mul_one] at hnorm
    exact eq_or_eq_neg_of_abs_eq hnorm
  have hderiv_cont : ContinuousOn (deriv h) (Ioo a b) := by
    have heq : EqOn (deriv h) (fun t ↦ inner ℝ (deriv β t) (deriv α (h t))) (Ioo a b) :=
      fun t ht ↦ (hderiv_h t ht).deriv
    exact ((hβC1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).inner
      (hαC1.continuous_deriv_one.comp_continuousOn hcont)).congr heq
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  set σ : ℝ := deriv h t₀
  have hσ_pm : σ = 1 ∨ σ = -1 := hderiv_pm t₀ ht₀
  have hderiv_const : ∀ t ∈ Ioo a b, deriv h t = σ := by
    have hne_σ : σ ≠ -σ := by rcases hσ_pm with hσ | hσ <;> linarith
    let U₁ : Set ℝ := Ioo a b ∩ (deriv h) ⁻¹' ({-σ}ᶜ)
    let U₂ : Set ℝ := Ioo a b ∩ (deriv h) ⁻¹' ({σ}ᶜ)
    have hU₁o : IsOpen U₁ :=
      hderiv_cont.isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl
    have hU₂o : IsOpen U₂ :=
      hderiv_cont.isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl
    have hcov : Ioo a b ⊆ U₁ ∪ U₂ := fun t ht ↦ by
      by_cases heq : deriv h t = σ
      · exact Or.inl ⟨ht, by simp [heq, hne_σ]⟩
      · exact Or.inr ⟨ht, by simp [heq]⟩
    intro t ht
    by_contra hne
    obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_Ioo U₁ U₂ hU₁o hU₂o hcov
      ⟨t₀, ht₀, ht₀, by simp [σ, hne_σ]⟩ ⟨t, ht, ht, by simp [hne]⟩
    rcases hderiv_pm w hw with hw1' | hwm1 <;> rcases hσ_pm with hσ1 | hσm1
    · exact hw2.2 (by simp [hw1', hσ1])
    · exact hw1.2 (by simp [hw1', hσm1])
    · exact hw1.2 (by simp [hwm1, hσ1])
    · exact hw2.2 (by simp [hwm1, hσm1])
  set c : ℝ := h t₀ - σ * t₀
  have hh_eq : ∀ t ∈ Ioo a b, h t = σ * t + c := by
    intro t ht
    have hzero : ∀ u ∈ Ioo a b, ‖deriv (fun s ↦ h s - σ * s) u‖ ≤ 0 := fun u hu ↦ by
      have hd : HasDerivAt (fun s ↦ h s - σ * s) (deriv h u - σ) u := by
        have hlin : HasDerivAt (fun s : ℝ ↦ σ * s) σ u := by
          simpa using (hasDerivAt_id u).const_mul σ
        exact (hderiv_h u hu).deriv ▸ (hderiv_h u hu).sub hlin
      rw [hd.deriv, hderiv_const u hu, sub_self, norm_zero]
    have hdist := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ h s - σ * s)
      (C := 0) (fun u hu ↦ ((hderiv_h u hu).differentiableAt.sub
        (differentiableAt_id.const_mul σ))) hzero ht₀ ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdist
    linarith
  refine ⟨σ, c, hσ_pm, fun t ht ↦ ?_⟩
  have hht := hh_eq t ht
  refine ⟨hht ▸ (hmem t ht).1, hht ▸ (hmem t ht).2.symm, ?_⟩
  rw [← hderiv_chain t ht, hderiv_const t ht, hht]

/-- Symmetric-interval version of `MeasureTheory.unitSpeed_transition_on_Ioo` for a unit-speed
chart `α` on `[-δ, δ]`. -/
theorem unitSpeed_transition_on_Ioo_symm {α β : ℝ → ℂ} {δ a b : ℝ}
    (hαC1 : ContDiff ℝ 1 α) (hαu : ∀ u, ‖deriv α u‖ = 1)
    (hαinj : InjOn α (Icc (-δ) δ))
    (hβC1 : ContDiffOn ℝ 1 β (Ioo a b)) (hβu : ∀ t ∈ Ioo a b, ‖deriv β t‖ = 1)
    (himg : ∀ t ∈ Ioo a b, β t ∈ α '' Ioo (-δ) δ) :
    ∃ (σ c : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ Ioo a b, σ * t + c ∈ Ioo (-δ) δ ∧ β t = α (σ * t + c) ∧
        deriv β t = σ • deriv α (σ * t + c) := by
  let α' : ℝ → ℂ := fun u ↦ α (u - δ)
  have hα'C1 : ContDiff ℝ 1 α' := hαC1.comp (contDiff_id.sub contDiff_const)
  have hα'd : ∀ u, deriv α' u = deriv α (u - δ) := fun u ↦ by
    have hd : HasDerivAt α' (deriv α (u - δ)) u := by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - δ) 1 u := by
        simpa using (hasDerivAt_id u).sub_const δ
      simpa [α', Function.comp_def] using
        (hαC1.differentiable one_ne_zero (u - δ)).hasDerivAt.scomp u hsub
    exact hd.deriv
  have hα'u : ∀ u, ‖deriv α' u‖ = 1 := fun u ↦ by rw [hα'd]; exact hαu (u - δ)
  have hα'inj : InjOn α' (Icc 0 (2 * δ)) := fun u₁ hu₁ u₂ hu₂ h12 ↦ by
    have := hαinj ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
      ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩ h12
    linarith
  obtain ⟨σ, c', hσ, htr⟩ := unitSpeed_transition_on_Ioo hα'C1 hα'u hα'inj
    hβC1 hβu fun t ht ↦ by
      obtain ⟨u, hu, huβ⟩ := himg t ht
      exact ⟨u + δ, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [α', huβ]⟩
  refine ⟨σ, c' - δ, hσ, fun t ht ↦ ?_⟩
  obtain ⟨hmem, hval, hder⟩ := htr t ht
  have harg : σ * t + (c' - δ) = σ * t + c' - δ := by ring
  refine ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, ?_, ?_⟩
  · simpa [α', harg] using hval
  · rwa [hα'd, ← harg] at hder

/-- Every $C^1$ regular arc point `x` of `K` contained in an open-in-`K` subset `M` admits a
centered unit-speed $C^1$ chart `α` on `[-δ, δ]` with `α '' [-δ, δ] ⊆ M` and
`K ∩ ball x r ⊆ α '' (-δ, δ)`. -/
theorem exists_unitSpeed_chart_of_regular {K M : Set ℂ} {x : ℂ}
    (hreg : IsC1RegularArcPoint K x) (hopenM : ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M) :
    ∃ (δ r : ℝ), 0 < δ ∧ 0 < r ∧ ∃ α : ℝ → ℂ,
      ContDiff ℝ 1 α ∧ (∀ u, ‖deriv α u‖ = 1) ∧ InjOn α (Icc (-δ) δ) ∧ α 0 = x ∧
      α '' Icc (-δ) δ ⊆ M ∧ K ∩ ball x r ⊆ α '' Ioo (-δ) δ := by
  obtain ⟨_, r₀, hr₀, γ, hC1, hinj, hderiv, h0, _, _, hsub, hloc⟩ := isC1RegularArcPoint_def.1 hreg
  obtain ⟨r₁, hr₁, hM⟩ := hopenM
  have hcont0 : ContinuousAt γ 0 :=
    hC1.continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨η₀, hη₀, hη₀ball⟩ := Metric.mem_nhds_iff.1 <|
    hcont0.preimage_mem_nhds (by rw [h0]; exact ball_mem_nhds x (lt_min hr₀ hr₁))
  set ε : ℝ := min (1 / 2) (η₀ / 2)
  have hε : 0 < ε := lt_min (by norm_num) (half_pos hη₀)
  have hεsub : Icc (-ε) ε ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (1 / 2) (η₀ / 2)],
      by linarith [ht.2, min_le_left (1 / 2) (η₀ / 2)]⟩
  have hγ_in_M : γ '' Icc (-ε) ε ⊆ M := by
    rintro _ ⟨t, ht, rfl⟩
    have htb : γ t ∈ ball x (min r₀ r₁) := hη₀ball <| by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right (1 / 2) (η₀ / 2)],
        by linarith [ht.2, min_le_right (1 / 2) (η₀ / 2)]⟩
    exact hM ⟨hsub ⟨t, hεsub ht, rfl⟩, ball_subset_ball (min_le_right _ _) htb⟩
  set S : Set ℝ := Icc (-1) (-ε) ∪ Icc ε 1
  have hSsub : S ⊆ Icc (-1 : ℝ) 1 := union_subset
    (Icc_subset_Icc le_rfl (by linarith [hε, min_le_left (1 / 2) (η₀ / 2)]))
    (Icc_subset_Icc (by linarith [hε, min_le_left (1 / 2) (η₀ / 2)]) le_rfl)
  have hFcl : IsClosed (γ '' S) :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
      (hC1.continuousOn.mono hSsub)).isClosed
  have hnotF : x ∉ γ '' S := by
    rintro ⟨t, ht, hEq⟩
    have ht0 := hinj (hSsub ht) ⟨by norm_num, by norm_num⟩ (hEq.trans h0.symm)
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  obtain ⟨r₂, hr₂, hr₂ball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) x
    ⟨mem_ball_self hr₀, hnotF⟩
  obtain ⟨L, hL, α₀, hα₀C1, hα₀u, hα₀inj, _, _, hIcc, hIoo, _, _⟩ :=
    exists_unitSpeed_reparam (a := -ε) (b := ε) (by linarith)
      (hC1.mono (hεsub.trans Ioo_subset_Icc_self)) (hinj.mono (hεsub.trans Ioo_subset_Icc_self))
      fun t ht ↦ hderiv t (Ioo_subset_Icc_self (hεsub ht))
  have hx_mem : x ∈ α₀ '' Ioo 0 L := hIoo.symm ▸ ⟨0, ⟨by linarith, hε⟩, h0⟩
  obtain ⟨u₀, hu₀, hα₀u₀⟩ := hx_mem
  set δ : ℝ := min (u₀ / 2) ((L - u₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hu₀.1) (half_pos (sub_pos.2 hu₀.2))
  have hshift_Icc : ∀ u ∈ Icc (-δ) δ, u₀ + u ∈ Ioo 0 L := fun u hu ↦
    ⟨by linarith [hu.1, min_le_left (u₀ / 2) ((L - u₀) / 2)],
      by linarith [hu.2, min_le_right (u₀ / 2) ((L - u₀) / 2)]⟩
  let α : ℝ → ℂ := fun u ↦ α₀ (u₀ + u)
  have hαC1 : ContDiff ℝ 1 α := hα₀C1.comp (contDiff_const.add contDiff_id)
  have hαu : ∀ u, ‖deriv α u‖ = 1 := fun u ↦ by
    have hd : HasDerivAt α (deriv α₀ (u₀ + u)) u := by
      have hadd : HasDerivAt (fun x : ℝ ↦ u₀ + x) 1 u := by
        simpa using (hasDerivAt_id u).const_add u₀
      simpa [α, Function.comp_def] using
        (hα₀C1.differentiable one_ne_zero (u₀ + u)).hasDerivAt.scomp u hadd
    rw [hd.deriv]; exact hα₀u (u₀ + u)
  set S' : Set ℝ := Icc 0 (u₀ - δ) ∪ Icc (u₀ + δ) L
  have hS'sub : S' ⊆ Icc 0 L := union_subset
    (Icc_subset_Icc le_rfl (by linarith [hδ, hu₀.2]))
    (Icc_subset_Icc (by linarith [hδ, hu₀.1]) le_rfl)
  have hF'cl : IsClosed (α₀ '' S') :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
      (hα₀C1.continuous.continuousOn.mono hS'sub)).isClosed
  have hnotF' : x ∉ α₀ '' S' := by
    rintro ⟨u, hu, hEq⟩
    have huu₀ := hα₀inj (hS'sub hu) (Ioo_subset_Icc_self hu₀) (hEq.trans hα₀u₀.symm)
    rcases hu with hu | hu <;> linarith [hu.1, hu.2]
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hF'cl) x
    ⟨mem_ball_self hr₂, hnotF'⟩
  refine ⟨δ, r, hδ, hr, α, hαC1, hαu,
    fun u₁ hu₁ u₂ hu₂ h12 ↦ add_left_cancel
      (hα₀inj (Ioo_subset_Icc_self (hshift_Icc u₁ hu₁))
        (Ioo_subset_Icc_self (hshift_Icc u₂ hu₂)) h12),
    by simp [α, hα₀u₀],
    fun _ ⟨u, hu, h⟩ ↦ h ▸ hγ_in_M (hIcc ▸ ⟨u₀ + u, Ioo_subset_Icc_self (hshift_Icc u hu), rfl⟩),
    fun z ⟨hzK, hzb⟩ ↦ ?_⟩
  obtain ⟨hzr₂, hzF'⟩ := hrball hzb
  obtain ⟨hzr₀, hzF⟩ := hr₂ball hzr₂
  obtain ⟨t, ht, rfl⟩ := hloc ⟨hzK, hzr₀⟩
  have htε : t ∈ Ioo (-ε) ε :=
    ⟨by by_contra hle; exact hzF ⟨t, Or.inl ⟨ht.1.le, not_lt.1 hle⟩, rfl⟩,
      by by_contra hge; exact hzF ⟨t, Or.inr ⟨not_lt.1 hge, ht.2.le⟩, rfl⟩⟩
  obtain ⟨u, hu, hαu_eq⟩ := (hIoo.symm ▸ ⟨t, htε, rfl⟩ : γ t ∈ α₀ '' Ioo 0 L)
  have hu_in : u ∈ Ioo (u₀ - δ) (u₀ + δ) :=
    ⟨by by_contra hle; exact hzF' ⟨u, Or.inl ⟨hu.1.le, not_lt.1 hle⟩, hαu_eq⟩,
      by by_contra hge; exact hzF' ⟨u, Or.inr ⟨not_lt.1 hge, hu.2.le⟩, hαu_eq⟩⟩
  exact ⟨u - u₀, ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩, by simp [α, hαu_eq]⟩

/-- Near any interior parameter `t₀ ∈ (a, b)` of a unit-speed $C^1$ curve `β` in `M`, `β` coincides
with `t ↦ α (σ * (t - t₀))` (`σ = ±1`) for a local unit-speed chart `α` at `β t₀`. -/
theorem unitSpeed_local_match_at {K M : Set ℂ} {a b t₀ : ℝ} {β : ℝ → ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ x ∈ M, IsC1RegularArcPoint K x)
    (hopenM : ∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M)
    (hβ : UnitSpeedIn M a b β) (ht₀ : t₀ ∈ Ioo a b) :
    ∃ (δ r : ℝ), 0 < δ ∧ 0 < r ∧ ∃ α : ℝ → ℂ,
      ContDiff ℝ 1 α ∧ (∀ u, ‖deriv α u‖ = 1) ∧ InjOn α (Icc (-δ) δ) ∧ α 0 = β t₀ ∧
      α '' Icc (-δ) δ ⊆ M ∧ K ∩ ball (β t₀) r ⊆ α '' Ioo (-δ) δ ∧
      ∃ η > 0, Ioo (t₀ - η) (t₀ + η) ⊆ Ioo a b ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ t ∈ Ioo (t₀ - η) (t₀ + η),
            σ * (t - t₀) ∈ Ioo (-δ) δ ∧ β t = α (σ * (t - t₀)) ∧
              deriv β t = σ • deriv α (σ * (t - t₀)) := by
  obtain ⟨δ, r, hδ, hr, α, hαC1, hαu, hαinj, hα0, hαM, hαloc⟩ :=
    exists_unitSpeed_chart_of_regular (hregM (β t₀) (hβ.2.2.2 t₀ ht₀))
      (hopenM (β t₀) (hβ.2.2.2 t₀ ht₀))
  obtain ⟨η₀, hη₀, hη₀ball⟩ := Metric.mem_nhds_iff.1 <|
    (hβ.hasDerivAt ht₀).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  set η : ℝ := min (min (t₀ - a) (b - t₀)) η₀
  have hη : 0 < η := lt_min (lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2)) hη₀
  have hη_a : η ≤ t₀ - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_b : η ≤ b - t₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hηsub : Ioo (t₀ - η) (t₀ + η) ⊆ Ioo a b := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨σ, c, hσ, htr⟩ := unitSpeed_transition_on_Ioo_symm hαC1 hαu hαinj
    (hβ.2.1.mono hηsub) (fun t ht ↦ hβ.2.2.1 t (hηsub ht)) fun t ht ↦ by
      have htb : β t ∈ ball (β t₀) r := hη₀ball <| by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right (min (t₀ - a) (b - t₀)) η₀],
          by linarith [ht.2, min_le_right (min (t₀ - a) (b - t₀)) η₀]⟩
      exact hαloc ⟨hMsub (hβ.2.2.2 t (hηsub ht)), htb⟩
  have ht₀_in : t₀ ∈ Ioo (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  have h0eq : σ * t₀ + c = 0 := hαinj (Ioo_subset_Icc_self (htr t₀ ht₀_in).1)
    ⟨by linarith, by linarith⟩ ((htr t₀ ht₀_in).2.1.symm.trans hα0.symm)
  have harg : ∀ t : ℝ, σ * t + c = σ * (t - t₀) := fun t ↦ by linarith [h0eq]
  refine ⟨δ, r, hδ, hr, α, hαC1, hαu, hαinj, hα0, hαM, hαloc, η, hη, hηsub, σ, hσ, fun t ht ↦ ?_⟩
  simpa [harg t] using htr t ht

/-! ### Uniqueness, orientation preservation at self-intersections, and arc-length bound -/

/-- **Uniqueness of Unit-Speed $C^1$ Curves in `M`.** Two unit-speed $C^1$ curves in `M` agreeing
in position and tangent vector at a common parameter agree on the overlap of their domains. -/
theorem unitSpeed_unique {K M : Set ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ x ∈ M, IsC1RegularArcPoint K x)
    (hopenM : ∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M)
    {a₁ b₁ a₂ b₂ t₀ : ℝ} {β₁ β₂ : ℝ → ℂ}
    (h₁ : UnitSpeedIn M a₁ b₁ β₁) (h₂ : UnitSpeedIn M a₂ b₂ β₂)
    (ht₀₁ : t₀ ∈ Ioo a₁ b₁) (ht₀₂ : t₀ ∈ Ioo a₂ b₂)
    (hval : β₁ t₀ = β₂ t₀) (hder : deriv β₁ t₀ = deriv β₂ t₀) :
    ∀ t ∈ Ioo (max a₁ a₂) (min b₁ b₂), β₁ t = β₂ t ∧ deriv β₁ t = deriv β₂ t := by
  set I : Set ℝ := Ioo (max a₁ a₂) (min b₁ b₂)
  have hI₁ : I ⊆ Ioo a₁ b₁ := fun t ht ↦ ⟨lt_of_le_of_lt (le_max_left _ _) ht.1,
    lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hI₂ : I ⊆ Ioo a₂ b₂ := fun t ht ↦ ⟨lt_of_le_of_lt (le_max_right _ _) ht.1,
    lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  let S : Set ℝ := {t ∈ I | β₁ t = β₂ t ∧ deriv β₁ t = deriv β₂ t}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t ⟨htI, hvt, hdt⟩
    obtain ⟨δ, r, _, hr, α, hαC1, hαu, hαinj, _, _, hαloc⟩ :=
      exists_unitSpeed_chart_of_regular (hregM (β₁ t) (h₁.2.2.2 t (hI₁ htI)))
        (hopenM (β₁ t) (h₁.2.2.2 t (hI₁ htI)))
    obtain ⟨η₁, hη₁, hball₁⟩ := Metric.mem_nhds_iff.1 <|
      (h₁.hasDerivAt (hI₁ htI)).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
    obtain ⟨η₂, hη₂, hball₂⟩ := Metric.mem_nhds_iff.1 <|
      (h₂.hasDerivAt (hI₂ htI)).continuousAt.preimage_mem_nhds
        (by rw [← hvt]; exact ball_mem_nhds (β₁ t) hr)
    obtain ⟨η₃, hη₃, hball₃⟩ := Metric.isOpen_iff.1 isOpen_Ioo t htI
    set η : ℝ := min η₁ (min η₂ η₃)
    have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
    have hη_1 : η ≤ η₁ := min_le_left _ _
    have hη_2 : η ≤ η₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_3 : η ≤ η₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hηI : Ioo (t - η) (t + η) ⊆ I := fun u hu ↦ hball₃ <| by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨σ₁, c₁, _, htr₁⟩ := unitSpeed_transition_on_Ioo_symm hαC1 hαu hαinj
      (h₁.2.1.mono (hηI.trans hI₁)) (fun u hu ↦ h₁.2.2.1 u (hI₁ (hηI hu))) fun u hu ↦
        hαloc ⟨hMsub (h₁.2.2.2 u (hI₁ (hηI hu))), hball₁ <| by
          rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    obtain ⟨σ₂, c₂, _, htr₂⟩ := unitSpeed_transition_on_Ioo_symm hαC1 hαu hαinj
      (h₂.2.1.mono (hηI.trans hI₂)) (fun u hu ↦ h₂.2.2.1 u (hI₂ (hηI hu))) fun u hu ↦
        hαloc ⟨hMsub (h₂.2.2.2 u (hI₂ (hηI hu))), hball₂ <| by
          rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have ht_in : t ∈ Ioo (t - η) (t + η) := ⟨by linarith, by linarith⟩
    have hpt : σ₁ * t + c₁ = σ₂ * t + c₂ := hαinj
      (Ioo_subset_Icc_self (htr₁ t ht_in).1) (Ioo_subset_Icc_self (htr₂ t ht_in).1)
      ((htr₁ t ht_in).2.1.symm.trans (hvt.trans (htr₂ t ht_in).2.1))
    have hσ_eq : σ₁ = σ₂ := by
      have hdv := (htr₁ t ht_in).2.2.symm.trans (hdt.trans (htr₂ t ht_in).2.2)
      rw [hpt] at hdv
      have hne : deriv α (σ₂ * t + c₂) ≠ 0 :=
        norm_ne_zero_iff.1 (by rw [hαu]; exact one_ne_zero)
      exact smul_left_injective ℝ hne hdv
    have hc_eq : c₁ = c₂ := by rw [hσ_eq] at hpt; linarith
    refine ⟨η, hη, fun u hu ↦ ?_⟩
    have hu_in : u ∈ Ioo (t - η) (t + η) := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨hηI hu_in, by rw [(htr₁ u hu_in).2.1, (htr₂ u hu_in).2.1, hσ_eq, hc_eq],
      by rw [(htr₁ u hu_in).2.2, (htr₂ u hu_in).2.2, hσ_eq, hc_eq]⟩
  have hS_closed : IsOpen (I \ S) := by
    have hcont : ContinuousOn (fun t ↦ (β₁ t - β₂ t, deriv β₁ t - deriv β₂ t)) I :=
      ((h₁.2.1.continuousOn.mono hI₁).sub (h₂.2.1.continuousOn.mono hI₂)).prodMk
        ((h₁.continuousOn_deriv.mono hI₁).sub (h₂.continuousOn_deriv.mono hI₂))
    have heq : I \ S = I ∩ (fun t ↦ (β₁ t - β₂ t, deriv β₁ t - deriv β₂ t)) ⁻¹' {(0, 0)}ᶜ := by
      ext t
      simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff,
        Prod.mk.injEq, sub_eq_zero, S]
      constructor
      · rintro ⟨ht, hnot⟩; exact ⟨ht, fun h ↦ hnot ⟨ht, h⟩⟩
      · rintro ⟨ht, hnot⟩; exact ⟨ht, fun ⟨_, h⟩ ↦ hnot h⟩
    rw [heq]
    exact hcont.isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl
  intro t ht
  by_contra hnt
  have ht0 : t₀ ∈ I := ⟨max_lt ht₀₁.1 ht₀₂.1, lt_min ht₀₁.2 ht₀₂.2⟩
  obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_Ioo S (I \ S) hS_open hS_closed
    (fun u hu ↦ (em (u ∈ S)).imp id fun h ↦ ⟨hu, h⟩)
    ⟨t₀, ht0, ht0, hval, hder⟩ ⟨t, ht, ht, fun h ↦ hnt h.2⟩
  exact hw2.2 hw1

/-- A unit-speed $C^1$ curve in `M` cannot revisit a point with the opposite unit tangent vector. -/
theorem unitSpeed_no_reverse_self_inter {K M : Set ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ x ∈ M, IsC1RegularArcPoint K x)
    (hopenM : ∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M)
    {a b s₁ s₂ : ℝ} {β : ℝ → ℂ} (hβ : UnitSpeedIn M a b β)
    (hs₁ : s₁ ∈ Ioo a b) (hs₂ : s₂ ∈ Ioo a b) (hval : β s₁ = β s₂) :
    deriv β s₁ = deriv β s₂ := by
  obtain ⟨δ, r, hδ, hr, α₀, hαC1, hαu, hαinj, hα0, _, hαloc⟩ :=
    exists_unitSpeed_chart_of_regular (hregM (β s₁) (hβ.2.2.2 s₁ hs₁))
      (hopenM (β s₁) (hβ.2.2.2 s₁ hs₁))
  have get_sign : ∀ s ∈ Ioo a b, β s = β s₁ →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ deriv β s = σ • deriv α₀ 0 := by
    intro s hs hvs
    obtain ⟨η₁, hη₁, hball₁⟩ := Metric.mem_nhds_iff.1 <|
      (hβ.hasDerivAt hs).continuousAt.preimage_mem_nhds (by rw [hvs]; exact ball_mem_nhds (β s₁) hr)
    set η : ℝ := min (min (s - a) (b - s)) η₁
    have hη : 0 < η := lt_min (lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2)) hη₁
    have hη_a : η ≤ s - a := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_b : η ≤ b - s := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_1 : η ≤ η₁ := min_le_right _ _
    have hηsub : Ioo (s - η) (s + η) ⊆ Ioo a b := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨σ, c, hσ, htr⟩ := unitSpeed_transition_on_Ioo_symm hαC1 hαu hαinj
      (hβ.2.1.mono hηsub) (fun u hu ↦ hβ.2.2.1 u (hηsub hu)) fun u hu ↦
        hαloc ⟨hMsub (hβ.2.2.2 u (hηsub hu)), hball₁ <| by
          rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have hs_in : s ∈ Ioo (s - η) (s + η) := ⟨by linarith, by linarith⟩
    have h0eq : σ * s + c = 0 := hαinj (Ioo_subset_Icc_self (htr s hs_in).1)
      ⟨by linarith, by linarith⟩ ((htr s hs_in).2.1.symm.trans (hvs.trans hα0.symm))
    exact ⟨σ, hσ, by rw [(htr s hs_in).2.2, h0eq]⟩
  have hdir : deriv β s₁ = deriv β s₂ ∨ deriv β s₁ = -deriv β s₂ := by
    obtain ⟨σa, hσa, hda⟩ := get_sign s₁ hs₁ rfl
    obtain ⟨σb, hσb, hdb⟩ := get_sign s₂ hs₂ hval.symm
    rcases hσa with rfl | rfl <;> rcases hσb with rfl | rfl
    · exact Or.inl (by simp [hda, hdb])
    · exact Or.inr (by simp [hda, hdb])
    · exact Or.inr (by simp [hda, hdb])
    · exact Or.inl (by simp [hda, hdb])
  rcases hdir with hEq | hNeg
  · exact hEq
  · exfalso
    let βrev : ℝ → ℂ := fun t ↦ β (s₁ + s₂ - t)
    have hrev_maps : ∀ t ∈ Ioo (s₁ + s₂ - b) (s₁ + s₂ - a), s₁ + s₂ - t ∈ Ioo a b := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrev_deriv : ∀ t ∈ Ioo (s₁ + s₂ - b) (s₁ + s₂ - a),
        HasDerivAt βrev (-deriv β (s₁ + s₂ - t)) t := fun t ht ↦ by
      have hd := (hβ.hasDerivAt (hrev_maps t ht)).scomp t
        ((hasDerivAt_id t).const_sub (s₁ + s₂))
      simpa [βrev, Function.comp_def] using hd
    have hβrev : UnitSpeedIn M (s₁ + s₂ - b) (s₁ + s₂ - a) βrev :=
      ⟨by linarith [hβ.1],
        hβ.2.1.comp (contDiffOn_const.sub contDiffOn_id) hrev_maps,
        fun t ht ↦ by rw [(hrev_deriv t ht).deriv, norm_neg]; exact hβ.2.2.1 _ (hrev_maps t ht),
        fun t ht ↦ hβ.2.2.2 _ (hrev_maps t ht)⟩
    have hs₁_rev : s₁ ∈ Ioo (s₁ + s₂ - b) (s₁ + s₂ - a) :=
      ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
    have hmid_in : (s₁ + s₂) / 2 ∈ Ioo (max a (s₁ + s₂ - b)) (min b (s₁ + s₂ - a)) :=
      ⟨max_lt (by linarith [hs₁.1, hs₂.1]) (by linarith [hs₁.2, hs₂.2]),
        lt_min (by linarith [hs₁.2, hs₂.2]) (by linarith [hs₁.1, hs₂.1])⟩
    have hmid_eq := (unitSpeed_unique hMsub hregM hopenM hβ hβrev hs₁ hs₁_rev
      (by simp [βrev, hval])
      (by rw [(hrev_deriv s₁ hs₁_rev).deriv]; simp [hNeg]) ((s₁ + s₂) / 2) hmid_in).2
    have hmid_in_rev : (s₁ + s₂) / 2 ∈ Ioo (s₁ + s₂ - b) (s₁ + s₂ - a) :=
      ⟨lt_of_le_of_lt (le_max_right _ _) hmid_in.1, lt_of_lt_of_le hmid_in.2 (min_le_right _ _)⟩
    rw [(hrev_deriv ((s₁ + s₂) / 2) hmid_in_rev).deriv,
      show s₁ + s₂ - (s₁ + s₂) / 2 = (s₁ + s₂) / 2 by ring] at hmid_eq
    have hzero : deriv β ((s₁ + s₂) / 2) = 0 := by
      have : (2 : ℂ) * deriv β ((s₁ + s₂) / 2) = 0 := by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 hmid_eq
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have hnorm := hβ.2.2.1 ((s₁ + s₂) / 2)
      ⟨by linarith [hs₁.1, hs₂.1], by linarith [hs₁.2, hs₂.2]⟩
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- **Global Arc-Length Upper Bound.** If `M ⊆ K` is locally covered by finitely many embedded
unit-speed $C^1$ arcs `α j : [0, L j] → ℂ`, then every injective unit-speed $C^1$ curve in `M` on
`[c, d] ⊂ (a, b)` has length `d - c ≤ ∑ j, L j`. -/
theorem unitSpeed_length_bound {K M : Set ℂ} {N : ℕ} {α : Fin N → ℝ → ℂ} {L : Fin N → ℝ}
    (hMsub : M ⊆ K) (hL : ∀ j, 0 < L j) (hαC1 : ∀ j, ContDiff ℝ 1 (α j))
    (hαu : ∀ j u, ‖deriv (α j) u‖ = 1) (hαinj : ∀ j, InjOn (α j) (Icc 0 (L j)))
    (hcov : ∀ z ∈ M, ∃ j : Fin N, ∃ r > 0, K ∩ ball z r ⊆ α j '' Ioo 0 (L j))
    {a b c d : ℝ} {β : ℝ → ℂ} (hβ : UnitSpeedIn M a b β)
    (hcd : c < d) (hsub : Icc c d ⊆ Ioo a b) (hinj : InjOn β (Icc c d)) :
    d - c ≤ ∑ j : Fin N, L j := by
  classical
  have hlocal : ∀ t ∈ Icc c d, ∃ η > 0, ∃ j : Fin N, ∃ σ c₀ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ u ∈ ball t η, σ * u + c₀ ∈ Ioo 0 (L j) ∧ β u = α j (σ * u + c₀) := by
    intro t ht
    obtain ⟨j, r, hr, hball⟩ := hcov (β t) (hβ.2.2.2 t (hsub ht))
    obtain ⟨η₁, hη₁, hη₁ball⟩ := Metric.mem_nhds_iff.1 <|
      (hβ.hasDerivAt (hsub ht)).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
    set η : ℝ := min (min (t - a) (b - t)) η₁
    have hη : 0 < η := lt_min (lt_min (sub_pos.2 (hsub ht).1) (sub_pos.2 (hsub ht).2)) hη₁
    have hη_a : η ≤ t - a := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_b : η ≤ b - t := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_1 : η ≤ η₁ := min_le_right _ _
    have hηsub : Ioo (t - η) (t + η) ⊆ Ioo a b := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨σ, c₀, hσ, htr⟩ := unitSpeed_transition_on_Ioo (hαC1 j) (hαu j) (hαinj j)
      (hβ.2.1.mono hηsub) (fun u hu ↦ hβ.2.2.1 u (hηsub hu)) fun u hu ↦
        hball ⟨hMsub (hβ.2.2.2 u (hηsub hu)), hη₁ball <| by
          rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    refine ⟨η, hη, j, σ, c₀, hσ, fun u hu ↦ ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt] at hu
    have hu' : u ∈ Ioo (t - η) (t + η) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨(htr u hu').1, (htr u hu').2.1⟩
  choose η hη jloc σloc cloc hσloc hloc_eq using fun t : Icc c d ↦ hlocal t.1 t.2
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := c) (b := d))
    (c := fun t : Icc c d ↦ ball t.1 (η t)) (fun _ ↦ isOpen_ball)
    fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hη ⟨t, ht⟩)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((d - c) / δ)
  have hn_pos : 0 < n := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
    exact not_lt.2 (div_nonneg (sub_nonneg.2 hcd.le) hδ.le) (by simpa using hn)
  set hstep : ℝ := (d - c) / n
  have hhstep : 0 < hstep := div_pos (sub_pos.2 hcd) (Nat.cast_pos.2 hn_pos)
  have hhltδ : hstep < δ := (div_lt_iff₀ (Nat.cast_pos.2 hn_pos)).2 <|
    by rw [mul_comm]; exact (div_lt_iff₀ hδ).1 hn
  let p : Fin n → ℝ := fun k ↦ c + (k : ℝ) * hstep
  let q : Fin n → ℝ := fun k ↦ c + ((k : ℝ) + 1) * hstep
  have hp_mem : ∀ k : Fin n, p k ∈ Icc c d := fun k ↦
    ⟨by dsimp [p]; nlinarith [Nat.cast_nonneg (α := ℝ) k.1],
      by
        dsimp [p, hstep]
        have hk : (k : ℝ) ≤ n := Nat.cast_le.2 k.2.le
        have : (k : ℝ) * ((d - c) / n) ≤ (n : ℝ) * ((d - c) / n) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn_pos.ne')] at this; linarith⟩
  have hsub_pq : ∀ k : Fin n, Ioo (p k) (q k) ⊆ ball (p k) δ := fun k u hu ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1, hhltδ], by dsimp [p, q] at hu; linarith [hu.2, hhltδ]⟩
  have hsub_cd : ∀ k : Fin n, Ioo (p k) (q k) ⊆ Icc c d := fun k u hu ↦
    ⟨by dsimp [p] at hu; nlinarith [Nat.cast_nonneg (α := ℝ) k.1, hu.1],
      by
        dsimp [q, hstep] at hu
        have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt k.2
        have : ((k : ℝ) + 1) * ((d - c) / n) ≤ (n : ℝ) * ((d - c) / n) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn_pos.ne')] at this; linarith [hu.2]⟩
  choose tpick htpick using fun k : Fin n ↦ hleb (p k) (hp_mem k)
  let jk : Fin n → Fin N := fun k ↦ jloc (tpick k)
  let σk : Fin n → ℝ := fun k ↦ σloc (tpick k)
  let ck : Fin n → ℝ := fun k ↦ cloc (tpick k)
  let aff : Fin n → ℝ → ℝ := fun k u ↦ σk k * u + ck k
  let imgI : Fin n → Set ℝ := fun k ↦ aff k '' Ioo (p k) (q k)
  have himg_sub : ∀ k : Fin n, imgI k ⊆ Ioo 0 (L (jk k)) := by
    rintro k _ ⟨u, hu, rfl⟩
    exact (hloc_eq (tpick k) u (htpick k (hsub_pq k hu))).1
  have himg_Ioo : ∀ k : Fin n, ∃ u v : ℝ, imgI k = Ioo u v ∧ v - u = hstep := fun k ↦ by
    rcases hσloc (tpick k) with h1 | hm1
    · refine ⟨p k + ck k, q k + ck k, ?_, by dsimp [p, q]; ring⟩
      ext y; simp only [imgI, aff, σk, h1, one_mul, mem_image, mem_Ioo]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        fun hy ↦ ⟨y - ck k, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩⟩
    · refine ⟨-q k + ck k, -p k + ck k, ?_, by dsimp [p, q]; ring⟩
      ext y; simp only [imgI, aff, σk, hm1, neg_one_mul, mem_image, mem_Ioo]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        fun hy ↦ ⟨ck k - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by ring⟩⟩
  have himg_vol : ∀ k : Fin n, volume (imgI k) = ENNReal.ofReal hstep := fun k ↦ by
    obtain ⟨u, v, heq, hlen⟩ := himg_Ioo k; rw [heq, Real.volume_Ioo, hlen]
  have himg_meas : ∀ k : Fin n, MeasurableSet (imgI k) := fun k ↦ by
    obtain ⟨u, v, heq, _⟩ := himg_Ioo k; rw [heq]; exact measurableSet_Ioo
  have hdisj : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → jk k₁ = jk k₂ → Disjoint (imgI k₁) (imgI k₂) := by
    intro k₁ k₂ hne hjeq
    refine disjoint_left.2 ?_
    rintro y ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hy₂⟩
    have hβeq : β u₁ = β u₂ := by
      rw [(hloc_eq (tpick k₁) u₁ (htpick k₁ (hsub_pq k₁ hu₁))).2,
        (hloc_eq (tpick k₂) u₂ (htpick k₂ (hsub_pq k₂ hu₂))).2]
      change α (jk k₁) (aff k₁ u₁) = α (jk k₂) (aff k₂ u₂)
      rw [hjeq, hy₂]
    have hu_eq : u₁ = u₂ := hinj (hsub_cd k₁ hu₁) (hsub_cd k₂ hu₂) hβeq
    subst hu_eq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (k₁.1 : ℝ) + 1 ≤ k₂.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      dsimp [p, q] at hu₁ hu₂; nlinarith [hu₁.2, hu₂.1, hhstep]
    · have hle : (k₂.1 : ℝ) + 1 ≤ k₁.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      dsimp [p, q] at hu₁ hu₂; nlinarith [hu₂.2, hu₁.1, hhstep]
  have hfiber : ∀ j : Fin N,
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ jk k = j), ENNReal.ofReal hstep ≤
        ENNReal.ofReal (L j) := fun j ↦ by
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ jk k = j), ENNReal.ofReal hstep
        = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ jk k = j), volume (imgI k) :=
          Finset.sum_congr rfl fun k _ ↦ (himg_vol k).symm
      _ = volume (⋃ k ∈ Finset.univ.filter (fun k : Fin n ↦ jk k = j), imgI k) := by
          rw [measure_biUnion_finset]
          · intro k₁ hk₁ k₂ hk₂ hne
            exact hdisj k₁ k₂ hne
              ((Finset.mem_filter.1 hk₁).2.trans (Finset.mem_filter.1 hk₂).2.symm)
          · exact fun k _ ↦ himg_meas k
      _ ≤ volume (Ioo 0 (L j)) := measure_mono <| iUnion₂_subset fun k hk ↦
          (Finset.mem_filter.1 hk).2 ▸ himg_sub k
      _ = ENNReal.ofReal (L j) := by rw [Real.volume_Ioo, sub_zero]
  have htot : ENNReal.ofReal (d - c) ≤ ENNReal.ofReal (∑ j : Fin N, L j) := by
    calc ENNReal.ofReal (d - c)
        = ENNReal.ofReal ((n : ℝ) * hstep) := by
          congr 1; dsimp [hstep]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn_pos.ne')]
      _ = (n : ℝ≥0∞) * ENNReal.ofReal hstep := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      _ = ∑ _ : Fin n, ENNReal.ofReal hstep := by simp
      _ = ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ jk k = j),
            ENNReal.ofReal hstep :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ ≤ ∑ j : Fin N, ENNReal.ofReal (L j) := Finset.sum_le_sum fun j _ ↦ hfiber j
      _ = ENNReal.ofReal (∑ j : Fin N, L j) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hL j).le).symm
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ ↦ (hL j).le)).1 htot

/-! ### Positive witness -/

/-- Witness: `Complex.ofReal` is a unit-speed $C^1$ curve on `(0, 1)` inside the unit segment. -/
theorem unitSpeedIn_ofReal_unitSegment :
    UnitSpeedIn (Complex.ofReal '' Ioo (0 : ℝ) 1) 0 1 Complex.ofReal := by
  refine ⟨zero_lt_one, Complex.ofRealCLM.contDiff.contDiffOn, fun t _ ↦ ?_,
    fun t ht ↦ ⟨t, ht, rfl⟩⟩
  rw [(show HasDerivAt Complex.ofReal 1 t by simpa using (hasDerivAt_id t).ofReal_comp).deriv,
    norm_one]

end MeasureTheory
