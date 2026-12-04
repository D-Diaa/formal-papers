/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.Dyson.Defs
public import PaperLib.Probability.Diffusion.Dyson.Labeling

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable Path-Level Labeling Inverse and Quenched Labeled/Unlabeled Consistency

This module constructs a Borel-measurable path-level canonical labeling inverse
`l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath` via the Lusin–Souslin theorem on standard Borel
spaces, proves measurability of finite-tuple point-configuration recombination, and derives the
consistency of quenched infinite-dimensional, `m`-labeled, and unlabeled path laws under standard
Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.orderedZPathCanonicalSet`: the Borel subset of `OrderedZPath`
  consisting of continuous ordered paths that start at a canonically labeled two-sided infinite
  configuration and satisfy uniform rational local-finiteness bounds on every compact interval
  `[0, T]`.

## Main results

* `PaperLib.ProbabilityTheory.measurableSet_orderedZPathCanonicalSet`: Borel measurability of
  `orderedZPathCanonicalSet`.
* `PaperLib.ProbabilityTheory.eval_zero_eq_canonicalLabel_of_mem_orderedZPathCanonicalSet`: every
  path in `orderedZPathCanonicalSet` satisfies `w 0 = canonicalLabel (unlabelConfig (w 0))`.
* `PaperLib.ProbabilityTheory.isLocallyFiniteOrderedSeq_of_mem_orderedZPathCanonicalSet`: every
  time slice of a path in `orderedZPathCanonicalSet` is locally finite.
* `PaperLib.ProbabilityTheory.const_canonicalLabel_mem_orderedZPathCanonicalSet`: constant paths
  at `canonicalLabel s` (`s ∈ twoSidedInfiniteConfig`) belong to `orderedZPathCanonicalSet`.
* `PaperLib.ProbabilityTheory.mem_orderedZPathCanonicalSet_of_densityBox`: paths with canonically
  labeled time-`0` configuration and compact-interval density-box confinement belong to
  `orderedZPathCanonicalSet`.
* `PaperLib.ProbabilityTheory.exists_measurable_pathLabelInverse`: Lusin–Souslin construction of
  a measurable path-level labeling map `l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath` satisfying
  `l_path w₀ 0 = canonicalLabel (w₀ 0)` everywhere and inverting time-wise unlabeling on
  `orderedZPathCanonicalSet`.
* `PaperLib.ProbabilityTheory.measurable_recombine_of_pts`: measurability of any finite-tuple
  point-configuration recombination map `(x, η) ↦ {x^i} ∪ η`.
* `PaperLib.ProbabilityTheory.exists_consistent_quenched_labeled_laws`: construction of consistent
  unlabeled and `m`-labeled probability path laws from a canonically initialized, density-confined
  law on `OrderedZPath` and its quenched initial-configuration disintegration kernel.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York (1995), Section 15.A (Lusin–Souslin theorem for injective Borel maps
  between standard Borel spaces).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021), Chapters 8 and 21
  (regular conditional disintegration and simple point configurations).
* H. Osada, *Tagged particle processes and their non-explosion criteria*, J. Math. Soc. Japan
  **62**(3) (2010), 867–894, Section 2 (partial unlabeling and recombination maps on ordered
  configurations).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Rational Time Grid and Borel Canonical Path Set -/

section CanonicalPathSet

private def ratNNReal (ab : ℕ × ℕ) : ℝ≥0 :=
  (ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1)

private lemma ratNNReal_zero : ratNNReal (0, 0) = 0 := by
  simp [ratNNReal]

private lemma exists_ratNNReal_le_and_dist_lt (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ab : ℕ × ℕ, ratNNReal ab ≤ t ∧ dist (ratNNReal ab) t < δ := by
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hδ
  let a : ℕ := Nat.floor ((t : ℝ) * ((b : ℝ) + 1))
  refine ⟨(a, b), ?_, ?_⟩
  · have hden : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    change ((a : ℝ) / ((b : ℝ) + 1)) ≤ (t : ℝ)
    rw [div_le_iff₀ hden]
    exact Nat.floor_le (mul_nonneg t.coe_nonneg hden.le)
  · have hden : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have ha_le : (a : ℝ) ≤ (t : ℝ) * ((b : ℝ) + 1) :=
      Nat.floor_le (mul_nonneg t.coe_nonneg hden.le)
    have ha_lt : (t : ℝ) * ((b : ℝ) + 1) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs_le : (a : ℝ) / ((b : ℝ) + 1) ≤ (t : ℝ) := (div_le_iff₀ hden).mpr ha_le
    have ht_lt : (t : ℝ) < (a : ℝ) / ((b : ℝ) + 1) + 1 / ((b : ℝ) + 1) := by
      rw [← add_div, lt_div_iff₀ hden]
      exact ha_lt
    have hsub : 0 ≤ (t : ℝ) - (a : ℝ) / ((b : ℝ) + 1) := sub_nonneg.mpr hs_le
    change |(a : ℝ) / ((b : ℝ) + 1) - (t : ℝ)| < δ
    rw [abs_sub_comm, abs_of_nonneg hsub]
    linarith

/-- The Borel set of continuous ordered paths `w : OrderedZPath` that start at a canonically
labeled two-sided infinite configuration and satisfy uniform rational coordinate escape bounds on
every compact interval `[0, T]`. -/
def orderedZPathCanonicalSet : Set OrderedZPath :=
  { w : OrderedZPath |
    IsLocallyFiniteOrderedSeq (w 0) ∧
    w 0 = canonicalLabel (unlabelConfig (w 0)) ∧
    ∀ T N : ℕ, ∃ k : ℕ,
      (∀ ab : ℕ × ℕ, ratNNReal ab ≤ (T : ℝ≥0) → (N : ℝ) ≤ (w (ratNNReal ab)).1 (k : ℤ)) ∧
      (∀ ab : ℕ × ℕ, ratNNReal ab ≤ (T : ℝ≥0) → (w (ratNNReal ab)).1 (-(k : ℤ)) ≤ -(N : ℝ)) }

/-- `orderedZPathCanonicalSet` is Borel measurable in `OrderedZPath`. -/
theorem measurableSet_orderedZPathCanonicalSet :
    MeasurableSet orderedZPathCanonicalSet := by
  have heq : orderedZPathCanonicalSet =
      ((fun w : OrderedZPath ↦ w 0) ⁻¹' { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s }) ∩
      ({ w : OrderedZPath | w 0 = canonicalLabel (unlabelConfig (w 0)) } ∩
        ⋂ T : ℕ, ⋂ N : ℕ, ⋃ k : ℕ,
          (⋂ ab : ℕ × ℕ, { w : OrderedZPath |
            ratNNReal ab ≤ (T : ℝ≥0) → (N : ℝ) ≤ (w (ratNNReal ab)).1 (k : ℤ) }) ∩
          (⋂ ab : ℕ × ℕ, { w : OrderedZPath |
            ratNNReal ab ≤ (T : ℝ≥0) → (w (ratNNReal ab)).1 (-(k : ℤ)) ≤ -(N : ℝ) })) := by
    ext w
    simp [orderedZPathCanonicalSet]
  rw [heq]
  have hev0 : Measurable (fun w : OrderedZPath ↦ w 0) := (continuous_eval_const 0).measurable
  have h1 : MeasurableSet ((fun w : OrderedZPath ↦ w 0) ⁻¹'
      { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s }) :=
    measurableSet_isLocallyFiniteOrderedSeq.preimage hev0
  have h2 : MeasurableSet { w : OrderedZPath | w 0 = canonicalLabel (unlabelConfig (w 0)) } :=
    measurableSet_eq_fun hev0 ((measurable_canonicalLabel.comp measurable_unlabelConfig).comp hev0)
  have hcoord : ∀ (t : ℝ≥0) (i : ℤ), Measurable (fun w : OrderedZPath ↦ (w t).1 i) := fun t i ↦
    ((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_eval_const (F := OrderedZPath) t))).measurable
  have h3 : MeasurableSet (⋂ T : ℕ, ⋂ N : ℕ, ⋃ k : ℕ,
      (⋂ ab : ℕ × ℕ, { w : OrderedZPath |
        ratNNReal ab ≤ (T : ℝ≥0) → (N : ℝ) ≤ (w (ratNNReal ab)).1 (k : ℤ) }) ∩
      (⋂ ab : ℕ × ℕ, { w : OrderedZPath |
        ratNNReal ab ≤ (T : ℝ≥0) → (w (ratNNReal ab)).1 (-(k : ℤ)) ≤ -(N : ℝ) })) := by
    refine MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun N ↦
      MeasurableSet.iUnion fun k ↦ (MeasurableSet.iInter fun ab ↦ ?_).inter
        (MeasurableSet.iInter fun ab ↦ ?_)
    · by_cases hle : ratNNReal ab ≤ (T : ℝ≥0)
      · simpa [hle] using measurableSet_le measurable_const (hcoord (ratNNReal ab) (k : ℤ))
      · simp [hle]
    · by_cases hle : ratNNReal ab ≤ (T : ℝ≥0)
      · simpa [hle] using
          measurableSet_le (hcoord (ratNNReal ab) (-(k : ℤ))) measurable_const
      · simp [hle]
  exact h1.inter (h2.inter h3)

/-- Every path `w ∈ orderedZPathCanonicalSet` satisfies
`w 0 = canonicalLabel (unlabelConfig (w 0))`. -/
theorem eval_zero_eq_canonicalLabel_of_mem_orderedZPathCanonicalSet {w : OrderedZPath}
    (hw : w ∈ orderedZPathCanonicalSet) :
    w 0 = canonicalLabel (unlabelConfig (w 0)) :=
  hw.2.1

/-- Every time slice `w t` (`t : ℝ≥0`) of a path `w ∈ orderedZPathCanonicalSet` is locally finite.
-/
theorem isLocallyFiniteOrderedSeq_of_mem_orderedZPathCanonicalSet {w : OrderedZPath}
    (hw : w ∈ orderedZPathCanonicalSet) (t : ℝ≥0) :
    IsLocallyFiniteOrderedSeq (w t) := by
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
  have htT : t ≤ (T : ℝ≥0) := by exact_mod_cast hT
  rw [isLocallyFiniteOrderedSeq_iff, tendsto_atTop_atTop, tendsto_atBot_atBot]
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge b
    obtain ⟨k, hk_hi, _⟩ := hw.2.2 T N
    have hge : (N : ℝ) ≤ (w t).1 (k : ℤ) := by
      by_contra hlt
      have hpos : 0 < (N : ℝ) - (w t).1 (k : ℤ) := sub_pos.mpr (lt_of_not_ge hlt)
      have hcont : Continuous (fun s : ℝ≥0 ↦ (w s).1 (k : ℤ)) :=
        (continuous_apply (k : ℤ)).comp (continuous_subtype_val.comp w.continuous)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont t _ hpos
      obtain ⟨ab, hab_le, hab_dist⟩ := exists_ratNNReal_le_and_dist_lt t hδ_pos
      have hd := hδ (ratNNReal ab) hab_dist
      rw [Real.dist_eq] at hd
      have hle_ab := hk_hi ab (hab_le.trans htT)
      linarith [(abs_lt.mp hd).2]
    exact ⟨(k : ℤ), fun i hi ↦ hN.trans (hge.trans ((w t).2.monotone hi))⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (-b)
    obtain ⟨k, _, hk_lo⟩ := hw.2.2 T N
    have hle : (w t).1 (-(k : ℤ)) ≤ -(N : ℝ) := by
      by_contra hlt
      have hpos : 0 < (w t).1 (-(k : ℤ)) - -(N : ℝ) := sub_pos.mpr (lt_of_not_ge hlt)
      have hcont : Continuous (fun s : ℝ≥0 ↦ (w s).1 (-(k : ℤ))) :=
        (continuous_apply (-(k : ℤ))).comp (continuous_subtype_val.comp w.continuous)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont t _ hpos
      obtain ⟨ab, hab_le, hab_dist⟩ := exists_ratNNReal_le_and_dist_lt t hδ_pos
      have hd := hδ (ratNNReal ab) hab_dist
      rw [Real.dist_eq] at hd
      have hle_ab := hk_lo ab (hab_le.trans htT)
      linarith [(abs_lt.mp hd).1]
    exact ⟨-(k : ℤ), fun i hi ↦ (((w t).2.monotone hi).trans hle).trans (by linarith)⟩

/-- Every constant path `t ↦ canonicalLabel s` for `s ∈ twoSidedInfiniteConfig` belongs to
`orderedZPathCanonicalSet`. -/
theorem const_canonicalLabel_mem_orderedZPathCanonicalSet {s : PointConfig ℝ}
    (hs : s ∈ twoSidedInfiniteConfig) :
    (⟨fun _ ↦ canonicalLabel s, continuous_const⟩ : OrderedZPath) ∈ orderedZPathCanonicalSet := by
  have hlf : IsLocallyFiniteOrderedSeq (canonicalLabel s) :=
    isLocallyFiniteOrderedSeq_canonicalLabel s
  refine ⟨hlf, ?_, fun _ N ↦ ?_⟩
  · simp [unlabelConfig_canonicalLabel hs]
  · rw [isLocallyFiniteOrderedSeq_iff] at hlf
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlf.1 (N : ℝ))
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hlf.2 (-(N : ℝ)))
    obtain ⟨k₁, hk₁⟩ := exists_nat_ge M₁
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge (-M₂)
    refine ⟨max k₁ k₂, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · exact hM₁ (max k₁ k₂ : ℕ) (by omega)
    · exact hM₂ (-(max k₁ k₂ : ℕ)) (by omega)

/-- Any continuous path `w : OrderedZPath` starting at a canonically labeled two-sided infinite
configuration and confined to ergodic density boxes on every compact interval `[0, T]` belongs to
`orderedZPathCanonicalSet`. -/
theorem mem_orderedZPathCanonicalSet_of_densityBox {w : OrderedZPath}
    (h0_lf : IsLocallyFiniteOrderedSeq (w 0))
    (h0_can : w 0 = canonicalLabel (unlabelConfig (w 0)))
    (hbox : ∀ T : ℕ, ∃ n : ℕ, 1 ≤ n ∧
      ∀ t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
        unlabelConfig (w t) ∈ configDensityBox n ∧ IsLocallyFiniteOrderedSeq (w t)) :
    w ∈ orderedZPathCanonicalSet := by
  refine ⟨h0_lf, h0_can, fun T N ↦ ?_⟩
  obtain ⟨n, _hn1, hn⟩ := hbox T
  have hcont0 : Continuous (fun t : ℝ≥0 ↦ |(w t).1 0|) :=
    continuous_abs.comp ((continuous_apply (0 : ℤ)).comp (continuous_subtype_val.comp w.continuous))
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ≥0), le_rfl, NNReal.coe_nonneg _⟩ hcont0.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_ge |(w t₀).1 0|
  let R : ℕ := max (max N M) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRN : N ≤ R := (le_max_left N M).trans (le_max_left _ 1)
  have hRM : M ≤ R := (le_max_right N M).trans (le_max_left _ 1)
  refine ⟨n * R + 1, fun ab hab ↦ ?_, fun ab hab ↦ ?_⟩
  · let t := ratNNReal ab
    have ht_mem : t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0) := ⟨NNReal.coe_nonneg _, hab⟩
    obtain ⟨ht_box, ht_lf⟩ := hn t ht_mem
    have h0_le_R : |(w t).1 0| ≤ (R : ℝ) :=
      ((ht₀_max ht_mem).trans hM).trans (Nat.cast_le.mpr hRM)
    have hcard_le : (((unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) ≤
        (n : ℝ) * (R : ℝ) := by
      have hdiv := ht_box.2.1 R hR1
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      exact (div_le_iff₀ hRpos).mp hdiv
    have hcard_nat : ((unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard ≤ n * R := by
      exact_mod_cast hcard_le
    by_contra hlt
    have hk_lt_R : (w t).1 ((n * R + 1 : ℕ) : ℤ) < (R : ℝ) :=
      (lt_of_not_ge hlt).trans_le (Nat.cast_le.mpr hRN)
    let f : Fin (n * R + 2) → ℝ := fun j ↦ (w t).1 (j.1 : ℤ)
    have hf_inj : Function.Injective f := fun a b hfab ↦
      Fin.ext (by exact_mod_cast (w t).2.injective hfab)
    have hf_sub : Set.range f ⊆ (unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ) := by
      rintro _ ⟨j, rfl⟩
      rw [pts_unlabelConfig_of_isLocallyFinite ht_lf]
      refine ⟨⟨(j.1 : ℤ), rfl⟩, ?_, ?_⟩
      · exact (neg_le_of_abs_le h0_le_R).trans ((w t).2.monotone (Int.natCast_nonneg j.1))
      · have hjle : (j.1 : ℤ) ≤ ((n * R + 1 : ℕ) : ℤ) := by omega
        exact ((w t).2.monotone hjle).trans hk_lt_R.le
    have hfin : ((unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ)).Finite :=
      (unlabelConfig (w t)).finite_inter (Metric.isBounded_Icc (-(R : ℝ)) (R : ℝ))
    have hncard_f : (Set.range f).ncard = n * R + 2 := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle_two := Set.ncard_le_ncard hf_sub hfin
    omega
  · let t := ratNNReal ab
    have ht_mem : t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0) := ⟨NNReal.coe_nonneg _, hab⟩
    obtain ⟨ht_box, ht_lf⟩ := hn t ht_mem
    have h0_le_R : |(w t).1 0| ≤ (R : ℝ) :=
      ((ht₀_max ht_mem).trans hM).trans (Nat.cast_le.mpr hRM)
    have hcard_le : (((unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) ≤
        (n : ℝ) * (R : ℝ) := by
      have hdiv := ht_box.2.1 R hR1
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      exact (div_le_iff₀ hRpos).mp hdiv
    have hcard_nat : ((unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard ≤ n * R := by
      exact_mod_cast hcard_le
    by_contra hlt
    have hk_gt_negR : -(R : ℝ) < (w t).1 (-((n * R + 1 : ℕ) : ℤ)) :=
      (neg_le_neg (Nat.cast_le.mpr hRN)).trans_lt (lt_of_not_ge hlt)
    let f : Fin (n * R + 2) → ℝ := fun j ↦ (w t).1 (-(j.1 : ℤ))
    have hf_inj : Function.Injective f := fun a b hfab ↦
      Fin.ext (by have := (w t).2.injective hfab; omega)
    have hf_sub : Set.range f ⊆ (unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ) := by
      rintro _ ⟨j, rfl⟩
      rw [pts_unlabelConfig_of_isLocallyFinite ht_lf]
      refine ⟨⟨-(j.1 : ℤ), rfl⟩, ?_, ?_⟩
      · have hjge : -((n * R + 1 : ℕ) : ℤ) ≤ -(j.1 : ℤ) := by omega
        exact hk_gt_negR.le.trans ((w t).2.monotone hjge)
      · exact ((w t).2.monotone (by omega)).trans (le_of_abs_le h0_le_R)
    have hfin : ((unlabelConfig (w t)).pts ∩ Icc (-(R : ℝ)) (R : ℝ)).Finite :=
      (unlabelConfig (w t)).finite_inter (Metric.isBounded_Icc (-(R : ℝ)) (R : ℝ))
    have hncard_f : (Set.range f).ncard = n * R + 2 := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle_two := Set.ncard_le_ncard hf_sub hfin
    omega

end CanonicalPathSet

/-! ### 2. Path-Level Lusin–Souslin Labeling Inverse -/

section LusinSouslinInverse

private lemma exists_shift_of_range_eq {s₁ s₂ : OrderedZSeq}
    (hrange : Set.range s₁.1 = Set.range s₂.1) :
    ∃ k : ℤ, ∀ i : ℤ, s₂.1 i = s₁.1 (i + k) := by
  have h0 : s₂.1 0 ∈ Set.range s₁.1 := hrange ▸ ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := h0
  have hstep_pos : ∀ i : ℤ, s₂.1 i = s₁.1 (i + k) → s₂.1 (i + 1) = s₁.1 (i + 1 + k) := by
    intro i hi
    have hmem1 : s₁.1 (i + 1 + k) ∈ Set.range s₂.1 := hrange ▸ ⟨i + 1 + k, rfl⟩
    obtain ⟨m, hm⟩ := hmem1
    have hlt1 : s₂.1 i < s₂.1 m := by
      rw [hi, hm]
      exact s₁.2 (by omega)
    have hm_ge : i + 1 ≤ m := by
      have := s₂.2.lt_iff_lt.mp hlt1
      omega
    have hle1 : s₂.1 (i + 1) ≤ s₁.1 (i + 1 + k) := hm ▸ s₂.2.monotone hm_ge
    have hmem2 : s₂.1 (i + 1) ∈ Set.range s₁.1 := hrange ▸ ⟨i + 1, rfl⟩
    obtain ⟨j, hj⟩ := hmem2
    have hlt2 : s₁.1 (i + k) < s₁.1 j := by
      rw [← hi, hj]
      exact s₂.2 (by omega)
    have hj_ge : i + 1 + k ≤ j := by
      have := s₁.2.lt_iff_lt.mp hlt2
      omega
    have hle2 : s₁.1 (i + 1 + k) ≤ s₂.1 (i + 1) := hj ▸ s₁.2.monotone hj_ge
    exact le_antisymm hle1 hle2
  have hstep_neg : ∀ i : ℤ, s₂.1 i = s₁.1 (i + k) → s₂.1 (i - 1) = s₁.1 (i - 1 + k) := by
    intro i hi
    have hmem1 : s₁.1 (i - 1 + k) ∈ Set.range s₂.1 := hrange ▸ ⟨i - 1 + k, rfl⟩
    obtain ⟨m, hm⟩ := hmem1
    have hlt1 : s₂.1 m < s₂.1 i := by
      rw [hi, hm]
      exact s₁.2 (by omega)
    have hm_le : m ≤ i - 1 := by
      have := s₂.2.lt_iff_lt.mp hlt1
      omega
    have hle1 : s₁.1 (i - 1 + k) ≤ s₂.1 (i - 1) := hm ▸ s₂.2.monotone hm_le
    have hmem2 : s₂.1 (i - 1) ∈ Set.range s₁.1 := hrange ▸ ⟨i - 1, rfl⟩
    obtain ⟨j, hj⟩ := hmem2
    have hlt2 : s₁.1 j < s₁.1 (i + k) := by
      rw [← hi, hj]
      exact s₂.2 (by omega)
    have hj_le : j ≤ i - 1 + k := by
      have := s₁.2.lt_iff_lt.mp hlt2
      omega
    have hle2 : s₂.1 (i - 1) ≤ s₁.1 (i - 1 + k) := hj ▸ s₁.2.monotone hj_le
    exact le_antisymm hle2 hle1
  refine ⟨k, fun i ↦ ?_⟩
  refine Int.induction_on i (by simpa using hk.symm)
    (fun n ih ↦ by simpa [add_assoc] using hstep_pos n ih)
    (fun n ih ↦ by simpa [sub_eq_add_neg, add_assoc] using hstep_neg (-n) ih)

private def ratCanonicalProj (w : orderedZPathCanonicalSet) (ab : ℕ × ℕ) : OrderedZSeq :=
  canonicalLabel (unlabelConfig (w.1 (ratNNReal ab)))

private lemma measurable_ratCanonicalProj : Measurable ratCanonicalProj :=
  Measurable.of_eval fun ab ↦
    measurable_canonicalLabel.comp
      (measurable_unlabelConfig.comp
        ((continuous_eval_const (ratNNReal ab)).measurable.comp measurable_subtype_coe))

private lemma injective_ratCanonicalProj : Function.Injective ratCanonicalProj := by
  intro w₁ w₂ hEq
  apply Subtype.ext
  have hunlab : ∀ ab : ℕ × ℕ,
      unlabelConfig (w₁.1 (ratNNReal ab)) = unlabelConfig (w₂.1 (ratNNReal ab)) := fun ab ↦ by
    have hq : canonicalLabel (unlabelConfig (w₁.1 (ratNNReal ab))) =
        canonicalLabel (unlabelConfig (w₂.1 (ratNNReal ab))) := congrFun hEq ab
    have h1 := unlabelConfig_mem_twoSidedInfiniteConfig
      (isLocallyFiniteOrderedSeq_of_mem_orderedZPathCanonicalSet w₁.2 (ratNNReal ab))
    have h2 := unlabelConfig_mem_twoSidedInfiniteConfig
      (isLocallyFiniteOrderedSeq_of_mem_orderedZPathCanonicalSet w₂.2 (ratNNReal ab))
    have := congrArg unlabelConfig hq
    rwa [unlabelConfig_canonicalLabel h1, unlabelConfig_canonicalLabel h2] at this
  have hrange : ∀ ab : ℕ × ℕ,
      Set.range (w₁.1 (ratNNReal ab)).1 = Set.range (w₂.1 (ratNNReal ab)).1 := fun ab ↦ by
    have hlf1 := isLocallyFiniteOrderedSeq_of_mem_orderedZPathCanonicalSet w₁.2 (ratNNReal ab)
    have hlf2 := isLocallyFiniteOrderedSeq_of_mem_orderedZPathCanonicalSet w₂.2 (ratNNReal ab)
    have := congrArg PointConfig.pts (hunlab ab)
    rwa [pts_unlabelConfig_of_isLocallyFinite hlf1,
      pts_unlabelConfig_of_isLocallyFinite hlf2] at this
  let S : Set ℝ≥0 := { t : ℝ≥0 | w₁.1 t = w₂.1 t }
  have h0S : (0 : ℝ≥0) ∈ S := by
    change w₁.1 0 = w₂.1 0
    rw [w₁.2.2.1, w₂.2.2.1]
    have h0 := hunlab (0, 0)
    rw [ratNNReal_zero] at h0
    rw [h0]
  have hS_closed : IsClosed S := isClosed_eq w₁.1.continuous w₂.1.continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have hgap1 : 0 < (w₁.1 t₀).1 0 - (w₁.1 t₀).1 (-1) := sub_pos.mpr ((w₁.1 t₀).2 (by omega))
    have hgap2 : 0 < (w₁.1 t₀).1 1 - (w₁.1 t₀).1 0 := sub_pos.mpr ((w₁.1 t₀).2 (by omega))
    let ε : ℝ := min ((w₁.1 t₀).1 0 - (w₁.1 t₀).1 (-1)) ((w₁.1 t₀).1 1 - (w₁.1 t₀).1 0) / 3
    have hε_pos : 0 < ε := by positivity
    have hε1 : 3 * ε ≤ (w₁.1 t₀).1 0 - (w₁.1 t₀).1 (-1) := by
      dsimp only [ε]; linarith [min_le_left ((w₁.1 t₀).1 0 - (w₁.1 t₀).1 (-1))
        ((w₁.1 t₀).1 1 - (w₁.1 t₀).1 0)]
    have hε2 : 3 * ε ≤ (w₁.1 t₀).1 1 - (w₁.1 t₀).1 0 := by
      dsimp only [ε]; linarith [min_le_right ((w₁.1 t₀).1 0 - (w₁.1 t₀).1 (-1))
        ((w₁.1 t₀).1 1 - (w₁.1 t₀).1 0)]
    let U : Set ℝ≥0 :=
      { t | |(w₁.1 t).1 (-1) - (w₁.1 t₀).1 (-1)| < ε } ∩
      ({ t | |(w₁.1 t).1 0 - (w₁.1 t₀).1 0| < ε } ∩
       ({ t | |(w₁.1 t).1 1 - (w₁.1 t₀).1 1| < ε } ∩
        { t | |(w₂.1 t).1 0 - (w₁.1 t₀).1 0| < ε }))
    have hcoord_cont : ∀ (w : OrderedZPath) (i : ℤ), Continuous (fun t : ℝ≥0 ↦ (w t).1 i) :=
      fun w i ↦ (continuous_apply i).comp (continuous_subtype_val.comp w.continuous)
    have hU_open : IsOpen U :=
      (isOpen_lt ((hcoord_cont w₁.1 (-1)).sub continuous_const).abs continuous_const).inter
        ((isOpen_lt ((hcoord_cont w₁.1 0).sub continuous_const).abs continuous_const).inter
          ((isOpen_lt ((hcoord_cont w₁.1 1).sub continuous_const).abs continuous_const).inter
            (isOpen_lt ((hcoord_cont w₂.1 0).sub continuous_const).abs continuous_const)))
    have ht₀U : t₀ ∈ U := by
      have heq0 : w₁.1 t₀ = w₂.1 t₀ := ht₀
      simp [U, heq0, hε_pos]
    have hU_sub : U ⊆ S := by
      have hrat_sub : U ∩ Set.range ratNNReal ⊆ S := by
        rintro t ⟨htU, ab, rfl⟩
        obtain ⟨k, hk⟩ := exists_shift_of_range_eq (hrange ab)
        have h1m : |(w₁.1 (ratNNReal ab)).1 (-1) - (w₁.1 t₀).1 (-1)| < ε := htU.1
        have h1p : |(w₁.1 (ratNNReal ab)).1 1 - (w₁.1 t₀).1 1| < ε := htU.2.2.1
        have h20 : |(w₂.1 (ratNNReal ab)).1 0 - (w₁.1 t₀).1 0| < ε := htU.2.2.2
        have hk0 : k = 0 := by
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hk_le : k ≤ -1 := by omega
            have hle : (w₂.1 (ratNNReal ab)).1 0 ≤ (w₁.1 (ratNNReal ab)).1 (-1) := by
              rw [hk 0, zero_add]
              exact (w₁.1 (ratNNReal ab)).2.monotone hk_le
            linarith [(abs_lt.mp h1m).2, (abs_lt.mp h20).1]
          · have hk_ge : 1 ≤ k := by omega
            have hge : (w₁.1 (ratNNReal ab)).1 1 ≤ (w₂.1 (ratNNReal ab)).1 0 := by
              rw [hk 0, zero_add]
              exact (w₁.1 (ratNNReal ab)).2.monotone hk_ge
            linarith [(abs_lt.mp h1p).1, (abs_lt.mp h20).2]
        subst hk0
        exact OrderedZSeq.ext fun i ↦ by simpa using (hk i).symm
      have hU_clos : U ⊆ closure (U ∩ Set.range ratNNReal) := fun t htU ↦ by
        rw [Metric.mem_closure_iff]
        intro r hr
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t htU
        obtain ⟨ab, _, hdist⟩ := exists_ratNNReal_le_and_dist_lt t (lt_min hr hδ_pos)
        refine ⟨ratNNReal ab, ⟨hball ?_, ab, rfl⟩, ?_⟩
        · exact lt_of_lt_of_le hdist (min_le_right r δ)
        · rw [dist_comm]
          exact lt_of_lt_of_le hdist (min_le_left r δ)
      exact hU_clos.trans (hS_closed.closure_subset_iff.mpr hrat_sub)
    exact Filter.mem_of_superset (hU_open.mem_nhds ht₀U) hU_sub
  have hSuniv : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left
    (Set.Nonempty.ne_empty ⟨0, h0S⟩)
  ext t i
  have ht : w₁.1 t = w₂.1 t := by
    have : t ∈ S := hSuniv ▸ Set.mem_univ t
    exact this
  exact congrArg (fun s : OrderedZSeq ↦ s.1 i) ht

private def constOrderedZPath (s : OrderedZSeq) : OrderedZPath :=
  ⟨fun _ ↦ s, continuous_const⟩

private lemma continuous_constOrderedZPath : Continuous constOrderedZPath :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

/-- **Lusin–Souslin path-level labeling inverse**: there exists a Borel-measurable map
`l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath` satisfying `l_path w₀ 0 = canonicalLabel (w₀ 0)`
for every path `w₀` and inverting time-wise unlabeling (`l_path (t ↦ unlabelConfig (w t)) = w`) on
`orderedZPathCanonicalSet`. -/
theorem exists_measurable_pathLabelInverse :
    ∃ l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath,
      Measurable l_path ∧
      (∀ w₀ : ℝ≥0 → PointConfig ℝ, l_path w₀ 0 = canonicalLabel (w₀ 0)) ∧
      (∀ w ∈ orderedZPathCanonicalSet, l_path (fun t ↦ unlabelConfig (w t)) = w) := by
  classical
  have : StandardBorelSpace orderedZPathCanonicalSet :=
    measurableSet_orderedZPathCanonicalSet.standardBorel
  have hemb : MeasurableEmbedding ratCanonicalProj :=
    measurable_ratCanonicalProj.measurableEmbedding injective_ratCanonicalProj
  let Ψ : (ℕ × ℕ → OrderedZSeq) → OrderedZPath := fun y ↦
    if hy : ∃ w, ratCanonicalProj w = y then (Classical.choose hy).1
    else constOrderedZPath (y (0, 0))
  have hΨ_meas : Measurable Ψ := by
    intro A hA
    have hpre : Ψ ⁻¹' A =
        (ratCanonicalProj '' { w : orderedZPathCanonicalSet | w.1 ∈ A }) ∪
        ((Set.range ratCanonicalProj)ᶜ ∩
          (fun y : ℕ × ℕ → OrderedZSeq ↦ constOrderedZPath (y (0, 0))) ⁻¹' A) := by
      ext y
      simp only [mem_preimage, mem_union, mem_image, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      by_cases hy : ∃ w, ratCanonicalProj w = y
      · have hyr : y ∈ Set.range ratCanonicalProj := hy
        simp only [hyr, not_true_eq_false, false_and, or_false]
        dsimp only [Ψ]
        simp only [hy, dite_true]
        constructor
        · intro hmem
          exact ⟨Classical.choose hy, hmem, Classical.choose_spec hy⟩
        · rintro ⟨w, hwA, hwy⟩
          have hchoose : Classical.choose hy = w :=
            injective_ratCanonicalProj ((Classical.choose_spec hy).trans hwy.symm)
          rwa [hchoose]
      · have hyr : y ∉ Set.range ratCanonicalProj := hy
        simp only [hyr, not_false_eq_true, true_and]
        dsimp only [Ψ]
        simp only [hy, dite_false]
        constructor
        · intro hmem; exact Or.inr hmem
        · rintro (⟨w, _, rfl⟩ | hmem)
          · exact False.elim (hy ⟨w, rfl⟩)
          · exact hmem
    rw [hpre]
    have h1 : MeasurableSet (ratCanonicalProj '' { w : orderedZPathCanonicalSet | w.1 ∈ A }) :=
      hemb.measurableSet_image.mpr (measurable_subtype_coe hA)
    have h2 : MeasurableSet ((Set.range ratCanonicalProj)ᶜ ∩
        (fun y : ℕ × ℕ → OrderedZSeq ↦ constOrderedZPath (y (0, 0))) ⁻¹' A) :=
      hemb.measurableSet_range.compl.inter
        ((continuous_constOrderedZPath.measurable.comp (measurable_pi_apply (0, 0))) hA)
    exact h1.union h2
  let l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath := fun w₀ ↦
    Ψ (fun ab : ℕ × ℕ ↦ canonicalLabel (w₀ (ratNNReal ab)))
  have hl_meas : Measurable l_path :=
    hΨ_meas.comp (Measurable.of_eval fun ab ↦
      measurable_canonicalLabel.comp (measurable_pi_apply (ratNNReal ab)))
  refine ⟨l_path, hl_meas, fun w₀ ↦ ?_, fun w hw ↦ ?_⟩
  · dsimp only [l_path, Ψ]
    split_ifs with hy
    · have hspec := congrFun (Classical.choose_spec hy) (0, 0)
      dsimp only [ratCanonicalProj] at hspec
      rw [ratNNReal_zero] at hspec
      rw [(Classical.choose hy).2.2.1, hspec]
    · simp [constOrderedZPath, ratNNReal_zero]
  · dsimp only [l_path, Ψ]
    change (if hy : ∃ w' : orderedZPathCanonicalSet,
        ratCanonicalProj w' = ratCanonicalProj ⟨w, hw⟩ then (Classical.choose hy).1
      else constOrderedZPath (ratCanonicalProj ⟨w, hw⟩ (0, 0))) = w
    have hy : ∃ w' : orderedZPathCanonicalSet,
        ratCanonicalProj w' = ratCanonicalProj ⟨w, hw⟩ := ⟨⟨w, hw⟩, rfl⟩
    simp only [hy, dite_true]
    have heq : Classical.choose hy = ⟨w, hw⟩ :=
      injective_ratCanonicalProj (Classical.choose_spec hy)
    exact congrArg Subtype.val heq

end LusinSouslinInverse

/-! ### 3. Measurability of Finite-Tuple Recombination and Consistent Path Laws -/

section ConsistentPathLaws

private lemma measurableSet_mem_pts_real :
    MeasurableSet { p : ℝ × PointConfig ℝ | p.1 ∈ p.2.pts } := by
  let I (n : ℕ) (k : ℤ) : Set ℝ :=
    Ioo (((k : ℝ) - 1) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))
  have heq : { p : ℝ × PointConfig ℝ | p.1 ∈ p.2.pts } =
      ⋂ n : ℕ, ⋃ k : ℤ,
        { p : ℝ × PointConfig ℝ | p.1 ∈ I n k } ∩
        { p : ℝ × PointConfig ℝ | 1 ≤ (p.2.pts ∩ I n k).ncard } := by
    ext ⟨x, ω⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx n
      let k : ℤ := Int.floor (x * ((n : ℝ) + 1))
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hk1 : (k : ℝ) ≤ x * ((n : ℝ) + 1) := Int.floor_le _
      have hk2 : x * ((n : ℝ) + 1) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hxI : x ∈ I n k := ⟨(div_lt_iff₀ hden).mpr (by linarith), (lt_div_iff₀ hden).mpr hk2⟩
      refine ⟨k, hxI, ?_⟩
      have hfin : (ω.pts ∩ I n k).Finite := ω.finite_inter (Metric.isBounded_Ioo _ _)
      have hne : (ω.pts ∩ I n k).Nonempty := ⟨x, hx, hxI⟩
      exact Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hne.ne_empty ((Set.ncard_eq_zero hfin).mp h0))
    · intro hall
      have hex : ∀ n : ℕ, ∃ y ∈ ω.pts, |y - x| < 2 / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨k, hxI, hcard⟩ := hall n
        have hne : (ω.pts ∩ I n k).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hcard
        obtain ⟨y, hyω, hyI⟩ := hne
        refine ⟨y, hyω, ?_⟩
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hx1 := (div_lt_iff₀ hden).mp hxI.1
        have hx2 := (lt_div_iff₀ hden).mp hxI.2
        have hy1 := (div_lt_iff₀ hden).mp hyI.1
        have hy2 := (lt_div_iff₀ hden).mp hyI.2
        rw [abs_lt]
        constructor
        · rw [← neg_div, div_lt_iff₀ hden]; linarith
        · rw [lt_div_iff₀ hden]; linarith
      choose y hyω hydist using hex
      have hy_mem : ∀ n : ℕ, y n ∈ ω.pts ∩ Metric.closedBall x 2 := fun n ↦ by
        refine ⟨hyω n, Metric.mem_closedBall.mpr ?_⟩
        rw [Real.dist_eq]
        have hle : 2 / ((n : ℝ) + 1) ≤ 2 :=
          div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact (hydist n).le.trans hle
      have hlim : Tendsto y atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have hle : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by
          gcongr
        have hNden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hN' : 1 < (ε / 2) * ((N : ℝ) + 1) := (div_lt_iff₀ hNden).mp hN
        have hlt : 2 / ((N : ℝ) + 1) < ε := (div_lt_iff₀ hNden).mpr (by linarith)
        exact (hydist n).trans (hle.trans_lt hlt)
      have hfin : (ω.pts ∩ Metric.closedBall x 2).Finite :=
        ω.finite_inter Metric.isBounded_closedBall
      exact (hfin.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hy_mem)).1
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
  refine (measurableSet_Ioo.preimage measurable_fst).inter ?_
  exact (measurableSet_le measurable_const
    (measurable_ncard_inter_of_isBounded (Metric.isBounded_Ioo _ _) measurableSet_Ioo)).preimage
    measurable_snd

private lemma measurable_insertPt_real :
    Measurable fun p : ℝ × PointConfig ℝ ↦ p.2.insertPt p.1 := by
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let S : Set (ℝ × PointConfig ℝ) :=
    (Prod.fst ⁻¹' Λ) ∩ { p : ℝ × PointConfig ℝ | p.1 ∈ p.2.pts }ᶜ
  have hS : MeasurableSet S := (hΛm.preimage measurable_fst).inter measurableSet_mem_pts_real.compl
  have heq : (fun p : ℝ × PointConfig ℝ ↦ ((p.2.insertPt p.1).pts ∩ Λ).ncard) =
      fun p ↦ (p.2.pts ∩ Λ).ncard + S.indicator (1 : ℝ × PointConfig ℝ → ℕ) p := by
    ext ⟨x, ω⟩
    by_cases h : x ∈ Λ ∧ x ∉ ω.pts
    · have hmem : (x, ω) ∈ S := ⟨h.1, h.2⟩
      have hset : (ω.insertPt x).pts ∩ Λ = insert x (ω.pts ∩ Λ) := by
        ext y; simp; by_cases hy : y = x <;> simp [hy, h.1]
      rw [hset, Set.ncard_insert_of_notMem (fun hx : x ∈ ω.pts ∩ Λ ↦ h.2 hx.1) (ω.finite_inter hΛb),
        Set.indicator_of_mem hmem, Pi.one_apply]
    · have hnot : (x, ω) ∉ S := h
      have hset : (ω.insertPt x).pts ∩ Λ = ω.pts ∩ Λ := by
        ext y
        simp only [PointConfig.pts_insertPt, mem_inter_iff, mem_insert_iff]
        constructor
        · rintro ⟨rfl | hy, hyΛ⟩
          · exact ⟨by_contra fun hx ↦ h ⟨hyΛ, hx⟩, hyΛ⟩
          · exact ⟨hy, hyΛ⟩
        · rintro ⟨hy, hyΛ⟩; exact ⟨Or.inr hy, hyΛ⟩
      rw [hset, Set.indicator_of_notMem hnot, add_zero]
  rw [heq]
  exact ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp measurable_snd).add
    (measurable_const.indicator hS)

private lemma measurable_insertSet_fin (k : ℕ) :
    Measurable fun p : (Fin k → ℝ) × PointConfig ℝ ↦
      (⟨Set.range p.1 ∪ p.2.pts,
        (IsLocallyFiniteSet.of_finite (Set.finite_range p.1)).union p.2.isLocallyFinite⟩ :
        PointConfig ℝ) := by
  induction k with
  | zero =>
    convert (measurable_snd : Measurable (Prod.snd : (Fin 0 → ℝ) × PointConfig ℝ → _)) using 1
    ext ⟨u, ω⟩ y
    simp [Set.range_eq_empty]
  | succ k ih =>
    let step : (Fin (k + 1) → ℝ) × PointConfig ℝ → ℝ × PointConfig ℝ :=
      fun p ↦ (p.1 (Fin.last k),
        ⟨Set.range (Fin.init p.1) ∪ p.2.pts,
          (IsLocallyFiniteSet.of_finite (Set.finite_range (Fin.init p.1))).union
            p.2.isLocallyFinite⟩)
    have hinit : Measurable fun p : (Fin (k + 1) → ℝ) × PointConfig ℝ ↦ Fin.init p.1 :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst
    have hstep : Measurable step :=
      ((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk
        (ih.comp (hinit.prodMk measurable_snd))
    convert measurable_insertPt_real.comp hstep using 1
    ext ⟨u, ω⟩ y
    have hrange : Set.range u = insert (u (Fin.last k)) (Set.range (Fin.init u)) := by
      conv_lhs => rw [← Fin.snoc_init_self u]
      exact Fin.range_snoc _ _
    simp only [Function.comp_apply, step, PointConfig.pts_insertPt, hrange, mem_union,
      mem_insert_iff]
    tauto

/-- Any finite-tuple recombination map `(x, η) ↦ {x^i : i ∈ InnerIdx m} ∪ η` is Borel measurable
on `EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ`. -/
theorem measurable_recombine_of_pts {m : ℕ}
    {recombine : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ → PointConfig ℝ}
    (hpts : ∀ p, (recombine p).pts = Set.range p.1 ∪ p.2.pts) :
    Measurable recombine := by
  let e : InnerIdx m ≃ Fin (Fintype.card (InnerIdx m)) := Fintype.equivFin (InnerIdx m)
  let toFin : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
      (Fin (Fintype.card (InnerIdx m)) → ℝ) × PointConfig ℝ :=
    fun p ↦ (fun j ↦ p.1 (e.symm j), p.2)
  have htoFin : Measurable toFin :=
    (Measurable.of_eval fun j ↦
      (EuclideanSpace.proj (e.symm j)).continuous.measurable.comp measurable_fst).prodMk
      measurable_snd
  convert (measurable_insertSet_fin (Fintype.card (InnerIdx m))).comp htoFin using 1
  ext ⟨x, ω⟩ y
  rw [hpts (x, ω)]
  simp only [Function.comp_apply, toFin, mem_union, mem_range]
  refine or_congr_left ⟨fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩⟩

/-- **Consistent quenched infinite, `m`-labeled, and unlabeled path laws**: given a probability
measure `P` on `OrderedZPath` whose time-`0` marginal is `μ.map canonicalLabel` for a probability
measure `μ` concentrated on `twoSidedInfiniteConfig`, whose sample paths satisfy compact-interval
density-box confinement, and a regular conditional initial-configuration disintegration kernel `K`,
there exist probability families `P_labeled`, `P_unlabeled`, and a measurable labeling path map
`l_path` satisfying all recombination, partial-unlabeling, and quenched consistency identities. -/
theorem exists_consistent_quenched_labeled_laws
    {μ : Measure (PointConfig ℝ)} [IsProbabilityMeasure μ]
    {P : Measure OrderedZPath}
    (hμ_two : μ twoSidedInfiniteConfig = 1)
    (hP0 : P.map (fun w ↦ w 0) = μ.map canonicalLabel)
    (hP_box : ∀ T : ℕ, ∀ᵐ w ∂P, ∃ n : ℕ, 1 ≤ n ∧
      ∀ t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
        unlabelConfig (w t) ∈ configDensityBox n ∧ IsLocallyFiniteOrderedSeq (w t))
    {K : OrderedZSeq → Measure OrderedZPath}
    (hK_meas : Measurable K)
    (hK_prob : ∀ x, IsProbabilityMeasure (K x))
    (hK_dis : ∀ {A : Set OrderedZPath}, MeasurableSet A →
      P A = ∫⁻ x, K x A ∂(P.map (fun w ↦ w 0)))
    (recombine : ∀ {m : ℕ}, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ → PointConfig ℝ)
    (hrecomb : ∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
      (recombine p).pts = Set.range p.1 ∪ p.2.pts) :
    ∃ (P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
        Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ))
      (P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ))
      (l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath),
      Measurable l_path ∧
      (∀ w₀ : ℝ≥0 → PointConfig ℝ, w₀ 0 ∈ twoSidedInfiniteConfig →
        l_path w₀ 0 = canonicalLabel (w₀ 0)) ∧
      (∀ s : PointConfig ℝ, IsProbabilityMeasure (P_unlabeled s)) ∧
      (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
        IsProbabilityMeasure (P_labeled m p)) ∧
      (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
        (P_labeled m p).map (fun w_m t ↦ recombine (w_m t)) =
          P_unlabeled (recombine p)) ∧
      (∀ (m : ℕ) (s : PointConfig ℝ), s ∈ twoSidedInfiniteConfig →
        (P_unlabeled s).map (fun w₀ t ↦ partialUnlabel m (l_path w₀ t)) =
          P_labeled m (partialUnlabel m (canonicalLabel s))) ∧
      (∀ m : ℕ, ∀ᵐ x ∂(P.map (fun w ↦ w 0)),
        (K x).map (partialUnlabelPath m) = P_labeled m (partialUnlabel m x)) := by
  classical
  obtain ⟨l_path, hl_meas, hl0, hl_inv⟩ := exists_measurable_pathLabelInverse
  let E : Set OrderedZPath := orderedZPathCanonicalSet
  have hE_meas : MeasurableSet E := measurableSet_orderedZPathCanonicalSet
  let u_path : OrderedZPath → (ℝ≥0 → PointConfig ℝ) := fun w t ↦ unlabelConfig (w t)
  have hu_meas : Measurable u_path :=
    Measurable.of_eval fun t ↦
      measurable_unlabelConfig.comp (continuous_eval_const t).measurable
  have hp_meas : ∀ m : ℕ, Measurable (partialUnlabelPath m) := fun m ↦
    Measurable.of_eval fun t ↦ measurable_partialUnlabelPath_eval m t
  have hpl_meas : ∀ m : ℕ,
      Measurable (fun (w₀ : ℝ≥0 → PointConfig ℝ) (t : ℝ≥0) ↦ partialUnlabel m (l_path w₀ t)) :=
    fun m ↦ (hp_meas m).comp hl_meas
  have hrec_meas : ∀ m : ℕ,
      Measurable (fun (w_m : ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ) (t : ℝ≥0) ↦
        recombine (w_m t)) := fun m ↦
    Measurable.of_eval fun t ↦
      (measurable_recombine_of_pts (hrecomb m)).comp (measurable_pi_apply t)
  have hrecomb_partial : ∀ (m : ℕ) {x : OrderedZSeq}, IsLocallyFiniteOrderedSeq x →
      recombine (partialUnlabel m x) = unlabelConfig x := fun m x hx ↦
    PointConfig.ext <| (hrecomb m (partialUnlabel m x)).trans
      (union_pts_partialUnlabel_of_isLocallyFinite m hx)
  let P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ) := fun s ↦
    if s ∈ twoSidedInfiniteConfig ∧ K (canonicalLabel s) E = 1 then
      (K (canonicalLabel s)).map u_path
    else
      Measure.dirac (fun _ ↦ s)
  let P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
      Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ) := fun m p ↦
    if recombine p ∈ twoSidedInfiniteConfig then
      (P_unlabeled (recombine p)).map (fun w₀ t ↦ partialUnlabel m (l_path w₀ t))
    else
      Measure.dirac (fun _ ↦ p)
  have hPu_prob : ∀ s : PointConfig ℝ, IsProbabilityMeasure (P_unlabeled s) := fun s ↦ by
    dsimp only [P_unlabeled]
    split_ifs
    · have := hK_prob (canonicalLabel s)
      exact ⟨by rw [Measure.map_apply hu_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    · infer_instance
  have hPl_prob : ∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
      IsProbabilityMeasure (P_labeled m p) := fun m p ↦ by
    dsimp only [P_labeled]
    split_ifs
    · have := hPu_prob (recombine p)
      exact ⟨by rw [Measure.map_apply (hpl_meas m) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    · infer_instance
  have hP0_ae_can : ∀ᵐ x ∂(P.map (fun w ↦ w 0)),
      IsLocallyFiniteOrderedSeq x ∧ x = canonicalLabel (unlabelConfig x) := by
    rw [hP0]
    have hset : MeasurableSet
        { x : OrderedZSeq | IsLocallyFiniteOrderedSeq x ∧ x = canonicalLabel (unlabelConfig x) } :=
      measurableSet_isLocallyFiniteOrderedSeq.inter
        (measurableSet_eq_fun measurable_id
          (measurable_canonicalLabel.comp measurable_unlabelConfig))
    rw [ae_map_iff measurable_canonicalLabel.aemeasurable hset]
    have hcompl0 : μ twoSidedInfiniteConfigᶜ = 0 := by
      rw [measure_compl measurableSet_twoSidedInfiniteConfig (measure_ne_top μ _),
        hμ_two, measure_univ, tsub_self]
    filter_upwards [mem_ae_iff.mpr hcompl0] with ω hω
    exact ⟨isLocallyFiniteOrderedSeq_canonicalLabel ω, by simp [unlabelConfig_canonicalLabel hω]⟩
  have hP_ae_E : ∀ᵐ w ∂P, w ∈ E := by
    have hev0 : Measurable (fun w : OrderedZPath ↦ w 0) := (continuous_eval_const 0).measurable
    have hset0 : MeasurableSet
        { x : OrderedZSeq | IsLocallyFiniteOrderedSeq x ∧ x = canonicalLabel (unlabelConfig x) } :=
      measurableSet_isLocallyFiniteOrderedSeq.inter
        (measurableSet_eq_fun measurable_id
          (measurable_canonicalLabel.comp measurable_unlabelConfig))
    have hw0_ae : ∀ᵐ w ∂P,
        IsLocallyFiniteOrderedSeq (w 0) ∧ w 0 = canonicalLabel (unlabelConfig (w 0)) :=
      (ae_map_iff hev0.aemeasurable hset0).mp hP0_ae_can
    filter_upwards [hw0_ae, ae_all_iff.mpr hP_box] with w ⟨h0_lf, h0_can⟩ hbox
    exact mem_orderedZPathCanonicalSet_of_densityBox h0_lf h0_can hbox
  have hK_ae_E : ∀ᵐ x ∂(P.map (fun w ↦ w 0)), K x E = 1 := by
    have hP_Ec : P Eᶜ = 0 := mem_ae_iff.mp hP_ae_E
    have hzero : ∫⁻ x, K x Eᶜ ∂(P.map (fun w ↦ w 0)) = 0 := by
      rw [← hK_dis hE_meas.compl, hP_Ec]
    have hmeas_Ec : Measurable (fun x : OrderedZSeq ↦ K x Eᶜ) :=
      (Measure.measurable_coe hE_meas.compl).comp hK_meas
    filter_upwards [(lintegral_eq_zero_iff hmeas_Ec).mp hzero] with x hx
    have := hK_prob x
    have hcompl : K x Eᶜ = 0 := hx
    rw [measure_compl hE_meas (measure_ne_top _ _), measure_univ, tsub_eq_zero_iff_le] at hcompl
    exact le_antisymm prob_le_one hcompl
  refine ⟨P_labeled, P_unlabeled, l_path, hl_meas, fun w₀ _ ↦ hl0 w₀, hPu_prob, hPl_prob,
    fun m p ↦ ?_, fun m s hs ↦ ?_, fun m ↦ ?_⟩
  · dsimp only [P_labeled]
    by_cases hs : recombine p ∈ twoSidedInfiniteConfig
    · simp only [hs, ite_true]
      rw [Measure.map_map (hrec_meas m) (hpl_meas m)]
      dsimp only [P_unlabeled]
      by_cases hKE : K (canonicalLabel (recombine p)) E = 1
      · simp only [hs, hKE, and_self, ite_true]
        rw [Measure.map_map ((hrec_meas m).comp (hpl_meas m)) hu_meas]
        have := hK_prob (canonicalLabel (recombine p))
        have hKEc : K (canonicalLabel (recombine p)) Eᶜ = 0 := by
          rw [measure_compl hE_meas (measure_ne_top _ _), hKE, measure_univ, tsub_self]
        refine Measure.map_congr ?_
        filter_upwards [mem_ae_iff.mpr hKEc] with w hw
        ext t : 1
        change recombine (partialUnlabel m (l_path (u_path w) t)) = unlabelConfig (w t)
        rw [hl_inv w hw]
        exact hrecomb_partial m (isLocallyFiniteOrderedSeq_of_mem_orderedZPathCanonicalSet hw t)
      · simp only [hKE, and_false, ite_false]
        rw [Measure.map_dirac' ((hrec_meas m).comp (hpl_meas m)) (fun _ ↦ recombine p)]
        congr 1
        ext t : 1
        let w_s : OrderedZPath := constOrderedZPath (canonicalLabel (recombine p))
        have hw_s : w_s ∈ E := const_canonicalLabel_mem_orderedZPathCanonicalSet hs
        have hu_ws : u_path w_s = fun _ ↦ recombine p := by
          ext _ : 1
          exact unlabelConfig_canonicalLabel hs
        change recombine (partialUnlabel m (l_path (fun _ ↦ recombine p) t)) = recombine p
        rw [← hu_ws, hl_inv w_s hw_s]
        simpa [w_s, constOrderedZPath, unlabelConfig_canonicalLabel hs] using
          hrecomb_partial m (isLocallyFiniteOrderedSeq_canonicalLabel (recombine p))
    · simp only [hs, ite_false]
      rw [Measure.map_dirac' (hrec_meas m) (fun _ ↦ p)]
      dsimp only [P_unlabeled]
      simp only [hs, false_and, ite_false]
  · have hrec_eq : recombine (partialUnlabel m (canonicalLabel s)) = s := by
      rw [hrecomb_partial m (isLocallyFiniteOrderedSeq_canonicalLabel s),
        unlabelConfig_canonicalLabel hs]
    dsimp only [P_labeled]
    simp only [hrec_eq, hs, ite_true]
  · filter_upwards [hP0_ae_can, hK_ae_E] with x ⟨hx_lf, hx_can⟩ hxE
    let s : PointConfig ℝ := unlabelConfig x
    have hs : s ∈ twoSidedInfiniteConfig := unlabelConfig_mem_twoSidedInfiniteConfig hx_lf
    have hrec_eq : recombine (partialUnlabel m x) = s := hrecomb_partial m hx_lf
    have hKE : K (canonicalLabel s) E = 1 := by
      simpa [s, ← hx_can] using hxE
    dsimp only [P_labeled]
    simp only [hrec_eq, hs, ite_true]
    dsimp only [P_unlabeled]
    simp only [hs, hKE, and_self, ite_true]
    rw [← hx_can, Measure.map_map (hpl_meas m) hu_meas]
    have := hK_prob x
    have hxEc : K x Eᶜ = 0 := by
      rw [measure_compl hE_meas (measure_ne_top _ _), hxE, measure_univ, tsub_self]
    refine (Measure.map_congr ?_).symm
    filter_upwards [mem_ae_iff.mpr hxEc] with w hw
    ext t : 1
    change partialUnlabel m (l_path (u_path w) t) = partialUnlabelPath m w t
    rw [hl_inv w hw]
    rfl

end ConsistentPathLaws

end PaperLib.ProbabilityTheory
