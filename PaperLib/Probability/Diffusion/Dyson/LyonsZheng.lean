/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.Dyson.Defs
public import PaperLib.Probability.Diffusion.Dyson.Labeling

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.Diffusion.Dyson.PathLabeling

/-!
# Time-Reversal Symmetry and Shifted Lyons–Zheng Decomposition for Dyson Diffusions

This module develops, entirely under standard Lean axioms, the finite-horizon time-reversal
machinery and shifted Lyons–Zheng forward/backward Brownian decomposition for reversible
infinite-dimensional ordered diffusions on `OrderedZPath`:

1. **Finite-horizon unlabeled restriction and time reversal**:
   `PaperLib.ProbabilityTheory.unlabelRestrict` and `PaperLib.ProbabilityTheory.unlabelReverse`,
   together with measurability into the product space `ℝ≥0 → PointConfig ℝ`.
2. **Measurable canonical index shift and reversed clamped paths**:
   `PaperLib.ProbabilityTheory.canonicalShift` extracting the unique integer `m` with
   `s.1 (m - 1) < 0 ≤ s.1 m` for locally finite `s : OrderedZSeq`, the clamped and reversed
   clamped path maps `PaperLib.ProbabilityTheory.clampPath` and
   `PaperLib.ProbabilityTheory.revClampPath`, and lifting unlabeled time-reversibility to
   `P.map (revClampPath T) = P.map (clampPath T)` via Lusin–Souslin path inversion.
3. **Future-increment independence for filtered pre-Brownian families**:
   `PaperLib.ProbabilityTheory.indep_futureIncrements_of_isFilteredIndepPreBrownian` showing
   that the entire future increment process `(i, s) ↦ B i (T + s) - B i T` is independent of
   `ℱ T`.
4. **Sequential principal-value drift and shifted Lyons–Zheng decomposition**:
   `PaperLib.ProbabilityTheory.dysonFullDriftNat` (Borel measurable, shift-equivariant on locally
   finite configurations, agreeing with the continuous-radius principal-value limit) and
   `PaperLib.ProbabilityTheory.exists_lyonsZheng_of_reversible_isde`.
5. **Base-case and sharpness witnesses**:
   `PaperLib.ProbabilityTheory.map_unlabelReverse_dirac_const` and
   `PaperLib.ProbabilityTheory.exists_not_reversible_orderedZPath`.

## Main definitions

* `PaperLib.ProbabilityTheory.unlabelRestrict`, `PaperLib.ProbabilityTheory.unlabelReverse`.
* `PaperLib.ProbabilityTheory.canonicalShift`, `PaperLib.ProbabilityTheory.clampPath`,
  `PaperLib.ProbabilityTheory.revClampPath`.
* `PaperLib.ProbabilityTheory.dysonFullDriftNat`.

## Main results

* `PaperLib.ProbabilityTheory.measurable_unlabelRestrict`,
  `PaperLib.ProbabilityTheory.measurable_unlabelReverse`,
  `PaperLib.ProbabilityTheory.unlabelReverse_zero`.
* `PaperLib.ProbabilityTheory.canonicalShift_spec_of_isLocallyFinite`,
  `PaperLib.ProbabilityTheory.canonicalLabel_unlabelConfig_eq_shift`,
  `PaperLib.ProbabilityTheory.measurable_canonicalShift`,
  `PaperLib.ProbabilityTheory.measurable_clampPath`,
  `PaperLib.ProbabilityTheory.measurable_revClampPath`,
  `PaperLib.ProbabilityTheory.map_revClampPath_eq_map_clampPath`.
* `PaperLib.ProbabilityTheory.indep_futureIncrements_of_isFilteredIndepPreBrownian`.
* `PaperLib.ProbabilityTheory.measurable_dysonFullDriftNat`,
  `PaperLib.ProbabilityTheory.dysonFullDriftNat_shift`,
  `PaperLib.ProbabilityTheory.dysonFullDriftNat_eq_of_isLocallyFinite_of_tendsto`.
* `PaperLib.ProbabilityTheory.exists_lyonsZheng_of_reversible_isde`.
* `PaperLib.ProbabilityTheory.map_unlabelReverse_dirac_const`,
  `PaperLib.ProbabilityTheory.exists_not_reversible_orderedZPath`.

## References

* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd
  ed., De Gruyter Studies in Mathematics **19**, Walter de Gruyter, Berlin (2011), Lemma 4.1.2 &
  Section 5.7 (DOI: `10.1515/9783110218091`).
* Y. Kawamoto, H. Osada, and H. Tanemura, *Infinite-dimensional stochastic differential equations
  and tail $\sigma$-fields II: the IFC condition*, J. Math. Soc. Japan **74**(1) (2022), 199–256,
  Section 9 (DOI: `10.2969/jmsj/84368436`).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, Cham (2021), Chapters 3 & 18 (DOI: `10.1007/978-3-030-61871-1`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Horizon Unlabeled Restriction and Time Reversal -/

section UnlabeledReversal

/-- Clamped unlabeled trajectory `t ↦ unlabelConfig (w (min t T))` on `[0, T]`. -/
@[expose] def unlabelRestrict (T : ℝ≥0) (w : OrderedZPath) : ℝ≥0 → PointConfig ℝ :=
  fun t ↦ unlabelConfig (w (min t T))

/-- Definitional unfolding of `unlabelRestrict`. -/
theorem unlabelRestrict_def (T : ℝ≥0) (w : OrderedZPath) :
    unlabelRestrict T w = fun t ↦ unlabelConfig (w (min t T)) := rfl

/-- Time-`t` evaluation of `unlabelRestrict`. -/
@[simp, grind =]
theorem unlabelRestrict_apply (T : ℝ≥0) (w : OrderedZPath) (t : ℝ≥0) :
    unlabelRestrict T w t = unlabelConfig (w (min t T)) := rfl

/-- Measurability of `unlabelRestrict T`. -/
@[fun_prop]
theorem measurable_unlabelRestrict (T : ℝ≥0) : Measurable (unlabelRestrict T) :=
  Measurable.of_eval fun t ↦
    measurable_unlabelConfig.comp (continuous_eval_const (min t T)).measurable

/-- Time-reversed clamped unlabeled trajectory `t ↦ unlabelConfig (w (T - min t T))` on `[0, T]`. -/
@[expose] def unlabelReverse (T : ℝ≥0) (w : OrderedZPath) : ℝ≥0 → PointConfig ℝ :=
  fun t ↦ unlabelConfig (w (T - min t T))

/-- Definitional unfolding of `unlabelReverse`. -/
theorem unlabelReverse_def (T : ℝ≥0) (w : OrderedZPath) :
    unlabelReverse T w = fun t ↦ unlabelConfig (w (T - min t T)) := rfl

/-- Time-`t` evaluation of `unlabelReverse`. -/
@[simp, grind =]
theorem unlabelReverse_apply (T : ℝ≥0) (w : OrderedZPath) (t : ℝ≥0) :
    unlabelReverse T w t = unlabelConfig (w (T - min t T)) := rfl

/-- Measurability of `unlabelReverse T`. -/
@[fun_prop]
theorem measurable_unlabelReverse (T : ℝ≥0) : Measurable (unlabelReverse T) :=
  Measurable.of_eval fun t ↦
    measurable_unlabelConfig.comp (continuous_eval_const (T - min t T)).measurable

/-- At horizon `T = 0`, `unlabelReverse 0` coincides identically with `unlabelRestrict 0`. -/
@[simp]
theorem unlabelReverse_zero : unlabelReverse 0 = unlabelRestrict 0 := by
  ext w t; simp [unlabelReverse, unlabelRestrict]

end UnlabeledReversal

/-! ### 2. Canonical Index Shift and Clamped/Reversed Ordered Paths -/

section CanonicalShiftAndClamp

private def ratTime (ab : ℕ × ℕ) : ℝ≥0 :=
  (ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1)

private lemma exists_ratTime_dist_lt (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ab : ℕ × ℕ, dist (ratTime ab) t < δ := by
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hδ
  let a : ℕ := Nat.floor ((t : ℝ) * ((b : ℝ) + 1))
  refine ⟨(a, b), ?_⟩
  have hden : (0 : ℝ) < (b : ℝ) + 1 := by positivity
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

private lemma dense_range_ratTime : DenseRange ratTime := by
  rw [Metric.denseRange_iff]
  intro t r hr
  obtain ⟨ab, hab⟩ := exists_ratTime_dist_lt t hr
  exact ⟨ab, by simpa [dist_comm] using hab⟩

private def evalRatCoords (w : OrderedZPath) (ab : ℕ × ℕ) (i : ℤ) : ℝ :=
  (w (ratTime ab)).1 i

private lemma measurableEmbedding_evalRatCoords : MeasurableEmbedding evalRatCoords := by
  have hmeas : Measurable evalRatCoords :=
    Measurable.of_eval fun ab ↦ Measurable.of_eval fun i ↦
      ((continuous_apply (A := fun _ : ℤ ↦ ℝ) i).comp
        (continuous_subtype_val.comp (continuous_eval_const (ratTime ab)))).measurable
  have hinj : Function.Injective evalRatCoords := by
    intro w₁ w₂ hEq
    ext t i
    have hcont₁ : Continuous (fun s : ℝ≥0 ↦ (w₁ s).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp w₁.continuous)
    have hcont₂ : Continuous (fun s : ℝ≥0 ↦ (w₂ s).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp w₂.continuous)
    have hagree : Set.EqOn (fun s : ℝ≥0 ↦ (w₁ s).1 i) (fun s : ℝ≥0 ↦ (w₂ s).1 i)
        (Set.range ratTime) := by
      rintro _ ⟨ab, rfl⟩
      exact congrFun (congrFun hEq ab) i
    exact congrFun (hcont₁.ext_on dense_range_ratTime hcont₂ hagree) t
  exact hmeas.measurableEmbedding hinj

private lemma measurable_orderedZPath_iff {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (f : Ω → OrderedZPath) :
    Measurable[mΩ] f ↔
      ∀ (ab : ℕ × ℕ) (i : ℤ), Measurable[mΩ] (fun ω ↦ (f ω (ratTime ab)).1 i) := by
  rw [← measurableEmbedding_evalRatCoords.measurable_comp_iff]
  constructor
  · intro hf ab i
    exact (measurable_pi_apply i).comp ((measurable_pi_apply ab).comp hf)
  · intro h
    exact @Measurable.of_eval _ _ _ mΩ _ _ fun ab ↦
      @Measurable.of_eval _ _ _ mΩ _ _ fun i ↦ h ab i

private lemma existsUnique_canonicalShift {s : OrderedZSeq} (hs : IsLocallyFiniteOrderedSeq s) :
    ∃! m : ℤ, s.1 (m - 1) < 0 ∧ 0 ≤ s.1 m := by
  rw [isLocallyFiniteOrderedSeq_iff] at hs
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs.1 (0 : ℝ))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hs.2 (-1 : ℝ))
  let P : ℤ → Prop := fun i ↦ 0 ≤ s.1 i
  have hne : ∃ i : ℤ, P i := ⟨M₁, hM₁ M₁ le_rfl⟩
  have hbdd : ∃ b : ℤ, ∀ i : ℤ, P i → b ≤ i := ⟨M₂, fun i hi ↦ by
    by_contra hlt
    have hle : i ≤ M₂ := le_of_not_ge hlt
    have hneg : s.1 i ≤ -1 := hM₂ i hle
    linarith⟩
  obtain ⟨m, hmP, hm_min⟩ := Int.exists_least_of_bdd hbdd hne
  refine ⟨m, ⟨?_, hmP⟩, fun k ⟨hk_neg, hk_nn⟩ ↦ ?_⟩
  · by_contra hge
    have h0 : 0 ≤ s.1 (m - 1) := not_lt.mp hge
    have := hm_min (m - 1) h0
    omega
  · by_contra hne_mk
    rcases lt_or_gt_of_ne hne_mk with hlt | hgt
    · have := hm_min k hk_nn
      omega
    · have hle : m ≤ k - 1 := by omega
      linarith [s.2.monotone hle]

/-- Canonical integer index shift `m` such that `s.1 (m - 1) < 0 ≤ s.1 m` whenever
`IsLocallyFiniteOrderedSeq s`, and `0` otherwise. -/
def canonicalShift (s : OrderedZSeq) : ℤ :=
  @dite _ (IsLocallyFiniteOrderedSeq s) (Classical.propDecidable _)
    (fun hs ↦ Classical.choose (existsUnique_canonicalShift hs))
    (fun _ ↦ 0)

/-- For locally finite `s : OrderedZSeq`, `canonicalShift s` is the unique index `m` with
`s.1 (m - 1) < 0 ≤ s.1 m`. -/
theorem canonicalShift_spec_of_isLocallyFinite {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) :
    s.1 (canonicalShift s - 1) < 0 ∧ 0 ≤ s.1 (canonicalShift s) := by
  dsimp only [canonicalShift]
  rw [dite_eq_left hs]
  exact (Classical.choose_spec (existsUnique_canonicalShift hs)).1

private lemma canonicalShift_eq_of_spec {s : OrderedZSeq} (hs : IsLocallyFiniteOrderedSeq s)
    {k : ℤ} (hneg : s.1 (k - 1) < 0) (hnn : 0 ≤ s.1 k) :
    canonicalShift s = k := by
  dsimp only [canonicalShift]
  rw [dite_eq_left hs]
  exact ((Classical.choose_spec (existsUnique_canonicalShift hs)).2 k ⟨hneg, hnn⟩).symm

/-- Shifting a locally finite sequence `s : OrderedZSeq` by `canonicalShift s` recovers
`canonicalLabel (unlabelConfig s)` at every coordinate `i : ℤ`. -/
theorem canonicalLabel_unlabelConfig_eq_shift {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) (i : ℤ) :
    (canonicalLabel (unlabelConfig s)).1 i = s.1 (i + canonicalShift s) := by
  set c : OrderedZSeq := canonicalLabel (unlabelConfig s)
  have htwo : unlabelConfig s ∈ twoSidedInfiniteConfig :=
    unlabelConfig_mem_twoSidedInfiniteConfig hs
  have hrange_c : Set.range c.1 = Set.range s.1 := by
    rw [range_canonicalLabel_of_mem htwo, pts_unlabelConfig_of_isLocallyFinite hs]
  have h0_mem : c.1 0 ∈ Set.range s.1 := hrange_c ▸ ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := h0_mem
  have hc_step_pos : ∀ j : ℤ, c.1 j = s.1 (j + k) → c.1 (j + 1) = s.1 (j + 1 + k) := by
    intro j hj
    obtain ⟨m, hm⟩ : s.1 (j + 1 + k) ∈ Set.range c.1 := hrange_c.symm ▸ ⟨j + 1 + k, rfl⟩
    have hm_ge : j + 1 ≤ m := by
      have : c.1 j < c.1 m := by rw [hj, hm]; exact s.2 (by omega)
      have := c.2.lt_iff_lt.mp this; omega
    have hle1 : c.1 (j + 1) ≤ s.1 (j + 1 + k) := hm ▸ c.2.monotone hm_ge
    obtain ⟨r, hr⟩ : c.1 (j + 1) ∈ Set.range s.1 := hrange_c ▸ ⟨j + 1, rfl⟩
    have hr_ge : j + 1 + k ≤ r := by
      have : s.1 (j + k) < s.1 r := by rw [← hj, hr]; exact c.2 (by omega)
      have := s.2.lt_iff_lt.mp this; omega
    exact le_antisymm hle1 (hr ▸ s.2.monotone hr_ge)
  have hc_step_neg : ∀ j : ℤ, c.1 j = s.1 (j + k) → c.1 (j - 1) = s.1 (j - 1 + k) := by
    intro j hj
    obtain ⟨m, hm⟩ : s.1 (j - 1 + k) ∈ Set.range c.1 := hrange_c.symm ▸ ⟨j - 1 + k, rfl⟩
    have hm_le : m ≤ j - 1 := by
      have : c.1 m < c.1 j := by rw [hj, hm]; exact s.2 (by omega)
      have := c.2.lt_iff_lt.mp this; omega
    have hle1 : s.1 (j - 1 + k) ≤ c.1 (j - 1) := hm ▸ c.2.monotone hm_le
    obtain ⟨r, hr⟩ : c.1 (j - 1) ∈ Set.range s.1 := hrange_c ▸ ⟨j - 1, rfl⟩
    have hr_le : r ≤ j - 1 + k := by
      have : s.1 r < s.1 (j + k) := by rw [← hj, hr]; exact c.2 (by omega)
      have := s.2.lt_iff_lt.mp this; omega
    exact le_antisymm (hr ▸ s.2.monotone hr_le) hle1
  have hall : ∀ j : ℤ, c.1 j = s.1 (j + k) := fun j ↦
    Int.induction_on j (by simpa using hk.symm)
      (fun n ih ↦ by simpa [add_assoc] using hc_step_pos n ih)
      (fun n ih ↦ by simpa [sub_eq_add_neg, add_assoc] using hc_step_neg (-n) ih)
  have hsign := innerRestrict_canonicalLabel_mem_labelZeroChamber 2 htwo
  have hc0 : 0 ≤ c.1 0 := by
    have := hsign.1 (by omega : 1 ≤ 2)
    simpa [c, innerRestrict_apply] using this
  have hcm1 : c.1 (-1) < 0 := by
    have := hsign.2 (le_rfl : 2 ≤ 2)
    simpa [c, innerRestrict_apply] using this
  have hk_eq : canonicalShift s = k := by
    refine canonicalShift_eq_of_spec hs ?_ ?_
    · have h1 := hall (-1)
      have hidx : (-1 : ℤ) + k = k - 1 := by omega
      rw [hidx] at h1
      rwa [← h1]
    · have h0 := hall 0
      rw [zero_add] at h0
      rwa [← h0]
  rw [hk_eq]
  exact hall i

/-- Borel measurability of `canonicalShift : OrderedZSeq → ℤ`. -/
@[fun_prop]
theorem measurable_canonicalShift : Measurable canonicalShift := by
  refine measurable_to_countable fun s₀ ↦ ?_
  have hfiber_ne : ∀ r : ℤ, r ≠ 0 →
      canonicalShift ⁻¹' {r} =
        { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s } ∩
        ({ s : OrderedZSeq | s.1 (r - 1) < 0 } ∩ { s : OrderedZSeq | 0 ≤ s.1 r }) := by
    intro r hr
    ext s
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      by_cases hs : IsLocallyFiniteOrderedSeq s
      · refine ⟨hs, ?_⟩
        simpa [h] using canonicalShift_spec_of_isLocallyFinite hs
      · dsimp only [canonicalShift] at h
        rw [dite_eq_right hs] at h
        exact absurd h.symm hr
    · rintro ⟨hs, hneg, hnn⟩
      exact canonicalShift_eq_of_spec hs hneg hnn
  have hmeas_ne : ∀ r : ℤ, r ≠ 0 → MeasurableSet (canonicalShift ⁻¹' {r}) := by
    intro r hr
    rw [hfiber_ne r hr]
    refine measurableSet_isLocallyFiniteOrderedSeq.inter ?_
    have hcoord : ∀ j : ℤ, Measurable (fun s : OrderedZSeq ↦ s.1 j) := fun j ↦
      (continuous_apply j).measurable.comp continuous_subtype_val.measurable
    exact (measurableSet_lt (hcoord (r - 1)) measurable_const).inter
      (measurableSet_le measurable_const (hcoord r))
  set k : ℤ := canonicalShift s₀
  by_cases hk : k = 0
  · rw [hk]
    have hcompl : canonicalShift ⁻¹' {0} =
        (⋃ (r : ℤ) (_ : r ≠ 0), canonicalShift ⁻¹' {r})ᶜ := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
      constructor
      · intro h0
        rintro ⟨r, hr, hsr⟩
        exact hr (hsr.symm.trans h0)
      · intro hnot
        by_contra hne
        exact hnot ⟨canonicalShift s, hne, rfl⟩
    rw [hcompl]
    exact (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun hr ↦ hmeas_ne r hr).compl
  · exact hmeas_ne k hk

/-- Finite-horizon clamped ordered path `t ↦ w (min t T)`. -/
@[expose] def clampPath (T : ℝ≥0) (w : OrderedZPath) : OrderedZPath :=
  ⟨fun t ↦ w (min t T), w.continuous.comp (continuous_id.min continuous_const)⟩

/-- Time-`t` evaluation of `clampPath`. -/
@[simp, grind =]
theorem clampPath_apply (T : ℝ≥0) (w : OrderedZPath) (t : ℝ≥0) :
    clampPath T w t = w (min t T) := rfl

/-- Measurability of `clampPath T`. -/
@[fun_prop]
theorem measurable_clampPath (T : ℝ≥0) : Measurable (clampPath T) := by
  rw [measurable_orderedZPath_iff]
  intro ab i
  exact ((continuous_apply (A := fun _ : ℤ ↦ ℝ) i).comp
    (continuous_subtype_val.comp (continuous_eval_const (min (ratTime ab) T)))).measurable

/-- Canonically relabeled reversed clamped ordered path
`t ↦ shift (canonicalShift (w T)) (w (T - min t T))`. -/
@[expose] def revClampPath (T : ℝ≥0) (w : OrderedZPath) : OrderedZPath :=
  ⟨fun t ↦ ⟨fun i ↦ (w (T - min t T)).1 (i + canonicalShift (w T)),
      fun _ _ h ↦ (w (T - min t T)).2 (by omega)⟩,
    Continuous.subtype_mk
      (continuous_pi fun i ↦
        (continuous_apply (i + canonicalShift (w T))).comp
          (continuous_subtype_val.comp
            (w.continuous.comp (continuous_const.sub (continuous_id.min continuous_const))))) _⟩

/-- Time-`t`, coordinate-`i` evaluation of `revClampPath`. -/
@[simp, grind =]
theorem revClampPath_apply (T : ℝ≥0) (w : OrderedZPath) (t : ℝ≥0) (i : ℤ) :
    (revClampPath T w t).1 i = (w (T - min t T)).1 (i + canonicalShift (w T)) := rfl

private lemma measurable_eval_at_of_adapted
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)}
    (hAdapt : ∀ i : ℤ, Adapted ℱ (fun t w ↦ (w t).1 i)) (t : ℝ≥0) :
    Measurable[ℱ t] (fun w : OrderedZPath ↦ w t) :=
  Measurable.subtype_mk (@Measurable.of_eval _ _ _ (ℱ t) _ _ fun i ↦ hAdapt i t)

private lemma measurable_clampPath_filtration
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)}
    (hAdapt : ∀ i : ℤ, Adapted ℱ (fun t w ↦ (w t).1 i)) (T : ℝ≥0) :
    Measurable[ℱ T] (clampPath T) := by
  rw [measurable_orderedZPath_iff]
  intro ab i
  exact (hAdapt i (min (ratTime ab) T)).mono (ℱ.mono (min_le_right _ _)) le_rfl

private lemma measurable_revClampPath_filtration
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)}
    (hAdapt : ∀ i : ℤ, Adapted ℱ (fun t w ↦ (w t).1 i)) (T : ℝ≥0) :
    Measurable[ℱ T] (revClampPath T) := by
  have hshift_meas : Measurable[ℱ T] (fun w : OrderedZPath ↦ canonicalShift (w T)) :=
    measurable_canonicalShift.comp (measurable_eval_at_of_adapted hAdapt T)
  rw [measurable_orderedZPath_iff]
  intro ab i A hA
  have hpre : (fun w : OrderedZPath ↦ (revClampPath T w (ratTime ab)).1 i) ⁻¹' A =
      ⋃ k : ℤ, ({ w : OrderedZPath | canonicalShift (w T) = k } ∩
        { w : OrderedZPath | (w (T - min (ratTime ab) T)).1 (i + k) ∈ A }) := by
    ext w
    simp only [mem_preimage, revClampPath_apply, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hw ↦ ⟨canonicalShift (w T), rfl, hw⟩, fun ⟨k, hk, hw⟩ ↦ hk ▸ hw⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have h1 : MeasurableSet[ℱ T] { w : OrderedZPath | canonicalShift (w T) = k } :=
    hshift_meas (measurableSet_singleton k)
  have h2 : MeasurableSet[ℱ T]
      { w : OrderedZPath | (w (T - min (ratTime ab) T)).1 (i + k) ∈ A } :=
    ((hAdapt (i + k) (T - min (ratTime ab) T)).mono (ℱ.mono tsub_le_self) le_rfl) hA
  exact h1.inter h2

/-- Borel measurability of `revClampPath T`. -/
@[fun_prop]
theorem measurable_revClampPath (T : ℝ≥0) : Measurable (revClampPath T) := by
  let ℱtop : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  have hAdapt : ∀ i : ℤ, Adapted ℱtop (fun t w ↦ (w t).1 i) := fun i t ↦
    show Measurable (fun w : OrderedZPath ↦ (w t).1 i) from
      ((continuous_apply (A := fun _ : ℤ ↦ ℝ) i).comp
        (continuous_subtype_val.comp (continuous_eval_const t))).measurable
  exact measurable_revClampPath_filtration hAdapt T

private lemma unlabelConfig_revClampPath (T : ℝ≥0) (w : OrderedZPath) (t : ℝ≥0) :
    unlabelConfig (revClampPath T w t) = unlabelReverse T w t := by
  let s := w (T - min t T)
  let k := canonicalShift (w T)
  have hlf_iff : IsLocallyFiniteOrderedSeq (revClampPath T w t) ↔
      IsLocallyFiniteOrderedSeq s := by
    rw [isLocallyFiniteOrderedSeq_iff, isLocallyFiniteOrderedSeq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Filter.tendsto_atTop.mpr fun b ↦ ?_, Filter.tendsto_atBot.mpr fun b ↦ ?_⟩
      · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h1 b)
        exact Filter.eventually_atTop.mpr ⟨M + k, fun i hi ↦ by
          simpa [s, k, revClampPath_apply, sub_add_cancel] using hM (i - k) (by omega)⟩
      · obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp h2 b)
        exact Filter.eventually_atBot.mpr ⟨M + k, fun i hi ↦ by
          simpa [s, k, revClampPath_apply, sub_add_cancel] using hM (i - k) (by omega)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Filter.tendsto_atTop.mpr fun b ↦ ?_, Filter.tendsto_atBot.mpr fun b ↦ ?_⟩
      · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h1 b)
        exact Filter.eventually_atTop.mpr ⟨M - k, fun i hi ↦ hM (i + k) (by omega)⟩
      · obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp h2 b)
        exact Filter.eventually_atBot.mpr ⟨M - k, fun i hi ↦ hM (i + k) (by omega)⟩
  by_cases hs : IsLocallyFiniteOrderedSeq s
  · ext x
    rw [pts_unlabelConfig_of_isLocallyFinite (hlf_iff.mpr hs), unlabelReverse_apply,
      pts_unlabelConfig_of_isLocallyFinite hs]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i - k, by simpa [s, k, revClampPath_apply, sub_add_cancel] using hi⟩⟩
  · rw [unlabelConfig_of_not_isLocallyFinite (mt hlf_iff.mp hs), unlabelReverse_apply,
      unlabelConfig_of_not_isLocallyFinite hs]

private lemma isLocallyFiniteOrderedSeq_revClampPath_of (T : ℝ≥0) {w : OrderedZPath} {t : ℝ≥0}
    (hs : IsLocallyFiniteOrderedSeq (w (T - min t T))) :
    IsLocallyFiniteOrderedSeq (revClampPath T w t) := by
  rw [isLocallyFiniteOrderedSeq_iff] at hs ⊢
  refine ⟨Filter.tendsto_atTop.mpr fun b ↦ ?_, Filter.tendsto_atBot.mpr fun b ↦ ?_⟩
  · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs.1 b)
    exact Filter.eventually_atTop.mpr
      ⟨M - canonicalShift (w T), fun i hi ↦ hM (i + canonicalShift (w T)) (by omega)⟩
  · obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hs.2 b)
    exact Filter.eventually_atBot.mpr
      ⟨M - canonicalShift (w T), fun i hi ↦ hM (i + canonicalShift (w T)) (by omega)⟩

/-- **Lifting unlabeled time-reversibility to clamped ordered paths**: if `P` starts almost surely
at a canonically labeled configuration, remains almost surely locally finite and confined to an
ergodic density box on `[0, T]`, and satisfies
`P.map (unlabelReverse T) = P.map (unlabelRestrict T)`,
then `P.map (revClampPath T) = P.map (clampPath T)`. -/
theorem map_revClampPath_eq_map_clampPath {P : Measure OrderedZPath} (T : ℝ≥0)
    (h0_can : ∀ᵐ w ∂P, w 0 = canonicalLabel (unlabelConfig (w 0)))
    (hBox : ∀ᵐ w ∂P, ∃ n : ℕ, 1 ≤ n ∧
      ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        unlabelConfig (w t) ∈ configDensityBox n ∧ IsLocallyFiniteOrderedSeq (w t))
    (hrev : P.map (unlabelReverse T) = P.map (unlabelRestrict T)) :
    P.map (revClampPath T) = P.map (clampPath T) := by
  obtain ⟨l_path, hl_meas, _, hl_inv⟩ := exists_measurable_pathLabelInverse
  have hclamp_ae : (fun w ↦ l_path (unlabelRestrict T w)) =ᵐ[P] clampPath T := by
    filter_upwards [h0_can, hBox] with w hw0 ⟨n, hn1, hwn⟩
    have hmem : clampPath T w ∈ orderedZPathCanonicalSet := by
      refine mem_orderedZPathCanonicalSet_of_densityBox ?_ ?_ (fun _ ↦ ⟨n, hn1, fun t _ ↦ ?_⟩)
      · simpa [clampPath_apply] using (hwn 0 ⟨le_rfl, zero_le⟩).2
      · simpa [clampPath_apply] using hw0
      · exact hwn (min t T) ⟨zero_le, min_le_right _ _⟩
    simpa [unlabelRestrict_def, clampPath_apply] using hl_inv (clampPath T w) hmem
  have hrev_ae : (fun w ↦ l_path (unlabelReverse T w)) =ᵐ[P] revClampPath T := by
    filter_upwards [hBox] with w ⟨n, hn1, hwn⟩
    have hT_lf : IsLocallyFiniteOrderedSeq (w T) := (hwn T ⟨zero_le, le_rfl⟩).2
    have hmem : revClampPath T w ∈ orderedZPathCanonicalSet := by
      refine mem_orderedZPathCanonicalSet_of_densityBox ?_ ?_ (fun _ ↦ ⟨n, hn1, fun t _ ↦ ?_⟩)
      · exact isLocallyFiniteOrderedSeq_revClampPath_of T (by simpa using hT_lf)
      · ext i
        rw [unlabelConfig_revClampPath, unlabelReverse_apply]
        simp only [min_eq_left (zero_le (a := T)), tsub_zero, revClampPath_apply]
        exact (canonicalLabel_unlabelConfig_eq_shift hT_lf i).symm
      · rw [unlabelConfig_revClampPath, unlabelReverse_apply]
        have ht_in : T - min t T ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, tsub_le_self⟩
        exact ⟨(hwn _ ht_in).1, isLocallyFiniteOrderedSeq_revClampPath_of T (hwn _ ht_in).2⟩
    have heq_fun : unlabelReverse T w = fun t ↦ unlabelConfig (revClampPath T w t) :=
      funext fun t ↦ (unlabelConfig_revClampPath T w t).symm
    rw [heq_fun]
    exact hl_inv (revClampPath T w) hmem
  calc
    P.map (revClampPath T)
      = P.map (l_path ∘ unlabelReverse T) := Measure.map_congr hrev_ae.symm
    _ = (P.map (unlabelReverse T)).map l_path :=
        (Measure.map_map hl_meas (measurable_unlabelReverse T)).symm
    _ = (P.map (unlabelRestrict T)).map l_path := by rw [hrev]
    _ = P.map (l_path ∘ unlabelRestrict T) :=
        Measure.map_map hl_meas (measurable_unlabelRestrict T)
    _ = P.map (clampPath T) := Measure.map_congr hclamp_ae

end CanonicalShiftAndClamp

/-! ### 3. Future-Increment Independence for Filtered Pre-Brownian Families -/

section FutureIncrements

private lemma indep_prod_of_indep_filtration {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    {X : Ω → α} {Y : Ω → β} (hXm : Measurable[m₂] X) (hYm : Measurable[mΩ] Y)
    (hX_ind : Indep (MeasurableSpace.comap X inferInstance) m₁ P)
    (hY_ind : Indep (MeasurableSpace.comap Y inferInstance) m₂ P) :
    Indep (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) m₁ P := by
  let p₁ : Set (Set Ω) :=
    { S | ∃ (A : Set α) (B : Set β), MeasurableSet A ∧ MeasurableSet B ∧
      S = X ⁻¹' A ∩ Y ⁻¹' B }
  let p₂ : Set (Set Ω) := { A | MeasurableSet[m₁] A }
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    ext ω; simp [and_left_comm, and_assoc]
  have hp₂_pi : IsPiSystem p₂ := fun _ h₁ _ h₂ _ ↦ h₁.inter h₂
  have hgen₁ : MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance =
      MeasurableSpace.generateFrom p₁ := by
    have hprod :
        MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) (inferInstance : MeasurableSpace (α × β)) =
        MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap Y inferInstance := by
      change MeasurableSpace.comap (fun ω ↦ (X ω, Y ω))
        (MeasurableSpace.comap Prod.fst inferInstance ⊔
          MeasurableSpace.comap Prod.snd inferInstance) = _
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      rfl
    rw [hprod]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro s hs
        rcases hs with ⟨A, hA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, Set.univ, hA, MeasurableSet.univ, by ext ω; simp⟩
      · intro s hs
        rcases hs with ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ω; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, B, hA, hB, rfl⟩
      have hA' : MeasurableSet[MeasurableSpace.comap X inferInstance ⊔
          MeasurableSpace.comap Y inferInstance] (X ⁻¹' A) :=
        MeasurableSpace.le_def.mp le_sup_left _ ⟨A, hA, rfl⟩
      have hB' : MeasurableSet[MeasurableSpace.comap X inferInstance ⊔
          MeasurableSpace.comap Y inferInstance] (Y ⁻¹' B) :=
        MeasurableSpace.le_def.mp le_sup_right _ ⟨B, hB, rfl⟩
      exact hA'.inter hB'
  have hgen₂ : m₁ = MeasurableSpace.generateFrom p₂ :=
    (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm
  have hle₁ : MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance ≤ mΩ :=
    (Measurable.prodMk (hXm.mono hm₂ le_rfl) hYm).comap_le
  refine IndepSets.indep hle₁ (hm₁.trans hm₂) hp₁_pi hp₂_pi hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ C ⟨A, B, hA, hB, rfl⟩ hC
  have hXA_m₂ : MeasurableSet[m₂] (X ⁻¹' A) := hXm hA
  have hC_m₂ : MeasurableSet[m₂] C := hm₁ C hC
  have hYB_ind : ∀ D : Set Ω, MeasurableSet[m₂] D → P (Y ⁻¹' B ∩ D) = P (Y ⁻¹' B) * P D :=
    fun D hD ↦ (Indep_iff _ _ _).mp hY_ind (Y ⁻¹' B) D ⟨B, hB, rfl⟩ hD
  have hXA_ind : P (X ⁻¹' A ∩ C) = P (X ⁻¹' A) * P C :=
    (Indep_iff _ _ _).mp hX_ind (X ⁻¹' A) C ⟨A, hA, rfl⟩ hC
  have h1 : P (X ⁻¹' A ∩ Y ⁻¹' B ∩ C) = P (Y ⁻¹' B ∩ (X ⁻¹' A ∩ C)) := by
    congr 1; ext ω; simp only [mem_inter_iff]; tauto
  have h2 : P (X ⁻¹' A ∩ Y ⁻¹' B) = P (Y ⁻¹' B ∩ X ⁻¹' A) := by
    congr 1; ext ω; simp only [mem_inter_iff]; tauto
  rw [h1, hYB_ind _ (hXA_m₂.inter hC_m₂), hXA_ind, h2, hYB_ind _ hXA_m₂, mul_assoc]

private lemma indep_monotoneGridIncrements {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) :
    ∀ (n : ℕ) (s : Fin (n + 1) → ℝ≥0), Monotone s →
      Indep (MeasurableSpace.comap
        (fun ω (k : Fin n) (i : ι) ↦ B i (T + s k.succ) ω - B i (T + s k.castSucc) ω)
        inferInstance) (ℱ T) P
  | 0, s, _ => by
      have _ := hB.1
      rw [Indep_iff]
      intro A C hA _
      rcases hA with ⟨E, _, rfl⟩
      have huniv_or_empty : (fun ω (k : Fin 0) (i : ι) ↦
          B i (T + s k.succ) ω - B i (T + s k.castSucc) ω) ⁻¹' E = ∅ ∨
          (fun ω (k : Fin 0) (i : ι) ↦
          B i (T + s k.succ) ω - B i (T + s k.castSucc) ω) ⁻¹' E = Set.univ := by
        by_cases h0 : (fun (k : Fin 0) (_ : ι) ↦ (0 : ℝ)) ∈ E
        · right; ext ω
          have heq : (fun (k : Fin 0) (i : ι) ↦
              B i (T + s k.succ) ω - B i (T + s k.castSucc) ω) = fun k _ ↦ 0 :=
            funext fun k ↦ Fin.elim0 k
          simp only [mem_preimage, mem_univ, iff_true]
          rw [heq]; exact h0
        · left; ext ω
          have heq : (fun (k : Fin 0) (i : ι) ↦
              B i (T + s k.succ) ω - B i (T + s k.castSucc) ω) = fun k _ ↦ 0 :=
            funext fun k ↦ Fin.elim0 k
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rw [heq]; exact h0
      rcases huniv_or_empty with h | h <;> rw [h] <;> simp
  | n + 1, s, hs => by
      have _ := hB.1
      let sPrev : Fin (n + 1) → ℝ≥0 := fun j ↦ s j.castSucc
      have hsPrev : Monotone sPrev := fun a b hab ↦ hs (Fin.castSucc_le_castSucc_iff.mpr hab)
      have ih := indep_monotoneGridIncrements hB T n sPrev hsPrev
      let X : Ω → Fin n → ι → ℝ :=
        fun ω k i ↦ B i (T + sPrev k.succ) ω - B i (T + sPrev k.castSucc) ω
      let Y : Ω → ι → ℝ :=
        fun ω i ↦ B i (T + s (Fin.last (n + 1))) ω - B i (T + s (Fin.last n).castSucc) ω
      have hXm : Measurable[ℱ (T + s (Fin.last n).castSucc)] X := by
        refine @Measurable.of_eval _ _ _ (ℱ _) _ _ fun k ↦
          @Measurable.of_eval _ _ _ (ℱ _) _ _ fun i ↦ ?_
        have h1 : T + sPrev k.succ ≤ T + s (Fin.last n).castSucc :=
          add_le_add_right (hs (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))) T
        have h2 : T + sPrev k.castSucc ≤ T + s (Fin.last n).castSucc :=
          add_le_add_right (hs (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))) T
        exact ((hB.2.2.1 i _).mono (ℱ.mono h1) le_rfl).sub
          ((hB.2.2.1 i _).mono (ℱ.mono h2) le_rfl)
      have hYm : Measurable[mΩ] Y :=
        @Measurable.of_eval _ _ _ mΩ _ _ fun i ↦
          ((hB.2.2.1 i _).mono (ℱ.le _) le_rfl).sub
            ((hB.2.2.1 i _).mono (ℱ.le _) le_rfl)
      have hle_step : T + s (Fin.last n).castSucc ≤ T + s (Fin.last (n + 1)) :=
        add_le_add_right (hs (Fin.le_last _)) T
      have hY_ind : Indep (MeasurableSpace.comap Y inferInstance)
          (ℱ (T + s (Fin.last n).castSucc)) P := (hB.2.2.2 hle_step).2
      have hpair := indep_prod_of_indep_filtration
        (ℱ.mono le_self_add) (ℱ.le _) hXm hYm ih hY_ind
      let Ψ : (Fin n → ι → ℝ) × (ι → ℝ) → Fin (n + 1) → ι → ℝ :=
        fun p k ↦ Fin.lastCases p.2 p.1 k
      have hΨ : Measurable Ψ := Measurable.of_eval fun k ↦
        Fin.lastCases
          (by
            have heq : (fun c : (Fin n → ι → ℝ) × (ι → ℝ) ↦ Ψ c (Fin.last n)) = Prod.snd :=
              funext fun p ↦ by simp [Ψ]
            rw [heq]; exact measurable_snd)
          (fun j ↦ by
            have heq : (fun c : (Fin n → ι → ℝ) × (ι → ℝ) ↦ Ψ c j.castSucc) =
                (fun f : Fin n → ι → ℝ ↦ f j) ∘ Prod.fst :=
              funext fun p ↦ by simp [Ψ]
            rw [heq]; exact (measurable_pi_apply j).comp measurable_fst) k
      have hcomp : (fun ω (k : Fin (n + 1)) (i : ι) ↦
          B i (T + s k.succ) ω - B i (T + s k.castSucc) ω) =
          Ψ ∘ fun ω ↦ (X ω, Y ω) := by
        ext ω k i
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [Ψ, Y, Fin.succ_last]
        · simp [Ψ, X, sPrev]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_left hpair (MeasurableSpace.comap_mono hΨ.comap_le)

/-- **Future-increment independence for filtered pre-Brownian families**: under
`IsFilteredIndepPreBrownian ℱ B P`, for every horizon `T : ℝ≥0`, the entire future increment
process `ω ↦ ((i, s) ↦ B i (T + s) ω - B i T ω)` is independent of `ℱ T`. -/
theorem indep_futureIncrements_of_isFilteredIndepPreBrownian {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (fun ω (i : ι) (s : ℝ≥0) ↦ B i (T + s) ω - B i T ω) inferInstance) (ℱ T) P := by
  classical
  have _ := hB.1
  let Y : Ω → ι → ℝ≥0 → ℝ := fun ω i s ↦ B i (T + s) ω - B i T ω
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun s ↦
      ((hB.2.2.1 i (T + s)).mono (ℱ.le _) le_rfl).sub ((hB.2.2.1 i T).mono (ℱ.le _) le_rfl)
  have hfin : ∀ (J : Finset ℝ≥0),
      Indep (MeasurableSpace.comap (fun ω (t : J) (i : ι) ↦ Y ω i t.1) inferInstance) (ℱ T) P := by
    intro J
    let K : Finset ℝ≥0 := insert 0 J
    have h0K : (0 : ℝ≥0) ∈ K := Finset.mem_insert_self 0 J
    have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨0, h0K⟩
    let n : ℕ := K.card - 1
    have hn : K.card = n + 1 := (Nat.sub_add_cancel hK_pos).symm
    let e : Fin (n + 1) ≃o K := (K.orderIsoOfFin hn)
    let s : Fin (n + 1) → ℝ≥0 := fun k ↦ (e k).1
    have hs_mono : Monotone s := fun a b hab ↦ e.monotone hab
    have hs0 : s 0 = 0 := by
      have hle : s 0 ≤ 0 := by
        let h0_pre : Fin (n + 1) := e.symm ⟨0, h0K⟩
        have h : e 0 ≤ e h0_pre := e.monotone (Fin.zero_le h0_pre)
        have hval : (e 0 : ℝ≥0) ≤ (e h0_pre : ℝ≥0) := h
        have hright : (e h0_pre : ℝ≥0) = 0 :=
          congrArg Subtype.val (e.apply_symm_apply ⟨0, h0K⟩)
        exact hright ▸ hval
      exact le_antisymm hle zero_le
    have hgrid := indep_monotoneGridIncrements hB T n s hs_mono
    let Φ : (Fin n → ι → ℝ) → (J → ι → ℝ) := fun inc t i ↦
      let idx : Fin (n + 1) := e.symm ⟨t.1, Finset.mem_insert_of_mem t.2⟩
      ∑ k : Fin n, if k.1 < idx.1 then inc k i else 0
    have hΦ : Measurable Φ :=
      Measurable.of_eval fun t : J ↦ Measurable.of_eval fun i : ι ↦
        Finset.measurable_sum Finset.univ fun (k : Fin n) _ ↦ by
          by_cases hk : k.1 < (e.symm ⟨t.1, Finset.mem_insert_of_mem t.2⟩).1
          · simpa only [hk, ite_true] using
              (show Measurable fun inc : Fin n → ι → ℝ ↦ inc k i from
                (measurable_pi_apply i).comp (measurable_pi_apply k))
          · simpa only [hk, ite_false] using
              (measurable_const : Measurable fun _ : Fin n → ι → ℝ ↦ (0 : ℝ))
    have htel : ∀ (m : ℕ) (hm : m ≤ n) (ω : Ω) (i : ι),
        (∑ k : Fin n, if k.1 < m then B i (T + s k.succ) ω - B i (T + s k.castSucc) ω else 0) =
          B i (T + s ⟨m, by omega⟩) ω - B i (T + s 0) ω := by
      intro m
      induction m with
      | zero =>
          intro _ ω i
          simp
      | succ m ih =>
          intro hm ω i
          let km : Fin n := ⟨m, by omega⟩
          have hsplit : ∀ k : Fin n,
              (if k.1 < m + 1 then B i (T + s k.succ) ω - B i (T + s k.castSucc) ω else 0) =
              (if k.1 < m then B i (T + s k.succ) ω - B i (T + s k.castSucc) ω else 0) +
              (if k = km then
                B i (T + s k.succ) ω - B i (T + s k.castSucc) ω else 0) := fun k ↦ by
            by_cases hk1 : k.1 < m
            · have hk2 : k.1 < m + 1 := by omega
              have hk3 : k ≠ km := fun h ↦ by
                have hv : k.1 = m := congrArg Fin.val h
                omega
              simp [hk1, hk2, hk3]
            · by_cases hk3 : k = km
              · rw [hk3]
                have hlt : km.1 < m + 1 := by dsimp [km]; omega
                have hnlt : ¬ km.1 < m := by dsimp [km]; omega
                simp [hlt, hnlt]
              · have hk2 : ¬ k.1 < m + 1 := by
                  have hne : k.1 ≠ m := fun h ↦ hk3 (Fin.ext h)
                  omega
                simp [hk1, hk2, hk3]
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [ih (by omega)]
          have hsucc_eq : km.succ = ⟨m + 1, by omega⟩ := rfl
          have hcast_eq : km.castSucc = ⟨m, by omega⟩ := rfl
          rw [hsucc_eq, hcast_eq]
          ring
    have hcomp : (fun ω (t : J) (i : ι) ↦ Y ω i t.1) =
        Φ ∘ fun ω (k : Fin n) (i : ι) ↦ B i (T + s k.succ) ω - B i (T + s k.castSucc) ω := by
      ext ω t i
      dsimp only [Φ, Function.comp_apply, Y]
      set idx : Fin (n + 1) := e.symm ⟨t.1, Finset.mem_insert_of_mem t.2⟩
      rw [htel idx.1 (by omega), hs0, add_zero]
      have hst : s idx = t.1 := by
        dsimp only [s, idx]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨t.1, Finset.mem_insert_of_mem t.2⟩)
      have hidx_eq : (⟨idx.1, by omega⟩ : Fin (n + 1)) = idx := Fin.ext rfl
      rw [hidx_eq, hst]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left hgrid (MeasurableSpace.comap_mono hΦ.comap_le)
  let p₁ : Set (Set Ω) :=
    { S | ∃ (J : Finset ℝ≥0) (A : Set (J → ι → ℝ)), MeasurableSet A ∧
      S = (fun ω (t : J) (i : ι) ↦ Y ω i t.1) ⁻¹' A }
  let p₂ : Set (Set Ω) := { C | MeasurableSet[ℱ T] C }
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨J₁, A₁, hA₁, rfl⟩ _ ⟨J₂, A₂, hA₂, rfl⟩ _
    refine ⟨J₁ ∪ J₂,
      (fun f : (J₁ ∪ J₂ : Finset ℝ≥0) → ι → ℝ ↦
        fun t : J₁ ↦ f ⟨t.1, Finset.mem_union_left _ t.2⟩) ⁻¹' A₁ ∩
      (fun f : (J₁ ∪ J₂ : Finset ℝ≥0) → ι → ℝ ↦
        fun t : J₂ ↦ f ⟨t.1, Finset.mem_union_right _ t.2⟩) ⁻¹' A₂, ?_, ?_⟩
    · refine ((Measurable.of_eval fun t : J₁ ↦
          measurable_pi_apply (⟨t.1, Finset.mem_union_left _ t.2⟩ :
            (J₁ ∪ J₂ : Finset ℝ≥0))) hA₁).inter
        ((Measurable.of_eval fun t : J₂ ↦
          measurable_pi_apply (⟨t.1, Finset.mem_union_right _ t.2⟩ :
            (J₁ ∪ J₂ : Finset ℝ≥0))) hA₂)
    · ext ω; simp
  have hp₂_pi : IsPiSystem p₂ := fun _ h₁ _ h₂ _ ↦ h₁.inter h₂
  have hgen₁ : MeasurableSpace.comap Y inferInstance = MeasurableSpace.generateFrom p₁ := by
    apply le_antisymm
    · change MeasurableSpace.comap Y
        (⨆ i : ι, MeasurableSpace.comap (fun f : ι → ℝ≥0 → ℝ ↦ f i) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun i ↦ ?_
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (fun ω ↦ Y ω i)
        (⨆ t : ℝ≥0, MeasurableSpace.comap (fun g : ℝ≥0 → ℝ ↦ g t) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ ?_
      rw [MeasurableSpace.comap_comp]
      intro S hS
      rcases hS with ⟨E, hE, rfl⟩
      let t₀ : ({t} : Finset ℝ≥0) := ⟨t, Finset.mem_singleton_self t⟩
      have hEval_t : Measurable (fun f : ({t} : Finset ℝ≥0) → ι → ℝ ↦ f t₀ i) :=
        (measurable_pi_apply i).comp (measurable_pi_apply t₀)
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨{t}, (fun f : ({t} : Finset ℝ≥0) → ι → ℝ ↦ f t₀ i) ⁻¹' E, hEval_t hE, by ext ω; simp [t₀]⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨J, A, hA, rfl⟩
      let πJ : (ι → ℝ≥0 → ℝ) → (J → ι → ℝ) := fun f t i ↦ f i t.1
      have hπJ : Measurable πJ :=
        Measurable.of_eval fun t : J ↦ Measurable.of_eval fun i : ι ↦
          (measurable_pi_apply t.1).comp (measurable_pi_apply i)
      exact ⟨πJ ⁻¹' A, hπJ hA, rfl⟩
  have hgen₂ : ℱ T = MeasurableSpace.generateFrom p₂ :=
    (@MeasurableSpace.generateFrom_measurableSet Ω (ℱ T)).symm
  refine IndepSets.indep hY_meas.comap_le (ℱ.le T) hp₁_pi hp₂_pi hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ C ⟨J, A, hA, rfl⟩ hC
  exact (Indep_iff _ _ _).mp (hfin J) _ C ⟨A, hA, rfl⟩ hC

end FutureIncrements

/-! ### 4. Sequential Principal-Value Drift Regularization -/

section SequentialDrift

/-- Sequentially regularized principal-value logarithmic interaction drift at `(s, i)`, agreeing
with the continuous-radius principal-value limit on locally finite configurations whenever the
latter converges. -/
@[expose] def dysonFullDriftNat (s : OrderedZSeq) (i : ℤ) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    limUnder atTop fun N : ℕ ↦
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0

/-- Definitional unfolding of `dysonFullDriftNat`. -/
theorem dysonFullDriftNat_def (s : OrderedZSeq) (i : ℤ) :
    dysonFullDriftNat s i =
      limUnder atTop fun n : ℕ ↦
        limUnder atTop fun N : ℕ ↦
          ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0 := rfl

/-- Borel measurability of `s ↦ dysonFullDriftNat s i` on `OrderedZSeq`. -/
@[fun_prop]
theorem measurable_dysonFullDriftNat (i : ℤ) :
    Measurable (fun s : OrderedZSeq ↦ dysonFullDriftNat s i) := by
  have hcoord : ∀ j : ℤ, Measurable (fun s : OrderedZSeq ↦ s.1 j) := fun j ↦
    (continuous_apply j).measurable.comp continuous_subtype_val.measurable
  refine (StronglyMeasurable.limUnder fun n : ℕ ↦
    StronglyMeasurable.limUnder fun N : ℕ ↦ ?_).measurable
  refine (Finset.measurable_sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun j _ ↦ ?_).stronglyMeasurable
  by_cases hji : j = i
  · simp [hji]
  · have hset : MeasurableSet { s : OrderedZSeq | j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) } := by
      simp only [hji, ne_eq, not_false_eq_true, true_and]
      exact measurableSet_lt
        (continuous_abs.measurable.comp ((hcoord i).sub (hcoord j))) measurable_const
    exact (((hcoord i).sub (hcoord j)).inv).ite hset measurable_const

private lemma innerLimit_eq_tsum_of_isLocallyFinite {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) (i : ℤ) (n : ℕ) :
    (limUnder atTop fun N : ℕ ↦
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0) =
      ∑' j : ℤ, if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0 := by
  rw [isLocallyFiniteOrderedSeq_iff] at hs
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs.1 (s.1 i + (n : ℝ)))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hs.2 (s.1 i - (n : ℝ)))
  let N₀ : ℕ := max M₁.natAbs M₂.natAbs
  have hzero_out : ∀ (N : ℕ), N₀ ≤ N → ∀ j : ℤ, j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
      (if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0) = 0 := by
    intro N hN j hj
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    have hnot : ¬ |s.1 i - s.1 j| < (n : ℝ) := by
      rcases hj with hlt | hgt
      · have hjM₂ : j ≤ M₂ := by omega
        have hsj := hM₂ j hjM₂
        rw [abs_lt]; push Not; intro _; linarith
      · have hjM₁ : M₁ ≤ j := by omega
        have hsj := hM₁ j hjM₁
        rw [abs_lt]; push Not; intro h1; linarith
    simp [hnot]
  have hev : ∀ᶠ N : ℕ in atTop,
      (∑' j : ℤ, if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0 :=
    Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ tsum_eq_sum (hzero_out N hN)⟩
  exact (tendsto_const_nhds.congr' hev).limUnder_eq

/-- Shift equivariance of `dysonFullDriftNat` on locally finite ordered sequences. -/
theorem dysonFullDriftNat_shift (k : ℤ) {s : OrderedZSeq} (hs : IsLocallyFiniteOrderedSeq s)
    (i : ℤ) :
    dysonFullDriftNat ⟨fun j ↦ s.1 (j + k), fun _ _ h ↦ s.2 (by omega)⟩ i =
      dysonFullDriftNat s (i + k) := by
  let sk : OrderedZSeq := ⟨fun j ↦ s.1 (j + k), fun _ _ h ↦ s.2 (by omega)⟩
  have hsk : IsLocallyFiniteOrderedSeq sk := by
    rw [isLocallyFiniteOrderedSeq_iff] at hs ⊢
    refine ⟨Filter.tendsto_atTop.mpr fun b ↦ ?_, Filter.tendsto_atBot.mpr fun b ↦ ?_⟩
    · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs.1 b)
      exact Filter.eventually_atTop.mpr ⟨M - k, fun j hj ↦ hM (j + k) (by omega)⟩
    · obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hs.2 b)
      exact Filter.eventually_atBot.mpr ⟨M - k, fun j hj ↦ hM (j + k) (by omega)⟩
  change dysonFullDriftNat sk i = dysonFullDriftNat s (i + k)
  rw [dysonFullDriftNat_def, dysonFullDriftNat_def]
  congr 1; ext n
  rw [innerLimit_eq_tsum_of_isLocallyFinite hsk i n,
    innerLimit_eq_tsum_of_isLocallyFinite hs (i + k) n]
  refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq fun j : ℤ ↦
    if j ≠ i + k ∧ |s.1 (i + k) - s.1 j| < (n : ℝ) then (s.1 (i + k) - s.1 j)⁻¹ else 0)
  congr 1; ext j
  exact if_congr (by simp [sk]) rfl rfl

/-- Agreement of `dysonFullDriftNat s i` with any convergent continuous-radius principal-value
limit on a locally finite sequence `s : OrderedZSeq`. -/
theorem dysonFullDriftNat_eq_of_isLocallyFinite_of_tendsto {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) {i : ℤ} {L : ℝ}
    (hL : Tendsto (fun r : ℝ ↦ ∑' j : ℤ,
      if j ≠ i ∧ |s.1 i - s.1 j| < r then (s.1 i - s.1 j)⁻¹ else 0) atTop (𝓝 L)) :
    dysonFullDriftNat s i = L := by
  rw [dysonFullDriftNat_def]
  have heq : (fun n : ℕ ↦ limUnder atTop fun N : ℕ ↦
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0) =
      fun n : ℕ ↦ ∑' j : ℤ,
        if j ≠ i ∧ |s.1 i - s.1 j| < (n : ℝ) then (s.1 i - s.1 j)⁻¹ else 0 :=
    funext fun n ↦ innerLimit_eq_tsum_of_isLocallyFinite hs i n
  rw [heq]
  exact (hL.comp tendsto_natCast_atTop_atTop).limUnder_eq

end SequentialDrift

/-! ### 5. Shifted Lyons–Zheng Decomposition for Reversible Infinite Diffusions -/

section LyonsZhengDecomposition

private lemma measurable_drift_eval {b : OrderedZSeq → ℤ → ℝ}
    (hb : ∀ i : ℤ, Measurable (fun s ↦ b s i)) (i : ℤ) :
    Measurable (fun p : OrderedZPath × ℝ ↦ b (p.1 p.2.toNNReal) i) :=
  (hb i).comp (continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd))).measurable

private def martingaleFunctional (b : OrderedZSeq → ℤ → ℝ) (i : ℤ) (t : ℝ≥0)
    (w : OrderedZPath) : ℝ :=
  (w t).1 i - (w 0).1 i - ∫ u in (0 : ℝ)..(t : ℝ), b (w u.toNNReal) i

private lemma measurable_martingaleFunctional {b : OrderedZSeq → ℤ → ℝ}
    (hb : ∀ i : ℤ, Measurable (fun s ↦ b s i)) (i : ℤ) (t : ℝ≥0) :
    Measurable (martingaleFunctional b i t) := by
  have hcoord : ∀ s : ℝ≥0, Measurable (fun w : OrderedZPath ↦ (w s).1 i) := fun s ↦
    ((continuous_apply (A := fun _ : ℤ ↦ ℝ) i).comp
      (continuous_subtype_val.comp (continuous_eval_const s))).measurable
  have hint_eq : (fun w : OrderedZPath ↦ ∫ u in (0 : ℝ)..(t : ℝ), b (w u.toNNReal) i) =
      fun w ↦ ∫ u, b (w u.toNNReal) i ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) := funext fun w ↦
    intervalIntegral.integral_of_le t.coe_nonneg
  have hint_meas : Measurable (fun w : OrderedZPath ↦
      ∫ u in (0 : ℝ)..(t : ℝ), b (w u.toNNReal) i) := by
    rw [hint_eq]
    exact (measurable_drift_eval hb i).stronglyMeasurable.integral_prod_right'.measurable
  exact ((hcoord t).sub (hcoord 0)).sub hint_meas

private lemma martingaleFunctional_clampPath (b : OrderedZSeq → ℤ → ℝ) (T : ℝ≥0) (i : ℤ)
    {t : ℝ≥0} (ht : t ≤ T) (w : OrderedZPath) :
    martingaleFunctional b i t (clampPath T w) = martingaleFunctional b i t w := by
  dsimp only [martingaleFunctional]
  rw [clampPath_apply, clampPath_apply, min_eq_left ht, min_eq_left (zero_le (a := T))]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu
  have hu_le : u.toNNReal ≤ T := by
    change (u.toNNReal : ℝ) ≤ (T : ℝ)
    rw [Real.coe_toNNReal u hu.1]
    exact hu.2.trans (NNReal.coe_le_coe.mpr ht)
  rw [clampPath_apply, min_eq_left hu_le]

private lemma measurableSet_intervalIntegrable_drift {b : OrderedZSeq → ℤ → ℝ}
    (hb : ∀ i : ℤ, Measurable (fun s ↦ b s i)) (i : ℤ) (T : ℝ≥0) :
    MeasurableSet { w : OrderedZPath |
      IntervalIntegrable (fun u : ℝ ↦ b (w u.toNNReal) i) volume 0 (T : ℝ) } := by
  have heq : { w : OrderedZPath |
        IntervalIntegrable (fun u : ℝ ↦ b (w u.toNNReal) i) volume 0 (T : ℝ) } =
      { w : OrderedZPath |
        ∫⁻ u, ‖b (w u.toNNReal) i‖ₑ ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) < ⊤ } := by
    ext w
    simp only [mem_ofPred_eq, IntervalIntegrable, IntegrableOn, Integrable, HasFiniteIntegral]
    have hsm : AEStronglyMeasurable (fun u : ℝ ↦ b (w u.toNNReal) i)
        (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
      ((hb i).comp (w.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
    simp [hsm]
  rw [heq]
  have hlint_meas : Measurable (fun w : OrderedZPath ↦
      ∫⁻ u, ‖b (w u.toNNReal) i‖ₑ ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :=
    (measurable_drift_eval hb i).eNorm.lintegral_prod_right'
  exact measurableSet_lt hlint_meas measurable_const

private lemma isIndepPreBrownian_of_map_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B₁ B₂ : ℤ → ℝ≥0 → Ω → ℝ}
    (hB₁ : IsIndepPreBrownian B₁ P)
    (hB₁_m : Measurable (fun ω i t ↦ B₁ i t ω))
    (hB₂_m : Measurable (fun ω i t ↦ B₂ i t ω))
    (hLaw : P.map (fun ω i t ↦ B₂ i t ω) = P.map (fun ω i t ↦ B₁ i t ω)) :
    IsIndepPreBrownian B₂ P := by
  have _ := hB₁.1
  refine ⟨hB₁.1, fun i ↦ ⟨fun I ↦ ?_⟩, ?_⟩
  · have h1 := (hB₁.coord i).hasLaw I
    let πI : (ℤ → ℝ≥0 → ℝ) → (I → ℝ) := fun f t ↦ f i t.1
    have hπI : Measurable πI :=
      Measurable.of_eval fun t : I ↦ (measurable_pi_apply t.1).comp (measurable_pi_apply i)
    refine ⟨(hπI.comp hB₂_m).aemeasurable, ?_⟩
    calc
      P.map (fun ω ↦ I.restrict fun x ↦ B₂ i x ω)
        = (P.map (fun ω j t ↦ B₂ j t ω)).map πI := (Measure.map_map hπI hB₂_m).symm
      _ = (P.map (fun ω j t ↦ B₁ j t ω)).map πI := by rw [hLaw]
      _ = P.map (fun ω ↦ I.restrict fun x ↦ B₁ i x ω) := Measure.map_map hπI hB₁_m
      _ = BrownianReal.projectiveFamily I := h1.map_eq
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hB₁.iIndepFun) S hsets
    have hpi_meas : MeasurableSet (Set.pi (S : Set ℤ) sets) :=
      MeasurableSet.pi S.countable_toSet fun i hi ↦ hsets i hi
    have hpre_eq : ∀ (B : ℤ → ℝ≥0 → Ω → ℝ),
        (⋂ i ∈ S, (fun ω t ↦ B i t ω) ⁻¹' sets i) =
          (fun ω i t ↦ B i t ω) ⁻¹' Set.pi (S : Set ℤ) sets := fun B ↦ by
      ext ω; simp
    have hcoord_eq : ∀ i ∈ S,
        P ((fun ω t ↦ B₁ i t ω) ⁻¹' sets i) = P ((fun ω t ↦ B₂ i t ω) ⁻¹' sets i) := by
      intro i hi
      have hm_i : MeasurableSet ((fun f : ℤ → ℝ≥0 → ℝ ↦ f i) ⁻¹' sets i) :=
        (measurable_pi_apply i) (hsets i hi)
      rw [show (fun ω t ↦ B₁ i t ω) ⁻¹' sets i =
            (fun ω j t ↦ B₁ j t ω) ⁻¹' ((fun f : ℤ → ℝ≥0 → ℝ ↦ f i) ⁻¹' sets i) from rfl,
        ← Measure.map_apply hB₁_m hm_i, ← hLaw, Measure.map_apply hB₂_m hm_i]
      rfl
    rw [hpre_eq B₂, ← Measure.map_apply hB₂_m hpi_meas, hLaw,
      Measure.map_apply hB₁_m hpi_meas, ← hpre_eq B₁, h1]
    exact Finset.prod_congr rfl hcoord_eq

/-- **Shifted Lyons–Zheng forward/backward Brownian decomposition for reversible infinite
diffusions**: under standard Lean axioms, any time-reversible filtered ordered diffusion on
`OrderedZPath` driven by a shift-equivariant Borel drift `b` and
`IsIndepBrownian`/`IsFilteredIndepPreBrownian` Brownian family `B_fwd` carries a backward
`IsIndepBrownian` family `B_bwd` and a measurable net-flux shift `K : OrderedZPath → ℤ`
representing every particle increment on `[0, T]`. -/
theorem exists_lyonsZheng_of_reversible_isde
    {P : Measure OrderedZPath} {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)}
    {B_fwd : ℤ → ℝ≥0 → OrderedZPath → ℝ} {b : OrderedZSeq → ℤ → ℝ} (T : ℕ)
    (hb_meas : ∀ i : ℤ, Measurable (fun s ↦ b s i))
    (hb_shift : ∀ (k : ℤ) (s : OrderedZSeq) (i : ℤ), IsLocallyFiniteOrderedSeq s →
      b ⟨fun j ↦ s.1 (j + k), fun _ _ h ↦ s.2 (by omega)⟩ i = b s (i + k))
    (hAdapt : ∀ i : ℤ, Adapted ℱ (fun t w ↦ (w t).1 i))
    (h0_can : ∀ᵐ w ∂P, w 0 = canonicalLabel (unlabelConfig (w 0)))
    (hBox : ∀ᵐ w ∂P, ∃ n : ℕ, 1 ≤ n ∧
      ∀ t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
        unlabelConfig (w t) ∈ configDensityBox n ∧ IsLocallyFiniteOrderedSeq (w t))
    (hB_indep : IsIndepBrownian B_fwd P)
    (hB_filt : IsFilteredIndepPreBrownian ℱ B_fwd P)
    (hISDE : ∀ (i : ℤ) (t : ℝ≥0), t ≤ (T : ℝ≥0) → ∀ᵐ w ∂P,
      IntervalIntegrable (fun u : ℝ ↦ b (w u.toNNReal) i) volume 0 (t : ℝ) ∧
      (w t).1 i - (w 0).1 i = B_fwd i t w + ∫ u in (0 : ℝ)..(t : ℝ), b (w u.toNNReal) i)
    (hrev : P.map (unlabelReverse (T : ℝ≥0)) = P.map (unlabelRestrict (T : ℝ≥0))) :
    ∃ (B_bwd : ℤ → ℝ≥0 → OrderedZPath → ℝ) (K : OrderedZPath → ℤ),
      IsIndepBrownian B_bwd P ∧
      Measurable K ∧
      ∀ᵐ w ∂P, ∀ (j : ℤ) (t u : ℝ≥0), t ≤ T → u ≤ T →
        (w t).1 j - (w u).1 j =
          (1 / 2 : ℝ) * ((B_fwd j t w - B_fwd j u w) +
            (B_bwd (j + K w) ((T : ℝ≥0) - t) w - B_bwd (j + K w) ((T : ℝ≥0) - u) w)) := by
  have _ : IsProbabilityMeasure P := hB_indep.1.1
  let K : OrderedZPath → ℤ := fun w ↦ -canonicalShift (w (T : ℝ≥0))
  have hK_meas : Measurable K :=
    measurable_neg.comp
      (measurable_canonicalShift.comp (continuous_eval_const (T : ℝ≥0)).measurable)
  let B_bwd : ℤ → ℝ≥0 → OrderedZPath → ℝ := fun i t w ↦
    if t ≤ (T : ℝ≥0) then
      martingaleFunctional b i t (revClampPath (T : ℝ≥0) w)
    else
      martingaleFunctional b i (T : ℝ≥0) (revClampPath (T : ℝ≥0) w) +
        (B_fwd i t w - B_fwd i (T : ℝ≥0) w)
  have hMapEq : P.map (revClampPath (T : ℝ≥0)) = P.map (clampPath (T : ℝ≥0)) :=
    map_revClampPath_eq_map_clampPath (T : ℝ≥0) h0_can hBox hrev
  have hB_fwd_meas : Measurable (fun w i t ↦ B_fwd i t w) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
      (hB_filt.2.2.1 i t).mono (ℱ.le t) le_rfl
  have hB_bwd_meas : Measurable (fun w i t ↦ B_bwd i t w) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦ ?_
    dsimp only [B_bwd]
    by_cases ht : t ≤ (T : ℝ≥0)
    · simp only [ht, ite_true]
      exact (measurable_martingaleFunctional hb_meas i t).comp
        (measurable_revClampPath (T : ℝ≥0))
    · simp only [ht, ite_false]
      exact ((measurable_martingaleFunctional hb_meas i (T : ℝ≥0)).comp
          (measurable_revClampPath (T : ℝ≥0))).add
        (((hB_filt.2.2.1 i t).mono (ℱ.le t) le_rfl).sub
          ((hB_filt.2.2.1 i (T : ℝ≥0)).mono (ℱ.le (T : ℝ≥0)) le_rfl))
  -- Step A: Simultaneous a.s. agreement of `martingaleFunctional b` with `B_fwd` on `[0, T]`.
  have hAllAgree : ∀ᵐ w ∂P, ∀ i : ℤ,
      IntervalIntegrable (fun u : ℝ ↦ b (w u.toNNReal) i) volume 0 (T : ℝ) ∧
      ∀ t : ℝ≥0, t ≤ (T : ℝ≥0) → martingaleFunctional b i t w = B_fwd i t w := by
    rw [ae_all_iff]
    intro i
    have hrat_ae : ∀ᵐ w ∂P, ∀ ab : ℕ × ℕ,
        martingaleFunctional b i (min (ratTime ab) (T : ℝ≥0)) w =
          B_fwd i (min (ratTime ab) (T : ℝ≥0)) w := by
      rw [ae_all_iff]
      intro ab
      filter_upwards [hISDE i (min (ratTime ab) (T : ℝ≥0)) (min_le_right _ _)] with w hw
      dsimp only [martingaleFunctional]
      linarith [hw.2]
    filter_upwards [hISDE i (T : ℝ≥0) le_rfl, hB_indep.ae_continuous i, hrat_ae]
      with w hwT hcontB hrat
    refine ⟨by simpa using hwT.1, fun t ht ↦ ?_⟩
    have hIntOn : IntegrableOn (fun u : ℝ ↦ b (w u.toNNReal) i)
        (Set.uIcc (0 : ℝ) (T : ℝ)) volume := by
      rw [Set.uIcc_of_le (Nat.cast_nonneg T)]
      exact (by simpa using hwT.1.1 :
        IntegrableOn (fun u : ℝ ↦ b (w u.toNNReal) i) (Set.Ioc 0 (T : ℝ)) volume).congr_set_ae
          Ioc_ae_eq_Icc.symm
    have hcontInt : ContinuousOn
        (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, b (w u.toNNReal) i) (Set.uIcc (0 : ℝ) (T : ℝ)) :=
      intervalIntegral.continuousOn_primitive_interval hIntOn
    have hcontM : ContinuousOn (fun s : ℝ≥0 ↦ martingaleFunctional b i s w)
        (Set.Icc (0 : ℝ≥0) (T : ℝ≥0)) := by
      have h1 : ContinuousOn (fun s : ℝ≥0 ↦ (w s).1 i - (w 0).1 i) (Set.Icc 0 (T : ℝ≥0)) :=
        (((continuous_apply i).comp (continuous_subtype_val.comp w.continuous)).sub
          continuous_const).continuousOn
      have h2 : ContinuousOn (fun s : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(s : ℝ), b (w u.toNNReal) i)
          (Set.Icc (0 : ℝ≥0) (T : ℝ≥0)) :=
        hcontInt.comp NNReal.continuous_coe.continuousOn fun s hs ↦ by
          rw [Set.uIcc_of_le (Nat.cast_nonneg T)]
          exact ⟨s.coe_nonneg, by exact_mod_cast hs.2⟩
      exact h1.sub h2
    have hcontM_cl : Continuous (fun s : ℝ≥0 ↦ martingaleFunctional b i (min s (T : ℝ≥0)) w) :=
      hcontM.comp_continuous (continuous_id.min continuous_const) fun s ↦
        ⟨zero_le, min_le_right _ _⟩
    have hcontB_cl : Continuous (fun s : ℝ≥0 ↦ B_fwd i (min s (T : ℝ≥0)) w) :=
      hcontB.comp (continuous_id.min continuous_const)
    have hagree : Set.EqOn
        (fun s : ℝ≥0 ↦ martingaleFunctional b i (min s (T : ℝ≥0)) w)
        (fun s : ℝ≥0 ↦ B_fwd i (min s (T : ℝ≥0)) w) (Set.range ratTime) := by
      rintro _ ⟨ab, rfl⟩; exact hrat ab
    have heq_t := congrFun (hcontM_cl.ext_on dense_range_ratTime hcontB_cl hagree) t
    simpa [min_eq_left ht] using heq_t
  -- Step B: Equal joint law of `B_bwd` and `B_fwd` via gluing with future increments.
  let Φ : OrderedZPath → ℤ → ℝ≥0 → ℝ := fun u i t ↦
    martingaleFunctional b i (min t (T : ℝ≥0)) u
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
      measurable_martingaleFunctional hb_meas i (min t (T : ℝ≥0))
  let X₁ : OrderedZPath → ℤ → ℝ≥0 → ℝ := Φ ∘ revClampPath (T : ℝ≥0)
  let X₂ : OrderedZPath → ℤ → ℝ≥0 → ℝ := Φ ∘ clampPath (T : ℝ≥0)
  let Y : OrderedZPath → ℤ → ℝ≥0 → ℝ := fun w i s ↦
    B_fwd i ((T : ℝ≥0) + s) w - B_fwd i (T : ℝ≥0) w
  have hX₁_ℱ : Measurable[ℱ (T : ℝ≥0)] X₁ :=
    hΦ_meas.comp (measurable_revClampPath_filtration hAdapt (T : ℝ≥0))
  have hX₂_ℱ : Measurable[ℱ (T : ℝ≥0)] X₂ :=
    hΦ_meas.comp (measurable_clampPath_filtration hAdapt (T : ℝ≥0))
  have hX₁_m : Measurable X₁ := hX₁_ℱ.mono (ℱ.le _) le_rfl
  have hX₂_m : Measurable X₂ := hX₂_ℱ.mono (ℱ.le _) le_rfl
  have hY_m : Measurable Y :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun s ↦
      ((hB_filt.2.2.1 i ((T : ℝ≥0) + s)).mono (ℱ.le _) le_rfl).sub
        ((hB_filt.2.2.1 i (T : ℝ≥0)).mono (ℱ.le _) le_rfl)
  have hY_ind : Indep (MeasurableSpace.comap Y inferInstance) (ℱ (T : ℝ≥0)) P :=
    indep_futureIncrements_of_isFilteredIndepPreBrownian hB_filt (T : ℝ≥0)
  have hInd₁ : IndepFun X₁ Y P :=
    (indep_of_indep_of_le_right hY_ind hX₁_ℱ.comap_le).symm
  have hInd₂ : IndepFun X₂ Y P :=
    (indep_of_indep_of_le_right hY_ind hX₂_ℱ.comap_le).symm
  have hX_law : P.map X₁ = P.map X₂ := by
    calc
      P.map X₁ = (P.map (revClampPath (T : ℝ≥0))).map Φ :=
        (Measure.map_map hΦ_meas (measurable_revClampPath (T : ℝ≥0))).symm
      _ = (P.map (clampPath (T : ℝ≥0))).map Φ := by rw [hMapEq]
      _ = P.map X₂ := Measure.map_map hΦ_meas (measurable_clampPath (T : ℝ≥0))
  have hPair_law : P.map (fun w ↦ (X₁ w, Y w)) = P.map (fun w ↦ (X₂ w, Y w)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX₁_m.aemeasurable hY_m.aemeasurable).mp hInd₁,
      (indepFun_iff_map_prod_eq_prod_map_map hX₂_m.aemeasurable hY_m.aemeasurable).mp hInd₂,
      hX_law]
  let glue : (ℤ → ℝ≥0 → ℝ) × (ℤ → ℝ≥0 → ℝ) → ℤ → ℝ≥0 → ℝ := fun p i t ↦
    if t ≤ (T : ℝ≥0) then p.1 i t else p.1 i (T : ℝ≥0) + p.2 i (t - (T : ℝ≥0))
  have hglue_m : Measurable glue :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦ by
      dsimp only [glue]
      by_cases ht : t ≤ (T : ℝ≥0)
      · simp only [ht, ite_true]
        exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_fst)
      · simp only [ht, ite_false]
        have h1 : Measurable (fun p : (ℤ → ℝ≥0 → ℝ) × (ℤ → ℝ≥0 → ℝ) ↦ p.1 i (T : ℝ≥0)) :=
          (measurable_pi_apply (T : ℝ≥0)).comp ((measurable_pi_apply i).comp measurable_fst)
        have h2 : Measurable (fun p : (ℤ → ℝ≥0 → ℝ) × (ℤ → ℝ≥0 → ℝ) ↦ p.2 i (t - (T : ℝ≥0))) :=
          (measurable_pi_apply (t - (T : ℝ≥0))).comp ((measurable_pi_apply i).comp measurable_snd)
        exact h1.add h2
  have hglue_bwd : (fun w i t ↦ B_bwd i t w) = glue ∘ fun w ↦ (X₁ w, Y w) := by
    ext w i t
    dsimp only [B_bwd, glue, Function.comp_apply, X₁, Φ, Y]
    by_cases ht : t ≤ (T : ℝ≥0)
    · simp [ht]
    · have hgt : (T : ℝ≥0) ≤ t := le_of_not_ge ht
      simp [ht, add_tsub_cancel_of_le hgt]
  have hglue_fwd : (glue ∘ fun w ↦ (X₂ w, Y w)) =ᵐ[P] (fun w i t ↦ B_fwd i t w) := by
    filter_upwards [hAllAgree] with w hw
    ext i t
    dsimp only [glue, Function.comp_apply, X₂, Φ, Y]
    by_cases ht : t ≤ (T : ℝ≥0)
    · simp only [ht, ite_true, min_eq_left ht]
      rw [martingaleFunctional_clampPath b (T : ℝ≥0) i ht w]
      exact (hw i).2 t ht
    · have hgt : (T : ℝ≥0) ≤ t := le_of_not_ge ht
      simp only [ht, ite_false, min_self]
      rw [martingaleFunctional_clampPath b (T : ℝ≥0) i le_rfl w, (hw i).2 (T : ℝ≥0) le_rfl,
        add_tsub_cancel_of_le hgt]
      ring
  have hLaw_eq : P.map (fun w i t ↦ B_bwd i t w) = P.map (fun w i t ↦ B_fwd i t w) := by
    calc
      P.map (fun w i t ↦ B_bwd i t w)
        = (P.map (fun w ↦ (X₁ w, Y w))).map glue := by
            rw [hglue_bwd]; exact (Measure.map_map hglue_m (hX₁_m.prodMk hY_m)).symm
      _ = (P.map (fun w ↦ (X₂ w, Y w))).map glue := by rw [hPair_law]
      _ = P.map (glue ∘ fun w ↦ (X₂ w, Y w)) := Measure.map_map hglue_m (hX₂_m.prodMk hY_m)
      _ = P.map (fun w i t ↦ B_fwd i t w) := Measure.map_congr hglue_fwd
  have hB_bwd_pre : IsIndepPreBrownian B_bwd P :=
    isIndepPreBrownian_of_map_eq hB_indep.toIsIndepPreBrownian hB_fwd_meas hB_bwd_meas hLaw_eq
  -- Step C: Almost sure sample-path continuity of `B_bwd i`.
  have hB_bwd_cont : ∀ i : ℤ, ∀ᵐ w ∂P, Continuous (B_bwd i · w) := by
    intro i
    let E_int : Set OrderedZPath :=
      { u : OrderedZPath | IntervalIntegrable (fun s : ℝ ↦ b (u s.toNNReal) i) volume 0 (T : ℝ) }
    have hE_meas : MeasurableSet E_int := by
      simpa [E_int] using measurableSet_intervalIntegrable_drift hb_meas i (T : ℝ≥0)
    have hE_clamp : P (clampPath (T : ℝ≥0) ⁻¹' E_int) = 1 := by
      have hae : ∀ᵐ w ∂P, w ∈ clampPath (T : ℝ≥0) ⁻¹' E_int := by
        filter_upwards [hAllAgree] with w hw
        change IntervalIntegrable (fun s : ℝ ↦ b ((clampPath (T : ℝ≥0) w) s.toNNReal) i)
          volume 0 (T : ℝ)
        refine (hw i).1.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (Nat.cast_nonneg T)] at hs
        have hs_le : s.toNNReal ≤ (T : ℝ≥0) := by
          change (s.toNNReal : ℝ) ≤ (T : ℝ)
          rw [Real.coe_toNNReal s hs.1.le]; exact hs.2
        rw [clampPath_apply, min_eq_left hs_le]
      have h0 : P (clampPath (T : ℝ≥0) ⁻¹' E_int)ᶜ = 0 := ae_iff.mp hae
      have hsub := measure_compl (hE_meas.preimage (measurable_clampPath (T : ℝ≥0)))
        (measure_ne_top P _)
      rw [h0, measure_univ] at hsub
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hsub.symm)
    have hE_rev : ∀ᵐ w ∂P, revClampPath (T : ℝ≥0) w ∈ E_int := by
      have hrev_one : P (revClampPath (T : ℝ≥0) ⁻¹' E_int) = 1 := by
        rw [← Measure.map_apply (measurable_revClampPath (T : ℝ≥0)) hE_meas, hMapEq,
          Measure.map_apply (measurable_clampPath (T : ℝ≥0)) hE_meas]
        exact hE_clamp
      rw [ae_iff]
      change P (revClampPath (T : ℝ≥0) ⁻¹' E_int)ᶜ = 0
      rw [measure_compl (hE_meas.preimage (measurable_revClampPath (T : ℝ≥0)))
        (measure_ne_top P _), hrev_one, measure_univ, tsub_self]
    filter_upwards [hE_rev, hB_indep.ae_continuous i] with w hw_int hcontB
    have hcontM_Icc : ContinuousOn
        (fun t : ℝ≥0 ↦ martingaleFunctional b i t (revClampPath (T : ℝ≥0) w))
        (Set.Icc (0 : ℝ≥0) (T : ℝ≥0)) := by
      have hIntOn : IntegrableOn (fun s : ℝ ↦ b ((revClampPath (T : ℝ≥0) w) s.toNNReal) i)
          (Set.uIcc (0 : ℝ) (T : ℝ)) volume := by
        rw [Set.uIcc_of_le (Nat.cast_nonneg T)]
        exact hw_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
      have h1 : ContinuousOn
          (fun t : ℝ≥0 ↦ (revClampPath (T : ℝ≥0) w t).1 i - (revClampPath (T : ℝ≥0) w 0).1 i)
          (Set.Icc (0 : ℝ≥0) (T : ℝ≥0)) :=
        (((continuous_apply i).comp
          (continuous_subtype_val.comp (revClampPath (T : ℝ≥0) w).continuous)).sub
          continuous_const).continuousOn
      have h2 : ContinuousOn
          (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), b ((revClampPath (T : ℝ≥0) w) s.toNNReal) i)
          (Set.Icc (0 : ℝ≥0) (T : ℝ≥0)) :=
        (intervalIntegral.continuousOn_primitive_interval hIntOn).comp
          NNReal.continuous_coe.continuousOn fun t ht ↦ by
            rw [Set.uIcc_of_le (Nat.cast_nonneg T)]
            exact ⟨t.coe_nonneg, by exact_mod_cast ht.2⟩
      exact h1.sub h2
    have hleft : ContinuousOn (B_bwd i · w) (Set.Iic (T : ℝ≥0)) := by
      refine (hcontM_Icc.mono fun t ht ↦ ⟨zero_le, ht⟩).congr fun t ht ↦ ?_
      change (if t ≤ (T : ℝ≥0) then _ else _) = _
      exact ite_eq_left (Set.mem_Iic.mp ht)
    have hright : ContinuousOn (B_bwd i · w) (Set.Ici (T : ℝ≥0)) := by
      have hcont_r : ContinuousOn
          (fun t : ℝ≥0 ↦ martingaleFunctional b i (T : ℝ≥0) (revClampPath (T : ℝ≥0) w) +
            (B_fwd i t w - B_fwd i (T : ℝ≥0) w)) (Set.Ici (T : ℝ≥0)) :=
        (continuous_const.add (hcontB.sub continuous_const)).continuousOn
      refine hcont_r.congr fun t ht ↦ ?_
      change (if t ≤ (T : ℝ≥0) then _ else _) = _
      by_cases hle : t ≤ (T : ℝ≥0)
      · have hteq : t = (T : ℝ≥0) := le_antisymm hle ht
        subst hteq; simp
      · exact ite_eq_right hle
    have hunion : Set.Iic (T : ℝ≥0) ∪ Set.Ici (T : ℝ≥0) = Set.univ := by
      ext t; simp
    rw [← continuousOn_univ, ← hunion]
    exact hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  -- Step D: Algebraic Lyons–Zheng identity on `[0, T]`.
  refine ⟨B_bwd, K, ⟨hB_bwd_pre, hB_bwd_cont⟩, hK_meas, ?_⟩
  filter_upwards [hAllAgree, hBox] with w hw ⟨_, _, hwn⟩ j t u ht hu
  have hm_eq : j + K w + canonicalShift (w (T : ℝ≥0)) = j := by
    dsimp only [K]; omega
  have hrev_eval : ∀ r : ℝ≥0, r ≤ (T : ℝ≥0) →
      B_bwd (j + K w) ((T : ℝ≥0) - r) w =
        (w r).1 j - (w (T : ℝ≥0)).1 j -
          ∫ v in (r : ℝ)..(T : ℝ), b (w v.toNNReal) j := by
    intro r hr
    have hTr_le : (T : ℝ≥0) - r ≤ (T : ℝ≥0) := tsub_le_self
    dsimp only [B_bwd]
    rw [ite_eq_left hTr_le]
    dsimp only [martingaleFunctional]
    rw [revClampPath_apply, revClampPath_apply, min_eq_left hTr_le,
      min_eq_left (zero_le (a := (T : ℝ≥0))), tsub_tsub_cancel_of_le hr, tsub_zero, hm_eq]
    congr 1
    have hcoe_Tr : (((T : ℝ≥0) - r : ℝ≥0) : ℝ) = (T : ℝ) - (r : ℝ) := by
      simpa using NNReal.coe_sub hr
    rw [hcoe_Tr]
    have hint_eq : (∫ s in (0 : ℝ)..((T : ℝ) - (r : ℝ)),
        b (revClampPath (T : ℝ≥0) w s.toNNReal) (j + K w)) =
        ∫ s in (0 : ℝ)..((T : ℝ) - (r : ℝ)), b (w ((T : ℝ) - s).toNNReal) j := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hr_le_T : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr
      rw [Set.uIcc_of_le (sub_nonneg.mpr hr_le_T)] at hs
      have hsT : s.toNNReal ≤ (T : ℝ≥0) := by
        change (s.toNNReal : ℝ) ≤ (T : ℝ)
        rw [Real.coe_toNNReal s hs.1]
        linarith [hs.2, r.coe_nonneg]
      have hsub_eq : (T : ℝ≥0) - min s.toNNReal (T : ℝ≥0) = ((T : ℝ) - s).toNNReal := by
        rw [min_eq_left hsT]
        ext
        rw [NNReal.coe_sub hsT, NNReal.coe_natCast, Real.coe_toNNReal s hs.1,
          Real.coe_toNNReal _ (by linarith [hs.2, r.coe_nonneg])]
      have hlf : IsLocallyFiniteOrderedSeq (w ((T : ℝ) - s).toNNReal) :=
        (hwn ((T : ℝ) - s).toNNReal ⟨zero_le, by
          change (((T : ℝ) - s).toNNReal : ℝ) ≤ (T : ℝ)
          rw [Real.coe_toNNReal _ (by linarith [hs.2, r.coe_nonneg])]
          linarith [hs.1]⟩).2
      have hseq : revClampPath (T : ℝ≥0) w s.toNNReal =
          ⟨fun a ↦ (w ((T : ℝ) - s).toNNReal).1 (a + canonicalShift (w (T : ℝ≥0))),
            fun _ _ h ↦ (w ((T : ℝ) - s).toNNReal).2 (by omega)⟩ := by
        ext a
        rw [revClampPath_apply, hsub_eq]
      rw [hseq, hb_shift (canonicalShift (w (T : ℝ≥0))) (w ((T : ℝ) - s).toNNReal) (j + K w) hlf,
        hm_eq]
    rw [hint_eq, intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ b (w v.toNNReal) j) (T : ℝ)]
    simp [sub_sub_cancel]
  have hIntT := (hw j).1
  have hmem_t : (t : ℝ) ∈ Set.uIcc (0 : ℝ) (T : ℝ) := by
    rw [Set.uIcc_of_le (Nat.cast_nonneg T)]
    exact ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have hmem_u : (u : ℝ) ∈ Set.uIcc (0 : ℝ) (T : ℝ) := by
    rw [Set.uIcc_of_le (Nat.cast_nonneg T)]
    exact ⟨u.coe_nonneg, by exact_mod_cast hu⟩
  have h0t := hIntT.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_t)
  have htT := hIntT.mono_set (Set.uIcc_subset_uIcc hmem_t Set.right_mem_uIcc)
  have h0u := hIntT.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_u)
  have huT := hIntT.mono_set (Set.uIcc_subset_uIcc hmem_u Set.right_mem_uIcc)
  have hadd_t := intervalIntegral.integral_add_adjacent_intervals h0t htT
  have hadd_u := intervalIntegral.integral_add_adjacent_intervals h0u huT
  have hfwd_t : B_fwd j t w =
      (w t).1 j - (w 0).1 j - ∫ v in (0 : ℝ)..(t : ℝ), b (w v.toNNReal) j :=
    ((hw j).2 t ht).symm
  have hfwd_u : B_fwd j u w =
      (w u).1 j - (w 0).1 j - ∫ v in (0 : ℝ)..(u : ℝ), b (w v.toNNReal) j :=
    ((hw j).2 u hu).symm
  have hbwd_t := hrev_eval t ht
  have hbwd_u := hrev_eval u hu
  linarith

end LyonsZhengDecomposition

/-! ### 6. Base-Case Reversibility and Non-Reversible Sharpness Witnesses -/

section ReversibilityWitnesses

/-- **Base-case reversibility witness**: for every `s : OrderedZSeq` and horizon `T : ℝ≥0`, the
Dirac probability measure on the constant path `t ↦ s` satisfies unlabeled time-reversibility. -/
theorem map_unlabelReverse_dirac_const (s : OrderedZSeq) (T : ℝ≥0) :
    (Measure.dirac (⟨fun _ ↦ s, continuous_const⟩ : OrderedZPath)).map (unlabelReverse T) =
      (Measure.dirac (⟨fun _ ↦ s, continuous_const⟩ : OrderedZPath)).map (unlabelRestrict T) := by
  rw [Measure.map_dirac' (measurable_unlabelReverse T),
    Measure.map_dirac' (measurable_unlabelRestrict T)]
  rfl

/-- **Time-reversibility sharpness witness**: there exists a continuous ordered path `w` starting
at the canonically labeled integer lattice with locally finite slices at every time whose Dirac
measure fails unlabeled time-reversibility at horizon `T = 1 / 2`. -/
theorem exists_not_reversible_orderedZPath :
    ∃ w : OrderedZPath,
      w 0 = canonicalLabel (unlabelConfig (w 0)) ∧
      (∀ t : ℝ≥0, IsLocallyFiniteOrderedSeq (w t)) ∧
      (Measure.dirac w).map (unlabelReverse (1 / 2 : ℝ≥0)) ≠
        (Measure.dirac w).map (unlabelRestrict (1 / 2 : ℝ≥0)) := by
  let w : OrderedZPath :=
    ⟨fun t ↦ ⟨fun i : ℤ ↦ (i : ℝ) + (t : ℝ), fun _ _ h ↦ by
        have : (_ : ℝ) < _ := Int.cast_lt.mpr h
        linarith⟩,
      Continuous.subtype_mk
        (continuous_pi fun _ ↦ continuous_const.add NNReal.continuous_coe) _⟩
  have hlf : ∀ t : ℝ≥0, IsLocallyFiniteOrderedSeq (w t) := fun t ↦ by
    rw [isLocallyFiniteOrderedSeq_iff]
    refine ⟨Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_,
      Filter.tendsto_atBot_atBot.mpr fun b ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge b
      exact ⟨(N : ℤ), fun i hi ↦ by
        have hi' : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        change b ≤ (i : ℝ) + (t : ℝ)
        linarith [t.coe_nonneg]⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge ((t : ℝ) - b)
      exact ⟨-(N : ℤ), fun i hi ↦ by
        have hi' : (i : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hi
        change (i : ℝ) + (t : ℝ) ≤ b
        linarith⟩
  have h0_can : w 0 = canonicalLabel (unlabelConfig (w 0)) := by
    have hshift0 : canonicalShift (w 0) = 0 :=
      canonicalShift_eq_of_spec (hlf 0) (by change ((-1 : ℤ) : ℝ) + 0 < 0; norm_num)
        (by change (0 : ℝ) ≤ ((0 : ℤ) : ℝ) + 0; norm_num)
    ext i
    rw [canonicalLabel_unlabelConfig_eq_shift (hlf 0) i, hshift0, add_zero]
  refine ⟨w, h0_can, hlf, fun hEq ↦ ?_⟩
  rw [Measure.map_dirac' (measurable_unlabelReverse _),
    Measure.map_dirac' (measurable_unlabelRestrict _)] at hEq
  let A : Set (ℝ≥0 → PointConfig ℝ) :=
    (fun f : ℝ≥0 → PointConfig ℝ ↦ (f 0).pts ∩ Set.Icc (0 : ℝ) (0 : ℝ)) ⁻¹'
      { S : Set ℝ | S.ncard = 1 }
  have hA_meas : MeasurableSet A := by
    have hcard : Measurable (fun ω : PointConfig ℝ ↦ (ω.pts ∩ Set.Icc (0 : ℝ) (0 : ℝ)).ncard) :=
      measurable_ncard_inter_of_isBounded (Metric.isBounded_Icc 0 0) measurableSet_Icc
    exact (measurableSet_singleton 1).preimage (hcard.comp (measurable_pi_apply 0))
  have hval := congrArg (fun ν : Measure (ℝ≥0 → PointConfig ℝ) ↦ ν A) hEq
  rw [Measure.dirac_apply' _ hA_meas, Measure.dirac_apply' _ hA_meas] at hval
  have hmem_res : unlabelRestrict (1 / 2 : ℝ≥0) w ∈ A := by
    simp only [A, mem_preimage, mem_ofPred_eq, unlabelRestrict_apply, min_eq_left zero_le]
    rw [pts_unlabelConfig_of_isLocallyFinite (hlf 0)]
    have heq0 : Set.range (w 0).1 ∩ Set.Icc (0 : ℝ) (0 : ℝ) = {(0 : ℝ)} := by
      ext x
      simp only [mem_inter_iff, mem_range, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; linarith
      · rintro rfl; exact ⟨⟨0, by change ((0 : ℤ) : ℝ) + 0 = 0; norm_num⟩, le_rfl, le_rfl⟩
    rw [heq0, Set.ncard_singleton]
  have hnotmem_rev : unlabelReverse (1 / 2 : ℝ≥0) w ∉ A := by
    simp only [A, mem_preimage, mem_ofPred_eq, unlabelReverse_apply, min_eq_left zero_le,
      tsub_zero]
    rw [pts_unlabelConfig_of_isLocallyFinite (hlf (1 / 2 : ℝ≥0))]
    have hemp : Set.range (w (1 / 2 : ℝ≥0)).1 ∩ Set.Icc (0 : ℝ) (0 : ℝ) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_range, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨i, rfl⟩ h1 h2
      have h0 : (i : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) = 0 := le_antisymm h2 h1
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf] at h0
      have h2i : (2 * i : ℤ) = -1 := by
        have hreal : ((2 * i : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast hreal
      omega
    rw [hemp, Set.ncard_empty]
    omega
  rw [Set.indicator_of_notMem hnotmem_rev, Set.indicator_of_mem hmem_res] at hval
  exact zero_ne_one hval

end ReversibilityWitnesses

end PaperLib.ProbabilityTheory

