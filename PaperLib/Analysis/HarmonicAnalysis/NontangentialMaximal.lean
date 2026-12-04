/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Nontangential Approach Regions and Nontangential Maximal Functions

This module defines nontangential approach regions (`PaperLib.Analysis.HarmonicAnalysis.ntCone`)
and the nontangential maximal function (`PaperLib.Analysis.HarmonicAnalysis.ntMax`) relative to an
arbitrary subset `Ω : Set X` of a pseudometric space `X`, with target values in any type `F`
carrying an extended norm (`ENorm F`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.ntCone`: the nontangential approach region
  `{x ∈ Ω | dist x x₀ < α * Metric.infDist x Ωᶜ}` of aperture `α` at `x₀` relative to `Ω`.
* `PaperLib.Analysis.HarmonicAnalysis.ntMax`: the `ℝ≥0∞`-valued nontangential maximal function
  `⨆ x ∈ ntCone Ω α x₀, ‖u x‖ₑ`.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.ntCone_def`,
  `PaperLib.Analysis.HarmonicAnalysis.mem_ntCone_iff`,
  `PaperLib.Analysis.HarmonicAnalysis.mem_ntCone_iff_norm`,
  `PaperLib.Analysis.HarmonicAnalysis.ntCone_subset`,
  `PaperLib.Analysis.HarmonicAnalysis.ntCone_empty`,
  `PaperLib.Analysis.HarmonicAnalysis.ntCone_eq_empty_of_nonpos`,
  `PaperLib.Analysis.HarmonicAnalysis.ntCone_mono`,
  `PaperLib.Analysis.HarmonicAnalysis.ntCone_mono_set`,
  `PaperLib.Analysis.HarmonicAnalysis.isOpen_ntCone`,
  `PaperLib.Analysis.HarmonicAnalysis.measurableSet_ntCone`: membership characterizations,
  emptiness, aperture/domain monotonicity, openness, and measurability of nontangential approach
  regions.
* `PaperLib.Analysis.HarmonicAnalysis.infDist_compl_le_infDist_frontier`,
  `PaperLib.Analysis.HarmonicAnalysis.infDist_frontier_eq_infDist_compl`: comparison and equality
  between `Metric.infDist x Ωᶜ` and `Metric.infDist x (frontier Ω)` on open subsets of real
  seminormed vector spaces.
* `PaperLib.Analysis.HarmonicAnalysis.ntMax_def`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_real_eq`,
  `PaperLib.Analysis.HarmonicAnalysis.le_ntMax_of_mem_ntCone`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_le`,
  `PaperLib.Analysis.HarmonicAnalysis.lt_ntMax_iff`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_empty`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_eq_zero_of_nonpos`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_enorm`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_zero`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_const_smul`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_add_le`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_mono`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_congr`,
  `PaperLib.Analysis.HarmonicAnalysis.ntMax_mono_aperture`: supremum characterization, real-valued
  specialization, homogeneity, subadditivity, and monotonicity of `ntMax`.
* `PaperLib.Analysis.HarmonicAnalysis.setOf_lt_ntMax_eq`,
  `PaperLib.Analysis.HarmonicAnalysis.isOpen_setOf_lt_ntMax`,
  `PaperLib.Analysis.HarmonicAnalysis.lowerSemicontinuous_ntMax`,
  `PaperLib.Analysis.HarmonicAnalysis.measurable_ntMax`: open superlevel sets, lower
  semicontinuity, and Borel measurability of `ntMax` without regularity assumptions on `Ω` or `u`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions* (1970), Princeton
  University Press, Chapter VII, doi:10.1515/9781400883882.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*
  (1993), Princeton University Press, Chapter II, doi:10.1515/9781400883929.
* C. Fefferman and E. M. Stein, *$H^p$ spaces of several variables* (1972), Acta Math. 129,
  137–193, doi:10.1007/bf02392215.
* J. B. Garnett, *Bounded Analytic Functions* (2007), Springer, Chapter II,
  doi:10.1007/0-387-49763-3.

## Tags

nontangential approach region, nontangential cone, nontangential maximal function,
lower semicontinuity
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Analysis.HarmonicAnalysis

public section

/-! ### Section 1: Nontangential Approach Regions -/

section Cone

variable {X : Type*} [PseudoMetricSpace X]

/-- Nontangential approach region (cone) `Γ_α(Ω, x₀) = {x ∈ Ω | dist x x₀ < α * infDist x Ωᶜ}`
of aperture `α` at `x₀ : X` relative to `Ω : Set X`. -/
noncomputable def ntCone (Ω : Set X) (α : ℝ) (x₀ : X) : Set X :=
  {x ∈ Ω | dist x x₀ < α * Metric.infDist x Ωᶜ}

/-- Definitional unfolding of `PaperLib.Analysis.HarmonicAnalysis.ntCone`. -/
theorem ntCone_def (Ω : Set X) (α : ℝ) (x₀ : X) :
    ntCone Ω α x₀ = {x ∈ Ω | dist x x₀ < α * Metric.infDist x Ωᶜ} := by rfl

/-- Membership characterization for `PaperLib.Analysis.HarmonicAnalysis.ntCone`. -/
theorem mem_ntCone_iff (Ω : Set X) (α : ℝ) (x₀ x : X) :
    x ∈ ntCone Ω α x₀ ↔ x ∈ Ω ∧ dist x x₀ < α * Metric.infDist x Ωᶜ := by exact Iff.rfl

/-- Normed-group membership characterization for `PaperLib.Analysis.HarmonicAnalysis.ntCone`. -/
theorem mem_ntCone_iff_norm {E : Type*} [SeminormedAddCommGroup E] (Ω : Set E) (α : ℝ)
    (x₀ x : E) :
    x ∈ ntCone Ω α x₀ ↔ x ∈ Ω ∧ ‖x - x₀‖ < α * Metric.infDist x Ωᶜ := by
  simp only [mem_ntCone_iff, dist_eq_norm]

/-- Every nontangential approach region relative to `Ω` is a subset of `Ω`. -/
theorem ntCone_subset (Ω : Set X) (α : ℝ) (x₀ : X) :
    ntCone Ω α x₀ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- The nontangential approach region relative to the empty set is empty. -/
@[simp]
theorem ntCone_empty (α : ℝ) (x₀ : X) :
    ntCone (∅ : Set X) α x₀ = ∅ := by
  ext x
  simp only [mem_ntCone_iff, mem_empty_iff_false, false_and]

/-- For nonpositive aperture `α ≤ 0`, the nontangential approach region is empty. -/
theorem ntCone_eq_empty_of_nonpos (Ω : Set X) {α : ℝ} (hα : α ≤ 0) (x₀ : X) :
    ntCone Ω α x₀ = ∅ := by
  ext x
  simp only [mem_ntCone_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _
  exact (mul_nonpos_of_nonpos_of_nonneg hα Metric.infDist_nonneg).trans dist_nonneg

/-- Monotonicity of nontangential approach regions in the aperture (`α₁ ≤ α₂`). -/
@[gcongr]
theorem ntCone_mono (Ω : Set X) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (x₀ : X) :
    ntCone Ω α₁ x₀ ⊆ ntCone Ω α₂ x₀ :=
  fun _ ⟨hxΩ, hdist⟩ ↦
    ⟨hxΩ, hdist.trans_le (mul_le_mul_of_nonneg_right hα Metric.infDist_nonneg)⟩

/-- Monotonicity of nontangential approach regions in the domain `Ω₁ ⊆ Ω₂` when `0 ≤ α` and
`Ω₂ᶜ` is nonempty. -/
theorem ntCone_mono_set {Ω₁ Ω₂ : Set X} (hΩ : Ω₁ ⊆ Ω₂) {α : ℝ} (hα : 0 ≤ α)
    (hne : Ω₂ᶜ.Nonempty) (x₀ : X) :
    ntCone Ω₁ α x₀ ⊆ ntCone Ω₂ α x₀ := by
  intro x ⟨hx₁, hdist⟩
  refine ⟨hΩ hx₁, hdist.trans_le (mul_le_mul_of_nonneg_left ?_ hα)⟩
  exact Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hΩ) hne

/-- The nontangential approach region `ntCone Ω α x₀` is open whenever `Ω` is open. -/
theorem isOpen_ntCone {Ω : Set X} (hΩ : IsOpen Ω) (α : ℝ) (x₀ : X) :
    IsOpen (ntCone Ω α x₀) := by
  have heq : ntCone Ω α x₀ = Ω ∩ {x : X | dist x x₀ < α * Metric.infDist x Ωᶜ} := by
    ext x
    exact mem_ntCone_iff Ω α x₀ x
  rw [heq]
  exact hΩ.inter (isOpen_lt (continuous_id.dist continuous_const)
    (continuous_const.mul (Metric.continuous_infDist_pt Ωᶜ)))

/-- The nontangential approach region `ntCone Ω α x₀` is measurable whenever `Ω` is measurable and
open sets in `X` are measurable. -/
@[measurability]
theorem measurableSet_ntCone [MeasurableSpace X] [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (α : ℝ) (x₀ : X) :
    MeasurableSet (ntCone Ω α x₀) := by
  have heq : ntCone Ω α x₀ = Ω ∩ {x : X | dist x x₀ < α * Metric.infDist x Ωᶜ} := by
    ext x
    exact mem_ntCone_iff Ω α x₀ x
  rw [heq]
  have hopen : IsOpen {x : X | dist x x₀ < α * Metric.infDist x Ωᶜ} :=
    isOpen_lt (continuous_id.dist continuous_const)
      (continuous_const.mul (Metric.continuous_infDist_pt Ωᶜ))
  exact hΩ.inter hopen.measurableSet

/-- For an open set `Ω` with nonempty boundary in a pseudometric space, the distance to `Ωᶜ`
is at most the distance to `frontier Ω`. -/
theorem infDist_compl_le_infDist_frontier {Ω : Set X} (hΩ : IsOpen Ω)
    (hfr : (frontier Ω).Nonempty) (x : X) :
    Metric.infDist x Ωᶜ ≤ Metric.infDist x (frontier Ω) :=
  Metric.infDist_le_infDist_of_subset (fun _ hy ↦ (hΩ.frontier_eq ▸ hy).2) hfr

end Cone

section FrontierBridge

/-- In a real seminormed vector space, for any open set `Ω` and interior point `x ∈ Ω`, the
distance to the topological boundary `frontier Ω` coincides with the distance to `Ωᶜ`. -/
theorem infDist_frontier_eq_infDist_compl {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    Metric.infDist x (frontier Ω) = Metric.infDist x Ωᶜ := by
  rcases Ωᶜ.eq_empty_or_nonempty with hcompl | hne
  · have hΩ_univ : Ω = Set.univ := compl_empty_iff.mp hcompl
    simp [hΩ_univ]
  · have h_segment : ∀ z ∈ Ωᶜ, ∃ w ∈ frontier Ω, dist x w ≤ dist x z := by
      intro z hz
      let γ : ℝ → E := fun t ↦ (1 - t) • x + t • z
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
      have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by simpa [γ] using hz⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
      let t₀ : ℝ := sInf S
      have ht₀_nonneg : 0 ≤ t₀ := le_csInf hS_ne fun _ ht ↦ ht.1.1
      have ht₀_le_one : t₀ ≤ 1 := csInf_le hS_bdd ⟨right_mem_Icc.mpr zero_le_one, by
        simpa [γ] using hz⟩
      have ht₀_notMem : γ t₀ ∉ Ω := by
        intro hmem
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hΩ.preimage hγ_cont) t₀ hmem
        obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₀ hδ_pos)
        have hdt : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd htS))]
          linarith
        exact htS.2 (hδ hdt)
      have ht₀_cl : γ t₀ ∈ closure Ω := by
        by_cases ht₀_pos : 0 < t₀
        · rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
          let t : ℝ := max 0 (t₀ - δ / 2)
          have ht_lt : t < t₀ := max_lt ht₀_pos (sub_lt_self t₀ (half_pos hδ_pos))
          have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht_lt.le.trans ht₀_le_one⟩
          have ht_mem : γ t ∈ Ω := by
            by_contra hnot
            exact (not_le_of_gt ht_lt) (csInf_le hS_bdd ⟨ht_Icc, hnot⟩)
          have hdt : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
            have : t₀ - δ / 2 ≤ t := le_max_right _ _
            linarith
          exact ⟨γ t, ht_mem, by simpa [dist_comm] using hδ hdt⟩
        · have ht₀_zero : t₀ = 0 := le_antisymm (not_lt.mp ht₀_pos) ht₀_nonneg
          rw [ht₀_zero]
          exact subset_closure (by simpa [γ] using hx)
      have ht₀_fr : γ t₀ ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨ht₀_cl, ht₀_notMem⟩
      refine ⟨γ t₀, ht₀_fr, ?_⟩
      have hsub : x - γ t₀ = t₀ • (x - z) := by
        dsimp only [γ]
        rw [sub_smul, one_smul, ← sub_sub, sub_sub_cancel, smul_sub]
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg (x - z)) ht₀_le_one
    obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨w₀, hw₀, _⟩ := h_segment z₀ hz₀
    have hfr_ne : (frontier Ω).Nonempty := ⟨w₀, hw₀⟩
    refine le_antisymm ?_ (infDist_compl_le_infDist_frontier hΩ hfr_ne x)
    rw [Metric.le_infDist ⟨z₀, hz₀⟩]
    intro z hz
    obtain ⟨w, hw, hdw⟩ := h_segment z hz
    exact (Metric.infDist_le_dist_of_mem hw).trans hdw

end FrontierBridge

/-! ### Section 2: Nontangential Maximal Function -/

section Maximal

variable {X F : Type*} [PseudoMetricSpace X]

section ENorm

variable [ENorm F]

/-- Nontangential maximal function `N_α^Ω u(x₀) = ⨆ x ∈ ntCone Ω α x₀, ‖u x‖ₑ` of `u : X → F`
with aperture `α` relative to `Ω : Set X`, valued in `ℝ≥0∞`. -/
noncomputable def ntMax (Ω : Set X) (α : ℝ) (u : X → F) (x₀ : X) : ℝ≥0∞ :=
  ⨆ x ∈ ntCone Ω α x₀, ‖u x‖ₑ

/-- Definitional unfolding of `PaperLib.Analysis.HarmonicAnalysis.ntMax`. -/
theorem ntMax_def (Ω : Set X) (α : ℝ) (u : X → F) (x₀ : X) :
    ntMax Ω α u x₀ = ⨆ x ∈ ntCone Ω α x₀, ‖u x‖ₑ := by rfl

/-- Real-valued expression for `ntMax` via `ENNReal.ofReal |u x|`. -/
theorem ntMax_real_eq (Ω : Set X) (α : ℝ) (u : X → ℝ) (x₀ : X) :
    ntMax Ω α u x₀ = ⨆ x ∈ ntCone Ω α x₀, ENNReal.ofReal |u x| := by
  simp only [ntMax_def, Real.eNorm_eq_ofReal_abs]

/-- Pointwise bound `‖u x‖ₑ ≤ ntMax Ω α u x₀` whenever `x ∈ ntCone Ω α x₀`. -/
theorem le_ntMax_of_mem_ntCone {Ω : Set X} {α : ℝ} {u : X → F} {x₀ x : X}
    (hx : x ∈ ntCone Ω α x₀) :
    ‖u x‖ₑ ≤ ntMax Ω α u x₀ :=
  le_biSup (fun y ↦ ‖u y‖ₑ) hx

/-- Upper-bound elimination criterion for `ntMax`. -/
theorem ntMax_le {Ω : Set X} {α : ℝ} {u : X → F} {x₀ : X} {c : ℝ≥0∞}
    (h : ∀ x ∈ ntCone Ω α x₀, ‖u x‖ₑ ≤ c) :
    ntMax Ω α u x₀ ≤ c :=
  iSup₂_le h

/-- Strict threshold characterization of `ntMax`. -/
theorem lt_ntMax_iff {Ω : Set X} {α : ℝ} {u : X → F} {x₀ : X} {t : ℝ≥0∞} :
    t < ntMax Ω α u x₀ ↔ ∃ x ∈ ntCone Ω α x₀, t < ‖u x‖ₑ := by
  simp only [ntMax_def, lt_iSup_iff, exists_prop]

/-- The nontangential maximal function relative to the empty set vanishes identically. -/
@[simp]
theorem ntMax_empty (α : ℝ) (u : X → F) (x₀ : X) :
    ntMax (∅ : Set X) α u x₀ = 0 := by
  simp [ntMax_def]

/-- For nonpositive aperture `α ≤ 0`, `ntMax Ω α u x₀ = 0`. -/
theorem ntMax_eq_zero_of_nonpos (Ω : Set X) {α : ℝ} (hα : α ≤ 0) (u : X → F) (x₀ : X) :
    ntMax Ω α u x₀ = 0 := by
  simp [ntMax_def, ntCone_eq_empty_of_nonpos Ω hα x₀]

/-- Replacing `u` by its pointwise extended norm leaves `ntMax` unchanged. -/
@[simp]
theorem ntMax_enorm (Ω : Set X) (α : ℝ) (u : X → F) :
    ntMax Ω α (fun x ↦ ‖u x‖ₑ) = ntMax Ω α u := by
  ext x₀
  simp [ntMax_def]

/-- Positive homogeneity of `ntMax` under scalar multiplication. -/
@[simp]
theorem ntMax_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (Ω : Set X) (α : ℝ) (c : 𝕜) (u : X → F) (x₀ : X) :
    ntMax Ω α (c • u) x₀ = ‖c‖ₑ * ntMax Ω α u x₀ := by
  simp only [ntMax_def, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]

/-- Pointwise monotonicity of `ntMax` in the function's extended norm on `Ω`. -/
theorem ntMax_mono {F' : Type*} [ENorm F'] {Ω : Set X} {α : ℝ} {u : X → F} {v : X → F'}
    (h : ∀ x ∈ Ω, ‖u x‖ₑ ≤ ‖v x‖ₑ) (x₀ : X) :
    ntMax Ω α u x₀ ≤ ntMax Ω α v x₀ :=
  ntMax_le fun x hx ↦ (h x (ntCone_subset Ω α x₀ hx)).trans (le_ntMax_of_mem_ntCone hx)

/-- Pointwise congruence of `ntMax` when extended norms agree on `Ω`. -/
theorem ntMax_congr {F' : Type*} [ENorm F'] {Ω : Set X} {α : ℝ} {u : X → F} {v : X → F'}
    (h : ∀ x ∈ Ω, ‖u x‖ₑ = ‖v x‖ₑ) (x₀ : X) :
    ntMax Ω α u x₀ = ntMax Ω α v x₀ :=
  le_antisymm (ntMax_mono (fun x hx ↦ (h x hx).le) x₀)
    (ntMax_mono (fun x hx ↦ (h x hx).ge) x₀)

/-- Monotonicity of `ntMax` in the aperture (`α₁ ≤ α₂`). -/
@[gcongr]
theorem ntMax_mono_aperture (Ω : Set X) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (u : X → F) (x₀ : X) :
    ntMax Ω α₁ u x₀ ≤ ntMax Ω α₂ u x₀ :=
  ntMax_le fun _ hx ↦ le_ntMax_of_mem_ntCone (ntCone_mono Ω hα x₀ hx)

end ENorm

section AddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]

/-- The nontangential maximal function of the zero function vanishes identically. -/
@[simp]
theorem ntMax_zero (Ω : Set X) (α : ℝ) (x₀ : X) :
    ntMax Ω α (0 : X → G) x₀ = 0 :=
  le_antisymm (ntMax_le fun _ _ ↦ by simp) zero_le

/-- Pointwise subadditivity of `ntMax`. -/
theorem ntMax_add_le (Ω : Set X) (α : ℝ) (u₁ u₂ : X → G) (x₀ : X) :
    ntMax Ω α (u₁ + u₂) x₀ ≤ ntMax Ω α u₁ x₀ + ntMax Ω α u₂ x₀ :=
  ntMax_le fun _ hx ↦
    (eNorm_add_le _ _).trans (add_le_add (le_ntMax_of_mem_ntCone hx) (le_ntMax_of_mem_ntCone hx))

end AddMonoid

/-! ### Section 3: Superlevel Sets, Lower Semicontinuity, and Measurability -/

section Semicontinuity

variable [ENorm F]

/-- Representation of strict superlevel sets of `ntMax Ω α u` as unions of open balls
`Metric.ball x (α * Metric.infDist x Ωᶜ)` over points `x ∈ Ω` with `t < ‖u x‖ₑ`. -/
theorem setOf_lt_ntMax_eq (Ω : Set X) (α : ℝ) (u : X → F) (t : ℝ≥0∞) :
    {x₀ : X | t < ntMax Ω α u x₀} =
      ⋃ x ∈ {x ∈ Ω | t < ‖u x‖ₑ}, Metric.ball x (α * Metric.infDist x Ωᶜ) := by
  ext x₀
  simp only [mem_ofPred_eq, lt_ntMax_iff, mem_ntCone_iff, mem_iUnion, mem_ball, exists_prop]
  refine ⟨fun ⟨x, ⟨hxΩ, hdist⟩, hlt⟩ ↦ ⟨x, ⟨hxΩ, hlt⟩, by simpa [dist_comm] using hdist⟩,
    fun ⟨x, ⟨hxΩ, hlt⟩, hdist⟩ ↦ ⟨x, ⟨hxΩ, by simpa [dist_comm] using hdist⟩, hlt⟩⟩

/-- Every strict superlevel set `{x₀ | t < ntMax Ω α u x₀}` is open in `X`. -/
theorem isOpen_setOf_lt_ntMax (Ω : Set X) (α : ℝ) (u : X → F) (t : ℝ≥0∞) :
    IsOpen {x₀ : X | t < ntMax Ω α u x₀} := by
  rw [setOf_lt_ntMax_eq]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- Lower semicontinuity of `ntMax Ω α u` on any pseudometric space `X` (requiring no regularity
or measurability assumptions on `Ω` or `u`). -/
theorem lowerSemicontinuous_ntMax (Ω : Set X) (α : ℝ) (u : X → F) :
    LowerSemicontinuous (ntMax Ω α u) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun t ↦ isOpen_setOf_lt_ntMax Ω α u t

/-- Borel measurability of `ntMax Ω α u` whenever open sets in `X` are measurable. -/
@[fun_prop]
theorem measurable_ntMax [MeasurableSpace X] [OpensMeasurableSpace X]
    (Ω : Set X) (α : ℝ) (u : X → F) :
    Measurable (ntMax Ω α u) :=
  (lowerSemicontinuous_ntMax Ω α u).measurable

end Semicontinuity

end Maximal

/-! ### Section 4: Concrete Half-Line Non-Vacuity and Aperture Sharpness Witnesses -/

private lemma infDist_Ioi_zero_compl {x : ℝ} (hx : 0 < x) :
    Metric.infDist x (Set.Ioi (0 : ℝ))ᶜ = x := by
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by ext y; simp
  rw [hcompl]
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem (mem_Iic.mpr le_rfl)).trans_eq
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hx])
  · rw [Metric.le_infDist ⟨0, mem_Iic.mpr le_rfl⟩]
    intro y hy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((mem_Iic.mp hy).trans hx.le))]
    linarith [mem_Iic.mp hy]

example : ntCone (Set.Ioi (0 : ℝ)) 2 0 = Set.Ioi (0 : ℝ) := by
  ext x
  rw [mem_ntCone_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hx
    refine ⟨hx, ?_⟩
    rw [infDist_Ioi_zero_compl hx, Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith [mem_Ioi.mp hx]

example : ntCone (Set.Ioi (0 : ℝ)) 1 0 = ∅ := by
  ext x
  rw [mem_ntCone_iff]
  simp only [mem_empty_iff_false, iff_false, not_and]
  intro hx
  rw [infDist_Ioi_zero_compl hx, one_mul, Real.dist_eq, sub_zero, abs_of_pos hx]
  exact lt_irrefl x

example : ntMax (Set.Ioi (0 : ℝ)) 2 (fun _ : ℝ ↦ (3 : ℝ)) 0 = 3 := by
  refine le_antisymm (ntMax_le fun _ _ ↦ ?_) ?_
  · rw [Real.eNorm_eq_ofReal_abs]
    norm_num
  · have h1 : (1 : ℝ) ∈ ntCone (Set.Ioi (0 : ℝ)) 2 0 := by
      rw [mem_ntCone_iff]
      refine ⟨zero_lt_one, ?_⟩
      rw [infDist_Ioi_zero_compl zero_lt_one, Real.dist_eq, sub_zero, abs_one]
      norm_num
    have hle := le_ntMax_of_mem_ntCone (u := fun _ : ℝ ↦ (3 : ℝ)) h1
    rw [Real.eNorm_eq_ofReal_abs] at hle
    norm_num at hle
    exact hle

example : ntMax (Set.Ioi (0 : ℝ)) 1 (fun _ : ℝ ↦ (3 : ℝ)) 0 = 0 := by
  refine le_antisymm (ntMax_le fun x hx ↦ ?_) zero_le
  exfalso
  rw [mem_ntCone_iff, infDist_Ioi_zero_compl hx.1, one_mul, Real.dist_eq, sub_zero,
    abs_of_pos hx.1] at hx
  exact lt_irrefl x hx.2

end

end PaperLib.Analysis.HarmonicAnalysis
