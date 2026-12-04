/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletCapacityBridge
public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.HuntResolventBridge

import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.KillingHuntProcess
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma

/-!
# Fukushima–Hunt Countable Nests, Equilibrium-Resolvent Bridges, and Process Uniqueness

Develops the Fukushima–Oshima–Takeda (Chapters 2, 4, and 7) foundations under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), verified internally on
`(Fin 2, Measure.count)`.

## Main definitions

* `PaperLib.ProbabilityTheory.SymmetricDirichletForm.IsNest`: countable closed nest predicate for
  symmetric Dirichlet forms.
* `PaperLib.ProbabilityTheory.subMarkovResolventFunctional`,
  `PaperLib.ProbabilityTheory.subMarkovResolventMeasure`: sub-Markovian resolvent functional and
  associated kernel measure.
* `PaperLib.ProbabilityTheory.AssociatedHuntProcess.laplaceResolvent`: Laplace resolvent operator
  of an associated Hunt process.

## Main results

* Countable nest theorems, polar uniqueness, and quasi-continuity stability (`comp_continuous`,
  `pow`, `max`, `min`, `clamp`, `unitCutoff`) for `SymmetricDirichletForm.IsQuasiContinuous`.
* `PaperLib.ProbabilityTheory.SymmetricDirichletForm`:
  `equilibriumPotential_innerOne_and_resolvent_excessive`, `innerOne_resolvent_self_le`,
  `equilibriumPotential_resolvent_bound`, and
  `PaperLib.ProbabilityTheory.FellerSemigroup.symm_of_resolvent_symm`.
* `PaperLib.ProbabilityTheory.AssociatedHuntProcess.resolvent_symm_lp`,
  `semigroupOp_ae_unique_of_resolvent`, `semigroupOp_ae_unique`: symmetry and uniqueness of
  associated Hunt semigroups.

## References

* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd rev. and ext. ed., De Gruyter Studies in Mathematics 19, Walter de Gruyter, Berlin, 2011,
  Chapters 2, 4, and 7, DOI `10.1515/9783110218091`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Topology ZeroAtInfty unitInterval

namespace PaperLib.ProbabilityTheory

universe u v

/-! ### 1. Quasi-continuous nest and polar uniqueness foundations -/

section QuasiContinuousNest

namespace SymmetricDirichletForm

private lemma ennreal_one_half_pow_tsum_add (r : ℕ) :
    ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (r + n + 1) = (1 / 2 : ℝ≥0∞) ^ r := by
  have h2_eq : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hgeom : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n = 2 := by
    rw [ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add (by simp) (by rw [← two_mul, h2_eq]),
      one_div, inv_inv]
  simp_rw [fun n : ℕ ↦ show (1 / 2 : ℝ≥0∞) ^ (r + n + 1) =
      (1 / 2 : ℝ≥0∞) ^ (r + 1) * (1 / 2 : ℝ≥0∞) ^ n by
    rw [show r + n + 1 = (r + 1) + n by omega, pow_add]]
  rw [ENNReal.tsum_mul_left, hgeom, pow_succ, mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) 2, h2_eq,
    mul_one]

/-- A nest for a symmetric Dirichlet form `ℰ` on `E`: a nondecreasing sequence of closed sets
`F_k` such that `ℰ.cap (F_kᶜ) → 0` as `k → ∞`. -/
def IsNest {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}
    (ℰ : SymmetricDirichletForm m) (F : ℕ → Set E) : Prop :=
  (∀ k : ℕ, IsClosed (F k)) ∧ Monotone F ∧ Tendsto (fun k : ℕ ↦ ℰ.cap (F k)ᶜ) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SymmetricDirichletForm.IsNest`. -/
theorem isNest_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}
    (ℰ : SymmetricDirichletForm m) (F : ℕ → Set E) :
    IsNest ℰ F = ((∀ k : ℕ, IsClosed (F k)) ∧ Monotone F ∧
      Tendsto (fun k : ℕ ↦ ℰ.cap (F k)ᶜ) atTop (𝓝 0)) := by rfl

/-- Equivalence characterization of `PaperLib.ProbabilityTheory.SymmetricDirichletForm.IsNest`. -/
theorem isNest_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}
    (ℰ : SymmetricDirichletForm m) (F : ℕ → Set E) :
    IsNest ℰ F ↔ (∀ k : ℕ, IsClosed (F k)) ∧ Monotone F ∧
      Tendsto (fun k : ℕ ↦ ℰ.cap (F k)ᶜ) atTop (𝓝 0) := by exact Iff.rfl

/-- Every level complement `(F k)ᶜ` of a nest `F` is open. -/
theorem IsNest.isOpen_compl {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {m : Measure E}
    {ℰ : SymmetricDirichletForm m} {F : ℕ → Set E} (hF : IsNest ℰ F) (k : ℕ) :
    IsOpen (F k)ᶜ :=
  (hF.1 k).isOpen_compl

/-- **Countable Nest Theorem (Fukushima–Oshima–Takeda Theorem 2.1.2)**: for any countable family
`(u_n)_{n ∈ ℕ}` of `ℰ`-quasi-continuous functions on `E`, there exists a monotone increasing
sequence of closed sets `(F_k)_{k ∈ ℕ}` with `ℰ.cap (F_kᶜ) < 2^{-k}` and `ℰ.cap (F_kᶜ) → 0`
such that every `u_n` is continuous restricted to each `F_k`. -/
theorem exists_nest_of_isQuasiContinuous {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) (u : ℕ → E → ℝ)
    (hu : ∀ n : ℕ, ℰ.IsQuasiContinuous (u n)) :
    ∃ F : ℕ → Set E,
      (∀ k : ℕ, IsClosed (F k)) ∧ Monotone F ∧ (∀ k : ℕ, ℰ.cap (F k)ᶜ < (1 / 2 : ℝ≥0∞) ^ k) ∧
      Tendsto (fun k : ℕ ↦ ℰ.cap (F k)ᶜ) atTop (𝓝 0) ∧ (∀ n k : ℕ, ContinuousOn (u n) (F k)) := by
  choose G hG_open hG_cap hG_cont using fun n j : ℕ ↦
    (ℰ.isQuasiContinuous_iff (u n)).mp (hu n) ((1 / 2 : ℝ≥0∞) ^ (n + j + 3))
      (ENNReal.pow_pos (by simp) _)
  let U : ℕ → Set E := fun k ↦ ⋃ n : ℕ, ⋃ j : ℕ, G n (k + j)
  let F : ℕ → Set E := fun k ↦ (U k)ᶜ
  have hF_closed (k : ℕ) : IsClosed (F k) := by
    rw [← isOpen_compl_iff, compl_compl]
    exact isOpen_iUnion fun n ↦ isOpen_iUnion fun j ↦ hG_open n (k + j)
  have hU_anti : Antitone U := fun k₁ k₂ hk x hx ↦ by
    simp only [U, Set.mem_iUnion] at hx ⊢; obtain ⟨n, j, hxj⟩ := hx
    exact ⟨n, (k₂ - k₁) + j, by rwa [show k₁ + ((k₂ - k₁) + j) = k₂ + j by omega]⟩
  have hcap_le (k : ℕ) : ℰ.cap (F k)ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
    rw [compl_compl]
    calc ℰ.cap (U k)
        ≤ ∑' n : ℕ, ℰ.cap (⋃ j : ℕ, G n (k + j)) :=
          ℰ.cap_countable_subadditive fun n ↦ ⋃ j : ℕ, G n (k + j)
      _ ≤ ∑' n : ℕ, ∑' j : ℕ, ℰ.cap (G n (k + j)) :=
          tsum_le_tsum fun n ↦ ℰ.cap_countable_subadditive fun j ↦ G n (k + j)
      _ ≤ ∑' n : ℕ, ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ ((n + k + 2) + j + 1) :=
          tsum_le_tsum fun n ↦ tsum_le_tsum fun j ↦ by
            rw [show (n + k + 2) + j + 1 = n + (k + j) + 3 by omega]; exact (hG_cap n (k + j)).le
      _ = ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ ((k + 1) + n + 1) := tsum_congr fun n ↦ by
          rw [ennreal_one_half_pow_tsum_add (n + k + 2), show (k + 1) + n + 1 = n + k + 2 by omega]
      _ = (1 / 2 : ℝ≥0∞) ^ (k + 1) := ennreal_one_half_pow_tsum_add (k + 1)
  have hpow_eq (n : ℕ) : (1 / 2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, show ENNReal.ofReal 2 = 2 by norm_num]
  have hpow_tend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1)) atTop (𝓝 0) :=
    ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))).congr fun k ↦ (hpow_eq (k + 1)).symm).trans
      (by rw [ENNReal.ofReal_zero])
  exact ⟨F, hF_closed, fun _ _ hk ↦ Set.compl_subset_compl.mpr (hU_anti hk), fun k ↦
      (hcap_le k).trans_lt (by
        rw [hpow_eq (k + 1), hpow_eq k, ENNReal.ofReal_lt_ofReal_iff (by positivity), pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend (fun _ ↦ bot_le) hcap_le,
    fun n k ↦ (hG_cont n k).mono (Set.compl_subset_compl.mpr fun x hx ↦
      Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩⟩)⟩

/-- **Countable Nest Theorem** for an arbitrary countable index type `ι`. -/
theorem exists_nest_of_countable_isQuasiContinuous {E ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [Countable ι] {m : Measure E} (ℰ : SymmetricDirichletForm m)
    (u : ι → E → ℝ) (hu : ∀ i : ι, ℰ.IsQuasiContinuous (u i)) :
    ∃ F : ℕ → Set E,
      IsNest ℰ F ∧ (∀ k : ℕ, ℰ.cap (F k)ᶜ < (1 / 2 : ℝ≥0∞) ^ k) ∧
      (∀ (i : ι) (k : ℕ), ContinuousOn (u i) (F k)) := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · exact ⟨fun _ ↦ Set.univ, ⟨fun _ ↦ isClosed_univ, fun _ _ _ ↦ Subset.rfl,
      by simp only [Set.compl_univ, ℰ.cap_empty]; exact tendsto_const_nhds⟩,
      fun k ↦ by simp only [Set.compl_univ, ℰ.cap_empty]; exact ENNReal.pow_pos (by simp) k,
      fun i ↦ hEmpty.elim i⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    obtain ⟨F, hFc, hFm, hFlt, hFtend, hFcont⟩ :=
      exists_nest_of_isQuasiContinuous ℰ (fun n ↦ u (f n)) (fun n ↦ hu (f n))
    exact ⟨F, ⟨hFc, hFm, hFtend⟩, hFlt, fun i k ↦ by obtain ⟨n, rfl⟩ := hf i; exact hFcont n k⟩

/-- **Common Nest and Polar Uniqueness for Regular Dirichlet Forms**: for regular `ℰ` and
`u : ℕ → ℰ.domain`, gives quasi-continuous modifications `u_tilde` and a common nest `F` such that
any other quasi-continuous `m`-a.e. representative of `u n` equals `u_tilde n` off a polar set. -/
theorem exists_nest_ae_unique_of_regular {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} (ℰ : SymmetricDirichletForm m) (hReg : ℰ.IsRegular)
    (u : ℕ → ℰ.domain) :
    ∃ (u_tilde : ℕ → E → ℝ) (F : ℕ → Set E),
      (∀ n : ℕ, ℰ.IsQuasiContinuous (u_tilde n)) ∧
      (∀ n : ℕ, u_tilde n =ᵐ[m] ((u n : ℰ.domain) : E → ℝ)) ∧
      IsNest ℰ F ∧
      (∀ k : ℕ, ℰ.cap (F k)ᶜ < (1 / 2 : ℝ≥0∞) ^ k) ∧
      (∀ n k : ℕ, ContinuousOn (u_tilde n) (F k)) ∧
      (∀ (n : ℕ) (v : E → ℝ), ℰ.IsQuasiContinuous v →
        v =ᵐ[m] ((u n : ℰ.domain) : E → ℝ) → ℰ.IsPolarZero {x | u_tilde n x ≠ v x}) := by
  choose u_tilde hu_qc hu_ae using fun n : ℕ ↦ ℰ.exists_quasiContinuous_modification hReg (u n)
  obtain ⟨F, hFc, hFm, hFlt, hFtend, hFcont⟩ := exists_nest_of_isQuasiContinuous ℰ u_tilde hu_qc
  exact ⟨u_tilde, F, hu_qc, hu_ae, ⟨hFc, hFm, hFtend⟩, hFlt, hFcont, fun n v hv_qc hv_ae ↦
    ℰ.isPolarZero_eq_of_ae_eq (hu_qc n) hv_qc ((hu_ae n).trans hv_ae.symm)⟩

/-- Measure domination by outer capacity (`m A ≤ ℰ.cap A`) when open sets are measurable. -/
theorem measure_le_cap_of_subset {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} (ℰ : SymmetricDirichletForm m) (A : Set E) :
    m A ≤ ℰ.cap A := by
  rw [ProbabilityTheory.SymmetricDirichletForm.cap_apply]
  exact le_iInf₂ fun _ hU ↦ (measure_mono hU.2).trans (ℰ.measure_le_openCap hU.1.measurableSet)

/-- Every `ℰ`-polar set has `m`-measure zero whenever open sets are measurable. -/
theorem IsPolarZero.measure_eq_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} {ℰ : SymmetricDirichletForm m} {A : Set E}
    (hA : ℰ.IsPolarZero A) : m A = 0 :=
  le_antisymm ((measure_le_cap_of_subset ℰ A).trans ((ℰ.isPolarZero_iff _).mp hA).le) bot_le

/-- **Polar-set order separation**: if `u₁, u₂` are `ℰ`-quasi-continuous and `u₁ ≤ᵐ[m] u₂`, then
`{x | u₂ x < u₁ x}` is `ℰ`-polar (`IsPolarZero`). -/
theorem isPolarZero_lt_of_ae_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {u₁ u₂ : E → ℝ}
    (hu₁ : ℰ.IsQuasiContinuous u₁) (hu₂ : ℰ.IsQuasiContinuous u₂) (hle : u₁ ≤ᵐ[m] u₂) :
    ℰ.IsPolarZero {x | u₂ x < u₁ x} :=
  (ℰ.isPolarZero_eq_of_ae_eq (IsQuasiContinuous.sup hu₁ hu₂) hu₂
    (hle.mono fun _ hx ↦ max_eq_right hx)).mono
    fun _ hx ↦ by simpa only [Set.mem_ofPred_eq, Pi.sup_apply, ne_eq, max_eq_right_iff, not_le]
      using hx

/-- **Singleton capacity dichotomy**: for every `x : E`, either `{x}` is polar with `m {x} = 0`,
or `0 < ℰ.cap {x}` and `{x}` is non-polar. -/
theorem cap_singleton_eq_zero_or_pos {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} (ℰ : SymmetricDirichletForm m) (x : E) :
    (ℰ.IsPolarZero ({x} : Set E) ∧ m ({x} : Set E) = 0) ∨
      (0 < ℰ.cap ({x} : Set E) ∧ ¬ ℰ.IsPolarZero ({x} : Set E)) := by
  by_cases h : ℰ.cap ({x} : Set E) = 0
  · exact Or.inl ⟨(ℰ.isPolarZero_iff _).mpr h,
      IsPolarZero.measure_eq_zero ((ℰ.isPolarZero_iff _).mpr h)⟩
  · exact Or.inr ⟨pos_iff_ne_zero.mpr h, fun hpol ↦ h ((ℰ.isPolarZero_iff _).mp hpol)⟩

/-- Any singleton carrying positive `m`-measure has strictly positive capacity. -/
theorem cap_singleton_pos_of_measure_pos {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} (ℰ : SymmetricDirichletForm m) {x : E}
    (hx : 0 < m ({x} : Set E)) : 0 < ℰ.cap ({x} : Set E) :=
  hx.trans_le (measure_le_cap_of_subset ℰ {x})

/-- Under `[m.IsOpenPosMeasure]`, every isolated point has strictly positive capacity. -/
theorem cap_singleton_pos_of_isOpen {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} [m.IsOpenPosMeasure] (ℰ : SymmetricDirichletForm m)
    {x : E} (hx : IsOpen ({x} : Set E)) : 0 < ℰ.cap ({x} : Set E) :=
  pos_iff_ne_zero.mpr fun h0 ↦
    ℰ.open_nonempty_not_isPolarZero hx ⟨x, rfl⟩ ((ℰ.isPolarZero_iff _).mpr h0)

/-- Composition with a continuous map `g : ℝ → ℝ` preserves `ℰ`-quasi-continuity. -/
theorem IsQuasiContinuous.comp_continuous {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {f : E → ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hf : ℰ.IsQuasiContinuous f) :
    ℰ.IsQuasiContinuous (fun x ↦ g (f x)) := by
  rw [ProbabilityTheory.SymmetricDirichletForm.isQuasiContinuous_iff] at hf ⊢; intro ε hε
  obtain ⟨G, hGo, hGc, hGcont⟩ := hf ε hε; exact ⟨G, hGo, hGc, hg.comp_continuousOn hGcont⟩

/-- Natural-number powers of `ℰ`-quasi-continuous functions are `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.pow {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {f : E → ℝ}
    (hf : ℰ.IsQuasiContinuous f) (n : ℕ) : ℰ.IsQuasiContinuous (fun x ↦ f x ^ n) :=
  IsQuasiContinuous.comp_continuous (continuous_pow n) hf

/-- Pointwise maxima of `ℰ`-quasi-continuous functions are `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.max {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {f g : E → ℝ}
    (hf : ℰ.IsQuasiContinuous f) (hg : ℰ.IsQuasiContinuous g) :
    ℰ.IsQuasiContinuous (fun x ↦ max (f x) (g x)) := IsQuasiContinuous.sup hf hg

/-- Pointwise minima of `ℰ`-quasi-continuous functions are `ℰ`-quasi-continuous. -/
theorem IsQuasiContinuous.min {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {f g : E → ℝ}
    (hf : ℰ.IsQuasiContinuous f) (hg : ℰ.IsQuasiContinuous g) :
    ℰ.IsQuasiContinuous (fun x ↦ min (f x) (g x)) := IsQuasiContinuous.inf hf hg

/-- Clamping an `ℰ`-quasi-continuous function to `[0, 1]` preserves `ℰ`-quasi-continuity. -/
theorem IsQuasiContinuous.clamp {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {f : E → ℝ}
    (hf : ℰ.IsQuasiContinuous f) :
    ℰ.IsQuasiContinuous (fun x ↦ Max.max (0 : ℝ) (Min.min (f x) 1)) :=
  IsQuasiContinuous.max (IsQuasiContinuous.const ℰ 0)
    (IsQuasiContinuous.min hf (IsQuasiContinuous.const ℰ 1))

/-- Normal contraction cutoff `Analysis.unitCutoff` preserves `ℰ`-quasi-continuity. -/
theorem IsQuasiContinuous.unitCutoff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {f : E → ℝ}
    (hf : ℰ.IsQuasiContinuous f) :
    ℰ.IsQuasiContinuous (fun x ↦ Analysis.unitCutoff (f x)) :=
  IsQuasiContinuous.comp_continuous Analysis.continuous_unitCutoff hf

end SymmetricDirichletForm

end QuasiContinuousNest

/-! ### 2. Capacity-to-equilibrium potential and sub-Markov resolvent bridges -/

section EquilibriumAndSubMarkovResolvent

namespace SymmetricDirichletForm

private lemma innerOne_posPart_le {E : Type*} [MeasurableSpace E] {m : Measure E}
    (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) :
    let uPos : ℰ.domain := ⟨(u : Lp ℝ 2 m) ⊔ 0, ℰ.isBeurlingDeny.sup_mem u 0⟩
    ℰ.innerOne uPos uPos ≤ ℰ.innerOne u uPos := by
  intro uPos
  let uNeg : ℰ.domain := ⟨(-(u : Lp ℝ 2 m)) ⊔ 0, ℰ.isBeurlingDeny.sup_mem (-u) 0⟩
  let uAbs : ℰ.domain := ⟨|(u : Lp ℝ 2 m)|, ℰ.isBeurlingDeny.abs_mem u⟩
  have hpos_ae : ∀ᵐ x ∂m, ((uPos : Lp ℝ 2 m) x = max ((u : E → ℝ) x) 0) ∧
      ((uNeg : Lp ℝ 2 m) x = max (-((u : E → ℝ) x)) 0) := by
    filter_upwards [Lp.coeFn_sup (u : Lp ℝ 2 m) 0, Lp.coeFn_sup (-(u : Lp ℝ 2 m)) 0,
      Lp.coeFn_neg (u : Lp ℝ 2 m), Lp.coeFn_zero ℝ 2 m] with x hs1 hs2 hneg hz
    refine ⟨?_, ?_⟩
    · change ((u : Lp ℝ 2 m) ⊔ 0) x = _; rw [hs1, Pi.sup_apply, hz, Pi.zero_apply]
    · change ((-(u : Lp ℝ 2 m)) ⊔ 0) x = _
      rw [hs2, Pi.sup_apply, hneg, hz, Pi.neg_apply, Pi.zero_apply]
  have hu_eq : u = uPos - uNeg := Subtype.ext (Lp.ext (by
    filter_upwards [hpos_ae, Lp.coeFn_sub (uPos : Lp ℝ 2 m) (uNeg : Lp ℝ 2 m)] with x ⟨h1, h2⟩ hsub
    change (u : E → ℝ) x = ((uPos : Lp ℝ 2 m) - (uNeg : Lp ℝ 2 m)) x
    rw [hsub, Pi.sub_apply, h1, h2]; rcases le_total ((u : E → ℝ) x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring))
  have habs_eq : uAbs = uPos + uNeg := Subtype.ext (Lp.ext (by
    filter_upwards [hpos_ae, Lp.coeFn_abs (u : Lp ℝ 2 m),
      Lp.coeFn_add (uPos : Lp ℝ 2 m) (uNeg : Lp ℝ 2 m)] with x ⟨h1, h2⟩ habs hadd
    change |(u : Lp ℝ 2 m)| x = ((uPos : Lp ℝ 2 m) + (uNeg : Lp ℝ 2 m)) x
    rw [habs, hadd, Pi.add_apply, h1, h2]; rcases le_total ((u : E → ℝ) x) 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring))
  have hinner_zero : ⟪(uNeg : Lp ℝ 2 m), (uPos : Lp ℝ 2 m)⟫_ℝ = 0 := by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae (hpos_ae.mono fun x ⟨h1, h2⟩ ↦ ?_)
    change ⟪(uNeg : Lp ℝ 2 m) x, (uPos : Lp ℝ 2 m) x⟫_ℝ = 0
    simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
    rcases le_total ((u : E → ℝ) x) 0 with hx | hx
    · rw [max_eq_right hx, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero]
  have hform_le : ℰ.form (uPos + uNeg) (uPos + uNeg) ≤ ℰ.form (uPos - uNeg) (uPos - uNeg) := by
    rw [← habs_eq, ← hu_eq]; exact ℰ.isBeurlingDeny.energy_abs_le u
  have h1 : ℰ.form (uPos + uNeg) (uPos + uNeg) =
      ℰ.form uPos uPos + 2 * ℰ.form uNeg uPos + ℰ.form uNeg uNeg := by
    simp only [map_add, LinearMap.add_apply, ℰ.isBeurlingDeny.symm uPos uNeg]; ring
  have h2 : ℰ.form (uPos - uNeg) (uPos - uNeg) =
      ℰ.form uPos uPos - 2 * ℰ.form uNeg uPos + ℰ.form uNeg uNeg := by
    simp only [map_sub, LinearMap.sub_apply, ℰ.isBeurlingDeny.symm uPos uNeg]; ring
  have hcross : ℰ.form uNeg uPos ≤ 0 := by rw [h1, h2] at hform_le; linarith
  have hu_split : ℰ.innerOne u uPos = ℰ.innerOne uPos uPos - ℰ.innerOne uNeg uPos := by
    rw [hu_eq]; simp only [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, map_sub,
      LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left]; ring
  have hneg_pos : ℰ.innerOne uNeg uPos ≤ 0 := by
    rw [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, hinner_zero, add_zero]
    exact hcross
  linarith

/-- **1-excessiveness of the equilibrium potential**:
1. `0 ≤ ℰ.innerOne (ℰ.equilibriumPotential hU) v` for every `v ∈ ℰ.domain` with `0 ≤ᵐ[m] v`;
2. for every `β > 0`, `β • ℰ.resolvent (1 + β) e_U ≤ᵐ[m] e_U`. -/
theorem equilibriumPotential_innerOne_and_resolvent_excessive {E : Type*} [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {U : Set E} (hU : ℰ.openCap U < ⊤) :
    (∀ v : ℰ.domain, (0 : E → ℝ) ≤ᵐ[m] (v : E → ℝ) →
      0 ≤ ℰ.innerOne (ℰ.equilibriumPotential hU) v) ∧
    (∀ {β : ℝ} (hβ : 0 < β),
      ((β • (ℰ.resolvent (by linarith : 0 < 1 + β)
          (ℰ.equilibriumPotential hU : Lp ℝ 2 m) : Lp ℝ 2 m) : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m]
        ((ℰ.equilibriumPotential hU : ℰ.domain) : E → ℝ)) := by
  let e := ℰ.equilibriumPotential hU
  have hinner : ∀ v : ℰ.domain, (0 : E → ℝ) ≤ᵐ[m] (v : E → ℝ) → 0 ≤ ℰ.innerOne e v := fun v hv ↦ by
    have hw : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (((e + v : ℰ.domain) : Lp ℝ 2 m) : E → ℝ) x := by
      filter_upwards [(ℰ.equilibriumPotential_ae_properties hU).2.2, hv,
        Lp.coeFn_add (e : Lp ℝ 2 m) (v : Lp ℝ 2 m)] with x hxe hxv hadd hxU
      change 1 ≤ ((e : Lp ℝ 2 m) + (v : Lp ℝ 2 m)) x
      rw [hadd, Pi.add_apply, hxe hxU]; change (0 : ℝ) ≤ (v : E → ℝ) x at hxv; linarith
    simpa [e] using innerOne_equilibriumPotential_sub_nonneg ℰ hU hw
  refine ⟨hinner, fun {β} hβ ↦ ?_⟩
  have h1b : 0 < 1 + β := by linarith
  let r : ℰ.domain := β • ℰ.resolvent h1b (e : Lp ℝ 2 m); let u : ℰ.domain := r - e
  let uPos : ℰ.domain := ⟨(u : Lp ℝ 2 m) ⊔ 0, ℰ.isBeurlingDeny.sup_mem u 0⟩
  have huPos_ae : ∀ᵐ x ∂m, (uPos : Lp ℝ 2 m) x = max ((u : E → ℝ) x) 0 := by
    filter_upwards [Lp.coeFn_sup (u : Lp ℝ 2 m) 0, Lp.coeFn_zero ℝ 2 m] with x hsup hz
    change ((u : Lp ℝ 2 m) ⊔ 0) x = _; rw [hsup, Pi.sup_apply, hz, Pi.zero_apply]
  have huPos_nn : (0 : E → ℝ) ≤ᵐ[m] (uPos : E → ℝ) :=
    huPos_ae.mono fun _ hx ↦ by change 0 ≤ (uPos : Lp ℝ 2 m) _; rw [hx]; exact le_max_right _ _
  have hr_eq : ℰ.innerOne r uPos =
      β * ⟪(e : Lp ℝ 2 m) - (r : Lp ℝ 2 m), (uPos : Lp ℝ 2 m)⟫_ℝ := by
    have hres := ℰ.resolvent_inner_eq h1b (e : Lp ℝ 2 m) uPos
    have hform_r : ℰ.innerOne r uPos =
        β * (ℰ.form (ℰ.resolvent h1b (e : Lp ℝ 2 m)) uPos +
          ⟪(ℰ.resolvent h1b (e : Lp ℝ 2 m) : Lp ℝ 2 m), (uPos : Lp ℝ 2 m)⟫_ℝ) := by
      simp only [r, ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Submodule.coe_smul, inner_smul_left, conj_trivial]
      ring
    have h1 : ℰ.form (ℰ.resolvent h1b (e : Lp ℝ 2 m)) uPos +
        ⟪(ℰ.resolvent h1b (e : Lp ℝ 2 m) : Lp ℝ 2 m), (uPos : Lp ℝ 2 m)⟫_ℝ =
        ⟪(e : Lp ℝ 2 m), (uPos : Lp ℝ 2 m)⟫_ℝ -
          β * ⟪(ℰ.resolvent h1b (e : Lp ℝ 2 m) : Lp ℝ 2 m), (uPos : Lp ℝ 2 m)⟫_ℝ := by linarith
    rw [hform_r, h1, inner_sub_left, Submodule.coe_smul, inner_smul_left, conj_trivial]
  have hu_dot : ⟪(u : Lp ℝ 2 m), (uPos : Lp ℝ 2 m)⟫_ℝ = ‖(uPos : Lp ℝ 2 m)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae (huPos_ae.mono fun x hx ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    change (uPos : Lp ℝ 2 m) x * (u : E → ℝ) x = (uPos : Lp ℝ 2 m) x * (uPos : Lp ℝ 2 m) x
    rw [hx]; rcases le_total ((u : E → ℝ) x) 0 with h | h
    · rw [max_eq_right h, zero_mul, zero_mul]
    · rw [max_eq_left h]
  have hr_nonpos : ℰ.innerOne r uPos ≤ 0 := by
    rw [hr_eq, show (e : Lp ℝ 2 m) - (r : Lp ℝ 2 m) = -(u : Lp ℝ 2 m) by simp [u],
      inner_neg_left, hu_dot]; nlinarith [sq_nonneg ‖(uPos : Lp ℝ 2 m)‖]
  have huPos_le0 : ℰ.innerOne uPos uPos ≤ 0 := by
    have hle := innerOne_posPart_le ℰ u
    have hsplit : ℰ.innerOne u uPos = ℰ.innerOne r uPos - ℰ.innerOne e uPos := by
      simp only [u, ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, map_sub,
        LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left]; ring
    linarith [hinner uPos huPos_nn]
  have huPos_ae0 : (uPos : Lp ℝ 2 m) =ᵐ[m] (0 : E → ℝ) := by
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((ℰ.lp_norm_sq_le_innerOne uPos).trans huPos_le0) (sq_nonneg _)))]
    exact Lp.coeFn_zero ℝ 2 m
  filter_upwards [huPos_ae0, huPos_ae, Lp.coeFn_sub (r : Lp ℝ 2 m) (e : Lp ℝ 2 m)]
    with x hx0 hsup hsub
  have hux : (u : E → ℝ) x ≤ 0 :=
    (le_max_left ((u : E → ℝ) x) 0).trans_eq (by rw [← hsup]; exact hx0)
  have hsubx : (u : E → ℝ) x = (r : Lp ℝ 2 m) x - (e : E → ℝ) x := by
    change ((r - e : ℰ.domain) : Lp ℝ 2 m) x = _; rw [Submodule.coe_sub, hsub, Pi.sub_apply]
  change (r : Lp ℝ 2 m) x ≤ (e : E → ℝ) x; linarith

/-- Hilbert `1`-energy bound for the `α`-resolvent:
`ℰ.innerOne (ℰ.resolvent hα f) (ℰ.resolvent hα f) ≤ max α⁻¹ (α⁻¹ ^ 2) * ‖f‖ ^ 2`. -/
theorem innerOne_resolvent_self_le {E : Type*} [MeasurableSpace E] {m : Measure E}
    (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 m) :
    ℰ.innerOne (ℰ.resolvent hα f) (ℰ.resolvent hα f) ≤ max α⁻¹ (α⁻¹ ^ 2) * ‖f‖ ^ 2 := by
  let r := ℰ.resolvent hα f
  have hvar : ℰ.form r r + α * ‖(r : Lp ℝ 2 m)‖ ^ 2 = ⟪f, (r : Lp ℝ 2 m)⟫_ℝ := by
    have h0 : ℰ.form r r + α * ⟪(r : Lp ℝ 2 m), (r : Lp ℝ 2 m)⟫_ℝ = ⟪f, (r : Lp ℝ 2 m)⟫_ℝ :=
      ℰ.resolvent_inner_eq hα f r
    rwa [real_inner_self_eq_norm_sq] at h0
  have hnorm : ‖(r : Lp ℝ 2 m)‖ ≤ α⁻¹ * ‖f‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hα, mul_comm]; exact ℰ.norm_resolvent_le hα f
  have hinner_le : ⟪f, (r : Lp ℝ 2 m)⟫_ℝ ≤ α⁻¹ * ‖f‖ ^ 2 := (real_inner_le_norm f _).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (by ring))
  change ℰ.innerOne r r ≤ max α⁻¹ (α⁻¹ ^ 2) * ‖f‖ ^ 2
  rw [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, real_inner_self_eq_norm_sq]
  rcases le_or_gt 1 α with h1a | ha1
  · have hle : ℰ.form r r + ‖(r : Lp ℝ 2 m)‖ ^ 2 ≤ ℰ.form r r + α * ‖(r : Lp ℝ 2 m)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(r : Lp ℝ 2 m)‖]
    exact ((hle.trans_eq hvar).trans hinner_le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have h1le : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr ha1.le
    have hle : ℰ.form r r + ‖(r : Lp ℝ 2 m)‖ ^ 2 ≤
        α⁻¹ * (ℰ.form r r + α * ‖(r : Lp ℝ 2 m)‖ ^ 2) := by
      have h1 : ℰ.form r r ≤ α⁻¹ * ℰ.form r r := by
        nth_rw 1 [← one_mul (ℰ.form r r)]
        exact mul_le_mul_of_nonneg_right h1le (ℰ.isBeurlingDeny.nonneg r)
      have h2 : α⁻¹ * (α * ‖(r : Lp ℝ 2 m)‖ ^ 2) = ‖(r : Lp ℝ 2 m)‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      linarith
    exact ((hle.trans (by rw [hvar])).trans
      ((mul_le_mul_of_nonneg_left hinner_le (by positivity)).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Energy and `L²`-pairing bounds between `ℰ.equilibriumPotential hU` and `ℰ.resolvent hα f`
for nonnegative `f ∈ L²(m)`. -/
theorem equilibriumPotential_resolvent_innerOne_bound {E : Type*} [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {U : Set E} (hU : ℰ.openCap U < ⊤)
    {α : ℝ} (hα : 0 < α) {f : Lp ℝ 2 m} (hf : (0 : E → ℝ) ≤ᵐ[m] (f : E → ℝ)) :
    0 ≤ ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.resolvent hα f) ∧
    ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.resolvent hα f) ≤
      Real.sqrt (ℰ.openCap U).toReal * Real.sqrt (max α⁻¹ (α⁻¹ ^ 2)) * ‖f‖ ∧
    0 ≤ ⟪(ℰ.equilibriumPotential hU : Lp ℝ 2 m), f⟫_ℝ ∧
    ⟪(ℰ.equilibriumPotential hU : Lp ℝ 2 m), f⟫_ℝ ≤
      Real.sqrt (ℰ.openCap U).toReal * ‖f‖ := by
  let e := ℰ.equilibriumPotential hU; let r := ℰ.resolvent hα f
  have hcs_e : ℰ.innerOne e r ≤ Real.sqrt (ℰ.innerOne e e) * Real.sqrt (ℰ.innerOne r r) := by
    rw [ℰ.innerOne_eq_energyOneVec_inner e r, ℰ.innerOne_self_eq_energyOneVec_norm_sq e,
      ℰ.innerOne_self_eq_energyOneVec_norm_sq r, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    exact real_inner_le_norm _ _
  have hr_le : Real.sqrt (ℰ.innerOne r r) ≤ Real.sqrt (max α⁻¹ (α⁻¹ ^ 2)) * ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (innerOne_resolvent_self_le ℰ hα f)
  have h2 : ℰ.innerOne e r ≤
      Real.sqrt (ℰ.openCap U).toReal * Real.sqrt (max α⁻¹ (α⁻¹ ^ 2)) * ‖f‖ := by
    rw [← ℰ.equilibriumPotential_innerOne hU]
    exact (hcs_e.trans (mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg _))).trans_eq (by ring)
  have h3 : 0 ≤ ⟪(e : Lp ℝ 2 m), f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ((ℰ.equilibriumPotential_ae_properties hU).1.mp
      (hf.mono fun x hxf hxe ↦ ?_))
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg hxf hxe
  have he_norm : ‖(e : Lp ℝ 2 m)‖ ≤ Real.sqrt (ℰ.openCap U).toReal := by
    rw [← ℰ.equilibriumPotential_innerOne hU]
    exact Real.le_sqrt_of_sq_le (ℰ.lp_norm_sq_le_innerOne e)
  exact ⟨(equilibriumPotential_innerOne_and_resolvent_excessive ℰ hU).1 r
      (resolvent_nonneg_of_nonneg ℰ hα hf), h2, h3,
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _))⟩

/-- **Equilibrium-potential and resolvent capacity bound**: connects `ℰ.equilibriumPotential hU`,
`ℰ.resolvent hα f`, and `cap_le_innerOne_of_isOpen_ae` on `A ⊆ U` whenever `1 ≤ ℰ.resolvent hα f`
`m`-a.e. on open `U` with `ℰ.openCap U < ⊤`. -/
theorem equilibriumPotential_resolvent_bound {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {U A : Set E} (hU_open : IsOpen U)
    (hAU : A ⊆ U) (hU : ℰ.openCap U < ⊤) {α : ℝ} (hα : 0 < α) {f : Lp ℝ 2 m}
    (hf_adm : ∀ᵐ x ∂m, x ∈ U → 1 ≤ ((ℰ.resolvent hα f : ℰ.domain) : E → ℝ) x) :
    ℰ.cap A ≤ ℰ.openCap U ∧
    ℰ.openCap U =
      ENNReal.ofReal (ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.equilibriumPotential hU)) ∧
    ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.equilibriumPotential hU) ≤
      ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.resolvent hα f) ∧
    ℰ.cap A ≤ ENNReal.ofReal (ℰ.innerOne (ℰ.resolvent hα f) (ℰ.resolvent hα f)) ∧
    ℰ.cap A ≤ ENNReal.ofReal (max α⁻¹ (α⁻¹ ^ 2) * ‖f‖ ^ 2) :=
  ⟨(ℰ.cap_mono hAU).trans (ℰ.cap_eq_openCap hU_open).le,
   by rw [ℰ.equilibriumPotential_innerOne hU, ENNReal.ofReal_toReal hU.ne],
   equilibriumPotential_innerOne_le ℰ hU hf_adm,
   cap_le_innerOne_of_isOpen_ae ℰ hU_open hAU hf_adm,
   (cap_le_innerOne_of_isOpen_ae ℰ hU_open hAU hf_adm).trans
     (ENNReal.ofReal_le_ofReal (innerOne_resolvent_self_le ℰ hα f))⟩

end SymmetricDirichletForm

section SubMarkovResolventMeasure

variable {E : Type u} [TopologicalSpace E]

/-- Positive linear functional on `C_c(E, ℝ)` induced by evaluating a positivity-preserving
continuous linear operator `R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)` at `x : E`. -/
noncomputable def subMarkovResolventFunctional (R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R f y) (x : E) :
    C_c(E, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := R (φ : C₀(E, ℝ)) x
  map_add' φ ψ := by
    change R ((φ + ψ : C_c(E, ℝ)) : C₀(E, ℝ)) x = _
    rw [show ((φ + ψ : C_c(E, ℝ)) : C₀(E, ℝ)) = (φ : C₀(E, ℝ)) + (ψ : C₀(E, ℝ)) from
      by ext; rfl, map_add]; rfl
  map_smul' c φ := by
    change R ((c • φ : C_c(E, ℝ)) : C₀(E, ℝ)) x = _
    rw [show ((c • φ : C_c(E, ℝ)) : C₀(E, ℝ)) = c • (φ : C₀(E, ℝ)) from by ext; rfl,
      map_smul]; rfl
  monotone' φ ψ hle := by
    have hs : 0 ≤ R ((ψ - φ : C_c(E, ℝ)) : C₀(E, ℝ)) x := hPos _ (fun y ↦ sub_nonneg.mpr (hle y)) x
    rw [show ((ψ - φ : C_c(E, ℝ)) : C₀(E, ℝ)) = (ψ : C₀(E, ℝ)) - (φ : C₀(E, ℝ)) from by ext; rfl,
      map_sub] at hs; exact sub_nonneg.mp hs

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.subMarkovResolventFunctional`. -/
@[simp, grind =]
theorem subMarkovResolventFunctional_apply (R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R f y)
    (x : E) (φ : C_c(E, ℝ)) :
    subMarkovResolventFunctional R hPos x φ = R (φ : C₀(E, ℝ)) x := by rfl

variable [T2Space E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Regular Borel Riesz–Markov measure representing `φ ↦ R (φ : C₀(E, ℝ)) x`. -/
noncomputable def subMarkovResolventMeasure (R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R f y) (x : E) : Measure E :=
  RealRMK.rieszMeasure (subMarkovResolventFunctional R hPos x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.subMarkovResolventMeasure`. -/
theorem subMarkovResolventMeasure_def (R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R f y) (x : E) :
    subMarkovResolventMeasure R hPos x =
      RealRMK.rieszMeasure (subMarkovResolventFunctional R hPos x) := by rfl

/-- Integral representation formula for `PaperLib.ProbabilityTheory.subMarkovResolventMeasure`. -/
@[simp]
theorem integral_subMarkovResolventMeasure (R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R f y) (x : E) (φ : C_c(E, ℝ)) :
    ∫ y, φ y ∂(subMarkovResolventMeasure R hPos x) = R (φ : C₀(E, ℝ)) x :=
  RealRMK.integral_rieszMeasure (subMarkovResolventFunctional R hPos x) φ

/-- Regularity of `PaperLib.ProbabilityTheory.subMarkovResolventMeasure`. -/
theorem subMarkovResolventMeasure_regular (R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R f y) (x : E) :
    (subMarkovResolventMeasure R hPos x).Regular :=
  RealRMK.regular_rieszMeasure (subMarkovResolventFunctional R hPos x)

private lemma mul_subMarkovResolventMeasure_univ_le_one (R : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R f y)
    {α : ℝ} (hα : 0 < α)
    (hSub : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y ∧ f y ≤ 1) → ∀ y : E, α * R f y ≤ 1)
    (x : E) :
    ENNReal.ofReal α * subMarkovResolventMeasure R hPos x Set.univ ≤ 1 := by
  let μ := subMarkovResolventMeasure R hPos x
  have : μ.Regular := subMarkovResolventMeasure_regular R hPos x
  change ENNReal.ofReal α * μ Set.univ ≤ 1
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]; simp_rw [ENNReal.mul_iSup]
  refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hf1, hKcomp, _, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
  let φ : C_c(E, ℝ) := ⟨f, hasCompactSupport_def.mpr hKcomp⟩
  have hle : μ K ≤ ENNReal.ofReal (R (φ : C₀(E, ℝ)) x) := by
    rw [show μ = RealRMK.rieszMeasure (subMarkovResolventFunctional R hPos x) from
      subMarkovResolventMeasure_def R hPos x]
    have hrmk := RealRMK.rieszMeasure_le_of_eq_one (subMarkovResolventFunctional R hPos x)
      (f := φ) (fun y ↦ (hf01 y).1) hK hf1
    rwa [subMarkovResolventFunctional_apply] at hrmk
  exact (mul_le_mul_of_nonneg_left hle zero_le).trans <|
    (ENNReal.ofReal_mul hα.le).symm.trans_le
      (ENNReal.ofReal_le_one.mpr (hSub (φ : C₀(E, ℝ)) (fun y ↦ ⟨(hf01 y).1, (hf01 y).2⟩) x))

end SubMarkovResolventMeasure

private lemma isSubProbability_of_mul_le_one {E : Type u} [MeasurableSpace E]
    {μ : Measure E} {α : ℝ} (hle : ENNReal.ofReal α * μ Set.univ ≤ 1) :
    IsSubProbabilityMeasure (ENNReal.ofReal α • μ) ∧ (1 ≤ α → IsSubProbabilityMeasure μ) :=
  ⟨isSubProbabilityMeasure_iff.mpr (by simpa only [smul_apply, smul_eq_mul] using hle),
   fun h1α ↦ isSubProbabilityMeasure_iff.mpr
     ((le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr h1α)).trans hle)⟩

section LaplaceUniquenessHelper

private noncomputable def clampExp (t : ℝ) : I :=
  ⟨min (Real.exp (-t)) 1, le_min (Real.exp_pos (-t)).le zero_le_one, min_le_right _ _⟩

private lemma clampExp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : (clampExp t : ℝ) = Real.exp (-t) :=
  min_eq_left (Real.exp_le_one_iff.mpr (by linarith))

private lemma integrableOn_exp_mul_bdd {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    {C : ℝ} (hg_bdd : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * g t) (Set.Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hg_meas)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hg_bdd t (Set.mem_Ioi.mp ht).le) (Real.exp_pos _).le)

private lemma integral_bernstein_clampExp_eq_zero {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    {C : ℝ} (hg_bdd : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C)
    (hg_lap : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((n + 1 : ℕ) : ℝ) * t) * g t = 0)
    (n ν : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), bernstein n ν (clampExp t) * (Real.exp (-t) * g t) = 0 := by
  let m : ℕ := n - ν
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ), bernstein n ν (clampExp t) * (Real.exp (-t) * g t) =
      ∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (m + 1),
        ((n.choose ν : ℝ) * (-1 : ℝ) ^ k * (m.choose k : ℝ)) *
          (Real.exp (-((ν + k + 1 : ℕ) : ℝ) * t) * g t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [bernstein_apply, clampExp_of_nonneg (Set.mem_Ioi.mp ht).le,
      show 1 - Real.exp (-t) = (-Real.exp (-t)) + 1 by ring, add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : (Real.exp (-t)) ^ ν * (Real.exp (-t)) ^ k * Real.exp (-t) =
        Real.exp (-((ν + k + 1 : ℕ) : ℝ) * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [neg_eq_neg_one_mul (Real.exp (-t)), mul_pow, ← hexp]; ring
  rw [hcongr, integral_finsetSum _ fun k _ ↦
    (integrableOn_exp_mul_bdd hg_meas hg_bdd
      (by positivity : (0 : ℝ) < ((ν + k + 1 : ℕ) : ℝ))).const_mul _]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hg_lap (ν + k), mul_zero]

private lemma integral_continuous_clampExp_eq_zero {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    {C : ℝ} (hg_bdd : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C)
    (hg_lap : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((n + 1 : ℕ) : ℝ) * t) * g t = 0)
    (ψ : C(I, ℝ)) :
    ∫ t in Set.Ioi (0 : ℝ), ψ (clampExp t) * (Real.exp (-t) * g t) = 0 := by
  have hclamp_cont : Continuous clampExp :=
    Continuous.subtype_mk ((Real.continuous_exp.comp continuous_neg).min continuous_const) _
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * g t) (Set.Ioi 0) := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_bdd hg_meas hg_bdd one_pos
  have hint_cont (φ : C(I, ℝ)) :
      IntegrableOn (fun t : ℝ ↦ φ (clampExp t) * (Real.exp (-t) * g t)) (Set.Ioi 0) :=
    (hint_exp.norm.const_mul ‖φ‖).mono'
      ((φ.continuous.comp hclamp_cont).aestronglyMeasurable.mul
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hg_meas))
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (Real.exp (-t) * g t)]
        exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm (clampExp t)) (norm_nonneg _))
  have hbern_zero (n : ℕ) :
      ∫ t in Set.Ioi (0 : ℝ), bernsteinApproximation n ψ (clampExp t) * (Real.exp (-t) * g t) =
        0 := by
    have hcongr :
        ∫ t in Set.Ioi (0 : ℝ),
          bernsteinApproximation n ψ (clampExp t) * (Real.exp (-t) * g t) =
        ∫ t in Set.Ioi (0 : ℝ), ∑ k : Fin (n + 1),
          (ψ (bernstein.z k)) * (bernstein n k (clampExp t) * (Real.exp (-t) * g t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [bernsteinApproximation.apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring
    have hint_k (k : Fin (n + 1)) := (hint_cont (bernstein n k)).const_mul (ψ (bernstein.z k))
    rw [hcongr, integral_finsetSum _ fun k _ ↦ hint_k k]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_const_mul, integral_bernstein_clampExp_eq_zero hg_meas hg_bdd hg_lap n k,
        mul_zero]
  have hnorm_le (n : ℕ) :
      ‖∫ t in Set.Ioi (0 : ℝ), ψ (clampExp t) * (Real.exp (-t) * g t)‖ ≤
        ‖bernsteinApproximation n ψ - ψ‖ * ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-t) * g t‖ := by
    have hdiff : (∫ t in Set.Ioi (0 : ℝ), ψ (clampExp t) * (Real.exp (-t) * g t)) =
        ∫ t in Set.Ioi (0 : ℝ),
          (ψ (clampExp t) - bernsteinApproximation n ψ (clampExp t)) * (Real.exp (-t) * g t) := by
      have hsub := integral_sub (hint_cont ψ) (hint_cont (bernsteinApproximation n ψ))
      simp_rw [← sub_mul] at hsub; rw [hsub, hbern_zero n, sub_zero]
    rw [hdiff]; refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
    refine integral_mono ((((hint_cont ψ).sub (hint_cont (bernsteinApproximation n ψ))).congr_fun
      (fun t _ ↦ by simp [sub_mul]) measurableSet_Ioi).norm) (hint_exp.norm.const_mul _) fun t ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, abs_sub_comm, ← Real.norm_eq_abs, ← ContinuousMap.sub_apply]
    exact mul_le_mul_of_nonneg_right
      ((bernsteinApproximation n ψ - ψ).norm_coe_le_norm (clampExp t)) (norm_nonneg _)
  have htend0 : Tendsto (fun n : ℕ ↦ ‖bernsteinApproximation n ψ - ψ‖ *
      ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-t) * g t‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (bernsteinApproximation_uniform ψ)).mul_const _
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto htend0 (Eventually.of_forall hnorm_le))
    (norm_nonneg _))

private lemma laplace_eq_zero_pos_aux {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    {C : ℝ} (hg_bdd : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C)
    (hg_rc : ∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto g (𝓝[Set.Ioi t₀] t₀) (𝓝 (g t₀)))
    (hg_lap : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((n + 1 : ℕ) : ℝ) * t) * g t = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hpos : 0 < g t₀) : False := by
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hg_bdd 0 le_rfl)
  obtain ⟨r, hr0, hrU⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hg_rc t₀ ht₀) (Ici_mem_nhds (half_lt_self hpos)))
  let a : ℝ := Real.exp (-(t₀ + r)); let b : ℝ := Real.exp (-t₀)
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  let a' : ℝ := a + (b - a) / 4; let b' : ℝ := b - (b - a) / 4
  have ha' : a < a' := by dsimp [a']; linarith
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hb' : b' < b := by dsimp [b']; linarith
  have ha'_pos : 0 < a' := lt_trans (Real.exp_pos _) ha'
  have hb'_pos : 0 < b' := lt_trans ha'_pos ha'b'
  let tent : ℝ → ℝ := fun y ↦ max 0 (min (y - a) (b - y))
  let ψ : C(I, ℝ) := ⟨fun y ↦ tent (y : ℝ),
    (by dsimp [tent]; fun_prop : Continuous tent).comp continuous_subtype_val⟩
  have hI0 := integral_continuous_clampExp_eq_zero hg_meas hg_bdd hg_lap ψ
  have hclamp_cont : Continuous clampExp :=
    Continuous.subtype_mk ((Real.continuous_exp.comp continuous_neg).min continuous_const) _
  have hint_all :
      IntegrableOn (fun t : ℝ ↦ ψ (clampExp t) * (Real.exp (-t) * g t)) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (‖ψ‖ * C)).mono'
      ((ψ.continuous.comp hclamp_cont).aestronglyMeasurable.mul
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hg_meas)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |ψ (clampExp t)| * (Real.exp (-t) * |g t|)
        ≤ ‖ψ‖ * (Real.exp (-t) * C) := mul_le_mul (ψ.norm_coe_le_norm _)
          (mul_le_mul_of_nonneg_left (hg_bdd t (Set.mem_Ioi.mp ht).le) (Real.exp_pos _).le)
          (by positivity) (norm_nonneg _)
      _ = ‖ψ‖ * C * Real.exp (-1 * t) := by rw [neg_one_mul]; ring
  have hnn_all : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ (clampExp t) * (Real.exp (-t) * g t) := by
    intro t ht; change 0 ≤ tent (clampExp t : ℝ) * (Real.exp (-t) * g t)
    rw [clampExp_of_nonneg (Set.mem_Ioi.mp ht).le]
    by_cases hy : a < Real.exp (-t) ∧ Real.exp (-t) < b
    · have hlt1 : -(t₀ + r) < -t := Real.exp_lt_exp.mp hy.1
      have hlt2 : -t < -t₀ := Real.exp_lt_exp.mp hy.2
      have hgt : g t₀ / 2 ≤ g t :=
        hrU ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,
          Set.mem_Ioi.mpr (by linarith)⟩
      exact mul_nonneg (le_max_left _ _) (mul_nonneg (Real.exp_pos _).le (by linarith))
    · rw [not_and_or, not_lt, not_lt] at hy; rcases hy with hle | hge
      · rw [show tent (Real.exp (-t)) = 0 from max_eq_left ((min_le_left _ _).trans (by linarith)),
          zero_mul]
      · rw [show tent (Real.exp (-t)) = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)),
          zero_mul]
  let t₁ : ℝ := -Real.log b'; let t₂ : ℝ := -Real.log a'
  have ht₁_ge : t₀ < t₁ := by
    have hlog := Real.log_lt_log hb'_pos hb'; rw [Real.log_exp (-t₀)] at hlog; dsimp [t₁]; linarith
  have ht₁₂ : t₁ < t₂ := by
    have hlog := Real.log_lt_log ha'_pos ha'b'; dsimp [t₁, t₂]; linarith
  have hJ_sub : Set.Ioo t₁ t₂ ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ lt_of_le_of_lt ht₀ (ht₁_ge.trans ht.1)
  let c : ℝ := ((b - a) / 4) * (a' * (g t₀ / 2)); have hc : 0 < c := by positivity
  have hJ_pos : 0 < ∫ t in Set.Ioo t₁ t₂, ψ (clampExp t) * (Real.exp (-t) * g t) := by
    have hmono : ∫ t in Set.Ioo t₁ t₂, c ≤
        ∫ t in Set.Ioo t₁ t₂, ψ (clampExp t) * (Real.exp (-t) * g t) := by
      refine setIntegral_mono_on (integrableOn_const (hs := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (hint_all.mono_set hJ_sub) measurableSet_Ioo fun t ht ↦ ?_
      change c ≤ tent (clampExp t : ℝ) * (Real.exp (-t) * g t)
      rw [clampExp_of_nonneg (Set.mem_Ioi.mp (hJ_sub ht)).le]
      have hexp_ge : a' ≤ Real.exp (-t) :=
        (by dsimp [t₂]; rw [neg_neg, Real.exp_log ha'_pos] : Real.exp (-t₂) = a') ▸
          (Real.exp_lt_exp.mpr (by linarith [ht.2])).le
      have hexp_le : Real.exp (-t) ≤ b' :=
        (by dsimp [t₁]; rw [neg_neg, Real.exp_log hb'_pos] : Real.exp (-t₁) = b') ▸
          (Real.exp_lt_exp.mpr (by linarith [ht.1])).le
      have htent_ge : (b - a) / 4 ≤ tent (Real.exp (-t)) := le_max_of_le_right
        (le_min (by dsimp [a'] at hexp_ge; linarith) (by dsimp [b'] at hexp_le; linarith))
      have hlt_a : -(t₀ + r) < -t := Real.exp_lt_exp.mp (lt_of_lt_of_le ha' hexp_ge)
      have hgt : g t₀ / 2 ≤ g t := hrU ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht₁_ge.trans ht.1],
        ht₁_ge.trans ht.1⟩
      exact mul_le_mul htent_ge (mul_le_mul hexp_ge hgt (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hconst_pos : 0 < ∫ _ in Set.Ioo t₁ t₂, c := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; exact mul_pos (sub_pos.mpr ht₁₂) hc
    exact hconst_pos.trans_le hmono
  have hle_all := setIntegral_mono_set hint_all
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn_all) (Eventually.of_forall hJ_sub)
  linarith

private lemma laplace_eq_zero_of_isRightContinuous {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    {C : ℝ} (hg_bdd : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C)
    (hg_rc : ∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto g (𝓝[Set.Ioi t₀] t₀) (𝓝 (g t₀)))
    (hg_lap : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((n + 1 : ℕ) : ℝ) * t) * g t = 0) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → g t₀ = 0 := by
  intro t₀ ht₀; by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact laplace_eq_zero_pos_aux hg_meas.neg (fun t ht ↦ by simpa [abs_neg] using hg_bdd t ht)
      (fun s hs ↦ (hg_rc s hs).neg)
      (fun n ↦ by simp only [Pi.neg_apply, mul_neg, integral_neg, hg_lap n, neg_zero])
      ht₀ (neg_pos.mpr hneg)
  · exact laplace_eq_zero_pos_aux hg_meas hg_bdd hg_rc hg_lap ht₀ hpos

end LaplaceUniquenessHelper

section SubMarkovAndFellerSymmetry

private lemma measurable_uncurry_of_measurable_slice_continuous {E : Type*} [MeasurableSpace E]
    (F : ℝ → E → ℝ) (hF_meas : ∀ s : ℝ, Measurable (F s))
    (hF_cont : ∀ x : E, Continuous (fun s : ℝ ↦ F s x)) :
    Measurable (fun p : E × ℝ ↦ F p.2 p.1) := by
  let approx (n : ℕ) (p : E × ℝ) : ℝ :=
    F ((Int.floor ((2 : ℝ) ^ n * p.2) : ℝ) / (2 : ℝ) ^ n) p.1
  have happrox_meas (n : ℕ) : Measurable (approx n) := fun S hS ↦ by
    have hpre : (approx n) ⁻¹' S = ⋃ k : ℤ, ((F ((k : ℝ) / (2 : ℝ) ^ n) ⁻¹' S) ×ˢ
        ((fun s : ℝ ↦ Int.floor ((2 : ℝ) ^ n * s)) ⁻¹' {k})) := by
      ext ⟨x, s⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
        approx]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨k, hk1, hk2⟩ ↦ by rwa [hk2]⟩
    have hpre_k (k : ℤ) : (fun s : ℝ ↦ Int.floor ((2 : ℝ) ^ n * s)) ⁻¹' {k} =
        Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n) := by
      ext s; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico,
        div_le_iff₀ h2, lt_div_iff₀ h2, mul_comm s]
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hF_meas _ hS).prod (by rw [hpre_k k]; exact measurableSet_Ico)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ⟨x, s⟩ ↦ ?_)
  have htend_arg :
      Tendsto (fun n : ℕ ↦ (Int.floor ((2 : ℝ) ^ n * s) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 s) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hpow) tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
    · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [le_div_iff₀ h2, sub_mul, inv_mul_cancel₀ h2.ne']
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * s)]
    · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      exact (div_le_iff₀ h2).mpr (by linarith [Int.floor_le ((2 : ℝ) ^ n * s)])
  exact (hF_cont x).continuousAt.tendsto.comp htend_arg

private lemma feller_resolvent_eq_laplace_eval {E : Type*} [TopologicalSpace E]
    (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α) (f : C₀(E, ℝ)) (x : E) :
    T.resolvent α f x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * T.apply t.toNNReal f x := by
  rw [T.resolvent_eq_laplace hα, TauCeti.Semigroups.ContractionSemigroup.resolvent_apply]
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(α * t)) • T.toSemigroup.realOperator t f)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul ‖f‖).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
        (T.toSemigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply
          f)).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm ‖f‖, neg_mul]
    have hle : ‖T.toSemigroup.realOperator t f‖ ≤ ‖f‖ := (T.toSemigroup.realOperator t).le_opNorm f
      |>.trans ((mul_le_mul_of_nonneg_right (T.toSemigroup.contracting_real t)
        (norm_nonneg _)).trans_eq (one_mul _))
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℝ) x,
    ← (ZeroAtInftyContinuousMap.evalCLM ℝ x).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [ZeroAtInftyContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    neg_mul]
  congr 2; rw [T.apply_eq]
  exact (T.toSemigroup.toStronglyContinuousSemigroup.realOperator_def t).symm ▸ rfl

private lemma feller_pair_props {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} [IsFiniteMeasureOnCompacts m]
    (T : FellerSemigroup E) {K : Set E} (hK : IsCompact K) (f g : C_c(E, ℝ))
    (hfK : tsupport (f : E → ℝ) ⊆ K) :
    let mK : Measure E := m.restrict K
    (∀ φ : E → ℝ, ∫ x, f x * φ x ∂m = ∫ x, f x * φ x ∂mK) ∧
    Continuous (fun s : ℝ ↦ ∫ x, f x * T.apply s.toNNReal (g : C₀(E, ℝ)) x ∂mK) ∧
    (∀ s : ℝ, |∫ x, f x * T.apply s.toNNReal (g : C₀(E, ℝ)) x ∂mK| ≤
      ‖(g : C₀(E, ℝ))‖ * ∫ x, |f x| ∂mK) ∧
    (∀ {α : ℝ}, 0 < α →
      IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s) *
        ∫ x, f x * T.apply s.toNNReal (g : C₀(E, ℝ)) x ∂mK) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-α * s) *
        (∫ x, f x * T.apply s.toNNReal (g : C₀(E, ℝ)) x ∂mK) =
        ∫ x, f x * T.resolvent α (g : C₀(E, ℝ)) x ∂m) := by
  intro mK
  have : IsFiniteMeasure mK := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let g0 : C₀(E, ℝ) := (g : C₀(E, ℝ)); let P (s : ℝ) (x : E) : ℝ := T.apply s.toNNReal g0 x
  have hP_cont (x : E) : Continuous (fun s : ℝ ↦ P s x) :=
    ((ZeroAtInftyContinuousMap.evalCLM ℝ x).continuous.comp
      (T.toSemigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply g0)).congr
      fun s ↦ by
        simp only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply, P, T.apply_eq,
          TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]; rfl
  have hP_bdd (s : ℝ) (x : E) : |P s x| ≤ ‖g0‖ :=
    ((T.apply s.toNNReal g0).norm_coe_le_norm x).trans (T.norm_apply_le _ _)
  have hf_int : Integrable (f : E → ℝ) mK :=
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).restrict
  have hf_eq (φ : E → ℝ) : ∫ x, f x * φ x ∂m = ∫ x, f x * φ x ∂mK :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfK h)), zero_mul]).symm
  have hbound (s : ℝ) : Integrable (fun x ↦ f x * P s x) mK :=
    (hf_int.norm.const_mul ‖g0‖).mono' (f.continuous.aestronglyMeasurable.mul
      (T.apply s.toNNReal g0).continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm ‖g0‖]
      exact mul_le_mul_of_nonneg_left (hP_bdd s x) (abs_nonneg _))
  have hcont : Continuous (fun s : ℝ ↦ ∫ x, f x * P s x ∂mK) :=
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_of_dominated
      (Eventually.of_forall fun s ↦ (hbound s).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm ‖g0‖]
        exact mul_le_mul_of_nonneg_left (hP_bdd s x) (abs_nonneg _))
      (hf_int.norm.const_mul ‖g0‖)
      (ae_of_all _ fun x ↦ (continuous_const.mul (hP_cont x)).continuousAt)
  have hbdd (s : ℝ) : |∫ x, f x * P s x ∂mK| ≤ ‖g0‖ * ∫ x, |f x| ∂mK := by
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hbound s).norm (hf_int.norm.const_mul _) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm |f x|]
    exact mul_le_mul_of_nonneg_right (hP_bdd s x) (abs_nonneg _)
  refine ⟨hf_eq, hcont, hbdd, fun {α} hα ↦ ?_⟩
  have hP_prod := measurable_uncurry_of_measurable_slice_continuous P
    (fun s ↦ (T.apply s.toNNReal g0).continuous.measurable) hP_cont
  have hjoint : Integrable (Function.uncurry fun x (s : ℝ) ↦ f x * (Real.exp (-α * s) * P s x))
      (mK.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine (hf_int.abs.mul_prod ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul
      ‖g0‖)).mono' (((f.continuous.measurable.comp measurable_fst).mul
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
          measurable_snd).mul hP_prod)).aestronglyMeasurable) (ae_of_all _ fun ⟨x, s⟩ ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_comm ‖g0‖]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hP_bdd s x) (Real.exp_pos _).le) (abs_nonneg _)
  refine ⟨hjoint.integral_prod_right.congr (ae_of_all _ fun s ↦ by
      simp_rw [Function.uncurry_apply_pair, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)), ?_⟩
  have hL :
      ∫ s in Set.Ioi (0 : ℝ), (∫ x, f x * (Real.exp (-α * s) * P s x) ∂mK) =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-α * s) * (∫ x, f x * P s x ∂mK) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hR : ∫ x, (∫ s in Set.Ioi (0 : ℝ), f x * (Real.exp (-α * s) * P s x)) ∂mK =
      ∫ x, f x * T.resolvent α g0 x ∂m := by
    rw [hf_eq (fun x ↦ T.resolvent α g0 x)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [feller_resolvent_eq_laplace_eval T hα g0 x, ← integral_const_mul]
  rw [← hL, ← integral_integral_swap hjoint, hR]

/-- **Feller Semigroup Symmetry Transfer**: if `T.resolvent α` is `m`-symmetric on `C_c(E, ℝ)`
for all `α > 0`, then `T.apply t` is `m`-symmetric on `C_c(E, ℝ)` for all `t : ℝ≥0`. -/
theorem FellerSemigroup.symm_of_resolvent_symm {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} [IsFiniteMeasureOnCompacts m]
    (T : FellerSemigroup E)
    (hSymm : ∀ {α : ℝ} (_hα : 0 < α) (f g : C_c(E, ℝ)),
      ∫ x, f x * T.resolvent α (g : C₀(E, ℝ)) x ∂m =
        ∫ x, T.resolvent α (f : C₀(E, ℝ)) x * g x ∂m)
    (t : ℝ≥0) (f g : C_c(E, ℝ)) :
    ∫ x, f x * T.apply t (g : C₀(E, ℝ)) x ∂m = ∫ x, T.apply t (f : C₀(E, ℝ)) x * g x ∂m := by
  let K : Set E := tsupport (f : E → ℝ) ∪ tsupport (g : E → ℝ)
  let mK : Measure E := m.restrict K
  obtain ⟨hfg_eq, hfg_cont, hfg_bdd, hfg_lap⟩ := feller_pair_props (m := m) T
    (f.hasCompactSupport.union g.hasCompactSupport) f g Set.subset_union_left
  obtain ⟨hgf_eq, hgf_cont, hgf_bdd, hgf_lap⟩ := feller_pair_props (m := m) T
    (f.hasCompactSupport.union g.hasCompactSupport) g f Set.subset_union_right
  let diff (s : ℝ) : ℝ := (∫ x, f x * T.apply s.toNNReal (g : C₀(E, ℝ)) x ∂mK) -
    (∫ x, g x * T.apply s.toNNReal (f : C₀(E, ℝ)) x ∂mK)
  have hdiff_lap (n : ℕ) :
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((n + 1 : ℕ) : ℝ) * s) * diff s = 0 := by
    let α : ℝ := ((n + 1 : ℕ) : ℝ); have hα : 0 < α := by positivity
    obtain ⟨hi1, hl1⟩ := hfg_lap hα; obtain ⟨hi2, hl2⟩ := hgf_lap hα
    have hsub := integral_sub hi1 hi2; simp_rw [← mul_sub] at hsub
    rw [hsub, hl1, hl2, show ∫ x, g x * T.resolvent α (f : C₀(E, ℝ)) x ∂m =
        ∫ x, T.resolvent α (f : C₀(E, ℝ)) x * g x ∂m from
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _), hSymm hα f g, sub_self]
  have hzero := laplace_eq_zero_of_isRightContinuous (hfg_cont.sub hgf_cont).aestronglyMeasurable
    (fun s _ ↦ (abs_sub _ _).trans (add_le_add (hfg_bdd s) (hgf_bdd s)))
    (fun s _ ↦ (hfg_cont.sub hgf_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    hdiff_lap (t : ℝ) t.coe_nonneg
  dsimp [diff] at hzero; simp_rw [Real.toNNReal_coe] at hzero
  rw [hfg_eq _, show ∫ x, T.apply t (f : C₀(E, ℝ)) x * g x ∂m =
      ∫ x, g x * T.apply t (f : C₀(E, ℝ)) x ∂m from
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _), hgf_eq _]
  exact sub_eq_zero.mp hzero

private lemma resolvent_symm_of_ae_eq {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m)
    {R : ∀ {α : ℝ}, 0 < α → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)} {α : ℝ} (hα : 0 < α)
    (f g : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) (hg2 : MemLp (g : E → ℝ) 2 m)
    (hf_ae : (fun x : E ↦ R hα (f : C₀(E, ℝ)) x) =ᵐ[m]
      ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ))
    (hg_ae : (fun x : E ↦ R hα (g : C₀(E, ℝ)) x) =ᵐ[m]
      ((ℰ.resolvent hα (hg2.toLp (g : E → ℝ)) : ℰ.domain) : E → ℝ)) :
    ∫ x : E, f x * R hα (g : C₀(E, ℝ)) x ∂m = ∫ x : E, R hα (f : C₀(E, ℝ)) x * g x ∂m := by
  have hL : ∫ x : E, f x * R hα (g : C₀(E, ℝ)) x ∂m =
      ∫ x : E, (hf2.toLp (f : E → ℝ)) x *
        (ℰ.resolvent hα (hg2.toLp (g : E → ℝ)) : Lp ℝ 2 m) x ∂m :=
    integral_congr_ae (hf2.coeFn_toLp.mp (hg_ae.mono fun _ hgx hfx ↦ by
      dsimp only at hfx hgx ⊢; rw [hfx, hgx]))
  have hR : ∫ x : E, R hα (f : C₀(E, ℝ)) x * g x ∂m =
      ∫ x : E, (ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : Lp ℝ 2 m) x *
        (hg2.toLp (g : E → ℝ)) x ∂m :=
    integral_congr_ae (hf_ae.mp (hg2.coeFn_toLp.mono fun _ hgx hfx ↦ by
      dsimp only at hfx hgx ⊢; rw [hfx, hgx]))
  rw [hL, hR, SymmetricDirichletForm.integral_resolvent_mul_eq ℰ hα (hf2.toLp _) (hg2.toLp _)]

/-- **Sub-Markov Resolvent Measure Sub-Probability and `m`-Symmetry Transfer**:
given a symmetric Dirichlet form `ℰ` and positive sub-Markov `R α : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)`
agreeing `m`-a.e. with `ℰ.resolvent hα` on `C_c(E, ℝ) ∩ L²(m)`, each Riesz–Markov measure
`μ_α(x, ·)` satisfies `α * μ_α(x, univ) ≤ 1` and inherits `m`-symmetry. -/
theorem SymmetricDirichletForm.subMarkovResolventMeasure_isSubProbability
    {E : Type u} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} (ℰ : SymmetricDirichletForm m)
    (R : ∀ {α : ℝ}, 0 < α → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hPos : ∀ {α : ℝ} (hα : 0 < α) (f : C₀(E, ℝ)), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ R hα f y)
    (hSub : ∀ {α : ℝ} (hα : 0 < α) (f : C₀(E, ℝ)),
      (∀ y : E, 0 ≤ f y ∧ f y ≤ 1) → ∀ y : E, α * R hα f y ≤ 1)
    (hAgree : ∀ {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m),
      (fun x : E ↦ R hα (f : C₀(E, ℝ)) x) =ᵐ[m]
        ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ)) :
    (∀ {α : ℝ} (hα : 0 < α) (x : E),
      ENNReal.ofReal α * subMarkovResolventMeasure (R hα) (hPos hα) x Set.univ ≤ 1 ∧
      IsSubProbabilityMeasure (ENNReal.ofReal α • subMarkovResolventMeasure (R hα) (hPos hα) x) ∧
      (1 ≤ α → IsSubProbabilityMeasure (subMarkovResolventMeasure (R hα) (hPos hα) x))) ∧
    (∀ {α : ℝ} (hα : 0 < α) (f g : C_c(E, ℝ))
      (_hf2 : MemLp (f : E → ℝ) 2 m) (_hg2 : MemLp (g : E → ℝ) 2 m),
      (∫ x : E, f x * R hα (g : C₀(E, ℝ)) x ∂m =
        ∫ x : E, R hα (f : C₀(E, ℝ)) x * g x ∂m) ∧
      (∫ x : E, f x * (∫ y, g y ∂subMarkovResolventMeasure (R hα) (hPos hα) x) ∂m =
        ∫ x : E, (∫ y, f y ∂subMarkovResolventMeasure (R hα) (hPos hα) x) * g x ∂m)) := by
  refine ⟨fun {α} hα x ↦ ?_, fun {α} hα f g hf2 hg2 ↦ ?_⟩
  · have hmul := mul_subMarkovResolventMeasure_univ_le_one (R hα) (hPos hα) hα (hSub hα) x
    exact ⟨hmul, (isSubProbability_of_mul_le_one hmul).1,
      (isSubProbability_of_mul_le_one hmul).2⟩
  · have hsymm := resolvent_symm_of_ae_eq ℰ hα f g hf2 hg2 (hAgree hα f hf2) (hAgree hα g hg2)
    exact ⟨hsymm, by simpa only [integral_subMarkovResolventMeasure] using hsymm⟩

/-- **Feller Resolvent Measure Sub-Probability and Symmetry Transfer**: specializes
`subMarkovResolventMeasure_isSubProbability` to `fellerResolventMeasure T hα x` and transfers
`m`-symmetry from `ℰ.resolvent` to `fellerResolventMeasure` and `T.apply t`. -/
theorem SymmetricDirichletForm.fellerResolventMeasure_isSubProbability
    {E : Type u} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [IsFiniteMeasureOnCompacts m]
    (ℰ : SymmetricDirichletForm m) (T : FellerSemigroup E)
    (hAgree : ∀ {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m),
      (fun x : E ↦ T.resolvent α (f : C₀(E, ℝ)) x) =ᵐ[m]
        ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ)) :
    (∀ {α : ℝ} (hα : 0 < α) (x : E),
      ENNReal.ofReal α * fellerResolventMeasure T hα x Set.univ ≤ 1 ∧
      IsSubProbabilityMeasure (ENNReal.ofReal α • fellerResolventMeasure T hα x) ∧
      (1 ≤ α → IsSubProbabilityMeasure (fellerResolventMeasure T hα x))) ∧
    (∀ {α : ℝ} (hα : 0 < α) (f g : C_c(E, ℝ)),
      ∫ x : E, f x * (∫ y, g y ∂fellerResolventMeasure T hα x) ∂m =
        ∫ x : E, (∫ y, f y ∂fellerResolventMeasure T hα x) * g x ∂m) ∧
    (∀ (t : ℝ≥0) (f g : C_c(E, ℝ)),
      ∫ x : E, f x * T.apply t (g : C₀(E, ℝ)) x ∂m =
        ∫ x : E, T.apply t (f : C₀(E, ℝ)) x * g x ∂m) := by
  have hResSymm : ∀ {α : ℝ} (_hα : 0 < α) (f g : C_c(E, ℝ)),
      ∫ x : E, f x * T.resolvent _ (g : C₀(E, ℝ)) x ∂m =
        ∫ x : E, T.resolvent _ (f : C₀(E, ℝ)) x * g x ∂m := fun {α} hα f g ↦
    resolvent_symm_of_ae_eq ℰ (R := fun {α} _ ↦ T.resolvent α) hα f g
      (memLp_two_of_compactlySupported f) (memLp_two_of_compactlySupported g)
      (hAgree hα f _) (hAgree hα g _)
  refine ⟨fun {α} hα x ↦ ?_, fun {α} hα f g ↦ ?_, fun t f g ↦ ?_⟩
  · have hmul := mul_fellerResolventMeasure_univ_le_one T hα x
    exact ⟨hmul, (isSubProbability_of_mul_le_one hmul).1,
      (isSubProbability_of_mul_le_one hmul).2⟩
  · simpa only [integral_fellerResolventMeasure] using hResSymm hα f g
  · exact FellerSemigroup.symm_of_resolvent_symm T hResSymm t f g

end SubMarkovAndFellerSymmetry

end EquilibriumAndSubMarkovResolvent

/-! ### 3. Associated Hunt process uniqueness and `L²(m)` resolvent equivalence -/

section AssociatedHuntUniqueness

namespace AssociatedHuntProcess

private lemma lp_norm_sq_eq_integral {E : Type*} [MeasurableSpace E] {m : Measure E}
    (u : Lp ℝ 2 m) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all m fun x ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- Laplace-transform resolvent `(L_α f)(x) = ∫_0^∞ e^{-α t} (P_t f)(x) dt` associated with an
`AssociatedHuntProcess`. -/
noncomputable def laplaceResolvent {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {mΔ : MeasurableSpace (OnePoint E)}
    {Ω : Type v} {mΩ : MeasurableSpace Ω} (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    (α : ℝ) (f : C_c(E, ℝ)) (x : E) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
    H.semigroupOp t.toNNReal f (OnePoint.some x)

/-- Definitional unfolding of
`PaperLib.ProbabilityTheory.AssociatedHuntProcess.laplaceResolvent`. -/
theorem laplaceResolvent_def {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {mΔ : MeasurableSpace (OnePoint E)}
    {Ω : Type v} {mΩ : MeasurableSpace Ω} (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    (α : ℝ) (f : C_c(E, ℝ)) (x : E) :
    laplaceResolvent H α f x = ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-α * t) * H.semigroupOp t.toNNReal f (OnePoint.some x) := by rfl

/-- Identification of `laplaceResolvent H α f` with `ℰ.resolvent hα f` `m`-almost everywhere. -/
theorem laplaceResolvent_ae_eq_dirichletResolvent {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] {m : Measure E} {ℰ : SymmetricDirichletForm m}
    {mΔ : MeasurableSpace (OnePoint E)} {Ω : Type v} {mΩ : MeasurableSpace Ω}
    (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) {α : ℝ} (hα : 0 < α)
    (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) :
    laplaceResolvent H α f =ᵐ[m]
      ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ) := by
  filter_upwards [H.resolvent_ae_eq hα f hf2] with x hx
  simpa only [laplaceResolvent_def,
    ProbabilityTheory.AssociatedHuntProcess.semigroupOp_apply] using hx

private lemma laplaceResolvent_eq_integral_extend {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] {m : Measure E} {ℰ : SymmetricDirichletForm m}
    {mΔ : MeasurableSpace (OnePoint E)} {Ω : Type v} {mΩ : MeasurableSpace Ω}
    (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) (α : ℝ) (φ : C_c(E, ℝ)) (x : E) :
    laplaceResolvent H α φ x = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
      ∫ y : OnePoint E, extendCompactSupport φ y ∂H.transition t.toNNReal (OnePoint.some x) := by
  rw [laplaceResolvent_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (Real.exp (-α * t) * ·) ?_
  rw [H.semigroupOp_apply]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (extendCompactSupport_eq_option_elim φ y).symm)

/-- Continuity of `α ↦ laplaceResolvent H α f x` on `(0, ∞)` for `f : C_c(E, ℝ)` and `x : E`. -/
theorem continuousAt_laplaceResolvent {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {mΔ : MeasurableSpace (OnePoint E)}
    {Ω : Type v} {mΩ : MeasurableSpace Ω} (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (f : C_c(E, ℝ)) (x : E) :
    ContinuousAt (fun α : ℝ ↦ laplaceResolvent H α f x) α₀ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_extendCompactSupport f
  have hball : Metric.ball α₀ (α₀ / 2) ∈ 𝓝 α₀ := Metric.ball_mem_nhds α₀ (half_pos hα₀)
  refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (bound := fun t : ℝ ↦ C * Real.exp (-(α₀ / 2) * t))
    (eventually_of_mem hball fun _ _ ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((H.measurable_semigroupOp f (OnePoint.some x)).comp
          measurable_real_toNNReal)).aestronglyMeasurable)
    (eventually_of_mem hball fun α hα ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hα_ge : α₀ / 2 ≤ α :=
        by linarith [(abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hα)).1]
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
      exact (mul_le_mul_of_nonneg_left (H.abs_semigroupOp_le f hC t.toNNReal _)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) hC0))
    ((integrableOn_exp_mul_Ioi (by linarith : -(α₀ / 2) < 0) 0).const_mul C)
    (ae_of_all _ fun _ ↦
      ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
        continuous_const).continuousAt)

/-- Almost-everywhere nonnegativity of `laplaceResolvent H α f` for nonnegative `f : C_c(E, ℝ)`. -/
theorem laplaceResolvent_ae_nonneg_of_nonneg {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {mΔ : MeasurableSpace (OnePoint E)}
    {Ω : Type v} {mΩ : MeasurableSpace Ω} (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m)
    (hf : ∀ x : E, 0 ≤ f x) :
    (0 : E → ℝ) ≤ᵐ[m] laplaceResolvent H α f :=
  (resolvent_ae_nonneg_of_nonneg H hα f hf2 hf).mono fun x hx ↦
    hx.trans_eq (laplaceResolvent_eq_integral_extend H α f x).symm

/-- **`m`-symmetry and `L²(m)`-contraction of the Hunt Laplace resolvent**:
`∫ L_α f · g = ∫ f · L_α g`, `Integrable (fun x ↦ (α * L_α f x) ^ 2) m`, and
`∫ x, (α * laplaceResolvent H α f x) ^ 2 ∂m ≤ ∫ x, (f x) ^ 2 ∂m`. -/
theorem resolvent_symm_lp {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {mΔ : MeasurableSpace (OnePoint E)}
    {Ω : Type v} {mΩ : MeasurableSpace Ω} (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    {α : ℝ} (hα : 0 < α) (f g : C_c(E, ℝ))
    (hf2 : MemLp (f : E → ℝ) 2 m) (hg2 : MemLp (g : E → ℝ) 2 m) :
    (∫ x : E, laplaceResolvent H α f x * g x ∂m =
        ∫ x : E, f x * laplaceResolvent H α g x ∂m) ∧
      Integrable (fun x : E ↦ (α * laplaceResolvent H α f x) ^ 2) m ∧
      (∫ x : E, (α * laplaceResolvent H α f x) ^ 2 ∂m ≤ ∫ x : E, (f x) ^ 2 ∂m) := by
  have hsymm :
      ∫ x : E, laplaceResolvent H α f x * g x ∂m =
        ∫ x : E, f x * laplaceResolvent H α g x ∂m := by
    simp_rw [laplaceResolvent_eq_integral_extend H]
    exact (integral_resolvent_symm H hα f g hf2 hg2).symm
  let rLp : Lp ℝ 2 m := (ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain)
  have hae_r : (fun x : E ↦ α * laplaceResolvent H α f x) =ᵐ[m]
      ((α • rLp : Lp ℝ 2 m) : E → ℝ) :=
    (laplaceResolvent_ae_eq_dirichletResolvent H hα f hf2).mp
      ((Lp.coeFn_smul α rLp).mono fun _ hsm hx ↦ by dsimp only; rw [hsm, Pi.smul_apply, smul_eq_mul,
        hx])
  have hmem := (Lp.memLp (α • rLp)).ae_eq hae_r.symm
  have hL_eq : ∫ x : E, (α * laplaceResolvent H α f x) ^ 2 ∂m = ‖α • rLp‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    exact integral_congr_ae (hae_r.mono fun _ hx ↦ by dsimp only at *; rw [hx])
  have hR_eq : ∫ x : E, (f x) ^ 2 ∂m = ‖hf2.toLp (f : E → ℝ)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    exact integral_congr_ae (hf2.coeFn_toLp.mono fun _ hx ↦ by dsimp only at *; rw [hx])
  have hnorm_le : ‖α • rLp‖ ≤ ‖hf2.toLp (f : E → ℝ)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]; exact ℰ.norm_resolvent_le hα _
  exact ⟨hsymm, (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem, by
    rw [hL_eq, hR_eq]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_le⟩

/-- **Laplace-transform uniqueness for two associated Hunt processes** (explicit `MemLp`):
for `f : C_c(E, ℝ)` in `L²(m)`, `m`-a.e. `x`, and all `α > 0`,
`laplaceResolvent H₁ α f x = laplaceResolvent H₂ α f x`. -/
theorem laplaceResolvent_ae_unique {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m}
    {mΔ₁ : MeasurableSpace (OnePoint E)} {Ω₁ : Type v} {mΩ₁ : MeasurableSpace Ω₁}
    {mΔ₂ : MeasurableSpace (OnePoint E)} {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    (H₁ : AssociatedHuntProcess (mΔ := mΔ₁) ℰ mΩ₁)
    (H₂ : AssociatedHuntProcess (mΔ := mΔ₂) ℰ mΩ₂)
    (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) :
    ∀ᵐ x ∂m, ∀ α : ℝ, 0 < α → laplaceResolvent H₁ α f x = laplaceResolvent H₂ α f x := by
  have hq (q : {q : ℚ // 0 < q}) :
      laplaceResolvent H₁ (q.1 : ℝ) f =ᵐ[m] laplaceResolvent H₂ (q.1 : ℝ) f :=
    (laplaceResolvent_ae_eq_dirichletResolvent H₁ (Rat.cast_pos.mpr q.2) f hf2).trans
      (laplaceResolvent_ae_eq_dirichletResolvent H₂ (Rat.cast_pos.mpr q.2) f hf2).symm
  filter_upwards [ae_all_iff.mpr hq] with x hx α hα
  choose q hq_lo hq_hi using fun n : ℕ ↦
    exists_rat_btwn (max_lt (sub_lt_self α (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      (half_lt_self hα))
  have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 α) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds (fun n ↦ (le_max_left _ _).trans (hq_lo n).le) (fun n ↦ (hq_hi n).le)
  have h1 := (continuousAt_laplaceResolvent H₁ hα f x).tendsto.comp hq_tend
  have h2 := (continuousAt_laplaceResolvent H₂ hα f x).tendsto.comp hq_tend
  dsimp only [Function.comp_def] at h1 h2
  rw [show (fun n : ℕ ↦ laplaceResolvent H₁ (q n : ℝ) f x) =
      fun n : ℕ ↦ laplaceResolvent H₂ (q n : ℝ) f x from funext fun n ↦ hx ⟨q n,
    Rat.cast_pos.mp (lt_of_lt_of_le (half_pos hα) ((le_max_right _ _).trans (hq_lo n).le))⟩] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Laplace-Transform Uniqueness for Associated Hunt Processes**: any two Hunt processes
`H₁, H₂` associated with `ℰ` have identical Laplace transforms for `m`-a.e. `x` and all `α > 0`,
for every `f : C_c(E, ℝ)`. -/
theorem semigroupOp_ae_unique_of_resolvent {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} [IsFiniteMeasureOnCompacts m]
    {ℰ : SymmetricDirichletForm m}
    {mΔ₁ : MeasurableSpace (OnePoint E)} {Ω₁ : Type v} {mΩ₁ : MeasurableSpace Ω₁}
    {mΔ₂ : MeasurableSpace (OnePoint E)} {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    (H₁ : AssociatedHuntProcess (mΔ := mΔ₁) ℰ mΩ₁)
    (H₂ : AssociatedHuntProcess (mΔ := mΔ₂) ℰ mΩ₂)
    (f : C_c(E, ℝ)) :
    ∀ᵐ x ∂m, ∀ α : ℝ, 0 < α →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
          H₁.semigroupOp t.toNNReal f (OnePoint.some x) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
          H₂.semigroupOp t.toNNReal f (OnePoint.some x) := by
  simpa only [laplaceResolvent_def] using
    laplaceResolvent_ae_unique H₁ H₂ f (memLp_two_of_compactlySupported f)

/-- **Semigroup Transition Uniqueness for Associated Hunt Processes**: upgrading Laplace
uniqueness via Bernstein–Weierstrass approximation on `[0, 1]`, for every `f : C_c(E, ℝ)`,
`H₁.semigroupOp t f (OnePoint.some x) = H₂.semigroupOp t f (OnePoint.some x)` for `m`-a.e. `x`
and all `t : ℝ≥0`. -/
theorem semigroupOp_ae_unique {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {m : Measure E} [IsFiniteMeasureOnCompacts m]
    {ℰ : SymmetricDirichletForm m}
    {mΔ₁ : MeasurableSpace (OnePoint E)} {Ω₁ : Type v} {mΩ₁ : MeasurableSpace Ω₁}
    {mΔ₂ : MeasurableSpace (OnePoint E)} {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    (H₁ : AssociatedHuntProcess (mΔ := mΔ₁) ℰ mΩ₁)
    (H₂ : AssociatedHuntProcess (mΔ := mΔ₂) ℰ mΩ₂)
    (f : C_c(E, ℝ)) :
    ∀ᵐ x ∂m, ∀ t : ℝ≥0,
      H₁.semigroupOp t f (OnePoint.some x) = H₂.semigroupOp t f (OnePoint.some x) := by
  obtain ⟨C, _, hC⟩ := exists_bound_extendCompactSupport f
  filter_upwards [semigroupOp_ae_unique_of_resolvent H₁ H₂ f] with x hx t
  let g (s : ℝ) : ℝ :=
    H₁.semigroupOp s.toNNReal f (OnePoint.some x) - H₂.semigroupOp s.toNNReal f (OnePoint.some x)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (((H₁.measurable_semigroupOp f (OnePoint.some x)).comp measurable_real_toNNReal).sub
      ((H₂.measurable_semigroupOp f (OnePoint.some x)).comp
        measurable_real_toNNReal)).aestronglyMeasurable
  have hg_bdd (s : ℝ) (_ : 0 ≤ s) : |g s| ≤ 2 * C := (abs_sub _ _).trans (by
    linarith [H₁.abs_semigroupOp_le f hC s.toNNReal (OnePoint.some x),
      H₂.abs_semigroupOp_le f hC s.toNNReal (OnePoint.some x)])
  have hg_rc (s₀ : ℝ) (hs₀ : 0 ≤ s₀) : Tendsto g (𝓝[Set.Ioi s₀] s₀) (𝓝 (g s₀)) := by
    have hmaps : MapsTo Real.toNNReal (Set.Ioi s₀) (Set.Ioi s₀.toNNReal) := fun s hs ↦
      Real.lt_toNNReal_iff_coe_lt.mpr (by rw [Real.coe_toNNReal s₀ hs₀]; exact hs)
    exact ((H₁.isRightContinuous_semigroupOp f (OnePoint.some x) s₀.toNNReal).comp
        continuous_real_toNNReal.continuousAt.continuousWithinAt hmaps).sub
      ((H₂.isRightContinuous_semigroupOp f (OnePoint.some x) s₀.toNNReal).comp
        continuous_real_toNNReal.continuousAt.continuousWithinAt hmaps)
  have hg_lap (n : ℕ) :
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((n + 1 : ℕ) : ℝ) * s) * g s = 0 := by
    let α : ℝ := ((n + 1 : ℕ) : ℝ); have hα : 0 < α := by positivity
    have hsub := integral_sub (H₁.integrableOn_exp_mul_semigroupOp hα f (OnePoint.some x))
      (H₂.integrableOn_exp_mul_semigroupOp hα f (OnePoint.some x))
    simp_rw [← mul_sub] at hsub; rw [hsub, hx α hα, sub_self]
  have hzero :=
    laplace_eq_zero_of_isRightContinuous hg_meas hg_bdd hg_rc hg_lap (t : ℝ) t.coe_nonneg
  dsimp [g] at hzero; rw [Real.toNNReal_coe] at hzero; exact sub_eq_zero.mp hzero

/-- **Regular Quasi-Continuous Resolvent Representative and Nest for Associated Hunt Processes**:
for regular `ℰ`, gives a quasi-continuous modification `u_tilde` of `ℰ.resolvent hα f` and a nest
`F` such that `laplaceResolvent H₁ α f =ᵐ[m] u_tilde`, `laplaceResolvent H₂ α f =ᵐ[m] u_tilde`,
and `u_tilde` is continuous on every `F k`. -/
theorem semigroupOp_ae_unique_quasiContinuous_of_regular {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {m : Measure E} [IsFiniteMeasureOnCompacts m]
    {ℰ : SymmetricDirichletForm m} (hReg : ℰ.IsRegular)
    {mΔ₁ : MeasurableSpace (OnePoint E)} {Ω₁ : Type v} {mΩ₁ : MeasurableSpace Ω₁}
    {mΔ₂ : MeasurableSpace (OnePoint E)} {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    (H₁ : AssociatedHuntProcess (mΔ := mΔ₁) ℰ mΩ₁)
    (H₂ : AssociatedHuntProcess (mΔ := mΔ₂) ℰ mΩ₂)
    {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) :
    ∃ (u_tilde : E → ℝ) (F : ℕ → Set E),
      ℰ.IsQuasiContinuous u_tilde ∧ SymmetricDirichletForm.IsNest ℰ F ∧
      (∀ k : ℕ, ContinuousOn u_tilde (F k)) ∧
      laplaceResolvent H₁ α f =ᵐ[m] u_tilde ∧ laplaceResolvent H₂ α f =ᵐ[m] u_tilde ∧
      (∀ᵐ x ∂m, ∀ t : ℝ≥0,
        H₁.semigroupOp t f (OnePoint.some x) = H₂.semigroupOp t f (OnePoint.some x)) := by
  have hf2 := memLp_two_of_compactlySupported (m := m) f
  obtain ⟨u_tilde, hu_qc, hu_ae⟩ :=
    ℰ.exists_quasiContinuous_modification hReg (ℰ.resolvent hα (hf2.toLp (f : E → ℝ)))
  obtain ⟨F, hFc, hFm, _, hFtend, hFcont⟩ :=
    SymmetricDirichletForm.exists_nest_of_isQuasiContinuous ℰ (fun _ : ℕ ↦ u_tilde)
      (fun _ ↦ hu_qc)
  exact ⟨u_tilde, F, hu_qc, ⟨hFc, hFm, hFtend⟩, fun k ↦ hFcont 0 k,
    (laplaceResolvent_ae_eq_dirichletResolvent H₁ hα f hf2).trans hu_ae.symm,
    (laplaceResolvent_ae_eq_dirichletResolvent H₂ hα f hf2).trans hu_ae.symm,
    semigroupOp_ae_unique H₁ H₂ f⟩

end AssociatedHuntProcess

end AssociatedHuntUniqueness

/-! ### 4. Non-degenerate standard-axiom witness on `(Fin 2, Measure.count)` -/

section Witness

open AssociatedHuntProcess SymmetricDirichletForm

private lemma memLp_fin2_count_witness (f : Fin 2 → ℝ) :
    MemLp f 2 (Measure.count : Measure (Fin 2)) :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite

private lemma twoPointKill_innerOne_self (u : twoPointKillDirichletForm.domain) :
    twoPointKillDirichletForm.innerOne u u =
      2 * ∫ x : Fin 2, ((u : Fin 2 → ℝ) x) ^ 2 ∂Measure.count := by
  rw [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, twoPointKillDirichletForm_form,
    ← two_mul, L2.inner_def]
  exact congrArg (2 * ·) <| integral_congr_ae (ae_of_all _ fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

private def tpDom (f : Lp ℝ 2 (Measure.count : Measure (Fin 2))) :
    twoPointKillDirichletForm.domain := ⟨f, twoPointKillDirichletForm_domain ▸ Submodule.mem_top⟩

private lemma fin2_integral_const_eq {g : Fin 2 → ℝ} (c : ℝ)
    (hg : g =ᵐ[Measure.count] fun _ ↦ c) : ∫ x : Fin 2, g x ∂Measure.count = 2 * c := by
  rw [integral_congr_ae hg, integral_const, smul_eq_mul, Measure.real_def, Measure.count_univ]
  norm_num

private lemma twoPointKill_resolvent_eq {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 (Measure.count : Measure (Fin 2))) :
    ((twoPointKillDirichletForm.resolvent hα f : twoPointKillDirichletForm.domain) :
        Lp ℝ 2 Measure.count) = (1 + α)⁻¹ • f := by
  let r := twoPointKillDirichletForm.resolvent hα f; let w := tpDom ((1 + α)⁻¹ • f); let v := r - w
  have hvar := twoPointKillDirichletForm.resolvent_inner_eq hα f v
  have hr_eq : (twoPointKillDirichletForm.resolvent hα f : Lp ℝ 2 Measure.count) = r.1 := rfl
  have hv_eq : (v.1 : Lp ℝ 2 Measure.count) = r.1 - w.1 := rfl
  have h1a : 0 < 1 + α := by positivity
  have hw_eq : (1 + α) * ⟪(w.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
      ⟪f, (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ := by
    change (1 + α) * ⟪(1 + α)⁻¹ • f, (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
      ⟪f, (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ
    rw [inner_smul_left, conj_trivial, ← mul_assoc, mul_inv_cancel₀ h1a.ne', one_mul]
  have hzero : (1 + α) * ‖(v.1 : Lp ℝ 2 Measure.count)‖ ^ 2 = 0 := by
    rw [hr_eq, twoPointKillDirichletForm_form r v, hv_eq] at hvar; rw [hv_eq] at hw_eq
    rw [← real_inner_self_eq_norm_sq, hv_eq, inner_sub_left, mul_sub]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hzero).resolve_left h1a.ne')))

private lemma twoPointKill_openCap_singleton_zero :
    let _ : TopologicalSpace (Fin 2) := ⊥; let _ : MeasurableSpace (Fin 2) := ⊤
    twoPointKillDirichletForm.openCap ({0} : Set (Fin 2)) = 2 := by
  let _ : TopologicalSpace (Fin 2) := ⊥; let _ : MeasurableSpace (Fin 2) := ⊤
  let e₀Fun : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hmem₀ := memLp_fin2_count_witness e₀Fun; let u₀ := tpDom (hmem₀.toLp e₀Fun)
  have hin₀ : twoPointKillDirichletForm.innerOne u₀ u₀ = 2 := by
    rw [twoPointKill_innerOne_self u₀, integral_congr_ae (hmem₀.coeFn_toLp.mono fun x hx ↦ by
        change ((hmem₀.toLp e₀Fun : Fin 2 → ℝ) x) ^ 2 = (e₀Fun x) ^ 2; rw [hx]),
      integral_fintype Integrable.of_finite]; simp [e₀Fun]
  have hup₀ : twoPointKillDirichletForm.openCap ({0} : Set (Fin 2)) ≤ 2 := by
    have h := twoPointKillDirichletForm.openCap_le_of_ae (U := {0}) (u := u₀) (by
      filter_upwards [hmem₀.coeFn_toLp] with x hx hmem
      change 1 ≤ ((hmem₀.toLp e₀Fun) : Fin 2 → ℝ) x
      rw [hx, Set.mem_singleton_iff.mp hmem]; simp [e₀Fun])
    rwa [hin₀, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h
  have hlow₀ : 2 ≤ twoPointKillDirichletForm.openCap ({0} : Set (Fin 2)) := by
    rw [ProbabilityTheory.SymmetricDirichletForm.openCap_apply]; refine le_iInf₂ fun w hw_ae ↦ ?_
    have h0_le : 1 ≤ (w : Fin 2 → ℝ) 0 := by
      by_contra hnot
      have h0 : Measure.count ({0} : Set (Fin 2)) = 0 := measure_mono_null
        (t := {y : Fin 2 | ¬ (y ∈ ({0} : Set (Fin 2)) → 1 ≤ (w : Fin 2 → ℝ) y)})
        (fun y hy h ↦ hnot (Set.mem_singleton_iff.mp hy ▸ h hy)) (ae_iff.mp hw_ae)
      simp at h0
    have hnorm_sq : 1 ≤ ∫ x : Fin 2, ((w : Fin 2 → ℝ) x) ^ 2 ∂Measure.count := by
      rw [integral_fintype Integrable.of_finite]; simp only [Fin.sum_univ_two,
        Measure.count_singleton, Measure.real_def, ENNReal.toReal_one, one_smul]
      nlinarith [sq_nonneg ((w : Fin 2 → ℝ) 1)]
    exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal
      (by rw [twoPointKill_innerOne_self w]; linarith)
  exact le_antisymm hup₀ hlow₀

/-- **Non-degenerate Fukushima–Hunt witness on `(Fin 2, Measure.count)`**: verifies regularity of
`twoPointKillDirichletForm`, `cap {0} = 2`, the countable nest theorem, equilibrium-resolvent
bounds, `m`-symmetry, strict `L²`-contraction (`1 / 2 < 2`), and Laplace uniqueness under
standard Lean axioms only. -/
private theorem witness_dirichletFukushimaHunt :
    let _ : TopologicalSpace (Fin 2) := ⊥; let _ : MeasurableSpace (Fin 2) := ⊤
    ∃ (ℰ : SymmetricDirichletForm (Measure.count : Measure (Fin 2)))
      (mΔ : MeasurableSpace (OnePoint (Fin 2))) (Ω : Type) (mΩ : MeasurableSpace Ω)
      (H : @AssociatedHuntProcess (Fin 2) _ _ Measure.count ℰ mΔ Ω mΩ)
      (u : ℕ → ℰ.domain) (u_tilde : ℕ → Fin 2 → ℝ) (F : ℕ → Set (Fin 2))
      (h0 : ℰ.openCap ({0} : Set (Fin 2)) < ⊤) (f2 : Lp ℝ 2 Measure.count),
      ℰ.IsRegular ∧ 0 < ℰ.cap ({0} : Set (Fin 2)) ∧ ℰ.cap ({0} : Set (Fin 2)) = 2 ∧
      IsNest ℰ F ∧ (∀ k : ℕ, ℰ.cap (F k)ᶜ < (1 / 2 : ℝ≥0∞) ^ k) ∧
      (∀ n k : ℕ, ContinuousOn (u_tilde n) (F k)) ∧
      (∀ n : ℕ, u_tilde n =ᵐ[Measure.count] ((u n : ℰ.domain) : Fin 2 → ℝ)) ∧
      ℰ.innerOne (ℰ.equilibriumPotential h0) (ℰ.equilibriumPotential h0) ≤
        ℰ.innerOne (ℰ.equilibriumPotential h0) (ℰ.resolvent zero_lt_one f2) ∧
      ℰ.cap ({0} : Set (Fin 2)) ≤
        ENNReal.ofReal (ℰ.innerOne (ℰ.resolvent zero_lt_one f2) (ℰ.resolvent zero_lt_one f2)) ∧
      (0 < H.transition 1 (OnePoint.some (0 : Fin 2)) {OnePoint.infty}) ∧
      (let f₀ : C_c(Fin 2, ℝ) :=
        ⟨ContinuousMap.const (Fin 2) 1, HasCompactSupport.of_compactSpace _⟩
       (∫ x : Fin 2, laplaceResolvent H 1 f₀ x * f₀ x ∂Measure.count =
         ∫ x : Fin 2, f₀ x * laplaceResolvent H 1 f₀ x ∂Measure.count) ∧
       (∫ x : Fin 2, laplaceResolvent H 1 f₀ x * f₀ x ∂Measure.count = 1) ∧
       (∫ x : Fin 2, (1 * laplaceResolvent H 1 f₀ x) ^ 2 ∂Measure.count = 1 / 2) ∧
       (∫ x : Fin 2, (1 * laplaceResolvent H 1 f₀ x) ^ 2 ∂Measure.count <
         ∫ x : Fin 2, (f₀ x) ^ 2 ∂Measure.count) ∧
       (∀ᵐ x ∂Measure.count, ∀ α : ℝ, 0 < α →
         ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
             H.semigroupOp t.toNNReal f₀ (OnePoint.some x) =
           laplaceResolvent H α f₀ x)) := by
  let _ : TopologicalSpace (Fin 2) := ⊥; let _ : MeasurableSpace (Fin 2) := ⊤
  have _ : DiscreteTopology (Fin 2) := ⟨rfl⟩; have _ : OpensMeasurableSpace (Fin 2) := ⟨le_top⟩
  have _ : IsFiniteMeasureOnCompacts (Measure.count : Measure (Fin 2)) :=
    ⟨fun _ _ ↦ measure_lt_top _ _⟩
  have _ : (Measure.count : Measure (Fin 2)).IsOpenPosMeasure := ⟨fun _ _ ⟨x, hx⟩ ↦
    ne_of_gt (lt_of_lt_of_le (by simp) (measure_mono (Set.singleton_subset_iff.mpr hx)))⟩
  have hReg : twoPointKillDirichletForm.IsRegular := by
    rw [ProbabilityTheory.SymmetricDirichletForm.isRegular_iff]
    refine ⟨fun u _ hε ↦ ⟨u, ⟨⟨(u : Fin 2 → ℝ), continuous_of_discreteTopology⟩,
        HasCompactSupport.of_compactSpace _⟩, EventuallyEq.rfl, by simpa using hε⟩,
      fun f _ hε ↦ ⟨tpDom ((memLp_fin2_count_witness (f : Fin 2 → ℝ)).toLp _), f,
        (memLp_fin2_count_witness _).coeFn_toLp, fun _ ↦ by simpa using hε⟩⟩
  have heq_open₀ := twoPointKill_openCap_singleton_zero
  have hfin₀ : twoPointKillDirichletForm.openCap ({0} : Set (Fin 2)) < ⊤ := heq_open₀ ▸ by norm_num
  let u : ℕ → twoPointKillDirichletForm.domain := fun n ↦ tpDom
    ((memLp_fin2_count_witness (fun x : Fin 2 ↦ if x = 0 then 1 / ((n : ℝ) + 1) else 0)).toLp _)
  obtain ⟨u_tilde, F, _, hu_ae, hF_nest, hF_lt, hF_cont, _⟩ :=
    exists_nest_ae_unique_of_regular twoPointKillDirichletForm hReg u
  let f2Fun : Fin 2 → ℝ := fun _ ↦ 2; have hmem2 := memLp_fin2_count_witness f2Fun
  have hadm_res : ∀ᵐ x : Fin 2 ∂Measure.count, x ∈ ({0} : Set (Fin 2)) →
      1 ≤ ((twoPointKillDirichletForm.resolvent zero_lt_one (hmem2.toLp f2Fun) :
        twoPointKillDirichletForm.domain) : Fin 2 → ℝ) x := by
    rw [twoPointKill_resolvent_eq zero_lt_one (hmem2.toLp f2Fun)]
    filter_upwards [Lp.coeFn_smul ((1 + (1 : ℝ))⁻¹) (hmem2.toLp f2Fun),
      hmem2.coeFn_toLp] with x hsm hfx _
    rw [hsm, Pi.smul_apply, smul_eq_mul, hfx]; dsimp [f2Fun]; norm_num
  obtain ⟨_, _, hvar_eq, hcap_res, _⟩ :=
    equilibriumPotential_resolvent_bound twoPointKillDirichletForm
    (isOpen_discrete _) Subset.rfl hfin₀ zero_lt_one hadm_res
  let f₀ : C_c(Fin 2, ℝ) := ⟨ContinuousMap.const (Fin 2) 1, HasCompactSupport.of_compactSpace _⟩
  have hf₀2 : MemLp (f₀ : Fin 2 → ℝ) 2 Measure.count := memLp_fin2_count_witness _
  have hres_ae : laplaceResolvent twoPointKillHuntProcess 1 f₀ =ᵐ[Measure.count]
      fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    refine (laplaceResolvent_ae_eq_dirichletResolvent twoPointKillHuntProcess
      zero_lt_one f₀ hf₀2).trans ?_
    rw [twoPointKill_resolvent_eq zero_lt_one (hf₀2.toLp (f₀ : Fin 2 → ℝ))]
    filter_upwards [Lp.coeFn_smul ((1 + (1 : ℝ))⁻¹) (hf₀2.toLp (f₀ : Fin 2 → ℝ)),
      hf₀2.coeFn_toLp] with x hsm hfx
    rw [hsm, Pi.smul_apply, smul_eq_mul, hfx, show f₀ x = 1 from rfl]; norm_num
  have hint_sq : ∫ x : Fin 2, (1 * laplaceResolvent twoPointKillHuntProcess 1 f₀ x) ^ 2
      ∂Measure.count = 1 / 2 := by
    rw [fin2_integral_const_eq (1 / 4) (hres_ae.mono fun _ hx ↦ by
      dsimp only; rw [one_mul, hx]; norm_num)]; norm_num
  have hint_f0_sq : ∫ x : Fin 2, (f₀ x) ^ 2 ∂Measure.count = 2 := by
    rw [fin2_integral_const_eq 1 (ae_of_all _ fun x ↦ by
      dsimp only; rw [show f₀ x = 1 from rfl]; norm_num)]; norm_num
  let _ : MeasurableSpace (OnePoint (Fin 2)) := borel (OnePoint (Fin 2))
  have _ : BorelSpace (OnePoint (Fin 2)) := ⟨rfl⟩
  have hcem :
      0 < twoPointKillHuntProcess.transition 1 (OnePoint.some (0 : Fin 2)) {OnePoint.infty} := by
    rw [twoPointKillHuntProcess_transition_some, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' _ OnePoint.isClosed_infty.measurableSet,
      Measure.dirac_apply' _ OnePoint.isClosed_infty.measurableSet,
      Set.indicator_of_notMem (OnePoint.coe_ne_infty _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_zero, zero_add, mul_one,
      ENNReal.ofReal_pos]; simp
  exact ⟨twoPointKillDirichletForm, borel (OnePoint (Fin 2)), (OnePoint (Fin 2) × ℝ),
    inferInstance, twoPointKillHuntProcess, u, u_tilde, F, hfin₀, hmem2.toLp f2Fun, hReg,
    cap_singleton_pos_of_isOpen twoPointKillDirichletForm (isOpen_discrete _),
    by rw [twoPointKillDirichletForm.cap_eq_openCap (isOpen_discrete _), heq_open₀],
    hF_nest, hF_lt, hF_cont, hu_ae, hvar_eq, hcap_res, hcem,
    (resolvent_symm_lp twoPointKillHuntProcess zero_lt_one f₀ f₀ hf₀2 hf₀2).1,
    by rw [fin2_integral_const_eq (1 / 2) (hres_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, show f₀ x = 1 from rfl, mul_one])]; norm_num,
    hint_sq, by rw [hint_sq, hint_f0_sq]; norm_num,
    semigroupOp_ae_unique_of_resolvent twoPointKillHuntProcess twoPointKillHuntProcess f₀⟩

end Witness

end PaperLib.ProbabilityTheory
