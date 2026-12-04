/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RemotelyAlmostPeriodic.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Remotely Almost Periodic Sequences on `ℤ`

Foundational theory of slowly oscillating sequences (`SO(ℤ, E)`), Bohr almost periodic sequences
(`AP(ℤ, E)`), and remotely almost periodic sequences (`RAP(ℤ, E)`) on `ℤ → E` for
`[NormedAddCommGroup E]`, including common integer remote translation sets, closure under linear
operations, continuous linear maps, translations, reflection, and uniform limits, and the
restriction/piecewise-linear extension characterization
`u ∈ RAP(ℤ, E) ↔ ∃ f ∈ RAP(ℝ, E), ∀ n : ℤ, f n = u n`.

## Main definitions

* `PaperLib.Function.IsSeqSlowlyOscillating`: bounded sequences `x : ℤ → E` with
  `‖x (n + a) - x n‖ → 0` as `|n| → ∞` for every `a : ℤ`.
* `PaperLib.Function.seqAPTranslationSet`: the Bohr `ε`-almost period set of a sequence
  `x : ℤ → E`.
* `PaperLib.Function.IsSeqAlmostPeriodic`: bounded sequences `x : ℤ → E` whose Bohr `ε`-almost
  period set is relatively dense in `ℤ` for every `ε > 0`.
* `PaperLib.Function.seqRAPTranslationSet`: the remote `ε`-translation set
  `{τ : ℤ | limsup (fun n ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) < ε}`.
* `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`: bounded sequences `x : ℤ → E` whose remote
  `ε`-translation set is relatively dense in `ℤ` for every `ε > 0`.
* `PaperLib.Function.seqPiecewiseLinearInterp`: piecewise-linear interpolation of a sequence
  `u : ℤ → E` on `ℝ`.

## Main results

* `PaperLib.Filter.isBoundedUnder_norm_sub_int_of_bdd`,
  `PaperLib.Filter.limsup_norm_sub_int_le_of_forall`,
  `PaperLib.Filter.limsup_norm_sub_int_lt_iff_of_bdd`: guarded `limsup` API on `ℤ` along
  `Filter.atBot ⊔ Filter.atTop`.
* Embeddings: `PaperLib.Function.IsSeqAlmostPeriodic.isSeqRemotelyAlmostPeriodic` and
  `PaperLib.Function.IsSeqSlowlyOscillating.isSeqRemotelyAlmostPeriodic`.
* Common integer remote translation sets:
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.isRelativelyDenseInt_inter_seqRAPTranslationSet`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.prodMk`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.isRelativelyDenseInt_iInter_seqRAPTranslationSet`.
* Closure properties: `PaperLib.Function.isSeqRemotelyAlmostPeriodic_const`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.neg`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.add`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.sub`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.smul`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.continuousLinearMap_comp`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.comp_add_right`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.comp_neg`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.of_tendstoUniformly`.
* Continuous-to-discrete restriction and piecewise-linear interpolation extension:
  `PaperLib.Function.IsRemotelyAlmostPeriodic.isSeqRemotelyAlmostPeriodic_intCast`,
  `PaperLib.Function.seqPiecewiseLinearInterp_intCast`,
  `PaperLib.Function.IsSeqRemotelyAlmostPeriodic.isRemotelyAlmostPeriodic_seqPiecewiseLinearInterp`,
  `PaperLib.Function.isSeqRemotelyAlmostPeriodic_iff_exists_isRemotelyAlmostPeriodic`.
* Positive and negative witnesses: `PaperLib.Function.isSeqRemotelyAlmostPeriodic_sin_intCast`,
  `PaperLib.Function.not_isSeqRemotelyAlmostPeriodic_intCast`.

## References

* C. Zhang, *Almost Periodic Type Functions and Ergodicity*, Springer Netherlands, 2003,
  DOI `10.1007/978-94-007-1073-3`.
* J. F. Berglund and K. H. Hofmann, *Compact Semitopological Semigroups and Weakly Almost Periodic
  Functions*, Springer Berlin Heidelberg, 1967, DOI `10.1007/bfb0073920`.
* G. H. Hardy, *Theorems Relating to the Summability and Convergence of Slowly Oscillating Series*,
  Proceedings of the London Mathematical Society (1910), DOI `10.1112/plms/s2-8.1.301`.
* H. Çakalli, *Slowly Oscillating Continuity*, Abstract and Applied Analysis (2008),
  DOI `10.1155/2008/485706`.
-/

public section

open Filter Set Topology
open scoped Topology

/-! ### Section 1: Guarded `limsup` API on `ℤ` along `Filter.atBot ⊔ Filter.atTop` -/

namespace PaperLib.Filter

section SeqLimsup

variable {E : Type*} [NormedAddCommGroup E]

private lemma eventually_atBot_sup_atTop_int_iff (P : ℤ → Prop) :
    (∀ᶠ n : ℤ in atBot ⊔ atTop, P n) ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ |n| → P n := by
  rw [eventually_sup, eventually_atBot, eventually_atTop]
  constructor
  · rintro ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩
    refine ⟨max (|N₁| + 1) (|N₂| + 1), fun n hn ↦ ?_⟩
    rcases le_total 0 n with hn0 | hn0
    · apply h₂
      have habs : |n| = n := abs_of_nonneg hn0
      have hle : |N₂| + 1 ≤ |n| := (le_max_right _ _).trans hn
      have hN2 : N₂ ≤ |N₂| := le_abs_self N₂
      omega
    · apply h₁
      have habs : |n| = -n := abs_of_nonpos hn0
      have hle : |N₁| + 1 ≤ |n| := (le_max_left _ _).trans hn
      have hN1 : -|N₁| ≤ N₁ := neg_abs_le N₁
      omega
  · rintro ⟨N, hN⟩
    refine ⟨⟨-|N|, fun n hn ↦ hN n ?_⟩, ⟨|N|, fun n hn ↦ hN n ?_⟩⟩
    · have habs : |N| ≤ -n := by omega
      exact (le_abs_self N).trans (habs.trans (neg_le_abs n))
    · exact (le_abs_self N).trans (hn.trans (le_abs_self n))

/-- Boundedness of a sequence `x : ℤ → E` implies that `fun n ↦ ‖x (n + τ) - x n‖` is eventually
bounded above along `Filter.atBot ⊔ Filter.atTop`. -/
theorem isBoundedUnder_norm_sub_int_of_bdd {x : ℤ → E}
    (hbdd : Bornology.IsBounded (Set.range x)) (τ : ℤ) :
    IsBoundedUnder (· ≤ ·) (atBot ⊔ atTop) (fun n : ℤ ↦ ‖x (n + τ) - x n‖) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  refine isBoundedUnder_of ⟨M + M, fun n ↦ ?_⟩
  exact (norm_sub_le (x (n + τ)) (x n)).trans
    (add_le_add (hM _ ⟨n + τ, rfl⟩) (hM _ ⟨n, rfl⟩))

private lemma isCoboundedUnder_norm_sub_int_zero (x : ℤ → E) (τ : ℤ) :
    IsCoboundedUnder (· ≤ ·) (atBot ⊔ atTop) (fun n : ℤ ↦ ‖x (n + τ) - x n‖) :=
  isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _

/-- If `‖x (n + τ) - x n‖ ≤ η` for all `n : ℤ`, then its `limsup` along
`Filter.atBot ⊔ Filter.atTop` is at most `η`. -/
theorem limsup_norm_sub_int_le_of_forall {x : ℤ → E} {τ : ℤ} {η : ℝ}
    (h : ∀ n : ℤ, ‖x (n + τ) - x n‖ ≤ η) :
    limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) ≤ η :=
  limsup_le_of_le (isCoboundedUnder_norm_sub_int_zero x τ) (Eventually.of_forall h)

/-- Characterization of `Filter.limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) < ε` for a
bounded sequence `x : ℤ → E`. -/
theorem limsup_norm_sub_int_lt_iff_of_bdd {x : ℤ → E}
    (hbdd : Bornology.IsBounded (Set.range x)) (τ : ℤ) (ε : ℝ) :
    limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) < ε ↔
      ∃ η < ε, ∃ N : ℤ, ∀ n : ℤ, N ≤ |n| → ‖x (n + τ) - x n‖ ≤ η := by
  have hbdd_u := isBoundedUnder_norm_sub_int_of_bdd hbdd τ
  constructor
  · intro hlt
    obtain ⟨η, hlim_lt, hηε⟩ := exists_between hlt
    have hev : ∀ᶠ n : ℤ in atBot ⊔ atTop, ‖x (n + τ) - x n‖ < η :=
      eventually_lt_of_limsup_lt hlim_lt hbdd_u
    obtain ⟨N, hN⟩ := (eventually_atBot_sup_atTop_int_iff _).1 hev
    exact ⟨η, hηε, N, fun n hn ↦ (hN n hn).le⟩
  · rintro ⟨η, hηε, N, hN⟩
    have hev : ∀ᶠ n : ℤ in atBot ⊔ atTop, ‖x (n + τ) - x n‖ ≤ η :=
      (eventually_atBot_sup_atTop_int_iff _).2 ⟨N, hN⟩
    exact (limsup_le_of_le (isCoboundedUnder_norm_sub_int_zero x τ) hev).trans_lt hηε

end SeqLimsup

end PaperLib.Filter

namespace PaperLib

section IntShiftHelpers

private lemma abs_int_shift_ge_of_ge {N a n : ℤ} (hn : N + |a| ≤ |n|) : N ≤ |n + a| := by
  have htri : |n| ≤ |n + a| + |a| := by
    calc |n| = |(n + a) + (-a)| := by ring_nf
      _ ≤ |n + a| + |-a| := abs_add_le _ _
      _ = |n + a| + |a| := by rw [abs_neg]
  omega

private lemma abs_int_sub_shift_ge_of_ge {N a n : ℤ} (hn : N + |a| ≤ |n|) : N ≤ |n - a| := by
  have htri : |n| ≤ |n - a| + |a| := by
    calc |n| = |(n - a) + a| := by ring_nf
      _ ≤ |n - a| + |a| := abs_add_le _ _
  omega

private lemma norm_sub_three_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub a b c) le_rfl)

end IntShiftHelpers

end PaperLib

/-! ### Section 2: Core Definitions (`SO(ℤ, E)`, `AP(ℤ, E)`, `RAP(ℤ, E)`) -/

namespace PaperLib.Function

open PaperLib.Filter

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A bounded sequence `x : ℤ → E` is **slowly oscillating** (`SO(ℤ, E)`) if
`‖x (n + a) - x n‖ → 0` as `|n| → ∞` for every `a : ℤ`. -/
@[expose] def IsSeqSlowlyOscillating (x : ℤ → E) : Prop :=
  Bornology.IsBounded (Set.range x) ∧
    ∀ a : ℤ, Tendsto (fun n : ℤ ↦ ‖x (n + a) - x n‖) (atBot ⊔ atTop) (𝓝 0)

/-- Definitional unfolding of `PaperLib.Function.IsSeqSlowlyOscillating`. -/
theorem isSeqSlowlyOscillating_def (x : ℤ → E) :
    IsSeqSlowlyOscillating x = (Bornology.IsBounded (Set.range x) ∧
      ∀ a : ℤ, Tendsto (fun n : ℤ ↦ ‖x (n + a) - x n‖) (atBot ⊔ atTop) (𝓝 0)) := rfl

/-- Characterization of `PaperLib.Function.IsSeqSlowlyOscillating`. -/
theorem isSeqSlowlyOscillating_iff {x : ℤ → E} :
    IsSeqSlowlyOscillating x ↔ Bornology.IsBounded (Set.range x) ∧
      ∀ a : ℤ, Tendsto (fun n : ℤ ↦ ‖x (n + a) - x n‖) (atBot ⊔ atTop) (𝓝 0) := Iff.rfl

/-- The Bohr `ε`-almost period set of a sequence `x : ℤ → E`, consisting of integers `τ : ℤ` such
that `sup_{n ∈ ℤ} ‖x (n + τ) - x n‖ < ε`. -/
@[expose] def seqAPTranslationSet (x : ℤ → E) (ε : ℝ) : Set ℤ :=
  {τ : ℤ | ∃ M < ε, ∀ n : ℤ, ‖x (n + τ) - x n‖ ≤ M}

/-- Definitional unfolding of `PaperLib.Function.seqAPTranslationSet`. -/
theorem seqAPTranslationSet_def (x : ℤ → E) (ε : ℝ) :
    seqAPTranslationSet x ε = {τ : ℤ | ∃ M < ε, ∀ n : ℤ, ‖x (n + τ) - x n‖ ≤ M} := rfl

/-- Membership characterization for `PaperLib.Function.seqAPTranslationSet`. -/
theorem mem_seqAPTranslationSet_iff {x : ℤ → E} {ε : ℝ} {τ : ℤ} :
    τ ∈ seqAPTranslationSet x ε ↔ ∃ M < ε, ∀ n : ℤ, ‖x (n + τ) - x n‖ ≤ M := Iff.rfl

/-- A bounded sequence `x : ℤ → E` is **almost periodic** (`AP(ℤ, E)`) if `seqAPTranslationSet x ε`
is relatively dense in `ℤ` for every `ε > 0`. -/
@[expose] def IsSeqAlmostPeriodic (x : ℤ → E) : Prop :=
  Bornology.IsBounded (Set.range x) ∧
    ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (seqAPTranslationSet x ε)

/-- Definitional unfolding of `PaperLib.Function.IsSeqAlmostPeriodic`. -/
theorem isSeqAlmostPeriodic_def (x : ℤ → E) :
    IsSeqAlmostPeriodic x = (Bornology.IsBounded (Set.range x) ∧
      ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (seqAPTranslationSet x ε)) := rfl

/-- Characterization of `PaperLib.Function.IsSeqAlmostPeriodic`. -/
theorem isSeqAlmostPeriodic_iff {x : ℤ → E} :
    IsSeqAlmostPeriodic x ↔ Bornology.IsBounded (Set.range x) ∧
      ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (seqAPTranslationSet x ε) := Iff.rfl

/-- The remote `ε`-translation set `T(x, ε)` of a sequence `x : ℤ → E`:
`{τ : ℤ | limsup_{|n| → ∞} ‖x (n + τ) - x n‖ < ε}`. -/
@[expose] def seqRAPTranslationSet (x : ℤ → E) (ε : ℝ) : Set ℤ :=
  {τ : ℤ | limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) < ε}

/-- Definitional unfolding of `PaperLib.Function.seqRAPTranslationSet`. -/
theorem seqRAPTranslationSet_def (x : ℤ → E) (ε : ℝ) :
    seqRAPTranslationSet x ε =
      {τ : ℤ | limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) < ε} := rfl

/-- Membership characterization for `PaperLib.Function.seqRAPTranslationSet`. -/
@[simp, grind =] theorem mem_seqRAPTranslationSet_iff {x : ℤ → E} {ε : ℝ} {τ : ℤ} :
    τ ∈ seqRAPTranslationSet x ε ↔
      limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) < ε := Iff.rfl

/-- A bounded sequence `x : ℤ → E` is **remotely almost periodic** (`RAP(ℤ, E)`) if
`seqRAPTranslationSet x ε` is relatively dense in `ℤ` for every `ε > 0`. -/
@[expose] def IsSeqRemotelyAlmostPeriodic (x : ℤ → E) : Prop :=
  Bornology.IsBounded (Set.range x) ∧
    ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (seqRAPTranslationSet x ε)

/-- Definitional unfolding of `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem isSeqRemotelyAlmostPeriodic_def (x : ℤ → E) :
    IsSeqRemotelyAlmostPeriodic x = (Bornology.IsBounded (Set.range x) ∧
      ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (seqRAPTranslationSet x ε)) := rfl

/-- Characterization of `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem isSeqRemotelyAlmostPeriodic_iff {x : ℤ → E} :
    IsSeqRemotelyAlmostPeriodic x ↔ Bornology.IsBounded (Set.range x) ∧
      ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (seqRAPTranslationSet x ε) := Iff.rfl

/-- Monotonicity of `seqAPTranslationSet x ε` in `ε`. -/
theorem seqAPTranslationSet_mono {x : ℤ → E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    seqAPTranslationSet x ε₁ ⊆ seqAPTranslationSet x ε₂ := fun _ ⟨M, hM, h⟩ ↦
  ⟨M, hM.trans_le hε, h⟩

/-- Monotonicity of `seqRAPTranslationSet x ε` in `ε`. -/
theorem seqRAPTranslationSet_mono {x : ℤ → E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    seqRAPTranslationSet x ε₁ ⊆ seqRAPTranslationSet x ε₂ := fun _ hτ ↦
  lt_of_lt_of_le (mem_seqRAPTranslationSet_iff.1 hτ) hε

/-- Symmetry of `seqRAPTranslationSet x ε` under negation when `x` has bounded range. -/
theorem mem_seqRAPTranslationSet_neg_iff {x : ℤ → E}
    (hbdd : Bornology.IsBounded (Set.range x)) {ε : ℝ} {τ : ℤ} :
    -τ ∈ seqRAPTranslationSet x ε ↔ τ ∈ seqRAPTranslationSet x ε := by
  simp only [mem_seqRAPTranslationSet_iff, limsup_norm_sub_int_lt_iff_of_bdd hbdd]
  constructor <;> rintro ⟨η, hη, N, hN⟩ <;> refine ⟨η, hη, N + |τ|, fun n hn ↦ ?_⟩
  · simpa only [add_neg_cancel_right, norm_sub_rev] using hN (n + τ) (abs_int_shift_ge_of_ge hn)
  · have h2 := hN (n - τ) (abs_int_sub_shift_ge_of_ge hn)
    rw [sub_add_cancel, norm_sub_rev] at h2
    simpa only [sub_eq_add_neg] using h2

private lemma seqRAPTranslationSet_sub {x : ℤ → E}
    (hbdd : Bornology.IsBounded (Set.range x)) {ε₁ ε₂ : ℝ} {τ₁ τ₂ : ℤ}
    (h₁ : τ₁ ∈ seqRAPTranslationSet x ε₁) (h₂ : τ₂ ∈ seqRAPTranslationSet x ε₂) :
    τ₁ - τ₂ ∈ seqRAPTranslationSet x (ε₁ + ε₂) := by
  rw [mem_seqRAPTranslationSet_iff, limsup_norm_sub_int_lt_iff_of_bdd hbdd] at h₁ h₂ ⊢
  obtain ⟨η₁, hη₁, N₁, hN₁⟩ := h₁
  obtain ⟨η₂, hη₂, N₂, hN₂⟩ := h₂
  refine ⟨η₁ + η₂, add_lt_add hη₁ hη₂, max N₁ N₂ + |τ₂|, fun n hn ↦ ?_⟩
  have h1 := hN₁ (n - τ₂)
    (abs_int_sub_shift_ge_of_ge ((add_le_add_left (le_max_left N₁ N₂) _).trans hn))
  have h2 := hN₂ (n - τ₂)
    (abs_int_sub_shift_ge_of_ge ((add_le_add_left (le_max_right N₁ N₂) _).trans hn))
  have hidx1 : n - τ₂ + τ₁ = n + (τ₁ - τ₂) := by ring
  have hidx2 : n - τ₂ + τ₂ = n := sub_add_cancel n τ₂
  rw [hidx1] at h1
  rw [hidx2] at h2
  calc ‖x (n + (τ₁ - τ₂)) - x n‖
      ≤ ‖x (n + (τ₁ - τ₂)) - x (n - τ₂)‖ + ‖x (n - τ₂) - x n‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖x (n + (τ₁ - τ₂)) - x (n - τ₂)‖ + ‖x n - x (n - τ₂)‖ := by
        rw [norm_sub_rev (x (n - τ₂)) (x n)]
    _ ≤ η₁ + η₂ := add_le_add h1 h2

/-- Pointwise congruence for `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.congr {x y : ℤ → E}
    (hx : IsSeqRemotelyAlmostPeriodic x) (h : ∀ n, x n = y n) :
    IsSeqRemotelyAlmostPeriodic y := by
  have heq : x = y := funext h; subst heq; exact hx

/-- Every almost periodic sequence on `ℤ` is remotely almost periodic. -/
theorem IsSeqAlmostPeriodic.isSeqRemotelyAlmostPeriodic {x : ℤ → E}
    (hx : IsSeqAlmostPeriodic x) : IsSeqRemotelyAlmostPeriodic x := by
  refine ⟨hx.1, fun ε hε ↦ (hx.2 ε hε).mono fun τ ⟨M, hM, h⟩ ↦ ?_⟩
  exact (limsup_norm_sub_int_le_of_forall h).trans_lt hM

/-- Every slowly oscillating sequence on `ℤ` is remotely almost periodic. -/
theorem IsSeqSlowlyOscillating.isSeqRemotelyAlmostPeriodic {x : ℤ → E}
    (hx : IsSeqSlowlyOscillating x) : IsSeqRemotelyAlmostPeriodic x := by
  refine ⟨hx.1, fun ε hε ↦ ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, ?_⟩⟩⟩
  rw [mem_seqRAPTranslationSet_iff, (hx.2 a).limsup_eq]
  exact hε

end CoreDefs

/-! ### Section 3: Common Integer Remote Translation Sets -/

section CommonSeqTranslation

/-- Any two remotely almost periodic sequences share a relatively dense set of common remote
`ε`-translation integers in `ℤ` for every `ε > 0`. -/
theorem IsSeqRemotelyAlmostPeriodic.isRelativelyDenseInt_inter_seqRAPTranslationSet
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {x : ℤ → E₁} {y : ℤ → E₂}
    (hx : IsSeqRemotelyAlmostPeriodic x) (hy : IsSeqRemotelyAlmostPeriodic y)
    {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseInt (seqRAPTranslationSet x ε ∩ seqRAPTranslationSet y ε) := by
  classical
  obtain ⟨L₁, hL₁, hrel₁⟩ := hx.2 (ε / 2) (half_pos hε)
  obtain ⟨L₂, _hL₂, hrel₂⟩ := hy.2 (ε / 2) (half_pos hε)
  let τ₁ : ℤ → ℤ := fun n ↦ Classical.choose (hrel₁ n)
  let τ₂ : ℤ → ℤ := fun n ↦ Classical.choose (hrel₂ (n - L₂))
  have hτ₁_spec : ∀ n : ℤ, τ₁ n ∈ Set.Icc n (n + L₁) ∧
      τ₁ n ∈ seqRAPTranslationSet x (ε / 2) := fun n ↦ Classical.choose_spec (hrel₁ n)
  have hτ₂_spec : ∀ n : ℤ, τ₂ n ∈ Set.Icc (n - L₂) n ∧
      τ₂ n ∈ seqRAPTranslationSet y (ε / 2) := fun n ↦ by
    have h := Classical.choose_spec (hrel₂ (n - L₂))
    exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩
  let diff : ℤ → ℤ := fun n ↦ τ₁ n - τ₂ n
  let hasDiff (k : ℤ) : Prop := ∃ n : ℤ, diff n = k
  let pick : ℤ → ℤ := fun k ↦ if h : hasDiff k then Classical.choose h else 0
  have hpick_spec : ∀ k : ℤ, hasDiff k → diff (pick k) = k := fun k hk ↦ by
    dsimp only [pick]; split_ifs; exact Classical.choose_spec hk
  let U : ℕ := (Finset.Icc (-L₁) (L₁ + L₂)).sup (fun k ↦ Int.natAbs (τ₁ (pick k)))
  have hU : ∀ k ∈ Finset.Icc (-L₁) (L₁ + L₂), |τ₁ (pick k)| ≤ (U : ℤ) := fun k hk ↦ by
    have hnat : Int.natAbs (τ₁ (pick k)) ≤ U :=
      Finset.le_sup (f := fun j ↦ Int.natAbs (τ₁ (pick j))) hk
    have habs : |τ₁ (pick k)| = (Int.natAbs (τ₁ (pick k)) : ℤ) := Int.abs_eq_natAbs _
    rw [habs]
    exact Int.ofNat_le.mpr hnat
  refine PaperLib.Set.isRelativelyDenseInt_iff.2
    ⟨max 1 (2 * L₁ + 2 * (U : ℤ)), by omega, fun a ↦ ?_⟩
  let n : ℤ := a + L₁ + (U : ℤ)
  have hn_diff : diff n ∈ Finset.Icc (-L₁) (L₁ + L₂) := by
    rw [Finset.mem_Icc]
    have h1 := Set.mem_Icc.1 (hτ₁_spec n).1
    have h2 := Set.mem_Icc.1 (hτ₂_spec n).1
    dsimp only [diff, n] at *
    refine ⟨by omega, by omega⟩
  let m : ℤ := pick (diff n)
  have hm_eq : diff m = diff n := hpick_spec (diff n) ⟨n, rfl⟩
  let τ : ℤ := τ₁ (a + L₁ + (U : ℤ)) - τ₁ m
  have hτ_ub : |τ₁ m| ≤ (U : ℤ) := hU (diff n) hn_diff
  have hτm_bounds := abs_le.1 hτ_ub
  have h1n := Set.mem_Icc.1 (hτ₁_spec n).1
  have h1na := h1n.1; have h1nb := h1n.2
  dsimp only [n] at h1na h1nb
  have hmax : 2 * L₁ + 2 * (U : ℤ) ≤ max 1 (2 * L₁ + 2 * (U : ℤ)) := le_max_right _ _
  refine ⟨τ, ⟨by omega, by omega⟩, ?_⟩
  have hτ_eq_y : τ = τ₂ n - τ₂ m := by
    have : τ₁ m - τ₂ m = τ₁ n - τ₂ n := hm_eq
    dsimp only [τ]; linarith
  refine ⟨?_, ?_⟩
  · simpa only [add_halves] using
      seqRAPTranslationSet_sub hx.1 (hτ₁_spec n).2 (hτ₁_spec m).2
  · rw [hτ_eq_y]
    simpa only [add_halves] using
      seqRAPTranslationSet_sub hy.1 (hτ₂_spec n).2 (hτ₂_spec m).2

/-- Pairing two remotely almost periodic sequences yields a remotely almost periodic sequence
into `E₁ × E₂`. -/
theorem IsSeqRemotelyAlmostPeriodic.prodMk {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {x : ℤ → E₁} {y : ℤ → E₂}
    (hx : IsSeqRemotelyAlmostPeriodic x) (hy : IsSeqRemotelyAlmostPeriodic y) :
    IsSeqRemotelyAlmostPeriodic (fun n ↦ (x n, y n)) := by
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hx.1
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hy.1
    refine isBounded_iff_forall_norm_le.2 ⟨max M₁ M₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact max_le ((hM₁ _ ⟨n, rfl⟩).trans (le_max_left _ _))
      ((hM₂ _ ⟨n, rfl⟩).trans (le_max_right _ _))
  · refine (hx.isRelativelyDenseInt_inter_seqRAPTranslationSet hy hε).mono fun τ ⟨hτx, hτy⟩ ↦ ?_
    rw [mem_seqRAPTranslationSet_iff]
    have hmax : (fun n : ℤ ↦ ‖(x (n + τ), y (n + τ)) - (x n, y n)‖) =
        fun n : ℤ ↦ max ‖x (n + τ) - x n‖ ‖y (n + τ) - y n‖ := by
      ext n; rfl
    rw [hmax, limsup_max (isCoboundedUnder_norm_sub_int_zero x τ)
      (isCoboundedUnder_norm_sub_int_zero y τ)
      (isBoundedUnder_norm_sub_int_of_bdd hx.1 τ) (isBoundedUnder_norm_sub_int_of_bdd hy.1 τ)]
    exact max_lt (mem_seqRAPTranslationSet_iff.1 hτx) (mem_seqRAPTranslationSet_iff.1 hτy)

private lemma isRelativelyDenseInt_iInter_seqRAPTranslationSet_aux
    {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (X : ι → ℤ → E) (hX : ∀ i ∈ s, IsSeqRemotelyAlmostPeriodic (X i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℤ → (s → E)),
      IsSeqRemotelyAlmostPeriodic G ∧
      seqRAPTranslationSet G ε = ⋂ i ∈ s, seqRAPTranslationSet (X i) ε := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ _ ↦ (0 : E), ?_, ?_⟩
    · refine ⟨Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl),
        fun δ hδ ↦ ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, ?_⟩⟩⟩
      simpa only [mem_seqRAPTranslationSet_iff, sub_self, norm_zero, limsup_const] using hδ
    · ext τ
      simp only [mem_seqRAPTranslationSet_iff, sub_self, norm_zero, limsup_const,
        Finset.notMem_empty, iInter_of_empty, iInter_univ, mem_univ, iff_true]
      exact hε
  | @insert a s' ha ih =>
    have ha_rap : IsSeqRemotelyAlmostPeriodic (X a) := hX a (Finset.mem_insert_self a s')
    have hs'_rap : ∀ i ∈ s', IsSeqRemotelyAlmostPeriodic (X i) :=
      fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    obtain ⟨G', hG'_rap, hG'_set⟩ := ih hs'_rap
    let G : ℤ → (↥(insert a s') → E) := fun n j ↦
      if h : j.1 ∈ s' then G' n ⟨j.1, h⟩ else X a n
    have hG_at : ∀ (n : ℤ) (j : ↥(insert a s')) (hjs : j.1 ∈ s'), G n j = G' n ⟨j.1, hjs⟩ := by
      intro n j hjs; dsimp only [G]; split_ifs; rfl
    have hG_at_not : ∀ (n : ℤ) (j : ↥(insert a s')) (_hjs : j.1 ∉ s'), G n j = X a n := by
      intro n j hjs; dsimp only [G]; split_ifs; rfl
    have hG_bdd : Bornology.IsBounded (Set.range G) := by
      obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 ha_rap.1
      obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hG'_rap.1
      refine isBounded_iff_forall_norm_le.2 ⟨max (max M₁ M₂) 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      rintro ⟨j, hj⟩
      by_cases hjs : j ∈ s'
      · rw [hG_at n ⟨j, hj⟩ hjs]
        exact ((norm_le_pi_norm (G' n) ⟨j, hjs⟩).trans (hM₂ _ ⟨n, rfl⟩)).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hG_at_not n ⟨j, hj⟩ hjs]
        exact (hM₁ _ ⟨n, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hG_trans : ∀ τ : ℤ,
        limsup (fun n : ℤ ↦ ‖G (n + τ) - G n‖) (atBot ⊔ atTop) =
          max (limsup (fun n : ℤ ↦ ‖X a (n + τ) - X a n‖) (atBot ⊔ atTop))
            (limsup (fun n : ℤ ↦ ‖G' (n + τ) - G' n‖) (atBot ⊔ atTop)) := by
      intro τ
      have hpoint : (fun n : ℤ ↦ ‖G (n + τ) - G n‖) =
          fun n : ℤ ↦ max ‖X a (n + τ) - X a n‖ ‖G' (n + τ) - G' n‖ := by
        ext n
        refine le_antisymm ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))]
          rintro ⟨j, hj⟩
          rw [Pi.sub_apply]
          by_cases hjs : j ∈ s'
          · rw [hG_at (n + τ) ⟨j, hj⟩ hjs, hG_at n ⟨j, hj⟩ hjs]
            exact (norm_le_pi_norm (G' (n + τ) - G' n) ⟨j, hjs⟩).trans (le_max_right _ _)
          · rw [hG_at_not (n + τ) ⟨j, hj⟩ hjs, hG_at_not n ⟨j, hj⟩ hjs]
            exact le_max_left _ _
        · refine max_le ?_ ?_
          · have hmem : a ∈ insert a s' := Finset.mem_insert_self a s'
            calc ‖X a (n + τ) - X a n‖
                = ‖(G (n + τ) - G n) ⟨a, hmem⟩‖ := by
                  rw [Pi.sub_apply, hG_at_not (n + τ) ⟨a, hmem⟩ ha, hG_at_not n ⟨a, hmem⟩ ha]
              _ ≤ ‖G (n + τ) - G n‖ := norm_le_pi_norm _ _
          · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            rintro ⟨j, hjs⟩
            have hmem : j ∈ insert a s' := Finset.mem_insert_of_mem hjs
            calc ‖(G' (n + τ) - G' n) ⟨j, hjs⟩‖
                = ‖(G (n + τ) - G n) ⟨j, hmem⟩‖ := by
                  rw [Pi.sub_apply, Pi.sub_apply, hG_at (n + τ) ⟨j, hmem⟩ hjs,
                    hG_at n ⟨j, hmem⟩ hjs]
              _ ≤ ‖G (n + τ) - G n‖ := norm_le_pi_norm _ _
      rw [hpoint, limsup_max (isCoboundedUnder_norm_sub_int_zero (X a) τ)
        (isCoboundedUnder_norm_sub_int_zero G' τ)
        (isBoundedUnder_norm_sub_int_of_bdd ha_rap.1 τ)
        (isBoundedUnder_norm_sub_int_of_bdd hG'_rap.1 τ)]
    refine ⟨G, ⟨hG_bdd, fun δ hδ ↦ ?_⟩, ?_⟩
    · refine (ha_rap.isRelativelyDenseInt_inter_seqRAPTranslationSet hG'_rap hδ).mono
        fun τ ⟨hτa, hτG'⟩ ↦ ?_
      rw [mem_seqRAPTranslationSet_iff, hG_trans τ]
      exact max_lt (mem_seqRAPTranslationSet_iff.1 hτa) (mem_seqRAPTranslationSet_iff.1 hτG')
    · ext τ
      simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff, ← hG'_set,
        mem_seqRAPTranslationSet_iff, hG_trans τ, max_lt_iff]

/-- Any finite family of remotely almost periodic sequences on `ℤ` shares a relatively dense set
of common remote `ε`-translation integers in `ℤ` for every `ε > 0`. -/
theorem IsSeqRemotelyAlmostPeriodic.isRelativelyDenseInt_iInter_seqRAPTranslationSet
    {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (X : ι → ℤ → E)
    (hX : ∀ i ∈ s, IsSeqRemotelyAlmostPeriodic (X i)) {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseInt (⋂ i ∈ s, seqRAPTranslationSet (X i) ε) := by
  obtain ⟨G, hG, hG_eq⟩ := isRelativelyDenseInt_iInter_seqRAPTranslationSet_aux s X hX hε
  rw [← hG_eq]
  exact hG.2 ε hε

end CommonSeqTranslation

/-! ### Section 4: Closure Properties of `IsSeqRemotelyAlmostPeriodic` -/

section SeqClosure

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Constant sequences on `ℤ` are remotely almost periodic. -/
@[simp] theorem isSeqRemotelyAlmostPeriodic_const (c : E) :
    IsSeqRemotelyAlmostPeriodic (fun _ : ℤ ↦ c) := by
  refine ⟨Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl),
    fun ε hε ↦ ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, ?_⟩⟩⟩
  simpa only [mem_seqRAPTranslationSet_iff, sub_self, norm_zero, limsup_const] using hε

/-- Negation preserves `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.neg {x : ℤ → E}
    (hx : IsSeqRemotelyAlmostPeriodic x) : IsSeqRemotelyAlmostPeriodic (-x) := by
  refine ⟨?_, fun ε hε ↦ (hx.2 ε hε).mono fun τ hτ ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hx.1
    exact isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨n, rfl⟩; simpa using hM _ ⟨n, rfl⟩⟩
  · simpa only [mem_seqRAPTranslationSet_iff, Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hτ

/-- Addition preserves `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.add {x y : ℤ → E}
    (hx : IsSeqRemotelyAlmostPeriodic x) (hy : IsSeqRemotelyAlmostPeriodic y) :
    IsSeqRemotelyAlmostPeriodic (x + y) := by
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hx.1
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hy.1
    refine isBounded_iff_forall_norm_le.2 ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨n, rfl⟩) (hM₂ _ ⟨n, rfl⟩))
  · refine (hx.isRelativelyDenseInt_inter_seqRAPTranslationSet hy (half_pos hε)).mono
      fun τ ⟨hτx, hτy⟩ ↦ ?_
    have hadd_le : limsup (fun n : ℤ ↦ ‖(x + y) (n + τ) - (x + y) n‖) (atBot ⊔ atTop) ≤
        limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖) (atBot ⊔ atTop) +
          limsup (fun n : ℤ ↦ ‖y (n + τ) - y n‖) (atBot ⊔ atTop) := by
      have h1 : limsup (fun n : ℤ ↦ ‖(x + y) (n + τ) - (x + y) n‖) (atBot ⊔ atTop) ≤
          limsup (fun n : ℤ ↦ ‖x (n + τ) - x n‖ + ‖y (n + τ) - y n‖) (atBot ⊔ atTop) :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ by
          simpa only [Pi.add_apply, add_sub_add_comm] using
            norm_add_le (x (n + τ) - x n) (y (n + τ) - y n))
          (isCoboundedUnder_norm_sub_int_zero (x + y) τ)
          (isBoundedUnder_le_add (isBoundedUnder_norm_sub_int_of_bdd hx.1 τ)
            (isBoundedUnder_norm_sub_int_of_bdd hy.1 τ))
      have h2 := limsup_add_le (f := atBot ⊔ atTop)
        (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
        (isBoundedUnder_norm_sub_int_of_bdd hx.1 τ)
        (isCoboundedUnder_norm_sub_int_zero y τ)
        (isBoundedUnder_norm_sub_int_of_bdd hy.1 τ)
      exact h1.trans h2
    rw [mem_seqRAPTranslationSet_iff]
    exact hadd_le.trans_lt (by
      linarith [mem_seqRAPTranslationSet_iff.1 hτx, mem_seqRAPTranslationSet_iff.1 hτy])

/-- Subtraction preserves `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.sub {x y : ℤ → E}
    (hx : IsSeqRemotelyAlmostPeriodic x) (hy : IsSeqRemotelyAlmostPeriodic y) :
    IsSeqRemotelyAlmostPeriodic (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Scalar multiplication preserves `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {x : ℤ → E} (hx : IsSeqRemotelyAlmostPeriodic x) :
    IsSeqRemotelyAlmostPeriodic (c • x) := by
  have hbdd : Bornology.IsBounded (Set.range (c • x)) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hx.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖c‖ * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [Pi.smul_apply, norm_smul] using
      mul_le_mul_of_nonneg_left (hM _ ⟨n, rfl⟩) (norm_nonneg c)
  refine ⟨hbdd, fun ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc
    refine ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, ?_⟩⟩
    simpa only [mem_seqRAPTranslationSet_iff, zero_smul, Pi.zero_apply, sub_zero, norm_zero,
      limsup_const] using hε
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine (hx.2 (ε / ‖c‖) (div_pos hε hc_pos)).mono fun τ hτ ↦ ?_
    rw [mem_seqRAPTranslationSet_iff, limsup_norm_sub_int_lt_iff_of_bdd hbdd]
    obtain ⟨η, hη, N, hN⟩ := (limsup_norm_sub_int_lt_iff_of_bdd hx.1 τ (ε / ‖c‖)).1
      (mem_seqRAPTranslationSet_iff.1 hτ)
    refine ⟨‖c‖ * η, (lt_div_iff₀' hc_pos).1 hη, N, fun n hn ↦ ?_⟩
    simpa only [Pi.smul_apply, ← smul_sub, norm_smul] using
      mul_le_mul_of_nonneg_left (hN n hn) hc_pos.le

/-- Post-composition by a continuous linear map preserves
`PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.continuousLinearMap_comp [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {x : ℤ → E}
    (hx : IsSeqRemotelyAlmostPeriodic x) :
    IsSeqRemotelyAlmostPeriodic (L ∘ x) := by
  have hbdd : Bornology.IsBounded (Set.range (L ∘ x)) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hx.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖L‖ * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _ ⟨n, rfl⟩) (norm_nonneg L))
  refine ⟨hbdd, fun ε hε ↦ ?_⟩
  refine (hx.2 (ε / (‖L‖ + 1)) (div_pos hε (by positivity))).mono fun τ hτ ↦ ?_
  rw [mem_seqRAPTranslationSet_iff, limsup_norm_sub_int_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, N, hN⟩ := (limsup_norm_sub_int_lt_iff_of_bdd hx.1 τ (ε / (‖L‖ + 1))).1
    (mem_seqRAPTranslationSet_iff.1 hτ)
  have hη' : ‖L‖ * η < ε := by
    have h0 : 0 ≤ η := (norm_nonneg _).trans (hN N (le_abs_self N))
    have h1 : ‖L‖ * η ≤ (‖L‖ + 1) * η := by nlinarith
    exact h1.trans_lt ((lt_div_iff₀' (by positivity : 0 < ‖L‖ + 1)).1 hη)
  refine ⟨‖L‖ * η, hη', N, fun n hn ↦ ?_⟩
  calc ‖(L ∘ x) (n + τ) - (L ∘ x) n‖
      = ‖L (x (n + τ) - x n)‖ := by simp only [Function.comp_apply, map_sub]
    _ ≤ ‖L‖ * ‖x (n + τ) - x n‖ := L.le_opNorm _
    _ ≤ ‖L‖ * η := mul_le_mul_of_nonneg_left (hN n hn) (norm_nonneg L)

/-- Shifting by a fixed integer preserves `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.comp_add_right {x : ℤ → E}
    (hx : IsSeqRemotelyAlmostPeriodic x) (a : ℤ) :
    IsSeqRemotelyAlmostPeriodic (fun n : ℤ ↦ x (n + a)) := by
  have hbdd : Bornology.IsBounded (Set.range (fun n : ℤ ↦ x (n + a))) :=
    hx.1.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + a, rfl⟩)
  refine ⟨hbdd, fun ε hε ↦ (hx.2 ε hε).mono fun τ hτ ↦ ?_⟩
  rw [mem_seqRAPTranslationSet_iff, limsup_norm_sub_int_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, N, hN⟩ := (limsup_norm_sub_int_lt_iff_of_bdd hx.1 τ ε).1
    (mem_seqRAPTranslationSet_iff.1 hτ)
  refine ⟨η, hη, N + |a|, fun n hn ↦ ?_⟩
  simpa only [add_right_comm] using hN (n + a) (abs_int_shift_ge_of_ge hn)

/-- Reflection `n ↦ x (-n)` preserves `PaperLib.Function.IsSeqRemotelyAlmostPeriodic`. -/
theorem IsSeqRemotelyAlmostPeriodic.comp_neg {x : ℤ → E}
    (hx : IsSeqRemotelyAlmostPeriodic x) :
    IsSeqRemotelyAlmostPeriodic (fun n : ℤ ↦ x (-n)) := by
  have hbdd : Bornology.IsBounded (Set.range (fun n : ℤ ↦ x (-n))) :=
    hx.1.subset (by rintro _ ⟨n, rfl⟩; exact ⟨-n, rfl⟩)
  refine ⟨hbdd, fun ε hε ↦ ?_⟩
  refine ((hx.2 ε hε).neg).mono fun τ hτ ↦ ?_
  have hneg_tau : -τ ∈ seqRAPTranslationSet x ε := by
    simpa only [Set.mem_neg, neg_neg] using hτ
  rw [mem_seqRAPTranslationSet_iff, limsup_norm_sub_int_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, N, hN⟩ := (limsup_norm_sub_int_lt_iff_of_bdd hx.1 (-τ) ε).1
    (mem_seqRAPTranslationSet_iff.1 hneg_tau)
  refine ⟨η, hη, N, fun n hn ↦ ?_⟩
  have h1 := hN (-n) (by simpa only [abs_neg] using hn)
  have hidx : -n + -τ = -(n + τ) := by ring
  rw [hidx] at h1
  exact h1

/-- Uniform limits of remotely almost periodic sequences on `ℤ` are remotely almost periodic. -/
theorem IsSeqRemotelyAlmostPeriodic.of_tendstoUniformly
    {ι : Type*} {p : Filter ι} [NeBot p] {X : ι → ℤ → E} {x : ℤ → E}
    (hX : ∀ᶠ i in p, IsSeqRemotelyAlmostPeriodic (X i))
    (hunif : TendstoUniformly X x p) : IsSeqRemotelyAlmostPeriodic x := by
  have hunif_m := Metric.tendstoUniformly_iff.1 hunif
  have hbdd : Bornology.IsBounded (Set.range x) := by
    obtain ⟨i, hi, hdist⟩ := (hX.and (hunif_m 1 one_pos)).exists
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hi.1
    refine isBounded_iff_forall_norm_le.2 ⟨M + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc ‖x n‖ ≤ ‖x n - X i n‖ + ‖X i n‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M := add_le_add (by simpa only [dist_eq_norm] using (hdist n).le) (hM _ ⟨n, rfl⟩)
      _ = M + 1 := add_comm _ _
  refine ⟨hbdd, fun ε hε ↦ ?_⟩
  obtain ⟨i, hi, hdist⟩ := (hX.and (hunif_m (ε / 4) (by positivity))).exists
  refine (hi.2 (ε / 3) (by positivity)).mono fun τ hτ ↦ ?_
  rw [mem_seqRAPTranslationSet_iff, limsup_norm_sub_int_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, N, hN⟩ := (limsup_norm_sub_int_lt_iff_of_bdd hi.1 τ (ε / 3)).1
    (mem_seqRAPTranslationSet_iff.1 hτ)
  refine ⟨ε / 4 + η + ε / 4, by linarith, N, fun n hn ↦ ?_⟩
  have hd1 : ‖x (n + τ) - X i (n + τ)‖ ≤ ε / 4 := by
    simpa only [dist_eq_norm] using (hdist (n + τ)).le
  have hd2 : ‖X i n - x n‖ ≤ ε / 4 := by
    simpa only [dist_comm, dist_eq_norm] using (hdist n).le
  calc ‖x (n + τ) - x n‖
      ≤ ‖x (n + τ) - X i (n + τ)‖ + ‖X i (n + τ) - X i n‖ + ‖X i n - x n‖ :=
        norm_sub_three_le _ _ _ _
    _ ≤ ε / 4 + η + ε / 4 := by linarith [hN n hn]

end SeqClosure

/-! ### Section 5: Continuous-to-Discrete Restriction and Piecewise-Linear Extension -/

section RestrictionAndInterpolation

/-- Restricting a remotely almost periodic function `f : ℝ → E` to `ℤ` yields a remotely almost
periodic sequence `fun n : ℤ ↦ f n`. -/
theorem IsRemotelyAlmostPeriodic.isSeqRemotelyAlmostPeriodic_intCast
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) :
    IsSeqRemotelyAlmostPeriodic (fun n : ℤ ↦ f n) := by
  refine ⟨hf.1.subset (by rintro _ ⟨n, rfl⟩; exact ⟨(n : ℝ), rfl⟩), fun ε hε ↦ ?_⟩
  refine (hf.isRelativelyDenseInt_preimage_remoteTranslationSet hε).mono fun τ hτ ↦ ?_
  rw [mem_seqRAPTranslationSet_iff]
  rw [limsup_norm_sub_int_lt_iff_of_bdd (x := fun n : ℤ ↦ f n)
    (hf.1.subset (by rintro _ ⟨n, rfl⟩; exact ⟨(n : ℝ), rfl⟩))]
  obtain ⟨η, hη, R, hR⟩ := (limsup_norm_sub_lt_iff_of_bdd hf.1 (τ : ℝ) ε).1 hτ
  refine ⟨η, hη, max 1 ⌈R⌉, fun n hn ↦ ?_⟩
  have hR_le : R ≤ |(n : ℝ)| := by
    have h1 : (⌈R⌉ : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast (le_max_right 1 ⌈R⌉).trans hn
    calc R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
      _ ≤ (|n| : ℝ) := h1
      _ = |(n : ℝ)| := by simp
  simpa only [Int.cast_add] using hR (n : ℝ) hR_le

/-- Piecewise-linear interpolation of a sequence `u : ℤ → E` on `ℝ`, defined by
`u ⌊t⌋ + (t - ⌊t⌋) • (u (⌊t⌋ + 1) - u ⌊t⌋)`. -/
@[expose] noncomputable def seqPiecewiseLinearInterp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℤ → E) (t : ℝ) : E :=
  u ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1) - u ⌊t⌋)

/-- Definitional unfolding of `PaperLib.Function.seqPiecewiseLinearInterp`. -/
theorem seqPiecewiseLinearInterp_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℤ → E) (t : ℝ) :
    seqPiecewiseLinearInterp u t = u ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1) - u ⌊t⌋) := rfl

/-- Evaluation of `PaperLib.Function.seqPiecewiseLinearInterp u` at an integer `n : ℤ`. -/
@[simp] theorem seqPiecewiseLinearInterp_intCast
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℤ → E) (n : ℤ) :
    seqPiecewiseLinearInterp u n = u n := by
  simp [seqPiecewiseLinearInterp_def]

private lemma seqPiecewiseLinearInterp_eq_of_mem_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℤ → E) {n : ℤ} {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) :
    seqPiecewiseLinearInterp u t = u n + (t - (n : ℝ)) • (u (n + 1) - u n) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, by exact_mod_cast hlt⟩
    simp [seqPiecewiseLinearInterp_def, hfl]
  · simp [seqPiecewiseLinearInterp_def]

private lemma seqPiecewiseLinearInterp_add_int
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℤ → E) (t : ℝ) (τ : ℤ) :
    seqPiecewiseLinearInterp u (t + (τ : ℝ)) =
      seqPiecewiseLinearInterp (fun n ↦ u (n + τ)) t := by
  have hfl : ⌊t + (τ : ℝ)⌋ = ⌊t⌋ + τ := Int.floor_add_intCast t τ
  simp only [seqPiecewiseLinearInterp_def, hfl, Int.cast_add]
  have hsub : t + (τ : ℝ) - ((⌊t⌋ : ℝ) + (τ : ℝ)) = t - (⌊t⌋ : ℝ) := by ring
  have hidx : ⌊t⌋ + τ + 1 = ⌊t⌋ + 1 + τ := by ring
  rw [hsub, hidx]

private lemma norm_seqPiecewiseLinearInterp_sub_le_on_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℤ → E} {M : ℝ}
    (hM : ∀ n : ℤ, ‖u n‖ ≤ M) {n : ℤ} {s t : ℝ}
    (hs : s ∈ Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ))
    (ht : t ∈ Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) :
    ‖seqPiecewiseLinearInterp u t - seqPiecewiseLinearInterp u s‖ ≤ (2 * M) * |t - s| := by
  rw [seqPiecewiseLinearInterp_eq_of_mem_Icc u ht, seqPiecewiseLinearInterp_eq_of_mem_Icc u hs]
  have hdiff : (u n + (t - (n : ℝ)) • (u (n + 1) - u n)) -
      (u n + (s - (n : ℝ)) • (u (n + 1) - u n)) = (t - s) • (u (n + 1) - u n) := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm |t - s|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc ‖u (n + 1) - u n‖ ≤ ‖u (n + 1)‖ + ‖u n‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hM (n + 1)) (hM n)
    _ = 2 * M := by ring

private lemma lipschitzWith_seqPiecewiseLinearInterp_of_bdd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℤ → E}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ L : NNReal, LipschitzWith L (seqPiecewiseLinearInterp u) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ n : ℤ, ‖u n‖ ≤ M := fun n ↦ (hM₀ _ ⟨n, rfl⟩).trans (le_max_left _ _)
  let L : NNReal := ⟨2 * M, by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  rw [dist_eq_norm, Real.dist_eq]
  have hordered : ∀ a b : ℝ, a ≤ b →
      ‖seqPiecewiseLinearInterp u b - seqPiecewiseLinearInterp u a‖ ≤ (L : ℝ) * (b - a) := by
    intro a b hab
    have hstep : ∀ (k : ℕ) (x y : ℝ), x ≤ y → ⌊y⌋ - ⌊x⌋ ≤ (k : ℤ) →
        ‖seqPiecewiseLinearInterp u y - seqPiecewiseLinearInterp u x‖ ≤ (L : ℝ) * (y - x) := by
      intro k
      induction k with
      | zero =>
        intro x y hxy hk
        have hfl : ⌊x⌋ = ⌊y⌋ := by
          have := Int.floor_mono hxy
          omega
        have hx_mem : x ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ + 1 : ℤ) : ℝ) :=
          ⟨Int.floor_le x, by push_cast; exact (Int.lt_floor_add_one x).le⟩
        have hy_mem : y ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ + 1 : ℤ) : ℝ) := by
          have hy' : y ∈ Set.Icc (⌊y⌋ : ℝ) ((⌊y⌋ + 1 : ℤ) : ℝ) :=
            ⟨Int.floor_le y, by push_cast; exact (Int.lt_floor_add_one y).le⟩
          rwa [← hfl] at hy'
        simpa only [abs_of_nonneg (sub_nonneg.mpr hxy), show (L : ℝ) = 2 * M from rfl] using
          norm_seqPiecewiseLinearInterp_sub_le_on_unit hM hx_mem hy_mem
      | succ k ih =>
        intro x y hxy hk
        by_cases hsame : ⌊y⌋ = ⌊x⌋
        · have hx_mem : x ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ + 1 : ℤ) : ℝ) :=
            ⟨Int.floor_le x, by push_cast; exact (Int.lt_floor_add_one x).le⟩
          have hy_mem : y ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ + 1 : ℤ) : ℝ) := by
            have hy' : y ∈ Set.Icc (⌊y⌋ : ℝ) ((⌊y⌋ + 1 : ℤ) : ℝ) :=
              ⟨Int.floor_le y, by push_cast; exact (Int.lt_floor_add_one y).le⟩
            rwa [hsame] at hy'
          simpa only [abs_of_nonneg (sub_nonneg.mpr hxy), show (L : ℝ) = 2 * M from rfl] using
            norm_seqPiecewiseLinearInterp_sub_le_on_unit hM hx_mem hy_mem
        · let m : ℝ := ((⌊x⌋ + 1 : ℤ) : ℝ)
          have hxm : x ≤ m := by dsimp [m]; push_cast; exact (Int.lt_floor_add_one x).le
          have hmy : m ≤ y := by
            dsimp [m]
            have hlt : ⌊x⌋ < ⌊y⌋ := lt_of_le_of_ne (Int.floor_mono hxy) (Ne.symm hsame)
            exact (Int.cast_le.mpr (by omega : ⌊x⌋ + 1 ≤ ⌊y⌋)).trans (Int.floor_le y)
          have hx_mem : x ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ + 1 : ℤ) : ℝ) :=
            ⟨Int.floor_le x, hxm⟩
          have hm_mem : m ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ + 1 : ℤ) : ℝ) :=
            ⟨by dsimp [m]; push_cast; linarith, le_rfl⟩
          have h1 : ‖seqPiecewiseLinearInterp u m - seqPiecewiseLinearInterp u x‖ ≤
              (L : ℝ) * (m - x) := by
            simpa only [abs_of_nonneg (sub_nonneg.mpr hxm), show (L : ℝ) = 2 * M from rfl] using
              norm_seqPiecewiseLinearInterp_sub_le_on_unit hM hx_mem hm_mem
          have hfl_m : ⌊m⌋ = ⌊x⌋ + 1 := Int.floor_intCast _
          have h2 : ‖seqPiecewiseLinearInterp u y - seqPiecewiseLinearInterp u m‖ ≤
              (L : ℝ) * (y - m) :=
            ih m y hmy (by rw [hfl_m]; push_cast at hk ⊢; omega)
          calc ‖seqPiecewiseLinearInterp u y - seqPiecewiseLinearInterp u x‖
              ≤ ‖seqPiecewiseLinearInterp u y - seqPiecewiseLinearInterp u m‖ +
                  ‖seqPiecewiseLinearInterp u m - seqPiecewiseLinearInterp u x‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (L : ℝ) * (y - m) + (L : ℝ) * (m - x) := add_le_add h2 h1
            _ = (L : ℝ) * (y - x) := by ring
    exact hstep (⌊b⌋ - ⌊a⌋).toNat a b hab
      (by rw [Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hab))])
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hordered s t hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hordered t s hts

/-- The piecewise-linear interpolation of a remotely almost periodic sequence `u : ℤ → E` is a
remotely almost periodic function on `ℝ`. -/
theorem IsSeqRemotelyAlmostPeriodic.isRemotelyAlmostPeriodic_seqPiecewiseLinearInterp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℤ → E}
    (hu : IsSeqRemotelyAlmostPeriodic u) :
    IsRemotelyAlmostPeriodic (seqPiecewiseLinearInterp u) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hu.1
  have hbdd : Bornology.IsBounded (Set.range (seqPiecewiseLinearInterp u)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max M 0 + (max M 0 + max M 0), ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [seqPiecewiseLinearInterp_def]
    have h0 : 0 ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
    have h1 : t - (⌊t⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
    calc ‖u ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1) - u ⌊t⌋)‖
        ≤ ‖u ⌊t⌋‖ + ‖(t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1) - u ⌊t⌋)‖ := norm_add_le _ _
      _ = ‖u ⌊t⌋‖ + |t - (⌊t⌋ : ℝ)| * ‖u (⌊t⌋ + 1) - u ⌊t⌋‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ max M 0 + 1 * (max M 0 + max M 0) := by
          refine add_le_add ((hM _ ⟨⌊t⌋, rfl⟩).trans (le_max_left _ _)) ?_
          rw [abs_of_nonneg h0]
          refine mul_le_mul h1 ((norm_sub_le _ _).trans (add_le_add
            ((hM _ ⟨⌊t⌋ + 1, rfl⟩).trans (le_max_left _ _))
            ((hM _ ⟨⌊t⌋, rfl⟩).trans (le_max_left _ _)))) (norm_nonneg _) zero_le_one
      _ = max M 0 + (max M 0 + max M 0) := by ring
  obtain ⟨L, hL⟩ := lipschitzWith_seqPiecewiseLinearInterp_of_bdd hu.1
  refine ⟨hbdd, hL.uniformContinuous, fun ε hε ↦ ?_⟩
  refine ((hu.2 (ε / 4) (by positivity)).isRelativelyDenseReal_intCast).mono ?_
  rintro _ ⟨τ, hτ, rfl⟩
  rw [mem_remoteTranslationSet_iff, limsup_norm_sub_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, N, hN⟩ := (limsup_norm_sub_int_lt_iff_of_bdd hu.1 τ (ε / 4)).1
    (mem_seqRAPTranslationSet_iff.1 hτ)
  refine ⟨3 * η, by linarith, (|N| : ℝ) + 2, fun t ht ↦ ?_⟩
  have hfl_ge : |N| + 1 ≤ |⌊t⌋| := by
    have htri : |t| ≤ |(⌊t⌋ : ℝ)| + 1 := by
      have h0 : 0 ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
      have h1 : t - (⌊t⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
      calc |t| = |(⌊t⌋ : ℝ) + (t - (⌊t⌋ : ℝ))| := by ring_nf
        _ ≤ |(⌊t⌋ : ℝ)| + |t - (⌊t⌋ : ℝ)| := abs_add_le _ _
        _ ≤ |(⌊t⌋ : ℝ)| + 1 := by rw [abs_of_nonneg h0]; linarith
    have _habs_cast : |(⌊t⌋ : ℝ)| = ((|⌊t⌋| : ℤ) : ℝ) := by simp
    have hcast : ((|N| + 1 : ℤ) : ℝ) ≤ ((|⌊t⌋| : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.mp hcast
  have hn1 : N ≤ |⌊t⌋| := (le_abs_self N).trans (by omega)
  have hfl_step : |⌊t⌋| ≤ |⌊t⌋ + 1| + 1 := by
    have htri := abs_add_le (⌊t⌋ + 1) (-1)
    have habs1 : |(-1 : ℤ)| = 1 := by decide
    simp only [add_neg_cancel_right, habs1] at htri
    exact htri
  have hn2 : N ≤ |⌊t⌋ + 1| := by linarith [le_abs_self N, hfl_ge, hfl_step]
  rw [seqPiecewiseLinearInterp_add_int, seqPiecewiseLinearInterp_def, seqPiecewiseLinearInterp_def]
  have h0 : 0 ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have h1 : t - (⌊t⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have hdiff : (u (⌊t⌋ + τ) + (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + τ))) -
      (u ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1) - u ⌊t⌋)) =
      (u (⌊t⌋ + τ) - u ⌊t⌋) + (t - (⌊t⌋ : ℝ)) •
        ((u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + 1)) - (u (⌊t⌋ + τ) - u ⌊t⌋)) := by
    calc (u (⌊t⌋ + τ) + (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + τ))) -
            (u ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1) - u ⌊t⌋))
        = (u (⌊t⌋ + τ) - u ⌊t⌋) +
            ((t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + τ)) -
              (t - (⌊t⌋ : ℝ)) • (u (⌊t⌋ + 1) - u ⌊t⌋)) := by abel
      _ = (u (⌊t⌋ + τ) - u ⌊t⌋) + (t - (⌊t⌋ : ℝ)) •
            ((u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + τ)) - (u (⌊t⌋ + 1) - u ⌊t⌋)) := by rw [← smul_sub]
      _ = (u (⌊t⌋ + τ) - u ⌊t⌋) + (t - (⌊t⌋ : ℝ)) •
            ((u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + 1)) - (u (⌊t⌋ + τ) - u ⌊t⌋)) := by
          congr 1; congr 1; abel
  rw [hdiff]
  calc ‖(u (⌊t⌋ + τ) - u ⌊t⌋) + (t - (⌊t⌋ : ℝ)) •
          ((u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + 1)) - (u (⌊t⌋ + τ) - u ⌊t⌋))‖
      ≤ ‖u (⌊t⌋ + τ) - u ⌊t⌋‖ + ‖(t - (⌊t⌋ : ℝ)) •
          ((u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + 1)) - (u (⌊t⌋ + τ) - u ⌊t⌋))‖ := norm_add_le _ _
    _ = ‖u (⌊t⌋ + τ) - u ⌊t⌋‖ + |t - (⌊t⌋ : ℝ)| *
          ‖(u (⌊t⌋ + 1 + τ) - u (⌊t⌋ + 1)) - (u (⌊t⌋ + τ) - u ⌊t⌋)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ η + 1 * (η + η) := by
        refine add_le_add (hN ⌊t⌋ hn1) ?_
        rw [abs_of_nonneg h0]
        refine mul_le_mul h1 ?_ (norm_nonneg _) zero_le_one
        exact (norm_sub_le _ _).trans (add_le_add (hN (⌊t⌋ + 1) hn2) (hN ⌊t⌋ hn1))
    _ = 3 * η := by ring

/-- A sequence `u : ℤ → E` is remotely almost periodic if and only if it is the integer
restriction of some remotely almost periodic function `f : ℝ → E`. -/
theorem isSeqRemotelyAlmostPeriodic_iff_exists_isRemotelyAlmostPeriodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℤ → E} :
    IsSeqRemotelyAlmostPeriodic u ↔
      ∃ f : ℝ → E, IsRemotelyAlmostPeriodic f ∧ ∀ n : ℤ, f n = u n := by
  refine ⟨fun hu ↦ ⟨seqPiecewiseLinearInterp u,
      hu.isRemotelyAlmostPeriodic_seqPiecewiseLinearInterp,
      seqPiecewiseLinearInterp_intCast u⟩, ?_⟩
  rintro ⟨f, hf, hfu⟩
  exact hf.isSeqRemotelyAlmostPeriodic_intCast.congr hfu

end RestrictionAndInterpolation

/-! ### Section 6: Positive and Negative Witnesses -/

section Witnesses

/-- The discrete sine sequence `n ↦ Real.sin n` is remotely almost periodic on `ℤ`. -/
theorem isSeqRemotelyAlmostPeriodic_sin_intCast :
    IsSeqRemotelyAlmostPeriodic (fun n : ℤ ↦ Real.sin (n : ℝ)) :=
  isRemotelyAlmostPeriodic_sin.isSeqRemotelyAlmostPeriodic_intCast

/-- The unbounded identity sequence `n ↦ (n : ℝ)` is not remotely almost periodic on `ℤ`. -/
theorem not_isSeqRemotelyAlmostPeriodic_intCast :
    ¬ IsSeqRemotelyAlmostPeriodic (fun n : ℤ ↦ (n : ℝ)) := by
  rintro ⟨hbdd, _⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have h1 : ‖((max ⌈M⌉ 0 + 1 : ℤ) : ℝ)‖ ≤ M := hM _ ⟨max ⌈M⌉ 0 + 1, rfl⟩
  rw [Real.norm_eq_abs, Int.cast_add, Int.cast_one] at h1
  have hpos : (0 : ℝ) ≤ ((max ⌈M⌉ 0 : ℤ) : ℝ) + 1 := by
    have h0 : (0 : ℤ) ≤ max ⌈M⌉ 0 := le_max_right _ _
    have h0r : (0 : ℝ) ≤ ((max ⌈M⌉ 0 : ℤ) : ℝ) := Int.cast_nonneg h0
    linarith
  rw [abs_of_nonneg hpos] at h1
  have hle : M ≤ ((max ⌈M⌉ 0 : ℤ) : ℝ) :=
    (Int.le_ceil M).trans (Int.cast_le.mpr (le_max_left _ _))
  linarith

end Witnesses

end PaperLib.Function
