/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Relatively Dense Sets, Slowly Oscillating Functions, and Remotely Almost Periodic Functions

Foundational theory of relatively dense subsets of `ℝ` and `ℤ`, guarded `limsup` estimates along
`Filter.atBot ⊔ Filter.atTop`, slowly oscillating functions (`SO`), and remotely almost periodic
functions (`RAP`) on `ℝ → E` for `[NormedAddCommGroup E]`, together with Bohr-style pigeonhole
common remote translation sets and integer remote translation sets proved purely elementarily
(without external algebra approximation theorems).

## Main definitions

* `PaperLib.Set.IsRelativelyDenseReal`: relatively dense subsets of `ℝ`.
* `PaperLib.Set.IsRelativelyDenseInt`: relatively dense subsets of `ℤ`.
* `PaperLib.Function.IsSlowlyOscillating`: bounded uniformly continuous functions `f : ℝ → E` with
  `‖f (t + a) - f t‖ → 0` as `|t| → ∞` for every `a : ℝ`.
* `PaperLib.Function.remoteTranslationSet`: the remote `ε`-translation set
  `{τ : ℝ | limsup (fun t ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) < ε}`.
* `PaperLib.Function.IsRemotelyAlmostPeriodic`: bounded uniformly continuous functions `f : ℝ → E`
  whose remote `ε`-translation set is relatively dense in `ℝ` for every `ε > 0`.

## Main results

* `PaperLib.Set.isRelativelyDenseInt_iff_isAddSyndeticSet`,
  `PaperLib.Set.IsRelativelyDenseInt.isRelativelyDenseReal_intCast`,
  `PaperLib.Set.isRelativelyDenseReal_intCast_image_iff`, monotonicity, and negation invariance.
* `PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd`,
  `PaperLib.Filter.limsup_norm_sub_le_of_forall`,
  `PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd`,
  `PaperLib.Filter.exists_abs_ge_norm_sub_le_of_limsup_le`: guarded `limsup` API along
  `Filter.atBot ⊔ Filter.atTop`.
* `PaperLib.Function.IsSlowlyOscillating.isRemotelyAlmostPeriodic` and closure of both
  `PaperLib.Function.IsSlowlyOscillating` and `PaperLib.Function.IsRemotelyAlmostPeriodic` under
  `const`, `neg`, `add`, `sub`, `smul`, `comp_add_right`, `comp_neg`, `continuousLinearMap_comp`,
  and uniform limits (`TendstoUniformly`).
* `PaperLib.ODE.IsBohrAlmostPeriodic.isRemotelyAlmostPeriodic`,
  `PaperLib.ODE.IsBohrAlmostPeriodic.isRelativelyDenseInt_period_set`.
* `PaperLib.Function.IsRemotelyAlmostPeriodic.isRelativelyDenseReal_inter_remoteTranslationSet`,
  `PaperLib.Function.IsRemotelyAlmostPeriodic.prodMk`,
  `PaperLib.Function.IsRemotelyAlmostPeriodic.isRelativelyDenseReal_iInter_remoteTranslationSet`,
  `PaperLib.Function.IsRemotelyAlmostPeriodic.isRelativelyDenseInt_preimage_remoteTranslationSet`,
  `PaperLib.Function.IsRemotelyAlmostPeriodic.nonempty_int_remoteTranslationSet`, and in
  `PaperLib.Function`:
  `IsRemotelyAlmostPeriodic.isRelativelyDenseInt_iInter_preimage_remoteTranslationSet`.
* Positive and negative witnesses: `PaperLib.Function.isRemotelyAlmostPeriodic_const`,
  `PaperLib.Function.isRemotelyAlmostPeriodic_sin`,
  `PaperLib.Function.isSlowlyOscillating_sin_sqrt_abs`,
  `PaperLib.Function.not_isRemotelyAlmostPeriodic_id`,
  `PaperLib.Function.not_isRemotelyAlmostPeriodic_sqrt_abs`,
  `PaperLib.Function.not_isRemotelyAlmostPeriodic_step`.

## References

* D. Sarason, *Algebras of functions on the unit circle*, Bull. Amer. Math. Soc. **79** (1973),
  286–299, DOI `10.1090/s0002-9904-1973-13144-1`.
* D. Sarason, *Functions of vanishing mean oscillation*, Trans. Amer. Math. Soc. **207** (1975),
  391–405, DOI `10.1090/s0002-9947-1975-0377518-3`.
* G. M. N'Guérékata, *Almost Automorphic and Almost Periodic Functions in Abstract Spaces*,
  Springer US, 2001, DOI `10.1007/978-1-4757-4482-8`.
* C. Zhang, *Almost Periodic Type Functions and Ergodicity*, Springer Netherlands, 2003,
  DOI `10.1007/978-94-007-1073-3`.
-/

public section

open Filter Set Topology
open scoped Pointwise Topology

/-! ### Section 1: Relatively Dense Sets in `ℝ` and `ℤ` -/

namespace PaperLib.Set

/-- A subset `S ⊆ ℝ` is **relatively dense** if there exists `L > 0` such that every closed
interval `[a, a + L]` of length `L` meets `S`. -/
@[expose] def IsRelativelyDenseReal (S : Set ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ τ ∈ Icc a (a + L), τ ∈ S

/-- Definitional unfolding of `PaperLib.Set.IsRelativelyDenseReal`. -/
theorem isRelativelyDenseReal_def (S : Set ℝ) :
    IsRelativelyDenseReal S = (∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ τ ∈ Icc a (a + L), τ ∈ S) := rfl

/-- Characterization of `PaperLib.Set.IsRelativelyDenseReal`. -/
@[grind =] theorem isRelativelyDenseReal_iff {S : Set ℝ} :
    IsRelativelyDenseReal S ↔ ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ τ ∈ Icc a (a + L), τ ∈ S := Iff.rfl

/-- A subset `S ⊆ ℤ` is **relatively dense in `ℤ`** if there exists an integer `L > 0` such that
every discrete interval `[a, a + L] ∩ ℤ` meets `S`. -/
@[expose] def IsRelativelyDenseInt (S : Set ℤ) : Prop :=
  ∃ L : ℤ, 0 < L ∧ ∀ a : ℤ, ∃ τ ∈ Icc a (a + L), τ ∈ S

/-- Definitional unfolding of `PaperLib.Set.IsRelativelyDenseInt`. -/
theorem isRelativelyDenseInt_def (S : Set ℤ) :
    IsRelativelyDenseInt S = (∃ L : ℤ, 0 < L ∧ ∀ a : ℤ, ∃ τ ∈ Icc a (a + L), τ ∈ S) := rfl

/-- Characterization of `PaperLib.Set.IsRelativelyDenseInt`. -/
@[grind =] theorem isRelativelyDenseInt_iff {S : Set ℤ} :
    IsRelativelyDenseInt S ↔ ∃ L : ℤ, 0 < L ∧ ∀ a : ℤ, ∃ τ ∈ Icc a (a + L), τ ∈ S := Iff.rfl

/-- The universal set `Set.univ : Set ℝ` is relatively dense. -/
@[simp] theorem isRelativelyDenseReal_univ : IsRelativelyDenseReal (univ : Set ℝ) :=
  ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, trivial⟩⟩

/-- The empty set `∅ : Set ℝ` is not relatively dense. -/
@[simp] theorem not_isRelativelyDenseReal_empty : ¬ IsRelativelyDenseReal (∅ : Set ℝ) :=
  fun ⟨_, _, h⟩ ↦ let ⟨_, _, hmem⟩ := h 0; hmem

/-- Every relatively dense subset of `ℝ` is nonempty. -/
theorem IsRelativelyDenseReal.nonempty {S : Set ℝ} (hS : IsRelativelyDenseReal S) : S.Nonempty :=
  let ⟨_, _, h⟩ := hS; let ⟨τ, _, hτ⟩ := h 0; ⟨τ, hτ⟩

/-- Upward monotonicity of `PaperLib.Set.IsRelativelyDenseReal`. -/
theorem IsRelativelyDenseReal.mono {S T : Set ℝ} (hS : IsRelativelyDenseReal S) (hST : S ⊆ T) :
    IsRelativelyDenseReal T :=
  let ⟨L, hL, h⟩ := hS
  ⟨L, hL, fun a ↦ let ⟨τ, hτ, hτS⟩ := h a; ⟨τ, hτ, hST hτS⟩⟩

/-- Negation invariance of `PaperLib.Set.IsRelativelyDenseReal`. -/
theorem IsRelativelyDenseReal.neg {S : Set ℝ} (hS : IsRelativelyDenseReal S) :
    IsRelativelyDenseReal (-S) := by
  obtain ⟨L, hL, h⟩ := hS
  refine ⟨L, hL, fun a ↦ ?_⟩
  obtain ⟨τ, ⟨h1, h2⟩, hτS⟩ := h (-a - L)
  refine ⟨-τ, ⟨by linarith, by linarith⟩, ?_⟩
  simpa only [_root_.Set.mem_neg, neg_neg] using hτS

/-- Characterization of negation invariance for `PaperLib.Set.IsRelativelyDenseReal`. -/
@[simp] theorem isRelativelyDenseReal_neg_iff {S : Set ℝ} :
    IsRelativelyDenseReal (-S) ↔ IsRelativelyDenseReal S :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsRelativelyDenseReal.neg⟩

/-- The universal set `Set.univ : Set ℤ` is relatively dense in `ℤ`. -/
@[simp] theorem isRelativelyDenseInt_univ : IsRelativelyDenseInt (univ : Set ℤ) :=
  ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, trivial⟩⟩

/-- The empty set `∅ : Set ℤ` is not relatively dense in `ℤ`. -/
@[simp] theorem not_isRelativelyDenseInt_empty : ¬ IsRelativelyDenseInt (∅ : Set ℤ) :=
  fun ⟨_, _, h⟩ ↦ let ⟨_, _, hmem⟩ := h 0; hmem

/-- Every relatively dense subset of `ℤ` is nonempty. -/
theorem IsRelativelyDenseInt.nonempty {S : Set ℤ} (hS : IsRelativelyDenseInt S) : S.Nonempty :=
  let ⟨_, _, h⟩ := hS; let ⟨τ, _, hτ⟩ := h 0; ⟨τ, hτ⟩

/-- Upward monotonicity of `PaperLib.Set.IsRelativelyDenseInt`. -/
theorem IsRelativelyDenseInt.mono {S T : Set ℤ} (hS : IsRelativelyDenseInt S) (hST : S ⊆ T) :
    IsRelativelyDenseInt T :=
  let ⟨L, hL, h⟩ := hS
  ⟨L, hL, fun a ↦ let ⟨τ, hτ, hτS⟩ := h a; ⟨τ, hτ, hST hτS⟩⟩

/-- Negation invariance of `PaperLib.Set.IsRelativelyDenseInt`. -/
theorem IsRelativelyDenseInt.neg {S : Set ℤ} (hS : IsRelativelyDenseInt S) :
    IsRelativelyDenseInt (-S) := by
  obtain ⟨L, hL, h⟩ := hS
  refine ⟨L, hL, fun a ↦ ?_⟩
  obtain ⟨τ, ⟨h1, h2⟩, hτS⟩ := h (-a - L)
  refine ⟨-τ, ⟨by omega, by omega⟩, ?_⟩
  simpa only [_root_.Set.mem_neg, neg_neg] using hτS

/-- Characterization of negation invariance for `PaperLib.Set.IsRelativelyDenseInt`. -/
@[simp] theorem isRelativelyDenseInt_neg_iff {S : Set ℤ} :
    IsRelativelyDenseInt (-S) ↔ IsRelativelyDenseInt S :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsRelativelyDenseInt.neg⟩

/-- Relative density in `ℤ` is equivalent to `Set.IsAddSyndeticSet` on `(ℤ, +)`. -/
theorem isRelativelyDenseInt_iff_isAddSyndeticSet {S : Set ℤ} :
    IsRelativelyDenseInt S ↔ IsAddSyndeticSet S := by
  classical
  rw [isRelativelyDenseInt_iff, isAddSyndeticSet_iff]
  constructor
  · rintro ⟨L, _hL, h⟩
    refine ⟨Finset.Icc 0 L, fun s ↦ ?_⟩
    obtain ⟨τ, ⟨h1, h2⟩, hτS⟩ := h s
    refine ⟨τ - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [sub_add_cancel] using hτS
  · rintro ⟨F, hF⟩
    by_cases hne : F.Nonempty
    · let m := F.min' hne
      let M := F.max' hne
      refine ⟨max 1 (M - m), by omega, fun a ↦ ?_⟩
      obtain ⟨t, htF, hts⟩ := hF (a - m)
      have hmt : m ≤ t := Finset.min'_le F t htF
      have htM : t ≤ M := Finset.le_max' F t htF
      refine ⟨t + (a - m), ⟨by omega, ?_⟩, hts⟩
      have hle : M - m ≤ max 1 (M - m) := le_max_right _ _
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      obtain ⟨_, ht, _⟩ := hF 0
      simp at ht

/-- A relatively dense subset of `ℤ` maps under `Int.cast` to a relatively dense subset of `ℝ`. -/
theorem IsRelativelyDenseInt.isRelativelyDenseReal_intCast {S : Set ℤ}
    (hS : IsRelativelyDenseInt S) : IsRelativelyDenseReal ((Int.cast : ℤ → ℝ) '' S) := by
  obtain ⟨L, hL, h⟩ := hS
  refine ⟨(L : ℝ) + 1, by positivity, fun a ↦ ?_⟩
  obtain ⟨τ, ⟨h1, h2⟩, hτS⟩ := h ⌈a⌉
  have ha_le : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have hceil_lt : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  refine ⟨(τ : ℝ), ⟨ha_le.trans (Int.cast_le.mpr h1), ?_⟩, ⟨τ, hτS, rfl⟩⟩
  have hτ_le : (τ : ℝ) ≤ (⌈a⌉ : ℝ) + (L : ℝ) := by exact_mod_cast h2
  linarith

/-- A subset `S ⊆ ℤ` is relatively dense in `ℤ` if and only if its image under `Int.cast` is
relatively dense in `ℝ`. -/
@[simp] theorem isRelativelyDenseReal_intCast_image_iff {S : Set ℤ} :
    IsRelativelyDenseReal ((Int.cast : ℤ → ℝ) '' S) ↔ IsRelativelyDenseInt S := by
  refine ⟨fun ⟨L, _hL, h⟩ ↦ ?_, IsRelativelyDenseInt.isRelativelyDenseReal_intCast⟩
  refine ⟨max 1 ⌈L⌉, by omega, fun a ↦ ?_⟩
  obtain ⟨x, ⟨hx1, hx2⟩, τ, hτS, rfl⟩ := h (a : ℝ)
  have hτ1 : a ≤ τ := by exact_mod_cast hx1
  have hτ2 : (τ : ℝ) ≤ (a : ℝ) + (⌈L⌉ : ℝ) := hx2.trans (by gcongr; exact Int.le_ceil L)
  have hτ2' : τ ≤ a + ⌈L⌉ := by exact_mod_cast hτ2
  exact ⟨τ, ⟨hτ1, by omega⟩, hτS⟩

end PaperLib.Set

/-! ### Section 2: Guarded `limsup` API on `Filter.atBot ⊔ Filter.atTop` -/

namespace PaperLib.Filter

section NormSubLimsup

variable {E : Type*} [NormedAddCommGroup E]

/-- Boundedness of `f : ℝ → E` guarantees that `fun t ↦ ‖f (t + τ) - f t‖` is eventually bounded
above along `Filter.atBot ⊔ Filter.atTop`. -/
theorem isBoundedUnder_norm_sub_of_bdd {f : ℝ → E}
    (hbdd : Bornology.IsBounded (Set.range f)) (τ : ℝ) :
    IsBoundedUnder (· ≤ ·) (atBot ⊔ atTop) (fun t : ℝ ↦ ‖f (t + τ) - f t‖) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  refine isBoundedUnder_of ⟨M + M, fun t ↦ ?_⟩
  exact (norm_sub_le (f (t + τ)) (f t)).trans
    (add_le_add (hM _ ⟨t + τ, rfl⟩) (hM _ ⟨t, rfl⟩))

private lemma isCoboundedUnder_norm_sub_zero (f : ℝ → E) (τ : ℝ) :
    IsCoboundedUnder (· ≤ ·) (atBot ⊔ atTop) (fun t : ℝ ↦ ‖f (t + τ) - f t‖) :=
  isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _

/-- If `‖f (t + τ) - f t‖ ≤ η` holds for all `t : ℝ`, then its `limsup` along
`Filter.atBot ⊔ Filter.atTop` is at most `η`. -/
theorem limsup_norm_sub_le_of_forall {f : ℝ → E} {τ η : ℝ}
    (h : ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ η) :
    limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) ≤ η :=
  limsup_le_of_le (isCoboundedUnder_norm_sub_zero f τ) (Eventually.of_forall h)

/-- Characterization of `Filter.limsup (fun t ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) < ε` for a
function `f : ℝ → E` with bounded range. -/
theorem limsup_norm_sub_lt_iff_of_bdd {f : ℝ → E}
    (hbdd : Bornology.IsBounded (Set.range f)) (τ ε : ℝ) :
    limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) < ε ↔
      ∃ η < ε, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → ‖f (t + τ) - f t‖ ≤ η := by
  have hbdd_u := isBoundedUnder_norm_sub_of_bdd hbdd τ
  constructor
  · intro hlt
    obtain ⟨η, hlim_lt, hηε⟩ := exists_between hlt
    have hev : ∀ᶠ t : ℝ in atBot ⊔ atTop, ‖f (t + τ) - f t‖ < η :=
      eventually_lt_of_limsup_lt hlim_lt hbdd_u
    rw [← comap_abs_atTop, eventually_comap, eventually_atTop] at hev
    obtain ⟨R, hR⟩ := hev
    exact ⟨η, hηε, R, fun t ht ↦ (hR |t| ht t rfl).le⟩
  · rintro ⟨η, hηε, R, hR⟩
    have hev : ∀ᶠ t : ℝ in atBot ⊔ atTop, ‖f (t + τ) - f t‖ ≤ η := by
      rw [← comap_abs_atTop, eventually_comap, eventually_atTop]
      exact ⟨R, fun b hb t htb ↦ hR t (htb ▸ hb)⟩
    exact (limsup_le_of_le (isCoboundedUnder_norm_sub_zero f τ) hev).trans_lt hηε

/-- If `limsup (fun t ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) ≤ η` for a bounded function `f`, then
for every `δ > 0` there exists `R : ℝ` such that `‖f (t + τ) - f t‖ ≤ η + δ` for `R ≤ |t|`. -/
theorem exists_abs_ge_norm_sub_le_of_limsup_le {f : ℝ → E}
    (hbdd : Bornology.IsBounded (Set.range f)) {τ η δ : ℝ} (hδ : 0 < δ)
    (hlim : limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) ≤ η) :
    ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → ‖f (t + τ) - f t‖ ≤ η + δ := by
  obtain ⟨_, _, R, hR⟩ :=
    (limsup_norm_sub_lt_iff_of_bdd hbdd τ (η + δ)).1 (hlim.trans_lt (lt_add_of_pos_right η hδ))
  exact ⟨R, fun t ht ↦ (hR t ht).trans (by linarith)⟩

end NormSubLimsup

end PaperLib.Filter

namespace PaperLib

section ShiftHelpers

private lemma abs_shift_ge_of_ge {R a t : ℝ} (ht : R + |a| ≤ |t|) : R ≤ |t + a| := by
  have htri : |t| ≤ |t + a| + |a| := by
    calc |t| = |(t + a) + (-a)| := by ring_nf
      _ ≤ |t + a| + |-a| := abs_add_le _ _
      _ = |t + a| + |a| := by rw [abs_neg]
  linarith

private lemma abs_sub_shift_ge_of_ge {R a t : ℝ} (ht : R + |a| ≤ |t|) : R ≤ |t - a| := by
  have htri : |t| ≤ |t - a| + |a| := by
    calc |t| = |(t - a) + a| := by ring_nf
      _ ≤ |t - a| + |a| := abs_add_le _ _
  linarith

private lemma norm_sub_three_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub a b c) le_rfl)

end ShiftHelpers

end PaperLib

/-! ### Section 3: Slowly Oscillating and Remotely Almost Periodic Functions -/

namespace PaperLib.Function

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `f : ℝ → E` is **slowly oscillating** (`SO`) if it has bounded range, is uniformly
continuous on `ℝ`, and satisfies `‖f (t + a) - f t‖ → 0` as `|t| → ∞` for every `a : ℝ`. -/
@[expose] def IsSlowlyOscillating (f : ℝ → E) : Prop :=
  Bornology.IsBounded (Set.range f) ∧ UniformContinuous f ∧
    ∀ a : ℝ, Tendsto (fun t : ℝ ↦ ‖f (t + a) - f t‖) (atBot ⊔ atTop) (𝓝 0)

/-- Definitional unfolding of `PaperLib.Function.IsSlowlyOscillating`. -/
theorem isSlowlyOscillating_def (f : ℝ → E) :
    IsSlowlyOscillating f = (Bornology.IsBounded (Set.range f) ∧ UniformContinuous f ∧
      ∀ a : ℝ, Tendsto (fun t : ℝ ↦ ‖f (t + a) - f t‖) (atBot ⊔ atTop) (𝓝 0)) := rfl

/-- Characterization of `PaperLib.Function.IsSlowlyOscillating`. -/
@[grind =] theorem isSlowlyOscillating_iff {f : ℝ → E} :
    IsSlowlyOscillating f ↔ Bornology.IsBounded (Set.range f) ∧ UniformContinuous f ∧
      ∀ a : ℝ, Tendsto (fun t : ℝ ↦ ‖f (t + a) - f t‖) (atBot ⊔ atTop) (𝓝 0) := Iff.rfl

/-- The **remote `ε`-translation set** `T(f, ε)` of `f : ℝ → E`: the set of `τ : ℝ` such that
`limsup_{|t| → ∞} ‖f (t + τ) - f t‖ < ε`. -/
@[expose] def remoteTranslationSet (f : ℝ → E) (ε : ℝ) : Set ℝ :=
  {τ : ℝ | limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) < ε}

/-- Definitional unfolding of `PaperLib.Function.remoteTranslationSet`. -/
theorem remoteTranslationSet_def (f : ℝ → E) (ε : ℝ) :
    remoteTranslationSet f ε =
      {τ : ℝ | limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) < ε} := rfl

/-- Membership characterization for `PaperLib.Function.remoteTranslationSet`. -/
@[simp, grind =] theorem mem_remoteTranslationSet_iff {f : ℝ → E} {ε τ : ℝ} :
    τ ∈ remoteTranslationSet f ε ↔
      limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) < ε := Iff.rfl

/-- A function `f : ℝ → E` is **remotely almost periodic** (`RAP`) if it has bounded range, is
uniformly continuous on `ℝ`, and its remote `ε`-translation set `remoteTranslationSet f ε` is
relatively dense in `ℝ` for every `ε > 0`. -/
@[expose] def IsRemotelyAlmostPeriodic (f : ℝ → E) : Prop :=
  Bornology.IsBounded (Set.range f) ∧ UniformContinuous f ∧
    ∀ ε > 0, PaperLib.Set.IsRelativelyDenseReal (remoteTranslationSet f ε)

/-- Definitional unfolding of `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem isRemotelyAlmostPeriodic_def (f : ℝ → E) :
    IsRemotelyAlmostPeriodic f = (Bornology.IsBounded (Set.range f) ∧ UniformContinuous f ∧
      ∀ ε > 0, PaperLib.Set.IsRelativelyDenseReal (remoteTranslationSet f ε)) := rfl

/-- Characterization of `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
@[grind =] theorem isRemotelyAlmostPeriodic_iff {f : ℝ → E} :
    IsRemotelyAlmostPeriodic f ↔ Bornology.IsBounded (Set.range f) ∧ UniformContinuous f ∧
      ∀ ε > 0, PaperLib.Set.IsRelativelyDenseReal (remoteTranslationSet f ε) := Iff.rfl

/-- Monotonicity of `remoteTranslationSet f ε` in `ε`. -/
theorem remoteTranslationSet_mono {f : ℝ → E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    remoteTranslationSet f ε₁ ⊆ remoteTranslationSet f ε₂ := fun _ hτ ↦
  lt_of_lt_of_le (mem_remoteTranslationSet_iff.1 hτ) hε

/-- Symmetry of `remoteTranslationSet f ε` under negation when `f` has bounded range. -/
theorem mem_remoteTranslationSet_neg_iff {f : ℝ → E}
    (hbdd : Bornology.IsBounded (Set.range f)) {ε τ : ℝ} :
    -τ ∈ remoteTranslationSet f ε ↔ τ ∈ remoteTranslationSet f ε := by
  simp only [mem_remoteTranslationSet_iff, PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hbdd]
  constructor <;> rintro ⟨η, hη, R, hR⟩ <;> refine ⟨η, hη, R + |τ|, fun t ht ↦ ?_⟩
  · simpa only [add_neg_cancel_right, norm_sub_rev] using hR (t + τ) (abs_shift_ge_of_ge ht)
  · have h2 := hR (t - τ) (abs_sub_shift_ge_of_ge ht)
    rw [sub_add_cancel, norm_sub_rev] at h2
    simpa only [sub_eq_add_neg] using h2

/-- Pointwise congruence for `PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.congr {f g : ℝ → E} (hf : IsSlowlyOscillating f) (h : ∀ t, f t = g t) :
    IsSlowlyOscillating g := by
  have heq : f = g := funext h; subst heq; exact hf

/-- Pointwise congruence for `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.congr {f g : ℝ → E} (hf : IsRemotelyAlmostPeriodic f)
    (h : ∀ t, f t = g t) : IsRemotelyAlmostPeriodic g := by
  have heq : f = g := funext h; subst heq; exact hf

/-- Every slowly oscillating function is remotely almost periodic. -/
theorem IsSlowlyOscillating.isRemotelyAlmostPeriodic {f : ℝ → E}
    (hf : IsSlowlyOscillating f) : IsRemotelyAlmostPeriodic f := by
  refine ⟨hf.1, hf.2.1, fun ε hε ↦ ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩⟩⟩
  rw [mem_remoteTranslationSet_iff, (hf.2.2 a).limsup_eq]
  exact hε

end CoreDefs

/-! ### Section 4: Closure Properties of `IsSlowlyOscillating` -/

section SlowlyOscillatingClosure

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Constant functions are slowly oscillating. -/
@[simp] theorem isSlowlyOscillating_const (c : E) :
    IsSlowlyOscillating (fun _ : ℝ ↦ c) := by
  refine ⟨Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl),
    uniformContinuous_const, fun a ↦ ?_⟩
  simpa only [sub_self, norm_zero] using tendsto_const_nhds

/-- Negation preserves `PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.neg {f : ℝ → E} (hf : IsSlowlyOscillating f) :
    IsSlowlyOscillating (-f) := by
  refine ⟨?_, uniformContinuous_neg.comp hf.2.1, fun a ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    exact isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨t, rfl⟩; simpa using hM _ ⟨t, rfl⟩⟩
  · refine (hf.2.2 a).congr fun t ↦ ?_
    simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]

/-- Addition preserves `PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.add {f g : ℝ → E}
    (hf : IsSlowlyOscillating f) (hg : IsSlowlyOscillating g) :
    IsSlowlyOscillating (f + g) := by
  refine ⟨?_, hf.2.1.add hg.2.1, fun a ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hf.1
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hg.1
    refine isBounded_iff_forall_norm_le.2 ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨t, rfl⟩) (hM₂ _ ⟨t, rfl⟩))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (hf.2.2 a).add (hg.2.2 a))
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    calc ‖(f + g) (t + a) - (f + g) t‖
        = ‖(f (t + a) - f t) + (g (t + a) - g t)‖ := by
          simp only [Pi.add_apply]; abel_nf
      _ ≤ ‖f (t + a) - f t‖ + ‖g (t + a) - g t‖ := norm_add_le _ _

/-- Subtraction preserves `PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.sub {f g : ℝ → E}
    (hf : IsSlowlyOscillating f) (hg : IsSlowlyOscillating g) :
    IsSlowlyOscillating (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : ℝ → E} (hf : IsSlowlyOscillating f) :
    IsSlowlyOscillating (c • f) := by
  refine ⟨?_, hf.2.1.const_smul c, fun a ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖c‖ * M, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa only [Pi.smul_apply, norm_smul] using mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩)
      (norm_nonneg c)
  · simpa only [mul_zero] using
      ((hf.2.2 a).const_mul ‖c‖).congr fun t ↦ by simp only [Pi.smul_apply, ← smul_sub, norm_smul]

/-- Time-translation preserves `PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.comp_add_right {f : ℝ → E} (hf : IsSlowlyOscillating f) (h : ℝ) :
    IsSlowlyOscillating (fun t : ℝ ↦ f (t + h)) := by
  refine ⟨hf.1.subset (by rintro _ ⟨t, rfl⟩; exact ⟨t + h, rfl⟩),
    hf.2.1.comp (uniformContinuous_id.add uniformContinuous_const), fun a ↦ ?_⟩
  have hcom : Tendsto (fun t : ℝ ↦ t + h) (atBot ⊔ atTop) (atBot ⊔ atTop) :=
    sup_le
      ((tendsto_atBot_add_const_right (atBot : Filter ℝ) h tendsto_id).mono_right le_sup_left)
      ((tendsto_atTop_add_const_right (atTop : Filter ℝ) h tendsto_id).mono_right le_sup_right)
  exact ((hf.2.2 a).comp hcom).congr fun t ↦ by dsimp only [_root_.Function.comp_apply]; ring_nf

/-- Time-reflection preserves `PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.comp_neg {f : ℝ → E} (hf : IsSlowlyOscillating f) :
    IsSlowlyOscillating (fun t : ℝ ↦ f (-t)) := by
  refine ⟨hf.1.subset (by rintro _ ⟨t, rfl⟩; exact ⟨-t, rfl⟩),
    hf.2.1.comp uniformContinuous_neg, fun a ↦ ?_⟩
  have hcom : Tendsto (fun t : ℝ ↦ -t - a) (atBot ⊔ atTop) (atBot ⊔ atTop) := by
    rw [Tendsto, Filter.map_sup]
    refine sup_le ?_ ?_
    · exact ((tendsto_atTop_add_const_right (atBot : Filter ℝ) (-a)
        tendsto_neg_atBot_atTop).congr (fun _ ↦ (sub_eq_add_neg _ _).symm)).mono_right
        le_sup_right
    · exact ((tendsto_atBot_add_const_right (atTop : Filter ℝ) (-a)
        tendsto_neg_atTop_atBot).congr (fun _ ↦ (sub_eq_add_neg _ _).symm)).mono_right
        le_sup_left
  exact ((hf.2.2 a).comp hcom).congr fun t ↦ by
    dsimp only [_root_.Function.comp_apply]
    rw [show -t - a + a = -t by ring, show -(t + a) = -t - a by ring, norm_sub_rev]

/-- Post-composition by a continuous linear map preserves
`PaperLib.Function.IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.continuousLinearMap_comp [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {f : ℝ → E}
    (hf : IsSlowlyOscillating f) :
    IsSlowlyOscillating (L ∘ f) := by
  refine ⟨?_, L.uniformContinuous.comp hf.2.1, fun a ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖L‖ * M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩) (norm_nonneg L))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (hf.2.2 a).const_mul ‖L‖)
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    simpa only [_root_.Function.comp_apply, ← map_sub] using L.le_opNorm (f (t + a) - f t)

/-- Uniform limits of slowly oscillating functions are slowly oscillating. -/
theorem IsSlowlyOscillating.of_tendstoUniformly {ι : Type*} {p : Filter ι} [NeBot p]
    {F : ι → ℝ → E} {f : ℝ → E} (hF : ∀ᶠ i in p, IsSlowlyOscillating (F i))
    (hunif : TendstoUniformly F f p) : IsSlowlyOscillating f := by
  have hunif_m := Metric.tendstoUniformly_iff.1 hunif
  refine ⟨?_, hunif.uniformContinuous (hF.mono fun _ hi ↦ hi.2.1).frequently, fun a ↦ ?_⟩
  · obtain ⟨i, hi, hdist⟩ := (hF.and (hunif_m 1 one_pos)).exists
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hi.1
    refine isBounded_iff_forall_norm_le.2 ⟨M + 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    calc ‖f t‖ ≤ ‖f t - F i t‖ + ‖F i t‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M := add_le_add (by simpa only [dist_eq_norm] using (hdist t).le)
          (hM _ ⟨t, rfl⟩)
      _ = M + 1 := add_comm _ _
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨i, hi, hdist⟩ := (hF.and (hunif_m (ε / 3) (by positivity))).exists
    have hFi := Metric.tendsto_nhds.1 (hi.2.2 a) (ε / 3) (by positivity)
    filter_upwards [hFi] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at ht ⊢
    have hd1 : ‖f (t + a) - F i (t + a)‖ < ε / 3 := by
      simpa only [dist_eq_norm] using hdist (t + a)
    have hd2 : ‖F i t - f t‖ < ε / 3 := by
      simpa only [dist_comm, dist_eq_norm] using hdist t
    calc ‖f (t + a) - f t‖
        ≤ ‖f (t + a) - F i (t + a)‖ + ‖F i (t + a) - F i t‖ + ‖F i t - f t‖ :=
          norm_sub_three_le _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

end SlowlyOscillatingClosure

end PaperLib.Function

/-! ### Section 5: Bohr Almost-Periodic Functions and Elementary Pigeonhole -/

namespace PaperLib.ODE

open _root_.ODE

variable {E : Type*} [NormedAddCommGroup E]

private lemma isBohrAlmostPeriodic_uniformContinuous {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) :
    UniformContinuous f := by
  rw [isBohrAlmostPeriodic_iff] at hf
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨L, _hL, hrel⟩ := hf.2 (ε / 4) (by positivity)
  have hucOn := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := L + 1)).uniformContinuousOn_of_continuous
      hf.1.continuousOn)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hucOn (ε / 4) (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun {x y} hxy ↦ ?_⟩
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hdist⟩ := hrel (-x)
  have hxτ : x + τ ∈ Set.Icc (-1 : ℝ) (L + 1) := ⟨by linarith, by linarith⟩
  have hxy_abs : |x - y| < 1 := by
    simpa only [Real.dist_eq] using hxy.trans_le (min_le_right _ _)
  have hyτ : y + τ ∈ Set.Icc (-1 : ℝ) (L + 1) :=
    ⟨by linarith [abs_lt.1 hxy_abs], by linarith [abs_lt.1 hxy_abs]⟩
  have hdist_shift : dist (x + τ) (y + τ) < δ₁ := by
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hxy.trans_le (min_le_left _ _)
  have h1 : ‖f x - f (x + τ)‖ ≤ ε / 4 := by rw [norm_sub_rev]; exact hdist x
  have h2 : ‖f (x + τ) - f (y + τ)‖ < ε / 4 := by
    simpa only [dist_eq_norm] using hδ₁_spec (x + τ) hxτ (y + τ) hyτ hdist_shift
  have h3 : ‖f (y + τ) - f y‖ ≤ ε / 4 := hdist y
  calc dist (f x) (f y)
      = ‖f x - f y‖ := dist_eq_norm _ _
    _ ≤ ‖f x - f (x + τ)‖ + ‖f (x + τ) - f (y + τ)‖ + ‖f (y + τ) - f y‖ :=
        norm_sub_three_le _ _ _ _
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

/-- Every Bohr almost-periodic function is remotely almost periodic. -/
theorem IsBohrAlmostPeriodic.isRemotelyAlmostPeriodic {f : ℝ → E}
    (hf : IsBohrAlmostPeriodic f) : PaperLib.Function.IsRemotelyAlmostPeriodic f := by
  have hbdd := hf.isBounded_range
  have huc := isBohrAlmostPeriodic_uniformContinuous hf
  rw [isBohrAlmostPeriodic_iff] at hf
  refine ⟨hbdd, huc, fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, hrel⟩ := hf.2 (ε / 2) (half_pos hε)
  refine ⟨L, hL, fun a ↦ ?_⟩
  obtain ⟨τ, hτ, hdist⟩ := hrel a
  exact ⟨τ, hτ, (PaperLib.Filter.limsup_norm_sub_le_of_forall hdist).trans_lt (half_lt_self hε)⟩

end PaperLib.ODE

namespace PaperLib

section PigeonholeHelpers

private lemma exists_nat_inv_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / N < δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  exact ⟨N + 1, Nat.succ_pos N, by simpa using hN⟩

private lemma exists_finite_bin_cover {N : ℕ} (hN : 0 < N) {A : ℝ → Prop} {g : ℝ → ℝ}
    (hg_mem : ∀ x, A x → g x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (U : ℕ) (pick : Fin N → ℝ),
      (∀ k : Fin N, (∃ x, A x ∧ ⌊g x * N⌋₊ = k.1) → A (pick k) ∧ ⌊g (pick k) * N⌋₊ = k.1) ∧
      (∀ k : Fin N, |pick k| ≤ U) ∧
      ∀ x : ℝ, A x → ∃ k : Fin N, A (pick k) ∧ |g x - g (pick k)| ≤ 1 / (N : ℝ) := by
  classical
  let hasBin (k : Fin N) : Prop := ∃ x, A x ∧ ⌊g x * N⌋₊ = k.1
  let pick : Fin N → ℝ := fun k ↦ if h : hasBin k then Classical.choose h else 0
  have hpick_spec : ∀ k : Fin N, hasBin k → A (pick k) ∧ ⌊g (pick k) * N⌋₊ = k.1 := by
    intro k hk
    dsimp only [pick]
    split_ifs
    exact Classical.choose_spec hk
  let U : ℕ := Finset.univ.sup (fun k : Fin N ↦ ⌈|pick k|⌉₊)
  have hU : ∀ k : Fin N, |pick k| ≤ (U : ℝ) := fun k ↦
    (Nat.le_ceil |pick k|).trans
      (Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin N ↦ ⌈|pick j|⌉₊) (Finset.mem_univ k)))
  refine ⟨U, pick, hpick_spec, hU, fun x hx ↦ ?_⟩
  have hgx := hg_mem x hx
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt_N : ⌊g x * N⌋₊ < N := by
    rw [Nat.floor_lt (mul_nonneg hgx.1 hNpos.le)]
    nlinarith [hgx.2]
  let k : Fin N := ⟨⌊g x * N⌋₊, hlt_N⟩
  have hk : hasBin k := ⟨x, hx, rfl⟩
  obtain ⟨hpA, hpk⟩ := hpick_spec k hk
  refine ⟨k, hpA, ?_⟩
  have hgp := hg_mem (pick k) hpA
  have hx_lo : (k.1 : ℝ) ≤ g x * N := Nat.floor_le (mul_nonneg hgx.1 hNpos.le)
  have hx_hi : g x * N < (k.1 : ℝ) + 1 := Nat.lt_floor_add_one (g x * N)
  have hp_lo : (k.1 : ℝ) ≤ g (pick k) * N := by
    simpa only [hpk] using Nat.floor_le (mul_nonneg hgp.1 hNpos.le)
  have hp_hi : g (pick k) * N < (k.1 : ℝ) + 1 := by
    simpa only [hpk] using Nat.lt_floor_add_one (g (pick k) * N)
  have hmul : |(g x - g (pick k)) * N| ≤ 1 := by
    rw [sub_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hNpos] at hmul
  exact (le_div_iff₀ hNpos).2 hmul

private lemma norm_sub_translate_diff_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (τ₁ u r t : ℝ) :
    ‖f (t + (τ₁ - u + r)) - f t‖ ≤
      ‖f (t + (τ₁ - u) + r) - f (t + (τ₁ - u))‖ +
      ‖f ((t - u) + τ₁) - f (t - u)‖ +
      ‖f ((t - u) + u) - f (t - u)‖ := by
  have h1 : t + (τ₁ - u + r) = t + (τ₁ - u) + r := by ring
  have h2 : t + (τ₁ - u) = (t - u) + τ₁ := by ring
  have h3 : (t - u) + u = t := by ring
  rw [h1]
  calc ‖f (t + (τ₁ - u) + r) - f t‖
      ≤ ‖f (t + (τ₁ - u) + r) - f (t + (τ₁ - u))‖ +
        ‖f (t + (τ₁ - u)) - f (t - u)‖ + ‖f (t - u) - f t‖ :=
          norm_sub_three_le _ _ _ _
    _ = ‖f (t + (τ₁ - u) + r) - f (t + (τ₁ - u))‖ +
        ‖f ((t - u) + τ₁) - f (t - u)‖ + ‖f ((t - u) + u) - f (t - u)‖ := by
          rw [h2, norm_sub_rev (f (t - u)) (f t), h3]

end PigeonholeHelpers

end PaperLib

namespace PaperLib.ODE

open _root_.ODE

variable {E : Type*} [NormedAddCommGroup E]

/-- For every Bohr almost-periodic function `f : ℝ → E` and `ε > 0`, the set of integer
`ε`-almost periods `{τ : ℤ | ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ ε}` is relatively dense in `ℤ`. -/
theorem IsBohrAlmostPeriodic.isRelativelyDenseInt_period_set {f : ℝ → E}
    (hf : IsBohrAlmostPeriodic f) {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseInt {τ : ℤ | ∀ t : ℝ, ‖f (t + (τ : ℝ)) - f t‖ ≤ ε} := by
  obtain ⟨δ, hδ, hδ_uc⟩ :=
    Metric.uniformContinuous_iff.1 (isBohrAlmostPeriodic_uniformContinuous hf) (ε / 3)
      (by positivity)
  rw [isBohrAlmostPeriodic_iff] at hf
  obtain ⟨N, hN, hN_lt⟩ := exists_nat_inv_lt hδ
  obtain ⟨L, _hL, hrel⟩ := hf.2 (ε / 3) (by positivity)
  let A (x : ℝ) : Prop := ∀ t : ℝ, ‖f (t + x) - f t‖ ≤ ε / 3
  obtain ⟨U, pick, _, hU, hcover⟩ := exists_finite_bin_cover hN
    (A := A) (g := Int.fract) (fun x _ ↦ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
  refine ⟨max 1 (⌈L⌉ + 2 * (U : ℤ) + 1), by omega, fun a ↦ ?_⟩
  obtain ⟨τ₀, ⟨hτ₀1, hτ₀2⟩, hτ₀A⟩ := hrel ((a : ℝ) + (U : ℝ))
  obtain ⟨k, hpkA, hfrac⟩ := hcover τ₀ hτ₀A
  let u := pick k
  let n : ℤ := ⌊τ₀⌋ - ⌊u⌋
  have hu_abs : |u| ≤ (U : ℝ) := hU k
  have hfloor_u_le : (⌊u⌋ : ℝ) ≤ (U : ℝ) :=
    (Int.floor_le u).trans (le_trans (le_abs_self u) hu_abs)
  have hfloor_u_ge : -(U : ℝ) - 1 < (⌊u⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one u, (abs_le.1 hu_abs).1]
  have hfloor_u_leZ : ⌊u⌋ ≤ (U : ℤ) := by exact_mod_cast hfloor_u_le
  have hfloor_u_geZ : -(U : ℤ) ≤ ⌊u⌋ := by
    have hlt : -(U : ℤ) - 1 < ⌊u⌋ := by exact_mod_cast hfloor_u_ge
    omega
  have hfloor_τ_ge : a + (U : ℤ) ≤ ⌊τ₀⌋ := by
    have hcast : ((a + (U : ℤ) : ℤ) : ℝ) ≤ τ₀ := by simpa using hτ₀1
    exact Int.le_floor.mpr hcast
  have hfloor_τ_le : ⌊τ₀⌋ ≤ a + (U : ℤ) + ⌈L⌉ := by
    have hle : (⌊τ₀⌋ : ℝ) ≤ ((a + (U : ℤ) + ⌈L⌉ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le τ₀, Int.le_ceil L]
    exact_mod_cast hle
  refine ⟨n, ⟨by dsimp only [n]; omega, ?_⟩, fun t ↦ ?_⟩
  · dsimp only [n]
    have hmax : ⌈L⌉ + 2 * (U : ℤ) + 1 ≤ max 1 (⌈L⌉ + 2 * (U : ℤ) + 1) := le_max_right _ _
    omega
  · let r : ℝ := -(Int.fract τ₀ - Int.fract u)
    have hr_abs : |r| < δ := by
      simpa only [r, abs_neg] using hfrac.trans_lt hN_lt
    have hn_eq : (n : ℝ) = τ₀ - u + r := by
      simp only [n, r, Int.cast_sub, Int.fract]
      ring
    rw [hn_eq]
    have huc_step : ‖f (t + (τ₀ - u) + r) - f (t + (τ₀ - u))‖ < ε / 3 := by
      rw [← dist_eq_norm]
      refine hδ_uc ?_
      simpa only [Real.dist_eq, add_sub_cancel_left] using hr_abs
    calc ‖f (t + (τ₀ - u + r)) - f t‖
        ≤ ‖f (t + (τ₀ - u) + r) - f (t + (τ₀ - u))‖ +
          ‖f ((t - u) + τ₀) - f (t - u)‖ + ‖f ((t - u) + u) - f (t - u)‖ :=
          norm_sub_translate_diff_le τ₀ u r t
      _ ≤ ε / 3 + ε / 3 + ε / 3 :=
          add_le_add (add_le_add huc_step.le (hτ₀A (t - u))) (hpkA (t - u))
      _ = ε := by ring

end PaperLib.ODE

namespace PaperLib.Function

section CommonRemoteTranslation

/-- **Bohr-style finite-difference pigeonhole theorem for `RAP`**: if `f : ℝ → E₁` and
`g : ℝ → E₂` are remotely almost periodic, then for every `ε > 0` their common remote
`ε`-translation set `remoteTranslationSet f ε ∩ remoteTranslationSet g ε` is relatively dense. -/
theorem IsRemotelyAlmostPeriodic.isRelativelyDenseReal_inter_remoteTranslationSet
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : ℝ → E₁} {g : ℝ → E₂} (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g)
    {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseReal (remoteTranslationSet f ε ∩ remoteTranslationSet g ε) := by
  classical
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.1 hg.2.1 (ε / 4) (by positivity)
  obtain ⟨L₁, hL₁, hrel₁⟩ := hf.2.2 (ε / 3) (by positivity)
  obtain ⟨L₂, _hL₂, hrel₂⟩ := hg.2.2 (ε / 3) (by positivity)
  let L : ℝ := max L₁ L₂
  have : 0 < L := lt_max_iff.mpr (Or.inl hL₁)
  obtain ⟨N, hN, hN_lt⟩ := exists_nat_inv_lt (div_pos hδ (by positivity : (0 : ℝ) < 2 * L))
  let cell (d : ℝ) : ℕ := ⌊(d + L) / (2 * L) * N⌋₊
  let hasCell (k : Fin (N + 1)) : Prop :=
    ∃ p : ℝ × ℝ, p.1 ∈ remoteTranslationSet f (ε / 3) ∧
      p.2 ∈ remoteTranslationSet g (ε / 3) ∧ p.1 - p.2 ∈ Set.Icc (-L) L ∧ cell (p.1 - p.2) = k.1
  let pick : Fin (N + 1) → ℝ × ℝ := fun k ↦
    if h : hasCell k then Classical.choose h else (0, 0)
  have hpick_spec : ∀ k : Fin (N + 1), hasCell k →
      (pick k).1 ∈ remoteTranslationSet f (ε / 3) ∧
      (pick k).2 ∈ remoteTranslationSet g (ε / 3) ∧
      (pick k).1 - (pick k).2 ∈ Set.Icc (-L) L ∧
      cell ((pick k).1 - (pick k).2) = k.1 := by
    intro k hk
    dsimp only [pick]
    split_ifs
    exact Classical.choose_spec hk
  let U : ℕ := Finset.univ.sup (fun k : Fin (N + 1) ↦ ⌈|(pick k).1|⌉₊)
  have hU_spec : ∀ k : Fin (N + 1), |(pick k).1| ≤ (U : ℝ) := fun k ↦
    (Nat.le_ceil |(pick k).1|).trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun j : Fin (N + 1) ↦ ⌈|(pick j).1|⌉₊) (Finset.mem_univ k)))
  refine ⟨L + 2 * (U : ℝ), by positivity, fun a ↦ ?_⟩
  obtain ⟨τ₁, ⟨hτ₁1, hτ₁2⟩, hτ₁_mem⟩ := hrel₁ (a + (U : ℝ))
  obtain ⟨τ₂, ⟨hτ₂1, hτ₂2⟩, hτ₂_mem⟩ := hrel₂ (a + (U : ℝ))
  have hτ₁_Icc : τ₁ ∈ Set.Icc (a + (U : ℝ)) (a + (U : ℝ) + L) :=
    ⟨hτ₁1, hτ₁2.trans (by linarith [le_max_left L₁ L₂])⟩
  have hτ₂_Icc : τ₂ ∈ Set.Icc (a + (U : ℝ)) (a + (U : ℝ) + L) :=
    ⟨hτ₂1, hτ₂2.trans (by linarith [le_max_right L₁ L₂])⟩
  have hdiff_Icc : τ₁ - τ₂ ∈ Set.Icc (-L) L :=
    ⟨by linarith [hτ₁_Icc.1, hτ₂_Icc.2], by linarith [hτ₁_Icc.2, hτ₂_Icc.1]⟩
  have hcell_lt : cell (τ₁ - τ₂) < N + 1 := by
    have hnum_le : (τ₁ - τ₂ + L) / (2 * L) * N ≤ N := by
      have h1 : (τ₁ - τ₂ + L) / (2 * L) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith [hdiff_Icc.2])
      calc (τ₁ - τ₂ + L) / (2 * L) * N ≤ 1 * N :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
        _ = N := one_mul _
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le hnum_le)
  let k : Fin (N + 1) := ⟨cell (τ₁ - τ₂), hcell_lt⟩
  have hk : hasCell k := ⟨(τ₁, τ₂), hτ₁_mem, hτ₂_mem, hdiff_Icc, rfl⟩
  obtain ⟨hu_mem, hv_mem, huv_Icc, hcell_eq⟩ := hpick_spec k hk
  let u := (pick k).1
  let v := (pick k).2
  let τ : ℝ := τ₁ - u
  have hu_bound : |u| ≤ (U : ℝ) := hU_spec k
  refine ⟨τ, ⟨by linarith [hτ₁_Icc.1, (abs_le.1 hu_bound).2],
    by linarith [hτ₁_Icc.2, (abs_le.1 hu_bound).1]⟩, ?_⟩
  rw [Set.mem_inter_iff, mem_remoteTranslationSet_iff, mem_remoteTranslationSet_iff,
    PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1,
    PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hg.1]
  have hτ₁_lt := (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 τ₁ (ε / 3)).1
    (mem_remoteTranslationSet_iff.1 hτ₁_mem)
  have hu_lt := (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 u (ε / 3)).1
    (mem_remoteTranslationSet_iff.1 hu_mem)
  obtain ⟨η₁, hη₁, R₁, hR₁⟩ := hτ₁_lt
  obtain ⟨ηᵤ, hηᵤ, Rᵤ, hRᵤ⟩ := hu_lt
  have hτ₂_lt := (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hg.1 τ₂ (ε / 3)).1
    (mem_remoteTranslationSet_iff.1 hτ₂_mem)
  have hv_lt := (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hg.1 v (ε / 3)).1
    (mem_remoteTranslationSet_iff.1 hv_mem)
  obtain ⟨η₂, hη₂, R₂, hR₂⟩ := hτ₂_lt
  obtain ⟨ηᵥ, hηᵥ, Rᵥ, hRᵥ⟩ := hv_lt
  refine ⟨⟨η₁ + ηᵤ, by linarith, max R₁ Rᵤ + |u|, fun t ht ↦ ?_⟩,
    ⟨ε / 4 + η₂ + ηᵥ, by linarith, max R₂ Rᵥ + |v|, fun t ht ↦ ?_⟩⟩
  · have h_abs_tu : max R₁ Rᵤ ≤ |t - u| := abs_sub_shift_ge_of_ge ht
    have h_f := norm_sub_translate_diff_le (f := f) τ₁ u 0 t
    simp only [add_zero, sub_self, norm_zero, zero_add] at h_f
    exact h_f.trans (add_le_add (hR₁ (t - u) ((le_max_left R₁ Rᵤ).trans h_abs_tu))
      (hRᵤ (t - u) ((le_max_right R₁ Rᵤ).trans h_abs_tu)))
  · let r : ℝ := (τ₁ - τ₂) - (u - v)
    have hr_abs : |r| < δ := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have h1_nonneg : 0 ≤ (τ₁ - τ₂ + L) / (2 * L) * N := by
        have : 0 ≤ τ₁ - τ₂ + L := by linarith [hdiff_Icc.1]
        positivity
      have h2_nonneg : 0 ≤ (u - v + L) / (2 * L) * N := by
        have : 0 ≤ u - v + L := by linarith [huv_Icc.1]
        positivity
      have ha1 : (k.1 : ℝ) ≤ (τ₁ - τ₂ + L) / (2 * L) * N := Nat.floor_le h1_nonneg
      have ha2 : (τ₁ - τ₂ + L) / (2 * L) * N < (k.1 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hcell_val : cell (u - v) = k.1 := hcell_eq
      have hb1 : (k.1 : ℝ) ≤ (u - v + L) / (2 * L) * N := by
        rw [← hcell_val]
        exact Nat.floor_le h2_nonneg
      have hb2 : (u - v + L) / (2 * L) * N < (k.1 : ℝ) + 1 := by
        rw [← hcell_val]
        exact Nat.lt_floor_add_one _
      have hscaled : |r| / (2 * L) * N < 1 := by
        have heq : r / (2 * L) * N =
            (τ₁ - τ₂ + L) / (2 * L) * N - (u - v + L) / (2 * L) * N := by
          dsimp only [r]; ring
        have h_ab : |r / (2 * L) * N| < 1 := heq ▸ abs_lt.2 ⟨by linarith, by linarith⟩
        rwa [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * L), abs_of_pos hNpos] at h_ab
      have hr_le : |r| < 2 * L / N := by
        have hscaled' : |r| / (2 * L) < 1 / (N : ℝ) := by
          rw [lt_div_iff₀ hNpos]
          simpa only [one_mul] using hscaled
        have h1 : |r| < (1 / (N : ℝ)) * (2 * L) :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)).1 hscaled'
        linarith [show (1 / (N : ℝ)) * (2 * L) = 2 * L / N by ring]
      have hdiv : 2 * L / (N : ℝ) = (2 * L) * (1 / (N : ℝ)) := by ring
      have h2L_lt : (2 * L) * (1 / (N : ℝ)) < (2 * L) * (δ / (2 * L)) :=
        mul_lt_mul_of_pos_left hN_lt (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at h2L_lt
      exact hr_le.trans (hdiv ▸ h2L_lt)
    have hτ_eq : τ = τ₂ - v + r := by dsimp only [τ, r]; ring
    have huc_step : ‖g (t + (τ₂ - v) + r) - g (t + (τ₂ - v))‖ < ε / 4 := by
      rw [← dist_eq_norm]
      refine hδ_uc ?_
      simpa only [Real.dist_eq, add_sub_cancel_left] using hr_abs
    have h_abs_tv : max R₂ Rᵥ ≤ |t - v| := abs_sub_shift_ge_of_ge ht
    rw [hτ_eq]
    exact (norm_sub_translate_diff_le (f := g) τ₂ v r t).trans
      (add_le_add (add_le_add huc_step.le (hR₂ (t - v) ((le_max_left R₂ Rᵥ).trans h_abs_tv)))
        (hRᵥ (t - v) ((le_max_right R₂ Rᵥ).trans h_abs_tv)))

/-- Pairing two remotely almost periodic functions yields a remotely almost periodic function into
the product space `E₁ × E₂`. -/
theorem IsRemotelyAlmostPeriodic.prodMk {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : ℝ → E₁} {g : ℝ → E₂} (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (fun t ↦ (f t, g t)) := by
  refine ⟨?_, hf.2.1.prodMk hg.2.1, fun ε hε ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hf.1
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hg.1
    refine isBounded_iff_forall_norm_le.2 ⟨max M₁ M₂, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact max_le ((hM₁ _ ⟨t, rfl⟩).trans (le_max_left _ _))
      ((hM₂ _ ⟨t, rfl⟩).trans (le_max_right _ _))
  · refine (hf.isRelativelyDenseReal_inter_remoteTranslationSet hg hε).mono fun τ hτ ↦ ?_
    obtain ⟨hτf, hτg⟩ := hτ
    rw [mem_remoteTranslationSet_iff]
    have hmax : (fun t : ℝ ↦ ‖(f (t + τ), g (t + τ)) - (f t, g t)‖) =
        fun t : ℝ ↦ max ‖f (t + τ) - f t‖ ‖g (t + τ) - g t‖ := by
      ext t; rfl
    rw [hmax, limsup_max (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
      (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
      (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hf.1 τ)
      (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hg.1 τ)]
    exact max_lt (mem_remoteTranslationSet_iff.1 hτf) (mem_remoteTranslationSet_iff.1 hτg)

private lemma isRelativelyDenseReal_iInter_remoteTranslationSet_aux
    {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (F : ι → ℝ → E) (hF : ∀ i ∈ s, IsRemotelyAlmostPeriodic (F i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ → (s → E)),
      IsRemotelyAlmostPeriodic G ∧
      remoteTranslationSet G ε = ⋂ i ∈ s, remoteTranslationSet (F i) ε := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ _ ↦ (0 : E), ?_, ?_⟩
    · refine ⟨Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl),
        uniformContinuous_const, fun δ hδ ↦ ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩⟩⟩
      simpa only [mem_remoteTranslationSet_iff, sub_self, norm_zero, limsup_const] using hδ
    · ext τ
      simp only [mem_remoteTranslationSet_iff, sub_self, norm_zero, limsup_const,
        Finset.notMem_empty, iInter_of_empty, iInter_univ, mem_univ, iff_true]
      exact hε
  | @insert a s' ha ih =>
    have ha_rap : IsRemotelyAlmostPeriodic (F a) := hF a (Finset.mem_insert_self a s')
    have hs'_rap : ∀ i ∈ s', IsRemotelyAlmostPeriodic (F i) :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨G', hG'_rap, hG'_set⟩ := ih hs'_rap
    let G : ℝ → (↥(insert a s') → E) := fun t j ↦
      if h : j.1 ∈ s' then G' t ⟨j.1, h⟩ else F a t
    have hG_at : ∀ (t : ℝ) (j : ↥(insert a s')) (hjs : j.1 ∈ s'), G t j = G' t ⟨j.1, hjs⟩ := by
      intro t j hjs
      dsimp only [G]
      split_ifs
      rfl
    have hG_at_not : ∀ (t : ℝ) (j : ↥(insert a s')) (_hjs : j.1 ∉ s'), G t j = F a t := by
      intro t j hjs
      dsimp only [G]
      split_ifs
      rfl
    have hG_bdd : Bornology.IsBounded (Set.range G) := by
      obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 ha_rap.1
      obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hG'_rap.1
      refine isBounded_iff_forall_norm_le.2 ⟨max (max M₁ M₂) 0, ?_⟩
      rintro _ ⟨t, rfl⟩
      rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      rintro ⟨j, hj⟩
      by_cases hjs : j ∈ s'
      · rw [hG_at t ⟨j, hj⟩ hjs]
        exact ((norm_le_pi_norm (G' t) ⟨j, hjs⟩).trans (hM₂ _ ⟨t, rfl⟩)).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hG_at_not t ⟨j, hj⟩ hjs]
        exact (hM₁ _ ⟨t, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hG_uc : UniformContinuous G := by
      refine uniformContinuous_pi.2 fun ⟨j, hj⟩ ↦ ?_
      by_cases hjs : j ∈ s'
      · have hproj : (fun t ↦ G t ⟨j, hj⟩) = (fun t ↦ G' t ⟨j, hjs⟩) :=
          funext fun t ↦ hG_at t ⟨j, hj⟩ hjs
        rw [hproj]
        exact (uniformContinuous_pi.1 hG'_rap.2.1) ⟨j, hjs⟩
      · have hproj : (fun t ↦ G t ⟨j, hj⟩) = F a :=
          funext fun t ↦ hG_at_not t ⟨j, hj⟩ hjs
        rw [hproj]
        exact ha_rap.2.1
    have hG_trans : ∀ τ : ℝ,
        (fun t : ℝ ↦ ‖G (t + τ) - G t‖) =
          fun t : ℝ ↦ max ‖F a (t + τ) - F a t‖ ‖G' (t + τ) - G' t‖ := by
      intro τ; ext t
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))]
        rintro ⟨j, hj⟩
        by_cases hjs : j ∈ s'
        · simp only [Pi.sub_apply, hG_at (t + τ) ⟨j, hj⟩ hjs, hG_at t ⟨j, hj⟩ hjs]
          exact (norm_le_pi_norm (G' (t + τ) - G' t) ⟨j, hjs⟩).trans (le_max_right _ _)
        · simp only [Pi.sub_apply, hG_at_not (t + τ) ⟨j, hj⟩ hjs, hG_at_not t ⟨j, hj⟩ hjs]
          exact le_max_left _ _
      · refine max_le ?_ ?_
        · have hle := norm_le_pi_norm (G (t + τ) - G t) ⟨a, Finset.mem_insert_self a s'⟩
          simpa only [Pi.sub_apply, hG_at_not (t + τ) ⟨a, Finset.mem_insert_self a s'⟩ ha,
            hG_at_not t ⟨a, Finset.mem_insert_self a s'⟩ ha] using hle
        · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          rintro ⟨j, hjs⟩
          have hj_ins : j ∈ insert a s' := Finset.mem_insert_of_mem hjs
          have hle := norm_le_pi_norm (G (t + τ) - G t) ⟨j, hj_ins⟩
          simpa only [Pi.sub_apply, hG_at (t + τ) ⟨j, hj_ins⟩ hjs,
            hG_at t ⟨j, hj_ins⟩ hjs] using hle
    have hG_set : remoteTranslationSet G ε = ⋂ i ∈ insert a s', remoteTranslationSet (F i) ε := by
      ext τ
      rw [mem_remoteTranslationSet_iff, hG_trans τ, limsup_max
        (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
        (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
        (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd ha_rap.1 τ)
        (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hG'_rap.1 τ),
        max_lt_iff, ← mem_remoteTranslationSet_iff, ← mem_remoteTranslationSet_iff, hG'_set]
      simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff]
    refine ⟨G, ⟨hG_bdd, hG_uc, fun δ hδ ↦ ?_⟩, hG_set⟩
    refine (ha_rap.isRelativelyDenseReal_inter_remoteTranslationSet hG'_rap hδ).mono fun τ hτ ↦ ?_
    obtain ⟨hτa, hτG'⟩ := hτ
    rw [mem_remoteTranslationSet_iff, hG_trans τ, limsup_max
      (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
      (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
      (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd ha_rap.1 τ)
      (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hG'_rap.1 τ)]
    exact max_lt (mem_remoteTranslationSet_iff.1 hτa) (mem_remoteTranslationSet_iff.1 hτG')

/-- Any finite family of remotely almost periodic functions shares a relatively dense set of
common remote `ε`-translation numbers for every `ε > 0`. -/
theorem IsRemotelyAlmostPeriodic.isRelativelyDenseReal_iInter_remoteTranslationSet
    {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (F : ι → ℝ → E)
    (hF : ∀ i ∈ s, IsRemotelyAlmostPeriodic (F i)) {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseReal (⋂ i ∈ s, remoteTranslationSet (F i) ε) := by
  obtain ⟨G, hG, hG_eq⟩ := isRelativelyDenseReal_iInter_remoteTranslationSet_aux s F hF hε
  rw [← hG_eq]
  exact hG.2.2 ε hε

/-- For any remotely almost periodic function `f : ℝ → E` and `ε > 0`, the set of integer remote
`ε`-translation numbers `{τ : ℤ | (τ : ℝ) ∈ remoteTranslationSet f ε}` is relatively dense
in `ℤ`. -/
theorem IsRemotelyAlmostPeriodic.isRelativelyDenseInt_preimage_remoteTranslationSet
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f)
    {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseInt {τ : ℤ | (τ : ℝ) ∈ remoteTranslationSet f ε} := by
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.1 hf.2.1 (ε / 4) (by positivity)
  obtain ⟨N, hN, hN_lt⟩ := exists_nat_inv_lt hδ
  obtain ⟨L, _hL, hrel⟩ := hf.2.2 (ε / 3) (by positivity)
  let A (x : ℝ) : Prop := x ∈ remoteTranslationSet f (ε / 3)
  obtain ⟨U, pick, _, hU, hcover⟩ := exists_finite_bin_cover hN
    (A := A) (g := Int.fract) (fun x _ ↦ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
  refine ⟨max 1 (⌈L⌉ + 2 * (U : ℤ) + 1), by omega, fun a ↦ ?_⟩
  obtain ⟨τ₀, ⟨hτ₀1, hτ₀2⟩, hτ₀A⟩ := hrel ((a : ℝ) + (U : ℝ))
  obtain ⟨k, hpkA, hfrac⟩ := hcover τ₀ hτ₀A
  let u := pick k
  let n : ℤ := ⌊τ₀⌋ - ⌊u⌋
  have hu_abs : |u| ≤ (U : ℝ) := hU k
  have hfloor_u_le : (⌊u⌋ : ℝ) ≤ (U : ℝ) :=
    (Int.floor_le u).trans (le_trans (le_abs_self u) hu_abs)
  have hfloor_u_ge : -(U : ℝ) - 1 < (⌊u⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one u, (abs_le.1 hu_abs).1]
  have hfloor_u_leZ : ⌊u⌋ ≤ (U : ℤ) := by exact_mod_cast hfloor_u_le
  have hfloor_u_geZ : -(U : ℤ) ≤ ⌊u⌋ := by
    have hlt : -(U : ℤ) - 1 < ⌊u⌋ := by exact_mod_cast hfloor_u_ge
    omega
  have hfloor_τ_ge : a + (U : ℤ) ≤ ⌊τ₀⌋ := by
    have hcast : ((a + (U : ℤ) : ℤ) : ℝ) ≤ τ₀ := by simpa using hτ₀1
    exact Int.le_floor.mpr hcast
  have hfloor_τ_le : ⌊τ₀⌋ ≤ a + (U : ℤ) + ⌈L⌉ := by
    have hle : (⌊τ₀⌋ : ℝ) ≤ ((a + (U : ℤ) + ⌈L⌉ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le τ₀, Int.le_ceil L]
    exact_mod_cast hle
  refine ⟨n, ⟨by dsimp only [n]; omega, ?_⟩, ?_⟩
  · dsimp only [n]
    have hmax : ⌈L⌉ + 2 * (U : ℤ) + 1 ≤ max 1 (⌈L⌉ + 2 * (U : ℤ) + 1) := le_max_right _ _
    omega
  · simp only [Set.mem_ofPred_eq, mem_remoteTranslationSet_iff,
      PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1]
    obtain ⟨η₀, hη₀, R₀, hR₀⟩ :=
      (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 τ₀ (ε / 3)).1
        (mem_remoteTranslationSet_iff.1 hτ₀A)
    obtain ⟨ηᵤ, hηᵤ, Rᵤ, hRᵤ⟩ :=
      (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 u (ε / 3)).1
        (mem_remoteTranslationSet_iff.1 hpkA)
    let r : ℝ := -(Int.fract τ₀ - Int.fract u)
    have hr_abs : |r| < δ := by
      simpa only [r, abs_neg] using hfrac.trans_lt hN_lt
    have hn_eq : (n : ℝ) = τ₀ - u + r := by
      simp only [n, r, Int.cast_sub, Int.fract]
      ring
    refine ⟨ε / 4 + η₀ + ηᵤ, by linarith, max R₀ Rᵤ + |u|, fun t ht ↦ ?_⟩
    rw [hn_eq]
    have huc_step : ‖f (t + (τ₀ - u) + r) - f (t + (τ₀ - u))‖ < ε / 4 := by
      rw [← dist_eq_norm]
      refine hδ_uc ?_
      simpa only [Real.dist_eq, add_sub_cancel_left] using hr_abs
    have h_abs_tu : max R₀ Rᵤ ≤ |t - u| := abs_sub_shift_ge_of_ge ht
    exact (norm_sub_translate_diff_le (f := f) τ₀ u r t).trans
      (add_le_add (add_le_add huc_step.le (hR₀ (t - u) ((le_max_left R₀ Rᵤ).trans h_abs_tu)))
        (hRᵤ (t - u) ((le_max_right R₀ Rᵤ).trans h_abs_tu)))

/-- Every remotely almost periodic function has at least one integer remote `ε`-translation
number for every `ε > 0`. -/
theorem IsRemotelyAlmostPeriodic.nonempty_int_remoteTranslationSet
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f)
    {ε : ℝ} (hε : 0 < ε) :
    {τ : ℤ | (τ : ℝ) ∈ remoteTranslationSet f ε}.Nonempty :=
  (hf.isRelativelyDenseInt_preimage_remoteTranslationSet hε).nonempty

/-- Any finite family of remotely almost periodic functions shares a relatively dense set of
common integer remote `ε`-translation numbers for every `ε > 0`. -/
theorem IsRemotelyAlmostPeriodic.isRelativelyDenseInt_iInter_preimage_remoteTranslationSet
    {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (F : ι → ℝ → E)
    (hF : ∀ i ∈ s, IsRemotelyAlmostPeriodic (F i)) {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseInt
      {τ : ℤ | ∀ i ∈ s, (τ : ℝ) ∈ remoteTranslationSet (F i) ε} := by
  obtain ⟨G, hG, hG_eq⟩ := isRelativelyDenseReal_iInter_remoteTranslationSet_aux s F hF hε
  have hpre : {τ : ℤ | (τ : ℝ) ∈ remoteTranslationSet G ε} =
      {τ : ℤ | ∀ i ∈ s, (τ : ℝ) ∈ remoteTranslationSet (F i) ε} := by
    ext τ
    simp only [Set.mem_ofPred_eq, hG_eq, Set.mem_iInter]
  rw [← hpre]
  exact hG.isRelativelyDenseInt_preimage_remoteTranslationSet hε

end CommonRemoteTranslation

/-! ### Section 6: Closure Properties of `IsRemotelyAlmostPeriodic` -/

section RemotelyAlmostPeriodicClosure

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Constant functions are remotely almost periodic. -/
@[simp] theorem isRemotelyAlmostPeriodic_const (c : E) :
    IsRemotelyAlmostPeriodic (fun _ : ℝ ↦ c) :=
  (isSlowlyOscillating_const c).isRemotelyAlmostPeriodic

/-- Negation preserves `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.neg {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) :
    IsRemotelyAlmostPeriodic (-f) := by
  refine ⟨?_, uniformContinuous_neg.comp hf.2.1, fun ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    exact isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨t, rfl⟩; simpa using hM _ ⟨t, rfl⟩⟩
  · refine (hf.2.2 ε hε).mono fun τ hτ ↦ ?_
    simpa only [mem_remoteTranslationSet_iff, Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hτ

/-- Addition preserves `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.add {f g : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (f + g) := by
  refine ⟨?_, hf.2.1.add hg.2.1, fun ε hε ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hf.1
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hg.1
    refine isBounded_iff_forall_norm_le.2 ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨t, rfl⟩) (hM₂ _ ⟨t, rfl⟩))
  · refine (hf.isRelativelyDenseReal_inter_remoteTranslationSet hg (half_pos hε)).mono fun τ hτ ↦ ?_
    obtain ⟨hτf, hτg⟩ := hτ
    have hadd_le : limsup (fun t : ℝ ↦ ‖(f + g) (t + τ) - (f + g) t‖) (atBot ⊔ atTop) ≤
        limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (atBot ⊔ atTop) +
          limsup (fun t : ℝ ↦ ‖g (t + τ) - g t‖) (atBot ⊔ atTop) := by
      have h1 : limsup (fun t : ℝ ↦ ‖(f + g) (t + τ) - (f + g) t‖) (atBot ⊔ atTop) ≤
          limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖ + ‖g (t + τ) - g t‖) (atBot ⊔ atTop) :=
        limsup_le_limsup (Eventually.of_forall fun t ↦ by
          simpa only [Pi.add_apply, add_sub_add_comm] using norm_add_le (f (t + τ) - f t)
            (g (t + τ) - g t))
          (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
          (isBoundedUnder_le_add (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hf.1 τ)
            (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hg.1 τ))
      have h2 := limsup_add_le (f := atBot ⊔ atTop)
        (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
        (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hf.1 τ)
        (isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _)
        (PaperLib.Filter.isBoundedUnder_norm_sub_of_bdd hg.1 τ)
      exact h1.trans h2
    rw [mem_remoteTranslationSet_iff]
    exact hadd_le.trans_lt (by linarith [mem_remoteTranslationSet_iff.1 hτf,
      mem_remoteTranslationSet_iff.1 hτg])

/-- Subtraction preserves `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.sub {f g : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) :
    IsRemotelyAlmostPeriodic (c • f) := by
  refine ⟨?_, hf.2.1.const_smul c, fun ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖c‖ * M, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa only [Pi.smul_apply, norm_smul] using mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩)
      (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      refine ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩⟩
      simpa only [mem_remoteTranslationSet_iff, zero_smul, Pi.zero_apply, sub_zero, norm_zero,
        limsup_const] using hε
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine (hf.2.2 (ε / ‖c‖) (div_pos hε hc_pos)).mono fun τ hτ ↦ ?_
      rw [mem_remoteTranslationSet_iff, PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd]
      · obtain ⟨η, hη, R, hR⟩ :=
          (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 τ (ε / ‖c‖)).1
            (mem_remoteTranslationSet_iff.1 hτ)
        refine ⟨‖c‖ * η, (lt_div_iff₀' hc_pos).1 hη, R, fun t ht ↦ ?_⟩
        simpa only [Pi.smul_apply, ← smul_sub, norm_smul] using
          mul_le_mul_of_nonneg_left (hR t ht) hc_pos.le
      · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
        exact isBounded_iff_forall_norm_le.2 ⟨‖c‖ * M, by
          rintro _ ⟨t, rfl⟩; simpa only [Pi.smul_apply, norm_smul] using
            mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩) hc_pos.le⟩

/-- Time-translation preserves `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.comp_add_right {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (h : ℝ) :
    IsRemotelyAlmostPeriodic (fun t : ℝ ↦ f (t + h)) := by
  have hbdd : Bornology.IsBounded (Set.range fun t : ℝ ↦ f (t + h)) :=
    hf.1.subset (by rintro _ ⟨t, rfl⟩; exact ⟨t + h, rfl⟩)
  refine ⟨hbdd, hf.2.1.comp (uniformContinuous_id.add uniformContinuous_const), fun ε hε ↦ ?_⟩
  refine (hf.2.2 ε hε).mono fun τ hτ ↦ ?_
  rw [mem_remoteTranslationSet_iff, PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, R, hR⟩ :=
    (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 τ ε).1 (mem_remoteTranslationSet_iff.1 hτ)
  refine ⟨η, hη, R + |h|, fun t ht ↦ ?_⟩
  simpa only [add_right_comm] using hR (t + h) (abs_shift_ge_of_ge ht)

/-- Time-reflection preserves `PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.comp_neg {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) :
    IsRemotelyAlmostPeriodic (fun t : ℝ ↦ f (-t)) := by
  have hbdd : Bornology.IsBounded (Set.range fun t : ℝ ↦ f (-t)) :=
    hf.1.subset (by rintro _ ⟨t, rfl⟩; exact ⟨-t, rfl⟩)
  refine ⟨hbdd, hf.2.1.comp uniformContinuous_neg, fun ε hε ↦ ?_⟩
  refine (hf.2.2 ε hε).mono fun τ hτ ↦ ?_
  rw [mem_remoteTranslationSet_iff, PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, R, hR⟩ :=
    (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 τ ε).1 (mem_remoteTranslationSet_iff.1 hτ)
  refine ⟨η, hη, R + |τ|, fun t ht ↦ ?_⟩
  have h1 : R ≤ |-(t + τ)| := by rw [abs_neg]; exact abs_shift_ge_of_ge ht
  have h2 := hR (-(t + τ)) h1
  rw [show -(t + τ) + τ = -t by ring, norm_sub_rev] at h2
  exact h2

/-- Post-composition by a continuous linear map preserves
`PaperLib.Function.IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.continuousLinearMap_comp [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) :
    IsRemotelyAlmostPeriodic (L ∘ f) := by
  have hbdd : Bornology.IsBounded (Set.range (L ∘ f)) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖L‖ * M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩) (norm_nonneg L))
  refine ⟨hbdd, L.uniformContinuous.comp hf.2.1, fun ε hε ↦ ?_⟩
  refine (hf.2.2 (ε / (‖L‖ + 1)) (div_pos hε (by positivity))).mono fun τ hτ ↦ ?_
  rw [mem_remoteTranslationSet_iff, PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, R, hR⟩ := (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hf.1 τ (ε / (‖L‖ + 1))).1
    (mem_remoteTranslationSet_iff.1 hτ)
  have hη' : ‖L‖ * η < ε := by
    have h1 : ‖L‖ * η ≤ (‖L‖ + 1) * η := by
      have h0 : 0 ≤ η := (norm_nonneg _).trans (hR R (le_abs_self R))
      nlinarith
    exact h1.trans_lt ((lt_div_iff₀' (by positivity : 0 < ‖L‖ + 1)).1 hη)
  refine ⟨‖L‖ * η, hη', R, fun t ht ↦ ?_⟩
  calc ‖(L ∘ f) (t + τ) - (L ∘ f) t‖
      = ‖L (f (t + τ) - f t)‖ := by simp only [_root_.Function.comp_apply, map_sub]
    _ ≤ ‖L‖ * ‖f (t + τ) - f t‖ := L.le_opNorm _
    _ ≤ ‖L‖ * η := mul_le_mul_of_nonneg_left (hR t ht) (norm_nonneg L)

/-- Uniform limits of remotely almost periodic functions are remotely almost periodic. -/
theorem IsRemotelyAlmostPeriodic.of_tendstoUniformly {ι : Type*} {p : Filter ι} [NeBot p]
    {F : ι → ℝ → E} {f : ℝ → E} (hF : ∀ᶠ i in p, IsRemotelyAlmostPeriodic (F i))
    (hunif : TendstoUniformly F f p) : IsRemotelyAlmostPeriodic f := by
  have hunif_m := Metric.tendstoUniformly_iff.1 hunif
  have hbdd : Bornology.IsBounded (Set.range f) := by
    obtain ⟨i, hi, hdist⟩ := (hF.and (hunif_m 1 one_pos)).exists
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hi.1
    refine isBounded_iff_forall_norm_le.2 ⟨M + 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    calc ‖f t‖ ≤ ‖f t - F i t‖ + ‖F i t‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M := add_le_add (by simpa only [dist_eq_norm] using (hdist t).le)
          (hM _ ⟨t, rfl⟩)
      _ = M + 1 := add_comm _ _
  refine ⟨hbdd, hunif.uniformContinuous (hF.mono fun _ hi ↦ hi.2.1).frequently, fun ε hε ↦ ?_⟩
  obtain ⟨i, hi, hdist⟩ := (hF.and (hunif_m (ε / 4) (by positivity))).exists
  refine (hi.2.2 (ε / 3) (by positivity)).mono fun τ hτ ↦ ?_
  rw [mem_remoteTranslationSet_iff, PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, R, hR⟩ :=
    (PaperLib.Filter.limsup_norm_sub_lt_iff_of_bdd hi.1 τ (ε / 3)).1
      (mem_remoteTranslationSet_iff.1 hτ)
  refine ⟨ε / 4 + η + ε / 4, by linarith, R, fun t ht ↦ ?_⟩
  have hd1 : ‖f (t + τ) - F i (t + τ)‖ ≤ ε / 4 := by
    simpa only [dist_eq_norm] using (hdist (t + τ)).le
  have hd2 : ‖F i t - f t‖ ≤ ε / 4 := by
    simpa only [dist_comm, dist_eq_norm] using (hdist t).le
  calc ‖f (t + τ) - f t‖
      ≤ ‖f (t + τ) - F i (t + τ)‖ + ‖F i (t + τ) - F i t‖ + ‖F i t - f t‖ :=
        norm_sub_three_le _ _ _ _
    _ ≤ ε / 4 + η + ε / 4 := by linarith [hR t ht]

end RemotelyAlmostPeriodicClosure

/-! ### Section 7: Non-Vacuity Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Real.sin` is remotely almost periodic (in fact, `2π`-periodic). -/
theorem isRemotelyAlmostPeriodic_sin : IsRemotelyAlmostPeriodic Real.sin := by
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨t, rfl⟩; exact Real.abs_sin_le_one t⟩,
    ?_, fun ε hε ↦ ⟨2 * Real.pi, Real.two_pi_pos, fun a ↦ ?_⟩⟩
  · exact (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact Real.abs_sin_sub_sin_le x y).uniformContinuous
  · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, a ≤ 2 * Real.pi * k ∧ 2 * Real.pi * k ≤ a + 2 * Real.pi := by
      refine ⟨⌈a / (2 * Real.pi)⌉, ?_, ?_⟩
      · exact (div_le_iff₀' Real.two_pi_pos).1 (Int.le_ceil _)
      · have hlt : (⌈a / (2 * Real.pi)⌉ : ℝ) < a / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
        have hmul := (mul_lt_mul_iff_right₀ Real.two_pi_pos).2 hlt
        nlinarith [div_mul_cancel₀ a Real.two_pi_pos.ne']
    refine ⟨2 * Real.pi * k, ⟨hk1, hk2⟩, ?_⟩
    have hper : ∀ t : ℝ, Real.sin (t + 2 * Real.pi * k) = Real.sin t :=
      fun t ↦ by simpa only [mul_comm (k : ℝ)] using Real.sin_periodic.int_mul k t
    simpa only [mem_remoteTranslationSet_iff, hper, sub_self, norm_zero, limsup_const] using hε

private lemma abs_sqrt_abs_sub_sqrt_abs_le (x y : ℝ) :
    |(Real.sqrt |x|) - (Real.sqrt |y|)| ≤ Real.sqrt |x - y| := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
    intro a b ha hb
    wlog hab : b ≤ a generalizing a b
    · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
    rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    rw [Real.le_sqrt (sub_nonneg.2 (Real.sqrt_le_sqrt hab)) (sub_nonneg.2 hab)]
    have hsqrt : b ≤ Real.sqrt a * Real.sqrt b := by
      calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
        _ ≤ Real.sqrt a * Real.sqrt b :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg b)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h_abs_max : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a - b| ≤ max a b := fun a b ha hb ↦
    abs_sub_le_iff.2 ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using h1 x y hx hy
  · have hsum : |x| + |y| = |x - y| := by
      rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith)]; ring
    have hle := h_abs_max (Real.sqrt |x|) (Real.sqrt |y|) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact hle.trans (max_le (Real.sqrt_le_sqrt (by linarith [abs_nonneg y]))
      (Real.sqrt_le_sqrt (by linarith [abs_nonneg x])))
  · have hsum : |x| + |y| = |x - y| := by
      rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; ring
    have hle := h_abs_max (Real.sqrt |x|) (Real.sqrt |y|) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact hle.trans (max_le (Real.sqrt_le_sqrt (by linarith [abs_nonneg y]))
      (Real.sqrt_le_sqrt (by linarith [abs_nonneg x])))
  · have hxy : |(|x|) - (|y|)| = |x - y| := by
      rw [abs_of_nonpos hx, abs_of_nonpos hy]; simp only [neg_sub_neg, abs_sub_comm]
    exact (h1 |x| |y| (abs_nonneg x) (abs_nonneg y)).trans_eq (by rw [hxy])

/-- Positive witness: `t ↦ sin √|t|` is slowly oscillating (hence remotely almost periodic). -/
theorem isSlowlyOscillating_sin_sqrt_abs :
    IsSlowlyOscillating (fun t : ℝ ↦ Real.sin (Real.sqrt |t|)) := by
  refine ⟨isBounded_iff_forall_norm_le.2
      ⟨1, by rintro _ ⟨t, rfl⟩; exact Real.abs_sin_le_one _⟩, ?_, fun a ↦ ?_⟩
  · refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ⟨ε ^ 2, sq_pos_of_pos hε, fun {x y} hxy ↦ ?_⟩
    calc dist (Real.sin (Real.sqrt |x|)) (Real.sin (Real.sqrt |y|))
        = |Real.sin (Real.sqrt |x|) - Real.sin (Real.sqrt |y|)| := Real.dist_eq _ _
      _ ≤ |(Real.sqrt |x|) - (Real.sqrt |y|)| := Real.abs_sin_sub_sin_le _ _
      _ ≤ Real.sqrt |x - y| := abs_sqrt_abs_sub_sqrt_abs_le x y
      _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) (by rwa [← Real.dist_eq])
      _ = ε := Real.sqrt_sq hε.le
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    rw [← comap_abs_atTop, eventually_comap, eventually_atTop]
    refine ⟨(|a| / ε) ^ 2 + |a| + 1, fun r hr t htr ↦ ?_⟩
    rw [← htr] at hr
    have hsq_sum : Real.sqrt |t + a| + Real.sqrt |t| ≥ Real.sqrt |t| :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have ht_pos : 0 < |t| := by linarith [sq_nonneg (|a| / ε), abs_nonneg a]
    have hsqrt_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr ht_pos
    have hdiff_le : |(Real.sqrt |t + a|) - (Real.sqrt |t|)| ≤ |a| / Real.sqrt |t| := by
      have hsq : (Real.sqrt |t + a| - Real.sqrt |t|) * (Real.sqrt |t + a| + Real.sqrt |t|) =
          |t + a| - |t| := by
        nlinarith [Real.mul_self_sqrt (abs_nonneg (t + a)), Real.mul_self_sqrt (abs_nonneg t)]
      have hprod : |(Real.sqrt |t + a|) - (Real.sqrt |t|)| * (Real.sqrt |t + a| + Real.sqrt |t|) =
          |(|t + a|) - (|t|)| := by
        conv_lhs =>
          rhs
          rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        rw [← abs_mul, hsq]
      have htri : |(|t + a|) - (|t|)| ≤ |a| := by
        simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (t + a) t
      calc |(Real.sqrt |t + a|) - (Real.sqrt |t|)|
          ≤ |(Real.sqrt |t + a|) - (Real.sqrt |t|)| *
              ((Real.sqrt |t + a| + Real.sqrt |t|) / Real.sqrt |t|) :=
            le_mul_of_one_le_right (abs_nonneg _) ((one_le_div hsqrt_pos).2 hsq_sum)
        _ = |(|t + a|) - (|t|)| / Real.sqrt |t| := by rw [mul_div_assoc', hprod]
        _ ≤ |a| / Real.sqrt |t| := div_le_div_of_nonneg_right htri hsqrt_pos.le
    have hlt_ε : |a| / Real.sqrt |t| < ε := by
      rw [div_lt_iff₀ hsqrt_pos]
      have h1 : (|a| / ε) ^ 2 < |t| := by linarith [sq_nonneg (|a| / ε), abs_nonneg a]
      have h2 : |a| / ε < Real.sqrt |t| := Real.lt_sqrt_of_sq_lt h1
      exact ((div_lt_iff₀ hε).1 h2).trans_eq (mul_comm _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    calc ‖Real.sin (Real.sqrt |t + a|) - Real.sin (Real.sqrt |t|)‖
        = |Real.sin (Real.sqrt |t + a|) - Real.sin (Real.sqrt |t|)| := Real.norm_eq_abs _
      _ ≤ |(Real.sqrt |t + a|) - (Real.sqrt |t|)| := Real.abs_sin_sub_sin_le _ _
      _ ≤ |a| / Real.sqrt |t| := hdiff_le
      _ < ε := hlt_ε

/-- Negative witness: the identity function on `ℝ` is not remotely almost periodic (unbounded). -/
theorem not_isRemotelyAlmostPeriodic_id : ¬ IsRemotelyAlmostPeriodic (id : ℝ → ℝ) := by
  intro h
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 h.1
  have h1 := hM (max 0 M + 1) ⟨max 0 M + 1, rfl⟩
  rw [Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_max_right (0 : ℝ) M]

/-- Negative witness: `t ↦ √|t|` is not remotely almost periodic (unbounded). -/
theorem not_isRemotelyAlmostPeriodic_sqrt_abs :
    ¬ IsRemotelyAlmostPeriodic (fun t : ℝ ↦ Real.sqrt |t|) := by
  intro h
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 h.1
  let t : ℝ := (max 0 M + 1) ^ 2
  have h1 := hM (Real.sqrt |t|) ⟨t, rfl⟩
  have hsq : Real.sqrt |t| = max 0 M + 1 := by
    rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsq, Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_max_right (0 : ℝ) M]

/-- Negative witness: the unit step function `t ↦ if 0 ≤ t then 1 else 0` is bounded and has
vanishing remote differences, yet is not remotely almost periodic because it is not uniformly
continuous. -/
theorem not_isRemotelyAlmostPeriodic_step :
    ¬ IsRemotelyAlmostPeriodic (fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else 0) := by
  intro h
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.1 h.2.1 (1 / 2) (by norm_num)
  have hdist : dist (0 : ℝ) (-min (δ / 2) (1 / 2)) < δ := by
    rw [Real.dist_eq, sub_neg_eq_add, zero_add, abs_of_nonneg (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hneg : -min (δ / 2) (1 / 2) < 0 := by
    linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hval := hδ_uc hdist
  simp only [le_refl, ↓reduceIte, not_le.2 hneg, Real.dist_eq, sub_zero, abs_one] at hval
  norm_num at hval

end Witnesses

end PaperLib.Function
