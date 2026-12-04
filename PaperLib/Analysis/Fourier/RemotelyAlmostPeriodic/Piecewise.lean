/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RemotelyAlmostPeriodic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Piecewise-Continuous `ℤ`-Remotely Almost Periodic Functions

Theory of bounded regulated functions continuous away from `ℤ` (`BR(ℝ, E)`), `ℤ`-almost periodic
functions (`ℤAP(ℝ, E)`), and `ℤ`-remotely almost periodic functions (`ℤRAP(ℝ, E)`) for
`[NormedAddCommGroup E]`, together with common integer remote translation sets, closure under
pointwise linear operations, continuous linear maps, integer shifts, and uniform limits, local
Bochner integrability, floor and uniform-on-balls Lipschitz compositions, and the sharp
characterization `RAP(ℝ, E) = ℤRAP(ℝ, E) ∩ UC(ℝ, E)` separated by the continuous bounded
shrinking-tent counterexample.

## Main definitions

* `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`: bounded functions `f : ℝ → E` continuous
  away from `ℤ` with finite left and right limits at every integer (`BR(ℝ, E)`).
* `PaperLib.Function.zAPTranslationSet`: the integer Bohr `ε`-almost period set of `f`.
* `PaperLib.Function.IsZAlmostPeriodic`: `ℤ`-almost periodic functions (`ℤAP(ℝ, E)`).
* `PaperLib.Function.zRAPTranslationSet`: the integer remote `ε`-translation set of `f`.
* `PaperLib.Function.IsZRemotelyAlmostPeriodic`: `ℤ`-remotely almost periodic functions
  (`ℤRAP(ℝ, E)`).
* `PaperLib.Function.shrinkingTent`: continuous bounded witness separating
  `ℤRAP(ℝ, ℝ) ∩ C_b(ℝ, ℝ)` from `RAP(ℝ, ℝ)`.

## Main results

* Embeddings: `PaperLib.Function.IsZAlmostPeriodic.isZRemotelyAlmostPeriodic`,
  `PaperLib.Function.IsRemotelyAlmostPeriodic.isZRemotelyAlmostPeriodic`.
* Common integer remote translation numbers:
  `PaperLib.Function.IsZRemotelyAlmostPeriodic.isRelativelyDenseInt_inter_zRAPTranslationSet`,
  `PaperLib.Function.IsZRemotelyAlmostPeriodic.prodMk`,
  `PaperLib.Function.IsZRemotelyAlmostPeriodic.isRelativelyDenseInt_iInter_zRAPTranslationSet`.
* Closure of `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ` and
  `PaperLib.Function.IsZRemotelyAlmostPeriodic` under `const`, `neg`, `add`, `sub`, `smul`,
  `continuousLinearMap_comp`, `comp_add_int`, and uniform limits (`of_tendstoUniformly`).
* Local Bochner integrability:
  `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ.intervalIntegrable`,
  `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ.locallyIntegrable`,
  `PaperLib.Function.IsZRemotelyAlmostPeriodic.locallyIntegrable`,
  `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ.integral_norm_le`,
  `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ.norm_integral_le`.
* Composition stability:
  `PaperLib.Function.IsRemotelyAlmostPeriodic.comp_floor_isZRemotelyAlmostPeriodic`,
  `PaperLib.Function.IsZRemotelyAlmostPeriodic.comp_uniformOnClosedBall_lipschitz`,
  `PaperLib.Function.IsRemotelyAlmostPeriodic.comp_pair_floor_uniformOnClosedBall_lipschitz`.
* Sharp uniform-continuity characterization and counterexample:
  `PaperLib.Function.isRemotelyAlmostPeriodic_iff_isZRemotelyAlmostPeriodic_and_uniformContinuous`,
  `PaperLib.Function.continuous_shrinkingTent`,
  `PaperLib.Function.isBounded_range_shrinkingTent`,
  `PaperLib.Function.isZRemotelyAlmostPeriodic_shrinkingTent`,
  `PaperLib.Function.not_uniformContinuous_shrinkingTent`,
  `PaperLib.Function.not_isRemotelyAlmostPeriodic_shrinkingTent`.

## References

* C. Zhang, *Pseudo Almost Periodic Solutions of Some Differential Equations, II*,
  Journal of Mathematical Analysis and Applications (1995), DOI `10.1006/jmaa.1995.1189`.
* G. M. N'Guérékata, *Almost Automorphic and Almost Periodic Functions in Abstract Spaces*,
  Springer US, 2001, DOI `10.1007/978-1-4757-4482-8`.
* C. Zhang, *Almost Periodic Type Functions and Ergodicity*, Springer Netherlands, 2003,
  DOI `10.1007/978-94-007-1073-3`.
* C. Zhang and L. Jiang, *Remotely almost periodic solutions to systems of differential equations
  with piecewise constant argument*, Applied Mathematics Letters (2007),
  DOI `10.1016/j.aml.2007.08.007`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Topology Interval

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

private lemma dist_triangle_three {α : Type*} [PseudoMetricSpace α] (a b c d : α) :
    dist a d ≤ dist a b + dist b c + dist c d :=
  (dist_triangle a c d).trans (add_le_add (dist_triangle a b c) le_rfl)

private lemma isCoboundedUnder_norm_sub_zero {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (τ : ℝ) :
    IsCoboundedUnder (· ≤ ·) (atBot ⊔ atTop) (fun t : ℝ ↦ ‖f (t + τ) - f t‖) :=
  isCoboundedUnder_le_of_le (atBot ⊔ atTop) fun _ ↦ norm_nonneg _

private lemma norm_sub_translate_diff_zero_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (τ₁ u t : ℝ) :
    ‖f (t + (τ₁ - u)) - f t‖ ≤
      ‖f ((t - u) + τ₁) - f (t - u)‖ + ‖f ((t - u) + u) - f (t - u)‖ := by
  have h1 : t + (τ₁ - u) = (t - u) + τ₁ := by ring
  have h2 : (t - u) + u = t := by ring
  calc ‖f (t + (τ₁ - u)) - f t‖
      ≤ ‖f (t + (τ₁ - u)) - f (t - u)‖ + ‖f (t - u) - f t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖f ((t - u) + τ₁) - f (t - u)‖ + ‖f ((t - u) + u) - f (t - u)‖ := by
        rw [h1, norm_sub_rev (f (t - u)) (f t), h2]

end ShiftHelpers

end PaperLib

namespace PaperLib.Function

open PaperLib.Filter

/-! ### Section 1: Core Definitions (`BR`, `ℤAP`, `ℤRAP`) and Basic API -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `f : ℝ → E` belongs to the bounded regulated class `BR(ℝ, E)` if it has bounded
range, is continuous at every non-integer point `t ∈ ℝ \ ℤ`, and admits finite left and right
limits at every integer `n : ℤ`. -/
@[expose] def IsBoundedPiecewiseContinuousOnZ (f : ℝ → E) : Prop :=
  Bornology.IsBounded (Set.range f) ∧
    (∀ t : ℝ, (∀ n : ℤ, t ≠ n) → ContinuousAt f t) ∧
    (∀ n : ℤ, (∃ lL : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 lL)) ∧
      (∃ lR : E, Tendsto f (𝓝[>] (n : ℝ)) (𝓝 lR)))

/-- Definitional unfolding of `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem isBoundedPiecewiseContinuousOnZ_def (f : ℝ → E) :
    IsBoundedPiecewiseContinuousOnZ f =
      (Bornology.IsBounded (Set.range f) ∧
        (∀ t : ℝ, (∀ n : ℤ, t ≠ n) → ContinuousAt f t) ∧
        (∀ n : ℤ, (∃ lL : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 lL)) ∧
          (∃ lR : E, Tendsto f (𝓝[>] (n : ℝ)) (𝓝 lR)))) := rfl

/-- Characterization of `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem isBoundedPiecewiseContinuousOnZ_iff {f : ℝ → E} :
    IsBoundedPiecewiseContinuousOnZ f ↔
      Bornology.IsBounded (Set.range f) ∧
        (∀ t : ℝ, (∀ n : ℤ, t ≠ n) → ContinuousAt f t) ∧
        (∀ n : ℤ, (∃ lL : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 lL)) ∧
          (∃ lR : E, Tendsto f (𝓝[>] (n : ℝ)) (𝓝 lR))) := Iff.rfl

/-- The integer Bohr `ε`-almost period set of `f : ℝ → E`, consisting of integers `τ : ℤ` such
that `sup_{t ∈ ℝ} ‖f (t + τ) - f t‖ < ε`. -/
@[expose] def zAPTranslationSet (f : ℝ → E) (ε : ℝ) : Set ℤ :=
  {τ : ℤ | ∃ M < ε, ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ M}

/-- Definitional unfolding of `PaperLib.Function.zAPTranslationSet`. -/
theorem zAPTranslationSet_def (f : ℝ → E) (ε : ℝ) :
    zAPTranslationSet f ε = {τ : ℤ | ∃ M < ε, ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ M} := rfl

/-- Membership characterization for `PaperLib.Function.zAPTranslationSet`. -/
theorem mem_zAPTranslationSet_iff {f : ℝ → E} {ε : ℝ} {τ : ℤ} :
    τ ∈ zAPTranslationSet f ε ↔ ∃ M < ε, ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ M := Iff.rfl

/-- A function `f : ℝ → E` is **`ℤ`-almost periodic** (`ℤAP`) if it belongs to `BR(ℝ, E)` and its
integer Bohr `ε`-almost period set `zAPTranslationSet f ε` is relatively dense in `ℤ` for every
`ε > 0`. -/
@[expose] def IsZAlmostPeriodic (f : ℝ → E) : Prop :=
  IsBoundedPiecewiseContinuousOnZ f ∧
    ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (zAPTranslationSet f ε)

/-- Definitional unfolding of `PaperLib.Function.IsZAlmostPeriodic`. -/
theorem isZAlmostPeriodic_def (f : ℝ → E) :
    IsZAlmostPeriodic f =
      (IsBoundedPiecewiseContinuousOnZ f ∧
        ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (zAPTranslationSet f ε)) := rfl

/-- Characterization of `PaperLib.Function.IsZAlmostPeriodic`. -/
theorem isZAlmostPeriodic_iff {f : ℝ → E} :
    IsZAlmostPeriodic f ↔
      IsBoundedPiecewiseContinuousOnZ f ∧
        ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (zAPTranslationSet f ε) := Iff.rfl

/-- The integer remote `ε`-translation set of `f : ℝ → E`:
`{τ : ℤ | (τ : ℝ) ∈ remoteTranslationSet f ε}`. -/
@[expose] def zRAPTranslationSet (f : ℝ → E) (ε : ℝ) : Set ℤ :=
  {τ : ℤ | (τ : ℝ) ∈ remoteTranslationSet f ε}

/-- Definitional unfolding of `PaperLib.Function.zRAPTranslationSet`. -/
theorem zRAPTranslationSet_def (f : ℝ → E) (ε : ℝ) :
    zRAPTranslationSet f ε = {τ : ℤ | (τ : ℝ) ∈ remoteTranslationSet f ε} := rfl

/-- Membership characterization for `PaperLib.Function.zRAPTranslationSet`. -/
@[simp, grind =] theorem mem_zRAPTranslationSet_iff {f : ℝ → E} {ε : ℝ} {τ : ℤ} :
    τ ∈ zRAPTranslationSet f ε ↔ (τ : ℝ) ∈ remoteTranslationSet f ε := Iff.rfl

/-- A function `f : ℝ → E` is **`ℤ`-remotely almost periodic** (`ℤRAP`) if it belongs to `BR(ℝ, E)`
and its integer remote `ε`-translation set `zRAPTranslationSet f ε` is relatively dense in `ℤ` for
every `ε > 0`. -/
@[expose] def IsZRemotelyAlmostPeriodic (f : ℝ → E) : Prop :=
  IsBoundedPiecewiseContinuousOnZ f ∧
    ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (zRAPTranslationSet f ε)

/-- Definitional unfolding of `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem isZRemotelyAlmostPeriodic_def (f : ℝ → E) :
    IsZRemotelyAlmostPeriodic f =
      (IsBoundedPiecewiseContinuousOnZ f ∧
        ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (zRAPTranslationSet f ε)) := rfl

/-- Characterization of `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem isZRemotelyAlmostPeriodic_iff {f : ℝ → E} :
    IsZRemotelyAlmostPeriodic f ↔
      IsBoundedPiecewiseContinuousOnZ f ∧
        ∀ ε > 0, PaperLib.Set.IsRelativelyDenseInt (zRAPTranslationSet f ε) := Iff.rfl

/-- Monotonicity of `zAPTranslationSet f ε` in `ε`. -/
theorem zAPTranslationSet_mono {f : ℝ → E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    zAPTranslationSet f ε₁ ⊆ zAPTranslationSet f ε₂ := fun _ ⟨M, hM, h⟩ ↦
  ⟨M, hM.trans_le hε, h⟩

/-- Monotonicity of `zRAPTranslationSet f ε` in `ε`. -/
theorem zRAPTranslationSet_mono {f : ℝ → E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    zRAPTranslationSet f ε₁ ⊆ zRAPTranslationSet f ε₂ := fun _ hτ ↦
  remoteTranslationSet_mono hε hτ

/-- Symmetry of `zRAPTranslationSet f ε` under negation when `f` has bounded range. -/
theorem mem_zRAPTranslationSet_neg_iff {f : ℝ → E}
    (hbdd : Bornology.IsBounded (Set.range f)) {ε : ℝ} {τ : ℤ} :
    -τ ∈ zRAPTranslationSet f ε ↔ τ ∈ zRAPTranslationSet f ε := by
  simpa only [mem_zRAPTranslationSet_iff, Int.cast_neg] using
    mem_remoteTranslationSet_neg_iff hbdd (ε := ε) (τ := (τ : ℝ))

/-- Pointwise congruence for `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.congr {f g : ℝ → E}
    (hf : IsBoundedPiecewiseContinuousOnZ f) (h : ∀ t, f t = g t) :
    IsBoundedPiecewiseContinuousOnZ g := by
  have heq : f = g := funext h; subst heq; exact hf

/-- Pointwise congruence for `PaperLib.Function.IsZAlmostPeriodic`. -/
theorem IsZAlmostPeriodic.congr {f g : ℝ → E}
    (hf : IsZAlmostPeriodic f) (h : ∀ t, f t = g t) :
    IsZAlmostPeriodic g := by
  have heq : f = g := funext h; subst heq; exact hf

/-- Pointwise congruence for `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem IsZRemotelyAlmostPeriodic.congr {f g : ℝ → E}
    (hf : IsZRemotelyAlmostPeriodic f) (h : ∀ t, f t = g t) :
    IsZRemotelyAlmostPeriodic g := by
  have heq : f = g := funext h; subst heq; exact hf

/-- Every bounded continuous function belongs to `BR(ℝ, E)`. -/
theorem IsBoundedPiecewiseContinuousOnZ.of_continuous {f : ℝ → E}
    (hbdd : Bornology.IsBounded (Set.range f)) (hf : Continuous f) :
    IsBoundedPiecewiseContinuousOnZ f :=
  ⟨hbdd, fun _ _ ↦ hf.continuousAt, fun n ↦
    ⟨⟨f (n : ℝ), hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
     ⟨f (n : ℝ), hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩⟩

/-- Every `ℤ`-almost periodic function is `ℤ`-remotely almost periodic. -/
theorem IsZAlmostPeriodic.isZRemotelyAlmostPeriodic {f : ℝ → E} (hf : IsZAlmostPeriodic f) :
    IsZRemotelyAlmostPeriodic f := by
  refine ⟨hf.1, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ ↦ ?_⟩
  obtain ⟨M, hM, hbound⟩ := mem_zAPTranslationSet_iff.1 hτ
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  exact (PaperLib.Filter.limsup_norm_sub_le_of_forall hbound).trans_lt hM

/-- Every remotely almost periodic function on `ℝ` is `ℤ`-remotely almost periodic. -/
theorem IsRemotelyAlmostPeriodic.isZRemotelyAlmostPeriodic {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) : IsZRemotelyAlmostPeriodic f := by
  have hrap := isRemotelyAlmostPeriodic_iff.1 hf
  refine ⟨IsBoundedPiecewiseContinuousOnZ.of_continuous hrap.1 hrap.2.1.continuous, fun ε hε ↦ ?_⟩
  simpa only [zRAPTranslationSet_def] using hf.isRelativelyDenseInt_preimage_remoteTranslationSet hε

/-- Every `ℤ`-remotely almost periodic function has at least one integer remote `ε`-translation
number for every `ε > 0`. -/
theorem IsZRemotelyAlmostPeriodic.nonempty_zRAPTranslationSet {f : ℝ → E}
    (hf : IsZRemotelyAlmostPeriodic f) {ε : ℝ} (hε : 0 < ε) :
    (zRAPTranslationSet f ε).Nonempty :=
  (hf.2 ε hε).nonempty

end CoreDefs

/-! ### Section 2: Common Integer Remote Translation Numbers for `ℤRAP` -/

section CommonIntegerRemoteTranslation

private lemma remoteTranslationSet_sub {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hbdd : Bornology.IsBounded (Set.range f)) {ε₁ ε₂ τ₁ u : ℝ}
    (hτ₁ : τ₁ ∈ remoteTranslationSet f ε₁) (hu : u ∈ remoteTranslationSet f ε₂) :
    τ₁ - u ∈ remoteTranslationSet f (ε₁ + ε₂) := by
  rw [mem_remoteTranslationSet_iff, limsup_norm_sub_lt_iff_of_bdd hbdd]
  obtain ⟨η₁, hη₁, R₁, hR₁⟩ :=
    (limsup_norm_sub_lt_iff_of_bdd hbdd τ₁ ε₁).1 (mem_remoteTranslationSet_iff.1 hτ₁)
  obtain ⟨η₂, hη₂, R₂, hR₂⟩ :=
    (limsup_norm_sub_lt_iff_of_bdd hbdd u ε₂).1 (mem_remoteTranslationSet_iff.1 hu)
  refine ⟨η₁ + η₂, add_lt_add hη₁ hη₂, max R₁ R₂ + |u|, fun t ht ↦ ?_⟩
  have htu : max R₁ R₂ ≤ |t - u| := abs_sub_shift_ge_of_ge ht
  exact (norm_sub_translate_diff_zero_le τ₁ u t).trans
    (add_le_add (hR₁ (t - u) ((le_max_left R₁ R₂).trans htu))
      (hR₂ (t - u) ((le_max_right R₁ R₂).trans htu)))

/-- Any two `ℤ`-remotely almost periodic functions share a relatively dense set of common integer
remote `ε`-translation numbers in `ℤ` for every `ε > 0`. -/
theorem IsZRemotelyAlmostPeriodic.isRelativelyDenseInt_inter_zRAPTranslationSet
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : ℝ → E₁} {g : ℝ → E₂}
    (hf : IsZRemotelyAlmostPeriodic f) (hg : IsZRemotelyAlmostPeriodic g)
    {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseInt (zRAPTranslationSet f ε ∩ zRAPTranslationSet g ε) := by
  classical
  obtain ⟨L₁, _hL₁, hrel₁⟩ := PaperLib.Set.isRelativelyDenseInt_iff.1 (hf.2 (ε / 2) (half_pos hε))
  obtain ⟨L₂, _hL₂, hrel₂⟩ := PaperLib.Set.isRelativelyDenseInt_iff.1 (hg.2 (ε / 2) (half_pos hε))
  let τ₁ : ℤ → ℤ := fun n ↦ Classical.choose (hrel₁ (n - L₁))
  let τ₂ : ℤ → ℤ := fun n ↦ Classical.choose (hrel₂ (n - L₂))
  have hτ₁_spec : ∀ n : ℤ, τ₁ n ∈ Set.Icc (n - L₁) n ∧ τ₁ n ∈ zRAPTranslationSet f (ε / 2) :=
    fun n ↦ by
      have h := Classical.choose_spec (hrel₁ (n - L₁))
      exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩
  have hτ₂_spec : ∀ n : ℤ, τ₂ n ∈ Set.Icc (n - L₂) n ∧ τ₂ n ∈ zRAPTranslationSet g (ε / 2) :=
    fun n ↦ by
      have h := Classical.choose_spec (hrel₂ (n - L₂))
      exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩
  let diff : ℤ → ℤ := fun n ↦ τ₁ n - τ₂ n
  let hasDiff (k : ℤ) : Prop := ∃ n : ℤ, diff n = k
  let pick : ℤ → ℤ := fun k ↦ if h : hasDiff k then Classical.choose h else 0
  have hpick_spec : ∀ k : ℤ, hasDiff k → diff (pick k) = k := fun k hk ↦ by
    dsimp only [pick]; split_ifs; exact Classical.choose_spec hk
  let U : ℕ := (Finset.Icc (-L₁) L₂).sup (fun k ↦ Int.natAbs (τ₁ (pick k)))
  have hU : ∀ k ∈ Finset.Icc (-L₁) L₂, |τ₁ (pick k)| ≤ (U : ℤ) := fun k hk ↦ by
    have hnat : Int.natAbs (τ₁ (pick k)) ≤ U :=
      Finset.le_sup (f := fun j ↦ Int.natAbs (τ₁ (pick j))) hk
    have habs : |τ₁ (pick k)| = (Int.natAbs (τ₁ (pick k)) : ℤ) := Int.abs_eq_natAbs _
    rw [habs]
    exact Int.ofNat_le.mpr hnat
  refine PaperLib.Set.isRelativelyDenseInt_iff.2 ⟨max 1 (L₁ + 2 * (U : ℤ)), by omega, fun a ↦ ?_⟩
  let n : ℤ := a + L₁ + (U : ℤ)
  have hn_diff : diff n ∈ Finset.Icc (-L₁) L₂ := by
    rw [Finset.mem_Icc]
    have h1 := Set.mem_Icc.1 (hτ₁_spec n).1
    have h2 := Set.mem_Icc.1 (hτ₂_spec n).1
    exact ⟨by dsimp only [diff]; omega, by dsimp only [diff]; omega⟩
  let m : ℤ := pick (diff n)
  have hm_eq : diff m = diff n := hpick_spec (diff n) ⟨n, rfl⟩
  let τ : ℤ := τ₁ n - τ₁ m
  have hτ_ub : |τ₁ m| ≤ (U : ℤ) := hU (diff n) hn_diff
  have h1n := Set.mem_Icc.1 (hτ₁_spec n).1
  have hmax : L₁ + 2 * (U : ℤ) ≤ max 1 (L₁ + 2 * (U : ℤ)) := le_max_right _ _
  refine ⟨τ, ⟨by dsimp only [τ, n]; linarith [(abs_le.1 hτ_ub).2, h1n.1],
    by dsimp only [τ, n]; linarith [(abs_le.1 hτ_ub).1, h1n.2]⟩, ?_⟩
  have hτ_eq_g : τ = τ₂ n - τ₂ m := by
    have : τ₁ m - τ₂ m = τ₁ n - τ₂ n := hm_eq
    dsimp only [τ]; omega
  refine ⟨?_, ?_⟩
  · rw [mem_zRAPTranslationSet_iff, Int.cast_sub]
    have hf1 := mem_zRAPTranslationSet_iff.1 (hτ₁_spec n).2
    have hf2 := mem_zRAPTranslationSet_iff.1 (hτ₁_spec m).2
    simpa only [add_halves] using remoteTranslationSet_sub hf.1.1 hf1 hf2
  · rw [mem_zRAPTranslationSet_iff, hτ_eq_g, Int.cast_sub]
    have hg1 := mem_zRAPTranslationSet_iff.1 (hτ₂_spec n).2
    have hg2 := mem_zRAPTranslationSet_iff.1 (hτ₂_spec m).2
    simpa only [add_halves] using remoteTranslationSet_sub hg.1.1 hg1 hg2

/-- Pairing two functions in `BR(ℝ, E)` yields a function in `BR(ℝ, E₁ × E₂)`. -/
theorem IsBoundedPiecewiseContinuousOnZ.prodMk {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : ℝ → E₁} {g : ℝ → E₂}
    (hf : IsBoundedPiecewiseContinuousOnZ f) (hg : IsBoundedPiecewiseContinuousOnZ g) :
    IsBoundedPiecewiseContinuousOnZ (fun t ↦ (f t, g t)) := by
  refine ⟨?_, fun t ht ↦ (hf.2.1 t ht).prodMk (hg.2.1 t ht), fun n ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hf.1
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hg.1
    refine isBounded_iff_forall_norm_le.2 ⟨max M₁ M₂, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact max_le ((hM₁ _ ⟨t, rfl⟩).trans (le_max_left _ _))
      ((hM₂ _ ⟨t, rfl⟩).trans (le_max_right _ _))
  · obtain ⟨⟨l₁L, hl₁L⟩, ⟨l₁R, hl₁R⟩⟩ := hf.2.2 n
    obtain ⟨⟨l₂L, hl₂L⟩, ⟨l₂R, hl₂R⟩⟩ := hg.2.2 n
    exact ⟨⟨(l₁L, l₂L), hl₁L.prodMk_nhds hl₂L⟩, ⟨(l₁R, l₂R), hl₁R.prodMk_nhds hl₂R⟩⟩

/-- Pairing two `ℤ`-remotely almost periodic functions yields a `ℤ`-remotely almost periodic
function into the product space `E₁ × E₂`. -/
theorem IsZRemotelyAlmostPeriodic.prodMk {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : ℝ → E₁} {g : ℝ → E₂}
    (hf : IsZRemotelyAlmostPeriodic f) (hg : IsZRemotelyAlmostPeriodic g) :
    IsZRemotelyAlmostPeriodic (fun t ↦ (f t, g t)) := by
  refine ⟨hf.1.prodMk hg.1, fun ε hε ↦ ?_⟩
  refine (hf.isRelativelyDenseInt_inter_zRAPTranslationSet hg hε).mono fun τ ⟨hτf, hτg⟩ ↦ ?_
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  have hmax : (fun t : ℝ ↦ ‖(f (t + (τ : ℝ)), g (t + (τ : ℝ))) - (f t, g t)‖) =
      fun t : ℝ ↦ max ‖f (t + (τ : ℝ)) - f t‖ ‖g (t + (τ : ℝ)) - g t‖ := by
    ext t; rfl
  rw [hmax, limsup_max (isCoboundedUnder_norm_sub_zero f τ) (isCoboundedUnder_norm_sub_zero g τ)
    (isBoundedUnder_norm_sub_of_bdd hf.1.1 τ) (isBoundedUnder_norm_sub_of_bdd hg.1.1 τ)]
  exact max_lt (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτf))
    (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτg))

private lemma isRelativelyDenseInt_iInter_zRAPTranslationSet_aux
    {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (F : ι → ℝ → E) (hF : ∀ i ∈ s, IsZRemotelyAlmostPeriodic (F i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ → (s → E)),
      IsZRemotelyAlmostPeriodic G ∧
      zRAPTranslationSet G ε = ⋂ i ∈ s, zRAPTranslationSet (F i) ε := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ _ ↦ (0 : E), ?_, ?_⟩
    · refine ⟨IsBoundedPiecewiseContinuousOnZ.of_continuous
        (Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)) continuous_const,
        fun δ hδ ↦ ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, ?_⟩⟩⟩
      simpa only [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff, sub_self, norm_zero,
        limsup_const] using hδ
    · ext τ
      simp only [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff, sub_self, norm_zero,
        limsup_const, Finset.notMem_empty, iInter_of_empty, iInter_univ, mem_univ, iff_true]
      exact hε
  | @insert a s' ha ih =>
    have ha_zrap : IsZRemotelyAlmostPeriodic (F a) := hF a (Finset.mem_insert_self a s')
    have hs'_zrap : ∀ i ∈ s', IsZRemotelyAlmostPeriodic (F i) :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨G', hG'_zrap, hG'_set⟩ := ih hs'_zrap
    let G : ℝ → (↥(insert a s') → E) := fun t j ↦
      if h : j.1 ∈ s' then G' t ⟨j.1, h⟩ else F a t
    have hG_at : ∀ (t : ℝ) (j : ↥(insert a s')) (hjs : j.1 ∈ s'), G t j = G' t ⟨j.1, hjs⟩ := by
      intro t j hjs; dsimp only [G]; split_ifs; rfl
    have hG_at_not : ∀ (t : ℝ) (j : ↥(insert a s')) (_hjs : j.1 ∉ s'), G t j = F a t := by
      intro t j hjs; dsimp only [G]; split_ifs; rfl
    have hG_bdd : Bornology.IsBounded (Set.range G) := by
      obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 ha_zrap.1.1
      obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hG'_zrap.1.1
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
    have hG_cont : ∀ t : ℝ, (∀ n : ℤ, t ≠ n) → ContinuousAt G t := by
      intro t ht
      refine continuousAt_pi.2 fun ⟨j, hj⟩ ↦ ?_
      by_cases hjs : j ∈ s'
      · have hproj : (fun x ↦ G x ⟨j, hj⟩) = (fun x ↦ G' x ⟨j, hjs⟩) :=
          funext fun x ↦ hG_at x ⟨j, hj⟩ hjs
        rw [hproj]
        exact (continuousAt_pi.1 (hG'_zrap.1.2.1 t ht)) ⟨j, hjs⟩
      · have hproj : (fun x ↦ G x ⟨j, hj⟩) = F a :=
          funext fun x ↦ hG_at_not x ⟨j, hj⟩ hjs
        rw [hproj]
        exact ha_zrap.1.2.1 t ht
    have hG_lim : ∀ n : ℤ, (∃ lL, Tendsto G (𝓝[<] (n : ℝ)) (𝓝 lL)) ∧
        (∃ lR, Tendsto G (𝓝[>] (n : ℝ)) (𝓝 lR)) := by
      intro n
      obtain ⟨⟨l₁L, hl₁L⟩, ⟨l₁R, hl₁R⟩⟩ := ha_zrap.1.2.2 n
      obtain ⟨⟨l₂L, hl₂L⟩, ⟨l₂R, hl₂R⟩⟩ := hG'_zrap.1.2.2 n
      refine ⟨⟨fun j ↦ if h : j.1 ∈ s' then l₂L ⟨j.1, h⟩ else l₁L, tendsto_pi_nhds.2 fun j ↦ ?_⟩,
        ⟨fun j ↦ if h : j.1 ∈ s' then l₂R ⟨j.1, h⟩ else l₁R, tendsto_pi_nhds.2 fun j ↦ ?_⟩⟩
      · by_cases hjs : j.1 ∈ s'
        · simpa only [hjs, ↓reduceDIte, hG_at _ j hjs] using (tendsto_pi_nhds.1 hl₂L) ⟨j.1, hjs⟩
        · simpa only [hjs, ↓reduceDIte, hG_at_not _ j hjs] using hl₁L
      · by_cases hjs : j.1 ∈ s'
        · simpa only [hjs, ↓reduceDIte, hG_at _ j hjs] using (tendsto_pi_nhds.1 hl₂R) ⟨j.1, hjs⟩
        · simpa only [hjs, ↓reduceDIte, hG_at_not _ j hjs] using hl₁R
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
    have hG_set : zRAPTranslationSet G ε = ⋂ i ∈ insert a s', zRAPTranslationSet (F i) ε := by
      ext τ
      rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff, hG_trans (τ : ℝ), limsup_max
        (isCoboundedUnder_norm_sub_zero (F a) τ) (isCoboundedUnder_norm_sub_zero G' τ)
        (isBoundedUnder_norm_sub_of_bdd ha_zrap.1.1 τ)
        (isBoundedUnder_norm_sub_of_bdd hG'_zrap.1.1 τ),
        max_lt_iff, ← mem_remoteTranslationSet_iff, ← mem_remoteTranslationSet_iff,
        ← mem_zRAPTranslationSet_iff, ← mem_zRAPTranslationSet_iff, hG'_set]
      simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff]
    refine ⟨G, ⟨⟨hG_bdd, hG_cont, hG_lim⟩, fun δ hδ ↦ ?_⟩, hG_set⟩
    refine (ha_zrap.isRelativelyDenseInt_inter_zRAPTranslationSet hG'_zrap hδ).mono
      fun τ ⟨hτa, hτG'⟩ ↦ ?_
    rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff, hG_trans (τ : ℝ), limsup_max
      (isCoboundedUnder_norm_sub_zero (F a) τ) (isCoboundedUnder_norm_sub_zero G' τ)
      (isBoundedUnder_norm_sub_of_bdd ha_zrap.1.1 τ)
      (isBoundedUnder_norm_sub_of_bdd hG'_zrap.1.1 τ)]
    exact max_lt (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτa))
      (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτG'))

/-- Any finite family of `ℤ`-remotely almost periodic functions shares a relatively dense set of
common integer remote `ε`-translation numbers in `ℤ` for every `ε > 0`. -/
theorem IsZRemotelyAlmostPeriodic.isRelativelyDenseInt_iInter_zRAPTranslationSet
    {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (F : ι → ℝ → E)
    (hF : ∀ i ∈ s, IsZRemotelyAlmostPeriodic (F i)) {ε : ℝ} (hε : 0 < ε) :
    PaperLib.Set.IsRelativelyDenseInt (⋂ i ∈ s, zRAPTranslationSet (F i) ε) := by
  obtain ⟨G, hG, hG_eq⟩ := isRelativelyDenseInt_iInter_zRAPTranslationSet_aux s F hF hε
  rw [← hG_eq]
  exact hG.2 ε hε

end CommonIntegerRemoteTranslation

/-! ### Section 3: Closure Properties of `BR` and `ℤRAP` -/

private lemma exists_tendsto_of_tendstoUniformly {ι E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {p : Filter ι} [NeBot p] {F : ι → ℝ → E} {f : ℝ → E}
    (hunif : TendstoUniformly F f p) {l : Filter ℝ} [NeBot l]
    (hex : ∀ᶠ i in p, ∃ c : E, Tendsto (F i) l (𝓝 c)) :
    ∃ c : E, Tendsto f l (𝓝 c) := by
  have hunif_m := Metric.tendstoUniformly_iff.1 hunif
  refine CompleteSpace.complete ?_
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨i, ⟨c, hc⟩, hdist⟩ := (hex.and (hunif_m (ε / 3) (by positivity))).exists
  have hmem : (F i) ⁻¹' Metric.ball c (ε / 6) ∈ l :=
    hc (Metric.ball_mem_nhds c (by positivity))
  refine ⟨f '' ((F i) ⁻¹' Metric.ball c (ε / 6)), image_mem_map hmem, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hx1 : dist (f x) (F i x) < ε / 3 := hdist x
  have hy1 : dist (F i y) (f y) < ε / 3 := by simpa only [dist_comm] using hdist y
  have hxy : dist (F i x) (F i y) < ε / 3 :=
    (dist_triangle (F i x) c (F i y)).trans_lt (by
      rw [dist_comm c (F i y)]
      have h1 : dist (F i x) c < ε / 6 := hx
      have h2 : dist (F i y) c < ε / 6 := hy
      linarith)
  exact (dist_triangle_three (f x) (F i x) (F i y) (f y)).trans_lt (by linarith)

section BoundedPiecewiseClosure

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Constant functions belong to `BR(ℝ, E)`. -/
@[simp] theorem isBoundedPiecewiseContinuousOnZ_const (c : E) :
    IsBoundedPiecewiseContinuousOnZ (fun _ : ℝ ↦ c) :=
  IsBoundedPiecewiseContinuousOnZ.of_continuous
    (Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)) continuous_const

/-- Negation preserves `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.neg {f : ℝ → E}
    (hf : IsBoundedPiecewiseContinuousOnZ f) : IsBoundedPiecewiseContinuousOnZ (-f) := by
  refine ⟨?_, fun t ht ↦ (hf.2.1 t ht).neg, fun n ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    exact isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨t, rfl⟩; simpa using hM _ ⟨t, rfl⟩⟩
  · obtain ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩ := hf.2.2 n
    exact ⟨⟨-lL, hlL.neg⟩, ⟨-lR, hlR.neg⟩⟩

/-- Addition preserves `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.add {f g : ℝ → E}
    (hf : IsBoundedPiecewiseContinuousOnZ f) (hg : IsBoundedPiecewiseContinuousOnZ g) :
    IsBoundedPiecewiseContinuousOnZ (f + g) := by
  refine ⟨?_, fun t ht ↦ (hf.2.1 t ht).add (hg.2.1 t ht), fun n ↦ ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hf.1
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hg.1
    refine isBounded_iff_forall_norm_le.2 ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨t, rfl⟩) (hM₂ _ ⟨t, rfl⟩))
  · obtain ⟨⟨l₁L, hl₁L⟩, ⟨l₁R, hl₁R⟩⟩ := hf.2.2 n
    obtain ⟨⟨l₂L, hl₂L⟩, ⟨l₂R, hl₂R⟩⟩ := hg.2.2 n
    exact ⟨⟨l₁L + l₂L, hl₁L.add hl₂L⟩, ⟨l₁R + l₂R, hl₁R.add hl₂R⟩⟩

/-- Subtraction preserves `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.sub {f g : ℝ → E}
    (hf : IsBoundedPiecewiseContinuousOnZ f) (hg : IsBoundedPiecewiseContinuousOnZ g) :
    IsBoundedPiecewiseContinuousOnZ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : ℝ → E} (hf : IsBoundedPiecewiseContinuousOnZ f) :
    IsBoundedPiecewiseContinuousOnZ (c • f) := by
  refine ⟨?_, fun t ht ↦ (hf.2.1 t ht).const_smul c, fun n ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖c‖ * M, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa only [Pi.smul_apply, norm_smul] using
      mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩) (norm_nonneg c)
  · obtain ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩ := hf.2.2 n
    exact ⟨⟨c • lL, hlL.const_smul c⟩, ⟨c • lR, hlR.const_smul c⟩⟩

/-- Post-composition by a continuous linear map preserves
`PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.continuousLinearMap_comp [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {f : ℝ → E}
    (hf : IsBoundedPiecewiseContinuousOnZ f) :
    IsBoundedPiecewiseContinuousOnZ (L ∘ f) := by
  refine ⟨?_, fun t ht ↦ L.continuous.continuousAt.comp (hf.2.1 t ht), fun n ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
    refine isBounded_iff_forall_norm_le.2 ⟨‖L‖ * M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩) (norm_nonneg L))
  · obtain ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩ := hf.2.2 n
    exact ⟨⟨L lL, L.continuous.continuousAt.tendsto.comp hlL⟩,
      ⟨L lR, L.continuous.continuousAt.tendsto.comp hlR⟩⟩

/-- Shifting by an integer preserves `PaperLib.Function.IsBoundedPiecewiseContinuousOnZ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.comp_add_int {f : ℝ → E}
    (hf : IsBoundedPiecewiseContinuousOnZ f) (m : ℤ) :
    IsBoundedPiecewiseContinuousOnZ (fun t : ℝ ↦ f (t + (m : ℝ))) := by
  refine ⟨hf.1.subset (by rintro _ ⟨t, rfl⟩; exact ⟨t + m, rfl⟩), fun t ht ↦ ?_, fun n ↦ ?_⟩
  · have hcont : ContinuousAt f (t + (m : ℝ)) := hf.2.1 (t + (m : ℝ)) fun k hk ↦
      ht (k - m) (by push_cast; linarith)
    exact hcont.comp (f := fun x : ℝ ↦ x + (m : ℝ))
      (continuous_id.add continuous_const).continuousAt
  · obtain ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩ := hf.2.2 (n + m)
    have ht_lt : Tendsto (fun t : ℝ ↦ t + (m : ℝ)) (𝓝[<] (n : ℝ)) (𝓝[<] ((n + m : ℤ) : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : ContinuousAt (fun t : ℝ ↦ t + (m : ℝ)) (n : ℝ) :=
          (continuous_id.add continuous_const).continuousAt
        exact (h0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by push_cast; rfl)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t < (n : ℝ) := ht
        change t + (m : ℝ) < ((n + m : ℤ) : ℝ)
        push_cast; linarith
    have ht_gt : Tendsto (fun t : ℝ ↦ t + (m : ℝ)) (𝓝[>] (n : ℝ)) (𝓝[>] ((n + m : ℤ) : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : ContinuousAt (fun t : ℝ ↦ t + (m : ℝ)) (n : ℝ) :=
          (continuous_id.add continuous_const).continuousAt
        exact (h0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by push_cast; rfl)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : (n : ℝ) < t := ht
        change ((n + m : ℤ) : ℝ) < t + (m : ℝ)
        push_cast; linarith
    exact ⟨⟨lL, hlL.comp ht_lt⟩, ⟨lR, hlR.comp ht_gt⟩⟩

/-- Uniform limits of functions in `BR(ℝ, E)` belong to `BR(ℝ, E)` when `E` is complete. -/
theorem IsBoundedPiecewiseContinuousOnZ.of_tendstoUniformly [CompleteSpace E]
    {ι : Type*} {p : Filter ι} [NeBot p] {F : ι → ℝ → E} {f : ℝ → E}
    (hF : ∀ᶠ i in p, IsBoundedPiecewiseContinuousOnZ (F i))
    (hunif : TendstoUniformly F f p) : IsBoundedPiecewiseContinuousOnZ f := by
  have hunif_m := Metric.tendstoUniformly_iff.1 hunif
  refine ⟨?_, fun t ht ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨i, hi, hdist⟩ := (hF.and (hunif_m 1 one_pos)).exists
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hi.1
    refine isBounded_iff_forall_norm_le.2 ⟨M + 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    calc ‖f t‖ ≤ ‖f t - F i t‖ + ‖F i t‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M := add_le_add (by simpa only [dist_eq_norm] using (hdist t).le)
          (hM _ ⟨t, rfl⟩)
      _ = M + 1 := add_comm _ _
  · refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    obtain ⟨i, hi, hdist⟩ := (hF.and (hunif_m (ε / 3) (by positivity))).exists
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1 (hi.2.1 t ht) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
    have hx1 : dist (f x) (F i x) < ε / 3 := hdist x
    have ht1 : dist (F i t) (f t) < ε / 3 := by simpa only [dist_comm] using hdist t
    have hxt : dist (F i x) (F i t) < ε / 3 := hδ_spec hx
    exact (dist_triangle_three (f x) (F i x) (F i t) (f t)).trans_lt (by linarith)
  · exact ⟨exists_tendsto_of_tendstoUniformly hunif (hF.mono fun _ hi ↦ (hi.2.2 n).1),
      exists_tendsto_of_tendstoUniformly hunif (hF.mono fun _ hi ↦ (hi.2.2 n).2)⟩

end BoundedPiecewiseClosure

section ZRemotelyAlmostPeriodicClosure

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Constant functions are `ℤ`-almost periodic. -/
@[simp] theorem isZAlmostPeriodic_const (c : E) :
    IsZAlmostPeriodic (fun _ : ℝ ↦ c) := by
  refine ⟨isBoundedPiecewiseContinuousOnZ_const c, fun ε hε ↦ ?_⟩
  refine ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, ?_⟩⟩
  exact ⟨0, hε, fun _ ↦ by simp⟩

/-- Constant functions are `ℤ`-remotely almost periodic. -/
@[simp] theorem isZRemotelyAlmostPeriodic_const (c : E) :
    IsZRemotelyAlmostPeriodic (fun _ : ℝ ↦ c) :=
  (isZAlmostPeriodic_const c).isZRemotelyAlmostPeriodic

/-- Negation preserves `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem IsZRemotelyAlmostPeriodic.neg {f : ℝ → E} (hf : IsZRemotelyAlmostPeriodic f) :
    IsZRemotelyAlmostPeriodic (-f) := by
  refine ⟨hf.1.neg, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ ↦ ?_⟩
  simpa only [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff, Pi.neg_apply,
    neg_sub_neg, norm_sub_rev] using hτ

/-- Addition preserves `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem IsZRemotelyAlmostPeriodic.add {f g : ℝ → E}
    (hf : IsZRemotelyAlmostPeriodic f) (hg : IsZRemotelyAlmostPeriodic g) :
    IsZRemotelyAlmostPeriodic (f + g) := by
  refine ⟨hf.1.add hg.1, fun ε hε ↦ ?_⟩
  refine (hf.isRelativelyDenseInt_inter_zRAPTranslationSet hg (half_pos hε)).mono
    fun τ ⟨hτf, hτg⟩ ↦ ?_
  have hadd_le : limsup (fun t : ℝ ↦ ‖(f + g) (t + (τ : ℝ)) - (f + g) t‖) (atBot ⊔ atTop) ≤
      limsup (fun t : ℝ ↦ ‖f (t + (τ : ℝ)) - f t‖) (atBot ⊔ atTop) +
        limsup (fun t : ℝ ↦ ‖g (t + (τ : ℝ)) - g t‖) (atBot ⊔ atTop) := by
    have h1 : limsup (fun t : ℝ ↦ ‖(f + g) (t + (τ : ℝ)) - (f + g) t‖) (atBot ⊔ atTop) ≤
        limsup (fun t : ℝ ↦ ‖f (t + (τ : ℝ)) - f t‖ + ‖g (t + (τ : ℝ)) - g t‖)
          (atBot ⊔ atTop) :=
      limsup_le_limsup (Eventually.of_forall fun t ↦ by
        simpa only [Pi.add_apply, add_sub_add_comm] using norm_add_le (f (t + (τ : ℝ)) - f t)
          (g (t + (τ : ℝ)) - g t))
        (isCoboundedUnder_norm_sub_zero (f + g) τ)
        (isBoundedUnder_le_add (isBoundedUnder_norm_sub_of_bdd hf.1.1 τ)
          (isBoundedUnder_norm_sub_of_bdd hg.1.1 τ))
    have h2 := limsup_add_le (f := atBot ⊔ atTop)
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
      (isBoundedUnder_norm_sub_of_bdd hf.1.1 τ)
      (isCoboundedUnder_norm_sub_zero g τ)
      (isBoundedUnder_norm_sub_of_bdd hg.1.1 τ)
    exact h1.trans h2
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  exact hadd_le.trans_lt (by
    linarith [mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτf),
      mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτg)])

/-- Subtraction preserves `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem IsZRemotelyAlmostPeriodic.sub {f g : ℝ → E}
    (hf : IsZRemotelyAlmostPeriodic f) (hg : IsZRemotelyAlmostPeriodic g) :
    IsZRemotelyAlmostPeriodic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem IsZRemotelyAlmostPeriodic.smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : ℝ → E} (hf : IsZRemotelyAlmostPeriodic f) :
    IsZRemotelyAlmostPeriodic (c • f) := by
  have hbr := hf.1.smul c
  refine ⟨hbr, fun ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc
    refine ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, ?_⟩⟩
    simpa only [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff, zero_smul, Pi.zero_apply,
      sub_zero, norm_zero, limsup_const] using hε
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine (hf.2 (ε / ‖c‖) (div_pos hε hc_pos)).mono fun τ hτ ↦ ?_
    rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
    rw [limsup_norm_sub_lt_iff_of_bdd hbr.1]
    obtain ⟨η, hη, R, hR⟩ := (limsup_norm_sub_lt_iff_of_bdd hf.1.1 τ (ε / ‖c‖)).1
      (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτ))
    refine ⟨‖c‖ * η, (lt_div_iff₀' hc_pos).1 hη, R, fun t ht ↦ ?_⟩
    simpa only [Pi.smul_apply, ← smul_sub, norm_smul] using
      mul_le_mul_of_nonneg_left (hR t ht) hc_pos.le

/-- Post-composition by a continuous linear map preserves
`PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem IsZRemotelyAlmostPeriodic.continuousLinearMap_comp [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {f : ℝ → E}
    (hf : IsZRemotelyAlmostPeriodic f) :
    IsZRemotelyAlmostPeriodic (L ∘ f) := by
  have hbr := hf.1.continuousLinearMap_comp L
  refine ⟨hbr, fun ε hε ↦ ?_⟩
  refine (hf.2 (ε / (‖L‖ + 1)) (div_pos hε (by positivity))).mono fun τ hτ ↦ ?_
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  rw [limsup_norm_sub_lt_iff_of_bdd hbr.1]
  obtain ⟨η, hη, R, hR⟩ := (limsup_norm_sub_lt_iff_of_bdd hf.1.1 τ (ε / (‖L‖ + 1))).1
    (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτ))
  have hη' : ‖L‖ * η < ε := by
    have h0 : 0 ≤ η := (norm_nonneg _).trans (hR R (le_abs_self R))
    have h1 : ‖L‖ * η ≤ (‖L‖ + 1) * η := by nlinarith
    exact h1.trans_lt ((lt_div_iff₀' (by positivity : 0 < ‖L‖ + 1)).1 hη)
  refine ⟨‖L‖ * η, hη', R, fun t ht ↦ ?_⟩
  calc ‖(L ∘ f) (t + (τ : ℝ)) - (L ∘ f) t‖
      = ‖L (f (t + (τ : ℝ)) - f t)‖ := by simp only [Function.comp_apply, map_sub]
    _ ≤ ‖L‖ * ‖f (t + (τ : ℝ)) - f t‖ := L.le_opNorm _
    _ ≤ ‖L‖ * η := mul_le_mul_of_nonneg_left (hR t ht) (norm_nonneg L)

/-- Shifting by an integer preserves `PaperLib.Function.IsZRemotelyAlmostPeriodic`. -/
theorem IsZRemotelyAlmostPeriodic.comp_add_int {f : ℝ → E}
    (hf : IsZRemotelyAlmostPeriodic f) (m : ℤ) :
    IsZRemotelyAlmostPeriodic (fun t : ℝ ↦ f (t + (m : ℝ))) := by
  have hbr := hf.1.comp_add_int m
  refine ⟨hbr, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ ↦ ?_⟩
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  refine (limsup_norm_sub_lt_iff_of_bdd hbr.1 (τ : ℝ) ε).2 ?_
  obtain ⟨η, hη, R, hR⟩ := (limsup_norm_sub_lt_iff_of_bdd hf.1.1 τ ε).1
    (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτ))
  refine ⟨η, hη, R + |(m : ℝ)|, fun t ht ↦ ?_⟩
  simpa only [add_right_comm] using hR (t + (m : ℝ)) (abs_shift_ge_of_ge ht)

/-- Uniform limits of `ℤ`-remotely almost periodic functions are `ℤ`-remotely almost periodic when
`E` is complete. -/
theorem IsZRemotelyAlmostPeriodic.of_tendstoUniformly [CompleteSpace E]
    {ι : Type*} {p : Filter ι} [NeBot p] {F : ι → ℝ → E} {f : ℝ → E}
    (hF : ∀ᶠ i in p, IsZRemotelyAlmostPeriodic (F i))
    (hunif : TendstoUniformly F f p) : IsZRemotelyAlmostPeriodic f := by
  have hbr := IsBoundedPiecewiseContinuousOnZ.of_tendstoUniformly (hF.mono fun _ hi ↦ hi.1) hunif
  have hunif_m := Metric.tendstoUniformly_iff.1 hunif
  refine ⟨hbr, fun ε hε ↦ ?_⟩
  obtain ⟨i, hi, hdist⟩ := (hF.and (hunif_m (ε / 4) (by positivity))).exists
  refine (hi.2 (ε / 3) (by positivity)).mono fun τ hτ ↦ ?_
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  rw [limsup_norm_sub_lt_iff_of_bdd hbr.1]
  obtain ⟨η, hη, R, hR⟩ := (limsup_norm_sub_lt_iff_of_bdd hi.1.1 τ (ε / 3)).1
    (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτ))
  refine ⟨ε / 4 + η + ε / 4, by linarith, R, fun t ht ↦ ?_⟩
  have hd1 : ‖f (t + (τ : ℝ)) - F i (t + (τ : ℝ))‖ ≤ ε / 4 := by
    simpa only [dist_eq_norm] using (hdist (t + (τ : ℝ))).le
  have hd2 : ‖F i t - f t‖ ≤ ε / 4 := by
    simpa only [dist_comm, dist_eq_norm] using (hdist t).le
  calc ‖f (t + (τ : ℝ)) - f t‖
      ≤ ‖f (t + (τ : ℝ)) - F i (t + (τ : ℝ))‖ +
          ‖F i (t + (τ : ℝ)) - F i t‖ + ‖F i t - f t‖ := norm_sub_three_le _ _ _ _
    _ ≤ ε / 4 + η + ε / 4 := by linarith [hR t ht]

end ZRemotelyAlmostPeriodicClosure

/-! ### Section 4: Local Bochner Integrability -/

section Integrability

/-- Every function in `BR(ℝ, E)` is interval integrable on `[a, b]` for all `a, b : ℝ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsBoundedPiecewiseContinuousOnZ f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.1
  have hunit : ∀ n : ℤ, IntervalIntegrable f volume (n : ℝ) ((n + 1 : ℤ) : ℝ) := fun n ↦ by
    have hle : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    have hcont : ContinuousOn f (Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ)) := by
      intro t ht
      refine (hf.2.1 t fun k hk ↦ ?_).continuousWithinAt
      have h1 : n < k := by exact_mod_cast (hk ▸ ht.1)
      have h2 : k < n + 1 := by exact_mod_cast (hk ▸ ht.2)
      omega
    have haesm : AEStronglyMeasurable f (volume.restrict (Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ))) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    refine ⟨haesm, .restrict_of_bounded (C := M) measure_Ioo_lt_top
      (ae_of_all _ fun t ↦ hM _ ⟨t, rfl⟩)⟩
  have hstep : ∀ (a₀ : ℤ) (k : ℕ),
      IntervalIntegrable f volume (a₀ : ℝ) ((a₀ + (k : ℤ) : ℤ) : ℝ) := fun a₀ k ↦ by
    simpa using IntervalIntegrable.trans_iterate (a := fun j : ℕ ↦ ((a₀ + (j : ℤ) : ℤ) : ℝ))
      (n := k) fun j _ ↦ by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hunit (a₀ + (j : ℤ))
  let lo : ℤ := ⌊min a b⌋
  let hi : ℤ := ⌈max a b⌉
  have hlohi : lo ≤ hi := by
    have h1 : (lo : ℝ) ≤ min a b := Int.floor_le (min a b)
    have h2 : max a b ≤ (hi : ℝ) := Int.le_ceil (max a b)
    have h12 : (lo : ℝ) ≤ (hi : ℝ) :=
      h1.trans ((min_le_left a b |>.trans (le_max_left a b)).trans h2)
    exact_mod_cast h12
  have heq : lo + ((hi - lo).toNat : ℤ) = hi := by omega
  have hbig : IntervalIntegrable f volume (lo : ℝ) (hi : ℝ) := by
    rw [← heq]; exact hstep lo (hi - lo).toNat
  refine hbig.mono_set ?_
  rw [uIcc_of_le (Int.cast_le.mpr hlohi)]
  exact uIcc_subset_Icc
    ⟨(Int.floor_le (min a b)).trans (min_le_left a b),
      (le_max_left a b).trans (Int.le_ceil (max a b))⟩
    ⟨(Int.floor_le (min a b)).trans (min_le_right a b),
      (le_max_right a b).trans (Int.le_ceil (max a b))⟩

/-- Every function in `BR(ℝ, E)` is locally Bochner integrable on `ℝ`. -/
theorem IsBoundedPiecewiseContinuousOnZ.locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsBoundedPiecewiseContinuousOnZ f) :
    LocallyIntegrable f volume := fun x ↦ by
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (hf.intervalIntegrable (x - 1) (x + 1)).1.mono_set Ioo_subset_Ioc_self

/-- Every `ℤ`-remotely almost periodic function is locally Bochner integrable on `ℝ`. -/
theorem IsZRemotelyAlmostPeriodic.locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsZRemotelyAlmostPeriodic f) :
    LocallyIntegrable f volume :=
  hf.1.locallyIntegrable

/-- For `f ∈ BR(ℝ, E)` bounded by `M` and `a ≤ b`, `∫ t in a..b, ‖f t‖ ≤ M * (b - a)`. -/
theorem IsBoundedPiecewiseContinuousOnZ.integral_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsBoundedPiecewiseContinuousOnZ f) {M a b : ℝ}
    (hM : ∀ t : ℝ, ‖f t‖ ≤ M) (hab : a ≤ b) :
    ∫ t in a..b, ‖f t‖ ≤ M * (b - a) := by
  have hint := (hf.intervalIntegrable a b).norm
  have hle : ∫ t in a..b, ‖f t‖ ≤ ∫ _ in a..b, M :=
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t _ ↦ hM t
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm M] using hle

/-- For `f ∈ BR(ℝ, E)` bounded by `M` and `a ≤ b`, `‖∫ t in a..b, f t‖ ≤ M * (b - a)`. -/
theorem IsBoundedPiecewiseContinuousOnZ.norm_integral_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IsBoundedPiecewiseContinuousOnZ f) {M a b : ℝ}
    (hM : ∀ t : ℝ, ‖f t‖ ≤ M) (hab : a ≤ b) :
    ‖∫ t in a..b, f t‖ ≤ M * (b - a) :=
  (intervalIntegral.norm_integral_le_integral_norm hab).trans (hf.integral_norm_le hM hab)

end Integrability

/-! ### Section 5: Floor and Uniform-on-Balls Lipschitz Compositions -/

section Compositions

/-- Pre-composing a remotely almost periodic function with `Int.floor` produces a `ℤ`-remotely
almost periodic function. -/
theorem IsRemotelyAlmostPeriodic.comp_floor_isZRemotelyAlmostPeriodic {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) :
    IsZRemotelyAlmostPeriodic (fun t : ℝ ↦ f ⌊t⌋) := by
  have hrap := isRemotelyAlmostPeriodic_iff.1 hf
  have hbdd : Bornology.IsBounded (Set.range fun t : ℝ ↦ f ⌊t⌋) :=
    hrap.1.subset (by rintro _ ⟨t, rfl⟩; exact ⟨(⌊t⌋ : ℝ), rfl⟩)
  have hcont : ∀ t : ℝ, (∀ n : ℤ, t ≠ n) → ContinuousAt (fun s : ℝ ↦ f ⌊s⌋) t := fun t ht ↦ by
    have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (fun h ↦ ht ⌊t⌋ h.symm)
    have hmem : Ioo (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ) + 1) ∈ 𝓝 t :=
      Ioo_mem_nhds hlt (Int.lt_floor_add_one t)
    refine (continuousAt_const (y := f (⌊t⌋ : ℝ))).congr ?_
    filter_upwards [hmem] with s hs
    have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
    simp only [hfl]
  have hlim : ∀ n : ℤ, (∃ lL : E, Tendsto (fun t : ℝ ↦ f ⌊t⌋) (𝓝[<] (n : ℝ)) (𝓝 lL)) ∧
      (∃ lR : E, Tendsto (fun t : ℝ ↦ f ⌊t⌋) (𝓝[>] (n : ℝ)) (𝓝 lR)) := fun n ↦ by
    refine ⟨⟨f ((n - 1 : ℤ) : ℝ), tendsto_const_nhds.congr' ?_⟩,
      ⟨f (n : ℝ), tendsto_const_nhds.congr' ?_⟩⟩
    · have hmem : Ioo ((n - 1 : ℤ) : ℝ) (n : ℝ) ∈ 𝓝[<] (n : ℝ) := by
        rw [← Ioi_inter_Iio, inter_comm]
        exact inter_mem_nhdsWithin (Iio (n : ℝ))
          (Ioi_mem_nhds (a := ((n - 1 : ℤ) : ℝ)) (b := (n : ℝ)) (by push_cast; linarith))
      filter_upwards [hmem] with s hs
      have hfl : ⌊s⌋ = n - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast at hs ⊢; linarith [hs.1], by push_cast at hs ⊢; linarith [hs.2]⟩
      simp only [hfl]
    · have hmem : Ioo (n : ℝ) ((n + 1 : ℤ) : ℝ) ∈ 𝓝[>] (n : ℝ) := by
        rw [← Ioi_inter_Iio]
        exact inter_mem_nhdsWithin (Ioi (n : ℝ))
          (Iio_mem_nhds (a := ((n + 1 : ℤ) : ℝ)) (b := (n : ℝ)) (by push_cast; linarith))
      filter_upwards [hmem] with s hs
      have hfl : ⌊s⌋ = n :=
        Int.floor_eq_iff.mpr ⟨hs.1.le, by push_cast at hs ⊢; linarith [hs.2]⟩
      simp only [hfl]
  refine ⟨⟨hbdd, hcont, hlim⟩, fun ε hε ↦ ?_⟩
  refine (hf.isRelativelyDenseInt_preimage_remoteTranslationSet hε).mono fun τ hτ ↦ ?_
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff,
    limsup_norm_sub_lt_iff_of_bdd hbdd]
  obtain ⟨η, hη, R, hR⟩ :=
    (limsup_norm_sub_lt_iff_of_bdd hrap.1 (τ : ℝ) ε).1
      (mem_remoteTranslationSet_iff.1 hτ)
  refine ⟨η, hη, max R 0 + 1, fun t ht ↦ ?_⟩
  have hfl_abs : R ≤ |(⌊t⌋ : ℝ)| := by
    have h1 : |t - (⌊t⌋ : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    have h2 : |t| ≤ |(⌊t⌋ : ℝ)| + 1 := by
      calc |t| = |(t - (⌊t⌋ : ℝ)) + (⌊t⌋ : ℝ)| := by ring_nf
        _ ≤ |t - (⌊t⌋ : ℝ)| + |(⌊t⌋ : ℝ)| := abs_add_le _ _
        _ ≤ 1 + |(⌊t⌋ : ℝ)| := add_le_add h1 le_rfl
        _ = |(⌊t⌋ : ℝ)| + 1 := add_comm _ _
    linarith [le_max_left R 0]
  have hfl_shift : ⌊t + (τ : ℝ)⌋ = ⌊t⌋ + τ := Int.floor_add_intCast t τ
  simpa only [hfl_shift, Int.cast_add] using hR (⌊t⌋ : ℝ) hfl_abs

private lemma norm_sub_comp_ball_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {F : ℝ → E₁ → E₂} {R K : ℝ}
    (hK : ∀ t : ℝ, ∀ x ∈ Metric.closedBall (0 : E₁) R, ∀ y ∈ Metric.closedBall (0 : E₁) R,
      ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    {G : ℝ → BoundedContinuousFunction (Metric.closedBall (0 : E₁) R) E₂}
    (hGF : ∀ (t : ℝ) (x : Metric.closedBall (0 : E₁) R), G t x = F t x)
    {s t : ℝ} {x y : E₁} (hx : x ∈ Metric.closedBall (0 : E₁) R)
    (hy : y ∈ Metric.closedBall (0 : E₁) R) :
    ‖F s x - F t y‖ ≤ ‖G s - G t‖ + K * ‖x - y‖ := by
  calc ‖F s x - F t y‖
      ≤ ‖F s x - F t x‖ + ‖F t x - F t y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖(G s - G t) ⟨x, hx⟩‖ + ‖F t x - F t y‖ := by
        rw [sub_apply, hGF s ⟨x, hx⟩, hGF t ⟨x, hx⟩]
    _ ≤ ‖G s - G t‖ + K * ‖x - y‖ :=
        add_le_add (BoundedContinuousFunction.norm_coe_le_norm _ _) (hK t x hx y hy)

private lemma tendsto_comp_ball_of_tendsto {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {F : ℝ → E₁ → E₂} {R K : ℝ}
    (hK : ∀ t : ℝ, ∀ x ∈ Metric.closedBall (0 : E₁) R, ∀ y ∈ Metric.closedBall (0 : E₁) R,
      ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    {G : ℝ → BoundedContinuousFunction (Metric.closedBall (0 : E₁) R) E₂}
    (hG_cont : Continuous G)
    (hGF : ∀ (t : ℝ) (x : Metric.closedBall (0 : E₁) R), G t x = F t x)
    {φ : ℝ → E₁} (hφ_mem : ∀ s : ℝ, φ s ∈ Metric.closedBall (0 : E₁) R)
    {l : Filter ℝ} {t₀ : ℝ} {x₀ : E₁} (hx₀ : x₀ ∈ Metric.closedBall (0 : E₁) R)
    (hl_t : Tendsto (fun s : ℝ ↦ s) l (𝓝 t₀)) (hl_φ : Tendsto φ l (𝓝 x₀)) :
    Tendsto (fun s : ℝ ↦ F s (φ s)) l (𝓝 (F t₀ x₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ norm_nonneg _)
    (fun s ↦ norm_sub_comp_ball_le hK hGF (hφ_mem s) hx₀)
  have h1 : Tendsto (fun s : ℝ ↦ ‖G s - G t₀‖) l (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 (hG_cont.continuousAt.tendsto.comp hl_t))
  have h2 : Tendsto (fun s : ℝ ↦ K * ‖φ s - x₀‖) l (𝓝 (K * 0)) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hl_φ).const_mul K
  simpa only [mul_zero, add_zero] using h1.add h2

/-- Composing a `ℤ`-remotely almost periodic function `φ` with a map `F : ℝ → E₁ → E₂` that is
Lipschitz in its second argument on every closed ball around `0` and `RAP` as a map into
`BoundedContinuousFunction (Metric.closedBall (0 : E₁) R) E₂` produces a `ℤ`-remotely almost
periodic function. -/
theorem IsZRemotelyAlmostPeriodic.comp_uniformOnClosedBall_lipschitz
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {φ : ℝ → E₁} (hφ : IsZRemotelyAlmostPeriodic φ) {F : ℝ → E₁ → E₂}
    (hF : ∀ R > 0,
      (∃ K ≥ 0, ∀ t : ℝ, ∀ x ∈ Metric.closedBall (0 : E₁) R,
        ∀ y ∈ Metric.closedBall (0 : E₁) R, ‖F t x - F t y‖ ≤ K * ‖x - y‖) ∧
      (∃ G : ℝ → BoundedContinuousFunction (Metric.closedBall (0 : E₁) R) E₂,
        IsRemotelyAlmostPeriodic G ∧
        ∀ (t : ℝ) (x : Metric.closedBall (0 : E₁) R), G t x = F t x)) :
    IsZRemotelyAlmostPeriodic (fun t : ℝ ↦ F t (φ t)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hφ.1.1
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  have hφ_mem : ∀ t : ℝ, φ t ∈ Metric.closedBall (0 : E₁) R := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM _ ⟨t, rfl⟩).trans ((le_max_left M 0).trans (by linarith))
  obtain ⟨⟨K, hK_nn, hK⟩, ⟨G, hG_rap, hGF⟩⟩ := hF R hR
  have hG_info := isRemotelyAlmostPeriodic_iff.1 hG_rap
  have hG_cont : Continuous G := hG_info.2.1.continuous
  have hbdd : Bornology.IsBounded (Set.range fun t : ℝ ↦ F t (φ t)) := by
    obtain ⟨MG, hMG⟩ := isBounded_iff_forall_norm_le.1 hG_info.1
    refine isBounded_iff_forall_norm_le.2 ⟨MG, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [← hGF t ⟨φ t, hφ_mem t⟩]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (hMG _ ⟨t, rfl⟩)
  have hcont : ∀ t : ℝ, (∀ n : ℤ, t ≠ n) → ContinuousAt (fun s : ℝ ↦ F s (φ s)) t :=
    fun t ht ↦ tendsto_comp_ball_of_tendsto hK hG_cont hGF hφ_mem (hφ_mem t)
      tendsto_id (hφ.1.2.1 t ht)
  have hlim : ∀ n : ℤ,
      (∃ lL : E₂, Tendsto (fun s : ℝ ↦ F s (φ s)) (𝓝[<] (n : ℝ)) (𝓝 lL)) ∧
      (∃ lR : E₂, Tendsto (fun s : ℝ ↦ F s (φ s)) (𝓝[>] (n : ℝ)) (𝓝 lR)) := fun n ↦ by
    obtain ⟨⟨lL, hlL⟩, ⟨lR, hlR⟩⟩ := hφ.1.2.2 n
    have hlL_mem : lL ∈ Metric.closedBall (0 : E₁) R :=
      Metric.isClosed_closedBall.mem_of_tendsto hlL (Eventually.of_forall hφ_mem)
    have hlR_mem : lR ∈ Metric.closedBall (0 : E₁) R :=
      Metric.isClosed_closedBall.mem_of_tendsto hlR (Eventually.of_forall hφ_mem)
    exact ⟨⟨F (n : ℝ) lL, tendsto_comp_ball_of_tendsto hK hG_cont hGF hφ_mem hlL_mem
        nhdsWithin_le_nhds hlL⟩,
      ⟨F (n : ℝ) lR, tendsto_comp_ball_of_tendsto hK hG_cont hGF hφ_mem hlR_mem
        nhdsWithin_le_nhds hlR⟩⟩
  refine ⟨⟨hbdd, hcont, hlim⟩, fun ε hε ↦ ?_⟩
  let η : ℝ := ε / (2 * (K + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hG_zrap := hG_rap.isZRemotelyAlmostPeriodic
  refine (hG_zrap.isRelativelyDenseInt_inter_zRAPTranslationSet hφ hη).mono
    fun τ ⟨hτG, hτφ⟩ ↦ ?_
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  refine (limsup_norm_sub_lt_iff_of_bdd hbdd (τ : ℝ) ε).2 ?_
  obtain ⟨θ₁, hθ₁, R₁, hR₁⟩ := (limsup_norm_sub_lt_iff_of_bdd hG_info.1 (τ : ℝ) η).1
    (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτG))
  obtain ⟨θ₂, hθ₂, R₂, hR₂⟩ := (limsup_norm_sub_lt_iff_of_bdd hφ.1.1 (τ : ℝ) η).1
    (mem_remoteTranslationSet_iff.1 (mem_zRAPTranslationSet_iff.1 hτφ))
  have hbd_lt : K * θ₂ + θ₁ < ε := by
    have hKθ₂ : K * θ₂ ≤ K * η := mul_le_mul_of_nonneg_left hθ₂.le hK_nn
    have hsum : (K + 1) * η = ε / 2 := by
      dsimp only [η]
      field_simp
    linarith
  refine ⟨K * θ₂ + θ₁, hbd_lt, max R₁ R₂, fun t ht ↦ ?_⟩
  have hG_step : ‖G (t + (τ : ℝ)) - G t‖ ≤ θ₁ := hR₁ t ((le_max_left R₁ R₂).trans ht)
  have hφ_step : ‖φ (t + (τ : ℝ)) - φ t‖ ≤ θ₂ := hR₂ t ((le_max_right R₁ R₂).trans ht)
  have h1 : ‖F (t + (τ : ℝ)) (φ (t + (τ : ℝ))) - F (t + (τ : ℝ)) (φ t)‖ ≤
      K * ‖φ (t + (τ : ℝ)) - φ t‖ :=
    hK (t + (τ : ℝ)) (φ (t + (τ : ℝ))) (hφ_mem _) (φ t) (hφ_mem _)
  have h2 : ‖F (t + (τ : ℝ)) (φ t) - F t (φ t)‖ ≤ ‖G (t + (τ : ℝ)) - G t‖ := by
    rw [← hGF (t + (τ : ℝ)) ⟨φ t, hφ_mem t⟩, ← hGF t ⟨φ t, hφ_mem t⟩, ← sub_apply]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
  calc ‖F (t + (τ : ℝ)) (φ (t + (τ : ℝ))) - F t (φ t)‖
      ≤ ‖F (t + (τ : ℝ)) (φ (t + (τ : ℝ))) - F (t + (τ : ℝ)) (φ t)‖ +
          ‖F (t + (τ : ℝ)) (φ t) - F t (φ t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * ‖φ (t + (τ : ℝ)) - φ t‖ + ‖G (t + (τ : ℝ)) - G t‖ := add_le_add h1 h2
    _ ≤ K * θ₂ + θ₁ := add_le_add (mul_le_mul_of_nonneg_left hφ_step hK_nn) hG_step

/-- Two-argument floor composition: if `φ` is remotely almost periodic and `G : ℝ → E → E → E₂`
is Lipschitz in the pair `(x, y) ∈ E × E` on every closed ball around `0` and `RAP` as a map into
`BoundedContinuousFunction (Metric.closedBall (0 : E × E) R) E₂`, then `t ↦ G t (φ t) (φ ⌊t⌋)` is
`ℤ`-remotely almost periodic. -/
theorem IsRemotelyAlmostPeriodic.comp_pair_floor_uniformOnClosedBall_lipschitz
    {E E₂ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E₂]
    {φ : ℝ → E} (hφ : IsRemotelyAlmostPeriodic φ) {G : ℝ → E → E → E₂}
    (hG : ∀ R > 0,
      (∃ K ≥ 0, ∀ t : ℝ, ∀ p ∈ Metric.closedBall (0 : E × E) R,
        ∀ q ∈ Metric.closedBall (0 : E × E) R,
          ‖G t p.1 p.2 - G t q.1 q.2‖ ≤ K * ‖p - q‖) ∧
      (∃ H : ℝ → BoundedContinuousFunction (Metric.closedBall (0 : E × E) R) E₂,
        IsRemotelyAlmostPeriodic H ∧
        ∀ (t : ℝ) (p : Metric.closedBall (0 : E × E) R), H t p = G t p.1.1 p.1.2)) :
    IsZRemotelyAlmostPeriodic (fun t : ℝ ↦ G t (φ t) (φ ⌊t⌋)) :=
  (hφ.isZRemotelyAlmostPeriodic.prodMk
    hφ.comp_floor_isZRemotelyAlmostPeriodic).comp_uniformOnClosedBall_lipschitz
    (F := fun t (p : E × E) ↦ G t p.1 p.2) hG

end Compositions

/-! ### Section 6: Sharp Uniform-Continuity Characterization and Counterexample -/

section UniformContinuityCharacterization

/-- Sharp characterization: `RAP(ℝ, E) = ℤRAP(ℝ, E) ∩ UC(ℝ, E)`. -/
theorem isRemotelyAlmostPeriodic_iff_isZRemotelyAlmostPeriodic_and_uniformContinuous
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    IsRemotelyAlmostPeriodic f ↔ IsZRemotelyAlmostPeriodic f ∧ UniformContinuous f := by
  constructor
  · intro hf
    exact ⟨hf.isZRemotelyAlmostPeriodic, (isRemotelyAlmostPeriodic_iff.1 hf).2.1⟩
  · rintro ⟨hf_zrap, hf_uc⟩
    refine isRemotelyAlmostPeriodic_iff.2 ⟨hf_zrap.1.1, hf_uc, fun ε hε ↦ ?_⟩
    refine (hf_zrap.2 ε hε).isRelativelyDenseReal_intCast.mono ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact mem_zRAPTranslationSet_iff.1 hτ

/-- The continuous bounded shrinking-tent function
`w(t) = max 0 (1 - 2 * (|⌊t⌋| + 2) * |t - ⌊t⌋ - 1 / 2|)` separating
`ℤRAP(ℝ, ℝ) ∩ C_b(ℝ, ℝ)` from `RAP(ℝ, ℝ)`. -/
@[expose] noncomputable def shrinkingTent (t : ℝ) : ℝ :=
  max 0 (1 - 2 * ((|⌊t⌋| : ℝ) + 2) * |t - (⌊t⌋ : ℝ) - 1 / 2|)

/-- Definitional unfolding of `PaperLib.Function.shrinkingTent`. -/
theorem shrinkingTent_def (t : ℝ) :
    shrinkingTent t = max 0 (1 - 2 * ((|⌊t⌋| : ℝ) + 2) * |t - (⌊t⌋ : ℝ) - 1 / 2|) := rfl

private lemma shrinkingTent_nonneg (t : ℝ) : 0 ≤ shrinkingTent t :=
  le_max_left _ _

private lemma shrinkingTent_le_one (t : ℝ) : shrinkingTent t ≤ 1 := by
  rw [shrinkingTent_def]
  refine max_le zero_le_one ?_
  have hpos : 0 ≤ 2 * ((|⌊t⌋| : ℝ) + 2) * |t - (⌊t⌋ : ℝ) - 1 / 2| := by positivity
  linarith

private lemma shrinkingTent_eq_zero_near_int (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) - 1 / 4) ((n : ℝ) + 1 / 4)) : shrinkingTent t = 0 := by
  rw [shrinkingTent_def, max_eq_left_iff]
  rcases le_or_gt (n : ℝ) t with hnt | hnt
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hnt, by linarith [ht.2]⟩
    have hdist : 1 / 4 ≤ |t - (n : ℝ) - 1 / 2| := by
      rw [abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.2]
    have hcoeff : (4 : ℝ) ≤ 2 * ((|n| : ℝ) + 2) := by
      have hn0 : (0 : ℝ) ≤ (|n| : ℝ) := by positivity
      linarith
    have hprod : 1 ≤ 2 * ((|n| : ℝ) + 2) * |t - (n : ℝ) - 1 / 2| := by
      calc (1 : ℝ) = 4 * (1 / 4) := by norm_num
        _ ≤ 2 * ((|n| : ℝ) + 2) * |t - (n : ℝ) - 1 / 2| :=
            mul_le_mul hcoeff hdist (by norm_num) (by positivity)
    rw [hfl]; linarith
  · have hfl : ⌊t⌋ = n - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [hnt]⟩
    rw [hfl]
    push_cast
    have hdist : 1 / 4 ≤ |t - ((n : ℝ) - 1) - 1 / 2| := by
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
    have hcoeff : (4 : ℝ) ≤ 2 * (|(n : ℝ) - 1| + 2) := by
      have hn0 : (0 : ℝ) ≤ |(n : ℝ) - 1| := abs_nonneg _
      linarith
    have hprod : 1 ≤ 2 * (|(n : ℝ) - 1| + 2) * |t - ((n : ℝ) - 1) - 1 / 2| := by
      calc (1 : ℝ) = 4 * (1 / 4) := by norm_num
        _ ≤ 2 * (|(n : ℝ) - 1| + 2) * |t - ((n : ℝ) - 1) - 1 / 2| :=
            mul_le_mul hcoeff hdist (by norm_num) (by positivity)
    linarith

/-- `PaperLib.Function.shrinkingTent` is continuous on `ℝ`. -/
theorem continuous_shrinkingTent : Continuous shrinkingTent := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases ht : ∃ n : ℤ, t = (n : ℝ)
  · obtain ⟨n, rfl⟩ := ht
    have hmem : Set.Icc ((n : ℝ) - 1 / 4) ((n : ℝ) + 1 / 4) ∈ 𝓝 (n : ℝ) :=
      Icc_mem_nhds (by linarith) (by linarith)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hmem] with s hs
    exact (shrinkingTent_eq_zero_near_int n hs).symm
  · push Not at ht
    have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (fun h ↦ ht ⌊t⌋ h.symm)
    have hmem : Ioo (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ) + 1) ∈ 𝓝 t :=
      Ioo_mem_nhds hlt (Int.lt_floor_add_one t)
    have hcont : Continuous (fun s : ℝ ↦
        max (0 : ℝ) (1 - 2 * ((|⌊t⌋| : ℝ) + 2) * |s - (⌊t⌋ : ℝ) - 1 / 2|)) :=
      continuous_const.max (continuous_const.sub (continuous_const.mul
        ((continuous_id.sub continuous_const).sub continuous_const).abs))
    refine hcont.continuousAt.congr ?_
    filter_upwards [hmem] with s hs
    have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
    simp only [shrinkingTent_def, hfl]

/-- `PaperLib.Function.shrinkingTent` has bounded range in `ℝ`. -/
theorem isBounded_range_shrinkingTent : Bornology.IsBounded (Set.range shrinkingTent) := by
  refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Real.norm_of_nonneg (shrinkingTent_nonneg t)]
  exact shrinkingTent_le_one t

private lemma abs_max_zero_one_sub_le (x y : ℝ) :
    |max (0 : ℝ) (1 - x) - max (0 : ℝ) (1 - y)| ≤ |x - y| := by
  rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
  · simp only [max_eq_left (sub_nonpos.2 hx), max_eq_left (sub_nonpos.2 hy), sub_self, abs_zero,
      abs_nonneg]
  · rw [max_eq_left (sub_nonpos.2 hx), max_eq_right (sub_nonneg.2 hy), zero_sub, abs_neg,
      abs_of_nonneg (sub_nonneg.2 hy), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right (sub_nonneg.2 hx), max_eq_left (sub_nonpos.2 hy), sub_zero,
      abs_of_nonneg (sub_nonneg.2 hx), abs_of_nonpos (by linarith)]
    linarith
  · simp only [max_eq_right (sub_nonneg.2 hx), max_eq_right (sub_nonneg.2 hy)]
    rw [show (1 - x) - (1 - y) = y - x by ring, abs_sub_comm]

/-- `PaperLib.Function.shrinkingTent` is `ℤ`-remotely almost periodic. -/
theorem isZRemotelyAlmostPeriodic_shrinkingTent :
    IsZRemotelyAlmostPeriodic shrinkingTent := by
  refine ⟨IsBoundedPiecewiseContinuousOnZ.of_continuous
    isBounded_range_shrinkingTent continuous_shrinkingTent, fun ε hε ↦ ?_⟩
  refine PaperLib.Set.isRelativelyDenseInt_univ.mono fun τ _ ↦ ?_
  rw [mem_zRAPTranslationSet_iff, mem_remoteTranslationSet_iff]
  refine (limsup_norm_sub_lt_iff_of_bdd isBounded_range_shrinkingTent (τ : ℝ) ε).2 ?_
  refine ⟨ε / 2, half_lt_self hε, |(τ : ℝ)| + |(τ : ℝ)| / (ε / 2) + 2, fun t ht ↦ ?_⟩
  let n : ℤ := ⌊t⌋
  let u : ℝ := t - (n : ℝ) - 1 / 2
  have hfl_abs : |(τ : ℝ)| + |(τ : ℝ)| / (ε / 2) + 1 ≤ |(n : ℝ)| := by
    have h1 : |t - (n : ℝ)| ≤ 1 := by
      dsimp only [n]
      exact abs_le.mpr ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    have h2 : |t| ≤ |(n : ℝ)| + 1 := by
      calc |t| = |(t - (n : ℝ)) + (n : ℝ)| := by ring_nf
        _ ≤ |t - (n : ℝ)| + |(n : ℝ)| := abs_add_le _ _
        _ ≤ 1 + |(n : ℝ)| := add_le_add h1 le_rfl
        _ = |(n : ℝ)| + 1 := add_comm _ _
    linarith
  have hn_gt_tau : |(τ : ℝ)| < |(n : ℝ)| := by
    have hdiv : 0 ≤ |(τ : ℝ)| / (ε / 2) := by positivity
    linarith
  let C : ℝ := 2 * (|(n : ℝ)| - |(τ : ℝ)| + 2)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hA_ge : C ≤ 2 * ((|n| : ℝ) + 2) := by
    dsimp only [C]
    have _habs : (|n| : ℝ) = |(n : ℝ)| := rfl
    linarith [abs_nonneg (τ : ℝ)]
  have hB_ge : C ≤ 2 * ((|n + τ| : ℝ) + 2) := by
    dsimp only [C]
    have htri : |(n : ℝ)| - |(τ : ℝ)| ≤ |(n : ℝ) + (τ : ℝ)| := by
      have := abs_add_le ((n : ℝ) + (τ : ℝ)) (-(τ : ℝ))
      rw [add_neg_cancel_right, abs_neg] at this
      linarith
    have _habs : (|n + τ| : ℝ) = |(n : ℝ) + (τ : ℝ)| := rfl
    linarith
  have hfl_shift : ⌊t + (τ : ℝ)⌋ = n + τ := Int.floor_add_intCast t τ
  have hu_shift : t + (τ : ℝ) - (⌊t + (τ : ℝ)⌋ : ℝ) - 1 / 2 = u := by
    rw [hfl_shift]; push_cast; dsimp only [u]; ring
  rw [Real.norm_eq_abs]
  by_cases hu_big : 1 ≤ C * |u|
  · have h0_1 : shrinkingTent t = 0 := by
      rw [shrinkingTent_def, max_eq_left_iff]
      have hmul : 1 ≤ 2 * ((|n| : ℝ) + 2) * |u| :=
        hu_big.trans (mul_le_mul_of_nonneg_right hA_ge (abs_nonneg u))
      have hle : (⌊t⌋ : ℝ) = (n : ℝ) := rfl
      have hEq : t - (⌊t⌋ : ℝ) - 1 / 2 = u := rfl
      rw [hle, hEq]
      linarith
    have h0_2 : shrinkingTent (t + (τ : ℝ)) = 0 := by
      rw [shrinkingTent_def, max_eq_left_iff]
      have hmul : 1 ≤ 2 * ((|n + τ| : ℝ) + 2) * |u| :=
        hu_big.trans (mul_le_mul_of_nonneg_right hB_ge (abs_nonneg u))
      rw [hu_shift, hfl_shift]
      push_cast at hmul ⊢
      linarith
    rw [h0_1, h0_2, sub_self, abs_zero]
    exact (half_pos hε).le
  · push Not at hu_big
    have hu_lt : |u| < 1 / C := (lt_div_iff₀' hC_pos).2 hu_big
    have hdiff_le : |shrinkingTent (t + (τ : ℝ)) - shrinkingTent t| ≤
        2 * |(τ : ℝ)| * |u| := by
      have hst : |shrinkingTent (t + (τ : ℝ)) - shrinkingTent t| ≤
          |(2 * (|(n : ℝ) + (τ : ℝ)| + 2) * |u| - 2 * (|(n : ℝ)| + 2) * |u|)| := by
        have hfl_t : ⌊t⌋ = n := rfl
        have hu_t : t - (n : ℝ) - 1 / 2 = u := rfl
        rw [shrinkingTent_def, shrinkingTent_def, hu_shift, hfl_shift, hfl_t, hu_t]
        push_cast
        exact abs_max_zero_one_sub_le _ _
      have hfac : |(2 * (|(n : ℝ) + (τ : ℝ)| + 2) * |u| - 2 * (|(n : ℝ)| + 2) * |u|)| =
          2 * |(|(n : ℝ) + (τ : ℝ)| - |(n : ℝ)|)| * |u| := by
        have h1 : 2 * (|(n : ℝ) + (τ : ℝ)| + 2) * |u| - 2 * (|(n : ℝ)| + 2) * |u| =
            2 * (|(n : ℝ) + (τ : ℝ)| - |(n : ℝ)|) * |u| := by ring
        rw [h1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_abs]
      have htri : |(|(n : ℝ) + (τ : ℝ)| - |(n : ℝ)|)| ≤ |(τ : ℝ)| := by
        simpa only [add_sub_cancel_left] using
          abs_abs_sub_abs_le_abs_sub ((n : ℝ) + (τ : ℝ)) (n : ℝ)
      exact hst.trans (hfac ▸ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htri (by norm_num)) (abs_nonneg u))
    have hprod_le : 2 * |(τ : ℝ)| * |u| ≤ 2 * |(τ : ℝ)| * (1 / C) :=
      mul_le_mul_of_nonneg_left hu_lt.le (by positivity)
    have hsimp : 2 * |(τ : ℝ)| * (1 / C) = |(τ : ℝ)| / (|(n : ℝ)| - |(τ : ℝ)| + 2) := by
      dsimp only [C]; field_simp
    have hdiv_le : |(τ : ℝ)| / (|(n : ℝ)| - |(τ : ℝ)| + 2) ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < |(n : ℝ)| - |(τ : ℝ)| + 2)]
      have hden : |(τ : ℝ)| / (ε / 2) ≤ |(n : ℝ)| - |(τ : ℝ)| + 2 := by linarith
      calc |(τ : ℝ)| = (ε / 2) * (|(τ : ℝ)| / (ε / 2)) := by
            field_simp [(half_pos hε).ne']
        _ ≤ (ε / 2) * (|(n : ℝ)| - |(τ : ℝ)| + 2) :=
            mul_le_mul_of_nonneg_left hden (half_pos hε).le
    exact hdiff_le.trans (hprod_le.trans (hsimp ▸ hdiv_le))

/-- `PaperLib.Function.shrinkingTent` is not uniformly continuous on `ℝ`. -/
theorem not_uniformContinuous_shrinkingTent : ¬ UniformContinuous shrinkingTent := by
  intro huc
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.1 huc (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let n : ℕ := N + 1
  let h : ℝ := 1 / (2 * ((n : ℝ) + 2))
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    have h1 : h ≤ 1 / ((N : ℝ) + 1) := by
      dsimp only [h, n]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast; linarith
    exact h1.trans_lt hN
  let x : ℝ := (n : ℝ) + 1 / 2
  let y : ℝ := (n : ℝ) + 1 / 2 + h
  have hfl_x : ⌊x⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; dsimp only [x]; linarith,
      by push_cast; dsimp only [x]; linarith⟩
  have hh_le_quarter : h ≤ 1 / 6 := by
    dsimp only [h, n]
    refine (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6) ?_).trans_eq (by norm_num)
    push_cast; linarith
  have hfl_y : ⌊y⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; dsimp only [y]; linarith,
      by push_cast; dsimp only [y]; linarith [hh_le_quarter]⟩
  have hval_x : shrinkingTent x = 1 := by
    rw [shrinkingTent_def, hfl_x]
    have hz : x - ((n : ℤ) : ℝ) - 1 / 2 = 0 := by push_cast; dsimp only [x]; ring
    rw [hz, abs_zero, mul_zero, sub_zero]
    norm_num
  have hval_y : shrinkingTent y = 0 := by
    rw [shrinkingTent_def, hfl_y]
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have hz : |y - (n : ℝ) - 1 / 2| = h := by
      rw [show y - (n : ℝ) - 1 / 2 = h by dsimp only [y]; ring, abs_of_pos hh_pos]
    rw [hz]
    have hmul : 2 * ((n : ℝ) + 2) * h = 1 := by
      dsimp only [h]; field_simp
    rw [hmul, sub_self, max_self]
  have hdist : dist x y < δ := by
    rw [Real.dist_eq, show x - y = -h by dsimp only [x, y]; ring, abs_neg, abs_of_pos hh_pos]
    exact hh_lt
  have hbad := hδ_spec hdist
  rw [hval_x, hval_y, Real.dist_eq, sub_zero, abs_one] at hbad
  norm_num at hbad

/-- `PaperLib.Function.shrinkingTent` is continuous, bounded, and `ℤ`-remotely almost periodic, yet
not remotely almost periodic on `ℝ`. -/
theorem not_isRemotelyAlmostPeriodic_shrinkingTent :
    ¬ IsRemotelyAlmostPeriodic shrinkingTent := fun h ↦
  not_uniformContinuous_shrinkingTent
    (isRemotelyAlmostPeriodic_iff_isZRemotelyAlmostPeriodic_and_uniformContinuous.1 h).2

end UniformContinuityCharacterization

end PaperLib.Function
