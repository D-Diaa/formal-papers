module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PiecewiseGluing
public import PaperLib.Analysis.ODE.PiecewiseSmooth

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.Gronwall

/-!
# Piecewise-Continuous Functions and Piecewise-`C¹` Forward ODE Solutions

Reusable foundations (under standard Lean axioms) for piecewise-continuous functions on `[0, ∞)`
and piecewise-`C¹` forward solutions to time-dependent and discontinuous ODEs $\dot{x} = F(t, x)$
on a real normed space `E`:

1. **Piecewise-continuous functions on `[0, ∞)`**: `ODE.IsPiecewiseContinuousOn`,
   `ODE.HasFiniteDiscontinuitiesIci`, `ODE.IsLocallyBoundedOnIci`,
   `ODE.IsPiecewiseContinuousIci`, `ODE.IsBoundedPiecewiseContinuousIci`,
   `ODE.IsNonnegPiecewiseContinuousIci`, algebraic/clamp/shift/`ODE.glueForward` closures,
   `IntegrableOn` / `IntervalIntegrable`, and Heaviside switching (`ODE.heavisideSwitch`,
   `ODE.IsHeavisideStep`, `ODE.IsHeavisideIci`).
2. **Piecewise-`C¹` forward ODE solutions**: `ODE.IsPiecewiseForwardODESol` on `[0, T]` and
   `ODE.IsPiecewiseGlobalForwardODESol` on `[0, ∞)` with `_def`/`_iff`/projection/`ContDiffOn`/
   shift/congruence APIs and bridges to `ODE.IsLocalForwardODESol`, `ODE.IsGlobalForwardODESol`,
   and `ODE.IsGlobalODESolutionIci`.
3. **Gluing, uniqueness, and piecewise Picard–Lindelöf**: `ODE.IsPiecewiseForwardODESol.glue`,
   `ODE.IsPiecewiseForwardODESol.glueGlobal`, Heaviside gluing, compact-trap existence,
   Grönwall uniqueness (`ODE.eqOn_Icc_of_piecewiseForwardODESol`,
   `ODE.eqOn_Icc_of_lipschitzOn_piecewiseForwardODESol`,
   `ODE.eqOn_Ici_of_piecewiseForwardODESol`), and Picard–Lindelöf existence
   (`ODE.exists_isPiecewiseForwardODESol_of_subintervals`,
   `ODE.exists_isPiecewiseForwardODESol_of_lipschitz`,
   `ODE.exists_isPiecewiseGlobalForwardODESol_of_lipschitz`).
4. **Witnesses**: `ODE.piecewiseContinuousIci_heaviside_corner_witness` and
   `ODE.not_isPiecewiseContinuousIci_inv_sub_one`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

private lemma icc_left_nhds_pc {a b c t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Icc a c] t :=
  mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩
private lemma icc_right_nhds_pc {a b c t : ℝ} (ht : b < t) : Icc b c ∈ 𝓝[Icc a c] t :=
  mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds ht)) fun _ hs ↦ ⟨hs.2.le, hs.1.2⟩
private lemma icc_ici_nhds_pc {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩
private lemma ici_ici_nhds_pc {a b t : ℝ} (ht : b < t) : Ici b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Ioi_mem_nhds ht)) fun _ hs ↦ hs.2.le

/-! ## 1. Piecewise-Continuous Functions on `[0, ∞)` -/

section PiecewiseContinuousOn

variable {X : Type*} [TopologicalSpace X]

/-- Continuity on `Set.Ici 0` outside a finite set `S : Finset ℝ`. -/
def IsPiecewiseContinuousOn (S : Finset ℝ) (a : ℝ → X) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t
/-- Defining equality for `ODE.IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def (S : Finset ℝ) (a : ℝ → X) :
    IsPiecewiseContinuousOn S a =
      (∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t) := by rfl
/-- Characterization of `ODE.IsPiecewiseContinuousOn`. -/
@[simp, grind =]
theorem isPiecewiseContinuousOn_iff {S : Finset ℝ} {a : ℝ → X} :
    IsPiecewiseContinuousOn S a ↔ ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t :=
  Iff.rfl

/-- `S ⊆ Set.Ici 0` together with continuity on `Set.Ici 0 \ S`. -/
def HasFiniteDiscontinuitiesIci (S : Finset ℝ) (a : ℝ → X) : Prop :=
  (∀ s ∈ S, s ∈ Ici (0 : ℝ)) ∧ ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t
/-- Defining equality for `ODE.HasFiniteDiscontinuitiesIci`. -/
theorem hasFiniteDiscontinuitiesIci_def (S : Finset ℝ) (a : ℝ → X) :
    HasFiniteDiscontinuitiesIci S a = ((∀ s ∈ S, s ∈ Ici (0 : ℝ)) ∧
      ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t) := by rfl
/-- Characterization of `ODE.HasFiniteDiscontinuitiesIci`. -/
@[simp, grind =]
theorem hasFiniteDiscontinuitiesIci_iff {S : Finset ℝ} {a : ℝ → X} :
    HasFiniteDiscontinuitiesIci S a ↔ (∀ s ∈ S, s ∈ Ici (0 : ℝ)) ∧
      ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t := Iff.rfl
/-- Every point of `S` in `ODE.HasFiniteDiscontinuitiesIci S a` lies in `Set.Ici 0`. -/
theorem HasFiniteDiscontinuitiesIci.mem_Ici {S : Finset ℝ} {a : ℝ → X}
    (ha : HasFiniteDiscontinuitiesIci S a) {s : ℝ} (hs : s ∈ S) : s ∈ Ici (0 : ℝ) := ha.1 s hs
/-- Extract `ODE.IsPiecewiseContinuousOn` from `ODE.HasFiniteDiscontinuitiesIci`. -/
theorem HasFiniteDiscontinuitiesIci.isPiecewiseContinuousOn {S : Finset ℝ} {a : ℝ → X}
    (ha : HasFiniteDiscontinuitiesIci S a) : IsPiecewiseContinuousOn S a := ha.2
/-- Filter `S` to `[0, ∞)` to obtain `ODE.HasFiniteDiscontinuitiesIci`. -/
theorem IsPiecewiseContinuousOn.hasFiniteDiscontinuitiesIci {S : Finset ℝ} {a : ℝ → X}
    (ha : IsPiecewiseContinuousOn S a) :
    HasFiniteDiscontinuitiesIci (S.filter (fun s ↦ 0 ≤ s)) a :=
  ⟨fun _ hs ↦ (Finset.mem_filter.mp hs).2,
    fun t ht htS ↦ ha t ht fun h ↦ htS (Finset.mem_filter.mpr ⟨h, ht⟩)⟩
/-- Enlarging `S` preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.mono_finset {S S' : Finset ℝ} {a : ℝ → X}
    (ha : IsPiecewiseContinuousOn S a) (hsub : S ⊆ S') : IsPiecewiseContinuousOn S' a :=
  fun t ht htS' ↦ ha t ht fun htS ↦ htS' (hsub htS)
/-- `ODE.IsPiecewiseContinuousOn` depends only on values on `Set.Ici 0`. -/
theorem IsPiecewiseContinuousOn.congr_on_Ici {S : Finset ℝ} {a b : ℝ → X}
    (ha : IsPiecewiseContinuousOn S a) (heq : EqOn a b (Ici 0)) : IsPiecewiseContinuousOn S b :=
  fun t ht htS ↦ (ha t ht htS).congr (fun _ hτ ↦ (heq hτ).symm) (heq ht).symm
/-- Continuity on `Set.Ici 0` gives `ODE.IsPiecewiseContinuousOn ∅`. -/
theorem IsPiecewiseContinuousOn.of_continuousOn {a : ℝ → X} (ha : ContinuousOn a (Ici 0)) :
    IsPiecewiseContinuousOn ∅ a := fun t ht _ ↦ ha t ht
/-- Global continuity gives `ODE.IsPiecewiseContinuousOn ∅`. -/
theorem IsPiecewiseContinuousOn.of_continuous {a : ℝ → X} (ha : Continuous a) :
    IsPiecewiseContinuousOn ∅ a := IsPiecewiseContinuousOn.of_continuousOn ha.continuousOn
/-- Constant functions satisfy `ODE.IsPiecewiseContinuousOn ∅`. -/
theorem isPiecewiseContinuousOn_const (c : X) :
    IsPiecewiseContinuousOn (∅ : Finset ℝ) (fun _ ↦ c) :=
  IsPiecewiseContinuousOn.of_continuousOn continuous_const.continuousOn
/-- At strictly positive times outside `S`, `a` is two-sidedly continuous. -/
theorem IsPiecewiseContinuousOn.continuousAt {S : Finset ℝ} {a : ℝ → X}
    (ha : IsPiecewiseContinuousOn S a) {t : ℝ} (ht : 0 < t) (htS : t ∉ S) : ContinuousAt a t :=
  (ha t ht.le htS).continuousAt (Ici_mem_nhds ht)
/-- Post-composition with a continuous map preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.comp_continuous {Y : Type*} [TopologicalSpace Y] {S : Finset ℝ}
    {a : ℝ → X} {g : X → Y} (ha : IsPiecewiseContinuousOn S a) (hg : Continuous g) :
    IsPiecewiseContinuousOn S (fun t ↦ g (a t)) :=
  fun t ht htS ↦ hg.continuousAt.comp_continuousWithinAt (ha t ht htS)
/-- Pointwise addition preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.add [Add X] [ContinuousAdd X] {S₁ S₂ : Finset ℝ}
    {a b : ℝ → X} (ha : IsPiecewiseContinuousOn S₁ a) (hb : IsPiecewiseContinuousOn S₂ b) :
    IsPiecewiseContinuousOn (S₁ ∪ S₂) (fun t ↦ a t + b t) := by
  classical
  intro t ht htS; rw [Finset.mem_union, not_or] at htS; exact (ha t ht htS.1).add (hb t ht htS.2)
/-- Pointwise negation preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.neg [Neg X] [ContinuousNeg X] {S : Finset ℝ} {a : ℝ → X}
    (ha : IsPiecewiseContinuousOn S a) : IsPiecewiseContinuousOn S (fun t ↦ -a t) :=
  fun t ht htS ↦ (ha t ht htS).neg
/-- Pointwise subtraction preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.sub [Sub X] [ContinuousSub X] {S₁ S₂ : Finset ℝ}
    {a b : ℝ → X} (ha : IsPiecewiseContinuousOn S₁ a) (hb : IsPiecewiseContinuousOn S₂ b) :
    IsPiecewiseContinuousOn (S₁ ∪ S₂) (fun t ↦ a t - b t) := by
  classical
  intro t ht htS; rw [Finset.mem_union, not_or] at htS; exact (ha t ht htS.1).sub (hb t ht htS.2)
/-- Constant scalar multiplication preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.const_smul {R : Type*} [SMul R X] [ContinuousConstSMul R X]
    {S : Finset ℝ} (c : R) {a : ℝ → X} (ha : IsPiecewiseContinuousOn S a) :
    IsPiecewiseContinuousOn S (fun t ↦ c • a t) := fun t ht htS ↦ (ha t ht htS).const_smul c
/-- Pointwise scalar multiplication preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.smul {R : Type*} [TopologicalSpace R] [SMul R X]
    [ContinuousSMul R X] {S₁ S₂ : Finset ℝ} {c : ℝ → R} {a : ℝ → X}
    (hc : IsPiecewiseContinuousOn S₁ c) (ha : IsPiecewiseContinuousOn S₂ a) :
    IsPiecewiseContinuousOn (S₁ ∪ S₂) (fun t ↦ c t • a t) := by
  classical
  intro t ht htS; rw [Finset.mem_union, not_or] at htS; exact (hc t ht htS.1).smul (ha t ht htS.2)
/-- Forward time-shift preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.shift {S : Finset ℝ} {a : ℝ → X}
    (ha : IsPiecewiseContinuousOn S a) {s : ℝ} (hs : 0 ≤ s) :
    IsPiecewiseContinuousOn (S.image (· - s)) (fun t ↦ a (t + s)) := by
  intro t ht htS
  have hnot : t + s ∉ S := fun h ↦ htS (Finset.mem_image.mpr ⟨t + s, h, add_sub_cancel_right t s⟩)
  exact (ha (t + s) (add_nonneg (mem_Ici.mp ht) hs) hnot).comp (f := fun u : ℝ ↦ u + s)
    (continuousWithinAt_id.add continuousWithinAt_const) fun _ hu ↦ add_nonneg (mem_Ici.mp hu) hs
/-- Concatenating via `ODE.glueForward` preserves `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.glueForward {S₁ S₂ : Finset ℝ} {a₁ a₂ : ℝ → X} {T₁ : ℝ}
    (ha₁ : IsPiecewiseContinuousOn S₁ a₁) (ha₂ : IsPiecewiseContinuousOn S₂ a₂) :
    IsPiecewiseContinuousOn (insert T₁ (S₁ ∪ S₂.image (· + T₁))) (glueForward T₁ a₁ a₂) := by
  classical
  intro t ht htS; rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at htS
  rcases lt_trichotomy t T₁ with hlt | rfl | hgt
  · refine (ha₁ t ht htS.2.1).congr_of_eventuallyEq ?_ (glueForward_of_le a₁ a₂ hlt.le)
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt)] with u hu
    exact glueForward_of_le a₁ a₂ hu.2.le
  · exact False.elim (htS.1 rfl)
  · have hnot₂ : t - T₁ ∉ S₂ :=
      fun h ↦ htS.2.2 (Finset.mem_image.mpr ⟨t - T₁, h, sub_add_cancel t T₁⟩)
    refine ((ha₂.continuousAt (sub_pos.mpr hgt) hnot₂).comp (f := fun u : ℝ ↦ u - T₁)
      (continuousAt_id.sub continuousAt_const) |>.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hgt] with u hu; exact (glueForward_of_gt a₁ a₂ hu).symm

end PiecewiseContinuousOn

section LocallyBoundedAndPiecewiseContinuousIci

/-- `a : ℝ → ℝ` is bounded on every compact `[0, T]` (`0 ≤ T`). -/
def IsLocallyBoundedOnIci (a : ℝ → ℝ) : Prop :=
  ∀ T ≥ (0 : ℝ), ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B
/-- Defining equality for `ODE.IsLocallyBoundedOnIci`. -/
theorem isLocallyBoundedOnIci_def (a : ℝ → ℝ) :
    IsLocallyBoundedOnIci a = (∀ T ≥ (0 : ℝ), ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B) := by rfl
/-- Characterization of `ODE.IsLocallyBoundedOnIci`. -/
@[simp, grind =]
theorem isLocallyBoundedOnIci_iff {a : ℝ → ℝ} :
    IsLocallyBoundedOnIci a ↔ ∀ T ≥ (0 : ℝ), ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B := Iff.rfl
/-- Extract a bound on `[0, T]` from `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.bound {a : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a) {T : ℝ}
    (hT : 0 ≤ T) : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B := ha T hT
/-- Extract a nonnegative bound on `[0, T]` from `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.bound_nonneg {a : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a) {T : ℝ}
    (hT : 0 ≤ T) : ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B :=
  let ⟨B, hB⟩ := ha T hT
  ⟨max B 0, le_max_right B 0, fun t ht ↦ (hB t ht).trans (le_max_left B 0)⟩
/-- `ODE.IsLocallyBoundedOnIci` depends only on values on `Set.Ici 0`. -/
theorem IsLocallyBoundedOnIci.congr_on_Ici {a b : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a)
    (heq : EqOn a b (Ici 0)) : IsLocallyBoundedOnIci b := fun T hT ↦
  let ⟨B, hB⟩ := ha T hT; ⟨B, fun t ht ↦ by rw [← heq ht.1]; exact hB t ht⟩
/-- Every function continuous on `Set.Ici 0` is locally bounded on `[0, ∞)`. -/
theorem IsLocallyBoundedOnIci.of_continuousOn {a : ℝ → ℝ} (ha : ContinuousOn a (Ici 0)) :
    IsLocallyBoundedOnIci a :=
  fun _ _ ↦ isCompact_Icc.exists_bound_of_continuousOn (ha.mono Icc_subset_Ici_self)
/-- Constant functions are locally bounded on `[0, ∞)`. -/
theorem isLocallyBoundedOnIci_const (c : ℝ) : IsLocallyBoundedOnIci (fun _ ↦ c) :=
  fun _ _ ↦ ⟨|c|, fun _ _ ↦ le_rfl⟩
/-- Addition preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.add {a b : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a)
    (hb : IsLocallyBoundedOnIci b) : IsLocallyBoundedOnIci (fun t ↦ a t + b t) := fun T hT ↦
  let ⟨Ba, hBa⟩ := ha T hT; let ⟨Bb, hBb⟩ := hb T hT
  ⟨Ba + Bb, fun t ht ↦ (abs_add_le (a t) (b t)).trans (add_le_add (hBa t ht) (hBb t ht))⟩
/-- Negation preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.neg {a : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a) :
    IsLocallyBoundedOnIci (fun t ↦ -a t) := fun T hT ↦
  let ⟨B, hB⟩ := ha T hT; ⟨B, fun t ht ↦ by simpa only [abs_neg] using hB t ht⟩
/-- Subtraction preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.sub {a b : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a)
    (hb : IsLocallyBoundedOnIci b) : IsLocallyBoundedOnIci (fun t ↦ a t - b t) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg
/-- Constant multiplication preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.const_mul (c : ℝ) {a : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a) :
    IsLocallyBoundedOnIci (fun t ↦ c * a t) := fun T hT ↦
  let ⟨B, hB⟩ := ha T hT
  ⟨|c| * B, fun t ht ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB t ht) (abs_nonneg c)⟩
/-- Pointwise multiplication preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.mul {a b : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a)
    (hb : IsLocallyBoundedOnIci b) : IsLocallyBoundedOnIci (fun t ↦ a t * b t) := fun T hT ↦
  let ⟨Ba, hBa0, hBa⟩ := ha.bound_nonneg hT; let ⟨Bb, _, hBb⟩ := hb.bound_nonneg hT
  ⟨Ba * Bb, fun t ht ↦ by
    dsimp only; rw [abs_mul]; exact mul_le_mul (hBa t ht) (hBb t ht) (abs_nonneg _) hBa0⟩
/-- Pointwise absolute value preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.abs {a : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a) :
    IsLocallyBoundedOnIci (fun t ↦ |a t|) := fun T hT ↦
  let ⟨B, hB⟩ := ha T hT; ⟨B, fun t ht ↦ by simpa only [abs_abs] using hB t ht⟩
/-- Clamping preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.clamp {a : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a) (m M : ℝ) :
    IsLocallyBoundedOnIci (fun t ↦ Max.max m (Min.min M (a t))) := fun T hT ↦
  let ⟨B, hB⟩ := ha T hT
  ⟨Max.max |m| B, fun t ht ↦ abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le m).trans (le_max_left _ _)),
      max_le ((le_abs_self m).trans (le_max_left _ _))
        ((min_le_right _ _).trans ((le_abs_self _).trans ((hB t ht).trans (le_max_right _ _))))⟩⟩
/-- Forward time-shift preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.shift {a : ℝ → ℝ} (ha : IsLocallyBoundedOnIci a) {s : ℝ}
    (hs : 0 ≤ s) : IsLocallyBoundedOnIci (fun t ↦ a (t + s)) := fun T hT ↦
  let ⟨B, hB⟩ := ha (T + s) (add_nonneg hT hs)
  ⟨B, fun t ht ↦ hB (t + s) ⟨add_nonneg ht.1 hs, by linarith [ht.2]⟩⟩
/-- Concatenating via `ODE.glueForward` preserves `ODE.IsLocallyBoundedOnIci`. -/
theorem IsLocallyBoundedOnIci.glueForward {a₁ a₂ : ℝ → ℝ} (ha₁ : IsLocallyBoundedOnIci a₁)
    (ha₂ : IsLocallyBoundedOnIci a₂) {T₁ : ℝ} (hT₁ : 0 ≤ T₁) :
    IsLocallyBoundedOnIci (glueForward T₁ a₁ a₂) := fun T _ ↦ by
  obtain ⟨B₁, hB₁⟩ := ha₁ T₁ hT₁; obtain ⟨B₂, hB₂⟩ := ha₂ (Max.max (T - T₁) 0) (le_max_right _ _)
  refine ⟨Max.max B₁ B₂, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T₁
  · rw [glueForward_of_le a₁ a₂ hle]; exact (hB₁ t ⟨ht.1, hle⟩).trans (le_max_left _ _)
  · have hgt : T₁ < t := not_le.mp hle; rw [glueForward_of_gt a₁ a₂ hgt]
    exact (hB₂ (t - T₁) ⟨sub_nonneg.mpr hgt.le,
      (sub_le_sub_right ht.2 T₁).trans (le_max_left _ _)⟩).trans (le_max_right _ _)

/-- `a : ℝ → ℝ` is **piecewise continuous on `[0, ∞)`** if continuous on `Set.Ici 0 \ S` for some
finite `S` and bounded on every compact `[0, T]` (`0 ≤ T`). -/
def IsPiecewiseContinuousIci (a : ℝ → ℝ) : Prop :=
  (∃ S : Finset ℝ, ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t) ∧
    ∀ T ≥ (0 : ℝ), ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B
/-- Defining equality for `ODE.IsPiecewiseContinuousIci`. -/
theorem isPiecewiseContinuousIci_def (a : ℝ → ℝ) :
    IsPiecewiseContinuousIci a =
      ((∃ S : Finset ℝ, ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t) ∧
        ∀ T ≥ (0 : ℝ), ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B) := by rfl
/-- Characterization of `ODE.IsPiecewiseContinuousIci`. -/
@[simp, grind =]
theorem isPiecewiseContinuousIci_iff {a : ℝ → ℝ} :
    IsPiecewiseContinuousIci a ↔
      (∃ S : Finset ℝ, ∀ t ∈ Ici (0 : ℝ), t ∉ S → ContinuousWithinAt a (Ici 0) t) ∧
        ∀ T ≥ (0 : ℝ), ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |a t| ≤ B := Iff.rfl
/-- Decomposition of `ODE.IsPiecewiseContinuousIci` via `ODE.IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousIci_iff_exists_isPiecewiseContinuousOn {a : ℝ → ℝ} :
    IsPiecewiseContinuousIci a ↔
      (∃ S : Finset ℝ, IsPiecewiseContinuousOn S a) ∧ IsLocallyBoundedOnIci a := Iff.rfl
/-- Decomposition of `ODE.IsPiecewiseContinuousIci` via `ODE.HasFiniteDiscontinuitiesIci`. -/
theorem isPiecewiseContinuousIci_iff_exists_hasFiniteDiscontinuitiesIci {a : ℝ → ℝ} :
    IsPiecewiseContinuousIci a ↔
      (∃ S : Finset ℝ, HasFiniteDiscontinuitiesIci S a) ∧ IsLocallyBoundedOnIci a :=
  ⟨fun ⟨⟨_, hS⟩, hB⟩ ↦ ⟨⟨_, IsPiecewiseContinuousOn.hasFiniteDiscontinuitiesIci hS⟩, hB⟩,
    fun ⟨⟨S, hS⟩, hB⟩ ↦ ⟨⟨S, hS.isPiecewiseContinuousOn⟩, hB⟩⟩
/-- Extract a finite exceptional set witnessing `ODE.IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousIci.exists_isPiecewiseContinuousOn {a : ℝ → ℝ}
    (ha : IsPiecewiseContinuousIci a) : ∃ S : Finset ℝ, IsPiecewiseContinuousOn S a := ha.1
/-- Extract compact-interval boundedness `ODE.IsLocallyBoundedOnIci`. -/
theorem IsPiecewiseContinuousIci.locallyBoundedOnIci {a : ℝ → ℝ}
    (ha : IsPiecewiseContinuousIci a) : IsLocallyBoundedOnIci a := ha.2
/-- On `(0, T]`, a piecewise-continuous function is two-sidedly continuous outside `S`. -/
theorem IsPiecewiseContinuousIci.exists_finset_continuousAt_Ioc {a : ℝ → ℝ}
    (ha : IsPiecewiseContinuousIci a) (T : ℝ) :
    ∃ S : Finset ℝ, ∀ t ∈ Ioc (0 : ℝ) T, t ∉ S → ContinuousAt a t :=
  let ⟨S, hS⟩ := ha.exists_isPiecewiseContinuousOn
  ⟨S, fun t ht htS ↦ (hS t ht.1.le htS).continuousAt (Ici_mem_nhds ht.1)⟩
/-- `ODE.IsPiecewiseContinuousIci` depends only on values on `Set.Ici 0`. -/
theorem IsPiecewiseContinuousIci.congr_on_Ici {a b : ℝ → ℝ}
    (ha : IsPiecewiseContinuousIci a) (heq : EqOn a b (Ici 0)) : IsPiecewiseContinuousIci b :=
  ⟨⟨_, IsPiecewiseContinuousOn.congr_on_Ici ha.1.choose_spec heq⟩,
    IsLocallyBoundedOnIci.congr_on_Ici ha.2 heq⟩
/-- Every function continuous on `Set.Ici 0` is `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.of_continuousOn {a : ℝ → ℝ} (ha : ContinuousOn a (Ici 0)) :
    IsPiecewiseContinuousIci a :=
  ⟨⟨∅, IsPiecewiseContinuousOn.of_continuousOn ha⟩, IsLocallyBoundedOnIci.of_continuousOn ha⟩
/-- Every globally continuous function is `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.of_continuous {a : ℝ → ℝ} (ha : Continuous a) :
    IsPiecewiseContinuousIci a := IsPiecewiseContinuousIci.of_continuousOn ha.continuousOn
/-- Constant functions are `ODE.IsPiecewiseContinuousIci`. -/
theorem isPiecewiseContinuousIci_const (c : ℝ) : IsPiecewiseContinuousIci (fun _ ↦ c) :=
  ⟨⟨∅, isPiecewiseContinuousOn_const c⟩, isLocallyBoundedOnIci_const c⟩
/-- Addition preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.add {a b : ℝ → ℝ} (ha : IsPiecewiseContinuousIci a)
    (hb : IsPiecewiseContinuousIci b) : IsPiecewiseContinuousIci (fun t ↦ a t + b t) :=
  ⟨⟨_, IsPiecewiseContinuousOn.add ha.1.choose_spec hb.1.choose_spec⟩,
    IsLocallyBoundedOnIci.add ha.2 hb.2⟩
/-- Negation preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.neg {a : ℝ → ℝ} (ha : IsPiecewiseContinuousIci a) :
    IsPiecewiseContinuousIci (fun t ↦ -a t) :=
  ⟨⟨_, IsPiecewiseContinuousOn.neg ha.1.choose_spec⟩, IsLocallyBoundedOnIci.neg ha.2⟩
/-- Subtraction preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.sub {a b : ℝ → ℝ} (ha : IsPiecewiseContinuousIci a)
    (hb : IsPiecewiseContinuousIci b) : IsPiecewiseContinuousIci (fun t ↦ a t - b t) :=
  ⟨⟨_, IsPiecewiseContinuousOn.sub ha.1.choose_spec hb.1.choose_spec⟩,
    IsLocallyBoundedOnIci.sub ha.2 hb.2⟩
/-- Constant multiplication preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.const_mul (c : ℝ) {a : ℝ → ℝ}
    (ha : IsPiecewiseContinuousIci a) : IsPiecewiseContinuousIci (fun t ↦ c * a t) :=
  ⟨⟨_, IsPiecewiseContinuousOn.const_smul c ha.1.choose_spec⟩,
    IsLocallyBoundedOnIci.const_mul c ha.2⟩
/-- Scalar multiplication alias for `ODE.IsPiecewiseContinuousIci.const_mul`. -/
theorem IsPiecewiseContinuousIci.const_smul (c : ℝ) {a : ℝ → ℝ}
    (ha : IsPiecewiseContinuousIci a) : IsPiecewiseContinuousIci (fun t ↦ c • a t) :=
  ha.const_mul c
/-- Pointwise multiplication preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.mul {a b : ℝ → ℝ} (ha : IsPiecewiseContinuousIci a)
    (hb : IsPiecewiseContinuousIci b) : IsPiecewiseContinuousIci (fun t ↦ a t * b t) :=
  ⟨⟨_, IsPiecewiseContinuousOn.smul ha.1.choose_spec hb.1.choose_spec⟩,
    IsLocallyBoundedOnIci.mul ha.2 hb.2⟩
/-- Pointwise absolute value preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.abs {a : ℝ → ℝ} (ha : IsPiecewiseContinuousIci a) :
    IsPiecewiseContinuousIci (fun t ↦ |a t|) :=
  ⟨⟨_, IsPiecewiseContinuousOn.comp_continuous ha.1.choose_spec continuous_abs⟩,
    IsLocallyBoundedOnIci.abs ha.2⟩
/-- Clamping `a` to `[m, M]` preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.clamp {a : ℝ → ℝ} (ha : IsPiecewiseContinuousIci a) (m M : ℝ) :
    IsPiecewiseContinuousIci (fun t ↦ Max.max m (Min.min M (a t))) :=
  ⟨⟨_, IsPiecewiseContinuousOn.comp_continuous (g := fun y : ℝ ↦ Max.max m (Min.min M y))
      ha.1.choose_spec (continuous_const.max (continuous_const.min continuous_id))⟩,
    IsLocallyBoundedOnIci.clamp ha.2 m M⟩
/-- Forward time-shift preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.shift {a : ℝ → ℝ} (ha : IsPiecewiseContinuousIci a) {s : ℝ}
    (hs : 0 ≤ s) : IsPiecewiseContinuousIci (fun t ↦ a (t + s)) :=
  ⟨⟨_, IsPiecewiseContinuousOn.shift ha.1.choose_spec hs⟩, IsLocallyBoundedOnIci.shift ha.2 hs⟩
/-- Concatenating via `ODE.glueForward` preserves `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.glueForward {a₁ a₂ : ℝ → ℝ} (ha₁ : IsPiecewiseContinuousIci a₁)
    (ha₂ : IsPiecewiseContinuousIci a₂) {T₁ : ℝ} (hT₁ : 0 ≤ T₁) :
    IsPiecewiseContinuousIci (glueForward T₁ a₁ a₂) :=
  ⟨⟨_, IsPiecewiseContinuousOn.glueForward ha₁.1.choose_spec ha₂.1.choose_spec⟩,
    IsLocallyBoundedOnIci.glueForward ha₁.2 ha₂.2 hT₁⟩

/-- A piecewise-continuous function on `[0, ∞)` is a.e. strongly measurable on `[a, b]`. -/
theorem IsPiecewiseContinuousIci.aestronglyMeasurable_Icc {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousIci q) {a b : ℝ} (ha : 0 ≤ a) :
    AEStronglyMeasurable q (volume.restrict (Icc a b)) := by
  classical
  rcases le_or_gt a b with _ | hba
  · obtain ⟨S, hS⟩ := hq.exists_finset_continuousAt_Ioc b
    let U : Set ℝ := Ioo a b \ (S : Set ℝ)
    have hq_cont : ContinuousOn q U :=
      fun t ht ↦ (hS t ⟨ha.trans_lt ht.1.1, ht.1.2.le⟩ ht.2).continuousWithinAt
    have hU_ae : U =ᵐ[volume] Icc a b := by
      rw [Filter.eventuallyEqSet_iff, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_)
        ((S.finite_toSet.union ({a, b} : Set ℝ).toFinite).measure_zero volume)
      by_contra hnot
      simp only [mem_union, Finset.mem_coe, mem_insert_iff, mem_singleton_iff, not_or] at hnot
      exact ht ⟨fun hu ↦ ⟨hu.1.1.le, hu.1.2.le⟩, fun hIcc ↦
        ⟨⟨lt_of_le_of_ne hIcc.1 (Ne.symm hnot.2.1), lt_of_le_of_ne hIcc.2 hnot.2.2⟩, hnot.1⟩⟩
    rw [← Measure.restrict_congr_set hU_ae]
    exact hq_cont.aestronglyMeasurable (measurableSet_Ioo.diff S.measurableSet)
  · rw [Icc_eq_empty_of_lt hba, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure q
/-- A piecewise-continuous function on `[0, ∞)` is integrable on `[a, b]` (`0 ≤ a`). -/
theorem IsPiecewiseContinuousIci.integrableOn_Icc {q : ℝ → ℝ} (hq : IsPiecewiseContinuousIci q)
    {a b : ℝ} (ha : 0 ≤ a) : IntegrableOn q (Icc a b) volume := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨B, hB⟩ := hq.locallyBoundedOnIci.bound (ha.trans hab)
    refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      (hq.aestronglyMeasurable_Icc ha) (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
    simpa only [Real.norm_eq_abs] using hB t ⟨ha.trans ht.1, ht.2⟩
  · rw [Icc_eq_empty_of_lt hba]; exact integrableOn_empty
/-- Interval integrability on `[a, b]` (`0 ≤ a ≤ b`) for `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.intervalIntegrable_Icc {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousIci q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable q volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hq.integrableOn_Icc ha)
/-- Interval integrability on `[0, T]` (`0 ≤ T`) for `ODE.IsPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.intervalIntegrable {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousIci q) {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable q volume 0 T :=
  hq.intervalIntegrable_Icc le_rfl hT
/-- Symmetric interval integrability on `a..b` for `0 ≤ a`, `0 ≤ b`. -/
theorem IsPiecewiseContinuousIci.intervalIntegrable_of_nonneg {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousIci q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable q volume a b :=
  (le_total a b).elim (hq.intervalIntegrable_Icc ha) fun h ↦ (hq.intervalIntegrable_Icc hb h).symm

/-- `ODE.IsPiecewiseContinuousIci` taking values in `Set.Icc m M` on `Set.Ici 0`. -/
def IsBoundedPiecewiseContinuousIci (m M : ℝ) (a : ℝ → ℝ) : Prop :=
  IsPiecewiseContinuousIci a ∧ ∀ t ∈ Ici (0 : ℝ), a t ∈ Icc m M
/-- Defining equality for `ODE.IsBoundedPiecewiseContinuousIci`. -/
theorem isBoundedPiecewiseContinuousIci_def (m M : ℝ) (a : ℝ → ℝ) :
    IsBoundedPiecewiseContinuousIci m M a =
      (IsPiecewiseContinuousIci a ∧ ∀ t ∈ Ici (0 : ℝ), a t ∈ Icc m M) := by rfl
/-- Characterization of `ODE.IsBoundedPiecewiseContinuousIci`. -/
@[simp, grind =]
theorem isBoundedPiecewiseContinuousIci_iff {m M : ℝ} {a : ℝ → ℝ} :
    IsBoundedPiecewiseContinuousIci m M a ↔
      IsPiecewiseContinuousIci a ∧ ∀ t ∈ Ici (0 : ℝ), a t ∈ Icc m M := Iff.rfl
/-- Extract `ODE.IsPiecewiseContinuousIci` from `ODE.IsBoundedPiecewiseContinuousIci`. -/
theorem IsBoundedPiecewiseContinuousIci.isPiecewiseContinuousIci {m M : ℝ} {a : ℝ → ℝ}
    (ha : IsBoundedPiecewiseContinuousIci m M a) : IsPiecewiseContinuousIci a := ha.1
/-- Extract pointwise membership in `[m, M]` on `Set.Ici 0`. -/
theorem IsBoundedPiecewiseContinuousIci.mem_Icc {m M : ℝ} {a : ℝ → ℝ}
    (ha : IsBoundedPiecewiseContinuousIci m M a) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    a t ∈ Icc m M := ha.2 t ht
/-- `ODE.IsPiecewiseContinuousOn` plus range bounds in `[m, M]` yields
`ODE.IsBoundedPiecewiseContinuousIci`. -/
theorem isBoundedPiecewiseContinuousIci_of_isPiecewiseContinuousOn {m M : ℝ} {S : Finset ℝ}
    {a : ℝ → ℝ} (ha : IsPiecewiseContinuousOn S a) (hbnd : ∀ t ∈ Ici (0 : ℝ), a t ∈ Icc m M) :
    IsBoundedPiecewiseContinuousIci m M a :=
  ⟨⟨⟨S, ha⟩, fun _ _ ↦ ⟨max |m| |M|, fun t ht ↦
    abs_le.mpr ⟨by linarith [(hbnd t ht.1).1, neg_le_abs m, le_max_left |m| |M|],
      (hbnd t ht.1).2.trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩⟩⟩, hbnd⟩
/-- Clamping `ODE.IsPiecewiseContinuousIci` to `[m, M]` (`m ≤ M`) yields
`ODE.IsBoundedPiecewiseContinuousIci`. -/
theorem IsPiecewiseContinuousIci.clamp_bounded {m M : ℝ} (hmM : m ≤ M) {a : ℝ → ℝ}
    (ha : IsPiecewiseContinuousIci a) :
    IsBoundedPiecewiseContinuousIci m M (fun t ↦ Max.max m (Min.min M (a t))) :=
  ⟨ha.clamp m M, fun _ _ ↦ ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩⟩

/-- `ODE.IsPiecewiseContinuousIci` and nonnegative on `Set.Ici 0`. -/
def IsNonnegPiecewiseContinuousIci (a : ℝ → ℝ) : Prop :=
  IsPiecewiseContinuousIci a ∧ ∀ t ∈ Ici (0 : ℝ), 0 ≤ a t
/-- Defining equality for `ODE.IsNonnegPiecewiseContinuousIci`. -/
theorem isNonnegPiecewiseContinuousIci_def (a : ℝ → ℝ) :
    IsNonnegPiecewiseContinuousIci a =
      (IsPiecewiseContinuousIci a ∧ ∀ t ∈ Ici (0 : ℝ), 0 ≤ a t) := by rfl
/-- Characterization of `ODE.IsNonnegPiecewiseContinuousIci`. -/
@[simp, grind =]
theorem isNonnegPiecewiseContinuousIci_iff {a : ℝ → ℝ} :
    IsNonnegPiecewiseContinuousIci a ↔
      IsPiecewiseContinuousIci a ∧ ∀ t ∈ Ici (0 : ℝ), 0 ≤ a t := Iff.rfl
/-- Extract `ODE.IsPiecewiseContinuousIci` from `ODE.IsNonnegPiecewiseContinuousIci`. -/
theorem IsNonnegPiecewiseContinuousIci.isPiecewiseContinuousIci {a : ℝ → ℝ}
    (ha : IsNonnegPiecewiseContinuousIci a) : IsPiecewiseContinuousIci a := ha.1
/-- Extract pointwise nonnegativity on `Set.Ici 0`. -/
theorem IsNonnegPiecewiseContinuousIci.nonneg {a : ℝ → ℝ}
    (ha : IsNonnegPiecewiseContinuousIci a) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : 0 ≤ a t := ha.2 t ht
/-- Addition preserves `ODE.IsNonnegPiecewiseContinuousIci`. -/
theorem IsNonnegPiecewiseContinuousIci.add {a b : ℝ → ℝ}
    (ha : IsNonnegPiecewiseContinuousIci a) (hb : IsNonnegPiecewiseContinuousIci b) :
    IsNonnegPiecewiseContinuousIci (fun t ↦ a t + b t) :=
  ⟨ha.1.add hb.1, fun t ht ↦ add_nonneg (ha.2 t ht) (hb.2 t ht)⟩
/-- Multiplication preserves `ODE.IsNonnegPiecewiseContinuousIci`. -/
theorem IsNonnegPiecewiseContinuousIci.mul {a b : ℝ → ℝ}
    (ha : IsNonnegPiecewiseContinuousIci a) (hb : IsNonnegPiecewiseContinuousIci b) :
    IsNonnegPiecewiseContinuousIci (fun t ↦ a t * b t) :=
  ⟨ha.1.mul hb.1, fun t ht ↦ mul_nonneg (ha.2 t ht) (hb.2 t ht)⟩
/-- Nonnegative scalar multiplication preserves `ODE.IsNonnegPiecewiseContinuousIci`. -/
theorem IsNonnegPiecewiseContinuousIci.const_mul {c : ℝ} (hc : 0 ≤ c) {a : ℝ → ℝ}
    (ha : IsNonnegPiecewiseContinuousIci a) : IsNonnegPiecewiseContinuousIci (fun t ↦ c * a t) :=
  ⟨ha.1.const_mul c, fun t ht ↦ mul_nonneg hc (ha.2 t ht)⟩

end LocallyBoundedAndPiecewiseContinuousIci

section HeavisideSwitch

/-- Two-level Heaviside switch: `a₁` for `t < T` and `a₂` for `T ≤ t`. -/
noncomputable def heavisideSwitch (a₁ a₂ T t : ℝ) : ℝ :=
  if t < T then a₁ else a₂
/-- Unapplied defining equality for `ODE.heavisideSwitch`. -/
theorem heavisideSwitch_def (a₁ a₂ T : ℝ) :
    heavisideSwitch a₁ a₂ T = fun t ↦ if t < T then a₁ else a₂ := by rfl
/-- Pointwise evaluation of `ODE.heavisideSwitch`. -/
theorem heavisideSwitch_apply (a₁ a₂ T t : ℝ) :
    heavisideSwitch a₁ a₂ T t = if t < T then a₁ else a₂ := by rfl
/-- Evaluation of `ODE.heavisideSwitch` strictly before `T`. -/
theorem heavisideSwitch_of_lt (a₁ a₂ : ℝ) {T t : ℝ} (ht : t < T) :
    heavisideSwitch a₁ a₂ T t = a₁ := ite_eq_left_iff.mpr fun h ↦ (h ht).elim
/-- Evaluation of `ODE.heavisideSwitch` at or after `T`. -/
theorem heavisideSwitch_of_ge (a₁ a₂ : ℝ) {T t : ℝ} (ht : T ≤ t) :
    heavisideSwitch a₁ a₂ T t = a₂ := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim
/-- Evaluation of `ODE.heavisideSwitch` at `T`. -/
@[simp, grind =]
theorem heavisideSwitch_at (a₁ a₂ T : ℝ) : heavisideSwitch a₁ a₂ T T = a₂ :=
  heavisideSwitch_of_ge a₁ a₂ le_rfl

/-- `ODE.heavisideSwitch a₁ a₂ T` is continuous on `[0, ∞)` outside `{T}`. -/
theorem isPiecewiseContinuousOn_heavisideSwitch (a₁ a₂ T : ℝ) :
    IsPiecewiseContinuousOn {T} (heavisideSwitch a₁ a₂ T) := by
  intro t _ htT; rw [Finset.mem_singleton] at htT
  rcases lt_or_gt_of_ne htT with hlt | hgt
  · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq
      (by filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt)] with u hu
          exact heavisideSwitch_of_lt a₁ a₂ hu.2) (heavisideSwitch_of_lt a₁ a₂ hlt)
  · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq
      (by filter_upwards [inter_mem_nhdsWithin (Ici 0) (Ioi_mem_nhds hgt)] with u hu
          exact heavisideSwitch_of_ge a₁ a₂ hu.2.le) (heavisideSwitch_of_ge a₁ a₂ hgt.le)
/-- `ODE.heavisideSwitch a₁ a₂ T` is locally bounded on `[0, ∞)`. -/
theorem isLocallyBoundedOnIci_heavisideSwitch (a₁ a₂ T : ℝ) :
    IsLocallyBoundedOnIci (heavisideSwitch a₁ a₂ T) := fun _ _ ↦
  ⟨max |a₁| |a₂|, fun t _ ↦ by
    by_cases ht : t < T
    · rw [heavisideSwitch_of_lt a₁ a₂ ht]; exact le_max_left _ _
    · rw [heavisideSwitch_of_ge a₁ a₂ (not_lt.mp ht)]; exact le_max_right _ _⟩
/-- `ODE.heavisideSwitch a₁ a₂ T` is `ODE.IsPiecewiseContinuousIci`. -/
theorem isPiecewiseContinuousIci_heavisideSwitch (a₁ a₂ T : ℝ) :
    IsPiecewiseContinuousIci (heavisideSwitch a₁ a₂ T) :=
  ⟨⟨{T}, isPiecewiseContinuousOn_heavisideSwitch a₁ a₂ T⟩,
    isLocallyBoundedOnIci_heavisideSwitch a₁ a₂ T⟩

/-- `a` agrees on `[0, ∞)` with a Heaviside switch from `a₁` to `a₂` at `T ≥ 0`. -/
def IsHeavisideStep (a₁ a₂ T : ℝ) (a : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ∀ t ∈ Ici (0 : ℝ), a t = if t < T then a₁ else a₂
/-- Defining equality for `ODE.IsHeavisideStep`. -/
theorem isHeavisideStep_def (a₁ a₂ T : ℝ) (a : ℝ → ℝ) :
    IsHeavisideStep a₁ a₂ T a =
      (0 ≤ T ∧ ∀ t ∈ Ici (0 : ℝ), a t = if t < T then a₁ else a₂) := by rfl
/-- Characterization of `ODE.IsHeavisideStep`. -/
@[simp, grind =]
theorem isHeavisideStep_iff {a₁ a₂ T : ℝ} {a : ℝ → ℝ} :
    IsHeavisideStep a₁ a₂ T a ↔
      0 ≤ T ∧ ∀ t ∈ Ici (0 : ℝ), a t = if t < T then a₁ else a₂ := Iff.rfl
/-- `ODE.heavisideSwitch a₁ a₂ T` satisfies `ODE.IsHeavisideStep a₁ a₂ T` for `0 ≤ T`. -/
theorem isHeavisideStep_heavisideSwitch (a₁ a₂ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsHeavisideStep a₁ a₂ T (heavisideSwitch a₁ a₂ T) := ⟨hT, fun _ _ ↦ by rfl⟩
/-- Extract `0 ≤ T` from `ODE.IsHeavisideStep`. -/
theorem IsHeavisideStep.nonneg {a₁ a₂ T : ℝ} {a : ℝ → ℝ} (ha : IsHeavisideStep a₁ a₂ T a) :
    0 ≤ T := ha.1
/-- Extract agreement with `ODE.heavisideSwitch a₁ a₂ T` on `Set.Ici 0`. -/
theorem IsHeavisideStep.eq_on {a₁ a₂ T : ℝ} {a : ℝ → ℝ} (ha : IsHeavisideStep a₁ a₂ T a) :
    EqOn a (heavisideSwitch a₁ a₂ T) (Ici 0) := fun t ht ↦ ha.2 t ht
/-- Every `ODE.IsHeavisideStep` function is `ODE.IsPiecewiseContinuousIci`. -/
theorem IsHeavisideStep.isPiecewiseContinuousIci {a₁ a₂ T : ℝ} {a : ℝ → ℝ}
    (ha : IsHeavisideStep a₁ a₂ T a) : IsPiecewiseContinuousIci a :=
  (isPiecewiseContinuousIci_heavisideSwitch a₁ a₂ T).congr_on_Ici ha.eq_on.symm

/-- Nonnegative Heaviside step function on `[0, ∞)` with `a₁, a₂, T ≥ 0`. -/
def IsHeavisideIci (a : ℝ → ℝ) : Prop :=
  ∃ a₁ a₂ T : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ T ∧ ∀ t ∈ Ici (0 : ℝ), a t = if t < T then a₁ else a₂
/-- Defining equality for `ODE.IsHeavisideIci`. -/
theorem isHeavisideIci_def (a : ℝ → ℝ) : IsHeavisideIci a = (∃ a₁ a₂ T : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
    0 ≤ T ∧ ∀ t ∈ Ici (0 : ℝ), a t = if t < T then a₁ else a₂) := by rfl
/-- Characterization of `ODE.IsHeavisideIci`. -/
@[simp, grind =]
theorem isHeavisideIci_iff {a : ℝ → ℝ} : IsHeavisideIci a ↔ ∃ a₁ a₂ T : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
    0 ≤ T ∧ ∀ t ∈ Ici (0 : ℝ), a t = if t < T then a₁ else a₂ := Iff.rfl
/-- Reformulation of `ODE.IsHeavisideIci` using `ODE.IsHeavisideStep`. -/
theorem isHeavisideIci_iff_exists_isHeavisideStep {a : ℝ → ℝ} :
    IsHeavisideIci a ↔ ∃ a₁ a₂ T : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ IsHeavisideStep a₁ a₂ T a :=
  ⟨fun h ↦ h, fun h ↦ h⟩
/-- `ODE.heavisideSwitch a₁ a₂ T` satisfies `ODE.IsHeavisideIci` when `a₁, a₂, T ≥ 0`. -/
theorem isHeavisideIci_heavisideSwitch {a₁ a₂ T : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hT : 0 ≤ T) : IsHeavisideIci (heavisideSwitch a₁ a₂ T) :=
  ⟨a₁, a₂, T, ha₁, ha₂, hT, fun _ _ ↦ by rfl⟩
/-- Every `ODE.IsHeavisideIci` function is `ODE.IsNonnegPiecewiseContinuousIci`. -/
theorem IsHeavisideIci.isNonnegPiecewiseContinuousIci {a : ℝ → ℝ} (ha : IsHeavisideIci a) :
    IsNonnegPiecewiseContinuousIci a :=
  let ⟨_, _, _, _, _, hT, h⟩ := ha
  ⟨IsHeavisideStep.isPiecewiseContinuousIci ⟨hT, h⟩,
    fun t ht ↦ by rw [h t ht]; split_ifs <;> assumption⟩
/-- Every `ODE.IsHeavisideIci` function is `ODE.IsPiecewiseContinuousIci`. -/
theorem IsHeavisideIci.isPiecewiseContinuousIci {a : ℝ → ℝ} (ha : IsHeavisideIci a) :
    IsPiecewiseContinuousIci a := ha.isNonnegPiecewiseContinuousIci.isPiecewiseContinuousIci

end HeavisideSwitch

/-! ## 2. Piecewise-`C¹` Forward ODE Solutions -/

section SolutionPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x : ℝ → E` is a **piecewise forward ODE solution** of $\dot{x} = F(t, x)$ on `[0, T]` inside
`Ω` with switching set `S : Finset ℝ` and initial state `x₀`. -/
def IsPiecewiseForwardODESol (F : ℝ → E → E) (S : Finset ℝ) (Ω : Set E)
    (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
    ∀ t ∈ Icc 0 T, t ∉ S → HasDerivWithinAt x (F t (x t)) (Icc 0 T) t
/-- Defining equality for `ODE.IsPiecewiseForwardODESol`. -/
theorem isPiecewiseForwardODESol_def (F : ℝ → E → E) (S : Finset ℝ) (Ω : Set E) (x₀ : E)
    (T : ℝ) (x : ℝ → E) : IsPiecewiseForwardODESol F S Ω x₀ T x =
      (0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
        ∀ t ∈ Icc 0 T, t ∉ S → HasDerivWithinAt x (F t (x t)) (Icc 0 T) t) := by rfl
/-- Characterization of `ODE.IsPiecewiseForwardODESol`. -/
@[simp, grind =]
theorem isPiecewiseForwardODESol_iff {F : ℝ → E → E} {S : Finset ℝ} {Ω : Set E} {x₀ : E}
    {T : ℝ} {x : ℝ → E} : IsPiecewiseForwardODESol F S Ω x₀ T x ↔
      0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
        ∀ t ∈ Icc 0 T, t ∉ S → HasDerivWithinAt x (F t (x t)) (Icc 0 T) t := Iff.rfl

/-- `x : ℝ → E` is a **global piecewise forward ODE solution** of $\dot{x} = F(t, x)$ on `[0, ∞)`
inside `Ω` with switching set `S : Finset ℝ` and initial state `x₀`. -/
def IsPiecewiseGlobalForwardODESol (F : ℝ → E → E) (S : Finset ℝ) (Ω : Set E)
    (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Ici 0, x t ∈ Ω) ∧
    ∀ t ∈ Ici 0, t ∉ S → HasDerivWithinAt x (F t (x t)) (Ici 0) t
/-- Defining equality for `ODE.IsPiecewiseGlobalForwardODESol`. -/
theorem isPiecewiseGlobalForwardODESol_def (F : ℝ → E → E) (S : Finset ℝ) (Ω : Set E)
    (x₀ : E) (x : ℝ → E) : IsPiecewiseGlobalForwardODESol F S Ω x₀ x =
      (ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Ici 0, x t ∈ Ω) ∧
        ∀ t ∈ Ici 0, t ∉ S → HasDerivWithinAt x (F t (x t)) (Ici 0) t) := by rfl
/-- Characterization of `ODE.IsPiecewiseGlobalForwardODESol`. -/
@[simp, grind =]
theorem isPiecewiseGlobalForwardODESol_iff {F : ℝ → E → E} {S : Finset ℝ} {Ω : Set E}
    {x₀ : E} {x : ℝ → E} : IsPiecewiseGlobalForwardODESol F S Ω x₀ x ↔
      ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Ici 0, x t ∈ Ω) ∧
        ∀ t ∈ Ici 0, t ∉ S → HasDerivWithinAt x (F t (x t)) (Ici 0) t := Iff.rfl

variable {F F₁ F₂ : ℝ → E → E} {S S' : Finset ℝ} {Ω Ω' : Set E} {x₀ : E} {T T' : ℝ} {x y : ℝ → E}

namespace IsPiecewiseForwardODESol

/-- Nonnegativity of `T`. -/
theorem nonneg (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) : 0 ≤ T := hx.1
/-- Continuity on `[0, T]`. -/
theorem continuousOn (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) :
    ContinuousOn x (Icc 0 T) := hx.2.1
/-- Initial condition `x 0 = x₀`. -/
theorem apply_zero (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) : x 0 = x₀ := hx.2.2.1
/-- Domain invariance on `[0, T]`. -/
theorem mem_domain (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ Ω := hx.2.2.2.1 t ht
/-- `HasDerivWithinAt` on `[0, T]` away from `S`. -/
theorem hasDerivWithinAt (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) (htS : t ∉ S) : HasDerivWithinAt x (F t (x t)) (Icc 0 T) t :=
  hx.2.2.2.2 t ht htS
/-- Right-derivative on `Set.Ici t` for `t ∈ [0, T) \ S`. -/
theorem hasDerivWithinAt_Ici (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) {t : ℝ}
    (ht : t ∈ Ico 0 T) (htS : t ∉ S) : HasDerivWithinAt x (F t (x t)) (Ici t) t :=
  ((hx.hasDerivWithinAt (Ico_subset_Icc_self ht) htS).mono
    (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin (icc_ici_nhds_pc ht.2)
/-- Interior two-sided derivative `HasDerivAt` for `t ∈ (0, T) \ S`. -/
theorem hasDerivAt (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (htS : t ∉ S) : HasDerivAt x (F t (x t)) t :=
  (hx.hasDerivWithinAt (Ioo_subset_Icc_self ht) htS).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
/-- Outside `S`, continuity of `t ↦ F t (x t)` on `(a, b) ⊆ [0, T]` yields `C¹` on `(a, b)`. -/
theorem contDiffOn_Ioo (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hdisj : Disjoint (Ioo a b) (S : Set ℝ))
    (hF : ContinuousOn (fun t ↦ F t (x t)) (Ioo a b)) : ContDiffOn ℝ 1 x (Ioo a b) :=
  have hd : ∀ t ∈ Ioo a b, HasDerivAt x (F t (x t)) t := fun _ ht ↦
    hx.hasDerivAt ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
      (fun h ↦ Set.disjoint_left.mp hdisj ht (Finset.mem_coe.mpr h))
  (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
    ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt,
      hF.congr fun t ht ↦ by rw [derivWithin_of_isOpen isOpen_Ioo ht, (hd t ht).deriv]⟩
/-- Outside `S`, continuity of `t ↦ F t (x t)` on `[a, b] ⊆ [0, T]` yields `C¹` on `[a, b]`. -/
theorem contDiffOn_Icc (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) {a b : ℝ}
    (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ T) (hdisj : Disjoint (Icc a b) (S : Set ℝ))
    (hF : ContinuousOn (fun t ↦ F t (x t)) (Icc a b)) : ContDiffOn ℝ 1 x (Icc a b) :=
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt x (F t (x t)) (Icc a b) t := fun _ ht ↦
    (hx.hasDerivWithinAt ⟨ha.trans ht.1, ht.2.trans hb⟩
      (fun h ↦ Set.disjoint_left.mp hdisj ht (Finset.mem_coe.mpr h))).mono (Icc_subset_Icc ha hb)
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
    ⟨fun t ht ↦ (hd t ht).differentiableWithinAt,
      hF.congr fun t ht ↦ (hd t ht).derivWithin ((uniqueDiffOn_Icc hab) t ht)⟩
/-- Enlarge the invariant domain `Ω`. -/
theorem mono_domain (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) (hsub : Ω ⊆ Ω') :
    IsPiecewiseForwardODESol F S Ω' x₀ T x :=
  ⟨hx.nonneg, hx.continuousOn, hx.apply_zero, fun _ ht ↦ hsub (hx.mem_domain ht),
    fun _ ht htS ↦ hx.hasDerivWithinAt ht htS⟩
/-- Enlarge the switching set `S`. -/
theorem mono_finset (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) (hsub : S ⊆ S') :
    IsPiecewiseForwardODESol F S' Ω x₀ T x :=
  ⟨hx.nonneg, hx.continuousOn, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht,
    fun _ ht htS' ↦ hx.hasDerivWithinAt ht fun htS ↦ htS' (hsub htS)⟩
/-- Congruence in the trajectory on `[0, T]`. -/
theorem congr (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) (hxy : EqOn y x (Icc 0 T)) :
    IsPiecewiseForwardODESol F S Ω x₀ T y :=
  ⟨hx.nonneg, hx.continuousOn.congr hxy, (hxy ⟨le_rfl, hx.nonneg⟩).trans hx.apply_zero,
    fun _ ht ↦ hxy ht ▸ hx.mem_domain ht,
    fun _ ht htS ↦ by rw [hxy ht]; exact (hx.hasDerivWithinAt ht htS).congr hxy (hxy ht)⟩
/-- Congruence in the vector field on `[0, T] \ S`. -/
theorem congr_field (hx : IsPiecewiseForwardODESol F₁ S Ω x₀ T x)
    (heq : ∀ t ∈ Icc 0 T, t ∉ S → ∀ z ∈ Ω, F₁ t z = F₂ t z) :
    IsPiecewiseForwardODESol F₂ S Ω x₀ T x :=
  ⟨hx.nonneg, hx.continuousOn, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht, fun t ht htS ↦ by
    rw [← heq t ht htS (x t) (hx.mem_domain ht)]; exact hx.hasDerivWithinAt ht htS⟩
/-- Restrict to `[0, T']` (`0 ≤ T' ≤ T`). -/
theorem restrict_Icc (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    IsPiecewiseForwardODESol F S Ω x₀ T' x :=
  ⟨h0, hx.continuousOn.mono (Icc_subset_Icc_right hT'), hx.apply_zero,
    fun _ ht ↦ hx.mem_domain ⟨ht.1, ht.2.trans hT'⟩, fun _ ht htS ↦
      (hx.hasDerivWithinAt ⟨ht.1, ht.2.trans hT'⟩ htS).mono (Icc_subset_Icc_right hT')⟩
/-- Time-shift to `[0, T - s]` for `s ∈ [0, T]`. -/
theorem shift (hx : IsPiecewiseForwardODESol F S Ω x₀ T x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IsPiecewiseForwardODESol (fun t ↦ F (t + s)) (S.image (· - s)) Ω (x s) (T - s)
      (fun t ↦ x (t + s)) := by
  classical
  have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Icc 0 (T - s)) (Icc 0 T) :=
    fun _ hu ↦ ⟨add_nonneg hu.1 hs.1, by linarith [hu.2]⟩
  refine ⟨sub_nonneg.mpr hs.2,
    hx.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps, by simp,
    fun _ ht ↦ hx.mem_domain (hmaps ht), fun t ht htS ↦ ?_⟩
  have hnot : t + s ∉ S := fun h ↦ htS (Finset.mem_image.mpr ⟨t + s, h, add_sub_cancel_right t s⟩)
  simpa only [one_smul, Function.comp_def] using (hx.hasDerivWithinAt (hmaps ht) hnot).scomp t
    ((hasDerivAt_id' t).add_const s).hasDerivWithinAt hmaps
/-- Degenerate piecewise forward solution on `[0, 0]`. -/
theorem of_zero (h0 : x 0 = x₀) (hx₀ : x₀ ∈ Ω) : IsPiecewiseForwardODESol F S Ω x₀ 0 x := by
  refine ⟨le_rfl, (continuousOn_singleton x 0).mono (by rw [Icc_self]), h0,
    fun t ht ↦ by rw [le_antisymm ht.2 ht.1, h0]; exact hx₀, fun t ht _ ↦ ?_⟩
  obtain rfl : t = 0 := le_antisymm ht.2 ht.1
  rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self]
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)

end IsPiecewiseForwardODESol

/-- Bridge from `ODE.IsLocalForwardODESol` to `ODE.IsPiecewiseForwardODESol`. -/
theorem IsLocalForwardODESol.to_piecewise {v : E → E} (S : Finset ℝ)
    (hx : IsLocalForwardODESol v Ω x₀ T x) : IsPiecewiseForwardODESol (fun _ ↦ v) S Ω x₀ T x :=
  ⟨hx.nonneg, hx.continuousOn, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht,
    fun _ ht _ ↦ hx.hasDerivWithinAt ht⟩
/-- Equivalence between autonomous `ODE.IsPiecewiseForwardODESol` with `S = ∅` and
`ODE.IsLocalForwardODESol`. -/
theorem isPiecewiseForwardODESol_const_empty_iff {v : E → E} :
    IsPiecewiseForwardODESol (fun _ ↦ v) ∅ Ω x₀ T x ↔ IsLocalForwardODESol v Ω x₀ T x :=
  ⟨fun hx ↦ ⟨hx.nonneg, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht,
    fun _ ht ↦ hx.hasDerivWithinAt ht (by simp)⟩, fun hx ↦ hx.to_piecewise ∅⟩

namespace IsPiecewiseGlobalForwardODESol

/-- Continuity on `Set.Ici 0`. -/
theorem continuousOn (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) : ContinuousOn x (Ici 0) :=
  hx.1
/-- Initial condition `x 0 = x₀`. -/
theorem apply_zero (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) : x 0 = x₀ := hx.2.1
/-- Domain invariance on `Set.Ici 0`. -/
theorem mem_domain (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Ω := hx.2.2.1 t ht
/-- `HasDerivWithinAt` on `Set.Ici 0` away from `S`. -/
theorem hasDerivWithinAt (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) {t : ℝ}
    (ht : 0 ≤ t) (htS : t ∉ S) : HasDerivWithinAt x (F t (x t)) (Ici 0) t := hx.2.2.2 t ht htS
/-- Right-derivative on `Set.Ici t` for `t ≥ 0` outside `S`. -/
theorem hasDerivWithinAt_Ici (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) {t : ℝ}
    (ht : 0 ≤ t) (htS : t ∉ S) : HasDerivWithinAt x (F t (x t)) (Ici t) t :=
  (hx.hasDerivWithinAt ht htS).mono (Ici_subset_Ici.mpr ht)
/-- Interior two-sided derivative `HasDerivAt` for `t > 0` outside `S`. -/
theorem hasDerivAt (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) {t : ℝ}
    (ht : 0 < t) (htS : t ∉ S) : HasDerivAt x (F t (x t)) t :=
  (hx.hasDerivWithinAt ht.le htS).hasDerivAt (Ici_mem_nhds ht)
/-- Restrict a global piecewise forward solution to `[0, T]` (`0 ≤ T`). -/
theorem restrict_Icc (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) (hT : 0 ≤ T) :
    IsPiecewiseForwardODESol F S Ω x₀ T x :=
  ⟨hT, hx.continuousOn.mono Icc_subset_Ici_self, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht.1,
    fun _ ht htS ↦ (hx.hasDerivWithinAt ht.1 htS).mono Icc_subset_Ici_self⟩
/-- Outside `S`, continuity of `t ↦ F t (x t)` on `(a, b) ⊆ [0, ∞)` yields `C¹` on `(a, b)`. -/
theorem contDiffOn_Ioo (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) {a b : ℝ}
    (ha : 0 ≤ a) (hdisj : Disjoint (Ioo a b) (S : Set ℝ))
    (hF : ContinuousOn (fun t ↦ F t (x t)) (Ioo a b)) : ContDiffOn ℝ 1 x (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty_of_le hba]; exact contDiffOn_empty
  · exact (hx.restrict_Icc (ha.trans hab.le)).contDiffOn_Ioo ha le_rfl hdisj hF
/-- Enlarge the invariant domain `Ω`. -/
theorem mono_domain (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) (hsub : Ω ⊆ Ω') :
    IsPiecewiseGlobalForwardODESol F S Ω' x₀ x :=
  ⟨hx.continuousOn, hx.apply_zero, fun _ ht ↦ hsub (hx.mem_domain ht),
    fun _ ht htS ↦ hx.hasDerivWithinAt ht htS⟩
/-- Enlarge the switching set `S`. -/
theorem mono_finset (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) (hsub : S ⊆ S') :
    IsPiecewiseGlobalForwardODESol F S' Ω x₀ x :=
  ⟨hx.continuousOn, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht,
    fun _ ht htS' ↦ hx.hasDerivWithinAt ht fun htS ↦ htS' (hsub htS)⟩
/-- Congruence in the trajectory on `Set.Ici 0`. -/
theorem congr (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) (hxy : EqOn y x (Ici 0)) :
    IsPiecewiseGlobalForwardODESol F S Ω x₀ y :=
  ⟨hx.continuousOn.congr hxy, (hxy le_rfl).trans hx.apply_zero,
    fun _ ht ↦ hxy ht ▸ hx.mem_domain ht,
    fun _ ht htS ↦ by rw [hxy ht]; exact (hx.hasDerivWithinAt ht htS).congr hxy (hxy ht)⟩
/-- Congruence in the vector field on `[0, ∞) \ S`. -/
theorem congr_field (hx : IsPiecewiseGlobalForwardODESol F₁ S Ω x₀ x)
    (heq : ∀ t ∈ Ici (0 : ℝ), t ∉ S → ∀ z ∈ Ω, F₁ t z = F₂ t z) :
    IsPiecewiseGlobalForwardODESol F₂ S Ω x₀ x :=
  ⟨hx.continuousOn, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht, fun t ht htS ↦ by
    rw [← heq t ht htS (x t) (hx.mem_domain ht)]; exact hx.hasDerivWithinAt ht htS⟩
/-- Forward time-shift by `s ≥ 0`. -/
theorem shift (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x) {s : ℝ} (hs : 0 ≤ s) :
    IsPiecewiseGlobalForwardODESol (fun t ↦ F (t + s)) (S.image (· - s)) Ω (x s)
      (fun t ↦ x (t + s)) := by
  classical
  have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Ici 0) (Ici 0) := fun _ hu ↦ add_nonneg hu hs
  refine ⟨hx.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps,
    by simp, fun _ ht ↦ hx.mem_domain (hmaps ht), fun t ht htS ↦ ?_⟩
  have hnot : t + s ∉ S := fun h ↦ htS (Finset.mem_image.mpr ⟨t + s, h, add_sub_cancel_right t s⟩)
  simpa only [one_smul, Function.comp_def] using (hx.hasDerivWithinAt (hmaps ht) hnot).scomp t
    ((hasDerivAt_id' t).add_const s).hasDerivWithinAt hmaps

end IsPiecewiseGlobalForwardODESol

/-- Bridge from `ODE.IsGlobalForwardODESol` to `ODE.IsPiecewiseGlobalForwardODESol`. -/
theorem IsGlobalForwardODESol.to_piecewise {v : E → E} (S : Finset ℝ)
    (hx : IsGlobalForwardODESol v Ω x₀ x) : IsPiecewiseGlobalForwardODESol (fun _ ↦ v) S Ω x₀ x :=
  ⟨hx.continuousOn, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht,
    fun _ ht _ ↦ hx.hasDerivWithinAt ht⟩
/-- Equivalence between autonomous `ODE.IsPiecewiseGlobalForwardODESol` with `S = ∅` and
`ODE.IsGlobalForwardODESol`. -/
theorem isPiecewiseGlobalForwardODESol_const_empty_iff {v : E → E} :
    IsPiecewiseGlobalForwardODESol (fun _ ↦ v) ∅ Ω x₀ x ↔ IsGlobalForwardODESol v Ω x₀ x :=
  ⟨fun hx ↦ ⟨hx.apply_zero, fun _ ht ↦ hx.mem_domain ht,
    fun _ ht ↦ hx.hasDerivWithinAt ht (by simp)⟩, fun hx ↦ hx.to_piecewise ∅⟩
/-- On `Set.univ` with `S = ∅`, `ODE.IsPiecewiseGlobalForwardODESol` equals
`ODE.IsGlobalODESolutionIci`. -/
theorem isPiecewiseGlobalForwardODESol_empty_univ_iff :
    IsPiecewiseGlobalForwardODESol F ∅ univ x₀ x ↔ IsGlobalODESolutionIci F x₀ x :=
  ⟨fun hx ↦ ⟨hx.continuousOn, hx.apply_zero, fun t ht ↦ hx.hasDerivWithinAt ht (by simp)⟩,
    fun hx ↦ ⟨hx.continuousOn, hx.apply_zero, fun _ _ ↦ trivial,
      fun t ht _ ↦ hx.hasDerivWithinAt ht⟩⟩

end SolutionPredicates

/-! ## 3. Gluing Piecewise Forward ODE Solutions and Heaviside Switching -/

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Piecewise gluing theorem**: concatenating `x₁` on `[0, T₁]` with `x₂` solving the shifted
field `fun t ↦ F (t + T₁)` on `[0, T₂]` yields a piecewise forward solution on `[0, T₁ + T₂]`. -/
theorem IsPiecewiseForwardODESol.glue {F : ℝ → E → E} {S₁ S₂ : Finset ℝ} {Ω : Set E}
    {x₀ : E} {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E}
    (hx₁ : IsPiecewiseForwardODESol F S₁ Ω x₀ T₁ x₁)
    (hx₂ : IsPiecewiseForwardODESol (fun t ↦ F (t + T₁)) S₂ Ω (x₁ T₁) T₂ x₂) :
    IsPiecewiseForwardODESol F (insert T₁ (S₁ ∪ S₂.image (· + T₁))) Ω x₀ (T₁ + T₂)
      (glueForward T₁ x₁ x₂) := by
  classical
  let g := glueForward T₁ x₁ x₂
  have hT₁ := hx₁.nonneg; have hT₂ := hx₂.nonneg
  have hg₁ : EqOn g x₁ (Icc 0 T₁) := fun _ hs ↦ glueForward_of_le x₁ x₂ hs.2
  have hg₂ : EqOn g (fun s ↦ x₂ (s - T₁)) (Icc T₁ (T₁ + T₂)) :=
    fun _ hs ↦ glueForward_eq_right hx₂.apply_zero hs.1
  have hmaps : MapsTo (fun s : ℝ ↦ s - T₁) (Icc T₁ (T₁ + T₂)) (Icc 0 T₂) :=
    fun _ hs ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  have hcont : ContinuousOn g (Icc 0 (T₁ + T₂)) := by
    rw [← Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)]
    exact (hx₁.continuousOn.congr hg₁).union_of_isClosed
      ((hx₂.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr hg₂)
      isClosed_Icc isClosed_Icc
  refine ⟨add_nonneg hT₁ hT₂, hcont, by rw [glueForward_of_le x₁ x₂ hT₁, hx₁.apply_zero],
    fun t ht ↦ ?_, fun t ht htS ↦ ?_⟩
  · by_cases hle : t ≤ T₁
    · rw [glueForward_of_le x₁ x₂ hle]; exact hx₁.mem_domain ⟨ht.1, hle⟩
    · have hgt : T₁ < t := not_le.mp hle; rw [glueForward_of_gt x₁ x₂ hgt]
      exact hx₂.mem_domain ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩
  · rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at htS
    rcases lt_or_gt_of_ne htS.1 with hlt | hgt
    · have hd₁ : HasDerivWithinAt g (F t (g t)) (Icc 0 T₁) t := by
        rw [hg₁ ⟨ht.1, hlt.le⟩]
        exact (hx₁.hasDerivWithinAt ⟨ht.1, hlt.le⟩ htS.2.1).congr hg₁ (hg₁ ⟨ht.1, hlt.le⟩)
      exact hd₁.mono_of_mem_nhdsWithin (icc_left_nhds_pc hlt)
    · have hnot₂ : t - T₁ ∉ S₂ :=
        fun h ↦ htS.2.2 (Finset.mem_image.mpr ⟨t - T₁, h, sub_add_cancel t T₁⟩)
      have hd : HasDerivWithinAt (fun u ↦ x₂ (u - T₁)) (F t (x₂ (t - T₁)))
          (Icc T₁ (T₁ + T₂)) t := by
        simpa only [one_smul, Function.comp_def, sub_add_cancel] using
          (hx₂.hasDerivWithinAt (hmaps ⟨hgt.le, ht.2⟩) hnot₂).scomp t
            ((hasDerivAt_id' t).sub_const T₁).hasDerivWithinAt hmaps
      have hd₂ : HasDerivWithinAt g (F t (g t)) (Icc T₁ (T₁ + T₂)) t := by
        rw [hg₂ ⟨hgt.le, ht.2⟩]; exact hd.congr hg₂ (hg₂ ⟨hgt.le, ht.2⟩)
      exact hd₂.mono_of_mem_nhdsWithin (icc_right_nhds_pc hgt)

/-- **Global piecewise gluing theorem**: concatenating `x₁` on `[0, T₁]` with a global solution
`x₂` on `[0, ∞)` anchored at `x₁ T₁` yields a global piecewise forward solution on `[0, ∞)`. -/
theorem IsPiecewiseForwardODESol.glueGlobal {F : ℝ → E → E} {S₁ S₂ : Finset ℝ} {Ω : Set E}
    {x₀ : E} {T₁ : ℝ} {x₁ x₂ : ℝ → E}
    (hx₁ : IsPiecewiseForwardODESol F S₁ Ω x₀ T₁ x₁)
    (hx₂ : IsPiecewiseGlobalForwardODESol (fun t ↦ F (t + T₁)) S₂ Ω (x₁ T₁) x₂) :
    IsPiecewiseGlobalForwardODESol F (insert T₁ (S₁ ∪ S₂.image (· + T₁))) Ω x₀
      (glueForward T₁ x₁ x₂) := by
  classical
  let g := glueForward T₁ x₁ x₂
  have hT₁ := hx₁.nonneg
  have hg₁ : EqOn g x₁ (Icc 0 T₁) := fun _ hs ↦ glueForward_of_le x₁ x₂ hs.2
  have hg₂ : EqOn g (fun s ↦ x₂ (s - T₁)) (Ici T₁) :=
    fun _ hs ↦ glueForward_eq_right hx₂.apply_zero hs
  have hmaps : MapsTo (fun s : ℝ ↦ s - T₁) (Ici T₁) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs
  have hcont : ContinuousOn g (Ici 0) := by
    rw [← Icc_union_Ici_eq_Ici hT₁]
    exact (hx₁.continuousOn.congr hg₁).union_of_isClosed
      ((hx₂.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr hg₂)
      isClosed_Icc isClosed_Ici
  refine ⟨hcont, by rw [glueForward_of_le x₁ x₂ hT₁, hx₁.apply_zero], fun t ht ↦ ?_,
    fun t ht htS ↦ ?_⟩
  · by_cases hle : t ≤ T₁
    · rw [glueForward_of_le x₁ x₂ hle]; exact hx₁.mem_domain ⟨ht, hle⟩
    · have hgt : T₁ < t := not_le.mp hle; rw [glueForward_of_gt x₁ x₂ hgt]
      exact hx₂.mem_domain (sub_nonneg.mpr hgt.le)
  · rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at htS
    rcases lt_or_gt_of_ne htS.1 with hlt | hgt
    · have hd₁ : HasDerivWithinAt g (F t (g t)) (Icc 0 T₁) t := by
        rw [hg₁ ⟨ht, hlt.le⟩]
        exact (hx₁.hasDerivWithinAt ⟨ht, hlt.le⟩ htS.2.1).congr hg₁ (hg₁ ⟨ht, hlt.le⟩)
      exact hd₁.mono_of_mem_nhdsWithin (icc_ici_nhds_pc hlt)
    · have hnot₂ : t - T₁ ∉ S₂ :=
        fun h ↦ htS.2.2 (Finset.mem_image.mpr ⟨t - T₁, h, sub_add_cancel t T₁⟩)
      have hd : HasDerivWithinAt (fun u ↦ x₂ (u - T₁)) (F t (x₂ (t - T₁))) (Ici T₁) t := by
        simpa only [one_smul, Function.comp_def, sub_add_cancel] using
          (hx₂.hasDerivWithinAt (hmaps hgt.le) hnot₂).scomp t
            ((hasDerivAt_id' t).sub_const T₁).hasDerivWithinAt hmaps
      have hd₂ : HasDerivWithinAt g (F t (g t)) (Ici T₁) t := by
        rw [hg₂ hgt.le]; exact hd.congr hg₂ (hg₂ hgt.le)
      exact hd₂.mono_of_mem_nhdsWithin (ici_ici_nhds_pc hgt)

/-- **Two-piece Heaviside gluing (local)**. -/
theorem isPiecewiseForwardODESol_heaviside_glue {v₁ v₂ : E → E} {Ω : Set E} {x₀ : E}
    {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E}
    (hx₁ : IsLocalForwardODESol v₁ Ω x₀ T₁ x₁)
    (hx₂ : IsLocalForwardODESol v₂ Ω (x₁ T₁) T₂ x₂) :
    IsPiecewiseForwardODESol (fun t ↦ if t < T₁ then v₁ else v₂) {T₁} Ω x₀ (T₁ + T₂)
      (glueForward T₁ x₁ x₂) := by
  have hx₁' : IsPiecewiseForwardODESol (fun t ↦ if t < T₁ then v₁ else v₂) {T₁} Ω x₀ T₁ x₁ :=
    (hx₁.to_piecewise {T₁}).congr_field fun t ht htS _ _ ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne ht.2 (by simpa using htS))).elim]
  have hx₂' : IsPiecewiseForwardODESol (fun t ↦ if t + T₁ < T₁ then v₁ else v₂) ∅ Ω (x₁ T₁)
      T₂ x₂ := (hx₂.to_piecewise ∅).congr_field fun t ht _ _ _ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1]]
  simpa using hx₁'.glue hx₂'

/-- **Two-piece Heaviside gluing (global)**. -/
theorem isPiecewiseGlobalForwardODESol_heaviside_glue {v₁ v₂ : E → E} {Ω : Set E} {x₀ : E}
    {T₁ : ℝ} {x₁ x₂ : ℝ → E}
    (hx₁ : IsLocalForwardODESol v₁ Ω x₀ T₁ x₁)
    (hx₂ : IsGlobalForwardODESol v₂ Ω (x₁ T₁) x₂) :
    IsPiecewiseGlobalForwardODESol (fun t ↦ if t < T₁ then v₁ else v₂) {T₁} Ω x₀
      (glueForward T₁ x₁ x₂) := by
  have hx₁' : IsPiecewiseForwardODESol (fun t ↦ if t < T₁ then v₁ else v₂) {T₁} Ω x₀ T₁ x₁ :=
    (hx₁.to_piecewise {T₁}).congr_field fun t ht htS _ _ ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne ht.2 (by simpa using htS))).elim]
  have hx₂' : IsPiecewiseGlobalForwardODESol (fun t ↦ if t + T₁ < T₁ then v₁ else v₂) ∅ Ω
      (x₁ T₁) x₂ := (hx₂.to_piecewise ∅).congr_field fun t ht _ _ _ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith [mem_Ici.mp ht]]
  simpa using hx₁'.glueGlobal hx₂'

/-- Local extension across a Heaviside switch along a locally Lipschitz field `v₂` on open `Ω`. -/
theorem exists_isPiecewiseForwardODESol_heaviside [CompleteSpace E] {v₁ v₂ : E → E}
    {Ω : Set E} {x₀ : E} {T₁ : ℝ} {x₁ : ℝ → E}
    (hΩ : IsOpen Ω) (hv₂ : LocallyLipschitzOn Ω v₂) (hx₁ : IsLocalForwardODESol v₁ Ω x₀ T₁ x₁) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → E,
      IsPiecewiseForwardODESol (fun t ↦ if t < T₁ then v₁ else v₂) {T₁} Ω x₀ (T₁ + δ) x :=
  let ⟨δ, hδ, x₂, hx₂⟩ :=
    exists_localForwardODESol hΩ hv₂ (hx₁.mem_domain ⟨hx₁.nonneg, le_rfl⟩)
  ⟨δ, hδ, glueForward T₁ x₁ x₂, isPiecewiseForwardODESol_heaviside_glue hx₁ hx₂⟩

/-- **Global Heaviside switching existence under compact trapping**. -/
theorem exists_isPiecewiseGlobalForwardODESol_heaviside_of_compact_trap [CompleteSpace E]
    {v₁ v₂ : E → E} {Ω K : Set E} {x₀ : E} {T₁ : ℝ}
    (hΩ : IsOpen Ω) (hv₁ : LocallyLipschitzOn Ω v₁) (hv₂ : LocallyLipschitzOn Ω v₂)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hx₀ : x₀ ∈ K) (hT₁ : 0 ≤ T₁)
    (htrap₁ : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol v₁ Ω x₀ T x → ∀ t ∈ Icc 0 T, x t ∈ K)
    (htrap₂ : ∀ y₀ ∈ K, ∀ T ≥ 0, ∀ x : ℝ → E,
      IsLocalForwardODESol v₂ Ω y₀ T x → ∀ t ∈ Icc 0 T, x t ∈ K) :
    ∃ x : ℝ → E,
      IsPiecewiseGlobalForwardODESol (fun t ↦ if t < T₁ then v₁ else v₂) {T₁} Ω x₀ x ∧
        ∀ t ∈ Ici (0 : ℝ), x t ∈ K := by
  obtain ⟨x₁, hx₁, hx₁K⟩ := exists_globalForwardODESol_of_compact_trap hΩ hv₁ hK hKΩ hx₀ htrap₁
  obtain ⟨x₂, hx₂, hx₂K⟩ := exists_globalForwardODESol_of_compact_trap hΩ hv₂ hK hKΩ (hx₁K T₁ hT₁)
    (htrap₂ (x₁ T₁) (hx₁K T₁ hT₁))
  refine ⟨glueForward T₁ x₁ x₂,
    isPiecewiseGlobalForwardODESol_heaviside_glue (hx₁.restrict_Icc hT₁) hx₂, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T₁
  · rw [glueForward_of_le x₁ x₂ hle]; exact hx₁K t ht
  · have hgt : T₁ < t := not_le.mp hle; rw [glueForward_of_gt x₁ x₂ hgt]
    exact hx₂K (t - T₁) (sub_nonneg.mpr hgt.le)

end Gluing

/-! ## 4. Uniqueness for Piecewise Forward ODE Solutions -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eqOn_Icc_of_hasDerivWithinAt_Ioo_lipschitz {F : ℝ → E → E} {s : Set E} {K : ℝ≥0}
    {a b : ℝ} {x y : ℝ → E} (hab : a ≤ b) (hF : ∀ t ∈ Ioo a b, LipschitzOnWith K (F t) s)
    (hx_c : ContinuousOn x (Icc a b)) (hy_c : ContinuousOn y (Icc a b)) (hxa : x a = y a)
    (hxd : ∀ t ∈ Ioo a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (hyd : ∀ t ∈ Ioo a b, HasDerivWithinAt y (F t (y t)) (Ici t) t)
    (hxs : ∀ t ∈ Ioo a b, x t ∈ s) (hys : ∀ t ∈ Ioo a b, y t ∈ s) : EqOn x y (Icc a b) := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hxa
  · have hbound : ∀ r ∈ Ioo a t, dist (x t) (y t) ≤ dist (x r) (y r) * Real.exp (K * (t - r)) :=
      fun r hr ↦
        let hI {τ} (hτ : τ ∈ Ico r t) : τ ∈ Ioo a b := ⟨hr.1.trans_le hτ.1, hτ.2.trans_le ht.2⟩
        dist_le_of_trajectories_ODE_of_mem (fun τ hτ ↦ hF τ (hI hτ))
          (hx_c.mono (Icc_subset_Icc hr.1.le ht.2)) (fun τ hτ ↦ hxd τ (hI hτ))
          (fun τ hτ ↦ hxs τ (hI hτ)) (hy_c.mono (Icc_subset_Icc hr.1.le ht.2))
          (fun τ hτ ↦ hyd τ (hI hτ)) (fun τ hτ ↦ hys τ (hI hτ)) le_rfl t ⟨hr.2.le, le_rfl⟩
    have hsub : Ioo a t ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hlim_exp : Tendsto (fun r ↦ Real.exp ((K : ℝ) * (t - r))) (𝓝[Ioo a t] a)
        (𝓝 (Real.exp ((K : ℝ) * (t - a)))) := (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousWithinAt
    have hd : Tendsto (fun r ↦ dist (x r) (y r)) (𝓝[Ioo a t] a) (𝓝 0) := by
      simpa only [hxa, dist_self] using ((hx_c a ⟨le_rfl, hab⟩).mono_left
        (nhdsWithin_mono a hsub)).dist ((hy_c a ⟨le_rfl, hab⟩).mono_left (nhdsWithin_mono a hsub))
    have : (𝓝[Ioo a t] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hat]; infer_instance
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [zero_mul] using hd.mul hlim_exp) (eventually_mem_nhdsWithin.mono hbound))

private lemma eqOn_Icc_of_finite_jumps_lipschitz {F : ℝ → E → E} {s : Set E} {K : ℝ≥0}
    (S : Finset ℝ) {a b : ℝ} {x y : ℝ → E} (hab : a ≤ b)
    (hF : ∀ t ∈ Ioo a b, t ∉ S → LipschitzOnWith K (F t) s)
    (hx_c : ContinuousOn x (Icc a b)) (hy_c : ContinuousOn y (Icc a b)) (hxa : x a = y a)
    (hxd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (hyd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivWithinAt y (F t (y t)) (Ici t) t)
    (hxs : ∀ t ∈ Ioo a b, x t ∈ s) (hys : ∀ t ∈ Ioo a b, y t ∈ s) : EqOn x y (Icc a b) := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    exact eqOn_Icc_of_hasDerivWithinAt_Ioo_lipschitz hab (fun t ht ↦ hF t ht (by simp))
      hx_c hy_c hxa (fun t ht ↦ hxd t ht (by simp)) (fun t ht ↦ hyd t ht (by simp)) hxs hys
  | @insert u S _ ih =>
    by_cases hu : u ∈ Ioo a b
    · have h1 : Ioo a u ⊆ Ioo a b := Ioo_subset_Ioo_right hu.2.le
      have h2 : Ioo u b ⊆ Ioo a b := Ioo_subset_Ioo_left hu.1.le
      have heq₁ : EqOn x y (Icc a u) := ih hu.1.le
        (fun t ht htS ↦ hF t (h1 ht) (by simp [ht.2.ne, htS]))
        (hx_c.mono (Icc_subset_Icc_right hu.2.le)) (hy_c.mono (Icc_subset_Icc_right hu.2.le)) hxa
        (fun t ht htS ↦ hxd t (h1 ht) (by simp [ht.2.ne, htS]))
        (fun t ht htS ↦ hyd t (h1 ht) (by simp [ht.2.ne, htS]))
        (fun t ht ↦ hxs t (h1 ht)) (fun t ht ↦ hys t (h1 ht))
      have heq₂ : EqOn x y (Icc u b) := ih hu.2.le
        (fun t ht htS ↦ hF t (h2 ht) (by simp [ht.1.ne', htS]))
        (hx_c.mono (Icc_subset_Icc_left hu.1.le)) (hy_c.mono (Icc_subset_Icc_left hu.1.le))
        (heq₁ ⟨hu.1.le, le_rfl⟩) (fun t ht htS ↦ hxd t (h2 ht) (by simp [ht.1.ne', htS]))
        (fun t ht htS ↦ hyd t (h2 ht) (by simp [ht.1.ne', htS]))
        (fun t ht ↦ hxs t (h2 ht)) (fun t ht ↦ hys t (h2 ht))
      exact fun t ht ↦ (le_total t u).elim (fun h ↦ heq₁ ⟨ht.1, h⟩) (fun h ↦ heq₂ ⟨h, ht.2⟩)
    · have hnot : ∀ t ∈ Ioo a b, t ∉ S → t ∉ insert u S :=
        fun t ht htS ↦ by simp [show t ≠ u from fun h ↦ hu (h ▸ ht), htS]
      exact ih hab (fun t ht htS ↦ hF t ht (hnot t ht htS)) hx_c hy_c hxa
        (fun t ht htS ↦ hxd t ht (hnot t ht htS))
        (fun t ht htS ↦ hyd t ht (hnot t ht htS)) hxs hys

/-- **Compact-interval uniqueness for piecewise forward ODE solutions**. -/
theorem eqOn_Icc_of_piecewiseForwardODESol {F : ℝ → E → E} {S : Finset ℝ} {Ω : Set E}
    {x₀ : E} {T : ℝ} {x y : ℝ → E}
    (hF_lip : ∀ z ∈ Ω, ∃ r > (0 : ℝ), ∃ K : ℝ≥0,
      ∀ t ∈ Icc 0 T, t ∉ S → LipschitzOnWith K (F t) (Metric.ball z r ∩ Ω))
    (hx : IsPiecewiseForwardODESol F S Ω x₀ T x)
    (hy : IsPiecewiseForwardODESol F S Ω x₀ T y) : EqOn x y (Icc 0 T) := by
  let A : Set ℝ := {t ∈ Icc 0 T | EqOn x y (Icc 0 t)}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hx.nonneg⟩, fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1; exact hx.apply_zero.trans hy.apply_zero.symm⟩
  have hbdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩; let τ : ℝ := sSup A
  have hτ0 : 0 ≤ τ := le_csSup hbdd h0A; have hτT : τ ≤ T := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have heq_Ico : EqOn x y (Ico 0 τ) := fun _ ht ↦
    let ⟨_, ht'A, htt'⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ ht.2; ht'A.2 ⟨ht.1, htt'.le⟩
  have hxτ : x τ = y τ := by
    rcases eq_or_lt_of_le hτ0 with h0 | hpos
    · rw [← h0]; exact hx.apply_zero.trans hy.apply_zero.symm
    · have hsub : Ioo 0 τ ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτT)
      have hlim_x := (hx.continuousOn τ ⟨hτ0, hτT⟩).mono_left (nhdsWithin_mono τ hsub)
      have hlim_y := ((hy.continuousOn τ ⟨hτ0, hτT⟩).mono_left (nhdsWithin_mono τ hsub)).congr'
        (eventually_mem_nhdsWithin.mono fun s hs ↦ (heq_Ico (Ioo_subset_Ico_self hs)).symm)
      have : (𝓝[Ioo 0 τ] τ).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hpos]; infer_instance
      exact tendsto_nhds_unique hlim_x hlim_y
  have heq_τ : EqOn x y (Icc 0 τ) := fun _ ht ↦
    (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ hxτ) fun h ↦ heq_Ico ⟨ht.1, h⟩
  rcases eq_or_lt_of_le hτT with hτ_eq | hltT
  · rw [← hτ_eq]; exact heq_τ
  · exfalso
    obtain ⟨r, hr, K, hK⟩ := hF_lip (x τ) (hx.mem_domain ⟨hτ0, hltT.le⟩)
    obtain ⟨δ, hδ, hδ_sub⟩ := mem_nhdsWithin_iff.mp (inter_mem
      ((hx.continuousOn τ ⟨hτ0, hltT.le⟩) (ball_mem_nhds (x τ) hr))
      (hxτ ▸ (hy.continuousOn τ ⟨hτ0, hltT.le⟩) (ball_mem_nhds (y τ) hr)))
    let τ' : ℝ := min T (τ + δ / 2)
    have hττ' : τ < τ' := lt_min hltT (by linarith); have hτ'T : τ' ≤ T := min_le_left _ _
    have hmem : ∀ t ∈ Icc τ τ', x t ∈ ball (x τ) r ∩ Ω ∧ y t ∈ ball (x τ) r ∩ Ω := fun t ht ↦
      have ht0T : t ∈ Icc 0 T := ⟨hτ0.trans ht.1, ht.2.trans hτ'T⟩
      have hxy := hδ_sub ⟨by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_right T (τ + δ / 2)], ht0T⟩
      ⟨⟨hxy.1, hx.mem_domain ht0T⟩, ⟨hxy.2, hy.mem_domain ht0T⟩⟩
    have heq_ext : EqOn x y (Icc τ τ') := eqOn_Icc_of_finite_jumps_lipschitz S hττ'.le
      (fun t ht htS ↦ hK t ⟨hτ0.trans ht.1.le, ht.2.le.trans hτ'T⟩ htS)
      (hx.continuousOn.mono (Icc_subset_Icc hτ0 hτ'T))
      (hy.continuousOn.mono (Icc_subset_Icc hτ0 hτ'T)) hxτ
      (fun t ht htS ↦ hx.hasDerivWithinAt_Ici ⟨hτ0.trans ht.1.le, ht.2.trans_le hτ'T⟩ htS)
      (fun t ht htS ↦ hy.hasDerivWithinAt_Ici ⟨hτ0.trans ht.1.le, ht.2.trans_le hτ'T⟩ htS)
      (fun t ht ↦ (hmem t (Ioo_subset_Icc_self ht)).1)
      (fun t ht ↦ (hmem t (Ioo_subset_Icc_self ht)).2)
    exact absurd (le_csSup hbdd ⟨⟨hτ0.trans hττ'.le, hτ'T⟩, fun _ ht ↦ (le_total _ τ).elim
      (fun h ↦ heq_τ ⟨ht.1, h⟩) fun h ↦ heq_ext ⟨h, ht.2⟩⟩) (not_le.mpr hττ')

/-- **Uniform-Lipschitz uniqueness on `[0, T]`**. -/
theorem eqOn_Icc_of_lipschitzOn_piecewiseForwardODESol {F : ℝ → E → E} {S : Finset ℝ}
    {Ω : Set E} {K : ℝ≥0} {x₀ : E} {T : ℝ} {x y : ℝ → E}
    (hF_lip : ∀ t ∈ Icc 0 T, t ∉ S → LipschitzOnWith K (F t) Ω)
    (hx : IsPiecewiseForwardODESol F S Ω x₀ T x)
    (hy : IsPiecewiseForwardODESol F S Ω x₀ T y) : EqOn x y (Icc 0 T) :=
  eqOn_Icc_of_piecewiseForwardODESol (fun _ _ ↦
    ⟨1, zero_lt_one, K, fun t ht htS ↦ (hF_lip t ht htS).mono inter_subset_right⟩) hx hy
/-- Overlap uniqueness on `[0, min T₁ T₂]` for two piecewise forward solutions. -/
theorem eqOn_Icc_min_of_piecewiseForwardODESol {F : ℝ → E → E} {S : Finset ℝ} {Ω : Set E}
    {x₀ : E} {T₁ T₂ : ℝ} {x y : ℝ → E}
    (hF_lip : ∀ z ∈ Ω, ∃ r > (0 : ℝ), ∃ K : ℝ≥0,
      ∀ t ∈ Icc 0 (min T₁ T₂), t ∉ S → LipschitzOnWith K (F t) (Metric.ball z r ∩ Ω))
    (hx : IsPiecewiseForwardODESol F S Ω x₀ T₁ x)
    (hy : IsPiecewiseForwardODESol F S Ω x₀ T₂ y) : EqOn x y (Icc 0 (min T₁ T₂)) :=
  eqOn_Icc_of_piecewiseForwardODESol hF_lip
    (hx.restrict_Icc (le_min hx.nonneg hy.nonneg) (min_le_left _ _))
    (hy.restrict_Icc (le_min hx.nonneg hy.nonneg) (min_le_right _ _))
/-- **Global uniqueness for piecewise forward ODE solutions on `[0, ∞)`**. -/
theorem eqOn_Ici_of_piecewiseForwardODESol {F : ℝ → E → E} {S : Finset ℝ} {Ω : Set E}
    {x₀ : E} {x y : ℝ → E}
    (hF_lip : ∀ T ≥ (0 : ℝ), ∀ z ∈ Ω, ∃ r > (0 : ℝ), ∃ K : ℝ≥0,
      ∀ t ∈ Icc 0 T, t ∉ S → LipschitzOnWith K (F t) (Metric.ball z r ∩ Ω))
    (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x)
    (hy : IsPiecewiseGlobalForwardODESol F S Ω x₀ y) : EqOn x y (Ici 0) := fun t ht ↦
  eqOn_Icc_of_piecewiseForwardODESol (hF_lip t ht) (hx.restrict_Icc ht) (hy.restrict_Icc ht)
    ⟨ht, le_rfl⟩
/-- Global uniform-Lipschitz uniqueness for piecewise forward ODE solutions on `[0, ∞)`. -/
theorem eqOn_Ici_of_lipschitzOn_piecewiseForwardODESol {F : ℝ → E → E} {S : Finset ℝ}
    {Ω : Set E} {x₀ : E} {x y : ℝ → E}
    (hF_lip : ∀ T ≥ (0 : ℝ), ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, t ∉ S → LipschitzOnWith K (F t) Ω)
    (hx : IsPiecewiseGlobalForwardODESol F S Ω x₀ x)
    (hy : IsPiecewiseGlobalForwardODESol F S Ω x₀ y) : EqOn x y (Ici 0) :=
  eqOn_Ici_of_piecewiseForwardODESol (fun T hT _ _ ↦
    let ⟨K, hK⟩ := hF_lip T hT
    ⟨1, zero_lt_one, K, fun t ht htS ↦ (hK t ht htS).mono inter_subset_right⟩) hx hy

end Uniqueness

/-! ## 5. Piecewise Picard–Lindelöf Existence -/

section PiecewiseExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_piecewise_subinterval_aux {F : ℝ → E → E} {S : Finset ℝ} {K : Set E}
    {T : ℝ}
    (hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → Disjoint (Ioo a b) (S : Set ℝ) →
      ∀ y₀ ∈ K, ∃ z : ℝ → E, ContinuousOn z (Icc a b) ∧ z a = y₀ ∧ (∀ t ∈ Icc a b, z t ∈ K) ∧
        (∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt z (F t (z t)) (Icc a b) t))
    (S' : Finset ℝ) :
    (∀ s ∈ S', s ∈ S) → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → (∀ t ∈ Ioo a b, t ∈ S → t ∈ S') →
    ∀ y₀ ∈ K, ∃ z : ℝ → E, ContinuousOn z (Icc a b) ∧ z a = y₀ ∧ (∀ t ∈ Icc a b, z t ∈ K) ∧
      (∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt z (F t (z t)) (Icc a b) t) := by
  classical
  induction S' using Finset.induction_on with
  | empty =>
    intro _ a b ha hab hb hcov y₀ hy₀
    exact hsub a b ha hab hb
      (Set.disjoint_left.mpr fun t ht htS ↦ by simpa using hcov t ht (Finset.mem_coe.mp htS))
      y₀ hy₀
  | @insert s S'' _ ih =>
    intro hsubS a b ha hab hb hcov y₀ hy₀
    have hsS : s ∈ S := hsubS s (Finset.mem_insert_self s S'')
    have hsubS'' : ∀ u ∈ S'', u ∈ S := fun u hu ↦ hsubS u (Finset.mem_insert_of_mem hu)
    by_cases hs_mem : s ∈ Ioo a b
    · obtain ⟨z₁, hz₁_c, hz₁_a, hz₁_K, hz₁_d⟩ := ih hsubS'' a s ha hs_mem.1.le
        (hs_mem.2.le.trans hb) (fun t ht htS ↦
          (Finset.mem_insert.mp (hcov t ⟨ht.1, ht.2.trans hs_mem.2⟩ htS)).resolve_left ht.2.ne)
        y₀ hy₀
      obtain ⟨z₂, hz₂_c, hz₂_s, hz₂_K, hz₂_d⟩ := ih hsubS'' s b (ha.trans hs_mem.1.le) hs_mem.2.le
        hb (fun t ht htS ↦
          (Finset.mem_insert.mp (hcov t ⟨hs_mem.1.trans ht.1, ht.2⟩ htS)).resolve_left ht.1.ne')
        (z₁ s) (hz₁_K s ⟨hs_mem.1.le, le_rfl⟩)
      let z : ℝ → E := fun t ↦ if t ≤ s then z₁ t else z₂ t
      have hz₁_eq : EqOn z z₁ (Icc a s) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
      have hz₂_eq : EqOn z z₂ (Icc s b) := fun t ht ↦ (eq_or_lt_of_le ht.1).elim
        (fun h ↦ by subst h; simp [z, hz₂_s])
        fun h ↦ ite_eq_right_iff.mpr fun hle ↦ (hle.not_gt h).elim
      have hz_c : ContinuousOn z (Icc a b) := by
        rw [← Icc_union_Icc_eq_Icc hs_mem.1.le hs_mem.2.le]
        exact (hz₁_c.congr hz₁_eq).union_of_isClosed (hz₂_c.congr hz₂_eq)
          isClosed_Icc isClosed_Icc
      refine ⟨z, hz_c, by simp [z, hs_mem.1.le, hz₁_a], fun t ht ↦ ?_, fun t ht htS ↦ ?_⟩
      · by_cases hts : t ≤ s
        · rw [hz₁_eq ⟨ht.1, hts⟩]; exact hz₁_K t ⟨ht.1, hts⟩
        · rw [hz₂_eq ⟨(not_le.mp hts).le, ht.2⟩]; exact hz₂_K t ⟨(not_le.mp hts).le, ht.2⟩
      · rcases lt_or_gt_of_ne (fun heq : t = s ↦ htS (heq ▸ hsS)) with hlt | hgt
        · rw [hz₁_eq ⟨ht.1, hlt.le⟩]; exact ((hz₁_d t ⟨ht.1, hlt.le⟩ htS).congr hz₁_eq
            (hz₁_eq ⟨ht.1, hlt.le⟩)).mono_of_mem_nhdsWithin (icc_left_nhds_pc hlt)
        · rw [hz₂_eq ⟨hgt.le, ht.2⟩]; exact ((hz₂_d t ⟨hgt.le, ht.2⟩ htS).congr hz₂_eq
            (hz₂_eq ⟨hgt.le, ht.2⟩)).mono_of_mem_nhdsWithin (icc_right_nhds_pc hgt)
    · exact ih hsubS'' a b ha hab hb (fun t ht htS ↦
        (Finset.mem_insert.mp (hcov t ht htS)).resolve_left fun h ↦ hs_mem (h ▸ ht)) y₀ hy₀

/-- **Subinterval stitching theorem**: stitching forward solutions across jump-free subintervals
into a piecewise forward ODE solution on `[0, T]` inside invariant `K ⊆ Ω`. -/
theorem exists_isPiecewiseForwardODESol_of_subintervals {F : ℝ → E → E} {S : Finset ℝ}
    {Ω K : Set E} {x₀ : E} {T : ℝ} (hT : 0 ≤ T) (hKΩ : K ⊆ Ω) (hx₀ : x₀ ∈ K)
    (hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → Disjoint (Ioo a b) (S : Set ℝ) →
      ∀ y₀ ∈ K, ∃ z : ℝ → E, ContinuousOn z (Icc a b) ∧ z a = y₀ ∧ (∀ t ∈ Icc a b, z t ∈ K) ∧
        (∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt z (F t (z t)) (Icc a b) t)) :
    ∃ x : ℝ → E, IsPiecewiseForwardODESol F S Ω x₀ T x ∧ ∀ t ∈ Icc 0 T, x t ∈ K := by
  obtain ⟨x, hxc, hx0, hxK, hxd⟩ := exists_piecewise_subinterval_aux hsub S (fun _ h ↦ h)
    0 T le_rfl hT le_rfl (fun _ _ h ↦ h) x₀ hx₀
  exact ⟨x, ⟨hT, hxc, hx0, fun t ht ↦ hKΩ (hxK t ht), hxd⟩, hxK⟩

private lemma exists_sol_Icc_of_lipschitz [CompleteSpace E] {G : ℝ → E → E} {a b K : ℝ}
    (hab : a ≤ b) (hG_cont : ∀ u : E, ContinuousOn (fun t ↦ G t u) (Icc a b))
    (hG_lip : ∀ t ∈ Icc a b, ∀ u v : E, ‖G t u - G t v‖ ≤ K * ‖u - v‖) (y₀ : E) :
    ∃ z : ℝ → E, ContinuousOn z (Icc a b) ∧ z a = y₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z (G t (z t)) (Icc a b) t := by
  let clampT : ℝ → ℝ := fun τ ↦ a + max 0 (min (b - a) τ)
  have hclamp_mem : ∀ τ : ℝ, clampT τ ∈ Icc a b := fun τ ↦
    ⟨le_add_of_nonneg_right (le_max_left _ _),
      by have := max_le (sub_nonneg.mpr hab) (min_le_left (b - a) τ); dsimp [clampT]; linarith⟩
  have hc_clamp : Continuous clampT :=
    continuous_const.add (continuous_const.max (continuous_const.min continuous_id))
  obtain ⟨y, hy⟩ := exists_isGlobalODESolutionIci (L := fun _ ↦ max K 0) continuousOn_const
    (fun u ↦ (hG_cont u).comp hc_clamp.continuousOn fun τ _ ↦ hclamp_mem τ)
    (fun τ _ u v ↦ (hG_lip (clampT τ) (hclamp_mem τ) u v).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))) y₀
  have hmaps : MapsTo (fun t : ℝ ↦ t - a) (Icc a b) (Ici 0) := fun _ ht ↦ sub_nonneg.mpr ht.1
  refine ⟨fun t ↦ y (t - a),
    hy.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hmaps,
    by simp [hy.apply_zero], fun t ht ↦ ?_⟩
  have hG_eq : G (clampT (t - a)) (y (t - a)) = G t (y (t - a)) := by
    dsimp [clampT]
    rw [min_eq_right (sub_le_sub_right ht.2 a), max_eq_right (sub_nonneg.mpr ht.1),
      add_sub_cancel]
  rw [← hG_eq]
  simpa only [one_smul, Function.comp_def] using (hy.hasDerivWithinAt (hmaps ht)).scomp t
    ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt hmaps

/-- **Piecewise Picard–Lindelöf existence on `[0, T]`**. -/
theorem exists_isPiecewiseForwardODESol_of_lipschitz [CompleteSpace E]
    {F : ℝ → E → E} {S : Finset ℝ} {T K : ℝ} (hT : 0 ≤ T)
    (hF_cont : ∀ u : E, ∀ t ∈ Icc 0 T, t ∉ S → ContinuousWithinAt (fun s ↦ F s u) (Icc 0 T) t)
    (hF_right : ∀ u : E, ∀ s ∈ S, s ∈ Ico 0 T → ∃ R : E, Tendsto (fun t ↦ F t u) (𝓝[>] s) (𝓝 R))
    (hF_left : ∀ u : E, ∀ s ∈ S, s ∈ Ioc 0 T → ∃ L : E, Tendsto (fun t ↦ F t u) (𝓝[<] s) (𝓝 L))
    (hF_lip : ∀ t ∈ Icc 0 T, t ∉ S → ∀ u v : E, ‖F t u - F t v‖ ≤ K * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsPiecewiseForwardODESol F S univ x₀ T x := by
  classical
  refine (exists_isPiecewiseForwardODESol_of_subintervals hT (Subset.refl univ) trivial
    fun a b ha hab hb hdisj y₀ _ ↦ ?_).imp fun x hx ↦ hx.1
  rcases eq_or_lt_of_le hab with rfl | halt
  · refine ⟨fun _ ↦ y₀, (continuousOn_singleton _ a).mono (by rw [Icc_self]), rfl,
      fun _ _ ↦ trivial, fun t ht _ ↦ ?_⟩
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self]
    exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
  · have hexR : ∀ u : E, ∃ R : E, (a ∈ S → Tendsto (fun t ↦ F t u) (𝓝[>] a) (𝓝 R)) ∧
        (a ∉ S → R = F a u) := fun u ↦ if haS : a ∈ S then
      let ⟨R, hR⟩ := hF_right u a haS ⟨ha, halt.trans_le hb⟩
      ⟨R, fun _ ↦ hR, fun h ↦ (h haS).elim⟩ else ⟨F a u, fun h ↦ (haS h).elim, fun _ ↦ rfl⟩
    have hexL : ∀ u : E, ∃ L : E, (b ∈ S → Tendsto (fun t ↦ F t u) (𝓝[<] b) (𝓝 L)) ∧
        (b ∉ S → L = F b u) := fun u ↦ if hbS : b ∈ S then
      let ⟨L, hL⟩ := hF_left u b hbS ⟨ha.trans_lt halt, hb⟩
      ⟨L, fun _ ↦ hL, fun h ↦ (h hbS).elim⟩ else ⟨F b u, fun h ↦ (hbS h).elim, fun _ ↦ rfl⟩
    let limR : E → E := fun u ↦ (hexR u).choose; let limL : E → E := fun u ↦ (hexL u).choose
    let G : ℝ → E → E := fun t u ↦ if t ≤ a then limR u else if b ≤ t then limL u else F t u
    have hsub : Ioo a b ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)
    have hlimR : ∀ u : E, Tendsto (fun t ↦ F t u) (𝓝[Ioo a b] a) (𝓝 (limR u)) := fun u ↦ by
      by_cases haS : a ∈ S
      · exact ((hexR u).choose_spec.1 haS).mono_left (nhdsWithin_Ioo_eq_nhdsGT halt).le
      · dsimp only [limR]; rw [(hexR u).choose_spec.2 haS]
        exact (hF_cont u a ⟨ha, halt.le.trans hb⟩ haS).mono_left (nhdsWithin_mono a hsub)
    have hlimL : ∀ u : E, Tendsto (fun t ↦ F t u) (𝓝[Ioo a b] b) (𝓝 (limL u)) := fun u ↦ by
      by_cases hbS : b ∈ S
      · exact ((hexL u).choose_spec.1 hbS).mono_left (nhdsWithin_Ioo_eq_nhdsLT halt).le
      · dsimp only [limL]; rw [(hexL u).choose_spec.2 hbS]
        exact (hF_cont u b ⟨ha.trans halt.le, hb⟩ hbS).mono_left (nhdsWithin_mono b hsub)
    have hG_Ioo : ∀ t ∈ Ioo a b, ∀ u, G t u = F t u := fun t ht u ↦ by
      dsimp [G]; rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht.1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht.2 h).elim]
    have hGa (u) : G a u = limR u := ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim
    have hGb (u) : G b u = limL u := by dsimp [G]; rw [ite_eq_right_iff.mpr
      fun h ↦ (not_le.mpr halt h).elim, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    have hG_cont : ∀ u : E, ContinuousOn (fun t ↦ G t u) (Icc a b) := fun u t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with hta | hat
      · rw [← hta]
        have htend : ContinuousWithinAt (fun τ ↦ G τ u) (Ioo a b) a := by
          rw [ContinuousWithinAt, hGa u]
          exact (hlimR u).congr'
            (eventually_mem_nhdsWithin.mono fun τ hτ ↦ (hG_Ioo τ hτ u).symm)
        refine (continuousWithinAt_insert_self.mpr htend).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Iio_mem_nhds halt)) fun τ hτ ↦
            (eq_or_lt_of_le hτ.1.1).elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr ⟨h, hτ.2⟩)
      · rcases eq_or_lt_of_le ht.2 with htb | htb
        · rw [htb]
          have htend : ContinuousWithinAt (fun τ ↦ G τ u) (Ioo a b) b := by
            rw [ContinuousWithinAt, hGb u]
            exact (hlimL u).congr'
              (eventually_mem_nhdsWithin.mono fun τ hτ ↦ (hG_Ioo τ hτ u).symm)
          refine (continuousWithinAt_insert_self.mpr htend).mono_of_mem_nhdsWithin
            (mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ioi_mem_nhds halt)) fun τ hτ ↦
              (eq_or_lt_of_le hτ.1.2).elim Or.inl fun h ↦ Or.inr ⟨hτ.2, h⟩)
        · have ht_not : t ∉ S :=
            fun h ↦ Set.disjoint_left.mp hdisj ⟨hat, htb⟩ (Finset.mem_coe.mpr h)
          refine ((hF_cont u t ⟨ha.trans hat.le, htb.le.trans hb⟩ ht_not).continuousAt
            (Icc_mem_nhds (ha.trans_lt hat) (htb.trans_le hb)) |>.congr ?_).continuousWithinAt
          filter_upwards [Ioo_mem_nhds hat htb] with τ hτ; exact (hG_Ioo τ hτ u).symm
    have hG_lip : ∀ t ∈ Icc a b, ∀ u v : E, ‖G t u - G t v‖ ≤ K * ‖u - v‖ := fun t ht u v ↦ by
      have hbd : ∀ τ ∈ Ioo a b, ‖F τ u - F τ v‖ ≤ K * ‖u - v‖ := fun τ hτ ↦
        hF_lip τ ⟨ha.trans hτ.1.le, hτ.2.le.trans hb⟩
          (fun h ↦ Set.disjoint_left.mp hdisj hτ (Finset.mem_coe.mpr h)) u v
      rcases eq_or_lt_of_le ht.1 with hta | hat
      · rw [← hta, hGa u, hGa v]
        have : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT halt]; infer_instance
        exact le_of_tendsto ((hlimR u).sub (hlimR v)).norm (eventually_mem_nhdsWithin.mono hbd)
      · rcases eq_or_lt_of_le ht.2 with htb | htb
        · rw [htb, hGb u, hGb v]
          have : (𝓝[Ioo a b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT halt]; infer_instance
          exact le_of_tendsto ((hlimL u).sub (hlimL v)).norm (eventually_mem_nhdsWithin.mono hbd)
        · rw [hG_Ioo t ⟨hat, htb⟩ u, hG_Ioo t ⟨hat, htb⟩ v]; exact hbd t ⟨hat, htb⟩
    obtain ⟨z, hz_c, hz_a, hz_d⟩ := exists_sol_Icc_of_lipschitz halt.le hG_cont hG_lip y₀
    refine ⟨z, hz_c, hz_a, fun _ _ ↦ trivial, fun t ht htS ↦ ?_⟩
    have hG_eq : G t (z t) = F t (z t) := by
      rcases eq_or_lt_of_le ht.1 with hta | hat
      · rw [← hta, hGa]; dsimp only [limR]; rw [(hexR (z a)).choose_spec.2 (hta ▸ htS)]
      · rcases eq_or_lt_of_le ht.2 with htb | htb
        · rw [htb, hGb]; dsimp only [limL]; rw [(hexL (z b)).choose_spec.2 (htb ▸ htS)]
        · exact hG_Ioo t ⟨hat, htb⟩ (z t)
    rw [← hG_eq]; exact hz_d t ht

omit [NormedSpace ℝ E] in
private lemma lipschitzOnWith_univ_of_norm_le {F : ℝ → E → E} {S : Finset ℝ} {T K : ℝ}
    (hK : ∀ t ∈ Icc 0 T, t ∉ S → ∀ u v : E, ‖F t u - F t v‖ ≤ K * ‖u - v‖) :
    ∀ t ∈ Icc 0 T, t ∉ S → LipschitzOnWith ⟨max K 0, le_max_right K 0⟩ (F t) univ :=
  fun t ht htS ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
    change dist (F t u) (F t v) ≤ max K 0 * dist u v; rw [dist_eq_norm, dist_eq_norm]
    exact (hK t ht htS u v).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))

/-- **Piecewise Picard–Lindelöf existence and uniqueness on `[0, T]`**. -/
theorem existsUnique_isPiecewiseForwardODESol_of_lipschitz [CompleteSpace E]
    {F : ℝ → E → E} {S : Finset ℝ} {T K : ℝ} (hT : 0 ≤ T)
    (hF_cont : ∀ u : E, ∀ t ∈ Icc 0 T, t ∉ S → ContinuousWithinAt (fun s ↦ F s u) (Icc 0 T) t)
    (hF_right : ∀ u : E, ∀ s ∈ S, s ∈ Ico 0 T → ∃ R : E, Tendsto (fun t ↦ F t u) (𝓝[>] s) (𝓝 R))
    (hF_left : ∀ u : E, ∀ s ∈ S, s ∈ Ioc 0 T → ∃ L : E, Tendsto (fun t ↦ F t u) (𝓝[<] s) (𝓝 L))
    (hF_lip : ∀ t ∈ Icc 0 T, t ∉ S → ∀ u v : E, ‖F t u - F t v‖ ≤ K * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsPiecewiseForwardODESol F S univ x₀ T x ∧
      ∀ y : ℝ → E, IsPiecewiseForwardODESol F S univ x₀ T y → EqOn y x (Icc 0 T) :=
  let ⟨x, hx⟩ :=
    exists_isPiecewiseForwardODESol_of_lipschitz hT hF_cont hF_right hF_left hF_lip x₀
  ⟨x, hx, fun _ hy ↦
    eqOn_Icc_of_lipschitzOn_piecewiseForwardODESol (lipschitzOnWith_univ_of_norm_le hF_lip) hy hx⟩

/-- **Global piecewise Picard–Lindelöf existence on `[0, ∞)`**. -/
theorem exists_isPiecewiseGlobalForwardODESol_of_lipschitz [CompleteSpace E]
    {F : ℝ → E → E} {S : Finset ℝ}
    (hF_cont : ∀ u : E, IsPiecewiseContinuousOn S (fun t ↦ F t u))
    (hF_right : ∀ u : E, ∀ s ∈ S, 0 ≤ s → ∃ R : E, Tendsto (fun t ↦ F t u) (𝓝[>] s) (𝓝 R))
    (hF_left : ∀ u : E, ∀ s ∈ S, 0 < s → ∃ L : E, Tendsto (fun t ↦ F t u) (𝓝[<] s) (𝓝 L))
    (hF_lip : ∀ T ≥ (0 : ℝ), ∃ K : ℝ, ∀ t ∈ Icc 0 T, t ∉ S →
      ∀ u v : E, ‖F t u - F t v‖ ≤ K * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsPiecewiseGlobalForwardODESol F S univ x₀ x := by
  classical
  have hex_nat : ∀ n : ℕ, ∃ x : ℝ → E, IsPiecewiseForwardODESol F S univ x₀ n x := fun n ↦
    let ⟨_, hK⟩ := hF_lip n (Nat.cast_nonneg n)
    exists_isPiecewiseForwardODESol_of_lipschitz (Nat.cast_nonneg n)
      (fun u t ht htS ↦ ((hF_cont u) t ht.1 htS).mono Icc_subset_Ici_self)
      (fun u s hs hsm ↦ hF_right u s hs hsm.1) (fun u s hs hsm ↦ hF_left u s hs hsm.1) hK x₀
  choose xN hxN using hex_nat
  have hagree : ∀ {m n : ℕ}, m ≤ n → EqOn (xN m) (xN n) (Icc 0 (m : ℝ)) := fun {m n} hmn ↦
    let ⟨_, hK⟩ := hF_lip m (Nat.cast_nonneg m)
    eqOn_Icc_of_lipschitzOn_piecewiseForwardODESol (lipschitzOnWith_univ_of_norm_le hK)
      (hxN m) ((hxN n).restrict_Icc (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn))
  let x : ℝ → E := fun t ↦ xN (⌈max t 0⌉₊ + 1) t
  have hx_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) n → x t = xN n t := fun n t ht ↦ by
    let m : ℕ := ⌈max t 0⌉₊ + 1
    have htm : t ∈ Icc (0 : ℝ) m :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    exact (le_total m n).elim (fun h ↦ hagree h htm) (fun h ↦ (hagree h ht).symm)
  have hlt : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  refine ⟨x, fun t ht ↦ ?_, by rw [hx_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, (hxN 0).apply_zero],
    fun _ _ ↦ trivial, fun t ht htS ↦ ?_⟩
  · exact (((hxN (⌈t⌉₊ + 1)).continuousOn t ⟨ht, (hlt t).le⟩).congr (fun _ hs ↦ hx_eq _ hs)
      (hx_eq _ ⟨ht, (hlt t).le⟩)).mono_of_mem_nhdsWithin (icc_ici_nhds_pc (hlt t))
  · have hxt : x t = xN (⌈t⌉₊ + 1) t := hx_eq _ ⟨ht, (hlt t).le⟩; rw [hxt]
    exact (((hxN (⌈t⌉₊ + 1)).hasDerivWithinAt ⟨ht, (hlt t).le⟩ htS).congr
      (fun _ hs ↦ hx_eq _ hs) hxt).mono_of_mem_nhdsWithin (icc_ici_nhds_pc (hlt t))

/-- **Global piecewise Picard–Lindelöf existence and uniqueness on `[0, ∞)`**. -/
theorem existsUnique_isPiecewiseGlobalForwardODESol_of_lipschitz [CompleteSpace E]
    {F : ℝ → E → E} {S : Finset ℝ}
    (hF_cont : ∀ u : E, IsPiecewiseContinuousOn S (fun t ↦ F t u))
    (hF_right : ∀ u : E, ∀ s ∈ S, 0 ≤ s → ∃ R : E, Tendsto (fun t ↦ F t u) (𝓝[>] s) (𝓝 R))
    (hF_left : ∀ u : E, ∀ s ∈ S, 0 < s → ∃ L : E, Tendsto (fun t ↦ F t u) (𝓝[<] s) (𝓝 L))
    (hF_lip : ∀ T ≥ (0 : ℝ), ∃ K : ℝ, ∀ t ∈ Icc 0 T, t ∉ S →
      ∀ u v : E, ‖F t u - F t v‖ ≤ K * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsPiecewiseGlobalForwardODESol F S univ x₀ x ∧
      ∀ y : ℝ → E, IsPiecewiseGlobalForwardODESol F S univ x₀ y → EqOn y x (Ici 0) :=
  let ⟨x, hx⟩ :=
    exists_isPiecewiseGlobalForwardODESol_of_lipschitz hF_cont hF_right hF_left hF_lip x₀
  ⟨x, hx, fun _ hy ↦ eqOn_Ici_of_lipschitzOn_piecewiseForwardODESol (fun T hT ↦
    let ⟨_, hK⟩ := hF_lip T hT; ⟨_, lipschitzOnWith_univ_of_norm_le hK⟩) hy hx⟩

end PiecewiseExistence

/-! ## 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Active Heaviside corner witness**: $\dot{x} = \mathrm{heavisideSwitch}(1, 2, 1)(t)$,
$x(0) = 0$, admits $x(t) = t$ ($t \le 1$) and $2t - 1$ ($t > 1$), non-differentiable at
$t = 1$. -/
theorem piecewiseContinuousIci_heaviside_corner_witness :
    let a : ℝ → ℝ := heavisideSwitch 1 2 1
    let x : ℝ → ℝ := fun t ↦ if t ≤ 1 then t else 2 * t - 1
    IsHeavisideStep 1 2 1 a ∧ IsHeavisideIci a ∧ IsNonnegPiecewiseContinuousIci a ∧
      IsPiecewiseGlobalForwardODESol (fun t (_ : ℝ) ↦ a t) {1} univ 0 x ∧
      ¬ DifferentiableAt ℝ x 1 := by
  intro a x
  have hx₁ : IsLocalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) univ 0 1 (fun t ↦ t) :=
    ⟨zero_le_one, rfl, fun _ _ ↦ trivial, fun t _ ↦ (hasDerivAt_id' t).hasDerivWithinAt⟩
  have hx₂ : IsGlobalForwardODESol (fun _ : ℝ ↦ (2 : ℝ)) univ 1 (fun t ↦ 1 + 2 * t) :=
    ⟨by norm_num, fun _ _ ↦ trivial, fun t _ ↦ by
      simpa using (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)).hasDerivWithinAt⟩
  have hglue : IsPiecewiseGlobalForwardODESol (fun t (_ : ℝ) ↦ if t < 1 then 1 else 2) {1}
      univ 0 (glueForward 1 (fun t ↦ t) (fun t ↦ 1 + 2 * t)) :=
    (isPiecewiseGlobalForwardODESol_heaviside_glue hx₁ hx₂).congr_field
      fun t _ _ _ _ ↦ by split_ifs <;> rfl
  have hxeq : EqOn x (glueForward 1 (fun t ↦ t) (fun t ↦ 1 + 2 * t)) (Ici 0) := fun t _ ↦ by
    dsimp [x]; by_cases hle : t ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, glueForward_of_le _ _ hle]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, glueForward_of_gt _ _ (not_le.mp hle)]; ring
  have hx_sol : IsPiecewiseGlobalForwardODESol (fun t (_ : ℝ) ↦ a t) {1} univ 0 x :=
    (hglue.congr hxeq).congr_field fun t _ _ _ _ ↦ by dsimp [a]; rw [heavisideSwitch_apply]
  have hndiff : ¬ DifferentiableAt ℝ x 1 := fun hd ↦ by
    have hxL : EqOn x (fun t ↦ t) (Iic 1) :=
      fun t (ht : t ≤ 1) ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim
    have hxR : EqOn x (fun t ↦ 2 * t - 1) (Ici 1) :=
      fun t (ht : 1 ≤ t) ↦ by dsimp [x]; split_ifs <;> linarith
    have hL' : HasDerivWithinAt x 1 (Iic 1) 1 :=
      (hasDerivAt_id' (1 : ℝ)).hasDerivWithinAt.congr hxL (hxL le_rfl)
    have hR' : HasDerivWithinAt x 2 (Ici 1) 1 :=
      (by simpa using (((hasDerivAt_id' (1 : ℝ)).const_mul (2 : ℝ)).sub_const
        1).hasDerivWithinAt : HasDerivWithinAt (fun t : ℝ ↦ 2 * t - 1) 2 (Ici 1) 1).congr
        hxR (hxR le_rfl)
    have h1 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)).symm.trans
      (hL'.derivWithin (uniqueDiffWithinAt_Iic 1))
    have h2 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
      (hR'.derivWithin (uniqueDiffWithinAt_Ici 1))
    linarith
  have ha_ici : IsHeavisideIci a :=
    isHeavisideIci_heavisideSwitch zero_le_one (by norm_num) zero_le_one
  exact ⟨isHeavisideStep_heavisideSwitch 1 2 zero_le_one, ha_ici,
    ha_ici.isNonnegPiecewiseContinuousIci, hx_sol, hndiff⟩

/-- **Local-boundedness sharpness witness**: `t ↦ (t - 1)⁻¹` (with `0` at `t = 1`) is
continuous on `[0, ∞)` outside `{1}`, yet fails `ODE.IsLocallyBoundedOnIci` and
`ODE.IsPiecewiseContinuousIci`. -/
theorem not_isPiecewiseContinuousIci_inv_sub_one :
    let g : ℝ → ℝ := fun t ↦ if t = 1 then 0 else (t - 1)⁻¹
    IsPiecewiseContinuousOn {1} g ∧ ¬ IsLocallyBoundedOnIci g ∧ ¬ IsPiecewiseContinuousIci g := by
  intro g
  have hpc : IsPiecewiseContinuousOn {1} g := fun t _ ht1 ↦ by
    have hne : t ≠ 1 := by simpa using ht1
    refine (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne)).congr
      ?_).continuousWithinAt
    filter_upwards [(isOpen_ne.mem_nhds hne : ({1} : Set ℝ)ᶜ ∈ 𝓝 t)] with s hs
    exact (ite_eq_right_iff.mpr fun h ↦ (hs h).elim).symm
  have hnot : ¬ IsLocallyBoundedOnIci g := fun hbd ↦ by
    obtain ⟨B, hB⟩ := hbd 2 (by norm_num)
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, by norm_num⟩)
    have hle := hB (1 + (B + 2)⁻¹)
      ⟨by linarith [inv_pos.mpr (show 0 < B + 2 by linarith)],
       by linarith [inv_le_one_of_one_le₀ (show 1 ≤ B + 2 by linarith)]⟩
    dsimp [g] at hle
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith [inv_pos.mpr (show 0 < B + 2 by linarith)],
      add_sub_cancel_left, inv_inv, abs_of_pos (by linarith)] at hle
    linarith
  exact ⟨hpc, hnot, fun h ↦ hnot h.locallyBoundedOnIci⟩

end Witnesses

end ODE
