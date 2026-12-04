/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Carathéodory Maps and the Scorza–Dragoni Theorem

A function `f : X → Y → Z` from a measurable space `X` and a topological space `Y` into a
topological space `Z` is a **Carathéodory map** with respect to a measure `μ` on `X` when
`x ↦ f x y` is `μ`-almost everywhere measurable for each fixed `y ∈ Y` and `y ↦ f x y` is
continuous on `Y` for `μ`-almost every `x ∈ X`. Under standard topological hypotheses (`Y`
locally compact and second countable, `Z` regular and second countable with its Borel `σ`-algebra),
a Carathéodory map lifts almost everywhere to a `μ`-almost everywhere measurable map
`X → C(Y, Z)` into the compact-open space of continuous maps
(`ContinuousMap.borel_eq_iSup_comap_eval_of_dense` and `ContinuousMap.instSecondCountableTopology`).
Applying Lusin's theorem (`AEMeasurable.exists_isClosed_measure_sdiff_lt_continuousOn`) to this lift
and composing with the jointly continuous evaluation map `C(Y, Z) × Y → Z` (`ContinuousEval`)
yields the **Scorza–Dragoni theorem**: on any measurable set `s ⊆ X` of finite measure and for any
`ε > 0`, there exists a closed (or compact, when `μ` is inner regular with respect to compact sets)
subset `K ⊆ s` with `μ (s \ K) < ε` such that the uncurried map `(x, y) ↦ f x y` is jointly
continuous on `K ×ˢ Set.univ`, together with `μ`-almost everywhere strong measurability of Nemytskii
compositions `x ↦ f x (g x)`. Everything is proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.IsCaratheodory`: Carathéodory map predicate with respect to `μ`.

## Main results

* `PaperLib.MeasureTheory.isCaratheodory_iff`,
  `PaperLib.MeasureTheory.IsCaratheodory.aemeasurable_fst`,
  `PaperLib.MeasureTheory.IsCaratheodory.ae_continuous_snd`,
  `PaperLib.MeasureTheory.isCaratheodory_of_measurable_of_continuous`,
  `PaperLib.MeasureTheory.IsCaratheodory.congr_ae`,
  `PaperLib.MeasureTheory.IsCaratheodory.mono_measure`,
  `PaperLib.MeasureTheory.IsCaratheodory.restrict`,
  `PaperLib.Continuous.isCaratheodory`: characterization, invariance, and basic constructors for
  Carathéodory maps.
* `PaperLib.MeasureTheory.IsCaratheodory.exists_aemeasurable_continuousMap`: almost-everywhere
  measurable compact-open lift `X → C(Y, Z)` of a Carathéodory map.
* `PaperLib.MeasureTheory.IsCaratheodory.exists_isClosed_measure_sdiff_lt_continuousOn`: closed-set
  Scorza–Dragoni theorem on weakly regular measure spaces.
* `PaperLib.MeasureTheory.IsCaratheodory.exists_isCompact_measure_sdiff_lt_continuousOn` and
  `exists_isCompact_measure_sdiff_lt_continuousOn_of_measurable_of_continuous` (in
  `PaperLib.MeasureTheory`): compact-set Scorza–Dragoni theorem on Hausdorff inner-regular measure
  spaces, both in the a.e. Carathéodory setting and for everywhere measurable/continuous maps.
* `PaperLib.MeasureTheory.IsCaratheodory.aestronglyMeasurable_comp`: Nemytskii composition
  measurability `AEStronglyMeasurable (fun x ↦ f x (g x)) μ` whenever `g : X → Y` is `μ`-almost
  everywhere measurable.

## References

* G. Scorza Dragoni, *Un teorema sulle funzioni continue rispetto ad una e misurabili rispetto ad
  un' altra variabile*, Rendiconti del Seminario Matematico della Università di Padova **17**
  (1948), 102–106.
* C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Mathematics **580**, Springer-Verlag, Berlin, 1977, doi:10.1007/bfb0087685.
* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, doi:10.1093/oso/9780198502456.001.0001.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

Carathéodory map, Scorza-Dragoni theorem, Nemytskii operator, Lusin theorem, compact-open topology
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

public section

namespace PaperLib

namespace MeasureTheory

section Defs

variable {X Y Z : Type*} [MeasurableSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z]

/-- A function `f : X → Y → Z` is a **Carathéodory map** with respect to a measure `μ` on `X` if
`x ↦ f x y` is `μ`-almost everywhere measurable for each fixed `y ∈ Y` and `y ↦ f x y` is
continuous on `Y` for `μ`-almost every `x ∈ X`. -/
def IsCaratheodory (μ : Measure X) (f : X → Y → Z) : Prop :=
  (∀ y : Y, AEMeasurable (fun x ↦ f x y) μ) ∧ ∀ᵐ x ∂μ, Continuous (f x)

/-- Pointwise characterization of `PaperLib.MeasureTheory.IsCaratheodory`. -/
@[grind =]
theorem isCaratheodory_iff {μ : Measure X} {f : X → Y → Z} :
    IsCaratheodory μ f ↔
      (∀ y : Y, AEMeasurable (fun x ↦ f x y) μ) ∧ ∀ᵐ x ∂μ, Continuous (f x) := Iff.rfl

/-- Every Carathéodory map is `μ`-almost everywhere measurable in its first argument. -/
theorem IsCaratheodory.aemeasurable_fst {μ : Measure X} {f : X → Y → Z}
    (hf : IsCaratheodory μ f) (y : Y) : AEMeasurable (fun x ↦ f x y) μ := hf.1 y

/-- Every Carathéodory map is continuous in its second argument for `μ`-almost every `x`. -/
theorem IsCaratheodory.ae_continuous_snd {μ : Measure X} {f : X → Y → Z}
    (hf : IsCaratheodory μ f) : ∀ᵐ x ∂μ, Continuous (f x) := hf.2

/-- A map everywhere measurable in its first argument and everywhere continuous in its second
argument is a Carathéodory map for every measure `μ`. -/
theorem isCaratheodory_of_measurable_of_continuous (μ : Measure X) {f : X → Y → Z}
    (hmeas : ∀ y : Y, Measurable (fun x ↦ f x y)) (hcont : ∀ x : X, Continuous (f x)) :
    IsCaratheodory μ f :=
  ⟨fun y ↦ (hmeas y).aemeasurable, Eventually.of_forall hcont⟩

/-- `IsCaratheodory` is preserved when modifying `f` on a `μ`-null set of first coordinates. -/
theorem IsCaratheodory.congr_ae {μ : Measure X} {f g : X → Y → Z}
    (hf : IsCaratheodory μ f) (hfg : f =ᵐ[μ] g) : IsCaratheodory μ g :=
  ⟨fun y ↦ (hf.1 y).congr (hfg.mono fun _ hx ↦ congrFun hx y),
    hf.2.mp (hfg.mono fun _ hx hfx ↦ hx ▸ hfx)⟩

/-- `IsCaratheodory` passes to any measure dominated by `μ`. -/
theorem IsCaratheodory.mono_measure {μ ν : Measure X} {f : X → Y → Z}
    (hf : IsCaratheodory μ f) (hν : ν ≤ μ) : IsCaratheodory ν f :=
  ⟨fun y ↦ (hf.1 y).mono_measure hν, ae_mono hν hf.2⟩

/-- `IsCaratheodory` passes to `μ.restrict s` for every subset `s ⊆ X`. -/
theorem IsCaratheodory.restrict {μ : Measure X} {f : X → Y → Z}
    (hf : IsCaratheodory μ f) (s : Set X) : IsCaratheodory (μ.restrict s) f :=
  hf.mono_measure Measure.restrict_le_self

end Defs

end MeasureTheory

/-- Every jointly continuous map `f : X × Y → Z` curries to a Carathéodory map on any topological
measure space with open sets measurable and Borel target. -/
theorem Continuous.isCaratheodory {X Y Z : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure X) {f : X → Y → Z} (hf : Continuous (Function.uncurry f)) :
    MeasureTheory.IsCaratheodory μ f :=
  MeasureTheory.isCaratheodory_of_measurable_of_continuous μ
    (fun _ ↦ (hf.comp (continuous_id.prodMk continuous_const)).measurable)
    (fun _ ↦ hf.comp (continuous_const.prodMk continuous_id))

namespace MeasureTheory

section ScorzaDragoni

variable {X Y Z : Type*} [MeasurableSpace X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [RegularSpace Z] [SecondCountableTopology Z]

/-- **Compact-open lift of a Carathéodory map.** When `Y` is locally compact and second countable
and `Z` is regular and second countable with its Borel `σ`-algebra, any Carathéodory map
`f : X → Y → Z` into a nonempty target `Z` agrees `μ`-almost everywhere with a `μ`-almost
everywhere measurable map `Φ : X → C(Y, Z)` into the space of continuous maps equipped with the
compact-open Borel `σ`-algebra. -/
theorem IsCaratheodory.exists_aemeasurable_continuousMap [Nonempty Z] {μ : Measure X}
    {f : X → Y → Z} (hf : IsCaratheodory μ f) :
    ∃ Φ : X → C(Y, Z), AEMeasurable Φ μ ∧ ∀ᵐ x ∂μ, ∀ y : Y, Φ x y = f x y := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Y
  have hmeas_mk (y : Y) : Measurable (fun x ↦ (hf.1 y).mk (fun x' ↦ f x' y) x) :=
    (hf.1 y).measurable_mk
  have hae_D : ∀ᵐ x ∂μ, ∀ y ∈ D, (hf.1 y).mk (fun x' ↦ f x' y) x = f x y :=
    (ae_ball_iff hD_count).2 fun y _ ↦ (hf.1 y).ae_eq_mk.symm
  set E : Set X := {x | Continuous (f x) ∧ ∀ y ∈ D, (hf.1 y).mk (fun x' ↦ f x' y) x = f x y}
  have hE_ae : ∀ᵐ x ∂μ, x ∈ E := hf.2.and hae_D
  set N : Set X := toMeasurable μ Eᶜ
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ Eᶜ
  have hN_null : μ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hE_ae
  have hx_mem_E {x : X} (hx : x ∉ N) : x ∈ E :=
    by_contra fun hxE ↦ hx (subset_toMeasurable μ Eᶜ hxE)
  let Φ : X → C(Y, Z) := fun x ↦
    if hx : x ∈ N then ContinuousMap.const Y z₀ else ⟨f x, (hx_mem_E hx).1⟩
  have hΦ_meas : Measurable Φ := by
    have hgen := ContinuousMap.borel_eq_iSup_comap_eval_of_dense (X := Y) (Y := Z) hD_dense
    rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := C(Y, Z)), hgen]
    simp_rw [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
      ← BorelSpace.measurable_eq (α := Z), ← measurable_iff_comap_le]
    intro y hyD
    have heq : ((fun g : C(Y, Z) ↦ g y) ∘ Φ) =
        N.piecewise (fun _ ↦ z₀) (fun x ↦ (hf.1 y).mk (fun x' ↦ f x' y) x) := by
      ext x
      by_cases hx : x ∈ N
      · simp [Φ, hx, Set.piecewise]
      · simp [Φ, hx, Set.piecewise, (hx_mem_E hx).2 y hyD]
    rw [heq]
    exact Measurable.piecewise hN_meas measurable_const (hmeas_mk y)
  refine ⟨Φ, hΦ_meas.aemeasurable, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN_null] with x hxN y
  simp [Φ, hxN]

/-- **Scorza–Dragoni theorem (closed-set form).** Let `X` be a topological space with open sets
measurable and a weakly regular measure `μ`, let `Y` be locally compact and second countable, and
let `Z` be regular and second countable with its Borel `σ`-algebra. For every Carathéodory map
`f : X → Y → Z`, every measurable set `s ⊆ X` of finite measure, and every `ε > 0`, there exists a
closed subset `F ⊆ s` with `μ (s \ F) < ε` such that `(x, y) ↦ f x y` is jointly continuous on
`F ×ˢ Set.univ`. -/
theorem IsCaratheodory.exists_isClosed_measure_sdiff_lt_continuousOn
    [TopologicalSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.WeaklyRegular] {f : X → Y → Z} (hf : IsCaratheodory μ f)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ F ⊆ s, IsClosed F ∧ μ (s \ F) < ε ∧ ContinuousOn (Function.uncurry f) (F ×ˢ univ) := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · rcases isEmpty_or_nonempty Y with hY | hY
    · obtain ⟨F, hFs, hFcl, hFμ⟩ := hs.exists_isClosed_sdiff_lt hμs hε
      exact ⟨F, hFs, hFcl, hFμ, fun p _ ↦ hY.elim p.2⟩
    · rcases isEmpty_or_nonempty X with hX | hX
      · exact ⟨∅, empty_subset _, isClosed_empty,
          by simpa [Subsingleton.elim s ∅] using pos_iff_ne_zero.2 hε, fun p _ ↦ hX.elim p.1⟩
      · obtain ⟨x₀⟩ := hX
        obtain ⟨y₀⟩ := hY
        exact (hZ.false (f x₀ y₀)).elim
  · obtain ⟨Φ, hΦ_meas, hΦ_ae⟩ := hf.exists_aemeasurable_continuousMap
    set M : Set X := toMeasurable μ {x | ¬ ∀ y : Y, Φ x y = f x y}
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable μ _
    have hM_null : μ M = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hΦ_ae
    have hsM_meas : MeasurableSet (s \ M) := hs.diff hM_meas
    have hsM_lt : μ (s \ M) ≠ ∞ := ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)
    obtain ⟨F, hFsM, hFcl, hFμ, hFcont⟩ :=
      hΦ_meas.exists_isClosed_measure_sdiff_lt_continuousOn hsM_meas.nullMeasurableSet hsM_lt hε
    refine ⟨F, hFsM.trans sdiff_subset, hFcl, ?_, ?_⟩
    · rwa [Set.sdiff_sdiff_comm, measure_sdiff_null hM_null] at hFμ
    · have hev : ContinuousOn (fun p : X × Y ↦ Φ p.1 p.2) (F ×ˢ univ) :=
        continuous_eval.comp_continuousOn (hFcont.prodMap continuousOn_id)
      refine hev.congr fun ⟨x, y⟩ ⟨hxF, _⟩ ↦ ?_
      have hxM : x ∉ M := (hFsM hxF).2
      have hall : ∀ y' : Y, Φ x y' = f x y' :=
        not_not.mp fun hnot ↦ hxM (subset_toMeasurable μ _ hnot)
      exact (hall y).symm

/-- **Scorza–Dragoni theorem (compact-set form).** Let `X` be a Hausdorff space with open sets
measurable equipped with a measure `μ` that is weakly regular and inner regular with respect to
compact sets for finite-measure sets (`μ.InnerRegularCompactLTTop`), let `Y` be locally compact and
second countable, and let `Z` be regular and second countable with its Borel `σ`-algebra. For every
Carathéodory map `f : X → Y → Z`, every measurable set `s ⊆ X` of finite measure, and every
`ε > 0`, there exists a compact subset `K ⊆ s` with `μ (s \ K) < ε` such that `(x, y) ↦ f x y` is
jointly continuous on `K ×ˢ Set.univ`. -/
theorem IsCaratheodory.exists_isCompact_measure_sdiff_lt_continuousOn
    [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.WeaklyRegular] [μ.InnerRegularCompactLTTop]
    {f : X → Y → Z} (hf : IsCaratheodory μ f)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ μ (s \ K) < ε ∧ ContinuousOn (Function.uncurry f) (K ×ˢ univ) := by
  classical
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨F, hFs, hFcl, hFμ, hFcont⟩ :=
    hf.exists_isClosed_measure_sdiff_lt_continuousOn hs hμs hε2
  have hF_fin : μ F ≠ ∞ := ne_top_of_le_ne_top hμs (measure_mono hFs)
  obtain ⟨K, hKF, hKc, hKμ⟩ := hFcl.measurableSet.exists_isCompact_sdiff_lt hF_fin hε2
  refine ⟨K, hKF.trans hFs, hKc, ?_, hFcont.mono (prod_mono_left hKF)⟩
  have hsub : s \ K ⊆ (s \ F) ∪ (F \ K) := fun x ⟨hxs, hxK⟩ ↦
    if hxF : x ∈ F then Or.inr ⟨hxF, hxK⟩ else Or.inl ⟨hxs, hxF⟩
  calc μ (s \ K)
      ≤ μ ((s \ F) ∪ (F \ K)) := measure_mono hsub
    _ ≤ μ (s \ F) + μ (F \ K) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hFμ hKμ
    _ = ε := ENNReal.add_halves ε

/-- **Scorza–Dragoni theorem** for maps everywhere measurable in the first coordinate and everywhere
continuous in the second coordinate on a Hausdorff space with a weakly regular and compact-inner-
regular measure. -/
theorem exists_isCompact_measure_sdiff_lt_continuousOn_of_measurable_of_continuous
    [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.WeaklyRegular] [μ.InnerRegularCompactLTTop]
    {f : X → Y → Z} (hmeas : ∀ y : Y, Measurable (fun x ↦ f x y))
    (hcont : ∀ x : X, Continuous (f x))
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ μ (s \ K) < ε ∧ ContinuousOn (Function.uncurry f) (K ×ˢ univ) :=
  (isCaratheodory_of_measurable_of_continuous μ hmeas hcont)
    |>.exists_isCompact_measure_sdiff_lt_continuousOn hs hμs hε

end ScorzaDragoni

section Nemytskii

variable {X Y Z : Type*} [MeasurableSpace X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- **Nemytskii measurability for Carathéodory maps.** If `f : X → Y → Z` is a Carathéodory map
into a pseudometrizable second-countable Borel space `Z` and `g : X → Y` is `μ`-almost everywhere
measurable, then `x ↦ f x (g x)` is `μ`-almost everywhere strongly measurable. -/
theorem IsCaratheodory.aestronglyMeasurable_comp
    {μ : Measure X} {f : X → Y → Z} (hf : IsCaratheodory μ f)
    {g : X → Y} (hg : AEMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ f x (g x)) μ := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · rcases isEmpty_or_nonempty X with hX | hX
    · refine ⟨fun x ↦ f x (g x), StronglyMeasurable.of_discrete, EventuallyEq.rfl⟩
    · obtain ⟨x₀⟩ := hX
      exact (hZ.false (f x₀ (g x₀))).elim
  · obtain ⟨Φ, hΦ_meas, hΦ_ae⟩ := hf.exists_aemeasurable_continuousMap
    have hcomp_meas : AEMeasurable (fun x ↦ Φ x (g x)) μ :=
      continuous_eval.measurable.comp_aemeasurable (hΦ_meas.prodMk hg)
    exact hcomp_meas.aestronglyMeasurable.congr (hΦ_ae.mono fun x hx ↦ hx (g x))

end Nemytskii

section NonVacuityAndSharpness

-- Concrete positive check: the bilinear integrand `(x, y) ↦ x * y` on `ℝ × ℝ` is a Carathéodory
-- map with respect to any measure `μ` on `ℝ`.
example (μ : Measure ℝ) : IsCaratheodory μ (fun x y : ℝ ↦ x * y) :=
  PaperLib.Continuous.isCaratheodory μ continuous_mul

-- Sharpness of the positive-measure error `ε > 0` in Scorza–Dragoni: the Carathéodory integrand
-- `f x y = (Ici 0).indicator (fun _ ↦ 1) x + y` on `ℝ × ℝ` satisfies `IsCaratheodory volume f`,
-- yet `Function.uncurry f` is not jointly continuous on `Set.univ ×ˢ Set.univ`.
example :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x + y
    IsCaratheodory volume f ∧ ¬ ContinuousOn (Function.uncurry f) (univ ×ˢ univ) := by
  intro f
  refine ⟨isCaratheodory_of_measurable_of_continuous volume
    (fun y ↦ (measurable_const.indicator measurableSet_Ici).add measurable_const)
    (fun x ↦ continuous_const.add continuous_id), ?_⟩
  rw [univ_prod_univ, continuousOn_univ]
  intro hcont
  have hx : Continuous (fun x : ℝ ↦ f x 0) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hlim := hx.tendsto 0
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 0, f x 0 = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hxlt
    have hnot : x ∉ Ici (0 : ℝ) := not_le_of_gt hxlt
    simp [f, hnot]
  have h0 : f 0 0 = 1 := by simp [f]
  have ht0 : Tendsto (fun x : ℝ ↦ f x 0) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have ht1 : Tendsto (fun x : ℝ ↦ f x 0) (𝓝[<] 0) (𝓝 1) :=
    h0 ▸ hlim.mono_left nhdsWithin_le_nhds
  exact zero_ne_one (tendsto_nhds_unique ht0 ht1)

end NonVacuityAndSharpness

end MeasureTheory

end PaperLib
