/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Dynamics.Flow.TrajectoryEquiv

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basins of Attraction, Topological Attractors, and Milnor Attractors for Flows

This module develops the topological and measure-theoretic theory of attractors and repellers for
continuous $\mathbb{R}$-flows, following Milnor's measure-theoretic framework (Milnor, 1985). All
results are proved unconditionally under standard Lean axioms:

1. **Forward attraction and basins (`PaperLib.Flow.IsAttractedTo`,
   `PaperLib.Flow.basinOfAttraction`)**:
   pointwise attraction to a set $A \subseteq X$ (entering and remaining in every open neighborhood
   of $A$ as $t \to +\infty$), equivalence with convergence to the neighborhood filter
   $\mathcal{N}^s(A)$, monotonicity, invariance of the basin $\mathcal{B}(A)$, and inclusion of
   invariant sets and pointwise stable sets.
2. **$\omega$-limit basins (`PaperLib.Flow.omegaBasinOfAttraction`)**:
   the set of points with nonempty $\omega$-limit set contained in $A$, flow invariance, and the
   identification $\mathcal{B}(A) = \mathcal{B}_\omega(A)$ for closed sets $A$ on compact regular
   (in particular, compact Hausdorff) spaces.
3. **Topological attractors and repellers (`PaperLib.Flow.IsTopologicalAttractor`,
   `PaperLib.Flow.IsTopologicalRepeller`)**:
   nonempty compact invariant sets admitting an open neighborhood uniformly attracted into every
   open neighborhood of $A$, together with time-reversal duality.
4. **Milnor attracting sets, Milnor attractors, open-basin Milnor attractors, and repellers
   (`PaperLib.Flow.IsMilnorAttractingSet`, `PaperLib.Flow.IsMilnorRepellingSet`,
   `PaperLib.Flow.IsMilnorAttractor`, `PaperLib.Flow.IsMilnorRepeller`,
   `PaperLib.Flow.IsOpenBasinMilnorAttractor`, `PaperLib.Flow.IsOpenBasinMilnorRepeller`)**:
   nonempty closed invariant sets with positive-measure basin (with respect to a measure $\mu$)
   together with Milnor's (1985) minimality condition (no strictly smaller closed subset captures
   the basin up to a $\mu$-null set), the purely topological open-basin minimality condition
   guaranteeing Milnor attraction for every open-positive measure $\mu$, singleton/Hausdorff
   implications from topological attractors, and time-reversal duality.
5. **Linear exponential flow witnesses on $\mathbb{R}$**:
   using `Flow.expScalingFlow` ($(t, x) \mapsto e^t x$) and its time reversal
   `Flow.expScalingFlow.reverse` ($(t, x) \mapsto e^{-t} x$) with Lebesgue measure
   `MeasureTheory.volume`, we verify positive and negative witnesses demonstrating both the
   positive-measure basin condition and Milnor minimality (ruling out $\mathbb{R}$ for the
   expanding flow and $[0, \infty)$ for the contracting flow).

## Main definitions

* `PaperLib.Flow.IsAttractedTo`, `PaperLib.Flow.basinOfAttraction`,
  `PaperLib.Flow.omegaBasinOfAttraction`.
* `PaperLib.Flow.IsTopologicalAttractor`, `PaperLib.Flow.IsTopologicalRepeller`.
* `PaperLib.Flow.IsMilnorAttractingSet`, `PaperLib.Flow.IsMilnorRepellingSet`,
  `PaperLib.Flow.IsMilnorAttractor`, `PaperLib.Flow.IsMilnorRepeller`.
* `PaperLib.Flow.IsOpenBasinMilnorAttractor`, `PaperLib.Flow.IsOpenBasinMilnorRepeller`.

## Main results

* `PaperLib.Flow.isAttractedTo_iff_tendsto_nhdsSet`, `PaperLib.Flow.isAttractedTo_mono`,
  `PaperLib.Flow.isAttractedTo_of_mem_stableSet`, `PaperLib.Flow.isAttractedTo_flow_apply_iff`,
  `PaperLib.Flow.isAttractedTo_of_mem_of_isInvariant`.
* `PaperLib.Flow.basinOfAttraction_empty`, `PaperLib.Flow.isInvariant_basinOfAttraction`,
  `PaperLib.Flow.basinOfAttraction_mono`, `PaperLib.Flow.subset_basinOfAttraction_of_isInvariant`,
  `PaperLib.Flow.stableSet_subset_basinOfAttraction`.
* `PaperLib.Flow.omegaBasinOfAttraction_empty`, `PaperLib.Flow.isInvariant_omegaBasinOfAttraction`,
  `PaperLib.Flow.omegaLimitPt_subset_of_isAttractedTo`,
  `PaperLib.Flow.basinOfAttraction_subset_omegaBasin_of_compact`,
  `PaperLib.Flow.omegaBasinOfAttraction_subset_basin_of_compact`,
  `PaperLib.Flow.basinOfAttraction_eq_omegaBasin_of_compact`.
* `PaperLib.Flow.IsTopologicalAttractor.exists_open_subset_basin`,
  `PaperLib.Flow.isTopologicalRepeller_reverse_iff`.
* `PaperLib.Flow.isMilnorRepellingSet_reverse_iff`,
  `PaperLib.Flow.IsTopologicalAttractor.isMilnorAttractingSet`,
  `PaperLib.Flow.IsTopologicalRepeller.isMilnorRepellingSet`.
* `PaperLib.Flow.isMilnorRepeller_reverse_iff`,
  `PaperLib.Flow.isMilnorAttractor_singleton_iff_isMilnorAttractingSet`,
  `PaperLib.Flow.IsTopologicalAttractor.isMilnorAttractor_singleton`.
* `PaperLib.Flow.IsOpenBasinMilnorAttractor.isMilnorAttractor`,
  `PaperLib.Flow.IsOpenBasinMilnorRepeller.isMilnorRepeller`,
  `PaperLib.Flow.isOpenBasinMilnorRepeller_reverse_iff`,
  `PaperLib.Flow.IsTopologicalRepeller.isMilnorRepeller_singleton`.

## References

* J. Milnor, *On the concept of attractor*, Comm. Math. Phys. 99 (1985), 177–195,
  `doi:10.1007/bf01212280`.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer-Verlag, New York (1983), `doi:10.1007/978-1-4612-1140-2`.
* J. K. Hale, *Asymptotic Behavior of Dissipative Systems*, American Mathematical Society,
  Providence, RI (2010), `doi:10.1090/surv/025`.

## Tags

Milnor attractor, topological attractor, basin of attraction, omega-limit set, continuous flow
-/

public section

open Filter Set Topology MeasureTheory

namespace PaperLib.Flow

open _root_.Flow

universe u

variable {X : Type u} [TopologicalSpace X]

/-! ### Forward attraction and basins of attraction -/

section Attraction

/-- A point `x` is attracted to a set `A` under a flow `φ` if for every open neighborhood `U` of
`A`, the forward trajectory `t ↦ φ t x` eventually enters and remains in `U`. -/
def IsAttractedTo (φ : _root_.Flow ℝ X) (x : X) (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → A ⊆ U → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → φ t x ∈ U

/-- Definitional equality for `PaperLib.Flow.IsAttractedTo`. -/
lemma isAttractedTo_def (φ : _root_.Flow ℝ X) (x : X) (A : Set X) :
    IsAttractedTo φ x A =
      (∀ U : Set X, IsOpen U → A ⊆ U → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → φ t x ∈ U) := by rfl

/-- Characterization of `PaperLib.Flow.IsAttractedTo`. -/
lemma isAttractedTo_iff {φ : _root_.Flow ℝ X} {x : X} {A : Set X} :
    IsAttractedTo φ x A ↔
      ∀ U : Set X, IsOpen U → A ⊆ U → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → φ t x ∈ U := Iff.rfl

/-- Forward attraction to `A` is equivalent to convergence of the forward orbit to the set
neighborhood filter `𝓝ˢ A`. -/
theorem isAttractedTo_iff_tendsto_nhdsSet {φ : _root_.Flow ℝ X} {x : X} {A : Set X} :
    IsAttractedTo φ x A ↔ Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝ˢ A) := by
  rw [isAttractedTo_iff, tendsto_def]
  constructor
  · intro h S hS
    rcases mem_nhdsSet_iff_exists.mp hS with ⟨U, hUopen, hAU, hUS⟩
    rcases h U hUopen hAU with ⟨T, hT⟩
    exact eventually_atTop.mpr ⟨T, fun t ht ↦ hUS (hT t ht)⟩
  · intro h U hUopen hAU
    exact eventually_atTop.mp (h U (hUopen.mem_nhdsSet.mpr hAU))

/-- Forward attraction is monotone in the target set. -/
theorem isAttractedTo_mono {φ : _root_.Flow ℝ X} {x : X} {A B : Set X}
    (h : IsAttractedTo φ x A) (hAB : A ⊆ B) : IsAttractedTo φ x B :=
  fun U hU hBU ↦ h U hU (hAB.trans hBU)

/-- Every point in the stable set of `p ∈ A` is attracted to `A`. -/
theorem isAttractedTo_of_mem_stableSet {φ : _root_.Flow ℝ X} {x p : X} {A : Set X}
    (hx : x ∈ φ.stableSet p) (hp : p ∈ A) : IsAttractedTo φ x A := by
  rw [mem_stableSet] at hx
  intro U hU hAU
  exact eventually_atTop.mp (hx.eventually (hU.mem_nhds (hAU hp)))

/-- Forward attraction is invariant under shifting along an orbit. -/
theorem isAttractedTo_flow_apply_iff {φ : _root_.Flow ℝ X} (s : ℝ) (x : X) (A : Set X) :
    IsAttractedTo φ (φ s x) A ↔ IsAttractedTo φ x A := by
  constructor
  · intro h U hU hAU
    rcases h U hU hAU with ⟨T, hT⟩
    refine ⟨T + s, fun t ht ↦ ?_⟩
    have hts : T ≤ t - s := by linarith
    have hmem : φ (t - s) (φ s x) ∈ U := hT (t - s) hts
    rwa [← φ.map_add, sub_add_cancel] at hmem
  · intro h U hU hAU
    rcases h U hU hAU with ⟨T, hT⟩
    refine ⟨T - s, fun t ht ↦ ?_⟩
    have hts : T ≤ t + s := by linarith
    rw [← φ.map_add]
    exact hT (t + s) hts

/-- Every point of a flow-invariant set `A` is attracted to `A`. -/
theorem isAttractedTo_of_mem_of_isInvariant {φ : _root_.Flow ℝ X} {A : Set X}
    (hinv : IsInvariant φ A) {x : X} (hx : x ∈ A) : IsAttractedTo φ x A :=
  fun _ _ hAU ↦ ⟨0, fun t _ ↦ hAU (hinv t hx)⟩

/-- The basin of attraction of `A` under a flow `φ` is the set of all points attracted to `A`. -/
def basinOfAttraction (φ : _root_.Flow ℝ X) (A : Set X) : Set X :=
  {x : X | IsAttractedTo φ x A}

/-- Definitional equality for `PaperLib.Flow.basinOfAttraction`. -/
lemma basinOfAttraction_def (φ : _root_.Flow ℝ X) (A : Set X) :
    basinOfAttraction φ A = {x : X | IsAttractedTo φ x A} := by rfl

/-- Membership characterization for `PaperLib.Flow.basinOfAttraction`. -/
@[simp]
lemma mem_basinOfAttraction_iff {φ : _root_.Flow ℝ X} {x : X} {A : Set X} :
    x ∈ basinOfAttraction φ A ↔ IsAttractedTo φ x A := Iff.rfl

/-- The basin of attraction of the empty set is empty. -/
@[simp]
theorem basinOfAttraction_empty (φ : _root_.Flow ℝ X) :
    basinOfAttraction φ ∅ = ∅ := by
  ext x
  simp only [mem_basinOfAttraction_iff, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨T, hT⟩ := h ∅ isOpen_empty Subset.rfl
  exact hT T le_rfl

/-- The basin of attraction of any set is invariant under the flow. -/
theorem isInvariant_basinOfAttraction (φ : _root_.Flow ℝ X) (A : Set X) :
    IsInvariant φ (basinOfAttraction φ A) := by
  intro t x hx
  exact (isAttractedTo_flow_apply_iff t x A).mpr hx

/-- The basin of attraction is monotone in the target set. -/
@[gcongr]
theorem basinOfAttraction_mono (φ : _root_.Flow ℝ X) {A B : Set X} (hAB : A ⊆ B) :
    basinOfAttraction φ A ⊆ basinOfAttraction φ B :=
  fun _ hx ↦ isAttractedTo_mono hx hAB

/-- Every flow-invariant set is contained in its own basin of attraction. -/
theorem subset_basinOfAttraction_of_isInvariant {φ : _root_.Flow ℝ X} {A : Set X}
    (hinv : IsInvariant φ A) : A ⊆ basinOfAttraction φ A :=
  fun _ hx ↦ isAttractedTo_of_mem_of_isInvariant hinv hx

/-- For every `p ∈ A`, the stable set of `p` is contained in the basin of attraction of `A`. -/
theorem stableSet_subset_basinOfAttraction {φ : _root_.Flow ℝ X} {p : X} {A : Set X} (hp : p ∈ A) :
    φ.stableSet p ⊆ basinOfAttraction φ A :=
  fun _ hx ↦ isAttractedTo_of_mem_stableSet hx hp

end Attraction

/-! ### $\omega$-limit basins and comparison on compact spaces -/

section OmegaBasin

/-- The $\omega$-limit basin of attraction of `A` under a flow `φ` consists of all points whose
$\omega$-limit set is nonempty and contained in `A`. -/
def omegaBasinOfAttraction (φ : _root_.Flow ℝ X) (A : Set X) : Set X :=
  {x : X | (φ.omegaLimitPt x).Nonempty ∧ φ.omegaLimitPt x ⊆ A}

/-- Definitional equality for `PaperLib.Flow.omegaBasinOfAttraction`. -/
lemma omegaBasinOfAttraction_def (φ : _root_.Flow ℝ X) (A : Set X) :
    omegaBasinOfAttraction φ A = {x : X | (φ.omegaLimitPt x).Nonempty ∧ φ.omegaLimitPt x ⊆ A} := by
  rfl

/-- Membership characterization for `PaperLib.Flow.omegaBasinOfAttraction`. -/
@[simp]
lemma mem_omegaBasinOfAttraction_iff {φ : _root_.Flow ℝ X} {x : X} {A : Set X} :
    x ∈ omegaBasinOfAttraction φ A ↔ (φ.omegaLimitPt x).Nonempty ∧ φ.omegaLimitPt x ⊆ A :=
  Iff.rfl

/-- The $\omega$-limit basin of attraction of the empty set is empty. -/
@[simp]
theorem omegaBasinOfAttraction_empty (φ : _root_.Flow ℝ X) :
    omegaBasinOfAttraction φ ∅ = ∅ := by
  ext x
  simp only [mem_omegaBasinOfAttraction_iff, subset_empty_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨y, hy⟩, hemp⟩
  exact absurd (hemp ▸ hy) (notMem_empty y)

/-- The $\omega$-limit basin of attraction of any set is invariant under the flow. -/
theorem isInvariant_omegaBasinOfAttraction (φ : _root_.Flow ℝ X) (A : Set X) :
    IsInvariant φ (omegaBasinOfAttraction φ A) := by
  intro t x hx
  simpa only [mem_omegaBasinOfAttraction_iff, φ.omegaLimitPt_apply] using hx

/-- On a regular topological space, if `x` is attracted to a closed set `A`, then every
$\omega$-limit point of `x` belongs to `A`. -/
theorem omegaLimitPt_subset_of_isAttractedTo [RegularSpace X] {φ : _root_.Flow ℝ X} {x : X}
    {A : Set X} (hA : IsClosed A) (hx : IsAttractedTo φ x A) : φ.omegaLimitPt x ⊆ A := by
  intro y hy
  by_contra hyA
  obtain ⟨K, ⟨hKnhds, hKcl⟩, hKA⟩ :=
    (closed_nhds_basis y).mem_iff.mp (hA.isOpen_compl.mem_nhds hyA)
  obtain ⟨T, hT⟩ := hx Kᶜ hKcl.isOpen_compl (subset_compl_comm.mp hKA)
  have hfreq : ∃ᶠ t : ℝ in atTop, φ t x ∈ K :=
    (mapClusterPt_iff_frequently.mp ((mem_omegaLimitPt_iff_mapClusterPt).mp hy)) K hKnhds
  obtain ⟨t, ht, hmem⟩ := (Filter.frequently_atTop.mp hfreq) T
  exact hT t ht hmem

/-- On a compact regular space, the basin of attraction of a closed set `A` is contained in its
$\omega$-limit basin of attraction. -/
theorem basinOfAttraction_subset_omegaBasin_of_compact [CompactSpace X] [RegularSpace X]
    {φ : _root_.Flow ℝ X} {A : Set X} (hA : IsClosed A) :
    basinOfAttraction φ A ⊆ omegaBasinOfAttraction φ A := by
  intro x hx
  refine ⟨?_, omegaLimitPt_subset_of_isAttractedTo hA hx⟩
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := fun t : ℝ ↦ φ t x)
    (by simp)
  exact ⟨y, (mem_omegaLimitPt_iff_mapClusterPt).mpr hy⟩

/-- On a compact space, every point in the $\omega$-limit basin of `A` lies in the basin of
attraction of `A`. -/
theorem omegaBasinOfAttraction_subset_basin_of_compact [CompactSpace X]
    {φ : _root_.Flow ℝ X} {A : Set X} :
    omegaBasinOfAttraction φ A ⊆ basinOfAttraction φ A := by
  intro x hx U hUopen hAU
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ t : ℝ in atTop, t ∈ (fun t : ℝ ↦ φ t x) ⁻¹' Uᶜ := by
    rw [Filter.frequently_atTop]
    intro T
    rcases hnot T with ⟨t, ht, hnt⟩
    exact ⟨t, ht, hnt⟩
  have hne : (atTop ⊓ 𝓟 ((fun t : ℝ ↦ φ t x) ⁻¹' Uᶜ)).NeBot :=
    (Filter.frequently_mem_iff_neBot (l := atTop)).mp hfreq
  have hle : map (fun t : ℝ ↦ φ t x) (atTop ⊓ 𝓟 ((fun t : ℝ ↦ φ t x) ⁻¹' Uᶜ)) ≤ 𝓟 Uᶜ :=
    le_principal_iff.mpr (mem_inf_of_right (mem_principal_self _))
  obtain ⟨y, hyU, hyclus⟩ := hUopen.isClosed_compl.isCompact.exists_mapClusterPt hle
  have hyω : y ∈ φ.omegaLimitPt x := by
    rw [mem_omegaLimitPt_iff_mapClusterPt]
    exact hyclus.mono inf_le_left
  exact hyU (hAU (hx.2 hyω))

/-- On a compact regular space, the basin of attraction and $\omega$-limit basin of any closed set
coincide. -/
theorem basinOfAttraction_eq_omegaBasin_of_compact [CompactSpace X] [RegularSpace X]
    {φ : _root_.Flow ℝ X} {A : Set X} (hA : IsClosed A) :
    basinOfAttraction φ A = omegaBasinOfAttraction φ A :=
  Subset.antisymm (basinOfAttraction_subset_omegaBasin_of_compact hA)
    omegaBasinOfAttraction_subset_basin_of_compact

end OmegaBasin

/-! ### Topological attractors and repellers -/

section TopologicalAttractor

/-- A set `A` is a topological attractor for a flow `φ` if it is nonempty, compact, flow-invariant,
and admits an open neighborhood `U ⊇ A` uniformly attracted into every open neighborhood of
`A`. -/
def IsTopologicalAttractor (φ : _root_.Flow ℝ X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ IsInvariant φ A ∧
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
      ∀ V : Set X, IsOpen V → A ⊆ V → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x ∈ U, φ t x ∈ V

/-- Definitional equality for `PaperLib.Flow.IsTopologicalAttractor`. -/
lemma isTopologicalAttractor_def (φ : _root_.Flow ℝ X) (A : Set X) :
    IsTopologicalAttractor φ A =
      (A.Nonempty ∧ IsCompact A ∧ IsInvariant φ A ∧
        ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
          ∀ V : Set X, IsOpen V → A ⊆ V → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x ∈ U, φ t x ∈ V) := by
  rfl

/-- Characterization of `PaperLib.Flow.IsTopologicalAttractor`. -/
lemma isTopologicalAttractor_iff {φ : _root_.Flow ℝ X} {A : Set X} :
    IsTopologicalAttractor φ A ↔
      A.Nonempty ∧ IsCompact A ∧ IsInvariant φ A ∧
        ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
          ∀ V : Set X, IsOpen V → A ⊆ V → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x ∈ U, φ t x ∈ V :=
  Iff.rfl

/-- Every topological attractor is nonempty. -/
theorem IsTopologicalAttractor.nonempty {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsTopologicalAttractor φ A) : A.Nonempty := h.1

/-- Every topological attractor is compact. -/
theorem IsTopologicalAttractor.isCompact {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsTopologicalAttractor φ A) : IsCompact A := h.2.1

/-- Every topological attractor is flow-invariant. -/
theorem IsTopologicalAttractor.isInvariant {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsTopologicalAttractor φ A) : IsInvariant φ A := h.2.2.1

/-- Every topological attractor admits an open neighborhood contained in its basin of attraction. -/
theorem IsTopologicalAttractor.exists_open_subset_basin {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsTopologicalAttractor φ A) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ U ⊆ basinOfAttraction φ A := by
  rcases h with ⟨_, _, _, U, hUopen, hAU, hUnif⟩
  refine ⟨U, hUopen, hAU, fun x hx V hVopen hAV ↦ ?_⟩
  obtain ⟨T, hT⟩ := hUnif V hVopen hAV
  exact ⟨T, fun t ht ↦ hT t ht x hx⟩

/-- A set `A` is a topological repeller for a flow `φ` if it is a topological attractor for the
time-reversed flow `φ.reverse`. -/
def IsTopologicalRepeller (φ : _root_.Flow ℝ X) (A : Set X) : Prop :=
  IsTopologicalAttractor φ.reverse A

/-- Definitional equality for `PaperLib.Flow.IsTopologicalRepeller`. -/
lemma isTopologicalRepeller_def (φ : _root_.Flow ℝ X) (A : Set X) :
    IsTopologicalRepeller φ A = IsTopologicalAttractor φ.reverse A := by rfl

/-- Characterization of `PaperLib.Flow.IsTopologicalRepeller`. -/
@[simp]
lemma isTopologicalRepeller_iff {φ : _root_.Flow ℝ X} {A : Set X} :
    IsTopologicalRepeller φ A ↔ IsTopologicalAttractor φ.reverse A := Iff.rfl

/-- Time-reversal duality between topological repellers and topological attractors. -/
theorem isTopologicalRepeller_reverse_iff {φ : _root_.Flow ℝ X} {A : Set X} :
    IsTopologicalRepeller φ.reverse A ↔ IsTopologicalAttractor φ A := by
  rw [isTopologicalRepeller_iff, _root_.Flow.reverse_reverse]

end TopologicalAttractor

/-! ### Milnor attracting sets, Milnor attractors, open-basin Milnor attractors, and repellers -/

section MilnorAttractor

/-- A set `A` is a Milnor attracting set (without minimality) for a flow `φ` with respect to a
measure `μ` if `A` is nonempty, closed, flow-invariant, and its basin of attraction has strictly
positive `μ`-measure. -/
def IsMilnorAttractingSet (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧ 0 < μ (basinOfAttraction φ A)

/-- Definitional equality for `PaperLib.Flow.IsMilnorAttractingSet`. -/
lemma isMilnorAttractingSet_def (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) :
    IsMilnorAttractingSet φ μ A =
      (A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧ 0 < μ (basinOfAttraction φ A)) := by rfl

/-- Characterization of `PaperLib.Flow.IsMilnorAttractingSet`. -/
lemma isMilnorAttractingSet_iff {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} :
    IsMilnorAttractingSet φ μ A ↔
      A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧ 0 < μ (basinOfAttraction φ A) := Iff.rfl

/-- Every Milnor attracting set is nonempty. -/
theorem IsMilnorAttractingSet.nonempty {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractingSet φ μ A) :
    A.Nonempty := h.1

/-- Every Milnor attracting set is closed. -/
theorem IsMilnorAttractingSet.isClosed {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractingSet φ μ A) :
    IsClosed A := h.2.1

/-- Every Milnor attracting set is flow-invariant. -/
theorem IsMilnorAttractingSet.isInvariant {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractingSet φ μ A) :
    IsInvariant φ A := h.2.2.1

/-- The basin of attraction of a Milnor attracting set has strictly positive measure. -/
theorem IsMilnorAttractingSet.measure_basin_pos {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractingSet φ μ A) :
    0 < μ (basinOfAttraction φ A) := h.2.2.2

/-- A set `A` is a Milnor repelling set for `φ` if it is a Milnor attracting set for `φ.reverse`. -/
def IsMilnorRepellingSet (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) : Prop :=
  IsMilnorAttractingSet φ.reverse μ A

/-- Definitional equality for `PaperLib.Flow.IsMilnorRepellingSet`. -/
lemma isMilnorRepellingSet_def (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) :
    IsMilnorRepellingSet φ μ A = IsMilnorAttractingSet φ.reverse μ A := by rfl

/-- Characterization of `PaperLib.Flow.IsMilnorRepellingSet`. -/
@[simp]
lemma isMilnorRepellingSet_iff {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} :
    IsMilnorRepellingSet φ μ A ↔ IsMilnorAttractingSet φ.reverse μ A := Iff.rfl

/-- Time-reversal duality between Milnor repelling sets and Milnor attracting sets. -/
theorem isMilnorRepellingSet_reverse_iff {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} :
    IsMilnorRepellingSet φ.reverse μ A ↔ IsMilnorAttractingSet φ μ A := by
  rw [isMilnorRepellingSet_iff, _root_.Flow.reverse_reverse]

/-- On a Hausdorff space, every topological attractor is a Milnor attracting set with respect to
any open-positive measure `μ`. -/
theorem IsTopologicalAttractor.isMilnorAttractingSet [T2Space X] {φ : _root_.Flow ℝ X} {A : Set X}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    (h : IsTopologicalAttractor φ A) : IsMilnorAttractingSet φ μ A := by
  obtain ⟨U, hUopen, hAU, hUsub⟩ := h.exists_open_subset_basin
  exact ⟨h.nonempty, h.isCompact.isClosed, h.isInvariant,
    lt_of_lt_of_le (hUopen.measure_pos μ (h.nonempty.mono hAU)) (measure_mono hUsub)⟩

/-- On a Hausdorff space, every topological repeller is a Milnor repelling set with respect to any
open-positive measure `μ`. -/
theorem IsTopologicalRepeller.isMilnorRepellingSet [T2Space X] {φ : _root_.Flow ℝ X} {A : Set X}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    (h : IsTopologicalRepeller φ A) : IsMilnorRepellingSet φ μ A :=
  IsTopologicalAttractor.isMilnorAttractingSet h

/-- A set `A` is a Milnor attractor (Milnor, 1985) for a flow `φ` with respect to a measure `μ` if
`A` is nonempty, closed, flow-invariant, its basin of attraction has strictly positive `μ`-measure,
and no strictly smaller closed subset `A' ⊂ A` captures the basin of `A` up to a `μ`-null set. -/
def IsMilnorAttractor (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧ 0 < μ (basinOfAttraction φ A) ∧
    ∀ A' : Set X, IsClosed A' → A' ⊂ A →
      0 < μ (basinOfAttraction φ A \ basinOfAttraction φ A')

/-- Definitional equality for `PaperLib.Flow.IsMilnorAttractor`. -/
lemma isMilnorAttractor_def (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) :
    IsMilnorAttractor φ μ A =
      (A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧ 0 < μ (basinOfAttraction φ A) ∧
        ∀ A' : Set X, IsClosed A' → A' ⊂ A →
          0 < μ (basinOfAttraction φ A \ basinOfAttraction φ A')) := by rfl

/-- Characterization of `PaperLib.Flow.IsMilnorAttractor`. -/
lemma isMilnorAttractor_iff {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} :
    IsMilnorAttractor φ μ A ↔
      A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧ 0 < μ (basinOfAttraction φ A) ∧
        ∀ A' : Set X, IsClosed A' → A' ⊂ A →
          0 < μ (basinOfAttraction φ A \ basinOfAttraction φ A') := Iff.rfl

/-- Every Milnor attractor is nonempty. -/
theorem IsMilnorAttractor.nonempty {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractor φ μ A) : A.Nonempty := h.1

/-- Every Milnor attractor is closed. -/
theorem IsMilnorAttractor.isClosed {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractor φ μ A) : IsClosed A := h.2.1

/-- Every Milnor attractor is flow-invariant. -/
theorem IsMilnorAttractor.isInvariant {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractor φ μ A) :
    IsInvariant φ A := h.2.2.1

/-- The basin of attraction of a Milnor attractor has strictly positive measure. -/
theorem IsMilnorAttractor.measure_basin_pos {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractor φ μ A) :
    0 < μ (basinOfAttraction φ A) := h.2.2.2.1

/-- Milnor minimality: for every strictly smaller closed subset `A' ⊂ A`, the difference of basins
`basinOfAttraction φ A \ basinOfAttraction φ A'` has strictly positive measure. -/
theorem IsMilnorAttractor.minimal {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A A' : Set X} (h : IsMilnorAttractor φ μ A)
    (hA'cl : IsClosed A') (hss : A' ⊂ A) :
    0 < μ (basinOfAttraction φ A \ basinOfAttraction φ A') :=
  h.2.2.2.2 A' hA'cl hss

/-- Every Milnor attractor is a Milnor attracting set. -/
theorem IsMilnorAttractor.isMilnorAttractingSet {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} (h : IsMilnorAttractor φ μ A) :
    IsMilnorAttractingSet φ μ A :=
  ⟨h.nonempty, h.isClosed, h.isInvariant, h.measure_basin_pos⟩

/-- For a singleton `{a}`, Milnor minimality holds automatically, so `IsMilnorAttractor` is
equivalent to `IsMilnorAttractingSet`. -/
theorem isMilnorAttractor_singleton_iff_isMilnorAttractingSet {φ : _root_.Flow ℝ X}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} {a : X} :
    IsMilnorAttractor φ μ ({a} : Set X) ↔ IsMilnorAttractingSet φ μ ({a} : Set X) := by
  refine ⟨IsMilnorAttractor.isMilnorAttractingSet, fun ⟨hne, hcl, hinv, hpos⟩ ↦ ?_⟩
  refine ⟨hne, hcl, hinv, hpos, fun A' _ hss ↦ ?_⟩
  have hA'empty : A' = ∅ := (subset_singleton_iff_eq.mp hss.subset).resolve_right hss.ne
  rw [hA'empty, basinOfAttraction_empty, sdiff_empty]
  exact hpos

/-- On a Hausdorff space with an open-positive measure, every singleton topological attractor is a
Milnor attractor. -/
theorem IsTopologicalAttractor.isMilnorAttractor_singleton [T2Space X] {φ : _root_.Flow ℝ X} {a : X}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    (h : IsTopologicalAttractor φ ({a} : Set X)) : IsMilnorAttractor φ μ ({a} : Set X) :=
  isMilnorAttractor_singleton_iff_isMilnorAttractingSet.mpr h.isMilnorAttractingSet

/-- A set `A` is a Milnor repeller for a flow `φ` with respect to a measure `μ` if it is a Milnor
attractor for the time-reversed flow `φ.reverse`. -/
def IsMilnorRepeller (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) : Prop :=
  IsMilnorAttractor φ.reverse μ A

/-- Definitional equality for `PaperLib.Flow.IsMilnorRepeller`. -/
lemma isMilnorRepeller_def (φ : _root_.Flow ℝ X) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (A : Set X) :
    IsMilnorRepeller φ μ A = IsMilnorAttractor φ.reverse μ A := by rfl

/-- Characterization of `PaperLib.Flow.IsMilnorRepeller`. -/
@[simp]
lemma isMilnorRepeller_iff {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} :
    IsMilnorRepeller φ μ A ↔ IsMilnorAttractor φ.reverse μ A := Iff.rfl

/-- Time-reversal duality between Milnor repellers and Milnor attractors. -/
theorem isMilnorRepeller_reverse_iff {φ : _root_.Flow ℝ X} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A : Set X} :
    IsMilnorRepeller φ.reverse μ A ↔ IsMilnorAttractor φ μ A := by
  rw [isMilnorRepeller_iff, _root_.Flow.reverse_reverse]

/-- A set `A` is an open-basin Milnor attractor for a flow `φ` if it is nonempty, closed,
flow-invariant, its basin contains a nonempty open set `O`, and for every strictly smaller closed
subset `A' ⊂ A` the basin difference `basinOfAttraction φ A \ basinOfAttraction φ A'` has nonempty
interior. -/
def IsOpenBasinMilnorAttractor (φ : _root_.Flow ℝ X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧
    (∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ O ⊆ basinOfAttraction φ A) ∧
    ∀ A' : Set X, IsClosed A' → A' ⊂ A →
      (interior (basinOfAttraction φ A \ basinOfAttraction φ A')).Nonempty

/-- Definitional equality for `PaperLib.Flow.IsOpenBasinMilnorAttractor`. -/
lemma isOpenBasinMilnorAttractor_def (φ : _root_.Flow ℝ X) (A : Set X) :
    IsOpenBasinMilnorAttractor φ A =
      (A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧
        (∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ O ⊆ basinOfAttraction φ A) ∧
        ∀ A' : Set X, IsClosed A' → A' ⊂ A →
          (interior (basinOfAttraction φ A \ basinOfAttraction φ A')).Nonempty) := by
  rfl

/-- Characterization of `PaperLib.Flow.IsOpenBasinMilnorAttractor`. -/
lemma isOpenBasinMilnorAttractor_iff {φ : _root_.Flow ℝ X} {A : Set X} :
    IsOpenBasinMilnorAttractor φ A ↔
      A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧
        (∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ O ⊆ basinOfAttraction φ A) ∧
        ∀ A' : Set X, IsClosed A' → A' ⊂ A →
          (interior (basinOfAttraction φ A \ basinOfAttraction φ A')).Nonempty := Iff.rfl

/-- Every open-basin Milnor attractor is nonempty. -/
theorem IsOpenBasinMilnorAttractor.nonempty {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsOpenBasinMilnorAttractor φ A) : A.Nonempty := h.1

/-- Every open-basin Milnor attractor is closed. -/
theorem IsOpenBasinMilnorAttractor.isClosed {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsOpenBasinMilnorAttractor φ A) : IsClosed A := h.2.1

/-- Every open-basin Milnor attractor is flow-invariant. -/
theorem IsOpenBasinMilnorAttractor.isInvariant {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsOpenBasinMilnorAttractor φ A) : IsInvariant φ A := h.2.2.1

/-- The basin of an open-basin Milnor attractor contains a nonempty open set. -/
theorem IsOpenBasinMilnorAttractor.exists_open_subset_basin {φ : _root_.Flow ℝ X} {A : Set X}
    (h : IsOpenBasinMilnorAttractor φ A) :
    ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ O ⊆ basinOfAttraction φ A := h.2.2.2.1

/-- Open-basin minimality: for every strictly smaller closed subset `A' ⊂ A`, the difference of
basins `basinOfAttraction φ A \ basinOfAttraction φ A'` has nonempty interior. -/
theorem IsOpenBasinMilnorAttractor.minimal {φ : _root_.Flow ℝ X} {A A' : Set X}
    (h : IsOpenBasinMilnorAttractor φ A) (hA'cl : IsClosed A') (hss : A' ⊂ A) :
    (interior (basinOfAttraction φ A \ basinOfAttraction φ A')).Nonempty :=
  h.2.2.2.2 A' hA'cl hss

/-- Every open-basin Milnor attractor is a Milnor attractor with respect to any measure assigning
strictly positive mass to nonempty open sets. -/
theorem IsOpenBasinMilnorAttractor.isMilnorAttractor {φ : _root_.Flow ℝ X} {A : Set X}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    (h : IsOpenBasinMilnorAttractor φ A) : IsMilnorAttractor φ μ A := by
  rcases h with ⟨hne, hcl, hinv, ⟨O, hOopen, hOne, hOsub⟩, hmin⟩
  refine ⟨hne, hcl, hinv,
    lt_of_lt_of_le (hOopen.measure_pos μ hOne) (measure_mono hOsub),
    fun A' hA'cl hss ↦ ?_⟩
  exact lt_of_lt_of_le (isOpen_interior.measure_pos μ (hmin A' hA'cl hss))
    (measure_mono interior_subset)

/-- A set `A` is an open-basin Milnor repeller for a flow `φ` if it is an open-basin Milnor
attractor for the time-reversed flow `φ.reverse`. -/
def IsOpenBasinMilnorRepeller (φ : _root_.Flow ℝ X) (A : Set X) : Prop :=
  IsOpenBasinMilnorAttractor φ.reverse A

/-- Definitional equality for `PaperLib.Flow.IsOpenBasinMilnorRepeller`. -/
lemma isOpenBasinMilnorRepeller_def (φ : _root_.Flow ℝ X) (A : Set X) :
    IsOpenBasinMilnorRepeller φ A = IsOpenBasinMilnorAttractor φ.reverse A := by rfl

/-- Characterization of `PaperLib.Flow.IsOpenBasinMilnorRepeller`. -/
@[simp]
lemma isOpenBasinMilnorRepeller_iff {φ : _root_.Flow ℝ X} {A : Set X} :
    IsOpenBasinMilnorRepeller φ A ↔ IsOpenBasinMilnorAttractor φ.reverse A := Iff.rfl

/-- Time-reversal duality between open-basin Milnor repellers and open-basin Milnor attractors. -/
theorem isOpenBasinMilnorRepeller_reverse_iff {φ : _root_.Flow ℝ X} {A : Set X} :
    IsOpenBasinMilnorRepeller φ.reverse A ↔ IsOpenBasinMilnorAttractor φ A := by
  rw [isOpenBasinMilnorRepeller_iff, _root_.Flow.reverse_reverse]

/-- Every open-basin Milnor repeller is a Milnor repeller with respect to any open-positive
measure `μ`. -/
theorem IsOpenBasinMilnorRepeller.isMilnorRepeller {φ : _root_.Flow ℝ X} {A : Set X}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    (h : IsOpenBasinMilnorRepeller φ A) : IsMilnorRepeller φ μ A :=
  IsOpenBasinMilnorAttractor.isMilnorAttractor h

/-- On a Hausdorff space with an open-positive measure, every singleton topological repeller is a
Milnor repeller. -/
theorem IsTopologicalRepeller.isMilnorRepeller_singleton [T2Space X] {φ : _root_.Flow ℝ X} {a : X}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    (h : IsTopologicalRepeller φ ({a} : Set X)) : IsMilnorRepeller φ μ ({a} : Set X) :=
  IsTopologicalAttractor.isMilnorAttractor_singleton h

end MilnorAttractor

/-! ### Positive and negative witnesses on $\mathbb{R}$ with Lebesgue measure -/

section Witnesses

private lemma isInvariant_expScalingFlow_singleton_zero :
    IsInvariant expScalingFlow ({(0 : ℝ)} : Set ℝ) :=
  isStationaryPt_expScalingFlow_zero.isInvariant_singleton

private lemma isInvariant_expScalingFlow_reverse_singleton_zero :
    IsInvariant expScalingFlow.reverse ({(0 : ℝ)} : Set ℝ) :=
  ((isStationaryPt_reverse_iff expScalingFlow (0 : ℝ)).mpr
    isStationaryPt_expScalingFlow_zero).isInvariant_singleton

/-- For the contracting exponential flow $(t, x) \mapsto e^{-t} x$, the basin of attraction of
$\{0\}$ is all of $\mathbb{R}$. -/
theorem basinOfAttraction_expScalingFlow_reverse_singleton_zero :
    basinOfAttraction expScalingFlow.reverse ({(0 : ℝ)} : Set ℝ) = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  refine stableSet_subset_basinOfAttraction (mem_singleton (0 : ℝ)) ?_
  rw [mem_stableSet]
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * x) atTop (𝓝 (0 * x)) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const x
  simpa only [reverse_apply, expScalingFlow_apply, zero_mul] using hlim

/-- Under the contracting exponential flow $(t, x) \mapsto e^{-t} x$, $\{0\}$ is a topological
attractor with uniformly attracted open neighborhood $(-1, 1)$. -/
theorem isTopologicalAttractor_expScalingFlow_reverse_singleton_zero :
    IsTopologicalAttractor expScalingFlow.reverse ({(0 : ℝ)} : Set ℝ) := by
  refine ⟨singleton_nonempty 0, isCompact_singleton,
    isInvariant_expScalingFlow_reverse_singleton_zero,
    Ioo (-1 : ℝ) 1, isOpen_Ioo, ?_, ?_⟩
  · intro x hx
    simp only [mem_singleton_iff] at hx
    subst hx
    norm_num
  · intro V hVopen h0V
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen 0 (h0V rfl)
    refine ⟨max 0 (-Real.log (ε / 2)), fun t ht x hx ↦ hball ?_⟩
    have htlog : -Real.log (ε / 2) ≤ t := le_trans (le_max_right _ _) ht
    have hxabs : |x| < 1 := abs_lt.mpr hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, reverse_apply, expScalingFlow_apply,
      abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hexp : Real.exp (-t) ≤ ε / 2 := by
      calc
        Real.exp (-t) ≤ Real.exp (Real.log (ε / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = ε / 2 := Real.exp_log (half_pos hε)
    calc
      Real.exp (-t) * |x| ≤ Real.exp (-t) * 1 :=
        mul_le_mul_of_nonneg_left hxabs.le (Real.exp_pos _).le
      _ = Real.exp (-t) := mul_one _
      _ ≤ ε / 2 := hexp
      _ < ε := half_lt_self hε

/-- Under the contracting exponential flow $(t, x) \mapsto e^{-t} x$, $\{0\}$ is an open-basin
Milnor attractor witnessed by $O = (0, \infty)$. -/
theorem isOpenBasinMilnorAttractor_expScalingFlow_reverse_singleton_zero :
    IsOpenBasinMilnorAttractor expScalingFlow.reverse ({(0 : ℝ)} : Set ℝ) := by
  refine ⟨singleton_nonempty 0, isClosed_singleton,
    isInvariant_expScalingFlow_reverse_singleton_zero,
    ⟨Ioi (0 : ℝ), isOpen_Ioi, ⟨1, zero_lt_one⟩, ?_⟩, ?_⟩
  · rw [basinOfAttraction_expScalingFlow_reverse_singleton_zero]
    exact subset_univ _
  · intro A' _ hss
    have hA'empty : A' = ∅ := (subset_singleton_iff_eq.mp hss.subset).resolve_right hss.ne
    rw [hA'empty, basinOfAttraction_empty, sdiff_empty,
      basinOfAttraction_expScalingFlow_reverse_singleton_zero, interior_univ]
    exact ⟨0, trivial⟩

/-- Under the contracting exponential flow $(t, x) \mapsto e^{-t} x$, $\{0\}$ is a Milnor
attractor with respect to Lebesgue measure `MeasureTheory.volume`. -/
theorem isMilnorAttractor_expScalingFlow_reverse_singleton_zero :
    IsMilnorAttractor expScalingFlow.reverse volume ({(0 : ℝ)} : Set ℝ) :=
  isOpenBasinMilnorAttractor_expScalingFlow_reverse_singleton_zero.isMilnorAttractor

/-- For the expanding exponential flow $(t, x) \mapsto e^t x$, the basin of attraction of $\{0\}$
is $\{0\}$ itself. -/
theorem basinOfAttraction_expScalingFlow_singleton_zero :
    basinOfAttraction expScalingFlow ({(0 : ℝ)} : Set ℝ) = ({(0 : ℝ)} : Set ℝ) := by
  refine Subset.antisymm ?_
    (subset_basinOfAttraction_of_isInvariant isInvariant_expScalingFlow_singleton_zero)
  intro x hx
  simp only [mem_singleton_iff]
  by_contra hne
  have hpos : 0 < |x| := abs_pos.mpr hne
  have h0U : ({(0 : ℝ)} : Set ℝ) ⊆ Ioo (-|x|) |x| := by
    intro y hy
    simp only [mem_singleton_iff] at hy
    subst hy
    exact ⟨neg_lt_zero.mpr hpos, hpos⟩
  obtain ⟨T, hT⟩ := hx (Ioo (-|x|) |x|) isOpen_Ioo h0U
  have hmem := hT (max T 0) (le_max_left T 0)
  simp only [expScalingFlow_apply, mem_Ioo] at hmem
  have hexp : 1 ≤ Real.exp (max T 0) := Real.one_le_exp (le_max_right T 0)
  have habs_lt : |Real.exp (max T 0) * x| < |x| := abs_lt.mpr hmem
  have habs_ge : |x| ≤ |Real.exp (max T 0) * x| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |x| = 1 * |x| := (one_mul _).symm
      _ ≤ Real.exp (max T 0) * |x| := mul_le_mul_of_nonneg_right hexp (abs_nonneg x)
  linarith

/-- Under the expanding exponential flow $(t, x) \mapsto e^t x$, $\{0\}$ is not a Milnor attractor
with respect to Lebesgue measure `MeasureTheory.volume`. -/
theorem not_isMilnorAttractor_expScalingFlow_singleton_zero :
    ¬ IsMilnorAttractor expScalingFlow volume ({(0 : ℝ)} : Set ℝ) := by
  intro h
  have hpos : 0 < volume (basinOfAttraction expScalingFlow ({(0 : ℝ)} : Set ℝ)) :=
    h.measure_basin_pos
  rw [basinOfAttraction_expScalingFlow_singleton_zero, Real.volume_singleton] at hpos
  exact lt_irrefl 0 hpos

/-- Negative witness for Milnor minimality: for the expanding flow `Flow.expScalingFlow` on
$\mathbb{R}$, `Set.univ` is not a Milnor attractor with respect to Lebesgue measure because the
proper closed subset `(-1, 1)ᶜ` attracts every nonzero point. -/
theorem not_isMilnorAttractor_univ_expScalingFlow :
    ¬ IsMilnorAttractor expScalingFlow volume (Set.univ : Set ℝ) := by
  intro h
  let A' : Set ℝ := (Ioo (-1 : ℝ) 1)ᶜ
  have hA'cl : IsClosed A' := isOpen_Ioo.isClosed_compl
  have hss : A' ⊂ Set.univ := by
    refine ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦ ?_⟩
    have h0 : (0 : ℝ) ∈ A' := by rw [heq]; trivial
    exact h0 (by norm_num)
  have hdiff_sub :
      basinOfAttraction expScalingFlow Set.univ \ basinOfAttraction expScalingFlow A' ⊆
        ({(0 : ℝ)} : Set ℝ) := by
    intro x hx
    simp only [mem_singleton_iff]
    by_contra hne
    apply hx.2
    intro U _ hA'U
    have hxpos : 0 < |x| := abs_pos.mpr hne
    refine ⟨max 0 (Real.log (2 / |x|)), fun t ht ↦ hA'U ?_⟩
    have htlog : Real.log (2 / |x|) ≤ t := le_trans (le_max_right _ _) ht
    have h2 : 2 ≤ |Real.exp t * x| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos t)]
      calc
        (2 : ℝ) = (2 / |x|) * |x| := (div_mul_cancel₀ 2 hxpos.ne').symm
        _ = Real.exp (Real.log (2 / |x|)) * |x| := by
          rw [Real.exp_log (div_pos (by norm_num) hxpos)]
        _ ≤ Real.exp t * |x| :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htlog) hxpos.le
    intro hmem
    have hlt : |Real.exp t * x| < 1 := abs_lt.mpr hmem
    linarith
  have hpos := h.minimal hA'cl hss
  have hle : volume
      (basinOfAttraction expScalingFlow Set.univ \ basinOfAttraction expScalingFlow A') ≤ 0 := by
    calc
      volume (basinOfAttraction expScalingFlow Set.univ \ basinOfAttraction expScalingFlow A')
          ≤ volume ({(0 : ℝ)} : Set ℝ) := measure_mono hdiff_sub
      _ = 0 := Real.volume_singleton
  exact not_lt_of_ge hle hpos

/-- Negative witness for Milnor minimality: for the contracting flow `Flow.expScalingFlow.reverse`
on $\mathbb{R}$, `[0, ∞)` is not a Milnor attractor because `{0} ⊂ [0, ∞)` already attracts all of
$\mathbb{R}$. -/
theorem not_isMilnorAttractor_Ici_expScalingFlow_reverse :
    ¬ IsMilnorAttractor expScalingFlow.reverse volume (Set.Ici (0 : ℝ)) := by
  intro h
  have hss : ({(0 : ℝ)} : Set ℝ) ⊂ Set.Ici (0 : ℝ) := by
    refine ssubset_iff_subset_ne.mpr ⟨by simp, fun heq ↦ ?_⟩
    have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := by rw [heq]; norm_num
    norm_num at h1
  have hpos := h.minimal isClosed_singleton hss
  rw [basinOfAttraction_expScalingFlow_reverse_singleton_zero, sdiff_univ, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Under the expanding exponential flow $(t, x) \mapsto e^t x$, $\{0\}$ is an open-basin Milnor
repeller. -/
theorem isOpenBasinMilnorRepeller_expScalingFlow_singleton_zero :
    IsOpenBasinMilnorRepeller expScalingFlow ({(0 : ℝ)} : Set ℝ) :=
  isOpenBasinMilnorAttractor_expScalingFlow_reverse_singleton_zero

/-- Under the expanding exponential flow $(t, x) \mapsto e^t x$, $\{0\}$ is a Milnor repeller with
respect to Lebesgue measure `MeasureTheory.volume`. -/
theorem isMilnorRepeller_expScalingFlow_singleton_zero :
    IsMilnorRepeller expScalingFlow volume ({(0 : ℝ)} : Set ℝ) :=
  isOpenBasinMilnorRepeller_expScalingFlow_singleton_zero.isMilnorRepeller

/-- Under the expanding exponential flow $(t, x) \mapsto e^t x$, $\{0\}$ is a topological
repeller. -/
theorem isTopologicalRepeller_expScalingFlow_singleton_zero :
    IsTopologicalRepeller expScalingFlow ({(0 : ℝ)} : Set ℝ) :=
  isTopologicalAttractor_expScalingFlow_reverse_singleton_zero

end Witnesses

end PaperLib.Flow
