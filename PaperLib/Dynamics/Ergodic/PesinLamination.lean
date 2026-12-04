module

public import PaperLib.Dynamics.Ergodic.ErgodicBasin

import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Topology.Connected.Clopen

/-!
# Pesin Laminations, `su`-Rectangles, Transversal Holonomy, and Pesin Ergodicity

This module builds on `PaperLib.Dynamics.Ergodic.ErgodicBasin` under standard Lean axioms to
formalize Pesin laminations, `su`-rectangles, local stable holonomy absolute continuity, the Luzin N
property on unstable arcs, topological exit of connected global stable manifolds, and the Pesin
ergodicity theorem on general compact metric probability spaces `(M, μ)`:

1. **Holonomy absolute continuity, Luzin N property, and `su`-rectangles**:
   `PaperLib.MeasureTheory.IsAbsContStableHolonomy` (derived from measurable holonomy projections in
   `isAbsContStableHolonomy_of_holonomyProj`), `PaperLib.MeasureTheory.HasLuzinNOn` (derived from
   measurable embeddings in `hasLuzinNOn_of_measurableEmbedding_ac`), return-time positive leaf
   measure `pos_leafMeasure_return_of_holonomy_of_luzinN`, `PaperLib.MeasureTheory.SURectangle`,
   and pure topological exit `exists_mem_unstable_of_isPreconnected_globalStable`.
2. **Pesin laminations and Pesin ergodicity**: `PaperLib.MeasureTheory.ergodicPesinBlock`,
   `PaperLib.MeasureTheory.IsPesinLamination`, `PaperLib.MeasureTheory.IsRegularSURectangle`,
   `PaperLib.MeasureTheory.HasStableExitAcrossUnstable` (with topological derivation
   `hasStableExitAcrossUnstable_of_isPreconnected`),
   `PaperLib.MeasureTheory.HasReturnTransversalHolonomy`, countable positive-measure ergodic block
   coverings (`exists_countable_pos_ergodicPesinBlocks_cover`, `ae_mem_pos_ergodicPesinBlock`),
   arbitrarily small regular `su`-rectangles (`ae_mem_small_regularSURectangle`), single-basin
   interior saturation (`ae_mem_ergodicBasin_of_regularSURectangle`), and the Pesin ergodicity
   theorem `PaperLib.MeasureTheory.ergodic_of_pesinLamination`.

## Main definitions

- `PaperLib.MeasureTheory.IsAbsContStableHolonomy`: absolute continuity of local stable holonomy
  from a source set onto a transversal equipped with a leaf measure.
- `PaperLib.MeasureTheory.HasLuzinNOn`: the Luzin N property of a map on a subset between two
  measures.
- `PaperLib.MeasureTheory.SURectangle`, `PaperLib.MeasureTheory.SURectangle.box`: `su`-rectangles
  carrying unstable/stable boundary pieces, unstable conditional leaf measures, and interior.
- `PaperLib.MeasureTheory.ergodicPesinBlock`: ergodic Pesin block `block k ∩ ergodicBasin f μ₀`.
- `PaperLib.MeasureTheory.IsPesinLamination`: Pesin lamination structure for `(f, μ)`.
- `PaperLib.MeasureTheory.IsRegularSURectangle`: `μ₀`-regular admissible `su`-rectangle.
- `PaperLib.MeasureTheory.HasStableExitAcrossUnstable`: unstable boundary exit of large global
  stable leaves.
- `PaperLib.MeasureTheory.HasReturnTransversalHolonomy`: Luzin N and holonomy absolute continuity
  at return intersections.

## Main results

- `PaperLib.MeasureTheory.isAbsContStableHolonomy_of_holonomyProj`,
  `PaperLib.MeasureTheory.hasLuzinNOn_of_measurableEmbedding_ac`,
  `PaperLib.MeasureTheory.pos_leafMeasure_return_of_holonomy_of_luzinN`,
  `PaperLib.MeasureTheory.exists_mem_unstable_of_isPreconnected_globalStable`.
- `PaperLib.MeasureTheory.hasStableExitAcrossUnstable_of_isPreconnected`,
  `PaperLib.MeasureTheory.exists_countable_pos_ergodicPesinBlocks_cover`,
  `PaperLib.MeasureTheory.ae_mem_pos_ergodicPesinBlock`,
  `PaperLib.MeasureTheory.ae_mem_small_regularSURectangle`,
  `PaperLib.MeasureTheory.ae_mem_ergodicBasin_of_regularSURectangle`,
  `PaperLib.MeasureTheory.ergodic_of_pesinLamination`.

## References

- Ya. B. Pesin (1977), *Characteristic Lyapunov exponents and smooth ergodic theory*,
  *Russian Mathematical Surveys* **32**(4), 55–114 (DOI: `10.1070/rm1977v032n04abeh001639`).
- A. Katok (1980), *Lyapunov exponents, entropy and periodic orbits for diffeomorphisms*,
  *Publications Mathématiques de l'IHÉS* **51**, 137–173 (DOI: `10.1007/bf02684777`).
- A. Katok and B. Hasselblatt (1995), *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (DOI: `10.1017/cbo9780511809187`).
- L. Barreira and Ya. B. Pesin (2007), *Nonuniform Hyperbolicity*, Encyclopedia of Mathematics and
  its Applications **115**, Cambridge University Press (DOI: `10.1017/cbo9781107326026`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib

namespace MeasureTheory

/-! ### 1. Holonomy absolute continuity, Luzin N property, and `su`-rectangles -/

section HolonomyAndRectangles

/-- Absolute continuity of local stable holonomy from a set `S` onto a transversal `U` equipped
with leaf measure `ν`: every `μ`-positive subset `T ⊆ S` saturates along `Wsloc` to a `ν`-positive
subset of `U`. -/
@[expose]
def IsAbsContStableHolonomy {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (Wsloc : M → Set M) (S U : Set M) (ν : Measure M) : Prop :=
  ∀ T ⊆ S, 0 < μ T → 0 < ν (U ∩ ⋃ y ∈ T, Wsloc y)

/-- Characterization of `PaperLib.MeasureTheory.IsAbsContStableHolonomy`. -/
lemma isAbsContStableHolonomy_iff {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {Wsloc : M → Set M} {S U : Set M} {ν : Measure M} :
    IsAbsContStableHolonomy μ Wsloc S U ν ↔
      ∀ T ⊆ S, 0 < μ T → 0 < ν (U ∩ ⋃ y ∈ T, Wsloc y) := Iff.rfl

/-- `IsAbsContStableHolonomy` is antitone in the source set `S`. -/
theorem IsAbsContStableHolonomy.mono_left {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {Wsloc : M → Set M} {S S' U : Set M} {ν : Measure M}
    (h : IsAbsContStableHolonomy μ Wsloc S U ν) (hS : S' ⊆ S) :
    IsAbsContStableHolonomy μ Wsloc S' U ν :=
  fun T hT hpos ↦ h T (hT.trans hS) hpos

/-- `IsAbsContStableHolonomy` is monotone in the transversal `U`. -/
theorem IsAbsContStableHolonomy.mono_right {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {Wsloc : M → Set M} {S U U' : Set M} {ν : Measure M}
    (h : IsAbsContStableHolonomy μ Wsloc S U ν) (hU : U ⊆ U') :
    IsAbsContStableHolonomy μ Wsloc S U' ν :=
  fun T hT hpos ↦ (h T hT hpos).trans_le (measure_mono (inter_subset_inter_left _ hU))

/-- **Holonomy projection criterion.** If `π : M → M` is measurable, sends every `y ∈ S` into
`U ∩ Wsloc y`, and satisfies `(μ.restrict S).map π ≪ ν`, then
`IsAbsContStableHolonomy μ Wsloc S U ν` holds (even for non-measurable subsets `T ⊆ S`). -/
theorem isAbsContStableHolonomy_of_holonomyProj {M : Type*} [MeasurableSpace M] {μ ν : Measure M}
    {Wsloc : M → Set M} {S U : Set M} {π : M → M}
    (hπ : Measurable π) (hmem : ∀ y ∈ S, π y ∈ U ∩ Wsloc y)
    (hac : (μ.restrict S).map π ≪ ν) :
    IsAbsContStableHolonomy μ Wsloc S U ν := by
  intro T hTS hTpos
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  let A : Set M := toMeasurable ν (U ∩ ⋃ y ∈ T, Wsloc y)
  have hA_meas : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA_null : ν A = 0 := by rw [measure_toMeasurable, h0]
  have hmap_null : ((μ.restrict S).map π) A = 0 := hac hA_null
  rw [Measure.map_apply hπ hA_meas, Measure.restrict_apply (hπ hA_meas)] at hmap_null
  have hsub : T ⊆ π ⁻¹' A ∩ S := fun y hyT ↦
    ⟨subset_toMeasurable _ _
      ⟨(hmem y (hTS hyT)).1, mem_iUnion₂.mpr ⟨y, hyT, (hmem y (hTS hyT)).2⟩⟩, hTS hyT⟩
  exact hTpos.ne' (measure_mono_null hsub hmap_null)

/-- The Luzin N property of `g : M → M` on `U` with respect to `(ν₁, ν₂)`: `g` sends every
`ν₁`-null subset of `U` to a `ν₂`-null set. -/
@[expose]
def HasLuzinNOn {M : Type*} [MeasurableSpace M] (g : M → M) (U : Set M)
    (ν₁ ν₂ : Measure M) : Prop :=
  ∀ N ⊆ U, ν₁ N = 0 → ν₂ (g '' N) = 0

/-- Characterization of `PaperLib.MeasureTheory.HasLuzinNOn`. -/
lemma hasLuzinNOn_iff {M : Type*} [MeasurableSpace M] {g : M → M} {U : Set M}
    {ν₁ ν₂ : Measure M} :
    HasLuzinNOn g U ν₁ ν₂ ↔ ∀ N ⊆ U, ν₁ N = 0 → ν₂ (g '' N) = 0 := Iff.rfl

/-- Any measurable embedding `g` with `ν₂ ≪ ν₁.map g` satisfies `HasLuzinNOn g U ν₁ ν₂`. -/
theorem hasLuzinNOn_of_measurableEmbedding_ac {M : Type*} [MeasurableSpace M] {g : M → M}
    (U : Set M) {ν₁ ν₂ : Measure M} (hg : MeasurableEmbedding g) (hac : ν₂ ≪ ν₁.map g) :
    HasLuzinNOn g U ν₁ ν₂ := by
  intro N _ hN0
  let A : Set M := toMeasurable ν₁ N
  have hA_meas : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA_null : ν₁ A = 0 := by rw [measure_toMeasurable, hN0]
  have hmap_null : (ν₁.map g) (g '' A) = 0 := by
    rw [Measure.map_apply hg.measurable (hg.measurableSet_image.mpr hA_meas),
      Set.preimage_image_eq A hg.injective, hA_null]
  exact measure_mono_null (Set.image_mono (subset_toMeasurable _ _)) (hac hmap_null)

/-- **Return-time positive leaf measure from Lebesgue density, holonomy absolute continuity, and
Luzin N.** If `z ∈ densityPoints μ B`, `Metric.ball z r ∩ B ⊆ S` (`r > 0`), local stable holonomy
from `S` onto `g '' U` is absolutely continuous for `ν`, and `g` has the Luzin N property on `U`
from `ν₀` to `ν`, then `{u ∈ U | g u ∈ ⋃ w ∈ B, Wsloc w}` has positive `ν₀`-measure. -/
theorem pos_leafMeasure_return_of_holonomy_of_luzinN {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {μ ν₀ ν : Measure M} {Wsloc : M → Set M} {g : M → M}
    {B S U : Set M} {z : M} {r : ℝ}
    (hz : z ∈ densityPoints μ B) (hr : 0 < r) (hsub : Metric.ball z r ∩ B ⊆ S)
    (hhol : IsAbsContStableHolonomy μ Wsloc S (g '' U) ν) (hluzin : HasLuzinNOn g U ν₀ ν) :
    0 < ν₀ {u ∈ U | g u ∈ ⋃ w ∈ B, Wsloc w} := by
  have hpos_amb : 0 < μ (Metric.ball z r ∩ B) := by
    rw [inter_comm]
    exact measure_inter_ball_pos_of_mem_densityPoints hz hr
  have hpos_img : 0 < ν (g '' U ∩ ⋃ w ∈ Metric.ball z r ∩ B, Wsloc w) :=
    hhol (Metric.ball z r ∩ B) hsub hpos_amb
  have hpos_B : 0 < ν (g '' U ∩ ⋃ w ∈ B, Wsloc w) :=
    hpos_img.trans_le (measure_mono (inter_subset_inter_right _
      (biUnion_subset_biUnion_left inter_subset_right)))
  have himg_eq : g '' {u ∈ U | g u ∈ ⋃ w ∈ B, Wsloc w} = g '' U ∩ ⋃ w ∈ B, Wsloc w := by
    ext v
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨u, ⟨huU, huW⟩, huv⟩ ↦ ⟨⟨u, huU, huv⟩, huv ▸ huW⟩,
      fun ⟨⟨u, huU, huv⟩, hvW⟩ ↦ ⟨u, ⟨huU, huv.symm ▸ hvW⟩, huv⟩⟩
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hnull := hluzin {u ∈ U | g u ∈ ⋃ w ∈ B, Wsloc w} (fun _ hu ↦ hu.1) h0
  rw [himg_eq] at hnull
  exact hpos_B.ne' hnull

/-- Geometric and leaf-measure data of an `su`-rectangle on a measurable space `M`: two local
unstable boundary pieces `unstable₁, unstable₂` equipped with unstable conditional leaf measures
`unstableMeasure₁, unstableMeasure₂`, two local stable boundary pieces `stable₁, stable₂`, and
the enclosed interior `interior ⊆ M`. -/
@[ext]
structure SURectangle (M : Type*) [MeasurableSpace M] where
  /-- First local unstable boundary piece. -/
  unstable₁ : Set M
  /-- Second local unstable boundary piece. -/
  unstable₂ : Set M
  /-- Unstable conditional leaf measure on `unstable₁`. -/
  unstableMeasure₁ : Measure M
  /-- Unstable conditional leaf measure on `unstable₂`. -/
  unstableMeasure₂ : Measure M
  /-- First local stable boundary piece. -/
  stable₁ : Set M
  /-- Second local stable boundary piece. -/
  stable₂ : Set M
  /-- Topological interior of the `su`-rectangle. -/
  interior : Set M

/-- The closed box `R.interior ∪ R.stable₁ ∪ R.stable₂ ∪ R.unstable₁ ∪ R.unstable₂` of an
`su`-rectangle `R`. -/
@[expose]
def SURectangle.box {M : Type*} [MeasurableSpace M] (R : SURectangle M) : Set M :=
  R.interior ∪ R.stable₁ ∪ R.stable₂ ∪ R.unstable₁ ∪ R.unstable₂

/-- The interior of an `su`-rectangle is contained in its box. -/
@[simp]
theorem SURectangle.interior_subset_box {M : Type*} [MeasurableSpace M] (R : SURectangle M) :
    R.interior ⊆ R.box := fun _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx)))

/-- **Pure topological exit across unstable boundary pieces.** If `W = globalStable f Wsloc x` is
preconnected, contains `x ∈ R.interior`, has `Metric.diam R.box < Metric.diam W` (with `R.box`
bounded), is disjoint from `R.stable₁ ∪ R.stable₂`, and `frontier R.interior` is covered by the
four boundary sides of `R`, then `W` must intersect `R.unstable₁ ∪ R.unstable₂`. -/
theorem exists_mem_unstable_of_isPreconnected_globalStable {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {f : M → M} {Wsloc : M → Set M} {R : SURectangle M} {x : M}
    (hopen : IsOpen R.interior) (hxInt : x ∈ R.interior)
    (hxW : x ∈ globalStable f Wsloc x) (hconn : IsPreconnected (globalStable f Wsloc x))
    (hbdd : Bornology.IsBounded R.box)
    (hdiam : Metric.diam R.box < Metric.diam (globalStable f Wsloc x))
    (hfront : frontier R.interior ⊆ R.stable₁ ∪ R.stable₂ ∪ R.unstable₁ ∪ R.unstable₂)
    (hdisj₁ : Disjoint (globalStable f Wsloc x) R.stable₁)
    (hdisj₂ : Disjoint (globalStable f Wsloc x) R.stable₂) :
    ∃ y ∈ globalStable f Wsloc x, y ∈ R.unstable₁ ∨ y ∈ R.unstable₂ := by
  let W := globalStable f Wsloc x
  have hnot_sub : ¬ W ⊆ R.interior := fun hsub ↦
    hdiam.not_ge (Metric.diam_mono (hsub.trans R.interior_subset_box) hbdd)
  obtain ⟨z, hzW, hznot⟩ := Set.not_subset.mp hnot_sub
  have hinter_front : ¬ Disjoint (frontier R.interior) W := by
    intro hdisj
    have hclopen : IsClopen ((Subtype.val : W → M) ⁻¹' R.interior) :=
      isClopen_preimage_val hopen hdisj
    have _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hconn
    have heq : (Subtype.val : W → M) ⁻¹' R.interior = Set.univ :=
      hclopen.eq_univ ⟨⟨x, hxW⟩, hxInt⟩
    have hzmem : (⟨z, hzW⟩ : W) ∈ (Subtype.val : W → M) ⁻¹' R.interior := by rw [heq]; trivial
    exact hznot hzmem
  rw [Set.not_disjoint_iff] at hinter_front
  obtain ⟨y, hyF, hyW⟩ := hinter_front
  rcases hfront hyF with ((hyS1 | hyS2) | hyU1) | hyU2
  · exact absurd hyS1 (Set.disjoint_left.mp hdisj₁ hyW)
  · exact absurd hyS2 (Set.disjoint_left.mp hdisj₂ hyW)
  · exact ⟨y, hyW, Or.inl hyU1⟩
  · exact ⟨y, hyW, Or.inr hyU2⟩

end HolonomyAndRectangles

/-! ### 2. Pesin laminations, ergodic block coverings, and Pesin ergodicity -/

section PesinLamination

/-- The ergodic Pesin block `Λ_{k, μ₀} = block k ∩ ergodicBasin f μ₀`. -/
@[expose]
def ergodicPesinBlock {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (block : ℕ → Set M) (f : M → M) (μ₀ : Measure M) (k : ℕ) : Set M :=
  block k ∩ ergodicBasin f μ₀

/-- Membership characterization for `PaperLib.MeasureTheory.ergodicPesinBlock`. -/
lemma mem_ergodicPesinBlock_iff {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {block : ℕ → Set M} {f : M → M} {μ₀ : Measure M} {k : ℕ} {x : M} :
    x ∈ ergodicPesinBlock block f μ₀ k ↔ x ∈ block k ∧ x ∈ ergodicBasin f μ₀ := Iff.rfl

/-- Predicate expressing that `(isRect, block, Wsloc)` forms a Pesin lamination for `(f, μ)`:
the measurable Pesin blocks `block k` cover `M` modulo `μ`, `Wsloc` is reflexive,
forward-invariant, and forward-asymptotic, and `μ`-almost every point `x` lying in
`densityPoints μ (block k) ∩ block k` is enclosed in arbitrarily small admissible `su`-rectangles
`R` whose unstable boundary pieces each lie `unstableMeasure_i`-almost everywhere in some ergodic
basin and receive absolutely continuous local stable holonomy from a neighborhood of `x` in
`block k`. -/
@[expose]
def IsPesinLamination {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (μ : Measure M)
    (isRect : SURectangle M → Prop) (block : ℕ → Set M) (Wsloc : M → Set M) : Prop :=
  (∀ k : ℕ, MeasurableSet (block k)) ∧
  μ (⋃ k, block k)ᶜ = 0 ∧
  (∀ x : M, x ∈ Wsloc x) ∧
  (∀ x : M, MapsTo f (Wsloc x) (Wsloc (f x))) ∧
  (∀ x y : M, y ∈ Wsloc x → Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0)) ∧
  ∀ᵐ x ∂μ, ∀ (k : ℕ) (ε : ℝ),
    x ∈ densityPoints μ (block k) ∩ block k → 0 < ε →
    ∃ R : SURectangle M, isRect R ∧ IsOpen R.interior ∧ R.interior.Nonempty ∧
      x ∈ R.interior ∧ Metric.diam R.box < ε ∧
      (∃ μ₁ : Measure M, IsProbabilityMeasure μ₁ ∧ Ergodic f μ₁ ∧
        R.unstableMeasure₁ (R.unstable₁ \ ergodicBasin f μ₁) = 0) ∧
      (∃ μ₂ : Measure M, IsProbabilityMeasure μ₂ ∧ Ergodic f μ₂ ∧
        R.unstableMeasure₂ (R.unstable₂ \ ergodicBasin f μ₂) = 0) ∧
      ∃ r > 0,
        IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
          R.unstable₁ R.unstableMeasure₁ ∧
        IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
          R.unstable₂ R.unstableMeasure₂

/-- Characterization of `PaperLib.MeasureTheory.IsPesinLamination`. -/
lemma isPesinLamination_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {f : M → M} {μ : Measure M}
    {isRect : SURectangle M → Prop} {block : ℕ → Set M} {Wsloc : M → Set M} :
    IsPesinLamination f μ isRect block Wsloc ↔
      (∀ k : ℕ, MeasurableSet (block k)) ∧
      μ (⋃ k, block k)ᶜ = 0 ∧
      (∀ x : M, x ∈ Wsloc x) ∧
      (∀ x : M, MapsTo f (Wsloc x) (Wsloc (f x))) ∧
      (∀ x y : M, y ∈ Wsloc x → Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂μ, ∀ (k : ℕ) (ε : ℝ),
        x ∈ densityPoints μ (block k) ∩ block k → 0 < ε →
        ∃ R : SURectangle M, isRect R ∧ IsOpen R.interior ∧ R.interior.Nonempty ∧
          x ∈ R.interior ∧ Metric.diam R.box < ε ∧
          (∃ μ₁ : Measure M, IsProbabilityMeasure μ₁ ∧ Ergodic f μ₁ ∧
            R.unstableMeasure₁ (R.unstable₁ \ ergodicBasin f μ₁) = 0) ∧
          (∃ μ₂ : Measure M, IsProbabilityMeasure μ₂ ∧ Ergodic f μ₂ ∧
            R.unstableMeasure₂ (R.unstable₂ \ ergodicBasin f μ₂) = 0) ∧
          ∃ r > 0,
            IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
              R.unstable₁ R.unstableMeasure₁ ∧
            IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
              R.unstable₂ R.unstableMeasure₂ := Iff.rfl

/-- A `μ₀`-regular admissible `su`-rectangle: `isRect R`, its interior is open and nonempty, `μ₀` is
an `f`-ergodic probability measure, and `R.unstableMeasure_i`-almost every point of each unstable
boundary piece `R.unstable_i` lies in `ergodicBasin f μ₀`. -/
@[expose]
def IsRegularSURectangle {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (f : M → M) (isRect : SURectangle M → Prop)
    (R : SURectangle M) (μ₀ : Measure M) : Prop :=
  isRect R ∧ IsOpen R.interior ∧ R.interior.Nonempty ∧ IsProbabilityMeasure μ₀ ∧ Ergodic f μ₀ ∧
    R.unstableMeasure₁ (R.unstable₁ \ ergodicBasin f μ₀) = 0 ∧
    R.unstableMeasure₂ (R.unstable₂ \ ergodicBasin f μ₀) = 0

/-- Characterization of `PaperLib.MeasureTheory.IsRegularSURectangle`. -/
lemma isRegularSURectangle_iff {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {f : M → M} {isRect : SURectangle M → Prop}
    {R : SURectangle M} {μ₀ : Measure M} :
    IsRegularSURectangle f isRect R μ₀ ↔
      isRect R ∧ IsOpen R.interior ∧ R.interior.Nonempty ∧ IsProbabilityMeasure μ₀ ∧
        Ergodic f μ₀ ∧
        R.unstableMeasure₁ (R.unstable₁ \ ergodicBasin f μ₀) = 0 ∧
        R.unstableMeasure₂ (R.unstable₂ \ ergodicBasin f μ₀) = 0 := Iff.rfl

/-- **Topological exit property across unstable boundary pieces:** whenever an admissible
`su`-rectangle `R` has `Metric.diam R.box < δ` and `x ∈ block k ∩ R.interior` has
`δ < Metric.diam (globalStable f Wsloc x)`, `globalStable f Wsloc x` intersects
`R.unstable₁ ∪ R.unstable₂`. -/
@[expose]
def HasStableExitAcrossUnstable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (isRect : SURectangle M → Prop) (block : ℕ → Set M)
    (Wsloc : M → Set M) : Prop :=
  ∀ (R : SURectangle M) (k : ℕ) (δ : ℝ),
    isRect R → Metric.diam R.box < δ →
    ∀ x ∈ block k ∩ R.interior, δ < Metric.diam (globalStable f Wsloc x) →
      ∃ y ∈ globalStable f Wsloc x, y ∈ R.unstable₁ ∨ y ∈ R.unstable₂

/-- Characterization of `PaperLib.MeasureTheory.HasStableExitAcrossUnstable`. -/
lemma hasStableExitAcrossUnstable_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {f : M → M} {isRect : SURectangle M → Prop} {block : ℕ → Set M}
    {Wsloc : M → Set M} :
    HasStableExitAcrossUnstable f isRect block Wsloc ↔
      ∀ (R : SURectangle M) (k : ℕ) (δ : ℝ),
        isRect R → Metric.diam R.box < δ →
        ∀ x ∈ block k ∩ R.interior, δ < Metric.diam (globalStable f Wsloc x) →
          ∃ y ∈ globalStable f Wsloc x, y ∈ R.unstable₁ ∨ y ∈ R.unstable₂ := Iff.rfl

/-- Derivation of `HasStableExitAcrossUnstable` from preconnected global stable leaves and
boundary geometry of admissible `su`-rectangles on a compact pseudometric space. -/
theorem hasStableExitAcrossUnstable_of_isPreconnected {M : Type*} [PseudoMetricSpace M]
    [CompactSpace M] [MeasurableSpace M] {f : M → M} {isRect : SURectangle M → Prop}
    {block : ℕ → Set M} {Wsloc : M → Set M}
    (hrefl : ∀ x : M, x ∈ Wsloc x)
    (hconn : ∀ k x, x ∈ block k → IsPreconnected (globalStable f Wsloc x))
    (hgeom : ∀ R : SURectangle M, isRect R →
      IsOpen R.interior ∧
      frontier R.interior ⊆ R.stable₁ ∪ R.stable₂ ∪ R.unstable₁ ∪ R.unstable₂ ∧
      ∀ x ∈ R.interior, Disjoint (globalStable f Wsloc x) R.stable₁ ∧
        Disjoint (globalStable f Wsloc x) R.stable₂) :
    HasStableExitAcrossUnstable f isRect block Wsloc := by
  intro R k δ hR hdiam x ⟨hxk, hxInt⟩ hxLarge
  obtain ⟨hopen, hfront, hdisj⟩ := hgeom R hR
  obtain ⟨hd1, hd2⟩ := hdisj x hxInt
  exact exists_mem_unstable_of_isPreconnected_globalStable hopen hxInt
    (mem_globalStable_iff.mpr ⟨0, hrefl x⟩) (hconn k x hxk)
    (isCompact_univ.isBounded.subset (subset_univ _)) (hdiam.trans hxLarge) hfront hd1 hd2

/-- **Local transversal holonomy and Luzin N property at return intersections:** whenever `R` is an
admissible `su`-rectangle, `x, f^[n] x ∈ block k`, and `y ∈ R.unstable_i` enters `Wsloc (f^[n] x)`
at time `n`, the iterated unstable arc `f^[n] '' R.unstable_i` admits a transversal measure `ν` for
which `f^[n]` has the Luzin N property on `R.unstable_i` from `R.unstableMeasure_i` to `ν` and the
local stable holonomy from `Metric.ball (f^[n] x) r ∩ block k` onto `f^[n] '' R.unstable_i` is
absolutely continuous. -/
@[expose]
def HasReturnTransversalHolonomy {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (μ : Measure M) (isRect : SURectangle M → Prop)
    (block : ℕ → Set M) (Wsloc : M → Set M) : Prop :=
  ∀ (R : SURectangle M) (k n : ℕ) (x y : M),
    isRect R → x ∈ block k → f^[n] x ∈ block k → f^[n] y ∈ Wsloc (f^[n] x) →
      (y ∈ R.unstable₁ → ∃ r > 0, ∃ ν : Measure M,
        HasLuzinNOn (f^[n]) R.unstable₁ R.unstableMeasure₁ ν ∧
        IsAbsContStableHolonomy μ Wsloc (Metric.ball (f^[n] x) r ∩ block k)
          (f^[n] '' R.unstable₁) ν) ∧
      (y ∈ R.unstable₂ → ∃ r > 0, ∃ ν : Measure M,
        HasLuzinNOn (f^[n]) R.unstable₂ R.unstableMeasure₂ ν ∧
        IsAbsContStableHolonomy μ Wsloc (Metric.ball (f^[n] x) r ∩ block k)
          (f^[n] '' R.unstable₂) ν)

/-- Characterization of `PaperLib.MeasureTheory.HasReturnTransversalHolonomy`. -/
lemma hasReturnTransversalHolonomy_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {f : M → M} {μ : Measure M} {isRect : SURectangle M → Prop}
    {block : ℕ → Set M} {Wsloc : M → Set M} :
    HasReturnTransversalHolonomy f μ isRect block Wsloc ↔
      ∀ (R : SURectangle M) (k n : ℕ) (x y : M),
        isRect R → x ∈ block k → f^[n] x ∈ block k → f^[n] y ∈ Wsloc (f^[n] x) →
          (y ∈ R.unstable₁ → ∃ r > 0, ∃ ν : Measure M,
            HasLuzinNOn (f^[n]) R.unstable₁ R.unstableMeasure₁ ν ∧
            IsAbsContStableHolonomy μ Wsloc (Metric.ball (f^[n] x) r ∩ block k)
              (f^[n] '' R.unstable₁) ν) ∧
          (y ∈ R.unstable₂ → ∃ r > 0, ∃ ν : Measure M,
            HasLuzinNOn (f^[n]) R.unstable₂ R.unstableMeasure₂ ν ∧
            IsAbsContStableHolonomy μ Wsloc (Metric.ball (f^[n] x) r ∩ block k)
              (f^[n] '' R.unstable₂) ν) := Iff.rfl

private lemma measure_diff_ergodicBasin_eq_zero_of_absCont {M : Type*} [PseudoMetricSpace M]
    [CompactSpace M] [MeasurableSpace M] {f : M → M} {μ ν : Measure M} {Wsloc : M → Set M}
    (htend : ∀ x y : M, y ∈ Wsloc x → Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0))
    {S U : Set M} {μ₀ : Measure M}
    (habs : IsAbsContStableHolonomy μ Wsloc S U ν)
    (hnull : ν (U \ ergodicBasin f μ₀) = 0) :
    μ (S \ ergodicBasin f μ₀) = 0 := by
  by_contra hne
  have hpos := habs (S \ ergodicBasin f μ₀) sdiff_subset (pos_iff_ne_zero.mpr hne)
  have hsub : U ∩ (⋃ y ∈ S \ ergodicBasin f μ₀, Wsloc y) ⊆ U \ ergodicBasin f μ₀ := by
    rintro z ⟨hzU, hzW⟩
    rcases mem_iUnion₂.mp hzW with ⟨y, ⟨_, hy_not⟩, hzy⟩
    exact ⟨hzU, fun hzB ↦ hy_not ((mem_ergodicBasin_of_mem_Wsloc htend hzy).mpr hzB)⟩
  exact (hpos.trans_eq (measure_mono_null hsub hnull)).false

private lemma measure_compl_iUnion_density_block_inter {M : Type*} [MetricSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    {block : ℕ → Set M} (hblk : μ (⋃ k, block k)ᶜ = 0) {R : Set M} (hR : μ Rᶜ = 0) :
    μ (⋃ k : ℕ, densityPoints μ (block k) ∩ block k ∩ R)ᶜ = 0 := by
  have hsub : (⋃ k : ℕ, densityPoints μ (block k) ∩ block k ∩ R)ᶜ ⊆
      (⋃ k, block k)ᶜ ∪ Rᶜ ∪ ⋃ k, (block k \ densityPoints μ (block k)) := by
    intro x hx
    by_cases h1 : x ∈ ⋃ k, block k
    · by_cases h2 : x ∈ R
      · right
        rcases mem_iUnion.mp h1 with ⟨k, hk⟩
        exact mem_iUnion.mpr ⟨k, hk, fun hd ↦ hx (mem_iUnion.mpr ⟨k, ⟨hd, hk⟩, h2⟩)⟩
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  refine measure_mono_null hsub (measure_union_null (measure_union_null hblk hR)
    (measure_iUnion_null fun k ↦ ?_))
  exact measure_mono_null (t := {x | ¬ (x ∈ block k → x ∈ densityPoints μ (block k))})
    (fun _ ⟨h1, h2⟩ h ↦ h2 (h h1)) (ae_iff.mp (ae_mem_densityPoints_of_mem μ (block k)))

private lemma nonempty_inter_of_null_sdiff {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {W A B : Set M} (hW : 0 < μ W) (hA : μ (W \ A) = 0) (hB : μ (W \ B) = 0) :
    (W ∩ A ∩ B).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hsub : W ⊆ (W \ A) ∪ (W \ B) := fun w hw ↦ by
    by_cases hwA : w ∈ A
    · by_cases hwB : w ∈ B
      · exfalso
        have : w ∈ W ∩ A ∩ B := ⟨⟨hw, hwA⟩, hwB⟩
        rw [h] at this
        exact this
      · exact Or.inr ⟨hw, hwB⟩
    · exact Or.inl ⟨hw, hwA⟩
  exact (hW.trans_eq (measure_mono_null hsub (measure_union_null hA hB))).false

/-- **Countable positive-measure ergodic block covering.** Under `IsPesinLamination`, there exists
a countable family of positive-measure ergodic Pesin blocks `(k_i, μ_i)` covering `M` up to
`μ`-measure zero. -/
theorem exists_countable_pos_ergodicPesinBlocks_cover.{u} {M : Type u}
    [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {f : M → M} {μ : Measure M}
    [IsProbabilityMeasure μ] [IsUnifLocDoublingMeasure μ]
    {isRect : SURectangle M → Prop} {block : ℕ → Set M} {Wsloc : M → Set M}
    (hP : IsPesinLamination f μ isRect block Wsloc) :
    ∃ (I : Type u) (_ : Countable I) (k : I → ℕ) (μ₀ : I → Measure M),
      (∀ i, IsProbabilityMeasure (μ₀ i) ∧ Ergodic f (μ₀ i) ∧
        0 < μ (ergodicPesinBlock block f (μ₀ i) (k i))) ∧
      μ (⋃ i, ergodicPesinBlock block f (μ₀ i) (k i))ᶜ = 0 := by
  classical
  rcases hP with ⟨_, hblk_full, _, _, htend, hrect⟩
  let reg : Set M := {x : M | ∀ (k : ℕ) (ε : ℝ),
    x ∈ densityPoints μ (block k) ∩ block k → 0 < ε →
    ∃ R : SURectangle M, isRect R ∧ IsOpen R.interior ∧ R.interior.Nonempty ∧
      x ∈ R.interior ∧ Metric.diam R.box < ε ∧
      (∃ μ₁ : Measure M, IsProbabilityMeasure μ₁ ∧ Ergodic f μ₁ ∧
        R.unstableMeasure₁ (R.unstable₁ \ ergodicBasin f μ₁) = 0) ∧
      (∃ μ₂ : Measure M, IsProbabilityMeasure μ₂ ∧ Ergodic f μ₂ ∧
        R.unstableMeasure₂ (R.unstable₂ \ ergodicBasin f μ₂) = 0) ∧
      ∃ r > 0,
        IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
          R.unstable₁ R.unstableMeasure₁ ∧
        IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
          R.unstable₂ R.unstableMeasure₂}
  have hreg_full : μ regᶜ = 0 := ae_iff.mp hrect
  let G (k : ℕ) : Set M := densityPoints μ (block k) ∩ block k ∩ reg
  have hstep : ∀ (k : ℕ) (x : M), x ∈ G k →
      ∃ (r : ℝ) (μ₀ : Measure M),
        0 < r ∧ IsProbabilityMeasure μ₀ ∧ Ergodic f μ₀ ∧
        μ ((Metric.ball x r ∩ block k) \ ergodicBasin f μ₀) = 0 ∧
        0 < μ (ergodicPesinBlock block f μ₀ k) := by
    intro k x ⟨hx_dens_blk, hx_reg⟩
    obtain ⟨R, _, _, _, _, _, ⟨μ₀, hprob, herg, hnull⟩, _, r, hr, habs, _⟩ :=
      hx_reg k 1 hx_dens_blk one_pos
    have hdiff0 := measure_diff_ergodicBasin_eq_zero_of_absCont htend habs hnull
    have hball_pos := measure_inter_ball_pos_of_mem_densityPoints hx_dens_blk.1 hr
    have hblk_pos : 0 < μ (ergodicPesinBlock block f μ₀ k) := by
      have hsub : block k ∩ Metric.ball x r ⊆
          ergodicPesinBlock block f μ₀ k ∪ ((Metric.ball x r ∩ block k) \ ergodicBasin f μ₀) := by
        intro y ⟨hyb, hyr⟩
        by_cases hyμ : y ∈ ergodicBasin f μ₀
        · exact Or.inl ⟨hyb, hyμ⟩
        · exact Or.inr ⟨⟨hyr, hyb⟩, hyμ⟩
      have hle := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
      rw [hdiff0, add_zero] at hle
      exact hball_pos.trans_le hle
    exact ⟨r, μ₀, hr, hprob, herg, hdiff0, hblk_pos⟩
  have hcover_k (k : ℕ) :
      ∃ (S : Set (G k)), S.Countable ∧
        ∃ (r : G k → ℝ) (μk : G k → Measure M),
          (∀ p : G k, 0 < r p ∧ IsProbabilityMeasure (μk p) ∧ Ergodic f (μk p) ∧
            μ ((Metric.ball p.1 (r p) ∩ block k) \ ergodicBasin f (μk p)) = 0 ∧
            0 < μ (ergodicPesinBlock block f (μk p) k)) ∧
          G k ⊆ ⋃ p ∈ S, Metric.ball p.1 (r p) := by
    choose r μk hspec using fun p : G k ↦ hstep k p.1 p.2
    obtain ⟨S, hSc, hSeq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun p : G k ↦ Metric.ball p.1 (r p))
        fun _ ↦ Metric.isOpen_ball
    refine ⟨S, hSc, r, μk, hspec, fun x hx ↦ ?_⟩
    rw [hSeq]
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hspec ⟨x, hx⟩).1⟩
  choose Sk hSk_count rk μk hspec_k hsub_k using hcover_k
  let I := Σ k : ℕ, (Sk k : Type _)
  have hcount_I : Countable I := by
    have (k : ℕ) : Countable (Sk k) := (hSk_count k).to_subtype
    exact instCountableSigma
  refine ⟨I, hcount_I, fun i ↦ i.1, fun i ↦ μk i.1 i.2.1, ?_, ?_⟩
  · intro i
    obtain ⟨_, hprob, herg, _, hpos⟩ := hspec_k i.1 i.2.1
    exact ⟨hprob, herg, hpos⟩
  · have hG_full := measure_compl_iUnion_density_block_inter hblk_full hreg_full
    have hmiss : (⋃ k, G k) \ (⋃ i : I, ergodicPesinBlock block f (μk i.1 i.2.1) i.1) ⊆
        ⋃ i : I, ((Metric.ball i.2.1.1 (rk i.1 i.2.1) ∩ block i.1) \
          ergodicBasin f (μk i.1 i.2.1)) := by
      rintro x ⟨hxG, hxnot⟩
      rcases mem_iUnion.mp hxG with ⟨k, hxk⟩
      rcases mem_iUnion₂.mp (hsub_k k hxk) with ⟨p, hpS, hxp⟩
      exact mem_iUnion.mpr ⟨⟨k, ⟨p, hpS⟩⟩, ⟨hxp, hxk.1.2⟩,
        fun hxμ ↦ hxnot (mem_iUnion.mpr ⟨⟨k, ⟨p, hpS⟩⟩, hxk.1.2, hxμ⟩)⟩
    have hmiss_null : μ ((⋃ k, G k) \ ⋃ i : I, ergodicPesinBlock block f (μk i.1 i.2.1) i.1) =
        0 := by
      have : Countable I := hcount_I
      exact measure_mono_null hmiss
        (measure_iUnion_null fun i ↦ (hspec_k i.1 i.2.1).2.2.2.1)
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hG_full hmiss_null)
    by_cases hG : x ∈ ⋃ k, G k
    · exact Or.inr ⟨hG, hx⟩
    · exact Or.inl hG

section PesinTheorems

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {f : M → M} {μ : Measure M} [IsProbabilityMeasure μ] [IsUnifLocDoublingMeasure μ]
  {isRect : SURectangle M → Prop} {block : ℕ → Set M} {Wsloc : M → Set M}

/-- `μ`-almost every point belongs to a positive-measure ergodic Pesin block. -/
theorem ae_mem_pos_ergodicPesinBlock
    (hP : IsPesinLamination f μ isRect block Wsloc) :
    ∀ᵐ x ∂μ, ∃ (k : ℕ) (μ₀ : Measure M),
      IsProbabilityMeasure μ₀ ∧ Ergodic f μ₀ ∧
      0 < μ (ergodicPesinBlock block f μ₀ k) ∧ x ∈ ergodicPesinBlock block f μ₀ k := by
  obtain ⟨I, _, k, μ₀, hI, hfull⟩ := exists_countable_pos_ergodicPesinBlocks_cover hP
  refine ae_iff.mpr (measure_mono_null
    (t := (⋃ i : I, ergodicPesinBlock block f (μ₀ i) (k i))ᶜ) (fun x hx hxU ↦ ?_) hfull)
  rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
  exact hx ⟨k i, μ₀ i, (hI i).1, (hI i).2.1, (hI i).2.2, hxi⟩

/-- For every `ε > 0`, `μ`-almost every point lies in the interior of a regular admissible
`su`-rectangle of diameter `< ε`. -/
theorem ae_mem_small_regularSURectangle
    (hP : IsPesinLamination f μ isRect block Wsloc)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ (R : SURectangle M) (μ₀ : Measure M),
      IsRegularSURectangle f isRect R μ₀ ∧ x ∈ R.interior ∧ Metric.diam R.box < ε := by
  rcases hP with ⟨_, hblk_full, _, _, htend, hrect⟩
  let reg : Set M := {x : M | ∀ (k : ℕ) (ε : ℝ),
    x ∈ densityPoints μ (block k) ∩ block k → 0 < ε →
    ∃ R : SURectangle M, isRect R ∧ IsOpen R.interior ∧ R.interior.Nonempty ∧
      x ∈ R.interior ∧ Metric.diam R.box < ε ∧
      (∃ μ₁ : Measure M, IsProbabilityMeasure μ₁ ∧ Ergodic f μ₁ ∧
        R.unstableMeasure₁ (R.unstable₁ \ ergodicBasin f μ₁) = 0) ∧
      (∃ μ₂ : Measure M, IsProbabilityMeasure μ₂ ∧ Ergodic f μ₂ ∧
        R.unstableMeasure₂ (R.unstable₂ \ ergodicBasin f μ₂) = 0) ∧
      ∃ r > 0,
        IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
          R.unstable₁ R.unstableMeasure₁ ∧
        IsAbsContStableHolonomy μ Wsloc (Metric.ball x r ∩ block k)
          R.unstable₂ R.unstableMeasure₂}
  have hreg_full : μ regᶜ = 0 := ae_iff.mp hrect
  have hfull := measure_compl_iUnion_density_block_inter hblk_full hreg_full
  refine ae_iff.mpr (measure_mono_null
    (t := (⋃ k : ℕ, densityPoints μ (block k) ∩ block k ∩ reg)ᶜ) (fun x hx hxU ↦ hx ?_) hfull)
  rcases mem_iUnion.mp hxU with ⟨k, ⟨hx_dens_blk, hx_reg⟩⟩
  obtain ⟨R, hR, hopen, hne, hxint, hdiam, ⟨μ₁, hprob1, herg1, hnull1⟩,
    ⟨μ₂, _, _, hnull2⟩, r, hr, habs1, habs2⟩ := hx_reg k ε hx_dens_blk hε
  have hdiff1 := measure_diff_ergodicBasin_eq_zero_of_absCont htend habs1 hnull1
  have hdiff2 := measure_diff_ergodicBasin_eq_zero_of_absCont htend habs2 hnull2
  have hpos : 0 < μ (Metric.ball x r ∩ block k) := by
    rw [inter_comm]
    exact measure_inter_ball_pos_of_mem_densityPoints hx_dens_blk.1 hr
  obtain ⟨_, ⟨_, hw1⟩, hw2⟩ := nonempty_inter_of_null_sdiff hpos hdiff1 hdiff2
  have hμeq : μ₁ = μ₂ := eq_of_mem_ergodicBasin hw1 hw2
  subst hμeq
  exact ⟨R, μ₁, ⟨hR, hopen, hne, hprob1, herg1, hnull1, hnull2⟩, hxint, hdiam⟩

/-- **Single-basin interior saturation.** Under large global stable manifolds, unstable boundary
exit, and local return transversal holonomy, `μ`-almost every point in the interior of any
`μ₀`-regular `su`-rectangle of diameter `< δ` lies in `ergodicBasin f μ₀`. -/
theorem ae_mem_ergodicBasin_of_regularSURectangle
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (hP : IsPesinLamination f μ isRect block Wsloc)
    (hExit : HasStableExitAcrossUnstable f isRect block Wsloc)
    (hRet : HasReturnTransversalHolonomy f μ isRect block Wsloc) {δ : ℝ}
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (globalStable f Wsloc x))
    {R : SURectangle M} {μ₀ : Measure M}
    (hreg : IsRegularSURectangle f isRect R μ₀)
    (hdiam : Metric.diam R.box < δ) :
    μ (R.interior \ ergodicBasin f μ₀) = 0 := by
  by_contra hne
  obtain ⟨I, _, k, μi, hI, hcover⟩ := exists_countable_pos_ergodicPesinBlocks_cover hP
  rcases hP with ⟨hblk_meas, _, _, hmaps, htend, _⟩
  rcases hreg with ⟨hR, hopen, _, hprob₀, _, hnull₁, hnull₂⟩
  have hex : ∃ i : I, 0 < μ (ergodicPesinBlock block f (μi i) (k i) ∩
      (R.interior \ ergodicBasin f μ₀)) := by
    by_contra hall
    push Not at hall
    have hsub : R.interior \ ergodicBasin f μ₀ ⊆
        (⋃ i : I, ergodicPesinBlock block f (μi i) (k i))ᶜ ∪
          ⋃ i : I, (ergodicPesinBlock block f (μi i) (k i) ∩ (R.interior \ ergodicBasin f μ₀)) := by
      intro x hx
      by_cases hU : x ∈ ⋃ i : I, ergodicPesinBlock block f (μi i) (k i)
      · rcases mem_iUnion.mp hU with ⟨i, hi⟩
        exact Or.inr (mem_iUnion.mpr ⟨i, hi, hx⟩)
      · exact Or.inl hU
    exact hne (measure_mono_null hsub (measure_union_null hcover
      (measure_iUnion_null fun i ↦ nonpos_iff_eq_zero.mp (hall i))))
  obtain ⟨i, hi_pos⟩ := hex
  have : IsProbabilityMeasure (μi i) := (hI i).1
  have hμ_ne : μi i ≠ μ₀ := by
    rintro heq
    have hemp : ergodicPesinBlock block f (μi i) (k i) ∩ (R.interior \ ergodicBasin f μ₀) = ∅ := by
      ext x
      simp only [mem_ergodicPesinBlock_iff, mem_inter_iff, Set.mem_sdiff, heq,
        mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hx⟩, ⟨_, hnx⟩⟩
      exact hnx hx
    rw [hemp, measure_empty] at hi_pos
    exact lt_irrefl (0 : ℝ≥0∞) hi_pos
  let B : Set M := ergodicPesinBlock block f (μi i) (k i) ∩ R.interior
  have hB_pos : 0 < μ B := hi_pos.trans_le (measure_mono fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
  have hB_meas : MeasurableSet B :=
    ((hblk_meas (k i)).inter (measurableSet_ergodicBasin hf (μi i))).inter hopen.measurableSet
  let Bd : Set M := B ∩ densityPoints μ B
  have hBd_ae : Bd =ᵐ[μ] B := inter_eventuallyEqSet_left.mpr (ae_mem_densityPoints_of_mem μ B)
  have hBd_pos : 0 < μ Bd := by rwa [measure_congr hBd_ae]
  let Brec : Set M := Bd ∩ {x | ∃ᶠ n in atTop, f^[n] x ∈ Bd}
  have hBrec_pos : 0 < μ Brec := by
    rw [hmp.conservative.measure_inter_frequently_image_mem_eq
      (hB_meas.nullMeasurableSet.congr hBd_ae.symm)]
    exact hBd_pos
  have hpick : (Brec ∩ {x | δ < Metric.diam (globalStable f Wsloc x)}).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : Brec ⊆ {x | ¬ δ < Metric.diam (globalStable f Wsloc x)} := fun x hx hlt ↦ by
      have : x ∈ Brec ∩ {x | δ < Metric.diam (globalStable f Wsloc x)} := ⟨hx, hlt⟩
      rw [hemp] at this
      exact this
    exact (hBrec_pos.trans_eq (measure_mono_null hsub (ae_iff.mp hLarge))).false
  obtain ⟨x, ⟨⟨hxB, _⟩, hx_rec⟩, hx_diam⟩ := hpick
  obtain ⟨y, hyWs, hyU⟩ := hExit R (k i) δ hR hdiam x ⟨hxB.1.1, hxB.2⟩ hx_diam
  obtain ⟨N, hN⟩ := exists_forall_ge_iterate_mem_Wsloc hmaps hyWs
  obtain ⟨n, hfnB, hnN⟩ := (hx_rec.and_eventually (eventually_ge_atTop N)).exists
  have hfn_ws : f^[n] y ∈ Wsloc (f^[n] x) := hN n hnN
  have hret := hRet R (k i) n x y hR hxB.1.1 hfnB.1.1.1 hfn_ws
  have contra {νu : Measure M} {U : Set M}
      (hU_null : νu (U \ ergodicBasin f μ₀) = 0)
      (hU_pos : 0 < νu {u ∈ U | f^[n] u ∈ ⋃ w ∈ B, Wsloc w}) : False := by
    have hsub : {u ∈ U | f^[n] u ∈ ⋃ w ∈ B, Wsloc w} ⊆ U \ ergodicBasin f μ₀ := by
      rintro u ⟨huU, huW⟩
      refine ⟨huU, fun huμ₀ ↦ ?_⟩
      rcases mem_iUnion₂.mp huW with ⟨w, hwB, hfu⟩
      have hfuμ₀ : f^[n] u ∈ ergodicBasin f μ₀ := (mem_ergodicBasin_iterate_iff n).mpr huμ₀
      exact hμ_ne (eq_of_mem_ergodicBasin hwB.1.2
        ((mem_ergodicBasin_of_mem_Wsloc htend hfu).mpr hfuμ₀))
    exact (hU_pos.trans_eq (measure_mono_null hsub hU_null)).false
  rcases hyU with hy1 | hy2
  · obtain ⟨r, hr, ν, hluzin, hhol⟩ := hret.1 hy1
    exact contra hnull₁
      (pos_leafMeasure_return_of_holonomy_of_luzinN hfnB.2 hr
        (inter_subset_inter_right _ fun _ hw ↦ hw.1.1) hhol hluzin)
  · obtain ⟨r, hr, ν, hluzin, hhol⟩ := hret.2 hy2
    exact contra hnull₂
      (pos_leafMeasure_return_of_holonomy_of_luzinN hfnB.2 hr
        (inter_subset_inter_right _ fun _ hw ↦ hw.1.1) hhol hluzin)

/-- **Pesin ergodicity theorem on compact metric probability spaces.** If a continuous
`μ`-preserving topologically transitive map `f` (with `[IsOpenPosMeasure μ]`) admits a Pesin
lamination with unstable boundary exit, local return transversal holonomy, and uniformly large
global stable manifolds (`∀ᵐ x ∂μ, δ < Metric.diam (globalStable f Wsloc x)` for some `δ > 0`),
then `f` is ergodic with respect to `μ`. -/
theorem ergodic_of_pesinLamination [Measure.IsOpenPosMeasure μ]
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (htrans : Dynamics.IsTopologicallyTransitive f)
    (hP : IsPesinLamination f μ isRect block Wsloc)
    (hExit : HasStableExitAcrossUnstable f isRect block Wsloc)
    (hRet : HasReturnTransversalHolonomy f μ isRect block Wsloc)
    {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (globalStable f Wsloc x)) : Ergodic f μ := by
  have hsame : ∀ {R₁ R₂ : SURectangle M} {μ₁ μ₂ : Measure M},
      IsRegularSURectangle f isRect R₁ μ₁ → Metric.diam R₁.box < δ →
      IsRegularSURectangle f isRect R₂ μ₂ → Metric.diam R₂.box < δ →
      μ₁ = μ₂ := by
    intro R₁ R₂ μ₁ μ₂ hreg₁ hd₁ hreg₂ hd₂
    rcases hreg₁ with ⟨hR₁, hopen₁, hne₁, hprob₁, herg₁, hnull₁₁, hnull₁₂⟩
    rcases hreg₂ with ⟨hR₂, hopen₂, hne₂, hprob₂, herg₂, hnull₂₁, hnull₂₂⟩
    have hreg₁' : IsRegularSURectangle f isRect R₁ μ₁ :=
      ⟨hR₁, hopen₁, hne₁, hprob₁, herg₁, hnull₁₁, hnull₁₂⟩
    have hreg₂' : IsRegularSURectangle f isRect R₂ μ₂ :=
      ⟨hR₂, hopen₂, hne₂, hprob₂, herg₂, hnull₂₁, hnull₂₂⟩
    have hnull₁ := ae_mem_ergodicBasin_of_regularSURectangle hf hmp hP hExit hRet hLarge hreg₁' hd₁
    have hnull₂ := ae_mem_ergodicBasin_of_regularSURectangle hf hmp hP hExit hRet hLarge hreg₂' hd₂
    obtain ⟨n, hW_pos⟩ := exists_measure_inter_preimage_iterate_pos (μ := μ) hf htrans
      hopen₁ hne₁ hopen₂ hne₂
    let W := R₁.interior ∩ f^[n] ⁻¹' R₂.interior
    have hW_diff1 : μ (W \ ergodicBasin f μ₁) = 0 :=
      measure_mono_null (t := R₁.interior \ ergodicBasin f μ₁)
        (fun _ ⟨⟨h1, _⟩, hn⟩ ↦ ⟨h1, hn⟩) hnull₁
    have hW_diff2 : μ (W \ ergodicBasin f μ₂) = 0 := by
      refine measure_mono_null (t := f^[n] ⁻¹' (R₂.interior \ ergodicBasin f μ₂))
        (fun _ ⟨⟨_, hz2⟩, hznot⟩ ↦
          ⟨hz2, fun hfn ↦ hznot ((mem_ergodicBasin_iterate_iff n).mp hfn)⟩) ?_
      have hmeas2 : MeasurableSet (R₂.interior \ ergodicBasin f μ₂) :=
        hopen₂.measurableSet.diff (measurableSet_ergodicBasin hf μ₂)
      rw [(hmp.iterate n).measure_preimage hmeas2.nullMeasurableSet]
      exact hnull₂
    obtain ⟨w, ⟨_, hw1⟩, hw2⟩ := nonempty_inter_of_null_sdiff hW_pos hW_diff1 hW_diff2
    exact eq_of_mem_ergodicBasin hw1 hw2
  have hrect := ae_mem_small_regularSURectangle hP hδ
  obtain ⟨_, R₀, μ₀, hreg₀, _, hdiam₀⟩ := hrect.exists
  have : IsProbabilityMeasure μ₀ := hreg₀.2.2.2.1
  let RegSmall := {R : SURectangle M //
    ∃ μ₁, IsRegularSURectangle f isRect R μ₁ ∧ Metric.diam R.box < δ}
  obtain ⟨S, hS_count, hS_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun R : RegSmall ↦ R.1.interior)
      fun R ↦ let ⟨_, hreg, _⟩ := R.2; hreg.2.1
  have hU_full : μ (⋃ R : RegSmall, R.1.interior)ᶜ = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hrect)
    intro x hx ⟨R, μ₁, hreg₁, hxR, hd₁⟩
    exact hx (mem_iUnion.mpr ⟨⟨R, μ₁, hreg₁, hd₁⟩, hxR⟩)
  have hae_basin : ∀ᵐ x ∂μ, x ∈ ergodicBasin f μ₀ := by
    rw [ae_iff]
    have hsub : {x : M | x ∉ ergodicBasin f μ₀} ⊆
        (⋃ R : RegSmall, R.1.interior)ᶜ ∪ ⋃ R ∈ S, (R.1.interior \ ergodicBasin f μ₀) := by
      intro x hx
      by_cases hU : x ∈ ⋃ R : RegSmall, R.1.interior
      · rw [← hS_eq] at hU
        rcases mem_iUnion₂.mp hU with ⟨R, hRS, hxR⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨R, hRS, hxR, hx⟩)
      · exact Or.inl hU
    refine measure_mono_null hsub (measure_union_null hU_full
      ((measure_biUnion_null_iff hS_count).mpr fun R _ ↦ ?_))
    obtain ⟨μ₁, hreg₁, hd₁⟩ := R.2
    rw [← hsame hreg₁ hd₁ hreg₀ hdiam₀]
    exact ae_mem_ergodicBasin_of_regularSURectangle hf hmp hP hExit hRet hLarge hreg₁ hd₁
  exact ergodic_of_ae_mem_ergodicBasin hf hmp hreg₀.2.2.2.2.1 hae_basin

end PesinTheorems

end PesinLamination

end MeasureTheory

end PaperLib
