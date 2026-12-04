module

public import PaperLib.Analysis.MellinTransform.LanguidScreen
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.MeasureTheory.Measure.LocallyFiniteComplexMeasure.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Generalized Fractal Harps, Relative Fractal Drums, and Osculating Sets

This module develops the foundational geometric measure theory of generalized fractal harps,
relative fractal drums in Euclidean space `ℝ^N`, Minkowski contents and dimensions, relative tube
zeta functions, complex dimensions, and osculating sets for iterated function systems:

1. **Generalized fractal harps**: `PaperLib.MeasureTheory.IsGeneralizedFractalHarp` on locally
   finite complex Borel measures whose total variation vanishes on `(-∞, δ)` for some `δ > 0`,
   with non-vacuity and sharpness witnesses given by the zero measure, the unit Dirac mass at `1`,
   and the infinite-mass Dirac measure at `1`.
2. **Relative fractal drums**: `PaperLib.MeasureTheory.IsRelativeFractalDrum`, certifying pairs
   `(X, Ω)` in `EuclideanSpace ℝ (Fin N)` with `Ω` open of finite Lebesgue measure and `Ω`
   contained in some positive thickening of `X`, together with the canonical bounded-open frontier
   constructions `PaperLib.MeasureTheory.isRelativeFractalDrum_frontier_of_isBounded` and
   `PaperLib.MeasureTheory.isRelativeFractalDrum_frontier_of_isBounded_of_pos`, the unit-ball
   witness `PaperLib.MeasureTheory.isRelativeFractalDrum_frontier_unitBall`, and sharpness witnesses
   for `X = ∅` and `N = 0`.
3. **Tube functions**: `PaperLib.MeasureTheory.tubeFunction` and
   `PaperLib.MeasureTheory.relTubeFunction`, together with non-negativity, volume bounds,
   monotonicity in the radius (`PaperLib.MeasureTheory.tubeFunction_mono` and
   `PaperLib.MeasureTheory.tubeFunction_mono_of_isBounded`), and empty-set evaluations.
4. **Minkowski content and dimension**: `PaperLib.MeasureTheory.upperMinkowskiContentSet`,
   `PaperLib.MeasureTheory.lowerMinkowskiContentSet`, `PaperLib.MeasureTheory.upperMinkowskiDimSet`,
   and `PaperLib.MeasureTheory.lowerMinkowskiDimSet`, with ordering inequalities, set monotonicity,
   and empty-set evaluations.
5. **Relative tube zeta functions and complex dimensions**: `PaperLib.MeasureTheory.relTubeZeta`,
   `PaperLib.MeasureTheory.partialRelTubeZeta`, and `PaperLib.MeasureTheory.complexDimensions`,
   defined via the doubly-truncated Mellin transform `MeasureTheory.truncatedMellin`.
6. **Osculating sets and osculant fractal drums**: `PaperLib.MeasureTheory.IsOsculatingSet` and
   `PaperLib.MeasureTheory.IsOsculantFractalDrum`, the deduction of the open set condition
   `Dynamics.SatisfiesOSC` for bounded osculating sets, and a genuinely non-degenerate Cantor-set
   osculant fractal drum witness in `EuclideanSpace ℝ (Fin 1)`.

All definitions and theorems follow the standard theory of fractal strings, relative fractal drums,
and complex dimensions (Lapidus--van Frankenhuijsen; Lapidus--Radunović--Žubrinić) and are proved
under standard Lean axioms.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### 1. Generalized fractal harps -/

/-- A locally finite complex Borel measure `η` on `ℝ` is a *generalized fractal harp* (or
generalized fractal string) if it is locally finite and its total variation vanishes on `(-∞, δ)`
for some `δ > 0`. -/
def IsGeneralizedFractalHarp (η : LocallyFiniteComplexMeasure ℝ) : Prop :=
  IsLocallyFiniteComplexMeasure η ∧ ∃ δ : ℝ, 0 < δ ∧ η.totalVariation (Set.Iio δ) = 0

/-- Characterization of `IsGeneralizedFractalHarp`. -/
theorem isGeneralizedFractalHarp_iff {η : LocallyFiniteComplexMeasure ℝ} :
    IsGeneralizedFractalHarp η ↔
      IsLocallyFiniteComplexMeasure η ∧ ∃ δ : ℝ, 0 < δ ∧ η.totalVariation (Set.Iio δ) = 0 := by
  rfl

/-- Every generalized fractal harp is a locally finite complex measure. -/
theorem IsGeneralizedFractalHarp.isLocallyFiniteComplexMeasure
    {η : LocallyFiniteComplexMeasure ℝ} (h : IsGeneralizedFractalHarp η) :
    IsLocallyFiniteComplexMeasure η :=
  h.1

/-- Every generalized fractal harp has a positive threshold `δ > 0` below which its total
variation vanishes on `(-∞, δ)`. -/
theorem IsGeneralizedFractalHarp.exists_totalVariation_Iio
    {η : LocallyFiniteComplexMeasure ℝ} (h : IsGeneralizedFractalHarp η) :
    ∃ δ : ℝ, 0 < δ ∧ η.totalVariation (Set.Iio δ) = 0 :=
  h.2

/-- The total variation of a generalized fractal harp vanishes on `(-∞, 0)`. -/
theorem IsGeneralizedFractalHarp.totalVariation_Iio
    {η : LocallyFiniteComplexMeasure ℝ} (h : IsGeneralizedFractalHarp η) :
    η.totalVariation (Set.Iio 0) = 0 := by
  obtain ⟨δ, hδ, hzero⟩ := h.2
  exact measure_mono_null (Set.Iio_subset_Iio hδ.le) hzero

/-- Every generalized fractal harp has a positive threshold `δ > 0` below which its total
variation vanishes on `[0, δ)`. -/
theorem IsGeneralizedFractalHarp.exists_totalVariation_Ico
    {η : LocallyFiniteComplexMeasure ℝ} (h : IsGeneralizedFractalHarp η) :
    ∃ δ : ℝ, 0 < δ ∧ η.totalVariation (Set.Ico 0 δ) = 0 := by
  obtain ⟨δ, hδ, hzero⟩ := h.2
  exact ⟨δ, hδ, measure_mono_null Set.Ico_subset_Iio_self hzero⟩

/-- The zero measure on `ℝ` is a generalized fractal harp. -/
theorem isGeneralizedFractalHarp_zero :
    IsGeneralizedFractalHarp (0 : LocallyFiniteComplexMeasure ℝ) := by
  refine ⟨inferInstance, 1, zero_lt_one, ?_⟩
  simp [LocallyFiniteComplexMeasure.totalVariation_zero]

/-- The unit Dirac mass at `1 ∈ ℝ` is a nontrivial generalized fractal harp. -/
theorem isGeneralizedFractalHarp_dirac_one :
    IsGeneralizedFractalHarp (LocallyFiniteComplexMeasure.ofMeasure (Measure.dirac (1 : ℝ))) := by
  refine ⟨inferInstance, 1, zero_lt_one, ?_⟩
  rw [LocallyFiniteComplexMeasure.totalVariation_ofMeasure]
  rw [Measure.dirac_apply' (1 : ℝ) measurableSet_Iio]
  simp

/-- Sharpness witness: the infinite-mass Dirac measure `(⊤ : ℝ≥0∞) • Measure.dirac 1` has
vanishing total variation on `(-∞, 1)`, yet fails `IsGeneralizedFractalHarp` because it is not
locally finite at `1`. -/
example :
    ¬ IsGeneralizedFractalHarp
      (LocallyFiniteComplexMeasure.ofMeasure ((⊤ : ℝ≥0∞) • Measure.dirac (1 : ℝ))) := by
  let μ : Measure ℝ := (⊤ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let η : LocallyFiniteComplexMeasure ℝ := LocallyFiniteComplexMeasure.ofMeasure μ
  have _ : η.totalVariation (Set.Iio 1) = 0 := by
    have hle : η.totalVariation (Set.Iio 1) ≤ η.dominatingMeasure (Set.Iio 1) :=
      Measure.le_iff.mp (LocallyFiniteComplexMeasure.totalVariation_le_dominatingMeasure η)
        (Set.Iio 1) measurableSet_Iio
    have hdom : η.dominatingMeasure (Set.Iio 1) = 0 := by
      rw [LocallyFiniteComplexMeasure.dominatingMeasure_def]
      simp [η, μ, Measure.dirac_apply' (1 : ℝ) measurableSet_Iio]
    exact le_zero_iff.mp (hle.trans_eq hdom)
  intro h
  have : IsLocallyFiniteMeasure μ := by
    simpa [η, LocallyFiniteComplexMeasure.ofMeasure_rePos] using h.1.rePos_locallyFinite
  obtain ⟨U, hmem, _, hUtop⟩ := μ.exists_isOpen_measure_lt_top (1 : ℝ)
  have hμU : μ U = ⊤ := by
    simp [μ, smul_apply, Measure.dirac_apply_of_mem hmem]
  exact hUtop.ne hμU

/-! ### 2. Relative fractal drums -/

/-- A pair `(X, Ω)` of subsets of `EuclideanSpace ℝ (Fin N)` is a *relative fractal drum* if `Ω`
is open with finite Lebesgue measure and `Ω` is contained in the `δ`-thickening of `X` for some
`δ > 0`. -/
def IsRelativeFractalDrum {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsOpen Ω ∧ volume Ω < ⊤ ∧ ∃ δ : ℝ, 0 < δ ∧ Ω ⊆ Metric.thickening δ X

/-- Characterization of `IsRelativeFractalDrum`. -/
theorem isRelativeFractalDrum_iff {N : ℕ} {X Ω : Set (EuclideanSpace ℝ (Fin N))} :
    IsRelativeFractalDrum X Ω ↔
      IsOpen Ω ∧ volume Ω < ⊤ ∧ ∃ δ : ℝ, 0 < δ ∧ Ω ⊆ Metric.thickening δ X := by rfl

/-- The ambient set `Ω` of a relative fractal drum `(X, Ω)` is open. -/
theorem IsRelativeFractalDrum.isOpen {N : ℕ} {X Ω : Set (EuclideanSpace ℝ (Fin N))}
    (h : IsRelativeFractalDrum X Ω) : IsOpen Ω :=
  h.1

/-- The ambient set `Ω` of a relative fractal drum `(X, Ω)` has finite Lebesgue measure. -/
theorem IsRelativeFractalDrum.volume_lt_top {N : ℕ} {X Ω : Set (EuclideanSpace ℝ (Fin N))}
    (h : IsRelativeFractalDrum X Ω) : volume Ω < ⊤ :=
  h.2.1

/-- In a relative fractal drum `(X, Ω)`, the ambient open set `Ω` lies inside some positive
thickening of `X`. -/
theorem IsRelativeFractalDrum.exists_subset_thickening {N : ℕ}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsRelativeFractalDrum X Ω) :
    ∃ δ : ℝ, 0 < δ ∧ Ω ⊆ Metric.thickening δ X :=
  h.2.2

/-- If `(X, Ω)` is a relative fractal drum and `Ω` is nonempty, then `X` is nonempty. -/
theorem IsRelativeFractalDrum.nonempty_left {N : ℕ} {X Ω : Set (EuclideanSpace ℝ (Fin N))}
    (h : IsRelativeFractalDrum X Ω) (hΩ : Ω.Nonempty) : X.Nonempty := by
  obtain ⟨δ, _, hsub⟩ := h.exists_subset_thickening
  obtain ⟨y, hy⟩ := hΩ
  obtain ⟨x, hx, _⟩ := Metric.mem_thickening_iff.mp (hsub hy)
  exact ⟨x, hx⟩

/-- Every nonempty bounded open subset `Ω ⊆ ℝ^N` with `0 < N` has a nonempty topological
frontier. -/
theorem frontier_nonempty_of_isOpen_of_isBounded {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra hfr
  rw [Set.not_nonempty_iff_eq_empty] at hfr
  have hclosed : IsClosed Ω := frontier_subset_iff_isClosed.mp (hfr ▸ Set.empty_subset _)
  have hclop : IsClopen Ω := ⟨hclosed, hopen⟩
  have huniv : Ω = Set.univ := hclop.eq_univ hne
  obtain ⟨r, hr⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  let i₀ : Fin N := ⟨0, hN⟩
  let v : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ (max r 0 + 1)
  have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r :=
    hr (huniv.symm ▸ Set.mem_univ v)
  have hv_lt : ‖v‖ < r := by
    simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hv_ge : max r 0 + 1 ≤ ‖v‖ := by
    have h1 := PiLp.norm_apply_le v i₀
    simp only [v, EuclideanSpace.single, PiLp.single_apply, ite_true, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  linarith [le_max_left r 0]

/-- Every bounded open set `Ω ⊆ ℝ^N` that is either empty or has nonempty frontier forms a
relative fractal drum `(∂Ω, Ω)` with its topological frontier. -/
theorem isRelativeFractalDrum_frontier_of_isBounded {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hfr : Ω = ∅ ∨ (frontier Ω).Nonempty) :
    IsRelativeFractalDrum (frontier Ω) Ω := by
  rcases hfr with rfl | ⟨y₀, hy₀⟩
  · exact ⟨hopen, by simp, 1, zero_lt_one, Set.empty_subset _⟩
  · obtain ⟨r, hr⟩ := hbdd.subset_ball y₀
    refine ⟨hopen, hbdd.measure_lt_top, max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1),
      fun x hx ↦ ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨y₀, hy₀, lt_of_lt_of_le (Metric.mem_ball.mp (hr hx)) (le_max_left r 1)⟩

/-- In positive dimension `0 < N`, every bounded open set `Ω ⊆ ℝ^N` forms a relative fractal
drum `(∂Ω, Ω)` with its topological frontier. -/
theorem isRelativeFractalDrum_frontier_of_isBounded_of_pos {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    IsRelativeFractalDrum (frontier Ω) Ω := by
  by_cases hne : Ω.Nonempty
  · exact isRelativeFractalDrum_frontier_of_isBounded hopen hbdd
      (Or.inr (frontier_nonempty_of_isOpen_of_isBounded hN hopen hbdd hne))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact isRelativeFractalDrum_frontier_of_isBounded hopen hbdd (Or.inl hne)

/-- The unit open ball in `ℝ^N` (`0 < N`) together with its boundary sphere forms a relative
fractal drum. -/
theorem isRelativeFractalDrum_frontier_unitBall (N : ℕ) (hN : 0 < N) :
    IsRelativeFractalDrum
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  isRelativeFractalDrum_frontier_of_isBounded_of_pos hN Metric.isOpen_ball Metric.isBounded_ball

/-- Sharpness witness: `(∅, B(0, 1))` in `ℝ^1` is not a relative fractal drum because `B(0, 1)`
is nonempty and cannot lie in any thickening of `∅`. -/
example : ¬ IsRelativeFractalDrum (∅ : Set (EuclideanSpace ℝ (Fin 1))) (Metric.ball 0 1) := by
  intro h
  obtain ⟨δ, _, hsub⟩ := h.2.2
  have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.thickening δ (∅ : Set _) :=
    hsub (Metric.mem_ball_self zero_lt_one)
  simp [Metric.thickening_empty] at hmem

/-- Sharpness witness: in `N = 0`, `B(0, 1) = Set.univ` has empty frontier, so
`(∂B(0, 1), B(0, 1))` fails `IsRelativeFractalDrum`. -/
example :
    ¬ IsRelativeFractalDrum
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  intro h
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
    ext x
    simp [Subsingleton.elim x 0]
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) = ∅ := by
    rw [hball, frontier_univ]
  obtain ⟨δ, _, hsub⟩ := h.2.2
  rw [hfr, Metric.thickening_empty] at hsub
  exact hsub (Metric.mem_ball_self zero_lt_one)

/-! ### 3. Tube functions and relative tube functions -/

/-- The tube function `t ↦ |X_t|` of a subset `X ⊆ ℝ^N`, giving the real-valued Lebesgue measure
of the `t`-thickening `Metric.thickening t X`. Note that `ENNReal.toReal` maps infinite Lebesgue
measure `⊤` to `0` (as occurs on unbounded sets for `0 < N` and `0 < t`). -/
noncomputable def tubeFunction {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) : ℝ :=
  (volume (Metric.thickening t X)).toReal

/-- Pointwise evaluation of `tubeFunction`. -/
theorem tubeFunction_apply {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    tubeFunction X t = (volume (Metric.thickening t X)).toReal := by rfl

/-- The tube function is everywhere non-negative. -/
theorem tubeFunction_nonneg {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    0 ≤ tubeFunction X t :=
  ENNReal.toReal_nonneg

/-- Whenever `Metric.thickening t X` has finite Lebesgue measure, `tubeFunction X` is monotone on
`(-∞, t]`. -/
theorem tubeFunction_mono {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {s t : ℝ}
    (ht : volume (Metric.thickening t X) < ⊤) (hst : s ≤ t) :
    tubeFunction X s ≤ tubeFunction X t :=
  ENNReal.toReal_mono ht.ne (measure_mono (Metric.thickening_mono hst X))

/-- For any bounded subset `X ⊆ ℝ^N`, the tube function `tubeFunction X` is monotone in the
radius `t`. -/
theorem tubeFunction_mono_of_isBounded {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    (hX : Bornology.IsBounded X) {s t : ℝ} (hst : s ≤ t) :
    tubeFunction X s ≤ tubeFunction X t := by
  obtain ⟨r, hr⟩ := hX.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  have hsub : Metric.thickening t X ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (max r 0 + max t 0 + 1) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Metric.mem_thickening_iff.mp hy
    have hxball : dist x 0 < r := Metric.mem_ball.mp (hr hx)
    rw [Metric.mem_ball]
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ < t + r := add_lt_add hyx hxball
      _ ≤ max r 0 + max t 0 :=
        (add_le_add (le_max_left t 0) (le_max_left r 0)).trans_eq (add_comm _ _)
      _ < max r 0 + max t 0 + 1 := lt_add_one _
  have hfin : volume (Metric.thickening t X) < ⊤ :=
    (Metric.isBounded_ball.subset hsub).measure_lt_top
  exact tubeFunction_mono hfin hst

/-- The tube function of the empty set vanishes identically. -/
@[simp]
theorem tubeFunction_empty {N : ℕ} (t : ℝ) :
    tubeFunction (∅ : Set (EuclideanSpace ℝ (Fin N))) t = 0 := by
  rw [tubeFunction_apply, Metric.thickening_empty, measure_empty, ENNReal.toReal_zero]

/-- The tube function vanishes at non-positive radii. -/
theorem tubeFunction_of_nonpos {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) {t : ℝ} (ht : t ≤ 0) :
    tubeFunction X t = 0 := by
  rw [tubeFunction_apply, Metric.thickening_of_nonpos ht, measure_empty, ENNReal.toReal_zero]

/-- The relative tube function `t ↦ |X_t ∩ Ω|` of a pair `(X, Ω)` in `ℝ^N`, giving the
real-valued Lebesgue measure of `Metric.thickening t X ∩ Ω`. Note that `ENNReal.toReal` maps
infinite Lebesgue measure `⊤` to `0` (as occurs on unbounded sets when `Ω` has infinite measure,
whereas relative fractal drums satisfy `volume Ω < ⊤`). -/
noncomputable def relTubeFunction {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) : ℝ :=
  (volume (Metric.thickening t X ∩ Ω)).toReal

/-- Pointwise evaluation of `relTubeFunction`. -/
theorem relTubeFunction_apply {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    relTubeFunction X Ω t = (volume (Metric.thickening t X ∩ Ω)).toReal := by rfl

/-- The relative tube function is everywhere non-negative. -/
theorem relTubeFunction_nonneg {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    0 ≤ relTubeFunction X Ω t :=
  ENNReal.toReal_nonneg

/-- When `Ω` has finite Lebesgue measure, the relative tube function is bounded above by the
measure of `Ω`. -/
theorem relTubeFunction_le_volume {N : ℕ} {X Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : volume Ω < ⊤) (t : ℝ) :
    relTubeFunction X Ω t ≤ (volume Ω).toReal := by
  rw [relTubeFunction_apply]
  exact ENNReal.toReal_mono hΩ.ne (measure_mono Set.inter_subset_right)

/-- When `Ω` has finite Lebesgue measure, the relative tube function is monotone in the radius
`t`. -/
theorem relTubeFunction_mono {N : ℕ} {X Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : volume Ω < ⊤) {s t : ℝ} (hst : s ≤ t) :
    relTubeFunction X Ω s ≤ relTubeFunction X Ω t := by
  rw [relTubeFunction_apply, relTubeFunction_apply]
  have hfin : volume (Metric.thickening t X ∩ Ω) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hΩ).ne
  refine ENNReal.toReal_mono hfin (measure_mono ?_)
  exact Set.inter_subset_inter_left Ω (Metric.thickening_mono hst X)

/-- The relative tube function with empty first set vanishes identically. -/
@[simp]
theorem relTubeFunction_empty_left {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    relTubeFunction (∅ : Set (EuclideanSpace ℝ (Fin N))) Ω t = 0 := by
  rw [relTubeFunction_apply, Metric.thickening_empty, Set.empty_inter, measure_empty,
    ENNReal.toReal_zero]

/-- The relative tube function with empty ambient set vanishes identically. -/
@[simp]
theorem relTubeFunction_empty_right {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    relTubeFunction X (∅ : Set (EuclideanSpace ℝ (Fin N))) t = 0 := by
  rw [relTubeFunction_apply, Set.inter_empty, measure_empty, ENNReal.toReal_zero]

/-- The relative tube function vanishes at non-positive radii. -/
theorem relTubeFunction_of_nonpos {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N)))
    {t : ℝ} (ht : t ≤ 0) :
    relTubeFunction X Ω t = 0 := by
  rw [relTubeFunction_apply, Metric.thickening_of_nonpos ht, Set.empty_inter, measure_empty,
    ENNReal.toReal_zero]

/-! ### 4. Minkowski content and dimension of subsets of Euclidean space -/

/-- The upper `t`-dimensional Minkowski content of a subset `X ⊆ ℝ^N`, defined as
`limsup_{ε → 0⁺} ε^{t - N} |X_ε|` in `ℝ≥0∞`. -/
noncomputable def upperMinkowskiContentSet {N : ℕ} (t : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  Filter.limsup
    (fun ε : ℝ ↦ ENNReal.ofReal (ε ^ (t - (N : ℝ))) * volume (Metric.thickening ε X))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `upperMinkowskiContentSet`. -/
theorem upperMinkowskiContentSet_def {N : ℕ} (t : ℝ) (X : Set (EuclideanSpace ℝ (Fin N))) :
    upperMinkowskiContentSet t X =
      Filter.limsup
        (fun ε : ℝ ↦ ENNReal.ofReal (ε ^ (t - (N : ℝ))) * volume (Metric.thickening ε X))
        (nhdsWithin 0 (Set.Ioi 0)) := by rfl

/-- The lower `t`-dimensional Minkowski content of a subset `X ⊆ ℝ^N`, defined as
`liminf_{ε → 0⁺} ε^{t - N} |X_ε|` in `ℝ≥0∞`. -/
noncomputable def lowerMinkowskiContentSet {N : ℕ} (t : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  Filter.liminf
    (fun ε : ℝ ↦ ENNReal.ofReal (ε ^ (t - (N : ℝ))) * volume (Metric.thickening ε X))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `lowerMinkowskiContentSet`. -/
theorem lowerMinkowskiContentSet_def {N : ℕ} (t : ℝ) (X : Set (EuclideanSpace ℝ (Fin N))) :
    lowerMinkowskiContentSet t X =
      Filter.liminf
        (fun ε : ℝ ↦ ENNReal.ofReal (ε ^ (t - (N : ℝ))) * volume (Metric.thickening ε X))
        (nhdsWithin 0 (Set.Ioi 0)) := by rfl

/-- The upper Minkowski (box) dimension of a subset `X ⊆ ℝ^N`, defined as the infimum of
non-negative exponents `s` for which the upper `s`-dimensional Minkowski content is finite. -/
noncomputable def upperMinkowskiDimSet {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧ upperMinkowskiContentSet s X < ⊤}

/-- Definitional unfolding of `upperMinkowskiDimSet`. -/
theorem upperMinkowskiDimSet_def {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) :
    upperMinkowskiDimSet X =
      sInf {t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧
        upperMinkowskiContentSet s X < ⊤} := by rfl

/-- The lower Minkowski (box) dimension of a subset `X ⊆ ℝ^N`, defined as the infimum of
non-negative exponents `s` for which the lower `s`-dimensional Minkowski content is finite. -/
noncomputable def lowerMinkowskiDimSet {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧ lowerMinkowskiContentSet s X < ⊤}

/-- Definitional unfolding of `lowerMinkowskiDimSet`. -/
theorem lowerMinkowskiDimSet_def {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) :
    lowerMinkowskiDimSet X =
      sInf {t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧
        lowerMinkowskiContentSet s X < ⊤} := by rfl

/-- For every exponent `t` and set `X ⊆ ℝ^N`, the lower Minkowski content does not exceed the
upper Minkowski content. -/
theorem lowerMinkowskiContentSet_le_upperMinkowskiContentSet {N : ℕ} (t : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin N))) :
    lowerMinkowskiContentSet t X ≤ upperMinkowskiContentSet t X := by
  rw [lowerMinkowskiContentSet_def, upperMinkowskiContentSet_def]
  exact Filter.liminf_le_limsup

/-- Upper Minkowski content is monotone with respect to set inclusion. -/
theorem upperMinkowskiContentSet_mono {N : ℕ} (t : ℝ)
    {X Y : Set (EuclideanSpace ℝ (Fin N))} (hXY : X ⊆ Y) :
    upperMinkowskiContentSet t X ≤ upperMinkowskiContentSet t Y := by
  rw [upperMinkowskiContentSet_def, upperMinkowskiContentSet_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun ε ↦ ?_)
  gcongr
  exact Metric.thickening_subset_of_subset ε hXY

/-- Lower Minkowski content is monotone with respect to set inclusion. -/
theorem lowerMinkowskiContentSet_mono {N : ℕ} (t : ℝ)
    {X Y : Set (EuclideanSpace ℝ (Fin N))} (hXY : X ⊆ Y) :
    lowerMinkowskiContentSet t X ≤ lowerMinkowskiContentSet t Y := by
  rw [lowerMinkowskiContentSet_def, lowerMinkowskiContentSet_def]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun ε ↦ ?_)
  gcongr
  exact Metric.thickening_subset_of_subset ε hXY

/-- The upper `t`-dimensional Minkowski content of the empty set is `0`. -/
@[simp]
theorem upperMinkowskiContentSet_empty {N : ℕ} (t : ℝ) :
    upperMinkowskiContentSet t (∅ : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
  rw [upperMinkowskiContentSet_def]
  simp [Metric.thickening_empty]

/-- The lower `t`-dimensional Minkowski content of the empty set is `0`. -/
@[simp]
theorem lowerMinkowskiContentSet_empty {N : ℕ} (t : ℝ) :
    lowerMinkowskiContentSet t (∅ : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
  rw [lowerMinkowskiContentSet_def]
  simp [Metric.thickening_empty]

/-- The lower Minkowski dimension of any subset `X ⊆ ℝ^N` is at most its upper Minkowski
dimension. -/
theorem lowerMinkowskiDimSet_le_upperMinkowskiDimSet {N : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin N))) :
    lowerMinkowskiDimSet X ≤ upperMinkowskiDimSet X := by
  rw [lowerMinkowskiDimSet_def, upperMinkowskiDimSet_def]
  refine sInf_le_sInf fun t ht ↦ ?_
  rcases ht with ⟨s, hs0, rfl, hfin⟩
  exact ⟨s, hs0, rfl,
    lt_of_le_of_lt (lowerMinkowskiContentSet_le_upperMinkowskiContentSet s X) hfin⟩

/-- Upper Minkowski dimension is monotone with respect to set inclusion. -/
theorem upperMinkowskiDimSet_mono {N : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin N))} (hXY : X ⊆ Y) :
    upperMinkowskiDimSet X ≤ upperMinkowskiDimSet Y := by
  rw [upperMinkowskiDimSet_def, upperMinkowskiDimSet_def]
  refine sInf_le_sInf fun t ht ↦ ?_
  rcases ht with ⟨s, hs0, rfl, hfin⟩
  exact ⟨s, hs0, rfl, lt_of_le_of_lt (upperMinkowskiContentSet_mono s hXY) hfin⟩

/-- Lower Minkowski dimension is monotone with respect to set inclusion. -/
theorem lowerMinkowskiDimSet_mono {N : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin N))} (hXY : X ⊆ Y) :
    lowerMinkowskiDimSet X ≤ lowerMinkowskiDimSet Y := by
  rw [lowerMinkowskiDimSet_def, lowerMinkowskiDimSet_def]
  refine sInf_le_sInf fun t ht ↦ ?_
  rcases ht with ⟨s, hs0, rfl, hfin⟩
  exact ⟨s, hs0, rfl, lt_of_le_of_lt (lowerMinkowskiContentSet_mono s hXY) hfin⟩

/-- The upper Minkowski dimension of the empty set is `0`. -/
@[simp]
theorem upperMinkowskiDimSet_empty {N : ℕ} :
    upperMinkowskiDimSet (∅ : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [upperMinkowskiDimSet_def]
  exact sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero.symm, by simp⟩

/-- The lower Minkowski dimension of the empty set is `0`. -/
@[simp]
theorem lowerMinkowskiDimSet_empty {N : ℕ} :
    lowerMinkowskiDimSet (∅ : Set (EuclideanSpace ℝ (Fin N))) = 0 :=
  le_antisymm
    ((lowerMinkowskiDimSet_le_upperMinkowskiDimSet _).trans upperMinkowskiDimSet_empty.le)
    zero_le

/-! ### 5. Relative tube zeta functions and complex dimensions -/

/-- The relative tube zeta function of `(X, Ω)` in `ℝ^N` with truncation parameter `δ`, defined
as the truncated Mellin transform over `(0, δ]` of `t ↦ t^{-N} |X_t ∩ Ω|`. -/
noncomputable def relTubeZeta {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N))) (δ : ℝ) (s : ℂ) :
    ℂ :=
  truncatedMellin 0 δ
    (fun t : ℝ ↦ (((t ^ (-(N : ℝ))) * relTubeFunction X Ω t : ℝ) : ℂ)) s

/-- Pointwise evaluation of `relTubeZeta`. -/
theorem relTubeZeta_apply {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N))) (δ : ℝ) (s : ℂ) :
    relTubeZeta X Ω δ s =
      truncatedMellin 0 δ
        (fun t : ℝ ↦ (((t ^ (-(N : ℝ))) * relTubeFunction X Ω t : ℝ) : ℂ)) s := by rfl

/-- The partial (annularly truncated) relative tube zeta function of `(X, Ω)` in `ℝ^N` over
`(δ₁, δ₂]`, defined via `truncatedMellin δ₁ δ₂`. -/
noncomputable def partialRelTubeZeta {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N)))
    (δ₁ δ₂ : ℝ) (s : ℂ) : ℂ :=
  truncatedMellin δ₁ δ₂
    (fun t : ℝ ↦ (((t ^ (-(N : ℝ))) * relTubeFunction X Ω t : ℝ) : ℂ)) s

/-- Pointwise evaluation of `partialRelTubeZeta`. -/
theorem partialRelTubeZeta_apply {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N)))
    (δ₁ δ₂ : ℝ) (s : ℂ) :
    partialRelTubeZeta X Ω δ₁ δ₂ s =
      truncatedMellin δ₁ δ₂
        (fun t : ℝ ↦ (((t ^ (-(N : ℝ))) * relTubeFunction X Ω t : ℝ) : ℂ)) s := by rfl

/-- The relative tube zeta function is the special case `δ₁ = 0` of `partialRelTubeZeta`. -/
theorem relTubeZeta_eq_partialRelTubeZeta {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N)))
    (δ : ℝ) (s : ℂ) :
    relTubeZeta X Ω δ s = partialRelTubeZeta X Ω 0 δ s := by rfl

/-- The relative tube zeta function vanishes when the first set is empty. -/
@[simp]
theorem relTubeZeta_empty_left {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (δ : ℝ) (s : ℂ) :
    relTubeZeta (∅ : Set (EuclideanSpace ℝ (Fin N))) Ω δ s = 0 := by
  rw [relTubeZeta_apply]
  simp

/-- The relative tube zeta function vanishes when the ambient set is empty. -/
@[simp]
theorem relTubeZeta_empty_right {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (δ : ℝ) (s : ℂ) :
    relTubeZeta X (∅ : Set (EuclideanSpace ℝ (Fin N))) δ s = 0 := by
  rw [relTubeZeta_apply]
  simp

/-- The partial relative tube zeta function vanishes whenever `δ₂ ≤ δ₁`. -/
theorem partialRelTubeZeta_eq_zero_of_le {N : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin N)))
    {δ₁ δ₂ : ℝ} (h : δ₂ ≤ δ₁) (s : ℂ) :
    partialRelTubeZeta X Ω δ₁ δ₂ s = 0 := by
  rw [partialRelTubeZeta_apply]
  exact truncatedMellin_eq_zero_of_le h _ s

/-- The set of *complex dimensions* (poles, i.e., points of negative meromorphic order) of a
complex function `f : ℂ → ℂ` inside a window `W ⊆ ℂ`. -/
def complexDimensions (f : ℂ → ℂ) (W : Set ℂ) : Set ℂ :=
  {w ∈ W | meromorphicOrderAt f w < 0}

/-- Definitional unfolding of `complexDimensions`. -/
theorem complexDimensions_def (f : ℂ → ℂ) (W : Set ℂ) :
    complexDimensions f W = {w ∈ W | meromorphicOrderAt f w < 0} := by rfl

/-- Membership characterization of `complexDimensions`. -/
@[simp]
theorem mem_complexDimensions {f : ℂ → ℂ} {W : Set ℂ} {w : ℂ} :
    w ∈ complexDimensions f W ↔ w ∈ W ∧ meromorphicOrderAt f w < 0 := by rfl

/-- The set of complex dimensions is monotone with respect to the window `W`. -/
theorem complexDimensions_mono (f : ℂ → ℂ) {W₁ W₂ : Set ℂ} (hW : W₁ ⊆ W₂) :
    complexDimensions f W₁ ⊆ complexDimensions f W₂ :=
  fun _ hw ↦ ⟨hW hw.1, hw.2⟩

/-- A function analytic at every point of `W` has no complex dimensions in `W`. -/
theorem complexDimensions_eq_empty_of_analyticOnNhd {f : ℂ → ℂ} {W : Set ℂ}
    (hf : AnalyticOnNhd ℂ f W) :
    complexDimensions f W = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  exact not_lt.mpr (hf w hw.1).meromorphicOrderAt_nonneg hw.2

/-- Two meromorphic continuations on a preconnected set `U` that agree on a punctured neighborhood
of a point `s₀ ∈ U` have identical complex dimensions inside any window `W ⊆ U`. -/
theorem complexDimensions_eq_of_eventuallyEq_of_isPreconnected {Z₁ Z₂ : ℂ → ℂ}
    {U W : Set ℂ} (hU : IsPreconnected U) (hWU : W ⊆ U)
    (hZ₁ : MeromorphicOn Z₁ U) (hZ₂ : MeromorphicOn Z₂ U)
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) (heq : Z₁ =ᶠ[𝓝[≠] s₀] Z₂) :
    complexDimensions Z₁ W = complexDimensions Z₂ W := by
  have hdiff : MeromorphicOn (Z₁ - Z₂) U := hZ₁.sub hZ₂
  have htop₀ : meromorphicOrderAt (Z₁ - Z₂) s₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [heq] with z hz
    simp [hz]
  ext w
  simp only [mem_complexDimensions]
  constructor
  · rintro ⟨hw, hord⟩
    have htopw : meromorphicOrderAt (Z₁ - Z₂) w = ⊤ :=
      hdiff.meromorphicOrderAt_eq_top_of_isPreconnected hU hs₀ (hWU hw) htop₀
    have heqw : Z₁ =ᶠ[𝓝[≠] w] Z₂ := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp htopw] with z hz
      exact sub_eq_zero.mp hz
    exact ⟨hw, meromorphicOrderAt_congr heqw ▸ hord⟩
  · rintro ⟨hw, hord⟩
    have htopw : meromorphicOrderAt (Z₁ - Z₂) w = ⊤ :=
      hdiff.meromorphicOrderAt_eq_top_of_isPreconnected hU hs₀ (hWU hw) htop₀
    have heqw : Z₁ =ᶠ[𝓝[≠] w] Z₂ := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp htopw] with z hz
      exact sub_eq_zero.mp hz
    exact ⟨hw, (meromorphicOrderAt_congr heqw).symm ▸ hord⟩

/-- Two meromorphic continuations on a preconnected open set `U` that agree on its nonempty
intersection with an open set `V` have identical complex dimensions inside any window `W ⊆ U`. -/
theorem complexDimensions_eq_of_eqOn_isOpen {Z₁ Z₂ : ℂ → ℂ} {U V W : Set ℂ}
    (hUo : IsOpen U) (hU : IsPreconnected U) (hV : IsOpen V) (hWU : W ⊆ U)
    (hne : (U ∩ V).Nonempty) (hZ₁ : MeromorphicOn Z₁ U) (hZ₂ : MeromorphicOn Z₂ U)
    (heq : ∀ s ∈ U ∩ V, Z₁ s = Z₂ s) :
    complexDimensions Z₁ W = complexDimensions Z₂ W := by
  rcases hne with ⟨s₀, hs₀⟩
  have hnhds : U ∩ V ∈ 𝓝[≠] s₀ := mem_nhdsWithin_of_mem_nhds ((hUo.inter hV).mem_nhds hs₀)
  refine complexDimensions_eq_of_eventuallyEq_of_isPreconnected hU hWU hZ₁ hZ₂ hs₀.1 ?_
  filter_upwards [hnhds] with s hs
  exact heq s hs

/-! ### 6. Osculating sets and osculant fractal drums -/

/-- A subset `Ω ⊆ ℝ^N` is an *osculating set* for a family of maps `w : ι → ℝ^N → ℝ^N` and a set
`X ⊆ ℝ^N` if `Ω` is open and nonempty, invariant under each `w i`, has pairwise disjoint images
`w i '' Ω`, and satisfies the local distance identity `d(y, X) = d(y, w_i(X))` for every
`y ∈ w_i(Ω)`. -/
def IsOsculatingSet {N : ℕ} {ι : Type*}
    (w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsOpen Ω ∧
    Ω.Nonempty ∧
    (∀ i : ι, w i '' Ω ⊆ Ω) ∧
    Pairwise (fun i j : ι ↦ Disjoint (w i '' Ω) (w j '' Ω)) ∧
    ∀ (i : ι), ∀ y ∈ w i '' Ω, Metric.infDist y X = Metric.infDist y (w i '' X)

/-- Characterization of `IsOsculatingSet`. -/
theorem isOsculatingSet_iff {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} :
    IsOsculatingSet w X Ω ↔
      IsOpen Ω ∧
        Ω.Nonempty ∧
        (∀ i : ι, w i '' Ω ⊆ Ω) ∧
        Pairwise (fun i j : ι ↦ Disjoint (w i '' Ω) (w j '' Ω)) ∧
        ∀ (i : ι), ∀ y ∈ w i '' Ω, Metric.infDist y X = Metric.infDist y (w i '' X) := by rfl

/-- An osculating set `Ω` is open. -/
theorem IsOsculatingSet.isOpen {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculatingSet w X Ω) :
    IsOpen Ω :=
  h.1

/-- An osculating set `Ω` is nonempty. -/
theorem IsOsculatingSet.nonempty {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculatingSet w X Ω) :
    Ω.Nonempty :=
  h.2.1

/-- Each map in the IFS sends an osculating set into itself. -/
theorem IsOsculatingSet.image_subset {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculatingSet w X Ω) (i : ι) :
    w i '' Ω ⊆ Ω :=
  h.2.2.1 i

/-- Distinct maps in the IFS send an osculating set to disjoint images. -/
theorem IsOsculatingSet.pairwise_disjoint {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculatingSet w X Ω) :
    Pairwise (fun i j : ι ↦ Disjoint (w i '' Ω) (w j '' Ω)) :=
  h.2.2.2.1

/-- Inside each image `w i '' Ω`, the distance to `X` coincides with the distance to `w i '' X`. -/
theorem IsOsculatingSet.infDist_eq {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculatingSet w X Ω)
    (i : ι) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ w i '' Ω) :
    Metric.infDist y X = Metric.infDist y (w i '' X) :=
  h.2.2.2.2 i y hy

/-- Every bounded osculating set witnesses the open set condition `Dynamics.SatisfiesOSC`. -/
theorem IsOsculatingSet.satisfiesOSC_of_isBounded {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculatingSet w X Ω)
    (hbdd : Bornology.IsBounded Ω) :
    Dynamics.SatisfiesOSC w := by
  rw [Dynamics.satisfiesOSC_iff]
  exact ⟨Ω, h.isOpen, hbdd, h.nonempty, h.image_subset, h.pairwise_disjoint⟩

/-- A pair `(X, Ω)` is an *osculant fractal drum* for `w` if it is simultaneously a relative
fractal drum and `Ω` is an osculating set for `(w, X)`. -/
def IsOsculantFractalDrum {N : ℕ} {ι : Type*}
    (w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsRelativeFractalDrum X Ω ∧ IsOsculatingSet w X Ω

/-- Characterization of `IsOsculantFractalDrum`. -/
theorem isOsculantFractalDrum_iff {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} :
    IsOsculantFractalDrum w X Ω ↔ IsRelativeFractalDrum X Ω ∧ IsOsculatingSet w X Ω := by rfl

/-- Every osculant fractal drum is a relative fractal drum. -/
theorem IsOsculantFractalDrum.isRelativeFractalDrum {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculantFractalDrum w X Ω) :
    IsRelativeFractalDrum X Ω :=
  h.1

/-- The ambient open set of an osculant fractal drum is an osculating set. -/
theorem IsOsculantFractalDrum.isOsculatingSet {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculantFractalDrum w X Ω) :
    IsOsculatingSet w X Ω :=
  h.2

/-- A bounded osculant fractal drum witnesses the open set condition `Dynamics.SatisfiesOSC`. -/
theorem IsOsculantFractalDrum.satisfiesOSC_of_isBounded {N : ℕ} {ι : Type*}
    {w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {X Ω : Set (EuclideanSpace ℝ (Fin N))} (h : IsOsculantFractalDrum w X Ω)
    (hbdd : Bornology.IsBounded Ω) :
    Dynamics.SatisfiesOSC w :=
  h.isOsculatingSet.satisfiesOSC_of_isBounded hbdd

/-! ### 7. Cantor-set osculant fractal drum witness -/

/-- The standard middle-third Cantor iterated function system on `EuclideanSpace ℝ (Fin 1)`,
sending `x ↦ (1/3) x` for `i = 0` and `x ↦ (1/3) x + (2/3) e₀` for `i = 1`. -/
noncomputable def cantorEuclidIFS :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i x ↦ (1 / 3 : ℝ) • x + EuclideanSpace.single (0 : Fin 1) ((2 / 3 : ℝ) * (i : ℝ))

/-- Pointwise evaluation of `cantorEuclidIFS`. -/
theorem cantorEuclidIFS_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    cantorEuclidIFS i x =
      (1 / 3 : ℝ) • x + EuclideanSpace.single (0 : Fin 1) ((2 / 3 : ℝ) * (i : ℝ)) := by rfl

private theorem single_zero_apply (c : ℝ) :
    EuclideanSpace.single (0 : Fin 1) c 0 = c := by
  simp

private theorem dist_euclidFin1 (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Each branch of `cantorEuclidIFS` is a contracting similarity with ratio `1 / 3`. -/
theorem isContractingSimilarity_cantorEuclidIFS (i : Fin 2) :
    Dynamics.IsContractingSimilarity (1 / 3) (cantorEuclidIFS i) := by
  rw [Dynamics.isContractingSimilarity_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [cantorEuclidIFS_apply, cantorEuclidIFS_apply, dist_add_right, dist_smul₀]
  simp

/-- The middle-third Cantor IFS on `EuclideanSpace ℝ (Fin 1)` is hyperbolic. -/
theorem isHyperbolicIFS_cantorEuclidIFS :
    Dynamics.IsHyperbolicIFS cantorEuclidIFS :=
  Dynamics.isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_cantorEuclidIFS

private theorem cantorEuclidIFS_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    cantorEuclidIFS i x 0 = (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * (i : ℝ) := by
  rw [cantorEuclidIFS_apply]
  simp

private theorem cantorAttractor_subset_unitInterval :
    (isHyperbolicIFS_cantorEuclidIFS.attractor : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hne : ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}).Nonempty :=
    ⟨0, by simp⟩
  refine Dynamics.attractor_subset_of_mapsTo isHyperbolicIFS_cantorEuclidIFS hclosed hne ?_
  intro i x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [cantorEuclidIFS_coord]
  fin_cases i <;> simp <;> constructor <;> linarith

private theorem zero_mem_cantorAttractor :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈
      (isHyperbolicIFS_cantorEuclidIFS.attractor : Set (EuclideanSpace ℝ (Fin 1))) := by
  set K := isHyperbolicIFS_cantorEuclidIFS.attractor
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hmem : ∀ n : ℕ, (cantorEuclidIFS 0)^[n] x₀ ∈ (K : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Dynamics.image_attractor_subset isHyperbolicIFS_cantorEuclidIFS 0 ⟨_, ih, rfl⟩
  have hiter : ∀ n : ℕ, (cantorEuclidIFS 0)^[n] x₀ = ((1 / 3 : ℝ) ^ n) • x₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, cantorEuclidIFS_apply]
      simp [pow_succ', mul_smul]
  have htend :
      Tendsto (fun n : ℕ ↦ (cantorEuclidIFS 0)^[n] x₀) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [hiter] using hpow.smul_const x₀
  exact K.isCompact.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

private theorem one_mem_cantorAttractor :
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      (isHyperbolicIFS_cantorEuclidIFS.attractor : Set (EuclideanSpace ℝ (Fin 1))) := by
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set K := isHyperbolicIFS_cantorEuclidIFS.attractor
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hmem : ∀ n : ℕ, (cantorEuclidIFS 1)^[n] x₀ ∈ (K : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Dynamics.image_attractor_subset isHyperbolicIFS_cantorEuclidIFS 1 ⟨_, ih, rfl⟩
  have hsub : ∀ n : ℕ, (cantorEuclidIFS 1)^[n] x₀ - e₁ = ((1 / 3 : ℝ) ^ n) • (x₀ - e₁) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have hcoord : ((cantorEuclidIFS 1)^[n] x₀ - e₁) 0 =
          (((1 / 3 : ℝ) ^ n) • (x₀ - e₁)) 0 := congrArg (fun v ↦ v 0) ih
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e₁, single_zero_apply] at hcoord ⊢
      rw [Function.iterate_succ_apply', cantorEuclidIFS_coord]
      simp only [Fin.isValue, Fin.val_one, Nat.cast_one, mul_one]
      rw [pow_succ']
      linarith
  have htend : Tendsto (fun n : ℕ ↦ (cantorEuclidIFS 1)^[n] x₀) atTop (𝓝 e₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * ‖x₀ - e₁‖) atTop (𝓝 (0 * ‖x₀ - e₁‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    simp only [zero_mul] at hpow
    refine hpow.congr fun n ↦ ?_
    rw [hsub n, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact K.isCompact.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

private theorem infDist_union_eq_left {α : Type*} [PseudoMetricSpace α]
    {y : α} {A B : Set α} (hA : A.Nonempty)
    (hle : Metric.infDist y A ≤ Metric.infDist y B) :
    Metric.infDist y (A ∪ B) = Metric.infDist y A := by
  refine le_antisymm (Metric.infDist_le_infDist_of_subset Set.subset_union_left hA) ?_
  refine (Metric.le_infDist (hA.mono Set.subset_union_left)).mpr fun z hz ↦ ?_
  rcases hz with hzA | hzB
  · exact Metric.infDist_le_dist_of_mem hzA
  · exact hle.trans (Metric.infDist_le_dist_of_mem hzB)

/-- The middle-third Cantor attractor paired with the open unit interval `(0, 1)` in
`EuclideanSpace ℝ (Fin 1)` is a genuinely non-degenerate osculant fractal drum for
`cantorEuclidIFS`. -/
theorem isOsculantFractalDrum_cantorAttractor :
    IsOsculantFractalDrum cantorEuclidIFS
      (isHyperbolicIFS_cantorEuclidIFS.attractor : Set (EuclideanSpace ℝ (Fin 1)))
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} := by
  set X : Set (EuclideanSpace ℝ (Fin 1)) :=
    (isHyperbolicIFS_cantorEuclidIFS.attractor : Set (EuclideanSpace ℝ (Fin 1)))
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}
  have hopen : IsOpen Ω :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hbdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_euclidFin1]
    simp only [PiLp.zero_apply, sub_zero]
    rw [abs_of_pos hx.1]
    linarith [hx.2]
  have hXsub : X ⊆ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} :=
    cantorAttractor_subset_unitInterval
  have hXeq : X = cantorEuclidIFS 0 '' X ∪ cantorEuclidIFS 1 '' X := by
    have h : X = ⋃ i : Fin 2, cantorEuclidIFS i '' X :=
      (Dynamics.iUnion_image_attractor isHyperbolicIFS_cantorEuclidIFS).symm
    conv_lhs => rw [h]
    ext z
    simp [Fin.exists_fin_two]
  have h0X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := zero_mem_cantorAttractor
  have h1X : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ X := one_mem_cantorAttractor
  have hne0 : (cantorEuclidIFS 0 '' X).Nonempty := ⟨_, Set.mem_image_of_mem _ h0X⟩
  have hne1 : (cantorEuclidIFS 1 '' X).Nonempty := ⟨_, Set.mem_image_of_mem _ h0X⟩
  have hrfd : IsRelativeFractalDrum X Ω := by
    refine ⟨hopen, hbdd.measure_lt_top, 1, zero_lt_one, fun y hy ↦ ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨0, h0X, ?_⟩
    rw [dist_euclidFin1]
    simp only [PiLp.zero_apply, sub_zero]
    rw [abs_of_pos hy.1]
    exact hy.2
  have hosc : IsOsculatingSet cantorEuclidIFS X Ω := by
    refine ⟨hopen, ⟨EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ), by
      simp [Ω]; norm_num⟩, ?_, ?_, ?_⟩
    · rintro i _ ⟨x, hx, rfl⟩
      simp only [Ω, Set.mem_ofPred_eq] at hx ⊢
      rw [cantorEuclidIFS_coord]
      fin_cases i <;> simp <;> constructor <;> linarith
    · intro i j hij
      rw [Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hy⟩
      have hcoord := congrArg (fun v ↦ v 0) hy
      simp only [cantorEuclidIFS_coord] at hcoord
      simp only [Ω, Set.mem_ofPred_eq] at hx₁ hx₂
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · simp at hcoord; linarith
      · simp at hcoord; linarith
      · exact hij rfl
    · intro i y hy
      rcases hy with ⟨x, hx, rfl⟩
      simp only [Ω, Set.mem_ofPred_eq] at hx
      fin_cases i
      · dsimp only
        have hle : Metric.infDist (cantorEuclidIFS 0 x) (cantorEuclidIFS 0 '' X) ≤ 1 / 6 := by
          by_cases hhalf : x 0 ≤ 1 / 2
          · refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ h0X)).trans ?_
            rw [dist_euclidFin1, cantorEuclidIFS_coord, cantorEuclidIFS_coord]
            simp only [PiLp.zero_apply, Fin.isValue, Fin.val_zero, CharP.cast_eq_zero,
              mul_zero, add_zero, sub_zero]
            rw [abs_of_pos (by linarith)]
            linarith
          · refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ h1X)).trans ?_
            rw [dist_euclidFin1, cantorEuclidIFS_coord, cantorEuclidIFS_coord, single_zero_apply]
            simp only [Fin.isValue, Fin.val_zero, CharP.cast_eq_zero, mul_zero, add_zero]
            rw [abs_of_neg (by linarith)]
            linarith
        have hge : 1 / 3 ≤ Metric.infDist (cantorEuclidIFS 0 x) (cantorEuclidIFS 1 '' X) := by
          refine (Metric.le_infDist hne1).mpr ?_
          rintro z ⟨u, hu, rfl⟩
          have hu' := hXsub hu
          rw [dist_euclidFin1, cantorEuclidIFS_coord, cantorEuclidIFS_coord]
          simp only [Fin.isValue, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one,
            mul_zero, add_zero, mul_one]
          rw [abs_of_neg (by linarith [hx.2, hu'.1])]
          linarith [hx.2, hu'.1]
        conv_lhs => rw [hXeq]
        refine infDist_union_eq_left hne0 ?_
        change Metric.infDist (cantorEuclidIFS 0 x) (cantorEuclidIFS 0 '' X) ≤
          Metric.infDist (cantorEuclidIFS 0 x) (cantorEuclidIFS 1 '' X)
        linarith [hle, hge]
      · dsimp only
        have hle : Metric.infDist (cantorEuclidIFS 1 x) (cantorEuclidIFS 1 '' X) ≤ 1 / 6 := by
          by_cases hhalf : x 0 ≤ 1 / 2
          · refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ h0X)).trans ?_
            rw [dist_euclidFin1, cantorEuclidIFS_coord, cantorEuclidIFS_coord]
            simp only [PiLp.zero_apply, Fin.isValue, Fin.val_one, Nat.cast_one, mul_zero,
              zero_add, mul_one]
            rw [abs_of_pos (by linarith)]
            linarith
          · refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ h1X)).trans ?_
            rw [dist_euclidFin1, cantorEuclidIFS_coord, cantorEuclidIFS_coord, single_zero_apply]
            simp only [Fin.isValue, Fin.val_one, Nat.cast_one, mul_one]
            rw [abs_of_neg (by linarith)]
            linarith
        have hge : 1 / 3 ≤ Metric.infDist (cantorEuclidIFS 1 x) (cantorEuclidIFS 0 '' X) := by
          refine (Metric.le_infDist hne0).mpr ?_
          rintro z ⟨u, hu, rfl⟩
          have hu' := hXsub hu
          rw [dist_euclidFin1, cantorEuclidIFS_coord, cantorEuclidIFS_coord]
          simp only [Fin.isValue, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one,
            mul_zero, add_zero, mul_one]
          rw [abs_of_pos (by linarith [hx.1, hu'.2])]
          linarith [hx.1, hu'.2]
        conv_lhs => rw [hXeq, Set.union_comm]
        refine infDist_union_eq_left hne1 ?_
        change Metric.infDist (cantorEuclidIFS 1 x) (cantorEuclidIFS 1 '' X) ≤
          Metric.infDist (cantorEuclidIFS 1 x) (cantorEuclidIFS 0 '' X)
        linarith [hle, hge]
  exact ⟨hrfd, hosc⟩

/-- Non-vacuity of `IsOsculantFractalDrum`: there exists a hyperbolic IFS of contracting
similarities on `EuclideanSpace ℝ (Fin 1)` admitting an osculant fractal drum. -/
theorem exists_isOsculantFractalDrum :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (X Ω : Set (EuclideanSpace ℝ (Fin 1))),
      Dynamics.IsHyperbolicIFS w ∧ IsOsculantFractalDrum w X Ω :=
  ⟨cantorEuclidIFS, _, _, isHyperbolicIFS_cantorEuclidIFS, isOsculantFractalDrum_cantorAttractor⟩

end PaperLib.MeasureTheory
