module

public import PaperLib.Analysis.FunctionSpace.WeightedOscillation
public import PaperLib.MeasureTheory.Measure.WeightedTotalVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parabolic Domain Cylinders, Weighted Function Spaces, Duality, and Radial Cutoffs

This module provides reusable analytical infrastructure for nonlocal parabolic PDEs on normed and
real Hilbert spaces:

1. **Zero-mass weighted oscillation duality**:
   `NonlocalPDE.abs_signedIntegral_le_weightedOscSeminorm_mul_weightedTVNorm` bounds the signed
   pairing `|∫ u dm|` of a zero-mass signed measure `m` against a function `u` of finite
   `w`-oscillation by `weightedOscSeminorm w u * m.weightedTVNorm w`.
2. **Parabolic domain cylinders and test neighborhoods**: `parabolicCylinder`,
   `closedParabolicCylinder`, and `parabolicTestNbhd`, with openness and inclusion lemmas.
3. **Bounded continuous and Lipschitz–Sobolev function spaces**: `IsBoundedContinuousOn`,
   `MemW1Infty`, `MemW2Infty`, `MemW1InftyLoc`, and `MemW2InftyLoc`, together with inclusion,
   continuity, constant-function, and non-membership witnesses.
4. **Smooth radial cutoffs**: `IsSmoothCutoff` and the constructive existence theorem
   `exists_isSmoothCutoff`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace NonlocalPDE

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-! ### Zero-Mass Signed-Measure Weighted Oscillation Duality -/

/-- Pairing a zero-mass signed measure `m` of finite `w`-weight against a function `u` of finite
`w`-oscillation is bounded by `weightedOscSeminorm w u * m.weightedTVNorm w`. -/
theorem abs_signedIntegral_le_weightedOscSeminorm_mul_weightedTVNorm
    {X : Type*} [MeasurableSpace X] [Nonempty X] {w : X → ℝ} (hw : ∀ x, 0 < w x)
    {u : X → ℝ} (hu : WeightedFunctionSpace.HasWeightedOscBound w u)
    {m : MeasureTheory.SignedMeasure X} (hm0 : m.HasZeroMass)
    (hmw : m.HasFiniteWeight w)
    (hu_meas : MeasureTheory.AEStronglyMeasurable u m.totalVariation) :
    |m.signedIntegral u| ≤
      WeightedFunctionSpace.weightedOscSeminorm w u * m.weightedTVNorm w := by
  obtain ⟨c, hbound, hnorm⟩ :=
    WeightedFunctionSpace.exists_shift_weightedSupNorm_eq_weightedOscSeminorm hw hu
  have hpoint : ∀ x, |u x + c| ≤ WeightedFunctionSpace.weightedOscSeminorm w u * w x := by
    intro x
    have hmul := WeightedFunctionSpace.mul_norm_le_weightedSupNorm hbound x
    rw [hnorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw x))] at hmul
    have h := mul_le_mul_of_nonneg_right hmul (hw x).le
    rw [mul_comm ((w x)⁻¹), mul_assoc, inv_mul_cancel₀ (hw x).ne', mul_one] at h
    exact h
  have huc_meas : AEStronglyMeasurable (fun x ↦ u x + c) m.totalVariation :=
    hu_meas.add aestronglyMeasurable_const
  have hw_int : Integrable w m.totalVariation :=
    (SignedMeasure.hasFiniteWeight_iff w m).mp hmw
  have huc_int : Integrable (fun x ↦ u x + c) m.totalVariation := by
    refine (hw_int.const_mul (WeightedFunctionSpace.weightedOscSeminorm w u)).mono' huc_meas ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hpoint x
  have hu_int : Integrable u m.totalVariation := by
    have hsub := huc_int.sub (integrable_const c)
    convert hsub using 1
    funext x
    simp
  rw [← hm0.signedIntegral_add_const hu_int c]
  exact SignedMeasure.abs_signedIntegral_le_mul_weightedTVNorm huc_meas hpoint hmw

/-! ### Domain Cylinders, Function Spaces, and Smooth Cutoffs -/

/-- The open parabolic cylinder `(0, T) × E`. -/
def parabolicCylinder (T : ℝ) (E : Type*) : Set (ℝ × E) :=
  Set.Ioo 0 T ×ˢ Set.univ

/-- Unfolding equality for `parabolicCylinder`. -/
theorem parabolicCylinder_def (T : ℝ) (E : Type*) :
    parabolicCylinder T E = Set.Ioo 0 T ×ˢ Set.univ := by
  rfl

/-- Membership characterization for `parabolicCylinder`. -/
@[simp]
theorem mem_parabolicCylinder_iff {T : ℝ} {E : Type*} {p : ℝ × E} :
    p ∈ parabolicCylinder T E ↔ 0 < p.1 ∧ p.1 < T := by
  simp [parabolicCylinder_def]

/-- The closed parabolic cylinder `[0, T] × E`. -/
def closedParabolicCylinder (T : ℝ) (E : Type*) : Set (ℝ × E) :=
  Set.Icc 0 T ×ˢ Set.univ

/-- Unfolding equality for `closedParabolicCylinder`. -/
theorem closedParabolicCylinder_def (T : ℝ) (E : Type*) :
    closedParabolicCylinder T E = Set.Icc 0 T ×ˢ Set.univ := by
  rfl

/-- Membership characterization for `closedParabolicCylinder`. -/
@[simp]
theorem mem_closedParabolicCylinder_iff {T : ℝ} {E : Type*} {p : ℝ × E} :
    p ∈ closedParabolicCylinder T E ↔ 0 ≤ p.1 ∧ p.1 ≤ T := by
  simp [closedParabolicCylinder_def]

/-- The open parabolic cylinder is contained in the closed parabolic cylinder. -/
theorem parabolicCylinder_subset_closedParabolicCylinder (T : ℝ) (E : Type*) :
    parabolicCylinder T E ⊆ closedParabolicCylinder T E := by
  intro p hp
  simp only [mem_parabolicCylinder_iff] at hp
  simp only [mem_closedParabolicCylinder_iff]
  exact ⟨hp.1.le, hp.2.le⟩

/-- The open parabolic test neighborhood `(tHat / 2, min (3/2 * tHat) T) × B(xHat, r)`. -/
noncomputable def parabolicTestNbhd {E : Type*} [PseudoMetricSpace E] (T tHat r : ℝ) (xHat : E) :
    Set (ℝ × E) :=
  Set.Ioo (tHat / 2) (min (3 / 2 * tHat) T) ×ˢ Metric.ball xHat r

/-- Unfolding equality for `parabolicTestNbhd`. -/
theorem parabolicTestNbhd_def {E : Type*} [PseudoMetricSpace E] (T tHat r : ℝ) (xHat : E) :
    parabolicTestNbhd T tHat r xHat =
      Set.Ioo (tHat / 2) (min (3 / 2 * tHat) T) ×ˢ Metric.ball xHat r := by
  rfl

/-- Membership characterization for `parabolicTestNbhd`. -/
@[simp]
theorem mem_parabolicTestNbhd_iff {E : Type*} [PseudoMetricSpace E] {T tHat r : ℝ}
    {xHat : E} {p : ℝ × E} :
    p ∈ parabolicTestNbhd T tHat r xHat ↔
      (tHat / 2 < p.1 ∧ p.1 < min (3 / 2 * tHat) T) ∧ dist p.2 xHat < r := by
  simp [parabolicTestNbhd_def, Metric.mem_ball]

/-- Every parabolic test neighborhood is an open subset of `ℝ × E`. -/
theorem isOpen_parabolicTestNbhd {E : Type*} [PseudoMetricSpace E] (T tHat r : ℝ) (xHat : E) :
    IsOpen (parabolicTestNbhd T tHat r xHat) := by
  rw [parabolicTestNbhd_def]
  exact isOpen_Ioo.prod Metric.isOpen_ball

/-- The center `(tHat, xHat)` belongs to `parabolicTestNbhd T tHat r xHat` whenever
`tHat ∈ (0, T)` and `r > 0`. -/
theorem mem_parabolicTestNbhd_self {E : Type*} [PseudoMetricSpace E] {T tHat r : ℝ}
    (ht : tHat ∈ Set.Ioo 0 T) (hr : 0 < r) (xHat : E) :
    (tHat, xHat) ∈ parabolicTestNbhd T tHat r xHat := by
  rw [mem_parabolicTestNbhd_iff]
  refine ⟨⟨by linarith [ht.1], lt_min (by linarith [ht.1]) ht.2⟩, ?_⟩
  simpa [dist_self] using hr

/-- Whenever `0 ≤ tHat`, the parabolic test neighborhood lies inside `parabolicCylinder T E`. -/
theorem parabolicTestNbhd_subset_parabolicCylinder {E : Type*} [PseudoMetricSpace E]
    {T tHat r : ℝ} (ht : 0 ≤ tHat) (xHat : E) :
    parabolicTestNbhd T tHat r xHat ⊆ parabolicCylinder T E := by
  intro p hp
  rw [mem_parabolicTestNbhd_iff] at hp
  rw [mem_parabolicCylinder_iff]
  exact ⟨by linarith [hp.1.1], lt_of_lt_of_le hp.1.2 (min_le_right _ _)⟩

/-- A real-valued function `u` is bounded and continuous on a subset `s` of a topological space. -/
def IsBoundedContinuousOn {X : Type*} [TopologicalSpace X] (s : Set X) (u : X → ℝ) : Prop :=
  ContinuousOn u s ∧ ∃ M : ℝ, ∀ x ∈ s, |u x| ≤ M

/-- Unfolding equality for `IsBoundedContinuousOn`. -/
theorem isBoundedContinuousOn_def {X : Type*} [TopologicalSpace X] (s : Set X) (u : X → ℝ) :
    IsBoundedContinuousOn s u = (ContinuousOn u s ∧ ∃ M : ℝ, ∀ x ∈ s, |u x| ≤ M) := by
  rfl

/-- Characterization of `IsBoundedContinuousOn`. -/
@[simp]
theorem isBoundedContinuousOn_iff {X : Type*} [TopologicalSpace X] (s : Set X) (u : X → ℝ) :
    IsBoundedContinuousOn s u ↔ ContinuousOn u s ∧ ∃ M : ℝ, ∀ x ∈ s, |u x| ≤ M :=
  Iff.rfl

/-- Every constant function is bounded and continuous on any subset `s`. -/
theorem isBoundedContinuousOn_const {X : Type*} [TopologicalSpace X] (s : Set X) (c : ℝ) :
    IsBoundedContinuousOn s (fun _ ↦ c) :=
  ⟨continuousOn_const, |c|, fun _ _ ↦ le_rfl⟩

/-- Membership in `W^{1,∞}(E)`: globally bounded and globally Lipschitz. -/
def MemW1Infty {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ ∃ L : ℝ≥0, LipschitzWith L u

/-- Unfolding equality for `MemW1Infty`. -/
theorem memW1Infty_def {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) :
    MemW1Infty u = ((∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ ∃ L : ℝ≥0, LipschitzWith L u) := by
  rfl

/-- Characterization of `MemW1Infty`. -/
@[simp]
theorem memW1Infty_iff {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) :
    MemW1Infty u ↔ (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ ∃ L : ℝ≥0, LipschitzWith L u :=
  Iff.rfl

/-- Membership in `W^{2,∞}(E)`: in `W^{1,∞}(E)`, `C^1`, with globally bounded Lipschitz
gradient. -/
def MemW2Infty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E → ℝ) : Prop :=
  MemW1Infty u ∧ ContDiff ℝ 1 u ∧ (∃ M : ℝ, ∀ x, ‖gradient u x‖ ≤ M) ∧
    ∃ L : ℝ≥0, LipschitzWith L (gradient u)

/-- Unfolding equality for `MemW2Infty`. -/
theorem memW2Infty_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) :
    MemW2Infty u =
      (MemW1Infty u ∧ ContDiff ℝ 1 u ∧ (∃ M : ℝ, ∀ x, ‖gradient u x‖ ≤ M) ∧
        ∃ L : ℝ≥0, LipschitzWith L (gradient u)) := by
  rfl

/-- Characterization of `MemW2Infty`. -/
@[simp]
theorem memW2Infty_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) :
    MemW2Infty u ↔
      MemW1Infty u ∧ ContDiff ℝ 1 u ∧ (∃ M : ℝ, ∀ x, ‖gradient u x‖ ≤ M) ∧
        ∃ L : ℝ≥0, LipschitzWith L (gradient u) :=
  Iff.rfl

/-- Membership in `W^{1,∞}_loc(E)`: Lipschitz on every closed ball centered at the origin. -/
def MemW1InftyLoc {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L u (Metric.closedBall 0 r)

/-- Unfolding equality for `MemW1InftyLoc`. -/
theorem memW1InftyLoc_def {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) :
    MemW1InftyLoc u =
      (∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L u (Metric.closedBall 0 r)) := by
  rfl

/-- Characterization of `MemW1InftyLoc`. -/
@[simp]
theorem memW1InftyLoc_iff {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) :
    MemW1InftyLoc u ↔
      ∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L u (Metric.closedBall 0 r) :=
  Iff.rfl

/-- Membership in `W^{2,∞}_loc(E)`: `C^1` with locally Lipschitz gradient. -/
def MemW2InftyLoc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧
    ∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L (gradient u) (Metric.closedBall 0 r)

/-- Unfolding equality for `MemW2InftyLoc`. -/
theorem memW2InftyLoc_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) :
    MemW2InftyLoc u =
      (ContDiff ℝ 1 u ∧
        ∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L (gradient u) (Metric.closedBall 0 r)) := by
  rfl

/-- Characterization of `MemW2InftyLoc`. -/
@[simp]
theorem memW2InftyLoc_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) :
    MemW2InftyLoc u ↔
      ContDiff ℝ 1 u ∧
        ∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L (gradient u) (Metric.closedBall 0 r) :=
  Iff.rfl

/-- Every function in `W^{2,∞}(E)` belongs to `W^{1,∞}(E)`. -/
theorem MemW2Infty.memW1Infty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} (hu : MemW2Infty u) : MemW1Infty u :=
  hu.1

/-- Every function in `W^{1,∞}(E)` belongs to `W^{1,∞}_loc(E)`. -/
theorem MemW1Infty.memW1InftyLoc {E : Type*} [NormedAddCommGroup E] {u : E → ℝ}
    (hu : MemW1Infty u) : MemW1InftyLoc u := by
  rcases hu with ⟨_, L, hL⟩
  intro r _
  exact ⟨L, hL.lipschitzOnWith⟩

/-- Every function in `W^{2,∞}(E)` belongs to `W^{2,∞}_loc(E)`. -/
theorem MemW2Infty.memW2InftyLoc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} (hu : MemW2Infty u) : MemW2InftyLoc u := by
  rcases hu with ⟨_, hC1, _, L, hL⟩
  exact ⟨hC1, fun _ _ ↦ ⟨L, hL.lipschitzOnWith⟩⟩

/-- Every function in `W^{1,∞}(E)` is continuous. -/
theorem MemW1Infty.continuous {E : Type*} [NormedAddCommGroup E] {u : E → ℝ}
    (hu : MemW1Infty u) : Continuous u := by
  rcases hu with ⟨_, L, hL⟩
  exact hL.continuous

/-- Every function in `W^{1,∞}_loc(E)` is continuous. -/
theorem MemW1InftyLoc.continuous {E : Type*} [NormedAddCommGroup E] {u : E → ℝ}
    (hu : MemW1InftyLoc u) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L, hL⟩ := hu (‖x‖ + 1) (by positivity)
  have hx_mem : x ∈ Metric.ball (0 : E) (‖x‖ + 1) := by
    simp [Metric.mem_ball, dist_zero_right]
  have hnbhd : Metric.closedBall (0 : E) (‖x‖ + 1) ∈ nhds x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_mem) Metric.ball_subset_closedBall
  exact hL.continuousOn.continuousAt hnbhd

/-- Every constant function belongs to `W^{1,∞}(E)`. -/
theorem memW1Infty_const {E : Type*} [NormedAddCommGroup E] (c : ℝ) :
    MemW1Infty (fun _ : E ↦ c) :=
  ⟨⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, LipschitzWith.const c⟩⟩

/-- Every constant function belongs to `W^{2,∞}(E)`. -/
theorem memW2Infty_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) : MemW2Infty (fun _ : E ↦ c) := by
  have hgrad : gradient (fun _ : E ↦ c) = fun _ ↦ (0 : E) := by
    funext x
    simp
  refine ⟨memW1Infty_const c, contDiff_const, ?_, ?_⟩
  · exact ⟨0, fun x ↦ by simp [hgrad]⟩
  · refine ⟨0, ?_⟩
    rw [hgrad]
    exact LipschitzWith.const 0

/-- Negative sharpness witness: `id : ℝ → ℝ` does not belong to `W^{1,∞}(ℝ)`. -/
theorem not_memW1Infty_id : ¬ MemW1Infty (id : ℝ → ℝ) := by
  rintro ⟨⟨M, hM⟩, _⟩
  have h := hM (|M| + 1)
  simp only [id_eq] at h
  rw [abs_of_pos (by positivity)] at h
  linarith [le_abs_self M]

/-- A function `χ : E → ℝ` is a smooth radial cutoff at scale `R > 0` if `χ x = η (‖x‖ / R)` for
a compactly supported `C^∞` radial profile `η : ℝ → ℝ` with values in `[0, 1]`, equal to `1` on
`[-1, 1]`, vanishing for `|r| ≥ 2`, and satisfying `|η' r| ≤ 2`. -/
def IsSmoothCutoff {E : Type*} [NormedAddCommGroup E] (R : ℝ) (χ : E → ℝ) : Prop :=
  0 < R ∧ ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
    (∀ r, 0 ≤ η r ∧ η r ≤ 1) ∧
    (∀ r, |r| ≤ 1 → η r = 1) ∧
    (∀ r, 2 ≤ |r| → η r = 0) ∧
    (∀ r, |deriv η r| ≤ 2) ∧
    ∀ x : E, χ x = η (‖x‖ / R)

/-- Unfolding equality for `IsSmoothCutoff`. -/
theorem isSmoothCutoff_def {E : Type*} [NormedAddCommGroup E] (R : ℝ) (χ : E → ℝ) :
    IsSmoothCutoff R χ =
      (0 < R ∧ ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        (∀ r, 0 ≤ η r ∧ η r ≤ 1) ∧
        (∀ r, |r| ≤ 1 → η r = 1) ∧
        (∀ r, 2 ≤ |r| → η r = 0) ∧
        (∀ r, |deriv η r| ≤ 2) ∧
        ∀ x : E, χ x = η (‖x‖ / R)) := by
  rfl

/-- Characterization of `IsSmoothCutoff`. -/
@[simp]
theorem isSmoothCutoff_iff {E : Type*} [NormedAddCommGroup E] (R : ℝ) (χ : E → ℝ) :
    IsSmoothCutoff R χ ↔
      0 < R ∧ ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        (∀ r, 0 ≤ η r ∧ η r ≤ 1) ∧
        (∀ r, |r| ≤ 1 → η r = 1) ∧
        (∀ r, 2 ≤ |r| → η r = 0) ∧
        (∀ r, |deriv η r| ≤ 2) ∧
        ∀ x : E, χ x = η (‖x‖ / R) :=
  Iff.rfl

/-- Every smooth radial cutoff is continuous. -/
theorem IsSmoothCutoff.continuous {E : Type*} [NormedAddCommGroup E] {R : ℝ} {χ : E → ℝ}
    (hχ : IsSmoothCutoff R χ) : Continuous χ := by
  rcases hχ with ⟨_, η, hη, _, _, _, _, _, hEq⟩
  have hfn : χ = fun x ↦ η (‖x‖ / R) := funext hEq
  rw [hfn]
  exact hη.continuous.comp (continuous_norm.div_const R)

/-- Every smooth radial cutoff takes nonnegative values. -/
theorem IsSmoothCutoff.nonneg {E : Type*} [NormedAddCommGroup E] {R : ℝ} {χ : E → ℝ}
    (hχ : IsSmoothCutoff R χ) (x : E) : 0 ≤ χ x := by
  rcases hχ with ⟨_, η, _, _, h01, _, _, _, hEq⟩
  rw [hEq]
  exact (h01 _).1

/-- Every smooth radial cutoff is bounded above by `1`. -/
theorem IsSmoothCutoff.le_one {E : Type*} [NormedAddCommGroup E] {R : ℝ} {χ : E → ℝ}
    (hχ : IsSmoothCutoff R χ) (x : E) : χ x ≤ 1 := by
  rcases hχ with ⟨_, η, _, _, h01, _, _, _, hEq⟩
  rw [hEq]
  exact (h01 _).2

/-- A smooth radial cutoff at scale `R` equals `1` on the closed ball `‖x‖ ≤ R`. -/
theorem IsSmoothCutoff.eq_one_of_norm_le {E : Type*} [NormedAddCommGroup E] {R : ℝ} {χ : E → ℝ}
    (hχ : IsSmoothCutoff R χ) {x : E} (hx : ‖x‖ ≤ R) : χ x = 1 := by
  rcases hχ with ⟨hR, η, _, _, _, h1, _, _, hEq⟩
  rw [hEq]
  apply h1
  rw [abs_of_nonneg (div_nonneg (norm_nonneg x) hR.le)]
  exact (div_le_one hR).mpr hx

/-- A smooth radial cutoff at scale `R` vanishes whenever `2 * R ≤ ‖x‖`. -/
theorem IsSmoothCutoff.eq_zero_of_two_mul_le_norm {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    {χ : E → ℝ} (hχ : IsSmoothCutoff R χ) {x : E} (hx : 2 * R ≤ ‖x‖) : χ x = 0 := by
  rcases hχ with ⟨hR, η, _, _, _, _, h0, _, hEq⟩
  rw [hEq]
  apply h0
  rw [abs_of_nonneg (div_nonneg (norm_nonneg x) hR.le)]
  exact (le_div_iff₀ hR).mpr hx

private noncomputable def smoothBump1D (r : ℝ) : ℝ :=
  Real.smoothTransition (2 - r) * Real.smoothTransition (2 + r)

private theorem smoothBump1D_le_one (r : ℝ) : smoothBump1D r ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem two_add_sq_le_exp_add_exp_neg (u : ℝ) :
    2 + u ^ 2 ≤ Real.exp u + Real.exp (-u) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := fun x hx ↦ by
    let g : ℝ → ℝ := fun y ↦ Real.exp y - Real.exp (-y) - 2 * y
    have hgd : ∀ y : ℝ, HasDerivAt g (Real.exp y + Real.exp (-y) - 2) y := fun y ↦
      (((Real.hasDerivAt_exp y).sub (hasDerivAt_neg y).exp).sub
        ((hasDerivAt_id y).const_mul 2)).congr_deriv (by simp)
    have hg0 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ g y := fun y hy ↦ by
      have hgm : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
          (continuous_const.mul continuous_id)).continuousOn
        (fun z _ ↦ (hgd z).differentiableAt.differentiableWithinAt) fun z _ ↦ by
          rw [(hgd z).deriv]; linarith [Real.add_one_le_exp z, Real.add_one_le_exp (-z)]
      simpa [g] using hgm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    let f : ℝ → ℝ := fun y ↦ Real.exp y + Real.exp (-y) - 2 - y ^ 2
    have hfd : ∀ y : ℝ, HasDerivAt f (g y) y := fun y ↦
      ((((Real.hasDerivAt_exp y).add (hasDerivAt_neg y).exp).sub_const 2).sub
        (hasDerivAt_pow 2 y)).congr_deriv (by simp [g]; ring)
    have hfm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).sub
        continuous_const).sub (continuous_pow 2)).continuousOn
      (fun z _ ↦ (hfd z).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [(hfd z).deriv]; exact hg0 z (interior_subset hz)
    have hfx := hfm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simp only [f, neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hfx
    linarith
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · simpa [add_comm (Real.exp (-u)) (Real.exp u), neg_sq] using hnonneg (-u) (neg_nonneg.mpr hu)

private theorem abs_deriv_smoothTransition_le_two (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ 2 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · have hmin : IsLocalMin Real.smoothTransition t := Filter.Eventually.of_forall fun y ↦ by
      rw [Real.smoothTransition.zero_of_nonpos ht0]; exact Real.smoothTransition.nonneg y
    rw [hmin.deriv_eq_zero, abs_zero]; norm_num
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hmax : IsLocalMax Real.smoothTransition t := Filter.Eventually.of_forall fun y ↦ by
        rw [Real.smoothTransition.one_of_one_le ht1]; exact Real.smoothTransition.le_one y
      rw [hmax.deriv_eq_zero, abs_zero]; norm_num
    · have hpos2 : (0 : ℝ) < 1 - t := sub_pos.mpr ht1
      set a := Real.exp (-t⁻¹)
      set b := Real.exp (-(1 - t)⁻¹)
      have ha_pos : 0 < a := Real.exp_pos _
      have hb_pos : 0 < b := Real.exp_pos _
      have ha : HasDerivAt expNegInvGlue (a * (t ^ 2)⁻¹) t := by
        have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-y⁻¹)) (a * (t ^ 2)⁻¹) t :=
          (hasDerivAt_inv ht0.ne').neg.exp.congr_deriv (by dsimp; simp only [a]; ring)
        refine hd.congr_of_eventuallyEq (Filter.mem_of_superset
          (isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩) fun y hy ↦ by
            change expNegInvGlue y = Real.exp (-y⁻¹)
            dsimp only [expNegInvGlue]
            exact ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt_of_ge h))
      have hb : HasDerivAt (fun y : ℝ ↦ expNegInvGlue (1 - y)) (-(b * ((1 - t) ^ 2)⁻¹)) t := by
        have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-(1 - y)⁻¹)) (-(b * ((1 - t) ^ 2)⁻¹)) t :=
          ((hasDerivAt_inv hpos2.ne').comp t
            ((hasDerivAt_id t).const_sub 1)).neg.exp.congr_deriv (by dsimp; simp only [b]; ring)
        refine hd.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩)
          fun y hy ↦ by
            change expNegInvGlue (1 - y) = Real.exp (-(1 - y)⁻¹)
            dsimp only [expNegInvGlue]
            exact ite_eq_right_iff.mpr fun h ↦
              absurd (sub_pos.mpr hy.2) (not_lt_of_ge h))
      have hst : HasDerivAt Real.smoothTransition
          (((a * (t ^ 2)⁻¹) * (expNegInvGlue t + expNegInvGlue (1 - t)) -
            expNegInvGlue t * (a * (t ^ 2)⁻¹ + -(b * ((1 - t) ^ 2)⁻¹))) /
            (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2) t :=
        ha.div (ha.add hb) (Real.smoothTransition.pos_denom t).ne'
      have hga : expNegInvGlue t = a := by
        dsimp only [expNegInvGlue]; exact ite_eq_right_iff.mpr fun h ↦ absurd ht0 (not_lt_of_ge h)
      have hgb : expNegInvGlue (1 - t) = b := by
        dsimp only [expNegInvGlue]; exact ite_eq_right_iff.mpr fun h ↦ absurd hpos2 (not_lt_of_ge h)
      have hderiv : deriv Real.smoothTransition t =
          ((t ^ 2)⁻¹ + ((1 - t) ^ 2)⁻¹) * (a * b) / (a + b) ^ 2 := by
        rw [hst.deriv, hga, hgb]; ring
      rw [hderiv, abs_of_nonneg (by positivity),
        div_le_iff₀ (sq_pos_of_pos (add_pos ha_pos hb_pos))]
      have ha_eq : a * b * Real.exp ((1 - t)⁻¹ - t⁻¹) = a * a := by
        simp only [a, b, ← Real.exp_add]; congr 1; ring
      have hb_eq : a * b * Real.exp (-((1 - t)⁻¹ - t⁻¹)) = b * b := by
        simp only [a, b, ← Real.exp_add]; congr 1; ring
      have hab_sq : (a * b) * (4 + ((1 - t)⁻¹ - t⁻¹) ^ 2) ≤ (a + b) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left
          (two_add_sq_le_exp_add_exp_neg ((1 - t)⁻¹ - t⁻¹)) (mul_pos ha_pos hb_pos).le
        have hmul' : 2 * (a * b) + a * b * ((1 - t)⁻¹ - t⁻¹) ^ 2 ≤
            a * b * Real.exp ((1 - t)⁻¹ - t⁻¹) + a * b * Real.exp (-((1 - t)⁻¹ - t⁻¹)) := by
          linarith
        rw [ha_eq, hb_eq] at hmul'
        linarith
      have hquad : (t ^ 2)⁻¹ + ((1 - t) ^ 2)⁻¹ ≤ 2 * (4 + ((1 - t)⁻¹ - t⁻¹) ^ 2) := by
        have hdiff : 2 * (4 + ((1 - t)⁻¹ - t⁻¹) ^ 2) - ((t ^ 2)⁻¹ + ((1 - t) ^ 2)⁻¹) =
            (1 - 2 * t) ^ 2 * (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) ^ 2 := by field_simp; ring
        have hnonneg : 0 ≤ (1 - 2 * t) ^ 2 * (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) ^ 2 := by
          positivity
        linarith
      calc ((t ^ 2)⁻¹ + ((1 - t) ^ 2)⁻¹) * (a * b)
          ≤ 2 * (4 + ((1 - t)⁻¹ - t⁻¹) ^ 2) * (a * b) :=
            mul_le_mul_of_nonneg_right hquad (mul_pos ha_pos hb_pos).le
        _ = 2 * ((a * b) * (4 + ((1 - t)⁻¹ - t⁻¹) ^ 2)) := by ring
        _ ≤ 2 * (a + b) ^ 2 := mul_le_mul_of_nonneg_left hab_sq (by norm_num)

private theorem abs_deriv_smoothBump1D_le_two (r : ℝ) :
    |deriv smoothBump1D r| ≤ 2 := by
  rcases le_or_gt |r| 1 with hr | hr
  · have hr1 : smoothBump1D r = 1 := by
      have hlr := abs_le.mp hr
      simp [smoothBump1D, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - r),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + r)]
    have hmax : IsLocalMax smoothBump1D r :=
      Filter.Eventually.of_forall fun y ↦ hr1 ▸ smoothBump1D_le_one y
    rw [hmax.deriv_eq_zero, abs_zero]; norm_num
  · rcases lt_abs.mp hr with hr1 | hr1
    · have heq : smoothBump1D =ᶠ[nhds r] fun y ↦ Real.smoothTransition (2 - y) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < r)) fun y hy ↦ by
          change smoothBump1D y = Real.smoothTransition (2 - y)
          dsimp only [smoothBump1D]
          rw [Real.smoothTransition.one_of_one_le
            (by linarith [Set.mem_Ioi.mp hy] : 1 ≤ 2 + y), mul_one]
      have hd : HasDerivAt (fun y : ℝ ↦ Real.smoothTransition (2 - y))
          (-deriv Real.smoothTransition (2 - r)) r :=
        (((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt.comp
          r ((hasDerivAt_id r).const_sub 2)).congr_deriv (by simp)
      rw [heq.deriv_eq, hd.deriv, abs_neg]
      exact abs_deriv_smoothTransition_le_two (2 - r)
    · have heq : smoothBump1D =ᶠ[nhds r] fun y ↦ Real.smoothTransition (2 + y) :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds (by linarith : r < (1 : ℝ))) fun y hy ↦ by
          change smoothBump1D y = Real.smoothTransition (2 + y)
          dsimp only [smoothBump1D]
          rw [Real.smoothTransition.one_of_one_le
            (by linarith [Set.mem_Iio.mp hy] : 1 ≤ 2 - y), one_mul]
      have hd : HasDerivAt (fun y : ℝ ↦ Real.smoothTransition (2 + y))
          (deriv Real.smoothTransition (2 + r)) r :=
        (((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt.comp
          r ((hasDerivAt_id r).const_add 2)).congr_deriv (by simp)
      rw [heq.deriv_eq, hd.deriv]
      exact abs_deriv_smoothTransition_le_two (2 + r)

/-- For every scale `R > 0`, there exists a smooth radial cutoff `χ : E → ℝ` satisfying
`IsSmoothCutoff R χ`. -/
theorem exists_isSmoothCutoff {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R) :
    ∃ χ : E → ℝ, IsSmoothCutoff R χ := by
  refine ⟨fun x ↦ smoothBump1D (‖x‖ / R), hR, smoothBump1D, ?_, ?_, ?_, ?_, ?_,
    abs_deriv_smoothBump1D_le_two, fun _ ↦ rfl⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2))
      fun r hr ↦ ?_
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with h | h
    · exact hr (by simp [smoothBump1D, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + r ≤
      0)])
    · exact hr (by simp [smoothBump1D, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - r ≤
      0)])
  · exact fun r ↦ ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      smoothBump1D_le_one r⟩
  · intro r hr
    have hlr := abs_le.mp hr
    simp [smoothBump1D, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - r),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + r)]
  · intro r hr
    rcases le_abs.mp hr with h | h
    · simp [smoothBump1D, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - r ≤ 0)]
    · simp [smoothBump1D, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + r ≤ 0)]

end NonlocalPDE
