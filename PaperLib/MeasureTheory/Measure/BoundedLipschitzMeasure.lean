module

public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Bounded-Lipschitz Metric on Finite Measures

This module develops the bounded-Lipschitz (Dudley–Fortet–Mourier) distance and norm on
`MeasureTheory.FiniteMeasure X`, together with `PaperLib.MeasureTheory.BoundedLipschitzMeasure X`:
1. `PaperLib.MeasureTheory.blUnitBall`: unit bounded-Lipschitz ball and minimal-constant
   characterization.
2. `PaperLib.MeasureTheory.FiniteMeasure.blDist` and `PaperLib.MeasureTheory.FiniteMeasure.blNorm`:
   pseudometric laws, mass identity, homogeneous scaling, and Borel separation via thickened
   closed-set indicators.
3. `PaperLib.MeasureTheory.FiniteMeasure.tendsto_iff_blDist_tendsto_zero` and
   `PaperLib.MeasureTheory.BoundedLipschitzMeasure`: narrow metrization, Giry–Borel coincidence,
   and completeness on compact metric spaces.
4. Quadratic coupling and `TauCeti.WassersteinSpace 2 X` bounds, plus exact `[0, 1]` Dirac (`2 / 3`)
   and oscillatory density (`1 / m` vs `1`) witnesses.

## Main declarations

- `PaperLib.MeasureTheory.blUnitBall`,
  `PaperLib.MeasureTheory.mem_blUnitBall_iff_sSup_add_sSup_le_one`.
- `PaperLib.MeasureTheory.FiniteMeasure.blDist`, `PaperLib.MeasureTheory.FiniteMeasure.blNorm`,
  `PaperLib.MeasureTheory.FiniteMeasure.abs_integral_sub_le_add_mul_blDist`,
  `PaperLib.MeasureTheory.FiniteMeasure.blNorm_eq_mass`,
  `PaperLib.MeasureTheory.FiniteMeasure.blDist_eq_zero_iff`.
- `PaperLib.MeasureTheory.FiniteMeasure.tendsto_iff_blDist_tendsto_zero`,
  `PaperLib.MeasureTheory.BoundedLipschitzMeasure`,
  `PaperLib.MeasureTheory.BoundedLipschitzMeasure.homeomorphFiniteMeasure`,
  `PaperLib.MeasureTheory.BoundedLipschitzMeasure.instBorelSpace`,
  `PaperLib.MeasureTheory.BoundedLipschitzMeasure.instCompleteSpace`.
- `PaperLib.MeasureTheory.FiniteMeasure.blDist_le_sqrt_integral_dist_sq`,
  `PaperLib.MeasureTheory.FiniteMeasure.blDist_le_wassersteinDist_two`,
  `PaperLib.MeasureTheory.FiniteMeasure.blDist_dirac_zero_one_unitInterval`,
  `PaperLib.MeasureTheory.blDist_oscillatoryMeasurePos_oscillatoryMeasureNeg_le`,
  `PaperLib.MeasureTheory.integral_oscillatoryTestFun_sub_eq_one`.
-/
public section
noncomputable section
open MeasureTheory Set Function Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PaperLib.MeasureTheory
/-! ### Part 1: Unit Bounded-Lipschitz Ball `blUnitBall` -/
/-- The unit bounded-Lipschitz test set on a pseudometric space `X`, consisting of all functions
`f : X → ℝ` bounded in absolute value by `B ≥ 0` and `L`-Lipschitz (`L ≥ 0`) with `B + L ≤ 1`. -/
def blUnitBall (X : Type*) [PseudoMetricSpace X] : Set (X → ℝ) :=
  {f | ∃ B ≥ 0, ∃ L ≥ 0, (∀ x, |f x| ≤ B) ∧ (∀ x y, |f x - f y| ≤ L * dist x y) ∧ B + L ≤ 1}

/-- Definitional unfolding of `blUnitBall`. -/
lemma blUnitBall_def (X : Type*) [PseudoMetricSpace X] :
    blUnitBall X = {f | ∃ B ≥ 0, ∃ L ≥ 0,
      (∀ x, |f x| ≤ B) ∧ (∀ x y, |f x - f y| ≤ L * dist x y) ∧ B + L ≤ 1} := by rfl

section BLUnitBall
variable {X : Type*} [PseudoMetricSpace X]

@[grind =] theorem mem_blUnitBall_iff {f : X → ℝ} :
    f ∈ blUnitBall X ↔
      ∃ B ≥ 0, ∃ L ≥ 0, (∀ x, |f x| ≤ B) ∧ (∀ x y, |f x - f y| ≤ L * dist x y) ∧ B + L ≤ 1 := by
  rfl

/-- Every constant function bounded in absolute value by `1` belongs to `blUnitBall X`. -/
theorem const_mem_blUnitBall_of_abs_le_one {c : ℝ} (hc : |c| ≤ 1) :
    (fun _ : X ↦ c) ∈ blUnitBall X :=
  ⟨|c|, abs_nonneg c, 0, le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ by simp, by linarith⟩

/-- The zero function belongs to `blUnitBall X`. -/
@[simp] theorem zero_mem_blUnitBall : (0 : X → ℝ) ∈ blUnitBall X :=
  const_mem_blUnitBall_of_abs_le_one (c := 0) (by norm_num)

/-- The constant function `1` belongs to `blUnitBall X`. -/
@[simp] theorem const_one_mem_blUnitBall : (fun _ : X ↦ (1 : ℝ)) ∈ blUnitBall X :=
  const_mem_blUnitBall_of_abs_le_one (by norm_num)

/-- `blUnitBall X` is symmetric under negation. -/
theorem neg_mem_blUnitBall {f : X → ℝ} (hf : f ∈ blUnitBall X) : -f ∈ blUnitBall X := by
  rcases hf with ⟨B, hB, L, hL, hBf, hLf, hBL⟩
  refine ⟨B, hB, L, hL, fun x ↦ by simpa using hBf x, fun x y ↦ ?_, hBL⟩
  rw [show (-f) x - (-f) y = -(f x - f y) by simp [Pi.neg_apply]; ring, abs_neg]; exact hLf x y

@[simp] theorem neg_mem_blUnitBall_iff {f : X → ℝ} : -f ∈ blUnitBall X ↔ f ∈ blUnitBall X :=
  ⟨fun h ↦ neg_neg f ▸ neg_mem_blUnitBall h, neg_mem_blUnitBall⟩

/-- Every function in `blUnitBall X` is bounded in absolute value by `1`. -/
theorem abs_le_one_of_mem_blUnitBall {f : X → ℝ} (hf : f ∈ blUnitBall X) (x : X) : |f x| ≤ 1 := by
  rcases hf with ⟨B, _, L, hL, hBf, _, hBL⟩; exact (hBf x).trans (by linarith)

/-- Every function in `blUnitBall X` is `1`-Lipschitz in real distance. -/
theorem abs_sub_le_dist_of_mem_blUnitBall {f : X → ℝ} (hf : f ∈ blUnitBall X) (x y : X) :
    |f x - f y| ≤ dist x y := by
  rcases hf with ⟨B, hB, L, _, _, hLf, hBL⟩
  exact (hLf x y).trans (by nlinarith [dist_nonneg (x := x) (y := y)])

/-- Every function in `blUnitBall X` satisfies `LipschitzWith 1 f`. -/
theorem lipschitzWith_one_of_mem_blUnitBall {f : X → ℝ} (hf : f ∈ blUnitBall X) :
    LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_sub_le_dist_of_mem_blUnitBall hf x y

/-- Every function in `blUnitBall X` is continuous. -/
theorem continuous_of_mem_blUnitBall {f : X → ℝ} (hf : f ∈ blUnitBall X) : Continuous f :=
  (lipschitzWith_one_of_mem_blUnitBall hf).continuous

/-- Every `f ∈ blUnitBall X` is integrable against any finite measure when opens are measurable. -/
theorem integrable_of_mem_blUnitBall [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → ℝ} (hf : f ∈ blUnitBall X) (μ : FiniteMeasure X) : Integrable f (μ : Measure X) :=
  Integrable.of_bound (continuous_of_mem_blUnitBall hf).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_blUnitBall hf x)
end BLUnitBall

/-- On a nonempty metric space `X`, `f ∈ blUnitBall X` if and only if the pointwise absolute values
and difference quotients are bounded above in `ℝ` and the sum of their suprema is at most `1`. -/
theorem mem_blUnitBall_iff_sSup_add_sSup_le_one {X : Type*} [MetricSpace X] [Nonempty X]
    {f : X → ℝ} :
    f ∈ blUnitBall X ↔
      BddAbove ((fun x ↦ |f x|) '' Set.univ) ∧
        BddAbove {r : ℝ | ∃ x y, x ≠ y ∧ r = |f x - f y| / dist x y} ∧
        sSup ((fun x ↦ |f x|) '' Set.univ) +
          sSup {r : ℝ | ∃ x y, x ≠ y ∧ r = |f x - f y| / dist x y} ≤ 1 := by
  set SB : Set ℝ := (fun x ↦ |f x|) '' Set.univ
  set SL : Set ℝ := {r : ℝ | ∃ x y, x ≠ y ∧ r = |f x - f y| / dist x y}
  constructor
  · rintro ⟨B, hB, L, hL, hBf, hLf, hBL⟩
    have hbB : BddAbove SB := ⟨B, by rintro _ ⟨x, -, rfl⟩; exact hBf x⟩
    have hbL : BddAbove SL := ⟨L, by
      rintro _ ⟨x, y, hxy, rfl⟩; exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (hLf x y)⟩
    have hsB : sSup SB ≤ B :=
      csSup_le (Set.univ_nonempty.image _) (by rintro _ ⟨x, -, rfl⟩; exact hBf x)
    have hsL : sSup SL ≤ L := by
      rcases SL.eq_empty_or_nonempty with hSL | hSL
      · simp [hSL, hL]
      · exact csSup_le hSL (by rintro _ ⟨x, y, hxy, rfl⟩; exact
          (div_le_iff₀ (dist_pos.mpr hxy)).mpr (hLf x y))
    exact ⟨hbB, hbL, by linarith⟩
  · rintro ⟨hbB, hbL, hsum⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hsB0 : 0 ≤ sSup SB := (abs_nonneg (f x₀)).trans (le_csSup hbB ⟨x₀, mem_univ x₀, rfl⟩)
    have hsL0 : 0 ≤ sSup SL := by
      rcases SL.eq_empty_or_nonempty with hSL | ⟨r, x, y, hxy, rfl⟩
      · simp [hSL]
      · exact (div_nonneg (abs_nonneg _) dist_nonneg).trans (le_csSup hbL ⟨x, y, hxy, rfl⟩)
    refine ⟨sSup SB, hsB0, sSup SL, hsL0, fun x ↦ le_csSup hbB ⟨x, mem_univ x, rfl⟩,
      fun x y ↦ ?_, hsum⟩
    by_cases hxy : x = y
    · simp [hxy]
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (le_csSup hbL ⟨x, y, hxy, rfl⟩)

/-! ### Part 2: Bounded-Lipschitz Distance and Norm on `FiniteMeasure` -/

private lemma abs_max_sub_max_le (a u v : ℝ) : |max a u - max a v| ≤ |u - v| := by
  cases le_total a u <;> cases le_total a v <;> simp only [max_eq_left, max_eq_right, *] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

namespace FiniteMeasure

private lemma coe_mass_eq_measureReal_univ {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X) :
    (μ.mass : ℝ) = (μ : Measure X).real Set.univ := by
  rw [Measure.real, ← _root_.MeasureTheory.FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
/-- The bounded-Lipschitz distance between two finite measures `μ, ν : FiniteMeasure X`. -/
noncomputable def blDist (μ ν : FiniteMeasure X) : ℝ :=
  sSup ((fun f : X → ℝ ↦ ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)) '' blUnitBall X)

/-- The bounded-Lipschitz norm of a finite measure `μ : FiniteMeasure X`. -/
noncomputable def blNorm (μ : FiniteMeasure X) : ℝ :=
  sSup ((fun f : X → ℝ ↦ ∫ x, f x ∂(μ : Measure X)) '' blUnitBall X)

/-- Definitional unfolding of `FiniteMeasure.blDist`. -/
lemma blDist_def (μ ν : FiniteMeasure X) :
    blDist μ ν = sSup ((fun f : X → ℝ ↦
      ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)) '' blUnitBall X) := by rfl

/-- Definitional unfolding of `FiniteMeasure.blNorm`. -/
lemma blNorm_def (μ : FiniteMeasure X) :
    blNorm μ = sSup ((fun f : X → ℝ ↦ ∫ x, f x ∂(μ : Measure X)) '' blUnitBall X) := by rfl

private lemma abs_integral_le_measureReal_univ (μ : FiniteMeasure X) {f : X → ℝ}
    (hf : f ∈ blUnitBall X) : |∫ x, f x ∂(μ : Measure X)| ≤ (μ : Measure X).real Set.univ := by
  rw [← Real.norm_eq_abs, ← one_mul ((μ : Measure X).real Set.univ)]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_blUnitBall hf x)

/-- The set of integrals `{∫ f ∂μ | f ∈ blUnitBall X}` is bounded above in `ℝ`. -/
theorem bddAbove_integral_image_blUnitBall (μ : FiniteMeasure X) :
    BddAbove ((fun f : X → ℝ ↦ ∫ x, f x ∂(μ : Measure X)) '' blUnitBall X) :=
  ⟨(μ : Measure X).real Set.univ, by
    rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (abs_integral_le_measureReal_univ μ hf)⟩

/-- The set of integral differences `{∫ f ∂μ - ∫ f ∂ν | f ∈ blUnitBall X}` is bounded above. -/
theorem bddAbove_image_blUnitBall (μ ν : FiniteMeasure X) :
    BddAbove ((fun f : X → ℝ ↦
      ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)) '' blUnitBall X) :=
  ⟨(μ : Measure X).real Set.univ + (ν : Measure X).real Set.univ, by
    rintro _ ⟨f, hf, rfl⟩; linarith [(abs_le.mp (abs_integral_le_measureReal_univ μ hf)).2,
      (abs_le.mp (abs_integral_le_measureReal_univ ν hf)).1]⟩

/-- The set `{|∫ f ∂μ - ∫ f ∂ν| | f ∈ blUnitBall X}` is bounded above. -/
theorem bddAbove_abs_image_blUnitBall (μ ν : FiniteMeasure X) :
    BddAbove ((fun f : X → ℝ ↦
      |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|) '' blUnitBall X) :=
  ⟨(μ : Measure X).real Set.univ + (ν : Measure X).real Set.univ, by
    rintro _ ⟨f, hf, rfl⟩; exact (abs_sub _ _).trans
      (add_le_add (abs_integral_le_measureReal_univ μ hf) (abs_integral_le_measureReal_univ ν hf))⟩

/-- Every `f ∈ blUnitBall X` satisfies `∫ f ∂μ - ∫ f ∂ν ≤ blDist μ ν`. -/
theorem sub_integral_le_blDist (μ ν : FiniteMeasure X) {f : X → ℝ} (hf : f ∈ blUnitBall X) :
    ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) ≤ blDist μ ν :=
  le_csSup (bddAbove_image_blUnitBall μ ν) ⟨f, hf, rfl⟩

/-- Every `f ∈ blUnitBall X` satisfies `|∫ f ∂μ - ∫ f ∂ν| ≤ blDist μ ν`. -/
theorem abs_integral_sub_le_blDist (μ ν : FiniteMeasure X) {f : X → ℝ} (hf : f ∈ blUnitBall X) :
    |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤ blDist μ ν := by
  refine abs_le.mpr ⟨?_, sub_integral_le_blDist μ ν hf⟩
  have hneg := sub_integral_le_blDist μ ν (neg_mem_blUnitBall hf)
  have hiμ : ∫ x, (-f) x ∂(μ : Measure X) = -∫ x, f x ∂(μ : Measure X) := integral_neg f
  have hiν : ∫ x, (-f) x ∂(ν : Measure X) = -∫ x, f x ∂(ν : Measure X) := integral_neg f
  linarith

/-- Every `f ∈ blUnitBall X` satisfies `|∫ f ∂μ| ≤ blNorm μ`. -/
theorem abs_integral_le_blNorm (μ : FiniteMeasure X) {f : X → ℝ} (hf : f ∈ blUnitBall X) :
    |∫ x, f x ∂(μ : Measure X)| ≤ blNorm μ := by
  refine abs_le.mpr ⟨?_, le_csSup (bddAbove_integral_image_blUnitBall μ) ⟨f, hf, rfl⟩⟩
  have hneg : ∫ x, (-f) x ∂(μ : Measure X) ≤ blNorm μ :=
    le_csSup (bddAbove_integral_image_blUnitBall μ) ⟨-f, neg_mem_blUnitBall hf, rfl⟩
  have hiμ : ∫ x, (-f) x ∂(μ : Measure X) = -∫ x, f x ∂(μ : Measure X) := integral_neg f
  linarith

/-- Symmetric absolute-value representation of `FiniteMeasure.blDist`. -/
theorem blDist_eq_sSup_abs (μ ν : FiniteMeasure X) :
    blDist μ ν = sSup ((fun f : X → ℝ ↦
      |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|) '' blUnitBall X) := by
  have hne : (blUnitBall X).Nonempty := ⟨0, zero_mem_blUnitBall⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
  · rintro _ ⟨f, hf, rfl⟩
    exact (le_abs_self _).trans (le_csSup (bddAbove_abs_image_blUnitBall μ ν) ⟨f, hf, rfl⟩)
  · rintro _ ⟨f, hf, rfl⟩; exact abs_integral_sub_le_blDist μ ν hf

/-- Homogeneous bounded-Lipschitz scaling: if `|g x| ≤ B` and `|g x - g y| ≤ L * dist x y` with
`0 ≤ B` and `0 ≤ L`, then `|∫ g ∂μ - ∫ g ∂ν| ≤ (B + L) * blDist μ ν`. -/
theorem abs_integral_sub_le_add_mul_blDist (μ ν : FiniteMeasure X) {g : X → ℝ} {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hgB : ∀ x, |g x| ≤ B)
    (hgL : ∀ x y, |g x - g y| ≤ L * dist x y) :
    |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤ (B + L) * blDist μ ν := by
  set C : ℝ := B + L
  rcases eq_or_lt_of_le (add_nonneg hB hL : 0 ≤ C) with hC0 | hCpos
  · have hg0 : g = 0 := funext fun x ↦ abs_nonpos_iff.mp ((hgB x).trans (by linarith))
    have hC_eq : C = 0 := hC0.symm; rw [hg0, hC_eq]; simp
  · let f : X → ℝ := fun x ↦ C⁻¹ * g x
    have hf : f ∈ blUnitBall X := by
      refine ⟨C⁻¹ * B, by positivity, C⁻¹ * L, by positivity, fun x ↦ ?_, fun x y ↦ ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hCpos)]
        exact mul_le_mul_of_nonneg_left (hgB x) (inv_nonneg.mpr hCpos.le)
      · dsimp [f]; rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hCpos), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hgL x y) (inv_nonneg.mpr hCpos.le)
      · rw [← mul_add, inv_mul_cancel₀ hCpos.ne']
    have hgeq : ∀ x, g x = C * f x := fun x ↦ by
      dsimp [f]; rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
    have hiμ : ∫ x, g x ∂(μ : Measure X) = C * ∫ x, f x ∂(μ : Measure X) := by
      simp_rw [hgeq]; exact integral_const_mul C f
    have hiν : ∫ x, g x ∂(ν : Measure X) = C * ∫ x, f x ∂(ν : Measure X) := by
      simp_rw [hgeq]; exact integral_const_mul C f
    rw [hiμ, hiν, ← mul_sub, abs_mul, abs_of_pos hCpos]
    exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_blDist μ ν hf) hCpos.le

/-- `FiniteMeasure.blDist` is nonnegative. -/
@[simp] theorem blDist_nonneg (μ ν : FiniteMeasure X) : 0 ≤ blDist μ ν := by
  simpa using sub_integral_le_blDist μ ν (zero_mem_blUnitBall (X := X))

/-- `FiniteMeasure.blNorm` is nonnegative. -/
@[simp] theorem blNorm_nonneg (μ : FiniteMeasure X) : 0 ≤ blNorm μ := by
  simpa using abs_integral_le_blNorm μ (zero_mem_blUnitBall (X := X))

/-- Upper bound criterion for `FiniteMeasure.blDist`. -/
theorem blDist_le_iff {μ ν : FiniteMeasure X} {C : ℝ} :
    blDist μ ν ≤ C ↔
      ∀ f ∈ blUnitBall X, ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) ≤ C := by
  have hne : (blUnitBall X).Nonempty := ⟨0, zero_mem_blUnitBall⟩
  refine ⟨fun h f hf ↦ (sub_integral_le_blDist μ ν hf).trans h, fun h ↦ csSup_le (hne.image _) ?_⟩
  rintro _ ⟨f, hf, rfl⟩; exact h f hf

/-- The bounded-Lipschitz distance from a finite measure to itself is `0`. -/
@[simp, grind =] theorem blDist_self (μ : FiniteMeasure X) : blDist μ μ = 0 :=
  le_antisymm (blDist_le_iff.mpr fun _ _ ↦ by simp) (blDist_nonneg μ μ)

/-- The bounded-Lipschitz norm of a finite measure equals `(μ : Measure X).real Set.univ`. -/
theorem blNorm_eq_mass (μ : FiniteMeasure X) : blNorm μ = (μ : Measure X).real Set.univ := by
  have hne : (blUnitBall X).Nonempty := ⟨0, zero_mem_blUnitBall⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (abs_integral_le_measureReal_univ μ hf)
  · have hone : ∫ _ : X, (1 : ℝ) ∂(μ : Measure X) = (μ : Measure X).real Set.univ := by simp
    exact hone ▸ le_csSup (bddAbove_integral_image_blUnitBall μ)
      ⟨fun _ ↦ 1, const_one_mem_blUnitBall, rfl⟩

/-- The bounded-Lipschitz norm of `0 : FiniteMeasure X` is `0`. -/
@[simp, grind =] theorem blNorm_zero : blNorm (0 : FiniteMeasure X) = 0 := by simp [blNorm_eq_mass]

/-- The bounded-Lipschitz distance to `0` equals `blNorm`. -/
@[simp, grind =] theorem blDist_zero_right (μ : FiniteMeasure X) : blDist μ 0 = blNorm μ := by
  simp [blDist_def, blNorm_def]

/-- Symmetry of `FiniteMeasure.blDist`. -/
theorem blDist_comm (μ ν : FiniteMeasure X) : blDist μ ν = blDist ν μ := by
  rw [blDist_eq_sSup_abs, blDist_eq_sSup_abs]; congr 1 with r; simp only [mem_image, abs_sub_comm]

@[simp, grind =] theorem blDist_zero_left (μ : FiniteMeasure X) :
    blDist (0 : FiniteMeasure X) μ = blNorm μ := by rw [blDist_comm, blDist_zero_right]

/-- Triangle inequality for `FiniteMeasure.blDist`. -/
theorem blDist_triangle (μ ν ρ : FiniteMeasure X) : blDist μ ρ ≤ blDist μ ν + blDist ν ρ :=
  blDist_le_iff.mpr fun _ hf ↦ by
    linarith [sub_integral_le_blDist μ ν hf, sub_integral_le_blDist ν ρ hf]

/-- `blDist μ ν` is bounded by `blNorm μ + blNorm ν`. -/
theorem blDist_le_add_blNorm (μ ν : FiniteMeasure X) : blDist μ ν ≤ blNorm μ + blNorm ν := by
  simpa using blDist_triangle μ 0 ν

/-- Total-mass difference is bounded by `FiniteMeasure.blDist`. -/
theorem abs_measureReal_univ_sub_le_blDist (μ ν : FiniteMeasure X) :
    |(μ : Measure X).real Set.univ - (ν : Measure X).real Set.univ| ≤ blDist μ ν := by
  simpa using abs_integral_sub_le_blDist μ ν (const_one_mem_blUnitBall (X := X))
end PseudoMetric

section BorelSeparation
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Borel separation of `FiniteMeasure.blDist`**: on any Borel pseudometric space `X`, two finite
measures have bounded-Lipschitz distance `0` if and only if they are equal. -/
@[simp, grind =] theorem blDist_eq_zero_iff {μ ν : FiniteMeasure X} : blDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ blDist_self μ⟩
  let μm : Measure X := μ; let νm : Measure X := ν
  have hclosed : ∀ F : Set X, IsClosed F → μm F = νm F := fun F hF ↦ by
    have hreal : μm.real F = νm.real F := by
      have hseq : ∀ n : ℕ,
          ∫ x, (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) F x : ℝ) ∂μm =
          ∫ x, (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) F x : ℝ) ∂νm := fun n ↦ by
        set δ : ℝ := (1 : ℝ) / (n + 1); have hδ : 0 < δ := Nat.one_div_pos_of_nat
        have hgB : ∀ x, |(thickenedIndicator hδ F x : ℝ)| ≤ 1 := fun x ↦ by
          rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast thickenedIndicator_le_one hδ F x
        have hlip := lipschitzWith_thickenedIndicator hδ F
        have hgL : ∀ x y, |(thickenedIndicator hδ F x : ℝ) - (thickenedIndicator hδ F y : ℝ)| ≤
            (δ.toNNReal⁻¹ : ℝ≥0) * dist x y := fun x y ↦ by
          have hd := hlip.dist_le_mul x y; rwa [NNReal.dist_eq] at hd
        have hsub := abs_integral_sub_le_add_mul_blDist μ ν zero_le_one (NNReal.coe_nonneg _)
          hgB hgL
        rw [h0, mul_zero] at hsub; exact sub_eq_zero.mp (abs_nonpos_iff.mp hsub)
      have htμ := tendsto_integral_thickenedIndicator_of_isClosed (μ := μm) hF
        (fun n ↦ Nat.one_div_pos_of_nat (n := n)) tendsto_one_div_add_atTop_nhds_zero_nat
      have htν := tendsto_integral_thickenedIndicator_of_isClosed (μ := νm) hF
        (fun n ↦ Nat.one_div_pos_of_nat (n := n)) tendsto_one_div_add_atTop_nhds_zero_nat
      simp_rw [hseq] at htμ; exact tendsto_nhds_unique htμ htν
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {F : Set X | IsClosed F} := by
    rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
  exact Subtype.ext (ext_of_generate_finite (μ := μm) (ν := νm) {F : Set X | IsClosed F}
    hgen isPiSystem_isClosed (fun F hF ↦ hclosed F hF) (hclosed Set.univ isClosed_univ))
end BorelSeparation

/-! ### Part 3: Narrow Metrization, Completeness, and `BoundedLipschitzMeasure` -/

section CompactMetrization
private def lipschitzSubalgebra (X : Type*) [MetricSpace X] [CompactSpace X] :
    Subalgebra ℝ C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K f}
  mul_mem' := by
    rintro f g ⟨Kf, hKf⟩ ⟨Kg, hKg⟩
    refine ⟨‖f‖₊ * Kg + Kf * ‖g‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩; push_cast
    rw [Real.dist_eq, Pi.mul_apply, Pi.mul_apply,
      show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
    have hgf : |g x - g y| ≤ Kg * dist x y := by simpa [Real.dist_eq] using hKg.dist_le_mul x y
    have hff : |f x - f y| ≤ Kf * dist x y := by simpa [Real.dist_eq] using hKf.dist_le_mul x y
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul (f.norm_coe_le_norm x) hgf (abs_nonneg _) (norm_nonneg f))
      (mul_le_mul hff (g.norm_coe_le_norm y) (abs_nonneg _)
        (mul_nonneg (NNReal.coe_nonneg Kf) dist_nonneg))).trans_eq (by ring)
  one_mem' := ⟨0, LipschitzWith.const 1⟩
  add_mem' := by rintro f g ⟨Kf, hKf⟩ ⟨Kg, hKg⟩; exact ⟨Kf + Kg, hKf.add hKg⟩
  zero_mem' := ⟨0, LipschitzWith.const 0⟩
  algebraMap_mem' r := ⟨0, LipschitzWith.const r⟩

private lemma separatesPoints_lipschitzSubalgebra (X : Type*) [MetricSpace X] [CompactSpace X] :
    (lipschitzSubalgebra X).SeparatesPoints := fun x y hxy ↦ by
  let d : C(X, ℝ) := ⟨fun z ↦ dist z x, continuous_id.dist continuous_const⟩
  refine ⟨d, ⟨d, ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩, rfl⟩, ?_⟩
  · simpa [d, Real.dist_eq] using abs_dist_sub_le z₁ z₂ x
  · change dist x x ≠ dist y x; rw [dist_self]; exact (dist_pos.mpr hxy.symm).ne

private lemma totallyBounded_blUnitBall_bcf (X : Type*) [MetricSpace X] [CompactSpace X] :
    TotallyBounded {F : X →ᵇ ℝ | (F : X → ℝ) ∈ blUnitBall X} := by
  set A : Set (X →ᵇ ℝ) := {F : X →ᵇ ℝ | (F : X → ℝ) ∈ blUnitBall X}
  have hequi : Equicontinuous ((↑) : A → X → ℝ) := fun x ↦
    Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ Filter.eventually_iff_exists_mem.mpr
      ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, fun y hy F ↦
        ((lipschitzWith_one_of_mem_blUnitBall F.2).dist_le_mul x y).trans_lt
          (by simpa [one_mul, dist_comm] using Metric.mem_ball.mp hy)⟩
  exact (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc A
    (fun F x hF ↦ abs_le.mp (abs_le_one_of_mem_blUnitBall hF x)) hequi).totallyBounded.subset
    subset_closure

private lemma abs_integral_sub_le_mul_of_forall {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f₁ f₂ : X → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : μ.real Set.univ ≤ M) (hfg : ∀ x, |f₁ x - f₂ x| ≤ δ) :
    |∫ x, f₁ x ∂μ - ∫ x, f₂ x ∂μ| ≤ δ * M := by
  rw [← integral_sub h₁ h₂, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfg x)).trans
    (mul_le_mul_of_nonneg_left hM hδ)
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
/-- **Metrization of narrow convergence on compact metric spaces**: for a compact metric Borel
space `X`, `μs` converges narrowly to `μ` along `l` iff `blDist (μs i) μ → 0` along `l`. -/
theorem tendsto_iff_blDist_tendsto_zero {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i ↦ blDist (μs i) μ) l (𝓝 0) := by
  set M : ℝ := (μ : Measure X).real Set.univ + 1
  have hMpos : 0 < M := by positivity
  have hμM : (μ : Measure X).real Set.univ ≤ M := by dsimp [M]; linarith
  constructor
  · intro hμ; rw [Metric.tendsto_nhds]; intro ε hε
    set δ : ℝ := ε / (4 * M); have hδ : 0 < δ := by positivity
    set A : Set (X →ᵇ ℝ) := {F : X →ᵇ ℝ | (F : X → ℝ) ∈ blUnitBall X}
    obtain ⟨t, _, htfin, hcov⟩ :=
      Metric.finite_approx_of_totallyBounded (totallyBounded_blUnitBall_bcf X) δ hδ
    have hmass_tend : Tendsto (fun i ↦ (μs i : Measure X).real Set.univ) l
        (𝓝 ((μ : Measure X).real Set.univ)) := by
      simpa using (_root_.MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) 1
    have hmass_ev : ∀ᶠ i in l, (μs i : Measure X).real Set.univ < M :=
      hmass_tend.eventually (gt_mem_nhds (by dsimp [M]; linarith))
    have ht_ev : ∀ᶠ i in l, ∀ g ∈ t,
        |∫ x, g x ∂(μs i : Measure X) - ∫ x, g x ∂(μ : Measure X)| < ε / 4 :=
      (Filter.eventually_all_finite htfin).mpr fun g _ ↦
        (Metric.tendsto_nhds.mp
          ((_root_.MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) g)
          (ε / 4) (by positivity)).mono fun _ hi ↦ by rwa [Real.dist_eq] at hi
    filter_upwards [hmass_ev, ht_ev] with i hmi hti
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (blDist_nonneg _ _)]
    have hle : blDist (μs i) μ ≤ 3 * ε / 4 := blDist_le_iff.mpr fun f hf ↦ by
      let F : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, continuous_of_mem_blUnitBall hf⟩
      have hFA : F ∈ A := hf
      obtain ⟨g, hgt, hgball⟩ := mem_iUnion₂.mp (hcov hFA)
      have hfg : ∀ x, |f x - g x| ≤ δ := fun x ↦
        (BoundedContinuousFunction.dist_coe_le_dist x).trans (Metric.mem_ball.mp hgball).le
      have h1 : |∫ x, f x ∂(μs i : Measure X) - ∫ x, g x ∂(μs i : Measure X)| ≤ ε / 4 :=
        (abs_integral_sub_le_mul_of_forall _ (integrable_of_mem_blUnitBall hf (μs i))
          (g.integrable _) hδ.le hmi.le hfg).trans_eq (by dsimp [δ]; field_simp)
      have h2 : |∫ x, g x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X)| ≤ ε / 4 :=
        (abs_integral_sub_le_mul_of_forall _ (g.integrable _) (integrable_of_mem_blUnitBall hf μ)
          hδ.le hμM fun x ↦ by rw [abs_sub_comm]; exact hfg x).trans_eq (by dsimp [δ]; field_simp)
      linarith [hti g hgt,
        le_abs_self (∫ x, f x ∂(μs i : Measure X) - ∫ x, g x ∂(μs i : Measure X)),
        le_abs_self (∫ x, g x ∂(μs i : Measure X) - ∫ x, g x ∂(μ : Measure X)),
        le_abs_self (∫ x, g x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X))]
    linarith
  · intro hbl; rw [_root_.MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    rw [Metric.tendsto_nhds]; intro ε hε
    set δ : ℝ := ε / (3 * M); have hδ : 0 < δ := by positivity
    have hclosure := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (lipschitzSubalgebra X) (separatesPoints_lipschitzSubalgebra X)
    have hmem : g.toContinuousMap ∈ closure (lipschitzSubalgebra X : Set C(X, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe]; exact SetLike.mem_coe.mpr (hclosure.symm ▸ trivial)
    obtain ⟨h, ⟨Kh, hKh⟩, hgh_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    have hgh : ∀ x, |g x - h x| ≤ δ := fun x ↦
      (ContinuousMap.dist_apply_le_dist x).trans hgh_dist.le
    let h_bcf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact h
    have hh_tend : Tendsto (fun i ↦ |∫ x, h x ∂(μs i : Measure X) - ∫ x, h x ∂(μ : Measure X)|)
        l (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun i ↦ abs_integral_sub_le_add_mul_blDist (μs i) μ (norm_nonneg h_bcf)
          (NNReal.coe_nonneg Kh) (fun x ↦ h_bcf.norm_coe_le_norm x)
          (fun x y ↦ by simpa [Real.dist_eq] using hKh.dist_le_mul x y))
        (by simpa using hbl.const_mul (‖h_bcf‖ + (Kh : ℝ)))
    have hmass_ev : ∀ᶠ i in l, (μs i : Measure X).real Set.univ ≤ M :=
      (Metric.tendsto_nhds.mp hbl 1 zero_lt_one).mono fun i hi ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (blDist_nonneg _ _)] at hi
        have habs := (abs_le.mp ((abs_measureReal_univ_sub_le_blDist (μs i) μ).trans hi.le)).2
        linarith [show M = (μ : Measure X).real Set.univ + 1 from rfl]
    have hh_ev : ∀ᶠ i in l,
        |∫ x, h x ∂(μs i : Measure X) - ∫ x, h x ∂(μ : Measure X)| < ε / 3 :=
      (Metric.tendsto_nhds.mp hh_tend (ε / 3) (by positivity)).mono fun i hi ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (abs_nonneg _)] using hi
    filter_upwards [hmass_ev, hh_ev] with i hmi hhi; rw [Real.dist_eq]
    have h1 : |∫ x, g x ∂(μs i : Measure X) - ∫ x, h x ∂(μs i : Measure X)| ≤ ε / 3 :=
      (abs_integral_sub_le_mul_of_forall _ (g.integrable _) (h_bcf.integrable _)
        hδ.le hmi hgh).trans_eq (by dsimp [δ]; field_simp)
    have h2 : |∫ x, h x ∂(μ : Measure X) - ∫ x, g x ∂(μ : Measure X)| ≤ ε / 3 :=
      (abs_integral_sub_le_mul_of_forall _ (h_bcf.integrable _) (g.integrable _)
        hδ.le hμM fun x ↦ by rw [abs_sub_comm]; exact hgh x).trans_eq (by dsimp [δ]; field_simp)
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_lt.mp hhi).1, (abs_le.mp h2).1],
      by linarith [(abs_le.mp h1).2, (abs_lt.mp hhi).2, (abs_le.mp h2).2]⟩
end CompactMetrization
end FiniteMeasure

/-- Type wrapper equipping `FiniteMeasure X` with the bounded-Lipschitz metric `blDist` and the
induced Giry `MeasurableSpace`. -/
@[ext]
structure BoundedLipschitzMeasure (X : Type*) [MeasurableSpace X] where
  /-- Construct a `BoundedLipschitzMeasure` from its underlying `FiniteMeasure`. -/
  ofFiniteMeasure ::
  /-- The underlying `FiniteMeasure X`. -/
  toFiniteMeasure : FiniteMeasure X

namespace BoundedLipschitzMeasure
section Measurable
variable {X : Type*} [MeasurableSpace X]
@[simp] theorem toFiniteMeasure_ofFiniteMeasure (μ : FiniteMeasure X) :
    (ofFiniteMeasure μ).toFiniteMeasure = μ := by rfl

@[simp] theorem ofFiniteMeasure_toFiniteMeasure (μ : BoundedLipschitzMeasure X) :
    ofFiniteMeasure μ.toFiniteMeasure = μ := by rfl

/-- The zero finite measure in `BoundedLipschitzMeasure X`. -/
instance instZero : Zero (BoundedLipschitzMeasure X) := ⟨ofFiniteMeasure 0⟩

/-- Default element `0` of `BoundedLipschitzMeasure X`. -/
instance instInhabited : Inhabited (BoundedLipschitzMeasure X) := ⟨0⟩

@[simp, grind =] theorem toFiniteMeasure_zero :
    (0 : BoundedLipschitzMeasure X).toFiniteMeasure = 0 := by rfl

@[simp, grind =] theorem ofFiniteMeasure_zero : ofFiniteMeasure (0 : FiniteMeasure X) = 0 := by rfl

/-- When `X` is empty, `BoundedLipschitzMeasure X` is a subsingleton. -/
instance instSubsingleton [IsEmpty X] : Subsingleton (BoundedLipschitzMeasure X) :=
  ⟨fun _ _ ↦ BoundedLipschitzMeasure.ext
    (Subtype.ext (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s]))⟩

/-- When `X` is nonempty, `BoundedLipschitzMeasure X` is nontrivial. -/
instance instNontrivial [Nonempty X] : Nontrivial (BoundedLipschitzMeasure X) := by
  obtain ⟨μ, ν, hne⟩ := exists_pair_ne (FiniteMeasure X)
  exact ⟨⟨ofFiniteMeasure μ, ofFiniteMeasure ν, fun h ↦ hne (congrArg toFiniteMeasure h)⟩⟩

/-- `BoundedLipschitzMeasure X` carries the Giry `MeasurableSpace` from `FiniteMeasure X`. -/
instance instMeasurableSpace : MeasurableSpace (BoundedLipschitzMeasure X) :=
  MeasurableSpace.comap toFiniteMeasure inferInstance

/-- `toFiniteMeasure` is Giry measurable. -/
@[fun_prop] theorem measurable_toFiniteMeasure :
    Measurable (toFiniteMeasure : BoundedLipschitzMeasure X → FiniteMeasure X) :=
  measurable_iff_comap_le.mpr le_rfl

/-- `ofFiniteMeasure` is Giry measurable. -/
@[fun_prop] theorem measurable_ofFiniteMeasure :
    Measurable (ofFiniteMeasure : FiniteMeasure X → BoundedLipschitzMeasure X) := by
  rintro _ ⟨t, ht, rfl⟩; exact ht

/-- Canonical measurable equivalence between `BoundedLipschitzMeasure X` and `FiniteMeasure X`. -/
def measurableEquivFiniteMeasure : BoundedLipschitzMeasure X ≃ᵐ FiniteMeasure X where
  toFun := toFiniteMeasure
  invFun := ofFiniteMeasure
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_toFiniteMeasure
  measurable_invFun := measurable_ofFiniteMeasure

@[simp, grind =] theorem measurableEquivFiniteMeasure_apply (μ : BoundedLipschitzMeasure X) :
    measurableEquivFiniteMeasure μ = μ.toFiniteMeasure := by rfl

@[simp, grind =] theorem measurableEquivFiniteMeasure_symm_apply (μ : FiniteMeasure X) :
    measurableEquivFiniteMeasure.symm μ = ofFiniteMeasure μ := by rfl
end Measurable

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
/-- Bounded-Lipschitz norm on `BoundedLipschitzMeasure X`. -/
noncomputable instance instNorm : Norm (BoundedLipschitzMeasure X) :=
  ⟨fun μ ↦ FiniteMeasure.blNorm μ.toFiniteMeasure⟩

@[grind =] theorem norm_def (μ : BoundedLipschitzMeasure X) :
    ‖μ‖ = FiniteMeasure.blNorm μ.toFiniteMeasure := by rfl

/-- Bounded-Lipschitz pseudometric structure on `BoundedLipschitzMeasure X`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (BoundedLipschitzMeasure X) where
  dist μ ν := FiniteMeasure.blDist μ.toFiniteMeasure ν.toFiniteMeasure
  dist_self μ := FiniteMeasure.blDist_self μ.toFiniteMeasure
  dist_comm μ ν := FiniteMeasure.blDist_comm μ.toFiniteMeasure ν.toFiniteMeasure
  dist_triangle μ ν ρ :=
    FiniteMeasure.blDist_triangle μ.toFiniteMeasure ν.toFiniteMeasure ρ.toFiniteMeasure

@[simp, grind =] theorem dist_eq (μ ν : BoundedLipschitzMeasure X) :
    dist μ ν = FiniteMeasure.blDist μ.toFiniteMeasure ν.toFiniteMeasure := by rfl
end PseudoMetric

section Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
/-- On a metric Borel space `X`, `BoundedLipschitzMeasure X` is a `MetricSpace`. -/
noncomputable instance instMetricSpace : MetricSpace (BoundedLipschitzMeasure X) where
  toPseudoMetricSpace := inferInstance
  eq_of_dist_eq_zero h := BoundedLipschitzMeasure.ext (FiniteMeasure.blDist_eq_zero_iff.mp h)
end Metric

section Compact
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
/-- On a compact metric Borel space `X`, `BoundedLipschitzMeasure X` is homeomorphic to
`FiniteMeasure X`. -/
noncomputable def homeomorphFiniteMeasure : BoundedLipschitzMeasure X ≃ₜ FiniteMeasure X where
  toFun := toFiniteMeasure
  invFun := ofFiniteMeasure
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro μ
    rw [ContinuousAt, FiniteMeasure.tendsto_iff_blDist_tendsto_zero]
    simpa [dist_self] using (tendsto_id.dist tendsto_const_nhds :
      Tendsto (fun ν : BoundedLipschitzMeasure X ↦ dist ν μ) (𝓝 μ) (𝓝 (dist μ μ)))
  continuous_invFun := by
    rw [continuous_iff_continuousAt]; intro μ
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hbl : Tendsto (fun ν : FiniteMeasure X ↦ FiniteMeasure.blDist ν μ) (𝓝 μ) (𝓝 0) :=
      FiniteMeasure.tendsto_iff_blDist_tendsto_zero.mp tendsto_id
    exact (Metric.tendsto_nhds.mp hbl ε hε).mono fun ν hν ↦ by
      simpa [dist_eq, Real.dist_eq, abs_of_nonneg (FiniteMeasure.blDist_nonneg _ _)] using hν

@[simp, grind =] theorem homeomorphFiniteMeasure_apply (μ : BoundedLipschitzMeasure X) :
    homeomorphFiniteMeasure μ = μ.toFiniteMeasure := by rfl

@[simp, grind =] theorem homeomorphFiniteMeasure_symm_apply (μ : FiniteMeasure X) :
    homeomorphFiniteMeasure.symm μ = ofFiniteMeasure μ := by rfl

/-- Second countability of `BoundedLipschitzMeasure X` on a compact metric Borel space `X`. -/
instance instSecondCountableTopology : SecondCountableTopology (BoundedLipschitzMeasure X) :=
  (homeomorphFiniteMeasure (X := X)).isEmbedding.secondCountableTopology

/-- Separability of `BoundedLipschitzMeasure X` on a compact metric Borel space `X`. -/
instance instSeparableSpace : SeparableSpace (BoundedLipschitzMeasure X) := inferInstance

/-- Giry–Borel coincidence on `BoundedLipschitzMeasure X` on a compact metric Borel space `X`. -/
instance instBorelSpace : BorelSpace (BoundedLipschitzMeasure X) :=
  (homeomorphFiniteMeasure (X := X)).isInducing.borelSpace_finiteMeasure rfl

/-- **Completeness of `BoundedLipschitzMeasure X`** on a compact metric Borel space `X`. -/
instance instCompleteSpace : CompleteSpace (BoundedLipschitzMeasure X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hu.isBounded_range
  let M : ℝ≥0 := R.toNNReal
  have humass : ∀ n : ℕ, (u n).toFiniteMeasure.mass ≤ M := fun n ↦ by
    have hd : dist (u n) 0 ≤ R := Metric.mem_closedBall.mp (hR (mem_range_self n))
    rw [dist_eq, toFiniteMeasure_zero, FiniteMeasure.blDist_zero_right,
      FiniteMeasure.blNorm_eq_mass, ← FiniteMeasure.coe_mass_eq_measureReal_univ] at hd
    exact NNReal.le_toNNReal_of_coe_le hd
  have hK_comp : IsCompact ((homeomorphFiniteMeasure (X := X)).symm ''
      {ν : FiniteMeasure X | ν.mass ≤ M}) :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X M).image
      (homeomorphFiniteMeasure (X := X)).symm.continuous
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    hK_comp.tendsto_subseq fun n ↦ ⟨(u n).toFiniteMeasure, humass n, rfl⟩
  exact ⟨μ, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hlim⟩

/-- `BoundedLipschitzMeasure X` is a Polish space when `X` is a compact metric Borel space. -/
instance instPolishSpace : PolishSpace (BoundedLipschitzMeasure X) := inferInstance
end Compact
end BoundedLipschitzMeasure

/-! ### Part 4: Comparison with Quadratic Couplings and `2`-Wasserstein Distance -/

namespace FiniteMeasure

/-- **Random-variable quadratic coupling bound for `blDist`**: if `X, Y : Ω → E` are almost
everywhere measurable on a probability space `(Ω, P)` with `dist (X ω) (Y ω) ^ 2` integrable, and
`μ, ν : FiniteMeasure E` have laws `P.map X` and `P.map Y`, then
`blDist μ ν ≤ √(∫ ω, dist (X ω) (Y ω) ^ 2 ∂P)`. -/
theorem blDist_le_sqrt_integral_dist_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hint : Integrable (fun ω ↦ dist (X ω) (Y ω) ^ 2) P) {μ ν : FiniteMeasure E}
    (hμ : (μ : Measure E) = P.map X) (hν : (ν : Measure E) = P.map Y) :
    blDist μ ν ≤ Real.sqrt (∫ ω, dist (X ω) (Y ω) ^ 2 ∂P) := by
  set S : ℝ := ∫ ω, dist (X ω) (Y ω) ^ 2 ∂P
  have hS0 : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
  refine blDist_le_iff.mpr fun f hf ↦ ?_
  have hf_cont : Continuous f := continuous_of_mem_blUnitBall hf
  have hfX_int : Integrable (fun ω ↦ f (X ω)) P :=
    Integrable.of_bound (hf_cont.aestronglyMeasurable.comp_aemeasurable hX) 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_blUnitBall hf (X ω))
  have hfY_int : Integrable (fun ω ↦ f (Y ω)) P :=
    Integrable.of_bound (hf_cont.aestronglyMeasurable.comp_aemeasurable hY) 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_blUnitBall hf (Y ω))
  have habs_int : Integrable (fun ω ↦ |f (X ω) - f (Y ω)|) P := (hfX_int.sub hfY_int).abs
  have hmap_sub : ∫ e, f e ∂(μ : Measure E) - ∫ e, f e ∂(ν : Measure E) ≤
      ∫ ω, |f (X ω) - f (Y ω)| ∂P := by
    rw [hμ, hν, integral_map hX hf_cont.aestronglyMeasurable,
      integral_map hY hf_cont.aestronglyMeasurable, ← integral_sub hfX_int hfY_int]
    exact integral_mono (hfX_int.sub hfY_int) habs_int fun ω ↦ le_abs_self _
  have hr_bound : ∀ r : ℝ, 0 < r → ∫ ω, |f (X ω) - f (Y ω)| ∂P ≤ r / 2 + S / (2 * r) :=
      fun r hr ↦ by
    have hdom_int : Integrable (fun ω ↦ r / 2 + dist (X ω) (Y ω) ^ 2 / (2 * r)) P :=
      (integrable_const (r / 2)).add (hint.div_const (2 * r))
    have hpt : ∀ ω, |f (X ω) - f (Y ω)| ≤ r / 2 + dist (X ω) (Y ω) ^ 2 / (2 * r) := fun ω ↦ by
      refine (abs_sub_le_dist_of_mem_blUnitBall hf (X ω) (Y ω)).trans ?_
      suffices 0 ≤ r / 2 + dist (X ω) (Y ω) ^ 2 / (2 * r) - dist (X ω) (Y ω) by linarith
      rw [show r / 2 + dist (X ω) (Y ω) ^ 2 / (2 * r) - dist (X ω) (Y ω) =
        (dist (X ω) (Y ω) - r) ^ 2 / (2 * r) by field_simp; ring]; positivity
    calc ∫ ω, |f (X ω) - f (Y ω)| ∂P
        ≤ ∫ ω, (r / 2 + dist (X ω) (Y ω) ^ 2 / (2 * r)) ∂P := integral_mono habs_int hdom_int hpt
      _ = (∫ _, r / 2 ∂P) + ∫ ω, dist (X ω) (Y ω) ^ 2 / (2 * r) ∂P :=
          integral_add (integrable_const _) (hint.div_const _)
      _ = r / 2 + S / (2 * r) := by simp [S, integral_div]
  rcases eq_or_lt_of_le hS0 with hS_zero | hS_pos
  · rw [← hS_zero, Real.sqrt_zero]
    exact hmap_sub.trans (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa [← hS_zero] using hr_bound (2 * ε) (by positivity))
  · have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos_of_pos hS_pos
    refine hmap_sub.trans ((hr_bound (Real.sqrt S) hsqrt_pos).trans ?_)
    have hdiv : S / (2 * Real.sqrt S) = Real.sqrt S / 2 := by
      rw [div_eq_iff (by positivity)]
      calc S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hS0).symm
        _ = Real.sqrt S / 2 * (2 * Real.sqrt S) := by ring
    linarith

/-- **Domination of `blDist` by `2`-Wasserstein distance** on any Polish metric Borel space `X`. -/
theorem blDist_le_wassersteinDist_two {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : TauCeti.WassersteinSpace 2 X) :
    blDist (μ : ProbabilityMeasure X).toFiniteMeasure
        (ν : ProbabilityMeasure X).toFiniteMeasure ≤ dist μ ν := by
  refine blDist_le_iff.mpr fun f hf ↦ ?_
  have hμ_int : Integrable f ((μ : ProbabilityMeasure X) : Measure X) :=
    integrable_of_mem_blUnitBall hf (μ : ProbabilityMeasure X).toFiniteMeasure
  have hν_int : Integrable f ((ν : ProbabilityMeasure X) : Measure X) :=
    integrable_of_mem_blUnitBall hf (ν : ProbabilityMeasure X).toFiniteMeasure
  have hed := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
    (lipschitzWith_one_of_mem_blUnitBall hf) hμ_int hν_int).trans
    (TauCeti.wassersteinEDist_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _)
  have hne_top := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  rw [TauCeti.WassersteinSpace.dist_def]
  rcases le_or_gt (∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
      ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)) 0 with hle0 | hpos
  · exact hle0.trans ENNReal.toReal_nonneg
  · have htr := ENNReal.toReal_mono hne_top hed
    rw [ENNReal.toReal_ofReal hpos.le] at htr; exact htr

/-! ### Part 5: Concrete Dirac and Oscillatory Density Witnesses on `[0, 1]` -/
section Dirac
/-- The Dirac point mass at `x : X` bundled as an element of `FiniteMeasure X`. -/
noncomputable def dirac {X : Type*} [MeasurableSpace X] (x : X) : FiniteMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

lemma dirac_def {X : Type*} [MeasurableSpace X] (x : X) :
    dirac x = ⟨Measure.dirac x, inferInstance⟩ := by rfl

@[simp, grind =] theorem coe_dirac {X : Type*} [MeasurableSpace X] (x : X) :
    (dirac x : Measure X) = Measure.dirac x := by rfl

@[simp, grind =] theorem dirac_mass {X : Type*} [MeasurableSpace X] (x : X) :
    (dirac x).mass = 1 := by
  rw [← ENNReal.coe_inj, _root_.MeasureTheory.FiniteMeasure.ennreal_mass, coe_dirac]; simp

/-- **Exact closed-form bounded-Lipschitz distance between Dirac measures**: on any pseudometric
space `X` whose open sets are measurable,
`blDist (dirac x) (dirac y) = 2 * dist x y / (dist x y + 2)`. -/
theorem blDist_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x y : X) :
    blDist (dirac x) (dirac y) = 2 * dist x y / (dist x y + 2) := by
  set d : ℝ := dist x y
  have hd : 0 ≤ d := dist_nonneg; have hd2 : 0 < d + 2 := by positivity
  refine le_antisymm (blDist_le_iff.mpr fun f hf ↦ ?_) ?_
  · have hcont : Continuous f := continuous_of_mem_blUnitBall hf
    rw [coe_dirac, coe_dirac, integral_dirac' _ _ hcont.stronglyMeasurable,
      integral_dirac' _ _ hcont.stronglyMeasurable]
    rcases hf with ⟨B, hB, L, hL, hBf, hLf, hBL⟩
    have hb1 : f x - f y ≤ 2 * B := by linarith [(abs_le.mp (hBf x)).2, (abs_le.mp (hBf y)).1]
    have hb2 : f x - f y ≤ L * d := (le_abs_self _).trans (hLf x y)
    rw [le_div_iff₀ hd2]
    calc (f x - f y) * (d + 2) = (f x - f y) * d + (f x - f y) * 2 := by ring
      _ ≤ (2 * B) * d + (L * d) * 2 := add_le_add (mul_le_mul_of_nonneg_right hb1 hd)
          (mul_le_mul_of_nonneg_right hb2 zero_le_two)
      _ = 2 * d * (B + L) := by ring
      _ ≤ 2 * d * 1 := mul_le_mul_of_nonneg_left hBL (by positivity)
      _ = 2 * d := mul_one _
  · let f : X → ℝ := fun z ↦ max (-d / (d + 2)) ((d - 2 * dist z x) / (d + 2))
    have hf : f ∈ blUnitBall X := by
      refine ⟨d / (d + 2), by positivity, 2 / (d + 2), by positivity, fun z ↦ ?_, fun z w ↦ ?_, ?_⟩
      · refine abs_le.mpr ⟨(by ring_nf : -(d / (d + 2)) = -d / (d + 2)) ▸ le_max_left _ _,
          max_le (div_le_div_of_nonneg_right (by linarith) hd2.le)
            (div_le_div_of_nonneg_right (by linarith [dist_nonneg (x := z) (y := x)]) hd2.le)⟩
      · refine (abs_max_sub_max_le _ _ _).trans ?_
        rw [show (d - 2 * dist z x) / (d + 2) - (d - 2 * dist w x) / (d + 2) =
            2 / (d + 2) * (dist w x - dist z x) by ring,
          abs_mul, abs_of_pos (by positivity), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (abs_dist_sub_le z w x) (by positivity)
      · rw [← add_div, div_self hd2.ne']
    have hcont : Continuous f := continuous_of_mem_blUnitBall hf
    have heval := sub_integral_le_blDist (dirac x) (dirac y) hf
    rw [coe_dirac, coe_dirac, integral_dirac' _ _ hcont.stronglyMeasurable,
      integral_dirac' _ _ hcont.stronglyMeasurable] at heval
    have hfx : f x = d / (d + 2) := by
      dsimp [f]; rw [dist_self, mul_zero, sub_zero, max_eq_right]
      exact div_le_div_of_nonneg_right (by linarith) hd2.le
    have hfy : f y = -d / (d + 2) := by
      dsimp [f]; rw [dist_comm y x, show (d - 2 * d) / (d + 2) = -d / (d + 2) by ring, max_self]
    rw [hfx, hfy] at heval
    linarith [show d / (d + 2) - -d / (d + 2) = 2 * d / (d + 2) by ring]

/-- Upper bound `blDist (dirac x) (dirac y) ≤ dist x y`. -/
theorem blDist_dirac_le_dist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x y : X) : blDist (dirac x) (dirac y) ≤ dist x y := by
  rw [blDist_dirac]; have hd : 0 ≤ dist x y := dist_nonneg; rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- On `Set.Icc (0 : ℝ) 1`, `blDist (dirac x) (dirac y) ≤ dist x y`. -/
theorem blDist_dirac_unitInterval_le_dist (x y : Set.Icc (0 : ℝ) 1) :
    blDist (dirac x) (dirac y) ≤ dist x y := blDist_dirac_le_dist x y

/-- **Sharp Dirac evaluation at `[0, 1]` endpoints**: `blDist (dirac 0) (dirac 1) = 2 / 3`. -/
theorem blDist_dirac_zero_one_unitInterval :
    blDist (dirac (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) (dirac ⟨1, by norm_num⟩) = 2 / 3 := by
  rw [blDist_dirac]
  have hd : dist (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ⟨1, by norm_num⟩ = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num
  rw [hd]; norm_num
end Dirac
end FiniteMeasure

section OscillatoryWitness
/-- Positive-phase oscillatory probability density `1 + sin(2π m v)` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def oscillatoryDensityPos (m : ℕ) (v : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 + Real.sin (2 * Real.pi * m * (v : ℝ))

lemma oscillatoryDensityPos_def (m : ℕ) (v : Set.Icc (0 : ℝ) 1) :
    oscillatoryDensityPos m v = 1 + Real.sin (2 * Real.pi * m * (v : ℝ)) := by rfl

/-- Negative-phase oscillatory probability density `1 - sin(2π m v)` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def oscillatoryDensityNeg (m : ℕ) (v : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 - Real.sin (2 * Real.pi * m * (v : ℝ))

lemma oscillatoryDensityNeg_def (m : ℕ) (v : Set.Icc (0 : ℝ) 1) :
    oscillatoryDensityNeg m v = 1 - Real.sin (2 * Real.pi * m * (v : ℝ)) := by rfl

/-- Unit-bounded oscillatory test function `sin(2π m v)` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def oscillatoryTestFun (m : ℕ) (v : Set.Icc (0 : ℝ) 1) : ℝ :=
  Real.sin (2 * Real.pi * m * (v : ℝ))

lemma oscillatoryTestFun_def (m : ℕ) (v : Set.Icc (0 : ℝ) 1) :
    oscillatoryTestFun m v = Real.sin (2 * Real.pi * m * (v : ℝ)) := by rfl

theorem oscillatoryDensityPos_mem_Icc (m : ℕ) (v : Set.Icc (0 : ℝ) 1) :
    oscillatoryDensityPos m v ∈ Set.Icc 0 2 := by
  rw [oscillatoryDensityPos_def]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * m * (v : ℝ))],
    by linarith [Real.sin_le_one (2 * Real.pi * m * (v : ℝ))]⟩

theorem oscillatoryDensityNeg_mem_Icc (m : ℕ) (v : Set.Icc (0 : ℝ) 1) :
    oscillatoryDensityNeg m v ∈ Set.Icc 0 2 := by
  rw [oscillatoryDensityNeg_def]
  exact ⟨by linarith [Real.sin_le_one (2 * Real.pi * m * (v : ℝ))],
    by linarith [Real.neg_one_le_sin (2 * Real.pi * m * (v : ℝ))]⟩

/-- `oscillatoryTestFun m` is uniformly bounded in absolute value by `1`. -/
theorem abs_oscillatoryTestFun_le_one (m : ℕ) (v : Set.Icc (0 : ℝ) 1) :
    |oscillatoryTestFun m v| ≤ 1 := by rw [oscillatoryTestFun_def]; exact Real.abs_sin_le_one _

private lemma isFiniteMeasure_withDensity_oscillatory {ρ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hρ : ∀ v, ρ v ≤ 2) :
    IsFiniteMeasure
      ((volume : Measure (Set.Icc (0 : ℝ) 1)).withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal (hρ v)).trans_lt
    ((lintegral_const _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))

/-- Finite measure on `Set.Icc (0 : ℝ) 1` with density `1 + sin(2π m v)` against Lebesgue. -/
noncomputable def oscillatoryMeasurePos (m : ℕ) : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨(volume : Measure (Set.Icc (0 : ℝ) 1)).withDensity
      (fun v ↦ ENNReal.ofReal (oscillatoryDensityPos m v)),
    isFiniteMeasure_withDensity_oscillatory fun v ↦ (oscillatoryDensityPos_mem_Icc m v).2⟩

lemma oscillatoryMeasurePos_def (m : ℕ) :
    (oscillatoryMeasurePos m : Measure (Set.Icc (0 : ℝ) 1)) =
      (volume : Measure (Set.Icc (0 : ℝ) 1)).withDensity
        (fun v ↦ ENNReal.ofReal (oscillatoryDensityPos m v)) := by rfl

/-- Finite measure on `Set.Icc (0 : ℝ) 1` with density `1 - sin(2π m v)` against Lebesgue. -/
noncomputable def oscillatoryMeasureNeg (m : ℕ) : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨(volume : Measure (Set.Icc (0 : ℝ) 1)).withDensity
      (fun v ↦ ENNReal.ofReal (oscillatoryDensityNeg m v)),
    isFiniteMeasure_withDensity_oscillatory fun v ↦ (oscillatoryDensityNeg_mem_Icc m v).2⟩

lemma oscillatoryMeasureNeg_def (m : ℕ) :
    (oscillatoryMeasureNeg m : Measure (Set.Icc (0 : ℝ) 1)) =
      (volume : Measure (Set.Icc (0 : ℝ) 1)).withDensity
        (fun v ↦ ENNReal.ofReal (oscillatoryDensityNeg m v)) := by rfl

private lemma cint {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) : IntervalIntegrable g volume a b :=
  hg.intervalIntegrable a b

private lemma integral_withDensity_unitInterval {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρ0 : ∀ v : Set.Icc (0 : ℝ) 1, 0 ≤ ρ v) (h : ℝ → ℝ) :
    (∫ v, h (v : ℝ) ∂((volume : Measure (Set.Icc (0 : ℝ) 1)).withDensity
      fun v ↦ ENNReal.ofReal (ρ v))) = ∫ t in (0 : ℝ)..1, ρ t * h t := by
  have hc : Continuous (fun v : Set.Icc (0 : ℝ) 1 ↦ ρ v) := hρ_cont.comp continuous_subtype_val
  rw [integral_withDensity_eq_integral_toReal_smul₀ hc.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun v : Set.Icc (0 : ℝ) 1 ↦ (ENNReal.ofReal (ρ v)).toReal • h (v : ℝ)) =
      fun v : Set.Icc (0 : ℝ) 1 ↦ ρ v * h (v : ℝ) :=
    funext fun v ↦ by rw [ENNReal.toReal_ofReal (hρ0 v), smul_eq_mul]
  rw [hcongr, unitInterval.volume_def,
    integral_subtype_comap measurableSet_Icc (fun t ↦ ρ t * h t),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_withDensity_oscillatoryPos (m : ℕ) (h : ℝ → ℝ) :
    (∫ v, h (v : ℝ) ∂(oscillatoryMeasurePos m : Measure (Set.Icc (0 : ℝ) 1))) =
      ∫ t in (0 : ℝ)..1, (1 + Real.sin (2 * Real.pi * m * t)) * h t :=
  oscillatoryMeasurePos_def m ▸ integral_withDensity_unitInterval
    (ρ := fun t ↦ 1 + Real.sin (2 * Real.pi * m * t)) (by fun_prop)
    (fun v ↦ (oscillatoryDensityPos_mem_Icc m v).1) h

private lemma integral_withDensity_oscillatoryNeg (m : ℕ) (h : ℝ → ℝ) :
    (∫ v, h (v : ℝ) ∂(oscillatoryMeasureNeg m : Measure (Set.Icc (0 : ℝ) 1))) =
      ∫ t in (0 : ℝ)..1, (1 - Real.sin (2 * Real.pi * m * t)) * h t :=
  oscillatoryMeasureNeg_def m ▸ integral_withDensity_unitInterval
    (ρ := fun t ↦ 1 - Real.sin (2 * Real.pi * m * t)) (by fun_prop)
    (fun v ↦ (oscillatoryDensityNeg_mem_Icc m v).1) h

private lemma intervalIntegral_sin_two_pi_mul_nat {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * m * t)) = 0 := by
  have hc : (2 * Real.pi * (m : ℝ)) ≠ 0 := by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm); positivity
  rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u) hc, integral_sin, mul_zero,
    mul_one, show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring,
    Real.cos_nat_mul_two_pi m]; simp

/-- For every `m ≥ 1`, `oscillatoryMeasurePos m` has total mass `1`. -/
theorem oscillatoryMeasurePos_mass {m : ℕ} (hm : 1 ≤ m) : (oscillatoryMeasurePos m).mass = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_one, FiniteMeasure.coe_mass_eq_measureReal_univ]
  have h1 := integral_withDensity_oscillatoryPos m (fun _ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  rw [h1, intervalIntegral.integral_add (cint continuous_const _ _) (cint (by fun_prop) _ _),
    intervalIntegral_sin_two_pi_mul_nat hm]; simp

/-- For every `m ≥ 1`, `oscillatoryMeasureNeg m` has total mass `1`. -/
theorem oscillatoryMeasureNeg_mass {m : ℕ} (hm : 1 ≤ m) : (oscillatoryMeasureNeg m).mass = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_one, FiniteMeasure.coe_mass_eq_measureReal_univ]
  have h1 := integral_withDensity_oscillatoryNeg m (fun _ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  rw [h1, intervalIntegral.integral_sub (cint continuous_const _ _) (cint (by fun_prop) _ _),
    intervalIntegral_sin_two_pi_mul_nat hm]; simp

/-- **High-frequency `blDist` decay**: for every `m ≥ 1`,
`FiniteMeasure.blDist (oscillatoryMeasurePos m) (oscillatoryMeasureNeg m) ≤ 1 / m`. -/
theorem blDist_oscillatoryMeasurePos_oscillatoryMeasureNeg_le {m : ℕ} (hm : 1 ≤ m) :
    FiniteMeasure.blDist (oscillatoryMeasurePos m) (oscillatoryMeasureNeg m) ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  refine FiniteMeasure.blDist_le_iff.mpr fun f hf ↦ ?_
  let F : ℝ → ℝ := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  have hF_lip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    refine (abs_sub_le_dist_of_mem_blUnitBall hf _ _).trans ?_
    rw [Subtype.dist_eq, Set.coe_projIcc, Set.coe_projIcc, Real.dist_eq]
    refine (abs_max_sub_max_le 0 _ _).trans ?_
    cases le_total 1 s <;> cases le_total 1 t <;> simp only [min_eq_left, min_eq_right, *] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (s - t), neg_abs_le (s - t)]
  have hF_restrict : ∀ v : Set.Icc (0 : ℝ) 1, F (v : ℝ) = f v :=
    fun v ↦ congrArg f (Set.projIcc_val zero_le_one v)
  have hi_pos : (∫ v, f v ∂(oscillatoryMeasurePos m : Measure (Set.Icc (0 : ℝ) 1))) =
      ∫ t in (0 : ℝ)..1, (1 + Real.sin (2 * Real.pi * m * t)) * F t := by
    simpa only [hF_restrict] using integral_withDensity_oscillatoryPos m F
  have hi_neg : (∫ v, f v ∂(oscillatoryMeasureNeg m : Measure (Set.Icc (0 : ℝ) 1))) =
      ∫ t in (0 : ℝ)..1, (1 - Real.sin (2 * Real.pi * m * t)) * F t := by
    simpa only [hF_restrict] using integral_withDensity_oscillatoryNeg m F
  have hF_cont : Continuous F := hF_lip.continuous
  rw [hi_pos, hi_neg, ← intervalIntegral.integral_sub (cint (by fun_prop) _ _)
    (cint (by fun_prop) _ _),
    show (fun t : ℝ ↦ (1 + Real.sin (2 * Real.pi * m * t)) * F t -
      (1 - Real.sin (2 * Real.pi * m * t)) * F t) =
      fun t : ℝ ↦ 2 * (Real.sin (2 * Real.pi * m * t) * F t) by ext t; ring,
    intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * m * t) * F t
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hpart : ∑ k ∈ Finset.range m, ∫ t in ((k : ℝ) / m)..(((k + 1 : ℕ) : ℝ) / m), g t =
      ∫ t in (0 : ℝ)..1, g t := by
    simpa [div_self hm_pos.ne'] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) / m) (n := m) fun k _ ↦ cint hg_cont _ _
  rw [← hpart]
  set δ : ℝ := 1 / (2 * (m : ℝ)); have hδ_pos : 0 < δ := by positivity
  have hterm : ∀ k ∈ Finset.range m,
      (∫ t in ((k : ℝ) / m)..(((k + 1 : ℕ) : ℝ) / m), g t) ≤ 1 / (4 * (m : ℝ) ^ 2) := fun k _ ↦ by
    set a : ℝ := (k : ℝ) / m
    have hb : (((k + 1 : ℕ) : ℝ) / m) = a + 2 * δ := by dsimp [a, δ]; push_cast; field_simp
    rw [hb, ← intervalIntegral.integral_add_adjacent_intervals
      (b := a + δ) (cint hg_cont _ _) (cint hg_cont _ _)]
    have hshift : (∫ t in (a + δ)..(a + 2 * δ), g t) = ∫ u in a..(a + δ), g (u + δ) := by
      have hc := (intervalIntegral.integral_comp_add_right g δ (a := a) (b := a + δ)).symm
      rwa [show a + δ + δ = a + 2 * δ by ring] at hc
    rw [hshift, ← intervalIntegral.integral_add (f := g) (g := fun u ↦ g (u + δ))
      (cint hg_cont _ _) (cint (by fun_prop) _ _)]
    have hpair : ∀ u : ℝ, g u + g (u + δ) =
        Real.sin (2 * Real.pi * m * u) * (F u - F (u + δ)) := fun u ↦ by
      dsimp [g]; rw [show 2 * Real.pi * (m : ℝ) * (u + δ) = 2 * Real.pi * (m : ℝ) * u + Real.pi by
        dsimp [δ]; field_simp, Real.sin_add_pi]; ring
    simp_rw [hpair]; have hab_le : a ≤ a + δ := by linarith
    refine (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs hab_le).trans ?_)
    have hpt : ∀ u, |Real.sin (2 * Real.pi * m * u) * (F u - F (u + δ))| ≤ δ := fun u ↦ by
      rw [abs_mul]
      have hFu : |F u - F (u + δ)| ≤ δ := by
        simpa [Real.dist_eq, abs_of_pos hδ_pos] using hF_lip.dist_le_mul u (u + δ)
      exact (mul_le_mul (Real.abs_sin_le_one _) hFu (abs_nonneg _) zero_le_one).trans
        (one_mul δ).le
    refine (intervalIntegral.integral_mono_on hab_le (cint (by fun_prop) _ _)
      (cint continuous_const _ _) fun u _ ↦ hpt u).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [δ]; field_simp; ring_nf; exact le_rfl
  calc 2 * ∑ k ∈ Finset.range m, ∫ t in ((k : ℝ) / m)..(((k + 1 : ℕ) : ℝ) / m), g t
      ≤ 2 * ∑ _k ∈ Finset.range m, (1 / (4 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le_two
    _ = 1 / (2 * (m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp; ring
    _ ≤ 1 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith

/-- **Persistence of bounded-test integral discrepancy**: testing `oscillatoryMeasurePos m` vs
`oscillatoryMeasureNeg m` against `oscillatoryTestFun m` yields exact difference `1` for `m ≥ 1`. -/
theorem integral_oscillatoryTestFun_sub_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (∫ v, oscillatoryTestFun m v ∂(oscillatoryMeasurePos m : Measure (Set.Icc (0 : ℝ) 1))) -
      (∫ v, oscillatoryTestFun m v ∂(oscillatoryMeasureNeg m : Measure (Set.Icc (0 : ℝ) 1))) =
      1 := by
  simp_rw [oscillatoryTestFun_def]
  rw [integral_withDensity_oscillatoryPos m (fun t ↦ Real.sin (2 * Real.pi * m * t)),
    integral_withDensity_oscillatoryNeg m (fun t ↦ Real.sin (2 * Real.pi * m * t)),
    ← intervalIntegral.integral_sub (cint (by fun_prop) _ _) (cint (by fun_prop) _ _)]
  set c : ℝ := 4 * Real.pi * m
  have hc : c ≠ 0 := by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm); positivity
  have htrig : (fun t : ℝ ↦
      (1 + Real.sin (2 * Real.pi * m * t)) * Real.sin (2 * Real.pi * m * t) -
      (1 - Real.sin (2 * Real.pi * m * t)) * Real.sin (2 * Real.pi * m * t)) =
      fun t : ℝ ↦ 1 - Real.cos (c * t) := funext fun t ↦ by
    rw [show c * t = 2 * (2 * Real.pi * (m : ℝ) * t) by dsimp [c]; ring, Real.cos_two_mul]
    linarith [Real.sin_sq (2 * Real.pi * m * t)]
  rw [htrig, intervalIntegral.integral_sub (cint continuous_const _ _) (cint (by fun_prop) _ _),
    intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) hc, integral_cos, mul_zero,
    mul_one, show c = ((4 * m : ℕ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring,
    Real.sin_nat_mul_pi (4 * m)]; simp
end OscillatoryWitness
end PaperLib.MeasureTheory
