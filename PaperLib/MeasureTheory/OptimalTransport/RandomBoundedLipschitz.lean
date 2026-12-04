module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.Filtering.BoltzmannGibbs
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Bounded-Lipschitz Distance and Random $L^2$ Bounded-Lipschitz Metric on Probability Measures

This module defines the deterministic bounded-Lipschitz (Fortet--Mourier) metric
`MeasureTheory.boundedLipschitzDist` on `ProbabilityMeasure X` over a pseudometric space `X` via
the unit bounded-Lipschitz ball `Metric.lipschitzUnitSet X`, together with its randomized
$L^2(P)$-supremum counterpart `MeasureTheory.randomBoundedLipschitzDist` for families
`μ ν : Ω → ProbabilityMeasure X` over a measure space `(Ω, P)`. Putting the supremum over
`Metric.lipschitzUnitSet X` outside the $L^2(P)$ norm avoids uncountable measurability issues on
non-separable spaces while preserving all metric, coupling, total-variation, pushforward, and
product-Fubini stability bounds.

## Main declarations

- Deterministic metric (`MeasureTheory.boundedLipschitzDist`, `*_def`, `*_nonneg`, `*_self`,
  `*_comm`, `*_le_two`, `*_triangle`), comparison bounds (`*_le_two_mul_probTvDist`,
  `*_le_integral_dist`, `*_le_sqrt_integral_sq_dist`, `*_le_wassersteinEDist_one`), Dirac formula
  (`boundedLipschitzDist_dirac_dirac`), and Borel separation (`boundedLipschitzDist_eq_zero_iff`).
- Random $L^2$ metric (`MeasureTheory.randomBoundedLipschitzDist`, `*_def`, `*_nonneg`, `*_self`,
  `*_comm`, `*_le_two_mul_sqrt_measureReal`, `*_le_two`, `*_const_measureReal`, `*_const`),
  kernel-integral measurability (`measurable_integral_of_mem_lipschitzUnitSet`,
  `aemeasurable_integral_comp_of_aemeasurable`, `integrable_sq_abs_integral_sub`), Minkowski
  triangle inequality (`randomBoundedLipschitzDist_triangle`), and Giry pushforward measurability
  (`measurable_probabilityMeasure_map`).
- Stability bounds: `randomBoundedLipschitzDist_le_of_forall_abs_integral_le`,
  `randomBoundedLipschitzDist_le_two_mul_const_of_ae_probTvDist_le`,
  `randomBoundedLipschitzDist_map_le_of_aemeasurable`, `randomBoundedLipschitzDist_map_le`,
  `randomBoundedLipschitzDist_map_le_of_ae_dist_le`, `randomBoundedLipschitzDist_map_le_const`,
  `randomBoundedLipschitzDist_prod_le`.
- Witnesses on `ℝ`, `Bool`, and `Unit`: `boundedLipschitzDist_dirac_zero_one_real`,
  `boundedLipschitzDist_dirac_zero_two_real`,
  `boundedLipschitzDist_dirac_zero_four_lt_wasserstein`, `boolFairCoinMeasure`,
  `randomBoundedLipschitzDist_fairCoin_witness`, `randomBoundedLipschitzDist_two_dirac_unit_gt_two`,
  `not_triangle_randomBoundedLipschitzDist_of_not_aemeasurable`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

section Helpers

private lemma lipschitzUnitSet_nonempty (X : Type*) [PseudoMetricSpace X] :
    Nonempty (Metric.lipschitzUnitSet X) := ⟨⟨0, Metric.zero_mem_lipschitzUnitSet⟩⟩

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  have h := le_abs_self (a - b); have h' := neg_abs_le (a - b)
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right hcb, abs_le]; constructor <;> linarith
  · rw [min_eq_right hca, min_eq_left hbc, abs_le]; constructor <;> linarith
  · simp [min_eq_right hca, min_eq_right hcb]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h := le_abs_self (a - b); have h' := neg_abs_le (a - b)
  rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
  · simp [max_eq_right hca, max_eq_right hcb]
  · rw [max_eq_right hca, max_eq_left hbc, abs_le]; constructor <;> linarith
  · rw [max_eq_left hac, max_eq_right hcb, abs_le]; constructor <;> linarith
  · simp [max_eq_left hac, max_eq_left hbc]

private lemma abs_integral_sub_mem_lipschitzUnitSet_le_two {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ ν : ProbabilityMeasure X) {g : X → ℝ}
    (hg : g ∈ Metric.lipschitzUnitSet X) :
    |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤ 2 := by
  have h1 : ∀ ρ : ProbabilityMeasure X, |∫ x, g x ∂(ρ : Measure X)| ≤ 1 := fun ρ ↦ by
    have hle := norm_integral_le_of_norm_le_const (μ := (ρ : Measure X)) (f := g) (C := 1)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg.1 x)
    simpa [Real.norm_eq_abs, probReal_univ] using hle
  exact (abs_sub _ _).trans (by linarith [h1 μ, h1 ν])

private lemma integrable_of_mem_lipschitzUnitSet {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : g ∈ Metric.lipschitzUnitSet X) : Integrable g μ :=
  (integrable_const (1 : ℝ)).mono'
    (Metric.continuous_of_mem_lipschitzSet hg.2).measurable.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg.1 x)

private lemma mem_lipschitzUnitSet_neg {X : Type*} [PseudoMetricSpace X] {g : X → ℝ}
    (hg : g ∈ Metric.lipschitzUnitSet X) : -g ∈ Metric.lipschitzUnitSet X := by
  rw [Metric.lipschitzUnitSet_def] at hg ⊢; exact Metric.neg_mem_lipschitzBoundedBySet hg

private lemma sq_integral_le_integral_sq_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf1 : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set m : ℝ := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) μ :=
    hf2.sub (hf1.const_mul (2 * m))
  rw [show (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 from
      funext fun _ ↦ by ring,
    integral_add hsub_int (integrable_const _), integral_sub hf2 (hf1.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  dsimp only [m] at h0; linarith

private lemma sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) + Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hnorm : ∀ {h : Ω → ℝ}, MemLp h 2 P →
      (eLpNorm h 2 P).toReal = Real.sqrt (∫ ω, h ω ^ 2 ∂P) := fun {h} hh ↦ by
    rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
    congr 2; ext ω; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [show (fun ω ↦ (f ω + g ω) ^ 2) = fun ω ↦ (f + g) ω ^ 2 from rfl,
    ← hnorm (hf.add hg), ← hnorm hf, ← hnorm hg,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

end Helpers

/-! ### 1. Deterministic Bounded-Lipschitz Distance on `ProbabilityMeasure` -/

section BoundedLipschitzDistBasic

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The bounded-Lipschitz (Fortet--Mourier) distance between probability measures `μ` and `ν`:
`sup_{g ∈ Lip_1^1(X)} |∫ g dμ - ∫ g dν|`. -/
noncomputable def boundedLipschitzDist (μ ν : ProbabilityMeasure X) : ℝ :=
  sSup (Set.range fun g : Metric.lipschitzUnitSet X ↦
    |∫ x, g.1 x ∂(μ : Measure X) - ∫ x, g.1 x ∂(ν : Measure X)|)

/-- Definitional unfolding of `MeasureTheory.boundedLipschitzDist`. -/
theorem boundedLipschitzDist_def (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν = sSup (Set.range fun g : Metric.lipschitzUnitSet X ↦
      |∫ x, g.1 x ∂(μ : Measure X) - ∫ x, g.1 x ∂(ν : Measure X)|) := rfl

/-- Nonnegativity of `MeasureTheory.boundedLipschitzDist`. -/
theorem boundedLipschitzDist_nonneg (μ ν : ProbabilityMeasure X) : 0 ≤ boundedLipschitzDist μ ν :=
  Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _)

/-- Self-distance vanishes for `MeasureTheory.boundedLipschitzDist`. -/
@[simp, grind =]
theorem boundedLipschitzDist_self (μ : ProbabilityMeasure X) : boundedLipschitzDist μ μ = 0 := by
  have : Nonempty (Metric.lipschitzUnitSet X) := lipschitzUnitSet_nonempty X
  simp [boundedLipschitzDist_def]

/-- Symmetry of `MeasureTheory.boundedLipschitzDist`. -/
theorem boundedLipschitzDist_comm (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν = boundedLipschitzDist ν μ := by
  simp only [boundedLipschitzDist_def, abs_sub_comm]

/-- The defining range of `MeasureTheory.boundedLipschitzDist` is bounded above (by `2`). -/
theorem bddAbove_boundedLipschitzDist (μ ν : ProbabilityMeasure X) :
    BddAbove (Set.range fun g : Metric.lipschitzUnitSet X ↦
      |∫ x, g.1 x ∂(μ : Measure X) - ∫ x, g.1 x ∂(ν : Measure X)|) :=
  ⟨2, by rintro _ ⟨g, rfl⟩; exact abs_integral_sub_mem_lipschitzUnitSet_le_two μ ν g.2⟩

/-- Pointwise integral difference bound for any `g ∈ Metric.lipschitzUnitSet X`. -/
theorem abs_integral_sub_le_boundedLipschitzDist (μ ν : ProbabilityMeasure X) {g : X → ℝ}
    (hg : g ∈ Metric.lipschitzUnitSet X) :
    |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤ boundedLipschitzDist μ ν :=
  le_csSup (bddAbove_boundedLipschitzDist μ ν) ⟨⟨g, hg⟩, rfl⟩

/-- Supremum characterization: any uniform bound over `Metric.lipschitzUnitSet X` bounds
`MeasureTheory.boundedLipschitzDist`. -/
theorem boundedLipschitzDist_le_of_forall_abs_integral_sub_le {μ ν : ProbabilityMeasure X}
    {C : ℝ} (hle : ∀ g ∈ Metric.lipschitzUnitSet X,
      |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤ C) :
    boundedLipschitzDist μ ν ≤ C := by
  have : Nonempty (Metric.lipschitzUnitSet X) := lipschitzUnitSet_nonempty X
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨g, rfl⟩; exact hle g.1 g.2)

/-- Universal upper bound `boundedLipschitzDist μ ν ≤ 2`. -/
theorem boundedLipschitzDist_le_two (μ ν : ProbabilityMeasure X) : boundedLipschitzDist μ ν ≤ 2 :=
  boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun _ hg ↦
    abs_integral_sub_mem_lipschitzUnitSet_le_two μ ν hg

/-- Triangle inequality for `MeasureTheory.boundedLipschitzDist`. -/
theorem boundedLipschitzDist_triangle (μ ρ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν ≤ boundedLipschitzDist μ ρ + boundedLipschitzDist ρ ν := by
  refine boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
  calc |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)|
      ≤ |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ρ : Measure X)| +
          |∫ x, g x ∂(ρ : Measure X) - ∫ x, g x ∂(ν : Measure X)| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (∫ x, g x ∂(μ : Measure X))
            (∫ x, g x ∂(ρ : Measure X)) (∫ x, g x ∂(ν : Measure X))
    _ ≤ boundedLipschitzDist μ ρ + boundedLipschitzDist ρ ν :=
        add_le_add (abs_integral_sub_le_boundedLipschitzDist μ ρ hg)
          (abs_integral_sub_le_boundedLipschitzDist ρ ν hg)

end BoundedLipschitzDistBasic

section BoundedLipschitzDistOpens

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Bounded-Lipschitz distance is controlled by twice the normalized total-variation distance
`ProbabilityTheory.probTvDist`. -/
theorem boundedLipschitzDist_le_two_mul_probTvDist (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν ≤
      2 * ProbabilityTheory.probTvDist (μ : Measure X) (ν : Measure X) := by
  refine boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
  have hbm : IsBoundedMeasurable g :=
    ⟨(Metric.continuous_of_mem_lipschitzSet hg.2).measurable, 1, hg.1⟩
  have hosc : ProbabilityTheory.osc g ≤ 2 := ProbabilityTheory.osc_le_of_forall_abs_sub_le
    zero_le_two fun x y ↦ (abs_sub _ _).trans (by linarith [hg.1 x, hg.1 y])
  have htv := ProbabilityTheory.abs_measureEval_sub_le_probTvDist_mul_osc
    (μ : Measure X) (ν : Measure X) hbm
  rw [ProbabilityTheory.measureEval_apply, ProbabilityTheory.measureEval_apply] at htv
  exact htv.trans (by
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hosc (ProbabilityTheory.probTvDist_nonneg _ _))

/-- Coupling $L^1$ bound for `MeasureTheory.boundedLipschitzDist`: for any coupling `π` of `μ` and
`ν` with `π`-integrable ground distance `dist`, `boundedLipschitzDist μ ν ≤ ∫ dist z.1 z.2 ∂π`. -/
theorem boundedLipschitzDist_le_integral_dist {μ ν : ProbabilityMeasure X} {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π (μ : Measure X) (ν : Measure X))
    (hint : Integrable (fun z : X × X ↦ dist z.1 z.2) π) :
    boundedLipschitzDist μ ν ≤ ∫ z : X × X, dist z.1 z.2 ∂π := by
  refine boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
  have hgμ := integrable_of_mem_lipschitzUnitSet (μ : Measure X) hg
  have hgν := integrable_of_mem_lipschitzUnitSet (ν : Measure X) hg
  rw [← hπ.integral_comp_fst hgμ.aestronglyMeasurable,
    ← hπ.integral_comp_snd hgν.aestronglyMeasurable,
    ← integral_sub (hπ.integrable_comp_fst hgμ) (hπ.integrable_comp_snd hgν)]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (((hπ.integrable_comp_fst hgμ).sub (hπ.integrable_comp_snd hgν)).abs) hint
    fun z ↦ by simpa only [one_mul] using hg.2 z.1 z.2)

/-- Coupling $L^2$ bound for `MeasureTheory.boundedLipschitzDist`: for any coupling `π` of `μ` and
`ν` with `π`-integrable `dist z.1 z.2 ^ 2`,
`boundedLipschitzDist μ ν ≤ √(∫ dist z.1 z.2 ^ 2 ∂π)`. -/
theorem boundedLipschitzDist_le_sqrt_integral_sq_dist {μ ν : ProbabilityMeasure X}
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π (μ : Measure X) (ν : Measure X))
    (hint : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) π) :
    boundedLipschitzDist μ ν ≤ Real.sqrt (∫ z : X × X, dist z.1 z.2 ^ 2 ∂π) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hd_sm : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 z.2) π := by
    rw [show (fun z : X × X ↦ dist z.1 z.2) = fun z ↦ Real.sqrt (dist z.1 z.2 ^ 2) from
      funext fun _ ↦ (Real.sqrt_sq dist_nonneg).symm]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hd_int := ((memLp_two_iff_integrable_sq hd_sm).mpr hint).integrable one_le_two
  exact (boundedLipschitzDist_le_integral_dist hπ hd_int).trans
    (Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq_of_prob hd_int hint))

/-- Comparison with `TauCeti.wassersteinEDist 1` in extended nonnegative reals. -/
theorem ofReal_boundedLipschitzDist_le_wassersteinEDist_one (μ ν : ProbabilityMeasure X) :
    ENNReal.ofReal (boundedLipschitzDist μ ν) ≤
      TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) := by
  by_cases htop : TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.ofReal_le_of_le_toReal
    (boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_)
  have hgμ := integrable_of_mem_lipschitzUnitSet (μ : Measure X) hg
  have hgν := integrable_of_mem_lipschitzUnitSet (ν : Measure X) hg
  have hpos := (ENNReal.ofReal_le_iff_le_toReal htop).1
    (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (Metric.lipschitzWith_of_mem_lipschitzUnitSet hg) hgμ hgν)
  have hneg := (ENNReal.ofReal_le_iff_le_toReal htop).1
    (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (Metric.lipschitzWith_of_mem_lipschitzUnitSet (mem_lipschitzUnitSet_neg hg))
      hgμ.neg hgν.neg)
  simp only [Pi.neg_apply, integral_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Comparison `boundedLipschitzDist μ ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal` whenever
`W₁(μ, ν) ≠ ⊤`. -/
theorem boundedLipschitzDist_le_wassersteinEDist_one (μ ν : ProbabilityMeasure X)
    (hW : TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) ≠ ⊤) :
    boundedLipschitzDist μ ν ≤
      (TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hW).1
    (ofReal_boundedLipschitzDist_le_wassersteinEDist_one μ ν)

/-- Exact evaluation of `MeasureTheory.boundedLipschitzDist` on two Dirac measures:
`boundedLipschitzDist δ_x δ_y = min 2 (dist x y)`. -/
@[simp]
theorem boundedLipschitzDist_dirac_dirac (x y : X) :
    boundedLipschitzDist (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure = min 2 (dist x y) := by
  refine le_antisymm ?_ ?_
  · refine boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
    have hgm : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg.2).measurable
    simp_rw [Measure.coe_toProbabilityMeasure, integral_dirac' g _ hgm.stronglyMeasurable]
    exact le_min ((abs_sub _ _).trans (by linarith [hg.1 x, hg.1 y]))
      (by simpa [one_mul] using hg.2 x y)
  · let c : ℝ := min 1 (dist x y / 2)
    let g : X → ℝ := fun z ↦ max (-1) (min 1 (dist z x - c))
    have hg_mem : g ∈ Metric.lipschitzUnitSet X := by
      rw [Metric.mem_lipschitzUnitSet_iff]
      refine ⟨fun z ↦ abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩,
        fun z₁ z₂ ↦ ?_⟩
      calc |g z₁ - g z₂| ≤ |min 1 (dist z₁ x - c) - min 1 (dist z₂ x - c)| :=
            abs_max_sub_max_le _ _ (-1)
        _ = |min (dist z₁ x - c) 1 - min (dist z₂ x - c) 1| := by rw [min_comm 1, min_comm 1]
        _ ≤ |(dist z₁ x - c) - (dist z₂ x - c)| := abs_min_sub_min_le _ _ 1
        _ = |dist z₁ x - dist z₂ x| := by ring_nf
        _ ≤ dist z₁ z₂ := abs_dist_sub_le z₁ z₂ x
    have hgm : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg_mem.2).measurable
    have hle := abs_integral_sub_le_boundedLipschitzDist
      (Measure.dirac x).toProbabilityMeasure (Measure.dirac y).toProbabilityMeasure hg_mem
    simp_rw [Measure.coe_toProbabilityMeasure, integral_dirac' g _ hgm.stronglyMeasurable] at hle
    have hc0 : 0 ≤ c := le_min zero_le_one (div_nonneg dist_nonneg zero_le_two)
    have hc1 : c ≤ 1 := min_le_left 1 _
    have hgx : g x = -c := by
      dsimp only [g]
      rw [dist_self, zero_sub, min_eq_right (by linarith), max_eq_right (by linarith)]
    have hgy : g y = min 1 (dist y x - c) := by
      dsimp only [g]
      rw [max_eq_right (le_min (by norm_num) (by
        have hcd : c ≤ dist x y / 2 := min_le_right 1 _
        rw [dist_comm]; linarith [dist_nonneg (x := x) (y := y)]))]
    have hval : |g x - g y| = min 2 (dist x y) := by
      rw [hgx, hgy, dist_comm y x]
      rcases le_total (dist x y) 2 with hd | hd
      · have hce : c = dist x y / 2 := min_eq_right (by linarith)
        rw [min_eq_right hd, hce, min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
      · have hce : c = 1 := min_eq_left (by linarith)
        rw [min_eq_left hd, hce, min_eq_left (by linarith)]; norm_num
    rwa [hval] at hle

end BoundedLipschitzDistOpens

section BoundedLipschitzDistBorel

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Metric separation**: on a pseudometric (in particular metric) Borel space,
`boundedLipschitzDist μ ν = 0 ↔ μ = ν`. -/
theorem boundedLipschitzDist_eq_zero_iff (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact boundedLipschitzDist_self μ⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (fun F hF ↦ ?_) (by simp)
  by_cases hFne : F.Nonempty
  · let h : ℕ → X → ℝ := fun n x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F)
    have hh0 : ∀ n x, 0 ≤ h n x := fun _ _ ↦ le_max_left 0 _
    have hh1 : ∀ n x, h n x ≤ 1 := fun n x ↦ max_le zero_le_one (by
      have hn : 0 ≤ (n : ℝ) + 1 := by positivity
      linarith [mul_nonneg hn (Metric.infDist_nonneg (x := x) (s := F))])
    have hh_eq : ∀ n : ℕ, ∫ x, h n x ∂(μ : Measure X) = ∫ x, h n x ∂(ν : Measure X) := fun n ↦ by
      let c : ℝ := (n : ℝ) + 1
      have hc1 : 1 ≤ c := by dsimp [c]; linarith
      have hc0 : 0 < c := zero_lt_one.trans_le hc1
      let g : X → ℝ := fun x ↦ c⁻¹ * h n x
      have hg_mem : g ∈ Metric.lipschitzUnitSet X := by
        rw [Metric.mem_lipschitzUnitSet_iff]
        refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
        · rw [abs_mul, abs_of_pos (inv_pos.mpr hc0), abs_of_nonneg (hh0 n x)]
          exact (mul_le_mul_of_nonneg_left (hh1 n x) (inv_pos.mpr hc0).le).trans
            (by rw [mul_one]; exact inv_le_one_of_one_le₀ hc1)
        · have hinf : |Metric.infDist x F - Metric.infDist y F| ≤ dist x y := by
            simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F).dist_le_mul x y
          calc |g x - g y| = c⁻¹ * |h n x - h n y| := by
                rw [show g x - g y = c⁻¹ * (h n x - h n y) by ring, abs_mul,
                  abs_of_pos (inv_pos.mpr hc0)]
            _ ≤ c⁻¹ * |(1 - c * Metric.infDist x F) - (1 - c * Metric.infDist y F)| :=
                mul_le_mul_of_nonneg_left (abs_max_sub_max_le _ _ 0) (inv_pos.mpr hc0).le
            _ = |Metric.infDist x F - Metric.infDist y F| := by
                rw [show (1 - c * Metric.infDist x F) - (1 - c * Metric.infDist y F) =
                    -(c * (Metric.infDist x F - Metric.infDist y F)) by ring,
                  abs_neg, abs_mul, abs_of_pos hc0, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
            _ ≤ dist x y := hinf
      have hgeq := sub_eq_zero.mp (abs_nonpos_iff.mp
        ((abs_integral_sub_le_boundedLipschitzDist μ ν hg_mem).trans_eq h0))
      simp only [g, integral_const_mul] at hgeq
      exact mul_left_cancel₀ (inv_ne_zero hc0.ne') hgeq
    have hlim : ∀ x : X, Tendsto (fun n ↦ h n x) atTop (𝓝 (F.indicator (1 : X → ℝ) x)) :=
      fun x ↦ by
        by_cases hx : x ∈ F
        · simp [hx, h, Metric.infDist_zero_of_mem hx]
        · simp only [hx, not_false_eq_true, indicator_of_notMem]
          have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hx
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x F)⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ max_eq_left (by
            have hn' : 1 / Metric.infDist x F < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              rw [one_div]; linarith
            linarith [(div_lt_iff₀ hpos).mp hn'])
    have ht : ∀ ρ : ProbabilityMeasure X, Tendsto (fun n ↦ ∫ x, h n x ∂(ρ : Measure X)) atTop
        (𝓝 (∫ x, F.indicator (1 : X → ℝ) x ∂(ρ : Measure X))) := fun ρ ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ (continuous_const.max
        (continuous_const.sub (continuous_const.mul
          (Metric.continuous_infDist_pt F)))).measurable.aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hh0 n x)]; exact hh1 n x)
        (Eventually.of_forall hlim)
    have htμ := ht μ; simp_rw [hh_eq] at htμ
    have hind := tendsto_nhds_unique htμ (ht ν)
    rw [integral_indicator_one hF.measurableSet, integral_indicator_one hF.measurableSet,
      Measure.real_def, Measure.real_def] at hind
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hind
  · rw [Set.not_nonempty_iff_eq_empty.mp hFne, measure_empty, measure_empty]

end BoundedLipschitzDistBorel

/-! ### 2. Random $L^2$ Bounded-Lipschitz Metric and Measurability -/

section RandomBoundedLipschitzDistBasic

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]

/-- Random $L^2(P)$ bounded-Lipschitz distance between two random probability measures
`μ ν : Ω → ProbabilityMeasure X`:
`sup_{g ∈ Lip_1^1(X)} √(∫ |∫ g d(μ ω) - ∫ g d(ν ω)|^2 dP(ω))`. -/
noncomputable def randomBoundedLipschitzDist (P : Measure Ω)
    (μ ν : Ω → ProbabilityMeasure X) : ℝ :=
  sSup (Set.range fun g : Metric.lipschitzUnitSet X ↦
    Real.sqrt (∫ ω, |∫ x, g.1 x ∂(μ ω : Measure X) - ∫ x, g.1 x ∂(ν ω : Measure X)| ^ 2 ∂P))

/-- Definitional unfolding of `MeasureTheory.randomBoundedLipschitzDist`. -/
theorem randomBoundedLipschitzDist_def (P : Measure Ω) (μ ν : Ω → ProbabilityMeasure X) :
    randomBoundedLipschitzDist P μ ν =
      sSup (Set.range fun g : Metric.lipschitzUnitSet X ↦
        Real.sqrt (∫ ω, |∫ x, g.1 x ∂(μ ω : Measure X) -
          ∫ x, g.1 x ∂(ν ω : Measure X)| ^ 2 ∂P)) :=
  rfl

private lemma randomBoundedLipschitzDist_csSup_le {P : Measure Ω} {μ ν : Ω → ProbabilityMeasure X}
    {C : ℝ} (h : ∀ g ∈ Metric.lipschitzUnitSet X,
      Real.sqrt (∫ ω, |∫ x, g x ∂(μ ω : Measure X) -
        ∫ x, g x ∂(ν ω : Measure X)| ^ 2 ∂P) ≤ C) :
    randomBoundedLipschitzDist P μ ν ≤ C := by
  have : Nonempty (Metric.lipschitzUnitSet X) := lipschitzUnitSet_nonempty X
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨g, rfl⟩; exact h g.1 g.2)

/-- Nonnegativity of `MeasureTheory.randomBoundedLipschitzDist`. -/
theorem randomBoundedLipschitzDist_nonneg (P : Measure Ω) (μ ν : Ω → ProbabilityMeasure X) :
    0 ≤ randomBoundedLipschitzDist P μ ν :=
  Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _)

/-- Self-distance vanishes for `MeasureTheory.randomBoundedLipschitzDist`. -/
@[simp, grind =]
theorem randomBoundedLipschitzDist_self (P : Measure Ω) (μ : Ω → ProbabilityMeasure X) :
    randomBoundedLipschitzDist P μ μ = 0 := by
  have : Nonempty (Metric.lipschitzUnitSet X) := lipschitzUnitSet_nonempty X
  rw [randomBoundedLipschitzDist_def]
  simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, Real.sqrt_zero, Set.range_const, csSup_singleton]

/-- Symmetry of `MeasureTheory.randomBoundedLipschitzDist`. -/
theorem randomBoundedLipschitzDist_comm (P : Measure Ω) (μ ν : Ω → ProbabilityMeasure X) :
    randomBoundedLipschitzDist P μ ν = randomBoundedLipschitzDist P ν μ := by
  simp only [randomBoundedLipschitzDist_def, abs_sub_comm]

/-- Under the zero base measure, `MeasureTheory.randomBoundedLipschitzDist` vanishes. -/
@[simp]
theorem randomBoundedLipschitzDist_zero_measure (μ ν : Ω → ProbabilityMeasure X) :
    randomBoundedLipschitzDist (0 : Measure Ω) μ ν = 0 := by
  have : Nonempty (Metric.lipschitzUnitSet X) := lipschitzUnitSet_nonempty X
  rw [randomBoundedLipschitzDist_def]
  simp only [integral_zero_measure, Real.sqrt_zero, Set.range_const, csSup_singleton]

private lemma sqrt_integral_sq_sub_le_two_mul_sqrt_measureReal (P : Measure Ω) [IsFiniteMeasure P]
    (μ ν : Ω → ProbabilityMeasure X) {g : X → ℝ} (hg : g ∈ Metric.lipschitzUnitSet X) :
    Real.sqrt (∫ ω, |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2 ∂P) ≤
      2 * Real.sqrt (P.real Set.univ) := by
  have hbound : ∫ ω, |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2 ∂P ≤
      4 * P.real Set.univ := by
    have hnn : 0 ≤ ∫ ω, |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnorm := norm_integral_le_of_norm_le_const (μ := P) (C := 4)
      (f := fun ω ↦ |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (abs_integral_sub_mem_lipschitzUnitSet_le_two (μ ω) (ν ω) hg) 2).trans_eq
          (by norm_num))
    rwa [Real.norm_of_nonneg hnn] at hnorm
  calc Real.sqrt (∫ ω, |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2 ∂P)
      ≤ Real.sqrt (4 * P.real Set.univ) := Real.sqrt_le_sqrt hbound
    _ = 2 * Real.sqrt (P.real Set.univ) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- The defining range of `MeasureTheory.randomBoundedLipschitzDist` is bounded above for any
finite base measure `P`. -/
theorem bddAbove_randomBoundedLipschitzDist (P : Measure Ω) [IsFiniteMeasure P]
    (μ ν : Ω → ProbabilityMeasure X) :
    BddAbove (Set.range fun g : Metric.lipschitzUnitSet X ↦
      Real.sqrt (∫ ω, |∫ x, g.1 x ∂(μ ω : Measure X) - ∫ x, g.1 x ∂(ν ω : Measure X)| ^ 2 ∂P)) :=
  ⟨2 * Real.sqrt (P.real Set.univ), by
    rintro _ ⟨g, rfl⟩; exact sqrt_integral_sq_sub_le_two_mul_sqrt_measureReal P μ ν g.2⟩

/-- Pointwise $L^2(P)$ integral difference bound for any `g ∈ Metric.lipschitzUnitSet X`. -/
theorem sqrt_integral_sq_sub_le_randomBoundedLipschitzDist (P : Measure Ω) [IsFiniteMeasure P]
    (μ ν : Ω → ProbabilityMeasure X) {g : X → ℝ} (hg : g ∈ Metric.lipschitzUnitSet X) :
    Real.sqrt (∫ ω, |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2 ∂P) ≤
      randomBoundedLipschitzDist P μ ν :=
  le_csSup (bddAbove_randomBoundedLipschitzDist P μ ν) ⟨⟨g, hg⟩, rfl⟩

/-- Universal finite-measure bound `randomBoundedLipschitzDist P μ ν ≤ 2 * √(P.real univ)`. -/
theorem randomBoundedLipschitzDist_le_two_mul_sqrt_measureReal (P : Measure Ω) [IsFiniteMeasure P]
    (μ ν : Ω → ProbabilityMeasure X) :
    randomBoundedLipschitzDist P μ ν ≤ 2 * Real.sqrt (P.real Set.univ) :=
  randomBoundedLipschitzDist_csSup_le fun _ hg ↦
    sqrt_integral_sq_sub_le_two_mul_sqrt_measureReal P μ ν hg

/-- Universal probability-measure bound `randomBoundedLipschitzDist P μ ν ≤ 2`. -/
theorem randomBoundedLipschitzDist_le_two (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Ω → ProbabilityMeasure X) :
    randomBoundedLipschitzDist P μ ν ≤ 2 := by
  simpa only [probReal_univ, Real.sqrt_one, mul_one] using
    randomBoundedLipschitzDist_le_two_mul_sqrt_measureReal P μ ν

/-- Evaluation of `MeasureTheory.randomBoundedLipschitzDist` on constant random measures over a
base measure `P`. -/
theorem randomBoundedLipschitzDist_const_measureReal (P : Measure Ω)
    (μ₀ ν₀ : ProbabilityMeasure X) :
    randomBoundedLipschitzDist P (fun _ ↦ μ₀) (fun _ ↦ ν₀) =
      Real.sqrt (P.real Set.univ) * boundedLipschitzDist μ₀ ν₀ := by
  rw [randomBoundedLipschitzDist_def, boundedLipschitzDist_def]
  have himg : (Set.range fun g : Metric.lipschitzUnitSet X ↦
      Real.sqrt (∫ _ : Ω, |∫ x, g.1 x ∂(μ₀ : Measure X) -
        ∫ x, g.1 x ∂(ν₀ : Measure X)| ^ 2 ∂P)) =
      Real.sqrt (P.real Set.univ) • (Set.range fun g : Metric.lipschitzUnitSet X ↦
        |∫ x, g.1 x ∂(μ₀ : Measure X) - ∫ x, g.1 x ∂(ν₀ : Measure X)|) := by
    ext r; simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨_, ⟨g, rfl⟩, by
        rw [← hg, integral_const, smul_eq_mul, Real.sqrt_mul measureReal_nonneg,
          Real.sqrt_sq (abs_nonneg _)]⟩,
      fun ⟨_, ⟨g, rfl⟩, hy⟩ ↦ ⟨g, by
        rw [← hy, integral_const, smul_eq_mul, Real.sqrt_mul measureReal_nonneg,
          Real.sqrt_sq (abs_nonneg _)]⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul]

/-- Evaluation of `MeasureTheory.randomBoundedLipschitzDist` on constant random measures over a
probability space recovers `MeasureTheory.boundedLipschitzDist`. -/
@[simp]
theorem randomBoundedLipschitzDist_const (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ ν₀ : ProbabilityMeasure X) :
    randomBoundedLipschitzDist P (fun _ ↦ μ₀) (fun _ ↦ ν₀) = boundedLipschitzDist μ₀ ν₀ := by
  rw [randomBoundedLipschitzDist_const_measureReal, probReal_univ, Real.sqrt_one, one_mul]

end RandomBoundedLipschitzDistBasic

section RandomBoundedLipschitzDistMeasurability

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- For every `g ∈ Metric.lipschitzUnitSet X`, evaluation `p ↦ ∫ g dp` is measurable with respect
to the Giry σ-algebra on `ProbabilityMeasure X`, proved via `TauCeti.Probability.samplingKernel`. -/
theorem measurable_integral_of_mem_lipschitzUnitSet {g : X → ℝ}
    (hg : g ∈ Metric.lipschitzUnitSet X) :
    Measurable (fun p : ProbabilityMeasure X ↦ ∫ x, g x ∂(p : Measure X)) := by
  have hg_sm : StronglyMeasurable g :=
    (Metric.continuous_of_mem_lipschitzSet hg.2).measurable.stronglyMeasurable
  have hk := StronglyMeasurable.integral_kernel (κ := TauCeti.Probability.samplingKernel X) hg_sm
  simpa only [TauCeti.Probability.samplingKernel_apply] using hk.measurable

/-- Composing a `P`-a.e. measurable random probability measure `μ : Ω → ProbabilityMeasure X` with
integration against `g ∈ Metric.lipschitzUnitSet X` yields a `P`-a.e. measurable real function. -/
theorem aemeasurable_integral_comp_of_aemeasurable {P : Measure Ω} {μ : Ω → ProbabilityMeasure X}
    (hμ : AEMeasurable μ P) {g : X → ℝ} (hg : g ∈ Metric.lipschitzUnitSet X) :
    AEMeasurable (fun ω ↦ ∫ x, g x ∂(μ ω : Measure X)) P :=
  (measurable_integral_of_mem_lipschitzUnitSet hg).comp_aemeasurable hμ

/-- Square-integrability of `ω ↦ |∫ g d(μ ω) - ∫ g d(ν ω)|^2` under a finite measure `P` when `μ`
and `ν` are `AEMeasurable`. -/
theorem integrable_sq_abs_integral_sub {P : Measure Ω} [IsFiniteMeasure P]
    {μ ν : Ω → ProbabilityMeasure X} (hμ : AEMeasurable μ P) (hν : AEMeasurable ν P)
    {g : X → ℝ} (hg : g ∈ Metric.lipschitzUnitSet X) :
    Integrable (fun ω ↦ |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2) P := by
  have hd_ae : AEMeasurable
      (fun ω ↦ ∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)) P :=
    (aemeasurable_integral_comp_of_aemeasurable hμ hg).sub
      (aemeasurable_integral_comp_of_aemeasurable hν hg)
  have hd_sm : AEStronglyMeasurable
      (fun ω ↦ |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ^ 2) P :=
    ((continuous_abs.measurable.comp_aemeasurable hd_ae).pow_const 2).aestronglyMeasurable
  refine (integrable_const (4 : ℝ)).mono' hd_sm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (abs_nonneg _)
    (abs_integral_sub_mem_lipschitzUnitSet_le_two (μ ω) (ν ω) hg) 2).trans_eq (by norm_num)

/-- **Triangle inequality** for `MeasureTheory.randomBoundedLipschitzDist` on `P`-a.e. measurable
families of random probability measures over a finite measure space `(Ω, P)`. -/
theorem randomBoundedLipschitzDist_triangle {P : Measure Ω} [IsFiniteMeasure P]
    {μ₁ μ₂ μ₃ : Ω → ProbabilityMeasure X}
    (hμ₁ : AEMeasurable μ₁ P) (hμ₂ : AEMeasurable μ₂ P) (hμ₃ : AEMeasurable μ₃ P) :
    randomBoundedLipschitzDist P μ₁ μ₃ ≤
      randomBoundedLipschitzDist P μ₁ μ₂ + randomBoundedLipschitzDist P μ₂ μ₃ := by
  refine randomBoundedLipschitzDist_csSup_le fun g hg ↦ ?_
  have hmem : ∀ {f₁ f₂ : Ω → ProbabilityMeasure X}, AEMeasurable f₁ P → AEMeasurable f₂ P →
      MemLp (fun ω ↦ ∫ x, g x ∂(f₁ ω : Measure X) - ∫ x, g x ∂(f₂ ω : Measure X)) 2 P :=
    fun h1 h2 ↦ (memLp_two_iff_integrable_sq ((aemeasurable_integral_comp_of_aemeasurable h1 hg).sub
      (aemeasurable_integral_comp_of_aemeasurable h2 hg)).aestronglyMeasurable).mpr
      (by simpa only [Pi.sub_apply, sq_abs] using integrable_sq_abs_integral_sub h1 h2 hg)
  have hsplit : (fun ω ↦ |∫ x, g x ∂(μ₁ ω : Measure X) -
      ∫ x, g x ∂(μ₃ ω : Measure X)| ^ 2) = fun ω ↦ ((∫ x, g x ∂(μ₁ ω : Measure X) -
      ∫ x, g x ∂(μ₂ ω : Measure X)) + (∫ x, g x ∂(μ₂ ω : Measure X) -
      ∫ x, g x ∂(μ₃ ω : Measure X))) ^ 2 := by ext ω; rw [sq_abs]; ring
  rw [hsplit]
  exact (sqrt_integral_add_sq_le (hmem hμ₁ hμ₂) (hmem hμ₂ hμ₃)).trans (add_le_add
    (by simpa only [sq_abs] using sqrt_integral_sq_sub_le_randomBoundedLipschitzDist P μ₁ μ₂ hg)
    (by simpa only [sq_abs] using sqrt_integral_sq_sub_le_randomBoundedLipschitzDist P μ₂ μ₃ hg))

end RandomBoundedLipschitzDistMeasurability

/-! ### 3. Giry Pushforward Measurability and Stability Bounds -/

section PushforwardMeasurability

/-- **Giry measurability of random pushforwards**: if `S : Ω → X → Y` is jointly measurable and
`η₀ : ProbabilityMeasure X`, then `ω ↦ η₀.map (S ω)` is measurable from `Ω` into
`ProbabilityMeasure Y`. -/
@[fun_prop]
theorem measurable_probabilityMeasure_map {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (η₀ : ProbabilityMeasure X) {S : Ω → X → Y}
    (hS : Measurable (Function.uncurry S)) :
    Measurable (fun ω ↦ η₀.map (S ω)) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have h_eq : (fun ω ↦ ((η₀.map (S ω) : ProbabilityMeasure Y) : Measure Y) A) =
      fun ω ↦ (η₀ : Measure X) (Prod.mk ω ⁻¹' (Function.uncurry S ⁻¹' A)) := by
    ext ω
    have hSω : Measurable (S ω) := hS.comp measurable_prodMk_left
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hSω hA]
    rfl
  change Measurable fun ω ↦ ((η₀.map (S ω) : ProbabilityMeasure Y) : Measure Y) A
  rw [h_eq]
  exact _root_.measurable_measure_prodMk_left (hS hA)

end PushforwardMeasurability

section StabilityBounds

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Majorant principle** for `MeasureTheory.randomBoundedLipschitzDist`: any square-integrable
majorant `F : Ω → ℝ` dominating `|∫ g d(μ ω) - ∫ g d(ν ω)|` `P`-a.e. for each
`g ∈ Metric.lipschitzUnitSet X` bounds `randomBoundedLipschitzDist P μ ν ≤ √(∫ F^2 dP)`. -/
theorem randomBoundedLipschitzDist_le_of_forall_abs_integral_le {P : Measure Ω}
    {μ ν : Ω → ProbabilityMeasure X} {F : Ω → ℝ}
    (hF_int : Integrable (fun ω ↦ F ω ^ 2) P)
    (hle : ∀ g ∈ Metric.lipschitzUnitSet X, ∀ᵐ ω ∂P,
      |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)| ≤ F ω) :
    randomBoundedLipschitzDist P μ ν ≤ Real.sqrt (∫ ω, F ω ^ 2 ∂P) := by
  refine randomBoundedLipschitzDist_csSup_le fun g hg ↦ Real.sqrt_le_sqrt ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hF_int ?_
  filter_upwards [hle g hg] with ω hω
  exact pow_le_pow_left₀ (abs_nonneg _) hω 2

/-- **Total-variation stability** for `MeasureTheory.randomBoundedLipschitzDist`: if
`probTvDist (μ ω) (ν ω) ≤ c` `P`-almost everywhere (`0 ≤ c`) on a probability space `(Ω, P)`, then
`randomBoundedLipschitzDist P μ ν ≤ 2 * c`. -/
theorem randomBoundedLipschitzDist_le_two_mul_const_of_ae_probTvDist_le
    [OpensMeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Ω → ProbabilityMeasure X} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ᵐ ω ∂P, ProbabilityTheory.probTvDist (μ ω : Measure X) (ν ω : Measure X) ≤ c) :
    randomBoundedLipschitzDist P μ ν ≤ 2 * c := by
  have hbound : randomBoundedLipschitzDist P μ ν ≤ Real.sqrt (∫ _ : Ω, (2 * c) ^ 2 ∂P) := by
    refine randomBoundedLipschitzDist_le_of_forall_abs_integral_le
      (integrable_const ((2 * c) ^ 2)) fun g hg ↦ ?_
    filter_upwards [hle] with ω hω
    calc |∫ x, g x ∂(μ ω : Measure X) - ∫ x, g x ∂(ν ω : Measure X)|
        ≤ boundedLipschitzDist (μ ω) (ν ω) :=
          abs_integral_sub_le_boundedLipschitzDist (μ ω) (ν ω) hg
      _ ≤ 2 * ProbabilityTheory.probTvDist (μ ω : Measure X) (ν ω : Measure X) :=
          boundedLipschitzDist_le_two_mul_probTvDist (μ ω) (ν ω)
      _ ≤ 2 * c := mul_le_mul_of_nonneg_left hω zero_le_two
  refine hbound.trans_eq ?_
  rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq (mul_nonneg zero_le_two hc)]

end StabilityBounds

section PushforwardStability

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

private lemma integrable_comp_of_mem_lipschitzUnitSet {η₀ : ProbabilityMeasure X} {S : X → Y}
    (hS : AEMeasurable S (η₀ : Measure X)) {g : Y → ℝ} (hg : g ∈ Metric.lipschitzUnitSet Y) :
    Integrable (fun x ↦ g (S x)) (η₀ : Measure X) :=
  (integrable_const (1 : ℝ)).mono'
    ((Metric.continuous_of_mem_lipschitzSet hg.2).measurable.comp_aemeasurable
      hS).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg.1 (S x))

private lemma abs_integral_map_sub_le {η₀ : ProbabilityMeasure X} {S₁ S₂ : X → Y}
    (hS₁ : AEMeasurable S₁ (η₀ : Measure X)) (hS₂ : AEMeasurable S₂ (η₀ : Measure X))
    {g : Y → ℝ} (hg : g ∈ Metric.lipschitzUnitSet Y) :
    |∫ y, g y ∂((η₀.map S₁ : ProbabilityMeasure Y) : Measure Y) -
        ∫ y, g y ∂((η₀.map S₂ : ProbabilityMeasure Y) : Measure Y)| ≤
      ∫ x, |g (S₁ x) - g (S₂ x)| ∂(η₀ : Measure X) := by
  have hgm : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg.2).measurable
  have h1 : ∫ y, g y ∂((η₀.map S₁ : ProbabilityMeasure Y) : Measure Y) =
      ∫ x, g (S₁ x) ∂(η₀ : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map]; exact integral_map hS₁ hgm.aestronglyMeasurable
  have h2 : ∫ y, g y ∂((η₀.map S₂ : ProbabilityMeasure Y) : Measure Y) =
      ∫ x, g (S₂ x) ∂(η₀ : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map]; exact integral_map hS₂ hgm.aestronglyMeasurable
  rw [h1, h2, ← integral_sub (integrable_comp_of_mem_lipschitzUnitSet hS₁ hg)
    (integrable_comp_of_mem_lipschitzUnitSet hS₂ hg)]
  exact abs_integral_le_integral_abs

/-- **$L^2$ pushforward stability** (a.e.-measurable form): for random measurable maps
`S₁, S₂ : Ω → X → Y` pushing a fixed `η₀ : ProbabilityMeasure X` forward,
`randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω))` is at most
`√(∫ ω, ∫ x, dist (S₁ ω x) (S₂ ω x) ^ 2 dη₀(x) dP(ω))`. -/
theorem randomBoundedLipschitzDist_map_le_of_aemeasurable {P : Measure Ω} [IsProbabilityMeasure P]
    (η₀ : ProbabilityMeasure X) {S₁ S₂ : Ω → X → Y}
    (hS₁ : ∀ᵐ ω ∂P, AEMeasurable (S₁ ω) (η₀ : Measure X))
    (hS₂ : ∀ᵐ ω ∂P, AEMeasurable (S₂ ω) (η₀ : Measure X))
    (h_int : Integrable (fun z : Ω × X ↦ dist (S₁ z.1 z.2) (S₂ z.1 z.2) ^ 2)
      (P.prod (η₀ : Measure X))) :
    randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω)) ≤
      Real.sqrt (∫ ω, ∫ x, dist (S₁ ω x) (S₂ ω x) ^ 2 ∂(η₀ : Measure X) ∂P) := by
  let F : Ω → ℝ := fun ω ↦ Real.sqrt (∫ x, dist (S₁ ω x) (S₂ ω x) ^ 2 ∂(η₀ : Measure X))
  have hF_sq : (fun ω ↦ F ω ^ 2) = fun ω ↦ ∫ x, dist (S₁ ω x) (S₂ ω x) ^ 2 ∂(η₀ : Measure X) :=
    funext fun ω ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hd_prod : AEStronglyMeasurable (fun z : Ω × X ↦ dist (S₁ z.1 z.2) (S₂ z.1 z.2))
      (P.prod (η₀ : Measure X)) := by
    rw [show (fun z : Ω × X ↦ dist (S₁ z.1 z.2) (S₂ z.1 z.2)) =
      fun z ↦ Real.sqrt (dist (S₁ z.1 z.2) (S₂ z.1 z.2) ^ 2) from
      funext fun _ ↦ (Real.sqrt_sq dist_nonneg).symm]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable h_int.aestronglyMeasurable
  have hd_ae_int : ∀ᵐ ω ∂P, Integrable (fun x ↦ dist (S₁ ω x) (S₂ ω x)) (η₀ : Measure X) := by
    filter_upwards [h_int.prod_right_ae, hd_prod.prodMk_left] with ω hω_sq hω_sm
    exact ((memLp_two_iff_integrable_sq hω_sm).mpr hω_sq).integrable one_le_two
  refine (randomBoundedLipschitzDist_le_of_forall_abs_integral_le
    (by rw [hF_sq]; exact h_int.integral_prod_left) fun g hg ↦ ?_).trans_eq (by rw [hF_sq])
  filter_upwards [hS₁, hS₂, h_int.prod_right_ae, hd_ae_int] with ω hω₁ hω₂ hω_sq hω_d
  have hdiff_int := ((integrable_comp_of_mem_lipschitzUnitSet hω₁ hg).sub
    (integrable_comp_of_mem_lipschitzUnitSet hω₂ hg)).abs
  calc |∫ y, g y ∂((η₀.map (S₁ ω) : ProbabilityMeasure Y) : Measure Y) -
          ∫ y, g y ∂((η₀.map (S₂ ω) : ProbabilityMeasure Y) : Measure Y)|
      ≤ ∫ x, |g (S₁ ω x) - g (S₂ ω x)| ∂(η₀ : Measure X) := abs_integral_map_sub_le hω₁ hω₂ hg
    _ ≤ ∫ x, dist (S₁ ω x) (S₂ ω x) ∂(η₀ : Measure X) :=
        integral_mono hdiff_int hω_d fun x ↦ by simpa only [one_mul] using hg.2 _ _
    _ ≤ F ω := Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq_of_prob hω_d hω_sq)

/-- **$L^2$ pushforward stability** (jointly measurable form): for jointly measurable random maps
`S₁, S₂ : Ω → X → Y` pushing `η₀ : ProbabilityMeasure X` forward,
`randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω))` is bounded by
`√(∫ ω, ∫ x, dist (S₁ ω x) (S₂ ω x) ^ 2 dη₀(x) dP(ω))`. -/
theorem randomBoundedLipschitzDist_map_le {P : Measure Ω} [IsProbabilityMeasure P]
    (η₀ : ProbabilityMeasure X) {S₁ S₂ : Ω → X → Y}
    (hS₁ : Measurable (Function.uncurry S₁)) (hS₂ : Measurable (Function.uncurry S₂))
    (h_int : Integrable (fun z : Ω × X ↦ dist (S₁ z.1 z.2) (S₂ z.1 z.2) ^ 2)
      (P.prod (η₀ : Measure X))) :
    randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω)) ≤
      Real.sqrt (∫ ω, ∫ x, dist (S₁ ω x) (S₂ ω x) ^ 2 ∂(η₀ : Measure X) ∂P) :=
  randomBoundedLipschitzDist_map_le_of_aemeasurable η₀
    (Eventually.of_forall fun _ ↦ (hS₁.comp measurable_prodMk_left).aemeasurable)
    (Eventually.of_forall fun _ ↦ (hS₂.comp measurable_prodMk_left).aemeasurable) h_int

/-- **Pointwise-bounded pushforward stability** (a.e. form): if `dist (S₁ ω x) (S₂ ω x) ≤ c`
almost everywhere without requiring measurability of `dist`, then
`randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω)) ≤ c`. -/
theorem randomBoundedLipschitzDist_map_le_of_ae_dist_le {P : Measure Ω} [IsProbabilityMeasure P]
    (η₀ : ProbabilityMeasure X) {S₁ S₂ : Ω → X → Y}
    (hS₁ : ∀ᵐ ω ∂P, AEMeasurable (S₁ ω) (η₀ : Measure X))
    (hS₂ : ∀ᵐ ω ∂P, AEMeasurable (S₂ ω) (η₀ : Measure X))
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ᵐ ω ∂P, ∀ᵐ x ∂(η₀ : Measure X), dist (S₁ ω x) (S₂ ω x) ≤ c) :
    randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω)) ≤ c := by
  have hbound : randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω)) ≤
      Real.sqrt (∫ _ : Ω, c ^ 2 ∂P) := by
    refine randomBoundedLipschitzDist_le_of_forall_abs_integral_le (integrable_const (c ^ 2))
      fun g hg ↦ ?_
    filter_upwards [hS₁, hS₂, hle] with ω hω₁ hω₂ hω_le
    refine (abs_integral_map_sub_le hω₁ hω₂ hg).trans ?_
    have hnorm := norm_integral_le_of_norm_le_const (μ := (η₀ : Measure X))
      (f := fun x ↦ |g (S₁ ω x) - g (S₂ ω x)|) (C := c) (by
        filter_upwards [hω_le] with x hx
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (hg.2 (S₁ ω x) (S₂ ω x)).trans (by simpa only [one_mul] using hx))
    have hnn : 0 ≤ ∫ x, |g (S₁ ω x) - g (S₂ ω x)| ∂(η₀ : Measure X) :=
      integral_nonneg fun _ ↦ abs_nonneg _
    simpa only [Real.norm_of_nonneg hnn, probReal_univ, mul_one] using hnorm
  exact hbound.trans_eq (by rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq hc])

/-- **Pointwise-bounded pushforward stability** (jointly measurable form): if
`dist (S₁ ω x) (S₂ ω x) ≤ c` everywhere (`0 ≤ c`) for jointly measurable `S₁, S₂`, then
`randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω)) ≤ c`. -/
theorem randomBoundedLipschitzDist_map_le_const {P : Measure Ω} [IsProbabilityMeasure P]
    (η₀ : ProbabilityMeasure X) {S₁ S₂ : Ω → X → Y}
    (hS₁ : Measurable (Function.uncurry S₁)) (hS₂ : Measurable (Function.uncurry S₂))
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ ω x, dist (S₁ ω x) (S₂ ω x) ≤ c) :
    randomBoundedLipschitzDist P (fun ω ↦ η₀.map (S₁ ω)) (fun ω ↦ η₀.map (S₂ ω)) ≤ c :=
  randomBoundedLipschitzDist_map_le_of_ae_dist_le η₀
    (Eventually.of_forall fun _ ↦ (hS₁.comp measurable_prodMk_left).aemeasurable)
    (Eventually.of_forall fun _ ↦ (hS₂.comp measurable_prodMk_left).aemeasurable)
    hc (Eventually.of_forall fun ω ↦ Eventually.of_forall fun x ↦ hle ω x)

end PushforwardStability

section ProductFubini

variable {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Fubini / product-space bound** for `MeasureTheory.randomBoundedLipschitzDist`:
for finite measures `P₁` on `Ω₁` and `P₂` on `Ω₂` and `P₁.prod P₂`-a.e. measurable
`μ, ν : Ω₁ → Ω₂ → ProbabilityMeasure X`, if `randomBoundedLipschitzDist P₂ (μ ω₁) (ν ω₁) ^ 2 ≤ ε ω₁`
`P₁`-a.e. for a `P₁`-integrable `ε`, then
`randomBoundedLipschitzDist (P₁.prod P₂) (uncurry μ) (uncurry ν) ≤ √(∫ ω₁, ε ω₁ dP₁)`. -/
theorem randomBoundedLipschitzDist_prod_le {P₁ : Measure Ω₁} [IsFiniteMeasure P₁]
    {P₂ : Measure Ω₂} [IsFiniteMeasure P₂] {μ ν : Ω₁ → Ω₂ → ProbabilityMeasure X}
    (hμ : AEMeasurable (Function.uncurry μ) (P₁.prod P₂))
    (hν : AEMeasurable (Function.uncurry ν) (P₁.prod P₂))
    {ε : Ω₁ → ℝ} (hε_int : Integrable ε P₁)
    (hε_bound : ∀ᵐ ω₁ ∂P₁, randomBoundedLipschitzDist P₂ (μ ω₁) (ν ω₁) ^ 2 ≤ ε ω₁) :
    randomBoundedLipschitzDist (P₁.prod P₂) (Function.uncurry μ) (Function.uncurry ν) ≤
      Real.sqrt (∫ ω₁, ε ω₁ ∂P₁) := by
  refine randomBoundedLipschitzDist_csSup_le fun g hg ↦ ?_
  let h : Ω₁ × Ω₂ → ℝ := fun z ↦
    |∫ x, g x ∂((Function.uncurry μ z : ProbabilityMeasure X) : Measure X) -
      ∫ x, g x ∂((Function.uncurry ν z : ProbabilityMeasure X) : Measure X)| ^ 2
  have hh_int : Integrable h (P₁.prod P₂) := integrable_sq_abs_integral_sub hμ hν hg
  have hprod_eq : ∫ z, h z ∂(P₁.prod P₂) = ∫ ω₁, (∫ ω₂, h (ω₁, ω₂) ∂P₂) ∂P₁ :=
    integral_prod h hh_int
  have houter_le : ∫ ω₁, (∫ ω₂, h (ω₁, ω₂) ∂P₂) ∂P₁ ≤ ∫ ω₁, ε ω₁ ∂P₁ := by
    refine integral_mono_ae hh_int.integral_prod_left hε_int ?_
    filter_upwards [hε_bound] with ω₁ hω₁
    have hsq : ∫ ω₂, h (ω₁, ω₂) ∂P₂ ≤ randomBoundedLipschitzDist P₂ (μ ω₁) (ν ω₁) ^ 2 := by
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (sqrt_integral_sq_sub_le_randomBoundedLipschitzDist P₂ (μ ω₁) (ν ω₁) hg) 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
    exact hsq.trans hω₁
  exact Real.sqrt_le_sqrt (hprod_eq ▸ houter_le)

end ProductFubini

/-! ### 4. Concrete Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: `boundedLipschitzDist δ₀ δ₁ = 1`. -/
theorem boundedLipschitzDist_dirac_zero_one_real :
    boundedLipschitzDist (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (Measure.dirac (1 : ℝ)).toProbabilityMeasure = 1 := by
  rw [boundedLipschitzDist_dirac_dirac, Real.dist_eq, zero_sub, abs_neg, abs_one]
  norm_num

/-- Sharp upper-bound attainment on `ℝ`: `boundedLipschitzDist δ₀ δ₂ = 2`. -/
theorem boundedLipschitzDist_dirac_zero_two_real :
    boundedLipschitzDist (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (Measure.dirac (2 : ℝ)).toProbabilityMeasure = 2 := by
  rw [boundedLipschitzDist_dirac_dirac, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), min_self]

/-- Separation from $W_1$ on `ℝ`: `boundedLipschitzDist δ₀ δ₄ = 2 < 4 = W₁(δ₀, δ₄)`. -/
theorem boundedLipschitzDist_dirac_zero_four_lt_wasserstein :
    boundedLipschitzDist (Measure.dirac (0 : ℝ)).toProbabilityMeasure
        (Measure.dirac (4 : ℝ)).toProbabilityMeasure = 2 ∧
      (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (4 : ℝ))).toReal = 4 ∧
      boundedLipschitzDist (Measure.dirac (0 : ℝ)).toProbabilityMeasure
        (Measure.dirac (4 : ℝ)).toProbabilityMeasure <
        (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (4 : ℝ))).toReal := by
  have hbl : boundedLipschitzDist (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (Measure.dirac (4 : ℝ)).toProbabilityMeasure = 2 := by
    rw [boundedLipschitzDist_dirac_dirac, Real.dist_eq]; norm_num
  have hW : (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ))
      (Measure.dirac (4 : ℝ))).toReal = 4 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]; norm_num
  exact ⟨hbl, hW, by linarith⟩

/-- Symmetric fair coin-flip probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
def boolFairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Equational unfolding of `MeasureTheory.boolFairCoinMeasure`. -/
theorem boolFairCoinMeasure_def :
    boolFairCoinMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `MeasureTheory.boolFairCoinMeasure` is a probability measure on `Bool`. -/
@[simp]
instance instIsProbabilityMeasureBoolFairCoinMeasure : IsProbabilityMeasure boolFairCoinMeasure :=
  ⟨by
    rw [boolFairCoinMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private lemma integral_boolFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂boolFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hf_int_t : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hf_int_f : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [boolFairCoinMeasure_def, integral_add_measure hf_int_t hf_int_f,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num

private lemma integral_fairCoin_sq_sub (μ ν : Bool → ProbabilityMeasure ℝ) {a b c d : ℝ}
    (hμt : μ true = (Measure.dirac a).toProbabilityMeasure)
    (hμf : μ false = (Measure.dirac b).toProbabilityMeasure)
    (hνt : ν true = (Measure.dirac c).toProbabilityMeasure)
    (hνf : ν false = (Measure.dirac d).toProbabilityMeasure)
    {g : ℝ → ℝ} (hg : g ∈ Metric.lipschitzUnitSet ℝ) :
    ∫ ω, |∫ x, g x ∂(μ ω : Measure ℝ) - ∫ x, g x ∂(ν ω : Measure ℝ)| ^ 2 ∂boolFairCoinMeasure =
      (1 / 2 : ℝ) * |g a - g c| ^ 2 + (1 / 2 : ℝ) * |g b - g d| ^ 2 := by
  have hgm : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg.2).measurable
  rw [integral_boolFairCoinMeasure, hμt, hμf, hνt, hνf]
  simp only [Measure.coe_toProbabilityMeasure, integral_dirac' g _ hgm.stronglyMeasurable]

/-- Random coin-flip witness on `Bool` and `ℝ`: non-vanishing random bounded-Lipschitz distances
`1 / √2` and `1`, together with strict triangle inequality `1 < 1 / √2 + 1 / √2`. -/
theorem randomBoundedLipschitzDist_fairCoin_witness :
    let μ₁ : Bool → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    let μ₂ : Bool → ProbabilityMeasure ℝ :=
      fun b ↦ (Measure.dirac (if b then (1 : ℝ) else 0)).toProbabilityMeasure
    let μ₃ : Bool → ProbabilityMeasure ℝ :=
      fun b ↦ (Measure.dirac (if b then (1 : ℝ) else (-1))).toProbabilityMeasure
    randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₂ = Real.sqrt (1 / 2) ∧
      randomBoundedLipschitzDist boolFairCoinMeasure μ₂ μ₃ = Real.sqrt (1 / 2) ∧
      randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₃ = 1 ∧
      0 < randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₂ ∧
      randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₃ <
        randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₂ +
          randomBoundedLipschitzDist boolFairCoinMeasure μ₂ μ₃ := by
  intro μ₁ μ₂ μ₃
  have hsq1 : ∀ g ∈ Metric.lipschitzUnitSet ℝ, ∀ x y : ℝ, |x - y| ≤ 1 → |g x - g y| ^ 2 ≤ 1 :=
    fun g hg x y hxy ↦ (pow_le_pow_left₀ (abs_nonneg _) (by
      have := hg.2 x y; rw [one_mul, Real.dist_eq] at this; exact this.trans hxy) 2).trans_eq
      (one_pow 2)
  have hcoin : ∀ (f₁ f₂ : Bool → ProbabilityMeasure ℝ) (a b c d : ℝ),
      f₁ true = (Measure.dirac a).toProbabilityMeasure →
      f₁ false = (Measure.dirac b).toProbabilityMeasure →
      f₂ true = (Measure.dirac c).toProbabilityMeasure →
      f₂ false = (Measure.dirac d).toProbabilityMeasure →
      (b = d ∧ |a - c| ≤ 1 ∧ |Metric.clampedIdReal a - Metric.clampedIdReal c| = 1) ∨
      (a = c ∧ |b - d| ≤ 1 ∧ |Metric.clampedIdReal b - Metric.clampedIdReal d| = 1) →
      randomBoundedLipschitzDist boolFairCoinMeasure f₁ f₂ = Real.sqrt (1 / 2) :=
    fun f₁ f₂ a b c d h1t h1f h2t h2f hbr ↦ by
      refine le_antisymm (randomBoundedLipschitzDist_csSup_le fun g hg ↦ ?_) ?_
      · rw [integral_fairCoin_sq_sub f₁ f₂ h1t h1f h2t h2f hg]
        rcases hbr with ⟨hbd, hac, _⟩ | ⟨hac, hbd, _⟩
        · rw [hbd, sub_self, abs_zero, sq_eq_zero_iff.mpr rfl, mul_zero, add_zero]
          exact Real.sqrt_le_sqrt (by linarith [hsq1 g hg _ _ hac])
        · rw [hac, sub_self, abs_zero, sq_eq_zero_iff.mpr rfl, mul_zero, zero_add]
          exact Real.sqrt_le_sqrt (by linarith [hsq1 g hg _ _ hbd])
      · have hle := sqrt_integral_sq_sub_le_randomBoundedLipschitzDist boolFairCoinMeasure f₁ f₂
          Metric.clampedIdReal_mem_lipschitzUnitSet
        rw [integral_fairCoin_sq_sub f₁ f₂ h1t h1f h2t h2f
          Metric.clampedIdReal_mem_lipschitzUnitSet] at hle
        rcases hbr with ⟨hbd, _, heq⟩ | ⟨hac, _, heq⟩
        · rw [hbd, sub_self, abs_zero, sq_eq_zero_iff.mpr rfl, mul_zero, add_zero, heq] at hle
          simpa using hle
        · rw [hac, sub_self, abs_zero, sq_eq_zero_iff.mpr rfl, mul_zero, zero_add, heq] at hle
          simpa using hle
  have hc0 : Metric.clampedIdReal 0 = 0 := by norm_num [Metric.clampedIdReal_def]
  have h12 : randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₂ = Real.sqrt (1 / 2) :=
    hcoin μ₁ μ₂ 0 0 1 0 rfl rfl (by simp [μ₂]) (by simp [μ₂])
      (Or.inl ⟨rfl, by norm_num, by rw [hc0, Metric.clampedIdReal_one]; norm_num⟩)
  have h23 : randomBoundedLipschitzDist boolFairCoinMeasure μ₂ μ₃ = Real.sqrt (1 / 2) :=
    hcoin μ₂ μ₃ 1 0 1 (-1) (by simp [μ₂]) (by simp [μ₂]) (by simp [μ₃]) (by simp [μ₃])
      (Or.inr ⟨rfl, by norm_num, by rw [hc0, Metric.clampedIdReal_neg_one]; norm_num⟩)
  have h13 : randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₃ = 1 := by
    refine le_antisymm (randomBoundedLipschitzDist_csSup_le fun g hg ↦ ?_) ?_
    · rw [integral_fairCoin_sq_sub μ₁ μ₃ (a := 0) (b := 0) (c := 1) (d := -1) rfl rfl
        (by simp [μ₃]) (by simp [μ₃]) hg]
      exact (Real.sqrt_le_sqrt
        (by linarith [hsq1 g hg 0 1 (by norm_num), hsq1 g hg 0 (-1) (by norm_num)])).trans_eq
        Real.sqrt_one
    · have hle := sqrt_integral_sq_sub_le_randomBoundedLipschitzDist boolFairCoinMeasure μ₁ μ₃
        Metric.clampedIdReal_mem_lipschitzUnitSet
      rw [integral_fairCoin_sq_sub μ₁ μ₃ (a := 0) (b := 0) (c := 1) (d := -1) rfl rfl
        (by simp [μ₃]) (by simp [μ₃]) Metric.clampedIdReal_mem_lipschitzUnitSet, hc0,
        Metric.clampedIdReal_one, Metric.clampedIdReal_neg_one] at hle
      norm_num at hle; exact hle
  have hpos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hstrict : (1 : ℝ) < Real.sqrt (1 / 2) + Real.sqrt (1 / 2) := by
    have hlt : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact ⟨h12, h23, h13, h12 ▸ hpos, by rw [h13, h12, h23]; exact hstrict⟩

/-- Negative sharpness witness for `IsProbabilityMeasure P`: for `P = 2 • δ_()` on `Unit`,
`randomBoundedLipschitzDist P (fun _ ↦ δ₀) (fun _ ↦ δ₂) = 2 * √2 > 2`. -/
theorem randomBoundedLipschitzDist_two_dirac_unit_gt_two :
    let P : Measure Unit := (2 : ℝ≥0∞) • Measure.dirac ()
    let μ : Unit → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    let ν : Unit → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (2 : ℝ)).toProbabilityMeasure
    randomBoundedLipschitzDist P μ ν = 2 * Real.sqrt 2 ∧
      2 < randomBoundedLipschitzDist P μ ν := by
  intro P μ ν
  have : IsFiniteMeasure P :=
    ⟨by simp [P, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]⟩
  have heq : randomBoundedLipschitzDist P μ ν = 2 * Real.sqrt 2 := by
    rw [randomBoundedLipschitzDist_const_measureReal, boundedLipschitzDist_dirac_zero_two_real]
    have hreal : P.real Set.univ = 2 := by
      simp [P, Measure.real_def, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
    rw [hreal, mul_comm]
  have hgt : 2 < 2 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨heq, heq ▸ hgt⟩

/-- Negative sharpness witness for `AEMeasurable`: on `(Bool, ⊥)` with the fair coin probability
measure, dropping `AEMeasurable` violates the triangle inequality for
`MeasureTheory.randomBoundedLipschitzDist`. -/
theorem not_triangle_randomBoundedLipschitzDist_of_not_aemeasurable :
    let m : MeasurableSpace Bool := ⊥
    let P : Measure[m] Bool :=
      (1 / 2 : ℝ≥0∞) • @Measure.dirac Bool m true + (1 / 2 : ℝ≥0∞) • @Measure.dirac Bool m false
    let μ₁ : Bool → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    let μ₂ : Bool → ProbabilityMeasure ℝ :=
      fun b ↦ (Measure.dirac (if b then (2 : ℝ) else 0)).toProbabilityMeasure
    let μ₃ : Bool → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (2 : ℝ)).toProbabilityMeasure
    @IsProbabilityMeasure Bool m P ∧
      @randomBoundedLipschitzDist Bool ℝ m _ _ P μ₁ μ₂ +
        @randomBoundedLipschitzDist Bool ℝ m _ _ P μ₂ μ₃ <
        @randomBoundedLipschitzDist Bool ℝ m _ _ P μ₁ μ₃ := by
  intro m P μ₁ μ₂ μ₃
  have hP : @IsProbabilityMeasure Bool m P := ⟨by
    simp only [P, add_apply, smul_apply,
      @measure_univ Bool m (@Measure.dirac Bool m true)
        (@Measure.dirac.isProbabilityMeasure Bool m true),
      @measure_univ Bool m (@Measure.dirac Bool m false)
        (@Measure.dirac.isProbabilityMeasure Bool m false),
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hnot_aesm : ∀ c : ℝ, c ≠ 0 →
      ¬AEStronglyMeasurable[m] (fun b ↦ if b then c else 0) P := fun c hc hae ↦ by
    rcases hae with ⟨g, hg_sm, hfg⟩
    rcases MeasurableSpace.measurableSet_bot_iff.mp
        (hg_sm.measurable (measurableSet_singleton (g true))) with h0 | h1
    · exact h0.subset (rfl : true ∈ g ⁻¹' {g true})
    · have hgf : g false = g true := by
        rw [← Set.mem_singleton_iff, ← Set.mem_preimage, h1]; trivial
      obtain ⟨N, hsub, hNm, hPN⟩ := exists_measurable_superset_of_null hfg
      rcases MeasurableSpace.measurableSet_bot_iff.mp hNm with hN0 | hN1
      · have heq : ∀ b, (if b then c else 0) = g b := fun b ↦ by
          by_contra hne; exact hN0.subset (hsub hne)
        have ht := heq true; have hf := heq false
        simp only [↓reduceIte, Bool.false_eq_true] at ht hf; exact hc (by linarith)
      · rw [hN1, @measure_univ Bool m P hP] at hPN; exact one_ne_zero hPN
  have hdirac_case : ∀ (f₁ f₂ : Bool → ProbabilityMeasure ℝ) (isLeft : Bool),
      (∀ g ∈ Metric.lipschitzUnitSet ℝ,
        (fun b ↦ |∫ x, g x ∂(f₁ b : Measure ℝ) - ∫ x, g x ∂(f₂ b : Measure ℝ)| ^ 2) =
          fun b ↦ if b = isLeft then |g 0 - g 2| ^ 2 else 0) →
      @randomBoundedLipschitzDist Bool ℝ m _ _ P f₁ f₂ = 0 := fun f₁ f₂ isLeft hfn ↦ by
    have : Nonempty (Metric.lipschitzUnitSet ℝ) := lipschitzUnitSet_nonempty ℝ
    rw [@randomBoundedLipschitzDist_def Bool ℝ m]
    have hall : ∀ g : Metric.lipschitzUnitSet ℝ, Real.sqrt (∫ b,
        |∫ x, g.1 x ∂(f₁ b : Measure ℝ) - ∫ x, g.1 x ∂(f₂ b : Measure ℝ)| ^ 2 ∂P) = 0 :=
      fun g ↦ by
        let c : ℝ := |g.1 0 - g.1 2| ^ 2
        rw [hfn g.1 g.2]
        by_cases hc : c = 0
        · simp [c, hc]
        · cases isLeft
          · have hnot' : ¬AEStronglyMeasurable[m] (fun b ↦ if b = false then c else 0) P :=
              fun h ↦ by
                have hsub := (@measurable_const ℝ Bool _ m c).aestronglyMeasurable.sub h
                rw [show ((fun _ : Bool ↦ c) - fun b ↦ if b = false then c else 0) =
                    fun b ↦ if b then c else 0 from funext fun b ↦ by cases b <;> simp] at hsub
                exact hnot_aesm c hc hsub
            rw [integral_undef (μ := P) fun hi ↦ hnot' hi.aestronglyMeasurable, Real.sqrt_zero]
          · rw [integral_undef (μ := P) fun hi ↦
              hnot_aesm c hc hi.aestronglyMeasurable, Real.sqrt_zero]
    simp_rw [hall]; simp
  have h12 : @randomBoundedLipschitzDist Bool ℝ m _ _ P μ₁ μ₂ = 0 :=
    hdirac_case μ₁ μ₂ true fun g hg ↦ funext fun b ↦ by
      have hgm : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg.2).measurable
      cases b <;> simp [μ₁, μ₂, Measure.coe_toProbabilityMeasure,
        integral_dirac' g _ hgm.stronglyMeasurable]
  have h23 : @randomBoundedLipschitzDist Bool ℝ m _ _ P μ₂ μ₃ = 0 :=
    hdirac_case μ₂ μ₃ false fun g hg ↦ funext fun b ↦ by
      have hgm : Measurable g := (Metric.continuous_of_mem_lipschitzSet hg.2).measurable
      cases b <;> simp [μ₂, μ₃, Measure.coe_toProbabilityMeasure,
        integral_dirac' g _ hgm.stronglyMeasurable]
  have h13 : @randomBoundedLipschitzDist Bool ℝ m _ _ P μ₁ μ₃ = 2 := by
    rw [@randomBoundedLipschitzDist_const Bool ℝ m _ _ P hP
      (Measure.dirac (0 : ℝ)).toProbabilityMeasure (Measure.dirac (2 : ℝ)).toProbabilityMeasure,
      boundedLipschitzDist_dirac_zero_two_real]
  exact ⟨hP, by rw [h12, h23, h13]; norm_num⟩

end Witnesses

end MeasureTheory
