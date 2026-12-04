/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.PointProcess.Determinantal.FiniteRankLaw

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Ball Number Variance for Finite-Rank Projection Determinantal Point Processes

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module derives the
first moment, fixed-center variance, and spatially averaged open-ball number variance for
finite-rank projection determinantal point processes `PaperLib.ProbabilityTheory.finiteRankDPPLaw`
on a compact metric Borel probability space `(X, μ)`.

## Main definitions

- `PaperLib.ProbabilityTheory.ballCount`: open-ball point-counting functional
  `((ω.pts ∩ Metric.ball x r).ncard : ℝ)`.

## Main results

- `PaperLib.ProbabilityTheory.ballCount_nonneg`,
  `PaperLib.ProbabilityTheory.ballCount_le_ncard`,
  `PaperLib.ProbabilityTheory.ballCount_eq_integral_indicator`,
  `PaperLib.ProbabilityTheory.measurable_ballCount`,
  `PaperLib.ProbabilityTheory.measurable_uncurry_ballCount`: basic bounds, counting-measure
  representation, and joint measurability via an `IsSFiniteKernel` strata decomposition.
- `PaperLib.ProbabilityTheory.integrable_ballCount_finiteRankDPPLaw`,
  `PaperLib.ProbabilityTheory.integral_ballCount_finiteRankDPPLaw`,
  `PaperLib.ProbabilityTheory.integral_ballCount_finiteRankDPPLaw_of_diag_eq`: first moment
  `∫_{B(x, r)} K(y, y) dμ(y)`.
- `PaperLib.ProbabilityTheory.variance_ballCount_finiteRankDPPLaw`,
  `PaperLib.ProbabilityTheory.variance_ballCount_finiteRankDPPLaw_of_diag_eq`: fixed-center
  variance `∫_{B(x, r)} ∫_{B(x, r)ᶜ} K(y, z)^2 dμ(z) dμ(y)`.
- `PaperLib.ProbabilityTheory.integral_ball_variance_ballCount_finiteRankDPPLaw`,
  `PaperLib.ProbabilityTheory.integral_variance_ballCount_finiteRankDPPLaw`: Fubini interchange
  and spatially averaged variance `(1 / 2) ∫∫ μ.real (symmDiff (B(y, r)) (B(z, r))) K(y, z)^2`.

## Implementation notes

This module builds directly on `PaperLib.Probability.PointProcess.Determinantal.FiniteRankLaw`
without importing the Campbell--Mecke / Poisson-process hierarchy.

## References

* [J. B. Hough, M. Krishnapur, Y. Peres, and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*][houghKrishnapurPeresVirag2009] (2009), AMS,
  doi:10.1090/ulect/051.
* [S. N. Chiu, D. Stoyan, W. S. Kendall, and J. Mecke, *Stochastic Geometry and its
  Applications*][chiuStoyanKendallMecke2013] (2013), John Wiley & Sons,
  doi:10.1002/9781118658222.
* [A. Soshnikov, *Determinantal random point fields*][soshnikov2000] (2000), Russian Mathematical
  Surveys, doi:10.1070/rm2000v055n05abeh000321.
* [S. Torquato and F. H. Stillinger, *Local density fluctuations, hyperuniformity, and order
  metrics*][torquatoStillinger2003] (2003), Physical Review E, doi:10.1103/physreve.68.041113.
* [T. Shirai and Y. Takahashi, *Random point fields associated with certain Fredholm determinants
  I: fermion, Poisson and boson point processes*][shiraiTakahashi2003a] (2003), Journal of
  Functional Analysis, doi:10.1016/s0022-1236(03)00171-x.

## Tags

determinantal point process, ball variance, number variance, projection kernel
-/

public section

noncomputable section

open Bornology Filter Function Matrix MeasureTheory Set TopologicalSpace
open _root_.ProbabilityTheory (PointConfig distinctTuples mem_distinctTuples_iff
  finite_distinctTuples distinctTuplesOneEquiv coe_distinctTuplesOneEquiv_apply
  measurable_ncard_inter_pointConfig PointConfig.measurable_toMeasure
  PointConfig.isLocallyFiniteMeasure_toMeasure Kernel IsFiniteKernel IsSFiniteKernel)
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Ball counting functional `ballCount` and joint measurability -/

section BallCount
variable {X : Type*}

/-- Number of points of a point configuration `ω` inside the open ball `Metric.ball x r`. -/
@[expose] def ballCount [PseudoMetricSpace X] (r : ℝ) (x : X) (ω : PointConfig X) : ℝ :=
  ((ω.pts ∩ Metric.ball x r).ncard : ℝ)

/-- Definitional unfolding of `ballCount`. -/
theorem ballCount_def [PseudoMetricSpace X] (r : ℝ) (x : X) (ω : PointConfig X) :
    ballCount r x ω = ((ω.pts ∩ Metric.ball x r).ncard : ℝ) := rfl

/-- Evaluation of `ballCount r x ω` as `((ω.pts ∩ Metric.ball x r).ncard : ℝ)`. -/
theorem ballCount_apply [PseudoMetricSpace X] (r : ℝ) (x : X) (ω : PointConfig X) :
    ballCount r x ω = ((ω.pts ∩ Metric.ball x r).ncard : ℝ) := rfl

/-- Nonnegativity of `ballCount r x ω`. -/
theorem ballCount_nonneg [PseudoMetricSpace X] (r : ℝ) (x : X) (ω : PointConfig X) :
    0 ≤ ballCount r x ω := Nat.cast_nonneg _

/-- On a compact space, `ballCount r x ω` is bounded above by `(ω.pts.ncard : ℝ)`. -/
theorem ballCount_le_ncard [PseudoMetricSpace X] [CompactSpace X] (r : ℝ) (x : X)
    (ω : PointConfig X) : ballCount r x ω ≤ (ω.pts.ncard : ℝ) :=
  Nat.cast_le.mpr (Set.ncard_le_ncard inter_subset_left
    (by simpa only [inter_univ] using ω.finite_inter isCompact_univ.isBounded))

/-- Counting points in `Metric.ball x r` equals integrating its indicator against `ω.toMeasure`. -/
theorem ballCount_eq_integral_indicator [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (r : ℝ) (x : X) (ω : PointConfig X) :
    ballCount r x ω = ∫ y, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y ∂ω.toMeasure := by
  have : IsLocallyFiniteMeasure ω.toMeasure := PointConfig.isLocallyFiniteMeasure_toMeasure ω
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
    ω.toMeasure_real_apply measurableSet_ball, ballCount_apply]

/-- For fixed `r` and `x`, `ballCount r x` is measurable on `PointConfig X`. -/
@[fun_prop] theorem measurable_ballCount [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (r : ℝ) (x : X) : Measurable (ballCount r x) := by
  have hfn : ballCount r x = fun ω ↦ ((ω.pts ∩ Metric.ball x r).ncard : ℝ) := rfl
  rw [hfn]
  exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
    (measurable_ncard_inter_pointConfig measurableSet_ball)

private def toMeasureCountKernel [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (n : ℕ) : Kernel (PointConfig X) X where
  toFun ω := if ω.pts.ncard = n then ω.toMeasure else 0
  measurable' := Measurable.ite
    (by
      rw [show {ω : PointConfig X | ω.pts.ncard = n} =
          (fun ω : PointConfig X ↦ (ω.pts ∩ univ).ncard) ⁻¹' {n} by ext ω; simp]
      exact (measurable_ncard_inter_pointConfig MeasurableSet.univ) (measurableSet_singleton n))
    PointConfig.measurable_toMeasure measurable_const

private lemma isFiniteKernel_toMeasureCountKernel [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (n : ℕ) :
    IsFiniteKernel (toMeasureCountKernel (X := X) n) := by
  refine ⟨n, ENat.toENNReal_lt_top.mpr (ENat.natCast_lt_top n), fun ω ↦ ?_⟩
  dsimp only [toMeasureCountKernel, Kernel.coe_mk]
  split_ifs with h
  · have hfin : ω.pts.Finite := by
      simpa only [inter_univ] using ω.finite_inter isCompact_univ.isBounded
    rw [ω.toMeasure_apply MeasurableSet.univ, inter_univ, ← hfin.cast_ncard_eq, h,
      ENat.toENNReal_coe]
  · simp

private def toMeasureKernel [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] : Kernel (PointConfig X) X :=
  Kernel.sum (toMeasureCountKernel (X := X))

private lemma isSFiniteKernel_toMeasureKernel [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    IsSFiniteKernel (toMeasureKernel (X := X)) :=
  Kernel.isSFiniteKernel_sum_of_denumerable fun n ↦
    have := isFiniteKernel_toMeasureCountKernel (X := X) n
    inferInstance

private lemma toMeasureKernel_apply [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ω : PointConfig X) : toMeasureKernel ω = ω.toMeasure := by
  ext A hA
  rw [toMeasureKernel, Kernel.sum_apply' _ ω hA, tsum_eq_single ω.pts.ncard
    (fun n hn ↦ by simp [toMeasureCountKernel, hn.symm])]
  simp [toMeasureCountKernel]

/-- Joint measurability of `(x, ω) ↦ ballCount r x ω` on `X × PointConfig X`. -/
@[fun_prop] theorem measurable_uncurry_ballCount [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (r : ℝ) :
    Measurable (fun p : X × PointConfig X ↦ ballCount r p.1 p.2) := by
  by_cases hne : Nonempty X
  · let κ : Kernel (X × PointConfig X) X := Kernel.prodMkLeft X (toMeasureKernel (X := X))
    have : IsSFiniteKernel κ :=
      (Kernel.isSFiniteKernel_prodMkLeft_iff).mpr isSFiniteKernel_toMeasureKernel
    let ballRel : Set (X × X) := {q : X × X | dist q.1 q.2 < r}
    have hballRel : MeasurableSet ballRel :=
      (isOpen_lt continuous_dist continuous_const).measurableSet
    let f : (X × PointConfig X) → X → ℝ≥0∞ := fun p y ↦ ballRel.indicator (fun _ ↦ 1) (p.1, y)
    have hf : Measurable (Function.uncurry f) :=
      (measurable_const.indicator hballRel).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have heq : (fun p : X × PointConfig X ↦ ballCount r p.1 p.2) =
        fun p ↦ (∫⁻ y, f p y ∂κ p).toReal := funext fun ⟨x, ω⟩ ↦ by
      have hκp : κ (x, ω) = ω.toMeasure := by
        rw [Kernel.prodMkLeft_apply, toMeasureKernel_apply]
      have hf_ind : (fun y : X ↦ f (x, ω) y) = (Metric.ball x r).indicator (fun _ ↦ 1) := by
        ext y
        by_cases hy : dist y x < r
        · simp [f, ballRel, hy, dist_comm x y, Metric.mem_ball]
        · simp [f, ballRel, hy, dist_comm x y, Metric.mem_ball]
      rw [hκp, hf_ind, lintegral_indicator measurableSet_ball, setLIntegral_one,
        ← measureReal_def, ω.toMeasure_real_apply measurableSet_ball, ballCount_apply]
    rw [heq]; exact (Measurable.lintegral_kernel_prod_right hf).ennreal_toReal
  · have : IsEmpty X := not_nonempty_iff.mp hne
    rw [show (fun p : X × PointConfig X ↦ ballCount r p.1 p.2) = fun _ ↦ 0 from
      funext fun p ↦ IsEmpty.elim ‹_› p.1]
    exact measurable_const

private lemma measurable_measureReal_ball [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable (fun x : X ↦ μ.real (Metric.ball x r)) := by
  let κ : Kernel X X := Kernel.const X μ
  let ballRel : Set (X × X) := {q : X × X | dist q.1 q.2 < r}
  have hballRel : MeasurableSet ballRel :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  let f : X → X → ℝ≥0∞ := fun x y ↦ ballRel.indicator (fun _ ↦ 1) (x, y)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hballRel).comp (measurable_fst.prodMk measurable_snd)
  have heq : (fun x : X ↦ μ.real (Metric.ball x r)) = fun x ↦ (∫⁻ y, f x y ∂κ x).toReal :=
    funext fun x ↦ by
      have hf_ind : (fun y : X ↦ f x y) = (Metric.ball x r).indicator (fun _ ↦ 1) := by
        ext y
        by_cases hy : dist y x < r
        · simp [f, ballRel, hy, dist_comm x y, Metric.mem_ball]
        · simp [f, ballRel, hy, dist_comm x y, Metric.mem_ball]
      rw [Kernel.const_apply, hf_ind, lintegral_indicator measurableSet_ball, setLIntegral_one,
        measureReal_def]
  rw [heq]; exact (Measurable.lintegral_kernel_prod_right hf).ennreal_toReal

end BallCount

/-! ### 2. First moment and fixed-center ball number variance -/

section FixedCenterMoments
variable {X : Type*} {M : ℕ}

private lemma ballCount_eq_sum_distinctTuples_one [PseudoMetricSpace X] [CompactSpace X]
    (r : ℝ) (x : X) (ω : PointConfig X) :
    ballCount r x ω =
      ∑' z : distinctTuples 1 ω.pts, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) (z.1 0) := by
  have hfin : ω.pts.Finite := by
    simpa only [inter_univ] using ω.finite_inter isCompact_univ.isBounded
  let : Fintype ω.pts := hfin.fintype
  let : Fintype (distinctTuples 1 ω.pts) := (finite_distinctTuples 1 hfin).fintype
  have h1_eq : (∑' z : distinctTuples 1 ω.pts,
      (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) (z.1 0)) =
      ∑' p : ω.pts, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) p.1 := by
    simp_rw [← coe_distinctTuplesOneEquiv_apply]
    exact Equiv.tsum_eq (distinctTuplesOneEquiv ω.pts)
      (fun p : ω.pts ↦ (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) p.1)
  have hsum : (∑' p : ω.pts, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) p.1) =
      ((ω.pts ∩ Metric.ball x r).ncard : ℝ) := by
    classical
    let s : Finset X := hfin.toFinset
    rw [tsum_fintype, show (∑ p : ω.pts, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) p.1) =
        ∑ p ∈ s, if p ∈ Metric.ball x r then (1 : ℝ) else 0 from by
          rw [← Finset.sum_subtype s (fun p ↦ hfin.coe_toFinset ▸ Iff.rfl)
            (fun p ↦ (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) p)]
          exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ Metric.ball x r <;> simp [hp],
      Finset.sum_boole, show s.filter (· ∈ Metric.ball x r) =
        (hfin.inter_of_left (Metric.ball x r)).toFinset by ext y; simp [s],
      ← ncard_coe_finset, (hfin.inter_of_left _).coe_toFinset]
  rw [h1_eq, hsum, ballCount_apply]

private lemma ballCount_sq_eq_add_sum_distinctTuples_two [PseudoMetricSpace X] [CompactSpace X]
    (r : ℝ) (x : X) (ω : PointConfig X) :
    (ballCount r x ω) ^ 2 = ballCount r x ω +
      ∑' z : distinctTuples 2 ω.pts,
        ((Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) (z.1 0) *
          (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) (z.1 1)) := by
  classical
  have hfin : ω.pts.Finite := by
    simpa only [inter_univ] using ω.finite_inter isCompact_univ.isBounded
  let f : X → ℝ := (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ))
  let : Fintype ω.pts := hfin.fintype
  let : Fintype (distinctTuples 2 ω.pts) := (finite_distinctTuples 2 hfin).fintype
  let offDiag : Set (ω.pts × ω.pts) := {p | p.1 ≠ p.2}
  let e : offDiag ≃ distinctTuples 2 ω.pts :=
    { toFun := fun p ↦ ⟨![p.1.1.1, p.1.2.1], mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim (p.2 (Subtype.ext hij))
          · exact False.elim (p.2 (Subtype.ext hij.symm))
          · rfl,
        by rintro y ⟨i, rfl⟩; fin_cases i <;> [exact p.1.1.2; exact p.1.2.2]⟩⟩
      invFun := fun z ↦ ⟨(⟨z.1 0, (mem_distinctTuples_iff.mp z.2).2 ⟨0, rfl⟩⟩,
          ⟨z.1 1, (mem_distinctTuples_iff.mp z.2).2 ⟨1, rfl⟩⟩),
        fun h ↦ absurd ((mem_distinctTuples_iff.mp z.2).1 (congrArg Subtype.val h))
          (by decide : (0 : Fin 2) ≠ 1)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
      right_inv := fun z ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl) }
  have h1 : ballCount r x ω = ∑ p : ω.pts, f p.1 := by
    rw [ballCount_eq_sum_distinctTuples_one]
    simp_rw [← coe_distinctTuplesOneEquiv_apply]
    rw [Equiv.tsum_eq (distinctTuplesOneEquiv ω.pts) (fun p : ω.pts ↦ f p.1), tsum_fintype]
  have h2 : (∑' z : distinctTuples 2 ω.pts, f (z.1 0) * f (z.1 1)) =
      ∑ p : ω.pts × ω.pts, if p.1 ≠ p.2 then f p.1.1 * f p.2.1 else 0 := by
    rw [← Equiv.tsum_eq e (fun z ↦ f (z.1 0) * f (z.1 1)),
      show (fun p : offDiag ↦ f ((e p).1 0) * f ((e p).1 1)) =
        fun p : offDiag ↦ f p.1.1.1 * f p.1.2.1 from rfl,
      tsum_subtype offDiag (fun p : ω.pts × ω.pts ↦ f p.1.1 * f p.2.1), tsum_fintype]
    exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by by_cases hab : a ≠ b <;> simp [offDiag, hab]
  have hsq : (∑ p : ω.pts, f p.1) ^ 2 = (∑ p : ω.pts, f p.1) +
      ∑ p : ω.pts × ω.pts, if p.1 ≠ p.2 then f p.1.1 * f p.2.1 else 0 := by
    rw [sq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    have hsplit : ∑ p : ω.pts × ω.pts, f p.1.1 * f p.2.1 =
        (∑ p : ω.pts × ω.pts, if p.1 = p.2 then f p.1.1 * f p.2.1 else 0) +
          ∑ p : ω.pts × ω.pts, if p.1 ≠ p.2 then f p.1.1 * f p.2.1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by by_cases h : a = b <;> simp [h]
    have hdiag : (∑ p : ω.pts × ω.pts, if p.1 = p.2 then f p.1.1 * f p.2.1 else 0) =
        ∑ p : ω.pts, f p.1 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm])
        (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
      by_cases ha : a.1 ∈ Metric.ball x r <;> simp [f, ha]
    rw [hsplit, hdiag]
  rw [h1, h2, hsq]

private lemma integrable_indicator_mul_projKernel_sq [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (φ : Fin M → C(X, ℝ)) {h : X × X → ℝ} (hhm : AEStronglyMeasurable h (μ.prod μ))
    (hhb : ∀ p, |h p| ≤ 1) :
    Integrable (fun p : X × X ↦ h p * projKernel φ p.1 p.2 ^ 2) (μ.prod μ) := by
  have hcont : Continuous fun p : X × X ↦ projKernel φ p.1 p.2 ^ 2 :=
    ((continuous_projKernel φ).pow 2).congr fun _ ↦ rfl
  refine (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono
    (hhm.mul hcont.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hhb p)

private lemma integral_prod_indicator_mul [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {K : X × X → ℝ} (hK : Integrable (fun p : X × X ↦
      s.indicator (fun _ ↦ (1 : ℝ)) p.1 * t.indicator (fun _ ↦ (1 : ℝ)) p.2 * K p) (μ.prod μ)) :
    ∫ p : X × X, s.indicator (fun _ ↦ (1 : ℝ)) p.1 * t.indicator (fun _ ↦ (1 : ℝ)) p.2 * K p
        ∂(μ.prod μ) =
      ∫ y in s, ∫ z in t, K (y, z) ∂μ ∂μ := by
  rw [integral_prod _ hK, ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ s
  · simp only [hy, indicator_of_mem, one_mul]
    rw [show (fun z ↦ t.indicator (fun _ ↦ (1 : ℝ)) z * K (y, z)) =
        t.indicator (fun z ↦ K (y, z)) from funext fun z ↦ by
          by_cases hz : z ∈ t <;> simp [hz], integral_indicator ht]
  · simp [hy]

/-- Integrability of `ballCount r x` under `finiteRankDPPLaw μ φ`. -/
@[fun_prop] theorem integrable_ballCount_finiteRankDPPLaw [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {φ : Fin M → C(X, ℝ)} (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0)
    (r : ℝ) (x : X) :
    Integrable (ballCount r x) (finiteRankDPPLaw μ φ) := by
  have : IsProbabilityMeasure (finiteRankDPPLaw μ φ) :=
    isProbabilityMeasure_finiteRankDPPLaw horth
  refine Integrable.mono' (integrable_const (M : ℝ))
    (measurable_ballCount r x).aestronglyMeasurable ?_
  filter_upwards [ae_ncard_finiteRankDPPLaw μ φ] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (ballCount_nonneg r x ω)]
  exact (ballCount_le_ncard r x ω).trans (by rw [hω])

private lemma integrable_ballCount_sub_sq [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {φ : Fin M → C(X, ℝ)}
    (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0) (r : ℝ) (x : X) (c : ℝ) :
    Integrable (fun ω : PointConfig X ↦ (ballCount r x ω - c) ^ 2) (finiteRankDPPLaw μ φ) := by
  have : IsProbabilityMeasure (finiteRankDPPLaw μ φ) :=
    isProbabilityMeasure_finiteRankDPPLaw horth
  refine Integrable.mono' (integrable_const (((M : ℝ) + |c|) ^ 2))
    (((measurable_ballCount r x).sub measurable_const).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_ncard_finiteRankDPPLaw μ φ] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hb : |ballCount r x ω - c| ≤ (M : ℝ) + |c| := by
    linarith [abs_sub (ballCount r x ω) c, abs_of_nonneg (ballCount_nonneg r x ω),
      ballCount_le_ncard r x ω, show (ω.pts.ncard : ℝ) = M from by rw [hω]]
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hb 2)

/-- **First moment of ball counts** under `finiteRankDPPLaw μ φ`:
`E[ballCount r x] = ∫_{B(x,r)} K(y, y) dμ(y)`. -/
theorem integral_ballCount_finiteRankDPPLaw [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {φ : Fin M → C(X, ℝ)}
    (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0) (r : ℝ) (x : X) :
    ∫ ω, ballCount r x ω ∂(finiteRankDPPLaw μ φ) =
      ∫ y in Metric.ball x r, projKernel φ y y ∂μ := by
  let f : X → ℝ := (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ))
  let g : (Fin 1 → X) → ℝ := fun y ↦ f (y 0)
  have hgm : Measurable g :=
    (measurable_const.indicator measurableSet_ball).comp (measurable_pi_apply 0)
  have hgb : ∃ C, ∀ y : Fin 1 → X, |g y| ≤ C := ⟨1, fun y ↦ by
    by_cases hy : y 0 ∈ Metric.ball x r <;> simp [g, f, hy]⟩
  have hL : (∫ ω : PointConfig X, ballCount r x ω ∂(finiteRankDPPLaw μ φ)) =
      ∫ ω : PointConfig X, (∑' z : distinctTuples 1 ω.pts, g z.1) ∂(finiteRankDPPLaw μ φ) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ ballCount_eq_sum_distinctTuples_one r x ω)
  have hR : (∫ y : Fin 1 → X, g y *
      Matrix.det (Matrix.of fun i j : Fin 1 ↦ projKernel φ (y i) (y j))
      ∂(Measure.pi fun _ : Fin 1 ↦ μ)) = ∫ y in Metric.ball x r, projKernel φ y y ∂μ := by
    have hdet (y : Fin 1 → X) :
        Matrix.det (Matrix.of fun i j : Fin 1 ↦ projKernel φ (y i) (y j)) =
          projKernel φ (y 0) (y 0) := by rw [Matrix.det_unique]; rfl
    simp_rw [hdet]
    have hmp : (∫ y : Fin 1 → X, g y * projKernel φ (y 0) (y 0) ∂(Measure.pi fun _ : Fin 1 ↦ μ)) =
        ∫ a : X, f a * projKernel φ a a ∂μ :=
      (measurePreserving_funUnique μ (Fin 1)).integral_comp' (fun a ↦ f a * projKernel φ a a)
    rw [hmp,
      show (fun y : X ↦ f y * projKernel φ y y) =
        (Metric.ball x r).indicator (fun y ↦ projKernel φ y y) from funext fun y ↦ by
          by_cases hy : y ∈ Metric.ball x r <;> simp [f, hy],
      integral_indicator measurableSet_ball]
  rw [hL, integral_sum_emb_finiteRankDPPLaw horth hgm hgb, hR]

/-- Constant-diagonal specialization of the first moment: when `∀ y, projKernel φ y y = M`,
`E[ballCount r x] = M * μ.real (Metric.ball x r)`. -/
theorem integral_ballCount_finiteRankDPPLaw_of_diag_eq [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {φ : Fin M → C(X, ℝ)} (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0)
    (hdiag : ∀ y, projKernel φ y y = (M : ℝ)) (r : ℝ) (x : X) :
    ∫ ω, ballCount r x ω ∂(finiteRankDPPLaw μ φ) = (M : ℝ) * μ.real (Metric.ball x r) := by
  rw [integral_ballCount_finiteRankDPPLaw horth r x,
    setIntegral_congr_fun measurableSet_ball (fun y _ ↦ hdiag y), setIntegral_const, smul_eq_mul,
    mul_comm]

/-- **Fixed-center ball number variance**:
`Var(ballCount r x) = ∫_{B(x,r)} ∫_{B(x,r)ᶜ} K(y,z)^2 dμ(z) dμ(y)`. -/
theorem variance_ballCount_finiteRankDPPLaw [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {φ : Fin M → C(X, ℝ)}
    (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0) (r : ℝ) (x : X) :
    ∫ ω, (ballCount r x ω - ∫ y in Metric.ball x r, projKernel φ y y ∂μ) ^ 2
        ∂(finiteRankDPPLaw μ φ) =
      ∫ y in Metric.ball x r, ∫ z in (Metric.ball x r)ᶜ, projKernel φ y z ^ 2 ∂μ ∂μ := by
  let P := finiteRankDPPLaw μ φ
  have : IsProbabilityMeasure P := isProbabilityMeasure_finiteRankDPPLaw horth
  let m : ℝ := ∫ y in Metric.ball x r, projKernel φ y y ∂μ
  let f : X → ℝ := (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ))
  let g₂ : (Fin 2 → X) → ℝ := fun y ↦ f (y 0) * f (y 1)
  have hgm₂ : Measurable g₂ :=
    ((measurable_const.indicator measurableSet_ball).comp (measurable_pi_apply 0)).mul
      ((measurable_const.indicator measurableSet_ball).comp (measurable_pi_apply 1))
  have hgb₂ : ∃ C, ∀ y : Fin 2 → X, |g₂ y| ≤ C := ⟨1, fun y ↦ by
    by_cases h0 : y 0 ∈ Metric.ball x r <;> by_cases h1 : y 1 ∈ Metric.ball x r <;>
      simp [g₂, f, h0, h1]⟩
  have h1 : Integrable (ballCount r x) P := integrable_ballCount_finiteRankDPPLaw horth r x
  have h2 : Integrable (fun ω ↦ ballCount r x ω ^ 2) P := by
    simpa only [sub_zero] using integrable_ballCount_sub_sq horth r x 0
  have hvar_exp : ∫ ω, (ballCount r x ω - m) ^ 2 ∂P = (∫ ω, ballCount r x ω ^ 2 ∂P) - m ^ 2 := by
    have h21 : Integrable (fun ω ↦ ballCount r x ω ^ 2 - (2 * m) * ballCount r x ω) P :=
      h2.sub (h1.const_mul (2 * m))
    rw [show (fun ω : PointConfig X ↦ (ballCount r x ω - m) ^ 2) =
        fun ω ↦ (ballCount r x ω ^ 2 - (2 * m) * ballCount r x ω) + m ^ 2 from
        funext fun _ ↦ by ring,
      integral_add h21 (integrable_const (m ^ 2)),
      integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul,
      integral_ballCount_finiteRankDPPLaw horth r x, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  have hsum2_int : Integrable (fun ω : PointConfig X ↦ ∑' z : distinctTuples 2 ω.pts,
    g₂ z.1) P := by
    rw [show (fun ω : PointConfig X ↦ ∑' z : distinctTuples 2 ω.pts, g₂ z.1) =
        fun ω ↦ ballCount r x ω ^ 2 - ballCount r x ω from funext fun ω ↦ by
      rw [ballCount_sq_eq_add_sum_distinctTuples_two r x ω]; ring]
    exact h2.sub h1
  have hsecond : ∫ ω, ballCount r x ω ^ 2 ∂P = m +
      ∫ y : Fin 2 → X, g₂ y * Matrix.det (Matrix.of fun i j : Fin 2 ↦ projKernel φ (y i) (y j))
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
    rw [show (fun ω : PointConfig X ↦ ballCount r x ω ^ 2) =
        fun ω ↦ ballCount r x ω + ∑' z : distinctTuples 2 ω.pts, g₂ z.1 from
      funext fun ω ↦ ballCount_sq_eq_add_sum_distinctTuples_two r x ω,
      integral_add h1 hsum2_int, integral_ballCount_finiteRankDPPLaw horth r x,
      integral_sum_emb_finiteRankDPPLaw horth hgm₂ hgb₂]
  have hpi2 : (∫ y : Fin 2 → X, g₂ y *
      Matrix.det (Matrix.of fun i j : Fin 2 ↦ projKernel φ (y i) (y j))
      ∂(Measure.pi fun _ : Fin 2 ↦ μ)) =
      m ^ 2 - ∫ y in Metric.ball x r, ∫ z in Metric.ball x r, projKernel φ y z ^ 2 ∂μ ∂μ := by
    have hdet2 (y : Fin 2 → X) :
        Matrix.det (Matrix.of fun i j : Fin 2 ↦ projKernel φ (y i) (y j)) =
          projKernel φ (y 0) (y 0) * projKernel φ (y 1) (y 1) - projKernel φ (y 0) (y 1) ^ 2 := by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]
      rw [projKernel_symm φ (y 1) (y 0), sq]
    simp_rw [hdet2]
    have hfun2 : (fun y : Fin 2 → X ↦ g₂ y *
          (projKernel φ (y 0) (y 0) * projKernel φ (y 1) (y 1) - projKernel φ (y 0) (y 1) ^ 2)) =
        fun y ↦ (fun p : X × X ↦ f p.1 * f p.2 *
          (projKernel φ p.1 p.1 * projKernel φ p.2 p.2 - projKernel φ p.1 p.2 ^ 2))
          (MeasurableEquiv.finTwoArrow y) := rfl
    rw [hfun2, (measurePreserving_finTwoArrow μ).integral_comp' (fun p ↦ f p.1 * f p.2 *
        (projKernel φ p.1 p.1 * projKernel φ p.2 p.2 - projKernel φ p.1 p.2 ^ 2))]
    have hm1 : Integrable (fun y : X ↦ f y * projKernel φ y y) μ :=
      (((continuous_projKernel φ).comp
          (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mono
        ((measurable_const.indicator measurableSet_ball).aestronglyMeasurable.mul
          ((continuous_projKernel φ).comp
            (continuous_id.prodMk continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          refine mul_le_of_le_one_left (abs_nonneg _) ?_
          by_cases hy : y ∈ Metric.ball x r <;> simp [f, hy])
    have hintA : Integrable (fun p : X × X ↦
        (f p.1 * projKernel φ p.1 p.1) * (f p.2 * projKernel φ p.2 p.2)) (μ.prod μ) :=
      Integrable.mul_prod hm1 hm1
    have hintB : Integrable (fun p : X × X ↦ f p.1 * f p.2 * projKernel φ p.1 p.2 ^ 2)
        (μ.prod μ) :=
      integrable_indicator_mul_projKernel_sq μ φ
        (((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul
          ((measurable_const.indicator measurableSet_ball).comp
            measurable_snd)).aestronglyMeasurable
        (fun ⟨y, z⟩ ↦ by
          by_cases hy : y ∈ Metric.ball x r <;> by_cases hz : z ∈ Metric.ball x r <;>
            simp [f, hy, hz])
    rw [show (fun p : X × X ↦ f p.1 * f p.2 *
          (projKernel φ p.1 p.1 * projKernel φ p.2 p.2 - projKernel φ p.1 p.2 ^ 2)) =
        fun p ↦ (f p.1 * projKernel φ p.1 p.1) * (f p.2 * projKernel φ p.2 p.2) -
          f p.1 * f p.2 * projKernel φ p.1 p.2 ^ 2 from funext fun _ ↦ by ring,
      integral_sub hintA hintB]
    have hA : (∫ p : X × X, (f p.1 * projKernel φ p.1 p.1) * (f p.2 * projKernel φ p.2 p.2)
        ∂(μ.prod μ)) = m ^ 2 := by
      rw [integral_prod_mul (f := fun y ↦ f y * projKernel φ y y)
        (g := fun z ↦ f z * projKernel φ z z), ← sq,
        show (fun y : X ↦ f y * projKernel φ y y) =
          (Metric.ball x r).indicator (fun y ↦ projKernel φ y y) from funext fun y ↦ by
            by_cases hy : y ∈ Metric.ball x r <;> simp [f, hy],
        integral_indicator measurableSet_ball]
    have hB : (∫ p : X × X, f p.1 * f p.2 * projKernel φ p.1 p.2 ^ 2 ∂(μ.prod μ)) =
        ∫ y in Metric.ball x r, ∫ z in Metric.ball x r, projKernel φ y z ^ 2 ∂μ ∂μ :=
      integral_prod_indicator_mul measurableSet_ball measurableSet_ball hintB
    rw [hA, hB]
  rw [hvar_exp, hsecond, hpi2]
  have hdiag_split (y : X) : projKernel φ y y =
      (∫ z in Metric.ball x r, projKernel φ y z ^ 2 ∂μ) +
        ∫ z in (Metric.ball x r)ᶜ, projKernel φ y z ^ 2 ∂μ := by
    have hint_y : Integrable (fun z : X ↦ projKernel φ y z ^ 2) μ :=
      (((continuous_projKernel φ).comp
          (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sq_projKernel horth y, ← integral_add_compl measurableSet_ball hint_y]
  have hint_prod_ball (s : Set X) (hs : MeasurableSet s) :
      Integrable (fun y : X ↦ ∫ z in s,
        projKernel φ y z ^ 2 ∂μ) (μ.restrict (Metric.ball x r)) := by
    have hint_p : Integrable (fun p : X × X ↦
        s.indicator (fun _ ↦ (1 : ℝ)) p.2 * projKernel φ p.1 p.2 ^ 2) (μ.prod μ) :=
      integrable_indicator_mul_projKernel_sq μ φ
        ((measurable_const.indicator hs).comp measurable_snd).aestronglyMeasurable
        (fun p ↦ by by_cases hp : p.2 ∈ s <;> simp [hp])
    rw [show (fun y : X ↦ ∫ z in s, projKernel φ y z ^ 2 ∂μ) =
        fun y ↦ ∫ z, s.indicator (fun _ ↦ (1 : ℝ)) z * projKernel φ y z ^ 2 ∂μ from
      funext fun y ↦ by rw [show (fun z : X ↦ s.indicator (fun _ ↦ (1 : ℝ)) z *
        projKernel φ y z ^ 2) = s.indicator (fun z ↦ projKernel φ y z ^ 2) from funext fun z ↦ by
          by_cases hz : z ∈ s <;> simp [hz], integral_indicator hs]]
    exact hint_p.integral_prod_left.restrict
  have hm_split : m =
      (∫ y in Metric.ball x r, ∫ z in Metric.ball x r, projKernel φ y z ^ 2 ∂μ ∂μ) +
        ∫ y in Metric.ball x r, ∫ z in (Metric.ball x r)ᶜ, projKernel φ y z ^ 2 ∂μ ∂μ := by
    rw [← integral_add (hint_prod_ball (Metric.ball x r) measurableSet_ball)
      (hint_prod_ball (Metric.ball x r)ᶜ measurableSet_ball.compl)]
    exact setIntegral_congr_fun measurableSet_ball (fun y _ ↦ hdiag_split y)
  linarith

/-- Constant-diagonal specialization of the fixed-center ball number variance: when
`∀ y, projKernel φ y y = M`,
`∫ ω, (ballCount r x ω - M * μ.real (Metric.ball x r)) ^ 2 ∂(finiteRankDPPLaw μ φ) =
  ∫ y in Metric.ball x r, ∫ z in (Metric.ball x r)ᶜ, projKernel φ y z ^ 2 ∂μ ∂μ`. -/
theorem variance_ballCount_finiteRankDPPLaw_of_diag_eq [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {φ : Fin M → C(X, ℝ)} (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0)
    (hdiag : ∀ y, projKernel φ y y = (M : ℝ)) (r : ℝ) (x : X) :
    ∫ ω, (ballCount r x ω - (M : ℝ) * μ.real (Metric.ball x r)) ^ 2 ∂(finiteRankDPPLaw μ φ) =
      ∫ y in Metric.ball x r, ∫ z in (Metric.ball x r)ᶜ, projKernel φ y z ^ 2 ∂μ ∂μ := by
  have hm : (∫ y in Metric.ball x r, projKernel φ y y ∂μ) = (M : ℝ) * μ.real (Metric.ball x r) := by
    rw [setIntegral_congr_fun measurableSet_ball (fun y _ ↦ hdiag y), setIntegral_const,
      smul_eq_mul, mul_comm]
  rw [← hm]; exact variance_ballCount_finiteRankDPPLaw horth r x

end FixedCenterMoments

/-! ### 3. Spatially averaged ball number variance -/

section AveragedVariance
variable {X : Type*} {M : ℕ}

private lemma integrable_ball_variance_prod [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {φ : Fin M → C(X, ℝ)}
    (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0) (r : ℝ) :
    Integrable (fun p : X × PointConfig X ↦
        (ballCount r p.1 p.2 - (M : ℝ) * μ.real (Metric.ball p.1 r)) ^ 2)
      (μ.prod (finiteRankDPPLaw μ φ)) := by
  let P := finiteRankDPPLaw μ φ
  have : IsProbabilityMeasure P := isProbabilityMeasure_finiteRankDPPLaw horth
  have hmeas : Measurable (fun p : X × PointConfig X ↦
      (ballCount r p.1 p.2 - (M : ℝ) * μ.real (Metric.ball p.1 r)) ^ 2) :=
    ((measurable_uncurry_ballCount r).sub
      (measurable_const.mul ((measurable_measureReal_ball μ r).comp measurable_fst))).pow_const 2
  let S : Set (PointConfig X) := {ω | ω.pts.ncard = M}
  have hnull : (μ.prod P) (Set.univ ×ˢ Sᶜ) = 0 := by
    rw [Measure.prod_prod, show P Sᶜ = 0 from ae_iff.mp (ae_ncard_finiteRankDPPLaw μ φ), mul_zero]
  refine Integrable.mono' (integrable_const ((M : ℝ) ^ 2)) hmeas.aestronglyMeasurable ?_
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hnull
  rcases p with ⟨x, ω⟩
  refine ⟨mem_univ x, fun hω ↦ hp ?_⟩
  have hωM : ω.pts.ncard = M := hω
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ballCount r x ω - (M : ℝ) * μ.real (Metric.ball x r) ≤ (M : ℝ) := by
    have hle := ballCount_le_ncard r x ω
    have hm0 : 0 ≤ (M : ℝ) * μ.real (Metric.ball x r) :=
      mul_nonneg (Nat.cast_nonneg M) measureReal_nonneg
    linarith [show (ω.pts.ncard : ℝ) = M from by rw [hωM]]
  have h2 : -((M : ℝ)) ≤ ballCount r x ω - (M : ℝ) * μ.real (Metric.ball x r) := by
    have hnn := ballCount_nonneg r x ω
    have hm1 : (M : ℝ) * μ.real (Metric.ball x r) ≤ (M : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg M) measureReal_le_one
    linarith
  exact (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨h2, h1⟩) 2)

/-- **Fubini interchange for averaged ball variance**:
`E[ ∫_X (ballCount r x ω - M * μ.real (B(x,r)))^2 dμ(x) ] =
  ∫_X E[(ballCount r x ω - M * μ.real (B(x,r)))^2] dμ(x)`. -/
theorem integral_ball_variance_ballCount_finiteRankDPPLaw [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {φ : Fin M → C(X, ℝ)} (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0)
    (r : ℝ) :
    ∫ ω, ∫ x, (ballCount r x ω - (M : ℝ) * μ.real (Metric.ball x r)) ^ 2 ∂μ
        ∂(finiteRankDPPLaw μ φ) =
      ∫ x, ∫ ω, (ballCount r x ω - (M : ℝ) * μ.real (Metric.ball x r)) ^ 2
        ∂(finiteRankDPPLaw μ φ) ∂μ := by
  have : IsProbabilityMeasure (finiteRankDPPLaw μ φ) :=
    isProbabilityMeasure_finiteRankDPPLaw horth
  exact (integral_integral_swap (integrable_ball_variance_prod horth r)).symm

/-- **Spatially averaged ball number variance** via Fubini and metric symmetry: when
`∀ y, projKernel φ y y = M`,
`∫ x, ∫ ω, (ballCount r x ω - M * μ.real (B(x,r)))^2 dP dμ =
  (1 / 2) * ∫ y, ∫ z, μ.real (symmDiff (B(y,r)) (B(z,r))) * K(y,z)^2 dμ(z) dμ(y)`. -/
theorem integral_variance_ballCount_finiteRankDPPLaw [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {φ : Fin M → C(X, ℝ)} (horth : ∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0)
    (hdiag : ∀ y, projKernel φ y y = (M : ℝ)) (r : ℝ) :
    ∫ x, ∫ ω, (ballCount r x ω - (M : ℝ) * μ.real (Metric.ball x r)) ^ 2
        ∂(finiteRankDPPLaw μ φ) ∂μ =
      (1 / 2 : ℝ) * ∫ y, ∫ z, μ.real (symmDiff (Metric.ball y r) (Metric.ball z r)) *
        projKernel φ y z ^ 2 ∂μ ∂μ := by
  simp_rw [variance_ballCount_finiteRankDPPLaw_of_diag_eq horth hdiag r]
  let G : X → (X × X) → ℝ := fun x p ↦
    (Metric.ball p.1 r \ Metric.ball p.2 r).indicator (fun _ ↦ (1 : ℝ)) x * projKernel φ p.1 p.2 ^ 2
  have hball_rel_meas : MeasurableSet {q : X × X | dist q.1 q.2 < r} :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have hG_meas : Measurable (Function.uncurry G) := by
    let S : Set (X × (X × X)) := {q | dist q.1 q.2.1 < r} ∩ ({q | dist q.1 q.2.2 < r})ᶜ
    have hS : MeasurableSet S :=
      (hball_rel_meas.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        (hball_rel_meas.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).compl
    have heq : Function.uncurry G = fun q : X × (X × X) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) q * projKernel φ q.2.1 q.2.2 ^ 2 := by
      ext ⟨x, ⟨y, z⟩⟩
      dsimp only [Function.uncurry_apply_pair, G]
      by_cases hy : x ∈ Metric.ball y r <;> by_cases hz : x ∈ Metric.ball z r
      · have hL : x ∉ Metric.ball y r \ Metric.ball z r := fun h ↦ h.2 hz
        have hR : (x, (y, z)) ∉ S := fun h ↦ h.2 (Metric.mem_ball.mp hz)
        rw [indicator_of_notMem hL, indicator_of_notMem hR]
      · have hL : x ∈ Metric.ball y r \ Metric.ball z r := ⟨hy, hz⟩
        have hR : (x, (y, z)) ∈ S := ⟨Metric.mem_ball.mp hy, Metric.mem_ball.mp.mt hz⟩
        rw [indicator_of_mem hL, indicator_of_mem hR]
      · have hL : x ∉ Metric.ball y r \ Metric.ball z r := fun h ↦ hy h.1
        have hR : (x, (y, z)) ∉ S := fun h ↦ hy (Metric.mem_ball.mp h.1)
        rw [indicator_of_notMem hL, indicator_of_notMem hR]
      · have hL : x ∉ Metric.ball y r \ Metric.ball z r := fun h ↦ hy h.1
        have hR : (x, (y, z)) ∉ S := fun h ↦ hy (Metric.mem_ball.mp h.1)
        rw [indicator_of_notMem hL, indicator_of_notMem hR]
    rw [heq]
    have hK_cont : Continuous fun q : X × (X × X) ↦ projKernel φ q.2.1 q.2.2 ^ 2 :=
      ((continuous_projKernel φ).comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))).pow 2
    exact (measurable_const.indicator hS).mul hK_cont.measurable
  have hG_int : Integrable (Function.uncurry G) (μ.prod (μ.prod μ)) := by
    have hK_cont : Continuous fun q : X × (X × X) ↦ projKernel φ q.2.1 q.2.2 ^ 2 :=
      ((continuous_projKernel φ).comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))).pow 2
    refine (hK_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mono hG_meas.aestronglyMeasurable
      (ae_of_all _ fun ⟨x, ⟨y, z⟩⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, G]
    have hind : |(Metric.ball y r \ Metric.ball z r).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ Metric.ball y r \ Metric.ball z r <;> simp [hx]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (projKernel φ y z))]
    exact mul_le_of_le_one_left (sq_nonneg _) hind
  have hinner_x (x : X) :
      (∫ y in Metric.ball x r, ∫ z in (Metric.ball x r)ᶜ, projKernel φ y z ^ 2 ∂μ ∂μ) =
        ∫ p : X × X, G x p ∂(μ.prod μ) := by
    have hGx_eq : G x = fun p : X × X ↦
        (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (Metric.ball x r)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.2 * projKernel φ p.1 p.2 ^ 2 := by
      ext ⟨y, z⟩; simp only [G]
      by_cases hy : y ∈ Metric.ball x r <;> by_cases hz : z ∈ Metric.ball x r
      · have hL : x ∉ Metric.ball y r \ Metric.ball z r := fun h ↦ h.2 (Metric.mem_ball_comm.mp hz)
        rw [indicator_of_notMem hL, indicator_of_mem hy,
          indicator_of_notMem (notMem_compl_iff.mpr hz), mul_zero, zero_mul]
      · have hL : x ∈ Metric.ball y r \ Metric.ball z r :=
          ⟨Metric.mem_ball_comm.mp hy, fun h ↦ hz (Metric.mem_ball_comm.mp h)⟩
        rw [indicator_of_mem hL, indicator_of_mem hy, indicator_of_mem hz, one_mul, one_mul,
          one_mul]
      · have hL : x ∉ Metric.ball y r \ Metric.ball z r := fun h ↦ hy (Metric.mem_ball_comm.mp h.1)
        rw [indicator_of_notMem hL, indicator_of_notMem hy, zero_mul, zero_mul, zero_mul]
      · have hL : x ∉ Metric.ball y r \ Metric.ball z r := fun h ↦ hy (Metric.mem_ball_comm.mp h.1)
        rw [indicator_of_notMem hL, indicator_of_notMem hy, zero_mul, zero_mul, zero_mul]
    have hGp_int : Integrable (fun p : X × X ↦
        (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (Metric.ball x r)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.2 * projKernel φ p.1 p.2 ^ 2)
        (μ.prod μ) :=
      integrable_indicator_mul_projKernel_sq μ φ
        (((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul
          ((measurable_const.indicator measurableSet_ball.compl).comp
            measurable_snd)).aestronglyMeasurable
        (fun ⟨y, z⟩ ↦ by
          by_cases hy : y ∈ Metric.ball x r <;> by_cases hz : z ∈ Metric.ball x r <;>
            simp [hy, hz])
    rw [hGx_eq]
    exact (integral_prod_indicator_mul measurableSet_ball measurableSet_ball.compl hGp_int).symm
  simp_rw [hinner_x]
  rw [integral_integral_swap hG_int]
  have hinner_p (p : X × X) :
      (∫ x, G x p ∂μ) = μ.real (Metric.ball p.1 r \ Metric.ball p.2 r) *
        projKernel φ p.1 p.2 ^ 2 := by
    simp only [G, integral_mul_const,
      integral_indicator (measurableSet_ball.diff measurableSet_ball), setIntegral_const,
      smul_eq_mul, mul_one]
  simp_rw [hinner_p]
  let F : X → X → ℝ := fun y z ↦ μ.real (Metric.ball y r \ Metric.ball z r) * projKernel φ y z ^ 2
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [show Function.uncurry F = fun p : X × X ↦ ∫ x, G x p ∂μ from
      funext fun ⟨y, z⟩ ↦ (hinner_p (y, z)).symm]
    exact hG_int.integral_prod_right
  have hF_symm_int : Integrable (fun p : X × X ↦ F p.2 p.1) (μ.prod μ) :=
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hF_int
      |>.congr (ae_of_all _ fun _ ↦ rfl)
  have hsymm_eq (y z : X) :
      F y z + F z y = μ.real (symmDiff (Metric.ball y r) (Metric.ball z r)) *
        projKernel φ y z ^ 2 := by
    dsimp only [F]
    rw [projKernel_symm φ z y, ← add_mul, Set.symmDiff_def,
      measureReal_union disjoint_sdiff_sdiff (measurableSet_ball.diff measurableSet_ball)]
  have hadd : 2 * (∫ p : X × X, F p.1 p.2 ∂(μ.prod μ)) =
      ∫ y, ∫ z, μ.real (symmDiff (Metric.ball y r) (Metric.ball z r)) *
        projKernel φ y z ^ 2 ∂μ ∂μ := by
    have hswap_eq : (∫ p : X × X, F p.2 p.1 ∂(μ.prod μ)) = ∫ p : X × X, F p.1 p.2 ∂(μ.prod μ) := by
      rw [integral_prod (fun p : X × X ↦ F p.2 p.1) hF_symm_int,
        integral_prod (fun p : X × X ↦ F p.1 p.2) hF_int]
      exact (integral_integral_swap hF_int).symm
    calc
      2 * (∫ p : X × X, F p.1 p.2 ∂(μ.prod μ))
          = (∫ p : X × X, F p.1 p.2 ∂(μ.prod μ)) + (∫ p : X × X, F p.2 p.1 ∂(μ.prod μ)) := by
              rw [hswap_eq]; ring
      _ = ∫ p : X × X, (F p.1 p.2 + F p.2 p.1) ∂(μ.prod μ) := (integral_add hF_int hF_symm_int).symm
      _ = ∫ p : X × X, μ.real (symmDiff (Metric.ball p.1 r) (Metric.ball p.2 r)) *
            projKernel φ p.1 p.2 ^ 2 ∂(μ.prod μ) :=
          integral_congr_ae (ae_of_all _ fun ⟨y, z⟩ ↦ hsymm_eq y z)
      _ = ∫ y, ∫ z, μ.real (symmDiff (Metric.ball y r) (Metric.ball z r)) *
            projKernel φ y z ^ 2 ∂μ ∂μ :=
          integral_prod _ ((hF_int.add hF_symm_int).congr (ae_of_all _ fun ⟨y, z⟩ ↦ hsymm_eq y z))
  change (∫ p : X × X, F p.1 p.2 ∂(μ.prod μ)) = _
  linarith

end AveragedVariance

/-! ### 4. Non-degenerate two-point witness -/

section Witness

/- Concrete non-degenerate `0`-axiom example on `X₂ = {0, 1} ⊆ ℝ` with `M = 1`, `φ 0 = 1`,
`μ = (1 / 2) (δ₀ + δ₁)`, and radius `r = 1 / 2`: first moment `1 / 2`, fixed-center variance
`1 / 4 ≠ 0`, and spatially averaged ball variance `1 / 4`. -/
example :
    let X₂ := ({(0 : ℝ), (1 : ℝ)} : Set ℝ)
    let _hc : CompactSpace X₂ :=
      isCompact_iff_compactSpace.mp ((isCompact_singleton (x := (1 : ℝ))).insert 0)
    let x₀ : X₂ := ⟨0, Or.inl rfl⟩
    let x₁ : X₂ := ⟨1, Or.inr rfl⟩
    let μ : Measure X₂ := (1 / 2 : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac x₁)
    let φ : Fin 1 → C(X₂, ℝ) := fun _ ↦ ContinuousMap.const X₂ 1
    IsProbabilityMeasure μ ∧
      (∀ i j, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0) ∧
      (∀ y, projKernel φ y y = ((1 : ℕ) : ℝ)) ∧
      (∫ ω, ballCount (1 / 2) x₀ ω ∂(finiteRankDPPLaw μ φ) = 1 / 2) ∧
      (∫ ω, (ballCount (1 / 2) x₀ ω - ((1 : ℕ) : ℝ) * μ.real (Metric.ball x₀ (1 / 2))) ^ 2
        ∂(finiteRankDPPLaw μ φ) = 1 / 4) ∧
      (∫ x, ∫ ω, (ballCount (1 / 2) x ω - ((1 : ℕ) : ℝ) * μ.real (Metric.ball x (1 / 2))) ^ 2
        ∂(finiteRankDPPLaw μ φ) ∂μ = 1 / 4) := by
  intro X₂ _hc x₀ x₁ μ φ
  have hne : x₀ ≠ x₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, measure_univ, smul_eq_mul, one_div]
    rw [show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero
      ENNReal.ofNat_ne_top]⟩
  have horth : ∀ i j : Fin 1, ∫ x, φ i x * φ j x ∂μ = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i; fin_cases j
    simp [φ, integral_const, measureReal_def, measure_univ]
  have hdiag : ∀ y : X₂, projKernel φ y y = ((1 : ℕ) : ℝ) := fun y ↦ by simp [projKernel_apply, φ]
  have hball_eq (x : X₂) : Metric.ball x (1 / 2 : ℝ) = {x} := by
    ext y; simp only [Metric.mem_ball, mem_singleton_iff, Subtype.dist_eq, Real.dist_eq]
    rcases x with ⟨xv, hx⟩; rcases y with ⟨yv, hy⟩
    simp only [X₂, mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hμ_sing (x : X₂) : μ.real {x} = 1 / 2 := by
    rw [measureReal_def]
    rcases x with ⟨xv, hx⟩
    simp only [X₂, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [show (⟨0, Or.inl rfl⟩ : X₂) = x₀ from rfl, smul_apply, add_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _),
        indicator_of_mem (mem_singleton x₀),
        indicator_of_notMem (mt mem_singleton_iff.mp hne.symm), Pi.one_apply, add_zero,
        smul_eq_mul, mul_one]
      norm_num
    · rw [show (⟨1, Or.inr rfl⟩ : X₂) = x₁ from rfl, smul_apply, add_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _),
        indicator_of_mem (mem_singleton x₁),
        indicator_of_notMem (mt mem_singleton_iff.mp hne), Pi.one_apply, zero_add,
        smul_eq_mul, mul_one]
      norm_num
  have hμ_ball (x : X₂) : μ.real (Metric.ball x (1 / 2 : ℝ)) = 1 / 2 := by
    rw [hball_eq x, hμ_sing x]
  have hμ_compl (x : X₂) : μ.real (Metric.ball x (1 / 2 : ℝ))ᶜ = 1 / 2 := by
    rw [measureReal_compl measurableSet_ball, measureReal_def, measure_univ, ENNReal.toReal_one,
      hμ_ball x]; norm_num
  have hvar_x (x : X₂) :
      ∫ ω, (ballCount (1 / 2) x ω - ((1 : ℕ) : ℝ) * μ.real (Metric.ball x (1 / 2))) ^ 2
        ∂(finiteRankDPPLaw μ φ) = 1 / 4 := by
    rw [variance_ballCount_finiteRankDPPLaw_of_diag_eq horth hdiag (1 / 2) x]
    have hK (y z : X₂) : projKernel φ y z ^ 2 = 1 := by simp [projKernel_apply, φ]
    simp_rw [hK, setIntegral_const, smul_eq_mul, mul_one, hμ_compl x, hμ_ball x]; norm_num
  refine ⟨hprob, horth, hdiag, ?_, hvar_x x₀, ?_⟩
  · rw [integral_ballCount_finiteRankDPPLaw_of_diag_eq horth hdiag (1 / 2) x₀, hμ_ball x₀]; norm_num
  · simp_rw [hvar_x]; rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]

end Witness

end PaperLib.ProbabilityTheory
