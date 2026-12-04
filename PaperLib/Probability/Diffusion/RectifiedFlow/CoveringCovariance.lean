module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.TiltMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.GaussianTail.LatticeCoverage
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.Moments.SecondMomentMatrix
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic

/-!
# Metric-Entropy Typical Sets and Posterior Covariance Trace Bounds

This module develops metric-entropy typical sets, Gaussian concentration tail bounds, and
exponential-quadratic-linear tilt posterior covariance trace bounds on
`EuclideanSpace ℝ (Fin d)`:

1. **Metric-entropy typical sets and Gaussian concentration**: given a support set `S` covered by
   `M` closed balls of radius `ε₀` around `centers : Fin M → EuclideanSpace ℝ (Fin d)`, we
   construct a greedy disjoint measurable partition `disjointBallCover`, the heavy-cell index
   finset `heavyCoverIndices`, the Gaussian typical set `gaussianTypicalSet`, and the linear
   interpolation typical set `rfTypicalSet`. We prove concentration tail bounds under both
   `stdGaussian` and the interpolation law `(P.prod (stdGaussian _)).map (t • · + (1 - t) • ·)`,
   together with a finite-cover extraction lemma from `Metric.coveringNumber`.
2. **Posterior covariance trace bound**: for `t ∈ (0, 1)` and `x ∈ rfTypicalSet P S centers ε₀ Λ t`,
   we bound `Matrix.trace (TauCeti.covMatrix Q_x)` for the exponential-quadratic-linear tilt
   `Q_x = expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2)` via likelihood-ratio
   truncation across heavy covering cells.

## Main declarations

- `PaperLib.ProbabilityTheory.disjointBallCover`, `PaperLib.ProbabilityTheory.heavyCoverIndices`,
  `PaperLib.ProbabilityTheory.gaussianTypicalSet`, `PaperLib.ProbabilityTheory.rfTypicalSet`:
  typical-set definitions and measurability/disjointness APIs.
- `PaperLib.ProbabilityTheory.measureReal_compl_gaussianTypicalSet_le`,
  `PaperLib.ProbabilityTheory.measureReal_compl_rfTypicalSet_le`,
  `PaperLib.ProbabilityTheory.exists_centers_of_coveringNumber_le`: Gaussian and interpolation
  typical-set concentration bounds and `Metric.minimalCover` center extraction.
- `PaperLib.ProbabilityTheory.trace_covMatrix_expQuadLinearTilt_le_of_mem_rfTypicalSet`,
  `PaperLib.ProbabilityTheory.trace_covMatrix_expQuadLinearTilt_le_of_supp_eq_one`: posterior
  covariance trace bounds on `rfTypicalSet`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Metric-Entropy Typical Set & Gaussian Concentration -/

section TypicalSet

/-- Greedy disjoint measurable partition of `closure S` induced by closed balls of radius `ε₀`
around `centers : Fin M → EuclideanSpace ℝ (Fin d)`. -/
def disjointBallCover {d M : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (centers : Fin M → EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (m : Fin M) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (closure S ∩ Metric.closedBall (centers m) ε₀) \
    ⋃ j : {j : Fin M // j < m}, Metric.closedBall (centers j.1) ε₀

/-- Defining formula for `PaperLib.ProbabilityTheory.disjointBallCover`. -/
theorem disjointBallCover_def {d M : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (centers : Fin M → EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (m : Fin M) :
    disjointBallCover S centers ε₀ m =
      (closure S ∩ Metric.closedBall (centers m) ε₀) \
        ⋃ j : {j : Fin M // j < m}, Metric.closedBall (centers j.1) ε₀ := by rfl

/-- Each cell of `PaperLib.ProbabilityTheory.disjointBallCover` is Borel measurable. -/
theorem measurableSet_disjointBallCover {d M : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (centers : Fin M → EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (m : Fin M) :
    MeasurableSet (disjointBallCover S centers ε₀ m) := by
  rw [disjointBallCover_def]
  refine (isClosed_closure.measurableSet.inter Metric.isClosed_closedBall.measurableSet).diff ?_
  exact MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet

/-- Every cell of `PaperLib.ProbabilityTheory.disjointBallCover` is contained in `closure S`. -/
theorem disjointBallCover_subset_closure {d M : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (centers : Fin M → EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (m : Fin M) :
    disjointBallCover S centers ε₀ m ⊆ closure S :=
  Set.sdiff_subset.trans inter_subset_left

/-- Every cell of `PaperLib.ProbabilityTheory.disjointBallCover` is contained in its defining
ball. -/
theorem disjointBallCover_subset_closedBall {d M : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (centers : Fin M → EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (m : Fin M) :
    disjointBallCover S centers ε₀ m ⊆ Metric.closedBall (centers m) ε₀ :=
  Set.sdiff_subset.trans inter_subset_right

/-- Cells of `PaperLib.ProbabilityTheory.disjointBallCover` are pairwise disjoint. -/
theorem pairwise_disjoint_disjointBallCover {d M : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (centers : Fin M → EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) :
    Pairwise fun m₁ m₂ ↦ Disjoint (disjointBallCover S centers ε₀ m₁)
      (disjointBallCover S centers ε₀ m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hx₂.2 (mem_iUnion.mpr ⟨⟨m₁, hlt⟩, hx₁.1.2⟩)
  · exact hx₁.2 (mem_iUnion.mpr ⟨⟨m₂, hgt⟩, hx₂.1.2⟩)

/-- Whenever `S` is covered by the closed `ε₀`-balls around `centers`, the greedy partition
`disjointBallCover` covers `closure S` exactly. -/
theorem iUnion_disjointBallCover_eq_closure {d M : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {centers : Fin M → EuclideanSpace ℝ (Fin d)} {ε₀ : ℝ}
    (hS : S ⊆ ⋃ m : Fin M, Metric.closedBall (centers m) ε₀) :
    (⋃ m : Fin M, disjointBallCover S centers ε₀ m) = closure S := by
  classical
  have hclosed : IsClosed (⋃ m : Fin M, Metric.closedBall (centers m) ε₀) :=
    isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
  have hcl : closure S ⊆ ⋃ m : Fin M, Metric.closedBall (centers m) ε₀ :=
    closure_minimal hS hclosed
  refine Subset.antisymm (iUnion_subset fun m ↦ disjointBallCover_subset_closure S centers ε₀ m) ?_
  intro x hx
  have hex : ∃ m : Fin M, x ∈ Metric.closedBall (centers m) ε₀ := mem_iUnion.mp (hcl hx)
  let F : Finset (Fin M) := Finset.univ.filter fun m ↦ x ∈ Metric.closedBall (centers m) ε₀
  have hF : F.Nonempty := by
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  let m₀ : Fin M := F.min' hF
  have hm₀_mem : m₀ ∈ F := Finset.min'_mem F hF
  have hm₀_ball : x ∈ Metric.closedBall (centers m₀) ε₀ := (Finset.mem_filter.mp hm₀_mem).2
  refine mem_iUnion.mpr ⟨m₀, ⟨hx, hm₀_ball⟩, ?_⟩
  intro hprev
  obtain ⟨⟨j, hj_lt⟩, hj_ball⟩ := mem_iUnion.mp hprev
  have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ball⟩
  exact absurd (Finset.min'_le F j hjF) (not_le.mpr hj_lt)

/-- If a probability measure assigns full mass `1` to `S`, it also assigns mass `1` to
`closure S`. -/
theorem measure_closure_eq_one_of_measure_eq_one {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {S : Set α} (hP : P S = 1) :
    P (closure S) = 1 :=
  le_antisymm prob_le_one (hP ▸ measure_mono subset_closure)

/-- Finset of covering cell indices carrying probability mass at least `exp (-Λ)`. -/
def heavyCoverIndices {d M : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (ε₀ Λ : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ Real.exp (-Λ) ≤ P.real (disjointBallCover S centers ε₀ m)

/-- Defining formula for `PaperLib.ProbabilityTheory.heavyCoverIndices`. -/
theorem heavyCoverIndices_def {d M : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (ε₀ Λ : ℝ) :
    heavyCoverIndices P S centers ε₀ Λ =
      Finset.univ.filter fun m ↦ Real.exp (-Λ) ≤ P.real (disjointBallCover S centers ε₀ m) := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.heavyCoverIndices`. -/
@[simp, grind =]
theorem mem_heavyCoverIndices_iff {d M : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (ε₀ Λ : ℝ) (m : Fin M) :
    m ∈ heavyCoverIndices P S centers ε₀ Λ ↔
      Real.exp (-Λ) ≤ P.real (disjointBallCover S centers ε₀ m) := by
  simp [heavyCoverIndices]

/-- Complement mass bound for the union of heavy covering cells:
`P.real (⋃ m ∈ heavyCoverIndices P S centers ε₀ Λ, disjointBallCover S centers ε₀ m)ᶜ ≤
M * exp (-Λ)`. -/
theorem measureReal_compl_biUnion_heavyCoverIndices_le {d M : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} {centers : Fin M → EuclideanSpace ℝ (Fin d)}
    {ε₀ : ℝ} (Λ : ℝ) (hP : P (closure S) = 1)
    (hS : S ⊆ ⋃ m : Fin M, Metric.closedBall (centers m) ε₀) :
    P.real (⋃ m ∈ heavyCoverIndices P S centers ε₀ Λ, disjointBallCover S centers ε₀ m)ᶜ ≤
      (M : ℝ) * Real.exp (-Λ) := by
  let B : Fin M → Set (EuclideanSpace ℝ (Fin d)) := disjointBallCover S centers ε₀
  let I : Finset (Fin M) := heavyCoverIndices P S centers ε₀ Λ
  have hB_meas : ∀ m : Fin M, MeasurableSet (B m) := measurableSet_disjointBallCover S centers ε₀
  have hB_disj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂) :=
    pairwise_disjoint_disjointBallCover S centers ε₀
  have hU_meas : MeasurableSet (⋃ m ∈ I, B m) :=
    Finset.measurableSet_biUnion I fun m _ ↦ hB_meas m
  have huniv : P.real (⋃ m ∈ (Finset.univ : Finset (Fin M)), B m) = 1 := by
    have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin M)), B m) = closure S := by
      simpa using iUnion_disjointBallCover_eq_closure hS
    rw [hunion, Measure.real, hP, ENNReal.toReal_one]
  have hsum_all : (∑ m : Fin M, P.real (B m)) = 1 := by
    rw [← measureReal_biUnion_finset (fun m _ n _ hmn ↦ hB_disj hmn) (fun m _ ↦ hB_meas m)]
    exact huniv
  have hsum_I : P.real (⋃ m ∈ I, B m) = ∑ m ∈ I, P.real (B m) :=
    measureReal_biUnion_finset (fun m _ n _ hmn ↦ hB_disj hmn) (fun m _ ↦ hB_meas m)
  have huniv_one : P.real Set.univ = 1 := by simp [Measure.real]
  rw [measureReal_compl hU_meas, huniv_one, hsum_I, ← hsum_all,
    ← Finset.sum_sdiff (Finset.subset_univ I)]
  have hdiff_sub : Finset.univ \ I ⊆ Finset.univ := Finset.sdiff_subset
  have hcard : ((Finset.univ \ I).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.card_le_card hdiff_sub).trans_eq (by simp)
  have hterm : ∀ m ∈ Finset.univ \ I, P.real (B m) ≤ Real.exp (-Λ) := by
    intro m hm
    have hm_not : m ∉ I := (Finset.mem_sdiff.mp hm).2
    rw [mem_heavyCoverIndices_iff, not_le] at hm_not
    exact hm_not.le
  calc (∑ m ∈ Finset.univ \ I, P.real (B m) + ∑ m ∈ I, P.real (B m)) - ∑ m ∈ I, P.real (B m)
      = ∑ m ∈ Finset.univ \ I, P.real (B m) := add_sub_cancel_right _ _
    _ ≤ ∑ _m ∈ Finset.univ \ I, Real.exp (-Λ) := Finset.sum_le_sum hterm
    _ = ((Finset.univ \ I).card : ℝ) * Real.exp (-Λ) := by simp
    _ ≤ (M : ℝ) * Real.exp (-Λ) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-- Gaussian typical set capturing norm concentration `‖w‖ ≤ 2√d + √(2Λ)` and pairwise
directional projections `abs ⟪centers m - centers n, w⟫_ℝ ≤ √(4Λ) * ‖centers m - centers n‖`. -/
def gaussianTypicalSet {d M : ℕ} (centers : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ‖w‖ ≤ 2 * √(d : ℝ) + √(2 * Λ) ∧
    ∀ m n : Fin M, abs ⟪centers m - centers n, w⟫_ℝ ≤ √(4 * Λ) * ‖centers m - centers n‖}

/-- Defining formula for `PaperLib.ProbabilityTheory.gaussianTypicalSet`. -/
theorem gaussianTypicalSet_def {d M : ℕ} (centers : Fin M → EuclideanSpace ℝ (Fin d)) (Λ : ℝ) :
    gaussianTypicalSet centers Λ =
      {w | ‖w‖ ≤ 2 * √(d : ℝ) + √(2 * Λ) ∧
        ∀ m n : Fin M,
          abs ⟪centers m - centers n, w⟫_ℝ ≤ √(4 * Λ) * ‖centers m - centers n‖} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.gaussianTypicalSet`. -/
theorem mem_gaussianTypicalSet_iff {d M : ℕ} (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ gaussianTypicalSet centers Λ ↔
      ‖w‖ ≤ 2 * √(d : ℝ) + √(2 * Λ) ∧
        ∀ m n : Fin M,
          abs ⟪centers m - centers n, w⟫_ℝ ≤ √(4 * Λ) * ‖centers m - centers n‖ := by rfl

/-- `PaperLib.ProbabilityTheory.gaussianTypicalSet` is closed. -/
theorem isClosed_gaussianTypicalSet {d M : ℕ} (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : ℝ) : IsClosed (gaussianTypicalSet centers Λ) := by
  have heq : gaussianTypicalSet centers Λ =
      {w | ‖w‖ ≤ 2 * √(d : ℝ) + √(2 * Λ)} ∩
        ⋂ p : Fin M × Fin M,
          {w | abs ⟪centers p.1 - centers p.2, w⟫_ℝ ≤ √(4 * Λ) * ‖centers p.1 - centers p.2‖} := by
    ext w
    simp [gaussianTypicalSet]
  rw [heq]
  refine (isClosed_le continuous_norm continuous_const).inter ?_
  refine isClosed_iInter fun p ↦ isClosed_le ?_ continuous_const
  exact continuous_abs.comp (continuous_const.inner continuous_id)

/-- `PaperLib.ProbabilityTheory.gaussianTypicalSet` is compact. -/
theorem isCompact_gaussianTypicalSet {d M : ℕ} (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : ℝ) : IsCompact (gaussianTypicalSet centers Λ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_gaussianTypicalSet centers Λ) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨2 * √(d : ℝ) + √(2 * Λ), fun w hw ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hw.1

/-- `PaperLib.ProbabilityTheory.gaussianTypicalSet` is Borel measurable. -/
theorem measurableSet_gaussianTypicalSet {d M : ℕ} (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (Λ : ℝ) : MeasurableSet (gaussianTypicalSet centers Λ) :=
  (isClosed_gaussianTypicalSet centers Λ).measurableSet

private lemma stdGaussian_norm_gt_le {d : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {w : EuclideanSpace ℝ (Fin d) | 2 * √(d : ℝ) + √(2 * Λ) < ‖w‖} ≤
      Real.exp (-Λ) := by
  have hpi : (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1).map
      (WithLp.equiv 2 (Fin d → ℝ)).symm = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  have hlm := measureReal_euclideanSpace_norm_sq_ge_laurent_massart d hΛ
  rw [hpi] at hlm
  refine (measureReal_mono ?_).trans hlm
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  have hrad_nn : 0 ≤ 2 * √(d : ℝ) + √(2 * Λ) := by positivity
  have hsq : (2 * √(d : ℝ) + √(2 * Λ)) ^ 2 ≤ ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg w]
  have hsqrt2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hsqrt_prod : √((d : ℝ) * Λ) = √(d : ℝ) * √Λ := Real.sqrt_mul (Nat.cast_nonneg d) Λ
  have hsqrt_2Λ : √(2 * Λ) = √2 * √Λ := Real.sqrt_mul zero_le_two Λ
  have hexp_sq : (2 * √(d : ℝ) + √(2 * Λ)) ^ 2 =
      4 * (d : ℝ) + 4 * √2 * (√(d : ℝ) * √Λ) + 2 * Λ := by
    calc (2 * √(d : ℝ) + √(2 * Λ)) ^ 2
        = 4 * √(d : ℝ) ^ 2 + 4 * √(d : ℝ) * √(2 * Λ) + √(2 * Λ) ^ 2 := by ring
      _ = 4 * (d : ℝ) + 4 * √(d : ℝ) * (√2 * √Λ) + 2 * Λ := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (by positivity), hsqrt_2Λ]
      _ = 4 * (d : ℝ) + 4 * √2 * (√(d : ℝ) * √Λ) + 2 * Λ := by ring
  have hcross : √(d : ℝ) * √Λ ≤ √2 * (√(d : ℝ) * √Λ) := by
    have hprod_nn : 0 ≤ √(d : ℝ) * √Λ := by positivity
    nlinarith
  have hprod_nn : 0 ≤ √(d : ℝ) * √Λ := by positivity
  linarith [hsqrt_prod, hexp_sq, hcross]

private lemma stdGaussian_abs_inner_gt_le {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {w : EuclideanSpace ℝ (Fin d) | √(4 * Λ) * ‖u‖ < abs ⟪u, w⟫_ℝ} ≤
      Real.exp (-2 * Λ) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  rcases eq_or_ne u 0 with rfl | hu
  · have hempty : {w : EuclideanSpace ℝ (Fin d) | √(4 * Λ) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ <
        abs ⟪(0 : EuclideanSpace ℝ (Fin d)), w⟫_ℝ} = ∅ := by
      ext w; simp
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · rcases eq_or_lt_of_le hΛ with rfl | hΛ_pos
    · simp only [mul_zero, Real.exp_zero]
      exact measureReal_le_one
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm.le), inv_mul_cancel₀ hunorm.ne']
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ v
      have hmap : γ.map L = gaussianReal 0 1 := by
        rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
          variance_dual_stdGaussian]
        have hLnorm : ‖L‖ = 1 := by
          rw [innerSL_apply_norm, hv_norm]
        simp [hLnorm]
      let r : ℝ := √(4 * Λ)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hpre : {w : EuclideanSpace ℝ (Fin d) | r * ‖u‖ < abs ⟪u, w⟫_ℝ} =
          L ⁻¹' (Set.Ioi r ∪ Set.Iio (-r)) := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
          L, innerSL_apply_apply, v, real_inner_smul_left]
        rw [lt_neg, ← lt_abs, abs_mul, abs_of_pos (inv_pos.mpr hunorm), mul_comm ‖u‖⁻¹ _,
          ← div_eq_mul_inv, lt_div_iff₀ hunorm]
      have hset_meas : MeasurableSet (Set.Ioi r ∪ Set.Iio (-r)) :=
        measurableSet_Ioi.union measurableSet_Iio
      have hmap_real : γ.real (L ⁻¹' (Set.Ioi r ∪ Set.Iio (-r))) =
          (γ.map L).real (Set.Ioi r ∪ Set.Iio (-r)) := by
        simp only [Measure.real, Measure.map_apply L.continuous.measurable hset_meas]
      rw [hpre, hmap_real, hmap]
      have hneg_symm : (gaussianReal 0 1).real (Set.Iio (-r)) =
          (gaussianReal 0 1).real (Set.Ioi r) := by
        have hmap_neg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
          simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
        have hpre_neg : Neg.neg ⁻¹' Set.Ioi r = Set.Iio (-r) := by
          ext z; simp [lt_neg]
        conv_rhs => rw [← hmap_neg]
        simp only [Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hpre_neg]
      have hq : (gaussianReal 0 1).real (Set.Ioi r) = gaussianQ r :=
        (gaussianQ_eq_measureReal_Ioi r).symm
      have hchernoff := gaussianQ_le_half_mul_exp_neg_sq_div_two hr.le
      have hrsq : -r ^ 2 / 2 = -2 * Λ := by
        dsimp only [r]
        rw [Real.sq_sqrt (by positivity)]
        ring
      calc (gaussianReal 0 1).real (Set.Ioi r ∪ Set.Iio (-r))
          ≤ (gaussianReal 0 1).real (Set.Ioi r) + (gaussianReal 0 1).real (Set.Iio (-r)) :=
            measureReal_union_le _ _
        _ = 2 * gaussianQ r := by rw [hneg_symm, hq]; ring
        _ ≤ 2 * ((1 / 2) * Real.exp (-r ^ 2 / 2)) := by linarith
        _ = Real.exp (-2 * Λ) := by rw [hrsq]; ring

/-- Gaussian typical-set tail bound under `stdGaussian (EuclideanSpace ℝ (Fin d))`:
`(stdGaussian _).real (gaussianTypicalSet centers Λ)ᶜ ≤ Real.exp (-Λ) + M ^ 2 * Real.exp (-2 * Λ)`
for all `0 ≤ Λ`. -/
theorem measureReal_compl_gaussianTypicalSet_le {d M : ℕ}
    (centers : Fin M → EuclideanSpace ℝ (Fin d)) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (gaussianTypicalSet centers Λ)ᶜ ≤
      Real.exp (-Λ) + (M : ℝ) ^ 2 * Real.exp (-2 * Λ) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let A : Set (EuclideanSpace ℝ (Fin d)) := {w | 2 * √(d : ℝ) + √(2 * Λ) < ‖w‖}
  let B : Fin M × Fin M → Set (EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ {w | √(4 * Λ) * ‖centers p.1 - centers p.2‖ < abs ⟪centers p.1 - centers p.2, w⟫_ℝ}
  have hsub : (gaussianTypicalSet centers Λ)ᶜ ⊆
      A ∪ ⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), B p := by
    intro w hw
    rw [mem_compl_iff, mem_gaussianTypicalSet_iff, not_and_or] at hw
    rcases hw with hnorm | hproj
    · exact Or.inl (lt_of_not_ge hnorm)
    · push Not at hproj
      obtain ⟨m, n, hmn⟩ := hproj
      exact Or.inr (mem_iUnion₂.mpr ⟨(m, n), Finset.mem_univ _, hmn⟩)
  have hmono : γ.real (gaussianTypicalSet centers Λ)ᶜ ≤
      γ.real (A ∪ ⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), B p) :=
    measureReal_mono hsub
  have hunion : γ.real (A ∪ ⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), B p) ≤
      γ.real A + γ.real (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), B p) :=
    measureReal_union_le _ _
  have hbi : γ.real (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), B p) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)), γ.real (B p) :=
    measureReal_biUnion_finset_le _ _
  have hsum : (∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)), γ.real (B p)) ≤
      (M : ℝ) ^ 2 * Real.exp (-2 * Λ) := by
    calc (∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)), γ.real (B p))
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M × Fin M)), Real.exp (-2 * Λ) :=
          Finset.sum_le_sum fun p _ ↦ stdGaussian_abs_inner_gt_le (centers p.1 - centers p.2) hΛ
      _ = ((Finset.univ : Finset (Fin M × Fin M)).card : ℝ) * Real.exp (-2 * Λ) := by simp
      _ = (M : ℝ) ^ 2 * Real.exp (-2 * Λ) := by
          simp [sq]
  linarith [stdGaussian_norm_gt_le (d := d) hΛ]

/-- Linear-interpolation typical set
`{x | ∃ v ∈ ⋃ m ∈ heavyCoverIndices P S centers ε₀ Λ, disjointBallCover S centers ε₀ m,
∃ w ∈ gaussianTypicalSet centers Λ, x = t • v + (1 - t) • w}`. -/
def rfTypicalSet {d M : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (ε₀ Λ t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ v ∈ ⋃ m ∈ heavyCoverIndices P S centers ε₀ Λ, disjointBallCover S centers ε₀ m,
    ∃ w ∈ gaussianTypicalSet centers Λ, x = t • v + (1 - t) • w}

/-- Defining formula for `PaperLib.ProbabilityTheory.rfTypicalSet`. -/
theorem rfTypicalSet_def {d M : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (ε₀ Λ t : ℝ) :
    rfTypicalSet P S centers ε₀ Λ t =
      {x | ∃ v ∈ ⋃ m ∈ heavyCoverIndices P S centers ε₀ Λ, disjointBallCover S centers ε₀ m,
        ∃ w ∈ gaussianTypicalSet centers Λ, x = t • v + (1 - t) • w} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.rfTypicalSet`. -/
theorem mem_rfTypicalSet_iff {d M : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (ε₀ Λ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ rfTypicalSet P S centers ε₀ Λ t ↔
      ∃ v ∈ ⋃ m ∈ heavyCoverIndices P S centers ε₀ Λ, disjointBallCover S centers ε₀ m,
        ∃ w ∈ gaussianTypicalSet centers Λ, x = t • v + (1 - t) • w := by rfl

/-- `PaperLib.ProbabilityTheory.rfTypicalSet` is Borel measurable for every `P`, `S`, `centers`,
`ε₀`, `Λ`, and `t`. -/
theorem measurableSet_rfTypicalSet {d M : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) (centers : Fin M → EuclideanSpace ℝ (Fin d))
    (ε₀ Λ t : ℝ) : MeasurableSet (rfTypicalSet P S centers ε₀ Λ t) := by
  let B : Fin M → Set (EuclideanSpace ℝ (Fin d)) := disjointBallCover S centers ε₀
  let I : Finset (Fin M) := heavyCoverIndices P S centers ε₀ Λ
  let G : Set (EuclideanSpace ℝ (Fin d)) := gaussianTypicalSet centers Λ
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ t • p.1 + (1 - t) • p.2
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hG_comp : IsCompact G := isCompact_gaussianTypicalSet centers Λ
  have hB_sigma : ∀ m : Fin M, ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n)) ∧ B m = ⋃ n, K n := by
    intro m
    let Km : Set (EuclideanSpace ℝ (Fin d)) := closure S ∩ Metric.closedBall (centers m) ε₀
    have hKm : IsCompact Km :=
      (isCompact_closedBall (centers m) ε₀).inter_left isClosed_closure
    let Fn : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      {x | ∀ j : {j : Fin M // j < m}, ε₀ + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ dist x (centers j.1)}
    have hFn_closed : ∀ n, IsClosed (Fn n) := fun n ↦ by
      have heq : Fn n = ⋂ j : {j : Fin M // j < m},
          {x | ε₀ + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ dist x (centers j.1)} := by
        ext x; simp [Fn]
      rw [heq]
      exact isClosed_iInter fun j ↦
        isClosed_le continuous_const (continuous_id.dist continuous_const)
    refine ⟨fun n ↦ Km ∩ Fn n, fun n ↦ hKm.inter_right (hFn_closed n), ?_⟩
    ext x
    simp only [B, disjointBallCover_def, Set.mem_sdiff, mem_iUnion, not_exists, Km, Fn,
      mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxKm, hxout⟩
      have hpos : ∀ j : {j : Fin M // j < m}, 0 < dist x (centers j.1) - ε₀ := fun j ↦ by
        have hnot : ¬ dist x (centers j.1) ≤ ε₀ := by simpa [Metric.mem_closedBall] using hxout j
        linarith [not_le.mp hnot]
      have hex_n : ∀ j : {j : Fin M // j < m},
          ∃ n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ ≤ dist x (centers j.1) - ε₀ := fun j ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt (dist x (centers j.1) - ε₀)⁻¹
        refine ⟨n, ?_⟩
        have hsucc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have h1 : (dist x (centers j.1) - ε₀)⁻¹ < ((n + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact (inv_le_comm₀ (hpos j) hsucc_pos).mp h1.le
      choose ns hns using hex_n
      let N : ℕ := Finset.univ.sup ns
      refine ⟨N, hxKm, fun j ↦ ?_⟩
      have hjN : ns j ≤ N := Finset.le_sup (Finset.mem_univ j)
      have hinv : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ ((ns j + 1 : ℕ) : ℝ)⁻¹ := by
        refine inv_anti₀ (by exact_mod_cast Nat.succ_pos (ns j)) ?_
        exact_mod_cast Nat.succ_le_succ hjN
      linarith [hns j]
    · rintro ⟨n, hxKm, hxn⟩
      refine ⟨hxKm, fun j hj ↦ ?_⟩
      have hle : dist x (centers j.1) ≤ ε₀ := Metric.mem_closedBall.mp hj
      have hinv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ :=
        inv_pos.mpr (by exact_mod_cast Nat.succ_pos n)
      linarith [hxn j]
  have htyp_eq : rfTypicalSet P S centers ε₀ Λ t = ⋃ m ∈ I, f '' (B m ×ˢ G) := by
    ext x
    simp only [rfTypicalSet_def, Set.mem_ofPred_eq, mem_iUnion, exists_prop, Set.mem_image,
      mem_prod]
    constructor
    · rintro ⟨v, ⟨m, hmI, hvBm⟩, w, hwG, rfl⟩
      exact ⟨m, hmI, (v, w), ⟨hvBm, hwG⟩, rfl⟩
    · rintro ⟨m, hmI, ⟨v, w⟩, ⟨hvBm, hwG⟩, rfl⟩
      exact ⟨v, ⟨m, hmI, hvBm⟩, w, hwG, rfl⟩
  rw [htyp_eq]
  refine Finset.measurableSet_biUnion I fun m _ ↦ ?_
  obtain ⟨K, hK_comp, hBm_eq⟩ := hB_sigma m
  have himg_eq : f '' (B m ×ˢ G) = ⋃ n : ℕ, f '' (K n ×ˢ G) := by
    rw [hBm_eq, iUnion_prod_const, image_iUnion]
  rw [himg_eq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (((hK_comp n).prod hG_comp).image hf_cont).isClosed.measurableSet

/-- Concentration tail bound for the linear-interpolation typical set `rfTypicalSet` under
`(P.prod (stdGaussian _)).map (fun p ↦ t • p.1 + (1 - t) • p.2)`. -/
theorem measureReal_compl_rfTypicalSet_le {d M : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} {centers : Fin M → EuclideanSpace ℝ (Fin d)}
    {ε₀ : ℝ} (Λ t : ℝ) (hΛ : 0 ≤ Λ) (hP : P (closure S) = 1)
    (hS : S ⊆ ⋃ m : Fin M, Metric.closedBall (centers m) ε₀) :
    ((P.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          t • p.1 + (1 - t) • p.2)).real
        (rfTypicalSet P S centers ε₀ Λ t)ᶜ ≤
      (M : ℝ) * Real.exp (-Λ) + Real.exp (-Λ) + (M : ℝ) ^ 2 * Real.exp (-2 * Λ) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ t • p.1 + (1 - t) • p.2
  have hf_meas : Measurable f := (by unfold f; fun_prop : Continuous f).measurable
  have htyp_meas : MeasurableSet (rfTypicalSet P S centers ε₀ Λ t) :=
    measurableSet_rfTypicalSet P S centers ε₀ Λ t
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ m ∈ heavyCoverIndices P S centers ε₀ Λ, disjointBallCover S centers ε₀ m
  let G : Set (EuclideanSpace ℝ (Fin d)) := gaussianTypicalSet centers Λ
  have hmap_real : ((P.prod γ).map f).real (rfTypicalSet P S centers ε₀ Λ t)ᶜ =
      (P.prod γ).real (f ⁻¹' (rfTypicalSet P S centers ε₀ Λ t)ᶜ) := by
    simp only [Measure.real, Measure.map_apply hf_meas htyp_meas.compl]
  rw [hmap_real]
  have hpre_sub : f ⁻¹' (rfTypicalSet P S centers ε₀ Λ t)ᶜ ⊆
      (Uᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Gᶜ) := by
    intro ⟨v, w⟩ hp
    rw [Set.mem_preimage, mem_compl_iff] at hp
    by_cases hv : v ∈ U
    · by_cases hw : w ∈ G
      · exact absurd ⟨v, hv, w, hw, rfl⟩ hp
      · exact Or.inr ⟨Set.mem_univ v, hw⟩
    · exact Or.inl ⟨hv, Set.mem_univ w⟩
  have h1 : (P.prod γ).real (Uᶜ ×ˢ Set.univ) = P.real Uᶜ := by
    simp [Measure.real, Measure.prod_prod]
  have h2 : (P.prod γ).real (Set.univ ×ˢ Gᶜ) = γ.real Gᶜ := by
    simp [Measure.real, Measure.prod_prod]
  have hP_tail := measureReal_compl_biUnion_heavyCoverIndices_le P Λ hP hS
  have hG_tail := measureReal_compl_gaussianTypicalSet_le centers hΛ
  calc (P.prod γ).real (f ⁻¹' (rfTypicalSet P S centers ε₀ Λ t)ᶜ)
      ≤ (P.prod γ).real ((Uᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Gᶜ)) := measureReal_mono hpre_sub
    _ ≤ (P.prod γ).real (Uᶜ ×ˢ Set.univ) + (P.prod γ).real (Set.univ ×ˢ Gᶜ) :=
        measureReal_union_le _ _
    _ = P.real Uᶜ + γ.real Gᶜ := by rw [h1, h2]
    _ ≤ (M : ℝ) * Real.exp (-Λ) + (Real.exp (-Λ) + (M : ℝ) ^ 2 * Real.exp (-2 * Λ)) :=
        add_le_add hP_tail hG_tail
    _ = (M : ℝ) * Real.exp (-Λ) + Real.exp (-Λ) + (M : ℝ) ^ 2 * Real.exp (-2 * Λ) := by ring

/-- Extract a finite family of internal centers `centers : Fin M → EuclideanSpace ℝ (Fin d)`
covering `S` by closed `ε₀`-balls whenever `S.Nonempty` and `Metric.coveringNumber ⟨ε₀, hε₀⟩ S ≤ M`.
-/
theorem exists_centers_of_coveringNumber_le {d M : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hcov : Metric.coveringNumber ⟨ε₀, hε₀⟩ S ≤ (M : ℕ∞)) :
    1 ≤ M ∧
      ∃ centers : Fin M → EuclideanSpace ℝ (Fin d),
        (∀ m : Fin M, centers m ∈ S) ∧ S ⊆ ⋃ m : Fin M, Metric.closedBall (centers m) ε₀ := by
  let ε : ℝ≥0 := ⟨ε₀, hε₀⟩
  have hne_top : Metric.coveringNumber ε S ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hcov (ENat.natCast_lt_top M))
  have hpos_cov : (0 : ℕ∞) < Metric.coveringNumber ε S := Metric.coveringNumber_pos_iff.mpr hS
  have hM_pos : 1 ≤ M := by
    have h1 : (0 : ℕ∞) < (M : ℕ∞) := lt_of_lt_of_le hpos_cov hcov
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp h1)
  let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.minimalCover ε S
  have hC_sub : C ⊆ S := Metric.minimalCover_subset
  have hC_fin : C.Finite := Metric.finite_minimalCover
  have hC_cov : Metric.IsCover ε S C := Metric.isCover_minimalCover hne_top
  have hC_encard : C.encard = Metric.coveringNumber ε S := Metric.encard_minimalCover hne_top
  have hC_ne : C.Nonempty := hC_cov.nonempty hS
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hC_fin.toFinset
  have hF_card : F.card ≤ M := by
    have henc : (F.card : ℕ∞) = C.encard := by
      rw [← hC_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    have hle : (F.card : ℕ∞) ≤ (M : ℕ∞) := by rw [henc, hC_encard]; exact hcov
    exact Nat.cast_le.mp hle
  obtain ⟨c₀, hc₀⟩ := hC_ne
  let e : Fin F.card ≃ {x // x ∈ F} := F.equivFin.symm
  let centers : Fin M → EuclideanSpace ℝ (Fin d) := fun m ↦
    if hm : (m : ℕ) < F.card then (e ⟨m, hm⟩).1 else c₀
  refine ⟨hM_pos, centers, fun m ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [centers]
    split_ifs with hm
    · exact hC_sub (hC_fin.mem_toFinset.mp (e ⟨m, hm⟩).2)
    · exact hC_sub hc₀
  · obtain ⟨c, hcC, hdist⟩ := hC_cov hx
    have hcF : c ∈ F := hC_fin.mem_toFinset.mpr hcC
    let idx : Fin F.card := F.equivFin ⟨c, hcF⟩
    have hidx_lt : (idx : ℕ) < M := lt_of_lt_of_le idx.2 hF_card
    let m : Fin M := ⟨idx, hidx_lt⟩
    have hm_eq : centers m = c := by
      dsimp only [centers, m]
      split_ifs with hlt
      · have hidx_eq : (⟨(idx : ℕ), hlt⟩ : Fin F.card) = idx := Fin.ext rfl
        rw [hidx_eq]
        exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨c, hcF⟩)
      · exact absurd idx.2 hlt
    refine mem_iUnion.mpr ⟨m, ?_⟩
    rw [hm_eq, Metric.mem_closedBall, ← coe_nndist]
    exact NNReal.coe_le_coe.mpr (edist_le_coe.mp hdist)

end TypicalSet

/-! ### Section 2: Posterior Covariance Trace Bound on `rfTypicalSet` -/

section PosteriorCovariance

private lemma expQuadLinearWeight_tilt_eq_sub_norm_sq {d : ℕ} {t : ℝ} (ht₁ : t < 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    expQuadLinearWeight ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) y =
      ‖x‖ ^ 2 / (2 * (1 - t) ^ 2) - ‖x - t • y‖ ^ 2 / (2 * (1 - t) ^ 2) := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht₁.ne'
  rw [expQuadLinearWeight_def, real_inner_smul_left, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  field_simp [h1t]
  ring

private lemma trace_covMatrix_le_integral_norm_sq_sub {d : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    (hQ : MemLp id 2 Q) (c : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (TauCeti.covMatrix Q) ≤ ∫ y, ‖y - c‖ ^ 2 ∂Q := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix Q hQ c
  linarith [sq_nonneg ‖∫ y, y ∂Q - c‖]

private lemma sum_sq_mul_prob_le {M : ℕ} (hM : 1 ≤ M) {t Λ B_err : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B_err)
    (r q : Fin M → ℝ) (hq_nn : ∀ m, 0 ≤ q m) (hq_sum : (∑ m, q m) = 1)
    (hq_le : ∀ m, q m ≤ Real.exp (B_err + Λ - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2)) :
    (∑ m, r m ^ 2 * q m) ≤
      16 * ((1 - t) ^ 2 / t ^ 2) * (B_err + Λ + Real.log M + 2) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let c_scale : ℝ := 8 * (1 - t) ^ 2 / t ^ 2
  have hc_scale_pos : 0 < c_scale := by positivity
  let θ : ℝ := c_scale * (B_err + Λ + Real.log M + 1)
  have hθ_nn : 0 ≤ θ := by positivity
  let S_small : Finset (Fin M) := Finset.univ.filter fun m ↦ r m ^ 2 ≤ θ
  let S_large : Finset (Fin M) := Finset.univ.filter fun m ↦ θ < r m ^ 2
  have hpart_sum : (∑ m : Fin M, r m ^ 2 * q m) =
      (∑ m ∈ S_small, r m ^ 2 * q m) + (∑ m ∈ S_large, r m ^ 2 * q m) := by
    simpa [S_small, S_large] using
      (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun m : Fin M ↦ r m ^ 2 ≤ θ) (f := fun m : Fin M ↦ r m ^ 2 * q m)).symm
  have hsmall_le : (∑ m ∈ S_small, r m ^ 2 * q m) ≤ θ := by
    calc (∑ m ∈ S_small, r m ^ 2 * q m)
        ≤ ∑ m ∈ S_small, θ * q m :=
          Finset.sum_le_sum fun m hm ↦
            mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hm).2 (hq_nn m)
      _ = θ * ∑ m ∈ S_small, q m := (Finset.mul_sum _ _ _).symm
      _ ≤ θ * ∑ m : Fin M, q m :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ hq_nn m)
            hθ_nn
      _ = θ := by rw [hq_sum, mul_one]
  have hlarge_le : (∑ m ∈ S_large, r m ^ 2 * q m) ≤ c_scale * (B_err + Λ + Real.log M + 2) := by
    have hterm : ∀ m ∈ S_large, r m ^ 2 * q m ≤
        c_scale * (M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2) := by
      intro m hm
      have hgt : θ < r m ^ 2 := (Finset.mem_filter.mp hm).2
      let z : ℝ := (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2 - (B_err + Λ)
      have hz_gt : Real.log M + 1 < z := by
        have hmul := mul_lt_mul_of_pos_left hgt (by positivity : 0 < t ^ 2 / (8 * (1 - t) ^ 2))
        have hcancel : (t ^ 2 / (8 * (1 - t) ^ 2)) * θ = B_err + Λ + Real.log M + 1 := by
          dsimp only [θ, c_scale]; field_simp [ht₀.ne', h1t.ne']
        dsimp only [z]
        exact (sub_lt_sub_right (hcancel ▸ hmul) (B_err + Λ)).trans_eq' (by ring)
      let u : ℝ := z - (Real.log M + 1)
      have hu_pos : 0 < u := sub_pos.mpr hz_gt
      have hrm_eq : r m ^ 2 = c_scale * (z + B_err + Λ) := by
        dsimp only [z, c_scale]; field_simp [ht₀.ne', h1t.ne']; ring
      have hexp_eq : Real.exp (B_err + Λ - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2) =
          (M : ℝ)⁻¹ * Real.exp (-1) * Real.exp (-u) := by
        have harg : B_err + Λ - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2 =
            -Real.log M + (-1) + (-u) := by
          dsimp only [u, z]; ring
        rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hM_pos_real]
      have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hexpu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)
      have hu_exp : u * Real.exp (-u) ≤ 1 := by
        have h1 : u ≤ Real.exp u :=
          (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
        calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hz_split : z + B_err + Λ = (B_err + Λ + Real.log M + 1) + u := by
        dsimp only [u]; ring
      have hprod_bound : (z + B_err + Λ) * ((M : ℝ)⁻¹ * Real.exp (-1) * Real.exp (-u)) ≤
          (M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2) := by
        have hbase_nn : 0 ≤ B_err + Λ + Real.log M + 1 := by positivity
        calc (z + B_err + Λ) * ((M : ℝ)⁻¹ * Real.exp (-1) * Real.exp (-u))
            = (M : ℝ)⁻¹ * Real.exp (-1) * ((B_err + Λ + Real.log M + 1) * Real.exp (-u) +
                u * Real.exp (-u)) := by rw [hz_split]; ring
          _ ≤ (M : ℝ)⁻¹ * 1 * ((B_err + Λ + Real.log M + 1) * 1 + 1) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by positivity))
                (add_le_add (mul_le_mul_of_nonneg_left hexpu hbase_nn) hu_exp)
                (by positivity) (by positivity)
          _ = (M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2) := by ring
      calc r m ^ 2 * q m
          ≤ r m ^ 2 * Real.exp (B_err + Λ - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2) :=
            mul_le_mul_of_nonneg_left (hq_le m) (sq_nonneg _)
        _ = c_scale * ((z + B_err + Λ) * ((M : ℝ)⁻¹ * Real.exp (-1) * Real.exp (-u))) := by
            rw [hexp_eq, hrm_eq]; ring
        _ ≤ c_scale * ((M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2)) :=
            mul_le_mul_of_nonneg_left hprod_bound hc_scale_pos.le
        _ = c_scale * (M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2) := by ring
    have hcard_le : (S_large.card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.subset_univ S_large)).trans_eq (by simp)
    calc (∑ m ∈ S_large, r m ^ 2 * q m)
        ≤ ∑ _m ∈ S_large, c_scale * (M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2) :=
          Finset.sum_le_sum hterm
      _ = (S_large.card : ℝ) * (c_scale * (M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2)) := by simp
      _ ≤ (M : ℝ) * (c_scale * (M : ℝ)⁻¹ * (B_err + Λ + Real.log M + 2)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((M : ℝ) * (M : ℝ)⁻¹) * (c_scale * (B_err + Λ + Real.log M + 2)) := by ring
      _ = c_scale * (B_err + Λ + Real.log M + 2) := by
          rw [mul_inv_cancel₀ hM_pos_real.ne', one_mul]
  have hθ_le : θ ≤ c_scale * (B_err + Λ + Real.log M + 2) :=
    mul_le_mul_of_nonneg_left (add_le_add_right one_le_two (B_err + Λ + Real.log M)) hc_scale_pos.le
  calc (∑ m : Fin M, r m ^ 2 * q m)
      = (∑ m ∈ S_small, r m ^ 2 * q m) + (∑ m ∈ S_large, r m ^ 2 * q m) := hpart_sum
    _ ≤ θ + c_scale * (B_err + Λ + Real.log M + 2) := add_le_add hsmall_le hlarge_le
    _ ≤ c_scale * (B_err + Λ + Real.log M + 2) + c_scale * (B_err + Λ + Real.log M + 2) :=
        add_le_add_left hθ_le (c_scale * (B_err + Λ + Real.log M + 2))
    _ = 16 * ((1 - t) ^ 2 / t ^ 2) * (B_err + Λ + Real.log M + 2) := by
        dsimp only [c_scale]; ring

private lemma expQuadLinearWeight_tilt_ge_of_mem_ball {d : ℕ} {t ε₀ : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (v₀ c₀ w y : EuclideanSpace ℝ (Fin d))
    (hv₀_dist : ‖v₀ - c₀‖ ≤ ε₀) (hy_dist : ‖y - c₀‖ ≤ ε₀) :
    let x := t • v₀ + (1 - t) • w
    let A_err := (t / (1 - t)) * (2 * ε₀ * ‖w‖) + (t ^ 2 / (2 * (1 - t) ^ 2)) * (4 * ε₀ ^ 2)
    (‖x‖ ^ 2 / (2 * (1 - t) ^ 2) - (1 / 2) * ‖w‖ ^ 2 - A_err) ≤
      expQuadLinearWeight ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) y := by
  intro x A_err
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hv₀y : ‖v₀ - y‖ ≤ 2 * ε₀ := by
    calc ‖v₀ - y‖ = ‖(v₀ - c₀) - (y - c₀)‖ := by congr 1; abel
      _ ≤ ‖v₀ - c₀‖ + ‖y - c₀‖ := norm_sub_le _ _
      _ ≤ 2 * ε₀ := by linarith
  have hxy_eq : x - t • y = (1 - t) • w + t • (v₀ - y) := by dsimp only [x]; module
  have hnorm_exp : ‖x - t • y‖ ^ 2 =
      (1 - t) ^ 2 * ‖w‖ ^ 2 + 2 * t * (1 - t) * ⟪w, v₀ - y⟫_ℝ + t ^ 2 * ‖v₀ - y‖ ^ 2 := by
    rw [hxy_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1t.le,
      Real.norm_of_nonneg ht₀.le, real_inner_smul_left, real_inner_smul_right]
    ring
  have hinner_le : ⟪w, v₀ - y⟫_ℝ ≤ 2 * ε₀ * ‖w‖ := by
    calc ⟪w, v₀ - y⟫_ℝ ≤ ‖w‖ * ‖v₀ - y‖ := real_inner_le_norm w (v₀ - y)
      _ ≤ ‖w‖ * (2 * ε₀) := mul_le_mul_of_nonneg_left hv₀y (norm_nonneg w)
      _ = 2 * ε₀ * ‖w‖ := by ring
  have hsq_le : ‖v₀ - y‖ ^ 2 ≤ 4 * ε₀ ^ 2 := by nlinarith [norm_nonneg (v₀ - y)]
  have hpos_coef : 0 ≤ 2 * t * (1 - t) := by positivity
  have hnorm_ub : ‖x - t • y‖ ^ 2 ≤
      (1 - t) ^ 2 * ‖w‖ ^ 2 + 2 * t * (1 - t) * (2 * ε₀ * ‖w‖) + t ^ 2 * (4 * ε₀ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hinner_le hpos_coef,
      mul_le_mul_of_nonneg_left hsq_le (sq_nonneg t)]
  rw [expQuadLinearWeight_tilt_eq_sub_norm_sq ht₁ x y]
  have hdiv : ‖x - t • y‖ ^ 2 / (2 * (1 - t) ^ 2) ≤ (1 / 2) * ‖w‖ ^ 2 + A_err := by
    dsimp only [A_err]
    rw [div_le_iff₀ (by positivity)]
    have hring : ((1 / 2) * ‖w‖ ^ 2 + ((t / (1 - t)) * (2 * ε₀ * ‖w‖) +
        (t ^ 2 / (2 * (1 - t) ^ 2)) * (4 * ε₀ ^ 2))) * (2 * (1 - t) ^ 2) =
        (1 - t) ^ 2 * ‖w‖ ^ 2 + 2 * t * (1 - t) * (2 * ε₀ * ‖w‖) + t ^ 2 * (4 * ε₀ ^ 2) := by
      field_simp [h1t.ne']; ring
    linarith
  linarith

private lemma expQuadLinearWeight_tilt_le_of_mem_ball {d : ℕ} {t ε₀ Λ : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hΛ : 0 ≤ Λ) (v₀ c₀ c_m w y : EuclideanSpace ℝ (Fin d))
    (hv₀_dist : ‖v₀ - c₀‖ ≤ ε₀) (hy_dist : ‖y - c_m‖ ≤ ε₀)
    (hw_proj : abs ⟪c_m - c₀, w⟫_ℝ ≤ √(4 * Λ) * ‖c_m - c₀‖) :
    let x := t • v₀ + (1 - t) • w
    let A_err := (t / (1 - t)) * (2 * ε₀ * ‖w‖) + (t ^ 2 / (2 * (1 - t) ^ 2)) * (4 * ε₀ ^ 2)
    let D₀ := ‖x‖ ^ 2 / (2 * (1 - t) ^ 2) - (1 / 2) * ‖w‖ ^ 2 - A_err
    let B_err := 8 * Λ + 2 * A_err
    expQuadLinearWeight ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2) y ≤
      D₀ + B_err - (t ^ 2 / (8 * (1 - t) ^ 2)) * ‖c_m - c₀‖ ^ 2 := by
  intro x A_err D₀ B_err
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  let r_m : ℝ := ‖c_m - c₀‖
  let δ : EuclideanSpace ℝ (Fin d) := (v₀ - c₀) + (c_m - y)
  have hδ_norm : ‖δ‖ ≤ 2 * ε₀ := by
    calc ‖δ‖ ≤ ‖v₀ - c₀‖ + ‖c_m - y‖ := norm_add_le _ _
      _ ≤ ε₀ + ε₀ := add_le_add hv₀_dist (by rw [norm_sub_rev]; exact hy_dist)
      _ = 2 * ε₀ := by ring
  have hv₀y_eq : v₀ - y = (c₀ - c_m) + δ := by dsimp only [δ]; abel
  have hxy_eq : x - t • y = (1 - t) • w + t • (v₀ - y) := by dsimp only [x]; module
  have hnorm_exp : ‖x - t • y‖ ^ 2 =
      (1 - t) ^ 2 * ‖w‖ ^ 2 + 2 * t * (1 - t) * ⟪w, v₀ - y⟫_ℝ + t ^ 2 * ‖v₀ - y‖ ^ 2 := by
    rw [hxy_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1t.le,
      Real.norm_of_nonneg ht₀.le, real_inner_smul_left, real_inner_smul_right]
    ring
  have hinner_lb : -(√(4 * Λ) * r_m + 2 * ε₀ * ‖w‖) ≤ ⟪w, v₀ - y⟫_ℝ := by
    have hid : ⟪w, v₀ - y⟫_ℝ = -⟪c_m - c₀, w⟫_ℝ + ⟪w, δ⟫_ℝ := by
      rw [hv₀y_eq, inner_add_right, real_inner_comm (c₀ - c_m) w,
        show c₀ - c_m = -(c_m - c₀) by abel, inner_neg_left]
    have h1 : -abs ⟪c_m - c₀, w⟫_ℝ ≤ -⟪c_m - c₀, w⟫_ℝ := neg_le_neg (le_abs_self _)
    have h2 : -‖w‖ * ‖δ‖ ≤ ⟪w, δ⟫_ℝ := by
      have hcs := abs_real_inner_le_norm w δ
      linarith [neg_abs_le ⟪w, δ⟫_ℝ]
    have h3 : -(2 * ε₀ * ‖w‖) ≤ -‖w‖ * ‖δ‖ := by nlinarith [norm_nonneg w]
    linarith [neg_le_neg hw_proj]
  have hrm_tri : r_m ≤ ‖v₀ - y‖ + 2 * ε₀ := by
    calc r_m = ‖c₀ - c_m‖ := norm_sub_rev _ _
      _ = ‖(v₀ - y) - δ‖ := by rw [hv₀y_eq]; congr 1; abel
      _ ≤ ‖v₀ - y‖ + ‖δ‖ := norm_sub_le _ _
      _ ≤ ‖v₀ - y‖ + 2 * ε₀ := by linarith
  have hrm_sq : (1 / 2) * r_m ^ 2 - 4 * ε₀ ^ 2 ≤ ‖v₀ - y‖ ^ 2 := by
    have h1 : r_m ^ 2 ≤ (‖v₀ - y‖ + 2 * ε₀) ^ 2 := by
      nlinarith [norm_nonneg (c_m - c₀), norm_nonneg (v₀ - y)]
    nlinarith [sq_nonneg (‖v₀ - y‖ - 2 * ε₀)]
  have hpos_coef : 0 ≤ 2 * t * (1 - t) := by positivity
  have hnorm_lb : (1 - t) ^ 2 * ‖w‖ ^ 2 - 2 * t * (1 - t) * (√(4 * Λ) * r_m + 2 * ε₀ * ‖w‖) +
      t ^ 2 * ((1 / 2) * r_m ^ 2 - 4 * ε₀ ^ 2) ≤ ‖x - t • y‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hinner_lb hpos_coef,
      mul_le_mul_of_nonneg_left hrm_sq (sq_nonneg t)]
  let u : ℝ := (t / (1 - t)) * r_m
  have hcomp_sq : -(1 / 4) * u ^ 2 + √(4 * Λ) * u ≤ -(1 / 8) * u ^ 2 + 8 * Λ := by
    have hsq_nn : 0 ≤ (u - 4 * √(4 * Λ)) ^ 2 / 8 := by positivity
    have hrt : √(4 * Λ) ^ 2 = 4 * Λ := Real.sq_sqrt (by positivity)
    linarith [show -(1 / 8) * u ^ 2 + 8 * Λ - (-(1 / 4) * u ^ 2 + √(4 * Λ) * u) =
      (u - 4 * √(4 * Λ)) ^ 2 / 8 + 2 * (4 * Λ - √(4 * Λ) ^ 2) by ring]
  rw [expQuadLinearWeight_tilt_eq_sub_norm_sq ht₁ x y]
  have hdiv : (1 / 2) * ‖w‖ ^ 2 + (1 / 4) * u ^ 2 - √(4 * Λ) * u - A_err ≤
      ‖x - t • y‖ ^ 2 / (2 * (1 - t) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hring : ((1 / 2) * ‖w‖ ^ 2 + (1 / 4) * u ^ 2 - √(4 * Λ) * u - A_err) * (2 * (1 - t) ^ 2) =
        (1 - t) ^ 2 * ‖w‖ ^ 2 - 2 * t * (1 - t) * (√(4 * Λ) * r_m + 2 * ε₀ * ‖w‖) +
          t ^ 2 * ((1 / 2) * r_m ^ 2 - 4 * ε₀ ^ 2) := by
      dsimp only [u, A_err]; field_simp [h1t.ne']; ring
    linarith
  have hu_eq : (1 / 8) * u ^ 2 = (t ^ 2 / (8 * (1 - t) ^ 2)) * r_m ^ 2 := by
    dsimp only [u]; field_simp [h1t.ne']
  dsimp only [D₀, B_err]
  change ‖x‖ ^ 2 / (2 * (1 - t) ^ 2) - ‖x - t • y‖ ^ 2 / (2 * (1 - t) ^ 2) ≤
    ‖x‖ ^ 2 / (2 * (1 - t) ^ 2) - 1 / 2 * ‖w‖ ^ 2 - A_err + (8 * Λ + 2 * A_err) -
      t ^ 2 / (8 * (1 - t) ^ 2) * r_m ^ 2
  linarith

/-- Posterior covariance trace bound on `rfTypicalSet`: for `t ∈ (0, 1)`, `0 ≤ ε₀`, `0 ≤ Λ`,
`1 ≤ M`, `[IsProbabilityMeasure P]`, `P (closure S) = 1`,
`S ⊆ ⋃ m, Metric.closedBall (centers m) ε₀`, and `x ∈ rfTypicalSet P S centers ε₀ Λ t`, the tilt
`Q_x = expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2)` satisfies
`Matrix.trace (TauCeti.covMatrix Q_x) ≤
288 * ((1 - t) ^ 2 / t ^ 2) * (Λ + Real.log M + 2) + 130 * ε₀ ^ 2 +
128 * ((1 - t) / t) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ))`. -/
theorem trace_covMatrix_expQuadLinearTilt_le_of_mem_rfTypicalSet {d M : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} {centers : Fin M → EuclideanSpace ℝ (Fin d)}
    {ε₀ Λ t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hε₀ : 0 ≤ ε₀) (hΛ : 0 ≤ Λ) (hM : 1 ≤ M)
    (hP : P (closure S) = 1) (hS : S ⊆ ⋃ m : Fin M, Metric.closedBall (centers m) ε₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ rfTypicalSet P S centers ε₀ Λ t) :
    Matrix.trace (TauCeti.covMatrix
        (expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))) ≤
      288 * ((1 - t) ^ 2 / t ^ 2) * (Λ + Real.log M + 2) + 130 * ε₀ ^ 2 +
        128 * ((1 - t) / t) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  let s : ℝ := t ^ 2 / (1 - t) ^ 2
  have hs : 0 < s := by positivity
  let v_tilt : E := (t / (1 - t) ^ 2) • x
  let Q : Measure E := expQuadLinearTilt P v_tilt s
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_expQuadLinearTilt P v_tilt hs
  have hQ_memLp : MemLp id 2 Q := by
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
    simpa using integrable_norm_pow_expQuadLinearTilt P v_tilt hs 2
  let B : Fin M → Set E := disjointBallCover S centers ε₀
  have hB_meas : ∀ m : Fin M, MeasurableSet (B m) := measurableSet_disjointBallCover S centers ε₀
  have hB_disj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂) :=
    pairwise_disjoint_disjointBallCover S centers ε₀
  rcases hx with ⟨v₀, hv₀, w, hw_mem, hx_eq⟩
  obtain ⟨m₀, hm₀_heavy, hv₀_mem⟩ := mem_iUnion₂.mp hv₀
  have hm₀_mass : Real.exp (-Λ) ≤ P.real (B m₀) :=
    (mem_heavyCoverIndices_iff P S centers ε₀ Λ m₀).mp hm₀_heavy
  have hv₀_dist : ‖v₀ - centers m₀‖ ≤ ε₀ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      disjointBallCover_subset_closedBall S centers ε₀ m₀ hv₀_mem
  have hw_norm : ‖w‖ ≤ 2 * √(d : ℝ) + √(2 * Λ) := hw_mem.1
  have hw_proj : ∀ m : Fin M,
      abs ⟪centers m - centers m₀, w⟫_ℝ ≤ √(4 * Λ) * ‖centers m - centers m₀‖ :=
    fun m ↦ hw_mem.2 m m₀
  have hQ_compl : Q (closure S)ᶜ = 0 := by
    have hP_compl : P (closure S)ᶜ = 0 :=
      (prob_compl_eq_zero_iff isClosed_closure.measurableSet).mpr hP
    rw [show Q = P.tilted (expQuadLinearWeight v_tilt s) from expQuadLinearTilt_def P v_tilt s,
      Measure.tilted, withDensity_apply _ isClosed_closure.measurableSet.compl]
    exact setLIntegral_measure_zero _ _ hP_compl
  have hQ_cl : Q (closure S) = 1 :=
    (prob_compl_eq_zero_iff isClosed_closure.measurableSet).mp hQ_compl
  have hint_sq : Integrable (fun y : E ↦ ‖y - centers m₀‖ ^ 2) Q := by
    have hsub : MemLp (fun y : E ↦ y - centers m₀) 2 Q := hQ_memLp.sub (memLp_const _)
    exact hsub.norm.integrable_sq
  have htr_le : Matrix.trace (TauCeti.covMatrix Q) ≤
      ∑ m : Fin M, ∫ y in B m, ‖y - centers m₀‖ ^ 2 ∂Q := by
    refine (trace_covMatrix_le_integral_norm_sq_sub Q hQ_memLp (centers m₀)).trans_eq ?_
    have hsplit := integral_add_compl (s := closure S)
      (isClosed_closure (s := S)).measurableSet hint_sq
    rw [setIntegral_measure_zero _ hQ_compl, add_zero] at hsplit
    rw [← hsplit, (iUnion_disjointBallCover_eq_closure hS).symm,
      integral_iUnion_fintype hB_meas hB_disj (fun m ↦ hint_sq.integrableOn)]
  have hQ_sum : (∑ m : Fin M, Q.real (B m)) = 1 := by
    rw [← measureReal_biUnion_finset (fun m _ n _ hmn ↦ hB_disj hmn) (fun m _ ↦ hB_meas m)]
    have hcl_eq : (⋃ m ∈ (Finset.univ : Finset (Fin M)), B m) = closure S := by
      simpa using iUnion_disjointBallCover_eq_closure hS
    rw [hcl_eq, Measure.real, hQ_cl, ENNReal.toReal_one]
  let r : Fin M → ℝ := fun m ↦ ‖centers m - centers m₀‖
  have hcell_int : ∀ m : Fin M,
      ∫ y in B m, ‖y - centers m₀‖ ^ 2 ∂Q ≤ (2 * ε₀ ^ 2 + 2 * r m ^ 2) * Q.real (B m) := by
    intro m
    let C : ℝ := 2 * ε₀ ^ 2 + 2 * r m ^ 2
    have hbound : ∀ y ∈ B m, ‖y - centers m₀‖ ^ 2 ≤ C := by
      intro y hy
      have hy_dist : ‖y - centers m‖ ≤ ε₀ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using
          disjointBallCover_subset_closedBall S centers ε₀ m hy
      have htri : ‖y - centers m₀‖ ≤ ε₀ + r m := by
        calc ‖y - centers m₀‖ = ‖(y - centers m) + (centers m - centers m₀)‖ := by
              congr 1; abel
          _ ≤ ‖y - centers m‖ + ‖centers m - centers m₀‖ := norm_add_le _ _
          _ ≤ ε₀ + r m := add_le_add hy_dist le_rfl
      have hsq : ‖y - centers m₀‖ ^ 2 ≤ (ε₀ + r m) ^ 2 := by
        nlinarith [norm_nonneg (y - centers m₀), norm_nonneg (centers m - centers m₀)]
      nlinarith [sq_nonneg (ε₀ - r m)]
    have hle := setIntegral_mono_on hint_sq.integrableOn
      (integrableOn_const (hs := measure_ne_top Q _)) (hB_meas m) hbound
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  have hsum_cells : Matrix.trace (TauCeti.covMatrix Q) ≤
      2 * ε₀ ^ 2 + 2 * ∑ m : Fin M, r m ^ 2 * Q.real (B m) := by
    calc Matrix.trace (TauCeti.covMatrix Q)
        ≤ ∑ m : Fin M, ∫ y in B m, ‖y - centers m₀‖ ^ 2 ∂Q := htr_le
      _ ≤ ∑ m : Fin M, (2 * ε₀ ^ 2 + 2 * r m ^ 2) * Q.real (B m) :=
          Finset.sum_le_sum fun m _ ↦ hcell_int m
      _ = 2 * ε₀ ^ 2 * (∑ m : Fin M, Q.real (B m)) + 2 * ∑ m : Fin M, r m ^ 2 * Q.real (B m) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ = 2 * ε₀ ^ 2 + 2 * ∑ m : Fin M, r m ^ 2 * Q.real (B m) := by rw [hQ_sum, mul_one]
  let A_err : ℝ := (t / (1 - t)) * (2 * ε₀ * ‖w‖) + (t ^ 2 / (2 * (1 - t) ^ 2)) * (4 * ε₀ ^ 2)
  let D₀ : ℝ := ‖x‖ ^ 2 / (2 * (1 - t) ^ 2) - (1 / 2) * ‖w‖ ^ 2 - A_err
  let B_err : ℝ := 8 * Λ + 2 * A_err
  have hB_err_nn : 0 ≤ B_err := by dsimp only [B_err, A_err]; positivity
  have hm₀_pot : ∀ y ∈ B m₀, D₀ ≤ expQuadLinearWeight v_tilt s y := by
    intro y hy
    have hy_dist : ‖y - centers m₀‖ ≤ ε₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        disjointBallCover_subset_closedBall S centers ε₀ m₀ hy
    simpa only [v_tilt, s, D₀, A_err, hx_eq] using
      expQuadLinearWeight_tilt_ge_of_mem_ball ht₀ ht₁ v₀ (centers m₀) w y hv₀_dist hy_dist
  have hm_pot : ∀ (m : Fin M), ∀ y ∈ B m,
      expQuadLinearWeight v_tilt s y ≤ D₀ + B_err - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2 := by
    intro m y hy
    have hy_dist : ‖y - centers m‖ ≤ ε₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        disjointBallCover_subset_closedBall S centers ε₀ m hy
    simpa only [v_tilt, s, D₀, B_err, A_err, r, hx_eq] using
      expQuadLinearWeight_tilt_le_of_mem_ball ht₀ ht₁ hΛ v₀ (centers m₀) (centers m) w y
        hv₀_dist hy_dist (hw_proj m)
  have hw_int : Integrable (fun y : E ↦ Real.exp (expQuadLinearWeight v_tilt s y)) P :=
    integrable_expQuadLinearWeight P v_tilt hs
  have hpart_pos : 0 < expQuadPartition P v_tilt s := expQuadPartition_pos P v_tilt hs
  have hQ_cell_eq : ∀ m : Fin M,
      Q.real (B m) = (expQuadPartition P v_tilt s)⁻¹ *
        ∫ y in B m, Real.exp (expQuadLinearWeight v_tilt s y) ∂P := by
    intro m
    have hind := integral_expQuadLinearTilt_eq_div P v_tilt s
      ((B m).indicator (fun _ : E ↦ (1 : ℝ)))
    rw [integral_indicator (hB_meas m), setIntegral_const, smul_eq_mul, mul_one] at hind
    simp only [smul_eq_mul] at hind
    have hrhs : (∫ y : E, Real.exp (expQuadLinearWeight v_tilt s y) *
        (B m).indicator (fun _ : E ↦ (1 : ℝ)) y ∂P) =
        ∫ y in B m, Real.exp (expQuadLinearWeight v_tilt s y) ∂P := by
      rw [← integral_indicator (hB_meas m)]
      refine integral_congr_ae (ae_of_all P fun y ↦ ?_)
      by_cases hy : y ∈ B m <;> simp [hy]
    rw [hrhs] at hind
    exact hind
  have hm₀_int_lb : Real.exp (D₀ - Λ) ≤
      ∫ y in B m₀, Real.exp (expQuadLinearWeight v_tilt s y) ∂P := by
    have hle := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
      hw_int.integrableOn (hB_meas m₀) fun y hy ↦ Real.exp_le_exp.mpr (hm₀_pot y hy)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_left hm₀_mass (Real.exp_pos D₀).le).trans hle
  have hm₀_Q_pos : 0 < Q.real (B m₀) := by
    rw [hQ_cell_eq m₀]
    exact mul_pos (inv_pos.mpr hpart_pos) (lt_of_lt_of_le (Real.exp_pos _) hm₀_int_lb)
  have hm₀_Q_le_one : Q.real (B m₀) ≤ 1 := measureReal_le_one
  have hQ_m_le : ∀ m : Fin M,
      Q.real (B m) ≤ Real.exp (B_err + Λ - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2) := by
    intro m
    have hm_int_ub : ∫ y in B m, Real.exp (expQuadLinearWeight v_tilt s y) ∂P ≤
        Real.exp (D₀ + B_err - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2) := by
      have hle := setIntegral_mono_on hw_int.integrableOn
        (integrableOn_const (hs := measure_ne_top P _)) (hB_meas m)
        fun y hy ↦ Real.exp_le_exp.mpr (hm_pot m y hy)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      exact hle.trans (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one)
    have hratio : Q.real (B m) ≤ Q.real (B m) / Q.real (B m₀) :=
      le_div_self measureReal_nonneg hm₀_Q_pos hm₀_Q_le_one
    have hdiv_eq : Q.real (B m) / Q.real (B m₀) =
        (∫ y in B m, Real.exp (expQuadLinearWeight v_tilt s y) ∂P) /
          (∫ y in B m₀, Real.exp (expQuadLinearWeight v_tilt s y) ∂P) := by
      rw [hQ_cell_eq m, hQ_cell_eq m₀, mul_div_mul_left _ _ (inv_ne_zero hpart_pos.ne')]
    have hdiv_le : (∫ y in B m, Real.exp (expQuadLinearWeight v_tilt s y) ∂P) /
        (∫ y in B m₀, Real.exp (expQuadLinearWeight v_tilt s y) ∂P) ≤
        Real.exp (D₀ + B_err - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2) / Real.exp (D₀ - Λ) :=
      div_le_div₀ (Real.exp_pos _).le hm_int_ub (Real.exp_pos _) hm₀_int_lb
    rw [← Real.exp_sub,
      show D₀ + B_err - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2 - (D₀ - Λ) =
        B_err + Λ - (t ^ 2 / (8 * (1 - t) ^ 2)) * r m ^ 2 by ring] at hdiv_le
    exact hratio.trans (hdiv_eq ▸ hdiv_le)
  have htotal_sum := sum_sq_mul_prob_le hM ht₀ ht₁ hΛ hB_err_nn r
    (fun m ↦ Q.real (B m)) (fun _ ↦ measureReal_nonneg) hQ_sum hQ_m_le
  have hB_exp : B_err + Λ + Real.log M + 2 =
      (9 * Λ + Real.log M + 2) + 4 * (t / (1 - t)) * ε₀ * ‖w‖ +
        4 * (t ^ 2 / (1 - t) ^ 2) * ε₀ ^ 2 := by
    dsimp only [B_err, A_err]; field_simp [h1t.ne']; ring
  have h9L : 9 * Λ + Real.log M + 2 ≤ 9 * (Λ + Real.log M + 2) := by
    have : 0 ≤ 8 * Real.log M + 16 :=
      add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hM)))
        (by norm_num)
    calc 9 * Λ + Real.log M + 2 ≤ 9 * Λ + Real.log M + 2 + (8 * Real.log M + 16) :=
          le_add_of_nonneg_right this
      _ = 9 * (Λ + Real.log M + 2) := by ring
  have hw_term : 4 * (t / (1 - t)) * ε₀ * ‖w‖ ≤
      4 * (t / (1 - t)) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) :=
    mul_le_mul_of_nonneg_left hw_norm (by positivity)
  have hcomb : 2 * ε₀ ^ 2 + 2 * (16 * ((1 - t) ^ 2 / t ^ 2) *
      (9 * (Λ + Real.log M + 2) + 4 * (t / (1 - t)) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) +
        4 * (t ^ 2 / (1 - t) ^ 2) * ε₀ ^ 2)) =
      288 * ((1 - t) ^ 2 / t ^ 2) * (Λ + Real.log M + 2) + 130 * ε₀ ^ 2 +
        128 * ((1 - t) / t) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) := by
    field_simp [ht₀.ne', h1t.ne']
    ring
  have h3 : B_err + Λ + Real.log M + 2 ≤
      9 * (Λ + Real.log M + 2) + 4 * (t / (1 - t)) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) +
        4 * (t ^ 2 / (1 - t) ^ 2) * ε₀ ^ 2 := by
    rw [hB_exp]
    exact add_le_add_left (add_le_add h9L hw_term) (4 * (t ^ 2 / (1 - t) ^ 2) * ε₀ ^ 2)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 * ((1 - t) ^ 2 / t ^ 2))
  calc Matrix.trace (TauCeti.covMatrix Q)
      ≤ 2 * ε₀ ^ 2 + 2 * ∑ m : Fin M, r m ^ 2 * Q.real (B m) := hsum_cells
    _ ≤ 2 * ε₀ ^ 2 + 2 * (16 * ((1 - t) ^ 2 / t ^ 2) * (B_err + Λ + Real.log M + 2)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left htotal_sum zero_le_two) (2 * ε₀ ^ 2)
    _ ≤ 2 * ε₀ ^ 2 + 2 * (16 * ((1 - t) ^ 2 / t ^ 2) *
          (9 * (Λ + Real.log M + 2) + 4 * (t / (1 - t)) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) +
            4 * (t ^ 2 / (1 - t) ^ 2) * ε₀ ^ 2)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h4 zero_le_two) (2 * ε₀ ^ 2)
    _ = 288 * ((1 - t) ^ 2 / t ^ 2) * (Λ + Real.log M + 2) + 130 * ε₀ ^ 2 +
          128 * ((1 - t) / t) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) := hcomb

/-- Corollary of `trace_covMatrix_expQuadLinearTilt_le_of_mem_rfTypicalSet` taking `P S = 1`. -/
theorem trace_covMatrix_expQuadLinearTilt_le_of_supp_eq_one {d M : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} {centers : Fin M → EuclideanSpace ℝ (Fin d)}
    {ε₀ Λ t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hε₀ : 0 ≤ ε₀) (hΛ : 0 ≤ Λ) (hM : 1 ≤ M)
    (hP : P S = 1) (hS : S ⊆ ⋃ m : Fin M, Metric.closedBall (centers m) ε₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ rfTypicalSet P S centers ε₀ Λ t) :
    Matrix.trace (TauCeti.covMatrix
        (expQuadLinearTilt P ((t / (1 - t) ^ 2) • x) (t ^ 2 / (1 - t) ^ 2))) ≤
      288 * ((1 - t) ^ 2 / t ^ 2) * (Λ + Real.log M + 2) + 130 * ε₀ ^ 2 +
        128 * ((1 - t) / t) * ε₀ * (2 * √(d : ℝ) + √(2 * Λ)) :=
  trace_covMatrix_expQuadLinearTilt_le_of_mem_rfTypicalSet P ht₀ ht₁ hε₀ hΛ hM
    (measure_closure_eq_one_of_measure_eq_one hP) hS hx

end PosteriorCovariance

/-! ### Section 3: Non-Vacuity Witness -/

section NonVacuityWitnesses

/-- Concrete $d = 1$ / `Measure.dirac 0` non-vacuity witness showing that `rfTypicalSet` is
inhabited at `x = 0` and satisfies `trace_covMatrix_expQuadLinearTilt_le_of_mem_rfTypicalSet`
with exact posterior covariance trace `0`. -/
private theorem rfTypicalSet_dirac_zero_witness :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let centers : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ rfTypicalSet P S centers 0 0 (1 / 2) ∧
      Matrix.trace (TauCeti.covMatrix
          (expQuadLinearTilt P (((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2) • (0 : EuclideanSpace ℝ (Fin 1)))
            ((1 / 2 : ℝ) ^ 2 / (1 - 1 / 2) ^ 2))) ≤
        288 * ((1 - (1 / 2 : ℝ)) ^ 2 / (1 / 2) ^ 2) * (0 + Real.log 1 + 2) + 130 * 0 ^ 2 +
          128 * ((1 - (1 / 2 : ℝ)) / (1 / 2)) * 0 * (2 * √(1 : ℝ) + √(2 * 0)) := by
  intro P S centers
  have hS : S ⊆ ⋃ m : Fin 1, Metric.closedBall (centers m) 0 := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]
    exact mem_iUnion.mpr ⟨0, Metric.mem_closedBall_self le_rfl⟩
  have hP_cl : P (closure S) = 1 := by
    rw [isClosed_singleton.closure_eq]; simp [P]
  have h0_cell : (0 : EuclideanSpace ℝ (Fin 1)) ∈ disjointBallCover S centers 0 0 := by
    rw [disjointBallCover_def, isClosed_singleton.closure_eq]
    refine ⟨⟨Set.mem_singleton 0, Metric.mem_closedBall_self le_rfl⟩, ?_⟩
    simp
  have h0_heavy : (0 : Fin 1) ∈ heavyCoverIndices P S centers 0 0 := by
    rw [mem_heavyCoverIndices_iff, neg_zero, Real.exp_zero]
    have hcell_eq : disjointBallCover S centers 0 0 = {0} := by
      refine Subset.antisymm ?_ (Set.singleton_subset_iff.mpr h0_cell)
      exact (disjointBallCover_subset_closure S centers 0 0).trans_eq isClosed_singleton.closure_eq
    rw [hcell_eq]
    simp [P, Measure.real]
  have h0_gauss : (0 : EuclideanSpace ℝ (Fin 1)) ∈ gaussianTypicalSet centers 0 := by
    rw [mem_gaussianTypicalSet_iff]; refine ⟨?_, fun m n ↦ ?_⟩ <;> simp [centers]
  have hx : (0 : EuclideanSpace ℝ (Fin 1)) ∈ rfTypicalSet P S centers 0 0 (1 / 2) :=
    ⟨0, mem_iUnion₂.mpr ⟨0, h0_heavy, h0_cell⟩, 0, h0_gauss, by simp⟩
  have htr := trace_covMatrix_expQuadLinearTilt_le_of_mem_rfTypicalSet P
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl le_rfl le_rfl
    hP_cl hS hx
  refine ⟨hx, ?_⟩
  simpa using htr

end NonVacuityWitnesses

end PaperLib.ProbabilityTheory

end


