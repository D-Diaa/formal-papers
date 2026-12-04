module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.MetricMeasure.MaximalFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Radial Decreasing Convolution Majorants and Hardy–Littlewood Maximal Dominance

This module establishes Stein's radial decreasing convolution majorant inequality on
finite-dimensional real inner product spaces (Stein, *Singular Integrals and Differentiability
Properties of Functions*, Chapter II, §2.2, Theorem 2.2), its consequence for Muckenhoupt $A_1$
weights, isotropic dilation invariance on Euclidean spaces, integrability of Cauchy/Poisson-type
radial profiles, and concrete unit-ball and non-monotone radial shell sharpness examples under
standard Lean axioms.

## Main declarations

* `MeasureTheory.IsRadialAntitoneProfile`, `MeasureTheory.IsRadialAntitone`,
  `MeasureTheory.isRadialAntitoneProfile_def`, `MeasureTheory.isRadialAntitoneProfile_iff`,
  `MeasureTheory.isRadialAntitone_def`, `MeasureTheory.isRadialAntitone_iff`,
  `MeasureTheory.IsRadialAntitone.measurable`, `MeasureTheory.IsRadialAntitone.even`:
  radial radially-nonincreasing profile predicates, definitional APIs, measurability, and parity.
* `MeasureTheory.lintegral_ball_indicator_mul_le_maximalFunction`,
  `MeasureTheory.lintegral_closedBall_indicator_mul_le_maximalFunction`:
  pointwise convolution bounds for open and closed Euclidean ball indicators in terms of
  `TauCeti.maximalFunction`.
* `MeasureTheory.lintegral_radialAntitone_mul_le_maximalFunction`:
  Stein's radial decreasing convolution majorant bound
  $\int \psi(x - y) f(y)\,dy \le (\int \psi) M f(x)$.
* `MeasureTheory.lintegral_radialAntitone_mul_le_muckenhouptOne`:
  almost-everywhere Muckenhoupt $A_1$ convolution bound
  $\int \psi(x - y) w(y)\,dy \le (\int \psi) C w(x)$.
* `MeasureTheory.radialKernelRescale`, `MeasureTheory.radialKernelRescale_def`,
  `MeasureTheory.radialKernelRescale_apply`, `MeasureTheory.IsRadialAntitone.radialKernelRescale`,
  `MeasureTheory.lintegral_radialKernelRescale`:
  mass-preserving isotropic dilation of radial kernels on $\mathbb{R}^n$.
* `MeasureTheory.cauchyRadialProfile`, `MeasureTheory.cauchyRadialProfile_def`,
  `MeasureTheory.cauchyRadialProfile_apply`, `MeasureTheory.isRadialAntitone_cauchyRadialProfile`,
  `MeasureTheory.lintegral_cauchyRadialProfile_lt_top`:
  radial monotonicity and global $L^1$ integrability of Cauchy/Poisson-type kernels
  $(\|x\|^2 + K^2)^{-(n + \gamma)/2}$ for $K > 0$ and $\gamma > 0$.
* `MeasureTheory.isRadialAntitone_ball_indicator`,
  `MeasureTheory.isRadialAntitone_closedBall_indicator`,
  `MeasureTheory.lintegral_unitBall_indicator_mul_le_maximalFunction`,
  `MeasureTheory.not_isRadialAntitone_unitAnnulus`,
  `MeasureTheory.exists_strict_lt_lintegral_unitAnnulus_mul`:
  unit-ball base case and one-dimensional radial shell counterexample demonstrating necessity of
  radial monotonicity.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. Radial Radially-Nonincreasing Profile Predicates -/

section Profile

variable {E : Type*} [NormedAddCommGroup E]

/-- A kernel `ψ : E → ℝ≥0∞` has radial radially-nonincreasing profile `η : ℝ → ℝ≥0∞` if
`ψ x = η ‖x‖` for every `x : E`, `η` is antitone on `[0, ∞)`, and `η` is Borel measurable. -/
@[expose] def IsRadialAntitoneProfile (ψ : E → ℝ≥0∞) (η : ℝ → ℝ≥0∞) : Prop :=
  (∀ x : E, ψ x = η ‖x‖) ∧ AntitoneOn η (Set.Ici 0) ∧ Measurable η

/-- Definitional unfolding of `MeasureTheory.IsRadialAntitoneProfile`. -/
theorem isRadialAntitoneProfile_def (ψ : E → ℝ≥0∞) (η : ℝ → ℝ≥0∞) :
    IsRadialAntitoneProfile ψ η =
      ((∀ x : E, ψ x = η ‖x‖) ∧ AntitoneOn η (Set.Ici 0) ∧ Measurable η) := rfl

@[simp, grind =]
theorem isRadialAntitoneProfile_iff {ψ : E → ℝ≥0∞} {η : ℝ → ℝ≥0∞} :
    IsRadialAntitoneProfile ψ η ↔
      (∀ x : E, ψ x = η ‖x‖) ∧ AntitoneOn η (Set.Ici 0) ∧ Measurable η := Iff.rfl

/-- A kernel `ψ : E → ℝ≥0∞` is radial and radially nonincreasing if there exists a measurable
profile `η : ℝ → ℝ≥0∞` antitone on `[0, ∞)` such that `ψ x = η ‖x‖` for all `x : E`. -/
@[expose] def IsRadialAntitone (ψ : E → ℝ≥0∞) : Prop :=
  ∃ η : ℝ → ℝ≥0∞, IsRadialAntitoneProfile ψ η

/-- Definitional unfolding of `MeasureTheory.IsRadialAntitone`. -/
theorem isRadialAntitone_def (ψ : E → ℝ≥0∞) :
    IsRadialAntitone ψ = ∃ η : ℝ → ℝ≥0∞, IsRadialAntitoneProfile ψ η := rfl

@[simp, grind =]
theorem isRadialAntitone_iff {ψ : E → ℝ≥0∞} :
    IsRadialAntitone ψ ↔ ∃ η : ℝ → ℝ≥0∞, IsRadialAntitoneProfile ψ η := Iff.rfl

/-- Every radial radially-nonincreasing function on an opens-measurable normed group is Borel
measurable. -/
theorem IsRadialAntitone.measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ≥0∞} (hψ : IsRadialAntitone ψ) : Measurable ψ := by
  obtain ⟨η, hrad, -, hη⟩ := hψ
  have hfun : ψ = fun x ↦ η ‖x‖ := funext hrad
  rw [hfun]
  exact hη.comp measurable_norm

/-- Every radial radially-nonincreasing function is even: `ψ (-x) = ψ x`. -/
theorem IsRadialAntitone.even {ψ : E → ℝ≥0∞} (hψ : IsRadialAntitone ψ) (x : E) :
    ψ (-x) = ψ x := by
  obtain ⟨η, hrad, -, -⟩ := hψ
  rw [hrad (-x), norm_neg, hrad x]

/-- Open balls centered at the origin have radial radially-nonincreasing indicators. -/
theorem isRadialAntitone_ball_indicator (r : ℝ) :
    IsRadialAntitone ((Metric.ball (0 : E) r).indicator (1 : E → ℝ≥0∞)) := by
  refine ⟨({t : ℝ | t < r}).indicator 1, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : ‖x‖ < r
    · simp [hx]
    · simp [hx]
  · intro a _ b _ hab
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (hb (hab.trans_lt ha)).elim
    · exact zero_le_one
    · exact le_rfl
  · exact measurable_const.indicator measurableSet_Iio

/-- Closed balls centered at the origin have radial radially-nonincreasing indicators. -/
theorem isRadialAntitone_closedBall_indicator (r : ℝ) :
    IsRadialAntitone ((Metric.closedBall (0 : E) r).indicator (1 : E → ℝ≥0∞)) := by
  refine ⟨({t : ℝ | t ≤ r}).indicator 1, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : ‖x‖ ≤ r
    · simp [hx]
    · simp [hx]
  · intro a _ b _ hab
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (hb (hab.trans ha)).elim
    · exact zero_le_one
    · exact le_rfl
  · exact measurable_const.indicator measurableSet_Iic

end Profile

/-! ### 2. Ball and Closed-Ball Indicator Convolution Bounds -/

section BallBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution of a nonnegative function `f` with the indicator of an open ball `B(0, r)` is
bounded pointwise by `volume (B(0, r)) * M f x`. -/
theorem lintegral_ball_indicator_mul_le_maximalFunction (r : ℝ) (f : E → ℝ≥0∞) (x : E) :
    ∫⁻ y, (Metric.ball (0 : E) r).indicator 1 (x - y) * f y ∂volume ≤
      volume (Metric.ball (0 : E) r) * TauCeti.maximalFunction volume f x := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · have hind : ∀ y : E,
        (Metric.ball (0 : E) r).indicator (1 : E → ℝ≥0∞) (x - y) * f y =
          (Metric.ball x r).indicator f y := by
      intro y
      have hmem : x - y ∈ Metric.ball (0 : E) r ↔ y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm, norm_sub_rev]
      by_cases hy : y ∈ Metric.ball x r
      · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy)]
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy)]
    simp_rw [hind]
    rw [lintegral_indicator measurableSet_ball, ← Measure.addHaar_ball_center volume x]
    have hnorm : (∫⁻ y in Metric.ball x r, f y ∂volume) =
        ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume := rfl
    rw [hnorm]
    exact TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hr measure_ball_lt_top.ne

/-- Convolution of a nonnegative function `f` with the indicator of a positive-radius closed ball
`closedBall 0 r` is bounded pointwise by `volume (closedBall 0 r) * M f x`. -/
theorem lintegral_closedBall_indicator_mul_le_maximalFunction {r : ℝ} (hr : 0 < r)
    (f : E → ℝ≥0∞) (x : E) :
    ∫⁻ y, (Metric.closedBall (0 : E) r).indicator 1 (x - y) * f y ∂volume ≤
      volume (Metric.closedBall (0 : E) r) * TauCeti.maximalFunction volume f x := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hball_eq : Metric.closedBall (0 : E) r = Metric.ball (0 : E) r := by
      ext z
      rw [Subsingleton.elim z 0]
      simp [hr, hr.le]
    rw [hball_eq]
    exact lintegral_ball_indicator_mul_le_maximalFunction r f x
  · have hvol_eq : volume (Metric.closedBall (0 : E) r) = volume (Metric.ball (0 : E) r) := by
      rw [InnerProductSpace.volume_closedBall, InnerProductSpace.volume_ball]
    have hvol_x_eq : volume (Metric.closedBall x r) = volume (Metric.ball x r) := by
      rw [InnerProductSpace.volume_closedBall, InnerProductSpace.volume_ball]
    have hdiff_zero : volume (Metric.closedBall x r \ Metric.ball x r) = 0 := by
      rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, hvol_x_eq, tsub_self]
    have hae_set : (Metric.closedBall x r : Set E) =ᵐ[volume] Metric.ball x r := by
      rw [ae_eq_set]
      refine ⟨hdiff_zero, ?_⟩
      rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
    have hae_fun : ∀ᵐ y ∂volume,
        (Metric.closedBall (0 : E) r).indicator (1 : E → ℝ≥0∞) (x - y) * f y =
          (Metric.ball (0 : E) r).indicator (1 : E → ℝ≥0∞) (x - y) * f y := by
      filter_upwards [hae_set] with y hy
      have hmem_c : x - y ∈ Metric.closedBall (0 : E) r ↔ y ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_eq_norm,
          norm_sub_rev]
      have hmem_o : x - y ∈ Metric.ball (0 : E) r ↔ y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm, norm_sub_rev]
      by_cases hy_o : y ∈ Metric.ball x r
      · have hy_c : y ∈ Metric.closedBall x r := hy.mpr hy_o
        simp [Set.indicator_of_mem (hmem_c.mpr hy_c), Set.indicator_of_mem (hmem_o.mpr hy_o)]
      · have hy_c : y ∉ Metric.closedBall x r := mt hy.mp hy_o
        simp [Set.indicator_of_notMem (mt hmem_c.mp hy_c),
          Set.indicator_of_notMem (mt hmem_o.mp hy_o)]
    rw [lintegral_congr_ae hae_fun, hvol_eq]
    exact lintegral_ball_indicator_mul_le_maximalFunction r f x

/-- Unit-ball specialization of `lintegral_ball_indicator_mul_le_maximalFunction`. -/
theorem lintegral_unitBall_indicator_mul_le_maximalFunction (f : E → ℝ≥0∞) (x : E) :
    ∫⁻ y, (Metric.ball (0 : E) 1).indicator 1 (x - y) * f y ∂volume ≤
      volume (Metric.ball (0 : E) 1) * TauCeti.maximalFunction volume f x :=
  lintegral_ball_indicator_mul_le_maximalFunction 1 f x

end BallBounds

/-! ### 3. Stein's Radial Decreasing Convolution Majorant -/

section DyadicStep

variable {E : Type*} [MeasurableSpace E]

private theorem lintegral_finset_sum_meas {ι : Type*} (s : Finset ι) (g : ι → E → ℝ≥0∞)
    (hg : ∀ i ∈ s, Measurable (g i)) (μ : Measure E) :
    ∫⁻ y, ∑ i ∈ s, g i y ∂μ = ∑ i ∈ s, ∫⁻ y, g i y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private noncomputable def dyadicStepKernel (ψ : E → ℝ≥0∞) (N : ℕ) (z : E) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 (N * 2 ^ N),
    (2 : ℝ≥0∞)⁻¹ ^ N * {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 z

private theorem measurable_dyadicStepKernel {ψ : E → ℝ≥0∞} (hψ : Measurable ψ) (N : ℕ) :
    Measurable (dyadicStepKernel ψ N) := by
  unfold dyadicStepKernel
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_const.mul (measurable_const.indicator (measurableSet_lt measurable_const hψ))

omit [MeasurableSpace E] in
private theorem dyadicStepKernel_le (ψ : E → ℝ≥0∞) (N : ℕ) (z : E) :
    dyadicStepKernel ψ N z ≤ ψ z := by
  unfold dyadicStepKernel
  let S : Finset ℕ := (Finset.Icc (1 : ℕ) (N * 2 ^ N)).filter
    fun k ↦ (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ z
  have hsum :
      (∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
        (2 : ℝ≥0∞)⁻¹ ^ N * {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 z) =
        (S.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    simp [S, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_lt : (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ z := (Finset.mem_filter.mp hm_mem).2
    have hsub : S ⊆ Finset.Icc (1 : ℕ) m := fun k hk ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Finset.le_max' S k hk⟩
    have hcard : S.card ≤ m := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hcard_mul : (S.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N ≤ (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
      gcongr
    exact hcard_mul.trans hm_lt.le

omit [MeasurableSpace E] in
private theorem dyadicStepKernel_mono (ψ : E → ℝ≥0∞) (z : E) :
    Monotone (fun N ↦ dyadicStepKernel ψ N z) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  unfold dyadicStepKernel
  have hhalf : (2 : ℝ≥0∞)⁻¹ ^ N = (2 : ℝ≥0∞)⁻¹ ^ (N + 1) + (2 : ℝ≥0∞)⁻¹ ^ (N + 1) := by
    rw [pow_succ', ← two_mul, ← mul_assoc (2 : ℝ≥0∞),
      ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      one_mul]
  have hpair : ∀ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
      (2 : ℝ≥0∞)⁻¹ ^ N * {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 z ≤
        ∑ j ∈ Finset.Icc (2 * k - 1) (2 * k),
          (2 : ℝ≥0∞)⁻¹ ^ (N + 1) *
            {w : E | (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ w}.indicator 1 z := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hIcc : Finset.Icc (2 * k - 1) (2 * k) = {2 * k - 1, 2 * k} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hIcc, Finset.sum_pair (by omega)]
    by_cases hlt : (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ z
    · have h2k_eq : ((2 * k : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) =
          (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
        rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_right_comm, ← mul_assoc (2 : ℝ≥0∞),
          ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
          one_mul, mul_comm]
      have h2k_sub_le : ((2 * k - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) ≤
          (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
        rw [← h2k_eq]
        gcongr
        omega
      have h1 : ((2 * k - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ z :=
        h2k_sub_le.trans_lt hlt
      have h2 : ((2 * k : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ z := by
        rw [h2k_eq]
        exact hlt
      have h0 : {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator (1 : E → ℝ≥0∞) z = 1 :=
        Set.indicator_of_mem hlt _
      have h1' : {w : E | ((2 * k - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ w}.indicator
          (1 : E → ℝ≥0∞) z = 1 := Set.indicator_of_mem h1 _
      have h2' : {w : E | ((2 * k : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ w}.indicator
          (1 : E → ℝ≥0∞) z = 1 := Set.indicator_of_mem h2 _
      simp only [h0, h1', h2', mul_one]
      exact hhalf.le
    · have h0 : {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator (1 : E → ℝ≥0∞) z = 0 :=
        Set.indicator_of_notMem hlt _
      rw [h0, mul_zero]
      exact bot_le
  calc ∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
        (2 : ℝ≥0∞)⁻¹ ^ N * {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 z
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
          ∑ j ∈ Finset.Icc (2 * k - 1) (2 * k),
            (2 : ℝ≥0∞)⁻¹ ^ (N + 1) *
              {w : E | (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ w}.indicator 1 z :=
        Finset.sum_le_sum hpair
    _ = ∑ j ∈ (Finset.Icc (1 : ℕ) (N * 2 ^ N)).biUnion (fun k ↦ Finset.Icc (2 * k - 1) (2 * k)),
          (2 : ℝ≥0∞)⁻¹ ^ (N + 1) *
            {w : E | (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ w}.indicator 1 z := by
        refine (Finset.sum_biUnion ?_).symm
        intro a _ b _ hab
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_Icc]
        intro j hja hjb
        omega
    _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) ((N + 1) * 2 ^ (N + 1)),
          (2 : ℝ≥0∞)⁻¹ ^ (N + 1) *
            {w : E | (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (N + 1) < ψ w}.indicator 1 z := by
        refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
        rcases Finset.mem_biUnion.mp hj with ⟨k, hk, hjk⟩
        rw [Finset.mem_Icc] at hk hjk ⊢
        have hpow : 2 * (N * 2 ^ N) ≤ (N + 1) * 2 ^ (N + 1) := by
          rw [pow_succ']
          nlinarith [Nat.one_le_two_pow (n := N)]
        omega

omit [MeasurableSpace E] in
private theorem iSup_dyadicStepKernel (ψ : E → ℝ≥0∞) (z : E) :
    (⨆ N : ℕ, dyadicStepKernel ψ N z) = ψ z := by
  refine le_antisymm (iSup_le fun N ↦ dyadicStepKernel_le ψ N z) (le_of_forall_lt fun a ha ↦ ?_)
  have ha_top : a ≠ ⊤ := ne_top_of_lt ha
  lift a to ℝ≥0 using ha_top
  have hsub_pos : (0 : ℝ≥0∞) < ψ z - (a : ℝ≥0∞) := tsub_pos_iff_lt.mpr ha
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, (2 : ℝ≥0∞)⁻¹ ^ N₀ < ψ z - (a : ℝ≥0∞) := by
    have ht : Tendsto (fun N : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ N) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact ((tendsto_order.mp ht).2 _ hsub_pos).exists
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (a + 1)
  let N := max N₀ N₁
  have hstep_lt : (2 : ℝ≥0∞)⁻¹ ^ N < ψ z - (a : ℝ≥0∞) :=
    (pow_le_pow_of_le_one bot_le (by norm_num) (le_max_left N₀ N₁)).trans_lt hN₀
  have hN_ge : (a : ℝ≥0∞) + 1 ≤ N := by
    have h1 : ((a + 1 : ℝ≥0) : ℝ≥0∞) ≤ (N₁ : ℝ≥0∞) := by exact_mod_cast hN₁
    push_cast at h1
    exact h1.trans (Nat.cast_le.mpr (le_max_right N₀ N₁))
  let k : ℕ := Nat.floor (a * (2 : ℝ≥0) ^ N) + 1
  have hk_mul_gt : (a : ℝ≥0∞) < (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
    have h1 : a * (2 : ℝ≥0) ^ N < (k : ℝ≥0) := by
      dsimp only [k]
      push_cast
      exact Nat.lt_floor_add_one (a * (2 : ℝ≥0) ^ N)
    have h2 : a < (k : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ N := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact (lt_div_iff₀ (pow_pos (by norm_num) N)).mpr h1
    have h2' : ((a : ℝ≥0) : ℝ≥0∞) < ((k : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ N : ℝ≥0) :=
      ENNReal.coe_lt_coe.mpr h2
    push_cast at h2'
    exact h2'
  have hk_mul_le : (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N ≤ (a : ℝ≥0∞) + (2 : ℝ≥0∞)⁻¹ ^ N := by
    have hfloor : ((Nat.floor (a * (2 : ℝ≥0) ^ N) : ℕ) : ℝ≥0) ≤ a * (2 : ℝ≥0) ^ N :=
      Nat.floor_le bot_le
    have h1 : (k : ℝ≥0) ≤ a * (2 : ℝ≥0) ^ N + 1 := by
      dsimp only [k]
      push_cast
      exact add_le_add_left hfloor 1
    have h2 : (k : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ N ≤ a + (2 : ℝ≥0)⁻¹ ^ N := by
      calc (k : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ N
          ≤ (a * (2 : ℝ≥0) ^ N + 1) * (2 : ℝ≥0)⁻¹ ^ N := by gcongr
        _ = a * ((2 : ℝ≥0) ^ N * (2 : ℝ≥0)⁻¹ ^ N) + (2 : ℝ≥0)⁻¹ ^ N := by ring
        _ = a + (2 : ℝ≥0)⁻¹ ^ N := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    rw [← ENNReal.coe_le_coe] at h2
    push_cast at h2
    exact h2
  have hk_lt_ψ : (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ z := by
    have hadd : (a : ℝ≥0∞) + (2 : ℝ≥0∞)⁻¹ ^ N < (a : ℝ≥0∞) + (ψ z - (a : ℝ≥0∞)) :=
      ENNReal.add_lt_add_left ENNReal.coe_ne_top hstep_lt
    rw [add_tsub_cancel_of_le ha.le] at hadd
    exact hk_mul_le.trans_lt hadd
  have hk_le_top : k ≤ N * 2 ^ N := by
    have hhalf_le : (2 : ℝ≥0∞)⁻¹ ^ N ≤ 1 := pow_le_one₀ bot_le (by norm_num)
    have hadd_le : (a : ℝ≥0∞) + (2 : ℝ≥0∞)⁻¹ ^ N ≤ (a : ℝ≥0∞) + 1 :=
      add_le_add_right hhalf_le (a : ℝ≥0∞)
    have hleN : (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N ≤ N :=
      hk_mul_le.trans (hadd_le.trans hN_ge)
    have hleN' : (k : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ N ≤ (N : ℝ≥0) := by
      rw [← ENNReal.coe_le_coe]
      push_cast
      exact hleN
    have hleN'' : (k : ℝ≥0) ≤ (N : ℝ≥0) * (2 : ℝ≥0) ^ N := by
      rw [inv_pow, ← div_eq_mul_inv] at hleN'
      exact (div_le_iff₀ (pow_pos (by norm_num) N)).mp hleN'
    exact_mod_cast hleN''
  have hsum_ge : (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N ≤ dyadicStepKernel ψ N z := by
    unfold dyadicStepKernel
    calc (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N
        = ∑ _j ∈ Finset.Icc 1 k, (2 : ℝ≥0∞)⁻¹ ^ N := by
            simp [Nat.card_Icc, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.Icc 1 k,
            (2 : ℝ≥0∞)⁻¹ ^ N * {w : E | (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 z := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N ≤ (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
              have hjk : (j : ℝ≥0∞) ≤ (k : ℝ≥0∞) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
              gcongr
            have hj_lt : (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ z := hj_le.trans_lt hk_lt_ψ
            simp [Set.indicator_of_mem, hj_lt]
      _ ≤ ∑ j ∈ Finset.Icc 1 (N * 2 ^ N),
            (2 : ℝ≥0∞)⁻¹ ^ N * {w : E | (j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 z :=
            Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hk_le_top)
  exact hk_mul_gt.trans_le (hsum_ge.trans (le_iSup (fun M ↦ dyadicStepKernel ψ M z) N))

end DyadicStep

section RadialMajorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_superlevel_indicator_mul_le {ψ : E → ℝ≥0∞} (hψ : IsRadialAntitone ψ)
    (hψ_int : ∫⁻ z, ψ z ∂volume ≠ ∞) {c : ℝ≥0∞} (hc : 0 < c) (f : E → ℝ≥0∞) (x : E) :
    ∫⁻ y, {w : E | c < ψ w}.indicator 1 (x - y) * f y ∂volume ≤
      volume {w : E | c < ψ w} * TauCeti.maximalFunction volume f x := by
  let A : Set E := {w : E | c < ψ w}
  change ∫⁻ y, A.indicator 1 (x - y) * f y ∂volume ≤
    volume A * TauCeti.maximalFunction volume f x
  have hψ_meas : Measurable ψ := hψ.measurable
  obtain ⟨η, hrad, hanti, -⟩ := hψ
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
    by_cases h0 : (0 : E) ∈ A
    · have hA_eq : A = Metric.closedBall (0 : E) 1 := by
        ext z
        rw [Subsingleton.elim z 0]
        simp [A, h0]
      rw [hA_eq]
      exact lintegral_closedBall_indicator_mul_le_maximalFunction zero_lt_one f x
    · have hA_eq : A = ∅ := by
        ext z
        rw [Subsingleton.elim z 0]
        simp [A, h0]
      rw [hA_eq]
      simp
  · have hdim_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
    have hnontriv : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hdim_pos
    have hA_fin : volume A < ∞ := by
      have hmarkov : c * volume {w : E | c ≤ ψ w} ≤ ∫⁻ z, ψ z ∂volume :=
        mul_meas_ge_le_lintegral hψ_meas c
      have hprod_lt : c * volume {w : E | c ≤ ψ w} < ∞ :=
        hmarkov.trans_lt (lt_top_iff_ne_top.mpr hψ_int)
      have hle_fin : volume {w : E | c ≤ ψ w} < ∞ := by
        rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨_, hfin⟩ | hc0 | hvol0
        · exact hfin
        · exact (hc.ne' hc0).elim
        · rw [hvol0]
          exact ENNReal.coe_lt_top
      refine (measure_mono fun w hw ↦ ?_).trans_lt hle_fin
      exact le_of_lt (show c < ψ w from hw)
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ c < η t}
    have hA_norm : ∀ z : E, z ∈ A ↔ ‖z‖ ∈ S := by
      intro z
      simp [A, S, hrad z]
    rcases S.eq_empty_or_nonempty with hS | hS
    · have hA_eq : A = ∅ := by
        ext z
        simp [hA_norm z, hS]
      rw [hA_eq]
      simp
    · have hS_down : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ∈ S → s ∈ S := by
        intro s t hs hst ht
        exact ⟨hs, ht.2.trans_le (hanti hs ht.1 hst)⟩
      have h0_mem : (0 : ℝ) ∈ S := by
        obtain ⟨t, ht⟩ := hS
        exact hS_down le_rfl ht.1 ht
      have hS_bdd : BddAbove S := by
        by_contra hunbdd
        have hIci : Set.Ici (0 : ℝ) ⊆ S := by
          intro r hr
          obtain ⟨t, htS, hrt⟩ := not_bddAbove_iff.mp hunbdd r
          exact hS_down hr hrt.le htS
        have hA_univ : A = Set.univ := by
          ext z
          simp [hA_norm z, hIci (norm_nonneg z)]
        rw [hA_univ] at hA_fin
        have hconst_pos : (0 : ℝ≥0∞) <
            ENNReal.ofReal (√Real.pi ^ Module.finrank ℝ E /
              Real.Gamma (Module.finrank ℝ E / 2 + 1)) := by
          rw [ENNReal.ofReal_pos]
          positivity
        have hdiv_ne_top : volume (Set.univ : Set E) /
            ENNReal.ofReal (√Real.pi ^ Module.finrank ℝ E /
              Real.Gamma (Module.finrank ℝ E / 2 + 1)) ≠ ∞ :=
          ENNReal.div_ne_top hA_fin.ne hconst_pos.ne'
        obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hdiv_ne_top
        have hball_le : volume (Metric.ball (0 : E) (k + 1 : ℝ)) ≤ volume (Set.univ : Set E) :=
          measure_mono (Set.subset_univ _)
        rw [InnerProductSpace.volume_ball] at hball_le
        have hk_le : (k : ℝ≥0∞) ≤ ENNReal.ofReal (k + 1 : ℝ) ^ Module.finrank ℝ E := by
          have hk1 : (k : ℝ≥0∞) ≤ ENNReal.ofReal (k + 1 : ℝ) := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
            exact le_self_add
          have hpow1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (k + 1 : ℝ) := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_one]
            exact le_add_self
          exact hk1.trans (le_self_pow₀ hpow1 hdim)
        have hcontra : (k : ℝ≥0∞) *
            ENNReal.ofReal (√Real.pi ^ Module.finrank ℝ E /
              Real.Gamma (Module.finrank ℝ E / 2 + 1)) ≤ volume (Set.univ : Set E) := by
          calc (k : ℝ≥0∞) *
                ENNReal.ofReal (√Real.pi ^ Module.finrank ℝ E /
                  Real.Gamma (Module.finrank ℝ E / 2 + 1))
              ≤ ENNReal.ofReal (k + 1 : ℝ) ^ Module.finrank ℝ E *
                  ENNReal.ofReal (√Real.pi ^ Module.finrank ℝ E /
                    Real.Gamma (Module.finrank ℝ E / 2 + 1)) := by gcongr
            _ ≤ volume (Set.univ : Set E) := hball_le
        exact not_lt_of_ge ((ENNReal.le_div_iff_mul_le (Or.inl hconst_pos.ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr hcontra) hk
      let R : ℝ := sSup S
      have hR_nonneg : 0 ≤ R := le_csSup hS_bdd h0_mem
      rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
      · have hA_sub : A ⊆ ({0} : Set E) := by
          intro z hz
          have hz_le : ‖z‖ ≤ 0 := hR0 ▸ le_csSup hS_bdd ((hA_norm z).mp hz)
          simp [norm_le_zero_iff.mp hz_le]
        have hA_zero : volume A = 0 :=
          measure_mono_null hA_sub (measure_singleton (0 : E))
        have hae_zero : ∀ᵐ y ∂volume, A.indicator (1 : E → ℝ≥0∞) (x - y) * f y = 0 := by
          have hsub_zero : volume {y : E | x - y ∈ A} = 0 := by
            have himg : {y : E | x - y ∈ A} = (fun z ↦ x + z) '' ((-1 : ℝ) • A) := by
              ext y
              simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_smul_set, neg_one_smul]
              refine ⟨fun hy ↦ ⟨-(x - y), ⟨x - y, hy, rfl⟩, ?_⟩, ?_⟩
              · rw [← sub_eq_add_neg, sub_sub_cancel]
              · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
                simpa using hz
            rw [himg]
            have htrans : (fun z : E ↦ x + z) '' ((-1 : ℝ) • A) =
                (fun y : E ↦ -x + y) ⁻¹' ((-1 : ℝ) • A) := by
              ext y
              simp only [Set.mem_image, Set.mem_preimage]
              refine ⟨?_, fun hy ↦ ⟨-x + y, hy, add_neg_cancel_left x y⟩⟩
              rintro ⟨z, hz, rfl⟩
              simpa using hz
            have hneg_meas : MeasurableSet ((-1 : ℝ) • A) := by
              rcases Set.eq_empty_or_nonempty A with hA_emp | ⟨z₀, hz₀⟩
              · simp [hA_emp]
              · have hz₀_eq : z₀ = 0 := hA_sub hz₀
                have hA_sing : A = {0} :=
                  Set.Subset.antisymm hA_sub (Set.singleton_subset_iff.mpr (hz₀_eq ▸ hz₀))
                simp [hA_sing]
            rw [htrans, (measurePreserving_add_left volume (-x)).measure_preimage
              hneg_meas.nullMeasurableSet, Measure.addHaar_smul, hA_zero, mul_zero]
          have hnotmem : ∀ᵐ y ∂volume, x - y ∉ A := by
            simpa [ae_iff] using hsub_zero
          filter_upwards [hnotmem] with y hy
          simp [Set.indicator_of_notMem hy]
        rw [lintegral_congr_ae hae_zero, lintegral_zero]
        exact bot_le
      · by_cases hR_mem : R ∈ S
        · have hA_eq : A = Metric.closedBall (0 : E) R := by
            ext z
            rw [hA_norm z, Metric.mem_closedBall, dist_zero_right]
            exact ⟨fun hz ↦ le_csSup hS_bdd hz, fun hz ↦ hS_down (norm_nonneg z) hz hR_mem⟩
          rw [hA_eq]
          exact lintegral_closedBall_indicator_mul_le_maximalFunction hR_pos f x
        · have hA_eq : A = Metric.ball (0 : E) R := by
            ext z
            rw [hA_norm z, Metric.mem_ball, dist_zero_right]
            refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
            · refine lt_of_le_of_ne (le_csSup hS_bdd hz) fun heq ↦ hR_mem (heq ▸ hz)
            · obtain ⟨t, htS, hzt⟩ := exists_lt_of_lt_csSup hS hz
              exact hS_down (norm_nonneg z) hzt.le htS
          rw [hA_eq]
          exact lintegral_ball_indicator_mul_le_maximalFunction R f x

/-- **Stein's Radial Decreasing Convolution Majorant**: if `ψ : E → ℝ≥0∞` is radial and
radially nonincreasing on a finite-dimensional real inner product space `E`, then for every
`volume`-a.e. measurable `f : E → ℝ≥0∞` and `x : E`,
`∫⁻ y, ψ (x - y) * f y ∂volume ≤ (∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume f x`. -/
theorem lintegral_radialAntitone_mul_le_maximalFunction {ψ : E → ℝ≥0∞} (hψ : IsRadialAntitone ψ)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) (x : E) :
    ∫⁻ y, ψ (x - y) * f y ∂volume ≤
      (∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume f x := by
  by_cases hM0 : TauCeti.maximalFunction volume f x = 0
  · have hae_f : f =ᵐ[volume] 0 := by
      have hball_zero : ∀ n : ℕ,
          ∀ᵐ y ∂volume.restrict (Metric.ball x (n + 1 : ℝ)), f y = (0 : ℝ≥0∞) := by
        intro n
        have hr : (0 : ℝ) < n + 1 := by positivity
        have havg : ⨍⁻ y in Metric.ball x (n + 1 : ℝ), f y ∂volume = 0 := by
          refine le_antisymm ?_ bot_le
          have havg_eq : ⨍⁻ y in Metric.ball x (n + 1 : ℝ), f y ∂volume =
              ⨍⁻ y in Metric.ball x (n + 1 : ℝ), ‖f y‖ₑ ∂volume := rfl
          rw [havg_eq]
          exact (TauCeti.setLAverage_le_maximalFunction volume f x hr).trans_eq hM0
        have hint_zero : ∫⁻ y in Metric.ball x (n + 1 : ℝ), f y ∂volume = 0 := by
          rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne, havg, mul_zero]
        exact (lintegral_eq_zero_iff' hf.restrict).mp hint_zero
      rw [Filter.EventuallyEq, ae_iff]
      change volume {y : E | ¬ f y = (0 : ℝ≥0∞)} = 0
      have hunion : {y : E | ¬ f y = (0 : ℝ≥0∞)} =
          ⋃ n : ℕ, (Metric.ball x (n + 1 : ℝ) ∩ {y : E | ¬ f y = (0 : ℝ≥0∞)}) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball]
        refine ⟨fun hy ↦ ?_, fun ⟨_, _, hy⟩ ↦ hy⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)
        exact ⟨n, hn.trans (by linarith), hy⟩
      rw [hunion]
      refine measure_iUnion_null fun n ↦ ?_
      have hn := hball_zero n
      rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hn
      have hset_eq : {y : E | ¬ (y ∈ Metric.ball x (n + 1 : ℝ) → f y = (0 : ℝ≥0∞))} =
          Metric.ball x (n + 1 : ℝ) ∩ {y : E | ¬ f y = (0 : ℝ≥0∞)} := by
        ext y
        simp [not_imp]
      rwa [← hset_eq]
    have hae_prod : ∀ᵐ y ∂volume, ψ (x - y) * f y = 0 := by
      filter_upwards [hae_f] with y hy
      simp [hy]
    rw [lintegral_congr_ae hae_prod, lintegral_zero]
    exact bot_le
  · by_cases hψ_int : ∫⁻ z, ψ z ∂volume = ∞
    · rw [hψ_int, ENNReal.top_mul hM0]
      exact le_top
    · let g : E → ℝ≥0∞ := hf.mk f
      have hg_meas : Measurable g := hf.measurable_mk
      have hg_ae : f =ᵐ[volume] g := hf.ae_eq_mk
      have hmax_eq : TauCeti.maximalFunction volume f x = TauCeti.maximalFunction volume g x := by
        refine TauCeti.maximalFunction_congr_ae ?_
        filter_upwards [hg_ae] with y hy
        simp [hy]
      have hlhs_eq : ∫⁻ y, ψ (x - y) * f y ∂volume = ∫⁻ y, ψ (x - y) * g y ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg_ae] with y hy
        rw [hy]
      rw [hlhs_eq, hmax_eq]
      have hstep_bound : ∀ N : ℕ,
          ∫⁻ y, dyadicStepKernel ψ N (x - y) * g y ∂volume ≤
            (∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume g x := by
        intro N
        have hexpand : ∀ y : E,
            dyadicStepKernel ψ N (x - y) * g y =
              ∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
                (2 : ℝ≥0∞)⁻¹ ^ N *
                  ({w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 (x - y) * g y) := by
          intro y
          unfold dyadicStepKernel
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        simp_rw [hexpand]
        have hterm_meas : ∀ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
            Measurable fun y : E ↦ (2 : ℝ≥0∞)⁻¹ ^ N *
              ({w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 (x - y) * g y) := by
          intro k _
          have hind_meas : Measurable fun y : E ↦
              {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator (1 : E → ℝ≥0∞) (x - y) :=
            (measurable_const.indicator
              (measurableSet_lt measurable_const hψ.measurable)).comp
              (measurable_const.sub measurable_id)
          exact measurable_const.mul (hind_meas.mul hg_meas)
        rw [lintegral_finset_sum_meas (Finset.Icc (1 : ℕ) (N * 2 ^ N)) _ hterm_meas volume]
        calc ∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
              ∫⁻ y, (2 : ℝ≥0∞)⁻¹ ^ N *
                ({w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 (x - y) * g y)
                  ∂volume
            = ∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
                (2 : ℝ≥0∞)⁻¹ ^ N *
                  ∫⁻ y, {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 (x - y) * g y
                    ∂volume := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              exact lintegral_const_mul' _ _ (by simp)
          _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
                (2 : ℝ≥0∞)⁻¹ ^ N *
                  (volume {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w} *
                    TauCeti.maximalFunction volume g x) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hc : (0 : ℝ≥0∞) < (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
                refine ENNReal.mul_pos ?_ ?_
                · exact Nat.cast_ne_zero.mpr (by omega)
                · exact ENNReal.pow_ne_zero (by norm_num) N
              have hsup_le := lintegral_superlevel_indicator_mul_le hψ hψ_int hc g x
              gcongr
          _ = (∑ k ∈ Finset.Icc (1 : ℕ) (N * 2 ^ N),
                (2 : ℝ≥0∞)⁻¹ ^ N *
                  volume {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}) *
                TauCeti.maximalFunction volume g x := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (∫⁻ z, dyadicStepKernel ψ N z ∂volume) * TauCeti.maximalFunction volume g x := by
              congr 1
              unfold dyadicStepKernel
              rw [lintegral_finset_sum_meas (Finset.Icc (1 : ℕ) (N * 2 ^ N))
                (fun k z ↦ (2 : ℝ≥0∞)⁻¹ ^ N *
                  {w : E | (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N < ψ w}.indicator 1 z)
                (fun k _ ↦ measurable_const.mul (measurable_const.indicator
                  (measurableSet_lt measurable_const hψ.measurable))) volume]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← lintegral_indicator_one (measurableSet_lt measurable_const hψ.measurable)]
              exact (lintegral_const_mul _ (measurable_const.indicator
                (measurableSet_lt measurable_const hψ.measurable))).symm
          _ ≤ (∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume g x := by
              gcongr
              exact dyadicStepKernel_le ψ N _
      have hconv : ∀ y : E, (⨆ N : ℕ, dyadicStepKernel ψ N (x - y) * g y) = ψ (x - y) * g y := by
        intro y
        rw [← ENNReal.iSup_mul, iSup_dyadicStepKernel]
      simp_rw [← hconv]
      rw [lintegral_iSup (f := fun N y ↦ dyadicStepKernel ψ N (x - y) * g y)
        (fun N ↦ ((measurable_dyadicStepKernel hψ.measurable N).comp
          (measurable_const.sub measurable_id)).mul hg_meas)
        (fun a b hab y ↦ by
          have hmono := dyadicStepKernel_mono ψ (x - y) hab
          dsimp only
          gcongr)]
      exact iSup_le hstep_bound

/-- **Muckenhoupt $A_1$ Weighted Radial Convolution Bound**: if `ψ` is radial and radially
nonincreasing and `w` satisfies the Muckenhoupt $A_1$ condition with constant `C`, then for
`volume`-almost every `x : E`,
`∫⁻ y, ψ (x - y) * w y ∂volume ≤ (∫⁻ z, ψ z ∂volume) * C * w x`. -/
theorem lintegral_radialAntitone_mul_le_muckenhouptOne {ψ : E → ℝ≥0∞} (hψ : IsRadialAntitone ψ)
    {C : ℝ≥0} {w : E → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw : IsMuckenhouptOneWith C volume w) :
    ∀ᵐ x ∂volume, ∫⁻ y, ψ (x - y) * w y ∂volume ≤
      (∫⁻ z, ψ z ∂volume) * (C : ℝ≥0∞) * w x := by
  filter_upwards [hw] with x hx
  calc ∫⁻ y, ψ (x - y) * w y ∂volume
      ≤ (∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume w x :=
        lintegral_radialAntitone_mul_le_maximalFunction hψ hw_meas x
    _ ≤ (∫⁻ z, ψ z ∂volume) * TauCeti.uncenteredMaximalFunction volume w x := by
        have hmu := TauCeti.maximalFunction_le_uncenteredMaximalFunction volume w x
        gcongr
    _ ≤ (∫⁻ z, ψ z ∂volume) * ((C : ℝ≥0∞) * w x) := by gcongr
    _ = (∫⁻ z, ψ z ∂volume) * (C : ℝ≥0∞) * w x := (mul_assoc _ _ _).symm

end RadialMajorant

/-! ### 4. Isotropic Dilation Invariance and Cauchy/Poisson-Type Radial Profiles -/

section RescalingAndCauchy

/-- Mass-preserving isotropic rescaling `ψ_ε(x) = ε⁻ⁿ ψ(ε⁻¹ • x)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def radialKernelRescale (n : ℕ) (ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (ε⁻¹ ^ n) * ψ (ε⁻¹ • x)

/-- Definitional unfolding of `MeasureTheory.radialKernelRescale`. -/
theorem radialKernelRescale_def (n : ℕ) (ε : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialKernelRescale n ε ψ x = ENNReal.ofReal (ε⁻¹ ^ n) * ψ (ε⁻¹ • x) := rfl

@[simp, grind =]
theorem radialKernelRescale_apply (n : ℕ) (ε : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialKernelRescale n ε ψ x = ENNReal.ofReal (ε⁻¹ ^ n) * ψ (ε⁻¹ • x) := rfl

/-- Positive isotropic dilation preserves the radial radially-nonincreasing property. -/
theorem IsRadialAntitone.radialKernelRescale {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hψ : IsRadialAntitone ψ) :
    IsRadialAntitone (radialKernelRescale n ε ψ) := by
  obtain ⟨η, hrad, hanti, hη⟩ := hψ
  refine ⟨fun r ↦ ENNReal.ofReal (ε⁻¹ ^ n) * η (ε⁻¹ * r), ?_, ?_, ?_⟩
  · intro x
    simp only [radialKernelRescale_apply, hrad (ε⁻¹ • x), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε)]
  · intro a ha b hb hab
    have hle := hanti (mul_nonneg (inv_nonneg.mpr hε.le) ha)
      (mul_nonneg (inv_nonneg.mpr hε.le) hb)
      (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hε.le))
    dsimp only
    gcongr
  · exact measurable_const.mul (hη.comp (measurable_const.mul measurable_id))

/-- Positive isotropic dilation preserves the total integral on `EuclideanSpace ℝ (Fin n)`. -/
theorem lintegral_radialKernelRescale {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x, radialKernelRescale n ε ψ x ∂volume = ∫⁻ x, ψ x ∂volume := by
  have hε_inv_ne : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero ε⁻¹ hε_inv_ne).toMeasurableEquiv
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin n), e x = ε⁻¹ • x := fun _ ↦ rfl
  have hmap : Measure.map e volume = ENNReal.ofReal (ε ^ n) • volume := by
    refine Measure.ext fun s _ ↦ ?_
    rw [MeasurableEquiv.map_apply, smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = ε • s := by
      ext x
      simp only [he_apply, Set.mem_preimage, Set.mem_smul_set]
      refine ⟨fun hx ↦ ⟨ε⁻¹ • x, hx, smul_inv_smul₀ hε.ne' x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      simpa [inv_smul_smul₀ hε.ne'] using hy
    rw [hpre, Measure.addHaar_smul, hfinrank, abs_of_pos (pow_pos hε n)]
  calc ∫⁻ x, radialKernelRescale n ε ψ x ∂volume
      = ENNReal.ofReal (ε⁻¹ ^ n) * ∫⁻ x, ψ (e x) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (ε⁻¹ ^ n) * ∫⁻ y, ψ y ∂(Measure.map e volume) := by
        rw [← e.measurableEmbedding.lintegral_map ψ]
    _ = ENNReal.ofReal (ε⁻¹ ^ n) * (ENNReal.ofReal (ε ^ n) * ∫⁻ y, ψ y ∂volume) := by
        rw [hmap, lintegral_smul_measure]
        rfl
    _ = (ENNReal.ofReal (ε⁻¹ ^ n) * ENNReal.ofReal (ε ^ n)) * ∫⁻ y, ψ y ∂volume :=
        (mul_assoc _ _ _).symm
    _ = ∫⁻ y, ψ y ∂volume := by
        rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hε.le) n), ← mul_pow,
          inv_mul_cancel₀ hε.ne', one_pow, ENNReal.ofReal_one, one_mul]

/-- The Cauchy/Poisson-type radial profile `(‖x‖ ^ 2 + K ^ 2) ^ (-((n : ℝ) + γ) / 2)` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def cauchyRadialProfile (n : ℕ) (K γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖x‖ ^ 2 + K ^ 2) ^ (-((n : ℝ) + γ) / 2))

/-- Definitional unfolding of `MeasureTheory.cauchyRadialProfile`. -/
theorem cauchyRadialProfile_def (n : ℕ) (K γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyRadialProfile n K γ x = ENNReal.ofReal ((‖x‖ ^ 2 + K ^ 2) ^ (-((n : ℝ) + γ) / 2)) := rfl

@[simp, grind =]
theorem cauchyRadialProfile_apply (n : ℕ) (K γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyRadialProfile n K γ x = ENNReal.ofReal ((‖x‖ ^ 2 + K ^ 2) ^ (-((n : ℝ) + γ) / 2)) := rfl

/-- For `K > 0` and `(n : ℝ) + γ ≥ 0`, `cauchyRadialProfile n K γ` is radial and radially
nonincreasing. -/
theorem isRadialAntitone_cauchyRadialProfile (n : ℕ) {K γ : ℝ} (hK : 0 < K)
    (hγ : 0 ≤ (n : ℝ) + γ) :
    IsRadialAntitone (cauchyRadialProfile n K γ) := by
  refine ⟨fun r ↦ ENNReal.ofReal ((r ^ 2 + K ^ 2) ^ (-((n : ℝ) + γ) / 2)),
    fun _ ↦ rfl, ?_, ?_⟩
  · intro a ha b hb hab
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · gcongr
    · linarith
  · refine ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable ?_)
    exact Continuous.rpow_const (by fun_prop) fun r ↦ Or.inl (by positivity)

private theorem lintegral_oneDim_cauchy_lt_top {c p : ℝ} (hc : 0 < c) (hp : 1 < p) :
    ∫⁻ t : ℝ, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume < ∞ := by
  have hint_tail : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have htail_lt : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-p)) ∂volume < ∞ := by
    have hnn : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ t ^ (-p) := fun t ht ↦
      Real.rpow_nonneg (zero_le_one.trans ht.out.le) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
    exact ENNReal.ofReal_lt_top
  have hsplit : (Set.univ : Set ℝ) = Set.Iic (-1) ∪ (Set.Ioc (-1) 1 ∪ Set.Ioi 1) := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, true_iff]
    by_cases h1 : t ≤ -1
    · exact Or.inl h1
    · push Not at h1
      by_cases h2 : t ≤ 1
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · push Not at h2
        exact Or.inr (Or.inr h2)
  have h_Ioc :
      ∫⁻ t in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume < ∞ := by
    calc ∫⁻ t in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume
        ≤ ∫⁻ _ in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (c ^ (-p / 2)) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ENNReal.ofReal_le_ofReal ?_
          exact Real.rpow_le_rpow_of_nonpos hc (by linarith [sq_nonneg t]) (by linarith)
      _ = ENNReal.ofReal (c ^ (-p / 2)) * volume (Set.Ioc (-1 : ℝ) 1) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
  have h_Ioi :
      ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume < ∞ := by
    refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans_lt htail_lt
    have ht1 : 1 < t := ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    apply ENNReal.ofReal_le_ofReal
    calc (t ^ 2 + c) ^ (-p / 2)
        ≤ (t ^ (2 : ℕ)) ^ (-p / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht_pos) (by linarith) (by linarith)
      _ = (t ^ (2 : ℝ)) ^ (-p / 2) := by norm_num
      _ = t ^ (2 * (-p / 2)) := (Real.rpow_mul ht_pos.le 2 (-p / 2)).symm
      _ = t ^ (-p) := by ring_nf
  have h_Iic :
      ∫⁻ t in Set.Iic (-1 : ℝ), ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume < ∞ := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-1 : ℝ) = Set.Ici 1 := by
      ext t
      simp
    have hmap : Measure.map Neg.neg (volume.restrict (Set.Ici (1 : ℝ))) =
        volume.restrict (Set.Iic (-1 : ℝ)) := by
      have hneg : Measure.map (Neg.neg : ℝ → ℝ) volume = volume := Measure.map_neg_eq_self volume
      conv_rhs => rw [← hneg]
      rw [Measure.restrict_map measurable_neg measurableSet_Iic, hpre]
    have hmeas_g : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2))) := by
      refine ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable ?_)
      exact Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity)
    rw [← hmap, lintegral_map' hmeas_g.aemeasurable measurable_neg.aemeasurable]
    have heven : ∀ t : ℝ, ENNReal.ofReal (((-t) ^ 2 + c) ^ (-p / 2)) =
        ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) := fun t ↦ by simp
    simp_rw [heven]
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact h_Ioi
  calc ∫⁻ t : ℝ, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume
      = ∫⁻ t in Set.univ, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume :=
        (setLIntegral_univ _).symm
    _ = ∫⁻ t in Set.Iic (-1) ∪ (Set.Ioc (-1) 1 ∪ Set.Ioi 1),
          ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume := by rw [hsplit]
    _ ≤ ∫⁻ t in Set.Iic (-1), ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume +
          (∫⁻ t in Set.Ioc (-1) 1, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume +
            ∫⁻ t in Set.Ioi 1, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume) :=
        (lintegral_union_le _ _ _).trans
          (add_le_add_right (lintegral_union_le _ _ _) _)
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨h_Iic, ENNReal.add_lt_top.mpr ⟨h_Ioc, h_Ioi⟩⟩

private theorem lintegral_fin_prod_volume {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∀ n : ℕ, ∫⁻ y : Fin n → ℝ, ∏ i : Fin n, φ (y i) ∂volume =
      ∏ _i : Fin n, ∫⁻ t : ℝ, φ t ∂volume
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [lintegral_const]
    change (1 : ℝ≥0∞) * (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    simp
  | n + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hrewrite :
        ∫⁻ y : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), φ (y i) ∂volume =
          ∫⁻ y : Fin (n + 1) → ℝ,
            (fun p : ℝ × (Fin n → ℝ) ↦ φ p.1 * ∏ j : Fin n, φ (p.2 j)) (e y) ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
    have hprod_meas : Measurable (fun z : Fin n → ℝ ↦ ∏ j : Fin n, φ (z j)) :=
      Finset.measurable_prod _ fun j _ ↦ hφ.comp (measurable_pi_apply j)
    have hmeas_pair :
        Measurable (fun p : ℝ × (Fin n → ℝ) ↦ φ p.1 * ∏ j : Fin n, φ (p.2 j)) :=
      (hφ.comp measurable_fst).mul (hprod_meas.comp measurable_snd)
    have hemb := hmp.lintegral_comp_emb
      (f := fun p : ℝ × (Fin n → ℝ) ↦ φ p.1 * ∏ j : Fin n, φ (p.2 j)) e.measurableEmbedding
    rw [hrewrite, hemb, Measure.volume_eq_prod, lintegral_prod _ hmeas_pair.aemeasurable]
    simp_rw [lintegral_const_mul _ hprod_meas]
    rw [lintegral_mul_const _ hφ, lintegral_fin_prod_volume hφ n, Fin.prod_univ_succ]

/-- For `K > 0` and `γ > 0`, `cauchyRadialProfile n K γ` is integrable on
`EuclideanSpace ℝ (Fin n)`. -/
theorem lintegral_cauchyRadialProfile_lt_top (n : ℕ) {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ) :
    ∫⁻ x, cauchyRadialProfile n K γ x ∂volume < ∞ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = Metric.closedBall 0 1 := by
      ext x
      simp [Subsingleton.elim x 0]
    have hfin : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) < ∞ := by
      rw [huniv]
      exact measure_closedBall_lt_top
    calc ∫⁻ x, cauchyRadialProfile 0 K γ x ∂volume
        = ∫⁻ _ : EuclideanSpace ℝ (Fin 0),
            ENNReal.ofReal ((K ^ 2) ^ (-γ / 2)) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          simp [cauchyRadialProfile_apply, Subsingleton.elim x 0]
      _ = ENNReal.ofReal ((K ^ 2) ^ (-γ / 2)) *
            volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · let m : ℝ := (n : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr hn
    have hm_ge_one : 1 ≤ m := Nat.one_le_cast.mpr hn
    let c : ℝ := K ^ 2 / m
    have hc_pos : 0 < c := div_pos (sq_pos_of_pos hK) hm_pos
    let p : ℝ := 1 + γ / m
    have hp_gt_one : 1 < p := by
      have : 0 < γ / m := div_pos hγ hm_pos
      linarith
    have hptwise : ∀ x : EuclideanSpace ℝ (Fin n),
        cauchyRadialProfile n K γ x ≤
          ∏ i : Fin n, ENNReal.ofReal ((x.ofLp i ^ 2 + c) ^ (-p / 2)) := by
      intro x
      rw [cauchyRadialProfile_apply]
      have hnorm_sq : ‖x‖ ^ 2 + K ^ 2 = ∑ i : Fin n, (x.ofLp i ^ 2 + c) := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        · simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [m]
          field_simp [hm_pos.ne']
      have hamgm : ∏ i : Fin n, (x.ofLp i ^ 2 + c) ^ (1 / m) ≤ ‖x‖ ^ 2 + K ^ 2 := by
        calc ∏ i : Fin n, (x.ofLp i ^ 2 + c) ^ (1 / m)
            ≤ ∑ i : Fin n, (1 / m) * (x.ofLp i ^ 2 + c) := by
              refine Real.geom_mean_le_arith_mean_weighted Finset.univ
                (fun _ ↦ 1 / m) (fun i ↦ x.ofLp i ^ 2 + c)
                (fun _ _ ↦ by positivity) ?_ (fun _ _ ↦ by positivity)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [m]
              field_simp [hm_pos.ne']
          _ = (1 / m) * ∑ i : Fin n, (x.ofLp i ^ 2 + c) := (Finset.mul_sum _ _ _).symm
          _ = (‖x‖ ^ 2 + K ^ 2) / m := by rw [← hnorm_sq, one_div, inv_mul_eq_div]
          _ ≤ ‖x‖ ^ 2 + K ^ 2 := div_le_self (by positivity) hm_ge_one
      have hprod_pos : 0 < ∏ i : Fin n, (x.ofLp i ^ 2 + c) ^ (1 / m) :=
        Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by positivity) _
      have hrpow_le : (‖x‖ ^ 2 + K ^ 2) ^ (-(m + γ) / 2) ≤
          ∏ i : Fin n, (x.ofLp i ^ 2 + c) ^ (-p / 2) := by
        calc (‖x‖ ^ 2 + K ^ 2) ^ (-(m + γ) / 2)
            ≤ (∏ i : Fin n, (x.ofLp i ^ 2 + c) ^ (1 / m)) ^ (-(m + γ) / 2) :=
              Real.rpow_le_rpow_of_nonpos hprod_pos hamgm (by linarith)
          _ = ∏ i : Fin n, ((x.ofLp i ^ 2 + c) ^ (1 / m)) ^ (-(m + γ) / 2) :=
              (Real.finsetProd_rpow Finset.univ _
                (fun i _ ↦ Real.rpow_nonneg (by positivity) _) (-(m + γ) / 2)).symm
          _ = ∏ i : Fin n, (x.ofLp i ^ 2 + c) ^ (-p / 2) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← Real.rpow_mul (by positivity)]
              congr 1
              dsimp only [p]
              field_simp [hm_pos.ne']
      calc ENNReal.ofReal ((‖x‖ ^ 2 + K ^ 2) ^ (-((n : ℝ) + γ) / 2))
          ≤ ENNReal.ofReal (∏ i : Fin n, (x.ofLp i ^ 2 + c) ^ (-p / 2)) :=
            ENNReal.ofReal_le_ofReal hrpow_le
        _ = ∏ i : Fin n, ENNReal.ofReal ((x.ofLp i ^ 2 + c) ^ (-p / 2)) :=
            ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
    have hφ_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2))) := by
      refine ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable ?_)
      exact Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity)
    have hprod_int :
        ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ∏ i : Fin n, ENNReal.ofReal ((x.ofLp i ^ 2 + c) ^ (-p / 2)) ∂volume =
            ∏ _i : Fin n, ∫⁻ t : ℝ, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume := by
      have hemb := hmp.lintegral_comp_emb
        (f := fun y : Fin n → ℝ ↦ ∏ i : Fin n, ENNReal.ofReal ((y i ^ 2 + c) ^ (-p / 2)))
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      exact hemb.trans (lintegral_fin_prod_volume hφ_meas n)
    calc ∫⁻ x, cauchyRadialProfile n K γ x ∂volume
        ≤ ∫⁻ x, ∏ i : Fin n, ENNReal.ofReal ((x.ofLp i ^ 2 + c) ^ (-p / 2)) ∂volume :=
          lintegral_mono hptwise
      _ = ∏ _i : Fin n, ∫⁻ t : ℝ, ENNReal.ofReal ((t ^ 2 + c) ^ (-p / 2)) ∂volume := hprod_int
      _ < ∞ := ENNReal.prod_lt_top fun _ _ ↦ lintegral_oneDim_cauchy_lt_top hc_pos hp_gt_one

end RescalingAndCauchy

/-! ### 5. Sharpness Counterexample for Non-Monotone Radial Kernels -/

section Sharpness

/-- The symmetric one-dimensional annulus indicator `1_{[-2, -1] ∪ [1, 2]}` is radial and even,
yet fails to be radially nonincreasing. -/
theorem not_isRadialAntitone_unitAnnulus :
    ¬ IsRadialAntitone
      ((Set.Icc (1 : ℝ) 2 ∪ Set.Icc (-2 : ℝ) (-1)).indicator (1 : ℝ → ℝ≥0∞)) := by
  rintro ⟨η, hrad, hanti, -⟩
  have h0 : η 0 = 0 := by
    have := hrad 0
    simp at this
    exact this.symm
  have h1 : η 1 = 1 := by
    have := hrad 1
    simp at this
    exact this.symm
  have hle : η 1 ≤ η 0 := hanti le_rfl zero_le_one zero_le_one
  rw [h0, h1] at hle
  exact not_lt_of_ge hle zero_lt_one

/-- Radiality and integrability alone do not suffice for Stein's maximal majorant inequality:
for the radial shell `ψ = 1_{[-2, -1] ∪ [1, 2]}` on `ℝ` and `f = 1_{B(3/2, 1/4)}`, the convolution
at `0` strictly exceeds `(∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume f 0`. -/
theorem exists_strict_lt_lintegral_unitAnnulus_mul :
    ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
      (∫⁻ z, (Set.Icc (1 : ℝ) 2 ∪ Set.Icc (-2 : ℝ) (-1)).indicator (1 : ℝ → ℝ≥0∞) z ∂volume) *
        TauCeti.maximalFunction volume f 0 <
      ∫⁻ y, (Set.Icc (1 : ℝ) 2 ∪ Set.Icc (-2 : ℝ) (-1)).indicator (1 : ℝ → ℝ≥0∞) (0 - y) *
        f y ∂volume := by
  let ψ : ℝ → ℝ≥0∞ := (Set.Icc (1 : ℝ) 2 ∪ Set.Icc (-2 : ℝ) (-1)).indicator 1
  let B : Set ℝ := Metric.ball (3 / 2 : ℝ) (1 / 4 : ℝ)
  let f : ℝ → ℝ≥0∞ := B.indicator 1
  refine ⟨f, (measurable_const.indicator measurableSet_ball).aemeasurable, ?_⟩
  have hψ_meas : MeasurableSet (Set.Icc (1 : ℝ) 2 ∪ Set.Icc (-2 : ℝ) (-1)) :=
    measurableSet_Icc.union measurableSet_Icc
  have hψ_disj : Disjoint (Set.Icc (1 : ℝ) 2) (Set.Icc (-2 : ℝ) (-1)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_Icc] at hx1 hx2
    linarith
  have hψ_int : ∫⁻ z, ψ z ∂volume = 2 := by
    simp only [ψ, lintegral_indicator_one hψ_meas, measure_union hψ_disj measurableSet_Icc,
      Real.volume_Icc]
    norm_num
  have hf_int : ∫⁻ y, f y ∂volume = 1 / 2 := by
    simp only [f, B, lintegral_indicator_one measurableSet_ball, Real.volume_ball]
    have hhalf_real : (2 : ℝ) * (1 / 4) = ((2 : ℝ≥0)⁻¹ : ℝ≥0) := by norm_num
    rw [hhalf_real, ENNReal.ofReal_coe_nnreal]
    simp [one_div]
  have hmax_le : TauCeti.maximalFunction volume f 0 ≤ 1 / 5 := by
    refine TauCeti.maximalFunction_le fun r hr ↦ ?_
    rcases le_or_gt r (5 / 4 : ℝ) with hr_le | hr_gt
    · have hdisj : Disjoint (Metric.ball (0 : ℝ) r) B := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy1
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy2
        linarith
      have hzero : ∫⁻ y in Metric.ball (0 : ℝ) r, ‖f y‖ₑ ∂volume = 0 := by
        have hnorm : (∫⁻ y in Metric.ball (0 : ℝ) r, ‖f y‖ₑ ∂volume) =
            ∫⁻ y in Metric.ball (0 : ℝ) r, f y ∂volume := rfl
        rw [hnorm]
        dsimp only [f]
        rw [setLIntegral_indicator measurableSet_ball, Set.inter_comm B (Metric.ball (0 : ℝ) r),
          hdisj.inter_eq, setLIntegral_measure_zero _ _ measure_empty]
      rw [setLAverage_eq, hzero, ENNReal.zero_div]
      exact bot_le
    · have hnum : ∫⁻ y in Metric.ball (0 : ℝ) r, ‖f y‖ₑ ∂volume ≤ 1 / 2 := by
        have hnorm : (∫⁻ y in Metric.ball (0 : ℝ) r, ‖f y‖ₑ ∂volume) =
            ∫⁻ y in Metric.ball (0 : ℝ) r, f y ∂volume := rfl
        rw [hnorm]
        exact (setLIntegral_le_lintegral _ _).trans hf_int.le
      have hden : (5 / 2 : ℝ≥0∞) ≤ volume (Metric.ball (0 : ℝ) r) := by
        rw [Real.volume_ball]
        have : (5 / 2 : ℝ) ≤ 2 * r := by linarith
        simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal this
      rw [setLAverage_eq]
      calc (∫⁻ y in Metric.ball (0 : ℝ) r, ‖f y‖ₑ ∂volume) / volume (Metric.ball (0 : ℝ) r)
          ≤ (1 / 2 : ℝ≥0∞) / (5 / 2 : ℝ≥0∞) :=
            ENNReal.div_le_div hnum hden
        _ = (1 * (2 : ℝ≥0∞)⁻¹) / (5 * (2 : ℝ≥0∞)⁻¹) := by simp [div_eq_mul_inv]
        _ = 1 / 5 := ENNReal.mul_div_mul_right 1 5 (by norm_num) (by norm_num)
  have hconv : ∫⁻ y, ψ (0 - y) * f y ∂volume = 1 / 2 := by
    have heq : ∀ y : ℝ, ψ (0 - y) * f y = f y := by
      intro y
      by_cases hy : y ∈ B
      · have hyB : |y - 3 / 2| < 1 / 4 := by
          simpa [B, Metric.mem_ball, Real.dist_eq] using hy
        rw [abs_lt] at hyB
        have hy_mem : -y ∈ Set.Icc (1 : ℝ) 2 ∪ Set.Icc (-2 : ℝ) (-1) := by
          right
          rw [Set.mem_Icc]
          constructor <;> linarith
        simp [ψ, f, hy, hy_mem]
      · simp [f, hy]
    simp_rw [heq]
    exact hf_int
  change (∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume f 0 <
    ∫⁻ y, ψ (0 - y) * f y ∂volume
  rw [hψ_int, hconv]
  have hlt_nn : ((2 : ℝ≥0) * 5⁻¹ : ℝ≥0) < 2⁻¹ := by norm_num
  have hlt_enn : (((2 : ℝ≥0) * 5⁻¹ : ℝ≥0) : ℝ≥0∞) < ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hlt_nn
  push_cast at hlt_enn
  calc 2 * TauCeti.maximalFunction volume f 0
      ≤ 2 * (1 / 5 : ℝ≥0∞) := by gcongr
    _ < 1 / 2 := by simpa [one_div] using hlt_enn

end Sharpness

end MeasureTheory
