module

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.Statistics.Nonparametric.HigherMoments

/-!
# Discrete $\ell^2$ Norm, Relative $\ell^2$ Error, and Sample-Statistics Bridges

Foundational discrete $\ell^2$ error functionals on arbitrary finite index sets
`{ι : Type*} [Fintype ι]` and cross-layer bridges connecting `NumericalAnalysis.meanGridValue` and
`NumericalAnalysis.rootMeanSquareError` (from
`PaperLib.NumericalAnalysis.Approximation.GridError`) to the canonical empirical statistics
`ProbabilityTheory.sampleMean`, `ProbabilityTheory.sampleVariance`, and
`ProbabilityTheory.sampleStdDev` (from `PaperLib.Statistics.Clustering.Standardization` and
`PaperLib.Statistics.Nonparametric.HigherMoments`).

## Main declarations

* **Discrete $\ell^2$ grid norm**: `NumericalAnalysis.l2GridNorm`,
  `NumericalAnalysis.l2GridNorm_def`, `NumericalAnalysis.l2GridNorm_eq_norm_euclideanSpace`,
  `NumericalAnalysis.l2GridNorm_nonneg`, `NumericalAnalysis.l2GridNorm_sq`,
  `NumericalAnalysis.l2GridNorm_zero`, `NumericalAnalysis.l2GridNorm_neg`,
  `NumericalAnalysis.l2GridNorm_sub_comm`, `NumericalAnalysis.l2GridNorm_smul`,
  `NumericalAnalysis.l2GridNorm_const_mul`, `NumericalAnalysis.l2GridNorm_eq_zero_iff`,
  `NumericalAnalysis.l2GridNorm_pos_iff`, `NumericalAnalysis.l2GridNorm_add_le`,
  `NumericalAnalysis.abs_l2GridNorm_sub_le`,
  `NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card`.
* **Relative $\ell^2$ error**: `NumericalAnalysis.relativeL2Error`,
  `NumericalAnalysis.relativeL2Error_def`, `NumericalAnalysis.relativeL2Error_nonneg`,
  `NumericalAnalysis.relativeL2Error_self`, `NumericalAnalysis.relativeL2Error_zero_left`,
  `NumericalAnalysis.relativeL2Error_eq_zero_iff`, `NumericalAnalysis.relativeL2Error_pos_iff`,
  `NumericalAnalysis.relativeL2Error_smul`, `NumericalAnalysis.relativeL2Error_const_mul`,
  `NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div`,
  `NumericalAnalysis.l2GridNorm_sub_eq_relativeL2Error_mul`,
  `NumericalAnalysis.relativeL2Error_triangle_le`,
  `NumericalAnalysis.abs_l2GridNorm_sub_div_le_relativeL2Error`.
* **Sample-statistics bridges**: `NumericalAnalysis.meanGridValue_eq_sampleMean`,
  `NumericalAnalysis.sampleVariance_eq_meanGridValue_sq_sub_sq`,
  `NumericalAnalysis.sampleStdDev_eq_rootMeanSquareError_const`.
* **Non-vacuity & sharpness witnesses**: `NumericalAnalysis.relativeL2Error_finTwo_pos_witness`,
  `NumericalAnalysis.relativeL2Error_finTwo_zero_ref_witness`.
-/

@[expose] public section

namespace NumericalAnalysis

section L2GridNorm

variable {ι : Type*} [Fintype ι]

/-- Discrete Euclidean $\ell^2$ norm `√(∑ i, (u i) ^ 2)` of a real-valued profile `u` on a finite
grid. -/
noncomputable def l2GridNorm (u : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, (u i) ^ 2)

/-- Definitional expansion of `NumericalAnalysis.l2GridNorm`. -/
theorem l2GridNorm_def (u : ι → ℝ) :
    l2GridNorm u = Real.sqrt (∑ i, (u i) ^ 2) := rfl

/-- Bridge between `l2GridNorm` and the canonical `EuclideanSpace ℝ ι` (`PiLp 2`) norm. -/
theorem l2GridNorm_eq_norm_euclideanSpace (u : ι → ℝ) :
    l2GridNorm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ := by
  rw [l2GridNorm_def, EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- The discrete $\ell^2$ grid norm is always nonnegative. -/
theorem l2GridNorm_nonneg (u : ι → ℝ) : 0 ≤ l2GridNorm u :=
  Real.sqrt_nonneg _

/-- Exact squared-norm identity for `l2GridNorm`. -/
@[simp, grind =]
theorem l2GridNorm_sq (u : ι → ℝ) : l2GridNorm u ^ 2 = ∑ i, (u i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The zero profile has zero discrete $\ell^2$ grid norm. -/
@[simp, grind =]
theorem l2GridNorm_zero : l2GridNorm (0 : ι → ℝ) = 0 := by
  simp [l2GridNorm_def]

/-- Sign invariance of `l2GridNorm`. -/
@[simp, grind =]
theorem l2GridNorm_neg (u : ι → ℝ) : l2GridNorm (-u) = l2GridNorm u := by
  rw [l2GridNorm_eq_norm_euclideanSpace, l2GridNorm_eq_norm_euclideanSpace]
  simp

/-- Symmetry of the discrete $\ell^2$ distance `l2GridNorm (u - v)`. -/
theorem l2GridNorm_sub_comm (u v : ι → ℝ) : l2GridNorm (u - v) = l2GridNorm (v - u) := by
  rw [← l2GridNorm_neg (u - v), neg_sub]

/-- Positive homogeneity of `l2GridNorm` under scalar multiplication. -/
@[simp, grind =]
theorem l2GridNorm_smul (c : ℝ) (u : ι → ℝ) : l2GridNorm (c • u) = |c| * l2GridNorm u := by
  rw [l2GridNorm_eq_norm_euclideanSpace, l2GridNorm_eq_norm_euclideanSpace]
  simpa [Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 u : EuclideanSpace ℝ ι)

/-- Pointwise scalar-multiplication form of `l2GridNorm_smul`. -/
theorem l2GridNorm_const_mul (c : ℝ) (u : ι → ℝ) :
    l2GridNorm (fun i ↦ c * u i) = |c| * l2GridNorm u :=
  l2GridNorm_smul c u

/-- Definiteness of `l2GridNorm`: it vanishes if and only if `u = 0`. -/
theorem l2GridNorm_eq_zero_iff (u : ι → ℝ) : l2GridNorm u = 0 ↔ u = 0 := by
  rw [l2GridNorm_eq_norm_euclideanSpace, norm_eq_zero]
  constructor
  · intro h
    ext i
    exact congrFun (congrArg WithLp.ofLp h) i
  · intro h
    subst h
    rfl

/-- Strict positivity of `l2GridNorm`: it is positive if and only if `u ≠ 0`. -/
theorem l2GridNorm_pos_iff (u : ι → ℝ) : 0 < l2GridNorm u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ hu ↦ hne ((l2GridNorm_eq_zero_iff u).mpr hu).symm,
    fun hne ↦ ⟨l2GridNorm_nonneg u, fun h0 ↦ hne ((l2GridNorm_eq_zero_iff u).mp h0.symm)⟩⟩

/-- Triangle inequality for `l2GridNorm`, proved via `EuclideanSpace ℝ ι`. -/
theorem l2GridNorm_add_le (u v : ι → ℝ) : l2GridNorm (u + v) ≤ l2GridNorm u + l2GridNorm v := by
  rw [l2GridNorm_eq_norm_euclideanSpace, l2GridNorm_eq_norm_euclideanSpace,
    l2GridNorm_eq_norm_euclideanSpace]
  simpa using norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ ι)
    (WithLp.toLp 2 v : EuclideanSpace ℝ ι)

/-- Reverse triangle inequality for `l2GridNorm`. -/
theorem abs_l2GridNorm_sub_le (u v : ι → ℝ) :
    |l2GridNorm u - l2GridNorm v| ≤ l2GridNorm (u - v) := by
  rw [l2GridNorm_eq_norm_euclideanSpace, l2GridNorm_eq_norm_euclideanSpace,
    l2GridNorm_eq_norm_euclideanSpace]
  simpa using abs_norm_sub_norm_le (WithLp.toLp 2 u : EuclideanSpace ℝ ι)
    (WithLp.toLp 2 v : EuclideanSpace ℝ ι)

/-- Exact bridge between `rootMeanSquareError` and `l2GridNorm` on a finite grid:
`rootMeanSquareError uHat u = l2GridNorm (u - uHat) / √|ι|`. -/
theorem rootMeanSquareError_eq_l2GridNorm_div_sqrt_card (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u = l2GridNorm (u - uHat) / Real.sqrt (Fintype.card ι : ℝ) := by
  rw [rootMeanSquareError_def, l2GridNorm_def,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring

end L2GridNorm

section RelativeL2Error

variable {ι : Type*} [Fintype ι]

/-- Relative discrete $\ell^2$ error `l2GridNorm (u - uHat) / l2GridNorm u` of an approximation
`uHat` against a reference profile `u`. Meaningful relative normalization requires a nonzero
reference profile (`u ≠ 0`); at `u = 0`, real division totalizes to `0`. -/
noncomputable def relativeL2Error (u uHat : ι → ℝ) : ℝ :=
  l2GridNorm (u - uHat) / l2GridNorm u

/-- Definitional expansion of `NumericalAnalysis.relativeL2Error`. -/
theorem relativeL2Error_def (u uHat : ι → ℝ) :
    relativeL2Error u uHat = l2GridNorm (u - uHat) / l2GridNorm u := rfl

/-- The relative discrete $\ell^2$ error is always nonnegative. -/
theorem relativeL2Error_nonneg (u uHat : ι → ℝ) : 0 ≤ relativeL2Error u uHat :=
  div_nonneg (l2GridNorm_nonneg _) (l2GridNorm_nonneg _)

/-- Reflexivity: the relative $\ell^2$ error of a profile against itself vanishes. -/
@[simp, grind =]
theorem relativeL2Error_self (u : ι → ℝ) : relativeL2Error u u = 0 := by
  rw [relativeL2Error_def, sub_self, l2GridNorm_zero, zero_div]

/-- Degenerate totalized-division behavior: when the reference profile is `0`, `relativeL2Error`
evaluates to `0` regardless of `uHat`. -/
@[simp, grind =]
theorem relativeL2Error_zero_left (uHat : ι → ℝ) : relativeL2Error (0 : ι → ℝ) uHat = 0 := by
  rw [relativeL2Error_def, l2GridNorm_zero, div_zero]

/-- On a nonzero reference profile (`u ≠ 0`), `relativeL2Error u uHat` vanishes if and only if
`uHat = u`. -/
theorem relativeL2Error_eq_zero_iff {u uHat : ι → ℝ} (hu : u ≠ 0) :
    relativeL2Error u uHat = 0 ↔ uHat = u := by
  have hpos : 0 < l2GridNorm u := (l2GridNorm_pos_iff u).mpr hu
  rw [relativeL2Error_def, div_eq_zero_iff, or_iff_left hpos.ne', l2GridNorm_eq_zero_iff,
    sub_eq_zero, eq_comm]

/-- On a nonzero reference profile (`u ≠ 0`), `relativeL2Error u uHat` is strictly positive if and
only if `uHat ≠ u`. -/
theorem relativeL2Error_pos_iff {u uHat : ι → ℝ} (hu : u ≠ 0) :
    0 < relativeL2Error u uHat ↔ uHat ≠ u := by
  have hpos : 0 < l2GridNorm u := (l2GridNorm_pos_iff u).mpr hu
  rw [relativeL2Error_def, div_pos_iff_of_pos_right hpos, l2GridNorm_pos_iff, sub_ne_zero, ne_comm]

/-- Scale invariance of `relativeL2Error` under simultaneous multiplication by any nonzero scalar
`c ≠ 0`. -/
theorem relativeL2Error_smul {c : ℝ} (hc : c ≠ 0) (u uHat : ι → ℝ) :
    relativeL2Error (c • u) (c • uHat) = relativeL2Error u uHat := by
  rw [relativeL2Error_def, ← smul_sub, l2GridNorm_smul, l2GridNorm_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← relativeL2Error_def]

/-- Pointwise scalar-multiplication form of `relativeL2Error_smul`. -/
theorem relativeL2Error_const_mul {c : ℝ} (hc : c ≠ 0) (u uHat : ι → ℝ) :
    relativeL2Error (fun i ↦ c * u i) (fun i ↦ c * uHat i) = relativeL2Error u uHat :=
  relativeL2Error_smul hc u uHat

/-- Equivalence between `relativeL2Error` and the ratio of `rootMeanSquareError` to reference
root-mean-square magnitude on any finite nonempty grid. -/
theorem relativeL2Error_eq_rootMeanSquareError_div [Nonempty ι] (u uHat : ι → ℝ) :
    relativeL2Error u uHat = rootMeanSquareError uHat u / rootMeanSquareError u 0 := by
  have hsqrt : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  rw [rootMeanSquareError_eq_l2GridNorm_div_sqrt_card,
    rootMeanSquareError_eq_l2GridNorm_div_sqrt_card, zero_sub, l2GridNorm_neg,
    div_div_div_cancel_right₀ hsqrt, relativeL2Error_def]

/-- Exact absolute $\ell^2$ error recovery from `relativeL2Error` on a nonzero reference profile. -/
theorem l2GridNorm_sub_eq_relativeL2Error_mul {u uHat : ι → ℝ} (hu : u ≠ 0) :
    l2GridNorm (u - uHat) = relativeL2Error u uHat * l2GridNorm u := by
  have hpos : 0 < l2GridNorm u := (l2GridNorm_pos_iff u).mpr hu
  rw [relativeL2Error_def, div_mul_cancel₀ _ hpos.ne']

/-- Triangle-type error splitting relative to a fixed nonzero reference profile `u`. -/
theorem relativeL2Error_triangle_le {u : ι → ℝ} (hu : u ≠ 0) (v w : ι → ℝ) :
    relativeL2Error u w ≤ relativeL2Error u v + l2GridNorm (v - w) / l2GridNorm u := by
  have hpos : 0 < l2GridNorm u := (l2GridNorm_pos_iff u).mpr hu
  rw [relativeL2Error_def, relativeL2Error_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc l2GridNorm (u - w)
      = l2GridNorm ((u - v) + (v - w)) := by congr 1; abel
    _ ≤ l2GridNorm (u - v) + l2GridNorm (v - w) := l2GridNorm_add_le _ _

/-- Relative norm-magnitude distortion bound (reverse triangle inequality for `relativeL2Error`). -/
theorem abs_l2GridNorm_sub_div_le_relativeL2Error (u uHat : ι → ℝ) :
    |l2GridNorm uHat - l2GridNorm u| / l2GridNorm u ≤ relativeL2Error u uHat := by
  rw [relativeL2Error_def]
  refine div_le_div_of_nonneg_right ?_ (l2GridNorm_nonneg u)
  rw [l2GridNorm_sub_comm]
  exact abs_l2GridNorm_sub_le uHat u

end RelativeL2Error

section SampleStatisticsBridges

variable {S : Type*} [Fintype S]

/-- Bridge identifying the arithmetic grid mean `NumericalAnalysis.meanGridValue` with the
canonical empirical sample mean `ProbabilityTheory.sampleMean`. -/
theorem meanGridValue_eq_sampleMean (x : S → ℝ) :
    meanGridValue x = ProbabilityTheory.sampleMean x := by
  rw [meanGridValue_def, ProbabilityTheory.sampleMean_apply]

/-- Parallel-axis (König–Huygens) identity: the canonical empirical sample variance
`ProbabilityTheory.sampleVariance` equals the grid mean of squares minus the square of the grid
mean. -/
theorem sampleVariance_eq_meanGridValue_sq_sub_sq (x : S → ℝ) :
    ProbabilityTheory.sampleVariance x =
      meanGridValue (fun s ↦ (x s) ^ 2) - (meanGridValue x) ^ 2 := by
  by_cases hne : Nonempty S
  · have hvar : ProbabilityTheory.sampleVariance x =
        meanGridValue (fun s ↦ (x s - meanGridValue x) ^ 2) := by
      rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
        meanGridValue_def, ← meanGridValue_eq_sampleMean]
    have hexpand : (fun s : S ↦ (x s - meanGridValue x) ^ 2) =
        (fun s ↦ (x s) ^ 2) - (2 * meanGridValue x) • x +
          (fun _ ↦ (meanGridValue x) ^ 2) := by
      ext s
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvar, hexpand, meanGridValue_add, meanGridValue_sub, meanGridValue_smul,
      meanGridValue_const]
    ring
  · have : IsEmpty S := not_nonempty_iff.mp hne
    rw [ProbabilityTheory.sampleVariance_of_isEmpty, meanGridValue_def, meanGridValue_def]
    simp

/-- Bridge to `rootMeanSquareError`: the canonical empirical standard deviation
`ProbabilityTheory.sampleStdDev` equals the RMSE between `x` and its constant grid-mean profile. -/
theorem sampleStdDev_eq_rootMeanSquareError_const (x : S → ℝ) :
    ProbabilityTheory.sampleStdDev x = rootMeanSquareError x (fun _ ↦ meanGridValue x) := by
  rw [ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, ← meanGridValue_eq_sampleMean,
    rootMeanSquareError_def]

end SampleStatisticsBridges

section Witnesses

private def finTwoRef : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2

private def finTwoApprox : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1

/-- Non-vacuity and exact-evaluation witness on `Fin 2`: a nonzero reference profile `u ≠ 0` and
approximation `uHat` with `relativeL2Error u uHat = 1 / 2 > 0`, together with exact empirical
mean `1` and standard deviation `1` of `u`. -/
theorem relativeL2Error_finTwo_pos_witness :
    ∃ u uHat : Fin 2 → ℝ,
      u ≠ 0 ∧
      relativeL2Error u uHat = 1 / 2 ∧
      0 < relativeL2Error u uHat ∧
      meanGridValue u = 1 ∧
      ProbabilityTheory.sampleStdDev u = 1 := by
  have hu : finTwoRef ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    norm_num [finTwoRef] at h1
  have hnorm_u : l2GridNorm finTwoRef = 2 := by
    rw [l2GridNorm_def, Fin.sum_univ_two]
    norm_num [finTwoRef]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_diff : l2GridNorm (finTwoRef - finTwoApprox) = 1 := by
    rw [l2GridNorm_def, Fin.sum_univ_two]
    norm_num [finTwoRef, finTwoApprox]
  have hmean : meanGridValue finTwoRef = 1 := by
    rw [meanGridValue_def, Fin.sum_univ_two]
    norm_num [finTwoRef]
  have hstd : ProbabilityTheory.sampleStdDev finTwoRef = 1 := by
    rw [ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_def, ← meanGridValue_eq_sampleMean, hmean,
      Fin.sum_univ_two]
    norm_num [finTwoRef]
  refine ⟨finTwoRef, finTwoApprox, hu, ?_, ?_, hmean, hstd⟩
  · rw [relativeL2Error_def, hnorm_diff, hnorm_u]
  · rw [relativeL2Error_def, hnorm_diff, hnorm_u]; norm_num

/-- Degenerate zero-reference sharpness witness on `Fin 2`: when `u = 0` and `uHat ≠ 0`,
`0 < l2GridNorm (u - uHat)` yet `relativeL2Error u uHat = 0` under totalized division, showing
the necessity of the `u ≠ 0` guard in definiteness and recovery lemmas. -/
theorem relativeL2Error_finTwo_zero_ref_witness :
    ∃ uHat : Fin 2 → ℝ,
      uHat ≠ 0 ∧
      0 < l2GridNorm ((0 : Fin 2 → ℝ) - uHat) ∧
      relativeL2Error (0 : Fin 2 → ℝ) uHat = 0 := by
  have hne : finTwoApprox ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    norm_num [finTwoApprox] at h1
  refine ⟨finTwoApprox, hne, ?_, relativeL2Error_zero_left finTwoApprox⟩
  rw [zero_sub, l2GridNorm_neg]
  exact (l2GridNorm_pos_iff finTwoApprox).mpr hne

end Witnesses

end NumericalAnalysis
