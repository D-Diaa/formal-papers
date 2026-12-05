module

public import PaperLib.Analysis.MetricMeasure.QuasiMetric
public import PaperLib.Analysis.InnerProductSpace.WeightedAnisotropicProduct.Dilation
public import PaperLib.Analysis.InnerProductSpace.WeightedAnisotropicProduct.Metric
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign

/-!
# Anisotropic $\beta$-Distance, Dilations, and Ball Geometry

Foundational geometry of the non-isotropic $\beta$-distance
$|x - y|_\beta = \bigl(\sum_{k=1}^n |x_k - y_k|^{1/\beta_k}\bigr)^{|\beta|/n}$ on
`EuclideanSpace ℝ (Fin n)` for coordinate weights $\beta_k \ge 1/2$, bridging it to
`PaperLib.Metric.weightedAnisotropicDist`, `PaperLib.NormedSpace.anisotropicDilate`, and
`MeasureTheory.QuasiMetric`.

## Main definitions

* `PaperLib.Metric.IsBetaWeight`, `PaperLib.Metric.isotropicBetaWeight`,
  `PaperLib.Metric.betaWeightSum`, `PaperLib.Metric.betaWeightAvg`,
  `PaperLib.Metric.betaScaleFactor`, `PaperLib.Metric.betaWeightMin`: admissible weight predicates,
  isotropic specialization, and aggregate weight parameters.
* `PaperLib.Metric.betaCoordSum`, `PaperLib.Metric.betaNorm`, `PaperLib.Metric.betaDist`:
  modular coordinate sum, anisotropic $\beta$-norm, and $\beta$-distance.
* `PaperLib.Metric.betaDilation`, `PaperLib.Metric.betaUnitDilation`,
  `PaperLib.Metric.betaUnitDilationCLE`: raw and normalized anisotropic dilations and their
  continuous linear automorphisms.
* `PaperLib.Metric.betaTriangleConst`, `PaperLib.Metric.betaTriangleConstUnswapped`:
  quasi-triangle constants.
* `PaperLib.Metric.betaSignedSphericalMap`, `PaperLib.Metric.betaSphericalMap`: signed and
  nonnegative-orthant $\beta$-spherical coordinates.
* `PaperLib.Metric.betaBall`, `PaperLib.Metric.betaClosedBall`: open and closed $\beta$-balls.

## Main results

* `PaperLib.Metric.betaCoordSum_sub_eq_weightedAnisotropicDist`,
  `PaperLib.Metric.betaNorm_isotropic`, `PaperLib.Metric.betaDist_isotropic`: bridges to
  weighted anisotropic distances and the Euclidean specialization.
* `PaperLib.Metric.betaNorm_betaDilation`, `PaperLib.Metric.betaNorm_betaUnitDilation`:
  dilation homogeneity laws.
* `PaperLib.Metric.betaNorm_add_le`, `PaperLib.Metric.betaDist_triangle`,
  `PaperLib.Metric.isQuasiMetric_betaDist`,
  `PaperLib.Metric.betaNorm_add_le_unswapped_of_avg_le_one`,
  `PaperLib.Metric.betaDist_unswapped_triangle_counterexample`: quasi-metric triangle inequality,
  valid regime for the unswapped power-tower constant, and refutation counterexample in
  $\mathbb{R}^2$.
* `PaperLib.Metric.betaNorm_betaSignedSphericalMap`, `PaperLib.Metric.betaNorm_betaSphericalMap`:
  $\beta$-spherical coordinate identities.
* `PaperLib.Metric.isCompact_betaClosedBall`, `PaperLib.Metric.exists_card_betaBall_half_cover`:
  compactness of closed $\beta$-balls and uniform finite half-radius covers.
* `PaperLib.Metric.exists_norm_equiv_betaNorm_of_const_weight`: explicit Euclidean norm
  equivalence for equal-weight $\beta$-norms.

## References

* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Universitext, Springer, 2001.
  DOI: 10.1007/978-1-4613-0131-8.
* D. Deng and Y. Han, *Harmonic Analysis on Spaces of Homogeneous Type*, Lecture Notes in
  Mathematics 1966, Springer, 2008. DOI: 10.1007/978-3-540-88745-4.
* R. A. Macías and C. Segovia, *Lipschitz functions on spaces of homogeneous type*, Adv. Math.
  33 (1979), no. 3, 257–270. DOI: 10.1016/0001-8708(79)90012-4.
* W. A. Wilson, *On Quasi-Metric Spaces*, Amer. J. Math. 53 (1931), no. 3, 675–684.
  DOI: 10.2307/2371174.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*, Colloq. Math.
  126 (2012), no. 1, 1–33. DOI: 10.4064/cm126-1-1.
-/

public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Metric

open _root_.Metric

/-! ### 1. Weight Predicates and Parameters (`\label{def:abd-weight-dist}`) -/

section WeightParams
variable {n : ℕ}

/-- A weight vector $\beta : \mathrm{Fin}\, n \to \mathbb{R}$ is a $\beta$-weight if
$\beta_k \ge 1/2$ for every coordinate $k$. -/
def IsBetaWeight (β : Fin n → ℝ) : Prop := ∀ k : Fin n, (1 / 2 : ℝ) ≤ β k

theorem isBetaWeight_def (β : Fin n → ℝ) : IsBetaWeight β = ∀ k, (1 / 2 : ℝ) ≤ β k := by rfl

@[grind =] theorem isBetaWeight_iff {β : Fin n → ℝ} :
    IsBetaWeight β ↔ ∀ k : Fin n, (1 / 2 : ℝ) ≤ β k := Iff.rfl

theorem IsBetaWeight.one_half_le {β : Fin n → ℝ} (hβ : IsBetaWeight β) (k : Fin n) :
    (1 / 2 : ℝ) ≤ β k := hβ k

theorem IsBetaWeight.pos {β : Fin n → ℝ} (hβ : IsBetaWeight β) (k : Fin n) :
    0 < β k := lt_of_lt_of_le (by norm_num) (hβ k)

theorem IsBetaWeight.ne_zero {β : Fin n → ℝ} (hβ : IsBetaWeight β) (k : Fin n) :
    β k ≠ 0 := (hβ.pos k).ne'

/-- The isotropic Euclidean weight $\beta_k = 1/2$ on $\mathrm{Fin}\, n$. -/
noncomputable def isotropicBetaWeight (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / 2

theorem isotropicBetaWeight_def (n : ℕ) : isotropicBetaWeight n = fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp, grind =] theorem isotropicBetaWeight_apply (n : ℕ) (k : Fin n) :
    isotropicBetaWeight n k = 1 / 2 := by rfl

theorem isBetaWeight_isotropic (n : ℕ) : IsBetaWeight (isotropicBetaWeight n) := fun _ ↦ le_rfl

/-- The total weight sum $|\beta| = \sum_k \beta_k$. -/
noncomputable def betaWeightSum (β : Fin n → ℝ) : ℝ := ∑ k : Fin n, β k

theorem betaWeightSum_def (β : Fin n → ℝ) : betaWeightSum β = ∑ k : Fin n, β k := by rfl

theorem half_natCast_le_betaWeightSum {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    (n : ℝ) / 2 ≤ betaWeightSum β :=
  calc (n : ℝ) / 2 = ∑ _k : Fin n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ k : Fin n, β k := Finset.sum_le_sum fun k _ ↦ hβ k

theorem betaWeightSum_nonneg {β : Fin n → ℝ} (hβ : IsBetaWeight β) : 0 ≤ betaWeightSum β :=
  le_trans (by positivity) (half_natCast_le_betaWeightSum hβ)

theorem betaWeightSum_pos [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    0 < betaWeightSum β :=
  lt_of_lt_of_le (half_pos (Nat.cast_pos.mpr (NeZero.pos n))) (half_natCast_le_betaWeightSum hβ)

@[simp] theorem betaWeightSum_isotropic (n : ℕ) :
    betaWeightSum (isotropicBetaWeight n) = (n : ℝ) / 2 := by
  simp [betaWeightSum_def, div_eq_mul_inv]

/-- The average coordinate weight $|\beta| / n$. -/
noncomputable def betaWeightAvg (β : Fin n → ℝ) : ℝ := betaWeightSum β / (n : ℝ)

theorem betaWeightAvg_def (β : Fin n → ℝ) : betaWeightAvg β = betaWeightSum β / (n : ℝ) := by rfl

theorem betaWeightAvg_nonneg {β : Fin n → ℝ} (hβ : IsBetaWeight β) : 0 ≤ betaWeightAvg β :=
  div_nonneg (betaWeightSum_nonneg hβ) (Nat.cast_nonneg n)

theorem one_half_le_betaWeightAvg [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    (1 / 2 : ℝ) ≤ betaWeightAvg β := by
  rw [betaWeightAvg_def, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
  linarith [half_natCast_le_betaWeightSum hβ]

theorem betaWeightAvg_pos [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    0 < betaWeightAvg β := lt_of_lt_of_le (by norm_num) (one_half_le_betaWeightAvg hβ)

@[simp] theorem betaWeightAvg_isotropic [NeZero n] :
    betaWeightAvg (isotropicBetaWeight n) = 1 / 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [betaWeightAvg_def, betaWeightSum_isotropic]; field_simp

/-- The anisotropic scaling factor $2 |\beta| / n$. -/
noncomputable def betaScaleFactor (β : Fin n → ℝ) : ℝ := 2 * betaWeightSum β / (n : ℝ)

theorem betaScaleFactor_def (β : Fin n → ℝ) :
    betaScaleFactor β = 2 * betaWeightSum β / (n : ℝ) := by rfl

theorem betaScaleFactor_eq_two_mul_betaWeightAvg (β : Fin n → ℝ) :
    betaScaleFactor β = 2 * betaWeightAvg β := by
  rw [betaScaleFactor_def, betaWeightAvg_def, mul_div_assoc]

theorem one_le_betaScaleFactor [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    1 ≤ betaScaleFactor β := by
  rw [betaScaleFactor_eq_two_mul_betaWeightAvg]; linarith [one_half_le_betaWeightAvg hβ]

theorem betaScaleFactor_pos [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    0 < betaScaleFactor β := lt_of_lt_of_le zero_lt_one (one_le_betaScaleFactor hβ)

@[simp] theorem betaScaleFactor_isotropic [NeZero n] :
    betaScaleFactor (isotropicBetaWeight n) = 1 := by
  rw [betaScaleFactor_eq_two_mul_betaWeightAvg, betaWeightAvg_isotropic]; norm_num

/-- The minimum coordinate weight $\beta_{\min} = \min_k \beta_k$ in positive dimension $n \ge 1$.
-/
noncomputable def betaWeightMin [NeZero n] (β : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty β

theorem betaWeightMin_def [NeZero n] (β : Fin n → ℝ) :
    betaWeightMin β = Finset.univ.inf' Finset.univ_nonempty β := by rfl

theorem betaWeightMin_le [NeZero n] (β : Fin n → ℝ) (k : Fin n) : betaWeightMin β ≤ β k :=
  Finset.inf'_le β (Finset.mem_univ k)

theorem le_betaWeightMin_iff [NeZero n] {β : Fin n → ℝ} {c : ℝ} :
    c ≤ betaWeightMin β ↔ ∀ k : Fin n, c ≤ β k := by simp [betaWeightMin_def, Finset.le_inf'_iff]

theorem one_half_le_betaWeightMin [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    (1 / 2 : ℝ) ≤ betaWeightMin β := le_betaWeightMin_iff.mpr hβ

theorem betaWeightMin_pos [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    0 < betaWeightMin β := lt_of_lt_of_le (by norm_num) (one_half_le_betaWeightMin hβ)

@[simp] theorem betaWeightMin_isotropic [NeZero n] :
    betaWeightMin (isotropicBetaWeight n) = 1 / 2 :=
  le_antisymm (betaWeightMin_le (isotropicBetaWeight n) 0)
    (one_half_le_betaWeightMin (isBetaWeight_isotropic n))

end WeightParams

/-! ### 2. Anisotropic $\beta$-Norm and $\beta$-Distance (`\label{def:abd-weight-dist}`) -/

section BetaNormDist
variable {n : ℕ}

/-- The modular coordinate sum $S_\beta(x) = \sum_{k=1}^n |x_k|^{1/\beta_k}$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def betaCoordSum (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, |x k| ^ (1 / β k)

theorem betaCoordSum_def (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaCoordSum β x = ∑ k : Fin n, |x k| ^ (1 / β k) := by rfl

theorem betaCoordSum_nonneg (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ betaCoordSum β x := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

@[simp] theorem betaCoordSum_zero {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    betaCoordSum β (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by simp [Real.zero_rpow (inv_ne_zero (hβ.ne_zero k))]

@[simp] theorem betaCoordSum_neg (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaCoordSum β (-x) = betaCoordSum β x := by simp [betaCoordSum_def]

theorem single_le_betaCoordSum (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |x k| ^ (1 / β k) ≤ betaCoordSum β x :=
  Finset.single_le_sum (f := fun j : Fin n ↦ |x j| ^ (1 / β j))
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ k)

/-- Separation characterization of `betaCoordSum` for a $\beta$-weight. -/
theorem betaCoordSum_eq_zero_iff {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {x : EuclideanSpace ℝ (Fin n)} : betaCoordSum β x = 0 ↔ x = 0 := by
  rw [betaCoordSum_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  refine ⟨fun h ↦ by ext k; exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _)
    (one_div_ne_zero (hβ.ne_zero k))).mp (h k (Finset.mem_univ k))),
    by rintro rfl k _; simp [Real.zero_rpow (inv_ne_zero (hβ.ne_zero k))]⟩

/-- Exact bridge between `betaCoordSum β (x - y)` and the weighted anisotropic $\ell^1$ product
distance `PaperLib.Metric.weightedAnisotropicDist`. -/
theorem betaCoordSum_sub_eq_weightedAnisotropicDist (β : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    betaCoordSum β (x - y) =
      PaperLib.Metric.weightedAnisotropicDist 1 (fun _ ↦ 1) (fun k ↦ (β k)⁻¹)
        x.ofLp y.ofLp := by
  rw [PaperLib.Metric.weightedAnisotropicDist_one (fun _ ↦ zero_le_one), betaCoordSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [one_mul, Real.dist_eq, one_div]; rfl

/-- Continuity of `betaCoordSum β` on `EuclideanSpace ℝ (Fin n)` for a $\beta$-weight. -/
@[fun_prop] theorem continuous_betaCoordSum {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    Continuous (betaCoordSum β) := by
  rw [show betaCoordSum β = fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, |x k| ^ (1 / β k) from
    funext (betaCoordSum_def β)]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).abs).rpow_const fun _ ↦
      Or.inr (one_div_pos.mpr (hβ.pos k)).le

/-- For the isotropic weight $\beta_k = 1/2$, `betaCoordSum` equals the squared Euclidean norm. -/
theorem betaCoordSum_isotropic (x : EuclideanSpace ℝ (Fin n)) :
    betaCoordSum (isotropicBetaWeight n) x = ‖x‖ ^ 2 := by
  rw [betaCoordSum_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : (1 : ℝ) / isotropicBetaWeight n k = (2 : ℕ) := by
    rw [isotropicBetaWeight_apply]; norm_num
  rw [hexp, Real.rpow_natCast, Real.norm_eq_abs]

/-- The anisotropic $\beta$-norm $|x|_\beta = \bigl(\sum_k |x_k|^{1/\beta_k}\bigr)^{|\beta|/n}$
on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def betaNorm (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (betaCoordSum β x) ^ (betaWeightSum β / (n : ℝ))

theorem betaNorm_def (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaNorm β x = (betaCoordSum β x) ^ (betaWeightSum β / (n : ℝ)) := by rfl

theorem betaNorm_nonneg (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ betaNorm β x :=
  Real.rpow_nonneg (betaCoordSum_nonneg β x) _

@[simp] theorem betaNorm_zero [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    betaNorm β (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [betaNorm_def, betaCoordSum_zero hβ, ← betaWeightAvg_def,
    Real.zero_rpow (betaWeightAvg_pos hβ).ne']

@[simp] theorem betaNorm_neg (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaNorm β (-x) = betaNorm β x := by rw [betaNorm_def, betaCoordSum_neg, ← betaNorm_def]

theorem betaNorm_eq_zero_iff [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {x : EuclideanSpace ℝ (Fin n)} : betaNorm β x = 0 ↔ x = 0 := by
  rw [betaNorm_def, ← betaWeightAvg_def,
    Real.rpow_eq_zero (betaCoordSum_nonneg β x) (betaWeightAvg_pos hβ).ne',
    betaCoordSum_eq_zero_iff hβ]

theorem betaNorm_pos_of_ne_zero [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < betaNorm β x :=
  lt_of_le_of_ne (betaNorm_nonneg β x) (Ne.symm (mt (betaNorm_eq_zero_iff hβ).mp hx))

/-- Coordinate bound $|x_k| \le |x|_\beta^{n \beta_k / |\beta|}$ for a $\beta$-weight ($n \ge 1$).
-/
theorem abs_coord_le_betaNorm_rpow [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |x k| ≤ (betaNorm β x) ^ ((n : ℝ) * β k / betaWeightSum β) := by
  have hβk := hβ.pos k; have hsum := betaWeightSum_pos hβ
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h2 : (|x k| ^ (1 / β k)) ^ (betaWeightSum β / (n : ℝ)) ≤ betaNorm β x :=
    Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (single_le_betaCoordSum β x k)
      (betaWeightAvg_nonneg hβ)
  refine le_trans ?_ (Real.rpow_le_rpow
    (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) h2 (by positivity))
  rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
    show 1 / β k * (betaWeightSum β / (n : ℝ)) * ((n : ℝ) * β k / betaWeightSum β) = 1 by
      field_simp [hβk.ne', hsum.ne', hn.ne'], Real.rpow_one]

/-- Continuity of `betaNorm β` on `EuclideanSpace ℝ (Fin n)` for every $\beta$-weight. -/
@[fun_prop] theorem continuous_betaNorm {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    Continuous (betaNorm β) := by
  rw [show betaNorm β = fun x ↦ (betaCoordSum β x) ^ (betaWeightSum β / (n : ℝ)) from
    funext (betaNorm_def β)]
  exact (continuous_betaCoordSum hβ).rpow_const fun _ ↦ Or.inr (betaWeightAvg_nonneg hβ)

/-- Borel measurability of `betaNorm β` on `EuclideanSpace ℝ (Fin n)` for every $\beta$-weight. -/
@[fun_prop] theorem measurable_betaNorm {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    Measurable (betaNorm β) := (continuous_betaNorm hβ).measurable

/-- In positive dimension $n \ge 1$, the isotropic $\beta$-norm coincides with `‖x‖`. -/
theorem betaNorm_isotropic [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    betaNorm (isotropicBetaWeight n) x = ‖x‖ := by
  rw [betaNorm_def, betaCoordSum_isotropic, ← betaWeightAvg_def, betaWeightAvg_isotropic,
    ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  norm_num

/-- The non-isotropic $\beta$-distance $|x - y|_\beta$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def betaDist (β : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  betaNorm β (x - y)

theorem betaDist_def (β : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    betaDist β x y = betaNorm β (x - y) := by rfl

theorem betaDist_nonneg (β : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ betaDist β x y := betaNorm_nonneg β (x - y)

@[simp] theorem betaDist_self [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) : betaDist β x x = 0 := by
  rw [betaDist_def, sub_self, betaNorm_zero hβ]

theorem betaDist_comm (β : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    betaDist β x y = betaDist β y x := by
  rw [betaDist_def, betaDist_def, ← neg_sub y x, betaNorm_neg]

theorem betaDist_eq_zero_iff [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {x y : EuclideanSpace ℝ (Fin n)} : betaDist β x y = 0 ↔ x = y := by
  rw [betaDist_def, betaNorm_eq_zero_iff hβ, sub_eq_zero]

theorem betaDist_pos_of_ne [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) : 0 < betaDist β x y :=
  betaNorm_pos_of_ne_zero hβ (sub_ne_zero.mpr hxy)

@[simp, grind =] theorem betaDist_zero_right (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaDist β x 0 = betaNorm β x := by rw [betaDist_def, sub_zero]

@[simp, grind =] theorem betaDist_zero_left (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaDist β 0 x = betaNorm β x := by rw [betaDist_comm, betaDist_zero_right]

@[simp, grind =] theorem betaDist_sub_eq (β : Fin n → ℝ) (x y z : EuclideanSpace ℝ (Fin n)) :
    betaDist β (x - z) (y - z) = betaDist β x y := by
  rw [betaDist_def, sub_sub_sub_cancel_right, ← betaDist_def]

@[simp, grind =] theorem betaDist_add_right (β : Fin n → ℝ) (x y z : EuclideanSpace ℝ (Fin n)) :
    betaDist β (x + z) (y + z) = betaDist β x y := by
  rw [betaDist_def, add_sub_add_right_eq_sub, ← betaDist_def]

@[simp, grind =] theorem betaDist_add_left (β : Fin n → ℝ) (z x y : EuclideanSpace ℝ (Fin n)) :
    betaDist β (z + x) (z + y) = betaDist β x y := by
  rw [betaDist_def, add_sub_add_left_eq_sub, ← betaDist_def]

/-- Joint continuity of `betaDist β` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop] theorem continuous_betaDist {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      betaDist β p.1 p.2) := (continuous_betaNorm hβ).comp continuous_sub

/-- In positive dimension $n \ge 1$, the isotropic $\beta$-distance coincides with `dist`. -/
theorem betaDist_isotropic [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    betaDist (isotropicBetaWeight n) x y = dist x y := by
  rw [betaDist_def, betaNorm_isotropic, dist_eq_norm]

end BetaNormDist

/-! ### 3. Anisotropic Dilations and Unit-Homogeneity Automorphisms -/

section Dilations
variable {n : ℕ}

/-- The anisotropic dilation $(t^\beta x)_k = t^{\beta_k} x_k$ on `EuclideanSpace ℝ (Fin n)`,
built on `PaperLib.NormedSpace.anisotropicDilate`. -/
noncomputable def betaDilation (β : Fin n → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (PaperLib.NormedSpace.anisotropicDilate β t x.ofLp)

theorem betaDilation_def (β : Fin n → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaDilation β t x =
      WithLp.toLp 2 (PaperLib.NormedSpace.anisotropicDilate β t x.ofLp) := by rfl

@[simp, grind =] theorem betaDilation_apply (β : Fin n → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) : betaDilation β t x k = t ^ β k * x k := by
  rw [betaDilation_def]
  exact PaperLib.NormedSpace.anisotropicDilate_apply β t x.ofLp k

@[simp] theorem betaDilation_one (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaDilation β 1 x = x := by ext k; simp

@[simp] theorem betaDilation_zero_right (β : Fin n → ℝ) (t : ℝ) :
    betaDilation β t (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext k; simp

theorem betaDilation_sub (β : Fin n → ℝ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    betaDilation β t (x - y) = betaDilation β t x - betaDilation β t y := by ext k; simp [mul_sub]

theorem betaDilation_mul (β : Fin n → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    betaDilation β (s * t) x = betaDilation β s (betaDilation β t x) := by
  ext k; simp [Real.mul_rpow hs ht, mul_assoc]

/-- Homogeneity of `betaNorm` under `betaDilation`: $|t^\beta x|_\beta = t^{|\beta|/n} |x|_\beta$
for $t \ge 0$. -/
theorem betaNorm_betaDilation {β : Fin n → ℝ} (hβ : IsBetaWeight β) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    betaNorm β (betaDilation β t x) = t ^ (betaWeightSum β / (n : ℝ)) * betaNorm β x := by
  have hcoord : betaCoordSum β (betaDilation β t x) = t * betaCoordSum β x := by
    rw [betaCoordSum_def, betaCoordSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htk := Real.rpow_nonneg ht (β k)
    rw [betaDilation_apply, abs_mul, abs_of_nonneg htk, Real.mul_rpow htk (abs_nonneg _),
      ← Real.rpow_mul ht, mul_one_div_cancel (hβ.ne_zero k), Real.rpow_one]
  rw [betaNorm_def, hcoord, Real.mul_rpow ht (betaCoordSum_nonneg β x), ← betaNorm_def]

theorem betaDist_betaDilation {β : Fin n → ℝ} (hβ : IsBetaWeight β) {t : ℝ} (ht : 0 ≤ t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    betaDist β (betaDilation β t x) (betaDilation β t y) =
      t ^ (betaWeightSum β / (n : ℝ)) * betaDist β x y := by
  rw [betaDist_def, ← betaDilation_sub, betaNorm_betaDilation hβ ht, ← betaDist_def]

/-- The unit-homogeneity anisotropic dilation $(D_r^\beta x)_k = r^{n \beta_k / |\beta|} x_k$
scaling `betaNorm` linearly by $r$. -/
noncomputable def betaUnitDilation (β : Fin n → ℝ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (PaperLib.NormedSpace.anisotropicDilate
      (fun k ↦ (n : ℝ) * β k / betaWeightSum β) r x.ofLp)

theorem betaUnitDilation_def (β : Fin n → ℝ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaUnitDilation β r x =
      WithLp.toLp 2
        (PaperLib.NormedSpace.anisotropicDilate
          (fun k ↦ (n : ℝ) * β k / betaWeightSum β) r x.ofLp) := by rfl

@[simp, grind =] theorem betaUnitDilation_apply (β : Fin n → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    betaUnitDilation β r x k = r ^ ((n : ℝ) * β k / betaWeightSum β) * x k := by
  rw [betaUnitDilation_def]
  exact PaperLib.NormedSpace.anisotropicDilate_apply _ r x.ofLp k

@[simp] theorem betaUnitDilation_one (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    betaUnitDilation β 1 x = x := by ext k; simp

@[simp] theorem betaUnitDilation_zero_right (β : Fin n → ℝ) (r : ℝ) :
    betaUnitDilation β r (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext k; simp

theorem betaUnitDilation_sub (β : Fin n → ℝ) (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    betaUnitDilation β r (x - y) = betaUnitDilation β r x - betaUnitDilation β r y := by
  ext k; simp [mul_sub]

theorem betaUnitDilation_mul (β : Fin n → ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin n)) :
    betaUnitDilation β (r * s) x = betaUnitDilation β r (betaUnitDilation β s x) := by
  ext k; simp [Real.mul_rpow hr hs, mul_assoc]

theorem betaUnitDilation_inv_cancel_left (β : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) : betaUnitDilation β r⁻¹ (betaUnitDilation β r x) = x := by
  rw [← betaUnitDilation_mul β (inv_pos.mpr hr).le hr.le, inv_mul_cancel₀ hr.ne',
    betaUnitDilation_one]

theorem betaUnitDilation_inv_cancel (β : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) : betaUnitDilation β r (betaUnitDilation β r⁻¹ x) = x := by
  rw [← betaUnitDilation_mul β hr.le (inv_pos.mpr hr).le, mul_inv_cancel₀ hr.ne',
    betaUnitDilation_one]

/-- Exact linear homogeneity `betaNorm β (betaUnitDilation β r x) = r * betaNorm β x` ($r \ge 0$,
$n \ge 1$). -/
theorem betaNorm_betaUnitDilation [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    betaNorm β (betaUnitDilation β r x) = r * betaNorm β x := by
  have hsum := betaWeightSum_pos hβ
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcoord : betaCoordSum β (betaUnitDilation β r x) =
      r ^ ((n : ℝ) / betaWeightSum β) * betaCoordSum β x := by
    rw [betaCoordSum_def, betaCoordSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrk := Real.rpow_nonneg hr ((n : ℝ) * β k / betaWeightSum β)
    rw [betaUnitDilation_apply, abs_mul, abs_of_nonneg hrk, Real.mul_rpow hrk (abs_nonneg _),
      ← Real.rpow_mul hr]
    congr 2; field_simp [(hβ.pos k).ne', hsum.ne']
  rw [betaNorm_def, hcoord, Real.mul_rpow (Real.rpow_nonneg hr _) (betaCoordSum_nonneg β x),
    ← Real.rpow_mul hr,
    show (n : ℝ) / betaWeightSum β * (betaWeightSum β / (n : ℝ)) = 1 by
      field_simp [hsum.ne', hn.ne'], Real.rpow_one, ← betaNorm_def]

theorem betaDist_betaUnitDilation [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {r : ℝ} (hr : 0 ≤ r) (x y : EuclideanSpace ℝ (Fin n)) :
    betaDist β (betaUnitDilation β r x) (betaUnitDilation β r y) = r * betaDist β x y := by
  rw [betaDist_def, ← betaUnitDilation_sub, betaNorm_betaUnitDilation hβ hr, ← betaDist_def]

/-- For $r > 0$, `betaUnitDilation β r` bundled as a continuous linear automorphism of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def betaUnitDilationCLE (β : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  PaperLib.NormedSpace.anisotropicDilatePiLpCLE 2
    (fun k ↦ (n : ℝ) * β k / betaWeightSum β) hr

theorem betaUnitDilationCLE_def (β : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    betaUnitDilationCLE β hr =
      PaperLib.NormedSpace.anisotropicDilatePiLpCLE 2
        (fun k ↦ (n : ℝ) * β k / betaWeightSum β) hr := by rfl

@[simp, grind =] theorem betaUnitDilationCLE_apply (β : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) : betaUnitDilationCLE β hr x = betaUnitDilation β r x := by
  ext k
  rw [betaUnitDilationCLE_def, PaperLib.NormedSpace.anisotropicDilatePiLpCLE_apply,
    betaUnitDilation_apply]
  rfl

@[simp, grind =] theorem betaUnitDilationCLE_symm_apply (β : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    (betaUnitDilationCLE β hr).symm x = betaUnitDilation β r⁻¹ x := by
  ext k
  rw [betaUnitDilationCLE_def, PaperLib.NormedSpace.anisotropicDilatePiLpCLE_symm_apply,
    betaUnitDilation_apply]
  rfl

@[simp] theorem betaUnitDilationCLE_one (β : Fin n → ℝ) :
    betaUnitDilationCLE β one_pos = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x k; simp

theorem betaUnitDilationCLE_trans (β : Fin n → ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (betaUnitDilationCLE β hs).trans (betaUnitDilationCLE β hr) =
      betaUnitDilationCLE β (mul_pos hr hs) := by
  ext x k; simp [Real.mul_rpow hr.le hs.le, mul_assoc]

end Dilations

/-! ### 4. Quasi-Metric Triangle Law and Power-Tower Counterexample
(`\label{prop:abd-quasi-triangle}`, `\label{ex:abd-power-tower-fail}`) -/

section QuasiTriangle
variable {n : ℕ}

/-- The quasi-triangle constant $K_\beta = 2^{(1 + 1 / \beta_{\min}) (|\beta| / n)}$ ($n \ge 1$).
-/
noncomputable def betaTriangleConst [NeZero n] (β : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 + 1 / betaWeightMin β) * (betaWeightSum β / (n : ℝ)))

theorem betaTriangleConst_def [NeZero n] (β : Fin n → ℝ) :
    betaTriangleConst β =
      (2 : ℝ) ^ ((1 + 1 / betaWeightMin β) * (betaWeightSum β / (n : ℝ))) := by rfl

theorem one_le_betaTriangleConst [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    1 ≤ betaTriangleConst β := by
  rw [betaTriangleConst_def]
  have hmin : 0 < betaWeightMin β := betaWeightMin_pos hβ
  have havg : 0 ≤ betaWeightSum β / (n : ℝ) := betaWeightAvg_nonneg hβ
  exact Real.one_le_rpow one_le_two (by positivity)

theorem betaTriangleConst_pos [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    0 < betaTriangleConst β := lt_of_lt_of_le zero_lt_one (one_le_betaTriangleConst hβ)

/-- The unswapped power-tower constant $2^{(1 + 1 / \beta_{\min})^{|\beta|/n}}$, valid when
$|\beta|/n \le 1$ and refuted in general. -/
noncomputable def betaTriangleConstUnswapped [NeZero n] (β : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 + 1 / betaWeightMin β) ^ (betaWeightSum β / (n : ℝ)))

theorem betaTriangleConstUnswapped_def [NeZero n] (β : Fin n → ℝ) :
    betaTriangleConstUnswapped β =
      (2 : ℝ) ^ ((1 + 1 / betaWeightMin β) ^ (betaWeightSum β / (n : ℝ))) := by rfl

theorem one_le_betaTriangleConstUnswapped [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    1 ≤ betaTriangleConstUnswapped β := by
  rw [betaTriangleConstUnswapped_def]
  have hmin : 0 < betaWeightMin β := betaWeightMin_pos hβ
  exact Real.one_le_rpow one_le_two (Real.rpow_nonneg (by positivity) _)

private lemma betaCoordSum_add_le_anisotropicQuasiConst {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x y : EuclideanSpace ℝ (Fin n)) :
    betaCoordSum β (x + y) ≤
      PaperLib.Metric.anisotropicQuasiConst (fun k ↦ (β k)⁻¹) *
        (betaCoordSum β x + betaCoordSum β y) := by
  rw [show x + y = x - (-y) from (sub_neg_eq_add x y).symm,
    betaCoordSum_sub_eq_weightedAnisotropicDist]
  have htri := PaperLib.Metric.weightedAnisotropicDist_quasi_triangle (p := 1) le_rfl
    (w := fun _ ↦ (1 : ℝ)) (α := fun k ↦ (β k)⁻¹) (fun _ ↦ zero_le_one)
    (fun k ↦ inv_pos.mpr (hβ.pos k)) x.ofLp (0 : EuclideanSpace ℝ (Fin n)).ofLp (-y).ofLp
  refine htri.trans_eq ?_
  rw [show PaperLib.Metric.weightedAnisotropicDist 1 (fun _ ↦ 1) (fun k ↦ (β k)⁻¹)
        x.ofLp (0 : EuclideanSpace ℝ (Fin n)).ofLp = betaCoordSum β x by
      rw [← betaCoordSum_sub_eq_weightedAnisotropicDist β x 0, sub_zero],
    show PaperLib.Metric.weightedAnisotropicDist 1 (fun _ ↦ 1) (fun k ↦ (β k)⁻¹)
        (0 : EuclideanSpace ℝ (Fin n)).ofLp (-y).ofLp = betaCoordSum β y by
      rw [← betaCoordSum_sub_eq_weightedAnisotropicDist β 0 (-y), zero_sub, neg_neg]]

private lemma rpow_add_le_two_rpow_mul_add {u v α : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hα : 0 ≤ α) :
    (u + v) ^ α ≤ (2 : ℝ) ^ α * (u ^ α + v ^ α) := by
  have hmax : (max u v) ^ α ≤ u ^ α + v ^ α := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu α]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hv α]
  calc (u + v) ^ α ≤ (2 * max u v) ^ α := Real.rpow_le_rpow (add_nonneg hu hv)
        (by linarith [le_max_left u v, le_max_right u v]) hα
    _ = (2 : ℝ) ^ α * (max u v) ^ α := Real.mul_rpow zero_le_two (le_max_of_le_left hu)
    _ ≤ (2 : ℝ) ^ α * (u ^ α + v ^ α) :=
        mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two α)

/-- Quasi-subadditivity of `betaNorm`:
$|x + y|_\beta \le 2^{(1 + 1 / \beta_{\min})(|\beta| / n)} (|x|_\beta + |y|_\beta)$. -/
theorem betaNorm_add_le [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x y : EuclideanSpace ℝ (Fin n)) :
    betaNorm β (x + y) ≤ betaTriangleConst β * (betaNorm β x + betaNorm β y) := by
  have hmin := betaWeightMin_pos hβ
  have havg : 0 ≤ betaWeightSum β / (n : ℝ) := betaWeightAvg_nonneg hβ
  have hK_le : PaperLib.Metric.anisotropicQuasiConst (fun k ↦ (β k)⁻¹) ≤
      (2 : ℝ) ^ (1 / betaWeightMin β) := by
    rw [PaperLib.Metric.anisotropicQuasiConst_def]
    refine max_le (Real.one_le_rpow one_le_two (by positivity))
      (ciSup_le fun k ↦ Real.rpow_le_rpow_of_exponent_le one_le_two (max_le (by positivity) ?_))
    have hinv : (β k)⁻¹ ≤ 1 / betaWeightMin β := by
      rw [one_div]; exact inv_anti₀ hmin (betaWeightMin_le β k)
    linarith
  have hS_nn := add_nonneg (betaCoordSum_nonneg β x) (betaCoordSum_nonneg β y)
  have hsum := (betaCoordSum_add_le_anisotropicQuasiConst hβ x y).trans
    (mul_le_mul_of_nonneg_right hK_le hS_nn)
  calc betaNorm β (x + y)
      ≤ ((2 : ℝ) ^ (1 / betaWeightMin β) * (betaCoordSum β x + betaCoordSum β y)) ^
          (betaWeightSum β / (n : ℝ)) := Real.rpow_le_rpow (betaCoordSum_nonneg β _) hsum havg
    _ = (2 : ℝ) ^ (1 / betaWeightMin β * (betaWeightSum β / (n : ℝ))) *
          (betaCoordSum β x + betaCoordSum β y) ^ (betaWeightSum β / (n : ℝ)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hS_nn, ← Real.rpow_mul zero_le_two]
    _ ≤ (2 : ℝ) ^ (1 / betaWeightMin β * (betaWeightSum β / (n : ℝ))) *
          ((2 : ℝ) ^ (betaWeightSum β / (n : ℝ)) * (betaNorm β x + betaNorm β y)) :=
        mul_le_mul_of_nonneg_left
          (rpow_add_le_two_rpow_mul_add (betaCoordSum_nonneg β x) (betaCoordSum_nonneg β y) havg)
          (Real.rpow_nonneg zero_le_two _)
    _ = betaTriangleConst β * (betaNorm β x + betaNorm β y) := by
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, betaTriangleConst_def]; congr 2; ring

/-- Quasi-metric triangle inequality for `PaperLib.Metric.betaDist`. -/
theorem betaDist_triangle [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    betaDist β x z ≤ betaTriangleConst β * (betaDist β x y + betaDist β y z) := by
  rw [betaDist_def, show x - z = (x - y) + (y - z) by abel]
  exact betaNorm_add_le hβ (x - y) (y - z)

/-- In positive dimension $n \ge 1$, `betaDist β` is a `betaTriangleConst β`-quasi-metric. -/
theorem isQuasiMetric_betaDist [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    MeasureTheory.QuasiMetric.IsQuasiMetric (betaDist β) (betaTriangleConst β) :=
  ⟨one_le_betaTriangleConst hβ, betaDist_nonneg β, fun _ _ ↦ betaDist_eq_zero_iff hβ,
    betaDist_comm β, betaDist_triangle hβ⟩

/-- Conditional unswapped quasi-triangle bound for `betaNorm` when $|\beta| / n \le 1$. -/
theorem betaNorm_add_le_unswapped_of_avg_le_one [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (havg : betaWeightSum β / (n : ℝ) ≤ 1) (x y : EuclideanSpace ℝ (Fin n)) :
    betaNorm β (x + y) ≤ betaTriangleConstUnswapped β * (betaNorm β x + betaNorm β y) := by
  have havg_pos : 0 < betaWeightSum β / (n : ℝ) := betaWeightAvg_pos hβ
  have hK_le : PaperLib.Metric.anisotropicQuasiConst (fun k ↦ (β k)⁻¹) ≤ 2 := by
    rw [PaperLib.Metric.anisotropicQuasiConst_def]
    refine max_le one_le_two (ciSup_le fun k ↦ ?_)
    have hle1 : max 0 ((β k)⁻¹ - 1) ≤ 1 := max_le zero_le_one (by
      have h2 : (β k)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ (hβ.pos k)]; linarith [hβ k]
      linarith)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hle1).trans_eq (Real.rpow_one 2)
  have hS_nn := add_nonneg (betaCoordSum_nonneg β x) (betaCoordSum_nonneg β y)
  have hsum := (betaCoordSum_add_le_anisotropicQuasiConst hβ x y).trans
    (mul_le_mul_of_nonneg_right hK_le hS_nn)
  have hsubadd : (betaCoordSum β x + betaCoordSum β y) ^ (betaWeightSum β / (n : ℝ)) ≤
      betaNorm β x + betaNorm β y := by
    have h := PaperLib.Real.rpow_add_le_two_rpow_mul_add_rpow (betaCoordSum_nonneg β x)
      (betaCoordSum_nonneg β y) havg_pos
    rwa [PaperLib.Real.two_rpow_max_zero_sub_one_eq_one havg, one_mul] at h
  have hconst_le : (2 : ℝ) ^ (betaWeightSum β / (n : ℝ)) ≤ betaTriangleConstUnswapped β :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (havg.trans (Real.one_le_rpow (by linarith [one_div_pos.mpr (betaWeightMin_pos hβ)])
        havg_pos.le))
  calc betaNorm β (x + y)
      ≤ (2 * (betaCoordSum β x + betaCoordSum β y)) ^ (betaWeightSum β / (n : ℝ)) :=
        Real.rpow_le_rpow (betaCoordSum_nonneg β _) hsum havg_pos.le
    _ = (2 : ℝ) ^ (betaWeightSum β / (n : ℝ)) *
          (betaCoordSum β x + betaCoordSum β y) ^ (betaWeightSum β / (n : ℝ)) :=
        Real.mul_rpow zero_le_two hS_nn
    _ ≤ (2 : ℝ) ^ (betaWeightSum β / (n : ℝ)) * (betaNorm β x + betaNorm β y) :=
        mul_le_mul_of_nonneg_left hsubadd (Real.rpow_nonneg zero_le_two _)
    _ ≤ betaTriangleConstUnswapped β * (betaNorm β x + betaNorm β y) :=
        mul_le_mul_of_nonneg_right hconst_le
          (add_nonneg (betaNorm_nonneg β x) (betaNorm_nonneg β y))

/-- Conditional unswapped quasi-triangle bound for `betaDist` when $|\beta| / n \le 1$. -/
theorem betaDist_triangle_unswapped_of_avg_le_one [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (havg : betaWeightSum β / (n : ℝ) ≤ 1) (x y z : EuclideanSpace ℝ (Fin n)) :
    betaDist β x z ≤ betaTriangleConstUnswapped β * (betaDist β x y + betaDist β y z) := by
  rw [betaDist_def, show x - z = (x - y) + (y - z) by abel]
  exact betaNorm_add_le_unswapped_of_avg_le_one hβ havg (x - y) (y - z)

/-- Refutation counterexample in $\mathbb{R}^2$ for the unswapped power-tower constant on
`betaNorm` at $\beta = (4, 4)$, $x = (1, 0)$, and $y = (0, 1)$. -/
theorem betaNorm_unswapped_triangle_counterexample :
    let β : Fin 2 → ℝ := fun _ ↦ 4
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 0)
    let y : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else 1)
    IsBetaWeight β ∧
      betaTriangleConstUnswapped β * (betaNorm β x + betaNorm β y) < betaNorm β (x + y) := by
  intro β x y
  refine ⟨fun _ ↦ by norm_num [β], ?_⟩
  have hsum : betaWeightSum β / ((2 : ℕ) : ℝ) = 4 := by
    rw [betaWeightSum_def, Fin.sum_univ_two]; norm_num [β]
  have hmin : betaWeightMin β = 4 :=
    le_antisymm (betaWeightMin_le β 0) (le_betaWeightMin_iff.mpr fun _ ↦ le_rfl)
  have hNx : betaNorm β x = 1 := by
    rw [betaNorm_def, betaCoordSum_def, Fin.sum_univ_two, hsum]; simp [x, β]
  have hNy : betaNorm β y = 1 := by
    rw [betaNorm_def, betaCoordSum_def, Fin.sum_univ_two, hsum]; simp [y, β]
  have hNxy : betaNorm β (x + y) = 16 := by
    have hS : betaCoordSum β (x + y) = 2 := by
      rw [betaCoordSum_def, Fin.sum_univ_two]; simp [x, y, β]; norm_num
    rw [betaNorm_def, hS, hsum, show (4 : ℝ) = (4 : ℕ) from by norm_num, Real.rpow_natCast]
    norm_num
  have hpow_lt : ((1 + 1 / (4 : ℝ)) ^ (4 : ℝ)) < 3 := by
    rw [show (4 : ℝ) = (4 : ℕ) from by norm_num, Real.rpow_natCast]; norm_num
  rw [hNx, hNy, hNxy, betaTriangleConstUnswapped_def, hmin, hsum]
  have h2lt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hpow_lt
  have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = (3 : ℕ) from by norm_num, Real.rpow_natCast]; norm_num
  rw [h23] at h2lt
  linarith

/-- Refutation counterexample in $\mathbb{R}^2$ for the unswapped power-tower constant on
`betaDist` at $\beta = (4, 4)$, $x = (1, 0)$, $y = (0, 0)$, and $z = (0, -1)$. -/
theorem betaDist_unswapped_triangle_counterexample :
    let β : Fin 2 → ℝ := fun _ ↦ 4
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 0)
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let z : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else -1)
    IsBetaWeight β ∧
      betaTriangleConstUnswapped β * (betaDist β x y + betaDist β y z) < betaDist β x z := by
  intro β x y z
  obtain ⟨hβ, hlt⟩ := betaNorm_unswapped_triangle_counterexample
  refine ⟨hβ, ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else 1)
  have hzw : -z = w := by ext k; fin_cases k <;> simp [z, w]
  rw [show betaDist β x y = betaNorm β x by simp [y],
    show betaDist β y z = betaNorm β w by rw [betaDist_def, zero_sub, hzw],
    show betaDist β x z = betaNorm β (x + w) by rw [betaDist_def, sub_eq_add_neg, hzw]]
  exact hlt

end QuasiTriangle

/-! ### 5. $\beta$-Spherical Coordinates -/

section SphericalCoords
variable {n : ℕ}

/-- The signed $\beta$-spherical coordinate map
$k \mapsto \mathrm{sign}(u_k) |u_k|^{2 \beta_k} \rho^{2 \beta_k}$ on `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def betaSignedSphericalMap (β : Fin n → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ Real.sign (u k) * |u k| ^ (2 * β k) * ρ ^ (2 * β k))

theorem betaSignedSphericalMap_def (β : Fin n → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    betaSignedSphericalMap β ρ u =
      WithLp.toLp 2 (fun k : Fin n ↦ Real.sign (u k) * |u k| ^ (2 * β k) * ρ ^ (2 * β k)) := by rfl

@[simp, grind =] theorem betaSignedSphericalMap_apply (β : Fin n → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    betaSignedSphericalMap β ρ u k = Real.sign (u k) * |u k| ^ (2 * β k) * ρ ^ (2 * β k) := by rfl

/-- The nonnegative-orthant $\beta$-spherical coordinate map
$k \mapsto |u_k|^{2 \beta_k} \rho^{2 \beta_k}$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def betaSphericalMap (β : Fin n → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ |u k| ^ (2 * β k) * ρ ^ (2 * β k))

theorem betaSphericalMap_def (β : Fin n → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    betaSphericalMap β ρ u =
      WithLp.toLp 2 (fun k : Fin n ↦ |u k| ^ (2 * β k) * ρ ^ (2 * β k)) := by rfl

@[simp, grind =] theorem betaSphericalMap_apply (β : Fin n → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    betaSphericalMap β ρ u k = |u k| ^ (2 * β k) * ρ ^ (2 * β k) := by rfl

/-- Radial $\beta$-norm identity for `betaSphericalMap`: for $\|u\| = 1$ and $\rho \ge 0$,
$|x|_\beta = \rho^{2 |\beta| / n}$. -/
theorem betaNorm_betaSphericalMap {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    betaNorm β (betaSphericalMap β ρ u) = ρ ^ (2 * betaWeightSum β / (n : ℝ)) := by
  have hsum_sq : ∑ k : Fin n, |u k| ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow]
      at h
    simpa [Real.norm_eq_abs] using h
  have hcoord : betaCoordSum β (betaSphericalMap β ρ u) = ρ ^ (2 : ℝ) := by
    rw [betaCoordSum_def]
    have hterm : ∀ k : Fin n,
        |betaSphericalMap β ρ u k| ^ (1 / β k) = |u k| ^ 2 * ρ ^ (2 : ℝ) := fun k ↦ by
      have hu_nn := Real.rpow_nonneg (abs_nonneg (u k)) (2 * β k)
      have hρ_nn := Real.rpow_nonneg hρ (2 * β k)
      rw [betaSphericalMap_apply, abs_of_nonneg (mul_nonneg hu_nn hρ_nn),
        Real.mul_rpow hu_nn hρ_nn, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hρ,
        show 2 * β k * (1 / β k) = 2 by field_simp [hβ.ne_zero k],
        show (2 : ℝ) = (2 : ℕ) from by norm_num, Real.rpow_natCast]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_mul, hsum_sq, one_mul]
  rw [betaNorm_def, hcoord, ← Real.rpow_mul hρ, mul_div_assoc]

/-- Radial $\beta$-norm identity for `betaSignedSphericalMap`: for $\|u\| = 1$ and $\rho \ge 0$,
$|x|_\beta = \rho^{2 |\beta| / n}$. -/
theorem betaNorm_betaSignedSphericalMap {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    betaNorm β (betaSignedSphericalMap β ρ u) = ρ ^ (2 * betaWeightSum β / (n : ℝ)) := by
  have heq : betaCoordSum β (betaSignedSphericalMap β ρ u) =
      betaCoordSum β (betaSphericalMap β ρ u) :=
    Finset.sum_congr rfl fun k _ ↦ by
      congr 1
      rw [betaSignedSphericalMap_apply, betaSphericalMap_apply, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hρ _)),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (Real.rpow_nonneg hρ _)]
      rcases lt_trichotomy (u k) 0 with hlt | heq0 | hgt
      · rw [Real.sign_of_neg hlt]; simp
      · simp [heq0, Real.zero_rpow (show 2 * β k ≠ 0 by linarith [hβ.pos k])]
      · rw [Real.sign_of_pos hgt]; simp
  rw [betaNorm_def, heq, ← betaNorm_def]; exact betaNorm_betaSphericalMap hβ hu hρ

end SphericalCoords

/-! ### 6. $\beta$-Balls, Compactness, and Uniform Half-Radius Covering
(`\label{thm:abd-compact-cover}`) -/

section BetaBalls
variable {n : ℕ}

/-- The open $\beta$-ball $B_\beta(x, r) = \{y : |x - y|_\beta < r\}$, defined via
`MeasureTheory.QuasiMetric.qball`. -/
noncomputable def betaBall (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := MeasureTheory.QuasiMetric.qball (betaDist β) x r

theorem betaBall_def (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    betaBall β x r = MeasureTheory.QuasiMetric.qball (betaDist β) x r := by rfl

@[simp, grind =] theorem mem_betaBall_iff {β : Fin n → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} : y ∈ betaBall β x r ↔ betaDist β x y < r := Iff.rfl

/-- The closed $\beta$-ball $\overline{B}_\beta(x, r) = \{y : |x - y|_\beta \le r\}$. -/
noncomputable def betaClosedBall (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {y | betaDist β x y ≤ r}

theorem betaClosedBall_def (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    betaClosedBall β x r = {y | betaDist β x y ≤ r} := by rfl

@[simp, grind =] theorem mem_betaClosedBall_iff {β : Fin n → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} : y ∈ betaClosedBall β x r ↔ betaDist β x y ≤ r := Iff.rfl

/-- Every open $\beta$-ball is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_betaBall {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : IsOpen (betaBall β x r) := by
  rw [betaBall_def, MeasureTheory.QuasiMetric.qball_def]
  exact isOpen_lt ((continuous_betaNorm hβ).comp (continuous_const.sub continuous_id))
    continuous_const

/-- Every closed $\beta$-ball is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_betaClosedBall {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : IsClosed (betaClosedBall β x r) := by
  rw [betaClosedBall_def]
  exact isClosed_le ((continuous_betaNorm hβ).comp (continuous_const.sub continuous_id))
    continuous_const

theorem measurableSet_betaBall {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : MeasurableSet (betaBall β x r) :=
  (isOpen_betaBall hβ x r).measurableSet

theorem measurableSet_betaClosedBall {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : MeasurableSet (betaClosedBall β x r) :=
  (isClosed_betaClosedBall hβ x r).measurableSet

theorem betaBall_mono (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    betaBall β x r₁ ⊆ betaBall β x r₂ := MeasureTheory.QuasiMetric.qball_mono hr

theorem betaClosedBall_mono (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : betaClosedBall β x r₁ ⊆ betaClosedBall β x r₂ :=
  fun _ hy ↦ le_trans (mem_betaClosedBall_iff.mp hy) hr

theorem betaBall_subset_betaClosedBall (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    betaBall β x r ⊆ betaClosedBall β x r :=
  fun _ hy ↦ mem_betaClosedBall_iff.mpr (le_of_lt (mem_betaBall_iff.mp hy))

theorem self_mem_betaBall [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) : x ∈ betaBall β x r := by
  simpa [betaDist_self hβ] using hr

theorem self_mem_betaClosedBall [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) : x ∈ betaClosedBall β x r := by
  simpa [betaDist_self hβ] using hr

theorem betaBall_isotropic [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    betaBall (isotropicBetaWeight n) x r = Metric.ball x r := by
  ext y; rw [mem_betaBall_iff, betaDist_isotropic, Metric.mem_ball, dist_comm]

theorem betaClosedBall_isotropic [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    betaClosedBall (isotropicBetaWeight n) x r = Metric.closedBall x r := by
  ext y; rw [mem_betaClosedBall_iff, betaDist_isotropic, Metric.mem_closedBall, dist_comm]

/-- Translation covariance of open $\beta$-balls: $B_\beta(x, r) = x + B_\beta(0, r)$. -/
theorem betaBall_eq_image_add (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    betaBall β x r = (x + ·) '' betaBall β 0 r := by
  rw [betaBall_def, betaBall_def]
  have h := MeasureTheory.QuasiMetric.qball_addLeft (betaDist_add_left β) x 0 r
  rwa [add_zero] at h

theorem betaClosedBall_eq_image_add (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    betaClosedBall β x r = (x + ·) '' betaClosedBall β 0 r := by
  ext y; simp only [mem_betaClosedBall_iff, mem_image]
  refine ⟨fun hy ↦ ⟨y - x, by rwa [betaDist_zero_left, ← betaDist_def, betaDist_comm],
    add_sub_cancel x y⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩; rw [betaDist_zero_left] at hz
  rwa [betaDist_def, sub_add_cancel_left, betaNorm_neg]

/-- Dilation covariance of origin-centered open $\beta$-balls for $r > 0$. -/
theorem betaBall_zero_eq_image_betaUnitDilation [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    {r : ℝ} (hr : 0 < r) : betaBall β 0 r = betaUnitDilation β r '' betaBall β 0 1 := by
  ext y; simp only [mem_betaBall_iff, betaDist_zero_left, mem_image]
  refine ⟨fun hy ↦ ⟨betaUnitDilation β r⁻¹ y, ?_, betaUnitDilation_inv_cancel β hr y⟩, ?_⟩
  · rw [betaNorm_betaUnitDilation hβ (inv_pos.mpr hr).le]
    simpa [inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_left hy (inv_pos.mpr hr)
  · rintro ⟨z, hz, rfl⟩
    rw [betaNorm_betaUnitDilation hβ hr.le]; simpa using mul_lt_mul_of_pos_left hz hr

/-- Dilation covariance of origin-centered closed $\beta$-balls for $r > 0$. -/
theorem betaClosedBall_zero_eq_image_betaUnitDilation [NeZero n] {β : Fin n → ℝ}
    (hβ : IsBetaWeight β) {r : ℝ} (hr : 0 < r) :
    betaClosedBall β 0 r = betaUnitDilation β r '' betaClosedBall β 0 1 := by
  ext y; simp only [mem_betaClosedBall_iff, betaDist_zero_left, mem_image]
  refine ⟨fun hy ↦ ⟨betaUnitDilation β r⁻¹ y, ?_, betaUnitDilation_inv_cancel β hr y⟩, ?_⟩
  · rw [betaNorm_betaUnitDilation hβ (inv_pos.mpr hr).le]
    simpa [inv_mul_cancel₀ hr.ne'] using mul_le_mul_of_nonneg_left hy (inv_pos.mpr hr).le
  · rintro ⟨z, hz, rfl⟩
    rw [betaNorm_betaUnitDilation hβ hr.le]; simpa using mul_le_mul_of_nonneg_left hz hr.le

/-- Every closed $\beta$-ball in `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) is compact. -/
theorem isCompact_betaClosedBall [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : IsCompact (betaClosedBall β x r) := by
  by_cases hr : r < 0
  · have hempty : betaClosedBall β x r = ∅ := by
      ext y; simp only [mem_betaClosedBall_iff, mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le (betaDist_nonneg β x y)
    rw [hempty]; exact isCompact_empty
  · push Not at hr
    let R : ℝ := √(∑ k : Fin n, (r ^ ((n : ℝ) * β k / betaWeightSum β)) ^ 2)
    have hsub : betaClosedBall β x r ⊆ Metric.closedBall x R := by
      intro y hy
      rw [mem_betaClosedBall_iff, betaDist_def] at hy
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
      have hexp_nn : 0 ≤ (n : ℝ) * β k / betaWeightSum β := by
        have hsum := betaWeightSum_pos hβ; have hβk := hβ.pos k; positivity
      have hle : |(x - y) k| ≤ r ^ ((n : ℝ) * β k / betaWeightSum β) :=
        (abs_coord_le_betaNorm_rpow hβ (x - y) k).trans
          (Real.rpow_le_rpow (betaNorm_nonneg β _) hy hexp_nn)
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact (isCompact_closedBall x R).of_isClosed_subset (isClosed_betaClosedBall hβ x r) hsub

/-- Uniform finite half-radius covering theorem for open $\beta$-balls ($n \ge 1$): there exists
$m > 0$ depending only on $(n, \beta)$ such that every open $\beta$-ball $B_\beta(x_0, r)$
($r > 0$) is covered by at most $m$ open $\beta$-balls of radius $r / 2$ centered inside
$B_\beta(x_0, r)$. -/
theorem exists_card_betaBall_half_cover [NeZero n] {β : Fin n → ℝ} (hβ : IsBetaWeight β) :
    ∃ m : ℕ, 0 < m ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ S, x ∈ betaBall β x₀ r) ∧ S.card ≤ m ∧
          betaBall β x₀ r ⊆ ⋃ x ∈ S, betaBall β x (r / 2) := by
  classical
  have hcover_unit : betaClosedBall β 0 1 ⊆ ⋃ z ∈ betaBall β 0 1, betaBall β z (1 / 2) := by
    intro y hy
    have hcont_dil : ContinuousAt (fun t : ℝ ↦ betaUnitDilation β t y) 1 := by
      rw [show (fun t : ℝ ↦ betaUnitDilation β t y) =
          WithLp.toLp 2 ∘ (fun t k ↦ t ^ ((n : ℝ) * β k / betaWeightSum β) * y k) from
            funext fun t ↦ PiLp.ext fun k ↦ betaUnitDilation_apply β t y k]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.comp
        (continuousAt_pi.mpr fun k ↦
          (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)).mul continuousAt_const)
    have hcont_dist : ContinuousAt (fun t : ℝ ↦ betaDist β (betaUnitDilation β t y) y) 1 :=
      (continuous_betaNorm hβ).continuousAt.comp (hcont_dil.sub continuousAt_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_dist (1 / 2) (by norm_num)
    let t : ℝ := max (1 / 2) (1 - δ / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
    have hdist_t : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]; linarith [le_max_right (1 / 2) (1 - δ / 2)]
    have hclose : betaDist β (betaUnitDilation β t y) y < 1 / 2 := by
      have hmem := hball hdist_t
      rwa [betaUnitDilation_one, betaDist_self hβ, Real.dist_eq, sub_zero,
        abs_of_nonneg (betaDist_nonneg β _ _)] at hmem
    refine mem_iUnion₂.mpr ⟨betaUnitDilation β t y, ?_, hclose⟩
    rw [mem_betaBall_iff, betaDist_zero_left, betaNorm_betaUnitDilation hβ ht_pos.le]
    have hy1 : betaNorm β y ≤ 1 := by simpa using hy
    exact (mul_le_mul_of_nonneg_left hy1 ht_pos.le).trans_lt (by linarith)
  obtain ⟨S₀_set, hS₀_sub, hS₀_fin, hS₀_cov⟩ :=
    (isCompact_betaClosedBall hβ 0 1).elim_finite_subcover_image
      (fun z _ ↦ isOpen_betaBall hβ z (1 / 2)) hcover_unit
  let S₀ : Finset (EuclideanSpace ℝ (Fin n)) := hS₀_fin.toFinset
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hS₀_cov (self_mem_betaClosedBall hβ 0 zero_le_one))
    exact ⟨z, hS₀_fin.mem_toFinset.mpr hz⟩
  refine ⟨S₀.card, Finset.card_pos.mpr hS₀_ne, fun x₀ r hr ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ x₀ + betaUnitDilation β r z
  refine ⟨S₀.image f, ?_, Finset.card_image_le, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hz1 : betaNorm β z < 1 := by simpa using hS₀_sub (hS₀_fin.mem_toFinset.mp hz)
    rw [mem_betaBall_iff, show betaDist β x₀ (f z) = betaNorm β (betaUnitDilation β r z) by
      simp [f, betaDist_def], betaNorm_betaUnitDilation hβ hr.le]
    simpa using mul_lt_mul_of_pos_left hz1 hr
  · intro y hy
    let w : EuclideanSpace ℝ (Fin n) := betaUnitDilation β r⁻¹ (y - x₀)
    have hw1 : w ∈ betaClosedBall β 0 1 := by
      rw [mem_betaClosedBall_iff, betaDist_zero_left,
        betaNorm_betaUnitDilation hβ (inv_pos.mpr hr).le]
      have hy' : betaNorm β (y - x₀) < r := by rw [← betaDist_def, betaDist_comm]; exact hy
      have hmul := mul_lt_mul_of_pos_left hy' (inv_pos.mpr hr)
      rw [inv_mul_cancel₀ hr.ne'] at hmul; exact hmul.le
    obtain ⟨z, hz, hzw⟩ := mem_iUnion₂.mp (hS₀_cov hw1)
    refine mem_iUnion₂.mpr ⟨f z, Finset.mem_image_of_mem f (hS₀_fin.mem_toFinset.mpr hz), ?_⟩
    rw [mem_betaBall_iff] at hzw ⊢
    have hy_eq : y = x₀ + betaUnitDilation β r w := by simp [w, betaUnitDilation_inv_cancel β hr]
    conv_lhs => rw [hy_eq]
    rw [show f z = x₀ + betaUnitDilation β r z from rfl, betaDist_add_left,
      betaDist_betaUnitDilation hβ hr.le]
    linarith [mul_lt_mul_of_pos_left hzw hr]

end BetaBalls

/-! ### 7. Equal-Weight Euclidean Norm Equivalence -/

section ConstWeightEquiv
variable {n : ℕ}

/-- Explicit Euclidean norm equivalence for any equal-weight $\beta$-norm ($\beta_k = c \ge 1/2$):
there exist positive constants $c_1, c_2 > 0$ such that
$c_1 \|x\| \le |x|_\beta \le c_2 \|x\|$ for every $x \in \mathbb{R}^n$. -/
theorem exists_norm_equiv_betaNorm_of_const_weight [NeZero n] {β : Fin n → ℝ} {c : ℝ}
    (hc : (1 / 2 : ℝ) ≤ c) (hβc : ∀ k : Fin n, β k = c) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), c₁ * ‖x‖ ≤ betaNorm β x ∧ betaNorm β x ≤ c₂ * ‖x‖ := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have havg : betaWeightSum β / (n : ℝ) = c := by
    rw [betaWeightSum_def]; simp [hβc, mul_div_cancel_left₀ c hn.ne']
  refine ⟨(√(n : ℝ))⁻¹, (n : ℝ) ^ c, inv_pos.mpr (Real.sqrt_pos.mpr hn),
    Real.rpow_pos_of_pos hn c, fun x ↦ ⟨?_, ?_⟩⟩
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ |x k|)
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin n ↦ |x k|)
    have hM_eq : M = |x k₀| := hk₀
    have hM_nn : 0 ≤ M := by rw [hM_eq]; exact abs_nonneg _
    have hnorm_le : ‖x‖ ≤ √(n : ℝ) * M := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hM_nn, ← Real.sqrt_mul hn.le]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ k : Fin n, ‖x k‖ ^ 2 ≤ ∑ _k : Fin n, M ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (Finset.le_sup' (f := fun j : Fin n ↦ |x j|) (Finset.mem_univ k)) 2
        _ = (n : ℝ) * M ^ 2 := by simp
    have hM_le : M ≤ betaNorm β x := by
      rw [betaNorm_def, havg]
      have hsingle : M ^ (1 / c) ≤ betaCoordSum β x := by
        rw [hM_eq, ← hβc k₀]; exact single_le_betaCoordSum β x k₀
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn _) hsingle hc_pos.le
      rwa [← Real.rpow_mul hM_nn, one_div_mul_cancel hc_pos.ne', Real.rpow_one] at hrpow
    exact (show (√(n : ℝ))⁻¹ * ‖x‖ ≤ M by
      rw [← div_eq_inv_mul, div_le_iff₀' (Real.sqrt_pos.mpr hn)]; exact hnorm_le).trans hM_le
  · have hcoord_le : betaCoordSum β x ≤ (n : ℝ) * ‖x‖ ^ (1 / c) := by
      rw [betaCoordSum_def]
      calc ∑ k : Fin n, |x k| ^ (1 / β k) ≤ ∑ _k : Fin n, ‖x‖ ^ (1 / c) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [hβc k]
              exact Real.rpow_le_rpow (abs_nonneg _)
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k)
                (one_div_pos.mpr hc_pos).le
        _ = (n : ℝ) * ‖x‖ ^ (1 / c) := by simp
    rw [betaNorm_def, havg]
    calc (betaCoordSum β x) ^ c ≤ ((n : ℝ) * ‖x‖ ^ (1 / c)) ^ c :=
          Real.rpow_le_rpow (betaCoordSum_nonneg β x) hcoord_le hc_pos.le
      _ = (n : ℝ) ^ c * (‖x‖ ^ (1 / c)) ^ c :=
          Real.mul_rpow hn.le (Real.rpow_nonneg (norm_nonneg x) _)
      _ = (n : ℝ) ^ c * ‖x‖ := by
          rw [← Real.rpow_mul (norm_nonneg x), one_div_mul_cancel hc_pos.ne', Real.rpow_one]

end ConstWeightEquiv

/-! ### 8. Nontrivial Witnesses on $\mathbb{R}^2$ -/

section Witnesses

/-- Positive non-vacuity witness on $\mathbb{R}^2$: the anisotropic weight $(1/2, 1)$ satisfies
`PaperLib.Metric.IsBetaWeight`. -/
private theorem isBetaWeight_fin_two_anisotropic :
    IsBetaWeight (fun k : Fin 2 ↦ if k = 0 then (1 / 2 : ℝ) else 1) := by
  intro k; fin_cases k <;> norm_num

/-- Negative non-tautology witness on $\mathbb{R}^2$: the weight $(1/4, 1)$ violates
`PaperLib.Metric.IsBetaWeight`. -/
private theorem not_isBetaWeight_fin_two_subhalf :
    ¬ IsBetaWeight (fun k : Fin 2 ↦ if k = 0 then (1 / 4 : ℝ) else 1) := by
  intro h; have h0 := h 0; norm_num at h0

end Witnesses

end PaperLib.Metric
