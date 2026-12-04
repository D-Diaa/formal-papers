module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Covariance Spectral Norm and Lugosi–Mendelson Directional Median Center

Covariance matrix, trace, and $\ell_2 \to \ell_2$ spectral norm APIs on
`EuclideanSpace ℝ (Fin n)`, together with the canonical minimum-Euclidean-norm Lugosi–Mendelson
directional median tournament center, its $1$-Lipschitz regularity, Borel measurability via
strongly convex regularization, and deterministic pigeonhole error bound.

## Main declarations

- `ProbabilityTheory.covOpNorm`: $\ell_2 \to \ell_2$ spectral norm of the canonical covariance
  matrix `TauCeti.covMatrix` on `EuclideanSpace ℝ (Fin n)`, with trace, directional-variance, and
  Rayleigh-quotient identities.
- `ProbabilityTheory.lugosiMendelsonScore`, `ProbabilityTheory.abs_lugosiMendelsonScore_sub_le`,
  `ProbabilityTheory.lugosiMendelsonCenter`, `ProbabilityTheory.measurable_lugosiMendelsonCenter`,
  `ProbabilityTheory.norm_sub_le_two_mul_of_lugosiMendelsonScore_le`: directional median tournament
  score, $1$-Lipschitz bound, unique minimum-norm center, Borel measurability, and deterministic
  pigeonhole error bound.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
  Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

/-! ### Covariance trace and spectral norm on Euclidean spaces -/

section Covariance

/-- Trace of the covariance matrix `TauCeti.covMatrix P` equals the expected squared Euclidean
distance from the mean. -/
theorem trace_covMatrix_eq {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P) :
    (TauCeti.covMatrix P).trace = ∫ x, ‖x - ∫ y, y ∂P‖ ^ 2 ∂P := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP2
    (∫ y, y ∂P)
  simpa using h.symm

/-- The spectral ($\ell_2 \to \ell_2$ operator) norm of `TauCeti.covMatrix P` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def covOpNorm {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ‖(TauCeti.covMatrix P).toEuclideanLin.toContinuousLinearMap‖

/-- Unfolding lemma for `ProbabilityTheory.covOpNorm`. -/
lemma covOpNorm_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    covOpNorm P = ‖(TauCeti.covMatrix P).toEuclideanLin.toContinuousLinearMap‖ := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.covOpNorm`. -/
theorem covOpNorm_nonneg {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    0 ≤ covOpNorm P :=
  norm_nonneg _

/-- The covariance spectral norm of the zero measure is zero. -/
@[simp]
theorem covOpNorm_zero {n : ℕ} :
    covOpNorm (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  have hM : TauCeti.covMatrix (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
    ext i j
    simp [TauCeti.covMatrix_apply, covariance]
  rw [covOpNorm_def, hM]
  simp

/-- The covariance spectral norm of a Dirac point mass is zero. -/
@[simp]
theorem covOpNorm_dirac {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    covOpNorm (Measure.dirac a) = 0 := by
  have hM : TauCeti.covMatrix (Measure.dirac a) = 0 := by
    ext i j
    simp [TauCeti.covMatrix_apply, covariance]
  rw [covOpNorm_def, hM]
  simp

/-- Compatibility of `ProbabilityTheory.covOpNorm` with `Matrix.toEuclideanCLM` and the matrix
$\ell_2$ operator norm. -/
theorem covOpNorm_eq_norm_toEuclideanCLM {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    covOpNorm P = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (TauCeti.covMatrix P)‖ := by
  rw [covOpNorm_def, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_def,
    LinearEquiv.trans_apply]

/-- Quadratic-form representation of directional variance via `TauCeti.covMatrix`. -/
theorem variance_inner_eq {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P)
    (v : EuclideanSpace ℝ (Fin n)) :
    Var[fun x ↦ ⟪v, x⟫; P] = ⟪v, (TauCeti.covMatrix P).toEuclideanLin v⟫ := by
  rw [← covarianceBilin_self hP2 v, TauCeti.covarianceBilin_eq_covMatrix P hP2 v v]

/-- Every directional variance is bounded by `covOpNorm P * ‖v‖ ^ 2`. -/
theorem variance_inner_le {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P)
    (v : EuclideanSpace ℝ (Fin n)) :
    Var[fun x ↦ ⟪v, x⟫; P] ≤ covOpNorm P * ‖v‖ ^ 2 := by
  rw [variance_inner_eq hP2 v, covOpNorm_def]
  set T := (TauCeti.covMatrix P).toEuclideanLin.toContinuousLinearMap
  change ⟪v, T v⟫ ≤ ‖T‖ * ‖v‖ ^ 2
  calc
    ⟪v, T v⟫ ≤ ‖v‖ * ‖T v‖ := real_inner_le_norm v (T v)
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
    _ = ‖T‖ * ‖v‖ ^ 2 := by ring

/-- For any unit vector `v` (`‖v‖ = 1`), the directional variance is at most `covOpNorm P`. -/
theorem variance_inner_le_of_norm_eq_one {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    Var[fun x ↦ ⟪v, x⟫; P] ≤ covOpNorm P := by
  simpa [hv] using variance_inner_le hP2 v

private lemma nonempty_sphere_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩

/-- Variational characterization of `ProbabilityTheory.covOpNorm` as the supremum of directional
variances over the unit sphere when `1 ≤ n`. -/
theorem covOpNorm_eq_iSup_sphere {n : ℕ} (hn : 1 ≤ n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P) :
    covOpNorm P =
      ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Var[fun x ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫; P] := by
  obtain ⟨v₀⟩ := nonempty_sphere_euclideanSpace hn
  rw [covOpNorm_def]
  set T := (TauCeti.covMatrix P).toEuclideanLin.toContinuousLinearMap
  have hsymm :
      LinearMap.IsSymmetric (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix P)
  have hpos : (TauCeti.covMatrix P).toEuclideanLin.IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr (TauCeti.posSemidef_covMatrix P hP2)
  have hray_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ T.rayleighQuotient x := fun x ↦ by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    refine div_nonneg ?_ (sq_nonneg _)
    have hx := hpos.2 x
    simpa [T, real_inner_comm] using hx
  rw [T.norm_eq_iSup_rayleighQuotient hsymm]
  have habs : (fun x : EuclideanSpace ℝ (Fin n) ↦ |T.rayleighQuotient x|) = T.rayleighQuotient := by
    ext x
    exact abs_of_nonneg (hray_nn x)
  rw [habs]
  have hiSup_ne : (⨆ x : EuclideanSpace ℝ (Fin n), T.rayleighQuotient x) =
      ⨆ x : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0}, T.rayleighQuotient x := by
    have hbdd_all : BddAbove (Set.range T.rayleighQuotient) :=
      ⟨‖T‖, fun _ ⟨y, hy⟩ ↦ hy ▸ (le_abs_self _).trans (T.rayleighQuotient_le_norm y)⟩
    have hbdd_sub : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} ↦
        T.rayleighQuotient x) :=
      ⟨‖T‖, fun _ ⟨y, hy⟩ ↦ hy ▸ (le_abs_self _).trans (T.rayleighQuotient_le_norm y)⟩
    have hv0_ne : (v₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero v₀
    have : Nonempty {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} := ⟨⟨v₀, hv0_ne⟩⟩
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun x ↦ ?_
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousLinearMap.rayleighQuotient_apply_zero]
        exact (hray_nn v₀).trans (le_ciSup hbdd_sub ⟨v₀, hv0_ne⟩)
      · exact le_ciSup hbdd_sub ⟨x, hx⟩
    · exact ciSup_le fun x ↦ le_ciSup hbdd_all x.1
  rw [hiSup_ne, T.iSup_rayleigh_eq_iSup_rayleigh_sphere zero_lt_one]
  refine iSup_congr fun v ↦ ?_
  have hv1 : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere v
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hv1,
    one_pow, div_one, variance_inner_eq hP2 v]
  simpa [T] using real_inner_comm (v : EuclideanSpace ℝ (Fin n))
    ((TauCeti.covMatrix P).toEuclideanLin v)

/-- Under a finite second moment, `covOpNorm P ≤ (TauCeti.covMatrix P).trace`. -/
theorem covOpNorm_le_trace_covMatrix {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P) :
    covOpNorm P ≤ (TauCeti.covMatrix P).trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hT0 : (TauCeti.covMatrix P).toEuclideanLin.toContinuousLinearMap = 0 := by
      ext x i
      exact Fin.elim0 i
    simp [covOpNorm_def, hT0, Matrix.trace]
  · rw [covOpNorm_eq_iSup_sphere hn hP2, trace_covMatrix_eq hP2]
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      nonempty_sphere_euclideanSpace hn
    refine ciSup_le fun v ↦ ?_
    set μ := ∫ y, y ∂P
    have hvar : Var[fun x ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫; P] =
        ∫ x, ⟪(v : EuclideanSpace ℝ (Fin n)), x - μ⟫ ^ 2 ∂P := by
      rw [← covarianceBilin_self hP2 v, covarianceBilin_apply hP2 v v]
      simp [μ, sq]
    rw [hvar]
    have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - μ‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hP2.sub (memLp_const μ)).aestronglyMeasurable).mp
        (hP2.sub (memLp_const μ))
    have hinner_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪(v : EuclideanSpace ℝ (Fin n)), x - μ⟫ ^ 2) P := by
      refine hsq_int.mono' ?_ (ae_of_all P fun x ↦ ?_)
      · exact (((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).measurable
          |>.aestronglyMeasurable)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcs := abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin n)) (x - μ)
        rw [norm_eq_of_mem_sphere v, one_mul] at hcs
        exact sq_le_sq.mpr (by simpa using hcs)
    refine integral_mono hinner_int hsq_int fun x ↦ ?_
    have hcs := abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin n)) (x - μ)
    rw [norm_eq_of_mem_sphere v, one_mul] at hcs
    exact sq_le_sq.mpr (by simpa using hcs)

end Covariance

/-! ### Lugosi–Mendelson Directional Median Score and Canonical Measurable Center -/

section LugosiMendelsonCenter

private lemma orderStatistic_const_real {k : ℕ} (r : Fin k) (c : ℝ) :
    TauCeti.orderStatistic r (fun _ : Fin k ↦ c) = c := by
  rw [TauCeti.orderStatistic_def]

private lemma orderStatistic_mono_real {k : ℕ} (r : Fin k) {x y : Fin k → ℝ}
    (h : ∀ j, x j ≤ y j) :
    TauCeti.orderStatistic r x ≤ TauCeti.orderStatistic r y := by
  rw [TauCeti.orderStatistic_le_iff]
  have hy : (r : ℕ) < (Finset.univ.filter fun j : Fin k ↦
      y j ≤ TauCeti.orderStatistic r y).card :=
    (TauCeti.orderStatistic_le_iff r y (TauCeti.orderStatistic r y)).mp le_rfl
  exact lt_of_lt_of_le hy <| Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (h j).trans hj

private lemma orderStatistic_add_const_real {k : ℕ} (r : Fin k) (x : Fin k → ℝ) (c : ℝ) :
    TauCeti.orderStatistic r (fun j ↦ x j + c) = TauCeti.orderStatistic r x + c :=
  TauCeti.orderStatistic_comp_of_monotone (fun t ↦ t + c) (monotone_id.add_const c) r x

private lemma orderStatistic_sub_const_real {k : ℕ} (r : Fin k) (x : Fin k → ℝ) (c : ℝ) :
    TauCeti.orderStatistic r (fun j ↦ x j - c) = TauCeti.orderStatistic r x - c := by
  simpa [sub_eq_add_neg] using orderStatistic_add_const_real r x (-c)

/-- The Lugosi–Mendelson directional median score of a candidate center `a` relative to bucket
means `Z : Fin k → EuclideanSpace ℝ (Fin n)` (`1 ≤ k`): the supremum over the unit sphere of the
`⌊k / 2⌋`-th order statistic of directional projections `⟪Z j - a, u⟫`. -/
noncomputable def lugosiMendelsonScore {n k : ℕ} (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    TauCeti.orderStatistic ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫)

/-- Unfolding lemma for `ProbabilityTheory.lugosiMendelsonScore`. -/
lemma lugosiMendelsonScore_def {n k : ℕ} (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    lugosiMendelsonScore hk Z a =
      ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        TauCeti.orderStatistic ⟨k / 2, by omega⟩
          (fun j ↦ ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫) := by
  rfl

/-- The directional median score of a constant bucket tuple evaluated at its own value is zero. -/
@[simp]
theorem lugosiMendelsonScore_const_self {n k : ℕ} (hk : 1 ≤ k) (a : EuclideanSpace ℝ (Fin n)) :
    lugosiMendelsonScore hk (fun _ ↦ a) a = 0 := by
  rw [lugosiMendelsonScore_def]
  simp only [sub_self, inner_zero_left, orderStatistic_const_real]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun u ↦ by
        have h1 : ‖(u : EuclideanSpace ℝ (Fin 0))‖ = 1 := norm_eq_of_mem_sphere u
        have h0 : (u : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
        simp [h0] at h1⟩
    exact Real.iSup_of_isEmpty _
  · have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      nonempty_sphere_euclideanSpace hn
    exact ciSup_const

private lemma dirMedian_le_norm_add {n k : ℕ} (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    TauCeti.orderStatistic ⟨k / 2, by omega⟩
        (fun j ↦ ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫) ≤
      ‖Z‖ + ‖a‖ := by
  have hb : ∀ j : Fin k, ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫ ≤ ‖Z‖ + ‖a‖ := fun j ↦ by
    calc
      ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫ ≤
          ‖Z j - a‖ * ‖(u : EuclideanSpace ℝ (Fin n))‖ := real_inner_le_norm _ _
      _ = ‖Z j - a‖ := by rw [norm_eq_of_mem_sphere u, mul_one]
      _ ≤ ‖Z j‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ ‖Z‖ + ‖a‖ := by gcongr; exact norm_le_pi_norm Z j
  exact (orderStatistic_mono_real _ hb).trans_eq (orderStatistic_const_real _ _)

private lemma bddAbove_range_dirMedian {n k : ℕ} (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      TauCeti.orderStatistic ⟨k / 2, by omega⟩
        (fun j ↦ ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫)) :=
  ⟨‖Z‖ + ‖a‖, fun _ ⟨u, hu⟩ ↦ hu ▸ dirMedian_le_norm_add hk Z a u⟩

private lemma lugosiMendelsonScore_nonneg {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lugosiMendelsonScore hk Z a := by
  obtain ⟨u₀⟩ := nonempty_sphere_euclideanSpace hn
  have hneg : (-u₀ : EuclideanSpace ℝ (Fin n)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [norm_eq_of_mem_sphere u₀]
  have hor : 0 ≤ TauCeti.orderStatistic ⟨k / 2, by omega⟩
        (fun j ↦ ⟪Z j - a, (u₀ : EuclideanSpace ℝ (Fin n))⟫) ∨
      0 ≤ TauCeti.orderStatistic ⟨k / 2, by omega⟩
        (fun j ↦ ⟪Z j - a, (-u₀ : EuclideanSpace ℝ (Fin n))⟫) := by
    by_contra hboth
    push Not at hboth
    let S₁ := Finset.univ.filter fun j : Fin k ↦ ⟪Z j - a, (u₀ : EuclideanSpace ℝ (Fin n))⟫ < 0
    let S₂ := Finset.univ.filter fun j : Fin k ↦ ⟪Z j - a, (-u₀ : EuclideanSpace ℝ (Fin n))⟫ < 0
    have h1 : k / 2 < S₁.card := (TauCeti.orderStatistic_lt_iff _ _ 0).mp hboth.1
    have h2 : k / 2 < S₂.card := (TauCeti.orderStatistic_lt_iff _ _ 0).mp hboth.2
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, inner_neg_right,
        neg_lt_zero] at hj1 hj2
      linarith
    have hcard : S₁.card + S₂.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa [Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ S₂)
    omega
  rw [lugosiMendelsonScore_def]
  have hbdd := bddAbove_range_dirMedian hk Z a
  rcases hor with hpos | hneg'
  · exact hpos.trans (le_ciSup hbdd u₀)
  · exact hneg'.trans (le_ciSup hbdd ⟨(-u₀ : EuclideanSpace ℝ (Fin n)), hneg⟩)

private lemma lugosiMendelsonScore_zero_le_norm {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) :
    lugosiMendelsonScore hk Z 0 ≤ ‖Z‖ := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    nonempty_sphere_euclideanSpace hn
  rw [lugosiMendelsonScore_def]
  refine ciSup_le fun u ↦ ?_
  simpa using dirMedian_le_norm_add hk Z 0 u

private lemma norm_sub_norm_le_lugosiMendelsonScore {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    ‖a‖ - ‖Z‖ ≤ lugosiMendelsonScore hk Z a := by
  by_cases ha : a = 0
  · subst ha
    have hnn := lugosiMendelsonScore_nonneg hn hk Z 0
    have hZn : 0 ≤ ‖Z‖ := norm_nonneg Z
    simp only [norm_zero, zero_sub]
    linarith
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u₀ : EuclideanSpace ℝ (Fin n) := -(‖a‖⁻¹ • a)
    have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [u₀, norm_smul, inv_mul_cancel₀ ha_pos.ne']
    have hlow : ∀ j : Fin k, ‖a‖ - ‖Z‖ ≤ ⟪Z j - a, u₀⟫ := fun j ↦ by
      have hinner_a : ⟪a, u₀⟫ = -‖a‖ := by
        simp [u₀, inner_neg_right, inner_smul_right, sq, inv_mul_cancel_left₀ ha_pos.ne']
      have hcs : |⟪Z j, u₀⟫| ≤ ‖Z‖ := by
        calc
          |⟪Z j, u₀⟫| ≤ ‖Z j‖ * ‖u₀‖ := abs_real_inner_le_norm _ _
          _ = ‖Z j‖ := by rw [mem_sphere_zero_iff_norm.mp hu₀_mem, mul_one]
          _ ≤ ‖Z‖ := norm_le_pi_norm Z j
      rw [inner_sub_left, hinner_a]
      linarith [(abs_le.mp hcs).1]
    have hord : ‖a‖ - ‖Z‖ ≤
        TauCeti.orderStatistic ⟨k / 2, by omega⟩ (fun j ↦ ⟪Z j - a, u₀⟫) :=
      (orderStatistic_const_real _ _).symm.trans_le (orderStatistic_mono_real _ hlow)
    rw [lugosiMendelsonScore_def]
    exact hord.trans (le_ciSup (bddAbove_range_dirMedian hk Z a) ⟨u₀, hu₀_mem⟩)

private lemma lugosiMendelsonScore_sub_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z Z' : Fin k → EuclideanSpace ℝ (Fin n)) (a a' : EuclideanSpace ℝ (Fin n)) :
    lugosiMendelsonScore hk Z a - lugosiMendelsonScore hk Z' a' ≤ ‖Z - Z'‖ + ‖a - a'‖ := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    nonempty_sphere_euclideanSpace hn
  rw [sub_le_iff_le_add', lugosiMendelsonScore_def]
  refine ciSup_le fun u ↦ ?_
  have hpt : ∀ j : Fin k, ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫ ≤
      ⟪Z' j - a', (u : EuclideanSpace ℝ (Fin n))⟫ + (‖Z - Z'‖ + ‖a - a'‖) := fun j ↦ by
    have hdiff : ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫ -
        ⟪Z' j - a', (u : EuclideanSpace ℝ (Fin n))⟫ =
        ⟪(Z j - Z' j) - (a - a'), (u : EuclideanSpace ℝ (Fin n))⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have hle : ⟪(Z j - Z' j) - (a - a'), (u : EuclideanSpace ℝ (Fin n))⟫ ≤
        ‖Z - Z'‖ + ‖a - a'‖ := by
      calc
        ⟪(Z j - Z' j) - (a - a'), (u : EuclideanSpace ℝ (Fin n))⟫
          ≤ ‖(Z j - Z' j) - (a - a')‖ * ‖(u : EuclideanSpace ℝ (Fin n))‖ := real_inner_le_norm _ _
        _ = ‖(Z j - Z' j) - (a - a')‖ := by rw [norm_eq_of_mem_sphere u, mul_one]
        _ ≤ ‖Z j - Z' j‖ + ‖a - a'‖ := norm_sub_le _ _
        _ ≤ ‖Z - Z'‖ + ‖a - a'‖ := by
          gcongr; simpa [Pi.sub_apply] using norm_le_pi_norm (Z - Z') j
    linarith
  have h1 : TauCeti.orderStatistic ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫) ≤
      TauCeti.orderStatistic ⟨k / 2, by omega⟩
        (fun j ↦ ⟪Z' j - a', (u : EuclideanSpace ℝ (Fin n))⟫) + (‖Z - Z'‖ + ‖a - a'‖) :=
    (orderStatistic_mono_real _ hpt).trans_eq (orderStatistic_add_const_real _ _ _)
  have h2 : TauCeti.orderStatistic ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Z' j - a', (u : EuclideanSpace ℝ (Fin n))⟫) ≤ lugosiMendelsonScore hk Z' a' := by
    rw [lugosiMendelsonScore_def]
    exact le_ciSup (bddAbove_range_dirMedian hk Z' a') u
  linarith

/-- Joint $1$-Lipschitz bound for `ProbabilityTheory.lugosiMendelsonScore` in `(Z, a)`. -/
theorem abs_lugosiMendelsonScore_sub_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z Z' : Fin k → EuclideanSpace ℝ (Fin n)) (a a' : EuclideanSpace ℝ (Fin n)) :
    |lugosiMendelsonScore hk Z a - lugosiMendelsonScore hk Z' a'| ≤ ‖Z - Z'‖ + ‖a - a'‖ := by
  rw [abs_le]
  refine ⟨?_, lugosiMendelsonScore_sub_le hn hk Z Z' a a'⟩
  have h := lugosiMendelsonScore_sub_le hn hk Z' Z a' a
  rw [norm_sub_rev Z' Z, norm_sub_rev a' a] at h
  linarith

private lemma continuous_lugosiMendelsonScore_right {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) :
    Continuous (lugosiMendelsonScore hk Z) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hb ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hb
  have h := abs_lugosiMendelsonScore_sub_le hn hk Z Z b a
  rw [sub_self, norm_zero, zero_add] at h
  exact h.trans_lt hb

private lemma lugosiMendelsonScore_midpoint_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a b : EuclideanSpace ℝ (Fin n)) :
    lugosiMendelsonScore hk Z ((2 : ℝ)⁻¹ • (a + b)) ≤
      (lugosiMendelsonScore hk Z a + lugosiMendelsonScore hk Z b) / 2 := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    nonempty_sphere_euclideanSpace hn
  rw [lugosiMendelsonScore_def]
  refine ciSup_le fun u ↦ ?_
  have hsub : (fun j : Fin k ↦ ⟪Z j - (2 : ℝ)⁻¹ • (a + b), (u : EuclideanSpace ℝ (Fin n))⟫) =
      fun j : Fin k ↦ ⟪Z j, (u : EuclideanSpace ℝ (Fin n))⟫ -
        (⟪a, (u : EuclideanSpace ℝ (Fin n))⟫ + ⟪b, (u : EuclideanSpace ℝ (Fin n))⟫) / 2 := by
    ext j; rw [inner_sub_left, inner_smul_left, inner_add_left]; simp only [conj_trivial]; ring
  rw [hsub, orderStatistic_sub_const_real]
  have ha : TauCeti.orderStatistic ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Z j - a, (u : EuclideanSpace ℝ (Fin n))⟫) ≤ lugosiMendelsonScore hk Z a := by
    rw [lugosiMendelsonScore_def]; exact le_ciSup (bddAbove_range_dirMedian hk Z a) u
  have hb : TauCeti.orderStatistic ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Z j - b, (u : EuclideanSpace ℝ (Fin n))⟫) ≤ lugosiMendelsonScore hk Z b := by
    rw [lugosiMendelsonScore_def]; exact le_ciSup (bddAbove_range_dirMedian hk Z b) u
  have ha' : TauCeti.orderStatistic ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Z j, (u : EuclideanSpace ℝ (Fin n))⟫) -
      ⟪a, (u : EuclideanSpace ℝ (Fin n))⟫ ≤ lugosiMendelsonScore hk Z a := by
    rw [← orderStatistic_sub_const_real]
    convert ha using 2
    ext j
    exact (inner_sub_left _ _ _).symm
  have hb' : TauCeti.orderStatistic ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Z j, (u : EuclideanSpace ℝ (Fin n))⟫) -
      ⟪b, (u : EuclideanSpace ℝ (Fin n))⟫ ≤ lugosiMendelsonScore hk Z b := by
    rw [← orderStatistic_sub_const_real]
    convert hb using 2
    ext j
    exact (inner_sub_left _ _ _).symm
  linarith

private lemma norm_midpoint_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 - ‖a - b‖ ^ 2 / 4 := by
  have hpar := parallelogram_law_with_norm ℝ a b
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  linarith

private noncomputable def lmRegObj {n k : ℕ} (hk : 1 ≤ k) (ε : ℝ)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lugosiMendelsonScore hk Z a + ε * ‖a‖ ^ 2

private lemma lmRegObj_midpoint_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a b : EuclideanSpace ℝ (Fin n)) :
    lmRegObj hk ε Z ((2 : ℝ)⁻¹ • (a + b)) + ε / 4 * ‖a - b‖ ^ 2 ≤
      (lmRegObj hk ε Z a + lmRegObj hk ε Z b) / 2 := by
  simp only [lmRegObj]
  have h1 := lugosiMendelsonScore_midpoint_le hn hk Z a b
  have h2 := norm_midpoint_sq a b
  nlinarith

private lemma exists_global_min_of_coercive {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ a, R < ‖a‖ → f 0 < f a) :
    ∃ a₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ b, f a₀ ≤ f b := by
  have hB : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
    hB.exists_isMinOn ⟨0, Metric.mem_closedBall_self hR⟩ hf.continuousOn
  refine ⟨a₀, ha₀_mem, fun b ↦ ?_⟩
  by_cases hb : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · exact ha₀_min hb
  · have hlt : R < ‖b‖ := lt_of_not_ge (fun h ↦ hb (mem_closedBall_zero_iff.mpr h))
    exact (ha₀_min (Metric.mem_closedBall_self hR)).trans (hcoer b hlt).le

private lemma exists_unique_lmRegMin {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∃! a : EuclideanSpace ℝ (Fin n), ∀ b : EuclideanSpace ℝ (Fin n),
      lmRegObj hk ε Z a ≤ lmRegObj hk ε Z b := by
  have hcont : Continuous (lmRegObj hk ε Z) :=
    (continuous_lugosiMendelsonScore_right hn hk Z).add
      (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨a₀, _, ha₀_global⟩ := exists_global_min_of_coercive hcont (by positivity : 0 ≤ 2 * ‖Z‖)
    fun b hb ↦ by
      have h0 := lugosiMendelsonScore_zero_le_norm hn hk Z
      have hcoer := norm_sub_norm_le_lugosiMendelsonScore hn hk Z b
      have hnn : 0 ≤ ε * ‖b‖ ^ 2 := by positivity
      simp only [lmRegObj, norm_zero, sq, mul_zero, add_zero]
      linarith
  refine ⟨a₀, ha₀_global, fun a₁ ha₁ ↦ ?_⟩
  have hmid := lmRegObj_midpoint_le hn hk hε Z a₁ a₀
  have hmul : ε / 4 * ‖a₁ - a₀‖ ^ 2 ≤ 0 := by
    linarith [ha₁ ((2 : ℝ)⁻¹ • (a₁ + a₀)), ha₁ a₀, ha₀_global a₁]
  have hsq : ‖a₁ - a₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

private noncomputable def lmRegMin {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (exists_unique_lmRegMin hn hk hε Z).exists.choose

private lemma lmRegMin_isMin {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)) :
    lmRegObj hk ε Z (lmRegMin hn hk hε Z) ≤ lmRegObj hk ε Z b :=
  (exists_unique_lmRegMin hn hk hε Z).exists.choose_spec b

private lemma continuous_lmRegMin {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Continuous (lmRegMin hn hk hε) := by
  rw [Metric.continuous_iff]
  intro Z δ hδ
  refine ⟨ε * δ ^ 2 / 2, by positivity, fun Z' hZ' ↦ ?_⟩
  rw [dist_eq_norm] at hZ' ⊢
  set a := lmRegMin hn hk hε Z'
  set b := lmRegMin hn hk hε Z
  have h1 : ε / 2 * ‖a - b‖ ^ 2 ≤ lmRegObj hk ε Z' b - lmRegObj hk ε Z' a := by
    linarith [lmRegObj_midpoint_le hn hk hε Z' a b,
      lmRegMin_isMin hn hk hε Z' ((2 : ℝ)⁻¹ • (a + b))]
  have h2 : ε / 2 * ‖a - b‖ ^ 2 ≤ lmRegObj hk ε Z a - lmRegObj hk ε Z b := by
    have hm := lmRegObj_midpoint_le hn hk hε Z b a
    rw [norm_sub_rev b a] at hm
    linarith [lmRegMin_isMin hn hk hε Z ((2 : ℝ)⁻¹ • (b + a))]
  have hdiff1 := lugosiMendelsonScore_sub_le hn hk Z' Z b b
  have hdiff2 := lugosiMendelsonScore_sub_le hn hk Z Z' a a
  rw [sub_self, norm_zero, add_zero] at hdiff1 hdiff2
  rw [norm_sub_rev Z Z'] at hdiff2
  simp only [lmRegObj] at h1 h2
  have hmul : ε * ‖a - b‖ ^ 2 < ε * δ ^ 2 := by linarith
  have hsq : ‖a - b‖ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left hmul hε.le
  nlinarith [norm_nonneg (a - b)]

private lemma exists_lugosiMendelsonCenter {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∃ c : EuclideanSpace ℝ (Fin n),
      (∀ a, lugosiMendelsonScore hk Z c ≤ lugosiMendelsonScore hk Z a) ∧
      ∀ a, (∀ b, lugosiMendelsonScore hk Z a ≤ lugosiMendelsonScore hk Z b) → ‖c‖ ≤ ‖a‖ := by
  have hcont := continuous_lugosiMendelsonScore_right hn hk Z
  obtain ⟨a₀, _, ha₀_global⟩ := exists_global_min_of_coercive hcont (by positivity : 0 ≤ 2 * ‖Z‖)
    fun b hb ↦ by
      linarith [lugosiMendelsonScore_zero_le_norm hn hk Z,
        norm_sub_norm_le_lugosiMendelsonScore hn hk Z b]
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {a | lugosiMendelsonScore hk Z a ≤ lugosiMendelsonScore hk Z a₀}
  have hK_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ‖Z‖) := fun a ha ↦ by
    rw [mem_closedBall_zero_iff]
    have h0 := (ha₀_global 0).trans (lugosiMendelsonScore_zero_le_norm hn hk Z)
    have hcoer := norm_sub_norm_le_lugosiMendelsonScore hn hk Z a
    have ha' : lugosiMendelsonScore hk Z a ≤ lugosiMendelsonScore hk Z a₀ := ha
    linarith
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ‖Z‖)).of_isClosed_subset
      (isClosed_le hcont continuous_const) hK_sub
  obtain ⟨c, hc_mem, hc_min⟩ :=
    hK_compact.exists_isMinOn ⟨a₀, (le_rfl : lugosiMendelsonScore hk Z a₀ ≤ _)⟩
      continuous_norm.continuousOn
  exact ⟨c, fun a ↦ hc_mem.trans (ha₀_global a), fun a ha ↦ hc_min (ha a₀)⟩

private lemma eq_of_lugosiMendelsonCenter_spec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Z : Fin k → EuclideanSpace ℝ (Fin n)} {c c' : EuclideanSpace ℝ (Fin n)}
    (hc_min : ∀ a, lugosiMendelsonScore hk Z c ≤ lugosiMendelsonScore hk Z a)
    (hc_norm : ∀ a, (∀ b, lugosiMendelsonScore hk Z a ≤ lugosiMendelsonScore hk Z b) → ‖c‖ ≤ ‖a‖)
    (hc'_min : ∀ a, lugosiMendelsonScore hk Z c' ≤ lugosiMendelsonScore hk Z a)
    (hc'_norm : ∀ a, (∀ b, lugosiMendelsonScore hk Z a ≤ lugosiMendelsonScore hk Z b) →
      ‖c'‖ ≤ ‖a‖) :
    c' = c := by
  have hmid_min : ∀ b, lugosiMendelsonScore hk Z ((2 : ℝ)⁻¹ • (c' + c)) ≤
      lugosiMendelsonScore hk Z b := fun b ↦
    (lugosiMendelsonScore_midpoint_le hn hk Z c' c).trans (by linarith [hc'_min b, hc_min b])
  have heq : ‖c'‖ = ‖c‖ := le_antisymm (hc'_norm c hc_min) (hc_norm c' hc'_min)
  have hle_mid := hc_norm _ hmid_min
  have hpar := norm_midpoint_sq c' c
  rw [heq] at hpar
  have hsq_mid : ‖c‖ ^ 2 ≤ ‖(2 : ℝ)⁻¹ • (c' + c)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg c) hle_mid 2
  have hsq : ‖c' - c‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- The canonical Lugosi–Mendelson tournament center of bucket means
`Z : Fin k → EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `1 ≤ k`): the unique minimum-Euclidean-norm global
minimizer of `ProbabilityTheory.lugosiMendelsonScore`. -/
noncomputable def lugosiMendelsonCenter {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (exists_lugosiMendelsonCenter hn hk Z).choose

/-- `ProbabilityTheory.lugosiMendelsonCenter` achieves the global minimum of
`ProbabilityTheory.lugosiMendelsonScore`. -/
theorem lugosiMendelsonCenter_isMin {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    lugosiMendelsonScore hk Z (lugosiMendelsonCenter hn hk Z) ≤ lugosiMendelsonScore hk Z a :=
  (exists_lugosiMendelsonCenter hn hk Z).choose_spec.1 a

/-- Among all global minimizers of `ProbabilityTheory.lugosiMendelsonScore`,
`ProbabilityTheory.lugosiMendelsonCenter` has minimum Euclidean norm. -/
theorem lugosiMendelsonCenter_norm_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) {a : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ b, lugosiMendelsonScore hk Z a ≤ lugosiMendelsonScore hk Z b) :
    ‖lugosiMendelsonCenter hn hk Z‖ ≤ ‖a‖ :=
  (exists_lugosiMendelsonCenter hn hk Z).choose_spec.2 a ha

private lemma lmRegMin_norm_le_center {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) :
    ‖lmRegMin hn hk hε Z‖ ≤ ‖lugosiMendelsonCenter hn hk Z‖ := by
  have hreg := lmRegMin_isMin hn hk hε Z (lugosiMendelsonCenter hn hk Z)
  have hsc := lugosiMendelsonCenter_isMin hn hk Z (lmRegMin hn hk hε Z)
  simp only [lmRegObj] at hreg
  have hmul : ε * ‖lmRegMin hn hk hε Z‖ ^ 2 ≤ ε * ‖lugosiMendelsonCenter hn hk Z‖ ^ 2 := by
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hmul hε)

private lemma lmRegMin_score_le_center_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (Z : Fin k → EuclideanSpace ℝ (Fin n)) :
    lugosiMendelsonScore hk Z (lmRegMin hn hk hε Z) ≤
      lugosiMendelsonScore hk Z (lugosiMendelsonCenter hn hk Z) +
        ε * ‖lugosiMendelsonCenter hn hk Z‖ ^ 2 := by
  have hreg := lmRegMin_isMin hn hk hε Z (lugosiMendelsonCenter hn hk Z)
  simp only [lmRegObj] at hreg
  have hnn : 0 ≤ ε * ‖lmRegMin hn hk hε Z‖ ^ 2 := by positivity
  linarith

private lemma tendsto_lmRegMin_lugosiMendelsonCenter {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Z : Fin k → EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun N : ℕ ↦ lmRegMin hn hk (by positivity : (0 : ℝ) < ((N : ℝ) + 1)⁻¹) Z)
      atTop (𝓝 (lugosiMendelsonCenter hn hk Z)) := by
  set c := lugosiMendelsonCenter hn hk Z
  have hball : ∀ N : ℕ,
      lmRegMin hn hk (by positivity : (0 : ℝ) < ((N : ℝ) + 1)⁻¹) Z ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖c‖ := fun N ↦
    mem_closedBall_zero_iff.mpr (lmRegMin_norm_le_center hn hk _ Z)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hε : ∀ N : ℕ, (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := fun N ↦ by positivity
  choose next hnext_ge hnext_dist using hfreq
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ m)) (hnext_ge (φ m + 1))
  have hφ_dist : ∀ m : ℕ, δ ≤ dist (lmRegMin hn hk (hε (φ m)) Z) c := fun m ↦ by
    cases m with
    | zero => exact hnext_dist 0
    | succ m => exact hnext_dist (φ m + 1)
  obtain ⟨aStar, haStar_mem, ψ, hψ_strict, haStar_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖c‖).tendsto_subseq
      (fun m ↦ hball (φ m))
  have haStar_norm : ‖aStar‖ ≤ ‖c‖ := mem_closedBall_zero_iff.mp haStar_mem
  have hlim_score : Tendsto (fun m ↦ lugosiMendelsonScore hk Z
      (lmRegMin hn hk (hε (φ (ψ m))) Z))
      atTop (𝓝 (lugosiMendelsonScore hk Z aStar)) :=
    ((continuous_lugosiMendelsonScore_right hn hk Z).tendsto aStar).comp haStar_lim
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      lugosiMendelsonScore hk Z c + ((Nat.cast (φ (ψ m)) : ℝ) + 1)⁻¹ * ‖c‖ ^ 2)
      atTop (𝓝 (lugosiMendelsonScore hk Z c)) := by
    have hcomp : Tendsto (fun m : ℕ ↦ ((Nat.cast (φ (ψ m)) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp
          (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop)).atTop_add tendsto_const_nhds)
    have hmul0 : Tendsto (fun m : ℕ ↦ ((Nat.cast (φ (ψ m)) : ℝ) + 1)⁻¹ * ‖c‖ ^ 2) atTop (𝓝 0) := by
      simpa [zero_mul] using hcomp.mul_const (‖c‖ ^ 2)
    simpa [add_zero] using tendsto_const_nhds.add hmul0
  have haStar_score_le : lugosiMendelsonScore hk Z aStar ≤ lugosiMendelsonScore hk Z c :=
    le_of_tendsto_of_tendsto hlim_score hlim_rhs
      (Eventually.of_forall fun m ↦ lmRegMin_score_le_center_add hn hk _ Z)
  have haStar_eq : aStar = c := eq_of_lugosiMendelsonCenter_spec hn hk
    (lugosiMendelsonCenter_isMin hn hk Z)
    (fun _ hb ↦ lugosiMendelsonCenter_norm_le hn hk Z hb)
    (fun b ↦ haStar_score_le.trans (lugosiMendelsonCenter_isMin hn hk Z b))
    (fun _ hb ↦ haStar_norm.trans (lugosiMendelsonCenter_norm_le hn hk Z hb))
  have hdist_lim : Tendsto (fun m ↦ dist
      (lmRegMin hn hk (hε (φ (ψ m))) Z) c) atTop (𝓝 0) := by
    simpa [haStar_eq, dist_self] using haStar_lim.dist (tendsto_const_nhds (x := c))
  have hle_zero : δ ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun m ↦ hφ_dist (ψ m))
  linarith

/-- Borel measurability of `ProbabilityTheory.lugosiMendelsonCenter`, proved by realizing it as
the pointwise limit of continuous strongly-convex regularized minimizers. -/
theorem measurable_lugosiMendelsonCenter {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Measurable (lugosiMendelsonCenter hn hk) :=
  measurable_of_tendsto_metrizable
    (fun N ↦ (continuous_lmRegMin hn hk (by positivity : (0 : ℝ) < ((N : ℝ) + 1)⁻¹)).measurable)
    (tendsto_pi_nhds.mpr (tendsto_lmRegMin_lugosiMendelsonCenter hn hk))

/-- **Deterministic Lugosi–Mendelson pigeonhole bound**: if both `μ` and `a` have directional
median score at most `r` relative to `Z : Fin k → EuclideanSpace ℝ (Fin n)`, then
`‖a - μ‖ ≤ 2 * r`. -/
theorem norm_sub_le_two_mul_of_lugosiMendelsonScore_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Z : Fin k → EuclideanSpace ℝ (Fin n)} {μ a : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hμ : lugosiMendelsonScore hk Z μ ≤ r) (ha : lugosiMendelsonScore hk Z a ≤ r) :
    ‖a - μ‖ ≤ 2 * r := by
  by_cases hEq : a = μ
  · subst hEq
    have hr : 0 ≤ r := (lugosiMendelsonScore_nonneg hn hk Z a).trans hμ
    simp only [sub_self, norm_zero]
    linarith
  · have hpos : 0 < ‖a - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
    let u : EuclideanSpace ℝ (Fin n) := ‖a - μ‖⁻¹ • (a - μ)
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hneg_u_mem : -u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simpa using hu_mem
    have hμu : TauCeti.orderStatistic ⟨k / 2, by omega⟩ (fun j ↦ ⟪Z j - μ, u⟫) ≤ r := by
      rw [lugosiMendelsonScore_def] at hμ
      exact (le_ciSup (bddAbove_range_dirMedian hk Z μ) ⟨u, hu_mem⟩).trans hμ
    have hau : TauCeti.orderStatistic ⟨k / 2, by omega⟩ (fun j ↦ ⟪Z j - a, -u⟫) ≤ r := by
      rw [lugosiMendelsonScore_def] at ha
      exact (le_ciSup (bddAbove_range_dirMedian hk Z a) ⟨-u, hneg_u_mem⟩).trans ha
    let A := Finset.univ.filter fun j : Fin k ↦ ⟪Z j - μ, u⟫ ≤ r
    let B := Finset.univ.filter fun j : Fin k ↦ ⟪Z j - a, -u⟫ ≤ r
    have hA : k / 2 < A.card := (TauCeti.orderStatistic_le_iff _ _ r).mp hμu
    have hB : k / 2 < B.card := (TauCeti.orderStatistic_le_iff _ _ r).mp hau
    have hne : (A ∩ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hcard := Finset.card_union_add_card_inter A B
      rw [hempty, Finset.card_empty, add_zero] at hcard
      have hunion : (A ∪ B).card ≤ k := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
      omega
    obtain ⟨j, hj⟩ := hne
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hinner : ⟪a - μ, u⟫ = ‖a - μ‖ := by
      simp [u, inner_smul_right, sq, inv_mul_cancel_left₀ hpos.ne']
    have hsplit : ⟪a - μ, u⟫ = ⟪Z j - a, -u⟫ + ⟪Z j - μ, u⟫ := by
      rw [inner_neg_right, ← inner_neg_left, ← inner_add_left]; congr 1; abel
    linarith [hj.1, hj.2]

end LugosiMendelsonCenter

end ProbabilityTheory
