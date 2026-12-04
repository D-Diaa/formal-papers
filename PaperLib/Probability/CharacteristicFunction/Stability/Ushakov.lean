module

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Probability.ExtremeValue.AngularDependence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Ushakov's Characteristic-Function Bound, Gaussian Smoothing, and Continuous Logarithm Lifting

This module establishes quantitative local quadratic bounds for characteristic functions of Borel
probability measures on finite-dimensional Euclidean spaces, together with Gaussian-smoothed
uniform upper and lower bounds, affine/subspace reduction, and continuous logarithm lifting on
convex domains:

1. **Finite-dimensional coordinate norms (`EuclideanSpace.l1Norm` and extensions for
   `ProbabilityTheory.linftyNorm`)**:
   additional algebraic lemmas for `ProbabilityTheory.linftyNorm` (reused from
   `PaperLib.Probability.ExtremeValue.AngularDependence`), $\ell_1$/$\ell_\infty$ comparisons
   and sublevel convexity for `EuclideanSpace.l1Norm` (reused from
   `PaperLib.Optimization.SparseSphere.Basic`), $\ell_1$-ball volume, and Gaussian tail bounds.
2. **Hyperplane non-concentration and Ushakov's quadratic upper bound**:
   `PaperLib.ProbabilityTheory.IsHyperplaneConcentrated` characterizes Borel measures supported
   a.e. on a proper affine hyperplane, and
   `PaperLib.ProbabilityTheory.norm_charFun_le_one_sub_sq_of_not_isHyperplaneConcentrated` proves
   that every non-hyperplane-concentrated probability measure satisfies
   `‖charFun μ t‖ ≤ 1 - c * t.l1Norm ^ 2` near `0`, accompanied by positive and negative witnesses
   `multivariateGaussian 0 1` and `Measure.dirac 0`.
3. **Uniform bounds under Gaussian smoothing**:
   `PaperLib.ProbabilityTheory.exists_pos_norm_charFun_conv_multivariateGaussian_le` provides a
   quadratic upper bound for `‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖` near `0` with constants
   depending only on `Q_Z` (independent of `μ`), and
   `PaperLib.ProbabilityTheory.exists_pos_le_norm_charFun_conv_multivariateGaussian` gives a
   uniform positive lower bound depending only on `(M, Q_Z, d)` whenever `∫ x, ‖x‖ ^ 2 ∂μ ≤ M`
   with finite second moment.
4. **Subspace support reduction**:
   `PaperLib.ProbabilityTheory.exists_submodule_charFun_reduction` decomposes
   `EuclideanSpace ℝ (Fin d)` into an orthogonal complement `Sᗮ` where
   `charFun μ t = cexp (⟪t, m⟫ * I)` (modulus `1`) and a linear subspace `S` on which
   `‖charFun μ t‖` satisfies a quadratic upper bound near `0` when `S ≠ ⊥`.
5. **Continuous logarithm lifting on convex sets**:
   `PaperLib.ProbabilityTheory.exists_continuous_cexp_eq_on_convex` lifts a continuous
   nonvanishing conjugate-symmetric complex function `f` with `f 0 = 1` on any convex set `s`
   containing `0` to a continuous logarithm `g` with `g 0 = 0`, `cexp (g t) = f t`, and
   `g (-t) = star (g t)`.
6. **$\ell_1$-ball volume and Gaussian tails on $\ell_1$-complements**:
   `PaperLib.ProbabilityTheory.volume_l1Norm_le`,
   `PaperLib.ProbabilityTheory.volume_real_l1Norm_le`, and
   `PaperLib.ProbabilityTheory.setIntegral_l1Norm_gt_exp_neg_mul_norm_sq_le`.

## Main declarations

- `PaperLib.ProbabilityTheory.linftyNorm_zero`, `PaperLib.ProbabilityTheory.linftyNorm_neg`,
  `PaperLib.ProbabilityTheory.linftyNorm_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.linftyNorm_add_le`,
  `PaperLib.ProbabilityTheory.linftyNorm_le_l1Norm`,
  `PaperLib.ProbabilityTheory.l1Norm_le_mul_linftyNorm`,
  `PaperLib.ProbabilityTheory.convex_l1Norm_le`,
  `PaperLib.ProbabilityTheory.volume_l1Norm_le`,
  `PaperLib.ProbabilityTheory.volume_real_l1Norm_le`,
  `PaperLib.ProbabilityTheory.setIntegral_l1Norm_gt_exp_neg_mul_norm_sq_le`.
- `PaperLib.ProbabilityTheory.IsHyperplaneConcentrated`,
  `PaperLib.ProbabilityTheory.isHyperplaneConcentrated_def`,
  `PaperLib.ProbabilityTheory.isHyperplaneConcentrated_iff`.
- `PaperLib.ProbabilityTheory.norm_charFun_le_one_sub_sq_of_not_isHyperplaneConcentrated_norm`,
  `PaperLib.ProbabilityTheory.norm_charFun_le_one_sub_sq_of_not_isHyperplaneConcentrated`,
  `PaperLib.ProbabilityTheory.not_isHyperplaneConcentrated_stdGaussian`,
  `PaperLib.ProbabilityTheory.isHyperplaneConcentrated_dirac`,
  `PaperLib.ProbabilityTheory.exists_not_isHyperplaneConcentrated_and_isHyperplaneConcentrated`.
- `PaperLib.ProbabilityTheory.posDef_exists_pos_quadratic_bounds`,
  `PaperLib.ProbabilityTheory.exists_pos_norm_charFun_conv_multivariateGaussian_le`,
  `PaperLib.ProbabilityTheory.exists_pos_le_norm_charFun_conv_multivariateGaussian`.
- `PaperLib.ProbabilityTheory.exists_submodule_charFun_reduction`.
- `PaperLib.ProbabilityTheory.exists_continuous_cexp_eq_on_convex`,
  `PaperLib.ProbabilityTheory.continuousOn_cexp_eq_unique`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Filter Metric Set
open scoped RealInnerProductSpace Topology unitInterval Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Coordinate $\ell_1$ and $\ell_\infty$ norms on `EuclideanSpace ℝ (Fin d)` -/

section CoordinateNorms

variable {d : ℕ}

/-- The $\ell_\infty$ norm of `0` is `0`. -/
@[simp, grind =]
lemma linftyNorm_zero : linftyNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [linftyNorm_def]

/-- Negation preserves `ProbabilityTheory.linftyNorm`. -/
@[simp, grind =]
lemma linftyNorm_neg (x : EuclideanSpace ℝ (Fin d)) : linftyNorm (-x) = linftyNorm x := by
  simp [linftyNorm_def]

/-- `linftyNorm x = 0` holds if and only if `x = 0`. -/
@[simp, grind =]
lemma linftyNorm_eq_zero_iff (x : EuclideanSpace ℝ (Fin d)) : linftyNorm x = 0 ↔ x = 0 := by
  simp [linftyNorm_def]

/-- Triangle inequality for `ProbabilityTheory.linftyNorm`. -/
lemma linftyNorm_add_le (x y : EuclideanSpace ℝ (Fin d)) :
    linftyNorm (x + y) ≤ linftyNorm x + linftyNorm y := by
  simpa [linftyNorm_def] using norm_add_le (WithLp.ofLp x) (WithLp.ofLp y)

/-- $\ell_\infty$ is bounded above by $\ell_1$: `linftyNorm x ≤ x.l1Norm`. -/
theorem linftyNorm_le_l1Norm (x : EuclideanSpace ℝ (Fin d)) : linftyNorm x ≤ x.l1Norm := by
  rcases isEmpty_or_nonempty (Fin d) with hem | hne
  · simp [Subsingleton.elim x 0]
  · rw [linftyNorm_def, EuclideanSpace.l1Norm_def, Pi.norm_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin d)))
      Finset.univ_nonempty (fun j ↦ ‖x j‖₊)
    rw [hi, coe_nnNorm, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

/-- $\ell_1$ is bounded above by `d` times $\ell_\infty$: `x.l1Norm ≤ d * linftyNorm x`. -/
theorem l1Norm_le_mul_linftyNorm (x : EuclideanSpace ℝ (Fin d)) :
    x.l1Norm ≤ (d : ℝ) * linftyNorm x := by
  rw [EuclideanSpace.l1Norm_def]
  calc ∑ i : Fin d, |x i|
      ≤ ∑ _i : Fin d, linftyNorm x := Finset.sum_le_sum fun i _ ↦ abs_apply_le_linftyNorm x i
    _ = (d : ℝ) * linftyNorm x := by simp

/-- Sublevel sets `{x | x.l1Norm ≤ T}` are convex. -/
lemma convex_l1Norm_le (T : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | x.l1Norm ≤ T} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  calc (a • x + b • y).l1Norm
      ≤ (a • x).l1Norm + (b • y).l1Norm := EuclideanSpace.l1Norm_add_le _ _
    _ = a * x.l1Norm + b * y.l1Norm := by
        rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * T + b * T := by gcongr
    _ = T := by rw [← add_mul, hab, one_mul]

end CoordinateNorms

/-! ### 2. Hyperplane concentration and Ushakov's quadratic upper bound -/

section UshakovBound

/-- A measure `μ` on a real inner-product space `E` is **hyperplane-concentrated** if there
exist a nonzero vector `v : E` and a scalar `a : ℝ` such that `⟪v, x⟫ = a` for `μ`-almost every
`x`. -/
def IsHyperplaneConcentrated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∃ (v : E) (a : ℝ), v ≠ 0 ∧ ∀ᵐ x ∂μ, ⟪v, x⟫ = a

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsHyperplaneConcentrated`. -/
lemma isHyperplaneConcentrated_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) :
    IsHyperplaneConcentrated μ = (∃ (v : E) (a : ℝ), v ≠ 0 ∧ ∀ᵐ x ∂μ, ⟪v, x⟫ = a) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsHyperplaneConcentrated`. -/
lemma isHyperplaneConcentrated_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} :
    IsHyperplaneConcentrated μ ↔ ∃ (v : E) (a : ℝ), v ≠ 0 ∧ ∀ᵐ x ∂μ, ⟪v, x⟫ = a := by
  rfl

/-- Symmetrization identity for the squared modulus of a characteristic function:
`1 - ‖charFun μ t‖ ^ 2 = ∫ p, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(μ.prod μ)`. -/
theorem one_sub_norm_charFun_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (t : E) :
    1 - ‖charFun μ t‖ ^ 2 = ∫ p : E × E, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(μ.prod μ) := by
  have hconj : star (charFun μ t) = ∫ y : E, Complex.exp (-⟪y, t⟫ * Complex.I) ∂μ := by
    rw [charFun_apply, star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    congr 1
    simp [neg_mul]
  have hprod : charFun μ t * star (charFun μ t) =
      ∫ p : E × E, Complex.exp (⟪p.1 - p.2, t⟫ * Complex.I) ∂(μ.prod μ) := by
    rw [hconj, charFun_apply, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [← Complex.exp_add, inner_sub_left]
    push_cast
    ring_nf
  have hnorm_sq : ‖charFun μ t‖ ^ 2 =
      (∫ p : E × E, Complex.exp (⟪p.1 - p.2, t⟫ * Complex.I) ∂(μ.prod μ)).re := by
    have hmul : (charFun μ t * star (charFun μ t)).re = ‖charFun μ t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
    rw [← hmul, hprod]
  have hp_int : Integrable (fun p : E × E ↦ Complex.exp (⟪p.1 - p.2, t⟫ * Complex.I))
      (μ.prod μ) :=
    ⟨by fun_prop, .of_bounded (C := 1) (ae_of_all _ fun p ↦ by simp [Complex.norm_exp])⟩
  have hcos : ‖charFun μ t‖ ^ 2 = ∫ p : E × E, Real.cos ⟪p.1 - p.2, t⟫ ∂(μ.prod μ) := by
    rw [hnorm_sq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hp_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  have hcos_int : Integrable (fun p : E × E ↦ Real.cos ⟪p.1 - p.2, t⟫) (μ.prod μ) :=
    ⟨by fun_prop, .of_bounded (C := 1) (ae_of_all _ fun p ↦ by simpa using Real.abs_cos_le_one _)⟩
  have h1_int : (1 : ℝ) = ∫ _p : E × E, (1 : ℝ) ∂(μ.prod μ) := by simp
  rw [hcos]
  conv_lhs => rw [h1_int]
  exact (integral_sub (integrable_const 1) hcos_int).symm

private lemma ae_prod_inner_sub_ne_zero_of_not_isHyperplaneConcentrated {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ¬ IsHyperplaneConcentrated μ) {u : E} (hu : u ≠ 0) :
    ¬ ∀ᵐ p : E × E ∂(μ.prod μ), ⟪u, p.1 - p.2⟫ = 0 := by
  intro h
  have hprod : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪u, x - y⟫ = 0 := Measure.ae_ae_of_ae_prod h
  obtain ⟨x₀, hx₀⟩ := hprod.exists
  apply hμ
  refine ⟨u, ⟪u, x₀⟫, hu, ?_⟩
  filter_upwards [hx₀] with y hy
  rw [inner_sub_right] at hy
  linarith

private lemma truncated_secondMoment_pos_at_sphere_point {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : ¬ IsHyperplaneConcentrated μ)
    {u : E} (hu : u ≠ 0) :
    ∃ N : ℕ, 0 < ∫ p in {p : E × E | ‖p.1 - p.2‖ ≤ (N : ℝ) + 1},
      ⟪u, p.1 - p.2⟫ ^ 2 ∂(μ.prod μ) := by
  let S_N : ℕ → Set (E × E) := fun N ↦ {p : E × E | ‖p.1 - p.2‖ ≤ (N : ℝ) + 1}
  have hS_meas : ∀ N, MeasurableSet (S_N N) := fun N ↦
    measurableSet_le (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const
  by_contra! hnonpos
  have hae : ∀ N : ℕ, ∀ᵐ p ∂(μ.prod μ), p ∈ S_N N → ⟪u, p.1 - p.2⟫ = 0 := by
    intro N
    have hnn : 0 ≤ᵐ[(μ.prod μ).restrict (S_N N)] fun p : E × E ↦ ⟪u, p.1 - p.2⟫ ^ 2 :=
      ae_of_all _ fun _ ↦ sq_nonneg _
    have hint : IntegrableOn (fun p : E × E ↦ ⟪u, p.1 - p.2⟫ ^ 2) (S_N N) (μ.prod μ) := by
      refine Integrable.mono' (integrable_const ((‖u‖ * ((N : ℝ) + 1)) ^ 2))
        (by fun_prop) ?_
      refine ae_restrict_of_forall_mem (hS_meas N) fun p hp ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr ?_
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    have hzero : ∫ p in S_N N, ⟪u, p.1 - p.2⟫ ^ 2 ∂(μ.prod μ) = 0 :=
      le_antisymm (hnonpos N) (integral_nonneg_of_ae hnn)
    have hsq_zero : (fun p : E × E ↦ ⟪u, p.1 - p.2⟫ ^ 2) =ᵐ[(μ.prod μ).restrict (S_N N)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
    filter_upwards [(ae_restrict_iff' (hS_meas N)).mp hsq_zero] with p hp hmem
    exact sq_eq_zero_iff.mp (hp hmem)
  apply ae_prod_inner_sub_ne_zero_of_not_isHyperplaneConcentrated hμ hu
  filter_upwards [ae_all_iff.mpr hae] with p hp
  obtain ⟨N, hN⟩ := exists_nat_ge ‖p.1 - p.2‖
  exact hp N (by dsimp [S_N]; linarith)

private lemma exists_radius_pos_truncated_secondMoment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ¬ IsHyperplaneConcentrated μ) :
    ∃ (R : ℝ) (m : ℝ), 0 < R ∧ 0 < m ∧ ∀ u : E, ‖u‖ = 1 →
      m ≤ ∫ p in {p : E × E | ‖p.1 - p.2‖ ≤ R}, ⟪u, p.1 - p.2⟫ ^ 2 ∂(μ.prod μ) := by
  let S_N : ℕ → Set (E × E) := fun N ↦ {p : E × E | ‖p.1 - p.2‖ ≤ (N : ℝ) + 1}
  let g : ℕ → E → ℝ := fun N u ↦ ∫ p in S_N N, ⟪u, p.1 - p.2⟫ ^ 2 ∂(μ.prod μ)
  have hS_meas : ∀ N, MeasurableSet (S_N N) := fun N ↦
    measurableSet_le (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const
  have hg_cont : ∀ N, ContinuousOn (g N) (sphere (0 : E) 1) := fun N ↦ by
    refine continuousOn_of_dominated
      (bound := fun _ ↦ ((N : ℝ) + 1) ^ 2) ?_ ?_ (integrable_const _) ?_
    · intro u _
      exact ((continuous_inner.comp (continuous_const.prodMk
        (continuous_fst.sub continuous_snd))).pow 2).aestronglyMeasurable
    · intro u hu
      refine ae_restrict_of_forall_mem (hS_meas N) fun p hp ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr ?_
      have hu1 : ‖u‖ = 1 := by simpa using hu
      calc |⟪u, p.1 - p.2⟫| ≤ ‖u‖ * ‖p.1 - p.2‖ := abs_real_inner_le_norm _ _
        _ = ‖p.1 - p.2‖ := by rw [hu1, one_mul]
        _ ≤ (N : ℝ) + 1 := hp
    · exact ae_of_all _ fun p ↦ Continuous.continuousOn (by fun_prop)
  have hg_mono : ∀ {M N : ℕ} {u : E}, M ≤ N → g M u ≤ g N u := by
    intro M N u hMN
    have hsub : S_N M ⊆ S_N N := fun p hp ↦ by
      simp only [S_N, mem_ofPred_eq] at hp ⊢
      have hMN' : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
      linarith
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    refine Integrable.mono' (integrable_const ((‖u‖ * ((N : ℝ) + 1)) ^ 2))
      (by fun_prop) ?_
    refine ae_restrict_of_forall_mem (hS_meas N) fun p hp ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr ?_
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  let U : ℕ → Set (sphere (0 : E) 1) := fun N ↦ {u | 0 < g N u.1}
  have hU_open : ∀ N, IsOpen (U N) := fun N ↦
    isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp (hg_cont N))
  have hU_cover : (univ : Set (sphere (0 : E) 1)) ⊆ ⋃ N : ℕ, U N := by
    intro u _
    have hu0 : u.1 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
    obtain ⟨N, hN⟩ := truncated_secondMoment_pos_at_sphere_point hμ hu0
    exact mem_iUnion.mpr ⟨N, hN⟩
  have hcomp : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let N₀ : ℕ := t.sup id
  have hpos_all : ∀ u ∈ sphere (0 : E) 1, 0 < g N₀ u := by
    intro u hu
    obtain ⟨N, hNt, hNu⟩ := mem_iUnion₂.mp (ht (mem_univ ⟨u, hu⟩))
    exact lt_of_lt_of_le hNu (hg_mono (Finset.le_sup (f := id) hNt))
  have hsne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hsne (hg_cont N₀)
  refine ⟨(N₀ : ℝ) + 1, g N₀ u₀, by positivity, hpos_all u₀ hu₀, fun u hu ↦ ?_⟩
  exact hmin (by simpa using hu)

/-- **Ushakov's quadratic upper bound (Euclidean-norm form)** on any nontrivial
finite-dimensional real inner-product space `E`: if `μ` is not concentrated on any affine
hyperplane, then there exist `c > 0` and `T > 0` such that
`‖charFun μ t‖ ≤ 1 - c * ‖t‖ ^ 2` whenever `‖t‖ ≤ T`. -/
theorem norm_charFun_le_one_sub_sq_of_not_isHyperplaneConcentrated_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ¬ IsHyperplaneConcentrated μ) :
    ∃ c > 0, ∃ T > 0, ∀ t : E, ‖t‖ ≤ T → ‖charFun μ t‖ ≤ 1 - c * ‖t‖ ^ 2 := by
  obtain ⟨R, m, hR, hm, hm_le⟩ := exists_radius_pos_truncated_secondMoment hμ
  refine ⟨m / Real.pi ^ 2, by positivity, Real.pi / R, div_pos Real.pi_pos hR, fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  let u : E := ‖t‖⁻¹ • t
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, ht_pos.ne']
  let A : Set (E × E) := {p : E × E | ‖p.1 - p.2‖ ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const
  have hcos_int : Integrable (fun p : E × E ↦ 1 - Real.cos ⟪p.1 - p.2, t⟫) (μ.prod μ) :=
    ⟨by fun_prop, .of_bounded (C := 2) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      have h1 :
          |1 - Real.cos ⟪p.1 - p.2, t⟫| ≤ |1 - (0 : ℝ)| + |(0 : ℝ) - Real.cos ⟪p.1 - p.2, t⟫| :=
        abs_sub_le 1 0 _
      have h2 := Real.abs_cos_le_one ⟪p.1 - p.2, t⟫
      simp only [sub_zero, zero_sub, abs_neg, abs_one] at h1
      linarith)⟩
  have hquad_int : IntegrableOn (fun p : E × E ↦ 2 / Real.pi ^ 2 * ⟪p.1 - p.2, t⟫ ^ 2)
      A (μ.prod μ) := by
    refine Integrable.mono' (integrable_const (2 / Real.pi ^ 2 * (‖t‖ * R) ^ 2))
      (by fun_prop) ?_
    refine ae_restrict_of_forall_mem hA fun p hp ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sq_abs]
    refine sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr ?_
    simpa [mul_comm] using (abs_real_inner_le_norm (p.1 - p.2) t).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg t))
  have h1_sub_sq : 2 / Real.pi ^ 2 * m * ‖t‖ ^ 2 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
    calc 2 / Real.pi ^ 2 * m * ‖t‖ ^ 2
        ≤ 2 / Real.pi ^ 2 * (∫ p in A, ⟪u, p.1 - p.2⟫ ^ 2 ∂(μ.prod μ)) * ‖t‖ ^ 2 := by
          gcongr; exact hm_le u hu
      _ = ∫ p in A, 2 / Real.pi ^ 2 * ⟪p.1 - p.2, t⟫ ^ 2 ∂(μ.prod μ) := by
          rw [← integral_const_mul, ← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          have hinner : ⟪p.1 - p.2, t⟫ = ‖t‖ * ⟪u, p.1 - p.2⟫ := by
            calc ⟪p.1 - p.2, t⟫ = ⟪t, p.1 - p.2⟫ := real_inner_comm _ _
              _ = ⟪‖t‖ • u, p.1 - p.2⟫ := by simp [u, smul_smul, mul_inv_cancel₀ ht_pos.ne']
              _ = ‖t‖ * ⟪u, p.1 - p.2⟫ := inner_smul_left _ _ _
          dsimp only
          rw [hinner]
          ring
      _ ≤ ∫ p in A, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(μ.prod μ) := by
          refine setIntegral_mono_on hquad_int hcos_int.integrableOn hA fun p hp ↦ ?_
          have hθ : |⟪p.1 - p.2, t⟫| ≤ Real.pi := by
            calc |⟪p.1 - p.2, t⟫| ≤ ‖p.1 - p.2‖ * ‖t‖ := abs_real_inner_le_norm _ _
              _ ≤ R * (Real.pi / R) := mul_le_mul hp ht (norm_nonneg t) hR.le
              _ = Real.pi := mul_div_cancel₀ Real.pi hR.ne'
          linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
      _ ≤ ∫ p : E × E, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(μ.prod μ) :=
          setIntegral_le_integral hcos_int (ae_of_all _ fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _))
      _ = 1 - ‖charFun μ t‖ ^ 2 := (one_sub_norm_charFun_sq_eq_integral μ t).symm
  have hnorm_le1 : ‖charFun μ t‖ ≤ 1 := norm_charFun_le_one t
  have hmul : (1 - ‖charFun μ t‖) * (1 + ‖charFun μ t‖) ≤ (1 - ‖charFun μ t‖) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hnorm_le1)
  have hsq_id : (1 - ‖charFun μ t‖) * (1 + ‖charFun μ t‖) = 1 - ‖charFun μ t‖ ^ 2 := by ring
  have h2 : 2 * (m / Real.pi ^ 2 * ‖t‖ ^ 2) = 2 / Real.pi ^ 2 * m * ‖t‖ ^ 2 := by ring
  linarith [h1_sub_sq, hmul, hsq_id, h2]

/-- **Ushakov's quadratic upper bound ($\ell_1$-norm form)** on `EuclideanSpace ℝ (Fin d)`
(`0 < d`): if `μ` is not hyperplane-concentrated, then there exist `c > 0` and `T > 0` such that
`‖charFun μ t‖ ≤ 1 - c * t.l1Norm ^ 2` whenever `t.l1Norm ≤ T`. -/
theorem norm_charFun_le_one_sub_sq_of_not_isHyperplaneConcentrated {d : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ¬ IsHyperplaneConcentrated μ) :
    ∃ c > 0, ∃ T > 0, ∀ t : EuclideanSpace ℝ (Fin d), t.l1Norm ≤ T →
      ‖charFun μ t‖ ≤ 1 - c * t.l1Norm ^ 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨c₀, hc₀, T, hT, hbd⟩ :=
    norm_charFun_le_one_sub_sq_of_not_isHyperplaneConcentrated_norm hμ
  refine ⟨c₀ / d, by positivity, T, hT, fun t ht ↦ ?_⟩
  have hnorm_le : ‖t‖ ≤ T := t.norm_le_l1Norm.trans ht
  have hl1_sq : t.l1Norm ^ 2 ≤ (d : ℝ) * ‖t‖ ^ 2 := by
    calc t.l1Norm ^ 2 ≤ (Real.sqrt d * ‖t‖) ^ 2 :=
          sq_le_sq₀ t.l1Norm_nonneg (by positivity) |>.mpr
            (by simpa using t.l1Norm_le_sqrt_card_mul_norm)
      _ = (d : ℝ) * ‖t‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_le : c₀ / d * t.l1Norm ^ 2 ≤ c₀ * ‖t‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
    nlinarith [hc₀]
  exact (hbd t hnorm_le).trans (by linarith)

/-- Standard Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin d)` (`0 < d`) is
not hyperplane-concentrated. -/
theorem not_isHyperplaneConcentrated_stdGaussian {d : ℕ} (_hd : 0 < d) :
    ¬ IsHyperplaneConcentrated (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rintro ⟨v, a, hv0, ha⟩
  have hcf : charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) v =
      Complex.exp ((a : ℂ) * Complex.I) := by
    rw [charFun_apply]
    refine integral_eq_const ?_
    filter_upwards [ha] with x hx
    rw [real_inner_comm, hx]
  have hnorm1 : ‖charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) v‖ = 1 := by
    rw [hcf, Complex.norm_exp]
    simp
  have hgauss : charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) v =
      Complex.exp (-(‖v‖ ^ 2 / 2 : ℝ)) := by
    rw [charFun_multivariateGaussian Matrix.PosDef.one.posSemidef]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.one_mulVec]
    have hdot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [show ((v ⬝ᵥ v : ℝ) : ℂ) = (‖v‖ ^ 2 : ℝ) from congrArg ((↑) : ℝ → ℂ) hdot]
    push_cast
    ring_nf
  have hnorm_lt : ‖charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) v‖ < 1 := by
    rw [hgauss, Complex.norm_exp, ← Complex.ofReal_neg, Complex.ofReal_re, Real.exp_lt_one_iff,
      neg_lt_zero]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  linarith

/-- Dirac measure at `0` on `EuclideanSpace ℝ (Fin d)` (`0 < d`) is hyperplane-concentrated. -/
theorem isHyperplaneConcentrated_dirac {d : ℕ} (hd : 0 < d) :
    IsHyperplaneConcentrated (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
    simp [v] at h0
  refine ⟨v, 0, hv, ?_⟩
  rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) measurable_const)]
  simp

/-- Non-vacuity positive and negative witnesses for
`PaperLib.ProbabilityTheory.IsHyperplaneConcentrated` on `EuclideanSpace ℝ (Fin d)` (`0 < d`). -/
theorem exists_not_isHyperplaneConcentrated_and_isHyperplaneConcentrated {d : ℕ} (hd : 0 < d) :
    ¬ IsHyperplaneConcentrated (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      IsHyperplaneConcentrated (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) :=
  ⟨not_isHyperplaneConcentrated_stdGaussian hd, isHyperplaneConcentrated_dirac hd⟩

end UshakovBound

/-! ### 3. Uniform upper and lower bounds under Gaussian smoothing -/

section GaussianSmoothing

/-- Every positive-definite real matrix has strictly positive lower and upper quadratic-form
constants on `EuclideanSpace ℝ (Fin d)`. -/
lemma posDef_exists_pos_quadratic_bounds {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) :
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ 0 < lamMax ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        lamMin * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ∧
          x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ lamMax * ‖x‖ ^ 2 := by
  obtain ⟨a, b, ha, hb, hab⟩ := TauCeti.exists_uniform_quadratic_bounds (X := Unit)
    (fun _ ↦ Q) continuous_const (fun _ ↦ hQ)
  refine ⟨a, b, ha, hb, fun x ↦ ?_⟩
  simpa [Matrix.toQuadraticForm'_apply] using hab () x

/-- **Uniform Ushakov upper bound for Gaussian-smoothed measures**: for `0 < d` and
`Q_Z.PosDef`, there exist `c > 0` and `T > 0` depending only on `Q_Z` (independent of `μ`) such
that `‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖ ≤ 1 - c * t.l1Norm ^ 2` for every Borel
probability measure `μ` and every `t` with `t.l1Norm ≤ T`. -/
theorem exists_pos_norm_charFun_conv_multivariateGaussian_le {d : ℕ} (hd : 0 < d)
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hQZ : Q_Z.PosDef) :
    ∃ c > 0, ∃ T > 0,
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        ∀ t : EuclideanSpace ℝ (Fin d), t.l1Norm ≤ T →
          ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖ ≤ 1 - c * t.l1Norm ^ 2 := by
  obtain ⟨lamMin, _, hlam, _, hQZ_bd⟩ := posDef_exists_pos_quadratic_bounds hQZ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨lamMin / (4 * d), by positivity, Real.sqrt (2 * d / lamMin), by positivity,
    fun μ _ t ht ↦ ?_⟩
  rw [charFun_conv, norm_mul]
  have hμ1 : ‖charFun μ t‖ ≤ 1 := norm_charFun_le_one t
  have hgauss : ‖charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Q_Z) t‖ =
      Real.exp (-(t.ofLp ⬝ᵥ (Q_Z *ᵥ t.ofLp)) / 2) := by
    rw [charFun_multivariateGaussian hQZ.posSemidef, Complex.norm_exp]
    simp [neg_div]
  have hquad : lamMin / (2 * d) * t.l1Norm ^ 2 ≤ t.ofLp ⬝ᵥ (Q_Z *ᵥ t.ofLp) / 2 := by
    have hl1_sq : t.l1Norm ^ 2 ≤ (d : ℝ) * ‖t‖ ^ 2 := by
      calc t.l1Norm ^ 2 ≤ (Real.sqrt d * ‖t‖) ^ 2 :=
            sq_le_sq₀ t.l1Norm_nonneg (by positivity) |>.mpr
              (by simpa using t.l1Norm_le_sqrt_card_mul_norm)
        _ = (d : ℝ) * ‖t‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h1 : lamMin / (2 * d) * t.l1Norm ^ 2 ≤ lamMin * ‖t‖ ^ 2 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hlam, hl1_sq]
    linarith [(hQZ_bd t).1]
  let u : ℝ := lamMin / (2 * d) * t.l1Norm ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have hsq : t.l1Norm ^ 2 ≤ 2 * d / lamMin := by
      calc t.l1Norm ^ 2 ≤ (Real.sqrt (2 * d / lamMin)) ^ 2 :=
            sq_le_sq₀ t.l1Norm_nonneg (by positivity) |>.mpr ht
        _ = 2 * d / lamMin := Real.sq_sqrt (by positivity)
    dsimp [u]
    calc lamMin / (2 * d) * t.l1Norm ^ 2
        ≤ lamMin / (2 * d) * (2 * d / lamMin) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 := by field_simp
  have hexp_le : Real.exp (-u) ≤ 1 - u / 2 := by
    have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [Real.exp_neg]
    have hinv : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by positivity) h1u
    have hfrac : (1 + u)⁻¹ ≤ 1 - u / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    exact hinv.trans hfrac
  calc ‖charFun μ t‖ * ‖charFun (multivariateGaussian 0 Q_Z) t‖
      ≤ 1 * ‖charFun (multivariateGaussian 0 Q_Z) t‖ :=
        mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)
    _ = Real.exp (-(t.ofLp ⬝ᵥ (Q_Z *ᵥ t.ofLp)) / 2) := by rw [one_mul, hgauss]
    _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hquad])
    _ ≤ 1 - u / 2 := hexp_le
    _ = 1 - lamMin / (4 * d) * t.l1Norm ^ 2 := by dsimp [u]; ring

/-- **Uniform positive lower bound for Gaussian-smoothed characteristic functions** under a
second-moment bound: for `Q_Z.PosDef` and `0 ≤ M`, there exist `T > 0` and `p > 0` depending only
on `(M, Q_Z, d)` such that every Borel probability measure `μ` with `Integrable (‖·‖ ^ 2) μ` and
`∫ x, ‖x‖ ^ 2 ∂μ ≤ M` satisfies `p ≤ ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖` whenever
`t.l1Norm ≤ T`. -/
theorem exists_pos_le_norm_charFun_conv_multivariateGaussian {d : ℕ}
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hQZ : Q_Z.PosDef) {M : ℝ} (hM : 0 ≤ M) :
    ∃ T > 0, ∃ p > 0,
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        Integrable (fun x ↦ ‖x‖ ^ 2) μ → ∫ x, ‖x‖ ^ 2 ∂μ ≤ M →
        ∀ t : EuclideanSpace ℝ (Fin d), t.l1Norm ≤ T →
          p ≤ ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖ := by
  obtain ⟨_, lamMax, _, hlam, hQZ_bd⟩ := posDef_exists_pos_quadratic_bounds hQZ
  let T : ℝ := 1 / Real.sqrt (M + 1)
  have hT : 0 < T := by positivity
  refine ⟨T, hT, 2⁻¹ * Real.exp (-lamMax * T ^ 2 / 2), by positivity,
    fun μ _ hint hM_le t ht ↦ ?_⟩
  have hre_lb : 2⁻¹ ≤ (charFun μ t).re := by
    have hcos_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.cos ⟪x, t⟫) μ :=
      ⟨by fun_prop, .of_bounded (C := 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |1 - Real.cos ⟪x, t⟫| ≤ |1 - (0 : ℝ)| + |(0 : ℝ) - Real.cos ⟪x, t⟫| :=
          abs_sub_le 1 0 _
        have h2 := Real.abs_cos_le_one ⟪x, t⟫
        simp only [sub_zero, zero_sub, abs_neg, abs_one] at h1
        linarith)⟩
    have hre_eq : (charFun μ t).re = 1 - ∫ x, (1 - Real.cos ⟪x, t⟫) ∂μ := by
      have hexp_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (⟪x, t⟫ * Complex.I)) μ :=
        (BoundedContinuousFunction.innerProbChar t).integrable μ |>.congr
          (.of_forall (BoundedContinuousFunction.innerProbChar_apply t))
      have hre1 : (charFun μ t).re = ∫ x, Real.cos ⟪x, t⟫ ∂μ := by
        rw [charFun_apply, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hexp_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
      have hcos_int' : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪x, t⟫) μ :=
        ⟨by fun_prop, .of_bounded (C := 1) (ae_of_all _ fun _ ↦ by
          simpa using Real.abs_cos_le_one _)⟩
      rw [hre1, integral_sub (integrable_const (1 : ℝ)) hcos_int', integral_const,
        probReal_univ, smul_eq_mul, mul_one, sub_sub_cancel]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d), 1 - Real.cos ⟪x, t⟫ ≤ ‖t‖ ^ 2 / 2 * ‖x‖ ^ 2 := by
      intro x
      have h1 : 1 - Real.cos ⟪x, t⟫ ≤ ⟪x, t⟫ ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := ⟪x, t⟫)]
      have h2 : ⟪x, t⟫ ^ 2 ≤ ‖t‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← sq_abs]
        calc |⟪x, t⟫| ^ 2 ≤ (‖x‖ * ‖t‖) ^ 2 :=
              sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (abs_real_inner_le_norm x t)
          _ = ‖t‖ ^ 2 * ‖x‖ ^ 2 := by ring
      linarith
    have hint_bd : ∫ x, (1 - Real.cos ⟪x, t⟫) ∂μ ≤ ‖t‖ ^ 2 / 2 * ∫ x, ‖x‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hcos_int (hint.const_mul _) hpt
    have hnorm_sq : ‖t‖ ^ 2 ≤ T ^ 2 :=
      sq_le_sq₀ (norm_nonneg t) hT.le |>.mpr (t.norm_le_l1Norm.trans ht)
    have hT_sq : T ^ 2 = 1 / (M + 1) := by
      dsimp [T]
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have hprod_le : ‖t‖ ^ 2 / 2 * ∫ x, ‖x‖ ^ 2 ∂μ ≤ 2⁻¹ := by
      calc ‖t‖ ^ 2 / 2 * ∫ x, ‖x‖ ^ 2 ∂μ
          ≤ T ^ 2 / 2 * M := by gcongr
        _ = M / (2 * (M + 1)) := by rw [hT_sq]; field_simp
        _ ≤ 2⁻¹ := by
            rw [div_le_iff₀ (by linarith)]
            linarith
    linarith
  have hμ_lb : 2⁻¹ ≤ ‖charFun μ t‖ := hre_lb.trans (Complex.re_le_norm _)
  have hgauss_lb : Real.exp (-lamMax * T ^ 2 / 2) ≤
      ‖charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Q_Z) t‖ := by
    rw [charFun_multivariateGaussian hQZ.posSemidef, Complex.norm_exp]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.neg_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Real.exp_le_exp]
    have hnorm_sq : ‖t‖ ^ 2 ≤ T ^ 2 :=
      sq_le_sq₀ (norm_nonneg t) hT.le |>.mpr (t.norm_le_l1Norm.trans ht)
    have hq1 : t.ofLp ⬝ᵥ (Q_Z *ᵥ t.ofLp) ≤ lamMax * T ^ 2 :=
      (hQZ_bd t).2.trans (mul_le_mul_of_nonneg_left hnorm_sq hlam.le)
    linarith
  rw [charFun_conv, norm_mul]
  exact mul_le_mul hμ_lb hgauss_lb (by positivity) (norm_nonneg _)

end GaussianSmoothing

/-! ### 4. Subspace support reduction for general probability measures -/

section SubspaceReduction

/-- **Subspace support reduction**: every Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` determines a linear subspace `S` and a shift `m` such that
`charFun μ t = cexp (⟪t, m⟫ * I)` (with `‖charFun μ t‖ = 1`) for all `t ∈ Sᗮ`, and whenever
`S ≠ ⊥`, there exist `c > 0` and `T > 0` with `‖charFun μ t‖ ≤ 1 - c * t.l1Norm ^ 2` for all
`t ∈ S` satisfying `t.l1Norm ≤ T`. -/
theorem exists_submodule_charFun_reduction {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d)),
      (∀ t ∈ Sᗮ, charFun μ t = Complex.exp (⟪t, m⟫ * Complex.I) ∧ ‖charFun μ t‖ = 1) ∧
      (S ≠ ⊥ → ∃ c > 0, ∃ T > 0, ∀ t ∈ S, t.l1Norm ≤ T →
        ‖charFun μ t‖ ≤ 1 - c * t.l1Norm ^ 2) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {v : EuclideanSpace ℝ (Fin d) | ∃ a : ℝ, ∀ᵐ x ∂μ, ⟪v, x⟫ = a}
      zero_mem' := ⟨0, ae_of_all _ fun _ ↦ inner_zero_left _⟩
      add_mem' := by
        rintro u v ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
        refine ⟨a₁ + a₂, ?_⟩
        filter_upwards [h₁, h₂] with x hx₁ hx₂
        rw [inner_add_left, hx₁, hx₂]
      smul_mem' := by
        rintro c v ⟨a, ha⟩
        refine ⟨c * a, ?_⟩
        filter_upwards [ha] with x hx
        rw [inner_smul_left, hx]
        simp }
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Wᗮ
  have hS_orth : Sᗮ = W := W.orthogonal_orthogonal
  let b := stdOrthonormalBasis ℝ W
  let a : W → ℝ := fun v ↦ Classical.choose v.2
  have ha_spec : ∀ v : W, ∀ᵐ x ∂μ, ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫ = a v := fun v ↦
    Classical.choose_spec v.2
  let m : EuclideanSpace ℝ (Fin d) := ∑ i, a (b i) • (b i : EuclideanSpace ℝ (Fin d))
  have hm_W : m ∈ W := W.sum_mem fun i _ ↦ W.smul_mem _ (b i).2
  have hm_eq : ∀ v : W, a v = ⟪(v : EuclideanSpace ℝ (Fin d)), m⟫ := by
    intro v
    have hv_repr : v = ∑ i, ⟪b i, v⟫ • b i := (b.sum_repr' v).symm
    have hm_inner : ⟪(v : EuclideanSpace ℝ (Fin d)), m⟫ = ∑ i, ⟪b i, v⟫ * a (b i) := by
      dsimp [m]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (v : EuclideanSpace ℝ (Fin d)) (b i : _), mul_comm]
    have hae_bi : ∀ᵐ x ∂μ, ∀ i, ⟪(b i : EuclideanSpace ℝ (Fin d)), x⟫ = a (b i) :=
      ae_all_iff.mpr fun i ↦ ha_spec (b i)
    have hae_v : ∀ᵐ x ∂μ, ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫ =
        ⟪(v : EuclideanSpace ℝ (Fin d)), m⟫ := by
      filter_upwards [hae_bi] with x hx
      conv_lhs => rw [hv_repr]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, sum_inner, inner_smul_left,
        RCLike.conj_to_real]
      rw [hm_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hx i]
    obtain ⟨x₀, hx₀, hx₀'⟩ := (hae_v.and (ha_spec v)).exists
    linarith
  have hae_W : ∀ v ∈ W, ∀ᵐ x ∂μ, ⟪v, x⟫ = ⟪v, m⟫ := by
    intro v hv
    simpa only [hm_eq ⟨v, hv⟩] using ha_spec ⟨v, hv⟩
  refine ⟨S, m, fun t ht ↦ ?_, fun hS ↦ ?_⟩
  · have htW : t ∈ W := hS_orth ▸ ht
    have hcf : charFun μ t = Complex.exp (⟪t, m⟫ * Complex.I) := by
      rw [charFun_apply]
      refine integral_eq_const ?_
      filter_upwards [hae_W t htW] with x hx
      rw [real_inner_comm, hx]
    refine ⟨hcf, ?_⟩
    rw [hcf, Complex.norm_exp]
    simp
  · have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
    have hd_pos : 0 < d := by
      by_contra! hd0
      have hd_eq : d = 0 := Nat.eq_zero_of_le_zero hd0
      subst hd_eq
      have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
      exact hS (Subsingleton.elim S ⊥)
    let proj : EuclideanSpace ℝ (Fin d) → S := fun x ↦
      ⟨S.starProjection x, S.starProjection_apply_mem x⟩
    have hproj_meas : Measurable proj :=
      Continuous.measurable (Continuous.subtype_mk S.starProjection.continuous _)
    let μ_S : Measure S := μ.map proj
    have : IsProbabilityMeasure μ_S :=
      (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance
    have hae_sub_S : ∀ᵐ x ∂μ, x - m ∈ S := by
      have hae_bi : ∀ᵐ x ∂μ, ∀ i, ⟪(b i : EuclideanSpace ℝ (Fin d)), x - m⟫ = 0 := by
        filter_upwards [ae_all_iff.mpr fun i ↦ hae_W (b i : EuclideanSpace ℝ (Fin d)) (b i).2]
          with x hx i
        rw [inner_sub_right, hx i, sub_self]
      filter_upwards [hae_bi] with x hx
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_repr : (⟨w, hw⟩ : W) = ∑ i, ⟪b i, ⟨w, hw⟩⟫ • b i := (b.sum_repr' ⟨w, hw⟩).symm
      have hw_coe : w = ∑ i, ⟪b i, ⟨w, hw⟩⟫ • (b i : EuclideanSpace ℝ (Fin d)) := by
        simpa using congrArg Subtype.val hw_repr
      rw [hw_coe, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, hx i, mul_zero]
    have hm_S_orth : S.starProjection m = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact hS_orth.symm ▸ hm_W
    have hae_proj : ∀ᵐ x ∂μ, S.starProjection x = x - m := by
      filter_upwards [hae_sub_S] with x hx
      calc S.starProjection x = S.starProjection ((x - m) + m) := by abel_nf
        _ = S.starProjection (x - m) + S.starProjection m := map_add _ _ _
        _ = (x - m) + 0 := by rw [Submodule.starProjection_eq_self_iff.mpr hx, hm_S_orth]
        _ = x - m := add_zero _
    have hcf_S : ∀ t : S, charFun μ_S t = charFun μ (t : EuclideanSpace ℝ (Fin d)) := by
      intro t
      rw [charFun_apply, charFun_apply, integral_map hproj_meas.aemeasurable (by fun_prop)]
      refine integral_congr_ae ?_
      filter_upwards [hae_proj] with x hx
      have hmt : ⟪m, (t : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
        t.2 m hm_W
      change Complex.exp (⟪S.starProjection x, (t : EuclideanSpace ℝ (Fin d))⟫ * Complex.I) =
        Complex.exp (⟪x, (t : EuclideanSpace ℝ (Fin d))⟫ * Complex.I)
      rw [hx, inner_sub_left, hmt, sub_zero]
    have hnot_hyp : ¬ IsHyperplaneConcentrated μ_S := by
      rintro ⟨v, c, hv0, hvc⟩
      have hvc_map : ∀ᵐ x ∂μ, ⟪(v : EuclideanSpace ℝ (Fin d)), S.starProjection x⟫ = c :=
        ae_of_ae_map hproj_meas.aemeasurable hvc
      have hv_W : (v : EuclideanSpace ℝ (Fin d)) ∈ W := by
        refine ⟨c + ⟪(v : EuclideanSpace ℝ (Fin d)), m⟫, ?_⟩
        filter_upwards [hvc_map, hae_proj] with x hx1 hx2
        rw [hx2, inner_sub_right] at hx1
        linarith
      have hv_orth : (v : EuclideanSpace ℝ (Fin d)) ∈ Sᗮ := hS_orth.symm ▸ hv_W
      have hv_zero : (v : EuclideanSpace ℝ (Fin d)) = 0 :=
        inner_self_eq_zero.mp (hv_orth v.1 v.2)
      exact hv0 (Subtype.ext hv_zero)
    obtain ⟨c₀, hc₀, T, hT, hbd⟩ :=
      norm_charFun_le_one_sub_sq_of_not_isHyperplaneConcentrated_norm hnot_hyp
    refine ⟨c₀ / d, by positivity, T, hT, fun t ht_mem ht ↦ ?_⟩
    have hnorm_le : ‖(⟨t, ht_mem⟩ : S)‖ ≤ T := t.norm_le_l1Norm.trans ht
    have hl1_sq : t.l1Norm ^ 2 ≤ (d : ℝ) * ‖(⟨t, ht_mem⟩ : S)‖ ^ 2 := by
      calc t.l1Norm ^ 2 ≤ (Real.sqrt d * ‖t‖) ^ 2 :=
            sq_le_sq₀ t.l1Norm_nonneg (by positivity) |>.mpr
              (by simpa using t.l1Norm_le_sqrt_card_mul_norm)
        _ = (d : ℝ) * ‖(⟨t, ht_mem⟩ : S)‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; rfl
    have hc_le : c₀ / d * t.l1Norm ^ 2 ≤ c₀ * ‖(⟨t, ht_mem⟩ : S)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
      nlinarith [hc₀]
    rw [← hcf_S ⟨t, ht_mem⟩]
    exact (hbd ⟨t, ht_mem⟩ hnorm_le).trans (by linarith)

end SubspaceReduction

/-! ### 5. Continuous logarithm lifting on convex sets -/

section ContinuousLogarithm

/-- **Uniqueness of continuous logarithm lifting** on a connected set `s` containing `0`:
two continuous maps `g₁, g₂` on `s` satisfying `g₁ 0 = g₂ 0` and `cexp (g₁ t) = cexp (g₂ t)` on `s`
agree everywhere on `s`. -/
theorem continuousOn_cexp_eq_unique {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsPreconnected s) {x₀ : E} (hx₀ : x₀ ∈ s) {g₁ g₂ : E → ℂ}
    (hg₁ : ContinuousOn g₁ s) (hg₂ : ContinuousOn g₂ s) (h0 : g₁ x₀ = g₂ x₀)
    (heq : ∀ t ∈ s, Complex.exp (g₁ t) = Complex.exp (g₂ t)) :
    ∀ t ∈ s, g₁ t = g₂ t := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  let G₁ : s → ℂ := fun t ↦ g₁ t.1
  let G₂ : s → ℂ := fun t ↦ g₂ t.1
  have hG₁ : Continuous G₁ := continuousOn_iff_continuous_domRestrict.mp hg₁
  have hG₂ : Continuous G₂ := continuousOn_iff_continuous_domRestrict.mp hg₂
  have hcomp : (fun z : ℂ ↦ (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ G₁ =
      (fun z : ℂ ↦ (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ G₂ := by
    ext t
    exact heq t.1 t.2
  have hfun := Complex.isCoveringMap_exp.eq_of_comp_eq hG₁ hG₂ hcomp ⟨x₀, hx₀⟩ h0
  intro t ht
  exact congrFun hfun ⟨t, ht⟩

/-- **Continuous logarithm lifting on convex sets**: if `s` is a convex subset of a real
topological vector space with `0 ∈ s`, and `f : E → ℂ` is continuous on `s`, nonvanishing on `s`,
satisfies `f 0 = 1`, and is conjugate-symmetric (`f (-t) = star (f t)` whenever `t, -t ∈ s`), then
there exists `g : E → ℂ` continuous on `s` with `g 0 = 0`, `cexp (g t) = f t` on `s`, and
`g (-t) = star (g t)` whenever `t, -t ∈ s`. -/
theorem exists_continuous_cexp_eq_on_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {s : Set E} (hs : Convex ℝ s) (h0 : (0 : E) ∈ s)
    {f : E → ℂ} (hf_cont : ContinuousOn f s) (hf0 : f 0 = 1) (hf_ne : ∀ t ∈ s, f t ≠ 0)
    (hf_conj : ∀ t ∈ s, -t ∈ s → f (-t) = star (f t)) :
    ∃ g : E → ℂ, ContinuousOn g s ∧ g 0 = 0 ∧ (∀ t ∈ s, Complex.exp (g t) = f t) ∧
      (∀ t ∈ s, -t ∈ s → g (-t) = star (g t)) := by
  classical
  have hmem : ∀ (u : I) (t : s), (u : ℝ) • (t : E) ∈ s := fun u t ↦ by
    have h := hs.starConvex h0 t.2 (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel 1 (u : ℝ))
    simpa using h
  let H : C(I × s, {z : ℂ // z ≠ 0}) :=
    { toFun := fun p ↦ ⟨f ((p.1 : ℝ) • (p.2 : E)), hf_ne _ (hmem p.1 p.2)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine hf_cont.comp_continuous ?_ (fun p ↦ hmem p.1 p.2)
        exact (continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd) }
  let g₀ : C(s, ℂ) := ContinuousMap.const s 0
  have hH₀ : ∀ t : s, H (0, t) =
      (⟨Complex.exp (g₀ t), (g₀ t).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := fun t ↦ by
    apply Subtype.ext
    simp [H, g₀, hf0]
  let G : C(I × s, ℂ) := Complex.isCoveringMap_exp.liftHomotopy H g₀ hH₀
  have hG_lifts : ∀ (u : I) (t : s), Complex.exp (G (u, t)) = f ((u : ℝ) • (t : E)) := by
    intro u t
    have h := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H g₀ hH₀) (u, t)
    exact Subtype.ext_iff.mp h
  have hG_zero : ∀ t : s, G (0, t) = 0 := fun t ↦
    Complex.isCoveringMap_exp.liftHomotopy_zero H g₀ hH₀ t
  let g : E → ℂ := fun x ↦ if hx : x ∈ s then G (1, ⟨x, hx⟩) else 0
  have hg_mem : ∀ {x : E} (hx : x ∈ s), g x = G (1, ⟨x, hx⟩) := fun hx ↦ by simp [g, hx]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hdom : s.domRestrict g = fun t : s ↦ G (1, t) := by
      ext t
      exact hg_mem t.2
    rw [hdom]
    exact G.continuous.comp (continuous_const.prodMk continuous_id)
  · rw [hg_mem h0]
    let γ₁ : I → ℂ := fun u ↦ G (u, ⟨0, h0⟩)
    let γ₂ : I → ℂ := fun _ ↦ 0
    have hγ : γ₁ = γ₂ := Complex.isCoveringMap_exp.eq_of_comp_eq
      (G.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (by ext u; simp [γ₁, γ₂, hG_lifts u ⟨0, h0⟩, hf0]) 0 (hG_zero ⟨0, h0⟩)
    exact congrFun hγ 1
  · intro t ht
    rw [hg_mem ht, hG_lifts 1 ⟨t, ht⟩]
    simp
  · intro t ht ht_neg
    rw [hg_mem ht_neg, hg_mem ht]
    let γ₁ : I → ℂ := fun u ↦ G (u, ⟨-t, ht_neg⟩)
    let γ₂ : I → ℂ := fun u ↦ star (G (u, ⟨t, ht⟩))
    have hγ₁ : Continuous γ₁ := G.continuous.comp (continuous_id.prodMk continuous_const)
    have hγ₂ : Continuous γ₂ := continuous_star.comp
      (G.continuous.comp (continuous_id.prodMk continuous_const))
    have hcomp : (fun z : ℂ ↦ (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ γ₁ =
        (fun z : ℂ ↦ (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ γ₂ := by
      ext u
      dsimp [γ₁, γ₂]
      rw [hG_lifts u ⟨-t, ht_neg⟩, smul_neg]
      calc f (-((u : ℝ) • t)) = star (f ((u : ℝ) • t)) :=
            hf_conj ((u : ℝ) • t) (hmem u ⟨t, ht⟩) (by simpa [smul_neg] using hmem u ⟨-t, ht_neg⟩)
        _ = star (Complex.exp (G (u, ⟨t, ht⟩))) := by rw [hG_lifts u ⟨t, ht⟩]
        _ = Complex.exp (star (G (u, ⟨t, ht⟩))) := (Complex.exp_conj _).symm
    have hγ : γ₁ = γ₂ := Complex.isCoveringMap_exp.eq_of_comp_eq hγ₁ hγ₂ hcomp 0
      (by simp [γ₁, γ₂, hG_zero])
    exact congrFun hγ 1

end ContinuousLogarithm

/-! ### 6. Volume of $\ell_1$-balls and Gaussian tail integrals on $\ell_1$-complements -/

section L1VolumeAndGaussianTails

open scoped Nat

/-- Integrability of `t ↦ Real.exp (-c * ‖t‖ ^ 2)` on `EuclideanSpace ℝ ι` for `0 < c`. -/
lemma integrable_exp_neg_mul_norm_sq_piLp {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : EuclideanSpace ℝ ι ↦ Real.exp (-c * ‖t‖ ^ 2)) := by
  have hcexp : Integrable (fun t : EuclideanSpace ℝ ι ↦
      Complex.exp (-(c : ℂ) * ‖t‖ ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ ι), t⟫)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using hc) 0 0
  refine hcexp.norm.congr (ae_of_all _ fun t ↦ ?_)
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]

private lemma two_pow_div_factorial_le_two (d : ℕ) : (2 : ℝ) ^ d / (d ! : ℝ) ≤ 2 := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have hstep : (2 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
        rw [div_le_one (by positivity)]
        linarith
      calc (2 : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)
          = ((2 : ℝ) ^ n / (n ! : ℝ)) * (2 / ((n : ℝ) + 1)) := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp
        _ ≤ 2 * 1 := mul_le_mul ih hstep (by positivity) zero_le_two
        _ = 2 := mul_one 2

/-- Lebesgue volume of the $\ell_1$-ball `{t : EuclideanSpace ℝ (Fin d) | t.l1Norm ≤ r}` for
`0 < d` and `0 ≤ r`: `volume {t | t.l1Norm ≤ r} = ENNReal.ofReal ((2 ^ d / d!) * r ^ d)`. -/
theorem volume_l1Norm_le {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    volume {t : EuclideanSpace ℝ (Fin d) | t.l1Norm ≤ r} =
      ENNReal.ofReal ((2 : ℝ) ^ d / (d ! : ℝ) * r ^ d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpre : WithLp.toLp 2 ⁻¹' {t : EuclideanSpace ℝ (Fin d) | t.l1Norm ≤ r} =
      {x : Fin d → ℝ | (∑ i : Fin d, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ r} := by
    ext x; simp [EuclideanSpace.l1Norm_def]
  have hvol_eq : volume {t : EuclideanSpace ℝ (Fin d) | t.l1Norm ≤ r} =
      volume {x : Fin d → ℝ | (∑ i : Fin d, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ r} := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      ((measurableSet_le EuclideanSpace.continuous_l1Norm.measurable
        measurable_const).nullMeasurableSet),
      hpre]
  rw [hvol_eq, MeasureTheory.volume_sum_rpow_le (Fin d) le_rfl r]
  have hgam2 : Real.Gamma (1 + 1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  simp only [div_one, Fintype.card_fin]
  rw [hgam2, mul_one, Real.Gamma_nat_eq_factorial d, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Upper bound `volume.real {t : EuclideanSpace ℝ (Fin d) | t.l1Norm ≤ r} ≤ 2 * r ^ d` for
`0 < d` and `0 ≤ r`. -/
theorem volume_real_l1Norm_le {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real {t : EuclideanSpace ℝ (Fin d) | t.l1Norm ≤ r} ≤ 2 * r ^ d := by
  rw [measureReal_def, volume_l1Norm_le hd hr, ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_right (two_pow_div_factorial_le_two d) (pow_nonneg hr d)

private lemma setIntegral_abs_gt_exp_neg_mul_sq_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫ u in {u : ℝ | r < |u|}, Real.exp (-a * u ^ 2 / 2) ≤
      Real.sqrt (2 * Real.pi / a) * Real.exp (-a * r ^ 2 / 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a * u ^ 2 / 2)
  have hg_eq : g = fun u : ℝ ↦ Real.exp (-(a / 2) * u ^ 2) := by ext u; dsimp [g]; ring_nf
  have hg_int : Integrable g := hg_eq ▸ integrable_exp_neg_mul_sq (half_pos ha)
  have hIoi : ∫ u in Set.Ioi r, g u ≤
      2⁻¹ * Real.sqrt (2 * Real.pi / a) * Real.exp (-a * r ^ 2 / 2) := by
    have hpt : ∀ u ∈ Set.Ioi r,
        g u ≤ Real.exp (-a * r ^ 2 / 2) * Real.exp (-(a / 2) * (u - r) ^ 2) := by
      intro u hu; dsimp [g]; rw [← Real.exp_add, Real.exp_le_exp]
      have hu_gt : 0 ≤ u - r := sub_nonneg.mpr (Set.mem_Ioi.mp hu).le
      have hsq : u ^ 2 = (u - r) ^ 2 + 2 * r * (u - r) + r ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg zero_le_two hr) hu_gt]
    have h_rhs : IntegrableOn
        (fun u ↦ Real.exp (-a * r ^ 2 / 2) * Real.exp (-(a / 2) * (u - r) ^ 2)) (Set.Ioi r) :=
      (((integrable_exp_neg_mul_sq (half_pos ha)).comp_sub_right r).const_mul _).integrableOn
    have h1 : ∫ u in Set.Ioi r, g u ≤
        Real.exp (-a * r ^ 2 / 2) * ∫ u in Set.Ioi r, Real.exp (-(a / 2) * (u - r) ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hg_int.integrableOn h_rhs measurableSet_Ioi hpt
    have hshift : ∫ u in Set.Ioi r, Real.exp (-(a / 2) * (u - r) ^ 2) =
        ∫ w in Set.Ioi 0, Real.exp (-(a / 2) * w ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self _ r]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : 0 < w <;> simp [hw, Set.mem_Ioi]
    have hhalf : ∫ w in Set.Ioi 0, Real.exp (-(a / 2) * w ^ 2) =
        2⁻¹ * Real.sqrt (2 * Real.pi / a) := by
      have hfull : ∫ w : ℝ, Real.exp (-(a / 2) * w ^ 2) = Real.sqrt (2 * Real.pi / a) := by
        convert integral_gaussian (a / 2) using 2
        field_simp
      have hsym : ∫ w : ℝ, Real.exp (-(a / 2) * w ^ 2) =
          2 * ∫ w in Set.Ioi 0, Real.exp (-(a / 2) * w ^ 2) := by
        have h := integral_comp_abs (f := fun w : ℝ ↦ Real.exp (-(a / 2) * w ^ 2))
        simpa only [sq_abs] using h
      linarith
    rw [hshift, hhalf] at h1; linarith
  have hS : MeasurableSet {u : ℝ | r < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpt_ind : ∀ u : ℝ, {u : ℝ | r < |u|}.indicator g u ≤
      (Set.Ioi r).indicator g u + (Set.Iio (-r)).indicator g u := fun u ↦ by
    by_cases hu : r < |u|
    · rw [indicator_of_mem hu]
      rcases lt_abs.mp hu with h1 | h2
      · rw [indicator_of_mem (Set.mem_Ioi.mpr h1)]
        exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
      · rw [indicator_of_mem (Set.mem_Iio.mpr (by linarith))]
        exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
    · rw [indicator_of_notMem hu]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
        (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
  have hneg : ∫ u in Set.Iio (-r), g u = ∫ u in Set.Ioi r, g u := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hgn : g (-u) = g u := by dsimp [g]; simp
    by_cases hu : u ∈ Set.Ioi r
    · simp [indicator_of_mem hu, indicator_of_mem (show -u ∈ Set.Iio (-r) by simpa using hu), hgn]
    · simp [indicator_of_notMem hu, indicator_of_notMem (show -u ∉ Set.Iio (-r) by simpa using hu)]
  rw [← integral_indicator hS]
  calc ∫ u, {u : ℝ | r < |u|}.indicator g u
      ≤ ∫ u, (Set.Ioi r).indicator g u + (Set.Iio (-r)).indicator g u :=
        integral_mono (hg_int.indicator hS)
          ((hg_int.indicator measurableSet_Ioi).add (hg_int.indicator measurableSet_Iio)) hpt_ind
    _ = (∫ u in Set.Ioi r, g u) + (∫ u in Set.Iio (-r), g u) := by
        rw [integral_add (hg_int.indicator measurableSet_Ioi) (hg_int.indicator measurableSet_Iio),
          integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio]
    _ = 2 * ∫ u in Set.Ioi r, g u := by rw [hneg]; ring
    _ ≤ Real.sqrt (2 * Real.pi / a) * Real.exp (-a * r ^ 2 / 2) := by linarith

private lemma setIntegral_coord_gt_exp_neg_mul_norm_sq_le {d : ℕ} (hd : 0 < d) {a r : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (i : Fin d) :
    ∫ t in {t : EuclideanSpace ℝ (Fin d) | r < |t i|}, Real.exp (-a * ‖t‖ ^ 2 / 2) ≤
      (2 * Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-a * r ^ 2 / 2) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ Real.exp (-a * ‖t‖ ^ 2 / 2)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a * u ^ 2 / 2)
  have hg_full : ∫ u : ℝ, g u = Real.sqrt (2 * Real.pi / a) := by
    rw [show g = fun u ↦ Real.exp (-(a / 2) * u ^ 2) by ext u; dsimp [g]; congr 1; ring]
    convert integral_gaussian (a / 2) using 2
    field_simp
  let F : Fin d → ℝ → ℝ := fun j u ↦ if j = i then {u : ℝ | r < |u|}.indicator g u else g u
  have hU_meas : MeasurableSet {t : EuclideanSpace ℝ (Fin d) | r < |t i|} :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (EuclideanSpace.proj i).continuous).measurable
  have hpi : ∫ t in {t : EuclideanSpace ℝ (Fin d) | r < |t i|}, f t =
      ∏ j : Fin d, ∫ u : ℝ, F j u := by
    rw [← integral_indicator hU_meas, ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    have hcongr : (fun x : Fin d → ℝ ↦ {t : EuclideanSpace ℝ (Fin d) | r < |t i|}.indicator f
        (WithLp.toLp 2 x)) = fun x : Fin d → ℝ ↦ ∏ j : Fin d, F j (x j) := by
      ext x
      have hfx : f (WithLp.toLp 2 x) = ∏ j : Fin d, g (x j) := by
        simp only [f, g, EuclideanSpace.real_norm_sq_eq, ← Real.exp_sum]
        congr 1; rw [Finset.mul_sum, Finset.sum_div]
      by_cases hx : r < |x i|
      · rw [indicator_of_mem (by simpa using hx), hfx]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp [F, indicator_of_mem (show x j ∈ {u : ℝ | r < |u|} from hx)]
        · simp [F, hj]
      · rw [indicator_of_notMem (by simpa using hx)]
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        simp only [F, ↓reduceIte]
        exact indicator_of_notMem (show x i ∉ {u : ℝ | r < |u|} from hx) g
    rw [hcongr, integral_fintype_prod_volume_eq_prod]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∫ u : ℝ, F j u =
      Real.sqrt (2 * Real.pi / a) ^ (d - 1) := by
    calc ∏ j ∈ Finset.univ.erase i, ∫ u : ℝ, F j u
        = ∏ _j ∈ Finset.univ.erase i, ∫ u : ℝ, g u :=
          Finset.prod_congr rfl fun j hj ↦ by simp [F, (Finset.mem_erase.mp hj).1]
      _ = (∫ u : ℝ, g u) ^ (Finset.univ.erase i).card := by rw [Finset.prod_const]
      _ = Real.sqrt (2 * Real.pi / a) ^ (d - 1) := by
          rw [hg_full, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hprod_eq : (∏ j : Fin d, ∫ u : ℝ, F j u) =
      (∫ u in {u : ℝ | r < |u|}, g u) * Real.sqrt (2 * Real.pi / a) ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∫ u : ℝ, F j u) (Finset.mem_univ i), hrest]
    simp [F, integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
  have hpow : Real.sqrt (2 * Real.pi / a) * Real.exp (-a * r ^ 2 / 2) *
      Real.sqrt (2 * Real.pi / a) ^ (d - 1) =
      (2 * Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-a * r ^ 2 / 2) := by
    have hd_sub : Real.sqrt (2 * Real.pi / a) * Real.sqrt (2 * Real.pi / a) ^ (d - 1) =
        Real.sqrt (2 * Real.pi / a) ^ d := by
      have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      conv_rhs => rw [this, pow_succ]
      ring
    rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, hd_sub, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rw [hpi, hprod_eq]
  exact (mul_le_mul_of_nonneg_right (setIntegral_abs_gt_exp_neg_mul_sq_le ha hr)
    (by positivity)).trans_eq hpow

/-- Gaussian tail integral outside an $\ell_1$-ball on `EuclideanSpace ℝ (Fin d)`:
for `0 < d`, `0 < a`, and `0 ≤ T₁`,
`∫ t in {t | T₁ < t.l1Norm}, exp (-a * ‖t‖ ^ 2 / 2) ≤
d * (2 * π / a) ^ (d / 2) * exp (-a * (T₁ / d) ^ 2 / 2)`. -/
theorem setIntegral_l1Norm_gt_exp_neg_mul_norm_sq_le {d : ℕ} (hd : 0 < d) {a T₁ : ℝ}
    (ha : 0 < a) (hT₁ : 0 ≤ T₁) :
    ∫ t in {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm}, Real.exp (-a * ‖t‖ ^ 2 / 2) ≤
      (d : ℝ) * (2 * Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-a * (T₁ / d) ^ 2 / 2) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ Real.exp (-a * ‖t‖ ^ 2 / 2)
  have hf_int : Integrable f := by
    have : f = fun t ↦ Real.exp (-(a / 2) * ‖t‖ ^ 2) := by ext t; dsimp [f]; ring_nf
    exact this ▸ integrable_exp_neg_mul_norm_sq_piLp (half_pos ha)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let r : ℝ := T₁ / d
  let U : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ {t | r < |t i|}
  have hU_meas : ∀ i, MeasurableSet (U i) := fun i ↦
    measurableSet_lt measurable_const
      (continuous_abs.comp (EuclideanSpace.proj i).continuous).measurable
  have hcover : {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm} ⊆ ⋃ i : Fin d, U i := by
    intro t ht; rw [mem_ofPred_eq] at ht; by_contra hnot
    simp only [mem_iUnion, not_exists, U, mem_ofPred_eq, not_lt] at hnot
    have hl1 : t.l1Norm ≤ T₁ := by
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin d)))
        Finset.univ_nonempty (fun j ↦ ‖t j‖₊)
      have hlinf : linftyNorm t ≤ r := by
        rw [linftyNorm_def, Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]; exact hnot i
      calc t.l1Norm ≤ (d : ℝ) * linftyNorm t := l1Norm_le_mul_linftyNorm t
        _ ≤ (d : ℝ) * r := mul_le_mul_of_nonneg_left hlinf hd_pos.le
        _ = T₁ := mul_div_cancel₀ T₁ hd_pos.ne'
    linarith
  have hpt : ∀ t : EuclideanSpace ℝ (Fin d),
      {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm}.indicator f t ≤
        ∑ i : Fin d, (U i).indicator f t := fun t ↦ by
    by_cases ht : t ∈ {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm}
    · rw [indicator_of_mem ht]
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ht)
      exact (indicator_of_mem hi f).symm.trans_le (Finset.single_le_sum
        (fun j _ ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _) (Finset.mem_univ i))
    · rw [indicator_of_notMem ht]
      exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  have hL1 : MeasurableSet {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm} :=
    measurableSet_lt measurable_const EuclideanSpace.continuous_l1Norm.measurable
  calc ∫ t in {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm}, f t
      = ∫ t, {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm}.indicator f t :=
        (integral_indicator hL1).symm
    _ ≤ ∫ t, ∑ i : Fin d, (U i).indicator f t :=
        integral_mono (hf_int.indicator hL1)
          (integrable_finsetSum Finset.univ fun i _ ↦ hf_int.indicator (hU_meas i)) hpt
    _ = ∑ i : Fin d, ∫ t in U i, f t := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hf_int.indicator (hU_meas i)]
        exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (hU_meas i)
    _ ≤ ∑ _i : Fin d, (2 * Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-a * r ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ ↦
          setIntegral_coord_gt_exp_neg_mul_norm_sq_le hd ha (by positivity) i
    _ = (d : ℝ) * (2 * Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-a * (T₁ / d) ^ 2 / 2) := by
        simp [r, mul_assoc]

end L1VolumeAndGaussianTails

end PaperLib.ProbabilityTheory

end
