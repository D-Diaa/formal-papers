module

public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Moments.Variance

/-!
# Variance-Based Sobol' Sensitivity Analysis on Product Probability Spaces

Variance-based global sensitivity analysis (Sobol' indices) on finite product probability spaces
`Measure.pi μ` without requiring `DecidableEq` on the coordinate index type `ι`.

Given a subset `u : Set ι` of coordinates and two configurations `x, y : ∀ i, E i`, the coordinate
splice `sobolSplice u x y` retains `x i` for `i ∈ u` and replaces `i ∉ u` by `y i`. On the product
space `(Measure.pi μ).prod (Measure.pi μ)` of two independent draws, the splice-swap involution
`(x, y) ↦ (sobolSplice u x y, sobolSplice u y x)` is measure-preserving, so `sobolSplice u` pushes
`(Measure.pi μ).prod (Measure.pi μ)` forward to `Measure.pi μ`.

Integrating out the complement coordinates defines the subset conditional mean
`sobolCondMean μ u f`, its variance `sobolCondVar μ u f`, and the expected conditional residual
variance `sobolResidVar μ u f`. Normalizing by the total variance `variance f (Measure.pi μ)` yields
the closed Sobol' index `closedSobolIndex μ u f`, the first-order Sobol' index
`firstOrderSobolIndex μ i f`, and the total-effect Sobol' index `totalSobolIndex μ i f`.

## Main declarations

- `PaperLib.ProbabilityTheory.sobolSplice`, `PaperLib.ProbabilityTheory.sobolSplice_swap_self`,
  `PaperLib.ProbabilityTheory.sobolSplice_sobolSplice`,
  `PaperLib.ProbabilityTheory.measurable_sobolSplice`,
  `PaperLib.ProbabilityTheory.measurePreserving_sobolSplice_swap`,
  `PaperLib.ProbabilityTheory.measurePreserving_sobolSplice`,
  `PaperLib.ProbabilityTheory.integral_sobolSplice_swap_prod`,
  `PaperLib.ProbabilityTheory.integral_sobolSplice_swap`: coordinate splice along `u : Set ι`,
  nested splice algebra, and measure/integral invariance on finite product probability spaces.
- `PaperLib.ProbabilityTheory.sobolCondMean`, `PaperLib.ProbabilityTheory.sobolCondVar`,
  `PaperLib.ProbabilityTheory.sobolResidVar`,
  `PaperLib.ProbabilityTheory.eLpNorm_two_sobolCondMean_le`,
  `PaperLib.ProbabilityTheory.memLp_two_sobolCondMean`,
  `PaperLib.ProbabilityTheory.eLpNorm_sobolCondMean_sub_le`,
  `PaperLib.ProbabilityTheory.integral_sobolCondMean`,
  `PaperLib.ProbabilityTheory.integral_sobolCondMean_mul`,
  `PaperLib.ProbabilityTheory.sobolCondMean_sobolCondMean`,
  `PaperLib.ProbabilityTheory.sobolCondMean_sobolCondMean_ae`,
  `PaperLib.ProbabilityTheory.sobolCondMean_idem`,
  `PaperLib.ProbabilityTheory.sobolCondMean_idem_ae`: subset conditional mean, $L^2$
  contractivity, self-adjointness, and semilattice orthogonal-projection calculus.
- `PaperLib.ProbabilityTheory.sobolResidVar_eq_double_integral`,
  `PaperLib.ProbabilityTheory.sobolResidVar_eq_integral_sub_sq`,
  `PaperLib.ProbabilityTheory.variance_eq_sobolCondVar_add_sobolResidVar`,
  `PaperLib.ProbabilityTheory.sobolCondVar_mono`, `PaperLib.ProbabilityTheory.sobolResidVar_anti`,
  `PaperLib.ProbabilityTheory.sobolCondVar_add_sobolCondVar_compl_le`: residual variance
  representations, law of total variance, subset monotonicity/antitonicity, and
  disjoint-complement subadditivity.
- `PaperLib.ProbabilityTheory.closedSobolIndex`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex`,
  `PaperLib.ProbabilityTheory.totalSobolIndex`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_eq_one_sub`,
  `PaperLib.ProbabilityTheory.closedSobolIndex_mono`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_le_totalSobolIndex`: normalized Sobol'
  sensitivity indices, unit-interval bounds, monotonicity, and first-order vs. total-effect
  inequality.
- `PaperLib.ProbabilityTheory.sobolCondVar_const_mul_add`,
  `PaperLib.ProbabilityTheory.sobolResidVar_const_mul_add`,
  `PaperLib.ProbabilityTheory.closedSobolIndex_const_mul_add`,
  `PaperLib.ProbabilityTheory.variance_of_additive`,
  `PaperLib.ProbabilityTheory.sobolCondVar_of_additive`,
  `PaperLib.ProbabilityTheory.sobolResidVar_of_additive`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_of_additive`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_eq_firstOrderSobolIndex_of_additive`,
  `PaperLib.ProbabilityTheory.sum_firstOrderSobolIndex_of_additive`,
  `PaperLib.ProbabilityTheory.tendsto_sobolCondVar_of_tendsto_eLpNorm`,
  `PaperLib.ProbabilityTheory.tendsto_sobolResidVar_of_tendsto_eLpNorm`,
  `PaperLib.ProbabilityTheory.tendsto_closedSobolIndex_of_tendsto_eLpNorm`,
  `PaperLib.ProbabilityTheory.tendsto_firstOrderSobolIndex_of_tendsto_eLpNorm`,
  `PaperLib.ProbabilityTheory.tendsto_totalSobolIndex_of_tendsto_eLpNorm`: affine invariance,
  additive-model partition of unity, and $L^2$ continuity.
- `PaperLib.ProbabilityTheory.memLp_two_sobolSplice`,
  `PaperLib.ProbabilityTheory.integral_sobolSplice_prod`,
  `PaperLib.ProbabilityTheory.integral_fst_eq_integral_sobolSplice_prod`,
  `PaperLib.ProbabilityTheory.sobolCondVar_eq_integral_mul_sobolSplice_sub_sq`,
  `PaperLib.ProbabilityTheory.sobolCondVar_eq_integral_prod_mul_sobolSplice_sub_sq`,
  `PaperLib.ProbabilityTheory.covariance_sobolSplice`,
  `PaperLib.ProbabilityTheory.integral_sq_sub_sobolSplice_div_two`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_eq_jansen`: Saltelli covariance/integral and Jansen
  half-squared-difference pick-and-freeze identities.
- `PaperLib.ProbabilityTheory.variance_uniformMeasure_add`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_uniformMeasure_add_zero`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_uniformMeasure_add_one`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_uniformMeasure_add_zero`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_uniformMeasure_add_one`,
  `PaperLib.ProbabilityTheory.sum_firstOrderSobolIndex_uniformMeasure_add`,
  `PaperLib.ProbabilityTheory.variance_uniformMeasure_mul`,
  `PaperLib.ProbabilityTheory.sobolCondVar_uniformMeasure_mul_zero`,
  `PaperLib.ProbabilityTheory.sobolCondVar_uniformMeasure_mul_one`,
  `PaperLib.ProbabilityTheory.sobolResidVar_uniformMeasure_mul_zero`,
  `PaperLib.ProbabilityTheory.sobolResidVar_uniformMeasure_mul_one`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_uniformMeasure_mul_zero`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_uniformMeasure_mul_one`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_uniformMeasure_mul_zero`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_uniformMeasure_mul_one`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_lt_totalSobolIndex_uniformMeasure_mul`,
  `PaperLib.ProbabilityTheory.sum_firstOrderSobolIndex_uniformMeasure_mul`,
  `PaperLib.ProbabilityTheory.sum_firstOrderSobolIndex_uniformMeasure_mul_lt_one`: concrete
  bivariate additive and multiplicative interaction witnesses on `[0, 1]²`.

## References

* I. M. Sobol', *Global sensitivity indices for nonlinear mathematical models and their Monte Carlo
  estimates*, Mathematics and Computers in Simulation (2001), `doi:10.1016/s0378-4754(00)00270-6`.
* B. Efron and C. Stein, *The Jackknife Estimate of Variance*, The Annals of Statistics (1981),
  `doi:10.1214/aos/1176345462`.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015,
  `doi:10.1007/978-3-319-23395-6`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

open Filter MeasureTheory Set _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Coordinate Splice and Measure Preservation -/

section Splice

variable {ι : Type*} {E : ι → Type*}

/-- Coordinate splice of `x, y : ∀ i, E i` along `u : Set ι`, selecting `x i` for `i ∈ u` and
`y i` for `i ∉ u`. -/
noncomputable def sobolSplice (u : Set ι) (x y : ∀ i, E i) (i : ι) : E i :=
  @ite _ (i ∈ u) (Classical.propDecidable _) (x i) (y i)

/-- Explicit unfolding of `sobolSplice` at coordinate `i`. -/
theorem sobolSplice_def (u : Set ι) (x y : ∀ i, E i) (i : ι) :
    sobolSplice u x y i = @ite _ (i ∈ u) (Classical.propDecidable _) (x i) (y i) := by
  rfl

/-- On coordinates `i ∈ u`, `sobolSplice u x y` agrees with `x`. -/
@[simp, grind =]
theorem sobolSplice_of_mem {u : Set ι} (x y : ∀ i, E i) {i : ι} (hi : i ∈ u) :
    sobolSplice u x y i = x i := by
  simp [sobolSplice_def, hi]

/-- On coordinates `i ∉ u`, `sobolSplice u x y` agrees with `y`. -/
@[simp, grind =]
theorem sobolSplice_of_notMem {u : Set ι} (x y : ∀ i, E i) {i : ι} (hi : i ∉ u) :
    sobolSplice u x y i = y i := by
  simp [sobolSplice_def, hi]

/-- Splicing along the empty coordinate set returns the second configuration `y`. -/
@[simp, grind =]
theorem sobolSplice_empty (x y : ∀ i, E i) : sobolSplice (∅ : Set ι) x y = y := by
  ext i
  simp

/-- Splicing along `Set.univ` returns the first configuration `x`. -/
@[simp, grind =]
theorem sobolSplice_univ (x y : ∀ i, E i) : sobolSplice (Set.univ : Set ι) x y = x := by
  ext i
  simp

/-- Splicing a configuration `x` with itself along any subset `u` returns `x`. -/
@[simp, grind =]
theorem sobolSplice_self (u : Set ι) (x : ∀ i, E i) : sobolSplice u x x = x := by
  ext i
  by_cases hi : i ∈ u <;> simp [hi]

/-- Splicing along `u` is left-idempotent in its first configuration argument. -/
theorem sobolSplice_sobolSplice_left (u : Set ι) (x y z : ∀ i, E i) :
    sobolSplice u (sobolSplice u x z) y = sobolSplice u x y := by
  ext i
  by_cases hi : i ∈ u <;> simp [hi]

/-- Splicing along the complement `uᶜ` swaps the roles of the two configurations. -/
theorem sobolSplice_compl (u : Set ι) (x y : ∀ i, E i) :
    sobolSplice uᶜ x y = sobolSplice u y x := by
  ext i
  by_cases hi : i ∈ u <;> simp [hi]

/-- Splicing `sobolSplice u x y` with `sobolSplice u y x` along `u` recovers `x`. -/
@[simp, grind =]
theorem sobolSplice_swap_self (u : Set ι) (x y : ∀ i, E i) :
    sobolSplice u (sobolSplice u x y) (sobolSplice u y x) = x := by
  ext i
  by_cases hi : i ∈ u <;> simp [hi]

/-- General nested coordinate-splice composition law:
`sobolSplice v (sobolSplice u x z) y = sobolSplice (u ∩ v) x (sobolSplice v z y)`. -/
theorem sobolSplice_sobolSplice (u v : Set ι) (x y z : ∀ i, E i) :
    sobolSplice v (sobolSplice u x z) y = sobolSplice (u ∩ v) x (sobolSplice v z y) := by
  ext i
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> simp [hu, hv]

/-- Joint measurability of the coordinate splice `(x, y) ↦ sobolSplice u x y` on a product of
measurable coordinate spaces. -/
theorem measurable_sobolSplice [∀ i, MeasurableSpace (E i)] (u : Set ι) :
    Measurable (fun p : (∀ i, E i) × (∀ i, E i) ↦ sobolSplice u p.1 p.2) := by
  refine .of_eval fun i ↦ ?_
  by_cases hi : i ∈ u
  · simp only [sobolSplice_of_mem _ _ hi]
    fun_prop
  · simp only [sobolSplice_of_notMem _ _ hi]
    fun_prop

/-- On the square of a finite product probability measure `(Measure.pi μ).prod (Measure.pi μ)`,
the coordinate splice-swap map `(x, y) ↦ (sobolSplice u x y, sobolSplice u y x)` is
measure-preserving. -/
theorem measurePreserving_sobolSplice_swap [Fintype ι] [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (u : Set ι) :
    MeasurePreserving
      (fun p : (∀ i, E i) × (∀ i, E i) ↦ (sobolSplice u p.1 p.2, sobolSplice u p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  let Φ : (∀ i, E i) × (∀ i, E i) → (∀ i, E i) × (∀ i, E i) :=
    fun p ↦ (sobolSplice u p.1 p.2, sobolSplice u p.2 p.1)
  have hΦ : Measurable Φ :=
    (measurable_sobolSplice u).prodMk ((measurable_sobolSplice u).comp measurable_swap)
  refine ⟨hΦ, ?_⟩
  let C : ∀ i, Set (Set (E i)) := fun i ↦ {s : Set (E i) | MeasurableSet s}
  have hC : ∀ i, MeasurableSpace.generateFrom (C i) = (inferInstance : MeasurableSpace (E i)) :=
    fun _ ↦ MeasurableSpace.generateFrom_measurableSet
  have hpiC : ∀ i, IsPiSystem (C i) := fun _ ↦ MeasurableSpace.isPiSystem_measurableSet
  have hspan : ∀ i, (μ i).FiniteSpanningSetsIn (C i) := fun i ↦ (μ i).toFiniteSpanningSetsIn
  have hgen :
      MeasurableSpace.generateFrom (Set.pi Set.univ '' Set.pi Set.univ C) = MeasurableSpace.pi :=
    generateFrom_eq_pi hC fun i ↦ (hspan i).isCountablySpanning
  refine (Measure.prod_eq_generateFrom hgen hgen (IsPiSystem.pi hpiC) (IsPiSystem.pi hpiC)
    (Measure.FiniteSpanningSetsIn.pi hspan) (Measure.FiniteSpanningSetsIn.pi hspan) ?_).symm
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' : ∀ i, MeasurableSet (s i) := fun i ↦ hs i (Set.mem_univ i)
  have ht' : ∀ i, MeasurableSet (t i) := fun i ↦ ht i (Set.mem_univ i)
  have hrect : MeasurableSet ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) :=
    (MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht')
  rw [Measure.map_apply hΦ hrect]
  let s₁ : ∀ i, Set (E i) := fun i ↦ @ite _ (i ∈ u) (Classical.propDecidable _) (s i) (t i)
  let t₁ : ∀ i, Set (E i) := fun i ↦ @ite _ (i ∈ u) (Classical.propDecidable _) (t i) (s i)
  have hpre :
      Φ ⁻¹' ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) = (Set.univ.pi s₁) ×ˢ (Set.univ.pi t₁) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Φ, s₁, t₁]
    constructor
    · rintro ⟨hxs, hyt⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i ∈ u
        · simpa only [hi, ↓reduceIte, sobolSplice_of_mem x y hi] using hxs i
        · simpa only [hi, ↓reduceIte, sobolSplice_of_notMem y x hi] using hyt i
      · by_cases hi : i ∈ u
        · simpa only [hi, ↓reduceIte, sobolSplice_of_mem y x hi] using hyt i
        · simpa only [hi, ↓reduceIte, sobolSplice_of_notMem x y hi] using hxs i
    · rintro ⟨hx₁, hy₁⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i ∈ u
        · simpa only [sobolSplice_of_mem x y hi, hi, ↓reduceIte] using hx₁ i
        · simpa only [sobolSplice_of_notMem x y hi, hi, ↓reduceIte] using hy₁ i
      · by_cases hi : i ∈ u
        · simpa only [sobolSplice_of_mem y x hi, hi, ↓reduceIte] using hy₁ i
        · simpa only [sobolSplice_of_notMem y x hi, hi, ↓reduceIte] using hx₁ i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ u
  · simp only [s₁, t₁, hi, ↓reduceIte]
  · simp only [s₁, t₁, hi, ↓reduceIte, mul_comm]

/-- On `(Measure.pi μ).prod (Measure.pi μ)`, the coordinate splice `(x, y) ↦ sobolSplice u x y`
pushes the product measure forward to `Measure.pi μ`. -/
theorem measurePreserving_sobolSplice [Fintype ι] [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (u : Set ι) :
    MeasurePreserving (fun p : (∀ i, E i) × (∀ i, E i) ↦ sobolSplice u p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) :=
  measurePreserving_fst.comp (measurePreserving_sobolSplice_swap μ u)

end Splice

/-! ### Subset Conditional Mean, Conditional Variance, and Residual Variance -/

section CondMoments

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

/-- Subset conditional mean $\mathbb{E}[f(X) \mid X_u = x_u]$, obtained by integrating `f` over an
independent draw `y` in the complement coordinates `uᶜ`. -/
noncomputable def sobolCondMean (μ : ∀ i, Measure (E i)) (u : Set ι)
    (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) : ℝ :=
  ∫ y, f (sobolSplice u x y) ∂Measure.pi μ

/-- Explicit unfolding of `sobolCondMean`. -/
theorem sobolCondMean_def (μ : ∀ i, Measure (E i)) (u : Set ι)
    (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    sobolCondMean μ u f x = ∫ y, f (sobolSplice u x y) ∂Measure.pi μ := by
  rfl

/-- Subset conditional variance $V_u = \mathrm{Var}(\mathbb{E}[f(X) \mid X_u])$ of `f` with respect
to `Measure.pi μ`. -/
noncomputable def sobolCondVar (μ : ∀ i, Measure (E i)) (u : Set ι)
    (f : (∀ i, E i) → ℝ) : ℝ :=
  variance (sobolCondMean μ u f) (Measure.pi μ)

/-- Explicit unfolding of `sobolCondVar`. -/
theorem sobolCondVar_def (μ : ∀ i, Measure (E i)) (u : Set ι) (f : (∀ i, E i) → ℝ) :
    sobolCondVar μ u f = variance (sobolCondMean μ u f) (Measure.pi μ) := by
  rfl

/-- Expected conditional residual variance $\mathbb{E}[\mathrm{Var}(f(X) \mid X_u)]$ obtained by
integrating the slice variance over `x` with respect to `Measure.pi μ`. -/
noncomputable def sobolResidVar (μ : ∀ i, Measure (E i)) (u : Set ι)
    (f : (∀ i, E i) → ℝ) : ℝ :=
  ∫ x, variance (fun y ↦ f (sobolSplice u x y)) (Measure.pi μ) ∂Measure.pi μ

/-- Explicit unfolding of `sobolResidVar`. -/
theorem sobolResidVar_def (μ : ∀ i, Measure (E i)) (u : Set ι) (f : (∀ i, E i) → ℝ) :
    sobolResidVar μ u f =
      ∫ x, variance (fun y ↦ f (sobolSplice u x y)) (Measure.pi μ) ∂Measure.pi μ := by
  rfl

/-- `sobolCondMean μ u f` depends on `x` only through its coordinates in `u`. -/
theorem sobolCondMean_sobolSplice_left (μ : ∀ i, Measure (E i)) (u : Set ι)
    (f : (∀ i, E i) → ℝ) (x z : ∀ i, E i) :
    sobolCondMean μ u f (sobolSplice u x z) = sobolCondMean μ u f x := by
  simp only [sobolCondMean_def, sobolSplice_sobolSplice_left]

/-- Nonnegativity of the subset conditional variance `sobolCondVar`. -/
theorem sobolCondVar_nonneg (μ : ∀ i, Measure (E i)) (u : Set ι) (f : (∀ i, E i) → ℝ) :
    0 ≤ sobolCondVar μ u f :=
  variance_nonneg _ _

/-- Nonnegativity of the expected conditional residual variance `sobolResidVar`. -/
theorem sobolResidVar_nonneg (μ : ∀ i, Measure (E i)) (u : Set ι) (f : (∀ i, E i) → ℝ) :
    0 ≤ sobolResidVar μ u f :=
  integral_nonneg fun _ ↦ variance_nonneg _ _

/-- Conditioning on the empty coordinate set produces the constant unconditional expectation. -/
@[simp, grind =]
theorem sobolCondMean_empty (μ : ∀ i, Measure (E i)) (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    sobolCondMean μ ∅ f x = ∫ y, f y ∂Measure.pi μ := by
  simp [sobolCondMean_def]

/-- Conditioning on `Set.univ` reproduces `f` pointwise on a product probability space. -/
@[simp, grind =]
theorem sobolCondMean_univ (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    sobolCondMean μ Set.univ f x = f x := by
  simp [sobolCondMean_def]

/-- The subset conditional variance along the empty set vanishes. -/
@[simp, grind =]
theorem sobolCondVar_empty (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, E i) → ℝ) :
    sobolCondVar μ ∅ f = 0 := by
  rw [sobolCondVar_def]
  have hconst : sobolCondMean μ ∅ f = fun _ ↦ ∫ y, f y ∂Measure.pi μ := by
    ext x
    exact sobolCondMean_empty μ f x
  rw [hconst, ← covariance_self measurable_const.aemeasurable, covariance_const_left]

/-- The subset conditional variance along `Set.univ` equals the full variance of `f`. -/
@[simp, grind =]
theorem sobolCondVar_univ (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, E i) → ℝ) :
    sobolCondVar μ Set.univ f = variance f (Measure.pi μ) := by
  rw [sobolCondVar_def]
  have hid : sobolCondMean μ Set.univ f = f := by
    ext x
    exact sobolCondMean_univ μ f x
  rw [hid]

/-- The residual variance after conditioning on all coordinates `Set.univ` vanishes. -/
@[simp, grind =]
theorem sobolResidVar_univ (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, E i) → ℝ) :
    sobolResidVar μ Set.univ f = 0 := by
  rw [sobolResidVar_def]
  have hzero : (fun x : ∀ i, E i ↦ variance (fun y ↦ f (sobolSplice Set.univ x y)) (Measure.pi μ)) =
      fun _ ↦ 0 := by
    ext x
    simp only [sobolSplice_univ, ← covariance_self measurable_const.aemeasurable,
      covariance_const_left]
  rw [hzero, integral_zero]

/-- The residual variance after conditioning on the empty set equals the full variance of `f`. -/
@[simp, grind =]
theorem sobolResidVar_empty (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, E i) → ℝ) :
    sobolResidVar μ ∅ f = variance f (Measure.pi μ) := by
  simp [sobolResidVar_def]

/-- Pointwise idempotence of `sobolCondMean μ u` on a product probability space. -/
@[simp, grind =]
theorem sobolCondMean_idem (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : Set ι) (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    sobolCondMean μ u (sobolCondMean μ u f) x = sobolCondMean μ u f x := by
  simp [sobolCondMean_def, sobolSplice_sobolSplice_left]

/-- Almost everywhere idempotence of `sobolCondMean μ u` on a product probability space. -/
theorem sobolCondMean_idem_ae (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : Set ι) (f : (∀ i, E i) → ℝ) :
    sobolCondMean μ u (sobolCondMean μ u f) =ᵐ[Measure.pi μ] sobolCondMean μ u f :=
  .of_forall (sobolCondMean_idem μ u f)

section Probability

variable {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Product-measure integral invariance under the coordinate splice-swap involution
`(x, y) ↦ (sobolSplice u x y, sobolSplice u y x)`. -/
theorem integral_sobolSplice_swap_prod (u : Set ι) {G : (∀ i, E i) × (∀ i, E i) → ℝ}
    (hG : Integrable G ((Measure.pi μ).prod (Measure.pi μ))) :
    ∫ p, G p ∂((Measure.pi μ).prod (Measure.pi μ)) =
      ∫ p, G (sobolSplice u p.1 p.2, sobolSplice u p.2 p.1)
        ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  have hmp := measurePreserving_sobolSplice_swap μ u
  have hG' : AEStronglyMeasurable G
      (((Measure.pi μ).prod (Measure.pi μ)).map
        (fun p ↦ (sobolSplice u p.1 p.2, sobolSplice u p.2 p.1))) := by
    rw [hmp.map_eq]
    exact hG.aestronglyMeasurable
  calc
    ∫ p, G p ∂((Measure.pi μ).prod (Measure.pi μ))
        = ∫ p, G p ∂(((Measure.pi μ).prod (Measure.pi μ)).map
            (fun p ↦ (sobolSplice u p.1 p.2, sobolSplice u p.2 p.1))) := by
          rw [hmp.map_eq]
    _ = ∫ p, G (sobolSplice u p.1 p.2, sobolSplice u p.2 p.1)
          ∂((Measure.pi μ).prod (Measure.pi μ)) :=
          integral_map hmp.aemeasurable hG'

/-- Iterated integral invariance under swapping coordinates outside `u`: for any integrable
`G : (∀ i, E i) × (∀ i, E i) → ℝ` on `(Measure.pi μ).prod (Measure.pi μ)`, replacing `(x, y)` by
`(sobolSplice u x y, sobolSplice u y x)` preserves the double integral. -/
theorem integral_sobolSplice_swap (u : Set ι) {G : (∀ i, E i) × (∀ i, E i) → ℝ}
    (hG : Integrable G ((Measure.pi μ).prod (Measure.pi μ))) :
    ∫ x, ∫ y, G (x, y) ∂Measure.pi μ ∂Measure.pi μ =
      ∫ x, ∫ y, G (sobolSplice u x y, sobolSplice u y x) ∂Measure.pi μ ∂Measure.pi μ := by
  have hmp := measurePreserving_sobolSplice_swap μ u
  have hG_swap : Integrable
      (fun p : (∀ i, E i) × (∀ i, E i) ↦ G (sobolSplice u p.1 p.2, sobolSplice u p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    ((memLp_one_iff_integrable.mpr hG).comp_measurePreserving hmp).integrable le_rfl
  rw [← integral_prod G hG, ← integral_prod _ hG_swap]
  exact integral_sobolSplice_swap_prod u hG

/-- Under `(Measure.pi μ).prod (Measure.pi μ)`, evaluating any `AEStronglyMeasurable` function `g`
on `sobolSplice u p.1 p.2` has the same expectation as `g` under `Measure.pi μ`. -/
theorem integral_sobolSplice_prod (u : Set ι) {g : (∀ i, E i) → ℝ}
    (hg : AEStronglyMeasurable g (Measure.pi μ)) :
    ∫ p, g (sobolSplice u p.1 p.2) ∂((Measure.pi μ).prod (Measure.pi μ)) =
      ∫ x, g x ∂Measure.pi μ := by
  have hmp := measurePreserving_sobolSplice μ u
  have hg' : AEStronglyMeasurable g
      (((Measure.pi μ).prod (Measure.pi μ)).map (fun p ↦ sobolSplice u p.1 p.2)) := by
    rwa [hmp.map_eq]
  exact (integral_map hmp.aemeasurable hg').symm.trans (by rw [hmp.map_eq])

private lemma integrable_sobolSplice_prod (u : Set ι) {g : (∀ i, E i) → ℝ}
    (hg : Integrable g (Measure.pi μ)) :
    Integrable (fun p : (∀ i, E i) × (∀ i, E i) ↦ g (sobolSplice u p.1 p.2))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  have hmp := measurePreserving_sobolSplice μ u
  exact ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hmp).integrable le_rfl

/-- Law of iterated expectation for `sobolCondMean`: the expectation of `sobolCondMean μ u f`
equals the unconditional expectation of `f`. -/
theorem integral_sobolCondMean (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    ∫ x, sobolCondMean μ u f x ∂Measure.pi μ = ∫ x, f x ∂Measure.pi μ := by
  have hF : Integrable (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice u p.1 p.2))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    integrable_sobolSplice_prod u (hf.integrable one_le_two)
  simp only [sobolCondMean_def]
  rw [← integral_prod _ hF, integral_sobolSplice_prod u hf.aestronglyMeasurable]

/-- $L^2$ norm non-expansiveness of `sobolCondMean μ u`: taking the subset conditional mean does
not increase the $L^2(\mu_\pi)$ norm. -/
theorem eLpNorm_two_sobolCondMean_le (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    eLpNorm (sobolCondMean μ u f) 2 (Measure.pi μ) ≤ eLpNorm f 2 (Measure.pi μ) := by
  let ν := Measure.pi μ
  have hmp := measurePreserving_sobolSplice μ u
  have hF : MemLp (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice u p.1 p.2)) 2 (ν.prod ν) :=
    hf.comp_measurePreserving hmp
  have hF_norm : eLpNorm (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice u p.1 p.2)) 2
      (ν.prod ν) = eLpNorm f 2 ν :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  have hiter := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := 2) hF.aestronglyMeasurable
  rw [← hF_norm, hiter]
  refine eLpNorm_mono_eNorm_ae hF.aestronglyMeasurable.integral_prod_right' ?_
  filter_upwards [hF.ae_memLp_prod_right] with x _
  calc
    ‖sobolCondMean μ u f x‖ₑ = ‖∫ y, f (sobolSplice u x y) ∂ν‖ₑ := rfl
    _ ≤ ∫⁻ y, ‖f (sobolSplice u x y)‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm (fun y ↦ f (sobolSplice u x y)) 1 ν := lintegral_eNorm_le_eLpNorm_one
    _ ≤ ‖eLpNorm (fun y ↦ f (sobolSplice u x y)) 2 ν‖ₑ := by
      simpa only [eNorm_eq_self] using
        (eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := fun y ↦ f (sobolSplice u x y))
          one_le_two)

/-- Conditional expectation `sobolCondMean μ u f` preserves square-integrability `MemLp _ 2`. -/
theorem memLp_two_sobolCondMean (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    MemLp (sobolCondMean μ u f) 2 (Measure.pi μ) :=
  (eLpNorm_two_sobolCondMean_le u hf).trans_lt hf

/-- $L^2$ contractivity of `sobolCondMean μ u`: taking the subset conditional mean does not
increase the $L^2$ distance between square-integrable observables. -/
theorem eLpNorm_sobolCondMean_sub_le (u : Set ι) {f g : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : MemLp g 2 (Measure.pi μ)) :
    eLpNorm (sobolCondMean μ u f - sobolCondMean μ u g) 2 (Measure.pi μ) ≤
      eLpNorm (f - g) 2 (Measure.pi μ) := by
  have hf_int := (integrable_sobolSplice_prod u (hf.integrable one_le_two)).prod_right_ae
  have hg_int := (integrable_sobolSplice_prod u (hg.integrable one_le_two)).prod_right_ae
  have hae : sobolCondMean μ u f - sobolCondMean μ u g =ᵐ[Measure.pi μ]
      sobolCondMean μ u (f - g) := by
    filter_upwards [hf_int, hg_int] with x hfx hgx
    simp only [Pi.sub_apply, sobolCondMean_def]
    exact (integral_sub hfx hgx).symm
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_two_sobolCondMean_le u (hf.sub hg)

/-- $L^2$ self-adjointness of `sobolCondMean μ u`: for square-integrable `f` and `g`,
`∫ x, sobolCondMean μ u f x * g x ∂Measure.pi μ =
  ∫ x, f x * sobolCondMean μ u g x ∂Measure.pi μ`. -/
theorem integral_sobolCondMean_mul (u : Set ι) {f g : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : MemLp g 2 (Measure.pi μ)) :
    ∫ x, sobolCondMean μ u f x * g x ∂Measure.pi μ =
      ∫ x, f x * sobolCondMean μ u g x ∂Measure.pi μ := by
  let H : (∀ i, E i) × (∀ i, E i) → ℝ := fun p ↦ f (sobolSplice u p.1 p.2) * g p.1
  have hH : Integrable H ((Measure.pi μ).prod (Measure.pi μ)) :=
    (hf.comp_measurePreserving (measurePreserving_sobolSplice μ u)).integrable_mul
      (hg.comp_fst (Measure.pi μ))
  calc
    ∫ x, sobolCondMean μ u f x * g x ∂Measure.pi μ
        = ∫ x, ∫ y, H (x, y) ∂Measure.pi μ ∂Measure.pi μ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [H, sobolCondMean_def, ← integral_mul_const]
    _ = ∫ x, ∫ y, H (sobolSplice u x y, sobolSplice u y x) ∂Measure.pi μ ∂Measure.pi μ :=
          integral_sobolSplice_swap u hH
    _ = ∫ x, f x * sobolCondMean μ u g x ∂Measure.pi μ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [H, sobolSplice_swap_self, sobolCondMean_def, ← integral_const_mul]

/-- Pointwise semilattice projection law for `sobolCondMean` at any configuration `x` whose
`(u ∩ v)`-slice is integrable: conditioning on `v` and then on `u` equals conditioning on
`u ∩ v`. -/
theorem sobolCondMean_sobolCondMean (u v : Set ι) {f : (∀ i, E i) → ℝ} {x : ∀ i, E i}
    (hx : Integrable (fun w ↦ f (sobolSplice (u ∩ v) x w)) (Measure.pi μ)) :
    sobolCondMean μ u (sobolCondMean μ v f) x = sobolCondMean μ (u ∩ v) f x := by
  simp only [sobolCondMean_def, sobolSplice_sobolSplice]
  have hprod : Integrable
      (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice (u ∩ v) x (sobolSplice v p.1 p.2)))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    integrable_sobolSplice_prod v (g := fun w ↦ f (sobolSplice (u ∩ v) x w)) hx
  rw [← integral_prod _ hprod]
  exact integral_sobolSplice_prod v (g := fun w ↦ f (sobolSplice (u ∩ v) x w))
    hx.aestronglyMeasurable

/-- Almost everywhere semilattice projection law for `sobolCondMean`: for arbitrary subsets
`u, v : Set ι` and `f ∈ L²(Measure.pi μ)`, conditioning on `v` and then on `u` agrees almost
everywhere with conditioning on `u ∩ v`. -/
theorem sobolCondMean_sobolCondMean_ae (u v : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolCondMean μ u (sobolCondMean μ v f) =ᵐ[Measure.pi μ] sobolCondMean μ (u ∩ v) f := by
  filter_upwards [(integrable_sobolSplice_prod (u ∩ v)
    (hf.integrable one_le_two)).prod_right_ae] with x hx
  exact sobolCondMean_sobolCondMean u v hx

/-- Double-integral representation of `sobolResidVar μ u f` for `f ∈ L²(Measure.pi μ)`. -/
theorem sobolResidVar_eq_double_integral (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolResidVar μ u f =
      ∫ x, ∫ y, (f (sobolSplice u x y) - sobolCondMean μ u f x) ^ 2
        ∂Measure.pi μ ∂Measure.pi μ := by
  have hF : MemLp (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice u p.1 p.2)) 2
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    hf.comp_measurePreserving (measurePreserving_sobolSplice μ u)
  rw [sobolResidVar_def]
  refine integral_congr_ae (hF.ae_memLp_prod_right.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [variance_eq_integral hx.aemeasurable, sobolCondMean_def]

/-- $L^2$-projection residual representation of `sobolResidVar μ u f`: for `f ∈ L²(Measure.pi μ)`,
the expected residual variance equals `∫ x, (f x - sobolCondMean μ u f x) ^ 2 ∂Measure.pi μ`. -/
theorem sobolResidVar_eq_integral_sub_sq (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolResidVar μ u f = ∫ x, (f x - sobolCondMean μ u f x) ^ 2 ∂Measure.pi μ := by
  let g : (∀ i, E i) → ℝ := fun z ↦ (f z - sobolCondMean μ u f z) ^ 2
  have hg : Integrable g (Measure.pi μ) :=
    (hf.sub (memLp_two_sobolCondMean u hf)).integrable_sq
  have hgsplice (x y : ∀ i, E i) :
      (f (sobolSplice u x y) - sobolCondMean μ u f x) ^ 2 = g (sobolSplice u x y) := by
    simp only [g, sobolCondMean_sobolSplice_left]
  rw [sobolResidVar_eq_double_integral u hf]
  simp_rw [hgsplice]
  rw [← integral_prod _ (integrable_sobolSplice_prod u hg),
    integral_sobolSplice_prod u hg.aestronglyMeasurable]

/-- **Law of Total Variance** for coordinate subsets: the total variance of `f` decomposes as the
sum of `sobolCondVar μ u f` and `sobolResidVar μ u f`. -/
theorem variance_eq_sobolCondVar_add_sobolResidVar (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ) = sobolCondVar μ u f + sobolResidVar μ u f := by
  let ν := Measure.pi μ
  have hmp := measurePreserving_sobolSplice μ u
  have hF : MemLp (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice u p.1 p.2)) 2 (ν.prod ν) :=
    hf.comp_measurePreserving hmp
  have hFsq : Integrable (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice u p.1 p.2) ^ 2)
      (ν.prod ν) :=
    hF.integrable_sq
  have hcm : MemLp (sobolCondMean μ u f) 2 ν := memLp_two_sobolCondMean u hf
  have hvar_ae : (fun x ↦ variance (fun y ↦ f (sobolSplice u x y)) ν) =ᵐ[ν]
      fun x ↦ (∫ y, f (sobolSplice u x y) ^ 2 ∂ν) - sobolCondMean μ u f x ^ 2 := by
    filter_upwards [hF.ae_memLp_prod_right] with x hx
    rw [variance_eq_sub hx]
    rfl
  have hresid : sobolResidVar μ u f =
      (∫ x, f x ^ 2 ∂ν) - ∫ x, sobolCondMean μ u f x ^ 2 ∂ν := by
    rw [sobolResidVar_def, integral_congr_ae hvar_ae,
      integral_sub hFsq.integral_prod_left hcm.integrable_sq,
      ← integral_prod _ hFsq,
      integral_sobolSplice_prod u hf.integrable_sq.aestronglyMeasurable]
  have hcond : sobolCondVar μ u f =
      (∫ x, sobolCondMean μ u f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2 := by
    rw [sobolCondVar_def, variance_eq_sub hcm, integral_sobolCondMean u hf]
    rfl
  rw [variance_eq_sub hf, hcond, hresid]
  change (∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2 = _
  ring

/-- Subset monotonicity of conditional variance: if `u ⊆ v`, then
`sobolCondVar μ u f ≤ sobolCondVar μ v f`. -/
theorem sobolCondVar_mono {u v : Set ι} (huv : u ⊆ v) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolCondVar μ u f ≤ sobolCondVar μ v f := by
  have hv : MemLp (sobolCondMean μ v f) 2 (Measure.pi μ) := memLp_two_sobolCondMean v hf
  have htot := variance_eq_sobolCondVar_add_sobolResidVar u hv
  have hae := sobolCondMean_sobolCondMean_ae u v hf
  rw [Set.inter_eq_left.mpr huv] at hae
  have heq : sobolCondVar μ u (sobolCondMean μ v f) = sobolCondVar μ u f := variance_congr hae
  have hnonneg : 0 ≤ sobolResidVar μ u (sobolCondMean μ v f) := sobolResidVar_nonneg _ _ _
  have hv_def : sobolCondVar μ v f = variance (sobolCondMean μ v f) (Measure.pi μ) :=
    sobolCondVar_def μ v f
  linarith

/-- Subset antitonicity of expected residual variance: if `u ⊆ v`, then
`sobolResidVar μ v f ≤ sobolResidVar μ u f`. -/
theorem sobolResidVar_anti {u v : Set ι} (huv : u ⊆ v) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolResidVar μ v f ≤ sobolResidVar μ u f := by
  linarith [variance_eq_sobolCondVar_add_sobolResidVar u hf,
    variance_eq_sobolCondVar_add_sobolResidVar v hf, sobolCondVar_mono huv hf]

private lemma sobolCondMean_sobolCondMean_compl (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) (x : ∀ i, E i) :
    sobolCondMean μ u (sobolCondMean μ uᶜ f) x = ∫ w, f w ∂Measure.pi μ := by
  have hx : Integrable (fun w ↦ f (sobolSplice (u ∩ uᶜ) x w)) (Measure.pi μ) := by
    simpa [Set.inter_compl_self] using hf.integrable one_le_two
  simpa [Set.inter_compl_self] using sobolCondMean_sobolCondMean u uᶜ hx

private lemma covariance_sobolCondMean_right (u : Set ι) {f g : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : MemLp g 2 (Measure.pi μ)) :
    covariance (sobolCondMean μ u f) g (Measure.pi μ) =
      covariance (sobolCondMean μ u f) (sobolCondMean μ u g) (Measure.pi μ) := by
  have hcmf : MemLp (sobolCondMean μ u f) 2 (Measure.pi μ) := memLp_two_sobolCondMean u hf
  have hcmg : MemLp (sobolCondMean μ u g) 2 (Measure.pi μ) := memLp_two_sobolCondMean u hg
  rw [covariance_eq_sub hcmf hg, covariance_eq_sub hcmf hcmg, integral_sobolCondMean u hg]
  congr 1
  change ∫ x, sobolCondMean μ u f x * g x ∂Measure.pi μ =
    ∫ x, sobolCondMean μ u f x * sobolCondMean μ u g x ∂Measure.pi μ
  rw [← integral_sobolCondMean_mul u hcmf hg]
  simp only [sobolCondMean_idem]

/-- Disjoint-complement variance subadditivity: for every coordinate subset `u : Set ι`,
`sobolCondVar μ u f + sobolCondVar μ uᶜ f ≤ variance f (Measure.pi μ)`. -/
theorem sobolCondVar_add_sobolCondVar_compl_le (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolCondVar μ u f + sobolCondVar μ uᶜ f ≤ variance f (Measure.pi μ) := by
  let ν := Measure.pi μ
  let g₁ := sobolCondMean μ u f
  let g₂ := sobolCondMean μ uᶜ f
  have hg₁ : MemLp g₁ 2 ν := memLp_two_sobolCondMean u hf
  have hg₂ : MemLp g₂ 2 ν := memLp_two_sobolCondMean uᶜ hf
  have hcov₁ : covariance f g₁ ν = sobolCondVar μ u f := by
    rw [covariance_comm, covariance_sobolCondMean_right u hf hf,
      covariance_self hg₁.aemeasurable, sobolCondVar_def]
  have hcov₂ : covariance f g₂ ν = sobolCondVar μ uᶜ f := by
    rw [covariance_comm, covariance_sobolCondMean_right uᶜ hf hf,
      covariance_self hg₂.aemeasurable, sobolCondVar_def]
  have hcov₁₂ : covariance g₁ g₂ ν = 0 := by
    rw [covariance_sobolCondMean_right u hf hg₂]
    have hconst : sobolCondMean μ u g₂ = fun _ ↦ ∫ w, f w ∂ν :=
      funext (sobolCondMean_sobolCondMean_compl u hf)
    rw [hconst, covariance_const_right]
  have hvar_sum : variance (g₁ + g₂) ν = sobolCondVar μ u f + sobolCondVar μ uᶜ f := by
    rw [variance_add hg₁ hg₂, hcov₁₂, sobolCondVar_def, sobolCondVar_def]
    ring
  have hcov_sum : covariance f (g₁ + g₂) ν = sobolCondVar μ u f + sobolCondVar μ uᶜ f := by
    rw [covariance_add_right hf hg₁ hg₂, hcov₁, hcov₂]
  have hnonneg : 0 ≤ variance (f - (g₁ + g₂)) ν := variance_nonneg _ _
  rw [variance_sub hf (hg₁.add hg₂), hcov_sum, hvar_sum] at hnonneg
  linarith

/-- Affine scaling law for `sobolCondVar`: shifting by `b` and scaling by `c` multiplies
`sobolCondVar` by `c ^ 2`. -/
theorem sobolCondVar_const_mul_add (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) (c b : ℝ) :
    sobolCondVar μ u (fun x ↦ c * f x + b) = c ^ 2 * sobolCondVar μ u f := by
  have hslice := (integrable_sobolSplice_prod u (hf.integrable one_le_two)).prod_right_ae
  have hae : sobolCondMean μ u (fun x ↦ c * f x + b) =ᵐ[Measure.pi μ]
      fun x ↦ c * sobolCondMean μ u f x + b := by
    filter_upwards [hslice] with x hx
    simp only [sobolCondMean_def]
    rw [integral_add (hx.const_mul c) (integrable_const b), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [sobolCondVar_def, variance_congr hae,
    variance_add_const ((memLp_two_sobolCondMean u hf).aestronglyMeasurable.const_mul c) b,
    variance_const_mul, ← sobolCondVar_def]

/-- Affine scaling law for `sobolResidVar`: shifting by `b` and scaling by `c` multiplies
`sobolResidVar` by `c ^ 2`. -/
theorem sobolResidVar_const_mul_add (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) (c b : ℝ) :
    sobolResidVar μ u (fun x ↦ c * f x + b) = c ^ 2 * sobolResidVar μ u f := by
  have hF : MemLp (fun p : (∀ i, E i) × (∀ i, E i) ↦ f (sobolSplice u p.1 p.2)) 2
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    hf.comp_measurePreserving (measurePreserving_sobolSplice μ u)
  have hae :
      (fun x ↦ variance (fun y ↦ c * f (sobolSplice u x y) + b) (Measure.pi μ)) =ᵐ[Measure.pi μ]
        fun x ↦ c ^ 2 * variance (fun y ↦ f (sobolSplice u x y)) (Measure.pi μ) := by
    filter_upwards [hF.ae_memLp_prod_right] with x hx
    rw [variance_add_const (hx.aestronglyMeasurable.const_mul c) b, variance_const_mul]
  rw [sobolResidVar_def, integral_congr_ae hae, integral_const_mul, ← sobolResidVar_def]

end Probability

end CondMoments

/-! ### Closed, First-Order, and Total Sobol' Sensitivity Indices -/

section Indices

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

/-- Closed Sobol' sensitivity index $S_u^{\mathrm{cl}} = V_u / \mathrm{Var}(f)$ of a subset
`u : Set ι` of coordinates. -/
noncomputable def closedSobolIndex (μ : ∀ i, Measure (E i)) (u : Set ι)
    (f : (∀ i, E i) → ℝ) : ℝ :=
  sobolCondVar μ u f / variance f (Measure.pi μ)

/-- Explicit unfolding of `closedSobolIndex`. -/
theorem closedSobolIndex_def (μ : ∀ i, Measure (E i)) (u : Set ι) (f : (∀ i, E i) → ℝ) :
    closedSobolIndex μ u f = sobolCondVar μ u f / variance f (Measure.pi μ) := by
  rfl

/-- First-order (main-effect) Sobol' sensitivity index $S_i = S_{\{i\}}^{\mathrm{cl}}$ of
coordinate `i : ι`. -/
noncomputable def firstOrderSobolIndex (μ : ∀ i, Measure (E i)) (i : ι)
    (f : (∀ j, E j) → ℝ) : ℝ :=
  closedSobolIndex μ {i} f

/-- Explicit unfolding of `firstOrderSobolIndex`. -/
theorem firstOrderSobolIndex_def (μ : ∀ i, Measure (E i)) (i : ι) (f : (∀ j, E j) → ℝ) :
    firstOrderSobolIndex μ i f = closedSobolIndex μ {i} f := by
  rfl

/-- Total-effect Sobol' sensitivity index
$S_i^{\mathrm{tot}} = \mathbb{E}[\mathrm{Var}(f(X) \mid X_{\{i\}^c})] / \mathrm{Var}(f)$ of
coordinate `i : ι`. -/
noncomputable def totalSobolIndex (μ : ∀ i, Measure (E i)) (i : ι)
    (f : (∀ j, E j) → ℝ) : ℝ :=
  sobolResidVar μ ({i}ᶜ) f / variance f (Measure.pi μ)

/-- Explicit unfolding of `totalSobolIndex`. -/
theorem totalSobolIndex_def (μ : ∀ i, Measure (E i)) (i : ι) (f : (∀ j, E j) → ℝ) :
    totalSobolIndex μ i f = sobolResidVar μ ({i}ᶜ) f / variance f (Measure.pi μ) := by
  rfl

/-- Nonnegativity of the closed Sobol' index `closedSobolIndex`. -/
theorem closedSobolIndex_nonneg (μ : ∀ i, Measure (E i)) (u : Set ι) (f : (∀ i, E i) → ℝ) :
    0 ≤ closedSobolIndex μ u f :=
  div_nonneg (sobolCondVar_nonneg μ u f) (variance_nonneg _ _)

/-- Nonnegativity of the first-order Sobol' index `firstOrderSobolIndex`. -/
theorem firstOrderSobolIndex_nonneg (μ : ∀ i, Measure (E i)) (i : ι) (f : (∀ j, E j) → ℝ) :
    0 ≤ firstOrderSobolIndex μ i f :=
  closedSobolIndex_nonneg μ {i} f

/-- Nonnegativity of the total-effect Sobol' index `totalSobolIndex`. -/
theorem totalSobolIndex_nonneg (μ : ∀ i, Measure (E i)) (i : ι) (f : (∀ j, E j) → ℝ) :
    0 ≤ totalSobolIndex μ i f :=
  div_nonneg (sobolResidVar_nonneg μ ({i}ᶜ) f) (variance_nonneg _ _)

section Probability

variable {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Every closed Sobol' sensitivity index of a square-integrable observable is at most `1`. -/
theorem closedSobolIndex_le_one (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    closedSobolIndex μ u f ≤ 1 := by
  rw [closedSobolIndex_def]
  have hle : sobolCondVar μ u f ≤ variance f (Measure.pi μ) := by
    rw [variance_eq_sobolCondVar_add_sobolResidVar u hf]
    linarith [sobolResidVar_nonneg μ u f]
  exact div_le_one_of_le₀ hle (variance_nonneg _ _)

/-- Every first-order Sobol' sensitivity index of a square-integrable observable is at most `1`. -/
theorem firstOrderSobolIndex_le_one (i : ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    firstOrderSobolIndex μ i f ≤ 1 :=
  closedSobolIndex_le_one {i} hf

/-- Every total-effect Sobol' sensitivity index of a square-integrable observable is at most `1`. -/
theorem totalSobolIndex_le_one (i : ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    totalSobolIndex μ i f ≤ 1 := by
  rw [totalSobolIndex_def]
  have hle : sobolResidVar μ ({i}ᶜ) f ≤ variance f (Measure.pi μ) := by
    rw [variance_eq_sobolCondVar_add_sobolResidVar ({i}ᶜ) hf]
    linarith [sobolCondVar_nonneg μ ({i}ᶜ) f]
  exact div_le_one_of_le₀ hle (variance_nonneg _ _)

/-- For a square-integrable observable with strictly positive variance, the total Sobol' index of
coordinate `i` equals `1 - closedSobolIndex μ {i}ᶜ f`. -/
theorem totalSobolIndex_eq_one_sub (i : ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) (hvar : 0 < variance f (Measure.pi μ)) :
    totalSobolIndex μ i f = 1 - closedSobolIndex μ ({i}ᶜ) f := by
  have htot := variance_eq_sobolCondVar_add_sobolResidVar ({i}ᶜ) hf
  have hres : sobolResidVar μ ({i}ᶜ) f = variance f (Measure.pi μ) - sobolCondVar μ ({i}ᶜ) f := by
    linarith
  rw [totalSobolIndex_def, closedSobolIndex_def, hres, sub_div, div_self hvar.ne']

/-- Subset monotonicity of closed Sobol' sensitivity indices: if `u ⊆ v`, then
`closedSobolIndex μ u f ≤ closedSobolIndex μ v f`. -/
theorem closedSobolIndex_mono {u v : Set ι} (huv : u ⊆ v) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    closedSobolIndex μ u f ≤ closedSobolIndex μ v f :=
  div_le_div_of_nonneg_right (sobolCondVar_mono huv hf) (variance_nonneg _ _)

/-- The first-order Sobol' index of any coordinate `i` never exceeds its total-effect Sobol'
index. -/
theorem firstOrderSobolIndex_le_totalSobolIndex (i : ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    firstOrderSobolIndex μ i f ≤ totalSobolIndex μ i f := by
  rw [firstOrderSobolIndex_def, closedSobolIndex_def, totalSobolIndex_def]
  have htot := variance_eq_sobolCondVar_add_sobolResidVar ({i}ᶜ) hf
  have hsub := sobolCondVar_add_sobolCondVar_compl_le ({i} : Set ι) hf
  exact div_le_div_of_nonneg_right (by linarith) (variance_nonneg _ _)

/-- Non-degenerate affine invariance of `closedSobolIndex`: for `c ≠ 0` and `b : ℝ`, replacing `f`
by `x ↦ c * f x + b` leaves `closedSobolIndex μ u` unchanged. -/
theorem closedSobolIndex_const_mul_add (u : Set ι) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    closedSobolIndex μ u (fun x ↦ c * f x + b) = closedSobolIndex μ u f := by
  rw [closedSobolIndex_def, sobolCondVar_const_mul_add u hf c b,
    variance_add_const (hf.aestronglyMeasurable.const_mul c) b, variance_const_mul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), ← closedSobolIndex_def]

/-- Non-degenerate affine invariance of `firstOrderSobolIndex`. -/
theorem firstOrderSobolIndex_const_mul_add (i : ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    firstOrderSobolIndex μ i (fun x ↦ c * f x + b) = firstOrderSobolIndex μ i f :=
  closedSobolIndex_const_mul_add {i} hf hc b

/-- Non-degenerate affine invariance of `totalSobolIndex`. -/
theorem totalSobolIndex_const_mul_add (i : ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    totalSobolIndex μ i (fun x ↦ c * f x + b) = totalSobolIndex μ i f := by
  rw [totalSobolIndex_def, sobolResidVar_const_mul_add ({i}ᶜ) hf c b,
    variance_add_const (hf.aestronglyMeasurable.const_mul c) b, variance_const_mul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), ← totalSobolIndex_def]

/-! ### Additive Model Exactness -/

private lemma memLp_of_additive {c₀ : ℝ} {g : ∀ i, E i → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (μ i)) {f : (∀ i, E i) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ i : ι, g i (x i)) :
    MemLp f 2 (Measure.pi μ) := by
  have hsum : MemLp (∑ i : ι, fun x : ∀ j, E j ↦ g i (x i)) 2 (Measure.pi μ) :=
    memLp_finsetSum' Finset.univ fun i _ ↦
      (hg i).comp_measurePreserving (measurePreserving_eval μ i)
  have hfeq : f = fun x ↦ c₀ + (∑ i : ι, fun y : ∀ j, E j ↦ g i (y i)) x := by
    ext x
    simp [hf x]
  rw [hfeq]
  exact (memLp_const c₀).add hsum

private lemma sobolCondMean_of_additive (u : Set ι) {c₀ : ℝ} {g : ∀ i, E i → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (μ i)) {f : (∀ i, E i) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ i : ι, g i (x i)) (x : ∀ i, E i) :
    sobolCondMean μ u f x =
      c₀ + ∑ j : ι,
        @ite _ (j ∈ u) (Classical.propDecidable _) (g j (x j)) (∫ t, g j t ∂μ j) := by
  rw [sobolCondMean_def]
  have hterm_int (j : ι) :
      Integrable (fun y : ∀ k, E k ↦ g j (sobolSplice u x y j)) (Measure.pi μ) := by
    by_cases hj : j ∈ u
    · simp only [sobolSplice_of_mem x _ hj]
      exact integrable_const _
    · simp only [sobolSplice_of_notMem x _ hj]
      exact integrable_comp_eval ((hg j).integrable one_le_two)
  have hfg : (fun y : ∀ k, E k ↦ f (sobolSplice u x y)) =
      fun y ↦ c₀ + ∑ j : ι, g j (sobolSplice u x y j) :=
    funext fun y ↦ hf _
  rw [hfg, integral_add (integrable_const c₀) (integrable_finsetSum _ fun j _ ↦ hterm_int j),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun j _ ↦ hterm_int j]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ u
  · simp [hj]
  · simp only [sobolSplice_of_notMem x _ hj, hj, ↓reduceIte]
    exact integral_comp_eval (hg j).aestronglyMeasurable

/-- For an additive model `f x = c₀ + ∑ i, g i (x i)` with square-integrable univariate components,
the total variance of `f` under `Measure.pi μ` equals `∑ i, variance (g i) (μ i)`. -/
theorem variance_of_additive {c₀ : ℝ} {g : ∀ i, E i → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (μ i)) {f : (∀ i, E i) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ i : ι, g i (x i)) :
    variance f (Measure.pi μ) = ∑ i : ι, variance (g i) (μ i) := by
  have hsum : MemLp (∑ i : ι, fun x : ∀ j, E j ↦ g i (x i)) 2 (Measure.pi μ) :=
    memLp_finsetSum' Finset.univ fun i _ ↦
      (hg i).comp_measurePreserving (measurePreserving_eval μ i)
  have hfeq : f = fun x ↦ c₀ + (∑ i : ι, fun y : ∀ j, E j ↦ g i (y i)) x := by
    ext x
    simp [hf x]
  rw [hfeq, variance_const_add hsum.aestronglyMeasurable c₀]
  exact variance_sum_pi hg

/-- For an additive model `f x = c₀ + ∑ i, g i (x i)` with square-integrable univariate
components, the subset conditional variance `sobolCondVar μ u f` equals the sum of univariate
variances over `j ∈ u`. -/
theorem sobolCondVar_of_additive (u : Set ι) {c₀ : ℝ} {g : ∀ i, E i → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (μ i)) {f : (∀ i, E i) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ i : ι, g i (x i)) :
    sobolCondVar μ u f =
      ∑ j : ι, @ite _ (j ∈ u) (Classical.propDecidable _) (variance (g j) (μ j)) 0 := by
  let h : ∀ j, E j → ℝ := fun j ↦
    @ite _ (j ∈ u) (Classical.propDecidable _) (g j) (fun _ ↦ ∫ t, g j t ∂μ j)
  have hh : ∀ j, MemLp (h j) 2 (μ j) := fun j ↦ by
    by_cases hj : j ∈ u
    · simpa only [h, hj, ↓reduceIte] using hg j
    · simpa only [h, hj, ↓reduceIte] using memLp_const (∫ t, g j t ∂μ j)
  have hcm : ∀ x, sobolCondMean μ u f x = c₀ + ∑ j : ι, h j (x j) := by
    intro x
    rw [sobolCondMean_of_additive u hg hf x]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ u <;> simp [h, hj]
  rw [sobolCondVar_def, variance_of_additive hh hcm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ u
  · simp [h, hj]
  · simp only [h, hj, ↓reduceIte, ← covariance_self measurable_const.aemeasurable,
      covariance_const_left]

/-- For an additive model `f x = c₀ + ∑ i, g i (x i)` with square-integrable univariate
components, the expected residual variance `sobolResidVar μ u f` equals the sum of univariate
variances over `j ∉ u`. -/
theorem sobolResidVar_of_additive (u : Set ι) {c₀ : ℝ} {g : ∀ i, E i → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (μ i)) {f : (∀ i, E i) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ i : ι, g i (x i)) :
    sobolResidVar μ u f =
      ∑ j : ι, @ite _ (j ∉ u) (Classical.propDecidable _) (variance (g j) (μ j)) 0 := by
  have htot := variance_eq_sobolCondVar_add_sobolResidVar u (memLp_of_additive hg hf)
  rw [variance_of_additive hg hf, sobolCondVar_of_additive u hg hf] at htot
  have hsplit : ∑ j : ι, variance (g j) (μ j) =
      (∑ j : ι, @ite _ (j ∈ u) (Classical.propDecidable _) (variance (g j) (μ j)) 0) +
        ∑ j : ι, @ite _ (j ∉ u) (Classical.propDecidable _) (variance (g j) (μ j)) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ u <;> simp [hj]
  linarith

/-- For an additive model `f x = c₀ + ∑ j, g j (x j)`, the first-order Sobol' index of coordinate
`i` equals `variance (g i) (μ i) / variance f (Measure.pi μ)`. -/
theorem firstOrderSobolIndex_of_additive {c₀ : ℝ} {g : ∀ j, E j → ℝ}
    (hg : ∀ j, MemLp (g j) 2 (μ j)) {f : (∀ j, E j) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ j : ι, g j (x j)) (i : ι) :
    firstOrderSobolIndex μ i f = variance (g i) (μ i) / variance f (Measure.pi μ) := by
  classical
  rw [firstOrderSobolIndex_def, closedSobolIndex_def, sobolCondVar_of_additive {i} hg hf]
  congr 1
  have hsum : (∑ j : ι, @ite _ (j ∈ ({i} : Set ι)) (Classical.propDecidable _)
      (variance (g j) (μ j)) 0) = ∑ j : ι, if j = i then variance (g j) (μ j) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i <;> simp [hji]
  rw [hsum, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- For an additive model `f x = c₀ + ∑ j, g j (x j)`, all higher-order interactions vanish, so
`totalSobolIndex μ i f = firstOrderSobolIndex μ i f` for every coordinate `i`. -/
theorem totalSobolIndex_eq_firstOrderSobolIndex_of_additive {c₀ : ℝ} {g : ∀ j, E j → ℝ}
    (hg : ∀ j, MemLp (g j) 2 (μ j)) {f : (∀ j, E j) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ j : ι, g j (x j)) (i : ι) :
    totalSobolIndex μ i f = firstOrderSobolIndex μ i f := by
  classical
  rw [totalSobolIndex_def, sobolResidVar_of_additive ({i}ᶜ) hg hf,
    firstOrderSobolIndex_of_additive hg hf i]
  congr 1
  have hsum : (∑ j : ι, @ite _ (j ∉ ({i} : Set ι)ᶜ) (Classical.propDecidable _)
      (variance (g j) (μ j)) 0) = ∑ j : ι, if j = i then variance (g j) (μ j) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i <;> simp [hji]
  rw [hsum, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- For an additive model `f x = c₀ + ∑ i, g i (x i)` with strictly positive total variance, the
first-order Sobol' sensitivity indices sum to `1`. -/
theorem sum_firstOrderSobolIndex_of_additive {c₀ : ℝ} {g : ∀ i, E i → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (μ i)) {f : (∀ i, E i) → ℝ}
    (hf : ∀ x, f x = c₀ + ∑ i : ι, g i (x i)) (hvar : 0 < variance f (Measure.pi μ)) :
    ∑ i : ι, firstOrderSobolIndex μ i f = 1 := by
  simp_rw [firstOrderSobolIndex_of_additive hg hf, ← Finset.sum_div,
    ← variance_of_additive hg hf, div_self hvar.ne']

/-! ### $L^2$ Continuity of Sobol' Sensitivity Indices -/

/-- Continuity of `sobolCondVar μ u` under $L^2$ convergence. -/
theorem tendsto_sobolCondVar_of_tendsto_eLpNorm {κ : Type*} (u : Set ι)
    {f : (∀ i, E i) → ℝ} {g : κ → (∀ i, E i) → ℝ} {l : Filter κ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : ∀ k, MemLp (g k) 2 (Measure.pi μ))
    (ht : Tendsto (fun k ↦ eLpNorm (g k - f) 2 (Measure.pi μ)) l (𝓝 0)) :
    Tendsto (fun k ↦ sobolCondVar μ u (g k)) l (𝓝 (sobolCondVar μ u f)) := by
  have ht_cm : Tendsto
      (fun k ↦ eLpNorm (sobolCondMean μ u (g k) - sobolCondMean μ u f) 2 (Measure.pi μ))
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ zero_le) (fun k ↦ eLpNorm_sobolCondMean_sub_le u (hg k) hf)
  exact tendsto_variance_of_tendsto_eLpNorm_sub (memLp_two_sobolCondMean u hf)
    (fun k ↦ memLp_two_sobolCondMean u (hg k)) ht_cm

/-- Continuity of `sobolResidVar μ u` under $L^2$ convergence. -/
theorem tendsto_sobolResidVar_of_tendsto_eLpNorm {κ : Type*} (u : Set ι)
    {f : (∀ i, E i) → ℝ} {g : κ → (∀ i, E i) → ℝ} {l : Filter κ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : ∀ k, MemLp (g k) 2 (Measure.pi μ))
    (ht : Tendsto (fun k ↦ eLpNorm (g k - f) 2 (Measure.pi μ)) l (𝓝 0)) :
    Tendsto (fun k ↦ sobolResidVar μ u (g k)) l (𝓝 (sobolResidVar μ u f)) := by
  have htot := tendsto_variance_of_tendsto_eLpNorm_sub hf hg ht
  have hcond := tendsto_sobolCondVar_of_tendsto_eLpNorm u hf hg ht
  have heq (k : κ) : sobolResidVar μ u (g k) =
      variance (g k) (Measure.pi μ) - sobolCondVar μ u (g k) := by
    linarith [variance_eq_sobolCondVar_add_sobolResidVar u (hg k)]
  have heqf : sobolResidVar μ u f =
      variance f (Measure.pi μ) - sobolCondVar μ u f := by
    linarith [variance_eq_sobolCondVar_add_sobolResidVar u hf]
  simp_rw [heq, heqf]
  exact htot.sub hcond

/-- Continuity of `closedSobolIndex μ u` under $L^2$ convergence when the limit observable `f` has
strictly positive variance. -/
theorem tendsto_closedSobolIndex_of_tendsto_eLpNorm {κ : Type*} (u : Set ι)
    {f : (∀ i, E i) → ℝ} {g : κ → (∀ i, E i) → ℝ} {l : Filter κ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : ∀ k, MemLp (g k) 2 (Measure.pi μ))
    (hvar : 0 < variance f (Measure.pi μ))
    (ht : Tendsto (fun k ↦ eLpNorm (g k - f) 2 (Measure.pi μ)) l (𝓝 0)) :
    Tendsto (fun k ↦ closedSobolIndex μ u (g k)) l (𝓝 (closedSobolIndex μ u f)) :=
  (tendsto_sobolCondVar_of_tendsto_eLpNorm u hf hg ht).div
    (tendsto_variance_of_tendsto_eLpNorm_sub hf hg ht) hvar.ne'

/-- Continuity of `firstOrderSobolIndex μ i` under $L^2$ convergence when `0 < variance f`. -/
theorem tendsto_firstOrderSobolIndex_of_tendsto_eLpNorm {κ : Type*} (i : ι)
    {f : (∀ j, E j) → ℝ} {g : κ → (∀ j, E j) → ℝ} {l : Filter κ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : ∀ k, MemLp (g k) 2 (Measure.pi μ))
    (hvar : 0 < variance f (Measure.pi μ))
    (ht : Tendsto (fun k ↦ eLpNorm (g k - f) 2 (Measure.pi μ)) l (𝓝 0)) :
    Tendsto (fun k ↦ firstOrderSobolIndex μ i (g k)) l (𝓝 (firstOrderSobolIndex μ i f)) :=
  tendsto_closedSobolIndex_of_tendsto_eLpNorm {i} hf hg hvar ht

/-- Continuity of `totalSobolIndex μ i` under $L^2$ convergence when `0 < variance f`. -/
theorem tendsto_totalSobolIndex_of_tendsto_eLpNorm {κ : Type*} (i : ι)
    {f : (∀ j, E j) → ℝ} {g : κ → (∀ j, E j) → ℝ} {l : Filter κ}
    (hf : MemLp f 2 (Measure.pi μ)) (hg : ∀ k, MemLp (g k) 2 (Measure.pi μ))
    (hvar : 0 < variance f (Measure.pi μ))
    (ht : Tendsto (fun k ↦ eLpNorm (g k - f) 2 (Measure.pi μ)) l (𝓝 0)) :
    Tendsto (fun k ↦ totalSobolIndex μ i (g k)) l (𝓝 (totalSobolIndex μ i f)) :=
  (tendsto_sobolResidVar_of_tendsto_eLpNorm ({i}ᶜ) hf hg ht).div
    (tendsto_variance_of_tendsto_eLpNorm_sub hf hg ht) hvar.ne'

end Probability

end Indices

/-! ### Pick-and-Freeze (Saltelli and Jansen) Identities -/

section PickAndFreeze

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Under `(Measure.pi μ).prod (Measure.pi μ)`, composing `f ∈ L²(Measure.pi μ)` with
`sobolSplice u` produces a square-integrable function on the product space. -/
theorem memLp_two_sobolSplice (u : Set ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    MemLp (fun p : (∀ j, E j) × (∀ j, E j) ↦ f (sobolSplice u p.1 p.2)) 2
      ((Measure.pi μ).prod (Measure.pi μ)) :=
  hf.comp_measurePreserving (measurePreserving_sobolSplice μ u)

/-- On `(Measure.pi μ).prod (Measure.pi μ)`, both `f p.1` and `f (sobolSplice u p.1 p.2)` have
expectation equal to `∫ x, f x ∂Measure.pi μ`. -/
theorem integral_fst_eq_integral_sobolSplice_prod (u : Set ι) {f : (∀ j, E j) → ℝ}
    (hf : AEStronglyMeasurable f (Measure.pi μ)) :
    ∫ p : (∀ j, E j) × (∀ j, E j), f p.1 ∂((Measure.pi μ).prod (Measure.pi μ)) =
      ∫ p, f (sobolSplice u p.1 p.2) ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  rw [integral_fun_fst, probReal_univ, one_smul, integral_sobolSplice_prod u hf]

/-- **Saltelli Pick-and-Freeze Integral Formula**: for `f ∈ L²(Measure.pi μ)`, the subset
conditional variance `sobolCondVar μ u f` equals the iterated product integral of
`f x * f (sobolSplice u x y)` minus the squared expectation `(∫ x, f x ∂Measure.pi μ) ^ 2`. -/
theorem sobolCondVar_eq_integral_mul_sobolSplice_sub_sq (u : Set ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolCondVar μ u f =
      (∫ x, ∫ y, f x * f (sobolSplice u x y) ∂Measure.pi μ ∂Measure.pi μ) -
        (∫ x, f x ∂Measure.pi μ) ^ 2 := by
  have hcm : MemLp (sobolCondMean μ u f) 2 (Measure.pi μ) := memLp_two_sobolCondMean u hf
  rw [sobolCondVar_def, variance_eq_sub hcm, integral_sobolCondMean u hf]
  congr 1
  calc
    ∫ x, (sobolCondMean μ u f ^ 2) x ∂Measure.pi μ
        = ∫ x, sobolCondMean μ u f x * sobolCondMean μ u f x ∂Measure.pi μ := by
          refine integral_congr_ae (.of_forall fun x ↦ sq _)
    _ = ∫ x, f x * sobolCondMean μ u (sobolCondMean μ u f) x ∂Measure.pi μ :=
          integral_sobolCondMean_mul u hf hcm
    _ = ∫ x, ∫ y, f x * f (sobolSplice u x y) ∂Measure.pi μ ∂Measure.pi μ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [sobolCondMean_idem, sobolCondMean_def, ← integral_const_mul]

/-- Product-measure form of Saltelli's pick-and-freeze integral identity for
`sobolCondVar μ u f`. -/
theorem sobolCondVar_eq_integral_prod_mul_sobolSplice_sub_sq (u : Set ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    sobolCondVar μ u f =
      (∫ p, f p.1 * f (sobolSplice u p.1 p.2) ∂((Measure.pi μ).prod (Measure.pi μ))) -
        (∫ x, f x ∂Measure.pi μ) ^ 2 := by
  have hint : Integrable
      (fun p : (∀ j, E j) × (∀ j, E j) ↦ f p.1 * f (sobolSplice u p.1 p.2))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    (hf.comp_fst (Measure.pi μ)).integrable_mul (memLp_two_sobolSplice u hf)
  rw [sobolCondVar_eq_integral_mul_sobolSplice_sub_sq u hf, ← integral_prod _ hint]

/-- **Saltelli Pick-and-Freeze Identity**: for `f ∈ L²(Measure.pi μ)`, the covariance on
`(Measure.pi μ).prod (Measure.pi μ)` between `f(x)` and `f(sobolSplice u x y)` equals the subset
conditional variance `sobolCondVar μ u f`. -/
theorem covariance_sobolSplice (u : Set ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    covariance (fun p : (∀ j, E j) × (∀ j, E j) ↦ f p.1)
      (fun p ↦ f (sobolSplice u p.1 p.2)) ((Measure.pi μ).prod (Measure.pi μ)) =
      sobolCondVar μ u f := by
  have hX : MemLp (fun p : (∀ j, E j) × (∀ j, E j) ↦ f p.1) 2
      ((Measure.pi μ).prod (Measure.pi μ)) := hf.comp_fst (Measure.pi μ)
  have hY : MemLp (fun p : (∀ j, E j) × (∀ j, E j) ↦ f (sobolSplice u p.1 p.2)) 2
      ((Measure.pi μ).prod (Measure.pi μ)) := memLp_two_sobolSplice u hf
  rw [covariance_eq_sub hX hY, sobolCondVar_eq_integral_prod_mul_sobolSplice_sub_sq u hf,
    integral_fst_eq_integral_sobolSplice_prod u hf.aestronglyMeasurable,
    integral_sobolSplice_prod u hf.aestronglyMeasurable, sq]
  rfl

/-- **Jansen Identity**: half the mean squared difference between `f(x)` and `f(sobolSplice u x y)`
under two independent draws `(x, y)` equals the expected residual variance `sobolResidVar μ u f`. -/
theorem integral_sq_sub_sobolSplice_div_two (u : Set ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    (1 / 2 : ℝ) * ∫ p, (f p.1 - f (sobolSplice u p.1 p.2)) ^ 2
        ∂((Measure.pi μ).prod (Measure.pi μ)) =
      sobolResidVar μ u f := by
  let ν := Measure.pi μ
  let X : (∀ j, E j) × (∀ j, E j) → ℝ := fun p ↦ f p.1
  let Y : (∀ j, E j) × (∀ j, E j) → ℝ := fun p ↦ f (sobolSplice u p.1 p.2)
  have hX : MemLp X 2 (ν.prod ν) := hf.comp_fst ν
  have hY : MemLp Y 2 (ν.prod ν) := memLp_two_sobolSplice u hf
  have hdiff_mean : ∫ p, (X p - Y p) ∂(ν.prod ν) = 0 := by
    rw [integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two),
      sub_eq_zero]
    exact integral_fst_eq_integral_sobolSplice_prod u hf.aestronglyMeasurable
  have hsq : ∫ p, (X p - Y p) ^ 2 ∂(ν.prod ν) = variance (X - Y) (ν.prod ν) :=
    (variance_of_integral_eq_zero (hX.sub hY).aemeasurable hdiff_mean).symm
  have hvarX : variance X (ν.prod ν) = variance f ν :=
    measurePreserving_fst.variance_fun_comp hf.aemeasurable
  have hvarY : variance Y (ν.prod ν) = variance f ν :=
    (measurePreserving_sobolSplice μ u).variance_fun_comp hf.aemeasurable
  have hcovXY : covariance X Y (ν.prod ν) = sobolCondVar μ u f :=
    covariance_sobolSplice u hf
  have htot := variance_eq_sobolCondVar_add_sobolResidVar u hf
  change (1 / 2 : ℝ) * ∫ p, (X p - Y p) ^ 2 ∂(ν.prod ν) = sobolResidVar μ u f
  rw [hsq, variance_sub hX hY, hvarX, hvarY, hcovXY]
  linarith

/-- **Jansen Total-Effect Formula**: the total Sobol' sensitivity index of coordinate `i` equals
half the normalized mean squared difference when coordinate `i` is resampled independently while
all remaining coordinates `{i}ᶜ` are frozen. -/
theorem totalSobolIndex_eq_jansen (i : ι) {f : (∀ j, E j) → ℝ}
    (hf : MemLp f 2 (Measure.pi μ)) :
    totalSobolIndex μ i f =
      ((1 / 2 : ℝ) * ∫ p, (f p.1 - f (sobolSplice ({i}ᶜ) p.1 p.2)) ^ 2
        ∂((Measure.pi μ).prod (Measure.pi μ))) / variance f (Measure.pi μ) := by
  rw [totalSobolIndex_def, integral_sq_sub_sobolSplice_div_two ({i}ᶜ) hf]

end PickAndFreeze

/-! ### Concrete Bivariate Uniform Witnesses and Strict Interaction Separation -/

section UniformWitnesses

open TauCeti.Probability

private lemma memLp_two_id_uniformMeasure_zero_one :
    MemLp (id : ℝ → ℝ) 2 (uniformMeasure 0 1) :=
  memLp_of_bounded
    (ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx)
    measurable_id.aestronglyMeasurable 2

private lemma integral_sq_uniformMeasure_zero_one :
    ∫ x, x ^ 2 ∂uniformMeasure 0 1 = 1 / 3 := by
  have hv := variance_id_uniformMeasure (a := 0) (b := 1) zero_lt_one
  have hm := integral_id_uniformMeasure (a := 0) (b := 1) zero_lt_one
  rw [variance_eq_sub memLp_two_id_uniformMeasure_zero_one] at hv
  change (∫ x, x ^ 2 ∂uniformMeasure 0 1) - (∫ x, x ∂uniformMeasure 0 1) ^ 2 =
    (1 - 0) ^ 2 / 12 at hv
  rw [hm] at hv
  linarith

private lemma add_eq_sum_fin_two (x : Fin 2 → ℝ) :
    x 0 + x 1 = 0 + ∑ i : Fin 2, (id : ℝ → ℝ) (x i) := by
  simp [Fin.sum_univ_two]

/-- For the bivariate additive model `f(x₀, x₁) = x₀ + x₁` on independent `Uniform(0, 1)` inputs,
the total variance is `1 / 6`. -/
theorem variance_uniformMeasure_add :
    variance (fun x : Fin 2 → ℝ ↦ x 0 + x 1)
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) = 1 / 6 := by
  have hg : ∀ _ : Fin 2, MemLp (id : ℝ → ℝ) 2 (uniformMeasure 0 1) :=
    fun _ ↦ memLp_two_id_uniformMeasure_zero_one
  rw [variance_of_additive hg add_eq_sum_fin_two, Fin.sum_univ_two,
    variance_id_uniformMeasure zero_lt_one]
  norm_num

/-- For the bivariate additive model `f(x₀, x₁) = x₀ + x₁` on independent `Uniform(0, 1)` inputs,
the first-order Sobol' index of coordinate `0` is `1 / 2`. -/
theorem firstOrderSobolIndex_uniformMeasure_add_zero :
    firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0 (fun x ↦ x 0 + x 1) = 1 / 2 := by
  have hg : ∀ _ : Fin 2, MemLp (id : ℝ → ℝ) 2 (uniformMeasure 0 1) :=
    fun _ ↦ memLp_two_id_uniformMeasure_zero_one
  rw [firstOrderSobolIndex_of_additive hg add_eq_sum_fin_two 0,
    variance_uniformMeasure_add, variance_id_uniformMeasure zero_lt_one]
  norm_num

/-- For the bivariate additive model `f(x₀, x₁) = x₀ + x₁` on independent `Uniform(0, 1)` inputs,
the first-order Sobol' index of coordinate `1` is `1 / 2`. -/
theorem firstOrderSobolIndex_uniformMeasure_add_one :
    firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 1 (fun x ↦ x 0 + x 1) = 1 / 2 := by
  have hg : ∀ _ : Fin 2, MemLp (id : ℝ → ℝ) 2 (uniformMeasure 0 1) :=
    fun _ ↦ memLp_two_id_uniformMeasure_zero_one
  rw [firstOrderSobolIndex_of_additive hg add_eq_sum_fin_two 1,
    variance_uniformMeasure_add, variance_id_uniformMeasure zero_lt_one]
  norm_num

/-- For the bivariate additive model `f(x₀, x₁) = x₀ + x₁` on independent `Uniform(0, 1)` inputs,
the total-effect Sobol' index of coordinate `0` is `1 / 2`. -/
theorem totalSobolIndex_uniformMeasure_add_zero :
    totalSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0 (fun x ↦ x 0 + x 1) = 1 / 2 := by
  have hg : ∀ _ : Fin 2, MemLp (id : ℝ → ℝ) 2 (uniformMeasure 0 1) :=
    fun _ ↦ memLp_two_id_uniformMeasure_zero_one
  rw [totalSobolIndex_eq_firstOrderSobolIndex_of_additive hg add_eq_sum_fin_two 0,
    firstOrderSobolIndex_uniformMeasure_add_zero]

/-- For the bivariate additive model `f(x₀, x₁) = x₀ + x₁` on independent `Uniform(0, 1)` inputs,
the total-effect Sobol' index of coordinate `1` is `1 / 2`. -/
theorem totalSobolIndex_uniformMeasure_add_one :
    totalSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 1 (fun x ↦ x 0 + x 1) = 1 / 2 := by
  have hg : ∀ _ : Fin 2, MemLp (id : ℝ → ℝ) 2 (uniformMeasure 0 1) :=
    fun _ ↦ memLp_two_id_uniformMeasure_zero_one
  rw [totalSobolIndex_eq_firstOrderSobolIndex_of_additive hg add_eq_sum_fin_two 1,
    firstOrderSobolIndex_uniformMeasure_add_one]

/-- For the bivariate additive model `f(x₀, x₁) = x₀ + x₁` on independent `Uniform(0, 1)` inputs,
the first-order Sobol' indices sum to `1`. -/
theorem sum_firstOrderSobolIndex_uniformMeasure_add :
    (∑ i : Fin 2,
      firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) i (fun x ↦ x 0 + x 1)) = 1 := by
  have hg : ∀ _ : Fin 2, MemLp (id : ℝ → ℝ) 2 (uniformMeasure 0 1) :=
    fun _ ↦ memLp_two_id_uniformMeasure_zero_one
  refine sum_firstOrderSobolIndex_of_additive hg add_eq_sum_fin_two ?_
  rw [variance_uniformMeasure_add]
  norm_num

private lemma memLp_two_uniformMeasure_mul :
    MemLp (fun x : Fin 2 → ℝ ↦ x 0 * x 1) 2
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ uniformMeasure 0 1
  have hae (i : Fin 2) : ∀ᵐ x ∂Measure.pi μ, x i ∈ Set.Icc (0 : ℝ) 1 := by
    have h01 : ∀ᵐ t ∂uniformMeasure 0 1, t ∈ Set.Icc (0 : ℝ) 1 :=
      ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx
    exact (measurePreserving_eval μ i).quasiMeasurePreserving.ae h01
  refine memLp_of_bounded (a := 0) (b := 1) ?_
    (((measurable_pi_apply 0).mul (measurable_pi_apply 1)).aestronglyMeasurable) 2
  filter_upwards [hae 0, hae 1] with x hx0 hx1
  exact ⟨mul_nonneg hx0.1 hx1.1, by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]⟩

/-- For the bivariate multiplicative model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the total variance is `7 / 144`. -/
theorem variance_uniformMeasure_mul :
    variance (fun x : Fin 2 → ℝ ↦ x 0 * x 1)
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) = 7 / 144 := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ uniformMeasure 0 1
  rw [variance_eq_sub memLp_two_uniformMeasure_mul]
  have hm1 : ∫ x : Fin 2 → ℝ, x 0 * x 1 ∂Measure.pi μ = 1 / 4 := by
    have hprod : (fun x : Fin 2 → ℝ ↦ x 0 * x 1) = fun x ↦ ∏ i : Fin 2, x i := by
      ext x
      rw [Fin.prod_univ_two]
    rw [hprod, integral_fintype_prod_eq_prod (fun _ t ↦ t), Fin.prod_univ_two,
      integral_id_uniformMeasure zero_lt_one]
    norm_num
  have hm2 : ∫ x : Fin 2 → ℝ, (x 0 * x 1) ^ 2 ∂Measure.pi μ = 1 / 9 := by
    have hprod : (fun x : Fin 2 → ℝ ↦ (x 0 * x 1) ^ 2) = fun x ↦ ∏ i : Fin 2, x i ^ 2 := by
      ext x
      rw [Fin.prod_univ_two, mul_pow]
    rw [hprod, integral_fintype_prod_eq_prod (fun _ t ↦ t ^ 2), Fin.prod_univ_two,
      integral_sq_uniformMeasure_zero_one]
    norm_num
  change (∫ x : Fin 2 → ℝ, (x 0 * x 1) ^ 2 ∂Measure.pi μ) -
      (∫ x : Fin 2 → ℝ, x 0 * x 1 ∂Measure.pi μ) ^ 2 = 7 / 144
  rw [hm1, hm2]
  norm_num

/-- For the bivariate multiplicative model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the closed conditional variance of `{0}` is `1 / 48`. -/
theorem sobolCondVar_uniformMeasure_mul_zero :
    sobolCondVar (fun _ : Fin 2 ↦ uniformMeasure 0 1) {0} (fun x ↦ x 0 * x 1) = 1 / 48 := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ uniformMeasure 0 1
  have hcm : sobolCondMean μ {0} (fun x ↦ x 0 * x 1) = fun x ↦ (1 / 2 : ℝ) * x 0 := by
    ext x
    rw [sobolCondMean_def]
    have hnot : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
    simp only [sobolSplice_of_mem x _ (Set.mem_singleton (0 : Fin 2)),
      sobolSplice_of_notMem x _ hnot]
    rw [integral_const_mul,
      integral_comp_eval (μ := μ) (i := 1) (f := fun t : ℝ ↦ t) measurable_id.aestronglyMeasurable,
      integral_id_uniformMeasure zero_lt_one]
    ring
  rw [sobolCondVar_def, hcm, variance_const_mul]
  have heval : variance (fun x : Fin 2 → ℝ ↦ x 0) (Measure.pi μ) =
      variance id (uniformMeasure 0 1) :=
    (measurePreserving_eval μ 0).variance_fun_comp measurable_id.aemeasurable
  rw [heval, variance_id_uniformMeasure zero_lt_one]
  norm_num

/-- For the bivariate multiplicative model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the closed conditional variance of `{1}` is `1 / 48`. -/
theorem sobolCondVar_uniformMeasure_mul_one :
    sobolCondVar (fun _ : Fin 2 ↦ uniformMeasure 0 1) {1} (fun x ↦ x 0 * x 1) = 1 / 48 := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ uniformMeasure 0 1
  have hcm : sobolCondMean μ {1} (fun x ↦ x 0 * x 1) = fun x ↦ (1 / 2 : ℝ) * x 1 := by
    ext x
    rw [sobolCondMean_def]
    have hnot : (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := by decide
    simp only [sobolSplice_of_notMem x _ hnot,
      sobolSplice_of_mem x _ (Set.mem_singleton (1 : Fin 2))]
    rw [integral_mul_const,
      integral_comp_eval (μ := μ) (i := 0) (f := fun t : ℝ ↦ t) measurable_id.aestronglyMeasurable,
      integral_id_uniformMeasure zero_lt_one]
    ring
  rw [sobolCondVar_def, hcm, variance_const_mul]
  have heval : variance (fun x : Fin 2 → ℝ ↦ x 1) (Measure.pi μ) =
      variance id (uniformMeasure 0 1) :=
    (measurePreserving_eval μ 1).variance_fun_comp measurable_id.aemeasurable
  rw [heval, variance_id_uniformMeasure zero_lt_one]
  norm_num

/-- For the bivariate multiplicative model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the expected residual variance after freezing `{0}` is `1 / 36`. -/
theorem sobolResidVar_uniformMeasure_mul_zero :
    sobolResidVar (fun _ : Fin 2 ↦ uniformMeasure 0 1) {0} (fun x ↦ x 0 * x 1) = 1 / 36 := by
  have htot := variance_eq_sobolCondVar_add_sobolResidVar {0} memLp_two_uniformMeasure_mul
  rw [variance_uniformMeasure_mul, sobolCondVar_uniformMeasure_mul_zero] at htot
  linarith

/-- For the bivariate multiplicative model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the expected residual variance after freezing `{1}` is `1 / 36`. -/
theorem sobolResidVar_uniformMeasure_mul_one :
    sobolResidVar (fun _ : Fin 2 ↦ uniformMeasure 0 1) {1} (fun x ↦ x 0 * x 1) = 1 / 36 := by
  have htot := variance_eq_sobolCondVar_add_sobolResidVar {1} memLp_two_uniformMeasure_mul
  rw [variance_uniformMeasure_mul, sobolCondVar_uniformMeasure_mul_one] at htot
  linarith

/-- For the multiplicative interaction model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the first-order Sobol' index of coordinate `0` is `3 / 7`. -/
theorem firstOrderSobolIndex_uniformMeasure_mul_zero :
    firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0 (fun x ↦ x 0 * x 1) = 3 / 7 := by
  rw [firstOrderSobolIndex_def, closedSobolIndex_def, sobolCondVar_uniformMeasure_mul_zero,
    variance_uniformMeasure_mul]
  norm_num

/-- For the multiplicative interaction model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the first-order Sobol' index of coordinate `1` is `3 / 7`. -/
theorem firstOrderSobolIndex_uniformMeasure_mul_one :
    firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 1 (fun x ↦ x 0 * x 1) = 3 / 7 := by
  rw [firstOrderSobolIndex_def, closedSobolIndex_def, sobolCondVar_uniformMeasure_mul_one,
    variance_uniformMeasure_mul]
  norm_num

/-- For the multiplicative interaction model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the total-effect Sobol' index of coordinate `0` is `4 / 7`. -/
theorem totalSobolIndex_uniformMeasure_mul_zero :
    totalSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0 (fun x ↦ x 0 * x 1) = 4 / 7 := by
  have hcompl : ({0} : Set (Fin 2))ᶜ = {1} := by
    ext j
    fin_cases j <;> simp
  rw [totalSobolIndex_def, hcompl, sobolResidVar_uniformMeasure_mul_one,
    variance_uniformMeasure_mul]
  norm_num

/-- For the multiplicative interaction model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the total-effect Sobol' index of coordinate `1` is `4 / 7`. -/
theorem totalSobolIndex_uniformMeasure_mul_one :
    totalSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 1 (fun x ↦ x 0 * x 1) = 4 / 7 := by
  have hcompl : ({1} : Set (Fin 2))ᶜ = {0} := by
    ext j
    fin_cases j <;> simp
  rw [totalSobolIndex_def, hcompl, sobolResidVar_uniformMeasure_mul_zero,
    variance_uniformMeasure_mul]
  norm_num

/-- Strict separation between first-order and total-effect Sobol' indices caused by multiplicative
interaction on `[0, 1]²`: `firstOrderSobolIndex < totalSobolIndex`. -/
theorem firstOrderSobolIndex_lt_totalSobolIndex_uniformMeasure_mul :
    firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0 (fun x ↦ x 0 * x 1) <
      totalSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0 (fun x ↦ x 0 * x 1) := by
  rw [firstOrderSobolIndex_uniformMeasure_mul_zero, totalSobolIndex_uniformMeasure_mul_zero]
  norm_num

/-- For the multiplicative interaction model `f(x₀, x₁) = x₀ * x₁` on independent `Uniform(0, 1)`
inputs, the sum of first-order Sobol' indices equals `6 / 7`. -/
theorem sum_firstOrderSobolIndex_uniformMeasure_mul :
    (∑ i : Fin 2,
      firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) i (fun x ↦ x 0 * x 1)) =
      6 / 7 := by
  rw [Fin.sum_univ_two, firstOrderSobolIndex_uniformMeasure_mul_zero,
    firstOrderSobolIndex_uniformMeasure_mul_one]
  norm_num

/-- In the presence of multiplicative interaction `f(x₀, x₁) = x₀ * x₁` on `[0, 1]²`, the sum of
first-order Sobol' indices is strictly less than `1` (`3/7 + 3/7 = 6/7 < 1`). -/
theorem sum_firstOrderSobolIndex_uniformMeasure_mul_lt_one :
    (∑ i : Fin 2,
      firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) i (fun x ↦ x 0 * x 1)) < 1 := by
  rw [sum_firstOrderSobolIndex_uniformMeasure_mul]
  norm_num

end UniformWitnesses

end PaperLib.ProbabilityTheory
