module

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Probability.Moments.SobolSensitivity.Basic

/-!
# Tensor-Product Polynomial Chaos and Sudret's Analytical Sobol' Formulas

Develops multivariate tensor-product polynomial chaos expansions (PCE) on finite product
probability spaces `Measure.pi μ` and proves Sudret's analytical post-processing formulas for
closed, pure-interaction ANOVA, first-order, and total-effect Sobol' sensitivity indices without
requiring `DecidableEq` on the coordinate index type `ι` for the core Set-based identities, paired
with `Finset.filter` specializations under `[DecidableEq ι]` and shifted Legendre realizations on
uniform hyperrectangles.

## Main declarations

- **Chaos systems, modes, supports, and finite PCEs**:
  `PaperLib.ProbabilityTheory.IsCoordOrthogonalChaos`,
  `PaperLib.ProbabilityTheory.chaosBasis`, `PaperLib.ProbabilityTheory.chaosBasis_zero`,
  `PaperLib.ProbabilityTheory.multiIndexSupport`,
  `PaperLib.ProbabilityTheory.multiIndexSupport_eq_empty_iff`,
  `PaperLib.ProbabilityTheory.pceEval`.
- **Factorization, orthogonality, Parseval variance, and projection**:
  `PaperLib.ProbabilityTheory.integral_chaosBasis_mul`,
  `PaperLib.ProbabilityTheory.integral_chaosBasis_sq`,
  `PaperLib.ProbabilityTheory.memLp_two_chaosBasis`,
  `PaperLib.ProbabilityTheory.integrable_chaosBasis_mul`,
  `PaperLib.ProbabilityTheory.integral_chaosBasis_mul_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_chaosBasis`,
  `PaperLib.ProbabilityTheory.sobolCondMean_chaosBasis`,
  `PaperLib.ProbabilityTheory.memLp_two_pceEval`, `PaperLib.ProbabilityTheory.integral_pceEval`,
  `PaperLib.ProbabilityTheory.variance_pceEval`,
  `PaperLib.ProbabilityTheory.sobolCondMean_pceEval`,
  `PaperLib.ProbabilityTheory.sobolCondMean_finset_pceEval`.
- **ANOVA variances & Sudret's formulas**: `PaperLib.ProbabilityTheory.pceModeEnergy`,
  `PaperLib.ProbabilityTheory.pceAnovaVar`, `PaperLib.ProbabilityTheory.pceAnovaSobolIndex`,
  `PaperLib.ProbabilityTheory.variance_pceEval_eq_sum`,
  `PaperLib.ProbabilityTheory.sobolCondVar_pceEval`,
  `PaperLib.ProbabilityTheory.sobolResidVar_pceEval`,
  `PaperLib.ProbabilityTheory.sobolCondVar_singleton_pceEval`,
  `PaperLib.ProbabilityTheory.sobolResidVar_compl_singleton_pceEval`,
  `PaperLib.ProbabilityTheory.closedSobolIndex_pceEval`,
  `PaperLib.ProbabilityTheory.pceAnovaSobolIndex_pceEval`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_pceEval`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_pceEval_filter`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_pceEval`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_pceEval_filter`,
  `PaperLib.ProbabilityTheory.sobolCondVar_finset_pceEval_eq_sum_pceAnovaVar`,
  `PaperLib.ProbabilityTheory.variance_pceEval_eq_sum_pceAnovaVar`,
  `PaperLib.ProbabilityTheory.sum_pceAnovaSobolIndex_eq_one`.
- **Shifted Legendre chaos**:
  `PaperLib.ProbabilityTheory.isCoordOrthogonalChaos_probLegendreFun`,
  `PaperLib.ProbabilityTheory.instIsCoordOrthogonalChaosProbLegendreZeroOne`,
  `PaperLib.ProbabilityTheory.chaosBasis_probLegendreFun_eq_tensorProbLegendreFun`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_probLegendreFun`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_probLegendreFun`,
  `PaperLib.ProbabilityTheory.shiftedLegendreChaos`,
  `PaperLib.ProbabilityTheory.integral_shiftedLegendreChaos_mul_uniformMeasure`,
  `PaperLib.ProbabilityTheory.isCoordOrthogonalChaos_shiftedLegendreChaos`,
  `PaperLib.ProbabilityTheory.instIsCoordOrthogonalChaosShiftedLegendreZeroOne`,
  `PaperLib.ProbabilityTheory.integral_chaosBasis_shiftedLegendreChaos_sq`,
  `PaperLib.ProbabilityTheory.firstOrderSobolIndex_shiftedLegendreChaos`,
  `PaperLib.ProbabilityTheory.totalSobolIndex_shiftedLegendreChaos`.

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

open PaperLib.Polynomial

open MeasureTheory Set _root_.ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Coordinatewise Orthogonal Chaos Basis, Multi-Index Support, and Finite PCE -/

section Defs

/-- Coordinatewise $L^2$-orthogonal chaos system on a family of coordinate measure spaces `(μ i)`:
each univariate mode `ψ i n` belongs to $L^2(\mu_i)$, the degree-zero mode satisfies
`ψ i 0 x = 1`, and distinct modes `m ≠ n` in each coordinate `i` are orthogonal in $L^2(\mu_i)$. -/
class IsCoordOrthogonalChaos {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ) : Prop where
  /-- Every univariate chaos mode `ψ i n` belongs to $L^2(\mu_i)$. -/
  memLp_two : ∀ i n, MemLp (ψ i n) 2 (μ i)
  /-- The degree-zero mode `ψ i 0` is identically `1` on `E i`. -/
  zero_mode : ∀ i x, ψ i 0 x = 1
  /-- Distinct modes `m ≠ n` in coordinate `i` are orthogonal with respect to `μ i`. -/
  integral_mul_eq_zero : ∀ i {m n : ℕ}, m ≠ n → ∫ x, ψ i m x * ψ i n x ∂μ i = 0

/-- Multivariate tensor-product chaos basis function
$\Psi_\alpha(x) = \prod_{i \in \iota} \psi_{i, \alpha_i}(x_i)$ associated with a coordinatewise
family `ψ` and multi-index `α : ι → ℕ`. -/
noncomputable def chaosBasis {ι : Type*} [Fintype ι] {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (α : ι → ℕ) (x : ∀ i, E i) : ℝ :=
  ∏ i : ι, ψ i (α i) (x i)

/-- Definitional unfolding of `chaosBasis`. -/
theorem chaosBasis_def {ι : Type*} [Fintype ι] {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (α : ι → ℕ) (x : ∀ i, E i) :
    chaosBasis ψ α x = ∏ i : ι, ψ i (α i) (x i) := by
  rfl

/-- For any coordinatewise orthogonal chaos system, the zero multi-index mode `chaosBasis ψ 0` is
identically `1`. -/
theorem chaosBasis_zero {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {μ : ∀ i, Measure (E i)} {ψ : ∀ i, ℕ → E i → ℝ} [IsCoordOrthogonalChaos μ ψ]
    (x : ∀ i, E i) : chaosBasis ψ 0 x = 1 := by
  simp [chaosBasis_def, IsCoordOrthogonalChaos.zero_mode (μ := μ)]

/-- Active coordinate support `{i : ι | α i ≠ 0}` of a multi-index `α : ι → ℕ`. -/
def multiIndexSupport {ι : Type*} (α : ι → ℕ) : Set ι := {i | α i ≠ 0}

/-- Definitional unfolding of `multiIndexSupport`. -/
theorem multiIndexSupport_def {ι : Type*} (α : ι → ℕ) :
    multiIndexSupport α = {i | α i ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_multiIndexSupport {ι : Type*} {α : ι → ℕ} {i : ι} :
    i ∈ multiIndexSupport α ↔ α i ≠ 0 := Iff.rfl

/-- The active coordinate support of the zero multi-index is empty. -/
@[simp, grind =]
theorem multiIndexSupport_zero {ι : Type*} : multiIndexSupport (0 : ι → ℕ) = ∅ := by
  ext i; simp

/-- The active coordinate support of `α` is empty if and only if `α = 0`. -/
@[simp, grind =]
theorem multiIndexSupport_eq_empty_iff {ι : Type*} {α : ι → ℕ} :
    multiIndexSupport α = ∅ ↔ α = 0 := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_multiIndexSupport, not_not, funext_iff,
    Pi.zero_apply]

/-- A multi-index `α` has nonempty active support if and only if `α ≠ 0`. -/
theorem multiIndexSupport_nonempty_iff {ι : Type*} {α : ι → ℕ} :
    (multiIndexSupport α).Nonempty ↔ α ≠ 0 := by
  rw [Set.nonempty_iff_ne_empty, not_iff_not, multiIndexSupport_eq_empty_iff]

/-- A multi-index `α` is nonzero with support contained in `{i}` if and only if its active support
equals `{i}`. -/
theorem ne_zero_and_multiIndexSupport_subset_singleton_iff {ι : Type*} {α : ι → ℕ} {i : ι} :
    α ≠ 0 ∧ multiIndexSupport α ⊆ {i} ↔ multiIndexSupport α = {i} := by
  constructor
  · rintro ⟨hα, hsub⟩
    obtain ⟨j, hj⟩ := multiIndexSupport_nonempty_iff.mpr hα
    have hji : j = i := Set.mem_singleton_iff.mp (hsub hj)
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hji ▸ hj))
  · intro heq
    exact ⟨multiIndexSupport_nonempty_iff.mp (heq ▸ Set.singleton_nonempty i), heq.le⟩

/-- The active support of `α` equals `{i}` if and only if `α i ≠ 0` and `α j = 0` for all
`j ≠ i`. -/
theorem multiIndexSupport_eq_singleton_iff {ι : Type*} {α : ι → ℕ} {i : ι} :
    multiIndexSupport α = {i} ↔ α i ≠ 0 ∧ ∀ j, j ≠ i → α j = 0 := by
  simp only [Set.ext_iff, mem_multiIndexSupport, Set.mem_singleton_iff]
  constructor
  · exact fun h ↦ ⟨(h i).mpr rfl, fun j hji ↦ not_not.mp (mt (h j).mp hji)⟩
  · rintro ⟨hi, hj⟩ j
    by_cases hji : j = i
    · subst hji; exact ⟨fun _ ↦ rfl, fun _ ↦ hi⟩
    · exact ⟨fun hαj ↦ absurd (hj j hji) hαj, fun hEq ↦ absurd hEq hji⟩

/-- The active support of `α` fails to lie in `{i}ᶜ` if and only if `α i ≠ 0`. -/
theorem not_multiIndexSupport_subset_compl_singleton_iff {ι : Type*} {α : ι → ℕ} {i : ι} :
    ¬multiIndexSupport α ⊆ ({i} : Set ι)ᶜ ↔ α i ≠ 0 := by
  simp only [Set.subset_def, mem_multiIndexSupport, Set.mem_compl_iff, Set.mem_singleton_iff,
    not_forall, not_not]
  exact ⟨fun ⟨_, hj, hji⟩ ↦ hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

/-- Finite polynomial chaos expansion $\tilde{f}(x) = \sum_{\alpha \in \Lambda} \beta_\alpha
\Psi_\alpha(x)$ over a finite multi-index set `Λ : Finset (ι → ℕ)` with real coefficients `β`. -/
noncomputable def pceEval {ι : Type*} [Fintype ι] {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (x : ∀ i, E i) : ℝ :=
  ∑ α ∈ Λ, β α * chaosBasis ψ α x

/-- Definitional unfolding of `pceEval`. -/
theorem pceEval_def {ι : Type*} [Fintype ι] {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (x : ∀ i, E i) :
    pceEval ψ Λ β x = ∑ α ∈ Λ, β α * chaosBasis ψ α x := by
  rfl

@[simp, grind =]
theorem pceEval_empty {ι : Type*} [Fintype ι] {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (β : (ι → ℕ) → ℝ) (x : ∀ i, E i) : pceEval ψ ∅ β x = 0 := by
  simp [pceEval_def]

@[simp, grind =]
theorem pceEval_zero_coeff {ι : Type*} [Fintype ι] {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (Λ : Finset (ι → ℕ)) (x : ∀ i, E i) : pceEval ψ Λ 0 x = 0 := by
  simp [pceEval_def]

private noncomputable def spliceModeCoord {ι : Type*} {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (u : Set ι) (α : ι → ℕ) (x : ∀ i, E i) (i : ι) (y_i : E i) : ℝ :=
  @ite _ (i ∈ u) (Classical.propDecidable _) (ψ i (α i) (x i)) (ψ i (α i) y_i)

private lemma chaosBasis_sobolSplice_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    (ψ : ∀ i, ℕ → E i → ℝ) (u : Set ι) (α : ι → ℕ) (x y : ∀ i, E i) :
    chaosBasis ψ α (sobolSplice u x y) = ∏ i : ι, spliceModeCoord ψ u α x i (y i) := by
  simp only [chaosBasis_def, spliceModeCoord]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ u <;> simp [hi]

end Defs

/-! ### Inner-Product Factorization, Orthogonality, Parseval Variance, and Projection -/

section Factorization

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)] (ψ : ∀ i, ℕ → E i → ℝ)

/-- **Inner-product factorization**: the $L^2(\mu_\pi)$ inner product of two tensor-product chaos
modes factors as the product of their coordinatewise $L^2(\mu_i)$ inner products. -/
theorem integral_chaosBasis_mul (α α' : ι → ℕ) :
    ∫ x, chaosBasis ψ α x * chaosBasis ψ α' x ∂Measure.pi μ =
      ∏ i : ι, ∫ x_i, ψ i (α i) x_i * ψ i (α' i) x_i ∂μ i := by
  have hmul : (fun x : ∀ i, E i ↦ chaosBasis ψ α x * chaosBasis ψ α' x) =
      fun x ↦ ∏ i : ι, (ψ i (α i) (x i) * ψ i (α' i) (x i)) := by
    ext x; simp [chaosBasis_def, Finset.prod_mul_distrib]
  rw [hmul, integral_fintype_prod_eq_prod (f := fun i x_i ↦ ψ i (α i) x_i * ψ i (α' i) x_i)]

/-- Second-moment factorization for a tensor-product chaos mode `chaosBasis ψ α`. -/
theorem integral_chaosBasis_sq (α : ι → ℕ) :
    ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ =
      ∏ i : ι, ∫ x_i, (ψ i (α i) x_i) ^ 2 ∂μ i := by
  simp_rw [sq]; exact integral_chaosBasis_mul (μ := μ) ψ α α

end Factorization

section OrthogonalityAndProjection

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
  {ψ : ∀ i, ℕ → E i → ℝ} [IsCoordOrthogonalChaos μ ψ]

private lemma aestronglyMeasurable_chaosBasis (α : ι → ℕ) :
    AEStronglyMeasurable (chaosBasis ψ α) (Measure.pi μ) := by
  classical
  have hprod : ∀ s : Finset ι,
      AEStronglyMeasurable (fun x : ∀ i, E i ↦ ∏ j ∈ s, ψ j (α j) (x j)) (Measure.pi μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aestronglyMeasurable_const
    | insert i s hi ih =>
      have hcoord : AEStronglyMeasurable (fun x : ∀ j, E j ↦ ψ i (α i) (x i)) (Measure.pi μ) :=
        (IsCoordOrthogonalChaos.memLp_two (μ := μ) i (α i)).aestronglyMeasurable
          |>.comp_quasiMeasurePreserving (measurePreserving_eval μ i).quasiMeasurePreserving
      simp only [Finset.prod_insert hi]
      exact AEStronglyMeasurable.mul hcoord ih
  exact hprod Finset.univ

/-- Every tensor-product chaos basis function `chaosBasis ψ α` belongs to $L^2(\mu_\pi)$. -/
theorem memLp_two_chaosBasis (α : ι → ℕ) :
    MemLp (chaosBasis ψ α) 2 (Measure.pi μ) := by
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_chaosBasis (μ := μ) α)]
  have hsq : (fun x : ∀ i, E i ↦ chaosBasis ψ α x ^ 2) =
      fun x ↦ ∏ i : ι, (ψ i (α i) (x i)) ^ 2 := by
    ext x; simp [chaosBasis_def, Finset.prod_pow]
  rw [hsq]
  exact Integrable.fintype_prod_dep (f := fun i x_i ↦ (ψ i (α i) x_i) ^ 2) fun i ↦
    (IsCoordOrthogonalChaos.memLp_two (μ := μ) i (α i)).integrable_sq

/-- Every tensor-product chaos basis function `chaosBasis ψ α` is integrable under
`Measure.pi μ`. -/
theorem integrable_chaosBasis (α : ι → ℕ) : Integrable (chaosBasis ψ α) (Measure.pi μ) :=
  (memLp_two_chaosBasis (μ := μ) α).integrable one_le_two

/-- Every pairwise product `chaosBasis ψ α * chaosBasis ψ α'` is integrable under
`Measure.pi μ`. -/
theorem integrable_chaosBasis_mul (α α' : ι → ℕ) :
    Integrable (fun x ↦ chaosBasis ψ α x * chaosBasis ψ α' x) (Measure.pi μ) :=
  (memLp_two_chaosBasis (μ := μ) α).integrable_mul (memLp_two_chaosBasis (μ := μ) α')

/-- The zero multi-index chaos mode `chaosBasis ψ 0` has unit second moment under
`Measure.pi μ`. -/
@[simp]
theorem integral_chaosBasis_zero_sq : ∫ x, (chaosBasis ψ 0 x) ^ 2 ∂Measure.pi μ = 1 := by
  simp [chaosBasis_zero (μ := μ)]

/-- **Multivariate orthogonality**: distinct tensor-product chaos modes `α ≠ α'` are orthogonal
under `Measure.pi μ`. -/
theorem integral_chaosBasis_mul_eq_zero {α α' : ι → ℕ} (hα : α ≠ α') :
    ∫ x, chaosBasis ψ α x * chaosBasis ψ α' x ∂Measure.pi μ = 0 := by
  rw [integral_chaosBasis_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (IsCoordOrthogonalChaos.integral_mul_eq_zero i hi)

/-- Unconditional expectation of a single chaos mode: `1` for `α = 0` and `0` for every nonzero
multi-index `α ≠ 0`. -/
theorem integral_chaosBasis (α : ι → ℕ) :
    ∫ x, chaosBasis ψ α x ∂Measure.pi μ = if α = 0 then 1 else 0 := by
  split_ifs with hα
  · subst hα; simp [chaosBasis_zero (μ := μ)]
  · have hmul : (fun x ↦ chaosBasis ψ α x) = fun x ↦ chaosBasis ψ α x * chaosBasis ψ 0 x := by
      ext x; simp [chaosBasis_zero (μ := μ)]
    rw [hmul]
    exact integral_chaosBasis_mul_eq_zero hα

private lemma integrable_chaosBasis_sobolSplice (u : Set ι) (α : ι → ℕ) (x : ∀ i, E i) :
    Integrable (fun y ↦ chaosBasis ψ α (sobolSplice u x y)) (Measure.pi μ) := by
  simp_rw [chaosBasis_sobolSplice_eq_prod]
  refine Integrable.fintype_prod_dep (f := spliceModeCoord ψ u α x) fun i ↦ ?_
  change Integrable (fun y_i ↦ spliceModeCoord ψ u α x i y_i) (μ i)
  by_cases hi : i ∈ u
  · simp only [spliceModeCoord, hi, ↓reduceIte]
    exact integrable_const _
  · simp only [spliceModeCoord, hi, ↓reduceIte]
    exact (IsCoordOrthogonalChaos.memLp_two (μ := μ) i (α i)).integrable one_le_two

/-- **Conditional expectation of a single chaos mode**: conditioning `chaosBasis ψ α` on a
coordinate subset `u : Set ι` reproduces `chaosBasis ψ α x` when `multiIndexSupport α ⊆ u` and
vanishes identically otherwise. -/
theorem sobolCondMean_chaosBasis (u : Set ι) (α : ι → ℕ) (x : ∀ i, E i) :
    sobolCondMean μ u (chaosBasis ψ α) x =
      @ite _ (multiIndexSupport α ⊆ u) (Classical.propDecidable _) (chaosBasis ψ α x) 0 := by
  rw [sobolCondMean_def]
  simp_rw [chaosBasis_sobolSplice_eq_prod]
  rw [integral_fintype_prod_eq_prod (f := spliceModeCoord ψ u α x)]
  by_cases hsub : multiIndexSupport α ⊆ u
  · rw [ite_eq_left hsub, chaosBasis_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ u
    · simp [spliceModeCoord, hi]
    · have hαi : α i = 0 := not_not.mp (mt (fun h ↦ hsub h) hi)
      simp [spliceModeCoord, hi, hαi, IsCoordOrthogonalChaos.zero_mode (μ := μ)]
  · rw [ite_eq_right hsub]
    obtain ⟨j, hj_supp, hj_not⟩ := Set.not_subset.mp hsub
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [spliceModeCoord, hj_not, ↓reduceIte]
    have hmul : (fun y_j ↦ ψ j (α j) y_j) = fun y_j ↦ ψ j (α j) y_j * ψ j 0 y_j := by
      ext y_j; simp [IsCoordOrthogonalChaos.zero_mode (μ := μ)]
    rw [hmul]
    exact IsCoordOrthogonalChaos.integral_mul_eq_zero j hj_supp

/-- Every finite polynomial chaos expansion `pceEval ψ Λ β` belongs to $L^2(\mu_\pi)$. -/
theorem memLp_two_pceEval (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    MemLp (pceEval ψ Λ β) 2 (Measure.pi μ) := by
  have hsum : MemLp (∑ α ∈ Λ, fun x : ∀ i, E i ↦ β α * chaosBasis ψ α x) 2 (Measure.pi μ) :=
    memLp_finsetSum' Λ fun α _ ↦ (memLp_two_chaosBasis (μ := μ) α).const_mul (β α)
  have heq : pceEval ψ Λ β = ∑ α ∈ Λ, fun x : ∀ i, E i ↦ β α * chaosBasis ψ α x := by
    ext x; simp [pceEval_def]
  rwa [heq]

/-- **Mean of a finite PCE**: the expectation of `pceEval ψ Λ β` under `Measure.pi μ` equals `β 0`
if `0 ∈ Λ` and `0` otherwise. -/
theorem integral_pceEval (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    ∫ x, pceEval ψ Λ β x ∂Measure.pi μ = if 0 ∈ Λ then β 0 else 0 := by
  simp only [pceEval_def]
  rw [integral_finsetSum Λ fun α _ ↦ (integrable_chaosBasis (μ := μ) α).const_mul (β α)]
  simp_rw [integral_const_mul, integral_chaosBasis (μ := μ)]
  simp [Finset.sum_ite_eq']

/-- When `0 ∈ Λ`, the expectation of `pceEval ψ Λ β` equals the degree-zero coefficient `β 0`. -/
theorem integral_pceEval_of_zero_mem {Λ : Finset (ι → ℕ)} (h0 : 0 ∈ Λ) (β : (ι → ℕ) → ℝ) :
    ∫ x, pceEval ψ Λ β x ∂Measure.pi μ = β 0 := by
  simp [integral_pceEval, h0]

/-- **Parseval second-moment identity** for a finite polynomial chaos expansion. -/
theorem integral_pceEval_sq (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    ∫ x, (pceEval ψ Λ β x) ^ 2 ∂Measure.pi μ =
      ∑ α ∈ Λ, (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ := by
  have hexp : (fun x : ∀ i, E i ↦ (pceEval ψ Λ β x) ^ 2) =
      fun x ↦ ∑ α ∈ Λ, ∑ α' ∈ Λ,
        (β α * β α') * (chaosBasis ψ α x * chaosBasis ψ α' x) := by
    ext x
    rw [pceEval_def, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun α' _ ↦ by ring
  rw [hexp, integral_finsetSum Λ]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [integral_finsetSum Λ fun α' _ ↦
      (integrable_chaosBasis_mul (μ := μ) α α').const_mul (β α * β α')]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single α]
    · simp [sq]
    · intro α' _ hα'
      rw [integral_chaosBasis_mul_eq_zero hα'.symm, mul_zero]
    · exact fun hnot ↦ absurd hα hnot
  · exact fun α _ ↦ integrable_finsetSum Λ fun α' _ ↦
      (integrable_chaosBasis_mul (μ := μ) α α').const_mul (β α * β α')

/-- **Parseval variance identity** for a finite polynomial chaos expansion: the variance of
`pceEval ψ Λ β` under `Measure.pi μ` equals the sum of squared coefficients weighted by mode
norms over `Λ.erase 0`. -/
theorem variance_pceEval (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    variance (pceEval ψ Λ β) (Measure.pi μ) =
      ∑ α ∈ Λ.erase 0, (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ := by
  rw [variance_eq_integral (memLp_two_pceEval (μ := μ) Λ β).aemeasurable, integral_pceEval]
  have hcenter : (fun x : ∀ i, E i ↦ (pceEval ψ Λ β x - if 0 ∈ Λ then β 0 else 0) ^ 2) =
      fun x ↦ (pceEval ψ (Λ.erase 0) β x) ^ 2 := by
    ext x
    by_cases h0 : 0 ∈ Λ
    · simp only [h0, ↓reduceIte, pceEval_def]
      rw [← Finset.add_sum_erase Λ (fun α ↦ β α * chaosBasis ψ α x) h0,
        chaosBasis_zero (μ := μ), mul_one, add_sub_cancel_left]
    · simp [h0]
  rw [hcenter, integral_pceEval_sq]

/-- Parseval variance of `pceEval ψ Λ β` written as an indicator sum over `Λ` excluding `0`. -/
theorem variance_pceEval_eq_sum_ite (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    variance (pceEval ψ Λ β) (Measure.pi μ) =
      ∑ α ∈ Λ, @ite _ (α ≠ 0) (Classical.propDecidable _)
        ((β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ) 0 := by
  rw [variance_pceEval]
  by_cases h0 : 0 ∈ Λ
  · rw [← Finset.sum_erase_add Λ _ h0]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun α hα ↦ by simp [Finset.ne_of_mem_erase hα]
  · rw [Finset.erase_eq_of_notMem h0]
    exact Finset.sum_congr rfl fun α hα ↦ by simp [show α ≠ 0 from fun hEq ↦ h0 (hEq ▸ hα)]

/-- **Conditional projection of a finite PCE**: conditioning `pceEval ψ Λ β` on a coordinate subset
`u : Set ι` retains precisely the modes whose active coordinate support lies in `u`. -/
theorem sobolCondMean_pceEval (u : Set ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ)
    (x : ∀ i, E i) :
    sobolCondMean μ u (pceEval ψ Λ β) x =
      ∑ α ∈ Λ, @ite _ (multiIndexSupport α ⊆ u) (Classical.propDecidable _)
        (β α * chaosBasis ψ α x) 0 := by
  simp only [sobolCondMean_def, pceEval_def]
  rw [integral_finsetSum Λ fun α _ ↦ (integrable_chaosBasis_sobolSplice u α x).const_mul (β α)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, ← sobolCondMean_def, sobolCondMean_chaosBasis]
  by_cases hsub : multiIndexSupport α ⊆ u <;> simp [hsub]

/-- Under `[DecidableEq ι]`, conditioning `pceEval ψ Λ β` on a `Finset ι` of coordinates `u`
is the finite PCE supported on `Λ.filter (fun α ↦ ∀ i, α i ≠ 0 → i ∈ u)`. -/
theorem sobolCondMean_finset_pceEval [DecidableEq ι] (u : Finset ι)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (x : ∀ i, E i) :
    sobolCondMean μ (u : Set ι) (pceEval ψ Λ β) x =
      pceEval ψ (Λ.filter fun α ↦ ∀ i, α i ≠ 0 → i ∈ u) β x := by
  rw [sobolCondMean_pceEval, pceEval_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hiff : multiIndexSupport α ⊆ (u : Set ι) ↔ ∀ i, α i ≠ 0 → i ∈ u := by simp [Set.subset_def]
  by_cases h : ∀ i, α i ≠ 0 → i ∈ u
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

end OrthogonalityAndProjection

/-! ### Sudret's Analytical Sobol' Index Formulas -/

section SudretIndices

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

/-- Squared-coefficient $L^2(\mu_\pi)$ energy $\beta_\alpha^2\,\mathbb{E}_{\mu_\pi}[\Psi_\alpha^2]$
of multi-index mode `α` in a polynomial chaos expansion. -/
noncomputable def pceModeEnergy (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (β : (ι → ℕ) → ℝ) (α : ι → ℕ) : ℝ :=
  (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ

/-- Definitional unfolding of `pceModeEnergy`. -/
theorem pceModeEnergy_def (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (β : (ι → ℕ) → ℝ) (α : ι → ℕ) :
    pceModeEnergy μ ψ β α = (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ := by
  rfl

@[simp, grind =]
theorem pceModeEnergy_zero_coeff (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ) (α : ι → ℕ) :
    pceModeEnergy μ ψ 0 α = 0 := by simp [pceModeEnergy_def]

/-- Nonnegativity of each mode energy `pceModeEnergy μ ψ β α`. -/
theorem pceModeEnergy_nonneg (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (β : (ι → ℕ) → ℝ) (α : ι → ℕ) : 0 ≤ pceModeEnergy μ ψ β α :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Pure-interaction ANOVA subset variance
$V_v^{\mathrm{ANOVA}}(\tilde{f}) = \sum_{\alpha \in \Lambda,\, \mathrm{supp}(\alpha) = v}
\beta_\alpha^2\,\mathbb{E}_{\mu_\pi}[\Psi_\alpha^2]$ of a finite PCE for `v : Set ι`. -/
noncomputable def pceAnovaVar (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (v : Set ι) : ℝ :=
  ∑ α ∈ Λ, @ite _ (multiIndexSupport α = v) (Classical.propDecidable _)
    (pceModeEnergy μ ψ β α) 0

/-- Definitional unfolding of `pceAnovaVar`. -/
theorem pceAnovaVar_def (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (v : Set ι) :
    pceAnovaVar μ ψ Λ β v =
      ∑ α ∈ Λ, @ite _ (multiIndexSupport α = v) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0 := by
  rfl

/-- Pure-interaction ANOVA Sobol' sensitivity index $S_v^{\mathrm{ANOVA}}(\tilde{f}) =
V_v^{\mathrm{ANOVA}}(\tilde{f}) / \mathrm{Var}_{\mu_\pi}(\tilde{f})$ of a finite PCE. -/
noncomputable def pceAnovaSobolIndex (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (v : Set ι) : ℝ :=
  pceAnovaVar μ ψ Λ β v / variance (pceEval ψ Λ β) (Measure.pi μ)

/-- Definitional unfolding of `pceAnovaSobolIndex`. -/
theorem pceAnovaSobolIndex_def (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (v : Set ι) :
    pceAnovaSobolIndex μ ψ Λ β v =
      pceAnovaVar μ ψ Λ β v / variance (pceEval ψ Λ β) (Measure.pi μ) := by
  rfl

/-- Nonnegativity of `pceAnovaVar`. -/
theorem pceAnovaVar_nonneg (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (v : Set ι) : 0 ≤ pceAnovaVar μ ψ Λ β v := by
  rw [pceAnovaVar_def]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  by_cases h : multiIndexSupport α = v
  · rw [ite_eq_left h]; exact pceModeEnergy_nonneg μ ψ β α
  · rw [ite_eq_right h]

/-- Nonnegativity of `pceAnovaSobolIndex`. -/
theorem pceAnovaSobolIndex_nonneg (μ : ∀ i, Measure (E i)) (ψ : ∀ i, ℕ → E i → ℝ)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) (v : Set ι) : 0 ≤ pceAnovaSobolIndex μ ψ Λ β v :=
  div_nonneg (pceAnovaVar_nonneg μ ψ Λ β v) (variance_nonneg _ _)

section Orthogonal

variable {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
  {ψ : ∀ i, ℕ → E i → ℝ} [IsCoordOrthogonalChaos μ ψ]

/-- Total variance of `pceEval ψ Λ β` expressed as the indicator sum of `pceModeEnergy` over
nonzero multi-indices in `Λ`. -/
theorem variance_pceEval_eq_sum (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    variance (pceEval ψ Λ β) (Measure.pi μ) =
      ∑ α ∈ Λ, @ite _ (α ≠ 0) (Classical.propDecidable _) (pceModeEnergy μ ψ β α) 0 := by
  rw [variance_pceEval_eq_sum_ite (μ := μ) (ψ := ψ) Λ β]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α = 0 <;> simp [hα, pceModeEnergy_def]

/-- Total variance of `pceEval ψ Λ β` expressed as the sum of `pceModeEnergy` over `Λ.erase 0`. -/
theorem variance_pceEval_eq_sum_erase (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    variance (pceEval ψ Λ β) (Measure.pi μ) = ∑ α ∈ Λ.erase 0, pceModeEnergy μ ψ β α := by
  simp_rw [pceModeEnergy_def]
  exact variance_pceEval (μ := μ) (ψ := ψ) Λ β

/-- **Closed subset conditional variance of a finite PCE**: `sobolCondVar μ u (pceEval ψ Λ β)`
sums `pceModeEnergy` over all nonzero multi-indices `α ∈ Λ` with `multiIndexSupport α ⊆ u`. -/
theorem sobolCondVar_pceEval (u : Set ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    sobolCondVar μ u (pceEval ψ Λ β) =
      ∑ α ∈ Λ, @ite _ (α ≠ 0 ∧ multiIndexSupport α ⊆ u) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0 := by
  let β_u : (ι → ℕ) → ℝ := fun α ↦
    @ite _ (multiIndexSupport α ⊆ u) (Classical.propDecidable _) (β α) 0
  have hcm : sobolCondMean μ u (pceEval ψ Λ β) = pceEval ψ Λ β_u := by
    ext x
    rw [sobolCondMean_pceEval, pceEval_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hsub : multiIndexSupport α ⊆ u <;> simp [β_u, hsub]
  rw [sobolCondVar_def, hcm, variance_pceEval_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α = 0
  · subst hα; simp
  · by_cases hsub : multiIndexSupport α ⊆ u <;> simp [hα, hsub, β_u, pceModeEnergy_def]

/-- **Expected residual variance of a finite PCE**: `sobolResidVar μ u (pceEval ψ Λ β)` sums
`pceModeEnergy` over all multi-indices `α ∈ Λ` whose active support is not contained in `u`. -/
theorem sobolResidVar_pceEval (u : Set ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    sobolResidVar μ u (pceEval ψ Λ β) =
      ∑ α ∈ Λ, @ite _ (¬multiIndexSupport α ⊆ u) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0 := by
  have htot :=
    variance_eq_sobolCondVar_add_sobolResidVar u (memLp_two_pceEval (μ := μ) (ψ := ψ) Λ β)
  have hres : sobolResidVar μ u (pceEval ψ Λ β) =
      variance (pceEval ψ Λ β) (Measure.pi μ) - sobolCondVar μ u (pceEval ψ Λ β) := by linarith
  rw [hres, variance_pceEval_eq_sum, sobolCondVar_pceEval, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α = 0
  · subst hα; simp
  · by_cases hsub : multiIndexSupport α ⊆ u <;> simp [hα, hsub]

/-- **Singleton conditional variance of a finite PCE**: `sobolCondVar μ {i} (pceEval ψ Λ β)` sums
`pceModeEnergy` over modes supported exclusively on `{i}`. -/
theorem sobolCondVar_singleton_pceEval (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    sobolCondVar μ {i} (pceEval ψ Λ β) =
      ∑ α ∈ Λ, @ite _ (multiIndexSupport α = {i}) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0 := by
  rw [sobolCondVar_pceEval]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h : multiIndexSupport α = {i}
  · rw [ite_eq_left (ne_zero_and_multiIndexSupport_subset_singleton_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt ne_zero_and_multiIndexSupport_subset_singleton_iff.mp h), ite_eq_right h]

/-- **Total-effect residual variance of a finite PCE**: `sobolResidVar μ {i}ᶜ (pceEval ψ Λ β)` sums
`pceModeEnergy` over all multi-indices `α ∈ Λ` with `α i ≠ 0`. -/
theorem sobolResidVar_compl_singleton_pceEval (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    sobolResidVar μ ({i}ᶜ) (pceEval ψ Λ β) =
      ∑ α ∈ Λ, @ite _ (α i ≠ 0) (Classical.propDecidable _) (pceModeEnergy μ ψ β α) 0 := by
  rw [sobolResidVar_pceEval]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hi : α i ≠ 0
  · rw [ite_eq_left (not_multiIndexSupport_subset_compl_singleton_iff.mpr hi), ite_eq_left hi]
  · rw [ite_eq_right (mt not_multiIndexSupport_subset_compl_singleton_iff.mp hi), ite_eq_right hi]

/-- Filtered-sum form of `sobolResidVar μ {i}ᶜ (pceEval ψ Λ β)` over
`Λ.filter (fun α ↦ α i ≠ 0)`. -/
theorem sobolResidVar_compl_singleton_pceEval_filter (i : ι) (Λ : Finset (ι → ℕ))
    (β : (ι → ℕ) → ℝ) :
    sobolResidVar μ ({i}ᶜ) (pceEval ψ Λ β) =
      ∑ α ∈ Λ.filter (fun α ↦ α i ≠ 0), pceModeEnergy μ ψ β α := by
  rw [sobolResidVar_compl_singleton_pceEval, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hi : α i ≠ 0
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- **Sudret's closed-subset Sobol' index formula** for a finite polynomial chaos expansion. -/
theorem closedSobolIndex_pceEval (u : Set ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    closedSobolIndex μ u (pceEval ψ Λ β) =
      (∑ α ∈ Λ, @ite _ (α ≠ 0 ∧ multiIndexSupport α ⊆ u) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0) / (∑ α ∈ Λ.erase 0, pceModeEnergy μ ψ β α) := by
  rw [closedSobolIndex_def, sobolCondVar_pceEval, variance_pceEval_eq_sum_erase]

/-- **Sudret's pure-interaction ANOVA Sobol' index formula** for a finite polynomial chaos
expansion. -/
theorem pceAnovaSobolIndex_pceEval (v : Set ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    pceAnovaSobolIndex μ ψ Λ β v =
      (∑ α ∈ Λ, @ite _ (multiIndexSupport α = v) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0) / (∑ α ∈ Λ.erase 0, pceModeEnergy μ ψ β α) := by
  rw [pceAnovaSobolIndex_def, pceAnovaVar_def, variance_pceEval_eq_sum_erase]

/-- **Sudret's first-order Sobol' index formula** (Set-support form) for a finite polynomial chaos
expansion. -/
theorem firstOrderSobolIndex_pceEval (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    firstOrderSobolIndex μ i (pceEval ψ Λ β) =
      (∑ α ∈ Λ, @ite _ (multiIndexSupport α = {i}) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0) / (∑ α ∈ Λ.erase 0, pceModeEnergy μ ψ β α) := by
  rw [firstOrderSobolIndex_def, closedSobolIndex_def, sobolCondVar_singleton_pceEval,
    variance_pceEval_eq_sum_erase]

/-- **Sudret's first-order Sobol' index formula** (`Finset.filter` form under `[DecidableEq ι]`),
summing squared mode norms over `K_i = Λ.filter (fun α ↦ α i ≠ 0 ∧ ∀ j, j ≠ i → α j = 0)`. -/
theorem firstOrderSobolIndex_pceEval_filter [DecidableEq ι] (i : ι) (Λ : Finset (ι → ℕ))
    (β : (ι → ℕ) → ℝ) :
    firstOrderSobolIndex μ i (pceEval ψ Λ β) =
      (∑ α ∈ Λ.filter (fun α ↦ α i ≠ 0 ∧ ∀ j, j ≠ i → α j = 0),
        (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ) /
        (∑ α ∈ Λ.erase 0, (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ) := by
  rw [firstOrderSobolIndex_pceEval, Finset.sum_filter]
  simp only [pceModeEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h : α i ≠ 0 ∧ ∀ j, j ≠ i → α j = 0
  · rw [ite_eq_left (multiIndexSupport_eq_singleton_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt multiIndexSupport_eq_singleton_iff.mp h), ite_eq_right h]

/-- **Sudret's total-effect Sobol' index formula** (indicator-sum form) for a finite polynomial
chaos expansion. -/
theorem totalSobolIndex_pceEval (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    totalSobolIndex μ i (pceEval ψ Λ β) =
      (∑ α ∈ Λ, @ite _ (α i ≠ 0) (Classical.propDecidable _)
        (pceModeEnergy μ ψ β α) 0) / (∑ α ∈ Λ.erase 0, pceModeEnergy μ ψ β α) := by
  rw [totalSobolIndex_def, sobolResidVar_compl_singleton_pceEval, variance_pceEval_eq_sum_erase]

/-- **Sudret's total-effect Sobol' index formula** (`Finset.filter` form), summing squared mode
norms over `K_i^tot = Λ.filter (fun α ↦ α i ≠ 0)`. -/
theorem totalSobolIndex_pceEval_filter (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    totalSobolIndex μ i (pceEval ψ Λ β) =
      (∑ α ∈ Λ.filter (fun α ↦ α i ≠ 0),
        (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ) /
        (∑ α ∈ Λ.erase 0, (β α) ^ 2 * ∫ x, (chaosBasis ψ α x) ^ 2 ∂Measure.pi μ) := by
  rw [totalSobolIndex_def, sobolResidVar_compl_singleton_pceEval_filter,
    variance_pceEval_eq_sum_erase]
  simp only [pceModeEnergy_def]

/-- **ANOVA subset decomposition of closed conditional variance**: for any `u : Finset ι`,
`sobolCondVar μ (u : Set ι) (pceEval ψ Λ β)` equals the sum of pure-interaction ANOVA variances
`pceAnovaVar` over all nonempty subsets `v ⊆ u`. -/
theorem sobolCondVar_finset_pceEval_eq_sum_pceAnovaVar [DecidableEq ι] (u : Finset ι)
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    sobolCondVar μ (u : Set ι) (pceEval ψ Λ β) =
      ∑ v ∈ u.powerset.erase ∅, pceAnovaVar μ ψ Λ β (v : Set ι) := by
  simp only [pceAnovaVar_def]
  rw [Finset.sum_comm, sobolCondVar_pceEval]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let s₀ : Finset ι := Finset.univ.filter fun j ↦ α j ≠ 0
  have hs₀_coe : (s₀ : Set ι) = multiIndexSupport α := by ext j; simp [s₀]
  by_cases h : α ≠ 0 ∧ multiIndexSupport α ⊆ (u : Set ι)
  · rw [ite_eq_left h]
    rcases h with ⟨hα, hsub⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
    have hs₀_ne : s₀ ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hs₀_sub : s₀ ⊆ u := Finset.coe_subset.mp (hs₀_coe.trans_le hsub)
    have hs₀_mem : s₀ ∈ u.powerset.erase ∅ :=
      Finset.mem_erase.mpr ⟨hs₀_ne, Finset.mem_powerset.mpr hs₀_sub⟩
    rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left hs₀_coe.symm]
    · intro v _ hvs₀
      exact ite_eq_right (hs₀_coe ▸ fun hEq ↦ hvs₀ (Finset.coe_inj.mp hEq.symm))
    · exact fun hnot ↦ absurd hs₀_mem hnot
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_ne : v ≠ ∅ := Finset.ne_of_mem_erase hv
    have hv_sub : v ⊆ u := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hv)
    refine ite_eq_right fun hEq ↦ h ⟨?_, hEq.le.trans (Finset.coe_subset.mpr hv_sub)⟩
    rw [← multiIndexSupport_nonempty_iff, hEq, Finset.coe_nonempty]
    exact Finset.nonempty_iff_ne_empty.mpr hv_ne

/-- **ANOVA decomposition of total PCE variance**: the total variance of `pceEval ψ Λ β` equals
the sum of pure-interaction ANOVA subset variances over all nonempty coordinate subsets of `ι`. -/
theorem variance_pceEval_eq_sum_pceAnovaVar [DecidableEq ι]
    (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    variance (pceEval ψ Λ β) (Measure.pi μ) =
      ∑ v ∈ (Finset.univ : Finset ι).powerset.erase ∅, pceAnovaVar μ ψ Λ β (v : Set ι) := by
  rw [← sobolCondVar_univ μ (pceEval ψ Λ β), ← Finset.coe_univ]
  exact sobolCondVar_finset_pceEval_eq_sum_pceAnovaVar Finset.univ Λ β

/-- **ANOVA partition of unity** for a non-degenerate finite polynomial chaos expansion: when
`0 < variance (pceEval ψ Λ β) (Measure.pi μ)`, the pure-interaction ANOVA Sobol' indices over all
nonempty coordinate subsets sum to `1`. -/
theorem sum_pceAnovaSobolIndex_eq_one [DecidableEq ι] (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ)
    (hvar : 0 < variance (pceEval ψ Λ β) (Measure.pi μ)) :
    ∑ v ∈ (Finset.univ : Finset ι).powerset.erase ∅,
      pceAnovaSobolIndex μ ψ Λ β (v : Set ι) = 1 := by
  simp_rw [pceAnovaSobolIndex_def, ← Finset.sum_div,
    ← variance_pceEval_eq_sum_pceAnovaVar (μ := μ) (ψ := ψ) Λ β, div_self hvar.ne']

end Orthogonal

end SudretIndices

/-! ### Shifted Legendre Chaos Instantiations on Uniform Hyperrectangles -/

section ShiftedLegendre

open TauCeti.Probability

/-! #### Orthonormal Shifted Legendre Basis (`Polynomial.probLegendreFun`) -/

/-- On any non-degenerate uniform hyperrectangle `∀ i, a i < b i`, the probability-orthonormal
Legendre functions `Polynomial.probLegendreFun (a i) (b i)` form a coordinatewise $L^2$-orthogonal
chaos system with respect to `uniformMeasure (a i) (b i)`. -/
theorem isCoordOrthogonalChaos_probLegendreFun {ι : Type*} {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) :
    IsCoordOrthogonalChaos (fun i ↦ uniformMeasure (a i) (b i))
      (fun i n ↦ Polynomial.probLegendreFun (a i) (b i) n) where
  memLp_two i n := by
    rw [memLp_two_iff_integrable_sq
      (Polynomial.measurable_probLegendreFun (a i) (b i) n).aestronglyMeasurable]
    simpa only [sq] using
      Polynomial.integrable_probLegendreFun_mul_uniformMeasure (a i) (b i) n n
  zero_mode i x := Polynomial.probLegendreFun_zero (a i) (b i) x
  integral_mul_eq_zero i {m n} hmn := by
    simp [Polynomial.integral_probLegendreFun_mul_uniformMeasure (hab i) m n, hmn]

/-- Standard `[0, 1]^ι` instance of `IsCoordOrthogonalChaos` for
`Polynomial.probLegendreFun 0 1`. -/
instance instIsCoordOrthogonalChaosProbLegendreZeroOne {ι : Type*} :
    IsCoordOrthogonalChaos (fun _ : ι ↦ uniformMeasure 0 1)
      (fun _ n ↦ Polynomial.probLegendreFun 0 1 n) :=
  isCoordOrthogonalChaos_probLegendreFun fun _ ↦ zero_lt_one

/-- On `Fin d → ℝ`, `chaosBasis` on `probLegendreFun` agrees with `tensorProbLegendreFun`. -/
theorem chaosBasis_probLegendreFun_eq_tensorProbLegendreFun {d : ℕ} (a b : Fin d → ℝ)
    (α : Fin d → ℕ) (x : Fin d → ℝ) :
    chaosBasis (fun i n ↦ Polynomial.probLegendreFun (a i) (b i) n) α x =
      Polynomial.tensorProbLegendreFun a b α x := by
  rw [chaosBasis_def, Polynomial.tensorProbLegendreFun_def]

/-- Orthonormal tensor-product Legendre modes have unit squared $L^2$ norm for `∀ i, a i < b i`. -/
theorem integral_chaosBasis_probLegendreFun_sq {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (α : ι → ℕ) :
    ∫ x, (chaosBasis (fun i n ↦ Polynomial.probLegendreFun (a i) (b i) n) α x) ^ 2
        ∂Measure.pi (fun i ↦ uniformMeasure (a i) (b i)) = 1 := by
  rw [integral_chaosBasis_sq]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simpa only [sq, ↓reduceIte] using
    Polynomial.integral_probLegendreFun_mul_uniformMeasure (hab i) (α i) (α i)

/-- **Sudret's first-order Sobol' index formula** for an orthonormal Legendre PCE. -/
theorem firstOrderSobolIndex_probLegendreFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i) (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    firstOrderSobolIndex (fun j ↦ uniformMeasure (a j) (b j)) i
        (pceEval (fun j n ↦ Polynomial.probLegendreFun (a j) (b j) n) Λ β) =
      (∑ α ∈ Λ.filter (fun α ↦ α i ≠ 0 ∧ ∀ j, j ≠ i → α j = 0), (β α) ^ 2) /
        (∑ α ∈ Λ.erase 0, (β α) ^ 2) := by
  have _ : ∀ j, IsProbabilityMeasure (uniformMeasure (a j) (b j)) :=
    fun j ↦ isProbabilityMeasure_uniformMeasure (hab j)
  have _ := isCoordOrthogonalChaos_probLegendreFun hab
  rw [firstOrderSobolIndex_pceEval_filter]; simp [integral_chaosBasis_probLegendreFun_sq hab]

/-- **Sudret's total-effect Sobol' index formula** for an orthonormal Legendre PCE. -/
theorem totalSobolIndex_probLegendreFun {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i) (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    totalSobolIndex (fun j ↦ uniformMeasure (a j) (b j)) i
        (pceEval (fun j n ↦ Polynomial.probLegendreFun (a j) (b j) n) Λ β) =
      (∑ α ∈ Λ.filter (fun α ↦ α i ≠ 0), (β α) ^ 2) / (∑ α ∈ Λ.erase 0, (β α) ^ 2) := by
  have _ : ∀ j, IsProbabilityMeasure (uniformMeasure (a j) (b j)) :=
    fun j ↦ isProbabilityMeasure_uniformMeasure (hab j)
  have _ := isCoordOrthogonalChaos_probLegendreFun hab
  rw [totalSobolIndex_pceEval_filter]; simp [integral_chaosBasis_probLegendreFun_sq hab]

/-! #### Unnormalized Classical Shifted Legendre Basis (`shiftedLegendreChaos`) -/

/-- Unnormalized shifted classical Legendre polynomial
$\psi_{a, b, n}(x) = P_n\!\left(\frac{2x - (a + b)}{b - a}\right)$ of degree `n` on `(a, b]`. -/
noncomputable def shiftedLegendreChaos (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval ((2 * x - (a + b)) / (b - a)) (PaperLib.Polynomial.legendre n)

/-- Definitional unfolding of `shiftedLegendreChaos`. -/
theorem shiftedLegendreChaos_def (a b : ℝ) (n : ℕ) (x : ℝ) :
    shiftedLegendreChaos a b n x =
      Polynomial.aeval ((2 * x - (a + b)) / (b - a)) (PaperLib.Polynomial.legendre n) := by
  rfl

/-- The degree-zero shifted Legendre polynomial `shiftedLegendreChaos a b 0` is identically `1`. -/
@[simp, grind =]
theorem shiftedLegendreChaos_zero (a b x : ℝ) : shiftedLegendreChaos a b 0 x = 1 := by
  rw [shiftedLegendreChaos_def, PaperLib.Polynomial.legendre_zero, map_one]

/-- Bridge expressing `Polynomial.probLegendreFun` as `√(2n + 1)` times `shiftedLegendreChaos`. -/
theorem probLegendreFun_eq_sqrt_mul_shiftedLegendreChaos (a b : ℝ) (n : ℕ) (x : ℝ) :
    Polynomial.probLegendreFun a b n x = √(2 * (n : ℝ) + 1) * shiftedLegendreChaos a b n x := by
  rw [Polynomial.probLegendreFun_def, shiftedLegendreChaos_def]

/-- Inverse scaling bridge expressing `shiftedLegendreChaos` in terms of
`Polynomial.probLegendreFun`. -/
theorem shiftedLegendreChaos_eq_inv_sqrt_mul_probLegendreFun (a b : ℝ) (n : ℕ) (x : ℝ) :
    shiftedLegendreChaos a b n x = (√(2 * (n : ℝ) + 1))⁻¹ * Polynomial.probLegendreFun a b n x := by
  have hsqrt : √(2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [probLegendreFun_eq_sqrt_mul_shiftedLegendreChaos, inv_mul_cancel_left₀ hsqrt]

/-- Continuity of `shiftedLegendreChaos a b n` on `ℝ`. -/
theorem continuous_shiftedLegendreChaos (a b : ℝ) (n : ℕ) :
    Continuous (shiftedLegendreChaos a b n) := by
  rw [funext (shiftedLegendreChaos_eq_inv_sqrt_mul_probLegendreFun a b n)]
  exact continuous_const.mul (Polynomial.continuous_probLegendreFun a b n)

/-- Measurability of `shiftedLegendreChaos a b n` on `ℝ`. -/
theorem measurable_shiftedLegendreChaos (a b : ℝ) (n : ℕ) :
    Measurable (shiftedLegendreChaos a b n) :=
  (continuous_shiftedLegendreChaos a b n).measurable

private lemma shiftedLegendreChaos_mul_eq (a b : ℝ) (m n : ℕ) :
    (fun x ↦ shiftedLegendreChaos a b m x * shiftedLegendreChaos a b n x) =
      fun x ↦ ((√(2 * (m : ℝ) + 1))⁻¹ * (√(2 * (n : ℝ) + 1))⁻¹) *
        (Polynomial.probLegendreFun a b m x * Polynomial.probLegendreFun a b n x) := by
  ext x
  rw [shiftedLegendreChaos_eq_inv_sqrt_mul_probLegendreFun,
    shiftedLegendreChaos_eq_inv_sqrt_mul_probLegendreFun]
  ring

/-- Integrability of pairwise products of `shiftedLegendreChaos` against `uniformMeasure a b`. -/
theorem integrable_shiftedLegendreChaos_mul_uniformMeasure (a b : ℝ) (m n : ℕ) :
    Integrable (fun x ↦ shiftedLegendreChaos a b m x * shiftedLegendreChaos a b n x)
      (uniformMeasure a b) := by
  rw [shiftedLegendreChaos_mul_eq]
  exact (Polynomial.integrable_probLegendreFun_mul_uniformMeasure a b m n).const_mul _

/-- **Univariate orthogonality and squared norm of shifted Legendre polynomials**: for `a < b`,
$\int \psi_{a,b,m}(x)\,\psi_{a,b,n}(x)\,\mathrm{d}\lambda_{(a,b]}(x) = \delta_{mn} / (2n + 1)$. -/
theorem integral_shiftedLegendreChaos_mul_uniformMeasure {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ x, shiftedLegendreChaos a b m x * shiftedLegendreChaos a b n x ∂uniformMeasure a b =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  rw [shiftedLegendreChaos_mul_eq, integral_const_mul,
    Polynomial.integral_probLegendreFun_mul_uniformMeasure hab m n]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [mul_one, ← mul_inv, Real.mul_self_sqrt hpos.le, one_div]
  · simp

/-- Squared $L^2$ norm `1 / (2n + 1)` of `shiftedLegendreChaos a b n` under `uniformMeasure a b`
when `a < b`. -/
theorem integral_shiftedLegendreChaos_sq_uniformMeasure {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∫ x, (shiftedLegendreChaos a b n x) ^ 2 ∂uniformMeasure a b = 1 / (2 * (n : ℝ) + 1) := by
  simpa only [sq, ↓reduceIte] using integral_shiftedLegendreChaos_mul_uniformMeasure hab n n

/-- On any non-degenerate uniform hyperrectangle `∀ i, a i < b i`, the unnormalized shifted
Legendre polynomials `shiftedLegendreChaos (a i) (b i)` form a coordinatewise $L^2$-orthogonal
chaos system with respect to `uniformMeasure (a i) (b i)`. -/
theorem isCoordOrthogonalChaos_shiftedLegendreChaos {ι : Type*} {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) :
    IsCoordOrthogonalChaos (fun i ↦ uniformMeasure (a i) (b i))
      (fun i ↦ shiftedLegendreChaos (a i) (b i)) where
  memLp_two i n := by
    rw [memLp_two_iff_integrable_sq
      (measurable_shiftedLegendreChaos (a i) (b i) n).aestronglyMeasurable]
    simpa only [sq] using integrable_shiftedLegendreChaos_mul_uniformMeasure (a i) (b i) n n
  zero_mode i x := shiftedLegendreChaos_zero (a i) (b i) x
  integral_mul_eq_zero i {m n} hmn := by
    simp [integral_shiftedLegendreChaos_mul_uniformMeasure (hab i) m n, hmn]

/-- Standard `[0, 1]^ι` instance of `IsCoordOrthogonalChaos` for `shiftedLegendreChaos 0 1`. -/
instance instIsCoordOrthogonalChaosShiftedLegendreZeroOne {ι : Type*} :
    IsCoordOrthogonalChaos (fun _ : ι ↦ uniformMeasure 0 1)
      (fun _ ↦ shiftedLegendreChaos 0 1) :=
  isCoordOrthogonalChaos_shiftedLegendreChaos fun _ ↦ zero_lt_one

/-- Squared $L^2(\mu_\pi)$ norm $\prod_{i \in \iota} \frac{1}{2\alpha_i + 1}$ of a tensor-product
shifted Legendre mode on a non-degenerate uniform hyperrectangle `∀ i, a i < b i`. -/
theorem integral_chaosBasis_shiftedLegendreChaos_sq {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (α : ι → ℕ) :
    ∫ x, (chaosBasis (fun i ↦ shiftedLegendreChaos (a i) (b i)) α x) ^ 2
        ∂Measure.pi (fun i ↦ uniformMeasure (a i) (b i)) =
      ∏ i : ι, (1 / (2 * (α i : ℝ) + 1)) := by
  rw [integral_chaosBasis_sq]
  exact Finset.prod_congr rfl fun i _ ↦ integral_shiftedLegendreChaos_sq_uniformMeasure (hab i) _

/-- **Sudret's rational first-order Sobol' index formula** for an unnormalized shifted Legendre
polynomial chaos expansion on $\prod_{i \in \iota} (a_i, b_i]$. -/
theorem firstOrderSobolIndex_shiftedLegendreChaos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i) (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    firstOrderSobolIndex (fun j ↦ uniformMeasure (a j) (b j)) i
        (pceEval (fun j ↦ shiftedLegendreChaos (a j) (b j)) Λ β) =
      (∑ α ∈ Λ.filter (fun α ↦ α i ≠ 0 ∧ ∀ j, j ≠ i → α j = 0),
          (β α) ^ 2 / (2 * (α i : ℝ) + 1)) /
        (∑ α ∈ Λ.erase 0, (β α) ^ 2 * ∏ j : ι, (1 / (2 * (α j : ℝ) + 1))) := by
  have _ : ∀ j, IsProbabilityMeasure (uniformMeasure (a j) (b j)) :=
    fun j ↦ isProbabilityMeasure_uniformMeasure (hab j)
  have _ := isCoordOrthogonalChaos_shiftedLegendreChaos hab
  rw [firstOrderSobolIndex_pceEval_filter]
  simp_rw [integral_chaosBasis_shiftedLegendreChaos_sq hab]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hzero : ∀ j, j ≠ i → α j = 0 := (Finset.mem_filter.mp hα).2.2
  have hprod : (∏ j : ι, (1 / (2 * (α j : ℝ) + 1))) = 1 / (2 * (α i : ℝ) + 1) := by
    rw [Finset.prod_eq_single i]
    · exact fun j _ hji ↦ by simp [hzero j hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [hprod, mul_one_div]

/-- **Sudret's rational total-effect Sobol' index formula** for an unnormalized shifted Legendre
polynomial chaos expansion on $\prod_{i \in \iota} (a_i, b_i]$. -/
theorem totalSobolIndex_shiftedLegendreChaos {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i) (i : ι) (Λ : Finset (ι → ℕ)) (β : (ι → ℕ) → ℝ) :
    totalSobolIndex (fun j ↦ uniformMeasure (a j) (b j)) i
        (pceEval (fun j ↦ shiftedLegendreChaos (a j) (b j)) Λ β) =
      (∑ α ∈ Λ.filter (fun α ↦ α i ≠ 0),
          (β α) ^ 2 * ∏ j : ι, (1 / (2 * (α j : ℝ) + 1))) /
        (∑ α ∈ Λ.erase 0, (β α) ^ 2 * ∏ j : ι, (1 / (2 * (α j : ℝ) + 1))) := by
  have _ : ∀ j, IsProbabilityMeasure (uniformMeasure (a j) (b j)) :=
    fun j ↦ isProbabilityMeasure_uniformMeasure (hab j)
  have _ := isCoordOrthogonalChaos_shiftedLegendreChaos hab
  rw [totalSobolIndex_pceEval_filter]
  simp_rw [integral_chaosBasis_shiftedLegendreChaos_sq hab]

/-! #### Concrete Bivariate Shifted Legendre Interaction Witness on `[0, 1]²` -/

/-- Tensor-degree-1 multi-index set `{0, (1, 0), (0, 1), (1, 1)}` on `Fin 2`. -/
def bivariateBilinearIndexSet : Finset (Fin 2 → ℕ) := {0, ![1, 0], ![0, 1], ![1, 1]}

/-- Definitional unfolding of `bivariateBilinearIndexSet`. -/
theorem bivariateBilinearIndexSet_def :
    bivariateBilinearIndexSet = ({0, ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℕ)) := by
  rfl

private lemma zero_ne_e0 : (0 : Fin 2 → ℕ) ≠ ![1, 0] := fun h ↦ by simpa using congrFun h 0

private lemma zero_ne_e1 : (0 : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by simpa using congrFun h 1

private lemma zero_ne_e11 : (0 : Fin 2 → ℕ) ≠ ![1, 1] := fun h ↦ by simpa using congrFun h 0

private lemma sum_bivariateBilinearIndexSet (g : (Fin 2 → ℕ) → ℝ) :
    ∑ α ∈ bivariateBilinearIndexSet, g α = g 0 + g ![1, 0] + g ![0, 1] + g ![1, 1] := by
  rw [bivariateBilinearIndexSet_def,
    Finset.sum_insert (by simp [zero_ne_e0, zero_ne_e1, zero_ne_e11]),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

/-- Non-vacuous Parseval variance `7 / 9 > 0` for the unit-coefficient bilinear shifted Legendre
PCE on `[0, 1]²`. -/
private theorem variance_bivariate_shiftedLegendreChaos_witness :
    variance (pceEval (fun _ : Fin 2 ↦ shiftedLegendreChaos 0 1)
        bivariateBilinearIndexSet (fun _ ↦ 1))
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) = 7 / 9 := by
  rw [variance_pceEval_eq_sum, sum_bivariateBilinearIndexSet]
  simp only [pceModeEnergy_def,
    integral_chaosBasis_shiftedLegendreChaos_sq (fun _ : Fin 2 ↦ zero_lt_one), ne_eq,
    not_true_eq_false, ↓reduceIte, zero_ne_e0.symm, zero_ne_e1.symm, zero_ne_e11.symm,
    not_false_eq_true, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Exact first-order Sobol' index `3 / 7` for coordinate `0` of the bilinear shifted Legendre PCE
witness on `[0, 1]²`. -/
private theorem firstOrderSobolIndex_bivariate_shiftedLegendreChaos_witness :
    firstOrderSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0
      (pceEval (fun _ : Fin 2 ↦ shiftedLegendreChaos 0 1)
        bivariateBilinearIndexSet (fun _ ↦ 1)) = 3 / 7 := by
  rw [firstOrderSobolIndex_def, closedSobolIndex_def,
    variance_bivariate_shiftedLegendreChaos_witness, sobolCondVar_singleton_pceEval,
    sum_bivariateBilinearIndexSet]
  have hs0 : multiIndexSupport (0 : Fin 2 → ℕ) ≠ {0} := by
    rw [multiIndexSupport_zero]; exact (Set.singleton_ne_empty (0 : Fin 2)).symm
  have hse0 : multiIndexSupport (![1, 0] : Fin 2 → ℕ) = {0} :=
    multiIndexSupport_eq_singleton_iff.mpr ⟨by simp, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have hse1 : multiIndexSupport (![0, 1] : Fin 2 → ℕ) ≠ {0} := by
    rw [ne_eq, multiIndexSupport_eq_singleton_iff]; simp
  have hse11 : multiIndexSupport (![1, 1] : Fin 2 → ℕ) ≠ {0} := by
    rw [ne_eq, multiIndexSupport_eq_singleton_iff]
    exact fun h ↦ absurd (h.2 1 (by decide)) (by simp)
  rw [ite_eq_right hs0, ite_eq_left hse0, ite_eq_right hse1, ite_eq_right hse11]
  simp only [pceModeEnergy_def,
    integral_chaosBasis_shiftedLegendreChaos_sq (fun _ : Fin 2 ↦ zero_lt_one), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Exact total-effect Sobol' index `4 / 7` for coordinate `0` of the bilinear shifted Legendre PCE
witness on `[0, 1]²`, strictly exceeding its first-order index `3 / 7`. -/
private theorem totalSobolIndex_bivariate_shiftedLegendreChaos_witness :
    totalSobolIndex (fun _ : Fin 2 ↦ uniformMeasure 0 1) 0
      (pceEval (fun _ : Fin 2 ↦ shiftedLegendreChaos 0 1)
        bivariateBilinearIndexSet (fun _ ↦ 1)) = 4 / 7 := by
  rw [totalSobolIndex_def, variance_bivariate_shiftedLegendreChaos_witness,
    sobolResidVar_compl_singleton_pceEval, sum_bivariateBilinearIndexSet]
  simp only [pceModeEnergy_def,
    integral_chaosBasis_shiftedLegendreChaos_sq (fun _ : Fin 2 ↦ zero_lt_one), Pi.zero_apply,
    ne_eq, not_true_eq_false, ↓reduceIte, Matrix.cons_val_zero, one_ne_zero, not_false_eq_true,
    Fin.prod_univ_two, Matrix.cons_val_one]
  norm_num

end ShiftedLegendre
end PaperLib.ProbabilityTheory
