module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.StatisticalMechanics.DobrushinPoincare
import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# General Measurable-Space Dobrushin–Wu Variance Tensorization

Discrete 1-Wasserstein distance and its maximal-coupling identity with normalized total-variation
distance, Dobrushin interdependence matrices for single-site Markov kernel families on arbitrary
product measurable spaces $\Omega = \prod_{i \in I} \Xi_i$, single-site conditional variance and
the random-scan Glauber averaging operator, oscillation contraction under the Glauber operator, an
elementary Cauchy–Schwarz power-iteration spectral bound, and Liming Wu's conditional variance
tensorization inequality (*Ann. Probab.* **34** (2006), no. 5, 1960–1989, Theorem 2.1, eq. (2.4))
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.wassersteinDiscrete`, `ProbabilityTheory.wassersteinDiscrete_eq_probTvDist`:
  discrete 1-Wasserstein distance and exact equality with `probTvDist`.
* `ProbabilityTheory.dobrushinKernelMatrix`,
  `ProbabilityTheory.dobrushinKernelMatrix_eq_of_isBoundaryOnly`: finite-index Dobrushin
  interdependence matrix of a general single-site kernel family.
* `ProbabilityTheory.siteCondVar`, `ProbabilityTheory.integral_siteCondVar_eq_sub`,
  `ProbabilityTheory.integral_mul_siteCondExp_eq`, `ProbabilityTheory.glauberScan`,
  `ProbabilityTheory.sum_integral_siteCondVar_eq`: single-site conditional variance, $L^2(\mu)$
  symmetry/positivity, and random-scan Glauber averaging.
* `ProbabilityTheory.glauberOscMatrix`, `ProbabilityTheory.abs_glauberScan_sub_le`,
  `ProbabilityTheory.abs_glauberScan_iterate_sub_le`,
  `ProbabilityTheory.abs_glauberScan_iterate_le_of_integral_eq_zero`: oscillation contraction under
  `glauberScan` and uniform decay of mean-zero iterates.
* `ProbabilityTheory.integral_mul_glauberScan_le_perronRoot_mul`,
  `ProbabilityTheory.perronRoot_glauberOscMatrix`: elementary Cauchy–Schwarz power-iteration bound.
* `ProbabilityTheory.dobrushin_variance_le_of_kernel`,
  `ProbabilityTheory.variance_le_div_one_sub_perronRoot`,
  `ProbabilityTheory.variance_le_of_dobrushinKernelMatrix_row_sum`,
  `ProbabilityTheory.exists_sharp_dobrushin_variance_witness`: general measurable-space
  Dobrushin–Wu variance tensorization, row-sum corollary, and exact sharpness.
-/

public section

open MeasureTheory Set Filter Finset
open scoped BigOperators Matrix ENNReal

namespace ProbabilityTheory

universe u v

/-! ### Discrete 1-Wasserstein distance and maximal-coupling duality -/

section WassersteinDiscrete
variable {E : Type*} [MeasurableSpace E]

/-- Discrete 1-Wasserstein distance between two measures on a measurable space $E$, defined as the
infimum of off-diagonal probability mass $\pi(\Delta_E^c)$ over all couplings $\pi$ of $\mu$ and
$\nu$. -/
@[expose]
noncomputable def wassersteinDiscrete (μ ν : Measure E) : ℝ :=
  sInf {r : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π μ ν ∧ r = π.real (Set.diagonal E)ᶜ}

/-- Definitional unfolding of `wassersteinDiscrete`. -/
theorem wassersteinDiscrete_def (μ ν : Measure E) :
    wassersteinDiscrete μ ν =
      sInf {r : ℝ |
        ∃ π : Measure (E × E), TauCeti.IsCoupling π μ ν ∧ r = π.real (Set.diagonal E)ᶜ} := rfl

/-- Nonnegativity of discrete 1-Wasserstein distance. -/
theorem wassersteinDiscrete_nonneg (μ ν : Measure E) : 0 ≤ wassersteinDiscrete μ ν :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg

/-- Every coupling $\pi$ of $\mu$ and $\nu$ gives an upper bound on `wassersteinDiscrete μ ν`. -/
theorem wassersteinDiscrete_le_of_isCoupling {μ ν : Measure E} {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    wassersteinDiscrete μ ν ≤ π.real (Set.diagonal E)ᶜ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg⟩ ⟨π, hπ, rfl⟩

/-- **Maximal-coupling identity**: on any measurable space with measurable diagonal, the discrete
1-Wasserstein distance between probability measures $\mu$ and $\nu$ coincides with `probTvDist`. -/
theorem wassersteinDiscrete_eq_probTvDist [MeasurableEq E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinDiscrete μ ν = probTvDist μ ν := by
  have huniv : μ univ = ν univ := by simp
  have hmem :
      (dobrushinCoupling μ ν).real (Set.diagonal E)ᶜ ∈
        {r : ℝ |
          ∃ π : Measure (E × E), TauCeti.IsCoupling π μ ν ∧ r = π.real (Set.diagonal E)ᶜ} :=
    ⟨dobrushinCoupling μ ν, isCoupling_dobrushinCoupling huniv, rfl⟩
  refine le_antisymm ?_ (le_csInf ⟨_, hmem⟩ ?_)
  · calc
      wassersteinDiscrete μ ν
          ≤ (dobrushinCoupling μ ν).real (Set.diagonal E)ᶜ :=
            wassersteinDiscrete_le_of_isCoupling (isCoupling_dobrushinCoupling huniv)
      _ = probTvDist μ ν := by
            have h2 := two_mul_dobrushinCoupling_real_compl_diagonal huniv
            rw [probTvDist_def]; linarith
  · rintro _ ⟨π, hπ, rfl⟩
    have h2 := tvDist_le_two_mul_measureReal_compl_diagonal hπ
    rw [probTvDist_def]; linarith

/-- Discrete 1-Wasserstein distance equals $\frac{1}{2} d_{\mathrm{TV}}(\mu, \nu)$ for probability
measures on a space with measurable diagonal. -/
theorem wassersteinDiscrete_eq_half_tvDist [MeasurableEq E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinDiscrete μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  rw [wassersteinDiscrete_eq_probTvDist, probTvDist_def]

end WassersteinDiscrete

/-! ### Dobrushin interdependence matrix for general site kernels -/

section DobrushinKernelMatrix
variable {I : Type u} {Ξ : I → Type v} [∀ i, MeasurableSpace (Ξ i)]

/-- The finite-index Dobrushin interdependence matrix of a single-site kernel family $\pi$, with
zero diagonal and off-diagonal entries $C_{i, j}(\pi)$ (`dobrushinEntry π i j`). -/
@[expose]
noncomputable def dobrushinKernelMatrix [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else dobrushinEntry π i j

/-- Definitional unfolding of `dobrushinKernelMatrix`. -/
theorem dobrushinKernelMatrix_def [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) :
    dobrushinKernelMatrix π = Matrix.of fun i j ↦ if i = j then 0 else dobrushinEntry π i j := rfl

/-- Entrywise evaluation of `dobrushinKernelMatrix`. -/
theorem dobrushinKernelMatrix_apply [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) :
    dobrushinKernelMatrix π i j = if i = j then 0 else dobrushinEntry π i j := rfl

/-- Diagonal entries of `dobrushinKernelMatrix` vanish. -/
@[simp, grind =] theorem dobrushinKernelMatrix_diag [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I) :
    dobrushinKernelMatrix π i i = 0 := by simp [dobrushinKernelMatrix_apply]

/-- Off-diagonal entries of `dobrushinKernelMatrix` coincide with `dobrushinEntry`. -/
@[simp, grind =] theorem dobrushinKernelMatrix_of_ne [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) {i j : I} (hij : i ≠ j) :
    dobrushinKernelMatrix π i j = dobrushinEntry π i j := by simp [dobrushinKernelMatrix_apply, hij]

/-- Every entry of `dobrushinKernelMatrix` is nonnegative. -/
theorem dobrushinKernelMatrix_nonneg [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) : 0 ≤ dobrushinKernelMatrix π i j := by
  by_cases hij : i = j
  · simp [hij]
  · rw [dobrushinKernelMatrix_of_ne π hij]; exact dobrushinEntry_nonneg π i j

/-- Every entry of `dobrushinKernelMatrix` is at most $1$ when $\pi_i$ is Markov. -/
theorem dobrushinKernelMatrix_le_one [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) [IsMarkovKernel (π i)] :
    dobrushinKernelMatrix π i j ≤ 1 := by
  by_cases hij : i = j
  · simp [hij]
  · rw [dobrushinKernelMatrix_of_ne π hij]; exact dobrushinEntry_le_one π i j

/-- For $i \neq j$ and Markov $\pi_i$, configurations agreeing outside $\{j\}$ satisfy
$d_{\mathrm{TV}}(\pi_i(\eta), \pi_i(\zeta)) \le C_{i, j}(\pi)$. -/
theorem probTvDist_le_dobrushinKernelMatrix [DecidableEq I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) {i j : I} (hij : i ≠ j) [IsMarkovKernel (π i)]
    {η ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ j → η k = ζ k) :
    probTvDist (π i η) (π i ζ) ≤ dobrushinKernelMatrix π i j := by
  rw [dobrushinKernelMatrix_of_ne π hij]; exact probTvDist_le_dobrushinEntry π i j heq

/-- For a boundary-only single-site kernel family, every entry of `dobrushinKernelMatrix` agrees
with `dobrushinEntry` (including on the diagonal). -/
theorem dobrushinKernelMatrix_eq_of_isBoundaryOnly [DecidableEq I]
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π) (i j : I) :
    dobrushinKernelMatrix π i j = dobrushinEntry π i j := by
  by_cases hij : i = j
  · subst hij; rw [dobrushinKernelMatrix_diag, dobrushinEntry_self_eq_zero hπ]
  · exact dobrushinKernelMatrix_of_ne π hij

end DobrushinKernelMatrix

/-! ### Site conditional variance, $L^2(\mu)$ identities, and random-scan Glauber averaging -/

section SiteCondVarAndGlauber
variable {I : Type u} {Ξ : I → Type v} [∀ i, MeasurableSpace (Ξ i)]

private lemma integrable_of_abs_le_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

private lemma memLp_two_of_abs_le_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

/-- Single-site conditional variance $\mathrm{Var}_{\pi_i(\xi)}(u \mapsto f(\xi^{i \leftarrow u}))$
of an observable $f$ at site $i$ given boundary configuration $\xi$. -/
@[expose]
noncomputable def siteCondVar (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    (f : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) : ℝ :=
  variance (fun u ↦ f (updateCoord ξ i u)) (π i ξ)

/-- Definitional unfolding of `siteCondVar`. -/
theorem siteCondVar_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I) (f : (∀ k, Ξ k) → ℝ) :
    siteCondVar π i f = fun ξ ↦ variance (fun u ↦ f (updateCoord ξ i u)) (π i ξ) := rfl

/-- Pointwise evaluation of `siteCondVar`. -/
@[simp, grind =] theorem siteCondVar_apply (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    (f : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) :
    siteCondVar π i f ξ = variance (fun u ↦ f (updateCoord ξ i u)) (π i ξ) := rfl

/-- Single-site conditional variance is pointwise nonnegative. -/
theorem siteCondVar_nonneg (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    (f : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) : 0 ≤ siteCondVar π i f ξ := variance_nonneg _ _

/-- Variance-decomposition formula $\mathrm{Var}_i f(\xi) = (\Pi_i(f^2))(\xi) - (\Pi_i f(\xi))^2$
for bounded measurable observables under a Markov site kernel. -/
theorem siteCondVar_eq_sub (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I) [IsMarkovKernel (π i)]
    {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) (ξ : ∀ k, Ξ k) :
    siteCondVar π i f ξ =
      siteCondExp π i (fun ζ ↦ f ζ ^ 2) ξ - (siteCondExp π i f ξ) ^ 2 := by
  have hmem : MemLp (fun u ↦ f (updateCoord ξ i u)) 2 (π i ξ) :=
    memLp_two_of_abs_le_bound (π i ξ) (hf.comp (measurable_updateCoord_right ξ i))
      fun u ↦ hB (updateCoord ξ i u)
  rw [siteCondVar_apply, variance_eq_sub hmem, siteCondExp_apply, siteCondExp_apply]; rfl

/-- Measurability of `siteCondVar π i f` for bounded measurable $f$ and Markov $\pi_i$. -/
theorem measurable_siteCondVar (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    [IsMarkovKernel (π i)] {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ξ, |f ξ| ≤ B) : Measurable (siteCondVar π i f) := by
  have heq : siteCondVar π i f =
      fun ξ ↦ siteCondExp π i (fun ζ ↦ f ζ ^ 2) ξ - (siteCondExp π i f ξ) ^ 2 :=
    funext fun ξ ↦ siteCondVar_eq_sub π i hf hB ξ
  rw [heq]
  exact (measurable_siteCondExp π i (hf.pow_const 2)).sub
    ((measurable_siteCondExp π i hf).pow_const 2)

/-- Single-site conditional variance is invariant under subtracting a constant. -/
theorem siteCondVar_sub_const (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    [IsMarkovKernel (π i)] {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) (c : ℝ) (ξ : ∀ k, Ξ k) :
    siteCondVar π i (fun ζ ↦ f ζ - c) ξ = siteCondVar π i f ξ := by
  rw [siteCondVar_apply, siteCondVar_apply]
  exact variance_sub_const (hf.comp (measurable_updateCoord_right ξ i)).aestronglyMeasurable c

/-- A boundary-only single-site conditional expectation is invariant under updating site $i$. -/
theorem siteCondExp_updateCoord_self {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) (i : I) (g : (∀ k, Ξ k) → ℝ)
    (ξ : ∀ k, Ξ k) (u : Ξ i) :
    siteCondExp π i g (updateCoord ξ i u) = siteCondExp π i g ξ := by
  rw [siteCondExp_apply, siteCondExp_apply, hπ.apply_updateCoord]; simp_rw [updateCoord_idem]

/-- Pull-out property $\Pi_i(f \cdot \Pi_i g) = (\Pi_i f) \cdot (\Pi_i g)$ for boundary-only
single-site kernels. -/
theorem siteCondExp_mul_siteCondExp {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) (i : I) (f g : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) :
    siteCondExp π i (fun ζ ↦ f ζ * siteCondExp π i g ζ) ξ =
      siteCondExp π i f ξ * siteCondExp π i g ξ := by
  rw [siteCondExp_apply, siteCondExp_apply]
  simp_rw [siteCondExp_updateCoord_self hπ i g ξ]; exact integral_mul_const _ _

/-- Orthogonal-projection identity $\int f (\Pi_i g)\,d\mu = \int (\Pi_i f)(\Pi_i g)\,d\mu$
for bounded measurable observables under a boundary-only DLR-compatible specification. -/
theorem integral_mul_siteCondExp_eq {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (i : I)
    [IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π) {μ : Measure (∀ k, Ξ k)}
    (hDLR : IsSiteDLRCompatible π μ) {f g : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {Bf Bg : ℝ} (hBf : ∀ ξ, |f ξ| ≤ Bf) (hBg : ∀ ξ, |g ξ| ≤ Bg) :
    ∫ ξ, f ξ * siteCondExp π i g ξ ∂μ =
      ∫ ξ, siteCondExp π i f ξ * siteCondExp π i g ξ ∂μ := by
  have hmeas : Measurable fun ξ ↦ f ξ * siteCondExp π i g ξ :=
    hf.mul (measurable_siteCondExp π i hg)
  have hbd : ∃ M, ∀ ξ, |f ξ * siteCondExp π i g ξ| ≤ M :=
    ⟨Bf * Bg, fun ξ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hBf ξ) (abs_siteCondExp_le π i hBg ξ) (abs_nonneg _)
        ((abs_nonneg (f ξ)).trans (hBf ξ))⟩
  rw [isSiteDLRCompatible_iff.mp hDLR i _ hmeas hbd]
  simp_rw [siteCondExp_mul_siteCondExp hπ]

/-- $L^2(\mu)$-symmetry of the single-site conditional expectation operator $\Pi_i$. -/
theorem integral_mul_siteCondExp_symm {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (i : I)
    [IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π) {μ : Measure (∀ k, Ξ k)}
    (hDLR : IsSiteDLRCompatible π μ) {f g : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {Bf Bg : ℝ} (hBf : ∀ ξ, |f ξ| ≤ Bf) (hBg : ∀ ξ, |g ξ| ≤ Bg) :
    ∫ ξ, f ξ * siteCondExp π i g ξ ∂μ = ∫ ξ, siteCondExp π i f ξ * g ξ ∂μ := by
  rw [integral_mul_siteCondExp_eq i hπ hDLR hf hg hBf hBg]
  have h2 := integral_mul_siteCondExp_eq i hπ hDLR hg hf hBg hBf
  simp_rw [mul_comm (siteCondExp π i f _), mul_comm (g _)] at h2 ⊢; exact h2.symm

/-- $L^2(\mu)$-positive semidefiniteness of $\Pi_i$. -/
theorem integral_mul_siteCondExp_nonneg {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (i : I)
    [IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π) {μ : Measure (∀ k, Ξ k)}
    (hDLR : IsSiteDLRCompatible π μ) {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) : 0 ≤ ∫ ξ, f ξ * siteCondExp π i f ξ ∂μ := by
  rw [integral_mul_siteCondExp_eq i hπ hDLR hf hf hB hB]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Integrated single-site conditional variance identity
$\int \mathrm{Var}_i f\,d\mu = \int f^2\,d\mu - \int (\Pi_i f)^2\,d\mu$. -/
theorem integral_siteCondVar_eq_sub {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (i : I)
    [IsMarkovKernel (π i)] {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) :
    ∫ ξ, siteCondVar π i f ξ ∂μ =
      ∫ ξ, f ξ ^ 2 ∂μ - ∫ ξ, (siteCondExp π i f ξ) ^ 2 ∂μ := by
  have hsq_bd : ∀ ξ, |f ξ ^ 2| ≤ B ^ 2 := fun ξ ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ξ) 2
  have h1 : Integrable (siteCondExp π i (fun ζ ↦ f ζ ^ 2)) μ :=
    integrable_of_abs_le_bound μ (measurable_siteCondExp π i (hf.pow_const 2))
      fun ξ ↦ abs_siteCondExp_le π i hsq_bd ξ
  have h2 : Integrable (fun ξ ↦ (siteCondExp π i f ξ) ^ 2) μ :=
    integrable_of_abs_le_bound μ ((measurable_siteCondExp π i hf).pow_const 2) fun ξ ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_siteCondExp_le π i hB ξ) 2
  have heq : siteCondVar π i f =
      fun ξ ↦ siteCondExp π i (fun ζ ↦ f ζ ^ 2) ξ - (siteCondExp π i f ξ) ^ 2 :=
    funext fun ξ ↦ siteCondVar_eq_sub π i hf hB ξ
  have hdlr := (isSiteDLRCompatible_iff.mp hDLR i _ (hf.pow_const 2) ⟨B ^ 2, hsq_bd⟩).symm
  rw [heq, integral_sub h1 h2, hdlr]

/-- Dirichlet-form identity for single-site conditional variance:
$\int \mathrm{Var}_i f\,d\mu = \int f^2\,d\mu - \int f (\Pi_i f)\,d\mu$. -/
theorem integral_siteCondVar_eq_sub_mul {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (i : I)
    [IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π) {μ : Measure (∀ k, Ξ k)}
    [IsFiniteMeasure μ] (hDLR : IsSiteDLRCompatible π μ) {f : (∀ k, Ξ k) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) :
    ∫ ξ, siteCondVar π i f ξ ∂μ =
      ∫ ξ, f ξ ^ 2 ∂μ - ∫ ξ, f ξ * siteCondExp π i f ξ ∂μ := by
  rw [integral_siteCondVar_eq_sub i hDLR hf hB,
    integral_mul_siteCondExp_eq i hπ hDLR hf hf hB hB]
  simp_rw [sq]

/-- Random-scan Glauber averaging operator $P f(\xi) = |I|^{-1} \sum_{i \in I} (\Pi_i f)(\xi)$. -/
@[expose]
noncomputable def glauberScan [Fintype I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (f : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i : I, siteCondExp π i f ξ

/-- Definitional unfolding of `glauberScan`. -/
theorem glauberScan_def [Fintype I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (f : (∀ k, Ξ k) → ℝ) :
    glauberScan π f = fun ξ ↦ (Fintype.card I : ℝ)⁻¹ * ∑ i : I, siteCondExp π i f ξ := rfl

/-- Pointwise evaluation of `glauberScan`. -/
@[simp, grind =] theorem glauberScan_apply [Fintype I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (f : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) :
    glauberScan π f ξ = (Fintype.card I : ℝ)⁻¹ * ∑ i : I, siteCondExp π i f ξ := rfl

/-- `glauberScan` preserves measurability when every site kernel $\pi_i$ is Markov. -/
theorem measurable_glauberScan [Fintype I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    [∀ i, IsMarkovKernel (π i)] {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) :
    Measurable (glauberScan π f) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_siteCondExp π i hf).const_mul _

/-- `glauberScan` is a uniform contraction: $|f| \le B \implies |P f| \le B$. -/
theorem abs_glauberScan_le [Fintype I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    [∀ i, IsMarkovKernel (π i)] {f : (∀ k, Ξ k) → ℝ} {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B)
    (ξ : ∀ k, Ξ k) : |glauberScan π f ξ| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg (f ξ)).trans (hB ξ)
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [glauberScan_apply, hB0]
  · have hpos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    rw [glauberScan_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      (Fintype.card I : ℝ)⁻¹ * |∑ i : I, siteCondExp π i f ξ|
          ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i : I, |siteCondExp π i f ξ| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, B :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ abs_siteCondExp_le π i hB ξ) (inv_nonneg.mpr hpos.le)
      _ = B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hpos.ne']

/-- Iterates of `glauberScan` preserve measurability. -/
theorem measurable_glauberScan_iterate [Fintype I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    [∀ i, IsMarkovKernel (π i)] {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable ((glauberScan π)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ']; exact measurable_glauberScan π ih

/-- Iterates of `glauberScan` preserve uniform bounds. -/
theorem abs_glauberScan_iterate_le [Fintype I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    [∀ i, IsMarkovKernel (π i)] {f : (∀ k, Ξ k) → ℝ} {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) (n : ℕ)
    (ξ : ∀ k, Ξ k) : |(glauberScan π)^[n] f ξ| ≤ B := by
  induction n generalizing ξ with
  | zero => exact hB ξ
  | succ n ih => rw [Function.iterate_succ_apply']; exact abs_glauberScan_le π ih ξ

/-- Under DLR compatibility on nonempty finite $I$, `glauberScan` preserves the $\mu$-mean. -/
theorem integral_glauberScan [Fintype I] [Nonempty I] {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) : ∫ ξ, glauberScan π f ξ ∂μ = ∫ ξ, f ξ ∂μ := by
  have hint : ∀ i : I, Integrable (siteCondExp π i f) μ := fun i ↦
    integrable_of_abs_le_bound μ (measurable_siteCondExp π i hf) fun ξ ↦ abs_siteCondExp_le π i hB ξ
  simp_rw [glauberScan_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have heq : ∀ i : I, ∫ ξ, siteCondExp π i f ξ ∂μ = ∫ ξ, f ξ ∂μ := fun i ↦
    (isSiteDLRCompatible_iff.mp hDLR i f hf ⟨B, hB⟩).symm
  simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hpos]

/-- Iterates of `glauberScan` preserve the $\mu$-mean. -/
theorem integral_glauberScan_iterate [Fintype I] [Nonempty I]
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ] (hDLR : IsSiteDLRCompatible π μ)
    {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) (n : ℕ) :
    ∫ ξ, (glauberScan π)^[n] f ξ ∂μ = ∫ ξ, f ξ ∂μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (integral_glauberScan hDLR (measurable_glauberScan_iterate π hf n)
      (abs_glauberScan_iterate_le π hB n)).trans ih

/-- $L^2(\mu)$-symmetry of `glauberScan`. -/
theorem integral_mul_glauberScan_eq [Fintype I] {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π)
    {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ] (hDLR : IsSiteDLRCompatible π μ)
    {f g : (∀ k, Ξ k) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Bf Bg : ℝ} (hBf : ∀ ξ, |f ξ| ≤ Bf) (hBg : ∀ ξ, |g ξ| ≤ Bg) :
    ∫ ξ, f ξ * glauberScan π g ξ ∂μ = ∫ ξ, glauberScan π f ξ * g ξ ∂μ := by
  have hintL : ∀ i : I, Integrable (fun ξ ↦ f ξ * siteCondExp π i g ξ) μ := fun i ↦
    integrable_of_abs_le_bound μ (hf.mul (measurable_siteCondExp π i hg)) fun ξ ↦ by
      rw [abs_mul]; exact mul_le_mul (hBf ξ) (abs_siteCondExp_le π i hBg ξ) (abs_nonneg _)
        ((abs_nonneg (f ξ)).trans (hBf ξ))
  have hintR : ∀ i : I, Integrable (fun ξ ↦ siteCondExp π i f ξ * g ξ) μ := fun i ↦
    integrable_of_abs_le_bound μ ((measurable_siteCondExp π i hf).mul hg) fun ξ ↦ by
      rw [abs_mul]; exact mul_le_mul (abs_siteCondExp_le π i hBf ξ) (hBg ξ) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_siteCondExp_le π i hBf ξ))
  simp_rw [glauberScan_apply, mul_left_comm (f _), mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hintL i,
    integral_finsetSum Finset.univ fun i _ ↦ hintR i]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_siteCondExp_symm i hπ hDLR hf hg hBf hBg

/-- $L^2(\mu)$-positive semidefiniteness of `glauberScan`. -/
theorem integral_mul_glauberScan_nonneg [Fintype I] {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π)
    {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ] (hDLR : IsSiteDLRCompatible π μ)
    {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) :
    0 ≤ ∫ ξ, f ξ * glauberScan π f ξ ∂μ := by
  have hint : ∀ i : I, Integrable (fun ξ ↦ f ξ * siteCondExp π i f ξ) μ := fun i ↦
    integrable_of_abs_le_bound μ (hf.mul (measurable_siteCondExp π i hf)) fun ξ ↦ by
      rw [abs_mul]; exact mul_le_mul (hB ξ) (abs_siteCondExp_le π i hB ξ) (abs_nonneg _)
        ((abs_nonneg (f ξ)).trans (hB ξ))
  simp_rw [glauberScan_apply, mul_left_comm (f _)]
  rw [integral_const_mul]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ integral_mul_siteCondExp_nonneg i hπ hDLR hf hB)

/-- Sum of integrated single-site conditional variances expressed via the Glauber Dirichlet form:
$\sum_{i \in I} \int \mathrm{Var}_i f\,d\mu = |I|(\int f^2\,d\mu - \int f (P f)\,d\mu)$. -/
theorem sum_integral_siteCondVar_eq [Fintype I] [Nonempty I]
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) :
    ∑ i : I, ∫ ξ, siteCondVar π i f ξ ∂μ =
      (Fintype.card I : ℝ) * (∫ ξ, f ξ ^ 2 ∂μ - ∫ ξ, f ξ * glauberScan π f ξ ∂μ) := by
  have hint : ∀ i : I, Integrable (fun ξ ↦ f ξ * siteCondExp π i f ξ) μ := fun i ↦
    integrable_of_abs_le_bound μ (hf.mul (measurable_siteCondExp π i hf)) fun ξ ↦ by
      rw [abs_mul]; exact mul_le_mul (hB ξ) (abs_siteCondExp_le π i hB ξ) (abs_nonneg _)
        ((abs_nonneg (f ξ)).trans (hB ξ))
  have hgl : ∫ ξ, f ξ * glauberScan π f ξ ∂μ =
      (Fintype.card I : ℝ)⁻¹ * ∑ i : I, ∫ ξ, f ξ * siteCondExp π i f ξ ∂μ := by
    simp_rw [glauberScan_apply, mul_left_comm (f _)]
    rw [integral_const_mul]
    congr 1; simp_rw [Finset.mul_sum]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint i
  have hsum : ∑ i : I, ∫ ξ, siteCondVar π i f ξ ∂μ =
      (Fintype.card I : ℝ) * ∫ ξ, f ξ ^ 2 ∂μ - ∑ i : I, ∫ ξ, f ξ * siteCondExp π i f ξ ∂μ := by
    simp_rw [integral_siteCondVar_eq_sub_mul _ hπ hDLR hf hB, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, hgl]; field_simp [hpos]

end SiteCondVarAndGlauber

/-! ### Oscillation contraction under `glauberScan` -/

section OscillationContraction
variable {I : Type u} [Fintype I] [DecidableEq I] {Ξ : I → Type v} [∀ i, MeasurableSpace (Ξ i)]

/-- The oscillation transition matrix $M(\pi) = (1 - |I|^{-1}) I + |I|^{-1} C(\pi)^\top$
governing coordinate-oscillation contraction under `glauberScan`. -/
@[expose]
noncomputable def glauberOscMatrix (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) : Matrix I I ℝ :=
  (1 - (Fintype.card I : ℝ)⁻¹) • (1 : Matrix I I ℝ) +
    (Fintype.card I : ℝ)⁻¹ • (dobrushinKernelMatrix π)ᵀ

/-- Definitional unfolding of `glauberOscMatrix`. -/
theorem glauberOscMatrix_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) :
    glauberOscMatrix π =
      (1 - (Fintype.card I : ℝ)⁻¹) • (1 : Matrix I I ℝ) +
        (Fintype.card I : ℝ)⁻¹ • (dobrushinKernelMatrix π)ᵀ := rfl

/-- Entrywise nonnegativity of `glauberOscMatrix` on nonempty finite $I$. -/
theorem glauberOscMatrix_nonneg [Nonempty I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) :
    0 ≤ glauberOscMatrix π i j := by
  have hcard : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hinv_le : (Fintype.card I : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard
  have h1 : 0 ≤ (1 : Matrix I I ℝ) i j := by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [glauberOscMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hinv_le) h1)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (dobrushinKernelMatrix_nonneg π j i))

/-- Exact Perron root of `glauberOscMatrix`:
$\rho(M(\pi)) = 1 - (1 - \rho(C(\pi))) / |I|$. -/
theorem perronRoot_glauberOscMatrix [Nonempty I] (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) :
    Matrix.perronRoot (glauberOscMatrix π) =
      1 - (1 - Matrix.perronRoot (dobrushinKernelMatrix π)) / (Fintype.card I : ℝ) := by
  have hcard : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hCnn : ∀ i j, 0 ≤ (dobrushinKernelMatrix π)ᵀ i j := fun i j ↦
    dobrushinKernelMatrix_nonneg π j i
  rw [glauberOscMatrix_def,
    perronRoot_one_sub_smul_add_smul hCnn
      (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_le_one_of_one_le₀ hcard),
    perronRoot_transpose]
  ring

/-- Single-step coordinate oscillation contraction under `glauberScan`: if $f$ has coordinate
oscillation profile $b$, then $P f$ has oscillation profile $M(\pi) b$. -/
theorem abs_glauberScan_sub_le [Nonempty I] {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π)
    {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B)
    {b : I → ℝ} (hb : ∀ k η ζ, (∀ l, l ≠ k → η l = ζ l) → |f η - f ζ| ≤ b k)
    (j : I) {ξ ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ j → ξ k = ζ k) :
    |glauberScan π f ξ - glauberScan π f ζ| ≤ (glauberOscMatrix π *ᵥ b) j := by
  have hpos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_nn : 0 ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr hpos.le
  have hstep : ∀ i : I, |siteCondExp π i f ξ - siteCondExp π i f ζ| ≤
      dobrushinOscStep π Set.univ i b j := fun i ↦
    abs_siteCondExp_sub_le_dobrushinOscStep hπ isCoordUpdateClosed_univ (fun _ _ _ ↦ by simp)
      hf hB (fun k η _ ζ _ h ↦ hb k η ζ h) i j (mem_univ ξ) (mem_univ ζ) heq
  have hterm : ∀ i : I, dobrushinOscStep π Set.univ i b j =
      (if i = j then 0 else b j) + (dobrushinKernelMatrix π)ᵀ j i * b i := fun i ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [dobrushinOscStep_of_ne π Set.univ hij.symm, ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
        Matrix.transpose_apply, dobrushinKernelMatrix_of_ne π hij, dobrushinEntry_def, mul_comm]
  have hsum_ite : ∑ i : I, (if i = j then (0 : ℝ) else b j) =
      ((Fintype.card I : ℝ) - 1) * b j := by
    have hsplit : ∑ i : I, (if i = j then (0 : ℝ) else b j) + b j = ∑ _i : I, b j := by
      have : b j = ∑ i : I, (if i = j then b j else 0) := by simp
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [hij]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsplit; linarith
  have hmulvec : (glauberOscMatrix π *ᵥ b) j =
      (Fintype.card I : ℝ)⁻¹ * ∑ i : I, dobrushinOscStep π Set.univ i b j := by
    simp_rw [hterm, Finset.sum_add_distrib, hsum_ite]
    rw [glauberOscMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    field_simp [hpos.ne']
  rw [hmulvec, glauberScan_apply, glauberScan_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg hinv_nn]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hstep i)) hinv_nn

/-- Iterated coordinate oscillation contraction: for every $n \in \mathbb{N}$, $P^n f$ has
coordinate oscillation profile $M(\pi)^n b$. -/
theorem abs_glauberScan_iterate_sub_le [Nonempty I] {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π)
    {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B)
    {b : I → ℝ} (hb : ∀ k η ζ, (∀ l, l ≠ k → η l = ζ l) → |f η - f ζ| ≤ b k)
    (n : ℕ) (j : I) {ξ ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ j → ξ k = ζ k) :
    |(glauberScan π)^[n] f ξ - (glauberScan π)^[n] f ζ| ≤ ((glauberOscMatrix π ^ n) *ᵥ b) j := by
  induction n generalizing j ξ ζ with
  | zero => simpa using hb j ξ ζ heq
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    exact abs_glauberScan_sub_le hπ (measurable_glauberScan_iterate π hf n)
      (abs_glauberScan_iterate_le π hB n) (fun k η₁ ζ₁ h ↦ ih k h) j heq

/-- Uniform bound on iterates of a bounded measurable mean-zero observable under `glauberScan`:
$|(P^n f)(\xi)| \le 2 B \sum_{j, l \in I} |(M(\pi)^n)_{j, l}|$. -/
theorem abs_glauberScan_iterate_le_of_integral_eq_zero [Nonempty I]
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) {μ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) (hmean : ∫ ξ, f ξ ∂μ = 0) (n : ℕ) (ξ : ∀ k, Ξ k) :
    |(glauberScan π)^[n] f ξ| ≤
      (2 * B) * ∑ j : I, ∑ l : I, |(glauberOscMatrix π ^ n) j l| := by
  have hB0 : 0 ≤ B := (abs_nonneg (f ξ)).trans (hB ξ)
  have hosc0 : ∀ k η ζ, (∀ l, l ≠ k → η l = ζ l) → |f η - f ζ| ≤ 2 * B := fun _ η ζ _ ↦ by
    linarith [abs_sub (f η) (f ζ), hB η, hB ζ]
  have hpair : ∀ ζ : ∀ k, Ξ k,
      |(glauberScan π)^[n] f ξ - (glauberScan π)^[n] f ζ| ≤
        (2 * B) * ∑ j : I, ∑ l : I, |(glauberOscMatrix π ^ n) j l| := fun ζ ↦ by
    have hsp := abs_spliceConfig_sub_le_sum_of_single_site (g := (glauberScan π)^[n] f)
      (fun j η₁ ζ₁ h ↦ abs_glauberScan_iterate_sub_le hπ hf hB hosc0 n j h) Finset.univ ξ ζ
    have hsp_eq : spliceConfig Finset.univ ξ ζ = ξ :=
      spliceConfig_eq_left_of_eq_outside fun k hk ↦ (hk (Finset.mem_univ k)).elim
    rw [hsp_eq] at hsp
    refine hsp.trans ?_
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    rw [mul_comm (2 * B)]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hmean_n : ∫ ζ, (glauberScan π)^[n] f ζ ∂μ = 0 :=
    (integral_glauberScan_iterate hDLR hf hB n).trans hmean
  have hint_n : Integrable ((glauberScan π)^[n] f) μ :=
    integrable_of_abs_le_bound μ (measurable_glauberScan_iterate π hf n)
      (abs_glauberScan_iterate_le π hB n)
  have hrepr : (glauberScan π)^[n] f ξ =
      ∫ ζ, ((glauberScan π)^[n] f ξ - (glauberScan π)^[n] f ζ) ∂μ := by
    rw [integral_sub (integrable_const _) hint_n, integral_const, probReal_univ, one_smul,
      hmean_n, sub_zero]
  rw [hrepr]
  have hbd := norm_integral_le_of_norm_le_const
    (f := fun ζ ↦ (glauberScan π)^[n] f ξ - (glauberScan π)^[n] f ζ) (μ := μ)
    (Filter.Eventually.of_forall fun ζ ↦ by simpa [Real.norm_eq_abs] using hpair ζ)
  simpa [Real.norm_eq_abs, probReal_univ] using hbd

end OscillationContraction

/-! ### Elementary Cauchy–Schwarz power-iteration bound -/

section CauchySchwarzPowerTrick
variable {I : Type u} [Fintype I] {Ξ : I → Type v} [∀ i, MeasurableSpace (Ξ i)]

private lemma sq_integral_mul_le_mul_integral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    {Bu Bv : ℝ} (hBu : ∀ x, |u x| ≤ Bu) (hBv : ∀ x, |v x| ≤ Bv) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ :=
    integrable_of_abs_le_bound μ (hu.pow_const 2) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBu x) 2
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ :=
    integrable_of_abs_le_bound μ (hv.pow_const 2) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBv x) 2
  have huv : Integrable (fun x ↦ u x * v x) μ :=
    integrable_of_abs_le_bound μ (hu.mul hv) fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hBu x) (hBv x) (abs_nonneg _) ((abs_nonneg _).trans (hBu x))
  set A := ∫ x, u x ^ 2 ∂μ
  set C := ∫ x, u x * v x ∂μ
  set D := ∫ x, v x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t + D := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (t * u x + v x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ t ^ 2 * u x ^ 2) μ := hu2.const_mul (t ^ 2)
    have h2 : Integrable (fun x ↦ 2 * t * (u x * v x)) μ := huv.const_mul (2 * t)
    have h12 : Integrable (fun x ↦ t ^ 2 * u x ^ 2 + 2 * t * (u x * v x)) μ := h1.add h2
    have hexp : (fun x ↦ (t * u x + v x) ^ 2) =
        fun x ↦ (t ^ 2 * u x ^ 2 + 2 * t * (u x * v x)) + v x ^ 2 := by ext x; ring
    rw [hexp, integral_add h12 hv2, integral_add h1 h2, integral_const_mul,
      integral_const_mul] at hnn
    linarith
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · by_cases hC : C = 0
    · simp [← hAeq, hC]
    · have h := hquad (-(D + 1) / (2 * C))
      have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hC
      have hval : 0 * (-(D + 1) / (2 * C)) ^ 2 + 2 * C * (-(D + 1) / (2 * C)) + D = -1 := by
        field_simp [h2C]; ring
      rw [← hAeq, hval] at h; linarith
  · have h := hquad (-C / A)
    have hmul := mul_nonneg hApos.le h
    have hsimp : A * (A * (-C / A) ^ 2 + 2 * C * (-C / A) + D) = A * D - C ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- Self-adjoint shift identity $\int (P^j g)(P^k g)\,d\mu = \int g (P^{j+k} g)\,d\mu$. -/
theorem integral_mul_glauberScan_iterate_eq {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π)
    {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ] (hDLR : IsSiteDLRCompatible π μ)
    {g : (∀ k, Ξ k) → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ξ, |g ξ| ≤ B) (j k : ℕ) :
    ∫ ξ, (glauberScan π)^[j] g ξ * (glauberScan π)^[k] g ξ ∂μ =
      ∫ ξ, g ξ * (glauberScan π)^[j + k] g ξ ∂μ := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    simp_rw [Function.iterate_succ_apply' (glauberScan π) j]
    rw [← integral_mul_glauberScan_eq hπ hDLR (measurable_glauberScan_iterate π hg j)
      (measurable_glauberScan_iterate π hg k) (abs_glauberScan_iterate_le π hB j)
      (abs_glauberScan_iterate_le π hB k)]
    simp_rw [← Function.iterate_succ_apply' (glauberScan π) k]
    rw [ih (k + 1), Nat.add_right_comm, Nat.add_assoc]

/-- Positive semidefiniteness of powers: $0 \le \int g (P^m g)\,d\mu$ for all $m \in \mathbb{N}$. -/
theorem integral_mul_glauberScan_iterate_nonneg {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] (hπ : IsBoundaryOnlySiteKernel π)
    {μ : Measure (∀ k, Ξ k)} [IsFiniteMeasure μ] (hDLR : IsSiteDLRCompatible π μ)
    {g : (∀ k, Ξ k) → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ξ, |g ξ| ≤ B) (m : ℕ) :
    0 ≤ ∫ ξ, g ξ * (glauberScan π)^[m] g ξ ∂μ := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← integral_mul_glauberScan_iterate_eq hπ hDLR hg hB k k]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  · rw [show 2 * k + 1 = k + (k + 1) by omega,
      ← integral_mul_glauberScan_iterate_eq hπ hDLR hg hB k (k + 1)]
    simp_rw [Function.iterate_succ_apply' (glauberScan π) k]
    exact integral_mul_glauberScan_nonneg hπ hDLR (measurable_glauberScan_iterate π hg k)
      (abs_glauberScan_iterate_le π hB k)

/-- **Cauchy–Schwarz spectral-radius bound for `glauberScan`**: for every bounded measurable
mean-zero observable $g$, $\int g (P g)\,d\mu \le \rho(M(\pi)) \int g^2\,d\mu$. -/
theorem integral_mul_glauberScan_le_perronRoot_mul [DecidableEq I] [Nonempty I]
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) {μ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) {g : (∀ k, Ξ k) → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ ξ, |g ξ| ≤ B) (hmean : ∫ ξ, g ξ ∂μ = 0) :
    ∫ ξ, g ξ * glauberScan π g ξ ∂μ ≤
      Matrix.perronRoot (glauberOscMatrix π) * ∫ ξ, g ξ ^ 2 ∂μ := by
  let a : ℕ → ℝ := fun m ↦ ∫ ξ, g ξ * (glauberScan π)^[m] g ξ ∂μ
  have ha0_eq : a 0 = ∫ ξ, g ξ ^ 2 ∂μ := by simp [a, sq]
  have ha1_eq : a 1 = ∫ ξ, g ξ * glauberScan π g ξ ∂μ := rfl
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦ integral_mul_glauberScan_iterate_nonneg hπ hDLR hg hB m
  have ha_even : ∀ n, a (2 * n) = ∫ ξ, ((glauberScan π)^[n] g ξ) ^ 2 ∂μ := fun n ↦ by
    dsimp only [a]; rw [two_mul, ← integral_mul_glauberScan_iterate_eq hπ hDLR hg hB n n]
    simp_rw [sq]
  have hcs : ∀ m, (a m) ^ 2 ≤ a 0 * a (2 * m) := fun m ↦ by
    rw [ha0_eq, ha_even m]
    exact sq_integral_mul_le_mul_integral_sq μ hg (measurable_glauberScan_iterate π hg m) hB
      (abs_glauberScan_iterate_le π hB m)
  have hpow : ∀ k : ℕ, (a 1) ^ (2 ^ k) ≤ (a 0) ^ (2 ^ k - 1) * a (2 ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsq : ((a 1) ^ (2 ^ k)) ^ 2 ≤ ((a 0) ^ (2 ^ k - 1) * a (2 ^ k)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (ha_nn 1) _) ih 2
      have h1 : (a 1) ^ (2 ^ (k + 1)) = ((a 1) ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      have h2 : ((a 0) ^ (2 ^ k - 1) * a (2 ^ k)) ^ 2 =
          (a 0) ^ (2 * (2 ^ k - 1)) * (a (2 ^ k)) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
      have h3 : (a 0) ^ (2 * (2 ^ k - 1)) * (a (2 ^ k)) ^ 2 ≤
          (a 0) ^ (2 * (2 ^ k - 1)) * (a 0 * a (2 * 2 ^ k)) :=
        mul_le_mul_of_nonneg_left (hcs (2 ^ k)) (pow_nonneg (ha_nn 0) _)
      have hexp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
        have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega
      rw [h1]
      refine hsq.trans ((h2.le.trans h3).trans_eq ?_)
      rw [← mul_assoc, ← pow_succ, hexp, pow_succ']
  rw [← ha1_eq, ← ha0_eq]
  rcases eq_or_lt_of_le (ha_nn 0) with ha0_zero | ha0_pos
  · have h1sq : (a 1) ^ 2 ≤ 0 := by simpa [← ha0_zero] using hcs 1
    have h1z : a 1 = 0 := sq_eq_zero_iff.mp (le_antisymm h1sq (sq_nonneg _))
    rw [← ha0_zero, h1z, mul_zero]
  · have hdiv : a 1 / a 0 ≤ Matrix.perronRoot (glauberOscMatrix π) := by
      refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
      obtain ⟨C, hCpos, ρ, ⟨hρ_pos, hρ_lt⟩, hC⟩ :=
        Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
      set r := a 1 / a 0
      set K := 2 * |B| * (Fintype.card I : ℝ) ^ 2 * C
      have ha_bd : ∀ m : ℕ, a (2 ^ (m + 1)) ≤ K ^ 2 * ρ ^ (2 ^ (m + 1)) := fun m ↦ by
        rw [pow_succ', ha_even (2 ^ m)]
        have hpt : ∀ ξ, ((glauberScan π)^[2 ^ m] g ξ) ^ 2 ≤ K ^ 2 * ρ ^ (2 * 2 ^ m) := fun ξ ↦ by
          have hB0 : 0 ≤ B := (abs_nonneg (g ξ)).trans (hB ξ)
          have h1 := abs_glauberScan_iterate_le_of_integral_eq_zero hπ hDLR hg hB hmean (2 ^ m) ξ
          have hsum : ∑ j : I, ∑ l : I, |(glauberOscMatrix π ^ (2 ^ m)) j l| ≤
              (Fintype.card I : ℝ) ^ 2 * (C * ρ ^ (2 ^ m)) :=
            (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hC (2 ^ m) j l).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc])
          have habs : |(glauberScan π)^[2 ^ m] g ξ| ≤ K * ρ ^ (2 ^ m) := by
            refine h1.trans ((mul_le_mul_of_nonneg_left hsum (by linarith)).trans_eq ?_)
            simp [K, abs_of_nonneg hB0]; ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs, mul_pow, ← pow_mul, mul_comm (2 ^ m) 2] at hsq
        have hint : Integrable (fun ξ ↦ ((glauberScan π)^[2 ^ m] g ξ) ^ 2) μ :=
          integrable_of_abs_le_bound μ ((measurable_glauberScan_iterate π hg (2 ^ m)).pow_const 2)
            fun ξ ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
                (abs_glauberScan_iterate_le π hB (2 ^ m) ξ) 2
        calc
          ∫ ξ, ((glauberScan π)^[2 ^ m] g ξ) ^ 2 ∂μ
              ≤ ∫ _ξ, K ^ 2 * ρ ^ (2 * 2 ^ m) ∂μ :=
                integral_mono hint (integrable_const _) hpt
          _ = K ^ 2 * ρ ^ (2 * 2 ^ m) := by simp
      have hratio : ∀ m : ℕ, (r / ρ) ^ (2 ^ (m + 1)) ≤ K ^ 2 / a 0 := fun m ↦ by
        have hstep := (hpow (m + 1)).trans
          (mul_le_mul_of_nonneg_left (ha_bd m) (pow_nonneg ha0_pos.le _))
        have hden : 0 < (a 0) ^ (2 ^ (m + 1)) * ρ ^ (2 ^ (m + 1)) :=
          mul_pos (pow_pos ha0_pos _) (pow_pos hρ_pos _)
        have hpow_split : (a 0) ^ (2 ^ (m + 1)) = (a 0) ^ (2 ^ (m + 1) - 1) * a 0 := by
          have hk : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [div_pow, div_pow, div_div, div_le_div_iff₀ hden ha0_pos]
        calc
          (a 1) ^ (2 ^ (m + 1)) * a 0
              ≤ (a 0) ^ (2 ^ (m + 1) - 1) * (K ^ 2 * ρ ^ (2 ^ (m + 1))) * a 0 :=
                mul_le_mul_of_nonneg_right hstep ha0_pos.le
          _ = K ^ 2 * ((a 0) ^ (2 ^ (m + 1)) * ρ ^ (2 ^ (m + 1))) := by
                rw [hpow_split]; ring
      have hr_le_ρ : r ≤ ρ := by
        by_contra hgt; push Not at hgt
        have h1lt : 1 < r / ρ := (one_lt_div hρ_pos).mpr hgt
        have hδ : 0 < r / ρ - 1 := sub_pos.mpr h1lt
        obtain ⟨m, hm⟩ := exists_nat_gt ((K ^ 2 / a 0) / (r / ρ - 1))
        have hbern : 1 + (2 ^ (m + 1) : ℝ) * (r / ρ - 1) ≤ (r / ρ) ^ (2 ^ (m + 1)) := by
          have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r / ρ - 1) (2 ^ (m + 1))
          simpa [add_sub_cancel] using h
        have hm_le : (m : ℝ) ≤ (2 ^ (m + 1) : ℝ) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := m)).le.trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
        have hbig : K ^ 2 / a 0 < (m : ℝ) * (r / ρ - 1) := (div_lt_iff₀ hδ).mp hm
        have hbig2 : (m : ℝ) * (r / ρ - 1) ≤ (2 ^ (m + 1) : ℝ) * (r / ρ - 1) :=
          mul_le_mul_of_nonneg_right hm_le hδ.le
        linarith [hratio m]
      exact hr_le_ρ.trans hρ_lt.le
    exact (div_le_iff₀ ha0_pos).mp hdiv

end CauchySchwarzPowerTrick

/-! ### General measurable-space Dobrushin–Wu conditional variance tensorization -/

section MainTheorems
variable {I : Type u} [Fintype I] [DecidableEq I] {Ξ : I → Type v} [∀ i, MeasurableSpace (Ξ i)]

omit [Fintype I] [DecidableEq I] in
private lemma variance_eq_zero_of_isEmpty [IsEmpty I] (μ : Measure (∀ k, Ξ k))
    [IsProbabilityMeasure μ] (f : (∀ k, Ξ k) → ℝ) : variance f μ = 0 := by
  have hconst : f = fun _ ↦ f isEmptyElim := funext fun ξ ↦ congrArg f (Subsingleton.elim _ _)
  rw [hconst, variance_eq_integral measurable_const.aemeasurable]; simp

/-- **General Measurable-Space Dobrushin–Wu Conditional Variance Tensorization**
(L. Wu, *Ann. Probab.* **34** (2006), no. 5, 1960–1989, Theorem 2.1, eq. (2.4)):
for any finite index set $I$, arbitrary measurable single-site spaces $(\Xi_i)_{i \in I}$,
boundary-only Markov site specification $\pi$, DLR-compatible probability measure $\mu$, and
bounded measurable observable $f$,
$$(1 - \rho(C(\pi)))\,\mathrm{Var}_\mu(f) \le \sum_{i \in I} \int \mathrm{Var}_i f\,d\mu.$$ -/
theorem dobrushin_variance_le_of_kernel
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) (μ : Measure (∀ k, Ξ k)) [IsProbabilityMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f)
    (hbd : ∃ B : ℝ, ∀ ξ, |f ξ| ≤ B) :
    (1 - Matrix.perronRoot (dobrushinKernelMatrix π)) * variance f μ ≤
      ∑ i : I, ∫ ξ, siteCondVar π i f ξ ∂μ := by
  rcases isEmpty_or_nonempty I with hI | hI
  · rw [variance_eq_zero_of_isEmpty μ f, mul_zero]; simp
  · obtain ⟨B, hB⟩ := hbd
    let m : ℝ := ∫ ξ, f ξ ∂μ
    let g : (∀ k, Ξ k) → ℝ := fun ξ ↦ f ξ - m
    have hg_meas : Measurable g := hf.sub_const m
    have hg_bd : ∀ ξ, |g ξ| ≤ B + |m| := fun ξ ↦ by linarith [abs_sub (f ξ) m, hB ξ]
    have hg_mean : ∫ ξ, g ξ ∂μ = 0 := by
      have hint : Integrable f μ := integrable_of_abs_le_bound μ hf hB
      simp [g, m, integral_sub hint (integrable_const m)]
    have hvar : variance f μ = ∫ ξ, g ξ ^ 2 ∂μ := by
      rw [← variance_sub_const hf.aestronglyMeasurable m]
      exact variance_of_integral_eq_zero hg_meas.aemeasurable hg_mean
    have hcv : ∀ i : I, ∫ ξ, siteCondVar π i f ξ ∂μ = ∫ ξ, siteCondVar π i g ξ ∂μ := fun i ↦
      integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
        (siteCondVar_sub_const π i hf m ξ).symm)
    have hsum : ∑ i : I, ∫ ξ, siteCondVar π i f ξ ∂μ =
        (Fintype.card I : ℝ) * (∫ ξ, g ξ ^ 2 ∂μ - ∫ ξ, g ξ * glauberScan π g ξ ∂μ) := by
      simp_rw [hcv]; exact sum_integral_siteCondVar_eq hπ hDLR hg_meas hg_bd
    have hspec := integral_mul_glauberScan_le_perronRoot_mul hπ hDLR hg_meas hg_bd hg_mean
    rw [perronRoot_glauberOscMatrix π] at hspec
    have hpos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    rw [hvar, hsum]
    have hstep :
        (1 - Matrix.perronRoot (dobrushinKernelMatrix π)) / (Fintype.card I : ℝ) *
            ∫ ξ, g ξ ^ 2 ∂μ ≤
          ∫ ξ, g ξ ^ 2 ∂μ - ∫ ξ, g ξ * glauberScan π g ξ ∂μ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hpos.le
    have hsimp :
        (Fintype.card I : ℝ) *
            ((1 - Matrix.perronRoot (dobrushinKernelMatrix π)) / (Fintype.card I : ℝ) *
              ∫ ξ, g ξ ^ 2 ∂μ) =
          (1 - Matrix.perronRoot (dobrushinKernelMatrix π)) * ∫ ξ, g ξ ^ 2 ∂μ := by
      field_simp [hpos.ne']
    linarith

/-- Division form of Dobrushin–Wu conditional variance tensorization when $\rho(C(\pi)) < 1$. -/
theorem variance_le_div_one_sub_perronRoot
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) (μ : Measure (∀ k, Ξ k)) [IsProbabilityMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) (hρ : Matrix.perronRoot (dobrushinKernelMatrix π) < 1)
    {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) (hbd : ∃ B : ℝ, ∀ ξ, |f ξ| ≤ B) :
    variance f μ ≤
      (∑ i : I, ∫ ξ, siteCondVar π i f ξ ∂μ) /
        (1 - Matrix.perronRoot (dobrushinKernelMatrix π)) := by
  have hpos : 0 < 1 - Matrix.perronRoot (dobrushinKernelMatrix π) := sub_pos.mpr hρ
  rw [le_div_iff₀' hpos]; exact dobrushin_variance_le_of_kernel π hπ μ hDLR hf hbd

/-- Row-sum upper bound on the Perron root of `dobrushinKernelMatrix`. -/
theorem perronRoot_dobrushinKernelMatrix_le_of_row_sum [Nonempty I]
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) {κ : ℝ}
    (hrow : ∀ i : I, ∑ j : I, dobrushinKernelMatrix π i j ≤ κ) :
    Matrix.perronRoot (dobrushinKernelMatrix π) ≤ κ :=
  perronRoot_le_of_row_sum_le (dobrushinKernelMatrix_nonneg π) hrow

/-- Row-sum Dobrushin–Wu variance tensorization: if every row sum of `dobrushinKernelMatrix π` is
at most $\kappa < 1$, then
$\mathrm{Var}_\mu(f) \le (1 - \kappa)^{-1} \sum_{i \in I} \int \mathrm{Var}_i f\,d\mu$. -/
theorem variance_le_of_dobrushinKernelMatrix_row_sum
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) (μ : Measure (∀ k, Ξ k)) [IsProbabilityMeasure μ]
    (hDLR : IsSiteDLRCompatible π μ) {κ : ℝ} (hκ : κ < 1)
    (hrow : ∀ i : I, ∑ j : I, dobrushinKernelMatrix π i j ≤ κ)
    {f : (∀ k, Ξ k) → ℝ} (hf : Measurable f) (hbd : ∃ B : ℝ, ∀ ξ, |f ξ| ≤ B) :
    variance f μ ≤ (1 - κ)⁻¹ * ∑ i : I, ∫ ξ, siteCondVar π i f ξ ∂μ := by
  have hpos : 0 < 1 - κ := sub_pos.mpr hκ
  rcases isEmpty_or_nonempty I with hI | hI
  · rw [variance_eq_zero_of_isEmpty μ f]; simp
  · have hρ : Matrix.perronRoot (dobrushinKernelMatrix π) ≤ κ :=
      perronRoot_dobrushinKernelMatrix_le_of_row_sum π hrow
    have h1 : (1 - κ) * variance f μ ≤
        (1 - Matrix.perronRoot (dobrushinKernelMatrix π)) * variance f μ :=
      mul_le_mul_of_nonneg_right (by linarith) (variance_nonneg f μ)
    have h2 := h1.trans (dobrushin_variance_le_of_kernel π hπ μ hDLR hf hbd)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
    simpa [inv_mul_cancel_left₀ hpos.ne'] using h3

end MainTheorems

/-! ### Exact sharpness on a coupled two-site system -/

section SharpnessWitness

private noncomputable def ferroBoolMeasure (b : Bool) : Measure Bool :=
  if b then
    ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false
  else
    ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false

private lemma isProb_ferroBoolMeasure (b : Bool) : IsProbabilityMeasure (ferroBoolMeasure b) := by
  refine ⟨?_⟩
  cases b <;>
    simp only [ferroBoolMeasure, ↓reduceIte, Bool.false_eq_true, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one] <;>
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num

private lemma integral_ferroBoolMeasure (b : Bool) (h : Bool → ℝ) :
    ∫ u, h u ∂(ferroBoolMeasure b) =
      if b then (3 / 4 : ℝ) * h true + (1 / 4 : ℝ) * h false
      else (1 / 4 : ℝ) * h true + (3 / 4 : ℝ) * h false := by
  have hi : ∀ (c : ℝ) (x : Bool), Integrable h (ENNReal.ofReal c • Measure.dirac x) := fun c x ↦
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  cases b
  · simp only [ferroBoolMeasure, Bool.false_eq_true, ↓reduceIte]
    rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  · simp only [ferroBoolMeasure, ↓reduceIte]
    rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]

private lemma probTvDist_ferroBoolMeasure :
    probTvDist (ferroBoolMeasure true) (ferroBoolMeasure false) = 1 / 2 := by
  classical
  have := isProb_ferroBoolMeasure true
  have := isProb_ferroBoolMeasure false
  have hreal : ∀ (b : Bool) (S : Set Bool),
      (ferroBoolMeasure b).real S =
        (if b then (3 / 4 : ℝ) else 1 / 4) * (if true ∈ S then 1 else 0) +
        (if b then (1 / 4 : ℝ) else 3 / 4) * (if false ∈ S then 1 else 0) := fun b S ↦ by
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    have hne : ∀ (c : ℝ) (x : Bool), (ENNReal.ofReal c • Measure.dirac x) S ≠ ∞ := fun c x ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases hx : x ∈ S <;> simp [hx])
    cases b <;>
      (simp only [ferroBoolMeasure, ↓reduceIte, Bool.false_eq_true, measureReal_def,
        FunLike.coe_add, Pi.add_apply];
       rw [ENNReal.toReal_add (hne _ _) (hne _ _)];
       simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
         ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
         ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)];
       by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;> simp [ht, hf])
  refine le_antisymm ?_ ?_
  · rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun S ↦ ?_
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    rw [ciSup_pos hS, hreal true S, hreal false S]
    by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;> simp [ht, hf] <;> norm_num
  · have h := abs_measureReal_sub_le_probTvDist (ferroBoolMeasure true) (ferroBoolMeasure false)
      (MeasurableSet.singleton true)
    rw [hreal true {true}, hreal false {true}] at h; norm_num at h; exact h

private noncomputable def ferroPairKernel (i : Fin 2) : Kernel (Fin 2 → Bool) Bool :=
  Kernel.mk (fun ξ ↦ ferroBoolMeasure (ξ (1 - i))) Measurable.of_discrete

private noncomputable def ferroPairMeasure : Measure (Fin 2 → Bool) :=
  (ENNReal.ofReal (3 / 8) • Measure.dirac ![false, false] +
    ENNReal.ofReal (1 / 8) • Measure.dirac ![false, true]) +
  (ENNReal.ofReal (1 / 8) • Measure.dirac ![true, false] +
    ENNReal.ofReal (3 / 8) • Measure.dirac ![true, true])

private lemma isProb_ferroPairMeasure : IsProbabilityMeasure ferroPairMeasure := by
  refine ⟨?_⟩
  simp only [ferroPairMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_ferroPairMeasure (h : (Fin 2 → Bool) → ℝ) :
    ∫ ξ, h ξ ∂ferroPairMeasure =
      (3 / 8 : ℝ) * h ![false, false] + (1 / 8 : ℝ) * h ![false, true] +
      (1 / 8 : ℝ) * h ![true, false] + (3 / 8 : ℝ) * h ![true, true] := by
  have hi : ∀ (c : ℝ) (z : Fin 2 → Bool), Integrable h (ENNReal.ofReal c • Measure.dirac z) :=
    fun c z ↦ Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  rw [ferroPairMeasure, integral_add_measure ((hi _ _).add_measure (hi _ _))
    ((hi _ _).add_measure (hi _ _)), integral_add_measure (hi _ _) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 8),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  ring

private lemma updateCoord_fin2_zero (a b c : Bool) :
    updateCoord (![a, b] : Fin 2 → Bool) 0 c = ![c, b] := by
  ext k; fin_cases k <;> simp [updateCoord_def]

private lemma updateCoord_fin2_one (a b c : Bool) :
    updateCoord (![a, b] : Fin 2 → Bool) 1 c = ![a, c] := by
  ext k; fin_cases k <;> simp [updateCoord_def]

/-- **Non-vacuity and exact sharpness witness**: on the coupled ferromagnetic two-spin system on
`Fin 2 → Bool`, the single-site Markov kernel family is boundary-only and DLR-compatible with
`ferroPairMeasure`, has discrete 1-Wasserstein distance $1/2$ between conditional laws, satisfies
$0 < \rho(C(\pi)) = 1/2 < 1$, and the total magnetization observable $f(\xi) = \sigma(\xi_0) +
\sigma(\xi_1)$ has $\mathrm{Var}_\mu(f) = 3 > 0$ and attains exact equality in
`dobrushin_variance_le_of_kernel`. -/
theorem exists_sharp_dobrushin_variance_witness :
    ∃ (π : ∀ _ : Fin 2, Kernel (Fin 2 → Bool) Bool) (μ : Measure (Fin 2 → Bool))
      (f : (Fin 2 → Bool) → ℝ),
      (∀ i, IsMarkovKernel (π i)) ∧ IsBoundaryOnlySiteKernel π ∧
        IsProbabilityMeasure μ ∧ IsSiteDLRCompatible π μ ∧
        Measurable f ∧ (∃ B : ℝ, ∀ ξ, |f ξ| ≤ B) ∧
        wassersteinDiscrete (π 0 ![false, true]) (π 0 ![false, false]) = 1 / 2 ∧
        Matrix.perronRoot (dobrushinKernelMatrix π) = 1 / 2 ∧
        variance f μ = 3 ∧
        (1 - Matrix.perronRoot (dobrushinKernelMatrix π)) * variance f μ =
          ∑ i : Fin 2, ∫ ξ, siteCondVar π i f ξ ∂μ := by
  let f : (Fin 2 → Bool) → ℝ := fun ξ ↦ (if ξ 0 then 1 else -1) + (if ξ 1 then 1 else -1)
  have hmark : ∀ i, IsMarkovKernel (ferroPairKernel i) := fun i ↦
    ⟨fun ξ ↦ isProb_ferroBoolMeasure (ξ (1 - i))⟩
  have hbdry : IsBoundaryOnlySiteKernel ferroPairKernel := fun i η ζ heq ↦ by
    have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    change ferroBoolMeasure (η (1 - i)) = ferroBoolMeasure (ζ (1 - i))
    rw [heq (1 - i) hne]
  have hprob : IsProbabilityMeasure ferroPairMeasure := isProb_ferroPairMeasure
  have hDLR : IsSiteDLRCompatible ferroPairKernel ferroPairMeasure := by
    rw [isSiteDLRCompatible_iff]
    intro i g _ _
    rw [integral_ferroPairMeasure, integral_ferroPairMeasure]
    simp only [siteCondExp_apply, ferroPairKernel, Kernel.coe_mk, integral_ferroBoolMeasure]
    fin_cases i
    · simp only [Fin.zero_eta, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        updateCoord_fin2_zero, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [Fin.mk_one, sub_self, Matrix.cons_val_zero, updateCoord_fin2_one,
        Bool.false_eq_true, ↓reduceIte]; ring
  have hwass :
      wassersteinDiscrete (ferroPairKernel 0 ![false, true]) (ferroPairKernel 0 ![false, false]) =
        1 / 2 := by
    have := hmark 0
    rw [wassersteinDiscrete_eq_probTvDist]
    simpa [ferroPairKernel] using probTvDist_ferroBoolMeasure
  have hoff : ∀ {i j : Fin 2}, i ≠ j → dobrushinKernelMatrix ferroPairKernel i j = 1 / 2 := by
    intro i j hij
    have := hmark i
    have hji : 1 - i = j := by fin_cases i <;> fin_cases j <;> simp_all
    rw [dobrushinKernelMatrix_of_ne ferroPairKernel hij, dobrushinEntry_def]
    refine le_antisymm ?_ ?_
    · refine dobrushinEntryOn_le_of_forall (by norm_num) fun η _ ζ _ _ ↦ ?_
      change probTvDist (ferroBoolMeasure (η (1 - i))) (ferroBoolMeasure (ζ (1 - i))) ≤ 1 / 2
      cases η (1 - i) <;> cases ζ (1 - i)
      · simp
      · rw [probTvDist_comm, probTvDist_ferroBoolMeasure]
      · rw [probTvDist_ferroBoolMeasure]
      · simp
    · let η : Fin 2 → Bool := fun _ ↦ true
      let ζ : Fin 2 → Bool := updateCoord η j false
      have heq : ∀ k, k ≠ j → η k = ζ k := fun k hk ↦ (updateCoord_of_ne hk).symm
      have hle := probTvDist_le_dobrushinEntry ferroPairKernel i j heq
      have hη : η (1 - i) = true := rfl
      have hζ : ζ (1 - i) = false := by simp [ζ, hji]
      change probTvDist (ferroBoolMeasure (η (1 - i))) (ferroBoolMeasure (ζ (1 - i))) ≤ _ at hle
      rw [hη, hζ, probTvDist_ferroBoolMeasure] at hle; exact hle
  have hperron : Matrix.perronRoot (dobrushinKernelMatrix ferroPairKernel) = 1 / 2 := by
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, dobrushinKernelMatrix ferroPairKernel i j = 1 / 2 := by
      intro i; rw [Fin.sum_univ_two]
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · rw [dobrushinKernelMatrix_diag, hoff (by decide)]; norm_num
      · rw [hoff (by decide), dobrushinKernelMatrix_diag]; norm_num
    exact le_antisymm
      (perronRoot_le_of_row_sum_le (dobrushinKernelMatrix_nonneg ferroPairKernel)
        fun i ↦ (hrow i).le)
      (Matrix.le_perronRoot_of_le_rowSum (dobrushinKernelMatrix_nonneg ferroPairKernel)
        (by norm_num) fun i ↦ (hrow i).ge)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hf_bd : ∀ ξ, |f ξ| ≤ 2 := fun ξ ↦ by dsimp [f]; cases ξ 0 <;> cases ξ 1 <;> norm_num
  have hvar : variance f ferroPairMeasure = 3 := by
    have hmem : MemLp f 2 ferroPairMeasure := memLp_two_of_abs_le_bound _ hf_meas hf_bd
    rw [variance_eq_sub hmem]
    change (∫ ξ, f ξ ^ 2 ∂ferroPairMeasure) - (∫ ξ, f ξ ∂ferroPairMeasure) ^ 2 = 3
    rw [integral_ferroPairMeasure, integral_ferroPairMeasure]; norm_num [f]
  have hsum_cv : ∑ i : Fin 2, ∫ ξ, siteCondVar ferroPairKernel i f ξ ∂ferroPairMeasure = 3 / 2 := by
    rw [Fin.sum_univ_two]
    have hev : ∀ i : Fin 2, ∫ ξ, siteCondVar ferroPairKernel i f ξ ∂ferroPairMeasure = 3 / 4 := by
      intro i
      rw [integral_siteCondVar_eq_sub i hDLR hf_meas hf_bd, integral_ferroPairMeasure,
        integral_ferroPairMeasure]
      simp only [siteCondExp_apply, ferroPairKernel, Kernel.coe_mk, integral_ferroBoolMeasure]
      fin_cases i
      · norm_num [f, updateCoord_fin2_zero]
      · norm_num [f, updateCoord_fin2_one]
    rw [hev 0, hev 1]; norm_num
  refine ⟨ferroPairKernel, ferroPairMeasure, f, hmark, hbdry, hprob, hDLR, hf_meas, ⟨2, hf_bd⟩,
    hwass, hperron, hvar, ?_⟩
  rw [hperron, hvar, hsum_cv]; norm_num

end SharpnessWitness

end ProbabilityTheory
