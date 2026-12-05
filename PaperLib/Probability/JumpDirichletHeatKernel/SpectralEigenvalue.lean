module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.SubMarkovKernel

/-!
# Dirichlet Boundary Decay Weights, Principal Eigenvalue, and Intrinsic Ultracontractivity

Under standard Lean axioms, spectral and boundary-decay infrastructure for killed jump heat
kernels on open domains:
small-time and global Dirichlet boundary decay weights
(`ProbabilityTheory.dirichletBoundaryFactor`, `ProbabilityTheory.globalDirichletBoundaryFactor`),
the principal Dirichlet spectral decay rate (`ProbabilityTheory.principalDirichletEigenvalue`)
extracted from the diagonal heat trace, large-time boundary-weighted spectral bounds
(`ProbabilityTheory.SatisfiesLargeTimeSpectralBounds`), and general intrinsic ultracontractivity
(`ProbabilityTheory.SatisfiesIntrinsicUltracontractivity`), together with threshold comparability
inequalities, rank-one model realizations, two-sided exponential trace and survival-probability
bounds, exact spectral limit identifications, and domain/survival eigenvalue comparisons.

## Main declarations

* `ProbabilityTheory.dirichletBoundaryFactor`,
  `ProbabilityTheory.globalDirichletBoundaryFactor`,
  `ProbabilityTheory.measurable_dirichletBoundaryFactor`,
  `ProbabilityTheory.dirichletBoundaryFactor_nonneg`,
  `ProbabilityTheory.dirichletBoundaryFactor_le_one`,
  `ProbabilityTheory.mul_dirichletBoundaryFactor_self_le`,
  `ProbabilityTheory.dirichletBoundaryFactor_pos`,
  `ProbabilityTheory.dirichletBoundaryFactor_mono_domain`,
  `ProbabilityTheory.dirichletBoundaryFactor_le_globalDirichletBoundaryFactor`,
  `ProbabilityTheory.globalDirichletBoundaryFactor_nonneg`,
  `ProbabilityTheory.globalDirichletBoundaryFactor_le_one`,
  `ProbabilityTheory.globalDirichletBoundaryFactor_of_le_one`,
  `ProbabilityTheory.globalDirichletBoundaryFactor_of_one_le`,
  `ProbabilityTheory.rpow_min_one_boundaryDist_le_globalDirichletBoundaryFactor`,
  `ProbabilityTheory.mul_globalDirichletBoundaryFactor_le_of_mem_Ioc`,
  `ProbabilityTheory.globalDirichletBoundaryFactor_le_mul_of_ge`,
  `ProbabilityTheory.dirichletBoundaryFactor_le_mul_globalDirichletBoundaryFactor`,
  `ProbabilityTheory.dirichletBoundaryFactor_le_rpow_boundaryDist`,
  `ProbabilityTheory.mul_rpow_boundaryDist_le_dirichletBoundaryFactor_of_subset_ball`,
  `ProbabilityTheory.smallTime_boundaryFactor_prod_lower`,
  `ProbabilityTheory.smallTime_boundaryFactor_prod_upper`: small-time and global Dirichlet
  boundary decay weights, measurability, domain monotonicity, and threshold comparability bounds.
* `ProbabilityTheory.principalDirichletEigenvalue`,
  `ProbabilityTheory.SatisfiesLargeTimeSpectralBounds`,
  `ProbabilityTheory.spectralModelKernel`,
  `ProbabilityTheory.satisfiesLargeTimeSpectralBounds_spectralModelKernel`,
  `ProbabilityTheory.exists_satisfiesLargeTimeSpectralBounds`,
  `ProbabilityTheory.not_satisfiesLargeTimeSpectralBounds_zero`,
  `ProbabilityTheory.exists_not_satisfiesLargeTimeSpectralBounds`,
  `ProbabilityTheory.SatisfiesLargeTimeSpectralBounds.exists_trace_bounds`,
  `ProbabilityTheory.SatisfiesLargeTimeSpectralBounds.tendsto_neg_log_trace_div`,
  `ProbabilityTheory.SatisfiesLargeTimeSpectralBounds.principalDirichletEigenvalue_eq`,
  `ProbabilityTheory.principalDirichletEigenvalue_anti_domain`: principal spectral decay rate,
  large-time spectral bounds, rank-one witnesses, exact trace identification, and domain
  antitonicity.
* `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity`,
  `ProbabilityTheory.SatisfiesLargeTimeSpectralBounds.satisfiesIntrinsicUltracontractivity`,
  `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity.exists_trace_bounds`,
  `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity.tendsto_neg_log_trace_div`,
  `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity.principalDirichletEigenvalue_eq`,
  `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity.exists_survivalProb_bounds`,
  `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity.tendsto_neg_log_survivalProb_div`,
  `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity.tendsto_neg_log_survivalProb_eigenvalue`,
  `ProbabilityTheory.principalDirichletEigenvalue_le_of_survivalProb_le`,
  `ProbabilityTheory.exists_satisfiesIntrinsicUltracontractivity`,
  `ProbabilityTheory.not_satisfiesIntrinsicUltracontractivity_zero`,
  `ProbabilityTheory.exists_not_satisfiesIntrinsicUltracontractivity`: intrinsic
  ultracontractivity, trace and survival-probability exponential sandwiches, spectral limit
  identifications, survival-rate eigenvalue comparison, and nontrivial witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Dirichlet Boundary Decay Weights -/

section BoundaryFactors

variable {E : Type*} [PseudoMetricSpace E]

/-- Small-time Dirichlet boundary decay factor
$(1 \wedge \delta_D(x) / t^{1/\alpha})^{\alpha / 2}$ for $t > 0$ (and $0$ for $t \le 0$). -/
noncomputable def dirichletBoundaryFactor (α : ℝ) (D : Set E) (t : ℝ) (x : E) : ℝ :=
  if 0 < t then (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) else 0

/-- Definitional unfolding of `ProbabilityTheory.dirichletBoundaryFactor`. -/
lemma dirichletBoundaryFactor_def (α : ℝ) (D : Set E) (t : ℝ) (x : E) :
    dirichletBoundaryFactor α D t x =
      if 0 < t then (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) else 0 := rfl

/-- Evaluation of `ProbabilityTheory.dirichletBoundaryFactor` at positive time $t > 0$. -/
@[simp, grind =]
lemma dirichletBoundaryFactor_of_pos (α : ℝ) (D : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    dirichletBoundaryFactor α D t x = (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) := by
  simp [dirichletBoundaryFactor_def, ht]

/-- Vanishing of `ProbabilityTheory.dirichletBoundaryFactor` at nonpositive time $t \le 0$. -/
@[simp, grind =]
lemma dirichletBoundaryFactor_of_nonpos (α : ℝ) (D : Set E) {t : ℝ} (ht : t ≤ 0) (x : E) :
    dirichletBoundaryFactor α D t x = 0 := by
  simp [dirichletBoundaryFactor_def, not_lt.mpr ht]

/-- Global Dirichlet boundary decay factor
$(1 \wedge \delta_D(x) / (1 \wedge t^{1/\alpha}))^{\alpha / 2}$ for $t > 0$ (and $0$ for
$t \le 0$). -/
noncomputable def globalDirichletBoundaryFactor (α : ℝ) (D : Set E) (t : ℝ) (x : E) : ℝ :=
  if 0 < t then (min 1 (boundaryDist D x / min 1 (t ^ α⁻¹))) ^ (α / 2) else 0

/-- Definitional unfolding of `ProbabilityTheory.globalDirichletBoundaryFactor`. -/
lemma globalDirichletBoundaryFactor_def (α : ℝ) (D : Set E) (t : ℝ) (x : E) :
    globalDirichletBoundaryFactor α D t x =
      if 0 < t then (min 1 (boundaryDist D x / min 1 (t ^ α⁻¹))) ^ (α / 2) else 0 := rfl

/-- Evaluation of `ProbabilityTheory.globalDirichletBoundaryFactor` at positive time $t > 0$. -/
@[simp, grind =]
lemma globalDirichletBoundaryFactor_of_pos (α : ℝ) (D : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    globalDirichletBoundaryFactor α D t x =
      (min 1 (boundaryDist D x / min 1 (t ^ α⁻¹))) ^ (α / 2) := by
  simp [globalDirichletBoundaryFactor_def, ht]

/-- Vanishing of `ProbabilityTheory.globalDirichletBoundaryFactor` at nonpositive time
$t \le 0$. -/
@[simp, grind =]
lemma globalDirichletBoundaryFactor_of_nonpos (α : ℝ) (D : Set E) {t : ℝ} (ht : t ≤ 0) (x : E) :
    globalDirichletBoundaryFactor α D t x = 0 := by
  simp [globalDirichletBoundaryFactor_def, not_lt.mpr ht]

/-- Spatial Borel measurability of $x \mapsto w_D^{\mathrm{sm}}(\alpha, t, x)$. -/
theorem measurable_dirichletBoundaryFactor [MeasurableSpace E] [OpensMeasurableSpace E]
    (α : ℝ) (D : Set E) (t : ℝ) : Measurable (dirichletBoundaryFactor α D t) := by
  by_cases ht : 0 < t
  · have hfn : dirichletBoundaryFactor α D t =
        fun x ↦ (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) := by
      ext x; exact dirichletBoundaryFactor_of_pos α D ht x
    rw [hfn]
    have hcont : Continuous (fun x : E ↦ min 1 (boundaryDist D x / t ^ α⁻¹)) :=
      continuous_const.min ((continuous_boundaryDist D).div_const _)
    exact hcont.measurable.pow_const (α / 2)
  · have hfn : dirichletBoundaryFactor α D t = 0 := by
      ext x; exact dirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht) x
    rw [hfn]; exact measurable_const

/-- Spatial Borel measurability of $x \mapsto w_D^{\mathrm{gl}}(\alpha, t, x)$. -/
theorem measurable_globalDirichletBoundaryFactor [MeasurableSpace E] [OpensMeasurableSpace E]
    (α : ℝ) (D : Set E) (t : ℝ) : Measurable (globalDirichletBoundaryFactor α D t) := by
  by_cases ht : 0 < t
  · have hfn : globalDirichletBoundaryFactor α D t =
        fun x ↦ (min 1 (boundaryDist D x / min 1 (t ^ α⁻¹))) ^ (α / 2) := by
      ext x; exact globalDirichletBoundaryFactor_of_pos α D ht x
    rw [hfn]
    have hcont : Continuous (fun x : E ↦ min 1 (boundaryDist D x / min 1 (t ^ α⁻¹))) :=
      continuous_const.min ((continuous_boundaryDist D).div_const _)
    exact hcont.measurable.pow_const (α / 2)
  · have hfn : globalDirichletBoundaryFactor α D t = 0 := by
      ext x; exact globalDirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht) x
    rw [hfn]; exact measurable_const

/-- Pointwise nonnegativity of `ProbabilityTheory.dirichletBoundaryFactor`. -/
theorem dirichletBoundaryFactor_nonneg (α : ℝ) (D : Set E) (t : ℝ) (x : E) :
    0 ≤ dirichletBoundaryFactor α D t x := by
  by_cases ht : 0 < t
  · rw [dirichletBoundaryFactor_of_pos α D ht x]
    exact Real.rpow_nonneg
      (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) (Real.rpow_nonneg ht.le _))) _
  · rw [dirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht) x]

/-- Upper bound `dirichletBoundaryFactor` $\le 1$ when $\alpha \ge 0$. -/
theorem dirichletBoundaryFactor_le_one {α : ℝ} (hα : 0 ≤ α) (D : Set E) (t : ℝ) (x : E) :
    dirichletBoundaryFactor α D t x ≤ 1 := by
  by_cases ht : 0 < t
  · rw [dirichletBoundaryFactor_of_pos α D ht x]
    have hnn : 0 ≤ min 1 (boundaryDist D x / t ^ α⁻¹) :=
      le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) (Real.rpow_nonneg ht.le _))
    exact Real.rpow_le_one hnn (min_le_left _ _) (by linarith)
  · rw [dirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht) x]; exact zero_le_one

/-- Product domination $A\,w_D^{\mathrm{sm}}(\alpha, T, x)^2 \le A$ for $\alpha \ge 0$ and
$A \ge 0$. -/
theorem mul_dirichletBoundaryFactor_self_le {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (D : Set E) (T : ℝ) (x : E) :
    A * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T x ≤ A := by
  have h0 := dirichletBoundaryFactor_nonneg α D T x
  have h1 := dirichletBoundaryFactor_le_one hα D T x
  exact (mul_le_of_le_one_right (mul_nonneg hA h0) h1).trans (mul_le_of_le_one_right hA h1)

/-- Strict positivity of `dirichletBoundaryFactor` for $t > 0$ and $x \in D$ when $D$ is open and
$D^c$ is nonempty. -/
theorem dirichletBoundaryFactor_pos (α : ℝ) {D : Set E} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    {t : ℝ} (ht : 0 < t) {x : E} (hx : x ∈ D) :
    0 < dirichletBoundaryFactor α D t x := by
  rw [dirichletBoundaryFactor_of_pos α D ht x]
  have hbd : 0 < boundaryDist D x := (boundaryDist_pos_iff hD hDc).mpr hx
  exact Real.rpow_pos_of_pos (lt_min zero_lt_one (div_pos hbd (Real.rpow_pos_of_pos ht _))) _

/-- Domain monotonicity of `dirichletBoundaryFactor` when $\alpha \ge 0$, $U \subseteq D$, and
$D^c$ is nonempty. -/
theorem dirichletBoundaryFactor_mono_domain {α : ℝ} (hα : 0 ≤ α) {U D : Set E} (hUD : U ⊆ D)
    (hDc : Dᶜ.Nonempty) (t : ℝ) (x : E) :
    dirichletBoundaryFactor α U t x ≤ dirichletBoundaryFactor α D t x := by
  by_cases ht : 0 < t
  · rw [dirichletBoundaryFactor_of_pos α U ht x, dirichletBoundaryFactor_of_pos α D ht x]
    have hnn : 0 ≤ min 1 (boundaryDist U x / t ^ α⁻¹) :=
      le_min zero_le_one (div_nonneg (boundaryDist_nonneg U x) (Real.rpow_nonneg ht.le _))
    have hle : min 1 (boundaryDist U x / t ^ α⁻¹) ≤ min 1 (boundaryDist D x / t ^ α⁻¹) :=
      min_le_min le_rfl (div_le_div_of_nonneg_right (boundaryDist_mono_domain hUD hDc x)
        (Real.rpow_nonneg ht.le _))
    exact Real.rpow_le_rpow hnn hle (by linarith)
  · rw [dirichletBoundaryFactor_of_nonpos α U (not_lt.mp ht) x,
      dirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht) x]

/-- Pointwise nonnegativity of `ProbabilityTheory.globalDirichletBoundaryFactor`. -/
theorem globalDirichletBoundaryFactor_nonneg (α : ℝ) (D : Set E) (t : ℝ) (x : E) :
    0 ≤ globalDirichletBoundaryFactor α D t x := by
  by_cases ht : 0 < t
  · rw [globalDirichletBoundaryFactor_of_pos α D ht x]
    exact Real.rpow_nonneg (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x)
      (le_min zero_le_one (Real.rpow_nonneg ht.le _)))) _
  · rw [globalDirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht) x]

/-- Upper bound `globalDirichletBoundaryFactor` $\le 1$ when $\alpha \ge 0$. -/
theorem globalDirichletBoundaryFactor_le_one {α : ℝ} (hα : 0 ≤ α) (D : Set E) (t : ℝ) (x : E) :
    globalDirichletBoundaryFactor α D t x ≤ 1 := by
  by_cases ht : 0 < t
  · rw [globalDirichletBoundaryFactor_of_pos α D ht x]
    have hnn : 0 ≤ min 1 (boundaryDist D x / min 1 (t ^ α⁻¹)) :=
      le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x)
        (le_min zero_le_one (Real.rpow_nonneg ht.le _)))
    exact Real.rpow_le_one hnn (min_le_left _ _) (by linarith)
  · rw [globalDirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht) x]; exact zero_le_one

/-- Pointwise domination `dirichletBoundaryFactor` $\le$ `globalDirichletBoundaryFactor` when
$\alpha \ge 0$. -/
theorem dirichletBoundaryFactor_le_globalDirichletBoundaryFactor {α : ℝ} (hα : 0 ≤ α)
    (D : Set E) (t : ℝ) (x : E) :
    dirichletBoundaryFactor α D t x ≤ globalDirichletBoundaryFactor α D t x := by
  by_cases ht0 : 0 < t
  · rw [dirichletBoundaryFactor_of_pos α D ht0 x, globalDirichletBoundaryFactor_of_pos α D ht0 x]
    have hpow_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht0 _
    have hmin_pos : 0 < min 1 (t ^ α⁻¹) := lt_min zero_lt_one hpow_pos
    have hle : boundaryDist D x / t ^ α⁻¹ ≤ boundaryDist D x / min 1 (t ^ α⁻¹) :=
      div_le_div_of_nonneg_left (boundaryDist_nonneg D x) hmin_pos (min_le_right _ _)
    exact Real.rpow_le_rpow
      (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) hpow_pos.le))
      (min_le_min le_rfl hle) (by positivity)
  · rw [dirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht0) x,
      globalDirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht0) x]

/-- Exact agreement `globalDirichletBoundaryFactor` equals `dirichletBoundaryFactor` on
$t \le 1$ when $\alpha > 0$. -/
theorem globalDirichletBoundaryFactor_of_le_one {α : ℝ} (hα : 0 < α) (D : Set E)
    {t : ℝ} (ht : t ≤ 1) (x : E) :
    globalDirichletBoundaryFactor α D t x = dirichletBoundaryFactor α D t x := by
  by_cases ht0 : 0 < t
  · rw [globalDirichletBoundaryFactor_of_pos α D ht0 x,
      dirichletBoundaryFactor_of_pos α D ht0 x,
      min_eq_right (Real.rpow_le_one ht0.le ht (inv_nonneg.mpr hα.le))]
  · rw [globalDirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht0) x,
      dirichletBoundaryFactor_of_nonpos α D (not_lt.mp ht0) x]

/-- Exact time-independent evaluation of `globalDirichletBoundaryFactor` as
$(1 \wedge \delta_D(x))^{\alpha / 2}$ for $t \ge 1$ when $\alpha > 0$. -/
theorem globalDirichletBoundaryFactor_of_one_le {α : ℝ} (hα : 0 < α) (D : Set E)
    {t : ℝ} (ht : 1 ≤ t) (x : E) :
    globalDirichletBoundaryFactor α D t x = (min 1 (boundaryDist D x)) ^ (α / 2) := by
  rw [globalDirichletBoundaryFactor_of_pos α D (zero_lt_one.trans_le ht) x,
    min_eq_left (Real.one_le_rpow ht (inv_nonneg.mpr hα.le)), div_one]

/-- Stationary lower bound
$(1 \wedge \delta_D(x))^{\alpha / 2} \le w_D^{\mathrm{gl}}(\alpha, t, x)$ for $t > 0$ and
$\alpha \ge 0$. -/
theorem rpow_min_one_boundaryDist_le_globalDirichletBoundaryFactor {α : ℝ} (hα : 0 ≤ α)
    (D : Set E) {t : ℝ} (ht0 : 0 < t) (x : E) :
    (min 1 (boundaryDist D x)) ^ (α / 2) ≤ globalDirichletBoundaryFactor α D t x := by
  rw [globalDirichletBoundaryFactor_of_pos α D ht0 x]
  have hmin_pos : 0 < min 1 (t ^ α⁻¹) := lt_min zero_lt_one (Real.rpow_pos_of_pos ht0 _)
  have hle : boundaryDist D x ≤ boundaryDist D x / min 1 (t ^ α⁻¹) := by
    simpa using div_le_div_of_nonneg_left (boundaryDist_nonneg D x) hmin_pos (min_le_left _ _)
  exact Real.rpow_le_rpow (le_min zero_le_one (boundaryDist_nonneg D x))
    (min_le_min le_rfl hle) (by positivity)

private lemma inv_rpow_inv_rpow_half {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ((T ^ α⁻¹)⁻¹) ^ (α / 2) = T ^ (-(1 / 2 : ℝ)) := by
  rw [Real.inv_rpow (Real.rpow_nonneg hT _), ← Real.rpow_mul hT, ← Real.rpow_neg hT]
  congr 1; field_simp [hα.ne']

private lemma rpow_neg_half_mul_min_boundaryDist {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (D : Set E) (x : E) :
    T ^ (-(1 / 2 : ℝ)) * (min 1 (boundaryDist D x)) ^ (α / 2) =
      (min ((T ^ α⁻¹)⁻¹) (boundaryDist D x / T ^ α⁻¹)) ^ (α / 2) := by
  have hT_nn : 0 ≤ (T ^ α⁻¹)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hT _)
  rw [← inv_rpow_inv_rpow_half hα hT,
    ← Real.mul_rpow hT_nn (le_min zero_le_one (boundaryDist_nonneg D x)),
    mul_min_of_nonneg _ _ hT_nn, mul_one, inv_mul_eq_div]

/-- Small-time threshold comparability
$(1 \wedge T^{-1/2})\,w_D^{\mathrm{gl}}(\alpha, t, x) \le w_D^{\mathrm{sm}}(\alpha, t, x)$ on
$(0, T]$ when $\alpha > 0$. -/
theorem mul_globalDirichletBoundaryFactor_le_of_mem_Ioc {α T : ℝ} (hα : 0 < α) (D : Set E)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : E) :
    (min 1 (T ^ (-(1 / 2 : ℝ)))) * globalDirichletBoundaryFactor α D t x ≤
      dirichletBoundaryFactor α D t x := by
  have ht0 : 0 < t := ht.1
  have hT : 0 < T := ht0.trans_le ht.2
  rw [dirichletBoundaryFactor_of_pos α D ht0 x, globalDirichletBoundaryFactor_of_pos α D ht0 x]
  have hpow_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht0 _
  by_cases ht1 : t ≤ 1
  · rw [min_eq_right (Real.rpow_le_one ht0.le ht1 (inv_nonneg.mpr hα.le))]
    exact mul_le_of_le_one_left
      (Real.rpow_nonneg (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) hpow_pos.le)) _)
      (min_le_left _ _)
  · push Not at ht1
    have hge1 : 1 ≤ t ^ α⁻¹ := Real.one_le_rpow ht1.le (inv_nonneg.mpr hα.le)
    rw [min_eq_left hge1, div_one]
    have ht_le_T : t ^ α⁻¹ ≤ T ^ α⁻¹ := Real.rpow_le_rpow ht0.le ht.2 (inv_nonneg.mpr hα.le)
    calc (min 1 (T ^ (-(1 / 2 : ℝ)))) * (min 1 (boundaryDist D x)) ^ (α / 2)
        ≤ T ^ (-(1 / 2 : ℝ)) * (min 1 (boundaryDist D x)) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (le_min zero_le_one (boundaryDist_nonneg D x)) _)
      _ = (min ((T ^ α⁻¹)⁻¹) (boundaryDist D x / T ^ α⁻¹)) ^ (α / 2) :=
          rpow_neg_half_mul_min_boundaryDist hα hT.le D x
      _ ≤ (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) :=
          Real.rpow_le_rpow
            (le_min (by positivity) (div_nonneg (boundaryDist_nonneg D x) (by positivity)))
            (min_le_min (inv_le_one_of_one_le₀ (hge1.trans ht_le_T))
              (div_le_div_of_nonneg_left (boundaryDist_nonneg D x) hpow_pos ht_le_T))
            (by positivity)

/-- Large-time threshold comparability
$w_D^{\mathrm{gl}}(\alpha, t, x) \le (1 \vee T^{-1/2})\,(1 \wedge \delta_D(x))^{\alpha / 2}$ on
$t \ge T > 0$ when $\alpha > 0$. -/
theorem globalDirichletBoundaryFactor_le_mul_of_ge {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (D : Set E) {t : ℝ} (ht : T ≤ t) (x : E) :
    globalDirichletBoundaryFactor α D t x ≤
      (max 1 (T ^ (-(1 / 2 : ℝ)))) * (min 1 (boundaryDist D x)) ^ (α / 2) := by
  have ht0 : 0 < t := hT.trans_le ht
  rw [globalDirichletBoundaryFactor_of_pos α D ht0 x]
  have hpow_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht0 _
  by_cases ht1 : 1 ≤ t
  · rw [min_eq_left (Real.one_le_rpow ht1 (inv_nonneg.mpr hα.le)), div_one]
    exact le_mul_of_one_le_left
      (Real.rpow_nonneg (le_min zero_le_one (boundaryDist_nonneg D x)) _) (le_max_left _ _)
  · push Not at ht1
    have hle1 : t ^ α⁻¹ ≤ 1 := Real.rpow_le_one ht0.le ht1.le (inv_nonneg.mpr hα.le)
    rw [min_eq_right hle1]
    have hT_le_t : T ^ α⁻¹ ≤ t ^ α⁻¹ := Real.rpow_le_rpow hT.le ht (inv_nonneg.mpr hα.le)
    calc (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2)
        ≤ (min ((T ^ α⁻¹)⁻¹) (boundaryDist D x / T ^ α⁻¹)) ^ (α / 2) :=
          Real.rpow_le_rpow
            (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) hpow_pos.le))
            (min_le_min ((one_le_inv₀ (Real.rpow_pos_of_pos hT _)).mpr (hT_le_t.trans hle1))
              (div_le_div_of_nonneg_left (boundaryDist_nonneg D x)
                (Real.rpow_pos_of_pos hT _) hT_le_t))
            (by positivity)
      _ = T ^ (-(1 / 2 : ℝ)) * (min 1 (boundaryDist D x)) ^ (α / 2) :=
          (rpow_neg_half_mul_min_boundaryDist hα hT.le D x).symm
      _ ≤ (max 1 (T ^ (-(1 / 2 : ℝ)))) * (min 1 (boundaryDist D x)) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (le_min zero_le_one (boundaryDist_nonneg D x)) _)

/-- Fixed-threshold upper bound on `dirichletBoundaryFactor` at $T > 0$ in terms of
`globalDirichletBoundaryFactor` at any positive time $t > 0$ when $\alpha > 0$. -/
theorem dirichletBoundaryFactor_le_mul_globalDirichletBoundaryFactor {α T : ℝ} (hα : 0 < α)
    (hT : 0 < T) (D : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    dirichletBoundaryFactor α D T x ≤
      ((min 1 (T ^ α⁻¹))⁻¹) ^ (α / 2) * globalDirichletBoundaryFactor α D t x := by
  rw [dirichletBoundaryFactor_of_pos α D hT x]
  let m : ℝ := min 1 (T ^ α⁻¹)
  have hm_pos : 0 < m := lt_min zero_lt_one (Real.rpow_pos_of_pos hT _)
  have hm_inv1 : 1 ≤ m⁻¹ := (one_le_inv₀ hm_pos).mpr (min_le_left _ _)
  have hinner : min 1 (boundaryDist D x / T ^ α⁻¹) ≤ m⁻¹ * min 1 (boundaryDist D x) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine min_le_min (by linarith) ?_
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (boundaryDist_nonneg D x) hm_pos (min_le_right _ _)
  calc (min 1 (boundaryDist D x / T ^ α⁻¹)) ^ (α / 2)
      ≤ (m⁻¹ * min 1 (boundaryDist D x)) ^ (α / 2) := Real.rpow_le_rpow
        (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) (Real.rpow_nonneg hT.le _)))
        hinner (by positivity)
    _ = (m⁻¹) ^ (α / 2) * (min 1 (boundaryDist D x)) ^ (α / 2) :=
        Real.mul_rpow (by positivity) (le_min zero_le_one (boundaryDist_nonneg D x))
    _ ≤ (m⁻¹) ^ (α / 2) * globalDirichletBoundaryFactor α D t x :=
        mul_le_mul_of_nonneg_left
          (rpow_min_one_boundaryDist_le_globalDirichletBoundaryFactor hα.le D ht x) (by positivity)

/-- Untruncated power upper bound
$w_D^{\mathrm{sm}}(\alpha, T, x) \le T^{-1/2}\,\delta_D(x)^{\alpha / 2}$ for $\alpha > 0$ and
$T > 0$. -/
theorem dirichletBoundaryFactor_le_rpow_boundaryDist {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (D : Set E) (x : E) :
    dirichletBoundaryFactor α D T x ≤ T ^ (-(1 / 2 : ℝ)) * boundaryDist D x ^ (α / 2) := by
  rw [dirichletBoundaryFactor_of_pos α D hT x]
  have h1 : min 1 (boundaryDist D x / T ^ α⁻¹) ≤ (T ^ α⁻¹)⁻¹ * boundaryDist D x :=
    (min_le_right _ _).trans_eq (div_eq_inv_mul _ _)
  calc (min 1 (boundaryDist D x / T ^ α⁻¹)) ^ (α / 2)
      ≤ ((T ^ α⁻¹)⁻¹ * boundaryDist D x) ^ (α / 2) := Real.rpow_le_rpow
        (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) (Real.rpow_nonneg hT.le _)))
        h1 (by positivity)
    _ = ((T ^ α⁻¹)⁻¹) ^ (α / 2) * boundaryDist D x ^ (α / 2) :=
        Real.mul_rpow (by positivity) (boundaryDist_nonneg D x)
    _ = T ^ (-(1 / 2 : ℝ)) * boundaryDist D x ^ (α / 2) := by rw [inv_rpow_inv_rpow_half hα hT.le]

/-- Small-time lower comparability between
$w_D^{\mathrm{sm}}(\alpha, t, x)\,w_D^{\mathrm{sm}}(\alpha, t, y)$ and
$e^{-t}\,w_D^{\mathrm{gl}}(\alpha, t, x)\,w_D^{\mathrm{gl}}(\alpha, t, y)$ on $(0, T]$ for
$\alpha \ge 0$. -/
theorem smallTime_boundaryFactor_prod_lower {α T : ℝ} (hα : 0 ≤ α) (D : Set E)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x y : E) :
    (max (Real.exp T) (((min 1 (T ^ (-(1 / 2 : ℝ))))⁻¹) ^ 2))⁻¹ *
        (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) ≤
      Real.exp (-t) * globalDirichletBoundaryFactor α D t x *
        globalDirichletBoundaryFactor α D t y := by
  have hT : 0 < T := ht.1.trans_le ht.2
  let B : ℝ := max (Real.exp T) (((min 1 (T ^ (-(1 / 2 : ℝ))))⁻¹) ^ 2)
  have hB1 : 1 ≤ B := (Real.one_le_exp hT.le).trans (le_max_left _ _)
  have hB_inv : B⁻¹ ≤ Real.exp (-T) := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (zero_lt_one.trans_le hB1) (Real.exp_pos T)).mpr (le_max_left _ _)
  have hprod := mul_le_mul
    (dirichletBoundaryFactor_le_globalDirichletBoundaryFactor hα D t x)
    (dirichletBoundaryFactor_le_globalDirichletBoundaryFactor hα D t y)
    (dirichletBoundaryFactor_nonneg α D t y) (globalDirichletBoundaryFactor_nonneg α D t x)
  calc B⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y)
      ≤ Real.exp (-t) * (globalDirichletBoundaryFactor α D t x *
          globalDirichletBoundaryFactor α D t y) :=
        mul_le_mul (hB_inv.trans (Real.exp_le_exp.mpr (neg_le_neg ht.2))) hprod
          (mul_nonneg (dirichletBoundaryFactor_nonneg α D t x)
            (dirichletBoundaryFactor_nonneg α D t y)) (Real.exp_pos _).le
    _ = _ := by ring

/-- Small-time upper comparability between
$e^{-t}\,w_D^{\mathrm{gl}}(\alpha, t, x)\,w_D^{\mathrm{gl}}(\alpha, t, y)$ and
$w_D^{\mathrm{sm}}(\alpha, t, x)\,w_D^{\mathrm{sm}}(\alpha, t, y)$ on $(0, T]$ for
$\alpha > 0$. -/
theorem smallTime_boundaryFactor_prod_upper {α T : ℝ} (hα : 0 < α) (D : Set E)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x y : E) :
    Real.exp (-t) * globalDirichletBoundaryFactor α D t x *
      globalDirichletBoundaryFactor α D t y ≤
      max (Real.exp T) (((min 1 (T ^ (-(1 / 2 : ℝ))))⁻¹) ^ 2) *
        (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) := by
  have hT : 0 < T := ht.1.trans_le ht.2
  let mT : ℝ := min 1 (T ^ (-(1 / 2 : ℝ)))
  have hmT : 0 < mT := lt_min zero_lt_one (Real.rpow_pos_of_pos hT _)
  have hx_ub : globalDirichletBoundaryFactor α D t x ≤ mT⁻¹ * dirichletBoundaryFactor α D t x :=
    (le_inv_mul_iff₀ hmT).mpr (mul_globalDirichletBoundaryFactor_le_of_mem_Ioc hα D ht x)
  have hy_ub : globalDirichletBoundaryFactor α D t y ≤ mT⁻¹ * dirichletBoundaryFactor α D t y :=
    (le_inv_mul_iff₀ hmT).mpr (mul_globalDirichletBoundaryFactor_le_of_mem_Ioc hα D ht y)
  have hprod := mul_le_mul hx_ub hy_ub (globalDirichletBoundaryFactor_nonneg α D t y)
    (mul_nonneg (inv_nonneg.mpr hmT.le) (dirichletBoundaryFactor_nonneg α D t x))
  have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
  calc Real.exp (-t) * globalDirichletBoundaryFactor α D t x *
        globalDirichletBoundaryFactor α D t y
      ≤ 1 * ((mT⁻¹ * dirichletBoundaryFactor α D t x) *
          (mT⁻¹ * dirichletBoundaryFactor α D t y)) := by
        linarith [mul_le_mul hexp1 hprod (mul_nonneg
          (globalDirichletBoundaryFactor_nonneg α D t x)
          (globalDirichletBoundaryFactor_nonneg α D t y)) zero_le_one]
    _ = (mT⁻¹) ^ 2 * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (dirichletBoundaryFactor_nonneg α D t x)
          (dirichletBoundaryFactor_nonneg α D t y))

end BoundaryFactors

/-- Untruncated power lower bound on `dirichletBoundaryFactor` for any subset
$D \subseteq B(x_0, R)$ ($R > 0$) of a nontrivial real normed space when $\alpha > 0$, $T > 0$,
and $x \in D$. -/
theorem mul_rpow_boundaryDist_le_dirichletBoundaryFactor_of_subset_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {α R T : ℝ} (hα : 0 < α)
    (hR : 0 < R) (hT : 0 < T) {x₀ : E} {D : Set E} (hsub : D ⊆ Metric.ball x₀ R)
    {x : E} (hx : x ∈ D) :
    (min ((2 * R) ^ (-(α / 2))) (T ^ (-(1 / 2 : ℝ)))) * boundaryDist D x ^ (α / 2) ≤
      dirichletBoundaryFactor α D T x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : E := x₀ + (R / ‖v‖) • v
  have hzx₀ : dist z x₀ = R := by
    simp only [z, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hv_pos), div_mul_cancel₀ _ hv_pos.ne']
  have hzD : z ∉ D := fun hz_mem ↦ (Metric.mem_ball.mp (hsub hz_mem)).ne hzx₀
  have hbd_le : boundaryDist D x ≤ 2 * R := by
    calc boundaryDist D x ≤ dist x z := boundaryDist_le_dist_of_notMem hzD
      _ ≤ dist x x₀ + dist x₀ z := dist_triangle x x₀ z
      _ ≤ R + R := add_le_add (Metric.mem_ball.mp (hsub hx)).le (by rw [dist_comm, hzx₀])
      _ = 2 * R := by ring
  rw [dirichletBoundaryFactor_of_pos α D hT x]
  let m : ℝ := min ((2 * R)⁻¹) ((T ^ α⁻¹)⁻¹)
  have hm_nn : 0 ≤ m := le_min (by positivity) (by positivity)
  have hinner : m * boundaryDist D x ≤ min 1 (boundaryDist D x / T ^ α⁻¹) := by
    refine le_min ?_ ?_
    · calc m * boundaryDist D x ≤ (2 * R)⁻¹ * (2 * R) :=
            mul_le_mul (min_le_left _ _) hbd_le (boundaryDist_nonneg D x) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    · calc m * boundaryDist D x ≤ (T ^ α⁻¹)⁻¹ * boundaryDist D x :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (boundaryDist_nonneg D x)
        _ = boundaryDist D x / T ^ α⁻¹ := inv_mul_eq_div _ _
  have hrpow := Real.rpow_le_rpow (mul_nonneg hm_nn (boundaryDist_nonneg D x)) hinner
    (by positivity : 0 ≤ α / 2)
  rw [Real.mul_rpow hm_nn (boundaryDist_nonneg D x)] at hrpow
  have hm_eq : min ((2 * R) ^ (-(α / 2))) (T ^ (-(1 / 2 : ℝ))) ≤ m ^ (α / 2) := by
    dsimp only [m]
    rcases le_total ((2 * R)⁻¹) ((T ^ α⁻¹)⁻¹) with hle | hle
    · rw [min_eq_left hle, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      exact min_le_left _ _
    · rw [min_eq_right hle, inv_rpow_inv_rpow_half hα hT.le]; exact min_le_right _ _
  exact (mul_le_mul_of_nonneg_right hm_eq (Real.rpow_nonneg (boundaryDist_nonneg D x) _)).trans
    hrpow

/-! ### Principal Dirichlet Eigenvalue and Large-Time Spectral Bounds -/

section PrincipalEigenvalue

variable {E : Type*} [MeasurableSpace E]

/-- Principal Dirichlet spectral decay rate on $D \subseteq E$ extracted from the diagonal heat
trace: $\lambda_1^D(p_D, \mu) = \limsup_{t \to \infty} \bigl(-\log(\int_D p_D(t, x, x)\,
d\mu(x)) / t\bigr)$. -/
noncomputable def principalDirichletEigenvalue (pD : ℝ → E → E → ℝ) (D : Set E)
    (μ : Measure E := by volume_tac) : ℝ :=
  Filter.limsup (fun t : ℝ ↦ -Real.log (∫ x in D, pD t x x ∂μ) / t) atTop

/-- Evaluation formula for `ProbabilityTheory.principalDirichletEigenvalue`. -/
@[simp, grind =]
lemma principalDirichletEigenvalue_apply (pD : ℝ → E → E → ℝ) (D : Set E) (μ : Measure E) :
    principalDirichletEigenvalue pD D μ =
      Filter.limsup (fun t : ℝ ↦ -Real.log (∫ x in D, pD t x x ∂μ) / t) atTop := rfl

/-- The principal Dirichlet spectral decay rate of the identically zero kernel is zero. -/
lemma principalDirichletEigenvalue_zero_kernel (D : Set E) (μ : Measure E) :
    principalDirichletEigenvalue (0 : ℝ → E → E → ℝ) D μ = 0 := by
  simp [principalDirichletEigenvalue_apply]

/-- The principal Dirichlet spectral decay rate on the empty domain is zero. -/
lemma principalDirichletEigenvalue_empty (pD : ℝ → E → E → ℝ) (μ : Measure E) :
    principalDirichletEigenvalue pD ∅ μ = 0 := by
  simp [principalDirichletEigenvalue_apply]

end PrincipalEigenvalue

section LargeTimeSpectralBounds

variable {d : ℕ}

/-- Large-time boundary-weighted Dirichlet spectral bounds on $D \subseteq \mathbb{R}^d$ above
threshold $T > 0$ with stability index $\alpha > 0$, principal decay rate $\lambda > 0$, and
comparison constant $c \ge 1$. -/
def SatisfiesLargeTimeSpectralBounds
    (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (α eig T c : ℝ) : Prop :=
  0 < α ∧ 0 < eig ∧ 0 < T ∧ 1 ≤ c ∧
    (∀ t ≥ T, IntegrableOn (fun x ↦ pD t x x) D volume) ∧
    (∀ t ≥ T, ∀ x ∈ D, ∀ y ∈ D,
      c⁻¹ * Real.exp (-eig * t) * dirichletBoundaryFactor α D T x *
        dirichletBoundaryFactor α D T y ≤ pD t x y ∧
      pD t x y ≤ c * Real.exp (-eig * t) * dirichletBoundaryFactor α D T x *
        dirichletBoundaryFactor α D T y)

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesLargeTimeSpectralBounds`. -/
@[simp, grind =]
lemma satisfiesLargeTimeSpectralBounds_iff
    (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (α eig T c : ℝ) :
    SatisfiesLargeTimeSpectralBounds pD D α eig T c ↔
      0 < α ∧ 0 < eig ∧ 0 < T ∧ 1 ≤ c ∧
        (∀ t ≥ T, IntegrableOn (fun x ↦ pD t x x) D volume) ∧
        (∀ t ≥ T, ∀ x ∈ D, ∀ y ∈ D,
          c⁻¹ * Real.exp (-eig * t) * dirichletBoundaryFactor α D T x *
            dirichletBoundaryFactor α D T y ≤ pD t x y ∧
          pD t x y ≤ c * Real.exp (-eig * t) * dirichletBoundaryFactor α D T x *
            dirichletBoundaryFactor α D T y) := Iff.rfl

/-- Explicit rank-one boundary-weighted spectral kernel on $D \subseteq \mathbb{R}^d$. -/
noncomputable def spectralModelKernel (D : Set (EuclideanSpace ℝ (Fin d)))
    (α eig T t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then
    Real.exp (-eig * t) * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y
  else 0

/-- Definitional unfolding of `ProbabilityTheory.spectralModelKernel`. -/
lemma spectralModelKernel_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (α eig T t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    spectralModelKernel D α eig T t x y =
      if 0 < t then
        Real.exp (-eig * t) * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y
      else 0 := rfl

/-- Evaluation of `ProbabilityTheory.spectralModelKernel` at positive time $t > 0$. -/
@[simp, grind =]
lemma spectralModelKernel_of_pos (D : Set (EuclideanSpace ℝ (Fin d)))
    (α eig T : ℝ) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    spectralModelKernel D α eig T t x y =
      Real.exp (-eig * t) * dirichletBoundaryFactor α D T x *
        dirichletBoundaryFactor α D T y := by
  simp [spectralModelKernel_def, ht]

/-- Vanishing of `ProbabilityTheory.spectralModelKernel` at nonpositive time $t \le 0$. -/
@[simp, grind =]
lemma spectralModelKernel_of_nonpos (D : Set (EuclideanSpace ℝ (Fin d)))
    (α eig T : ℝ) {t : ℝ} (ht : t ≤ 0) (x y : EuclideanSpace ℝ (Fin d)) :
    spectralModelKernel D α eig T t x y = 0 := by
  simp [spectralModelKernel_def, not_lt.mpr ht]

/-- Pointwise nonnegativity of `ProbabilityTheory.spectralModelKernel`. -/
theorem spectralModelKernel_nonneg (D : Set (EuclideanSpace ℝ (Fin d)))
    (α eig T t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ spectralModelKernel D α eig T t x y := by
  by_cases ht : 0 < t
  · rw [spectralModelKernel_of_pos D α eig T ht x y]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (dirichletBoundaryFactor_nonneg α D T x))
      (dirichletBoundaryFactor_nonneg α D T y)
  · rw [spectralModelKernel_of_nonpos D α eig T (not_lt.mp ht) x y]

/-- Spatial symmetry of `ProbabilityTheory.spectralModelKernel`. -/
theorem spectralModelKernel_symm (D : Set (EuclideanSpace ℝ (Fin d)))
    (α eig T t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    spectralModelKernel D α eig T t x y = spectralModelKernel D α eig T t y x := by
  by_cases ht : 0 < t
  · rw [spectralModelKernel_of_pos D α eig T ht x y,
      spectralModelKernel_of_pos D α eig T ht y x]; ring
  · rw [spectralModelKernel_of_nonpos D α eig T (not_lt.mp ht) x y,
      spectralModelKernel_of_nonpos D α eig T (not_lt.mp ht) y x]

/-- `spectralModelKernel` satisfies `SatisfiesLargeTimeSpectralBounds` with exact constant $c = 1$
on any bounded measurable set $D \subseteq \mathbb{R}^d$. -/
theorem satisfiesLargeTimeSpectralBounds_spectralModelKernel
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) {α eig T : ℝ} (hα : 0 < α) (heig : 0 < eig) (hT : 0 < T) :
    SatisfiesLargeTimeSpectralBounds (spectralModelKernel D α eig T) D α eig T 1 := by
  refine ⟨hα, heig, hT, le_rfl, ?_, fun t ht _ _ _ _ ↦ by simp [hT.trans_le ht]⟩
  intro t ht
  have ht0 : 0 < t := hT.trans_le ht
  have hmeas : Measurable (fun x ↦ spectralModelKernel D α eig T t x x) := by
    simp_rw [spectralModelKernel_of_pos D α eig T ht0]
    exact (measurable_const.mul (measurable_dirichletBoundaryFactor α D T)).mul
      (measurable_dirichletBoundaryFactor α D T)
  refine (integrableOn_const (C := Real.exp (-eig * t)) hD_bdd.measure_lt_top.ne).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hD_meas] with x _
  rw [spectralModelKernel_of_pos D α eig T ht0, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (dirichletBoundaryFactor_nonneg α D T x))
      (dirichletBoundaryFactor_nonneg α D T x))]
  exact mul_dirichletBoundaryFactor_self_le hα.le (Real.exp_pos _).le D T x

private lemma compl_nonempty_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {D : Set E} (hD_bdd : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall 0
  obtain ⟨v, hv⟩ := exists_norm_eq E (by positivity : 0 ≤ max R 0 + 1)
  refine ⟨v, fun hvD ↦ ?_⟩
  have hle : ‖v‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hvD
  linarith [le_max_left R 0]

/-- Explicit `Nontrivial` positive realization of `SatisfiesLargeTimeSpectralBounds` on the
Euclidean unit ball in dimension $d \ge 1$. -/
theorem exists_satisfiesLargeTimeSpectralBounds (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (D : Set (EuclideanSpace ℝ (Fin d)))
      (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      D.Nonempty ∧ SatisfiesLargeTimeSpectralBounds pD D 1 1 1 1 :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, Metric.ball 0 1,
    spectralModelKernel (Metric.ball 0 1) 1 1 1, Metric.nonempty_ball.mpr zero_lt_one,
    satisfiesLargeTimeSpectralBounds_spectralModelKernel measurableSet_ball
      Metric.isBounded_ball zero_lt_one zero_lt_one zero_lt_one⟩

/-- Non-tautology witness: the identically zero kernel refutes `SatisfiesLargeTimeSpectralBounds`
on the Euclidean unit ball in dimension $d \ge 1$. -/
theorem not_satisfiesLargeTimeSpectralBounds_zero (hd : 1 ≤ d) :
    ¬ SatisfiesLargeTimeSpectralBounds
      (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (Metric.ball 0 1) 1 1 1 1 := by
  have := nontrivial_euclideanSpace_of_one_le hd
  rintro ⟨_, _, hT, _, _, hbd⟩
  have hDc : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ.Nonempty :=
    compl_nonempty_of_isBounded Metric.isBounded_ball
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 1 :=
    Metric.mem_ball_self zero_lt_one
  have hlo := (hbd 1 le_rfl 0 h0_mem 0 h0_mem).1
  have hbf_pos := dirichletBoundaryFactor_pos 1 Metric.isOpen_ball hDc hT h0_mem
  simp only [inv_one, one_mul, Pi.zero_apply] at hlo
  linarith [mul_pos (mul_pos (Real.exp_pos (-1 * 1)) hbf_pos) hbf_pos]

/-- Explicit `Nontrivial` negative witness for `SatisfiesLargeTimeSpectralBounds`. -/
theorem exists_not_satisfiesLargeTimeSpectralBounds (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (D : Set (EuclideanSpace ℝ (Fin d)))
      (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ¬ SatisfiesLargeTimeSpectralBounds pD D 1 1 1 1 :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, Metric.ball 0 1, 0,
    not_satisfiesLargeTimeSpectralBounds_zero hd⟩

end LargeTimeSpectralBounds

/-! ### Intrinsic Ultracontractivity, Trace Bounds, and Survival-Rate Identification -/

section IntrinsicUltracontractivity

variable {d : ℕ}

/-- Intrinsic ultracontractive large-time Dirichlet heat-kernel bounds on
$D \subseteq \mathbb{R}^d$ above threshold $T > 0$ with decay rate $\lambda > 0$, comparison
constant $c \ge 1$, and positive ground-state profile $\varphi : \mathbb{R}^d \to \mathbb{R}$
satisfying $\varphi \in L^1(D) \cap L^2(D)$, $\int_D \varphi^2 > 0$, diagonal trace
integrability, and
$c^{-1} e^{-\lambda t} \varphi(x)\varphi(y) \le p_D(t, x, y) \le c e^{-\lambda t} \varphi(x)
\varphi(y)$ for all $t \ge T$ and $x, y \in D$. -/
def SatisfiesIntrinsicUltracontractivity
    (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (eig T c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < eig ∧ 0 < T ∧ 1 ≤ c ∧
    Measurable φ ∧ (∀ x ∈ D, 0 < φ x) ∧
    IntegrableOn φ D volume ∧ IntegrableOn (fun x ↦ φ x ^ 2) D volume ∧
    0 < (∫ x in D, φ x ^ 2) ∧
    (∀ t ≥ T, IntegrableOn (fun x ↦ pD t x x) D volume) ∧
    (∀ t ≥ T, ∀ x ∈ D, ∀ y ∈ D,
      c⁻¹ * Real.exp (-eig * t) * φ x * φ y ≤ pD t x y ∧
      pD t x y ≤ c * Real.exp (-eig * t) * φ x * φ y)

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity`. -/
@[simp, grind =]
lemma satisfiesIntrinsicUltracontractivity_iff
    (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (eig T c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesIntrinsicUltracontractivity pD D eig T c φ ↔
      0 < eig ∧ 0 < T ∧ 1 ≤ c ∧
        Measurable φ ∧ (∀ x ∈ D, 0 < φ x) ∧
        IntegrableOn φ D volume ∧ IntegrableOn (fun x ↦ φ x ^ 2) D volume ∧
        0 < (∫ x in D, φ x ^ 2) ∧
        (∀ t ≥ T, IntegrableOn (fun x ↦ pD t x x) D volume) ∧
        (∀ t ≥ T, ∀ x ∈ D, ∀ y ∈ D,
          c⁻¹ * Real.exp (-eig * t) * φ x * φ y ≤ pD t x y ∧
          pD t x y ≤ c * Real.exp (-eig * t) * φ x * φ y) := Iff.rfl

private lemma tendsto_neg_log_div_of_exp_bounds {f : ℝ → ℝ} {eig T m M : ℝ}
    (hT : 0 < T) (hm : 0 < m) (hmM : m ≤ M)
    (hbd : ∀ t ≥ T, m * Real.exp (-eig * t) ≤ f t ∧ f t ≤ M * Real.exp (-eig * t)) :
    Tendsto (fun t : ℝ ↦ -Real.log (f t) / t) atTop (nhds eig) := by
  have hM : 0 < M := hm.trans_le hmM
  have hlim (C : ℝ) : Tendsto (fun t : ℝ ↦ eig - Real.log C / t) atTop (nhds eig) := by
    simpa using (tendsto_const_nhds (x := eig)).sub
      ((tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_id)
  have hlog_exp {C : ℝ} (hC : 0 < C) (t : ℝ) :
      Real.log (C * Real.exp (-eig * t)) = Real.log C - eig * t := by
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim M) (hlim m) ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht0 : 0 < t := hT.trans_le ht
    obtain ⟨h1, h2⟩ := hbd t ht
    have hlog := (Real.log_le_log (lt_of_lt_of_le (by positivity) h1) h2).trans_eq (hlog_exp hM t)
    rw [le_div_iff₀ ht0, sub_mul, div_mul_cancel₀ _ ht0.ne']; linarith
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht0 : 0 < t := hT.trans_le ht
    have hlog := (hlog_exp hm t).symm.trans_le (Real.log_le_log (by positivity) (hbd t ht).1)
    rw [div_le_iff₀ ht0, sub_mul, div_mul_cancel₀ _ ht0.ne']; linarith

private lemma setIntegral_pos_of_pos_on_isOpen {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ x ∈ D, 0 < f x) (hf_int : IntegrableOn f D volume) :
    0 < ∫ x in D, f x := by
  have hnn : 0 ≤ᵐ[volume.restrict D] f := by
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
    exact (hf_pos x hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hf_int]
  have hsupp : Function.support f ∩ D = D := by
    ext x
    simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    exact fun hx ↦ (hf_pos x hx).ne'
  rw [hsupp]; exact hD_open.measure_pos volume hD_ne

namespace SatisfiesIntrinsicUltracontractivity

variable {pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {D : Set (EuclideanSpace ℝ (Fin d))} {eig T c : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Positivity of the decay rate $\lambda > 0$ under `SatisfiesIntrinsicUltracontractivity`. -/
lemma eig_pos (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ) : 0 < eig := hiu.1

/-- Positivity of the time threshold $T > 0$ under `SatisfiesIntrinsicUltracontractivity`. -/
lemma threshold_pos (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ) : 0 < T := hiu.2.1

/-- Lower bound $1 \le c$ on the comparison constant. -/
lemma one_le_const (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ) : 1 ≤ c := hiu.2.2.1

/-- Pointwise nonnegativity of the diagonal density $p_D(t, x, x)$ on $D$ for $t \ge T$ under
`SatisfiesIntrinsicUltracontractivity`. -/
theorem diag_nonneg (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ)
    {t : ℝ} (ht : T ≤ t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    0 ≤ pD t x x := by
  obtain ⟨_, _, hc, _, hφ_pos, _, _, _, _, hbd⟩ := hiu
  have hnn : 0 ≤ c⁻¹ * Real.exp (-eig * t) * φ x * φ x :=
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hc))
      (Real.exp_pos _).le) (hφ_pos x hx).le) (hφ_pos x hx).le
  exact hnn.trans (hbd t ht x hx x hx).1

/-- Two-sided exponential trace sandwich
$m\,e^{-\lambda t} \le \int_D p_D(t, x, x)\,dx \le M\,e^{-\lambda t}$ on $t \ge T$ under
`SatisfiesIntrinsicUltracontractivity`. -/
theorem exists_trace_bounds (hD_meas : MeasurableSet D)
    (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ t ≥ T,
      m * Real.exp (-eig * t) ≤ (∫ x in D, pD t x x) ∧
        (∫ x in D, pD t x x) ≤ M * Real.exp (-eig * t) := by
  obtain ⟨_, _, hc, _, _, _, hφ2_int, hφ2_pos, hpD_int, hbd⟩ := hiu
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  let I₂ : ℝ := ∫ x in D, φ x ^ 2
  let m : ℝ := c⁻¹ * I₂
  let M : ℝ := c * I₂
  have hm_pos : 0 < m := mul_pos (inv_pos.mpr hc_pos) hφ2_pos
  have hmM : m ≤ M := mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hc).trans hc) hφ2_pos.le
  refine ⟨m, M, hm_pos, hmM, fun t ht ↦ ⟨?_, ?_⟩⟩
  · calc m * Real.exp (-eig * t)
        = (c⁻¹ * Real.exp (-eig * t)) * ∫ x in D, φ x ^ 2 := by dsimp [m, I₂]; ring
      _ = ∫ x in D, (c⁻¹ * Real.exp (-eig * t)) * φ x ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x in D, pD t x x := by
            refine setIntegral_mono_on (hφ2_int.const_mul _) (hpD_int t ht) hD_meas fun x hx ↦ ?_
            linarith [(hbd t ht x hx x hx).1,
              (by ring : (c⁻¹ * Real.exp (-eig * t)) * φ x ^ 2 =
                c⁻¹ * Real.exp (-eig * t) * φ x * φ x)]
  · calc (∫ x in D, pD t x x)
        ≤ ∫ x in D, (c * Real.exp (-eig * t)) * φ x ^ 2 := by
            refine setIntegral_mono_on (hpD_int t ht) (hφ2_int.const_mul _) hD_meas fun x hx ↦ ?_
            linarith [(hbd t ht x hx x hx).2,
              (by ring : (c * Real.exp (-eig * t)) * φ x ^ 2 =
                c * Real.exp (-eig * t) * φ x * φ x)]
      _ = (c * Real.exp (-eig * t)) * ∫ x in D, φ x ^ 2 := integral_const_mul _ _
      _ = M * Real.exp (-eig * t) := by dsimp [M, I₂]; ring

/-- Exact trace decay rate
$\lim_{t \to \infty} -\frac{1}{t}\log(\int_D p_D(t, x, x)\,dx) = \lambda$ under
`SatisfiesIntrinsicUltracontractivity`. -/
theorem tendsto_neg_log_trace_div (hD_meas : MeasurableSet D)
    (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ) :
    Tendsto (fun t : ℝ ↦ -Real.log (∫ x in D, pD t x x) / t) atTop (nhds eig) := by
  obtain ⟨m, M, hm, hmM, htr⟩ := hiu.exists_trace_bounds hD_meas
  exact tendsto_neg_log_div_of_exp_bounds hiu.threshold_pos hm hmM htr

/-- Identification `principalDirichletEigenvalue` $= \lambda$ under
`SatisfiesIntrinsicUltracontractivity`. -/
theorem principalDirichletEigenvalue_eq (hD_meas : MeasurableSet D)
    (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ) :
    principalDirichletEigenvalue pD D volume = eig :=
  (hiu.tendsto_neg_log_trace_div hD_meas).limsup_eq

/-- Two-sided exponential sandwich for `survivalProb` on $t \ge T$ at every point $x \in D$ of an
open domain $D \subseteq \mathbb{R}^d$ satisfying `SatisfiesIntrinsicUltracontractivity`. -/
theorem exists_survivalProb_bounds (hD_open : IsOpen D)
    (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (hint : ∀ t ≥ T, IntegrableOn (fun y ↦ pD t x y) D volume) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ t ≥ T,
      m * Real.exp (-eig * t) ≤ survivalProb pD D t x volume ∧
        survivalProb pD D t x volume ≤ M * Real.exp (-eig * t) := by
  obtain ⟨_, _, hc, _, hφ_pos, hφ_int, _, _, _, hbd⟩ := hiu
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hI₁_pos : 0 < ∫ y in D, φ y :=
    setIntegral_pos_of_pos_on_isOpen hD_open ⟨x, hx⟩ hφ_pos hφ_int
  let I₁ : ℝ := ∫ y in D, φ y
  let m : ℝ := c⁻¹ * φ x * I₁
  let M : ℝ := c * φ x * I₁
  have hm_pos : 0 < m := mul_pos (mul_pos (inv_pos.mpr hc_pos) (hφ_pos x hx)) hI₁_pos
  have hmM : m ≤ M := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hc).trans hc) (hφ_pos x hx).le) hI₁_pos.le
  refine ⟨m, M, hm_pos, hmM, fun t ht ↦ ?_⟩
  rw [survivalProb_apply]
  refine ⟨?_, ?_⟩
  · calc m * Real.exp (-eig * t)
        = (c⁻¹ * Real.exp (-eig * t) * φ x) * ∫ y in D, φ y := by dsimp [m, I₁]; ring
      _ = ∫ y in D, (c⁻¹ * Real.exp (-eig * t) * φ x) * φ y := (integral_const_mul _ _).symm
      _ ≤ ∫ y in D, pD t x y :=
            setIntegral_mono_on (hφ_int.const_mul _) (hint t ht) hD_open.measurableSet
              fun y hy ↦ (hbd t ht x hx y hy).1
  · calc (∫ y in D, pD t x y)
        ≤ ∫ y in D, (c * Real.exp (-eig * t) * φ x) * φ y :=
            setIntegral_mono_on (hint t ht) (hφ_int.const_mul _) hD_open.measurableSet
              fun y hy ↦ (hbd t ht x hx y hy).2
      _ = (c * Real.exp (-eig * t) * φ x) * ∫ y in D, φ y := integral_const_mul _ _
      _ = M * Real.exp (-eig * t) := by dsimp [M, I₁]; ring

/-- Pointwise survival-probability decay rate
$\lim_{t \to \infty} -\frac{1}{t}\log(\mathrm{survivalProb}\,p_D\,D\,t\,x) = \lambda$ at every
$x \in D$ under `SatisfiesIntrinsicUltracontractivity`. -/
theorem tendsto_neg_log_survivalProb_div (hD_open : IsOpen D)
    (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (hint : ∀ t ≥ T, IntegrableOn (fun y ↦ pD t x y) D volume) :
    Tendsto (fun t : ℝ ↦ -Real.log (survivalProb pD D t x volume) / t) atTop (nhds eig) := by
  obtain ⟨m, M, hm, hmM, hsurv⟩ := hiu.exists_survivalProb_bounds hD_open hx hint
  exact tendsto_neg_log_div_of_exp_bounds hiu.threshold_pos hm hmM hsurv

/-- Pointwise survival-rate identification with `principalDirichletEigenvalue`:
$\lim_{t \to \infty} -\frac{1}{t}\log(\mathrm{survivalProb}\,p_D\,D\,t\,x) = \lambda_1^D(p_D)$ at
every $x \in D$ under `SatisfiesIntrinsicUltracontractivity`. -/
theorem tendsto_neg_log_survivalProb_eigenvalue (hD_open : IsOpen D)
    (hiu : SatisfiesIntrinsicUltracontractivity pD D eig T c φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (hint : ∀ t ≥ T, IntegrableOn (fun y ↦ pD t x y) D volume) :
    Tendsto (fun t : ℝ ↦ -Real.log (survivalProb pD D t x volume) / t)
      atTop (nhds (principalDirichletEigenvalue pD D volume)) := by
  rw [hiu.principalDirichletEigenvalue_eq hD_open.measurableSet]
  exact hiu.tendsto_neg_log_survivalProb_div hD_open hx hint

end SatisfiesIntrinsicUltracontractivity

namespace SatisfiesLargeTimeSpectralBounds

variable {pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {D : Set (EuclideanSpace ℝ (Fin d))} {α eig T c : ℝ}

/-- Every kernel on a nonempty bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfying
`SatisfiesLargeTimeSpectralBounds` satisfies `SatisfiesIntrinsicUltracontractivity` with
ground-state profile `dirichletBoundaryFactor α D T`. -/
theorem satisfiesIntrinsicUltracontractivity (hd : 1 ≤ d)
    (hsp : SatisfiesLargeTimeSpectralBounds pD D α eig T c)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty) :
    SatisfiesIntrinsicUltracontractivity pD D eig T c (dirichletBoundaryFactor α D T) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  obtain ⟨hα, heig, hT, hc, hpD_int, hbd⟩ := hsp
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_isBounded hD_bdd
  have hφ_meas : Measurable (dirichletBoundaryFactor α D T) :=
    measurable_dirichletBoundaryFactor α D T
  have hφ_pos : ∀ x ∈ D, 0 < dirichletBoundaryFactor α D T x :=
    fun _ hx ↦ dirichletBoundaryFactor_pos α hD_open hDc hT hx
  have hφ_int : IntegrableOn (dirichletBoundaryFactor α D T) D volume := by
    refine (integrableOn_const (C := (1 : ℝ)) hD_bdd.measure_lt_top.ne).mono'
      hφ_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x _
    rw [Real.norm_of_nonneg (dirichletBoundaryFactor_nonneg α D T x)]
    exact dirichletBoundaryFactor_le_one hα.le D T x
  have hφ2_int : IntegrableOn (fun x ↦ dirichletBoundaryFactor α D T x ^ 2) D volume := by
    refine (integrableOn_const (C := (1 : ℝ)) hD_bdd.measure_lt_top.ne).mono'
      (hφ_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x _
    have h0 := dirichletBoundaryFactor_nonneg α D T x
    have h1 := dirichletBoundaryFactor_le_one hα.le D T x
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact (mul_le_of_le_one_right h0 h1).trans h1
  have hφ2_pos : 0 < ∫ x in D, dirichletBoundaryFactor α D T x ^ 2 :=
    setIntegral_pos_of_pos_on_isOpen hD_open hD_ne (fun x hx ↦ sq_pos_of_pos (hφ_pos x hx)) hφ2_int
  exact ⟨heig, hT, hc, hφ_meas, hφ_pos, hφ_int, hφ2_int, hφ2_pos, hpD_int, hbd⟩

/-- Two-sided exponential trace sandwich
$m\,e^{-\lambda t} \le \int_D p_D(t, x, x)\,dx \le M\,e^{-\lambda t}$ on $t \ge T$ for any
nonempty bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfying
`SatisfiesLargeTimeSpectralBounds`. -/
theorem exists_trace_bounds (hd : 1 ≤ d)
    (hsp : SatisfiesLargeTimeSpectralBounds pD D α eig T c)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ t ≥ T,
      m * Real.exp (-eig * t) ≤ (∫ x in D, pD t x x) ∧
        (∫ x in D, pD t x x) ≤ M * Real.exp (-eig * t) :=
  (hsp.satisfiesIntrinsicUltracontractivity hd hD_open hD_bdd hD_ne).exists_trace_bounds
    hD_open.measurableSet

/-- Exact limit $\lim_{t \to \infty} -\log(\int_D p_D(t, x, x)\,dx) / t = \lambda$ under
`SatisfiesLargeTimeSpectralBounds` on any nonempty bounded open set $D \subseteq \mathbb{R}^d$
($d \ge 1$). -/
theorem tendsto_neg_log_trace_div (hd : 1 ≤ d)
    (hsp : SatisfiesLargeTimeSpectralBounds pD D α eig T c)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty) :
    Tendsto (fun t : ℝ ↦ -Real.log (∫ x in D, pD t x x) / t) atTop (nhds eig) :=
  (hsp.satisfiesIntrinsicUltracontractivity hd hD_open hD_bdd hD_ne).tendsto_neg_log_trace_div
    hD_open.measurableSet

/-- Identification of `principalDirichletEigenvalue` $= \lambda$ under
`SatisfiesLargeTimeSpectralBounds` on any nonempty bounded open set $D \subseteq \mathbb{R}^d$
($d \ge 1$). -/
theorem principalDirichletEigenvalue_eq (hd : 1 ≤ d)
    (hsp : SatisfiesLargeTimeSpectralBounds pD D α eig T c)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty) :
    principalDirichletEigenvalue pD D volume = eig :=
  (hsp.satisfiesIntrinsicUltracontractivity hd hD_open hD_bdd hD_ne).principalDirichletEigenvalue_eq
    hD_open.measurableSet

end SatisfiesLargeTimeSpectralBounds

/-- Domain antitonicity $\lambda_1^{D_2}(p_{D_2}) \le \lambda_1^{D_1}(p_{D_1})$ across nested
measurable sets $D_1 \subseteq D_2$ satisfying `SatisfiesIntrinsicUltracontractivity` whenever
$p_{D_1}(t, x, x) \le p_{D_2}(t, x, x)$ on $D_1$ eventually as $t \to \infty$. -/
theorem principalDirichletEigenvalue_anti_domain_of_intrinsicUltracontractivity
    {pD₁ pD₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} {eig₁ T₁ c₁ eig₂ T₂ c₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hD₁_meas : MeasurableSet D₁) (hD₂_meas : MeasurableSet D₂)
    (hiu₁ : SatisfiesIntrinsicUltracontractivity pD₁ D₁ eig₁ T₁ c₁ φ₁)
    (hiu₂ : SatisfiesIntrinsicUltracontractivity pD₂ D₂ eig₂ T₂ c₂ φ₂)
    (hsub : D₁ ⊆ D₂) (hle : ∀ᶠ t in atTop, ∀ x ∈ D₁, pD₁ t x x ≤ pD₂ t x x) :
    principalDirichletEigenvalue pD₂ D₂ volume ≤ principalDirichletEigenvalue pD₁ D₁ volume := by
  rw [hiu₁.principalDirichletEigenvalue_eq hD₁_meas,
    hiu₂.principalDirichletEigenvalue_eq hD₂_meas]
  have htend₁ := hiu₁.tendsto_neg_log_trace_div hD₁_meas
  have htend₂ := hiu₂.tendsto_neg_log_trace_div hD₂_meas
  obtain ⟨m₁, _, hm₁, _, htr₁⟩ := hiu₁.exists_trace_bounds hD₁_meas
  have hint₁ := hiu₁.2.2.2.2.2.2.2.2.1
  have hint₂ := hiu₂.2.2.2.2.2.2.2.2.1
  refine le_of_tendsto_of_tendsto htend₂ htend₁ ?_
  filter_upwards [hle, eventually_ge_atTop (max T₁ T₂)] with t ht_le ht
  have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : T₂ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := hiu₁.threshold_pos.trans_le ht₁
  have htrace_le : (∫ x in D₁, pD₁ t x x) ≤ ∫ x in D₂, pD₂ t x x := by
    calc (∫ x in D₁, pD₁ t x x)
        ≤ ∫ x in D₁, pD₂ t x x :=
          setIntegral_mono_on (hint₁ t ht₁) ((hint₂ t ht₂).mono_set hsub) hD₁_meas ht_le
      _ ≤ ∫ x in D₂, pD₂ t x x := by
          refine setIntegral_mono_set (hint₂ t ht₂) ?_ (Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem hD₂_meas] with x hx
          exact hiu₂.diag_nonneg ht₂ hx
  have hpos₁ : 0 < ∫ x in D₁, pD₁ t x x := lt_of_lt_of_le (by positivity) (htr₁ t ht₁).1
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hpos₁ htrace_le)) ht0.le

/-- Domain antitonicity $\lambda_1^{D_2}(p_{D_2}) \le \lambda_1^{D_1}(p_{D_1})$ across nested
nonempty bounded open sets $D_1 \subseteq D_2 \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfying
`SatisfiesLargeTimeSpectralBounds` whenever $p_{D_1}(t, x, x) \le p_{D_2}(t, x, x)$ on $D_1$
eventually as $t \to \infty$. -/
theorem principalDirichletEigenvalue_anti_domain (hd : 1 ≤ d)
    {pD₁ pD₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} {α₁ α₂ eig₁ eig₂ T₁ T₂ c₁ c₂ : ℝ}
    (hsp₁ : SatisfiesLargeTimeSpectralBounds pD₁ D₁ α₁ eig₁ T₁ c₁)
    (hsp₂ : SatisfiesLargeTimeSpectralBounds pD₂ D₂ α₂ eig₂ T₂ c₂)
    (hD₁_open : IsOpen D₁) (hD₂_open : IsOpen D₂) (hD₂_bdd : Bornology.IsBounded D₂)
    (hD₁_ne : D₁.Nonempty) (hsub : D₁ ⊆ D₂)
    (hle : ∀ᶠ t in atTop, ∀ x ∈ D₁, pD₁ t x x ≤ pD₂ t x x) :
    principalDirichletEigenvalue pD₂ D₂ volume ≤ principalDirichletEigenvalue pD₁ D₁ volume :=
  principalDirichletEigenvalue_anti_domain_of_intrinsicUltracontractivity
    hD₁_open.measurableSet hD₂_open.measurableSet
    (hsp₁.satisfiesIntrinsicUltracontractivity hd hD₁_open (hD₂_bdd.subset hsub) hD₁_ne)
    (hsp₂.satisfiesIntrinsicUltracontractivity hd hD₂_open hD₂_bdd (hD₁_ne.mono hsub))
    hsub hle

/-- Eigenvalue comparison from eventual pointwise survival comparison: if
$\mathrm{survivalProb}\,p_{D_1}\,D_1\,t\,x_1 \le \mathrm{survivalProb}\,p_{D_2}\,D_2\,t\,x_2$
eventually as $t \to \infty$ for some $x_1 \in D_1$ and $x_2 \in D_2$ on open domains whose
kernels satisfy `SatisfiesIntrinsicUltracontractivity`, then
$\lambda_1^{D_2}(p_{D_2}) \le \lambda_1^{D_1}(p_{D_1})$. -/
theorem principalDirichletEigenvalue_le_of_survivalProb_le
    {pD₁ pD₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hD₁_open : IsOpen D₁) (hD₂_open : IsOpen D₂)
    {eig₁ T₁ c₁ eig₂ T₂ c₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hiu₁ : SatisfiesIntrinsicUltracontractivity pD₁ D₁ eig₁ T₁ c₁ φ₁)
    (hiu₂ : SatisfiesIntrinsicUltracontractivity pD₂ D₂ eig₂ T₂ c₂ φ₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ D₁) (hx₂ : x₂ ∈ D₂)
    (hint₁ : ∀ t ≥ T₁, IntegrableOn (fun y ↦ pD₁ t x₁ y) D₁ volume)
    (hint₂ : ∀ t ≥ T₂, IntegrableOn (fun y ↦ pD₂ t x₂ y) D₂ volume)
    (hle : ∀ᶠ t in atTop,
      survivalProb pD₁ D₁ t x₁ volume ≤ survivalProb pD₂ D₂ t x₂ volume) :
    principalDirichletEigenvalue pD₂ D₂ volume ≤
      principalDirichletEigenvalue pD₁ D₁ volume := by
  have hlim₁ := hiu₁.tendsto_neg_log_survivalProb_eigenvalue hD₁_open hx₁ hint₁
  have hlim₂ := hiu₂.tendsto_neg_log_survivalProb_eigenvalue hD₂_open hx₂ hint₂
  obtain ⟨m₁, _, hm₁_pos, _, hsurv₁⟩ := hiu₁.exists_survivalProb_bounds hD₁_open hx₁ hint₁
  have hpos₁ : ∀ᶠ t in atTop, 0 < survivalProb pD₁ D₁ t x₁ volume := by
    filter_upwards [eventually_ge_atTop T₁] with t ht
    exact (mul_pos hm₁_pos (Real.exp_pos _)).trans_le (hsurv₁ t ht).1
  refine le_of_tendsto_of_tendsto hlim₂ hlim₁ ?_
  filter_upwards [hle, hpos₁, eventually_gt_atTop (0 : ℝ)] with t ht_le ht_pos ht0
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ht_pos ht_le)) ht0.le

/-- Exact eigenvalue evaluation $\lambda_1^D(p_{\mathrm{spec}}) = \lambda$ for
`spectralModelKernel` on any nonempty bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem principalDirichletEigenvalue_spectralModelKernel (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty)
    {α eig T : ℝ} (hα : 0 < α) (heig : 0 < eig) (hT : 0 < T) :
    principalDirichletEigenvalue (spectralModelKernel D α eig T) D volume = eig :=
  (satisfiesLargeTimeSpectralBounds_spectralModelKernel hD_open.measurableSet hD_bdd hα heig
    hT).principalDirichletEigenvalue_eq hd hD_open hD_bdd hD_ne

/-- Explicit `Nontrivial` positive realization of `SatisfiesIntrinsicUltracontractivity` on the
Euclidean unit ball in dimension $d \ge 1$. -/
theorem exists_satisfiesIntrinsicUltracontractivity (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (D : Set (EuclideanSpace ℝ (Fin d)))
      (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      D.Nonempty ∧ SatisfiesIntrinsicUltracontractivity pD D 1 1 1 φ :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, Metric.ball 0 1,
    spectralModelKernel (Metric.ball 0 1) 1 1 1,
    dirichletBoundaryFactor 1 (Metric.ball 0 1) 1,
    Metric.nonempty_ball.mpr zero_lt_one,
    SatisfiesLargeTimeSpectralBounds.satisfiesIntrinsicUltracontractivity hd
      (satisfiesLargeTimeSpectralBounds_spectralModelKernel measurableSet_ball
        Metric.isBounded_ball zero_lt_one zero_lt_one zero_lt_one)
      Metric.isOpen_ball Metric.isBounded_ball (Metric.nonempty_ball.mpr zero_lt_one)⟩

/-- Non-tautology witness: the identically zero kernel refutes
`SatisfiesIntrinsicUltracontractivity` on the Euclidean unit ball for every profile $\varphi$. -/
theorem not_satisfiesIntrinsicUltracontractivity_zero (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ SatisfiesIntrinsicUltracontractivity
      (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (Metric.ball 0 1) 1 1 1 φ := by
  rintro ⟨_, _, _, _, hφ_pos, _, _, _, _, hbd⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 1 :=
    Metric.mem_ball_self zero_lt_one
  have hlo := (hbd 1 le_rfl 0 h0_mem 0 h0_mem).1
  simp only [inv_one, one_mul, Pi.zero_apply] at hlo
  have hpos : 0 < Real.exp (-1 * 1) * φ 0 * φ 0 :=
    mul_pos (mul_pos (Real.exp_pos _) (hφ_pos 0 h0_mem)) (hφ_pos 0 h0_mem)
  linarith

/-- Explicit `Nontrivial` negative witness for `SatisfiesIntrinsicUltracontractivity`. -/
theorem exists_not_satisfiesIntrinsicUltracontractivity (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (D : Set (EuclideanSpace ℝ (Fin d)))
      (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ φ, ¬ SatisfiesIntrinsicUltracontractivity pD D 1 1 1 φ :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, Metric.ball 0 1, 0,
    not_satisfiesIntrinsicUltracontractivity_zero⟩

end IntrinsicUltracontractivity

end ProbabilityTheory
