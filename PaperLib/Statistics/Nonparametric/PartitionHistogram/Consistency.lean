module

public import PaperLib.Statistics.Nonparametric.PartitionHistogram.Defs
public import Mathlib.Probability.Moments.Variance

/-!
# Partition Histogram Moments, Mean-Square Consistency, and Convergence in Probability

This module establishes the finite-sample moment identities, transfer to general independent
identically distributed families, sharp mean-square consistency characterization, and convergence in
probability for `PaperLib.ProbabilityTheory.partitionHistogram` under product probability
measures:

- Exact finite-sample $L^p$ membership, expectation, variance, variance upper bound, and
  bias-variance MSE decomposition under Mathlib's canonical product measure
  `MeasureTheory.Measure.pi (fun _ : κ ↦ μ)`, together with joint pushforward and moment transfers
  to general independent identically distributed families (`ProbabilityTheory.iIndepFun`).
- Automatic global Bochner integrability of nonnegative measurable densities of finite measures,
  asymptotic unbiasedness along arbitrary filters under vanishing cell extended diameter or
  partition mesh, variance vanishing and mean-square consistency sufficiency at all continuity
  points (including $f(x) = 0$), sharp necessary and sufficient condition
  $N_k \nu_{\mathbb{R}}(C_k) \to \infty$ when $f(x) > 0$ on atomless extended metric spaces with
  measurable open sets, and convergence in probability in both non-strict and strict tail forms.

## Main results

- `PaperLib.ProbabilityTheory.memLp_partitionHistogram_pi`,
  `PaperLib.ProbabilityTheory.integral_partitionHistogram_pi`,
  `PaperLib.ProbabilityTheory.integral_partitionHistogram_of_restrict_withDensity_pi`,
  `PaperLib.ProbabilityTheory.variance_partitionHistogram_pi`,
  `PaperLib.ProbabilityTheory.integral_sub_sq_partitionHistogram_pi_of_measurableSet`,
  `PaperLib.ProbabilityTheory.integral_sub_sq_partitionHistogram_pi`: $L^p$ integrability, exact
  finite-sample expectation, variance, and bias-variance MSE identity under product probability
  measures.
- `PaperLib.ProbabilityTheory.map_pi_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_partitionHistogram_iIndepFun_eq_pi`,
  `PaperLib.ProbabilityTheory.variance_partitionHistogram_iIndepFun_eq_pi`,
  `PaperLib.ProbabilityTheory.integral_sub_sq_partitionHistogram_iIndepFun_eq_pi`,
  `PaperLib.ProbabilityTheory.integral_partitionHistogram_iIndepFun`,
  `PaperLib.ProbabilityTheory.variance_partitionHistogram_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_sub_sq_partitionHistogram_iIndepFun`: joint pushforward law
  and transfer to general independent identically distributed random variables.
- `PaperLib.ProbabilityTheory.integrable_of_withDensity_isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_integral_partitionHistogram_of_tendsto_ediam`,
  `PaperLib.ProbabilityTheory.tendsto_variance_partitionHistogram_of_tendsto_ediam`,
  `PaperLib.ProbabilityTheory.tendsto_mse_partitionHistogram_of_tendsto_ediam`,
  `PaperLib.ProbabilityTheory.tendsto_mse_partitionHistogram_of_tendsto_mul_measureReal`,
  `PaperLib.ProbabilityTheory.tendsto_mse_partitionHistogram_iff_of_tendsto_ediam`,
  `PaperLib.ProbabilityTheory.tendsto_mse_partitionHistogram_iff`: asymptotic unbiasedness,
  variance vanishing, mean-square consistency sufficiency, and sharp iff characterization when
  $f(x) > 0$.
- `PaperLib.ProbabilityTheory.tendsto_measure_abs_partitionHistogram_sub_ge_zero`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_partitionHistogram_sub_ge_zero`,
  `PaperLib.ProbabilityTheory.tendsto_measure_abs_partitionHistogram_sub_gt_zero`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_partitionHistogram_sub_gt_zero`: convergence
  in probability from mean-square consistency.

## References

- B. L. S. Prakasa Rao, *Nonparametric Functional Estimation*, Academic Press, 1983,
  doi:10.1016/c2013-0-11326-8.
- L. Györfi, M. Kohler, A. Krzyżak, and H. Walk, *A Distribution-Free Theory of Nonparametric
  Regression*, Springer Series in Statistics, Springer-Verlag, New York, 2002,
  doi:10.1007/b97848.
- L. Devroye and G. Lugosi, *Combinatorial Methods in Density Estimation*, Springer Series in
  Statistics, Springer-Verlag, New York, 2001, doi:10.1007/978-1-4613-0125-7.
- D. W. Scott, *Multivariate Density Estimation*, John Wiley & Sons, 2015,
  doi:10.1002/9781118575574.
-/

public section

section PartitionHistogramMoments

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

variable {E : Type*}

/-- Under the product probability measure $\mu^{\otimes \kappa}$ on $E^\kappa$, the partition
histogram estimator at $x \in E$ belongs to $L^p(\mu^{\otimes \kappa})$ for every
$p \in [0, \infty]$ whenever `partitionCell P x` is measurable. -/
theorem memLp_partitionHistogram_pi [MeasurableSpace E]
    {P : Set (Set E)} (ν μ : Measure E) [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {x : E}
    (hx : MeasurableSet (partitionCell P x)) (p : ℝ≥0∞) :
    MemLp (fun S : κ → E ↦ partitionHistogram P ν S x) p (Measure.pi fun _ : κ ↦ μ) := by
  let c : ℝ := 1 / |ν.real (partitionCell P x)|
  refine MemLp.of_bound (measurable_partitionHistogram_sample ν hx).aestronglyMeasurable c
    (Filter.Eventually.of_forall fun S ↦ ?_)
  rw [Real.norm_eq_abs, partitionHistogram_apply, abs_div,
    abs_of_nonneg (empiricalFiniteMeasure_real_nonneg S _)]
  exact div_le_div_of_nonneg_right (empiricalFiniteMeasure_real_le_one S _) (abs_nonneg _)

/-- Exact finite-sample expectation of `partitionHistogram` under the product measure
$\mu^{\otimes \kappa}$: for a nonempty finite index type $\kappa$ and $x \in C \in P$ in a
pairwise-disjoint family $P$ with $C$ measurable,
$\mathbb{E}[f_S(x)] = \mu_{\mathbb{R}}(C) / \nu_{\mathbb{R}}(C)$. -/
theorem integral_partitionHistogram_pi [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] [Nonempty κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ) =
      μ.real C / ν.real C := by
  simp_rw [partitionHistogram_eq_of_mem hdisj ν _ hCP hx, div_eq_mul_inv]
  rw [integral_mul_const, integral_empiricalFiniteMeasure_real_pi μ hC_meas, ← div_eq_mul_inv]

/-- When $\mu$ agrees on $C$ with $\nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$ for
$f \ge 0$ $\nu$-a.e. on $C$ and $f$ integrable on $C$, the expectation of `partitionHistogram`
over a nonempty finite sample under $\mu^{\otimes \kappa}$ equals the cell average
$(\nu_{\mathbb{R}}(C))^{-1} \int_C f\,\mathrm{d}\nu$. -/
theorem integral_partitionHistogram_of_restrict_withDensity_pi [MeasurableSpace E]
    {P : Set (Set E)} (ν μ : Measure E) [IsProbabilityMeasure μ] {f : E → ℝ} {C : Set E}
    (hμC : μ.restrict C = (ν.withDensity fun t ↦ ENNReal.ofReal (f t)).restrict C)
    (hf_nn : 0 ≤ᵐ[ν.restrict C] f) {κ : Type*} [Fintype κ] [Nonempty κ]
    (hdisj : P.PairwiseDisjoint id) (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    (hf_int : IntegrableOn f C ν) {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ) =
      (ν.real C)⁻¹ * ∫ t in C, f t ∂ν := by
  rw [integral_partitionHistogram_pi hdisj ν μ hCP hC_meas hx, Measure.real,
    ← Measure.restrict_apply_univ, hμC, Measure.restrict_apply_univ, withDensity_apply _ hC_meas,
    ← integral_eq_lintegral_of_nonneg_ae hf_nn hf_int.aestronglyMeasurable, div_eq_inv_mul]

/-- When $\mu = \nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$ with $f \ge 0$ $\nu$-a.e. and
$f$ integrable on $C$, the expectation of `partitionHistogram` over a nonempty finite sample under
$\mu^{\otimes \kappa}$ equals $(\nu_{\mathbb{R}}(C))^{-1} \int_C f\,\mathrm{d}\nu$. -/
theorem integral_partitionHistogram_withDensity_pi [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν : Measure E) {f : E → ℝ}
    (hf_nn : 0 ≤ᵐ[ν] f) [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {κ : Type*} [Fintype κ] [Nonempty κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    (hf_int : IntegrableOn f C ν) {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, partitionHistogram P ν S x
      ∂Measure.pi (fun _ : κ ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)) =
      (ν.real C)⁻¹ * ∫ t in C, f t ∂ν :=
  integral_partitionHistogram_of_restrict_withDensity_pi ν _ rfl (ae_restrict_of_ae hf_nn)
    hdisj hCP hC_meas hf_int hx

/-- Exact finite-sample variance of `partitionHistogram` under the product measure
$\mu^{\otimes \kappa}$ over a nonempty finite index type $\kappa$:
$\mathrm{Var}(f_S(x)) = \mu_{\mathbb{R}}(C)(1 - \mu_{\mathbb{R}}(C)) /
(|\kappa| \nu_{\mathbb{R}}(C)^2)$. -/
theorem variance_partitionHistogram_pi [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] [Nonempty κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    {x : E} (hx : x ∈ C) :
    variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) =
      μ.real C * (1 - μ.real C) / ((Fintype.card κ : ℝ) * (ν.real C) ^ 2) := by
  let Y : E → ℝ := C.indicator fun _ ↦ (1 : ℝ)
  have hY_mem : MemLp Y 2 μ := by
    refine MemLp.of_bound (measurable_const.indicator hC_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [Y]
    by_cases hu : u ∈ C <;> simp [hu]
  have hY_exp : ∫ u, Y u ∂μ = μ.real C := by
    dsimp [Y]
    rw [integral_indicator hC_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hY_sq : Y ^ 2 = Y := by ext u; dsimp [Y]; by_cases hu : u ∈ C <;> simp [hu]
  have hY_var : variance Y μ = μ.real C * (1 - μ.real C) := by
    rw [variance_eq_sub hY_mem, hY_sq, hY_exp]; ring
  have h_eq_sum : (fun S : κ → E ↦ partitionHistogram P ν S x) =
      fun S ↦ (((Fintype.card κ : ℕ) : ℝ)⁻¹ / ν.real C) * ∑ j : κ, Y (S j) := by
    ext S; rw [partitionHistogram_eq_sum_indicator_of_mem hdisj ν S hCP hC_meas hx,
      mul_div_right_comm]
  rw [h_eq_sum, variance_const_mul]
  have h_sum_pi := variance_sum_pi (μ := fun _ : κ ↦ μ) (X := fun _ : κ ↦ Y) (fun _ ↦ hY_mem)
  have h_fn : (∑ j : κ, fun S : κ → E ↦ Y (S j)) = fun S ↦ ∑ j : κ, Y (S j) := by ext S; simp
  rw [← h_fn, h_sum_pi]
  simp only [hY_var, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hν : ν.real C = 0
  · simp [hν]
  · field_simp [hcard_ne, hν]

/-- Variance identity for `partitionHistogram` under $\mu^{\otimes \kappa}$ in terms of its
expectation $\mathbb{E}[f_S(x)]$: when $\kappa$ is nonempty and $0 < \nu(C) < \infty$,
$\mathrm{Var}(f_S(x)) = \mathbb{E}[f_S(x)] / (|\kappa| \nu_{\mathbb{R}}(C)) -
\mathbb{E}[f_S(x)]^2 / |\kappa|$. -/
theorem variance_partitionHistogram_pi_eq_sub [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] [Nonempty κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    (hpos : 0 < ν C) (hfin : ν C ≠ ⊤) {x : E} (hx : x ∈ C) :
    variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) =
      (∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ)) /
        ((Fintype.card κ : ℝ) * ν.real C) -
        (∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ)) ^ 2 /
          (Fintype.card κ : ℝ) := by
  rw [variance_partitionHistogram_pi hdisj ν μ hCP hC_meas hx,
    integral_partitionHistogram_pi hdisj ν μ hCP hC_meas hx]
  have hcard_ne : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hν_ne : ν.real C ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin).ne'
  field_simp [hcard_ne, hν_ne]

/-- Upper bound on the variance of `partitionHistogram` under $\mu^{\otimes \kappa}$ for a nonempty
finite index type $\kappa$:
$\mathrm{Var}(f_S(x)) \le \mathbb{E}[f_S(x)] / (|\kappa| \nu_{\mathbb{R}}(C))$. -/
theorem variance_partitionHistogram_pi_le [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] [Nonempty κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    {x : E} (hx : x ∈ C) :
    variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) ≤
      (∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ)) /
        ((Fintype.card κ : ℝ) * ν.real C) := by
  rw [variance_partitionHistogram_pi hdisj ν μ hCP hC_meas hx,
    integral_partitionHistogram_pi hdisj ν μ hCP hC_meas hx]
  by_cases hν : ν.real C = 0
  · simp [hν]
  · have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hν_pos : 0 < ν.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hν)
    have h_rhs : (μ.real C / ν.real C) / ((Fintype.card κ : ℝ) * ν.real C) =
        μ.real C / ((Fintype.card κ : ℝ) * (ν.real C) ^ 2) := by
      field_simp [hcard_pos.ne', hν]
    rw [h_rhs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [measureReal_nonneg (μ := μ) (s := C)]

/-- **Bias-variance mean-square error decomposition** for `partitionHistogram` under the product
measure $\mu^{\otimes \kappa}$ over any finite index type $\kappa$ whenever `partitionCell P x` is
measurable. -/
theorem integral_sub_sq_partitionHistogram_pi_of_measurableSet [MeasurableSpace E]
    {P : Set (Set E)} (ν μ : Measure E) [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
    {x : E} (hx : MeasurableSet (partitionCell P x)) (y : ℝ) :
    ∫ S : κ → E, (partitionHistogram P ν S x - y) ^ 2 ∂Measure.pi (fun _ : κ ↦ μ) =
      (∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ) - y) ^ 2 +
        variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) := by
  let Z : (κ → E) → ℝ := fun S ↦ partitionHistogram P ν S x
  let m : ℝ := ∫ S : κ → E, Z S ∂Measure.pi (fun _ : κ ↦ μ)
  have hZ_lp : MemLp Z 2 (Measure.pi fun _ : κ ↦ μ) := memLp_partitionHistogram_pi ν μ hx 2
  have hZ_int : Integrable Z (Measure.pi fun _ : κ ↦ μ) := hZ_lp.integrable one_le_two
  have hZm_sq : Integrable (fun S ↦ (Z S - m) ^ 2) (Measure.pi fun _ : κ ↦ μ) :=
    (hZ_lp.sub (memLp_const m)).integrable_sq
  have hZm_lin : Integrable (fun S ↦ 2 * (m - y) * (Z S - m)) (Measure.pi fun _ : κ ↦ μ) :=
    (hZ_int.sub (integrable_const m)).const_mul _
  have h12 : Integrable (fun S ↦ (Z S - m) ^ 2 + 2 * (m - y) * (Z S - m))
      (Measure.pi fun _ : κ ↦ μ) := hZm_sq.add hZm_lin
  have h_var : variance Z (Measure.pi fun _ : κ ↦ μ) =
      ∫ S : κ → E, (Z S - m) ^ 2 ∂Measure.pi (fun _ : κ ↦ μ) :=
    variance_eq_integral hZ_lp.aemeasurable
  have h_cross_zero : ∫ S : κ → E, (Z S - m) ∂Measure.pi (fun _ : κ ↦ μ) = 0 := by
    rw [integral_sub hZ_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have h_alg : (fun S : κ → E ↦ (partitionHistogram P ν S x - y) ^ 2) =
      fun S ↦ ((Z S - m) ^ 2 + 2 * (m - y) * (Z S - m)) + (m - y) ^ 2 := by
    ext S; dsimp only [Z]; ring
  rw [h_alg, integral_add h12 (integrable_const _), integral_add hZm_sq hZm_lin,
    integral_const_mul, h_cross_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul,
    ← h_var]
  dsimp only [Z, m]; ring

/-- **Bias-variance mean-square error decomposition** for `partitionHistogram` under the product
measure $\mu^{\otimes \kappa}$ over any finite index type $\kappa$ when $P$ is pairwise disjoint
and $x \in C \in P$ with $C$ measurable. -/
theorem integral_sub_sq_partitionHistogram_pi [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C) {x : E}
    (hx : x ∈ C) (y : ℝ) :
    ∫ S : κ → E, (partitionHistogram P ν S x - y) ^ 2 ∂Measure.pi (fun _ : κ ↦ μ) =
      (∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ) - y) ^ 2 +
        variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) :=
  integral_sub_sq_partitionHistogram_pi_of_measurableSet ν μ
    (partitionCell_eq_of_mem hdisj hCP hx ▸ hC_meas) y

end PaperLib.ProbabilityTheory

end PartitionHistogramMoments

section PartitionHistogramIndependentTransfer

open MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

variable {E : Type*}

/-- For a mutually independent family $X : \kappa \to \Omega \to E$ of almost-everywhere measurable
random elements indexed by a finite type $\kappa$ with common marginal law
$(X_i)_* P_\Omega = \mu$, the joint tuple $\omega \mapsto (X_i(\omega))_{i \in \kappa}$ has
pushforward law $\mu^{\otimes \kappa}$. -/
theorem map_pi_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {μ : Measure E} {κ : Type*} [Fintype κ]
    {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ) :
    P_Ω.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : κ ↦ μ) := by
  rw [hX_indep.map_fun_eq_pi_map hX_meas]
  simp_rw [hX_map]

private lemma integral_comp_iIndepFun_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {μ : Measure E} {κ : Type*} [Fintype κ]
    {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {φ : (κ → E) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (fun i ↦ X i ω) ∂P_Ω = ∫ S, φ S ∂Measure.pi (fun _ : κ ↦ μ) := by
  have hmap := map_pi_of_iIndepFun hX_meas hX_indep hX_map
  have h1 := integral_map (AEMeasurable.of_eval hX_meas) hφ.aestronglyMeasurable
  rw [hmap] at h1
  exact h1.symm

private lemma variance_comp_iIndepFun_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {μ : Measure E} {κ : Type*} [Fintype κ]
    {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {φ : (κ → E) → ℝ} (hφ : Measurable φ) :
    variance (fun ω ↦ φ (fun i ↦ X i ω)) P_Ω = variance φ (Measure.pi fun _ : κ ↦ μ) := by
  have hmap := map_pi_of_iIndepFun hX_meas hX_indep hX_map
  have h_comp : (fun ω ↦ φ (fun i ↦ X i ω)) = φ ∘ (fun ω i ↦ X i ω) := rfl
  rw [h_comp, ← variance_map (hmap ▸ hφ.aemeasurable) (.of_eval hX_meas), hmap]

private lemma measurable_partitionHistogram_sample_of_or [MeasurableSpace E] {P : Set (Set E)}
    (ν : Measure E) {κ : Type*} [Fintype κ] {x : E}
    (hx : IsEmpty κ ∨ MeasurableSet (partitionCell P x)) :
    Measurable (fun S : κ → E ↦ partitionHistogram P ν S x) := by
  rcases hx with h_emp | hx_meas
  · exact (funext fun S ↦ @partitionHistogram_of_isEmpty E _ P ν κ _ h_emp S x) ▸ measurable_const
  · exact measurable_partitionHistogram_sample ν hx_meas

/-- Whenever $\kappa$ is empty or `partitionCell P x` is measurable, the expectation of
`partitionHistogram` evaluated along an independent identically distributed family
$X : \kappa \to \Omega \to E$ equals its expectation under $\mu^{\otimes \kappa}$. -/
theorem integral_partitionHistogram_iIndepFun_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {P : Set (Set E)} (ν μ : Measure E)
    {κ : Type*} [Fintype κ] {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {x : E} (hx : IsEmpty κ ∨ MeasurableSet (partitionCell P x)) :
    ∫ ω, partitionHistogram P ν (fun i ↦ X i ω) x ∂P_Ω =
      ∫ S : κ → E, partitionHistogram P ν S x ∂Measure.pi (fun _ : κ ↦ μ) :=
  integral_comp_iIndepFun_eq_pi hX_meas hX_indep hX_map
    (measurable_partitionHistogram_sample_of_or ν hx)

/-- Whenever $\kappa$ is empty or `partitionCell P x` is measurable, the variance of
`partitionHistogram` evaluated along an independent identically distributed family
$X : \kappa \to \Omega \to E$ equals its variance under $\mu^{\otimes \kappa}$. -/
theorem variance_partitionHistogram_iIndepFun_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {P : Set (Set E)} (ν μ : Measure E)
    {κ : Type*} [Fintype κ] {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {x : E} (hx : IsEmpty κ ∨ MeasurableSet (partitionCell P x)) :
    variance (fun ω ↦ partitionHistogram P ν (fun i ↦ X i ω) x) P_Ω =
      variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) :=
  variance_comp_iIndepFun_eq_pi hX_meas hX_indep hX_map
    (φ := fun S ↦ partitionHistogram P ν S x) (measurable_partitionHistogram_sample_of_or ν hx)

/-- Whenever $\kappa$ is empty or `partitionCell P x` is measurable, the mean-square error of
`partitionHistogram` about $y \in \mathbb{R}$ along an independent identically distributed family
$X : \kappa \to \Omega \to E$ equals its mean-square error under $\mu^{\otimes \kappa}$. -/
theorem integral_sub_sq_partitionHistogram_iIndepFun_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {P : Set (Set E)} (ν μ : Measure E)
    {κ : Type*} [Fintype κ] {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {x : E} (hx : IsEmpty κ ∨ MeasurableSet (partitionCell P x)) (y : ℝ) :
    ∫ ω, (partitionHistogram P ν (fun i ↦ X i ω) x - y) ^ 2 ∂P_Ω =
      ∫ S : κ → E, (partitionHistogram P ν S x - y) ^ 2 ∂Measure.pi (fun _ : κ ↦ μ) :=
  integral_comp_iIndepFun_eq_pi hX_meas hX_indep hX_map
    (((measurable_partitionHistogram_sample_of_or ν hx).sub measurable_const).pow_const 2)

/-- Transfer of expectation from $\mu^{\otimes \kappa}$ to an arbitrary independent identically
distributed family $X : \kappa \to \Omega \to E$ on $(\Omega, P_\Omega)$ indexed by a nonempty
finite type $\kappa$. -/
theorem integral_partitionHistogram_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id)
    (ν μ : Measure E) [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [Nonempty κ]
    {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C) {x : E} (hx : x ∈ C) :
    ∫ ω, partitionHistogram P ν (fun i ↦ X i ω) x ∂P_Ω = μ.real C / ν.real C := by
  have hcell : MeasurableSet (partitionCell P x) := partitionCell_eq_of_mem hdisj hCP hx ▸ hC_meas
  rw [integral_partitionHistogram_iIndepFun_eq_pi ν μ hX_meas hX_indep hX_map (Or.inr hcell)]
  exact integral_partitionHistogram_pi hdisj ν μ hCP hC_meas hx

/-- Transfer of variance from $\mu^{\otimes \kappa}$ to an arbitrary independent identically
distributed family $X : \kappa \to \Omega \to E$ on $(\Omega, P_\Omega)$ indexed by a nonempty
finite type $\kappa$. -/
theorem variance_partitionHistogram_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id)
    (ν μ : Measure E) [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [Nonempty κ]
    {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C) {x : E} (hx : x ∈ C) :
    variance (fun ω ↦ partitionHistogram P ν (fun i ↦ X i ω) x) P_Ω =
      μ.real C * (1 - μ.real C) / ((Fintype.card κ : ℝ) * (ν.real C) ^ 2) := by
  have hcell : MeasurableSet (partitionCell P x) := partitionCell_eq_of_mem hdisj hCP hx ▸ hC_meas
  rw [variance_partitionHistogram_iIndepFun_eq_pi ν μ hX_meas hX_indep hX_map (Or.inr hcell)]
  exact variance_partitionHistogram_pi hdisj ν μ hCP hC_meas hx

/-- Transfer of the bias-variance MSE decomposition to an arbitrary independent identically
distributed family $X : \kappa \to \Omega \to E$ on $(\Omega, P_\Omega)$ indexed by a finite type
$\kappa$. -/
theorem integral_sub_sq_partitionHistogram_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P_Ω : Measure Ω} {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id)
    (ν μ : Measure E) [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
    {X : κ → Ω → E} (hX_meas : ∀ i, AEMeasurable (X i) P_Ω)
    (hX_indep : iIndepFun X P_Ω) (hX_map : ∀ i, P_Ω.map (X i) = μ)
    {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C) {x : E} (hx : x ∈ C) (y : ℝ) :
    ∫ ω, (partitionHistogram P ν (fun i ↦ X i ω) x - y) ^ 2 ∂P_Ω =
      (∫ ω, partitionHistogram P ν (fun i ↦ X i ω) x ∂P_Ω - y) ^ 2 +
        variance (fun ω ↦ partitionHistogram P ν (fun i ↦ X i ω) x) P_Ω := by
  have hcell : MeasurableSet (partitionCell P x) := partitionCell_eq_of_mem hdisj hCP hx ▸ hC_meas
  rw [integral_sub_sq_partitionHistogram_iIndepFun_eq_pi ν μ hX_meas hX_indep hX_map
      (Or.inr hcell) y,
    integral_partitionHistogram_iIndepFun_eq_pi ν μ hX_meas hX_indep hX_map (Or.inr hcell),
    variance_partitionHistogram_iIndepFun_eq_pi ν μ hX_meas hX_indep hX_map (Or.inr hcell)]
  exact integral_sub_sq_partitionHistogram_pi_of_measurableSet ν μ hcell y

end PaperLib.ProbabilityTheory

end PartitionHistogramIndependentTransfer

section PartitionHistogramConsistency

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-- Any $\nu$-a.e. strongly measurable, $\nu$-a.e. nonnegative function $f : E \to \mathbb{R}$
whose density measure $\nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$ is finite is Bochner
integrable on $(E, \nu)$ (and hence on every measurable subset of $E$). -/
theorem integrable_of_withDensity_isFiniteMeasure {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {f : E → ℝ} (hf_meas : AEStronglyMeasurable f ν) (hf_nn : 0 ≤ᵐ[ν] f)
    [IsFiniteMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))] :
    Integrable f ν := by
  refine ⟨hf_meas, ?_⟩
  have h_ae : ∀ᵐ t ∂ν, ‖f t‖ₑ = ENNReal.ofReal (f t) :=
    hf_nn.mono fun t ht ↦ Real.eNorm_of_nonneg ht
  have h_eq : (∫⁻ t, ‖f t‖ₑ ∂ν) =
      (ν.withDensity fun t ↦ ENNReal.ofReal (f t)) Set.univ := by
    rw [lintegral_congr_ae h_ae, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ t, ‖f t‖ₑ ∂ν) < ⊤
  rw [h_eq]
  exact measure_lt_top (ν.withDensity fun t ↦ ENNReal.ofReal (f t)) Set.univ

private lemma eventually_one_le_of_tendsto_mul_atTop {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {g : ι → ℝ} (hscale : Tendsto (fun k ↦ (N k : ℝ) * g k) l atTop) :
    ∀ᶠ k in l, 1 ≤ N k := by
  refine (hscale.eventually (Filter.eventually_ge_atTop 1)).mono fun k hk ↦ ?_
  by_contra h0
  have hNk0 : N k = 0 := by omega
  simp [hNk0] at hk
  linarith

private lemma mse_eq_sq_of_eq_zero {E : Type*} [MeasurableSpace E]
    (P : Set (Set E)) (ν μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ} (hn : n = 0)
    (x : E) (y : ℝ) :
    ∫ S : Fin n → E, (partitionHistogram P ν S x - y) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ μ) = y ^ 2 := by
  subst hn
  simp_rw [partitionHistogram_zero, zero_sub, neg_sq]
  rw [integral_const, probReal_univ, one_smul]

/-- Asymptotic unbiasedness of `partitionHistogram` at a continuity point $x$ of $f$ under
vanishing cell extended diameter `Metric.ediam (C k) → 0` along a filter $l$. -/
theorem tendsto_integral_partitionHistogram_of_tendsto_ediam {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hN : ∀ᶠ k in l, 1 ≤ N k)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 (f x)) := by
  have h_congr : (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) =ᶠ[l]
      fun k ↦ (ν.real (C k))⁻¹ * ∫ t in C k, f t ∂ν := by
    filter_upwards [hdisj, hCP, hx, hmeas, hN, hint] with k hdisjk hCPk hxk hmeask hNk hintk
    have : Nonempty (Fin (N k)) := Fin.pos_iff_nonempty.mp hNk
    exact integral_partitionHistogram_withDensity_pi hdisjk ν hf_nn hCPk hmeask hintk hxk
  exact (tendsto_inv_measureReal_mul_setIntegral_of_tendsto_ediam hx hmeas hpos hfin hdiam hcont
    hint).congr' h_congr.symm

/-- Asymptotic unbiasedness of `partitionHistogram` at a continuity point $x$ of a $\nu$-a.e.
strongly measurable nonnegative density $f$ under `Metric.ediam (C k) → 0` (with cell
integrability deduced automatically from the probability density measure). -/
theorem tendsto_integral_partitionHistogram_of_tendsto_ediam_of_aestronglyMeasurable {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f ν) (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hN : ∀ᶠ k in l, 1 ≤ N k)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    (hcont : ContinuousAt f x) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 (f x)) :=
  tendsto_integral_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin hN hdiam
    hcont (Filter.Eventually.of_forall fun _ ↦
      (integrable_of_withDensity_isFiniteMeasure hf_meas hf_nn).integrableOn)

/-- Asymptotic unbiasedness of `partitionHistogram` at a continuity point $x$ of $f$ under
vanishing extended partition mesh `partitionEMesh (P k) → 0` along a filter $l$. -/
theorem tendsto_integral_partitionHistogram_of_tendsto_partitionEMesh {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hN : ∀ᶠ k in l, 1 ≤ N k)
    (hmesh : Tendsto (fun k ↦ partitionEMesh (P k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 (f x)) :=
  tendsto_integral_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin hN
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmesh
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (hCP.mono fun _ hk ↦ ediam_le_partitionEMesh hk))
    hcont hint

/-- Whenever the expectation of `partitionHistogram` converges to $y \in \mathbb{R}$ along a
nontrivial filter $l$, the limit $y$ is nonnegative. -/
theorem nonneg_of_tendsto_integral_partitionHistogram {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} {ι : Type*} {l : Filter ι} [NeBot l]
    {P : ι → Set (Set E)} {N : ι → ℕ} {x : E} {y : ℝ}
    (h : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 y)) :
    0 ≤ y :=
  ge_of_tendsto' h fun k ↦ integral_nonneg fun S ↦ partitionHistogram_nonneg (P k) ν S x

/-- Asymptotic vanishing of the variance of `partitionHistogram` at any continuity point $x$ of $f$
(including $f(x) = 0$) when `Metric.ediam (C k) → 0` and $N_k \nu_{\mathbb{R}}(C_k) \to \infty$
along a filter $l$. -/
theorem tendsto_variance_partitionHistogram_of_tendsto_ediam {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν)
    (hscale : Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop) :
    Tendsto (fun k ↦ variance (fun S : Fin (N k) → E ↦ partitionHistogram (P k) ν S x)
      (Measure.pi fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) := by
  let μ : Measure E := ν.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hN : ∀ᶠ k in l, 1 ≤ N k := eventually_one_le_of_tendsto_mul_atTop hscale
  have h_exp : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 (f x)) :=
    tendsto_integral_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos
      hfin hN hdiam hcont hint
  have h_inv : Tendsto (fun k ↦ ((N k : ℝ) * ν.real (C k))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hscale
  have h_prod : Tendsto (fun k ↦ (∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) * ((N k : ℝ) * ν.real (C k))⁻¹) l (𝓝 0) := by
    simpa using h_exp.mul h_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_prod
    (Filter.Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_
  filter_upwards [hdisj, hCP, hx, hmeas, hN] with k hdisjk hCPk hxk hmeask hNk
  have : Nonempty (Fin (N k)) := Fin.pos_iff_nonempty.mp hNk
  simpa [Fintype.card_fin, div_eq_mul_inv] using
    variance_partitionHistogram_pi_le (κ := Fin (N k)) hdisjk ν μ hCPk hmeask hxk

/-- Asymptotic vanishing of the variance of `partitionHistogram` under vanishing extended partition
mesh `partitionEMesh (P k) → 0` and $N_k \nu_{\mathbb{R}}(C_k) \to \infty$ along a filter $l$. -/
theorem tendsto_variance_partitionHistogram_of_tendsto_mul_measureReal {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hmesh : Tendsto (fun k ↦ partitionEMesh (P k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν)
    (hscale : Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop) :
    Tendsto (fun k ↦ variance (fun S : Fin (N k) → E ↦ partitionHistogram (P k) ν S x)
      (Measure.pi fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) :=
  tendsto_variance_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmesh
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (hCP.mono fun _ hk ↦ ediam_le_partitionEMesh hk))
    hcont hint hscale

/-- Sufficiency for mean-square consistency of `partitionHistogram` at any continuity point $x$
(including $f(x) = 0$) under vanishing cell extended diameter: if `Metric.ediam (C k) → 0` and
$N_k \nu_{\mathbb{R}}(C_k) \to \infty$ along a filter $l$, then
$\mathbb{E}[(f_{N_k}(x) - f(x))^2] \to 0$ along $l$. -/
theorem tendsto_mse_partitionHistogram_of_tendsto_ediam {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν)
    (hscale : Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - f x) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) := by
  let μ : Measure E := ν.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hN : ∀ᶠ k in l, 1 ≤ N k := eventually_one_le_of_tendsto_mul_atTop hscale
  have h_exp : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 (f x)) :=
    tendsto_integral_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos
      hfin hN hdiam hcont hint
  have h_bias_sq : Tendsto (fun k ↦ (∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ) - f x) ^ 2) l (𝓝 0) := by
    simpa using (h_exp.sub_const (f x)).pow 2
  have h_var : Tendsto (fun k ↦ variance (fun S : Fin (N k) → E ↦ partitionHistogram (P k) ν S x)
      (Measure.pi fun _ : Fin (N k) ↦ μ)) l (𝓝 0) :=
    tendsto_variance_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin hdiam
      hcont hint hscale
  have h_sum : Tendsto (fun k ↦ (∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ) - f x) ^ 2 +
      variance (fun S : Fin (N k) → E ↦ partitionHistogram (P k) ν S x)
        (Measure.pi fun _ : Fin (N k) ↦ μ))
      l (𝓝 0) := by
    simpa using h_bias_sq.add h_var
  refine h_sum.congr' ?_
  filter_upwards [hdisj, hCP, hx, hmeas] with k hdisjk hCPk hxk hmeask
  exact (integral_sub_sq_partitionHistogram_pi (κ := Fin (N k)) hdisjk ν μ hCPk hmeask hxk
    (f x)).symm

/-- Sufficiency for mean-square consistency of `partitionHistogram` for a $\nu$-a.e. strongly
measurable nonnegative density $f$ under `Metric.ediam (C k) → 0` and
$N_k \nu_{\mathbb{R}}(C_k) \to \infty$ (with cell integrability deduced automatically). -/
theorem tendsto_mse_partitionHistogram_of_tendsto_ediam_of_aestronglyMeasurable {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f ν) (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    (hcont : ContinuousAt f x)
    (hscale : Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - f x) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) :=
  tendsto_mse_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin hdiam hcont
    (Filter.Eventually.of_forall fun _ ↦
      (integrable_of_withDensity_isFiniteMeasure hf_meas hf_nn).integrableOn)
    hscale

/-- Sufficiency for mean-square consistency of `partitionHistogram` at any continuity point $x$
(including $f(x) = 0$): if `partitionEMesh (P k) → 0` and $N_k \nu_{\mathbb{R}}(C_k) \to \infty$
along a filter $l$, then $\mathbb{E}[(f_{N_k}(x) - f(x))^2] \to 0$ along $l$. -/
theorem tendsto_mse_partitionHistogram_of_tendsto_mul_measureReal {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hmesh : Tendsto (fun k ↦ partitionEMesh (P k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν)
    (hscale : Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - f x) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) :=
  tendsto_mse_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmesh
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (hCP.mono fun _ hk ↦ ediam_le_partitionEMesh hk))
    hcont hint hscale

/-- **Sharp characterization of mean-square consistency under vanishing cell extended diameter**:
on an extended metric space with measurable open sets, if the probability density measure
$\mu = \nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$ is atomless, $f$ is continuous at $x$
with $f(x) > 0$, and `Metric.ediam (C k) → 0` along $l$, then
$\mathbb{E}[(f_{N_k}(x) - f(x))^2] \to 0 \iff N_k \nu_{\mathbb{R}}(C_k) \to \infty$ along $l$. -/
theorem tendsto_mse_partitionHistogram_iff_of_tendsto_ediam {E : Type*} [EMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} {f : E → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    [NullSingletonClass (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hfx_pos : 0 < f x)
    (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - f x) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) ↔
      Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop := by
  refine ⟨fun hmse ↦ ?_,
    tendsto_mse_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin
      hdiam hcont hint⟩
  let μ : Measure E := ν.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hN : ∀ᶠ k in l, 1 ≤ N k := by
    have hlt_sq : ∀ᶠ k in l,
        dist (∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - f x) ^ 2
          ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) 0 < (f x) ^ 2 :=
      (Metric.tendsto_nhds.mp hmse) ((f x) ^ 2) (sq_pos_of_pos hfx_pos)
    refine hlt_sq.mono fun k hlt ↦ ?_
    rcases Nat.eq_zero_or_pos (N k) with h0 | hpos_N
    · rw [mse_eq_sq_of_eq_zero (P k) ν μ h0 x (f x), Real.dist_0_eq_abs,
        abs_of_pos (sq_pos_of_pos hfx_pos)] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact hpos_N
  have hμ_zero : Tendsto (fun k ↦ μ.real (C k)) l (𝓝 0) :=
    tendsto_measureReal_zero_of_tendsto_ediam (μ := ν.withDensity fun t ↦ ENNReal.ofReal (f t))
      hx hdiam
  have hμ_le_half : ∀ᶠ k in l, μ.real (C k) ≤ 1 / 2 := by
    have hlt : ∀ᶠ k in l, dist (μ.real (C k)) 0 < 1 / 2 :=
      (Metric.tendsto_nhds.mp hμ_zero) (1 / 2) (by norm_num)
    exact hlt.mono fun k hk ↦ by
      rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg] at hk
      exact hk.le
  have h_exp : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 (f x)) :=
    tendsto_integral_partitionHistogram_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos
      hfin hN hdiam hcont hint
  have h_exp_ge : ∀ᶠ k in l, f x / 2 ≤ ∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ) := by
    have hlt : ∀ᶠ k in l,
        dist (∫ S : Fin (N k) → E, partitionHistogram (P k) ν S x
          ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) (f x) < f x / 2 :=
      (Metric.tendsto_nhds.mp h_exp) (f x / 2) (half_pos hfx_pos)
    exact hlt.mono fun k hk ↦ by
      rw [Real.dist_eq, abs_lt] at hk
      linarith
  have h_var_zero : Tendsto (fun k ↦ variance (fun S : Fin (N k) → E ↦
      partitionHistogram (P k) ν S x) (Measure.pi fun _ : Fin (N k) ↦ μ)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmse
      (Filter.Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_
    filter_upwards [hdisj, hCP, hx, hmeas] with k hdisjk hCPk hxk hmeask
    rw [integral_sub_sq_partitionHistogram_pi (κ := Fin (N k)) hdisjk ν μ hCPk hmeask hxk (f x)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [Filter.tendsto_atTop]
  intro B
  by_cases hB : B ≤ 0
  · exact Filter.Eventually.of_forall fun k ↦
      hB.trans (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  · push Not at hB
    let ε_v : ℝ := f x / (4 * B)
    have hε_v : 0 < ε_v := div_pos hfx_pos (by positivity)
    have hv_lt : ∀ᶠ k in l,
        dist (variance (fun S : Fin (N k) → E ↦ partitionHistogram (P k) ν S x)
          (Measure.pi fun _ : Fin (N k) ↦ μ)) 0 < ε_v :=
      (Metric.tendsto_nhds.mp h_var_zero) ε_v hε_v
    filter_upwards [hdisj, hCP, hx, hmeas, hpos, hfin, hN, hμ_le_half, h_exp_ge, hv_lt] with
      k hdisjk hCPk hxk hmeask hposk hfink hNk hμk hexpk hvk
    have : Nonempty (Fin (N k)) := Fin.pos_iff_nonempty.mp hNk
    rw [Real.dist_0_eq_abs, abs_of_nonneg (variance_nonneg _ _)] at hvk
    have hν_pos : 0 < ν.real (C k) := ENNReal.toReal_pos hposk.ne' hfink
    have hN_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr hNk
    have hscale_pos : 0 < (N k : ℝ) * ν.real (C k) := mul_pos hN_pos hν_pos
    rw [integral_partitionHistogram_pi (κ := Fin (N k)) hdisjk ν μ hCPk hmeask hxk] at hexpk
    rw [variance_partitionHistogram_pi (κ := Fin (N k)) hdisjk ν μ hCPk hmeask hxk,
      Fintype.card_fin] at hvk
    have h_var_lower : (f x / 4) / ((N k : ℝ) * ν.real (C k)) ≤
        μ.real (C k) * (1 - μ.real (C k)) / ((N k : ℝ) * (ν.real (C k)) ^ 2) := by
      have h_id : (μ.real (C k) / ν.real (C k)) * (1 - μ.real (C k)) /
          ((N k : ℝ) * ν.real (C k)) =
          μ.real (C k) * (1 - μ.real (C k)) / ((N k : ℝ) * (ν.real (C k)) ^ 2) := by
        field_simp [hN_pos.ne', hν_pos.ne']
      rw [← h_id]
      refine div_le_div_of_nonneg_right ?_ hscale_pos.le
      nlinarith
    have h_lt : (f x / 4) / ((N k : ℝ) * ν.real (C k)) < f x / (4 * B) :=
      h_var_lower.trans_lt hvk
    have h1 : (f x / 4) * (4 * B) < f x * ((N k : ℝ) * ν.real (C k)) :=
      (div_lt_div_iff₀ hscale_pos (by positivity)).mp h_lt
    nlinarith

/-- Sharp characterization of mean-square consistency for a $\nu$-a.e. strongly measurable
nonnegative density $f$ under `Metric.ediam (C k) → 0` (with cell integrability deduced
automatically). -/
theorem tendsto_mse_partitionHistogram_iff_of_tendsto_ediam_of_aestronglyMeasurable {E : Type*}
    [EMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f ν) (hf_nn : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    [NullSingletonClass (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hfx_pos : 0 < f x) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - f x) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) ↔
      Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop :=
  tendsto_mse_partitionHistogram_iff_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin hdiam
    hcont hfx_pos (Filter.Eventually.of_forall fun _ ↦
      (integrable_of_withDensity_isFiniteMeasure hf_meas hf_nn).integrableOn)

/-- **Sharp characterization of mean-square consistency**: on an extended metric space with
measurable open sets and an atomless reference measure $\nu$, if $f$ is continuous at $x$ with
$f(x) > 0$ and `partitionEMesh (P k) → 0` along a filter $l$, then
$\mathbb{E}[(f_{N_k}(x) - f(x))^2] \to 0 \iff N_k \nu_{\mathbb{R}}(C_k) \to \infty$ along $l$. -/
theorem tendsto_mse_partitionHistogram_iff {E : Type*} [EMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} [NullSingletonClass ν] {f : E → ℝ}
    (hf_nn : 0 ≤ᵐ[ν] f) [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hpos : ∀ᶠ k in l, 0 < ν (C k)) (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤)
    (hmesh : Tendsto (fun k ↦ partitionEMesh (P k)) l (𝓝 0))
    (hcont : ContinuousAt f x) (hfx_pos : 0 < f x)
    (hint : ∀ᶠ k in l, IntegrableOn f (C k) ν) :
    Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - f x) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)))
      l (𝓝 0) ↔
      Tendsto (fun k ↦ (N k : ℝ) * ν.real (C k)) l atTop :=
  tendsto_mse_partitionHistogram_iff_of_tendsto_ediam hf_nn hdisj hCP hx hmeas hpos hfin
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmesh
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (hCP.mono fun _ hk ↦ ediam_le_partitionEMesh hk))
    hcont hfx_pos hint

end PaperLib.ProbabilityTheory

end PartitionHistogramConsistency

section PartitionHistogramConvergenceInProbability

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-- Mean-square consistency of `partitionHistogram` along a filter $l$ implies convergence in
probability to $y$: for every $\varepsilon > 0$,
$(\mu^{\otimes N_k})\{S \mid \varepsilon \le |f_{N_k}(x) - y|\} \to 0$ along $l$. -/
theorem tendsto_measure_abs_partitionHistogram_sub_ge_zero {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E} {y : ℝ}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hmse : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - y) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (Measure.pi fun _ : Fin (N k) ↦ μ)
      {S : Fin (N k) → E | ε ≤ |partitionHistogram (P k) ν S x - y|}) l (𝓝 0) := by
  have h_upper : Tendsto (fun k ↦ ENNReal.ofReal
      ((∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - y) ^ 2
        ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) / ε ^ 2))
      l (𝓝 0) := by
    have hdiv : Tendsto (fun k ↦
        (∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - y) ^ 2
          ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) / ε ^ 2)
        l (𝓝 0) := by
      simpa using hmse.div_const (ε ^ 2)
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hdisj, hCP, hx, hmeas] with k hdisjk hCPk hxk hmeask
  let μN : Measure (Fin (N k) → E) := Measure.pi fun _ : Fin (N k) ↦ μ
  have hcell : MeasurableSet (partitionCell (P k) x) := by
    rwa [partitionCell_eq_of_mem hdisjk hCPk hxk]
  have hZ_lp : MemLp (fun S : Fin (N k) → E ↦ partitionHistogram (P k) ν S x - y) 2 μN :=
    (memLp_partitionHistogram_pi ν μ hcell 2).sub (memLp_const y)
  have hZ_sq : Integrable (fun S : Fin (N k) → E ↦ (partitionHistogram (P k) ν S x - y) ^ 2) μN :=
    hZ_lp.integrable_sq
  have h_ev : {S : Fin (N k) → E | ε ≤ |partitionHistogram (P k) ν S x - y|} =
      {S | ε ^ 2 ≤ (partitionHistogram (P k) ν S x - y) ^ 2} := by
    ext S
    simp only [Set.mem_ofPred_eq, ← sq_abs (partitionHistogram (P k) ν S x - y)]
    exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2, fun h ↦
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (abs_nonneg _) h⟩
  rw [h_ev]
  have h_markov := mul_meas_ge_le_pow_eLpNorm' μN one_ne_zero ENNReal.one_ne_top
    (f := fun S ↦ (partitionHistogram (P k) ν S x - y) ^ 2) (ENNReal.ofReal (ε ^ 2))
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h_markov
  have h_norm1 : eLpNorm (fun S ↦ (partitionHistogram (P k) ν S x - y) ^ 2) 1 μN =
      ENNReal.ofReal (∫ S, (partitionHistogram (P k) ν S x - y) ^ 2 ∂μN) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hZ_sq.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hZ_sq]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun S ↦ Real.norm_of_nonneg (sq_nonneg _))
  have h_sub_ev : {S : Fin (N k) → E | ε ^ 2 ≤ (partitionHistogram (P k) ν S x - y) ^ 2} ⊆
      {S | ENNReal.ofReal (ε ^ 2) ≤ ‖(partitionHistogram (P k) ν S x - y) ^ 2‖ₑ} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hS
  have h_pos_ofReal : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  calc μN {S | ε ^ 2 ≤ (partitionHistogram (P k) ν S x - y) ^ 2}
    _ ≤ μN {S | ENNReal.ofReal (ε ^ 2) ≤ ‖(partitionHistogram (P k) ν S x - y) ^ 2‖ₑ} :=
      measure_mono h_sub_ev
    _ ≤ eLpNorm (fun S ↦ (partitionHistogram (P k) ν S x - y) ^ 2) 1 μN /
        ENNReal.ofReal (ε ^ 2) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl h_pos_ofReal.ne') (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      exact h_markov
    _ = ENNReal.ofReal ((∫ S, (partitionHistogram (P k) ν S x - y) ^ 2 ∂μN) / ε ^ 2) := by
      rw [h_norm1, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]

/-- Mean-square consistency of `partitionHistogram` along a filter $l$ implies convergence in
real-valued probability to $y$: for every $\varepsilon > 0$,
$(\mu^{\otimes N_k})_{\mathbb{R}}\{S \mid \varepsilon \le |f_{N_k}(x) - y|\} \to 0$ along $l$. -/
theorem tendsto_measureReal_abs_partitionHistogram_sub_ge_zero {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E} {y : ℝ}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hmse : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - y) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (Measure.pi fun _ : Fin (N k) ↦ μ).real
      {S : Fin (N k) → E | ε ≤ |partitionHistogram (P k) ν S x - y|}) l (𝓝 0) := by
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_abs_partitionHistogram_sub_ge_zero hdisj hCP hx hmeas hmse hε)

/-- Strict-tail convergence in probability of `partitionHistogram` to $y$ from mean-square
consistency: for every $\varepsilon > 0$,
$(\mu^{\otimes N_k})\{S \mid \varepsilon < |f_{N_k}(x) - y|\} \to 0$ along $l$. -/
theorem tendsto_measure_abs_partitionHistogram_sub_gt_zero {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E} {y : ℝ}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hmse : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - y) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (Measure.pi fun _ : Fin (N k) ↦ μ)
      {S : Fin (N k) → E | ε < |partitionHistogram (P k) ν S x - y|}) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_abs_partitionHistogram_sub_ge_zero hdisj hCP hx hmeas hmse hε)
    (Filter.Eventually.of_forall fun _ ↦ zero_le)
    (Filter.Eventually.of_forall fun _ ↦
      measure_mono fun _ hS ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hS)))

/-- Real-valued strict-tail convergence in probability of `partitionHistogram` to $y$ from
mean-square consistency: for every $\varepsilon > 0$,
$(\mu^{\otimes N_k})_{\mathbb{R}}\{S \mid \varepsilon < |f_{N_k}(x) - y|\} \to 0$ along $l$. -/
theorem tendsto_measureReal_abs_partitionHistogram_sub_gt_zero {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E} {y : ℝ}
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hmse : Tendsto (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x - y) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (Measure.pi fun _ : Fin (N k) ↦ μ).real
      {S : Fin (N k) → E | ε < |partitionHistogram (P k) ν S x - y|}) l (𝓝 0) := by
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_abs_partitionHistogram_sub_gt_zero hdisj hCP hx hmeas hmse hε)

end PaperLib.ProbabilityTheory

end PartitionHistogramConvergenceInProbability
