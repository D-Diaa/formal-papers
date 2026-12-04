module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.LargeDeviations.Variational.Approximation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Process.Predictable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.BrownianMotion.UsualFiltration

/-!
# Variational Representation of Brownian Functionals and Small-Noise LDP Criteria

This module establishes the variational representation framework for small-noise Freidlin–Wentzell
large deviation principles on finite-dimensional Brownian spaces:

1. **Shifted Brownian paths and predictable energy stopping**
   (`shiftedBrownianPath`, `controlToLp`, `stopControlAtEnergy`,
   `isBoundedPredictableControl_stopControlAtEnergy`): stopping any bounded-energy predictable
   control $v$ once its cumulative $L^2$ energy reaches a deterministic threshold $N_0 \ge 0$
   preserves strong predictability, enforces $\int_0^T \|v^{(N_0)}(s)\|^2\,\mathrm{d}s \le N_0$
   almost surely, and agrees pathwise on $[0, T]$ on $\{\int_0^T \|v(s)\|^2\,\mathrm{d}s \le N_0\}$.
2. **Budhiraja–Dupuis Variational Representation**
   (`budhiraja_dupuis_variational_representation`, Boué & Dupuis 1998, *Ann. Probab.* 26(4),
   1641–1659, Theorem 3.1; Budhiraja & Dupuis 2000, *Probab. Math. Statist.* 20(1), 39–61,
   Theorem 3.1), proved directly under standard Lean axioms via Girsanov relative-entropy duality,
   Cole–Hopf feedback dynamic programming, and three-stage cylindrical approximation.
3. **Laplace Principle Implies LDP & Matoussi–Sabbagh–Zhang Small-Noise Criteria**
   (`hasLDP_of_laplace_principle`, `hasLDP_of_variational_laplace_criteria`, and
   `matoussi_sabbagh_zhang_smallNoise_hasLDP`, Dupuis & Ellis 1997,
   Theorem 1.2.3; Matoussi, Sabbagh & Zhang 2021, *Appl. Math. Optim.* 83(2), 849–879, Theorem 3.2),
   proved under standard Lean axioms from the variational representation without Skorokhod
   representation or weak-law tightness machinery.
4. **Base Case, Non-Degenerate Instantiation, and Unbounded-Potential Sharpness**
   (`variational_eq_of_const_potential`, `lintegral_exp_half_sq_gaussianReal_eq_top`,
   `exists_nontrivial_usualBrownian_variational_const`, and
   `exists_nontrivial_budhiraja_dupuis_instantiation`).

## Main definitions

* `ProbabilityTheory.shiftedBrownianPath`, `ProbabilityTheory.controlToLp`
* `ProbabilityTheory.stopControlAtEnergy`

## Main results

* `ProbabilityTheory.isBoundedPredictableControl_stopControlAtEnergy`
* `ProbabilityTheory.integrable_exp_neg_bounded_continuousPathOnIcc`
* `ProbabilityTheory.budhiraja_dupuis_variational_representation`
* `ProbabilityTheory.hasLDP_of_laplace_principle`
* `ProbabilityTheory.hasLDP_of_variational_laplace_criteria`
* `ProbabilityTheory.matoussi_sabbagh_zhang_smallNoise_hasLDP`
* `ProbabilityTheory.variational_eq_of_const_potential`
* `ProbabilityTheory.lintegral_exp_half_sq_gaussianReal_eq_top`
* `ProbabilityTheory.exists_nontrivial_usualBrownian_variational_const`
* `ProbabilityTheory.exists_nontrivial_budhiraja_dupuis_instantiation`

## References

* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
* A. Budhiraja and P. Dupuis, *A variational representation for positive functionals of infinite
  dimensional Brownian motion*, Probab. Math. Statist. **20** (2000), no. 1, 39–61.
* P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley, New York, 1997.
* A. Matoussi, W. Sabbagh, and T. Zhang, *Large deviations for quasi-linear stochastic partial
  differential equations*, Appl. Math. Optim. **83** (2021), no. 2, 849–879.
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Filtration
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

/-! ### 1. Shifted Brownian Paths, $L^2$ Extraction, and Predictable Energy Stopping -/

/-- Continuous sample path on $[0, T]$ of the Girsanov-shifted process
$B_k(t) + \int_0^{t \wedge T} v_k(s)\,\mathrm{d}s$. -/
noncomputable def shiftedBrownianPath {Ω : Type*} {m : ℕ} (T : ℝ≥0)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) :=
  continuousPathOnIcc T
    (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω

lemma shiftedBrownianPath_def {Ω : Type*} {m : ℕ} (T : ℝ≥0)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    shiftedBrownianPath T B v ω =
      continuousPathOnIcc T
        (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω := by rfl

@[simp]
lemma shiftedBrownianPath_zero {Ω : Type*} {m : ℕ} (T : ℝ≥0)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    shiftedBrownianPath T B 0 ω = continuousPathOnIcc T B ω := by
  have h0 : (fun k : Fin m ↦ girsanovDrift (B k)
      (fun s (ω' : Ω) ↦ if s ≤ T then -((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) s ω') k else 0)
      T) = B := by
    ext k t ω'
    rw [show (fun s (ω'' : Ω) ↦ if s ≤ T then
        -((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) s ω'') k else 0) = 0 from by ext s _; simp,
      girsanovDrift_zero_drift]
  rw [shiftedBrownianPath_def, h0]

/-- Samplewise extraction $\omega \mapsto v(\cdot, \omega) \in L^2([0, T], \mathbb{R}^m)$,
returning `0` on the null event where square-integrability fails. -/
noncomputable def controlToLp {Ω : Type*} (m : ℕ) (T : ℝ≥0)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (nnvolume.restrict (Set.Icc 0 T)) := by
  classical
  exact if h : MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T))
    then h.toLp (fun s ↦ v s ω)
    else 0

lemma controlToLp_def {Ω : Type*} (m : ℕ) (T : ℝ≥0)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    controlToLp m T v ω = by
      classical
      exact if h : MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T))
        then h.toLp (fun s ↦ v s ω)
        else 0 := by rfl

lemma norm_controlToLp_sq {Ω : Type*} {m : ℕ} {T : ℝ≥0}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ω : Ω}
    (hv : MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T))) :
    ‖controlToLp m T v ω‖ ^ 2 = ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume := by
  have h_eq : controlToLp m T v ω = hv.toLp (fun s ↦ v s ω) := by simp [controlToLp, hv]
  rw [h_eq, Lp.norm_toLp, hv.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have hnn : 0 ≤ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hrpow : ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ (2 : ℝ≥0∞).toReal ∂nnvolume =
      ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    norm_num
  rw [hrpow]
  have h1 : (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn]
  norm_num

private lemma locallyBrownianIntegrable_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} {T : ℝ≥0} {N : ℝ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) (k : Fin m) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then -v s ω k else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then -v s ω k else 0) := by
    have heq : Function.uncurry (fun s ω ↦ if s ≤ T then -v s ω k else 0) =
        (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ -v p.1 p.2 k) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [hs]
    change StronglyMeasurable[ℱ.predictable] _
    rw [heq]
    have hset : MeasurableSet[ℱ.predictable] (Set.Iic T ×ˢ (Set.univ : Set Ω)) := by
      have hcompl : (Set.Iic T ×ˢ (Set.univ : Set Ω)) =
          (Set.Ioi T ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext ⟨s, ω⟩; simp [not_lt]
      rw [hcompl]
      exact (measurableSet_predictable_Ioi_prod (i := T) MeasurableSet.univ).compl
    exact (hv.isStronglyPredictable k).neg.indicator hset
  refine ⟨hpred, hv.ae_memLp.mono fun ω hω U ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc U, ← nnvolume_def]
  have hcoord : MemLp (fun s : ℝ≥0 ↦ -v s ω k) 2 (nnvolume.restrict (Set.Icc 0 T)) := by
    simpa [Function.comp_def, Pi.neg_def] using
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp' hω).neg
  have hind : MemLp ((Set.Icc (0 : ℝ≥0) T).indicator (fun s ↦ -v s ω k)) 2
      (nnvolume.restrict (Set.Ioc 0 U)) := by
    have h1 : MemLp ((Set.Icc (0 : ℝ≥0) T).indicator (fun s ↦ -v s ω k)) 2 nnvolume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hcoord
    exact h1.mono_measure Measure.restrict_le_self
  have heq_ind : (Set.Icc (0 : ℝ≥0) T).indicator (fun s ↦ -v s ω k) =
      fun s ↦ if s ≤ T then -v s ω k else 0 := by
    ext s; by_cases hs : s ≤ T
    · simp [hs, show s ∈ Set.Icc (0 : ℝ≥0) T from ⟨bot_le, hs⟩]
    · simp [hs, show s ∉ Set.Icc (0 : ℝ≥0) T from fun h ↦ hs h.2]
  rwa [heq_ind] at hind

private lemma multiItoQuadVar_stopped_eq_integral {Ω : Type*} {m : ℕ} {T : ℝ≥0}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ω : Ω}
    (hlp : MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T)))
    {t : ℝ≥0} (ht : t ≤ T) :
    multiItoQuadVar (fun k r ω' ↦ if r ≤ T then -v r ω' k else 0) t ω =
      ∫ s in Set.Icc 0 t, ‖v s ω‖ ^ 2 ∂nnvolume := by
  rw [multiItoQuadVar_apply]
  have hlp_t : MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 t)) :=
    hlp.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right ht) le_rfl)
  have hcoord_int (k : Fin m) :
      IntegrableOn (fun s ↦ (v s ω k) ^ 2) (Set.Icc 0 t) nnvolume := by
    simpa [IntegrableOn, Function.comp_def] using
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp' hlp_t).integrable_sq
  calc
    ∑ k : Fin m, itoQuadVar (fun r ω' ↦ if r ≤ T then -v r ω' k else 0) t ω
        = ∑ k : Fin m, ∫ s in Set.Icc 0 t, (v s ω k) ^ 2 ∂nnvolume := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [itoQuadVar_apply, ← restrict_Ioc_eq_restrict_Icc]
            refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            simp [hs.2.trans ht]
    _ = ∫ s in Set.Icc 0 t, (∑ k : Fin m, (v s ω k) ^ 2) ∂nnvolume :=
          (integral_finsetSum Finset.univ fun k _ ↦ hcoord_int k).symm
    _ = ∫ s in Set.Icc 0 t, ‖v s ω‖ ^ 2 ∂nnvolume := by
          refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]

lemma measurable_shiftedBrownianPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} {N : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    Measurable (shiftedBrownianPath T B v) := by
  have hH (k : Fin m) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then -v s ω k else 0) :=
    locallyBrownianIntegrable_stopped hv k
  refine measurable_continuousPathOnIcc hℱ T (fun k ↦ ?_) (fun k ↦ ?_)
  · exact (stronglyAdapted_girsanovDrift
      ((hB.coord_isFilteredPreBrownianReal k).adapted.stronglyAdapted)
      (hH k).isStronglyPredictable T).adapted
  · exact ae_continuous_girsanovDrift (hB_cont k) (hH k) T

lemma integrable_energy_of_boundedPredictableControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {T : ℝ≥0} {N : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) P := by
  let H : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if s ≤ T then -v s ω k else 0
  have hH (k : Fin m) : LocallyBrownianIntegrable ℱ P (H k) :=
    locallyBrownianIntegrable_stopped hv k
  have hm_sum : StronglyMeasurable (multiItoQuadVar H T) := by
    rw [multiItoQuadVar_def]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      ((isStronglyPredictable_itoQuadVar (hH k).isStronglyPredictable).stronglyAdapted T).mono
        (ℱ.le T)
  have hae_eq : multiItoQuadVar H T =ᵐ[P] fun ω ↦ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume :=
    hv.ae_memLp.mono fun ω hlp ↦ multiItoQuadVar_stopped_eq_integral hlp le_rfl
  refine Integrable.mono' (integrable_const (max N 0))
    (hm_sum.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [hv.ae_energy_le] with ω hle
  have hnn : 0 ≤ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  exact hle.trans (le_max_left N 0)

/-- Predictable cumulative-energy truncation stopping a control $v$ once its cumulative $L^2$
energy on $[0, s]$ exceeds $N_0$. -/
noncomputable def stopControlAtEnergy {Ω : Type*} {m : ℕ} (T : ℝ≥0) (N₀ : ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (s : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) := by
  classical
  exact if multiItoQuadVar (fun k r ω' ↦ if r ≤ T then -v r ω' k else 0) s ω ≤ N₀ ∧ s ≤ T
    then v s ω
    else 0

lemma stopControlAtEnergy_def {Ω : Type*} {m : ℕ} (T : ℝ≥0) (N₀ : ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (s : ℝ≥0) (ω : Ω) :
    stopControlAtEnergy T N₀ v s ω = by
      classical
      exact if multiItoQuadVar (fun k r ω' ↦ if r ≤ T then -v r ω' k else 0) s ω ≤ N₀ ∧ s ≤ T
        then v s ω
        else 0 := by rfl

/-- Energy-stopping preserves predictability, enforces $\int_0^T \|v^{(N_0)}(s)\|^2\,\mathrm{d}s
\le N_0$ almost surely for $N_0 \ge 0$, and leaves both the $L^2$ control and every scaled
Girsanov-shifted Brownian path unchanged on $\{\int_0^T \|v(s)\|^2\,\mathrm{d}s \le N_0\}$. -/
theorem isBoundedPredictableControl_stopControlAtEnergy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m : ℕ} {T : ℝ≥0} {N N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    IsBoundedPredictableControl ℱ P m T N₀ (stopControlAtEnergy T N₀ v) ∧
    (∀ᵐ ω ∂P, ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume ≤ N₀ →
      controlToLp m T (stopControlAtEnergy T N₀ v) ω = controlToLp m T v ω ∧
      ∀ (B : Fin m → ℝ≥0 → Ω → ℝ) (c : ℝ),
        shiftedBrownianPath T B (fun s ω' ↦ c • stopControlAtEnergy T N₀ v s ω') ω =
          shiftedBrownianPath T B (fun s ω' ↦ c • v s ω') ω) := by
  classical
  let H : Fin m → ℝ≥0 → Ω → ℝ := fun k r ω' ↦ if r ≤ T then -v r ω' k else 0
  have hH (k : Fin m) : LocallyBrownianIntegrable ℱ P (H k) :=
    locallyBrownianIntegrable_stopped hv k
  let S : Set (ℝ≥0 × Ω) := {p | multiItoQuadVar H p.1 p.2 ≤ N₀ ∧ p.1 ≤ T}
  have hS_pred : MeasurableSet[ℱ.predictable] S := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hqv_pred : StronglyMeasurable[ℱ.predictable] (Function.uncurry (multiItoQuadVar H)) := by
      have heq : Function.uncurry (multiItoQuadVar H) =
          fun p : ℝ≥0 × Ω ↦ ∑ k : Fin m, itoQuadVar (H k) p.1 p.2 := by
        ext ⟨s, ω⟩; simp [multiItoQuadVar_apply]
      rw [heq]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        isStronglyPredictable_itoQuadVar (hH k).isStronglyPredictable
    have h1 : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | multiItoQuadVar H p.1 p.2 ≤ N₀} :=
      hqv_pred.measurable measurableSet_Iic
    have h2 : MeasurableSet[ℱ.predictable] (Set.Iic T ×ˢ (Set.univ : Set Ω)) := by
      have hcompl : (Set.Iic T ×ˢ (Set.univ : Set Ω)) =
          (Set.Ioi T ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext ⟨s, ω⟩; simp [not_lt]
      rw [hcompl]
      exact (measurableSet_predictable_Ioi_prod (i := T) MeasurableSet.univ).compl
    have hS_eq : S = {p : ℝ≥0 × Ω | multiItoQuadVar H p.1 p.2 ≤ N₀} ∩
        (Set.Iic T ×ˢ (Set.univ : Set Ω)) := by
      ext ⟨s, ω⟩; simp [S]
    rw [hS_eq]
    exact h1.inter h2
  have hpred_stop (k : Fin m) :
      IsStronglyPredictable ℱ (fun s ω ↦ stopControlAtEnergy T N₀ v s ω k) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable[ℱ.predictable] _
    have heq : Function.uncurry (fun s ω ↦ stopControlAtEnergy T N₀ v s ω k) =
        S.indicator (fun p : ℝ≥0 × Ω ↦ v p.1 p.2 k) := by
      ext ⟨s, ω⟩
      by_cases hp : multiItoQuadVar H s ω ≤ N₀ ∧ s ≤ T
      · have hmS : (s, ω) ∈ S := hp
        rw [Function.uncurry_apply_pair, stopControlAtEnergy_def, Set.indicator_of_mem hmS,
          ite_eq_left hp]
      · have hmS : (s, ω) ∉ S := hp
        rw [Function.uncurry_apply_pair, stopControlAtEnergy_def, Set.indicator_of_notMem hmS,
          ite_eq_right hp]
        simp
    rw [heq]
    exact (hv.isStronglyPredictable k).indicator hS_pred
  have hqv_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiItoQuadVar H t ω) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_continuous_itoQuadVar (hH k)] with ω hc
    rw [multiItoQuadVar_def]
    exact continuous_finsetSum Finset.univ fun k _ ↦ hc k
  have hqv_mono : ∀ᵐ ω ∂P, Monotone (fun t ↦ multiItoQuadVar H t ω) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_monotone_itoQuadVar (hH k)] with ω hm a b hab
    simp only [multiItoQuadVar_apply]
    exact Finset.sum_le_sum fun k _ ↦ hm k hab
  have hae_main : ∀ᵐ ω ∂P,
      MemLp (fun s ↦ stopControlAtEnergy T N₀ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T)) ∧
      ∫ s in Set.Icc 0 T, ‖stopControlAtEnergy T N₀ v s ω‖ ^ 2 ∂nnvolume ≤ N₀ ∧
      (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume ≤ N₀ →
        (∀ s ≤ T, stopControlAtEnergy T N₀ v s ω = v s ω)) := by
    filter_upwards [hv.ae_memLp, hqv_cont, hqv_mono] with ω hlp hc hm
    let J : Set ℝ≥0 := {s ∈ Set.Icc 0 T | multiItoQuadVar H s ω ≤ N₀}
    have hJ_meas : MeasurableSet J :=
      measurableSet_Icc.inter (isClosed_le hc continuous_const).measurableSet
    have h_ind_eq : (fun s ↦ stopControlAtEnergy T N₀ v s ω) = J.indicator (fun s ↦ v s ω) := by
      ext s i
      by_cases hsJ : s ∈ J
      · have hp : multiItoQuadVar H s ω ≤ N₀ ∧ s ≤ T := ⟨hsJ.2, hsJ.1.2⟩
        rw [stopControlAtEnergy_def, Set.indicator_of_mem hsJ, ite_eq_left hp]
      · have hp : ¬ (multiItoQuadVar H s ω ≤ N₀ ∧ s ≤ T) := fun h ↦
          hsJ ⟨⟨bot_le, h.2⟩, h.1⟩
        rw [stopControlAtEnergy_def, Set.indicator_of_notMem hsJ, ite_eq_right hp]
    have hlp_stop :
        MemLp (fun s ↦ stopControlAtEnergy T N₀ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T)) := by
      rw [h_ind_eq]
      exact MemLp.indicator hJ_meas.nullMeasurableSet hlp
    have h0_mem : (0 : ℝ≥0) ∈ J := by
      refine ⟨⟨le_rfl, bot_le⟩, ?_⟩
      simpa [multiItoQuadVar_zero_time] using hN₀
    have hJ_bdd : BddAbove J := ⟨T, fun s hs ↦ hs.1.2⟩
    have hJ_closed : IsClosed J := isClosed_Icc.inter (isClosed_le hc continuous_const)
    let sStar : ℝ≥0 := sSup J
    have hsStar_mem : sStar ∈ J := hJ_closed.csSup_mem ⟨0, h0_mem⟩ hJ_bdd
    have hJ_sub : J ⊆ Set.Icc 0 sStar := fun s hs ↦ ⟨bot_le, le_csSup hJ_bdd hs⟩
    have henergy : ∫ s in Set.Icc 0 T, ‖stopControlAtEnergy T N₀ v s ω‖ ^ 2 ∂nnvolume ≤ N₀ := by
      have hv_int : IntegrableOn (fun s ↦ ‖v s ω‖ ^ 2) (Set.Icc 0 T) nnvolume :=
        hlp.integrable_norm_pow (by norm_num)
      have hstop_int : IntegrableOn (fun s ↦ ‖stopControlAtEnergy T N₀ v s ω‖ ^ 2)
          (Set.Icc 0 T) nnvolume :=
        hlp_stop.integrable_norm_pow (by norm_num)
      calc
        ∫ s in Set.Icc 0 T, ‖stopControlAtEnergy T N₀ v s ω‖ ^ 2 ∂nnvolume
            ≤ ∫ s in Set.Icc 0 T, (Set.Icc 0 sStar).indicator (fun r ↦ ‖v r ω‖ ^ 2) s
                ∂nnvolume := by
              refine integral_mono hstop_int (hv_int.indicator measurableSet_Icc) fun s ↦ ?_
              have hs_eq := congrFun h_ind_eq s
              by_cases hsJ : s ∈ J
              · have hsS : s ∈ Set.Icc 0 sStar := hJ_sub hsJ
                rw [hs_eq, Set.indicator_of_mem hsJ, Set.indicator_of_mem hsS]
              · rw [hs_eq, Set.indicator_of_notMem hsJ]
                by_cases hsS : s ∈ Set.Icc 0 sStar <;> simp [hsS]
        _ = ∫ s in Set.Icc 0 sStar, ‖v s ω‖ ^ 2 ∂nnvolume := by
              rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
                Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hsStar_mem.1.2)]
        _ = multiItoQuadVar H sStar ω :=
              (multiItoQuadVar_stopped_eq_integral hlp hsStar_mem.1.2).symm
        _ ≤ N₀ := hsStar_mem.2
    have hagree : ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume ≤ N₀ →
        ∀ s ≤ T, stopControlAtEnergy T N₀ v s ω = v s ω := by
      intro htot s hsT
      have hle_s : multiItoQuadVar H s ω ≤ N₀ := by
        calc
          multiItoQuadVar H s ω ≤ multiItoQuadVar H T ω := hm hsT
          _ = ∫ r in Set.Icc 0 T, ‖v r ω‖ ^ 2 ∂nnvolume :=
                multiItoQuadVar_stopped_eq_integral hlp le_rfl
          _ ≤ N₀ := htot
      rw [stopControlAtEnergy_def]
      exact ite_eq_left ⟨hle_s, hsT⟩
    exact ⟨hlp_stop, henergy, hagree⟩
  refine ⟨⟨hpred_stop, hae_main.mono fun _ h ↦ h.1, hae_main.mono fun _ h ↦ h.2.1⟩, ?_⟩
  filter_upwards [hv.ae_memLp, hae_main] with ω hlp ⟨hlp_stop, _, hagree⟩ htot
  have heq_Icc : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, stopControlAtEnergy T N₀ v s ω = v s ω :=
    fun s hs ↦ hagree htot s hs.2
  have hlp_eq : controlToLp m T (stopControlAtEnergy T N₀ v) ω = controlToLp m T v ω := by
    simp only [controlToLp, hlp_stop, hlp, ↓reduceDIte]
    refine MemLp.toLp_congr hlp_stop hlp ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact heq_Icc s hs
  refine ⟨hlp_eq, fun B c ↦ ?_⟩
  have hdrift_eq : (fun (k : Fin m) (t : ℝ≥0) ↦
      girsanovDrift (B k)
        (fun s ω' ↦ if s ≤ T then -(c • stopControlAtEnergy T N₀ v s ω') k else 0) T t ω) =
      (fun (k : Fin m) (t : ℝ≥0) ↦
        girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -(c • v s ω') k else 0) T t ω) := by
    ext k t
    simp only [girsanovDrift_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ≤ T := hs.2.trans (min_le_right t T)
    simp [hsT, hagree htot s hsT]
  have hfun : (fun t : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 fun k ↦
      girsanovDrift (B k)
        (fun s ω' ↦ if s ≤ T then -(c • stopControlAtEnergy T N₀ v s ω') k else 0) T t.1 ω) =
      (fun t : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 fun k ↦
        girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -(c • v s ω') k else 0) T t.1 ω) := by
    ext t k; exact congrFun (congrFun hdrift_eq k) t.1
  rw [shiftedBrownianPath_def, shiftedBrownianPath_def, continuousPathOnIcc_def,
    continuousPathOnIcc_def]
  by_cases hc1 : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ WithLp.toLp 2 fun k ↦
      girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -(c • v s ω') k else 0) T t.1 ω)
  · rw [dite_eq_left (hfun.symm ▸ hc1), dite_eq_left hc1]
    ext t k; exact congrFun (congrFun hdrift_eq k) t.1
  · rw [dite_eq_right (fun h ↦ hc1 (hfun ▸ h)), dite_eq_right hc1]

/-! ### 2. Budhiraja–Dupuis Variational Representation -/

/-- **Budhiraja–Dupuis Variational Representation** (M. Boué and P. Dupuis, *A variational
representation for certain functionals of Brownian motion*, Ann. Probab. 26 (1998), no. 4,
1641–1659, Theorem 3.1, doi:10.1214/aop/1022855876; A. Budhiraja and P. Dupuis, *A variational
representation for positive functionals of infinite dimensional Brownian motion*, Probab. Math.
Statist. 20 (2000), no. 1, 39–61, Theorem 3.1): for every bounded Borel measurable functional
$F : C([0, T], \mathbb{R}^m) \to \mathbb{R}$ on a usual-conditions Brownian space,
$-\log \mathbb{E}[\exp(-F(B|_{[0, T]}))]$ equals the infimum over bounded-energy predictable
controls $v \in \mathcal{A}_b$ of
$\mathbb{E}[\frac{1}{2}\int_0^T \|v(s)\|^2\,\mathrm{d}s + F(B|_{[0, T]} + \int_0^\cdot v)]$. -/
theorem budhiraja_dupuis_variational_representation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (_hP_prob : IsProbabilityMeasure P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (T : ℝ≥0)
    {F : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ}
    (hF_meas : Measurable F)
    (hF_bdd : ∃ C : ℝ, ∀ w, |F w| ≤ C) :
    -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) =
      sInf ((fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) ↦
        ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
          F (shiftedBrownianPath T B v ω)) ∂P) ''
        {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}) :=
  PaperLib.budhiraja_dupuis_variational_representation_proof hℱ hB _hP_prob hB_cont T hF_meas hF_bdd

/-! ### 3. Laplace Principle Equivalence and Matoussi–Sabbagh–Zhang Criteria -/

private lemma mul_log_ofReal_exp_div_mul {e : ℝ≥0} (he : 0 < e) (c : ℝ) (x : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (e : ℝ))) * x) =
      (c : EReal) + ((e : ℝ) : EReal) * ENNReal.log x := by
  have he_real : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 he_real.le) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ _ he_real.ne']

private lemma limsup_mul_log_eq_bot_of_eventually_zero {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {u : ι → ℝ≥0∞} (hu : ∀ᶠ i in l, u i = 0) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l = ⊥ := by
  have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) =ᶠ[l] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [hε_pos, hu] with i hi hui
    simp only [hui, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))
  rw [limsup_congr hEq, limsup_const_bot]

private lemma exists_infDist_gt_of_compact_closed_disjoint {E : Type*} [MetricSpace E]
    {K F : Set E} (hK : IsCompact K) (hF : IsClosed F) (hKne : K.Nonempty) (hFne : F.Nonempty)
    (hd : Disjoint K F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ < Metric.infDist x F := by
  obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
    hK.exists_isMinOn hKne (Metric.continuous_infDist_pt F).continuousOn
  have hpos : 0 < Metric.infDist x₀ F :=
    (hF.notMem_iff_infDist_pos hFne).mp (hd.notMem_of_mem_left hx₀K)
  exact ⟨Metric.infDist x₀ F / 2, half_pos hpos,
    fun x hx ↦ (half_lt_self hpos).trans_le (hx₀_min hx)⟩

private lemma exists_uniform_continuity_along_compact {E : Type*} [MetricSpace E]
    {K : Set E} (hK : IsCompact K) (g : E →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ y : E, dist y z ≤ δ → |g y - g z| < η := by
  by_contra! h
  have hseq : ∀ n : ℕ, ∃ z ∈ K, ∃ y : E,
      dist y z ≤ ((n : ℝ) + 1)⁻¹ ∧ η ≤ |g y - g z| := fun n ↦
    h (((n : ℝ) + 1)⁻¹) (inv_pos.mpr (Nat.cast_add_one_pos n))
  choose z hzK y hdist hge using hseq
  obtain ⟨zStar, _, φ, hφ_mono, hz_tend⟩ := hK.tendsto_subseq hzK
  have hinv_tend : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hy_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 zStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hsum_zero : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹ + dist (z (φ k)) zStar) atTop (𝓝 0) :=
      by simpa using hinv_tend.add (tendsto_iff_dist_tendsto_zero.mp hz_tend)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hsum_zero
    calc
      dist (y (φ k)) zStar ≤ dist (y (φ k)) (z (φ k)) + dist (z (φ k)) zStar :=
        dist_triangle _ _ _
      _ ≤ ((φ k : ℝ) + 1)⁻¹ + dist (z (φ k)) zStar :=
        add_le_add (hdist (φ k)) le_rfl
  have hg_diff : Tendsto (fun k ↦ |g (y (φ k)) - g (z (φ k))|) atTop (𝓝 0) := by
    simpa using ((g.continuous.tendsto zStar).comp hy_tend |>.sub
      ((g.continuous.tendsto zStar).comp hz_tend)).abs
  have hle_zero : η ≤ 0 :=
    ge_of_tendsto hg_diff (.of_forall fun k ↦ hge (φ k))
  linarith

private lemma mk_clamp_bcf {E : Type*} [PseudoMetricSpace E]
    (M : ℝ) (hM : 0 ≤ M) (u : E → ℝ) (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x) :
    ∃ f : E →ᵇ ℝ, ∀ x : E, f x = -M * min 1 (u x) := by
  refine ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ -M * min 1 (u x), continuous_const.mul (continuous_const.min hu_cont)⟩
    (2 * M) ?_, fun _ ↦ rfl⟩
  intro x y
  have hx0 : 0 ≤ min (1 : ℝ) (u x) := le_min zero_le_one (hu_nn x)
  have hx1 : min (1 : ℝ) (u x) ≤ 1 := min_le_left _ _
  have hy0 : 0 ≤ min (1 : ℝ) (u y) := le_min zero_le_one (hu_nn y)
  have hy1 : min (1 : ℝ) (u y) ≤ 1 := min_le_left _ _
  change |-M * min 1 (u x) - -M * min 1 (u y)| ≤ 2 * M
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Laplace Principle Implies Large Deviation Principle** (P. Dupuis and R. S. Ellis,
*A Weak Convergence Approach to the Theory of Large Deviations*, Wiley, New York, 1997,
Theorem 1.2.3): on a metric space $E$ with Borel-measurable open sets and a good rate function
$I : E \to [0, \infty]$ having nonempty effective domain, convergence of the Laplace functionals
$-\varepsilon_i \log \int_E \exp(-g(x) / \varepsilon_i)\,\mathrm{d}\mu_i(x) \to \inf_{x \in E}
(g(x) + I(x))$ for all $g \in C_b(E, \mathbb{R})$ implies `HasLDP l ε μ I`. -/
theorem hasLDP_of_laplace_principle {ι E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
    {I : E → ℝ≥0∞} (hgood : IsGoodRateFunction I) (hdom : ∃ x₀ : E, I x₀ ≠ ⊤)
    (hlaplace : ∀ g : E →ᵇ ℝ,
      Tendsto (fun i ↦ -(ε i : ℝ) * Real.log (∫ x, Real.exp (-g x / (ε i : ℝ)) ∂μ i)) l
        (𝓝 (sInf ((fun x : E ↦ g x + (I x).toReal) '' {x : E | I x ≠ ⊤})))) :
    HasLDP l ε μ I := by
  have hΛ : ∀ f : E →ᵇ ℝ,
      Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
        (𝓝 ((-sInf ((fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤}) : ℝ) : EReal)) := by
    intro f
    have hreal : Tendsto (fun i ↦ (ε i : ℝ) * Real.log (∫ x, Real.exp (f x / (ε i : ℝ)) ∂μ i)) l
        (𝓝 (-sInf ((fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤}))) := by
      have h1 := (hlaplace (-f)).neg
      simpa only [neg_mul, neg_neg, FunLike.coe_neg, Pi.neg_apply] using h1
    refine (EReal.tendsto_coe.mpr hreal).congr' ?_
    filter_upwards [hε_pos] with i hi
    have he : (0 : ℝ) < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    have hint : Integrable (fun x ↦ Real.exp (f x / (ε i : ℝ))) (μ i) :=
      Integrable.mono' (integrable_const (Real.exp (‖f‖ / (ε i : ℝ))))
        (Real.continuous_exp.comp (f.continuous.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            ((le_abs_self _).trans (f.norm_coe_le_norm x)) he.le))
    have hpos : 0 < ∫ x, Real.exp (f x / (ε i : ℝ)) ∂μ i :=
      (Real.exp_pos _).trans_le ((by simp :
          ∫ _ : E, Real.exp (-‖f‖ / (ε i : ℝ)) ∂μ i = Real.exp (-‖f‖ / (ε i : ℝ))).symm.trans_le
        (integral_mono (integrable_const _) hint fun x ↦ Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right ((abs_le.mp (f.norm_coe_le_norm x)).1) he.le)))
    have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i =
        ENNReal.ofReal (∫ x, Real.exp (f x / (ε i : ℝ)) ∂μ i) :=
      (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Real.exp_nonneg _)).symm
    rw [hlint, ENNReal.log_ofReal_of_pos hpos, EReal.coe_mul]
  have h_bdd (f : E →ᵇ ℝ) :
      BddBelow ((fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤}) :=
    ⟨-‖f‖, fun _ ⟨x, _, hx⟩ ↦ hx ▸ by
      linarith [(abs_le.mp (f.norm_coe_le_norm x)).2, ENNReal.toReal_nonneg (a := I x)]⟩
  have h_ne (f : E →ᵇ ℝ) :
      ((fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤}).Nonempty :=
    let ⟨x₀, hx₀⟩ := hdom; ⟨-f x₀ + (I x₀).toReal, x₀, hx₀, rfl⟩
  refine ⟨hgood.lowerSemicontinuous, ?_, ?_⟩
  · intro G hG
    rcases eq_or_neBot l with rfl | _
    · simp [liminf_eq]
    rw [EReal.neg_le, EReal.coe_ennreal_iInf]
    refine le_iInf fun x₀ ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hx₀G ↦ EReal.neg_le.mp ?_
    rcases eq_top_or_lt_top (I x₀) with htop | hIx₀
    · simp [htop]
    refine EReal.ge_of_forall_gt_iff_ge.mp fun z hz ↦ ?_
    obtain ⟨z', hz_z', hz'_I⟩ := EReal.exists_between_coe_real hz
    have hr_pos : 0 < -z' := EReal.coe_pos.mp (lt_of_le_of_lt (EReal.coe_ennreal_nonneg _)
      (by rw [EReal.coe_neg]; simpa using EReal.neg_lt_neg_iff.mpr hz'_I))
    set M : ℝ := -z' + 1
    have hM_nn : 0 ≤ M := by dsimp [M]; linarith
    obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.mp hG x₀ hx₀G
    obtain ⟨f, hf_eq⟩ := mk_clamp_bcf M hM_nn (fun y ↦ r⁻¹ * dist y x₀)
      (continuous_const.mul (continuous_id.dist continuous_const))
      (fun y ↦ mul_nonneg (inv_nonneg.mpr hr.le) dist_nonneg)
    have hfx₀ : f x₀ = 0 := by simp [hf_eq]
    have hf_nonpos : ∀ y : E, f y ≤ 0 := fun y ↦ by
      rw [hf_eq]
      have hmin : 0 ≤ min (1 : ℝ) (r⁻¹ * dist y x₀) :=
        le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hr.le) dist_nonneg)
      nlinarith
    have hf_Gc : ∀ y ∈ Gᶜ, f y = -M := fun y hy ↦ by
      have hge : r ≤ dist y x₀ := le_of_not_gt fun hlt ↦ hy (hrG hlt)
      have h1 : 1 ≤ r⁻¹ * dist y x₀ := by
        rw [← inv_mul_cancel₀ hr.ne']
        exact mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hr.le)
      rw [hf_eq, min_eq_left h1]; ring
    let Lf : ℝ := -sInf ((fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤})
    have hΛ_ge : -(I x₀ : EReal) ≤ (Lf : EReal) := by
      have hsInf_le : sInf ((fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤}) ≤
          (I x₀).toReal := by
        have hmem : -f x₀ + (I x₀).toReal ∈
            (fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤} :=
          ⟨x₀, hIx₀.ne, rfl⟩
        simpa [hfx₀] using csInf_le (h_bdd f) hmem
      have hcoe : (I x₀ : EReal) = ((I x₀).toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hIx₀.ne]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      rw [hcoe, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      dsimp [Lf]; linarith
    have hint_bound : ∀ᶠ i in l, ∫⁻ y, ENNReal.ofReal (Real.exp (f y / (ε i : ℝ))) ∂μ i ≤
        μ i G + ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) := hε_pos.mono fun i _ ↦ by
      rw [← lintegral_add_compl _ hG.measurableSet]; refine add_le_add ?_ ?_
      · have hcG : ∫⁻ _ in G, (1 : ℝ≥0∞) ∂μ i = μ i G := by simp
        refine (setLIntegral_mono' hG.measurableSet fun y _ ↦ ?_).trans_eq hcG
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (hf_nonpos y) (NNReal.coe_nonneg _)))
      · have hconst : ∫⁻ _ in Gᶜ, ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) ∂μ i =
            ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) * μ i Gᶜ := by simp
        exact (setLIntegral_mono' hG.isClosed_compl.measurableSet fun y hy ↦ by
          rw [hf_Gc y hy]).trans (hconst.trans_le (mul_le_of_le_one_right' prob_le_one))
    have hc : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
      simpa using (NNReal.tendsto_coe.mpr hε_tendsto).mul_const (Real.log 2)
    have hzz' : z < z' := EReal.coe_lt_coe_iff.mp hz_z'
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hε_pos, hint_bound, (tendsto_order.mp (hΛ f)).1 _ (lt_of_lt_of_le hz'_I hΛ_ge),
      (tendsto_order.mp hc).2 _
        (lt_min (by linarith : 0 < (z' - z) / 2) (by norm_num : 0 < (1 : ℝ) / 2))]
      with i hi hsum hi1 hi2
    set c_i : ℝ := (ε i : ℝ) * Real.log 2
    have hstep : (z' : EReal) < (c_i : EReal) +
        max (((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) ((-M : ℝ) : EReal) := by
      refine lt_of_lt_of_le hi1 ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone hsum)
        (by exact_mod_cast (ε i).2)).trans ?_)
      have h2 := mul_log_add_le_coe_add_max (ε i) (μ i G)
        (ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))))
      rwa [show ((ε i : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (-M / (ε i : ℝ)))) =
        ((-M : ℝ) : EReal) by simpa using mul_log_ofReal_exp_div_mul hi (-M) 1] at h2
    rcases le_total (((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) ((-M : ℝ) : EReal)
      with hle | hle
    · rw [max_eq_right hle] at hstep
      have hbad : (c_i : EReal) + ((-M : ℝ) : EReal) < (z' : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [M]
        linarith [lt_of_lt_of_le hi2 (min_le_right _ _)]
      exact absurd (lt_trans hstep hbad) (lt_irrefl _)
    · rw [max_eq_left hle] at hstep
      have hgood_lt : (c_i : EReal) + (z : EReal) < (z' : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith [lt_of_lt_of_le hi2 (min_le_left _ _)]
      exact le_of_not_gt fun hcontr ↦
        not_le_of_gt (lt_trans hgood_lt hstep) (add_le_add_right hcontr.le (c_i : EReal))
  · intro F hF
    rcases eq_or_neBot l with rfl | _
    · simp [limsup_eq]
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · rw [limsup_mul_log_eq_bot_of_eventually_zero hε_pos (.of_forall fun _ ↦ by simp)]
      exact bot_le
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    rcases le_or_gt 0 z with hz0 | hzn
    · have h1 : ∀ i, ((ε i : ℝ) : EReal) * ENNReal.log (μ i F) ≤ 0 := fun i ↦
        mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (ε i).2)
          (ENNReal.log_le_zero_iff.mpr prob_le_one)
      exact ((limsup_le_limsup (.of_forall h1)).trans_eq (limsup_const 0)).trans
        (EReal.coe_nonneg.mpr hz0)
    · set M : ℝ := -z
      have hM_pos : 0 < M := by dsimp [M]; linarith
      have hM_lt_inf : ENNReal.ofReal M < ⨅ x ∈ F, I x := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
          max_eq_left hM_pos.le]
        change ((-z : ℝ) : EReal) < (↑(⨅ x ∈ F, I x) : EReal)
        rw [EReal.coe_neg]; simpa using EReal.neg_lt_neg_iff.mpr hz
      let K : Set E := {x : E | I x ≤ ENNReal.ofReal M}
      have hK_cpct : IsCompact K := hgood.isCompact_sublevel _ ENNReal.ofReal_ne_top
      have hd : Disjoint K F := Set.disjoint_left.mpr fun x hxK hxF ↦
        not_le_of_gt (lt_of_le_of_lt hxK hM_lt_inf) (iInf₂_le x hxF)
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ < Metric.infDist x F := by
        rcases K.eq_empty_or_nonempty with hK_emp | hKne
        · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (by simp [hK_emp] at hx)⟩
        · exact exists_infDist_gt_of_compact_closed_disjoint hK_cpct hF hKne hFne hd
      obtain ⟨δ, hδ_pos, hδK⟩ := hδ_ex
      obtain ⟨f, hf_eq⟩ := mk_clamp_bcf M hM_pos.le (fun y ↦ δ⁻¹ * Metric.infDist y F)
        (continuous_const.mul (Metric.continuous_infDist_pt F))
        (fun y ↦ mul_nonneg (inv_nonneg.mpr hδ_pos.le) Metric.infDist_nonneg)
      have hf_F : ∀ y ∈ F, f y = 0 := fun y hy ↦ by
        simp [hf_eq, Metric.infDist_zero_of_mem hy]
      have hmeas_le : ∀ᶠ i in l,
          μ i F ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (f y / (ε i : ℝ))) ∂μ i :=
        hε_pos.mono fun i _ ↦ by
          have hcF : μ i F = ∫⁻ _ in F, (1 : ℝ≥0∞) ∂μ i := by simp
          refine hcF.trans_le ((setLIntegral_mono' hF.measurableSet fun y hy ↦ ?_).trans
            (setLIntegral_le_lintegral _ _))
          simp [hf_F y hy]
      have hsInf_ge : M ≤ sInf ((fun x : E ↦ -f x + (I x).toReal) '' {x : E | I x ≠ ⊤}) := by
        refine le_csInf (h_ne f) ?_
        rintro _ ⟨x, hx_top, rfl⟩
        by_cases hxK : x ∈ K
        · have hgt : δ < Metric.infDist x F := hδK x hxK
          have h1 : 1 ≤ δ⁻¹ * Metric.infDist x F := by
            rw [← inv_mul_cancel₀ hδ_pos.ne']
            exact mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.mpr hδ_pos.le)
          have hfx : f x = -M := by rw [hf_eq, min_eq_left h1]; ring
          linarith [ENNReal.toReal_nonneg (a := I x)]
        · have hgt : ENNReal.ofReal M < I x := not_le.mp hxK
          have hIx : M < (I x).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hM_pos.le hx_top).mp hgt
          have hfx_nonpos : f x ≤ 0 := by
            rw [hf_eq]
            have hmin : 0 ≤ min (1 : ℝ) (δ⁻¹ * Metric.infDist x F) :=
              le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hδ_pos.le) Metric.infDist_nonneg)
            nlinarith
          linarith
      have hpt : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i F) ≤
          ((ε i : ℝ) : EReal) *
            ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (f y / (ε i : ℝ))) ∂μ i) :=
        hmeas_le.mono fun i hle ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle) (by exact_mod_cast (ε i).2)
      refine ((limsup_le_limsup hpt).trans_eq (hΛ f).limsup_eq).trans ?_
      rw [EReal.coe_le_coe_iff]
      dsimp [M] at hsInf_ge
      linarith

private lemma measurable_fst_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) :
    @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst := by
  rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioi ℝ≥0]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine @measurable_generateFrom (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable
    (Set.range (Set.Ioi : ℝ≥0 → Set ℝ≥0)) Prod.fst ?_
  rintro _ ⟨t, rfl⟩
  have hpre : Prod.fst ⁻¹' Set.Ioi t = Set.Ioi t ×ˢ (Set.univ : Set Ω) := by ext ⟨r, _⟩; simp
  rw [hpre]
  exact measurableSet_predictable_Ioi_prod (i := t) MeasurableSet.univ

private lemma exists_deterministic_boundedPredictableControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {m : ℕ} (T : ℝ≥0)
    (h₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (nnvolume.restrict (Set.Icc 0 T))) :
    ∃ u₀ : ℝ≥0 → EuclideanSpace ℝ (Fin m),
      Measurable u₀ ∧
      IsBoundedPredictableControl ℱ P m T (‖h₀‖ ^ 2) (fun s _ ↦ u₀ s) ∧
      (∀ ω : Ω, controlToLp m T (fun s _ ↦ u₀ s) ω = h₀) ∧
      (∫ s in Set.Icc 0 T, ‖u₀ s‖ ^ 2 ∂nnvolume = ‖h₀‖ ^ 2) := by
  have hae_meas : AEMeasurable (h₀ : ℝ≥0 → EuclideanSpace ℝ (Fin m))
      (nnvolume.restrict (Set.Icc 0 T)) :=
    (Lp.aestronglyMeasurable h₀).aemeasurable
  let u_raw : ℝ≥0 → EuclideanSpace ℝ (Fin m) := hae_meas.mk (h₀ : ℝ≥0 → EuclideanSpace ℝ (Fin m))
  let u₀ : ℝ≥0 → EuclideanSpace ℝ (Fin m) := (Set.Icc 0 T).indicator u_raw
  have hu₀_meas : Measurable u₀ := hae_meas.measurable_mk.indicator measurableSet_Icc
  have hu₀_ae : u₀ =ᵐ[nnvolume.restrict (Set.Icc 0 T)] (h₀ : ℝ≥0 → EuclideanSpace ℝ (Fin m)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_meas.ae_eq_mk] with s hs hmk
    simp [u₀, hs, u_raw, hmk]
  have hlp_u₀ : MemLp u₀ 2 (nnvolume.restrict (Set.Icc 0 T)) :=
    (Lp.memLp h₀).ae_eq hu₀_ae.symm
  have htoLp_eq : hlp_u₀.toLp u₀ = h₀ := by
    have h1 : (Lp.memLp h₀).toLp h₀ = h₀ := Lp.toLp_coeFn h₀ (Lp.memLp h₀)
    exact (MemLp.toLp_congr hlp_u₀ (Lp.memLp h₀) hu₀_ae).trans h1
  have hnorm_sq : ∫ s in Set.Icc 0 T, ‖u₀ s‖ ^ 2 ∂nnvolume = ‖h₀‖ ^ 2 := by
    have h1 := norm_controlToLp_sq (v := fun s (_ : Unit) ↦ u₀ s) (ω := ()) hlp_u₀
    have h2 : controlToLp m T (fun s (_ : Unit) ↦ u₀ s) () = h₀ := by
      simp [controlToLp, hlp_u₀, htoLp_eq]
    rw [h2] at h1
    exact h1.symm
  have hpred (k : Fin m) : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ u₀ s k) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ u₀ p.1 k)
    have hm : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _ (fun p : ℝ≥0 × Ω ↦ u₀ p.1 k) :=
      ((EuclideanSpace.proj k).continuous.measurable.comp hu₀_meas).comp
        (measurable_fst_predictable ℱ)
    exact hm.stronglyMeasurable
  refine ⟨u₀, hu₀_meas, ⟨hpred, .of_forall fun _ ↦ hlp_u₀,
    .of_forall fun _ ↦ hnorm_sq.le⟩, fun ω ↦ ?_, hnorm_sq⟩
  simp [controlToLp, hlp_u₀, htoLp_eq]

/-- **Matoussi–Sabbagh–Zhang Variational Small-Noise LDP Criterion** (A. Matoussi, W. Sabbagh,
and T. Zhang, *Large deviations for quasi-linear stochastic partial differential equations*,
Appl. Math. Optim. 83 (2021), no. 2, 849–879, Theorem 3.2): if the Brownian motion satisfies the
variational representation, the skeleton map $\Phi^0$ maps $L^2$ balls into compact subsets of $E$
with good rate function $I(y) = \inf\{\frac{1}{2}\|h\|_{L^2}^2 : \Phi^0(h) = y\}$, and controlled
shifted path images converge in probability to $\Phi^0(h^\varepsilon)$ uniformly on bounded
predictable balls $\tilde{S}^N$, then the small-noise laws satisfy `HasLDP` on $E$. -/
theorem hasLDP_of_variational_laplace_criteria
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (T : ℝ≥0)
    (hvar : ∀ {F : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ},
      Measurable F → (∃ C : ℝ, ∀ w, |F w| ≤ C) →
      -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) =
        sInf ((fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) ↦
          ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
            F (shiftedBrownianPath T B v ω)) ∂P) ''
          {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}))
    [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Φ₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (nnvolume.restrict (Set.Icc 0 T)) → E}
    {I : E → ℝ≥0∞}
    (hI_eq : ∀ y : E, I y =
      sInf ((fun h ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖h‖ ^ 2)) '' {h | Φ₀ h = y}))
    (hgood : IsGoodRateFunction I)
    (hcpct : ∀ N : ℝ, 0 ≤ N → IsCompact (Φ₀ '' {h | ‖h‖ ^ 2 ≤ N}))
    {Γ : ℝ → C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → E}
    {μ : ℝ → Measure E} [∀ ε, IsProbabilityMeasure (μ ε)]
    (hΓ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Measurable (Γ ε))
    (hμ_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ ε = Measure.map (fun ω ↦ Γ ε (continuousPathOnIcc T B ω)) P)
    (hconv : ∀ (N : ℝ), 0 ≤ N →
      ∀ (hFam : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)),
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBoundedPredictableControl ℱ P m T N (hFam ε)) →
        ∀ (δ : ℝ), 0 < δ →
          Tendsto (fun ε : ℝ ↦ P {ω : Ω |
            δ < dist (Γ ε (shiftedBrownianPath T B
              (fun s ω' ↦ (1 / Real.sqrt ε) • hFam ε s ω') ω))
              (Φ₀ (controlToLp m T (hFam ε) ω))}) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal μ I := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h_toNN : Continuous Real.toNNReal :=
    (continuous_id.max continuous_const).subtype_mk fun x ↦ le_max_right x 0
  have hε_tendsto : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (h_toNN.tendsto 0).mono_left nhdsWithin_le_nhds
  have hε_pos_real : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Real.toNNReal ε :=
    hε_pos_real.mono fun ε hε ↦ Real.toNNReal_pos.mpr hε
  have hI0 : I (Φ₀ 0) = 0 := by
    rw [hI_eq, ← nonpos_iff_eq_zero]
    refine sInf_le ⟨0, rfl, ?_⟩
    simp
  have hdom : ∃ y₀ : E, I y₀ ≠ ⊤ := ⟨Φ₀ 0, by simp [hI0]⟩
  refine hasLDP_of_laplace_principle hε_tendsto hε_pos hgood hdom fun g ↦ ?_
  let JSet : Set ℝ := (fun y : E ↦ g y + (I y).toReal) '' {y : E | I y ≠ ⊤}
  let JStar : ℝ := sInf JSet
  have hJ_bdd : BddBelow JSet := ⟨-‖g‖, fun _ ⟨y, _, hy⟩ ↦ hy ▸ by
    linarith [(abs_le.mp (g.norm_coe_le_norm y)).1, ENNReal.toReal_nonneg (a := I y)]⟩
  have hJ_ne : JSet.Nonempty := ⟨g (Φ₀ 0) + (I (Φ₀ 0)).toReal, Φ₀ 0, by simp [hI0], rfl⟩
  have hJ_le_ctrl : ∀ h : Lp (EuclideanSpace ℝ (Fin m)) 2 (nnvolume.restrict (Set.Icc 0 T)),
      JStar ≤ g (Φ₀ h) + (1 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
    have hIh_le : I (Φ₀ h) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖h‖ ^ 2) :=
      (hI_eq (Φ₀ h)).symm ▸ sInf_le ⟨h, rfl, rfl⟩
    have htoReal : (I (Φ₀ h)).toReal ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hIh_le
    exact (csInf_le hJ_bdd ⟨Φ₀ h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIh_le, rfl⟩).trans
      (by linarith)
  have hB_meas : Measurable (continuousPathOnIcc T B) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (hB.coord_isFilteredPreBrownianReal k).adapted) hB_cont
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Part A: Upper bound `L(ε) < JStar + η` eventually
  obtain ⟨_, ⟨y₁, hy₁_top, rfl⟩, hy₁_lt⟩ :=
    exists_lt_of_csInf_lt hJ_ne (by linarith : JStar < JStar + η / 3)
  have hIy₁_sInf :
      sInf ((fun h ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖h‖ ^ 2)) '' {h | Φ₀ h = y₁}) <
        ENNReal.ofReal ((I y₁).toReal + η / 3) := by
    rw [← hI_eq y₁]; conv_lhs => rw [← ENNReal.ofReal_toReal hy₁_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨_, ⟨h₀, rfl, rfl⟩, hh₀_lt⟩ := sInf_lt_iff.mp hIy₁_sInf
  have hh₀_sq : (1 / 2 : ℝ) * ‖h₀‖ ^ 2 < (I (Φ₀ h₀)).toReal + η / 3 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hh₀_lt
  have hh₀_val : g (Φ₀ h₀) + (1 / 2 : ℝ) * ‖h₀‖ ^ 2 < JStar + 2 * η / 3 := by linarith
  obtain ⟨u₀, _, hu₀_ctrl, hu₀_lp, hu₀_norm⟩ :=
    exists_deterministic_boundedPredictableControl ℱ P T h₀
  obtain ⟨δ_up, hδ_up_pos, hδ_up_cont⟩ :=
    Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := Φ₀ h₀)) (η / 6) (by positivity)
  have hprob_up_real : Tendsto (fun ε : ℝ ↦ (P {ω : Ω |
      δ_up / 2 < dist (Γ ε (shiftedBrownianPath T B
        (fun s _ ↦ (1 / Real.sqrt ε) • u₀ s) ω)) (Φ₀ h₀)}).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hprob_up : Tendsto (fun ε : ℝ ↦ P {ω : Ω |
        δ_up / 2 < dist (Γ ε (shiftedBrownianPath T B
          (fun s _ ↦ (1 / Real.sqrt ε) • u₀ s) ω)) (Φ₀ h₀)}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [hu₀_lp] using
        hconv (‖h₀‖ ^ 2) (sq_nonneg _) (fun _ s _ ↦ u₀ s) (.of_forall fun _ ↦ hu₀_ctrl)
          (δ_up / 2) (half_pos hδ_up_pos)
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprob_up
  let M : ℝ := ‖g‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hg_le_M : ∀ y : E, |g y| ≤ M := fun y ↦
    (g.norm_coe_le_norm y).trans (by dsimp [M]; linarith)
  have hJStar_le_M : JStar ≤ M := by
    have h1 := hJ_le_ctrl 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h1
    linarith [(abs_le.mp (hg_le_M (Φ₀ 0))).2]
  have hmap_int_fn : ∀ {ε : ℝ}, 0 < ε → Measurable (Γ ε) →
      μ ε = Measure.map (fun ω ↦ Γ ε (continuousPathOnIcc T B ω)) P →
      ∫ x, Real.exp (-g x / ε) ∂μ ε =
        ∫ ω, Real.exp (-(g (Γ ε (continuousPathOnIcc T B ω)) / ε)) ∂P := by
    intro ε _ hΓm hμe
    have hmφ : AEMeasurable (fun ω ↦ Γ ε (continuousPathOnIcc T B ω)) P :=
      (hΓm.comp hB_meas).aemeasurable
    have hcont : Continuous (fun x : E ↦ Real.exp (-g x / ε)) :=
      Real.continuous_exp.comp (g.continuous.neg.div_const ε)
    rw [hμe, integral_map hmφ hcont.aestronglyMeasurable]
    congr 1; ext ω; ring_nf
  have hint_g_shift : ∀ {ε Nv : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)},
      Measurable (Γ ε) → IsBoundedPredictableControl ℱ P m T Nv v →
      Integrable (fun ω ↦ g (Γ ε (shiftedBrownianPath T B v ω))) P := fun hΓm hv ↦
    Integrable.mono' (integrable_const M)
      (g.continuous.measurable.comp (hΓm.comp (measurable_shiftedBrownianPath hℱ hB hB_cont
        hv))).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_le_M _)
  have hctrl_scale : ∀ {ε Nv : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)},
      0 < ε → IsBoundedPredictableControl ℱ P m T Nv v →
      IsBoundedPredictableControl ℱ P m T (ε * Nv) (fun s ω ↦ Real.sqrt ε • v s ω) := by
    intro ε Nv v hε hv
    refine ⟨fun k ↦ by simpa using (hv.isStronglyPredictable k).const_mul (Real.sqrt ε),
      hv.ae_memLp.mono fun ω hlp ↦ hlp.const_smul (Real.sqrt ε),
      hv.ae_energy_le.mono fun ω hle ↦ ?_⟩
    have hsq : (fun s : ℝ≥0 ↦ ‖Real.sqrt ε • v s ω‖ ^ 2) = fun s ↦ ε * ‖v s ω‖ ^ 2 := by
      ext s; simp [norm_smul, abs_of_pos (Real.sqrt_pos.mpr hε), mul_pow, Real.sq_sqrt hε.le]
    rw [hsq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle hε.le
  have hup_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      -(Real.toNNReal ε : ℝ) *
        Real.log (∫ x, Real.exp (-g x / (Real.toNNReal ε : ℝ)) ∂μ ε) < JStar + η := by
    filter_upwards [hε_pos_real, hΓ_meas, hμ_eq,
      (tendsto_order.mp hprob_up_real).2 (η / (12 * M)) (by positivity)]
      with ε hε hΓm hμe hp_small
    rw [Real.coe_toNNReal ε hε.le, hmap_int_fn hε hΓm hμe]
    let Fε : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ := fun w ↦ g (Γ ε w) / ε
    have hFε_meas : Measurable Fε := (g.continuous.measurable.comp hΓm).div_const ε
    have hFε_bdd : ∃ C : ℝ, ∀ w, |Fε w| ≤ C :=
      ⟨M / ε, fun w ↦ by
        dsimp [Fε]; rw [abs_div, abs_of_pos hε]
        exact div_le_div_of_nonneg_right (hg_le_M _) hε.le⟩
    have hbd := congrArg (fun r : ℝ ↦ ε * r) (hvar hFε_meas hFε_bdd)
    let v_up : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun s _ ↦ (1 / Real.sqrt ε) • u₀ s
    have hv_up_ctrl : IsBoundedPredictableControl ℱ P m T (‖h₀‖ ^ 2 / ε) v_up := by
      refine ⟨fun k ↦ by simpa [v_up] using (hu₀_ctrl.isStronglyPredictable k).const_mul _,
        hu₀_ctrl.ae_memLp.mono fun ω hlp ↦ hlp.const_smul (1 / Real.sqrt ε),
        .of_forall fun ω ↦ ?_⟩
      have h1 : (fun s : ℝ≥0 ↦ ‖v_up s ω‖ ^ 2) = fun s ↦ (1 / ε) * ‖u₀ s‖ ^ 2 := by
        ext s; simp [v_up, norm_smul, abs_of_pos (Real.sqrt_pos.mpr hε), mul_pow,
          Real.sq_sqrt hε.le]
      rw [h1, integral_const_mul, hu₀_norm]; ring_nf; exact le_rfl
    let VSet : Set ℝ := (fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) ↦
      ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
        Fε (shiftedBrownianPath T B v ω)) ∂P) ''
      {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}
    have hV_bdd : BddBelow VSet := by
      refine ⟨-(M / ε), ?_⟩
      rintro _ ⟨v, ⟨Nv, _, hv⟩, rfl⟩
      have h1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) P :=
        (integrable_energy_of_boundedPredictableControl hv).const_mul (1 / 2)
      have h2 : Integrable (fun ω ↦ Fε (shiftedBrownianPath T B v ω)) P :=
        (hint_g_shift hΓm hv).div_const ε
      have hlow : ∀ ω : Ω, -(M / ε) ≤
          (1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
            Fε (shiftedBrownianPath T B v ω) := fun ω ↦ by
        have hnn : 0 ≤ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hF_ge : -(M / ε) ≤ Fε (shiftedBrownianPath T B v ω) := by
          dsimp [Fε]; rw [← neg_div]
          exact div_le_div_of_nonneg_right ((abs_le.mp (hg_le_M _)).1) hε.le
        linarith
      have hc : ∫ _ : Ω, -(M / ε) ∂P = -(M / ε) := by simp
      exact hc.symm.trans_le (integral_mono (integrable_const _) (h1.add h2) hlow)
    have hsInf_le : sInf VSet ≤
        ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v_up s ω‖ ^ 2 ∂nnvolume) +
          Fε (shiftedBrownianPath T B v_up ω)) ∂P :=
      csInf_le hV_bdd ⟨v_up, ⟨‖h₀‖ ^ 2 / ε, by positivity, hv_up_ctrl⟩, rfl⟩
    have hL_le : -ε * Real.log (∫ ω, Real.exp (-Fε (continuousPathOnIcc T B ω)) ∂P) ≤
        (1 / 2 : ℝ) * ‖h₀‖ ^ 2 + ∫ ω, g (Γ ε (shiftedBrownianPath T B v_up ω)) ∂P := by
      have h1 : -ε * Real.log (∫ ω, Real.exp (-Fε (continuousPathOnIcc T B ω)) ∂P) ≤
          ε * ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v_up s ω‖ ^ 2 ∂nnvolume) +
            Fε (shiftedBrownianPath T B v_up ω)) ∂P := by
        rw [show -ε * Real.log (∫ ω, Real.exp (-Fε (continuousPathOnIcc T B ω)) ∂P) =
          ε * (-Real.log (∫ ω, Real.exp (-Fε (continuousPathOnIcc T B ω)) ∂P)) by ring, hbd]
        exact mul_le_mul_of_nonneg_left hsInf_le hε.le
      have hint1 : Integrable (fun ω ↦ (1 / 2 : ℝ) *
          ∫ s in Set.Icc 0 T, ‖v_up s ω‖ ^ 2 ∂nnvolume) P :=
        (integrable_energy_of_boundedPredictableControl hv_up_ctrl).const_mul (1 / 2)
      have hint2 : Integrable (fun ω ↦ Fε (shiftedBrownianPath T B v_up ω)) P :=
        (hint_g_shift hΓm hv_up_ctrl).div_const ε
      have h_en_const : ∀ ω : Ω,
          ∫ s in Set.Icc 0 T, ‖v_up s ω‖ ^ 2 ∂nnvolume = ‖h₀‖ ^ 2 / ε := fun ω ↦ by
        have hsq : (fun s : ℝ≥0 ↦ ‖v_up s ω‖ ^ 2) = fun s ↦ (1 / ε) * ‖u₀ s‖ ^ 2 := by
          ext s; simp [v_up, norm_smul, abs_of_pos (Real.sqrt_pos.mpr hε), mul_pow,
            Real.sq_sqrt hε.le]
        rw [hsq, integral_const_mul, hu₀_norm]; ring
      rw [integral_add hint1 hint2, mul_add, ← integral_const_mul, ← integral_const_mul] at h1
      refine h1.trans_eq ?_
      have hc1 : ∫ ω : Ω, ε * ((1 / 2 : ℝ) * ∫ s in Set.Icc 0 T, ‖v_up s ω‖ ^ 2 ∂nnvolume) ∂P =
          (1 / 2 : ℝ) * ‖h₀‖ ^ 2 := by
        rw [show (fun ω : Ω ↦ ε * ((1 / 2 : ℝ) * ∫ s in Set.Icc 0 T, ‖v_up s ω‖ ^ 2 ∂nnvolume)) =
          fun _ ↦ (1 / 2 : ℝ) * ‖h₀‖ ^ 2 from funext fun ω ↦ by
            rw [h_en_const ω]; field_simp [hε.ne']]; simp
      have hc2 : ∫ ω : Ω, ε * Fε (shiftedBrownianPath T B v_up ω) ∂P =
          ∫ ω : Ω, g (Γ ε (shiftedBrownianPath T B v_up ω)) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by dsimp [Fε]; field_simp [hε.ne'])
      rw [hc1, hc2]
    let Bad_up : Set Ω :=
      {ω : Ω | δ_up / 2 < dist (Γ ε (shiftedBrownianPath T B v_up ω)) (Φ₀ h₀)}
    let MSet_up : Set Ω := toMeasurable P Bad_up
    have hpt_up : ∀ ω : Ω, g (Γ ε (shiftedBrownianPath T B v_up ω)) ≤
        (g (Φ₀ h₀) + η / 6) + MSet_up.indicator (fun _ ↦ 2 * M) ω := fun ω ↦ by
      by_cases hω : ω ∈ MSet_up
      · rw [Set.indicator_of_mem hω]
        have h1 := (abs_le.mp (hg_le_M (Γ ε (shiftedBrownianPath T B v_up ω)))).2
        have h2 := (abs_le.mp (hg_le_M (Φ₀ h₀))).1
        linarith
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hd_lt : dist (Γ ε (shiftedBrownianPath T B v_up ω)) (Φ₀ h₀) < δ_up :=
          (not_lt.mp fun hb ↦ hω (subset_toMeasurable P Bad_up hb)).trans_lt
            (half_lt_self hδ_up_pos)
        have hg_dist : dist (g (Γ ε (shiftedBrownianPath T B v_up ω))) (g (Φ₀ h₀)) < η / 6 :=
          hδ_up_cont hd_lt
        rw [Real.dist_eq] at hg_dist
        linarith [(abs_lt.mp hg_dist).2]
    have hg_int : Integrable (fun ω ↦ g (Γ ε (shiftedBrownianPath T B v_up ω))) P :=
      hint_g_shift hΓm hv_up_ctrl
    have hrhs_int : Integrable
        (fun ω ↦ (g (Φ₀ h₀) + η / 6) + MSet_up.indicator (fun _ ↦ 2 * M) ω) P :=
      (integrable_const _).add
        ((integrable_const _).indicator (measurableSet_toMeasurable P Bad_up))
    have hint_le := integral_mono hg_int hrhs_int hpt_up
    rw [integral_add (integrable_const _)
      ((integrable_const _).indicator (measurableSet_toMeasurable P Bad_up)),
      integral_const, integral_indicator (measurableSet_toMeasurable P Bad_up),
      setIntegral_const, probReal_univ, one_smul, Measure.real_def,
      measure_toMeasurable Bad_up, smul_eq_mul] at hint_le
    have hmul_lt : (P Bad_up).toReal * (2 * M) < η / 6 := by
      have h1 : (P Bad_up).toReal * (2 * M) < (η / (12 * M)) * (2 * M) :=
        mul_lt_mul_of_pos_right hp_small (by positivity)
      have h2 : (η / (12 * M)) * (2 * M) = η / 6 := by field_simp [hM_pos.ne']; ring
      linarith
    linarith
  -- Part B: Lower bound `JStar - η < L(ε)` eventually
  let N₀ : ℝ := 8 * M * (4 * M + η / 2) / η + 1
  have hN₀_pos : 0 < N₀ := by dsimp [N₀]; positivity
  have hN₀_tail : 2 * M * ((4 * M + η / 2) / N₀) < η / 4 := by
    rw [mul_div_assoc', div_lt_iff₀ hN₀_pos]
    have h1 := (div_lt_iff₀ hη).mp (by dsimp [N₀]; linarith : 8 * M * (4 * M + η / 2) / η < N₀)
    linarith
  obtain ⟨δ_low, hδ_low_pos, hδ_low_unif⟩ :=
    exists_uniform_continuity_along_compact (hcpct N₀ hN₀_pos.le) g (by positivity : 0 < η / 4)
  have hzero_ctrl : IsBoundedPredictableControl ℱ P m T 0 0 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ⟨fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ MemLp.zero,
      .of_forall fun _ ↦ by simp⟩
  classical
  have hex_quasi : ∀ ε : ℝ, 0 < ε → Measurable (Γ ε) →
      ∃ (N : ℝ) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)),
        0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v ∧
        ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
          g (Γ ε (shiftedBrownianPath T B v ω)) / ε) ∂P <
          -Real.log (∫ ω, Real.exp (-(g (Γ ε (continuousPathOnIcc T B ω)) / ε)) ∂P) +
            (η / 4) / ε := by
    intro ε hε hΓm
    let Fε : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ := fun w ↦ g (Γ ε w) / ε
    have hFε_meas : Measurable Fε := (g.continuous.measurable.comp hΓm).div_const ε
    have hFε_bdd : ∃ C : ℝ, ∀ w, |Fε w| ≤ C := ⟨M / ε, fun w ↦ by
      dsimp [Fε]; rw [abs_div, abs_of_pos hε]; exact div_le_div_of_nonneg_right (hg_le_M _) hε.le⟩
    let VSet : Set ℝ := (fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) ↦
      ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
        Fε (shiftedBrownianPath T B v ω)) ∂P) ''
      {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}
    have hV_ne : VSet.Nonempty := ⟨_, 0, ⟨0, le_rfl, hzero_ctrl⟩, rfl⟩
    obtain ⟨_, ⟨v, ⟨Nv, hNv, hv⟩, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hV_ne
      (lt_add_of_pos_right (sInf VSet) (by positivity : 0 < (η / 4) / ε))
    rw [← hvar hFε_meas hFε_bdd] at hv_lt
    exact ⟨Nv, v, hNv, hv, hv_lt⟩
  let vFam : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun ε ↦
    if h : 0 < ε ∧ Measurable (Γ ε) then (hex_quasi ε h.1 h.2).choose_spec.choose else 0
  let hFam : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun ε s ω ↦ Real.sqrt ε • vFam ε s ω
  let hBar : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun ε ↦ stopControlAtEnergy T N₀ (hFam ε)
  have hhBar_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBoundedPredictableControl ℱ P m T N₀ (hBar ε) := by
    filter_upwards [hε_pos_real, hΓ_meas] with ε hε hΓm
    obtain ⟨_, hv_ctrl, _⟩ := (hex_quasi ε hε hΓm).choose_spec.choose_spec
    have hv_eq : vFam ε = (hex_quasi ε hε hΓm).choose_spec.choose := dite_eq_left ⟨hε, hΓm⟩
    have hFam_eq : hFam ε = fun s ω ↦ Real.sqrt ε • (hex_quasi ε hε hΓm).choose_spec.choose s ω :=
      by dsimp only [hFam]; rw [hv_eq]
    exact (isBoundedPredictableControl_stopControlAtEnergy hN₀_pos.le
      (hFam_eq ▸ hctrl_scale hε hv_ctrl)).1
  have hprob_low : Tendsto (fun ε : ℝ ↦ P {ω : Ω |
      δ_low < dist (Γ ε (shiftedBrownianPath T B
        (fun s ω' ↦ (1 / Real.sqrt ε) • hBar ε s ω') ω))
        (Φ₀ (controlToLp m T (hBar ε) ω))}) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hconv N₀ hN₀_pos.le hBar hhBar_ev δ_low hδ_low_pos
  have hprob_low_real : Tendsto (fun ε : ℝ ↦ (P {ω : Ω |
      δ_low < dist (Γ ε (shiftedBrownianPath T B
        (fun s ω' ↦ (1 / Real.sqrt ε) • hBar ε s ω') ω))
        (Φ₀ (controlToLp m T (hBar ε) ω))}).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprob_low
  have hlow_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      JStar - η < -(Real.toNNReal ε : ℝ) *
        Real.log (∫ x, Real.exp (-g x / (Real.toNNReal ε : ℝ)) ∂μ ε) := by
    filter_upwards [hε_pos_real, hΓ_meas, hμ_eq,
      (tendsto_order.mp hprob_low_real).2 (η / (8 * M)) (by positivity)]
      with ε hε hΓm hμe hp_low
    rw [Real.coe_toNNReal ε hε.le, hmap_int_fn hε hΓm hμe]
    let Nv : ℝ := (hex_quasi ε hε hΓm).choose
    let vε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := (hex_quasi ε hε hΓm).choose_spec.choose
    obtain ⟨hNv, hv_ctrl, hv_quasi⟩ := (hex_quasi ε hε hΓm).choose_spec.choose_spec
    have hv_eq : vFam ε = vε := dite_eq_left ⟨hε, hΓm⟩
    have hFam_eq : hFam ε = fun s ω ↦ Real.sqrt ε • vε s ω := by
      dsimp only [hFam]; rw [hv_eq]
    have hh_ctrl : IsBoundedPredictableControl ℱ P m T (ε * Nv) (hFam ε) :=
      hFam_eq ▸ hctrl_scale hε hv_ctrl
    obtain ⟨_, hh_stop_agree⟩ :=
      isBoundedPredictableControl_stopControlAtEnergy hN₀_pos.le hh_ctrl
    let Lval : ℝ := -ε * Real.log (∫ ω, Real.exp (-(g (Γ ε (continuousPathOnIcc T B ω)) / ε)) ∂P)
    have hLval_le_M : Lval ≤ M := by
      have hexp_int : Integrable
          (fun ω ↦ Real.exp (-(g (Γ ε (continuousPathOnIcc T B ω)) / ε))) P :=
        Integrable.mono' (integrable_const (Real.exp (M / ε)))
          ((Real.continuous_exp.comp
            (continuous_neg.comp (g.continuous.div_const ε))).measurable.comp
              (hΓm.comp hB_meas)).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_exp.mpr (by
              rw [← neg_div]; exact div_le_div_of_nonneg_right
                (neg_le.mp (abs_le.mp (hg_le_M _)).1) hε.le))
      have hint_ge : Real.exp (-(M / ε)) ≤
          ∫ ω, Real.exp (-(g (Γ ε (continuousPathOnIcc T B ω)) / ε)) ∂P := by
        have hc : ∫ _ : Ω, Real.exp (-(M / ε)) ∂P = Real.exp (-(M / ε)) := by simp
        exact hc.symm.trans_le (integral_mono (integrable_const _) hexp_int fun ω ↦
          Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
            ((abs_le.mp (hg_le_M _)).2) hε.le)))
      have hlog_ge : -(M / ε) ≤
          Real.log (∫ ω, Real.exp (-(g (Γ ε (continuousPathOnIcc T B ω)) / ε)) ∂P) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hint_ge
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog_ge) hε.le
      rw [neg_neg, mul_div_cancel₀ _ hε.ne'] at hmul
      dsimp [Lval]; linarith
    have h_scaled_quasi :
        ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume) +
          g (Γ ε (shiftedBrownianPath T B vε ω))) ∂P < Lval + η / 4 := by
      have hmul := mul_lt_mul_of_pos_left hv_quasi hε
      have hrhs : ε * (-Real.log (∫ ω, Real.exp (-(g (Γ ε (continuousPathOnIcc T B ω)) / ε)) ∂P) +
          (η / 4) / ε) = Lval + η / 4 := by
        dsimp [Lval]; rw [mul_add, mul_div_cancel₀ _ hε.ne']; ring
      rw [hrhs, ← integral_const_mul] at hmul
      refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans_lt hmul
      have hsq : ∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume =
          ε * ∫ s in Set.Icc 0 T, ‖vε s ω‖ ^ 2 ∂nnvolume := by
        have h1 : (fun s : ℝ≥0 ↦ ‖hFam ε s ω‖ ^ 2) = fun s ↦ ε * ‖vε s ω‖ ^ 2 := by
          ext s; rw [hFam_eq]; dsimp only
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hε.le]
        rw [h1, integral_const_mul]
      rw [hsq]
      set Iω : ℝ := ∫ s in Set.Icc 0 T, ‖vε s ω‖ ^ 2 ∂nnvolume
      set Gω : ℝ := g (Γ ε (shiftedBrownianPath T B vε ω))
      change (1 / 2 : ℝ) * (ε * Iω) + Gω = ε * ((1 / 2 : ℝ) * Iω + Gω / ε)
      rw [mul_add, mul_div_cancel₀ _ hε.ne']; ring
    have hg_vε_int : Integrable (fun ω ↦ g (Γ ε (shiftedBrownianPath T B vε ω))) P :=
      hint_g_shift hΓm hv_ctrl
    have hh_en_int : Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume) P :=
      integrable_energy_of_boundedPredictableControl hh_ctrl
    have hh_en_bound : ∫ ω, (∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume) ∂P ≤
        4 * M + η / 2 := by
      have hsplit := integral_add (hh_en_int.const_mul (1 / 2)) hg_vε_int
      rw [integral_const_mul] at hsplit
      have hg_ge : -M ≤ ∫ ω, g (Γ ε (shiftedBrownianPath T B vε ω)) ∂P := by
        have hc : ∫ _ : Ω, (-M) ∂P = -M := by simp
        exact hc.symm.trans_le (integral_mono (integrable_const _) hg_vε_int fun ω ↦
          (abs_le.mp (hg_le_M _)).1)
      linarith
    -- Markov bound via `multiItoQuadVar`
    let Hh : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if s ≤ T then -hFam ε s ω k else 0
    have hHh (k : Fin m) : LocallyBrownianIntegrable ℱ P (Hh k) :=
      locallyBrownianIntegrable_stopped hh_ctrl k
    have hQh_meas : Measurable (multiItoQuadVar Hh T) := by
      rw [multiItoQuadVar_def]
      exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        ((isStronglyPredictable_itoQuadVar (hHh k).isStronglyPredictable).stronglyAdapted T).mono
          (ℱ.le T)).measurable
    have hQh_ae : multiItoQuadVar Hh T =ᵐ[P]
        fun ω ↦ ∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume :=
      hh_ctrl.ae_memLp.mono fun ω hlp ↦ multiItoQuadVar_stopped_eq_integral hlp le_rfl
    have hQh_int : Integrable (multiItoQuadVar Hh T) P := hh_en_int.congr hQh_ae.symm
    let Exc : Set Ω := {ω : Ω | N₀ < multiItoQuadVar Hh T ω}
    have hExc_meas : MeasurableSet Exc := measurableSet_Ioi.preimage hQh_meas
    have hExc_prob : (P Exc).toReal ≤ (4 * M + η / 2) / N₀ := by
      have h1 : N₀ * (P Exc).toReal = ∫ _ in Exc, N₀ ∂P := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in Exc, N₀ ∂P ≤ ∫ ω in Exc, multiItoQuadVar Hh T ω ∂P :=
        setIntegral_mono_on (integrable_const N₀).integrableOn hQh_int.integrableOn hExc_meas
          fun ω hω ↦ le_of_lt hω
      have h3 : ∫ ω in Exc, multiItoQuadVar Hh T ω ∂P ≤ ∫ ω, multiItoQuadVar Hh T ω ∂P :=
        setIntegral_le_integral hQh_int (.of_forall fun ω ↦ multiItoQuadVar_nonneg Hh T ω)
      have h4 : ∫ ω, multiItoQuadVar Hh T ω ∂P =
          ∫ ω, (∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume) ∂P :=
        integral_congr_ae hQh_ae
      rw [le_div_iff₀ hN₀_pos, mul_comm]
      linarith
    let Dev : Set Ω := {ω : Ω |
      δ_low < dist (Γ ε (shiftedBrownianPath T B
        (fun s ω' ↦ (1 / Real.sqrt ε) • hBar ε s ω') ω))
        (Φ₀ (controlToLp m T (hBar ε) ω))}
    let Bad_low : Set Ω := toMeasurable P (Exc ∪ Dev)
    have hBad_prob : (P Bad_low).toReal ≤ (P Exc).toReal + (P Dev).toReal := by
      rw [measure_toMeasurable]
      have hu : P (Exc ∪ Dev) ≤ P Exc + P Dev := measure_union_le Exc Dev
      have hfin : P Exc + P Dev ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top P Exc, measure_ne_top P Dev⟩
      exact (ENNReal.toReal_mono hfin hu).trans_eq
        (ENNReal.toReal_add (measure_ne_top P Exc) (measure_ne_top P Dev))
    have hv_recover : (fun s ω' ↦ (1 / Real.sqrt ε) • hFam ε s ω') = vε := by
      ext s ω' i
      dsimp only [hFam]
      rw [hv_eq, smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr hε).ne', one_smul]
    have hae_lower : ∀ᵐ ω ∂P,
        (JStar - η / 4) - Bad_low.indicator (fun _ ↦ 2 * M) ω ≤
          (1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume) +
            g (Γ ε (shiftedBrownianPath T B vε ω)) := by
      filter_upwards [hh_ctrl.ae_memLp, hQh_ae, hh_stop_agree] with ω hlp hq_eq hagree
      by_cases hbad : ω ∈ Bad_low
      · rw [Set.indicator_of_mem hbad]
        have hnn : 0 ≤ ∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hg_min := (abs_le.mp (hg_le_M (Γ ε (shiftedBrownianPath T B vε ω)))).1
        linarith
      · rw [Set.indicator_of_notMem hbad, sub_zero]
        have hnot_u : ω ∉ Exc ∪ Dev := fun hu ↦ hbad (subset_toMeasurable P (Exc ∪ Dev) hu)
        have hle_N₀ : ∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume ≤ N₀ := by
          rw [← hq_eq]
          exact not_lt.mp fun hgt ↦ hnot_u (Or.inl hgt)
        obtain ⟨hlp_eq, hshift_eq⟩ := hagree hle_N₀
        have hY_eq : shiftedBrownianPath T B
            (fun s ω' ↦ (1 / Real.sqrt ε) • hBar ε s ω') ω =
            shiftedBrownianPath T B vε ω := by
          simpa only [hBar, hv_recover] using hshift_eq B (1 / Real.sqrt ε)
        have hd_le : dist (Γ ε (shiftedBrownianPath T B vε ω))
            (Φ₀ (controlToLp m T (hFam ε) ω)) ≤ δ_low := by
          rw [← hY_eq, ← hlp_eq]
          exact not_lt.mp fun hgt ↦ hnot_u (Or.inr hgt)
        have hnorm_lp : ‖controlToLp m T (hFam ε) ω‖ ^ 2 =
            ∫ s in Set.Icc 0 T, ‖hFam ε s ω‖ ^ 2 ∂nnvolume :=
          norm_controlToLp_sq hlp
        have hz_mem : Φ₀ (controlToLp m T (hFam ε) ω) ∈ Φ₀ '' {h | ‖h‖ ^ 2 ≤ N₀} :=
          ⟨controlToLp m T (hFam ε) ω, by simp [hnorm_lp, hle_N₀], rfl⟩
        have hg_close := (abs_lt.mp (hδ_low_unif _ hz_mem _ hd_le)).1
        have hJ_le := hJ_le_ctrl (controlToLp m T (hFam ε) ω)
        rw [hnorm_lp] at hJ_le
        linarith
    have hlhs_int : Integrable (fun ω ↦ (JStar - η / 4) - Bad_low.indicator (fun _ ↦ 2 * M) ω) P :=
      (integrable_const _).sub
        ((integrable_const _).indicator (measurableSet_toMeasurable P (Exc ∪ Dev)))
    have hint_ge := integral_mono_ae hlhs_int ((hh_en_int.const_mul (1 / 2)).add hg_vε_int)
      hae_lower
    simp only [Pi.add_apply] at hint_ge
    rw [integral_sub (integrable_const _)
      ((integrable_const _).indicator (measurableSet_toMeasurable P (Exc ∪ Dev))),
      integral_const, integral_indicator (measurableSet_toMeasurable P (Exc ∪ Dev)),
      setIntegral_const, probReal_univ, one_smul, Measure.real_def, smul_eq_mul] at hint_ge
    have hbad_eq : P (toMeasurable P (Exc ∪ Dev)) = P Bad_low := rfl
    rw [hbad_eq] at hint_ge
    have hpen_lt : (P Bad_low).toReal * (2 * M) < η / 2 := by
      have h1 : (P Bad_low).toReal * (2 * M) ≤
          ((P Exc).toReal + (P Dev).toReal) * (2 * M) :=
        mul_le_mul_of_nonneg_right hBad_prob (by positivity)
      have h2 : (P Exc).toReal * (2 * M) < η / 4 := by
        have := mul_le_mul_of_nonneg_right hExc_prob (by positivity : 0 ≤ 2 * M)
        linarith [hN₀_tail]
      have h3 : (P Dev).toReal * (2 * M) < η / 4 := by
        have hm := mul_lt_mul_of_pos_right hp_low (by positivity : 0 < 2 * M)
        have heq : (η / (8 * M)) * (2 * M) = η / 4 := by field_simp [hM_pos.ne']; ring
        linarith
      linarith
    dsimp [Lval] at h_scaled_quasi
    linarith
  filter_upwards [hup_ev, hlow_ev] with ε hup hlow
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Bounded Borel functionals on $C([0, T], \mathbb{R}^m)$ yield integrable Boltzmann weights
$\exp(-F(B|_{[0, T]}))$ automatically under any usual-conditions Brownian motion. -/
lemma integrable_exp_neg_bounded_continuousPathOnIcc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P) {m : ℕ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (T : ℝ≥0)
    {F : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ}
    (hF_meas : Measurable F) {C : ℝ} (hC : ∀ w, |F w| ≤ C) :
    Integrable (fun ω ↦ Real.exp (-F (continuousPathOnIcc T B ω))) P :=
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  Integrable.mono' (integrable_const (Real.exp C))
    (Real.continuous_exp.measurable.comp (hF_meas.neg.comp (measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (hB.coord_isFilteredPreBrownianReal k).adapted) hB_cont))).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp (hC _)).1))

/-- **Matoussi–Sabbagh–Zhang Small-Noise LDP Corollary**: combining
`budhiraja_dupuis_variational_representation` with `hasLDP_of_variational_laplace_criteria` yields
the small-noise Freidlin–Wentzell LDP under compact deterministic ball images and convergence in
probability of controlled trajectories. -/
theorem matoussi_sabbagh_zhang_smallNoise_hasLDP
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (T : ℝ≥0)
    [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Φ₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (nnvolume.restrict (Set.Icc 0 T)) → E}
    {I : E → ℝ≥0∞}
    (hI_eq : ∀ y : E, I y =
      sInf ((fun h ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖h‖ ^ 2)) '' {h | Φ₀ h = y}))
    (hgood : IsGoodRateFunction I)
    (hcpct : ∀ N : ℝ, 0 ≤ N → IsCompact (Φ₀ '' {h | ‖h‖ ^ 2 ≤ N}))
    {Γ : ℝ → C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → E}
    {μ : ℝ → Measure E} [∀ ε, IsProbabilityMeasure (μ ε)]
    (hΓ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Measurable (Γ ε))
    (hμ_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ ε = Measure.map (fun ω ↦ Γ ε (continuousPathOnIcc T B ω)) P)
    (hconv : ∀ (N : ℝ), 0 ≤ N →
      ∀ (hFam : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)),
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBoundedPredictableControl ℱ P m T N (hFam ε)) →
        ∀ (δ : ℝ), 0 < δ →
          Tendsto (fun ε : ℝ ↦ P {ω : Ω |
            δ < dist (Γ ε (shiftedBrownianPath T B
              (fun s ω' ↦ (1 / Real.sqrt ε) • hFam ε s ω') ω))
              (Φ₀ (controlToLp m T (hFam ε) ω))}) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal μ I :=
  hasLDP_of_variational_laplace_criteria hℱ hB hB_cont T
    (fun hFm hFb ↦
      budhiraja_dupuis_variational_representation hℱ hB hB.isProbabilityMeasure hB_cont T hFm hFb)
    hI_eq hgood hcpct hΓ_meas hμ_eq hconv

/-! ### 4. Base Case, Non-Degenerate Instantiation, and Unbounded-Potential Sharpness -/

/-- **Unconditional Constant-Potential Variational Identity**: for any constant functional
$F(w) \equiv c$, $-\log \mathbb{E}[\exp(-F(B|_{[0, T]}))] = c$ coincides unconditionally with the
variational infimum over bounded-energy predictable controls, attained at $v \equiv 0$. -/
theorem variational_eq_of_const_potential
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (_B : Fin m → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (c : ℝ) :
    -Real.log (∫ _ : Ω, Real.exp (-c) ∂P) = c ∧
    sInf ((fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) ↦
      ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) + c) ∂P) ''
      {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}) = c := by
  have hzero_ctrl : IsBoundedPredictableControl ℱ P m T 0 0 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ⟨fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ MemLp.zero,
      .of_forall fun _ ↦ by simp⟩
  have hge_c : ∀ y ∈ (fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) ↦
      ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) + c) ∂P) ''
      {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}, c ≤ y := by
    rintro _ ⟨v, ⟨_, _, hv⟩, rfl⟩
    have h1 := (integrable_energy_of_boundedPredictableControl hv).const_mul (1 / 2 : ℝ)
    refine (by simp : ∫ _ : Ω, c ∂P = c).symm.trans_le (integral_mono (integrable_const c)
      (h1.add (integrable_const c)) fun ω ↦ by
        have hnn : 0 ≤ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume :=
          integral_nonneg fun _ ↦ sq_nonneg _
        linarith)
  have hval0 : ∫ ω : Ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T,
      ‖(0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) s ω‖ ^ 2 ∂nnvolume) + c) ∂P = c := by simp
  exact ⟨by simp, le_antisymm ((csInf_le ⟨c, hge_c⟩ ⟨0, ⟨0, le_rfl, hzero_ctrl⟩,
    rfl⟩).trans_eq hval0) (le_csInf ⟨_, 0, ⟨0, le_rfl, hzero_ctrl⟩, rfl⟩ hge_c)⟩

/-- **Unbounded Quadratic Potential Sharpness**: boundedness of $F$ from below cannot be omitted in
the variational representation; for $f(x) = -\frac{1}{2} x^2$ under the standard normal measure
`gaussianReal 0 1`, $\int_{\mathbb{R}} \exp(-f(x))\,\mathrm{d}\mathcal{N}(0, 1)(x) = \infty$. -/
theorem lintegral_exp_half_sq_gaussianReal_eq_top :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(-(1 / 2 : ℝ) * x ^ 2))) ∂gaussianReal 0 1 = ⊤ := by
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(-(1 / 2 : ℝ) * x ^ 2)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (continuous_neg.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_gaussianPDF 0 1).aemeasurable hmeas.aemeasurable]
  have hcongr : ∀ x : ℝ,
      gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-(-(1 / 2 : ℝ) * x ^ 2))) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) := fun x ↦ by
    rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
    congr 1; simp only [sub_zero, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    rw [show -x ^ 2 / 2 + -(-(1 / 2 : ℝ) * x ^ 2) = 0 by ring, Real.exp_zero, mul_one]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hcongr, lintegral_const, Real.volume_univ, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private lemma exists_nontrivial_usualBrownian_space :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (B : Fin 1 → ℝ≥0 → Ω → ℝ),
      SatisfiesUsualConditions ℱ P ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) := by
  let Ω₀ := NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi
  let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    ((Filtration.natural gluedWienerProcess hm).nullAugment stdWienerInfinitePi).rightCont
  let P₀ : Measure Ω₀ := stdWienerInfinitePi.completion
  let B₀ : Fin 1 → ℝ≥0 → Ω₀ → ℝ := fun _ t ω ↦ gluedWienerProcess t ω
  have hnt : Nontrivial Ω₀ :=
    ⟨⟨(fun _ ↦ ContinuousMap.const unitInterval (0 : ℝ) : ℕ → C(unitInterval, ℝ)),
      (fun _ ↦ ContinuousMap.const unitInterval (1 : ℝ) : ℕ → C(unitInterval, ℝ)),
      fun h ↦ zero_ne_one (congrArg (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω 0 0) h)⟩⟩
  have hW1 : IsFilteredPreBrownianReal ℱ₀ (B₀ 0) P₀ :=
    isBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_rightCont_nullAugment_natural hm
  have hℱ₀ : SatisfiesUsualConditions ℱ₀ P₀ := by
    rw [satisfiesUsualConditions_iff]
    refine ⟨⟨(Filtration.rightCont_self _).le⟩, fun N hN ↦ ?_⟩
    have hN0 : stdWienerInfinitePi (N : Set (ℕ → C(unitInterval, ℝ))) = 0 :=
      (Measure.completion_apply stdWienerInfinitePi N).symm.trans hN
    exact ((Filtration.natural gluedWienerProcess hm).nullAugment stdWienerInfinitePi).le_rightCont
      ⊥ N (Filtration.measurableSet_nullAugment_of_null _ stdWienerInfinitePi ⊥ hN0)
  have hP₀ : IsProbabilityMeasure P₀ :=
    ⟨(stdWienerInfinitePi.completion_apply Set.univ).trans measure_univ⟩
  have hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀ := by
    refine isFilteredIndepPreBrownian_iff.mpr ⟨hP₀,
      fun i ↦ by fin_cases i; exact hW1.toIsPreBrownianReal,
      fun i ↦ by fin_cases i; exact hW1.adapted, fun s t hst ↦ ⟨iIndepFun.of_subsingleton, ?_⟩⟩
    refine indep_of_indep_of_le_left (hW1.indep_sub hst) ?_
    have heq : (fun (ω : Ω₀) (_ : Fin 1) ↦ B₀ 0 t ω - B₀ 0 s ω) =
        (fun (r : ℝ) (_ : Fin 1) ↦ r) ∘ (B₀ 0 t - B₀ 0 s) := rfl
    change MeasurableSpace.comap (fun (ω : Ω₀) (_ : Fin 1) ↦ B₀ 0 t ω - B₀ 0 s ω) inferInstance ≤ _
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ : Fin 1 ↦ measurable_id).comap_le
  exact ⟨Ω₀, hnt, inferInstance, ℱ₀, P₀, B₀, hℱ₀, hB₀,
    fun _ ↦ .of_forall continuous_gluedWienerProcess⟩

/-- **Non-Degenerate Usual-Conditions Constant-Potential Space (Standard Lean Axioms)**:
exhibits a nontrivial completed right-continuous null-augmented Wiener probability space satisfying
all standing hypotheses of the variational framework, verifying `variational_eq_of_const_potential`
under standard Lean axioms. -/
theorem exists_nontrivial_usualBrownian_variational_const :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (B : Fin 1 → ℝ≥0 → Ω → ℝ),
      SatisfiesUsualConditions ℱ P ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      (∀ (T : ℝ≥0) (c : ℝ),
        -Real.log (∫ _ : Ω, Real.exp (-c) ∂P) = c ∧
        sInf ((fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) ↦
          ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) + c) ∂P) ''
          {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P 1 T N v}) = c) := by
  obtain ⟨Ω, hnt, mΩ, ℱ, P, B, hℱ, hB, hBc⟩ := exists_nontrivial_usualBrownian_space
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  exact ⟨Ω, hnt, mΩ, ℱ, P, B, hℱ, hB, hBc, fun T c ↦ variational_eq_of_const_potential B T c⟩

/-- **Non-Degenerate Instantiation of `budhiraja_dupuis_variational_representation`**:
instantiates `budhiraja_dupuis_variational_representation` on a nontrivial usual-conditions
Brownian space at horizon $T = 1$ with the non-constant bounded Borel functional
$F(w) = \min(1, \|w(1)\|^2)$. -/
theorem exists_nontrivial_budhiraja_dupuis_instantiation :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (B : Fin 1 → ℝ≥0 → Ω → ℝ)
      (F : C(Set.Icc (0 : ℝ≥0) 1, EuclideanSpace ℝ (Fin 1)) → ℝ),
      SatisfiesUsualConditions ℱ P ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      Measurable F ∧ (∀ w, |F w| ≤ 1) ∧ (F 0 = 0 ∧ ∃ w, F w = 1) ∧
      -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc 1 B ω)) ∂P) =
        sInf ((fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) ↦
          ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 1, ‖v s ω‖ ^ 2 ∂nnvolume) +
            F (shiftedBrownianPath 1 B v ω)) ∂P) ''
          {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P 1 1 N v}) := by
  obtain ⟨Ω, hnt, mΩ, ℱ, P, B, hℱ, hB, hBc⟩ := exists_nontrivial_usualBrownian_space
  let t₁ : Set.Icc (0 : ℝ≥0) 1 := ⟨1, zero_le_one, le_rfl⟩
  let F : C(Set.Icc (0 : ℝ≥0) 1, EuclideanSpace ℝ (Fin 1)) → ℝ := fun w ↦ min 1 (‖w t₁‖ ^ 2)
  have hF_meas : Measurable F := (continuous_const.min
    ((continuous_eval_const t₁).norm.pow 2)).measurable
  have hF_bdd : ∀ w, |F w| ≤ 1 := fun w ↦
    abs_le.mpr ⟨by linarith [le_min (zero_le_one' ℝ) (sq_nonneg ‖w t₁‖)], min_le_left _ _⟩
  let w₁ : C(Set.Icc (0 : ℝ≥0) 1, EuclideanSpace ℝ (Fin 1)) :=
    ContinuousMap.const _ (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  have hw₁ : F w₁ = 1 := by
    have hn : ‖w₁ t₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [w₁]
    simp [F, hn]
  exact ⟨Ω, hnt, mΩ, ℱ, P, B, F, hℱ, hB, hBc, hF_meas, hF_bdd, ⟨by simp [F], w₁, hw₁⟩,
    budhiraja_dupuis_variational_representation hℱ hB hB.isProbabilityMeasure hBc 1 hF_meas
      ⟨1, hF_bdd⟩⟩

end ProbabilityTheory
