module

public import PaperLib.Probability.Copula.Multivariate.Measure
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Copula.Multivariate.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Mixture.Quantile

/-!
# Multivariate Gaussian Mixture Copulas

Constructs and characterizes the **multivariate Gaussian mixture copula** associated with a finite
mixture `∑ k, pₖ • N(mₖ, Sₖ)` on `EuclideanSpace ℝ (Fin d)` whose positive-weight components have
positive semidefinite covariances with positive diagonal variances.

## Main declarations

* `ProbabilityTheory.multivariateGaussianMixturePi`, marginal laws, atomlessness, continuous
  strictly increasing CDFs, and full support `ℝ`.
* `ProbabilityTheory.gaussianMixtureCopula`, `EReal`/interior CDF formulas, Sklar factorization,
  quantile data-generating transform, Sklar identification, and `d = 2` witnesses.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

private lemma measurable_ofLp_fin (d : ℕ) :
    Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
  WithLp.measurable_ofLp 2 (Fin d → ℝ)

private lemma exists_pos_weight_diag {κ : Type*} {d : ℕ}
    (p : StdSimplex ℝ≥0 κ) (S : κ → Matrix (Fin d) (Fin d) ℝ) (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j) :
    ∃ k, 0 < p.weights k ∧ (S k j j).toNNReal ≠ 0 := by
  obtain ⟨k, hk⟩ := p.support_weights_nonempty
  have hwk : 0 < p.weights k := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
  exact ⟨k, hwk, (Real.toNNReal_pos.mpr (hS k hwk).2).ne'⟩

private lemma dense_range_cdfUnit_inter_Ioo (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    Dense (Set.range (cdfUnit ν) ∩ {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1}) := by
  have hdense_Ioo : Dense {t : unitInterval | (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [dense_iff_inter_open]; intro U hU ⟨t, htU⟩
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp hU t htU
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
    have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hεpos)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact ⟨⟨(t : ℝ) + δ, add_nonneg (unitInterval.nonneg t) hδpos.le, by linarith⟩,
        hε (by simpa [Subtype.dist_eq, Real.dist_eq, abs_of_pos hδpos] using hδε),
        add_pos_of_nonneg_of_pos (unitInterval.nonneg t) hδpos, by linarith⟩
    · exact ⟨⟨(t : ℝ) - δ, by linarith, (sub_le_self _ hδpos.le).trans (unitInterval.le_one t)⟩,
        hε (by simpa [Subtype.dist_eq, Real.dist_eq, abs_of_pos hδpos] using hδε),
        by linarith, (sub_lt_self _ hδpos).trans_le (unitInterval.le_one t)⟩
  rw [dense_iff_inter_open]; intro U hU hUne
  obtain ⟨x, hxOU, hxR⟩ := dense_iff_inter_open.mp (dense_range_cdfUnit ν) _
    (hU.inter (isOpen_Ioo.preimage continuous_subtype_val))
    (dense_iff_inter_open.mp hdense_Ioo U hU hUne)
  exact ⟨x, hxOU.1, hxR, hxOU.2⟩

section
variable {κ : Type*} [Fintype κ] {d : ℕ}
  (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ (Fin d))
  (S : κ → Matrix (Fin d) (Fin d) ℝ)

/-! ### 1. Coordinate Pushforward and Marginals of Multivariate Gaussian Mixtures -/

/-- Canonical pushforward of a multivariate Gaussian mixture onto `Fin d → ℝ`. -/
def multivariateGaussianMixturePi : Measure (Fin d → ℝ) :=
  (multivariateGaussianMixtureMeasure p m S).map WithLp.ofLp

/-- Definitional unfolding of `ProbabilityTheory.multivariateGaussianMixturePi`. -/
theorem multivariateGaussianMixturePi_def :
    multivariateGaussianMixturePi p m S =
      (multivariateGaussianMixtureMeasure p m S).map WithLp.ofLp := (rfl)

/-- Every coordinate pushforward `multivariateGaussianMixturePi p m S` is a probability measure. -/
instance isProbabilityMeasure_multivariateGaussianMixturePi :
    IsProbabilityMeasure (multivariateGaussianMixturePi p m S) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_ofLp_fin d).aemeasurable).mpr inferInstance

/-- Real measure of any measurable set `s` under `multivariateGaussianMixturePi p m S`. -/
theorem multivariateGaussianMixturePi_real_apply {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
    (multivariateGaussianMixturePi p m S).real s =
      ∑ k, (p.weights k : ℝ) * (multivariateGaussian (m k) (S k)).real (WithLp.ofLp ⁻¹' s) := by
  rw [multivariateGaussianMixturePi_def, map_measureReal_apply (measurable_ofLp_fin d) hs,
    measureReal_def, multivariateGaussianMixtureMeasure_def, _root_.sum_apply,
    ENNReal.toReal_sum fun k _ ↦ by simp [ENNReal.mul_ne_top]]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]

/-- Lower-orthant CDF evaluation of `multivariateGaussianMixturePi p m S`. -/
theorem multivariateGaussianMixturePi_real_Iic (x : Fin d → ℝ) :
    (multivariateGaussianMixturePi p m S).real (Set.Iic x) = ∑ k, (p.weights k : ℝ) *
      (multivariateGaussian (m k) (S k)).real (WithLp.ofLp ⁻¹' Set.Iic x) :=
  multivariateGaussianMixturePi_real_apply p m S measurableSet_Iic

/-- Every one-dimensional marginal of `multivariateGaussianMixturePi p m S` is the scalar
Gaussian mixture `gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal)`. -/
theorem map_eval_multivariateGaussianMixturePi
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef) (j : Fin d) :
    (multivariateGaussianMixturePi p m S).map (fun x ↦ x j) =
      gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal) := by
  have heval : Measurable ((fun f : Fin d → ℝ ↦ f j) ∘ WithLp.ofLp) :=
    (measurable_pi_apply j).comp (measurable_ofLp_fin d)
  rw [multivariateGaussianMixturePi_def,
    Measure.map_map (measurable_pi_apply j) (measurable_ofLp_fin d)]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply heval hs, multivariateGaussianMixtureMeasure_def,
    gaussianMixtureMeasure_def, _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hk0 : p.weights k = 0
  · simp [hk0]
  · rw [show (multivariateGaussian (m k) (S k))
        (((fun f : Fin d → ℝ ↦ f j) ∘ WithLp.ofLp) ⁻¹' s) =
        ((multivariateGaussian (m k) (S k)).map (fun x ↦ x j)) s from
        (Measure.map_apply heval hs).symm,
      (measurePreserving_eval_multivariateGaussian (μ := m k)
        (hS k (pos_iff_ne_zero.mpr hk0)) (i := j)).map_eq]

/-- Atomlessness of every one-dimensional marginal of `multivariateGaussianMixturePi p m S`. -/
theorem nullSingletonClass_map_eval_multivariateGaussianMixturePi (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j) :
    NullSingletonClass ((multivariateGaussianMixturePi p m S).map (fun x ↦ x j)) := by
  rw [map_eval_multivariateGaussianMixturePi p m S (fun k hk ↦ (hS k hk).1) j]
  exact nullSingletonClass_gaussianMixtureMeasure fun k hk ↦ (Real.toNNReal_pos.mpr (hS k hk).2).ne'

/-- Weighted-sum formula for the `j`-th marginal CDF of `multivariateGaussianMixturePi p m S`. -/
theorem cdf_map_eval_multivariateGaussianMixturePi
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef) (j : Fin d) (x : ℝ) :
    cdf ((multivariateGaussianMixturePi p m S).map (fun y ↦ y j)) x =
      ∑ k, (p.weights k : ℝ) * cdf (gaussianReal (m k j) (S k j j).toNNReal) x := by
  rw [map_eval_multivariateGaussianMixturePi p m S hS j, cdf_gaussianMixtureMeasure]

/-- Continuity of the `j`-th marginal CDF of `multivariateGaussianMixturePi p m S`. -/
theorem continuous_cdf_map_eval_multivariateGaussianMixturePi (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j) :
    Continuous (cdf ((multivariateGaussianMixturePi p m S).map (fun y ↦ y j))) := by
  rw [map_eval_multivariateGaussianMixturePi p m S (fun k hk ↦ (hS k hk).1) j]
  exact continuous_cdf_gaussianMixtureMeasure fun k hk ↦ (Real.toNNReal_pos.mpr (hS k hk).2).ne'

/-- Strict monotonicity of the `j`-th marginal CDF of `multivariateGaussianMixturePi p m S`. -/
theorem strictMono_cdf_map_eval_multivariateGaussianMixturePi (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j) :
    StrictMono (cdf ((multivariateGaussianMixturePi p m S).map (fun y ↦ y j))) := by
  rw [map_eval_multivariateGaussianMixturePi p m S (fun k hk ↦ (hS k hk).1) j]
  exact strictMono_cdf_gaussianMixtureMeasure (exists_pos_weight_diag p S j hS)

/-- Every one-dimensional marginal of `multivariateGaussianMixturePi p m S` has full support `ℝ`. -/
theorem support_map_eval_multivariateGaussianMixturePi (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j) :
    ((multivariateGaussianMixturePi p m S).map (fun y ↦ y j)).support = Set.univ := by
  rw [map_eval_multivariateGaussianMixturePi p m S (fun k hk ↦ (hS k hk).1) j]
  exact Measure.support_eq_univ_of_strictMono_cdf _
    (strictMono_cdf_gaussianMixtureMeasure (exists_pos_weight_diag p S j hS))

/-! ### 2. Bundled Gaussian Mixture Copula and Closed-Form CDF Evaluation -/

/-- The **multivariate Gaussian mixture copula** associated with simplex weights `p`, component
means `m`, and covariance matrices `S` whose positive-weight components are positive semidefinite
with positive diagonal variances. -/
def gaussianMixtureCopula
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j) :
    MultivariateCopula d :=
  let _ := fun j ↦ nullSingletonClass_map_eval_multivariateGaussianMixturePi p m S j
    fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩
  multivariateSklarCopula (multivariateGaussianMixturePi p m S)

/-- Definitional unfolding of `ProbabilityTheory.gaussianMixtureCopula`. -/
theorem gaussianMixtureCopula_def
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j) :
    gaussianMixtureCopula p m S hS =
      @multivariateSklarCopula d (multivariateGaussianMixturePi p m S)
        (isProbabilityMeasure_multivariateGaussianMixturePi p m S)
        (fun j ↦ nullSingletonClass_map_eval_multivariateGaussianMixturePi p m S j
          fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩) := (rfl)

/-- Every `gaussianMixtureCopula p m S hS` satisfies `IsMultivariateCopula d`. -/
theorem gaussianMixtureCopula_isMultivariateCopula
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j) :
    IsMultivariateCopula d (gaussianMixtureCopula p m S hS) :=
  (gaussianMixtureCopula p m S hS).isMultivariateCopula

private lemma cdf_gaussianMixture_mem_Ioo (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j) (z : ℝ) :
    cdf (gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal)) z ∈
      Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨k₀, hk₀, hdiag₀⟩ := exists_pos_weight_diag p S j hS
  rw [cdf_gaussianMixtureMeasure]
  refine ⟨Finset.sum_pos' (fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _) (cdf_nonneg _ _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (NNReal.coe_pos.mpr hk₀)
        (cdf_gaussianReal_pos (m k₀ j) hdiag₀ z)⟩, ?_⟩
  rw [← (by exact_mod_cast p.total_of_fintype : ∑ k : κ, (p.weights k : ℝ) = 1)]
  exact Finset.sum_lt_sum (fun k _ ↦ mul_le_of_le_one_right (NNReal.coe_nonneg _) (cdf_le_one _ _))
    ⟨k₀, Finset.mem_univ k₀, mul_lt_of_lt_one_right (NNReal.coe_pos.mpr hk₀)
      (cdf_gaussianReal_lt_one (m k₀ j) hdiag₀ z)⟩

private lemma cdfUnit_gaussianMixture_le_iff_ereal (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j) (z : ℝ) (t : unitInterval) :
    cdfUnit (gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal)) z ≤ t ↔
      (z : EReal) ≤ if t = 0 then ⊥ else if t = 1 then ⊤ else
        ((gaussianMixtureMeasure p (fun k ↦ m k j)
          (fun k ↦ (S k j j).toNNReal)).quantile t : EReal) := by
  let ν := gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal)
  by_cases ht0 : t = 0
  · subst ht0; simp only [↓reduceIte, le_bot_iff, EReal.coe_ne_bot, iff_false, not_le]
    rw [← Subtype.coe_lt_coe, coe_cdfUnit, Set.Icc.coe_zero]
    exact (cdf_gaussianMixture_mem_Ioo p m S j hS z).1
  · by_cases ht1 : t = 1
    · subst ht1; simp only [ht0, ↓reduceIte, unitInterval.le_one', le_top]
    · simp only [ht0, ht1, ↓reduceIte, EReal.coe_le_coe_iff]
      have htIoo : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨unitInterval.pos_iff_ne_zero.mpr ht0,
        lt_of_le_of_ne (unitInterval.le_one t) fun h ↦ ht1 (Subtype.ext h)⟩
      have hv : ∀ k, 0 < p.weights k → (S k j j).toNNReal ≠ 0 :=
        fun k hk ↦ (Real.toNNReal_pos.mpr (hS k hk).2).ne'
      have hcdf_q : cdf ν (ν.quantile t) = (t : ℝ) := by
        rw [cdf_gaussianMixtureMeasure]
        exact (quantile_gaussianMixtureMeasure_eq_iff hv htIoo).mp rfl
      rw [← Subtype.coe_le_coe, coe_cdfUnit]; conv_lhs => rw [← hcdf_q]
      exact (strictMono_cdf_gaussianMixtureMeasure (exists_pos_weight_diag p S j hS)).le_iff_le

/-- General closed-form `EReal`-cutoff evaluation of `gaussianMixtureCopula` at `u`. -/
theorem gaussianMixtureCopula_apply
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    (u : Fin d → unitInterval) :
    gaussianMixtureCopula p m S hS u =
      ∑ k, (p.weights k : ℝ) * (multivariateGaussian (m k) (S k)).real
        {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, (x j : EReal) ≤
          if u j = 0 then ⊥ else if u j = 1 then ⊤
          else ((gaussianMixtureMeasure p (fun r ↦ m r j)
            (fun r ↦ (S r j j).toNNReal)).quantile (u j) : EReal)} := by
  let q : Fin d → EReal := fun j ↦ if u j = 0 then ⊥ else if u j = 1 then ⊤ else
    ((gaussianMixtureMeasure p (fun r ↦ m r j)
      (fun r ↦ (S r j j).toNNReal)).quantile (u j) : EReal)
  have hs_meas : MeasurableSet {y : Fin d → ℝ | ∀ j : Fin d, (y j : EReal) ≤ q j} := by
    rw [show {y : Fin d → ℝ | ∀ j : Fin d, (y j : EReal) ≤ q j} =
      ⋂ j : Fin d, (fun y : Fin d → ℝ ↦ (y j : EReal)) ⁻¹' Set.Iic (q j) by ext y; simp]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Iic.preimage (measurable_coe_real_ereal.comp (measurable_pi_apply j))
  let _ := fun j ↦ nullSingletonClass_map_eval_multivariateGaussianMixturePi p m S j
    fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩
  rw [gaussianMixtureCopula_def, multivariateSklarCopula_apply, show {y : Fin d → ℝ |
      ∀ j, cdfUnit ((multivariateGaussianMixturePi p m S).map (fun z ↦ z j)) (y j) ≤ u j} =
      {y : Fin d → ℝ | ∀ j : Fin d, (y j : EReal) ≤ q j} from by
    ext y; simp only [Set.mem_ofPred_eq]; refine forall_congr' fun j ↦ ?_
    rw [map_eval_multivariateGaussianMixturePi p m S (fun k hk ↦ (hS k hk).1) j]
    exact cdfUnit_gaussianMixture_le_iff_ereal p m S j
      (fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩) (y j) (u j),
    multivariateGaussianMixturePi_real_apply p m S hs_meas]; rfl

/-- Exact interior closed-form CDF representation of `gaussianMixtureCopula` on `(0, 1)ᵈ`. -/
theorem gaussianMixtureCopula_apply_of_mem_Ioo
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    {u : Fin d → unitInterval} (hu : ∀ j, (u j : ℝ) ∈ Set.Ioo 0 1) :
    gaussianMixtureCopula p m S hS u =
      ∑ k, (p.weights k : ℝ) * (multivariateGaussian (m k) (S k)).real
        (WithLp.ofLp ⁻¹' Set.Iic fun j ↦
          (gaussianMixtureMeasure p (fun r ↦ m r j)
            (fun r ↦ (S r j j).toNNReal)).quantile (u j)) := by
  rw [gaussianMixtureCopula_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]; refine forall_congr' fun j ↦ ?_
  simp [show u j ≠ 0 from fun h ↦ by simpa [h] using (hu j).1,
    show u j ≠ 1 from fun h ↦ by simpa [h] using (hu j).2, EReal.coe_le_coe_iff]

/-- Sklar representation identity for `multivariateGaussianMixturePi p m S`. -/
theorem measureReal_Iic_multivariateGaussianMixturePi
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j) (x : Fin d → ℝ) :
    (multivariateGaussianMixturePi p m S).real (Set.Iic x) =
      gaussianMixtureCopula p m S hS fun j ↦
        cdfUnit (gaussianMixtureMeasure p (fun r ↦ m r j)
          (fun r ↦ (S r j j).toNNReal)) (x j) := by
  let _ := fun j ↦ nullSingletonClass_map_eval_multivariateGaussianMixturePi p m S j
    fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩
  rw [measureReal_Iic_eq_multivariateSklarCopula (multivariateGaussianMixturePi p m S) x,
    ← gaussianMixtureCopula_def p m S hS]; congr 1; ext j
  rw [map_eval_multivariateGaussianMixturePi p m S (fun k hk ↦ (hS k hk).1) j]

/-! ### 3. Quantile Data-Generating Transformation and Sklar Identification -/

private lemma strictMono_quantile_comp_cdf_gaussianMixture (j : Fin d)
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ 0 < S k j j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    StrictMono (fun z : ℝ ↦ μ.quantile (cdf
      (gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal)) z)) :=
  fun z₁ z₂ hz ↦ (Measure.strictMonoOn_quantile_of_noAtoms μ)
    (cdf_gaussianMixture_mem_Ioo p m S j hS z₁) (cdf_gaussianMixture_mem_Ioo p m S j hS z₂)
    (strictMono_cdf_gaussianMixtureMeasure (exists_pos_weight_diag p S j hS) hz)

/-- **Marginal calibration of the Gaussian-mixture quantile transformation**: pushing
`multivariateGaussianMixturePi p m S` forward along `F_j⁻¹ ∘ ψ_j` yields marginals `μ j`. -/
theorem map_eval_map_quantile_cdf_multivariateGaussianMixturePi
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (j : Fin d) :
    ((multivariateGaussianMixturePi p m S).map fun x i ↦
      (μ i).quantile (cdf (gaussianMixtureMeasure p (fun k ↦ m k i)
        (fun k ↦ (S k i i).toNNReal)) (x i))).map (fun y ↦ y j) = μ j := by
  let ψ (i : Fin d) := gaussianMixtureMeasure p (fun k ↦ m k i) (fun k ↦ (S k i i).toNNReal)
  let Y (i : Fin d) (z : ℝ) : ℝ := (μ i).quantile (cdf (ψ i) z)
  have hY_meas (i : Fin d) : Measurable (Y i) :=
    (Measure.measurable_quantile (μ i)).comp (monotone_cdf (ψ i)).measurable
  have hY_vec_meas : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ Y i (x i)) :=
    measurable_pi_iff.mpr fun i ↦ (hY_meas i).comp (measurable_pi_apply i)
  rw [show ((multivariateGaussianMixturePi p m S).map (fun x i ↦ Y i (x i))).map (fun y ↦ y j) =
      (ψ j).map (Y j) from by
    rw [Measure.map_map (measurable_pi_apply j) hY_vec_meas]
    change (multivariateGaussianMixturePi p m S).map (Y j ∘ fun x : Fin d → ℝ ↦ x j) = _
    rw [← Measure.map_map (hY_meas j) (measurable_pi_apply j),
      map_eval_multivariateGaussianMixturePi p m S (fun k hk ↦ (hS k hk).1) j]]
  have _ : IsProbabilityMeasure ((ψ j).map (Y j)) :=
    (Measure.isProbabilityMeasure_map_iff (hY_meas j).aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply (hY_meas j) measurableSet_Iic, show Y j ⁻¹' Set.Iic y =
      {z : ℝ | cdf (ψ j) z ≤ cdf (μ j) y} from by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Y]
    have hz := cdf_gaussianMixture_mem_Ioo p m S j (fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩) z
    exact Measure.quantile_le_iff (μ j) hz.1 hz.2]
  have _ : NullSingletonClass (ψ j) := nullSingletonClass_gaussianMixtureMeasure
    fun k hk ↦ (Real.toNNReal_pos.mpr ((hS k hk).2 j)).ne'
  rcases eq_or_lt_of_le (cdf_le_one (μ j) y) with h1 | hlt1
  · rw [show {z : ℝ | cdf (ψ j) z ≤ cdf (μ j) y} = Set.univ from Set.eq_univ_iff_forall.mpr
        fun z ↦ (cdf_le_one (ψ j) z).trans_eq h1.symm,
      probReal_univ, ← cdf_eq_real, h1]
  · rw [measureReal_def, (ψ j).cdf_sublevel_measure (cdf (μ j) y) hlt1,
      ENNReal.toReal_ofReal (cdf_nonneg (μ j) y), ← cdf_eq_real]

/-- Atomlessness of every coordinate marginal of the Gaussian-mixture quantile pushforward. -/
theorem nullSingletonClass_map_eval_quantile_cdf_multivariateGaussianMixturePi
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, NullSingletonClass (μ j)] (j : Fin d) :
    NullSingletonClass (((multivariateGaussianMixturePi p m S).map fun x i ↦
      (μ i).quantile (cdf (gaussianMixtureMeasure p (fun k ↦ m k i)
        (fun k ↦ (S k i i).toNNReal)) (x i))).map (fun y ↦ y j)) := by
  rw [map_eval_map_quantile_cdf_multivariateGaussianMixturePi p m S hS μ j]; infer_instance

/-- **Sklar copula invariance under the Gaussian-mixture quantile transformation**. -/
theorem multivariateSklarCopula_map_quantile_cdf_multivariateGaussianMixturePi
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, NullSingletonClass (μ j)] :
    @multivariateSklarCopula d
      ((multivariateGaussianMixturePi p m S).map fun x j ↦
        (μ j).quantile (cdf (gaussianMixtureMeasure p (fun k ↦ m k j)
          (fun k ↦ (S k j j).toNNReal)) (x j)))
      (isProbabilityMeasure_map_pi_map _ fun j ↦
        (Measure.measurable_quantile (μ j)).comp
          (monotone_cdf (gaussianMixtureMeasure p (fun k ↦ m k j)
            (fun k ↦ (S k j j).toNNReal))).measurable)
      (nullSingletonClass_map_eval_quantile_cdf_multivariateGaussianMixturePi p m S hS μ) =
      gaussianMixtureCopula p m S hS := by
  let _ := fun j ↦ nullSingletonClass_map_eval_multivariateGaussianMixturePi p m S j
    fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩
  exact (multivariateSklarCopula_map_pi_map (multivariateGaussianMixturePi p m S) fun j ↦
    strictMono_quantile_comp_cdf_gaussianMixture p m S j
      (fun k hk ↦ ⟨(hS k hk).1, (hS k hk).2 j⟩) (μ j)).trans
    (gaussianMixtureCopula_def p m S hS).symm

/-- **Data-generating joint CDF identity**: transforming `multivariateGaussianMixturePi p m S`
coordinatewise by `F_j⁻¹ ∘ ψ_j` yields joint CDF
`gaussianMixtureCopula p m S hS (F₁ y₁, …, F_d y_d)` everywhere. -/
theorem measureReal_Iic_map_quantile_cdf_multivariateGaussianMixturePi
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, NullSingletonClass (μ j)] (y : Fin d → ℝ) :
    ((multivariateGaussianMixturePi p m S).map fun x j ↦
      (μ j).quantile (cdf (gaussianMixtureMeasure p (fun k ↦ m k j)
        (fun k ↦ (S k j j).toNNReal)) (x j))).real (Set.Iic y) =
      gaussianMixtureCopula p m S hS (fun j ↦ cdfUnit (μ j) (y j)) := by
  let _ := isProbabilityMeasure_map_pi_map (multivariateGaussianMixturePi p m S) fun j ↦
    (Measure.measurable_quantile (μ j)).comp (monotone_cdf
      (gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal))).measurable
  let _ := nullSingletonClass_map_eval_quantile_cdf_multivariateGaussianMixturePi p m S hS μ
  rw [measureReal_Iic_eq_multivariateSklarCopula,
    multivariateSklarCopula_map_quantile_cdf_multivariateGaussianMixturePi p m S hS μ]
  congr 1; ext j; rw [map_eval_map_quantile_cdf_multivariateGaussianMixturePi p m S hS μ j]

/-- **Sklar identification for arbitrary Borel probability measures** from interior lower-orthant
agreements with `multivariateGaussianMixturePi p m S` at the marginal mixture quantiles. -/
theorem multivariateSklarCopula_eq_gaussianMixtureCopula_of_forall_Ioo_eq
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ j : Fin d, NullSingletonClass (π.map (fun x ↦ x j))]
    (hπ : ∀ y : Fin d → ℝ,
      (∀ j, cdf (π.map (fun x ↦ x j)) (y j) ∈ Set.Ioo 0 1) →
      π.real (Set.Iic y) =
        (multivariateGaussianMixturePi p m S).real (Set.Iic fun j ↦
          (gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal)).quantile
            (cdf (π.map (fun x ↦ x j)) (y j)))) :
    multivariateSklarCopula π = gaussianMixtureCopula p m S hS := by
  let Φ : (Fin d → ℝ) → (Fin d → unitInterval) := fun y j ↦ cdfUnit (π.map (fun x ↦ x j)) (y j)
  let IooSet : Set (Fin d → unitInterval) := {u | ∀ j, (u j : ℝ) ∈ Set.Ioo 0 1}
  have hd_range : Dense (Set.range Φ ∩ IooSet) := by
    rw [show Set.range Φ ∩ IooSet = Set.pi Set.univ fun j : Fin d ↦
        Set.range (cdfUnit (π.map (fun x ↦ x j))) ∩ {t | (t : ℝ) ∈ Set.Ioo 0 1} from by
      ext u; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Set.mem_univ_pi,
        IooSet, Φ]
      refine ⟨fun ⟨⟨y, hy⟩, hu⟩ j ↦ ⟨⟨y j, congrFun hy j⟩, hu j⟩, fun h ↦ ?_⟩
      choose y hy using fun j ↦ (h j).1; exact ⟨⟨y, funext hy⟩, fun j ↦ (h j).2⟩]
    refine dense_pi Set.univ fun j _ ↦ ?_
    have _ := (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply j).aemeasurable (μ := π)).mpr inferInstance
    exact dense_range_cdfUnit_inter_Ioo _
  refine MultivariateCopula.ext fun u ↦ congrFun (Continuous.ext_on hd_range
    (multivariateSklarCopula π).continuous (gaussianMixtureCopula p m S hS).continuous ?_) u
  rintro v ⟨⟨y, rfl⟩, hyIoo⟩
  dsimp only [IooSet, Set.mem_ofPred_eq, Φ] at hyIoo
  have hyIoo' (j) : cdf (π.map (fun x ↦ x j)) (y j) ∈ Set.Ioo 0 1 := (coe_cdfUnit _ _) ▸ hyIoo j
  rw [← measureReal_Iic_eq_multivariateSklarCopula π y, hπ y hyIoo',
    gaussianMixtureCopula_apply_of_mem_Ioo p m S hS hyIoo, multivariateGaussianMixturePi_real_Iic]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2; ext x; simp [coe_cdfUnit]

/-- **Global Sklar representation corollary**: under the interior CDF hypothesis above, `π.real`
at `Set.Iic y` agrees with `gaussianMixtureCopula p m S hS` at the marginal CDFs everywhere. -/
theorem measureReal_Iic_eq_gaussianMixtureCopula_of_forall_Ioo_eq
    (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j)
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ j : Fin d, NullSingletonClass (π.map (fun x ↦ x j))]
    (hπ : ∀ y : Fin d → ℝ,
      (∀ j, cdf (π.map (fun x ↦ x j)) (y j) ∈ Set.Ioo 0 1) →
      π.real (Set.Iic y) =
        (multivariateGaussianMixturePi p m S).real (Set.Iic fun j ↦
          (gaussianMixtureMeasure p (fun k ↦ m k j) (fun k ↦ (S k j j).toNNReal)).quantile
            (cdf (π.map (fun x ↦ x j)) (y j))))
    (y : Fin d → ℝ) :
    π.real (Set.Iic y) =
      gaussianMixtureCopula p m S hS (fun j ↦ cdfUnit (π.map (fun x ↦ x j)) (y j)) := by
  rw [measureReal_Iic_eq_multivariateSklarCopula π y,
    multivariateSklarCopula_eq_gaussianMixtureCopula_of_forall_Ioo_eq p m S hS π hπ]

end

/-! ### 4. Bivariate Positive-Correlation Bounds and Non-Vacuity Witnesses -/

private def symmTwoCov (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then a else b

private lemma symmTwoCov_posDef {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (symmTwoCov a b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [symmTwoCov]) fun x hx ↦ ?_
  have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  rw [show star x ⬝ᵥ (symmTwoCov a b *ᵥ x) = (a - b) * (x 0 ^ 2 + x 1 ^ 2) + b * (x 0 + x 1) ^ 2
    by simp [symmTwoCov, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  have hab : 0 < a - b := sub_pos.mpr hba; nlinarith [sq_nonneg (x 0 + x 1)]

private lemma symmTwoCov_inv {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (symmTwoCov a b)⁻¹ = symmTwoCov (a / (a ^ 2 - b ^ 2)) (-b / (a ^ 2 - b ^ 2)) := by
  have hden : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [symmTwoCov, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hden] <;> ring

private def reflectSndEuclidean : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else -(x 1))
  invFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else -(x 1))
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma multivariateGaussian_symmTwoCov_real_Iic_zero {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (symmTwoCov a b)).real
        (WithLp.ofLp ⁻¹' Set.Iic 0) ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
  let S := symmTwoCov a b; have hS := symmTwoCov_posDef hb hba; have ha := hb.trans hba
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  have hcont (i : Fin 2) : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  have heval (i : Fin 2) : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
    (hcont i).measurable
  have hhalf : γ.real {x | x 0 ≤ 0} = 1 / 2 := by
    rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} = (fun x ↦ x 0) ⁻¹' Set.Iic 0 from rfl,
      ← map_measureReal_apply (heval 0) measurableSet_Iic,
      show γ.map (fun x ↦ x 0) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).map (fun x ↦ x 0) from rfl,
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS.posSemidef (i := (0 : Fin 2))).map_eq,
      ← cdf_eq_real]
    have hS00 : symmTwoCov a b 0 0 = a := by simp [symmTwoCov]
    have hm0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [hS00, hm0]
    exact cdf_gaussianReal_self 0 (Real.toNNReal_pos.mpr ha).ne'
  have hnull (i : Fin 2) : γ {x | x i = 0} = 0 := by
    have hSii : S i i = a := by fin_cases i <;> simp [S, symmTwoCov]
    rw [show {x : EuclideanSpace ℝ (Fin 2) | x i = 0} = (fun x ↦ x i) ⁻¹' {0} from rfl,
      ← Measure.map_apply (heval i) (measurableSet_singleton 0),
      show γ.map (fun x ↦ x i) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).map (fun x ↦ x i) from rfl,
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS.posSemidef (i := i)).map_eq]
    let _ : NullSingletonClass (gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i)
        (S i i).toNNReal) :=
      nullSingletonClass_gaussianReal (by rw [hSii]; exact (Real.toNNReal_pos.mpr ha).ne')
    exact measure_singleton 0
  let Qmm : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0 ∧ x 1 < 0}
  let Qmp : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0 ∧ 0 < x 1}
  have hQmm_open : IsOpen Qmm :=
    (isOpen_Iio.preimage (hcont 0)).inter (isOpen_Iio.preimage (hcont 1))
  have hQmp_open : IsOpen Qmp :=
    (isOpen_Iio.preimage (hcont 0)).inter (isOpen_Ioi.preimage (hcont 1))
  have hdens : γ = volume.withDensity (multivariateGaussianPDF 0 S) :=
    multivariateGaussian_eq_withDensity hS 0
  have hQmp_pos : 0 < γ.real Qmp := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr ?_, measure_lt_top _ _⟩
    rw [hdens, ne_eq, withDensity_apply_eq_zero (measurable_multivariateGaussianPDF 0 S),
      show {x | multivariateGaussianPDF 0 S x ≠ 0} = Set.univ from Set.eq_univ_of_forall fun x ↦
        (multivariateGaussianPDF_pos hS.det_pos 0 x).ne', Set.univ_inter]
    exact (hQmp_open.measure_pos (μ := volume)
      ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -1 else 1), by simp [Qmp]⟩).ne'
  have hIic_pre : (WithLp.ofLp ⁻¹' Set.Iic 0 : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | x 0 ≤ 0 ∧ x 1 ≤ 0} := Set.ext fun x ↦
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩
  have hle_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0} :=
    (measurableSet_le (heval 0) measurable_const).inter
      (measurableSet_le (heval 1) measurable_const)
  have hupper : γ.real (WithLp.ofLp ⁻¹' Set.Iic 0) < 1 / 2 := by
    rw [hIic_pre, ← hhalf]
    have hunion : γ.real ({x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0} ∪ Qmp) ≤
        γ.real {x | x 0 ≤ 0} :=
      measureReal_mono (by rintro x (hx | hx) <;> [exact hx.1; exact hx.1.le])
        (measure_ne_top _ _)
    have hdisj1 : Disjoint {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0} Qmp :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
    rw [measureReal_union hdisj1 hQmp_open.measurableSet] at hunion
    linarith
  have hsum_half : γ.real Qmm + γ.real Qmp = 1 / 2 := by
    have hdisj2 : Disjoint Qmm Qmp := disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.2
    rw [← hhalf, ← measureReal_union hdisj2 hQmp_open.measurableSet]
    refine measureReal_congr ?_
    have hae0 : ∀ᵐ x ∂γ, x 0 ≠ 0 := by simpa [ae_iff] using hnull 0
    have hae1 : ∀ᵐ x ∂γ, x 1 ≠ 0 := by simpa [ae_iff] using hnull 1
    filter_upwards [hae0, hae1] with x hx0 hx1
    refine ⟨by rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0.le, fun h0 ↦ ?_⟩
    rcases lt_or_gt_of_ne hx1 with h1 | h1 <;>
      [exact Or.inl ⟨lt_of_le_of_ne h0 hx0, h1⟩; exact Or.inr ⟨lt_of_le_of_ne h0 hx0, h1⟩]
  have hint_pdf : Integrable (multivariateGaussianPDFReal 0 S) volume :=
    ⟨(measurable_multivariateGaussianPDFReal 0 S).aestronglyMeasurable, by
      simp_rw [hasFiniteIntegral_iff_eNorm,
        Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg 0 S _),
        ← multivariateGaussianPDF_def]
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens, measure_univ]
      exact ENNReal.one_lt_top⟩
  have hreal_set (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : MeasurableSet A) :
      γ.real A = ∫ x in A, multivariateGaussianPDFReal 0 S x ∂volume := by
    rw [measureReal_def, hdens, withDensity_apply _ hA,
      ← integral_toReal (measurable_multivariateGaussianPDF 0 S).aemeasurable.restrict
        (ae_of_all _ fun x ↦ multivariateGaussianPDF_lt_top 0 S x)]
    congr 1; ext x; exact toReal_multivariateGaussianPDF 0 S x
  have hQmp_int : γ.real Qmp =
      ∫ x in Qmm, multivariateGaussianPDFReal 0 S (reflectSndEuclidean x) ∂volume := by
    rw [hreal_set Qmp hQmp_open.measurableSet, show Qmm = reflectSndEuclidean ⁻¹' Qmp from by
      ext x
      have hr0 : (reflectSndEuclidean x) 0 = x 0 := rfl
      have hr1 : (reflectSndEuclidean x) 1 = -(x 1) := rfl
      simp only [Qmm, Qmp, Set.mem_preimage, Set.mem_ofPred_eq, hr0, hr1, neg_pos]]
    exact (reflectSndEuclidean.measurePreserving.setIntegral_preimage_emb
      reflectSndEuclidean.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ multivariateGaussianPDFReal 0 S y) Qmp).symm
  have hpt : ∀ x ∈ Qmm, multivariateGaussianPDFReal 0 S (reflectSndEuclidean x) <
      multivariateGaussianPDFReal 0 S x := by
    intro x hx; simp only [multivariateGaussianPDFReal_def, sub_zero]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _))
    have hform (z : EuclideanSpace ℝ (Fin 2)) : ⟪z, S⁻¹.toEuclideanLin z⟫ =
        (a / (a ^ 2 - b ^ 2)) * (z 0 ^ 2 + z 1 ^ 2) -
          2 * (b / (a ^ 2 - b ^ 2)) * (z 0 * z 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      dsimp only [S]
      rw [symmTwoCov_inv hb hba]
      simp only [star_trivial, dotProduct, Matrix.mulVec, symmTwoCov, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff_of_pos_right zero_lt_two, hform x,
      hform (reflectSndEuclidean x)]
    have hr0 : (reflectSndEuclidean x) 0 = x 0 := rfl
    have hr1 : (reflectSndEuclidean x) 1 = -(x 1) := rfl
    rw [hr0, hr1]
    have hden : 0 < a ^ 2 - b ^ 2 := by nlinarith
    have hx01 : 0 < x 0 * x 1 := mul_pos_of_neg_of_neg hx.1 hx.2
    have hcoef : 0 < 4 * (b / (a ^ 2 - b ^ 2)) * (x 0 * x 1) := by positivity
    linarith
  have hint_refl :
      IntegrableOn (fun x ↦ multivariateGaussianPDFReal 0 S (reflectSndEuclidean x)) Qmm volume :=
    ((reflectSndEuclidean.measurePreserving.integrable_comp_emb
      reflectSndEuclidean.toMeasurableEquiv.measurableEmbedding).mpr hint_pdf).integrableOn
  have hstrict_diff : 0 < ∫ x in Qmm, (multivariateGaussianPDFReal 0 S x -
      multivariateGaussianPDFReal 0 S (reflectSndEuclidean x)) ∂volume := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hQmm_open.measurableSet fun x hx ↦ sub_nonneg.mpr (hpt x hx).le)
      (hint_pdf.integrableOn.sub hint_refl),
      show Function.support (fun x ↦ multivariateGaussianPDFReal 0 S x -
        multivariateGaussianPDFReal 0 S (reflectSndEuclidean x)) ∩ Qmm = Qmm from by
      ext x; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero]
      exact ⟨And.right, fun hx ↦ ⟨(hpt x hx).ne', hx⟩⟩]
    exact hQmm_open.measure_pos (μ := volume) ⟨WithLp.toLp 2 (fun _ ↦ -1), by simp [Qmm]⟩
  rw [integral_sub hint_pdf.integrableOn hint_refl, ← hreal_set Qmm hQmm_open.measurableSet,
    ← hQmp_int] at hstrict_diff
  have hlow : γ.real Qmm ≤ γ.real (WithLp.ofLp ⁻¹' Set.Iic 0) :=
    measureReal_mono (fun x hx ↦ by rw [hIic_pre]; exact ⟨hx.1.le, hx.2.le⟩) (measure_ne_top _ _)
  exact ⟨by linarith, hupper⟩

/-- **Bivariate positive-correlation copula bounds**: for any finite centered bivariate Gaussian
mixture whose positive-weight covariances are symmetric `[[a_k, b_k], [b_k, a_k]]` with
`0 < b_k < a_k`, evaluating `gaussianMixtureCopula` at `(1/2, 1/2)` lies strictly in `(1/4, 1/2)`,
and hence differs from `MultivariateCopula.indep 2` and `MultivariateCopula.frechetUpper 2`. -/
theorem gaussianMixtureCopula_symm_two_half_mem_Ioo {κ : Type*} [Fintype κ]
    (p : StdSimplex ℝ≥0 κ) (a b : κ → ℝ) (hab : ∀ k, 0 < p.weights k → 0 < b k ∧ b k < a k)
    (hS : ∀ k, 0 < p.weights k →
      (Matrix.of fun i j : Fin 2 ↦ if i = j then a k else b k).PosSemidef ∧
        ∀ j : Fin 2, 0 < (Matrix.of fun i j : Fin 2 ↦ if i = j then a k else b k) j j) :
    let m : κ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let S : κ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.of fun i j : Fin 2 ↦ if i = j then a k else b k
    let half : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    gaussianMixtureCopula p m S hS half ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) ∧
      gaussianMixtureCopula p m S hS ≠ MultivariateCopula.indep 2 ∧
      gaussianMixtureCopula p m S hS ≠ MultivariateCopula.frechetUpper 2 := by
  intro m S half
  have hhalf_Ioo (j : Fin 2) : (half j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [half]; norm_num
  have htot : ∑ k : κ, (p.weights k : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hq0 (j : Fin 2) : (gaussianMixtureMeasure p (fun r ↦ m r j)
      (fun k ↦ (S k j j).toNNReal)).quantile (half j) = 0 := by
    have hv : ∀ k, 0 < p.weights k → (S k j j).toNNReal ≠ 0 :=
      fun k hk ↦ (Real.toNNReal_pos.mpr ((hS k hk).2 j)).ne'
    refine (quantile_gaussianMixtureMeasure_eq_iff hv (hhalf_Ioo j)).mpr ?_
    rw [show ∑ k : κ, (p.weights k : ℝ) * cdf (gaussianReal (m k j) (S k j j).toNNReal) 0 =
        ∑ k : κ, (p.weights k : ℝ) * (1 / 2 : ℝ) from Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk0 : p.weights k = 0 <;> [simp [hk0];
        simp [m, cdf_gaussianReal_self 0 (hv k (pos_iff_ne_zero.mpr hk0))]],
      ← Finset.sum_mul, htot, one_mul]
  have hval : gaussianMixtureCopula p m S hS half = ∑ k, (p.weights k : ℝ) *
      (multivariateGaussian 0 (S k)).real (WithLp.ofLp ⁻¹' Set.Iic 0) := by
    rw [gaussianMixtureCopula_apply_of_mem_Ioo p m S hS hhalf_Ioo]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(funext hq0 : (fun j : Fin 2 ↦ (gaussianMixtureMeasure p (fun r ↦ m r j)
      (fun r ↦ (S r j j).toNNReal)).quantile (half j)) = 0)]
  have hcomp (k : κ) (hk : 0 < p.weights k) :=
    multivariateGaussian_symmTwoCov_real_Iic_zero (hab k hk).1 (hab k hk).2
  obtain ⟨k₀, hk₀⟩ := p.support_weights_nonempty
  have hwk₀ : 0 < p.weights k₀ := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk₀)
  refine ⟨⟨?_, ?_⟩, fun hind ↦ ?_, fun hup ↦ ?_⟩
  · rw [hval]
    have hq_lhs : (1 / 4 : ℝ) = ∑ k : κ, (p.weights k : ℝ) * (1 / 4 : ℝ) := by
      rw [← Finset.sum_mul, htot, one_mul]
    rw [hq_lhs]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀,
      mul_lt_mul_of_pos_left (hcomp k₀ hwk₀).1 (NNReal.coe_pos.mpr hwk₀)⟩
    by_cases hk0 : p.weights k = 0
    · simp [hk0]
    · exact mul_le_mul_of_nonneg_left (hcomp k (pos_iff_ne_zero.mpr hk0)).1.le
        (NNReal.coe_nonneg _)
  · rw [hval]
    have hq_rhs : (1 / 2 : ℝ) = ∑ k : κ, (p.weights k : ℝ) * (1 / 2 : ℝ) := by
      rw [← Finset.sum_mul, htot, one_mul]
    rw [hq_rhs]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀,
      mul_lt_mul_of_pos_left (hcomp k₀ hwk₀).2 (NNReal.coe_pos.mpr hwk₀)⟩
    by_cases hk0 : p.weights k = 0
    · simp [hk0]
    · exact mul_le_mul_of_nonneg_left (hcomp k (pos_iff_ne_zero.mpr hk0)).2.le
        (NNReal.coe_nonneg _)
  · have hEq := congrArg (fun C : MultivariateCopula 2 ↦ C half) hind
    have h14 : gaussianMixtureCopula p m S hS half = 1 / 4 := by
      rw [hEq, MultivariateCopula.indep_apply, Fin.prod_univ_two]
      norm_num [half]
    linarith [show (1 / 4 : ℝ) < gaussianMixtureCopula p m S hS half from by
      rw [hval]
      have hq_lhs : (1 / 4 : ℝ) = ∑ k : κ, (p.weights k : ℝ) * (1 / 4 : ℝ) := by
        rw [← Finset.sum_mul, htot, one_mul]
      rw [hq_lhs]
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀,
        mul_lt_mul_of_pos_left (hcomp k₀ hwk₀).1 (NNReal.coe_pos.mpr hwk₀)⟩
      by_cases hk0 : p.weights k = 0
      · simp [hk0]
      · exact mul_le_mul_of_nonneg_left (hcomp k (pos_iff_ne_zero.mpr hk0)).1.le
          (NNReal.coe_nonneg _)]
  · have hEq := congrArg (fun C : MultivariateCopula 2 ↦ C half) hup
    have h12 : gaussianMixtureCopula p m S hS half = 1 / 2 := by
      rw [hEq, MultivariateCopula.frechetUpper_apply, Finset.inf'_const Finset.univ_nonempty]
    linarith [show gaussianMixtureCopula p m S hS half < 1 / 2 from by
      rw [hval]
      have hq_rhs : (1 / 2 : ℝ) = ∑ k : κ, (p.weights k : ℝ) * (1 / 2 : ℝ) := by
        rw [← Finset.sum_mul, htot, one_mul]
      rw [hq_rhs]
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀,
        mul_lt_mul_of_pos_left (hcomp k₀ hwk₀).2 (NNReal.coe_pos.mpr hwk₀)⟩
      by_cases hk0 : p.weights k = 0
      · simp [hk0]
      · exact mul_le_mul_of_nonneg_left (hcomp k (pos_iff_ne_zero.mpr hk0)).2.le
          (NNReal.coe_nonneg _)]

/-- **Two-component non-vacuity witness (`d = 2`)**: there exists a two-component bivariate
Gaussian mixture with strictly positive weights and distinct positive-definite correlated
covariances `S 0 ≠ S 1` whose copula differs from `indep 2` and `frechetUpper 2`. -/
theorem exists_gaussianMixtureCopula_two_ne_indep_ne_frechetUpper :
    ∃ (p : StdSimplex ℝ≥0 (Fin 2)) (m : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (hS : ∀ k, 0 < p.weights k → (S k).PosSemidef ∧ ∀ j, 0 < S k j j),
      (∀ k, 0 < p.weights k) ∧ S 0 ≠ S 1 ∧
        gaussianMixtureCopula p m S hS ≠ MultivariateCopula.indep 2 ∧
        gaussianMixtureCopula p m S hS ≠ MultivariateCopula.frechetUpper 2 := by
  let p := StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ≥0)) (t := (1 / 2 : ℝ≥0))
    (by positivity) (by positivity) (by norm_num)
  let a : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
  let b : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 2 else 1
  have hab : ∀ k, 0 < p.weights k → 0 < b k ∧ b k < a k := fun k _ ↦ by
    fin_cases k <;> norm_num [a, b]
  have hS : ∀ k, 0 < p.weights k →
      (Matrix.of fun i j : Fin 2 ↦ if i = j then a k else b k).PosSemidef ∧
        ∀ j : Fin 2, 0 < (Matrix.of fun i j : Fin 2 ↦ if i = j then a k else b k) j j :=
    fun k hk ↦ ⟨(symmTwoCov_posDef (hab k hk).1 (hab k hk).2).posSemidef,
      fun j ↦ by simp [(hab k hk).1.trans (hab k hk).2]⟩
  have hmain := gaussianMixtureCopula_symm_two_half_mem_Ioo p a b hab hS
  refine ⟨p, 0, fun k ↦ Matrix.of fun i j : Fin 2 ↦ if i = j then a k else b k, hS,
    fun k ↦ by fin_cases k <;> simp [p, StdSimplex.duple], fun hEq ↦ ?_, hmain.2.1, hmain.2.2⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq; norm_num [a, b] at h00

end ProbabilityTheory
