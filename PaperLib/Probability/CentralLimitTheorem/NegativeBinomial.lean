module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Central Limit Theorem for Negative Binomial Distributions

This module establishes the asymptotic normality of the negative binomial family
`TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p` for fixed success probability
`p ∈ (0, 1)` as the shape parameter `n : ℕ` tends to `∞`, together with uniform Kolmogorov
convergence of its standardized cumulative distribution function to the standard Gaussian CDF:

1. **Distributional central limit theorem (`tendstoInDistribution_negativeBinomialMeasure`)**:
   realizing `negativeBinomialMeasure (n : ℝ) p` as the convolution of `n` independent geometric
   (`negativeBinomialMeasure 1 p`) laws on the canonical infinite product space `ℕ → ℕ`, the
   standardized random variable `k ↦ (k - n (1 - p) / p) / √(n (1 - p) / p²)` converges in
   distribution to `ProbabilityTheory.gaussianReal 0 1` as `n → ∞`.
2. **Uniform Kolmogorov CDF convergence (`tendsto_sSup_abs_cdf_negativeBinomialMeasure`)**:
   by Pólya's uniform convergence theorem for atomless limits, the supremum over `x : ℝ` of the
   absolute difference between the standardized negative binomial CDF and the standard Gaussian
   CDF `(gaussianReal 0 1).real (Set.Iic x)` tends to `0` as `n → ∞`.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_negativeBinomialMeasure`: convergence in distribution of
  standardized `negativeBinomialMeasure (n : ℝ) p` laws to `gaussianReal 0 1` for `0 < p < 1`.
* `ProbabilityTheory.tendsto_sSup_abs_cdf_negativeBinomialMeasure`: uniform convergence over
  `x : ℝ` of standardized negative binomial CDFs to the standard Gaussian CDF for `0 < p < 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma infinitePi_negativeBinomialMeasure_map_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.negativeBinomialMeasure 1 p)).map
        (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range n, ω j) =
      TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p := by
  let ν := TauCeti.Probability.negativeBinomialMeasure 1 p
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hp0 hp1
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → ℕ) ↦ ω j) P₀ :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    rw [Measure.map_const, measure_univ, one_smul,
      TauCeti.Probability.negativeBinomialMeasure_zero hp0 hp1]
  | succ n ih =>
    have hsum : (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range (n + 1), ω j) =
        (fun ω ↦ ∑ j ∈ Finset.range n, ω j) + (fun ω ↦ ω n) := by
      ext ω; exact Finset.sum_range_succ _ n
    have hind_n : IndepFun (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range n, ω j) (fun ω ↦ ω n) P₀ := by
      have h := hind.indepFun_sum_range_succ (fun j ↦ measurable_pi_apply j) n
      rwa [show (∑ j ∈ Finset.range n, fun ω : ℕ → ℕ ↦ ω j) =
        (fun ω ↦ ∑ j ∈ Finset.range n, ω j) by ext ω; simp] at h
    rw [hsum, hind_n.map_add_eq_map_conv_map
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) (measurable_pi_apply n),
      ih, Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n,
      TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
        (Nat.cast_nonneg n) zero_le_one,
      Nat.cast_add, Nat.cast_one]

/-- **Central limit theorem for negative binomial distributions**: for any success probability
`p ∈ (0, 1)`, the standardized negative binomial laws `negativeBinomialMeasure (n : ℝ) p`
converge in distribution as `n → ∞` to the standard normal distribution `gaussianReal 0 1`. -/
theorem tendstoInDistribution_negativeBinomialMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    @MeasureTheory.TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ ℕ) _ _ _ _ _
      (fun (n : ℕ) (k : ℕ) ↦
        ((k : ℝ) - (n : ℝ) * (1 - p) / p) / Real.sqrt ((n : ℝ) * (1 - p) / p ^ 2))
      Filter.atTop (id : ℝ → ℝ)
      (fun n ↦ TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p)
      (fun n ↦ TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (Nat.cast_nonneg n) hp0 hp1.le)
      (ProbabilityTheory.gaussianReal 0 1) _ := by
  have hprob : ∀ n : ℕ,
      IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p) :=
    fun n ↦ TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (Nat.cast_nonneg n) hp0 hp1.le
  let ν := TauCeti.Probability.negativeBinomialMeasure 1 p
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hp0 hp1.le
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
  have hX_meas (j : ℕ) : Measurable (X j) := measurable_from_top.comp (measurable_pi_apply j)
  have hind : iIndepFun X P₀ :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ measurable_from_top
  have hX_map (j : ℕ) : P₀.map (X j) = ν.map (Nat.cast : ℕ → ℝ) := by
    have hcomp : X j = (Nat.cast : ℕ → ℝ) ∘ fun ω : ℕ → ℕ ↦ ω j := rfl
    rw [hcomp, ← Measure.map_map measurable_from_top (measurable_pi_apply j),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) j]
  have hX0_law : HasLaw (X 0) (ν.map (Nat.cast : ℕ → ℝ)) P₀ :=
    ⟨(hX_meas 0).aemeasurable, hX_map 0⟩
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P₀ P₀ :=
    ⟨(hX_meas j).aemeasurable, hX0_law.aemeasurable, (hX_map j).trans (hX_map 0).symm⟩
  have hX0_Lp : MemLp (X 0) 2 P₀ := by
    have hLp_map := TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure
      (r := 1) (p := p) 2
    rw [← hX0_law.map_eq] at hLp_map
    exact (memLp_map_measure_iff hLp_map.aestronglyMeasurable hX0_law.aemeasurable).mp hLp_map
  have hmean : P₀[X 0] = (1 - p) / p := by
    simpa [ν] using TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure
      hX0_law zero_le_one hp0 hp1.le
  have hvar : Var[X 0; P₀] = (1 - p) / p ^ 2 := by
    simpa [ν] using TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure
      hX0_law zero_le_one hp0 hp1.le
  set v : ℝ := (1 - p) / p ^ 2
  have hv_pos : 0 < v := div_pos (sub_pos.mpr hp1) (sq_pos_of_pos hp0)
  have hvar_nn : Var[X 0; P₀].toNNReal = ⟨v, hv_pos.le⟩ := by
    ext; simp [hvar, Real.coe_toNNReal _ hv_pos.le]; rfl
  let Z : ℝ → ℝ := fun x ↦ √v * x
  have hZ_law : HasLaw Z (gaussianReal 0 Var[X 0; P₀].toNNReal) (gaussianReal 0 1) := by
    have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√v)
    have hv_eq : NNReal.mk ((√v) ^ 2) (sq_nonneg _) * 1 = Var[X 0; P₀].toNNReal := by
      ext; simp [hvar_nn, Real.sq_sqrt hv_pos.le]; rfl
    rwa [mul_zero, hv_eq] at h
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ_law hX0_Lp hind hident
  have hscaled := hclt.continuous_comp (g := fun y : ℝ ↦ (√v)⁻¹ * y)
    (continuous_const.mul continuous_id)
  have hlim : ((fun y : ℝ ↦ (√v)⁻¹ * y) ∘ Z) = (id : ℝ → ℝ) := by
    ext x; simp [Z, inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr hv_pos)]
  let f : ℕ → ℕ → ℝ := fun n k ↦
    ((k : ℝ) - (n : ℝ) * (1 - p) / p) / √((n : ℝ) * (1 - p) / p ^ 2)
  have hsrc (n : ℕ) :
      ((fun y : ℝ ↦ (√v)⁻¹ * y) ∘
          fun ω ↦ (√n)⁻¹ * (∑ j ∈ Finset.range n, X j ω - (n : ℝ) * P₀[X 0])) =
        f n ∘ fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range n, ω j := by
    ext ω
    simp only [Function.comp_apply, X, Nat.cast_sum, hmean, f]
    rw [← mul_div_assoc', ← mul_div_assoc', Real.sqrt_mul (Nat.cast_nonneg n) v]
    ring
  have hlim_pm :
      (⟨(gaussianReal 0 1).map ((fun y : ℝ ↦ (√v)⁻¹ * y) ∘ Z), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simp [hlim])
  refine ⟨fun _ ↦ measurable_from_top.aemeasurable, aemeasurable_id, ?_⟩
  rw [← hlim_pm]
  refine hscaled.tendsto.congr'
    (Eventually.of_forall fun n ↦ ProbabilityMeasure.toMeasure_injective ?_)
  simp only [ProbabilityMeasure.coe_mk]
  rw [← infinitePi_negativeBinomialMeasure_map_sum hp0 hp1.le n,
    Measure.map_map measurable_from_top (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j),
    ← hsrc n]

/-- **Uniform Kolmogorov CDF convergence for negative binomial distributions**: for any success
probability `p ∈ (0, 1)`, the standardized negative binomial cumulative distribution functions
converge uniformly on `ℝ` to the standard normal cumulative distribution function
`(gaussianReal 0 1).real (Set.Iic x)` as `n → ∞`. -/
theorem tendsto_sSup_abs_cdf_negativeBinomialMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
        |(TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real
            {k : ℕ | ((k : ℝ) - (n : ℝ) * (1 - p) / p) /
              Real.sqrt ((n : ℝ) * (1 - p) / p ^ 2) ≤ x} -
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)|))
      Filter.atTop (nhds 0) := by
  have hprob : ∀ n : ℕ,
      IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p) :=
    fun n ↦ TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (Nat.cast_nonneg n) hp0 hp1.le
  have hnull : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  exact (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (fun _ ↦ measurable_from_top.aemeasurable) aemeasurable_id).mp
      (tendstoInDistribution_negativeBinomialMeasure hp0 hp1)

end ProbabilityTheory
