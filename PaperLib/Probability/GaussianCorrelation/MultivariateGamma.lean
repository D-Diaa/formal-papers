module

public import PaperLib.Probability.GaussianCorrelation.MultivariateGammaLaplace
public import PaperLib.Probability.Gaussian.Product.MultivariateGamma
public import PaperLib.Probability.Gaussian.Product.OrthantDependence
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Wishart.Transforms
import PaperLib.Probability.GaussianCorrelation.Laplace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Royen's Multivariate Gamma Correlation Inequality

This module proves Royen's correlation inequality for multivariate gamma distributions and its
unconditional continuous-parameter Wishart specialization under standard Lean axioms, building on
the block-partition interpolation and Laplace transform machinery in
`PaperLib.Probability.GaussianCorrelation.MultivariateGammaLaplace`:

1. **Royen's multivariate gamma correlation inequality
   (`ProbabilityTheory.HasMultivariateGammaLaw.isStrongPosLowerOrthantDepPos_of_interp`)**: if
   `A.PosDef` and the block-interpolated laws along every bipartition `(I, Iᶜ)` exist for
   `t ∈ [0, 1]`, then `IsStrongPosLowerOrthantDepPos X P`.
2. **Unconditional Wishart specialization
   (`ProbabilityTheory.isStrongPosLowerOrthantDepPos_half_diag_nonsingularWishartMeasure`)**: for
   `d : ℕ`, `A.PosDef`, and `(d : ℝ) - 1 < n`, the halved diagonal entries `(W j j / 2)` under
   `TauCeti.Probability.nonsingularWishartMeasure n A` satisfy `IsStrongPosLowerOrthantDepPos`.

## Main declarations

- `ProbabilityTheory.HasMultivariateGammaLaw.isStrongPosLowerOrthantDepPos_of_interp`
- `ProbabilityTheory.isStrongPosLowerOrthantDepPos_half_diag_nonsingularWishartMeasure`
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Exponential-Weighted CDF, Piece Measures, and Riemann Sums -/

section CdfAndRiemann

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding]
    have hfun : ∀ p : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)),
        (∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove E 0).symm p) i)) =
          f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j) := fun ⟨_, _⟩ ↦ Fin.prod_univ_succ _
    simp_rw [hfun]
    have htail : Measurable (fun g : (j : Fin n) → E (Fin.succAbove 0 j) ↦
        ∏ j, f (Fin.succAbove 0 j) (g j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable,
      ih (fun j ↦ hf (Fin.succAbove 0 j)), Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]; rfl

private lemma lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft E e).measurableEmbedding]
  have hfun : ∀ x : (k : Fin (Fintype.card ι)) → E (e k),
      (∏ i : ι, f i ((MeasurableEquiv.piCongrLeft E e x) i)) =
        ∏ k : Fin (Fintype.card ι), f (e k) (x k) := fun x ↦ by
    rw [← e.prod_comp]; exact Finset.prod_congr rfl fun k _ ↦ by simp [MeasurableEquiv.piCongrLeft]
  simp_rw [hfun]
  rw [lintegral_fin_nat_prod_eq_prod (fun k ↦ hf (e k))]
  exact e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂(μ i))

private def expOneMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y))

private lemma lintegral_exp_neg_Ioi_volume {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫⁻ r in Set.Ioi u, ENNReal.ofReal (Real.exp (-a * r)) =
      ENNReal.ofReal (Real.exp (-a * u) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) u)
      (.of_forall fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) u]
  congr 1; field_simp

private lemma lintegral_exp_neg_mul_expOneMeasure {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-a * y)) ∂expOneMeasure = ENNReal.ofReal ((a + 1)⁻¹) := by
  rw [expOneMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, show ∀ y : ℝ, ENNReal.ofReal (Real.exp (-y)) *
      ENNReal.ofReal (Real.exp (-a * y)) = ENNReal.ofReal (Real.exp (-(a + 1) * y)) from fun y ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring]
  rw [lintegral_exp_neg_Ioi_volume (by linarith) 0]; simp

private instance isProbabilityMeasure_expOneMeasure : IsProbabilityMeasure expOneMeasure where
  measure_univ := by simpa using lintegral_exp_neg_mul_expOneMeasure (a := 0) le_rfl

private lemma ae_nonneg_expOneMeasure : ∀ᵐ y ∂expOneMeasure, (0 : ℝ) ≤ y := by
  rw [expOneMeasure, ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy _; exact hy.le

private lemma expOneMeasure_Icc_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < expOneMeasure (Set.Icc a b) := by
  rw [expOneMeasure, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  have hsub : Set.Ioc a b ⊆ Set.Icc a b ∩ Set.Ioi (0 : ℝ) := fun x hx ↦
    ⟨⟨hx.1.le, hx.2⟩, lt_of_le_of_lt ha hx.1⟩
  have hmin : ENNReal.ofReal (Real.exp (-b)) * volume (Set.Ioc a b) ≤
      ∫⁻ y in Set.Icc a b ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) := by
    calc
      ENNReal.ofReal (Real.exp (-b)) * volume (Set.Ioc a b)
          = ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (Real.exp (-b)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Set.Ioc a b, ENNReal.ofReal (Real.exp (-y)) :=
          setLIntegral_mono' measurableSet_Ioc fun y hy ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hy.2]))
      _ ≤ _ := lintegral_mono_set hsub
  refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ?_) hmin
  rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

private def lowerOrthant {ι : Type*} (r : ι → ℝ) : Set (ι → ℝ) := {u | ∀ i, u i ≤ r i}

private lemma isClosed_lowerOrthant {ι : Type*} (r : ι → ℝ) : IsClosed (lowerOrthant r) := by
  rw [show lowerOrthant r = ⋂ i, {u : ι → ℝ | u i ≤ r i} by ext u; simp [lowerOrthant]]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const

private def cdfFun {ι : Type*} (μ : Measure (ι → ℝ)) (r : ι → ℝ) : ℝ≥0∞ :=
  μ (lowerOrthant r)

private lemma measurable_cdfFun {ι : Type*} [Countable ι] (μ : Measure (ι → ℝ)) [SFinite μ] :
    Measurable (cdfFun μ) := by
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {p | ∀ i, p.2 i ≤ p.1 i}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i, {p : (ι → ℝ) × (ι → ℝ) | p.2 i ≤ p.1 i} by ext p; simp [S]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst)
  have hfun : cdfFun μ = fun r ↦ ∫⁻ u, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, u) ∂μ := by
    ext r
    have hslice : (fun u ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, u)) =
        (lowerOrthant r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext u; by_cases h : ∀ i, u i ≤ r i <;> simp [S, lowerOrthant, h]
    rw [hslice, lintegral_indicator (isClosed_lowerOrthant r).measurableSet, setLIntegral_one]; rfl
  rw [hfun]
  exact (measurable_const.indicator hS_meas).lintegral_prod_right'

private def expCdfMeasure {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ)) : Measure (ι → ℝ) :=
  (Measure.pi fun _ : ι ↦ expOneMeasure).withDensity (cdfFun μ)

private instance isFiniteMeasure_expCdfMeasure {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] : IsFiniteMeasure (expCdfMeasure μ) := by
  refine ⟨?_⟩
  rw [expCdfMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_of_le_of_lt ((lintegral_mono fun r ↦ by
    simpa [cdfFun] using prob_le_one (μ := μ) (s := lowerOrthant r)).trans (by simp))
    ENNReal.one_lt_top

private lemma ae_nonneg_pi_expOneMeasure (ι : Type*) [Fintype ι] :
    ∀ᵐ r ∂(Measure.pi fun _ : ι ↦ expOneMeasure), ∀ i, (0 : ℝ) ≤ r i :=
  ae_all_iff.mpr fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ expOneMeasure)
    i).quasiMeasurePreserving.ae ae_nonneg_expOneMeasure

private lemma ae_nonneg_expCdfMeasure {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ)) [SFinite μ] :
    ∀ᵐ r ∂(expCdfMeasure μ), ∀ i, (0 : ℝ) ≤ r i := by
  rw [expCdfMeasure, ae_withDensity_iff (measurable_cdfFun μ)]
  filter_upwards [ae_nonneg_pi_expOneMeasure ι] with r hr _; exact hr

private lemma integrable_exp_neg_sum {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    [IsFiniteMeasure μ] (hsupp : ∀ᵐ u ∂μ, ∀ i, 0 ≤ u i) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    Integrable (fun u : ι → ℝ ↦ Real.exp (- ∑ i, lam i * u i)) μ := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [hsupp] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hlam i) (hu i)))

private lemma integral_laplace_eq_toReal_lintegral {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] (hsupp : ∀ᵐ u ∂μ, ∀ i, 0 ≤ u i)
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ENNReal.ofReal (∫ u, Real.exp (- ∑ i, lam i * u i) ∂μ) =
      ∫⁻ u, ENNReal.ofReal (Real.exp (- ∑ i, lam i * u i)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_sum μ hsupp lam hlam)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma lintegral_laplace_expCdfMeasure {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ u ∂μ, ∀ i, 0 ≤ u i)
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫⁻ r, ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i)) ∂(expCdfMeasure μ) =
      ENNReal.ofReal (∏ i, (lam i + 1)⁻¹) *
        ∫⁻ u, ENNReal.ofReal (Real.exp (- ∑ i, (lam i + 1) * u i)) ∂μ := by
  rw [expCdfMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_cdfFun μ) (by fun_prop)]
  simp only [Pi.mul_apply]
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {p | ∀ i, p.2 i ≤ p.1 i}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i, {p : (ι → ℝ) × (ι → ℝ) | p.2 i ≤ p.1 i} by ext p; simp [S]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst)
  let F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞ :=
    S.indicator fun p ↦ ENNReal.ofReal (Real.exp (- ∑ i, lam i * p.1 i))
  have hF_meas : Measurable F := (by fun_prop : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦
    ENNReal.ofReal (Real.exp (- ∑ i, lam i * p.1 i))).indicator hS_meas
  have hlhs : ∫⁻ r, cdfFun μ r * ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i))
      ∂(Measure.pi fun _ : ι ↦ expOneMeasure) =
      ∫⁻ r, ∫⁻ u, F (r, u) ∂μ ∂(Measure.pi fun _ : ι ↦ expOneMeasure) := by
    refine lintegral_congr fun r ↦ ?_
    have hslice : (fun u ↦ F (r, u)) =
        (lowerOrthant r).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i))) := by
      ext u; simp [F, S, lowerOrthant, Set.indicator_apply]
    rw [hslice, lintegral_indicator (isClosed_lowerOrthant r).measurableSet, setLIntegral_const,
      cdfFun, mul_comm]
  rw [hlhs, lintegral_lintegral_swap (f := fun r u ↦ F (r, u)) hF_meas.aemeasurable,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [hsupp] with u hu
  have hprod : (fun r : ι → ℝ ↦ F (r, u)) =
      fun r ↦ ∏ i, (Set.Ici (u i)).indicator
        (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam i * y))) (r i) := by
    ext r
    by_cases hru : ∀ i, u i ≤ r i
    · rw [show F (r, u) = ENNReal.ofReal (Real.exp (- ∑ i, lam i * r i)) from
          Set.indicator_of_mem hru _,
        Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hru i) _,
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [show F (r, u) = 0 from Set.indicator_of_notMem hru _]
      push Not at hru; rcases hru with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hprod, lintegral_fintype_prod_eq_prod fun i ↦
    (by fun_prop : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam i * y))).indicator
      measurableSet_Ici]
  have h1d : ∀ i : ι, ∫⁻ y, (Set.Ici (u i)).indicator
        (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam i * y))) y ∂expOneMeasure =
      ENNReal.ofReal (Real.exp (-(lam i + 1) * u i) / (lam i + 1)) := fun i ↦ by
    rw [lintegral_indicator measurableSet_Ici, expOneMeasure,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have hsub : Set.Ioi (u i) ⊆ Set.Ici (u i) ∩ Set.Ioi (0 : ℝ) := fun y hy ↦
      ⟨hy.le, lt_of_le_of_lt (hu i) hy⟩
    have hset : Set.Ici (u i) ∩ Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioi (u i) :=
      ae_eq_set.mpr
        ⟨measure_mono_null (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
          (by rw [Set.Ici_sdiff_Ioi]; simp),
         by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
    rw [setLIntegral_congr hset]
    simp only [Pi.mul_apply, show ∀ y : ℝ, ENNReal.ofReal (Real.exp (-y)) *
        ENNReal.ofReal (Real.exp (-lam i * y)) = ENNReal.ofReal (Real.exp (-(lam i + 1) * y)) from
      fun y ↦ by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring]
    exact lintegral_exp_neg_Ioi_volume (by linarith [hlam i]) (u i)
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg
      (fun i _ ↦ div_nonneg (Real.exp_pos _).le (by linarith [hlam i])),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [hlam i]))]
  congr 1
  simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integral_laplace_expCdfMeasure_gamma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {B : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)}
    (hν : HasMultivariateGammaLaw (fun i u ↦ u i) α B ν)
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫ r, Real.exp (- ∑ i, lam i * r i) ∂(expCdfMeasure ν) =
      (∏ i, (lam i + 1)⁻¹) * (1 + Matrix.diagonal (fun i ↦ lam i + 1) * B).det ^ (-α) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hsupp : ∀ᵐ u ∂ν, ∀ i, 0 ≤ u i := ae_all_iff.mpr hν.ae_nonneg
  have hmu_nn : ∀ i, 0 ≤ lam i + 1 := fun i ↦ by linarith [hlam i]
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (mul_nonneg (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hmu_nn i))
      (Real.rpow_nonneg (det_one_add_diag_pos hν.posSemidef hmu_nn).le _))).mp ?_
  rw [integral_laplace_eq_toReal_lintegral (expCdfMeasure ν) (ae_nonneg_expCdfMeasure ν) lam hlam,
    lintegral_laplace_expCdfMeasure ν hsupp lam hlam,
    ← integral_laplace_eq_toReal_lintegral ν hsupp (fun i ↦ lam i + 1) hmu_nn,
    HasMultivariateGammaLaw.laplace_eq hν (fun i ↦ lam i + 1) hmu_nn,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hmu_nn i))]

private abbrev PieceSpace (ι : Type*) :=
  (ι → ℝ) × (EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × (ι → ℝ)))

private def pieceBaseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    (B : Matrix ι ι ℝ) : Measure (PieceSpace ι) :=
  ν.prod ((multivariateGaussian 0 B).prod
    ((multivariateGaussian 0 B).prod (Measure.pi fun _ : ι ↦ expOneMeasure)))

private def pieceWeight {ι : Type*} [Fintype ι] (p : PieceSpace ι) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (- ∑ i, (p.1 i + p.2.1 i ^ 2 / 2 + p.2.2.1 i ^ 2 / 2)))

private lemma measurable_pieceWeight {ι : Type*} [Fintype ι] :
    Measurable (pieceWeight (ι := ι)) := by
  unfold pieceWeight; fun_prop

private def pieceMap {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (p : PieceSpace ι) (i : ι) : ℝ :=
  p.1 i + p.2.1 i ^ 2 / 2 + p.2.2.1 i ^ 2 / 2 + if i ∈ J then 0 else p.2.2.2 i

private def pieceMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    (B : Matrix ι ι ℝ) (J : Finset ι) : Measure (ι → ℝ) :=
  ((pieceBaseMeasure ν B).withDensity pieceWeight).map (pieceMap J)

private lemma measurable_pieceMap {ι : Type*} [DecidableEq ι] (J : Finset ι) :
    Measurable (pieceMap J) :=
  measurable_pi_iff.mpr fun i ↦ Measurable.add (by fun_prop) (by
    by_cases hi : i ∈ J
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private lemma ae_nonneg_pieceMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure (ι → ℝ)} (hsupp : ∀ᵐ u ∂ν, ∀ i, 0 ≤ u i)
    (B : Matrix ι ι ℝ) (J : Finset ι) :
    ∀ᵐ z ∂(pieceMeasure ν B J), ∀ i, (0 : ℝ) ≤ z i := by
  have hae_w : ∀ᵐ p ∂((pieceBaseMeasure ν B).withDensity pieceWeight),
      ∀ i, (0 : ℝ) ≤ pieceMap J p i := by
    rw [ae_withDensity_iff measurable_pieceWeight, pieceBaseMeasure]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsupp,
      (Measure.quasiMeasurePreserving_snd.comp
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae
        (ae_nonneg_pi_expOneMeasure ι)] with p hu he _ i
    dsimp only [pieceMap]
    refine add_nonneg (add_nonneg (add_nonneg (hu i) (by positivity)) (by positivity)) ?_
    split_ifs <;> [exact le_rfl; exact he i]
  refine (ae_map_iff (measurable_pieceMap J).aemeasurable ?_).mpr hae_w
  rw [show {z : ι → ℝ | ∀ i, (0 : ℝ) ≤ z i} = ⋂ i, {z : ι → ℝ | 0 ≤ z i} by ext z; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)

private lemma pieceWeight_mul_laplace_pieceMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (lam : ι → ℝ) (p : PieceSpace ι) :
    pieceWeight p * ENNReal.ofReal (Real.exp (- ∑ i, lam i * pieceMap J p i)) =
      ENNReal.ofReal (Real.exp (- ∑ i, (lam i + 1) * p.1 i)) *
        (ENNReal.ofReal (Real.exp (- ∑ i, (lam i + 1) * (p.2.1 i ^ 2 / 2))) *
          (ENNReal.ofReal (Real.exp (- ∑ i, (lam i + 1) * (p.2.2.1 i ^ 2 / 2))) *
            ∏ i, ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * p.2.2.2 i)))) := by
  unfold pieceWeight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  dsimp only [pieceMap]
  simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

private lemma measurable_exp_neg_half_sq {ι : Type*} [Fintype ι] (mu : ι → ℝ) :
    Measurable fun y : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (- ∑ i, mu i * (y i ^ 2 / 2))) := by
  fun_prop

private lemma lintegral_pieceBaseMeasure_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ℝ)) (B : Matrix ι ι ℝ)
    {g₀ : (ι → ℝ) → ℝ≥0∞} {g₁ g₂ : EuclideanSpace ℝ ι → ℝ≥0∞} {g₃ : (ι → ℝ) → ℝ≥0∞}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg₃ : Measurable g₃) :
    ∫⁻ p : PieceSpace ι, g₀ p.1 * (g₁ p.2.1 * (g₂ p.2.2.1 * g₃ p.2.2.2))
        ∂pieceBaseMeasure ν B =
      (∫⁻ u, g₀ u ∂ν) * ((∫⁻ x, g₁ x ∂multivariateGaussian 0 B) *
        ((∫⁻ x, g₂ x ∂multivariateGaussian 0 B) *
          ∫⁻ e, g₃ e ∂(Measure.pi fun _ : ι ↦ expOneMeasure))) := by
  have hg₂₃ : Measurable fun q : EuclideanSpace ℝ ι × (ι → ℝ) ↦ g₂ q.1 * g₃ q.2 :=
    (hg₂.comp measurable_fst).mul (hg₃.comp measurable_snd)
  have hg₁₂₃ : Measurable fun q : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × (ι → ℝ)) ↦
      g₁ q.1 * (g₂ q.2.1 * g₃ q.2.2) :=
    (hg₁.comp measurable_fst).mul (hg₂₃.comp measurable_snd)
  rw [pieceBaseMeasure, lintegral_prod_mul hg₀.aemeasurable hg₁₂₃.aemeasurable,
    lintegral_prod_mul hg₁.aemeasurable hg₂₃.aemeasurable,
    lintegral_prod_mul hg₂.aemeasurable hg₃.aemeasurable]

private lemma lintegral_half_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (mu : ι → ℝ) (hmu : ∀ i, 0 ≤ mu i) :
    ∫⁻ x : EuclideanSpace ℝ ι,
        ENNReal.ofReal (Real.exp (- ∑ i, mu i * (x i ^ 2 / 2))) ∂(multivariateGaussian 0 B) =
      ENNReal.ofReal ((1 + Matrix.diagonal mu * B).det ^ (-1 / 2 : ℝ)) := by
  have hint_g : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (- ∑ i, mu i * (x i ^ 2 / 2))) (multivariateGaussian 0 B) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hmu i) (by positivity))))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ (Real.exp_pos _).le),
    laplace_half_sq_multivariateGaussian hB mu hmu]

private lemma lintegral_expOne_prod_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫⁻ e, ∏ i : ι, ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * e i))
        ∂(Measure.pi fun _ : ι ↦ expOneMeasure) =
      ENNReal.ofReal (∏ i ∈ Jᶜ, (lam i + 1)⁻¹) := by
  rw [lintegral_fintype_prod_eq_prod
    (f := fun i (y : ℝ) ↦ ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * y)))
    (fun i ↦ by fun_prop)]
  simp_rw [show ∀ i : ι, ∫⁻ y, ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * y))
      ∂expOneMeasure = ENNReal.ofReal (if i ∈ J then 1 else (lam i + 1)⁻¹) from fun i ↦ by
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
        lintegral_const, measure_univ, mul_one]
    · simpa only [hi, ↓reduceIte] using lintegral_exp_neg_mul_expOneMeasure (hlam i)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
    split_ifs <;> [exact zero_le_one; exact inv_nonneg.mpr (by linarith [hlam i])])]
  congr 1
  rw [← Finset.prod_mul_prod_compl J (fun i ↦ if i ∈ J then (1 : ℝ) else (lam i + 1)⁻¹),
    Finset.prod_eq_one (fun i hi ↦ by simp only [hi, ↓reduceIte]), one_mul]
  exact Finset.prod_congr rfl fun i hi ↦ by simp only [Finset.mem_compl.mp hi, ↓reduceIte]

private lemma lintegral_laplace_pieceMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {B : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)}
    (hν : HasMultivariateGammaLaw (fun i u ↦ u i) α B ν) (J : Finset ι)
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (- ∑ i, lam i * z i)) ∂(pieceMeasure ν B J) =
      ENNReal.ofReal ((∏ i ∈ Jᶜ, (lam i + 1)⁻¹) *
        (1 + Matrix.diagonal (fun i ↦ lam i + 1) * B).det ^ (-(α + 1))) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hsupp : ∀ᵐ u ∂ν, ∀ i, 0 ≤ u i := ae_all_iff.mpr hν.ae_nonneg
  let mu : ι → ℝ := fun i ↦ lam i + 1
  have hmu_nn : ∀ i, 0 ≤ mu i := fun i ↦ by dsimp [mu]; linarith [hlam i]
  have hlap_meas : Measurable (fun z : ι → ℝ ↦ ENNReal.ofReal (Real.exp (- ∑ i, lam i * z i))) := by
    fun_prop
  rw [pieceMeasure, lintegral_map hlap_meas (measurable_pieceMap J),
    lintegral_withDensity_eq_lintegral_mul₀
      (g := fun p : PieceSpace ι ↦ ENNReal.ofReal (Real.exp (- ∑ i, lam i * pieceMap J p i)))
      measurable_pieceWeight.aemeasurable (hlap_meas.comp (measurable_pieceMap J)).aemeasurable]
  simp only [Pi.mul_apply]
  simp_rw [pieceWeight_mul_laplace_pieceMap J lam]
  have hmeas_g₀ : Measurable fun u : ι → ℝ ↦ ENNReal.ofReal (Real.exp (- ∑ i, mu i * u i)) := by
    fun_prop
  have hmeas_g₃ : Measurable fun e : ι → ℝ ↦
      ∏ i : ι, ENNReal.ofReal (Real.exp (-(if i ∈ J then 0 else lam i) * e i)) :=
    Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_pi_apply i)))
  rw [lintegral_pieceBaseMeasure_prod ν B hmeas_g₀ (measurable_exp_neg_half_sq mu)
    (measurable_exp_neg_half_sq mu) hmeas_g₃]
  have hu_val : ∫⁻ u, ENNReal.ofReal (Real.exp (- ∑ i, mu i * u i)) ∂ν =
      ENNReal.ofReal ((1 + Matrix.diagonal mu * B).det ^ (-α)) := by
    rw [← integral_laplace_eq_toReal_lintegral ν hsupp mu hmu_nn,
      HasMultivariateGammaLaw.laplace_eq hν mu hmu_nn]
  rw [hu_val, lintegral_half_sq_multivariateGaussian hν.posSemidef mu hmu_nn,
    lintegral_expOne_prod_compl J lam hlam]
  have hdet_pos := det_one_add_diag_pos hν.posSemidef hmu_nn
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hdet_pos.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hdet_pos.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hdet_pos.le _)]
  congr 1
  have hrpow : (1 + Matrix.diagonal mu * B).det ^ (-α) *
      ((1 + Matrix.diagonal mu * B).det ^ (-1 / 2 : ℝ) *
        (1 + Matrix.diagonal mu * B).det ^ (-1 / 2 : ℝ)) =
      (1 + Matrix.diagonal mu * B).det ^ (-(α + 1)) := by
    rw [← Real.rpow_add hdet_pos, ← Real.rpow_add hdet_pos]; congr 1; ring
  calc
    _ = (∏ i ∈ Jᶜ, (mu i)⁻¹) * ((1 + Matrix.diagonal mu * B).det ^ (-α) *
          ((1 + Matrix.diagonal mu * B).det ^ (-1 / 2 : ℝ) *
            (1 + Matrix.diagonal mu * B).det ^ (-1 / 2 : ℝ))) := by ring
    _ = _ := by rw [hrpow]

private lemma isFiniteMeasure_pieceMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {B : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)}
    (hν : HasMultivariateGammaLaw (fun i u ↦ u i) α B ν) (J : Finset ι) :
    IsFiniteMeasure (pieceMeasure ν B J) := by
  refine ⟨?_⟩
  have h := lintegral_laplace_pieceMeasure hν J 0 (fun _ ↦ le_rfl)
  rw [show ∫⁻ z, ENNReal.ofReal (Real.exp (- ∑ i : ι, (0 : ι → ℝ) i * z i))
      ∂(pieceMeasure ν B J) = pieceMeasure ν B J Set.univ by simp] at h
  rw [h]; exact ENNReal.ofReal_lt_top

private lemma integral_laplace_pieceMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {B : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)}
    (hν : HasMultivariateGammaLaw (fun i u ↦ u i) α B ν) (J : Finset ι)
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫ z, Real.exp (- ∑ i, lam i * z i) ∂(pieceMeasure ν B J) =
      (∏ i ∈ Jᶜ, (lam i + 1)⁻¹) *
        (1 + Matrix.diagonal (fun i ↦ lam i + 1) * B).det ^ (-(α + 1)) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : IsFiniteMeasure (pieceMeasure ν B J) := isFiniteMeasure_pieceMeasure hν J
  have hsupp := ae_nonneg_pieceMeasure (ae_all_iff.mpr hν.ae_nonneg) B J
  have hdet_pos :=
    det_one_add_diag_pos hν.posSemidef (mu := fun i ↦ lam i + 1) fun i ↦ by linarith [hlam i]
  refine (ENNReal.ofReal_eq_ofReal_iff ?_ ?_).mp ?_
  · exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  · exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [hlam i]))
      (Real.rpow_nonneg hdet_pos.le _)
  · rw [integral_laplace_eq_toReal_lintegral _ hsupp lam hlam,
      lintegral_laplace_pieceMeasure hν J lam hlam]

private lemma tendsto_riemannSum_intervalIntegral {t₂ : ℝ} (ht₂ : 0 < t₂) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc 0 t₂)) :
    Tendsto (fun n : ℕ ↦ (t₂ / ((n : ℝ) + 1)) *
        ∑ k : Fin (n + 1), F (t₂ * ((k : ℝ) / ((n : ℝ) + 1))))
      atTop (𝓝 (∫ t in (0 : ℝ)..t₂, F t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) (ε / (2 * t₂)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t₂ / δ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep_lt : t₂ / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hN_pos).mpr <| by
    have hN_lt : t₂ / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast hn.trans (Nat.le_add_right n 1))
    have := (div_lt_iff₀ hδ_pos).mp hN_lt
    linarith
  let a : ℕ → ℝ := fun k ↦ t₂ * ((k : ℝ) / ((n : ℝ) + 1))
  have ha_mem : ∀ k ≤ n + 1, a k ∈ Set.Icc 0 t₂ := fun k hk ↦
    ⟨by dsimp [a]; positivity, by
      dsimp [a]; have : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast hk)
      nlinarith⟩
  have ha_step : ∀ k : ℕ, a (k + 1) - a k = t₂ / ((n : ℝ) + 1) := fun k ↦ by
    dsimp [a]; push_cast; ring
  have hint_sub : ∀ k < n + 1, IntervalIntegrable F volume (a k) (a (k + 1)) := fun k hk ↦
    (hF.mono (by
      rw [Set.uIcc_of_le (by linarith [ha_step k, div_pos ht₂ hN_pos])]
      exact Set.Icc_subset_Icc (ha_mem k (Nat.le_of_lt hk)).1
        (ha_mem (k + 1) hk).2)).intervalIntegrable
  have hsplit : ∑ k ∈ Finset.range (n + 1), ∫ t in a k..a (k + 1), F t =
      ∫ t in (0 : ℝ)..t₂, F t := by
    rw [show (0 : ℝ) = a 0 by simp [a], show t₂ = a (n + 1) by dsimp [a]; push_cast; field_simp]
    exact intervalIntegral.sum_integral_adjacent_intervals hint_sub
  have hriem : (t₂ / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1), F (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), F (a k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ F (a k)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul,
      ha_step]
  rw [Real.dist_eq, hriem, ← hsplit, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range (n + 1),
        ((∫ _ in a k..a (k + 1), F (a k)) - ∫ t in a k..a (k + 1), F t)|
        ≤ ∑ k ∈ Finset.range (n + 1),
            |(∫ _ in a k..a (k + 1), F (a k)) - ∫ t in a k..a (k + 1), F t| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (ε / (2 * t₂)) * (t₂ / ((n : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkle : a k ≤ a (k + 1) := by linarith [ha_step k, div_pos ht₂ hN_pos]
          rw [← intervalIntegral.integral_sub intervalIntegrable_const
            (hint_sub k (Finset.mem_range.mp hk))]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * t₂))
            (a := a k) (b := a (k + 1)) (f := fun t ↦ F (a k) - F t) fun t ht ↦ by
            rw [Set.uIoc_of_le hkle] at ht
            have hk_lt : k < n + 1 := Finset.mem_range.mp hk
            have ht_mem : t ∈ Set.Icc 0 t₂ :=
              ⟨le_trans (ha_mem k (Nat.le_of_lt hk_lt)).1 ht.1.le,
               le_trans ht.2 (ha_mem (k + 1) hk_lt).2⟩
            rw [Real.norm_eq_abs]
            exact (hδ (a k) (ha_mem k (Nat.le_of_lt hk_lt)) t ht_mem
              (by
                rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]
                exact lt_of_le_of_lt (by linarith [ht.2, ha_step k]) hstep_lt)).le
          rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hkle), ha_step k] at hbd
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
    _ < ε := by linarith

end CdfAndRiemann

/-! ### Stone--Weierstrass Laplace-Limit Positivity and CDF Comparison -/

section LaplaceLimitPositivity

private def expCubeMap (ι : Type*) (u : ι → ℝ) (i : ι) : unitInterval :=
  ⟨Real.exp (- max (u i) 0),
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩⟩

private lemma continuous_expCubeMap (ι : Type*) : Continuous (expCubeMap ι) :=
  continuous_pi fun _ ↦ Continuous.subtype_mk (by fun_prop) _

private def monomialMap {ι : Type*} [Fintype ι] (k : ι → ℕ) : C(ι → unitInterval, ℝ) :=
  ⟨fun y ↦ ∏ i, (y i : ℝ) ^ k i, by fun_prop⟩

private def expMonomialSubalgebra (ι : Type*) [Fintype ι] :
    Subalgebra ℝ C(ι → unitInterval, ℝ) :=
  Algebra.adjoin ℝ (Set.range (monomialMap (ι := ι)))

private lemma submonoid_closure_monomialMap_subset (ι : Type*) [Fintype ι] :
    (Submonoid.closure (Set.range (monomialMap (ι := ι))) : Set C(ι → unitInterval, ℝ)) ⊆
      Set.range (monomialMap (ι := ι)) := fun _ hg ↦
  Submonoid.closure_induction (fun _ h ↦ h) ⟨0, by ext y; simp [monomialMap]⟩
    (fun _ _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by
      subst hk₁ hk₂; ext y
      simp only [monomialMap, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Pi.add_apply, pow_add,
        Finset.prod_mul_distrib]⟩) hg

private lemma separatesPoints_expMonomialSubalgebra (ι : Type*) [Fintype ι] :
    (expMonomialSubalgebra ι).SeparatesPoints := by
  classical
  intro y₁ y₂ hne
  obtain ⟨i, hi⟩ : ∃ i, y₁ i ≠ y₂ i := by by_contra hall; push Not at hall; exact hne (funext hall)
  let k : ι → ℕ := fun j ↦ if j = i then 1 else 0
  have hprod : ∀ y : ι → unitInterval, monomialMap k y = (y i : ℝ) := fun y ↦ by
    simp only [monomialMap, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [k, hji])
      (fun hi' ↦ absurd (Finset.mem_univ i) hi')]; simp [k]
  refine ⟨monomialMap k, ⟨monomialMap k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
  rw [hprod, hprod]; exact fun heq ↦ hi (Subtype.ext heq)

private lemma integrable_continuousMap_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (g : C(X, ℝ)) : Integrable g ν :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma integral_le_of_tendsto_monomial {ι : Type*} [Fintype ι]
    {ν₀ ν₁ : Measure (ι → unitInterval)} {σ : ℕ → Measure (ι → unitInterval)}
    [IsFiniteMeasure ν₁] [∀ n, IsFiniteMeasure (σ n)]
    (hmom : ∀ k : ι → ℕ,
      Tendsto (fun n ↦ ∫ y, monomialMap k y ∂(σ n)) atTop (𝓝 (∫ y, monomialMap k y ∂ν₁)))
    (hle : ∀ φ : C(ι → unitInterval, ℝ), (∀ y, 0 ≤ φ y) →
      ∀ n, ∫ y, φ y ∂ν₀ ≤ ∫ y, φ y ∂(σ n)) :
    ∀ φ : C(ι → unitInterval, ℝ), (∀ y, 0 ≤ φ y) → ∫ y, φ y ∂ν₀ ≤ ∫ y, φ y ∂ν₁ := by
  have hsub_tend : ∀ g ∈ expMonomialSubalgebra ι,
      Tendsto (fun n ↦ ∫ y, g y ∂(σ n)) atTop (𝓝 (∫ y, g y ∂ν₁)) := by
    intro g hg
    change g ∈ (expMonomialSubalgebra ι).toSubmodule at hg
    rw [expMonomialSubalgebra, Algebra.adjoin_eq_span] at hg
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hg
    · intro h hh; rcases submonoid_closure_monomialMap_subset ι hh with ⟨k, rfl⟩; exact hmom k
    · intro g₁ g₂ _ _ ih₁ ih₂
      have heq_n : (fun n ↦ ∫ y, (g₁ + g₂) y ∂(σ n)) =
          fun n ↦ (∫ y, g₁ y ∂(σ n)) + (∫ y, g₂ y ∂(σ n)) :=
        funext fun n ↦ integral_add (integrable_continuousMap_compact (σ n) g₁)
          (integrable_continuousMap_compact (σ n) g₂)
      rw [heq_n, show (∫ y, (g₁ + g₂) y ∂ν₁) = (∫ y, g₁ y ∂ν₁) + (∫ y, g₂ y ∂ν₁) from
        integral_add (integrable_continuousMap_compact ν₁ g₁)
          (integrable_continuousMap_compact ν₁ g₂)]
      exact ih₁.add ih₂
    · intro c g₀ _ ih
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]; exact ih.const_mul c
  intro φ hφ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := 2 * (ν₁.real Set.univ + 1)
  have hC : 0 < C := by have : 0 ≤ ν₁.real Set.univ := measureReal_nonneg; dsimp [C]; linarith
  obtain ⟨⟨g, hgA⟩, hg_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (expMonomialSubalgebra ι) (separatesPoints_expMonomialSubalgebra ι) φ φ.continuous
      (ε / C) (div_pos hε hC)
  let h : C(ι → unitInterval, ℝ) := g + ContinuousMap.const _ (ε / C)
  have hhA : h ∈ expMonomialSubalgebra ι := Subalgebra.add_mem _ hgA (by
    rw [show ContinuousMap.const (ι → unitInterval) (ε / C) =
      (ε / C) • (1 : C(ι → unitInterval, ℝ)) by ext y; simp]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
  have hstep1 : ∫ y, φ y ∂ν₀ ≤ ∫ y, h y ∂ν₁ :=
    ge_of_tendsto (hsub_tend h hhA) (Eventually.of_forall fun n ↦
      (hle φ hφ n).trans (integral_mono (integrable_continuousMap_compact (σ n) φ)
        (integrable_continuousMap_compact (σ n) h) fun y ↦ by
        have := (abs_lt.mp (by simpa [Real.norm_eq_abs] using hg_approx y)).1
        dsimp [h]; linarith))
  have hstep2 : ∫ y, h y ∂ν₁ ≤ (∫ y, φ y ∂ν₁) + 2 * (ε / C) * ν₁.real Set.univ := by
    calc
      ∫ y, h y ∂ν₁ ≤ ∫ y, (φ y + 2 * (ε / C)) ∂ν₁ :=
        integral_mono (integrable_continuousMap_compact ν₁ h)
          ((integrable_continuousMap_compact ν₁ φ).add (integrable_const _)) fun y ↦ by
            have := (abs_lt.mp (by simpa [Real.norm_eq_abs] using hg_approx y)).2
            dsimp [h]; linarith
      _ = (∫ y, φ y ∂ν₁) + 2 * (ε / C) * ν₁.real Set.univ := by
        rw [integral_add (integrable_continuousMap_compact ν₁ φ) (integrable_const _),
          integral_const, smul_eq_mul, mul_comm]
  have hstep3 : 2 * (ε / C) * ν₁.real Set.univ ≤ ε := by
    have hnn : 0 ≤ ν₁.real Set.univ := measureReal_nonneg
    calc
      2 * (ε / C) * ν₁.real Set.univ = ε * (2 * ν₁.real Set.univ / C) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hC).mpr (by dsimp [C]; linarith)) hε.le
      _ = ε := mul_one ε
  linarith

private lemma integral_monomialMap_expCubeMap {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (hsupp : ∀ᵐ u ∂μ, ∀ i, 0 ≤ u i) (k : ι → ℕ) :
    ∫ y, monomialMap k y ∂(μ.map (expCubeMap ι)) =
      ∫ u, Real.exp (- ∑ i, (k i : ℝ) * u i) ∂μ := by
  rw [integral_map (continuous_expCubeMap ι).measurable.aemeasurable
    (monomialMap k).continuous.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with u hu
  simp only [monomialMap, ContinuousMap.coe_mk, expCubeMap, max_eq_left (hu _)]
  simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, mul_neg, Finset.sum_neg_distrib]

private lemma integrable_cdfFun_mul_continuous {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (φ : C(ι → unitInterval, ℝ)) :
    Integrable (fun u : ι → ℝ ↦ (cdfFun μ u).toReal * φ (expCubeMap ι u))
      (Measure.pi fun _ : ι ↦ expOneMeasure) := by
  obtain ⟨y₀, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    φ.continuous.norm.continuousOn
  refine Integrable.of_bound
    (((measurable_cdfFun μ).ennreal_toReal.aestronglyMeasurable).mul
      (φ.continuous.comp (continuous_expCubeMap ι)).aestronglyMeasurable) ‖φ y₀‖
    (.of_forall fun u ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hc : (cdfFun μ u).toReal ≤ 1 := by
    simpa [cdfFun] using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := μ) (s := lowerOrthant u))
  calc
    (cdfFun μ u).toReal * ‖φ (expCubeMap ι u)‖ ≤ 1 * ‖φ y₀‖ :=
      mul_le_mul hc (hy₀.2 (Set.mem_univ _)) (norm_nonneg _) zero_le_one
    _ = ‖φ y₀‖ := one_mul _

private def bump1D (lo m₂ m₁ hi t : ℝ) : ℝ :=
  min 1 (max 0 (min ((t - lo) / (m₂ - lo)) ((hi - t) / (hi - m₁))))

private lemma bump1D_eq_one {lo m₂ m₁ hi t : ℝ} (h1 : lo < m₂) (h3 : m₁ < hi)
    (ht1 : m₂ ≤ t) (ht2 : t ≤ m₁) : bump1D lo m₂ m₁ hi t = 1 := by
  have hmin : 1 ≤ min ((t - lo) / (m₂ - lo)) ((hi - t) / (hi - m₁)) :=
    le_min ((one_le_div (sub_pos.mpr h1)).mpr (by linarith))
      ((one_le_div (sub_pos.mpr h3)).mpr (by linarith))
  simp [bump1D, max_eq_right (le_trans zero_le_one hmin), min_eq_left hmin]

private lemma bump1D_eq_zero_of_not_mem {lo m₂ m₁ hi t : ℝ} (h1 : lo < m₂) (h3 : m₁ < hi)
    (ht : t ∉ Set.Icc lo hi) : bump1D lo m₂ m₁ hi t = 0 := by
  have hle0 : min ((t - lo) / (m₂ - lo)) ((hi - t) / (hi - m₁)) ≤ 0 := by
    by_cases hlt : t < lo
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (by have : hi < t :=
          lt_of_not_ge fun hle ↦ ht ⟨not_lt.mp hlt, hle⟩; linarith) (by linarith))
  simp [bump1D, max_eq_left hle0]

private lemma tendsto_cdfFun_add_inv {ι : Type*} [Finite ι] (μ : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] (r : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ cdfFun μ (fun i ↦ r i + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (cdfFun μ r)) := by
  cases nonempty_fintype ι
  have hinter : ⋂ n : ℕ, lowerOrthant (fun i ↦ r i + ((n : ℝ) + 1)⁻¹) = lowerOrthant r := by
    ext u; simp only [Set.mem_iInter, lowerOrthant, Set.mem_ofPred_eq]
    refine ⟨fun h i ↦ ?_, fun h n i ↦ by
      linarith [h i, show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]⟩
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    rw [one_div] at hn; linarith [h n i]
  simp only [cdfFun]; rw [← hinter]
  refine tendsto_measure_iInter_atTop
    (fun n ↦ (isClosed_lowerOrthant _).measurableSet.nullMeasurableSet)
    (fun m n hmn u hu i ↦ (hu i).trans (by
      have : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by gcongr
      linarith)) ⟨0, measure_ne_top _ _⟩

private lemma cdfFun_le_of_integral_expCubeMap_le {ι : Type*} [Fintype ι]
    {μ₀ μ₁ : Measure (ι → ℝ)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hle : ∀ φ : C(ι → unitInterval, ℝ), (∀ y, 0 ≤ φ y) →
      ∫ y, φ y ∂((expCdfMeasure μ₀).map (expCubeMap ι)) ≤
        ∫ y, φ y ∂((expCdfMeasure μ₁).map (expCubeMap ι)))
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) : cdfFun μ₀ r ≤ cdfFun μ₁ r := by
  refine ge_of_tendsto (tendsto_cdfFun_add_inv μ₁ r) (Eventually.of_forall fun n ↦ ?_)
  let δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by positivity
  let lo : ι → ℝ := fun i ↦ Real.exp (-(r i + δ))
  let m₂ : ι → ℝ := fun i ↦ Real.exp (-(r i + 3 * δ / 4))
  let m₁ : ι → ℝ := fun i ↦ Real.exp (-(r i + δ / 4))
  let hi : ι → ℝ := fun i ↦ Real.exp (-(r i))
  have hord1 : ∀ i, lo i < m₂ i := fun i ↦ Real.exp_lt_exp.mpr (by linarith)
  have hord3 : ∀ i, m₁ i < hi i := fun i ↦ Real.exp_lt_exp.mpr (by linarith)
  let φ : C(ι → unitInterval, ℝ) :=
    ⟨fun y ↦ ∏ i, bump1D (lo i) (m₂ i) (m₁ i) (hi i) (y i : ℝ),
      continuous_finsetProd _ fun _ _ ↦ by dsimp only [bump1D]; fun_prop⟩
  have hφ_nn : ∀ y, 0 ≤ φ y :=
    fun y ↦ Finset.prod_nonneg fun _ _ ↦ le_min zero_le_one (le_max_left _ _)
  have hφ_le1 : ∀ y, φ y ≤ 1 := fun y ↦
    Finset.prod_le_one₀ (fun _ _ ↦ le_min zero_le_one (le_max_left _ _)) (fun _ _ ↦ min_le_left _ _)
  let π : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ expOneMeasure
  have hmap_int : ∀ (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ],
      ∫ y, φ y ∂((expCdfMeasure μ).map (expCubeMap ι)) =
        ∫ u, (cdfFun μ u).toReal * φ (expCubeMap ι u) ∂π := fun μ _ ↦ by
    rw [integral_map (continuous_expCubeMap ι).measurable.aemeasurable
      φ.continuous.aestronglyMeasurable, expCdfMeasure,
      integral_withDensity_eq_integral_toReal_smul (measurable_cdfFun μ)
        (.of_forall fun _ ↦ lt_of_le_of_lt (prob_le_one (μ := μ)) ENNReal.one_lt_top)]; rfl
  have hI_int : Integrable (fun u : ι → ℝ ↦ φ (expCubeMap ι u)) π :=
    Integrable.of_bound (φ.continuous.comp (continuous_expCubeMap ι)).aestronglyMeasurable 1
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
  have hI_pos : 0 < ∫ u, φ (expCubeMap ι u) ∂π := by
    let B_in : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Icc (r i + δ / 4) (r i + 3 * δ / 4)
    have hB_in_meas : MeasurableSet B_in := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hB_in_pos : 0 < π.real B_in := by
      rw [measureReal_def]
      refine ENNReal.toReal_pos ?_ (measure_ne_top π B_in)
      dsimp [π, B_in]; rw [Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (expOneMeasure_Icc_pos (by linarith [hr i]) (by linarith)).ne'
    have h1 : π.real B_in ≤ ∫ u, φ (expCubeMap ι u) ∂π := by
      rw [← integral_indicator_one hB_in_meas]
      refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hB_in_meas) hI_int ?_
      filter_upwards [ae_nonneg_pi_expOneMeasure ι] with u hu
      by_cases huB : u ∈ B_in
      · rw [Set.indicator_of_mem huB]
        exact (Finset.prod_eq_one fun i _ ↦ by
          have hui := huB i (Set.mem_univ i)
          simp only [expCubeMap, max_eq_left (hu i)]
          exact bump1D_eq_one (hord1 i) (hord3 i)
            (Real.exp_le_exp.mpr (by linarith [hui.2]))
            (Real.exp_le_exp.mpr (by linarith [hui.1]))).ge
      · rw [Set.indicator_of_notMem huB]; exact hφ_nn _
    exact lt_of_lt_of_le hB_in_pos h1
  let r' : ι → ℝ := fun i ↦ r i + δ
  have hsupp_box : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → φ (expCubeMap ι u) ≠ 0 →
      ∀ i, r i ≤ u i ∧ u i ≤ r' i := fun u hu hne i ↦ by
    have hmem : Real.exp (-u i) ∈ Set.Icc (lo i) (hi i) := by
      by_contra hnot
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simpa [expCubeMap,
          max_eq_left (hu i)] using bump1D_eq_zero_of_not_mem (hord1 i) (hord3 i) hnot))
    exact ⟨by linarith [Real.exp_le_exp.mp hmem.2], by linarith [Real.exp_le_exp.mp hmem.1]⟩
  have hlow : (cdfFun μ₀ r).toReal * ∫ u, φ (expCubeMap ι u) ∂π ≤
      ∫ u, (cdfFun μ₀ u).toReal * φ (expCubeMap ι u) ∂π := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hI_int.const_mul _) (integrable_cdfFun_mul_continuous μ₀ φ) ?_
    filter_upwards [ae_nonneg_pi_expOneMeasure ι] with u hu
    by_cases h0 : φ (expCubeMap ι u) = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ₀ _)
        (measure_mono fun w hw i ↦ (hw i).trans (hsupp_box u hu h0 i).1)) (hφ_nn _)
  have hhigh : ∫ u, (cdfFun μ₁ u).toReal * φ (expCubeMap ι u) ∂π ≤
      (cdfFun μ₁ r').toReal * ∫ u, φ (expCubeMap ι u) ∂π := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_cdfFun_mul_continuous μ₁ φ) (hI_int.const_mul _) ?_
    filter_upwards [ae_nonneg_pi_expOneMeasure ι] with u hu
    by_cases h0 : φ (expCubeMap ι u) = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ₁ _)
        (measure_mono fun w hw i ↦ (hw i).trans (hsupp_box u hu h0 i).2)) (hφ_nn _)
  have hmid := hle φ hφ_nn
  rw [hmap_int μ₀, hmap_int μ₁] at hmid
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ₀ _) (measure_ne_top μ₁ _)).mp
    (le_of_mul_le_mul_right (hlow.trans (hmid.trans hhigh)) hI_pos)

end LaplaceLimitPositivity

/-! ### Royen's Multivariate Gamma Correlation Inequality -/

section MultivariateGammaCorrelation

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (A : Set β) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

private lemma ae_finset_sum_measure_iff {α β : Type*} [MeasurableSpace β]
    {s : Finset α} {m : α → Measure β} {p : β → Prop} :
    (∀ᵐ x ∂(∑ i ∈ s, m i), p x) ↔ ∀ i ∈ s, ∀ᵐ x ∂(m i), p x := by
  induction s using Finset.cons_induction with
  | empty => simp [ae_zero]
  | cons a s _ ih => simp [ih, ae_add_measure_iff]

private lemma integrable_finset_sum_measure_iff {α β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] {s : Finset α} {m : α → Measure β} {f : β → E} :
    Integrable f (∑ i ∈ s, m i) ↔ ∀ i ∈ s, Integrable f (m i) := by
  induction s using Finset.cons_induction with
  | empty => simp [integrable_zero_measure]
  | cons a s _ ih => simp [ih, integrable_add_measure]

private lemma integral_finset_sum_measure {α β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset α} {m : α → Measure β} {f : β → E}
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  induction s using Finset.cons_induction with
  | empty => simp [integral_zero_measure]
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      integral_add_measure (hf a (Finset.mem_cons_self _ _))
        (integrable_finset_sum_measure_iff.mpr fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma cdfFun_le_of_interp_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Set ι)
    {ν : ℝ → Measure (ι → ℝ)}
    (hν : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasMultivariateGammaLaw (fun i u ↦ u i) α (A.blockInterpOn I t) (ν t))
    {t₂ : ℝ} (ht₂₀ : 0 < t₂) (ht₂₁ : t₂ < 1) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    cdfFun (ν 0) r ≤ cdfFun (ν t₂) r := by
  have hν0 := hν 0 ⟨le_rfl, zero_le_one⟩
  have hν2 := hν t₂ ⟨ht₂₀.le, ht₂₁.le⟩
  have : IsProbabilityMeasure (ν 0) := hν0.isProbabilityMeasure
  have : IsProbabilityMeasure (ν t₂) := hν2.isProbabilityMeasure
  let tpt : (n : ℕ) → Fin (n + 1) → ℝ := fun n k ↦ t₂ * ((k : ℝ) / ((n : ℝ) + 1))
  have htpt_mem : ∀ (n : ℕ) (k : Fin (n + 1)), tpt n k ∈ Set.Icc (0 : ℝ) 1 := fun n k ↦
    ⟨by dsimp [tpt]; positivity, by
      dsimp [tpt]
      have : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast k.isLt.le)
      nlinarith⟩
  let wt : (n : ℕ) → Finset ι → Fin (n + 1) → ℝ := fun n J k ↦
    (t₂ / ((n : ℝ) + 1)) * (α * blockInterpMinorDeriv A I J (tpt n k))
  have hwt_nn : ∀ n J k, 0 ≤ wt n J k := fun n J k ↦
    mul_nonneg (by positivity) (mul_nonneg hα.le
      (blockInterpMinorDeriv_nonneg hA I J (htpt_mem n k).1 (htpt_mem n k).2))
  let ρ : ℕ → Measure (ι → ℝ) := fun n ↦
    ∑ J : Finset ι, ∑ k : Fin (n + 1),
      ENNReal.ofReal (wt n J k) • pieceMeasure (ν (tpt n k)) (A.blockInterpOn I (tpt n k)) J
  have hρ_fin : ∀ n, IsFiniteMeasure (ρ n) := fun n ↦ ⟨by
    dsimp [ρ]
    simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul]
    exact ENNReal.sum_lt_top.mpr fun J _ ↦ ENNReal.sum_lt_top.mpr fun k _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (isFiniteMeasure_pieceMeasure (hν _ (htpt_mem n k)) J).measure_univ_lt_top⟩
  have hρ_supp : ∀ n, ∀ᵐ z ∂(ρ n), ∀ i, 0 ≤ z i := fun n ↦ by
    dsimp [ρ]
    rw [ae_finset_sum_measure_iff]; intro J _
    rw [ae_finset_sum_measure_iff]; intro k _
    have hνk := hν _ (htpt_mem n k)
    have : IsProbabilityMeasure (ν (tpt n k)) := hνk.isProbabilityMeasure
    exact Measure.ae_smul_measure (ae_nonneg_pieceMeasure (ae_all_iff.mpr hνk.ae_nonneg) _ J) _
  let ν₀ := (expCdfMeasure (ν 0)).map (expCubeMap ι)
  let ν₁ := (expCdfMeasure (ν t₂)).map (expCubeMap ι)
  let σ : ℕ → Measure (ι → unitInterval) := fun n ↦ ν₀ + (ρ n).map (expCubeMap ι)
  have hσ_fin : ∀ n, IsFiniteMeasure (σ n) := fun n ↦ by have := hρ_fin n; dsimp [σ]; infer_instance
  refine cdfFun_le_of_integral_expCubeMap_le (integral_le_of_tendsto_monomial (σ := σ) ?_ ?_) r hr
  · intro k
    let lam : ι → ℝ := fun i ↦ (k i : ℝ)
    have hlam : ∀ i, 0 ≤ lam i := fun i ↦ Nat.cast_nonneg _
    let mu : ι → ℝ := fun i ↦ lam i + 1
    have hmu_pos : ∀ i, 0 < mu i := fun i ↦ by dsimp [mu]; linarith [hlam i]
    have hν0_mom : ∫ y, monomialMap k y ∂ν₀ =
        (∏ i, (mu i)⁻¹) * (1 + Matrix.diagonal mu * A.blockInterpOn I 0).det ^ (-α) := by
      rw [integral_monomialMap_expCubeMap _ (ae_nonneg_expCdfMeasure _) k]
      exact integral_laplace_expCdfMeasure_gamma hν0 lam hlam
    have hν1_mom : ∫ y, monomialMap k y ∂ν₁ =
        (∏ i, (mu i)⁻¹) * (1 + Matrix.diagonal mu * A.blockInterpOn I t₂).det ^ (-α) := by
      rw [integral_monomialMap_expCubeMap _ (ae_nonneg_expCdfMeasure _) k]
      exact integral_laplace_expCdfMeasure_gamma hν2 lam hlam
    let F : ℝ → ℝ := fun t ↦
      ∑ J : Finset ι, (α * blockInterpMinorDeriv A I J t) * (∏ i ∈ Jᶜ, (mu i)⁻¹) *
        (1 + Matrix.diagonal mu * A.blockInterpOn I t).det ^ (-(α + 1))
    have hσ_mom : ∀ n, ∫ y, monomialMap k y ∂(σ n) =
        (∫ y, monomialMap k y ∂ν₀) + (t₂ / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), F (tpt n j) := by
      intro n
      have := hρ_fin n
      dsimp [σ]
      rw [integral_add_measure (integrable_continuousMap_compact ν₀ _)
        (integrable_continuousMap_compact _ _), integral_monomialMap_expCubeMap (ρ n) (hρ_supp n) k]
      congr 1
      have hint_piece : ∀ J (j : Fin (n + 1)),
          Integrable (fun z : ι → ℝ ↦ Real.exp (- ∑ i, lam i * z i))
            (ENNReal.ofReal (wt n J j) •
              pieceMeasure (ν (tpt n j)) (A.blockInterpOn I (tpt n j)) J) := fun J j ↦ by
        have hνj := hν _ (htpt_mem n j)
        have : IsProbabilityMeasure (ν (tpt n j)) := hνj.isProbabilityMeasure
        have : IsFiniteMeasure (pieceMeasure (ν (tpt n j)) (A.blockInterpOn I (tpt n j)) J) :=
          isFiniteMeasure_pieceMeasure hνj J
        have : IsFiniteMeasure (ENNReal.ofReal (wt n J j) •
            pieceMeasure (ν (tpt n j)) (A.blockInterpOn I (tpt n j)) J) :=
          ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩
        exact integrable_exp_neg_sum _
          (Measure.ae_smul_measure (ae_nonneg_pieceMeasure (ae_all_iff.mpr hνj.ae_nonneg) _ J) _)
          lam hlam
      dsimp [ρ]
      rw [integral_finset_sum_measure (fun J _ ↦ integrable_finset_sum_measure_iff.mpr fun j _ ↦
        hint_piece J j)]
      simp_rw [integral_finset_sum_measure (fun j _ ↦ hint_piece _ j), integral_smul_measure,
        ENNReal.toReal_ofReal (hwt_nn n _ _), smul_eq_mul,
        integral_laplace_pieceMeasure (hν _ (htpt_mem n _)) _ lam hlam]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by dsimp [wt, mu]; ring
    simp_rw [hσ_mom]
    have hF_cont : ContinuousOn F (Set.Icc 0 t₂) :=
      continuousOn_finsetSum _ fun J _ ↦
        ((continuousOn_const.mul (continuous_blockInterpMinorDeriv A I J).continuousOn).mul
          continuousOn_const).mul
          ((continuousOn_det_one_add_diag_blockInterpOn_rpow hA I (-(α + 1)) fun i ↦
            (hmu_pos i).le).mono (Set.Icc_subset_Icc_right ht₂₁.le))
    have hftc : ∫ t in (0 : ℝ)..t₂, F t =
        (∫ y, monomialMap k y ∂ν₁) - (∫ y, monomialMap k y ∂ν₀) := by
      rw [hν0_mom, hν1_mom]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ (∏ i, (mu i)⁻¹) * (1 + Matrix.diagonal mu * A.blockInterpOn I t).det ^ (-α))
        (fun t ht ↦ ?_) (hF_cont.mono (by rw [Set.uIcc_of_le ht₂₀.le])).intervalIntegrable
      rw [Set.uIcc_of_le ht₂₀.le] at ht
      refine ((hasDerivAt_det_one_add_diag_blockInterpOn_rpow_neg hA I α
        (fun i ↦ (hmu_pos i).le) ht.1 (ht.2.trans ht₂₁.le)).const_mul (∏ i, (mu i)⁻¹)).congr_deriv
        ?_
      dsimp [F]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hcompl : (∏ i : ι, (mu i)⁻¹) * (∏ j ∈ J, mu j) = ∏ i ∈ Jᶜ, (mu i)⁻¹ := by
        rw [← Finset.prod_mul_prod_compl J (fun i ↦ (mu i)⁻¹), mul_comm (∏ i ∈ J, _), mul_assoc,
          ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hmu_pos i).ne',
          mul_one]
      calc
        _ = (α * blockInterpMinorDeriv A I J t) * ((∏ i, (mu i)⁻¹) * (∏ j ∈ J, mu j)) *
              (1 + Matrix.diagonal mu * A.blockInterpOn I t).det ^ (-(α + 1)) := by ring
        _ = _ := by rw [hcompl]
    have htend := (tendsto_riemannSum_intervalIntegral ht₂₀ hF_cont).const_add
      (∫ y, monomialMap k y ∂ν₀)
    rwa [hftc, add_sub_cancel] at htend
  · intro φ hφ n
    have := hρ_fin n
    dsimp [σ]
    rw [integral_add_measure (integrable_continuousMap_compact ν₀ _)
      (integrable_continuousMap_compact _ _)]
    exact le_add_of_nonneg_right (integral_nonneg hφ)

private lemma cdfFun_le_of_interp_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Set ι)
    {ν : ℝ → Measure (ι → ℝ)}
    (hν : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasMultivariateGammaLaw (fun i u ↦ u i) α (A.blockInterpOn I t) (ν t))
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) : cdfFun (ν 0) r ≤ cdfFun (ν 1) r := by
  have hν0 := hν 0 ⟨le_rfl, zero_le_one⟩
  have hν1 := hν 1 ⟨zero_le_one, le_rfl⟩
  have : IsProbabilityMeasure (ν 0) := hν0.isProbabilityMeasure
  have : IsProbabilityMeasure (ν 1) := hν1.isProbabilityMeasure
  let tSeq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have htSeq_pos : ∀ n, 0 < tSeq n := fun n ↦ by
    dsimp [tSeq]; linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (n : ℝ) + 2)]
  have htSeq_lt : ∀ n, tSeq n < 1 := fun n ↦ by
    dsimp [tSeq]; linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  have htSeq_tend : Tendsto tSeq atTop (𝓝 (1 : ℝ)) := by
    simpa [tSeq] using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  let σ : ℕ → Measure (ι → unitInterval) := fun n ↦ (expCdfMeasure (ν (tSeq n))).map (expCubeMap ι)
  have hσ_fin : ∀ n, IsFiniteMeasure (σ n) := fun n ↦ by
    have := (hν _ ⟨(htSeq_pos n).le,
      (htSeq_lt n).le⟩).isProbabilityMeasure; dsimp [σ]; infer_instance
  refine cdfFun_le_of_integral_expCubeMap_le (integral_le_of_tendsto_monomial (σ := σ) ?_ ?_) r hr
  · intro k
    let mu : ι → ℝ := fun i ↦ (k i : ℝ) + 1
    have hmu_nn : ∀ i, 0 ≤ mu i := fun i ↦ by dsimp [mu]; positivity
    have hσ_mom : ∀ n, ∫ y, monomialMap k y ∂(σ n) =
        (∏ i, (mu i)⁻¹) * (1 + Matrix.diagonal mu * A.blockInterpOn I (tSeq n)).det ^ (-α) := by
      intro n
      have hνn := hν _ ⟨(htSeq_pos n).le, (htSeq_lt n).le⟩
      have := hνn.isProbabilityMeasure
      rw [integral_monomialMap_expCubeMap _ (ae_nonneg_expCdfMeasure _) k]
      exact integral_laplace_expCdfMeasure_gamma hνn (fun i ↦ (k i : ℝ)) fun _ ↦ Nat.cast_nonneg _
    have hν1_mom : ∫ y, monomialMap k y ∂((expCdfMeasure (ν 1)).map (expCubeMap ι)) =
        (∏ i, (mu i)⁻¹) * (1 + Matrix.diagonal mu * A.blockInterpOn I 1).det ^ (-α) := by
      rw [integral_monomialMap_expCubeMap _ (ae_nonneg_expCdfMeasure _) k]
      exact integral_laplace_expCdfMeasure_gamma hν1 (fun i ↦ (k i : ℝ)) fun _ ↦ Nat.cast_nonneg _
    simp_rw [hσ_mom, hν1_mom]
    exact ((continuousOn_const.mul
      (continuousOn_det_one_add_diag_blockInterpOn_rpow hA I (-α) hmu_nn)) 1
      ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_tend
        (Eventually.of_forall fun n ↦ ⟨(htSeq_pos n).le, (htSeq_lt n).le⟩))
  · intro φ hφ n
    have := (hν _ ⟨(htSeq_pos n).le, (htSeq_lt n).le⟩).isProbabilityMeasure
    rw [integral_map (continuous_expCubeMap ι).measurable.aemeasurable
        φ.continuous.aestronglyMeasurable,
      integral_map (continuous_expCubeMap ι).measurable.aemeasurable
        φ.continuous.aestronglyMeasurable,
      expCdfMeasure, expCdfMeasure,
      integral_withDensity_eq_integral_toReal_smul (measurable_cdfFun (ν 0))
        (.of_forall fun _ ↦ lt_of_le_of_lt (prob_le_one (μ := ν 0)) ENNReal.one_lt_top),
      integral_withDensity_eq_integral_toReal_smul (measurable_cdfFun (ν (tSeq n)))
        (.of_forall fun _ ↦ lt_of_le_of_lt (prob_le_one (μ := ν (tSeq n))) ENNReal.one_lt_top)]
    refine integral_mono_ae (integrable_cdfFun_mul_continuous (ν 0) φ)
      (integrable_cdfFun_mul_continuous (ν (tSeq n)) φ) ?_
    filter_upwards [ae_nonneg_pi_expOneMeasure ι] with u hu
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _)
      (cdfFun_le_of_interp_lt_one hα hA I hν (htSeq_pos n) (htSeq_lt n) u hu)) (hφ _)

/-- **Royen's multivariate gamma correlation inequality**: if `X : ι → Ω → ℝ` follows a
multivariate gamma law with positive-definite matrix `A` and the block-interpolated multivariate
gamma laws along every bipartition `(I, Iᶜ)` exist for all `t ∈ [0, 1]`, then `X` is strongly
positively lower orthant dependent on positive thresholds (`IsStrongPosLowerOrthantDepPos X P`). -/
theorem HasMultivariateGammaLaw.isStrongPosLowerOrthantDepPos_of_interp {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {α : ℝ} {A : Matrix ι ι ℝ} {P : Measure Ω}
    (hX : HasMultivariateGammaLaw X α A P) (hA : A.PosDef)
    (hinterp : ∀ (I : Set ι) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (ν : Measure (ι → ℝ)), HasMultivariateGammaLaw (fun i u ↦ u i) α (A.blockInterpOn I t) ν) :
    IsStrongPosLowerOrthantDepPos X P := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Xvec : Ω → (ι → ℝ) := fun ω i ↦ X i ω
  have hXvec_meas : AEMeasurable Xvec P := aemeasurable_pi_iff.mpr hX.aemeasurable
  let μX : Measure (ι → ℝ) := P.map Xvec
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hXvec_meas).mpr inferInstance
  have hnonneg_set : MeasurableSet {u : ι → ℝ | ∀ i, (0 : ℝ) ≤ u i} := by
    rw [show {u : ι → ℝ | ∀ i, (0 : ℝ) ≤ u i} = ⋂ i, {u : ι → ℝ | 0 ≤ u i} by ext u; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hμX_supp : ∀ᵐ u ∂μX, ∀ i, 0 ≤ u i :=
    (ae_map_iff hXvec_meas hnonneg_set).mpr (ae_all_iff.mpr hX.ae_nonneg)
  have hμX_lap : ∀ lam : ι → ℝ, (∀ i, 0 ≤ lam i) →
      ∫ u, Real.exp (- ∑ i, lam i * u i) ∂μX = (1 + Matrix.diagonal lam * A).det ^ (-α) := by
    intro lam hlam
    rw [integral_map hXvec_meas (Continuous.aestronglyMeasurable (by fun_prop))]
    exact HasMultivariateGammaLaw.laplace_eq hX lam hlam
  intro I r hr
  choose ν_sub hν_sub using fun t : Set.Icc (0 : ℝ) 1 ↦ hinterp I t.1 t.2
  let ν : ℝ → Measure (ι → ℝ) := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then ν_sub ⟨t, ht⟩ else μX
  have hν : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasMultivariateGammaLaw (fun i u ↦ u i) α (A.blockInterpOn I t) (ν t) := fun t ht ↦ by
    dsimp only [ν]; rw [dite_eq_left ht]; exact hν_sub ⟨t, ht⟩
  have hν0 := hν 0 ⟨le_rfl, zero_le_one⟩
  have hν1 := hν 1 ⟨zero_le_one, le_rfl⟩
  have : IsProbabilityMeasure (ν 0) := hν0.isProbabilityMeasure
  have : IsProbabilityMeasure (ν 1) := hν1.isProbabilityMeasure
  have hν1_eq : ν 1 = μX := eq_of_laplace_nonneg_orthant (ae_all_iff.mpr hν1.ae_nonneg) hμX_supp
    fun lam hlam ↦ by
      rw [HasMultivariateGammaLaw.laplace_eq hν1 lam hlam, hμX_lap lam hlam]
      congr 3; ext i j; simp
  let combine : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun p i ↦ if i ∈ I then p.1 i else p.2 i
  have hcomb_meas : Measurable combine := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ I
    · simp only [combine, hi, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_fst
    · simp only [combine, hi, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_snd
  have hcomb_supp : ∀ᵐ w ∂((μX.prod μX).map combine), ∀ i, 0 ≤ w i := by
    refine (ae_map_iff hcomb_meas.aemeasurable hnonneg_set).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμX_supp,
      Measure.quasiMeasurePreserving_snd.ae hμX_supp] with p hp1 hp2 i
    dsimp [combine]; split_ifs <;> [exact hp1 i; exact hp2 i]
  have hν0_eq : ν 0 = (μX.prod μX).map combine := by
    refine eq_of_laplace_nonneg_orthant (ae_all_iff.mpr hν0.ae_nonneg) hcomb_supp fun lam hlam ↦ ?_
    rw [HasMultivariateGammaLaw.laplace_eq hν0 lam hlam,
      integral_map hcomb_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    let lam₁ : ι → ℝ := fun i ↦ if i ∈ I then lam i else 0
    let lam₂ : ι → ℝ := fun i ↦ if i ∈ I then 0 else lam i
    have hlam₁ : ∀ i, 0 ≤ lam₁ i :=
      fun i ↦ by dsimp [lam₁]; split_ifs <;> [exact hlam i; exact le_rfl]
    have hlam₂ : ∀ i, 0 ≤ lam₂ i :=
      fun i ↦ by dsimp [lam₂]; split_ifs <;> [exact le_rfl; exact hlam i]
    have hsplit : (fun p : (ι → ℝ) × (ι → ℝ) ↦ Real.exp (- ∑ i, lam i * combine p i)) =
        fun p ↦ Real.exp (- ∑ i, lam₁ i * p.1 i) * Real.exp (- ∑ i, lam₂ i * p.2 i) := by
      ext p; rw [← Real.exp_add, ← neg_add, ← Finset.sum_add_distrib]
      exact congrArg (fun x ↦ Real.exp (-x))
        (Finset.sum_congr rfl fun i _ ↦ by dsimp [combine, lam₁, lam₂]; split_ifs <;> ring)
    rw [hsplit, integral_prod_mul (f := fun u : ι → ℝ ↦ Real.exp (- ∑ i, lam₁ i * u i))
        (g := fun v : ι → ℝ ↦ Real.exp (- ∑ i, lam₂ i * v i)),
      hμX_lap lam₁ hlam₁, hμX_lap lam₂ hlam₂,
      ← Real.mul_rpow (det_one_add_diag_pos hA.posSemidef hlam₁).le
        (det_one_add_diag_pos hA.posSemidef hlam₂).le,
      det_one_add_diag_blockInterpOn_zero A I lam]
  have hcdf_le : cdfFun (ν 0) r ≤ cdfFun (ν 1) r := by
    rcases hX.shape_nonneg.eq_or_lt with hα0 | hα_pos
    · rw [eq_of_laplace_nonneg_orthant (ae_all_iff.mpr hν0.ae_nonneg) (ae_all_iff.mpr hν1.ae_nonneg)
        fun lam hlam ↦ by
          rw [HasMultivariateGammaLaw.laplace_eq hν0 lam hlam,
            HasMultivariateGammaLaw.laplace_eq hν1 lam hlam, ← hα0]
          simp]
    · exact cdfFun_le_of_interp_one hα_pos hA I hν r fun i ↦ (hr i).le
  have hmeas_set : ∀ S : Set ι, MeasurableSet {u : ι → ℝ | ∀ i ∈ S, u i ≤ r i} := fun S ↦ by
    rw [show {u : ι → ℝ | ∀ i ∈ S, u i ≤ r i} = ⋂ i : ι, ⋂ (_ : i ∈ S), {u : ι → ℝ | u i ≤ r i}
      by ext u; simp]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply i) measurable_const
  have hlhs : P {ω | ∀ i ∈ I, X i ω ≤ r i} * P {ω | ∀ i ∈ Iᶜ, X i ω ≤ r i} = cdfFun (ν 0) r := by
    have hI_pre : Xvec ⁻¹' {u : ι → ℝ | ∀ i ∈ I, u i ≤ r i} = {ω | ∀ i ∈ I, X i ω ≤ r i} := rfl
    have hIc_pre :
        Xvec ⁻¹' {u : ι → ℝ | ∀ i ∈ Iᶜ, u i ≤ r i} = {ω | ∀ i ∈ Iᶜ, X i ω ≤ r i} := rfl
    rw [← hI_pre, ← hIc_pre, ← Measure.map_apply_of_aemeasurable hXvec_meas (hmeas_set I),
      ← Measure.map_apply_of_aemeasurable hXvec_meas (hmeas_set Iᶜ), cdfFun, hν0_eq,
      Measure.map_apply hcomb_meas (isClosed_lowerOrthant r).measurableSet, ← Measure.prod_prod]
    congr 1; ext ⟨u, v⟩
    simp only [mem_preimage, lowerOrthant, mem_ofPred_eq, combine, mem_prod, mem_compl_iff]
    exact ⟨fun ⟨hu, hv⟩ i ↦ by split_ifs with hi <;> [exact hu i hi; exact hv i hi],
      fun h ↦ ⟨fun i hi ↦ by simpa [hi] using h i, fun i hi ↦ by simpa [hi] using h i⟩⟩
  have hrhs : P {ω | ∀ i, X i ω ≤ r i} = cdfFun (ν 1) r := by
    rw [cdfFun, hν1_eq,
      Measure.map_apply_of_aemeasurable hXvec_meas (isClosed_lowerOrthant r).measurableSet]; rfl
  rw [hlhs, hrhs]; exact hcdf_le

end MultivariateGammaCorrelation

/-! ### Unconditional Continuous-Parameter Wishart--Gamma Specialization -/

section WishartSpecialization

private lemma HasMultivariateGammaLaw.map_pi {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {X : ι → Ω → ℝ} {α : ℝ} {A : Matrix ι ι ℝ} {P : Measure Ω}
    (hX : HasMultivariateGammaLaw X α A P) :
    HasMultivariateGammaLaw (fun i u ↦ u i) α A (P.map fun ω i ↦ X i ω) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let f : Ω → (ι → ℝ) := fun ω i ↦ X i ω
  have hf : AEMeasurable f P := aemeasurable_pi_iff.mpr hX.aemeasurable
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
  refine hasMultivariateGammaLaw_iff.mpr ⟨inferInstance, hX.shape_nonneg, hX.posSemidef,
    fun i ↦ (measurable_pi_apply i).aemeasurable, fun i ↦
      (ae_map_iff hf (measurableSet_le measurable_const (measurable_pi_apply i))).mpr
        (hX.ae_nonneg i), ?_⟩
  obtain ⟨ε, hε, hmgf⟩ := hX.exists_mgf_eq
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  obtain ⟨hint, hval⟩ := hmgf t ht
  have hcont : Continuous (fun u : ι → ℝ ↦ Real.exp (∑ i, t i * u i)) := by fun_prop
  refine ⟨(integrable_map_measure hcont.aestronglyMeasurable hf).mpr hint, ?_⟩
  rw [integral_map hf hcont.aestronglyMeasurable]; exact hval

/-- **Royen's correlation inequality for nonsingular Wishart diagonals**: for any dimension `d`,
positive-definite scale matrix `A : Matrix (Fin d) (Fin d) ℝ`, and real degrees of freedom
`n > d - 1`, the halved diagonal entries `(W j j / 2)` under
`TauCeti.Probability.nonsingularWishartMeasure n A` satisfy `IsStrongPosLowerOrthantDepPos`. -/
theorem isStrongPosLowerOrthantDepPos_half_diag_nonsingularWishartMeasure {d : ℕ} {n : ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hn : (d : ℝ) - 1 < n) :
    IsStrongPosLowerOrthantDepPos
      (fun j (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) ↦
        (W : Matrix (Fin d) (Fin d) ℝ) j j / 2)
      (TauCeti.Probability.nonsingularWishartMeasure n A) := by
  by_cases hd : d = 0
  · subst hd
    have : IsProbabilityMeasure (TauCeti.Probability.nonsingularWishartMeasure n A) :=
      TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure hA hn
    intro I t _
    have h1 : ∀ S : Set (Fin 0), {W : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ) |
        ∀ i ∈ S, (W : Matrix (Fin 0) (Fin 0) ℝ) i i / 2 ≤ t i} = Set.univ := fun _ ↦ by ext; simp
    have h2 : {W : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ) |
        ∀ i : Fin 0, (W : Matrix (Fin 0) (Fin 0) ℝ) i i / 2 ≤ t i} = Set.univ := by ext; simp
    rw [h1 I, h1 Iᶜ, h2, measure_univ, mul_one]
  · have : NeZero d := ⟨hd⟩
    have hid : ∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef →
        HasMultivariateGammaLaw
          (fun j (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) ↦
            (W : Matrix (Fin d) (Fin d) ℝ) j j / 2)
          (n / 2) B (TauCeti.Probability.nonsingularWishartMeasure n B) := fun B hB ↦ by
      have : IsProbabilityMeasure (TauCeti.Probability.nonsingularWishartMeasure n B) :=
        TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure hB hn
      exact hasMultivariateGammaLaw_half_diag_nonsingularWishartMeasure
        ⟨aemeasurable_id, Measure.map_id⟩ hB hn
    refine HasMultivariateGammaLaw.isStrongPosLowerOrthantDepPos_of_interp
      (hid A hA) hA fun I t ht ↦ ?_
    exact ⟨_, HasMultivariateGammaLaw.map_pi
      (hid (A.blockInterpOn I t) (hA.blockInterpOn I (by linarith [ht.1]) ht.2))⟩

end WishartSpecialization

end ProbabilityTheory

end

end
