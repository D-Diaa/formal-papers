module

public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Exponential
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Novikov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Kullback–Leibler Divergence and Fréchet Differentiation for Girsanov Measures

This module establishes Kullback–Leibler divergence identities, stopped supermartingale bounds, and
Banach-space Fréchet differentiability of stopped Girsanov expectations for one-dimensional and
multidimensional filtered Brownian motions:

1. **Kullback–Leibler divergence of Girsanov measures** (`klDiv_girsanovMeasure_eq`,
   `klDiv_indepGirsanov_eq`): when `Q = girsanovMeasure P (Z (-H)) T` is a probability measure and
   `H` is `BrownianIntegrable`, the forward KL divergence `klDiv P Q` equals half the expected
   quadratic variation `(1 / 2) * E_P[⟨H • B⟩_T]`.
2. **Stopped stochastic exponential supermartingale bound**
   (`lintegral_indepStochasticExp_stopped_le_one`, `integrable_indepStochasticExp_stopped`,
   `integral_indepStochasticExp_stopped_le_one`): for any `LocallyBrownianIntegrable` integrand
   family `H` and finite `ℱ`-stopping time `τ : Ω → ℝ≥0`, the stopped stochastic exponential
   `indepStochasticExp hB H (τ ω) ω` is `P`-integrable with expectation at most `1`.
3. **Fréchet differentiation of stopped Girsanov expectations**
   (`hasFDerivAt_integral_mul_indepStochasticExp`,
   `hasFDerivAt_integral_mul_indepStochasticExp_const`): for a linear family `v ↦ H v` satisfying a
   quadratic variation bound `multiItoQuadVar (H v) (τ ω) ω ≤ C^2 ‖v‖^2 τ ω`, an exponentially
   integrable stopping time `τ`, and `φ ∈ L²(P)`, the map
   `v ↦ ∫ ω, φ ω * indepStochasticExp hB (H v) (τ ω) ω ∂P` is Fréchet differentiable at `0` with
   derivative `v ↦ ∫ ω, φ ω * multiLocalItoIntegral hB (H v) (τ ω) ω ∂P`.

## Main declarations

* `ProbabilityTheory.klDiv_girsanovMeasure_eq`
* `ProbabilityTheory.klDiv_indepGirsanov_eq`
* `ProbabilityTheory.lintegral_indepStochasticExp_stopped_le_one`
* `ProbabilityTheory.integrable_indepStochasticExp_stopped`
* `ProbabilityTheory.integral_indepStochasticExp_stopped_le_one`
* `ProbabilityTheory.hasFDerivAt_integral_mul_indepStochasticExp`
* `ProbabilityTheory.hasFDerivAt_integral_mul_indepStochasticExp_const`
* `ProbabilityTheory.exists_girsanovDifferentiation_witness`
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Kullback–Leibler divergence of Girsanov measures -/

section GirsanovKL

/-- **1D Girsanov Kullback–Leibler divergence identity**: for a continuous filtered Brownian motion
`hW` under a probability measure `P`, a `BrownianIntegrable` integrand `H`, and horizon `T : ℝ≥0`,
if `Q := girsanovMeasure P (hW.stochasticExp (fun t ω ↦ -H t ω)) T` is a probability measure, then
`klDiv P Q = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, itoQuadVar H T ω ∂P)`. -/
theorem klDiv_girsanovMeasure_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0)
    [hQ : IsProbabilityMeasure (girsanovMeasure P (hW.stochasticExp (fun t ω ↦ -H t ω)) T)] :
    InformationTheory.klDiv P (girsanovMeasure P (hW.stochasticExp (fun t ω ↦ -H t ω)) T) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, itoQuadVar H T ω ∂P) := by
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦ -H t ω
  let Q : Measure Ω := girsanovMeasure P (hW.stochasticExp K) T
  have hK_bi : BrownianIntegrable ℱ P K := by
    simpa only [K, neg_one_mul] using hH.const_mul (-1)
  let f : Ω → ℝ := fun ω ↦ hW.localItoIntegral K T ω - (1 / 2 : ℝ) * itoQuadVar K T ω
  have hf_meas : Measurable f := by
    have hI_meas : Measurable (hW.localItoIntegral K T) :=
      ((hW.isStronglyPredictable_localItoIntegral K).stronglyAdapted T).mono (ℱ.le T)
        |>.measurable
    have hQ_meas : Measurable (itoQuadVar K T) :=
      ((isStronglyPredictable_itoQuadVar hK_bi.isStronglyPredictable).stronglyAdapted T).mono
        (ℱ.le T) |>.measurable
    exact hI_meas.sub (hQ_meas.const_mul _)
  have hZ_meas : AEMeasurable (hW.stochasticExp K T) P := by
    have heq : hW.stochasticExp K T = fun ω ↦ Real.exp (f ω) := by
      ext ω; exact hW.stochasticExp_apply K T ω
    rw [heq]
    exact (Real.continuous_exp.measurable.comp hf_meas).aemeasurable
  have hPQ : P ≪ Q :=
    absolutelyContinuous_girsanovMeasure hZ_meas (.of_forall fun ω ↦ hW.stochasticExp_pos K T ω)
  have hQ_dens : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (f ω))) := by
    dsimp only [Q]; rw [girsanovMeasure_def]
    congr 1; ext ω; rw [hW.stochasticExp_apply K T ω]
  have hllr_QP : llr Q P =ᵐ[P] f := by
    rw [hQ_dens]
    exact llr_withDensity_exp hf_meas.aemeasurable
  have hllr_PQ_add : llr P Q + llr Q P =ᵐ[P] llr P P :=
    llr_add_llr hPQ Measure.AbsolutelyContinuous.rfl
  have hK_int_indist : hW.localItoIntegral K ≡ᵐ[P] fun t ω ↦ -hW.itoIntegral H t ω := by
    have h1 := hW.localItoIntegral_neg_indist hc hH.locallyBrownianIntegrable
    have h2 := hW.localItoIntegral_eq_itoIntegral_indist hc hH
    filter_upwards [h1, h2] with ω h1ω h2ω t
    have hK_eq : K = -H := rfl
    rw [hK_eq, h1ω t, Pi.neg_apply, Pi.neg_apply, h2ω t]
  have hK_qv : itoQuadVar K T = itoQuadVar H T := by
    have hK_eq : K = fun t ω ↦ (-1 : ℝ) * H t ω := by ext t ω; simp [K]
    rw [hK_eq]
    ext ω
    have h1 := congr_fun (congr_fun (itoQuadVar_const_mul (-1 : ℝ) H) T) ω
    simpa only [neg_one_sq, one_mul] using h1
  have hllr_PQ : llr P Q =ᵐ[P] fun ω ↦ hW.itoIntegral H T ω + (1 / 2 : ℝ) * itoQuadVar H T ω := by
    filter_upwards [hllr_PQ_add, llr_self P, hllr_QP, hK_int_indist.ae_eq_eval T]
      with ω hadd hself hQP hI
    have h1 : llr P Q ω + llr Q P ω = 0 := by simpa [Pi.zero_apply] using hadd.trans hself
    rw [hQP] at h1
    dsimp only [f] at h1
    rw [hI, hK_qv] at h1
    linarith
  have hI_int : Integrable (hW.itoIntegral H T) P :=
    (hW.memLp_itoIntegral hc hH T).integrable one_le_two
  have hqv_int : Integrable (itoQuadVar H T) P :=
    (hW.isPredictableQuadVar_itoIntegral hc hH).integrable T
  have hllr_int : Integrable (llr P Q) P :=
    (hI_int.add (hqv_int.const_mul _)).congr hllr_PQ.symm
  have hllr_integral : ∫ ω, llr P Q ω ∂P = (1 / 2 : ℝ) * ∫ ω, itoQuadVar H T ω ∂P := by
    rw [integral_congr_ae hllr_PQ, integral_add hI_int (hqv_int.const_mul _),
      hW.integral_itoIntegral_eq_zero hc hH T, zero_add, integral_const_mul]
  rw [InformationTheory.klDiv_of_ac_of_integrable hPQ hllr_int, hllr_integral]
  simp [Measure.real_def]

/-- **Multidimensional Girsanov Kullback–Leibler divergence identity**: for an independent family
of continuous filtered Brownian motions `hB` under `P`, `BrownianIntegrable` coordinate integrands
`H i`, and horizon `T : ℝ≥0`, if
`Q := girsanovMeasure P (indepStochasticExp hB (fun i t ω ↦ -H i t ω)) T` is a probability measure,
then `klDiv P Q = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, multiItoQuadVar H T ω ∂P)`. -/
theorem klDiv_indepGirsanov_eq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0)
    [hQ : IsProbabilityMeasure
      (girsanovMeasure P (indepStochasticExp hB (fun i t ω ↦ -H i t ω)) T)] :
    InformationTheory.klDiv P
        (girsanovMeasure P (indepStochasticExp hB (fun i t ω ↦ -H i t ω)) T) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, multiItoQuadVar H T ω ∂P) := by
  let K : ι → ℝ≥0 → Ω → ℝ := fun i t ω ↦ -H i t ω
  let Q : Measure Ω := girsanovMeasure P (indepStochasticExp hB K) T
  have hK_bi : ∀ i, BrownianIntegrable ℱ P (K i) := fun i ↦ by
    simpa only [K, neg_one_mul] using (hH i).const_mul (-1)
  let f : Ω → ℝ := fun ω ↦
    multiLocalItoIntegral hB K T ω - (1 / 2 : ℝ) * multiItoQuadVar K T ω
  have hf_meas : Measurable f := by
    have hI_meas : Measurable (multiLocalItoIntegral hB K T) :=
      ((hB.isStronglyPredictable_multiLocalItoIntegral K).stronglyAdapted T).mono (ℱ.le T)
        |>.measurable
    have hQ_meas : Measurable (multiItoQuadVar K T) :=
      ((isStronglyPredictable_multiItoQuadVar
        fun i ↦ (hK_bi i).isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T) |>.measurable
    exact hI_meas.sub (hQ_meas.const_mul _)
  have hZ_meas : AEMeasurable (indepStochasticExp hB K T) P := by
    have heq : indepStochasticExp hB K T = fun ω ↦ Real.exp (f ω) := by
      ext ω; exact indepStochasticExp_eq_exp_multiLocalItoIntegral hB K T ω
    rw [heq]
    exact (Real.continuous_exp.measurable.comp hf_meas).aemeasurable
  have hPQ : P ≪ Q :=
    absolutelyContinuous_girsanovMeasure hZ_meas
      (.of_forall fun ω ↦ indepStochasticExp_pos hB K T ω)
  have hQ_dens : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (f ω))) := by
    dsimp only [Q]; rw [girsanovMeasure_def]
    congr 1; ext ω; rw [indepStochasticExp_eq_exp_multiLocalItoIntegral hB K T ω]
  have hllr_QP : llr Q P =ᵐ[P] f := by
    rw [hQ_dens]
    exact llr_withDensity_exp hf_meas.aemeasurable
  have hllr_PQ_add : llr P Q + llr Q P =ᵐ[P] llr P P :=
    llr_add_llr hPQ Measure.AbsolutelyContinuous.rfl
  have hK_int_indist : multiLocalItoIntegral hB K ≡ᵐ[P] fun t ω ↦ -indepMultiIto hB H t ω := by
    have h1 := hB.multiLocalItoIntegral_const_mul_indist hc (-1)
      (fun i ↦ (hH i).locallyBrownianIntegrable)
    have h2 := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hH
    have hK_eq : K = fun i t ω ↦ (-1 : ℝ) * H i t ω := by ext i t ω; simp [K]
    filter_upwards [h1, h2] with ω h1ω h2ω t
    rw [hK_eq, h1ω t, h2ω t]
    ring
  have hK_qv : multiItoQuadVar K T = multiItoQuadVar H T := by
    have hK_eq : K = fun i t ω ↦ (-1 : ℝ) * H i t ω := by ext i t ω; simp [K]
    rw [hK_eq]
    ext ω
    have h1 := congr_fun (congr_fun (multiItoQuadVar_const_mul (-1 : ℝ) H) T) ω
    simpa only [neg_one_sq, one_mul] using h1
  have hllr_PQ : llr P Q =ᵐ[P] fun ω ↦
      indepMultiIto hB H T ω + (1 / 2 : ℝ) * multiItoQuadVar H T ω := by
    filter_upwards [hllr_PQ_add, llr_self P, hllr_QP, hK_int_indist.ae_eq_eval T]
      with ω hadd hself hQP hI
    have h1 : llr P Q ω + llr Q P ω = 0 := by simpa [Pi.zero_apply] using hadd.trans hself
    rw [hQP] at h1
    dsimp only [f] at h1
    rw [hI, hK_qv] at h1
    linarith
  have hI_int : Integrable (indepMultiIto hB H T) P :=
    (hB.memLp_indepMultiIto hc hH T).integrable one_le_two
  have hqv_int : Integrable (multiItoQuadVar H T) P :=
    hB.integrable_multiItoQuadVar hc hH T
  have hllr_int : Integrable (llr P Q) P :=
    (hI_int.add (hqv_int.const_mul _)).congr hllr_PQ.symm
  have hllr_integral : ∫ ω, llr P Q ω ∂P = (1 / 2 : ℝ) * ∫ ω, multiItoQuadVar H T ω ∂P := by
    rw [integral_congr_ae hllr_PQ, integral_add hI_int (hqv_int.const_mul _),
      hB.integral_indepMultiIto_eq_zero hc hH T, zero_add, integral_const_mul]
  rw [InformationTheory.klDiv_of_ac_of_integrable hPQ hllr_int, hllr_integral]
  simp [Measure.real_def]

end GirsanovKL

/-! ### Section 2: Stopped stochastic exponential supermartingale bound -/

section StoppedSupermartingale

private lemma stoppedProcess_nnreal_apply {Ω E : Type*} (X : ℝ≥0 → Ω → E) (τ : Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun ω' ↦ (τ ω' : WithTop ℝ≥0)) t ω = X (min t (τ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]

private lemma stronglyMeasurable_eval_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    StronglyMeasurable (fun ω ↦ X (τ ω) ω) := by
  have hprog : IsStronglyProgressive ℱ X := hX.isStronglyProgressive
  have hsm (N : ℕ) : StronglyMeasurable (fun ω ↦ X (min (N : ℝ≥0) (τ ω)) ω) := by
    have heq : (fun ω ↦ X (min (N : ℝ≥0) (τ ω)) ω) =
        stoppedProcess X (fun ω ↦ (τ ω : WithTop ℝ≥0)) (N : ℝ≥0) := by
      ext ω; exact (stoppedProcess_nnreal_apply X τ (N : ℝ≥0) ω).symm
    rw [heq]
    exact hprog.stronglyMeasurable_stoppedProcess hτ (N : ℝ≥0)
  refine stronglyMeasurable_of_tendsto atTop hsm (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (τ ω)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
  have hle : τ ω ≤ (N : ℝ≥0) := hN₀.trans (Nat.cast_le.mpr hN)
  dsimp only
  rw [min_eq_right hle]

/-- **Stopped stochastic exponential Lebesgue integral bound**: for any `LocallyBrownianIntegrable`
integrand family `H` and finite `ℱ`-stopping time `τ : Ω → ℝ≥0`, the stopped Doléans–Dade
exponential satisfies `∫⁻ ω, ENNReal.ofReal (indepStochasticExp hB H (τ ω) ω) ∂P ≤ 1`. -/
theorem lintegral_indepStochasticExp_stopped_le_one {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∫⁻ ω, ENNReal.ofReal (indepStochasticExp hB H (τ ω) ω) ∂P ≤ 1 := by
  let τ' : Ω → WithTop ℝ≥0 := fun ω ↦ (τ ω : WithTop ℝ≥0)
  let Hτ : ι → ℝ≥0 → Ω → ℝ :=
    fun i (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ' ω then H i t ω else 0
  have hHτ : ∀ i, LocallyBrownianIntegrable ℱ P (Hτ i) := fun i ↦ (hH i).ite_le hτ
  have hstop_indist := stoppedProcess_indepStochasticExp_indist hB hc hH hτ
  have hle_N (N : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (indepStochasticExp hB H (min (N : ℝ≥0) (τ ω)) ω) ∂P ≤ 1 := by
    have hae : (fun ω ↦ ENNReal.ofReal (indepStochasticExp hB H (min (N : ℝ≥0) (τ ω)) ω)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (indepStochasticExp hB Hτ (N : ℝ≥0) ω) := by
      filter_upwards [hstop_indist.ae_eq_eval (N : ℝ≥0)] with ω hω
      rw [← stoppedProcess_nnreal_apply (indepStochasticExp hB H) τ (N : ℝ≥0) ω, hω]
    rw [lintegral_congr_ae hae]
    have hint : Integrable (indepStochasticExp hB Hτ (N : ℝ≥0)) P :=
      (hB.supermartingale_indepStochasticExp hc hHτ).integrable (N : ℝ≥0)
    have hnn : 0 ≤ᵐ[P] indepStochasticExp hB Hτ (N : ℝ≥0) :=
      .of_forall fun ω ↦ indepStochasticExp_nonneg hB Hτ (N : ℝ≥0) ω
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    calc ENNReal.ofReal (∫ ω, indepStochasticExp hB Hτ (N : ℝ≥0) ω ∂P)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal
          (hB.integral_indepStochasticExp_le_one hc hHτ (N : ℝ≥0))
      _ = 1 := ENNReal.ofReal_one
  let f : ℕ → Ω → ℝ≥0∞ := fun N ω ↦
    ENNReal.ofReal (indepStochasticExp hB H (min (N : ℝ≥0) (τ ω)) ω)
  have hf_meas (N : ℕ) : AEMeasurable (f N) P := by
    have hae : (fun ω ↦ indepStochasticExp hB H (min (N : ℝ≥0) (τ ω)) ω) =ᵐ[P]
        indepStochasticExp hB Hτ (N : ℝ≥0) := by
      filter_upwards [hstop_indist.ae_eq_eval (N : ℝ≥0)] with ω hω
      rw [← stoppedProcess_nnreal_apply (indepStochasticExp hB H) τ (N : ℝ≥0) ω, hω]
    have hsm : StronglyMeasurable (indepStochasticExp hB Hτ (N : ℝ≥0)) :=
      ((isStronglyPredictable_indepStochasticExp hB
        fun i ↦ (hHτ i).isStronglyPredictable).stronglyAdapted (N : ℝ≥0)).mono (ℱ.le (N : ℝ≥0))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (hsm.aestronglyMeasurable.aemeasurable.congr hae.symm)
  have hlim (ω : Ω) :
      ENNReal.ofReal (indepStochasticExp hB H (τ ω) ω) = Filter.liminf (fun N ↦ f N ω) atTop := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (τ ω)
    have hconst : ∀ᶠ N in atTop, f N ω = ENNReal.ofReal (indepStochasticExp hB H (τ ω) ω) :=
      eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
        simp only [f, min_eq_right (hN₀.trans (Nat.cast_le.mpr hN))]⟩
    exact (Filter.liminf_congr hconst |>.trans (Filter.liminf_const _)).symm
  calc ∫⁻ ω, ENNReal.ofReal (indepStochasticExp hB H (τ ω) ω) ∂P
      = ∫⁻ ω, Filter.liminf (fun N ↦ f N ω) atTop ∂P := lintegral_congr hlim
    _ ≤ Filter.liminf (fun N ↦ ∫⁻ ω, f N ω ∂P) atTop := lintegral_liminf_le' hf_meas
    _ ≤ 1 := Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨N, hN⟩ := hb.exists
        exact hN.trans (hle_N N)

/-- **Integrability of stopped stochastic exponential**: for any `LocallyBrownianIntegrable`
integrand family `H` and finite `ℱ`-stopping time `τ : Ω → ℝ≥0`, `indepStochasticExp hB H (τ ω) ω`
is `P`-integrable. -/
theorem integrable_indepStochasticExp_stopped {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Integrable (fun ω ↦ indepStochasticExp hB H (τ ω) ω) P := by
  have hsm : StronglyMeasurable (fun ω ↦ indepStochasticExp hB H (τ ω) ω) :=
    stronglyMeasurable_eval_stoppingTime
      (isStronglyPredictable_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable) hτ
  refine ⟨hsm.aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖indepStochasticExp hB H (τ ω) ω‖ₑ ∂P < ⊤
  have heq (ω : Ω) : ‖indepStochasticExp hB H (τ ω) ω‖ₑ =
      ENNReal.ofReal (indepStochasticExp hB H (τ ω) ω) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (indepStochasticExp_nonneg hB H (τ ω) ω)]
  simp_rw [heq]
  exact (lintegral_indepStochasticExp_stopped_le_one hB hc hH hτ).trans_lt ENNReal.one_lt_top

/-- **Expectation bound for stopped stochastic exponential**: for any `LocallyBrownianIntegrable`
integrand family `H` and finite `ℱ`-stopping time `τ : Ω → ℝ≥0`,
`∫ ω, indepStochasticExp hB H (τ ω) ω ∂P ≤ 1`. -/
theorem integral_indepStochasticExp_stopped_le_one {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∫ ω, indepStochasticExp hB H (τ ω) ω ∂P ≤ 1 := by
  have hint := integrable_indepStochasticExp_stopped hB hc hH hτ
  have hnn : 0 ≤ᵐ[P] fun ω ↦ indepStochasticExp hB H (τ ω) ω :=
    .of_forall fun ω ↦ indepStochasticExp_nonneg hB H (τ ω) ω
  have hle := lintegral_indepStochasticExp_stopped_le_one hB hc hH hτ
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← ENNReal.ofReal_one] at hle
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

end StoppedSupermartingale

/-! ### Section 3: Fréchet differentiation of stopped Girsanov expectations -/

section FrechetDifferentiation

/-- Elementary second-order Taylor remainder bound for `Real.exp`:
`|Real.exp u - 1 - u| ≤ (1 / 2) * u ^ 2 * Real.exp |u|` for every `u : ℝ`. -/
private lemma abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * u * Real.exp (t * u) + Real.exp (t * u)
  let g' : ℝ → ℝ := fun t ↦ (1 - t) * u ^ 2 * Real.exp (t * u)
  have hderiv (t : ℝ) : HasDerivAt g (g' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u) (-u) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const u
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * u)) (Real.exp (t * u) * u) t := by
      simpa using ((hasDerivAt_id' t).mul_const u).exp
    refine ((h1.mul h2).add h2).congr_deriv ?_
    dsimp only [g']; ring
  have hcont : Continuous g' := by dsimp only [g']; fun_prop
  have hid : Real.exp u - 1 - u = ∫ t in (0 : ℝ)..1, g' t := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 1)
    have hg1 : g 1 = Real.exp u := by simp [g]
    have hg0 : g 0 = 1 + u := by simp [g]; ring
    rw [hint, hg1, hg0]; ring
  rw [hid]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ (1 - t) * u ^ 2 * Real.exp |u| := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg u)) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg u))
    calc t * u ≤ |t * u| := le_abs_self _
      _ = t * |u| := by rw [abs_mul, abs_of_nonneg ht.1]
      _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg u)
      _ = |u| := one_mul _
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g')
    (a := 0) (b := 1) zero_le_one
  have hmono : ∫ t in (0 : ℝ)..1, ‖g' t‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * u ^ 2 * Real.exp |u| :=
    intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
      ((Continuous.intervalIntegrable (by fun_prop)) 0 1) hbound
  have hrhs : ∫ t in (0 : ℝ)..1, (1 - t) * u ^ 2 * Real.exp |u| =
      (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := by
    rw [intervalIntegral.integral_mul_const]
    have h1t : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
      have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
        _root_.integral_id]
      norm_num
    rw [intervalIntegral.integral_mul_const, h1t]
  rw [← Real.norm_eq_abs]
  exact hnorm.trans (hmono.trans_eq hrhs)

private lemma multiLocalItoIntegral_add_indist {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} {H K : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) :
    multiLocalItoIntegral hB (fun i t ω ↦ H i t ω + K i t ω) ≡ᵐ[P]
      fun t ω ↦ multiLocalItoIntegral hB H t ω + multiLocalItoIntegral hB K t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_add_indist (hc i) (hH i) (hK i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

private lemma integrable_exp_mul_stopped_multiLocalItoIntegral
    {V ι Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {lam₀ : ℝ} (hτ_exp : Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    {H : V → ι → ℝ≥0 → Ω → ℝ}
    (hH_smul : ∀ (c : ℝ) v i t ω, H (c • v) i t ω = c * H v i t ω)
    (hH_loc : ∀ v i, LocallyBrownianIntegrable ℱ P (H v i))
    {C₁ : ℝ} (hqv : ∀ v, ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ))
    {v : V} {c : ℝ} (hc_le : 2 * c ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2 ≤ lam₀) :
    Integrable (fun ω ↦ Real.exp (c * multiLocalItoIntegral hB (H v) (τ ω) ω)) P ∧
      ∫ ω, Real.exp (c * multiLocalItoIntegral hB (H v) (τ ω) ω) ∂P ≤
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∫ ω, Real.exp (lam₀ * (τ ω : ℝ)) ∂P := by
  let M : V → Ω → ℝ := fun w ω ↦ multiLocalItoIntegral hB (H w) (τ ω) ω
  let Q : V → Ω → ℝ := fun w ω ↦ multiItoQuadVar (H w) (τ ω) ω
  let Z : V → Ω → ℝ := fun w ω ↦ indepStochasticExp hB (H w) (τ ω) ω
  have hM_sm : StronglyMeasurable (M v) :=
    stronglyMeasurable_eval_stoppingTime (hB.isStronglyPredictable_multiLocalItoIntegral (H v)) hτ
  have hM_smul : M ((2 * c) • v) =ᵐ[P] fun ω ↦ (2 * c) * M v ω := by
    have hsmul := hB.multiLocalItoIntegral_const_mul_indist hc (2 * c) (hH_loc v)
    have hH_eq : H ((2 * c) • v) = fun i t ω ↦ (2 * c) * H v i t ω := by
      ext i t ω; exact hH_smul (2 * c) v i t ω
    filter_upwards [hsmul] with ω hω
    dsimp only [M]; rw [hH_eq]; exact hω (τ ω)
  have hQ_smul (ω : Ω) : Q ((2 * c) • v) ω = (2 * c) ^ 2 * Q v ω := by
    have hH_eq : H ((2 * c) • v) = fun i t ω' ↦ (2 * c) * H v i t ω' := by
      ext i t ω'; exact hH_smul (2 * c) v i t ω'
    dsimp only [Q]; rw [hH_eq]
    exact congr_fun (congr_fun (multiItoQuadVar_const_mul (2 * c) (H v)) (τ ω)) ω
  have hpt : ∀ᵐ ω ∂P,
      Real.exp (c * M v ω) ≤ (1 / 2 : ℝ) * Z ((2 * c) • v) ω +
        (1 / 2 : ℝ) * Real.exp (lam₀ * (τ ω : ℝ)) := by
    filter_upwards [hM_smul, hqv v] with ω hMω hQω
    have hZeq : Z ((2 * c) • v) ω = Real.exp (2 * c * M v ω - 2 * c ^ 2 * Q v ω) := by
      dsimp only [Z]; rw [indepStochasticExp_eq_exp_multiLocalItoIntegral]
      change Real.exp (M ((2 * c) • v) ω - (1 / 2) * Q ((2 * c) • v) ω) = _
      rw [hMω, hQ_smul]; congr 1; ring
    have hexp_split : Real.exp (c * M v ω) =
        Real.exp ((1 / 2 : ℝ) * (2 * c * M v ω - 2 * c ^ 2 * Q v ω)) *
          Real.exp ((1 / 2 : ℝ) * (2 * c ^ 2 * Q v ω)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hamgm := two_mul_le_add_sq
      (Real.exp ((1 / 2 : ℝ) * (2 * c * M v ω - 2 * c ^ 2 * Q v ω)))
      (Real.exp ((1 / 2 : ℝ) * (2 * c ^ 2 * Q v ω)))
    have hsq1 : Real.exp ((1 / 2 : ℝ) * (2 * c * M v ω - 2 * c ^ 2 * Q v ω)) ^ 2 =
        Z ((2 * c) • v) ω := by
      rw [← Real.exp_nat_mul, hZeq]; congr 1; push_cast; ring
    have hsq2 : Real.exp ((1 / 2 : ℝ) * (2 * c ^ 2 * Q v ω)) ^ 2 =
        Real.exp (2 * c ^ 2 * Q v ω) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hle1 : Real.exp (c * M v ω) ≤
        (1 / 2 : ℝ) * Z ((2 * c) • v) ω + (1 / 2 : ℝ) * Real.exp (2 * c ^ 2 * Q v ω) := by
      rw [hexp_split]; linarith [hamgm, hsq1, hsq2]
    have hQ_exp : Real.exp (2 * c ^ 2 * Q v ω) ≤ Real.exp (lam₀ * (τ ω : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc 2 * c ^ 2 * Q v ω
          ≤ 2 * c ^ 2 * (C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ)) :=
            mul_le_mul_of_nonneg_left hQω (by positivity)
        _ = (2 * c ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2) * (τ ω : ℝ) := by ring
        _ ≤ lam₀ * (τ ω : ℝ) := mul_le_mul_of_nonneg_right hc_le (τ ω).coe_nonneg
    linarith
  have hZ_int : Integrable (Z ((2 * c) • v)) P :=
    integrable_indepStochasticExp_stopped hB hc (fun i ↦ hH_loc ((2 * c) • v) i) hτ
  have hZ_le : ∫ ω, Z ((2 * c) • v) ω ∂P ≤ 1 :=
    integral_indepStochasticExp_stopped_le_one hB hc (fun i ↦ hH_loc ((2 * c) • v) i) hτ
  have hrhs_int : Integrable
      (fun ω ↦ (1 / 2 : ℝ) * Z ((2 * c) • v) ω + (1 / 2 : ℝ) * Real.exp (lam₀ * (τ ω : ℝ))) P :=
    (hZ_int.const_mul _).add (hτ_exp.const_mul _)
  have hlhs_int : Integrable (fun ω ↦ Real.exp (c * M v ω)) P :=
    hrhs_int.mono'
      (Real.continuous_exp.comp_stronglyMeasurable (hM_sm.const_mul c)).aestronglyMeasurable
      (hpt.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]; exact hω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, Real.exp (c * M v ω) ∂P
      ≤ ∫ ω, ((1 / 2 : ℝ) * Z ((2 * c) • v) ω + (1 / 2 : ℝ) * Real.exp (lam₀ * (τ ω : ℝ))) ∂P :=
        integral_mono_ae hlhs_int hrhs_int hpt
    _ = (1 / 2 : ℝ) * ∫ ω, Z ((2 * c) • v) ω ∂P +
          (1 / 2 : ℝ) * ∫ ω, Real.exp (lam₀ * (τ ω : ℝ)) ∂P := by
        rw [integral_add (hZ_int.const_mul _) (hτ_exp.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∫ ω, Real.exp (lam₀ * (τ ω : ℝ)) ∂P := by linarith

private lemma integrable_exp_abs_mul_stopped_multiLocalItoIntegral
    {V ι Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {lam₀ : ℝ} (hτ_exp : Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    {H : V → ι → ℝ≥0 → Ω → ℝ}
    (hH_smul : ∀ (c : ℝ) v i t ω, H (c • v) i t ω = c * H v i t ω)
    (hH_loc : ∀ v i, LocallyBrownianIntegrable ℱ P (H v i))
    {C₁ : ℝ} (hqv : ∀ v, ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ))
    {v : V} {c : ℝ} (hc_le : 2 * c ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2 ≤ lam₀) :
    Integrable (fun ω ↦ Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|)) P ∧
      ∫ ω, Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) ∂P ≤
        1 + ∫ ω, Real.exp (lam₀ * (τ ω : ℝ)) ∂P := by
  have hpos := integrable_exp_mul_stopped_multiLocalItoIntegral hB hc hτ hτ_exp hH_smul hH_loc hqv
    hc_le
  have hneg := integrable_exp_mul_stopped_multiLocalItoIntegral hB hc hτ hτ_exp hH_smul hH_loc hqv
    (c := -c) (by simpa only [neg_sq] using hc_le)
  have hM_sm : StronglyMeasurable (fun ω ↦ multiLocalItoIntegral hB (H v) (τ ω) ω) :=
    stronglyMeasurable_eval_stoppingTime (hB.isStronglyPredictable_multiLocalItoIntegral (H v)) hτ
  have hpt (ω : Ω) :
      Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) ≤
        Real.exp (c * multiLocalItoIntegral hB (H v) (τ ω) ω) +
          Real.exp (-c * multiLocalItoIntegral hB (H v) (τ ω) ω) := by
    rw [← abs_mul]
    rcases abs_choice (c * multiLocalItoIntegral hB (H v) (τ ω) ω) with h | h
    · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [h, neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hrhs_int := hpos.1.add hneg.1
  have hlhs_int :
      Integrable (fun ω ↦ Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|)) P :=
    hrhs_int.mono' (Real.continuous_exp.comp_stronglyMeasurable
      (hM_sm.norm.const_mul |c|)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) ∂P
      ≤ ∫ ω, (Real.exp (c * multiLocalItoIntegral hB (H v) (τ ω) ω) +
          Real.exp (-c * multiLocalItoIntegral hB (H v) (τ ω) ω)) ∂P :=
        integral_mono hlhs_int hrhs_int hpt
    _ = ∫ ω, Real.exp (c * multiLocalItoIntegral hB (H v) (τ ω) ω) ∂P +
          ∫ ω, Real.exp (-c * multiLocalItoIntegral hB (H v) (τ ω) ω) ∂P :=
        integral_add hpos.1 hneg.1
    _ ≤ 1 + ∫ ω, Real.exp (lam₀ * (τ ω : ℝ)) ∂P := by linarith [hpos.2, hneg.2]

private lemma integrable_pow_even_stopped_multiLocalItoIntegral
    {V ι Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hτ_exp : Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    {H : V → ι → ℝ≥0 → Ω → ℝ}
    (hH_smul : ∀ (c : ℝ) v i t ω, H (c • v) i t ω = c * H v i t ω)
    (hH_loc : ∀ v i, LocallyBrownianIntegrable ℱ P (H v i))
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hqv : ∀ v, ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ))
    (v : V) (k : ℕ) :
    let γ := Real.sqrt (lam₀ / (2 * C₁ ^ 2))
    let E₀ := ∫ ω, Real.exp (lam₀ * (τ ω : ℝ)) ∂P
    Integrable (fun ω ↦ (multiLocalItoIntegral hB (H v) (τ ω) ω) ^ (2 * k)) P ∧
      ∫ ω, (multiLocalItoIntegral hB (H v) (τ ω) ω) ^ (2 * k) ∂P ≤
        ((Nat.factorial (2 * k) : ℝ) / γ ^ (2 * k)) * (1 + E₀) * ‖v‖ ^ (2 * k) := by
  intro γ E₀
  have hM_sm : StronglyMeasurable (fun ω ↦ multiLocalItoIntegral hB (H v) (τ ω) ω) :=
    stronglyMeasurable_eval_stoppingTime (hB.isStronglyPredictable_multiLocalItoIntegral (H v)) hτ
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos hlam₀ (by positivity))
  have hγ_sq : 2 * γ ^ 2 * C₁ ^ 2 = lam₀ := by
    have hnn : 0 ≤ lam₀ / (2 * C₁ ^ 2) := (div_pos hlam₀ (by positivity)).le
    calc 2 * γ ^ 2 * C₁ ^ 2 = 2 * (lam₀ / (2 * C₁ ^ 2)) * C₁ ^ 2 := by rw [Real.sq_sqrt hnn]
      _ = lam₀ := by field_simp
  by_cases hv : v = 0
  · subst hv
    have hH0 : H 0 = 0 := by
      ext i t ω; simpa using hH_smul 0 0 i t ω
    have hae0 : (fun ω ↦ multiLocalItoIntegral hB (H 0) (τ ω) ω) =ᵐ[P] 0 := by
      have hmul := hB.multiLocalItoIntegral_const_mul_indist hc 0 (hH_loc 0)
      filter_upwards [hmul] with ω hω
      have h0_eq : (fun i t ω' ↦ (0 : ℝ) * H 0 i t ω') = H 0 := by
        ext i t' ω'; simp [hH0]
      rw [← h0_eq]; simpa using hω (τ ω)
    have hpow0 : (fun ω ↦ (multiLocalItoIntegral hB (H 0) (τ ω) ω) ^ (2 * k)) =ᵐ[P]
        fun _ ↦ if k = 0 then (1 : ℝ) else 0 := by
      filter_upwards [hae0] with ω hω
      rw [hω]
      rcases eq_or_ne k 0 with rfl | hk <;> simp [*, zero_pow]
    refine ⟨(integrable_const _).congr hpow0.symm, ?_⟩
    rw [integral_congr_ae hpow0, integral_const, smul_eq_mul]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    rcases eq_or_ne k 0 with rfl | hk
    · have hE₀ : 0 ≤ E₀ := integral_nonneg fun ω ↦ (Real.exp_pos _).le
      simp only [↓reduceIte, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one, norm_zero]
      linarith
    · simp [hk, zero_pow (mul_ne_zero two_ne_zero hk)]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℝ := γ / ‖v‖
    have hc_le : 2 * c ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2 ≤ lam₀ := by
      have heq : 2 * c ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2 = 2 * γ ^ 2 * C₁ ^ 2 := by
        dsimp only [c]; field_simp
      rw [heq, hγ_sq]
    have hexp := integrable_exp_abs_mul_stopped_multiLocalItoIntegral hB hc hτ hτ_exp
      hH_smul hH_loc hqv hc_le
    have hc_pos : 0 < c := div_pos hγ_pos hv_pos
    have hpt (ω : Ω) : (multiLocalItoIntegral hB (H v) (τ ω) ω) ^ (2 * k) ≤
        ((Nat.factorial (2 * k) : ℝ) / γ ^ (2 * k)) * ‖v‖ ^ (2 * k) *
          Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) := by
      have hx : 0 ≤ |c| * |multiLocalItoIntegral hB (H v) (τ ω) ω| := by positivity
      have hpow := Real.pow_div_factorial_le_exp _ hx (2 * k)
      have hfact_pos : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := by positivity
      have heq_pow : (multiLocalItoIntegral hB (H v) (τ ω) ω) ^ (2 * k) =
          |multiLocalItoIntegral hB (H v) (τ ω) ω| ^ (2 * k) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [heq_pow]
      have h1 : (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) ^ (2 * k) ≤
          (Nat.factorial (2 * k) : ℝ) *
            Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) :=
        ((div_le_iff₀ hfact_pos).mp hpow).trans_eq (mul_comm _ _)
      rw [mul_pow, abs_of_pos hc_pos, div_pow] at h1
      have h3 : 0 < γ ^ (2 * k) / ‖v‖ ^ (2 * k) := div_pos (pow_pos hγ_pos _) (pow_pos hv_pos _)
      exact ((le_div_iff₀' h3).mpr h1).trans_eq (by rw [abs_of_pos hc_pos]; field_simp)
    have hrhs_int :
        Integrable (fun ω ↦ ((Nat.factorial (2 * k) : ℝ) / γ ^ (2 * k)) * ‖v‖ ^ (2 * k) *
          Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|)) P :=
      hexp.1.const_mul _
    have hlhs_int : Integrable (fun ω ↦ (multiLocalItoIntegral hB (H v) (τ ω) ω) ^ (2 * k)) P :=
      hrhs_int.mono' (hM_sm.pow (2 * k)).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]
        exact hpt ω)
    refine ⟨hlhs_int, ?_⟩
    calc ∫ ω, (multiLocalItoIntegral hB (H v) (τ ω) ω) ^ (2 * k) ∂P
        ≤ ∫ ω, ((Nat.factorial (2 * k) : ℝ) / γ ^ (2 * k)) * ‖v‖ ^ (2 * k) *
            Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) ∂P :=
          integral_mono hlhs_int hrhs_int hpt
      _ = ((Nat.factorial (2 * k) : ℝ) / γ ^ (2 * k)) * ‖v‖ ^ (2 * k) *
            ∫ ω, Real.exp (|c| * |multiLocalItoIntegral hB (H v) (τ ω) ω|) ∂P :=
          integral_const_mul _ _
      _ ≤ ((Nat.factorial (2 * k) : ℝ) / γ ^ (2 * k)) * ‖v‖ ^ (2 * k) * (1 + E₀) := by
          gcongr; exact hexp.2
      _ = ((Nat.factorial (2 * k) : ℝ) / γ ^ (2 * k)) * (1 + E₀) * ‖v‖ ^ (2 * k) := by ring

private lemma integrable_tau_pow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hτ_exp : Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    (n : ℕ) :
    Integrable (fun ω ↦ (τ ω : ℝ) ^ n) P := by
  have hτ_meas : Measurable τ := by
    refine measurable_of_Iic fun t ↦ ?_
    have heq : τ ⁻¹' Set.Iic t = {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
      ext ω; exact (WithTop.coe_le_coe (α := ℝ≥0)).symm
    rw [heq]; exact ℱ.le t _ (hτ t)
  have hτ_sm : StronglyMeasurable (fun ω ↦ (τ ω : ℝ)) :=
    (NNReal.continuous_coe.measurable.comp hτ_meas).stronglyMeasurable
  have hpt (ω : Ω) : (τ ω : ℝ) ^ n ≤
      ((Nat.factorial n : ℝ) / lam₀ ^ n) * Real.exp (lam₀ * (τ ω : ℝ)) := by
    have hpow := Real.pow_div_factorial_le_exp _ (mul_nonneg hlam₀.le (τ ω).coe_nonneg) n
    have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have h1 := (div_le_iff₀ hfact_pos).mp hpow
    rw [mul_pow] at h1
    have hlam_pos : 0 < lam₀ ^ n := pow_pos hlam₀ n
    have h2 : (τ ω : ℝ) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp (lam₀ * (τ ω : ℝ)) / lam₀ ^ n := by
      rw [le_div_iff₀ hlam_pos]; linarith
    linarith [show (Nat.factorial n : ℝ) * Real.exp (lam₀ * (τ ω : ℝ)) / lam₀ ^ n =
      ((Nat.factorial n : ℝ) / lam₀ ^ n) * Real.exp (lam₀ * (τ ω : ℝ)) by ring]
  exact (hτ_exp.const_mul _).mono' (hτ_sm.pow n).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (τ ω).coe_nonneg n)]; exact hpt ω)

private lemma integrable_quadVar_pow
    {V ι Ω : Type*} [NormedAddCommGroup V] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hτ_exp : Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    {H : V → ι → ℝ≥0 → Ω → ℝ}
    (hH_loc : ∀ v i, LocallyBrownianIntegrable ℱ P (H v i))
    {C₁ : ℝ} (hqv : ∀ v, ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ))
    (v : V) (n : ℕ) :
    Integrable (fun ω ↦ (multiItoQuadVar (H v) (τ ω) ω) ^ n) P ∧
      ∫ ω, (multiItoQuadVar (H v) (τ ω) ω) ^ n ∂P ≤
        C₁ ^ (2 * n) * (∫ ω, (τ ω : ℝ) ^ n ∂P) * ‖v‖ ^ (2 * n) := by
  have hQ_sm : StronglyMeasurable (fun ω ↦ multiItoQuadVar (H v) (τ ω) ω) :=
    stronglyMeasurable_eval_stoppingTime
      (isStronglyPredictable_multiItoQuadVar fun i ↦ (hH_loc v i).isStronglyPredictable) hτ
  have hτ_int := integrable_tau_pow hτ hlam₀ hτ_exp n
  have hpt : ∀ᵐ ω ∂P, (multiItoQuadVar (H v) (τ ω) ω) ^ n ≤
      C₁ ^ (2 * n) * ‖v‖ ^ (2 * n) * (τ ω : ℝ) ^ n := by
    filter_upwards [hqv v] with ω hω
    calc (multiItoQuadVar (H v) (τ ω) ω) ^ n
        ≤ (C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ)) ^ n :=
          pow_le_pow_left₀ (multiItoQuadVar_nonneg (H v) (τ ω) ω) hω n
      _ = C₁ ^ (2 * n) * ‖v‖ ^ (2 * n) * (τ ω : ℝ) ^ n := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hrhs_int := hτ_int.const_mul (C₁ ^ (2 * n) * ‖v‖ ^ (2 * n))
  have hlhs_int : Integrable (fun ω ↦ (multiItoQuadVar (H v) (τ ω) ω) ^ n) P :=
    hrhs_int.mono' (hQ_sm.pow n).aestronglyMeasurable (hpt.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (multiItoQuadVar_nonneg (H v) (τ ω) ω) n)]
      exact hω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (multiItoQuadVar (H v) (τ ω) ω) ^ n ∂P
      ≤ ∫ ω, C₁ ^ (2 * n) * ‖v‖ ^ (2 * n) * (τ ω : ℝ) ^ n ∂P :=
        integral_mono_ae hlhs_int hrhs_int hpt
    _ = C₁ ^ (2 * n) * (∫ ω, (τ ω : ℝ) ^ n ∂P) * ‖v‖ ^ (2 * n) := by
        rw [integral_const_mul]; ring

private lemma exp_sub_one_sub_sq_le (m q : ℝ) (hq : 0 ≤ q) :
    (Real.exp (m - (1 / 2 : ℝ) * q) - 1 - m) ^ 2 ≤
      4 * ((m ^ 4 + q ^ 4) * Real.exp (2 * |m| + q)) + q ^ 2 := by
  let u : ℝ := m - (1 / 2 : ℝ) * q
  have htri : |Real.exp u - 1 - m| ≤ |Real.exp u - 1 - u| + (1 / 2 : ℝ) * q := by
    rw [show Real.exp u - 1 - m = (Real.exp u - 1 - u) - (1 / 2 : ℝ) * q by
      dsimp only [u]; ring]
    calc |(Real.exp u - 1 - u) - (1 / 2 : ℝ) * q|
        ≤ |Real.exp u - 1 - u| + |(1 / 2 : ℝ) * q| := abs_sub _ _
      _ = |Real.exp u - 1 - u| + (1 / 2 : ℝ) * q := by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) hq)]
  have htaylor := abs_exp_sub_one_sub_le u
  have hu_sq : u ^ 2 ≤ 2 * m ^ 2 + (1 / 2 : ℝ) * q ^ 2 := by
    dsimp only [u]; nlinarith [sq_nonneg (m + (1 / 2 : ℝ) * q)]
  let E_half : ℝ := Real.exp (|m| + (1 / 2 : ℝ) * q)
  have hE_half_sq : E_half ^ 2 = Real.exp (2 * |m| + q) := by
    dsimp only [E_half]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu_exp : Real.exp |u| ≤ E_half := by
    refine Real.exp_le_exp.mpr ?_
    dsimp only [u, E_half]
    calc |m - (1 / 2 : ℝ) * q|
        ≤ |m| + |(1 / 2 : ℝ) * q| := abs_sub _ _
      _ = |m| + (1 / 2 : ℝ) * q := by rw [abs_of_nonneg (mul_nonneg (by norm_num) hq)]
  have hbd1 : |Real.exp u - 1 - m| ≤ (m ^ 2 + q ^ 2) * E_half + (1 / 2 : ℝ) * q := by
    have hmul1 : (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| ≤ (m ^ 2 + q ^ 2) * E_half := by
      calc (1 / 2 : ℝ) * u ^ 2 * Real.exp |u|
          ≤ (1 / 2 : ℝ) * (2 * m ^ 2 + (1 / 2 : ℝ) * q ^ 2) * E_half := by gcongr
        _ ≤ (m ^ 2 + q ^ 2) * E_half := by
            have hQ2_nn : 0 ≤ q ^ 2 := sq_nonneg _
            have hE_nn : 0 ≤ E_half := (Real.exp_pos _).le
            nlinarith
    linarith
  have hsq_step : |Real.exp u - 1 - m| ^ 2 ≤
      2 * ((m ^ 2 + q ^ 2) * E_half) ^ 2 + 2 * ((1 / 2 : ℝ) * q) ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) hbd1 2).trans (by
      nlinarith [sq_nonneg ((m ^ 2 + q ^ 2) * E_half - (1 / 2 : ℝ) * q)])
  have hsq_mq : (m ^ 2 + q ^ 2) ^ 2 ≤ 2 * (m ^ 4 + q ^ 4) := by
    nlinarith [sq_nonneg (m ^ 2 - q ^ 2)]
  rw [sq_abs] at hsq_step
  have hE_nn : 0 ≤ Real.exp (2 * |m| + q) := (Real.exp_pos _).le
  have hQ2_nn : 0 ≤ q ^ 2 := sq_nonneg _
  have hmul_sq : ((m ^ 2 + q ^ 2) * E_half) ^ 2 =
      (m ^ 2 + q ^ 2) ^ 2 * Real.exp (2 * |m| + q) := by
    rw [mul_pow, hE_half_sq]
  nlinarith

/-- **Banach-space Fréchet derivative of stopped Girsanov expectations**:
Let `V` be a real normed space, `hB` an `ι`-dimensional independent continuous filtered Brownian
motion on a probability space `(Ω, ℱ, P)`, `τ : Ω → ℝ≥0` an `ℱ`-stopping time with an exponential
moment `∃ lam₀ > 0, Integrable (fun ω ↦ Real.exp (lam₀ * τ ω)) P`, `H : V → ι → ℝ≥0 → Ω → ℝ` a
linear family of `LocallyBrownianIntegrable` integrands satisfying the quadratic variation bound
`multiItoQuadVar (H v) (τ ω) ω ≤ C ^ 2 * ‖v‖ ^ 2 * τ ω` a.s., and `φ ∈ L²(P)`. Then there exists
a continuous linear functional `L : V →L[ℝ] ℝ` with
`∀ v, L v = ∫ ω, φ ω * multiLocalItoIntegral hB (H v) (τ ω) ω ∂P` such that
`v ↦ ∫ ω, φ ω * indepStochasticExp hB (H v) (τ ω) ω ∂P` has Fréchet derivative `L` at `0`. -/
theorem hasFDerivAt_integral_mul_indepStochasticExp
    {V ι Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτ_exp : ∃ lam₀ > 0, Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    {H : V → ι → ℝ≥0 → Ω → ℝ}
    (hH_add : ∀ v w i t ω, H (v + w) i t ω = H v i t ω + H w i t ω)
    (hH_smul : ∀ (c : ℝ) v i t ω, H (c • v) i t ω = c * H v i t ω)
    (hH_loc : ∀ v i, LocallyBrownianIntegrable ℱ P (H v i))
    {C : ℝ} (hC : 0 ≤ C)
    (hH_qv : ∀ v, ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ C ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ))
    {φ : Ω → ℝ} (hφ : MemLp φ 2 P) :
    ∃ L : V →L[ℝ] ℝ,
      (∀ v, L v = ∫ ω, φ ω * multiLocalItoIntegral hB (H v) (τ ω) ω ∂P) ∧
      HasFDerivAt (fun v : V ↦ ∫ ω, φ ω * indepStochasticExp hB (H v) (τ ω) ω ∂P) L 0 := by
  obtain ⟨lam₀, hlam₀, hτ_exp_int⟩ := hτ_exp
  let C₁ : ℝ := C + 1
  have hC₁ : 0 < C₁ := by linarith
  have hqv : ∀ v, ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ) := by
    intro v
    filter_upwards [hH_qv v] with ω hω
    refine hω.trans ?_
    have hCC₁ : C ^ 2 ≤ C₁ ^ 2 := by nlinarith
    gcongr
  let M : V → Ω → ℝ := fun v ω ↦ multiLocalItoIntegral hB (H v) (τ ω) ω
  let Q : V → Ω → ℝ := fun v ω ↦ multiItoQuadVar (H v) (τ ω) ω
  let Z : V → Ω → ℝ := fun v ω ↦ indepStochasticExp hB (H v) (τ ω) ω
  let γ : ℝ := Real.sqrt (lam₀ / (2 * C₁ ^ 2))
  let E₀ : ℝ := ∫ ω, Real.exp (lam₀ * (τ ω : ℝ)) ∂P
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun ω ↦ (Real.exp_pos _).le
  have hM_sm (v : V) : StronglyMeasurable (M v) :=
    stronglyMeasurable_eval_stoppingTime (hB.isStronglyPredictable_multiLocalItoIntegral (H v)) hτ
  have hQ_sm (v : V) : StronglyMeasurable (Q v) :=
    stronglyMeasurable_eval_stoppingTime
      (isStronglyPredictable_multiItoQuadVar fun i ↦ (hH_loc v i).isStronglyPredictable) hτ
  have hZ_sm (v : V) : StronglyMeasurable (Z v) :=
    stronglyMeasurable_eval_stoppingTime
      (isStronglyPredictable_indepStochasticExp hB fun i ↦ (hH_loc v i).isStronglyPredictable) hτ
  have hM_pow (v : V) (k : ℕ) :=
    integrable_pow_even_stopped_multiLocalItoIntegral hB hc hτ hlam₀ hτ_exp_int hH_smul hH_loc
      hC₁ hqv v k
  have hM_L2 (v : V) : MemLp (M v) 2 P :=
    (memLp_two_iff_integrable_sq (hM_sm v).aestronglyMeasurable).mpr (hM_pow v 1).1
  have hφM_int (v : V) : Integrable (fun ω ↦ φ ω * M v ω) P := hφ.integrable_mul (hM_L2 v)
  have hM_add (v w : V) : M (v + w) =ᵐ[P] fun ω ↦ M v ω + M w ω := by
    have hadd := multiLocalItoIntegral_add_indist hB hc (hH_loc v) (hH_loc w)
    have hHeq : H (v + w) = fun i t ω ↦ H v i t ω + H w i t ω := by
      ext i t ω; exact hH_add v w i t ω
    filter_upwards [hadd] with ω hω
    dsimp only [M]; rw [hHeq]; exact hω (τ ω)
  have hM_smul (c : ℝ) (v : V) : M (c • v) =ᵐ[P] fun ω ↦ c * M v ω := by
    have hsmul := hB.multiLocalItoIntegral_const_mul_indist hc c (hH_loc v)
    have hHeq : H (c • v) = fun i t ω ↦ c * H v i t ω := by
      ext i t ω; exact hH_smul c v i t ω
    filter_upwards [hsmul] with ω hω
    dsimp only [M]; rw [hHeq]; exact hω (τ ω)
  let L₀ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ ω, φ ω * M v ω ∂P
      map_add' := fun v w ↦ by
        have hae : (fun ω ↦ φ ω * M (v + w) ω) =ᵐ[P] fun ω ↦ φ ω * M v ω + φ ω * M w ω :=
          (hM_add v w).mono fun ω hω ↦ by dsimp only; rw [hω, mul_add]
        rw [integral_congr_ae hae, integral_add (hφM_int v) (hφM_int w)]
      map_smul' := fun c v ↦ by
        have hae : (fun ω ↦ φ ω * M (c • v) ω) =ᵐ[P] fun ω ↦ c * (φ ω * M v ω) :=
          (hM_smul c v).mono fun ω hω ↦ by dsimp only; rw [hω]; ring
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
  let K₂ : ℝ := ((Nat.factorial 2 : ℝ) / γ ^ 2) * (1 + E₀)
  have hK₂ : 0 ≤ K₂ := by positivity
  let Φ₂ : ℝ := ∫ ω, φ ω ^ 2 ∂P
  have hΦ₂ : 0 ≤ Φ₂ := integral_nonneg fun ω ↦ sq_nonneg _
  have hL₀_bd (v : V) : ‖L₀ v‖ ≤ Real.sqrt (Φ₂ * K₂) * ‖v‖ := by
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hφ (hM_L2 v)
    have hM2 : ∫ ω, M v ω ^ 2 ∂P ≤ K₂ * ‖v‖ ^ 2 := (hM_pow v 1).2
    have hsq : (L₀ v) ^ 2 ≤ (Real.sqrt (Φ₂ * K₂) * ‖v‖) ^ 2 := by
      calc (L₀ v) ^ 2 ≤ Φ₂ * ∫ ω, M v ω ^ 2 ∂P := hcs
        _ ≤ Φ₂ * (K₂ * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hM2 hΦ₂
        _ = (Real.sqrt (Φ₂ * K₂) * ‖v‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hΦ₂ hK₂)]; ring
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  let L : V →L[ℝ] ℝ := L₀.mkContinuous (Real.sqrt (Φ₂ * K₂)) hL₀_bd
  have hL_apply (v : V) : L v = ∫ ω, φ ω * M v ω ∂P := rfl
  refine ⟨L, hL_apply, ?_⟩
  let δ : ℝ := Real.sqrt (lam₀ / (128 * C₁ ^ 2))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hlam₀ (by positivity))
  have hδ_sq : 128 * C₁ ^ 2 * δ ^ 2 = lam₀ := by
    have hnn : 0 ≤ lam₀ / (128 * C₁ ^ 2) := (div_pos hlam₀ (by positivity)).le
    calc 128 * C₁ ^ 2 * δ ^ 2 = 128 * C₁ ^ 2 * (lam₀ / (128 * C₁ ^ 2)) := by rw [Real.sq_sqrt hnn]
      _ = lam₀ := by field_simp
  let K₈ : ℝ := ((Nat.factorial 8 : ℝ) / γ ^ 8) * (1 + E₀)
  let T₂ : ℝ := ∫ ω, (τ ω : ℝ) ^ 2 ∂P
  let T₈ : ℝ := ∫ ω, (τ ω : ℝ) ^ 8 ∂P
  have hT₂ : 0 ≤ T₂ := integral_nonneg fun ω ↦ pow_nonneg (τ ω).coe_nonneg 2
  have hT₈ : 0 ≤ T₈ := integral_nonneg fun ω ↦ pow_nonneg (τ ω).coe_nonneg 8
  let K_rem : ℝ :=
    4 * Real.sqrt ((2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * (1 / 2 + E₀)) + C₁ ^ 4 * T₂
  have hK_rem : 0 ≤ K_rem := by positivity
  have hF0 : ∫ ω, φ ω * Z 0 ω ∂P = ∫ ω, φ ω ∂P := by
    have hH0 : H 0 = 0 := by ext i t ω; simpa using hH_smul 0 0 i t ω
    have hZ0 : Z 0 =ᵐ[P] 1 := by
      filter_upwards [indepStochasticExp_zero_indist hB hc] with ω hω
      dsimp only [Z]; rw [hH0]; exact hω (τ ω)
    exact integral_congr_ae (hZ0.mono fun ω hω ↦ by dsimp only; rw [hω, Pi.one_apply, mul_one])
  have hφ_int : Integrable φ P := (hφ.mono_exponent one_le_two).integrable le_rfl
  have h_ball (v : V) (hv : ‖v‖ < δ) :
      ‖(∫ ω, φ ω * Z v ω ∂P) - (∫ ω, φ ω * Z 0 ω ∂P) - L v‖ ≤
        Real.sqrt (Φ₂ * K_rem) * ‖v‖ ^ 2 := by
    have hv128 : 128 * C₁ ^ 2 * ‖v‖ ^ 2 ≤ lam₀ :=
      (show 128 * C₁ ^ 2 * ‖v‖ ^ 2 ≤ 128 * C₁ ^ 2 * δ ^ 2 by gcongr).trans_eq hδ_sq
    have hexp2M := integrable_exp_mul_stopped_multiLocalItoIntegral hB hc hτ hτ_exp_int
      hH_smul hH_loc hqv (c := 2) (by linarith)
    have hZ_sq_pt (ω : Ω) : Z v ω ^ 2 ≤ Real.exp (2 * M v ω) := by
      dsimp only [Z]; rw [indepStochasticExp_eq_exp_multiLocalItoIntegral]
      change Real.exp (M v ω - (1 / 2) * Q v ω) ^ 2 ≤ _
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hQnn := multiItoQuadVar_nonneg (H v) (τ ω) ω
      push_cast; linarith
    have hZ_sq_int : Integrable (fun ω ↦ Z v ω ^ 2) P :=
      hexp2M.1.mono' ((hZ_sm v).pow 2).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hZ_sq_pt ω)
    have hZ_L2 : MemLp (Z v) 2 P := (memLp_two_iff_integrable_sq (hZ_sm v).aestronglyMeasurable).mpr
      hZ_sq_int
    have hR_L2 : MemLp (fun ω ↦ Z v ω - 1 - M v ω) 2 P :=
      (hZ_L2.sub (memLp_const 1)).sub (hM_L2 v)
    have hφZ_int : Integrable (fun ω ↦ φ ω * Z v ω) P := hφ.integrable_mul hZ_L2
    have hdiff_eq : (∫ ω, φ ω * Z v ω ∂P) - (∫ ω, φ ω * Z 0 ω ∂P) - L v =
        ∫ ω, φ ω * (Z v ω - 1 - M v ω) ∂P := by
      have hsub1 : Integrable (fun ω ↦ φ ω * Z v ω - φ ω) P := hφZ_int.sub hφ_int
      rw [hF0, hL_apply, ← integral_sub hφZ_int hφ_int, ← integral_sub hsub1 (hφM_int v)]
      refine integral_congr_ae (.of_forall fun ω ↦ by ring)
    have hexp8M := integrable_exp_abs_mul_stopped_multiLocalItoIntegral hB hc hτ hτ_exp_int
      hH_smul hH_loc hqv (c := 8) (by linarith)
    have hexp8M_int : Integrable (fun ω ↦ Real.exp (8 * |M v ω|)) P := by
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 8)] using hexp8M.1
    have hexp4Q_pt : ∀ᵐ ω ∂P, Real.exp (4 * Q v ω) ≤ Real.exp (lam₀ * (τ ω : ℝ)) := by
      filter_upwards [hqv v] with ω hω
      refine Real.exp_le_exp.mpr ?_
      calc 4 * Q v ω ≤ 4 * (C₁ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ)) :=
            mul_le_mul_of_nonneg_left hω (by norm_num)
        _ = (4 * C₁ ^ 2 * ‖v‖ ^ 2) * (τ ω : ℝ) := by ring
        _ ≤ lam₀ * (τ ω : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (τ ω).coe_nonneg
    have hexp4Q_int : Integrable (fun ω ↦ Real.exp (4 * Q v ω)) P :=
      hτ_exp_int.mono' (Real.continuous_exp.comp_stronglyMeasurable
        ((hQ_sm v).const_mul 4)).aestronglyMeasurable (hexp4Q_pt.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]; exact hω)
    have hexp4Q_le : ∫ ω, Real.exp (4 * Q v ω) ∂P ≤ E₀ :=
      integral_mono_ae hexp4Q_int hτ_exp_int hexp4Q_pt
    let F_rem : Ω → ℝ := fun ω ↦ M v ω ^ 4 + Q v ω ^ 4
    let E_rem : Ω → ℝ := fun ω ↦ Real.exp (2 * |M v ω| + Q v ω)
    have hF_rem_sm : StronglyMeasurable F_rem := ((hM_sm v).pow 4).add ((hQ_sm v).pow 4)
    have hE_rem_sm : StronglyMeasurable E_rem :=
      Real.continuous_exp.comp_stronglyMeasurable (((hM_sm v).norm.const_mul 2).add (hQ_sm v))
    have hQ8 := integrable_quadVar_pow hτ hlam₀ hτ_exp_int hH_loc hqv v 8
    have hQ2 := integrable_quadVar_pow hτ hlam₀ hτ_exp_int hH_loc hqv v 2
    have hF_rem_sq_pt (ω : Ω) : F_rem ω ^ 2 ≤ 2 * M v ω ^ 8 + 2 * Q v ω ^ 8 := by
      dsimp only [F_rem]
      have h1 : (M v ω ^ 4 + Q v ω ^ 4) ^ 2 ≤ 2 * (M v ω ^ 4) ^ 2 + 2 * (Q v ω ^ 4) ^ 2 := by
        nlinarith [sq_nonneg (M v ω ^ 4 - Q v ω ^ 4)]
      simpa only [← pow_mul] using h1
    have hF_rem_sq_int : Integrable (fun ω ↦ F_rem ω ^ 2) P :=
      (((hM_pow v 4).1.const_mul 2).add (hQ8.1.const_mul 2)).mono'
        (hF_rem_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hF_rem_sq_pt ω)
    have hF_rem_L2 : MemLp F_rem 2 P :=
      (memLp_two_iff_integrable_sq hF_rem_sm.aestronglyMeasurable).mpr hF_rem_sq_int
    have hE_rem_sq_pt (ω : Ω) :
        E_rem ω ^ 2 ≤ (1 / 2 : ℝ) * Real.exp (8 * |M v ω|) +
          (1 / 2 : ℝ) * Real.exp (4 * Q v ω) := by
      dsimp only [E_rem]; rw [← Real.exp_nat_mul]
      have hsplit : Real.exp ((2 : ℕ) * (2 * |M v ω| + Q v ω)) =
          Real.exp (4 * |M v ω|) * Real.exp (2 * Q v ω) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hamgm := two_mul_le_add_sq (Real.exp (4 * |M v ω|)) (Real.exp (2 * Q v ω))
      have hsqA : Real.exp (4 * |M v ω|) ^ 2 = Real.exp (8 * |M v ω|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hsqB : Real.exp (2 * Q v ω) ^ 2 = Real.exp (4 * Q v ω) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hsplit]; linarith
    have hE_rem_sq_int : Integrable (fun ω ↦ E_rem ω ^ 2) P :=
      ((hexp8M_int.const_mul (1 / 2)).add (hexp4Q_int.const_mul (1 / 2))).mono'
        (hE_rem_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hE_rem_sq_pt ω)
    have hE_rem_L2 : MemLp E_rem 2 P :=
      (memLp_two_iff_integrable_sq hE_rem_sm.aestronglyMeasurable).mpr hE_rem_sq_int
    have hFE_int : Integrable (fun ω ↦ F_rem ω * E_rem ω) P := hF_rem_L2.integrable_mul hE_rem_L2
    have hR_pt (ω : Ω) : (Z v ω - 1 - M v ω) ^ 2 ≤ 4 * (F_rem ω * E_rem ω) + Q v ω ^ 2 := by
      have hZeq : Z v ω = Real.exp (M v ω - (1 / 2 : ℝ) * Q v ω) :=
        indepStochasticExp_eq_exp_multiLocalItoIntegral hB (H v) (τ ω) ω
      rw [hZeq]
      exact exp_sub_one_sub_sq_le (M v ω) (Q v ω) (multiItoQuadVar_nonneg (H v) (τ ω) ω)
    have hQ8_le : ∫ ω, Q v ω ^ 8 ∂P ≤ C₁ ^ 16 * T₈ * δ ^ 8 * ‖v‖ ^ 8 := by
      have h1 : ∫ ω, Q v ω ^ 8 ∂P ≤ C₁ ^ 16 * T₈ * ‖v‖ ^ 16 := hQ8.2
      have hpow : ‖v‖ ^ 16 ≤ δ ^ 8 * ‖v‖ ^ 8 := by
        rw [show (16 : ℕ) = 8 + 8 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv.le 8) (by positivity)
      calc ∫ ω, Q v ω ^ 8 ∂P ≤ C₁ ^ 16 * T₈ * ‖v‖ ^ 16 := h1
        _ ≤ C₁ ^ 16 * T₈ * (δ ^ 8 * ‖v‖ ^ 8) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C₁ ^ 16 * T₈ * δ ^ 8 * ‖v‖ ^ 8 := by ring
    have hF_rem_sq_int_le :
        ∫ ω, F_rem ω ^ 2 ∂P ≤ (2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * ‖v‖ ^ 8 := by
      calc ∫ ω, F_rem ω ^ 2 ∂P
          ≤ ∫ ω, (2 * M v ω ^ 8 + 2 * Q v ω ^ 8) ∂P :=
            integral_mono hF_rem_sq_int (((hM_pow v 4).1.const_mul 2).add (hQ8.1.const_mul 2))
              hF_rem_sq_pt
        _ = 2 * ∫ ω, M v ω ^ 8 ∂P + 2 * ∫ ω, Q v ω ^ 8 ∂P := by
            rw [integral_add ((hM_pow v 4).1.const_mul 2) (hQ8.1.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (K₈ * ‖v‖ ^ 8) + 2 * (C₁ ^ 16 * T₈ * δ ^ 8 * ‖v‖ ^ 8) := by
            gcongr
            exact (hM_pow v 4).2
        _ = (2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * ‖v‖ ^ 8 := by ring
    have hE_rem_sq_int_le : ∫ ω, E_rem ω ^ 2 ∂P ≤ 1 / 2 + E₀ := by
      have hexp8M_le : ∫ ω, Real.exp (8 * |M v ω|) ∂P ≤ 1 + E₀ := by
        simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 8)] using hexp8M.2
      calc ∫ ω, E_rem ω ^ 2 ∂P
          ≤ ∫ ω, ((1 / 2 : ℝ) * Real.exp (8 * |M v ω|) + (1 / 2 : ℝ) * Real.exp (4 * Q v ω)) ∂P :=
            integral_mono hE_rem_sq_int
              ((hexp8M_int.const_mul (1 / 2)).add (hexp4Q_int.const_mul (1 / 2)))
              hE_rem_sq_pt
        _ = (1 / 2 : ℝ) * ∫ ω, Real.exp (8 * |M v ω|) ∂P +
              (1 / 2 : ℝ) * ∫ ω, Real.exp (4 * Q v ω) ∂P := by
            rw [integral_add (hexp8M_int.const_mul (1 / 2)) (hexp4Q_int.const_mul (1 / 2)),
              integral_const_mul, integral_const_mul]
        _ ≤ (1 / 2 : ℝ) * (1 + E₀) + (1 / 2 : ℝ) * E₀ := by gcongr
        _ = 1 / 2 + E₀ := by ring
    have hFE_le : ∫ ω, F_rem ω * E_rem ω ∂P ≤
        Real.sqrt ((2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * (1 / 2 + E₀)) * ‖v‖ ^ 4 := by
      have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hF_rem_L2 hE_rem_L2
      have hnn1 : 0 ≤ 2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8 := by positivity
      have hnn2 : 0 ≤ 1 / 2 + E₀ := by positivity
      have hsq : (∫ ω, F_rem ω * E_rem ω ∂P) ^ 2 ≤
          (Real.sqrt ((2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * (1 / 2 + E₀)) * ‖v‖ ^ 4) ^ 2 := by
        calc (∫ ω, F_rem ω * E_rem ω ∂P) ^ 2
            ≤ (∫ ω, F_rem ω ^ 2 ∂P) * ∫ ω, E_rem ω ^ 2 ∂P := hcs
          _ ≤ ((2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * ‖v‖ ^ 8) * (1 / 2 + E₀) := by gcongr
          _ = (Real.sqrt ((2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * (1 / 2 + E₀)) * ‖v‖ ^ 4) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hnn1 hnn2)]; ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hR_sq_le : ∫ ω, (Z v ω - 1 - M v ω) ^ 2 ∂P ≤ K_rem * ‖v‖ ^ 4 := by
      calc ∫ ω, (Z v ω - 1 - M v ω) ^ 2 ∂P
          ≤ ∫ ω, (4 * (F_rem ω * E_rem ω) + Q v ω ^ 2) ∂P :=
            integral_mono hR_L2.integrable_sq ((hFE_int.const_mul 4).add hQ2.1) hR_pt
        _ = 4 * ∫ ω, F_rem ω * E_rem ω ∂P + ∫ ω, Q v ω ^ 2 ∂P := by
            rw [integral_add (hFE_int.const_mul 4) hQ2.1, integral_const_mul]
        _ ≤ 4 * (Real.sqrt ((2 * K₈ + 2 * C₁ ^ 16 * T₈ * δ ^ 8) * (1 / 2 + E₀)) * ‖v‖ ^ 4) +
              C₁ ^ 4 * T₂ * ‖v‖ ^ 4 := by
            gcongr; exact hQ2.2
        _ = K_rem * ‖v‖ ^ 4 := by dsimp only [K_rem]; ring
    have hcs_final := sq_integral_mul_le_integral_sq_mul_integral_sq hφ hR_L2
    have hsq_final : (∫ ω, φ ω * (Z v ω - 1 - M v ω) ∂P) ^ 2 ≤
        (Real.sqrt (Φ₂ * K_rem) * ‖v‖ ^ 2) ^ 2 := by
      calc (∫ ω, φ ω * (Z v ω - 1 - M v ω) ∂P) ^ 2
          ≤ Φ₂ * ∫ ω, (Z v ω - 1 - M v ω) ^ 2 ∂P := hcs_final
        _ ≤ Φ₂ * (K_rem * ‖v‖ ^ 4) := mul_le_mul_of_nonneg_left hR_sq_le hΦ₂
        _ = (Real.sqrt (Φ₂ * K_rem) * ‖v‖ ^ 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hΦ₂ hK_rem)]; ring
    rw [hdiff_eq, Real.norm_eq_abs]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_final (by positivity))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc_pos ↦ ?_
  let M₀ : ℝ := Real.sqrt (Φ₂ * K_rem)
  have hM₀ : 0 ≤ M₀ := Real.sqrt_nonneg _
  let r : ℝ := min δ (c / (M₀ + 1))
  have hr_pos : 0 < r := lt_min hδ_pos (div_pos hc_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : V) hr_pos] with v hv
  have hv_norm : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv_δ : ‖v‖ < δ := hv_norm.trans_le (min_le_left _ _)
  have hv_c : ‖v‖ < c / (M₀ + 1) := hv_norm.trans_le (min_le_right _ _)
  have hMv : M₀ * ‖v‖ ≤ c := by
    calc M₀ * ‖v‖ ≤ (M₀ + 1) * ‖v‖ := by gcongr; linarith
      _ ≤ (M₀ + 1) * (c / (M₀ + 1)) := by gcongr
      _ = c := by field_simp
  calc ‖(∫ ω, φ ω * Z (0 + v) ω ∂P) - (∫ ω, φ ω * Z 0 ω ∂P) - L v‖
      = ‖(∫ ω, φ ω * Z v ω ∂P) - (∫ ω, φ ω * Z 0 ω ∂P) - L v‖ := by rw [zero_add]
    _ ≤ M₀ * ‖v‖ ^ 2 := h_ball v hv_δ
    _ = (M₀ * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := by gcongr

/-- **Deterministic-horizon specialization of `hasFDerivAt_integral_mul_indepStochasticExp`**:
for a fixed horizon `T : ℝ≥0` and a linear family `H : V → ι → ℝ≥0 → Ω → ℝ` satisfying
`multiItoQuadVar (H v) T ω ≤ C ^ 2 * ‖v‖ ^ 2` a.s.,
`v ↦ ∫ ω, φ ω * indepStochasticExp hB (H v) T ω ∂P` is Fréchet differentiable at `0` with
derivative `v ↦ ∫ ω, φ ω * multiLocalItoIntegral hB (H v) T ω ∂P`. -/
theorem hasFDerivAt_integral_mul_indepStochasticExp_const
    {V ι Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (T : ℝ≥0)
    {H : V → ι → ℝ≥0 → Ω → ℝ}
    (hH_add : ∀ v w i t ω, H (v + w) i t ω = H v i t ω + H w i t ω)
    (hH_smul : ∀ (c : ℝ) v i t ω, H (c • v) i t ω = c * H v i t ω)
    (hH_loc : ∀ v i, LocallyBrownianIntegrable ℱ P (H v i))
    {C : ℝ} (hC : 0 ≤ C)
    (hH_qv : ∀ v, ∀ᵐ ω ∂P, multiItoQuadVar (H v) T ω ≤ C ^ 2 * ‖v‖ ^ 2)
    {φ : Ω → ℝ} (hφ : MemLp φ 2 P) :
    ∃ L : V →L[ℝ] ℝ,
      (∀ v, L v = ∫ ω, φ ω * multiLocalItoIntegral hB (H v) T ω ∂P) ∧
      HasFDerivAt (fun v : V ↦ ∫ ω, φ ω * indepStochasticExp hB (H v) T ω ∂P) L 0 := by
  let τ : Ω → ℝ≥0 := fun _ ↦ T
  have hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) := isStoppingTime_const ℱ T
  have hτ_exp : ∃ lam₀ > 0, Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P :=
    ⟨1, zero_lt_one, by simpa only [τ] using integrable_const (Real.exp (1 * (T : ℝ)))⟩
  by_cases hT : T = 0
  · subst hT
    have hqv0 (v : V) : ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ 0 ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ) :=
      .of_forall fun ω ↦ by simp [τ]
    exact hasFDerivAt_integral_mul_indepStochasticExp hB hc hτ hτ_exp hH_add hH_smul hH_loc
      le_rfl hqv0 hφ
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
    let C' : ℝ := C / Real.sqrt (T : ℝ)
    have hC' : 0 ≤ C' := div_nonneg hC (Real.sqrt_nonneg _)
    have hqv' (v : V) : ∀ᵐ ω ∂P, multiItoQuadVar (H v) (τ ω) ω ≤ C' ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ) := by
      filter_upwards [hH_qv v] with ω hω
      refine hω.trans_eq ?_
      dsimp only [C', τ]
      rw [div_pow, Real.sq_sqrt hT_pos.le]
      field_simp
    exact hasFDerivAt_integral_mul_indepStochasticExp hB hc hτ hτ_exp hH_add hH_smul hH_loc
      hC' hqv' hφ

end FrechetDifferentiation

/-! ### Section 4: Unconditional non-degenerate canonical witness -/

section Witness

/-- **Unconditional non-degenerate witness** on the canonical 2D glued Wiener space
`Fin 2 → ℕ → C(unitInterval, ℝ)`:
1. The KL divergence `klDiv P Q` for constant drift `H₀ ≡ 1` over horizon `T = 1` equals
   `ENNReal.ofReal 1` (nonzero), with `IsProbabilityMeasure Q`.
2. For `φ ω := piGluedWienerProcess (Fin 2) 0 1 ω` and `H v i t ω := if i = 0 then v else 0`, the
   Fréchet derivative `L : ℝ →L[ℝ] ℝ` at `0` exists and satisfies `L 1 = 1 ≠ 0`. -/
theorem exists_girsanovDifferentiation_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P)
      (H₀ : Fin 2 → ℝ≥0 → Ω → ℝ) (H : ℝ → Fin 2 → ℝ≥0 → Ω → ℝ) (φ : Ω → ℝ)
      (L : ℝ →L[ℝ] ℝ),
      Nontrivial Ω ∧
      IsProbabilityMeasure
        (girsanovMeasure P (indepStochasticExp hB (fun i t ω ↦ -H₀ i t ω)) 1) ∧
      InformationTheory.klDiv P
        (girsanovMeasure P (indepStochasticExp hB (fun i t ω ↦ -H₀ i t ω)) 1) =
          ENNReal.ofReal 1 ∧
      (∀ v, L v = ∫ ω, φ ω * multiLocalItoIntegral hB (H v) 1 ω ∂P) ∧
      HasFDerivAt (fun v : ℝ ↦ ∫ ω, φ ω * indepStochasticExp hB (H v) 1 ω ∂P) L 0 ∧
      L 1 = 1 := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ B i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    fun i ↦ .of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)
  let H₀ : Fin 2 → ℝ≥0 → Ω → ℝ := fun _ _ _ ↦ 1
  have hH₀_bi : ∀ i, BrownianIntegrable ℱ P (H₀ i) := fun i ↦
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hH₀_neg_loc : ∀ i, LocallyBrownianIntegrable ℱ P (fun t ω ↦ -H₀ i t ω) := fun i ↦ by
    simpa only [neg_one_mul] using ((hH₀_bi i).const_mul (-1)).locallyBrownianIntegrable
  have hmart := hB.martingale_indepStochasticExp_of_bdd_on_Ioc hc hH₀_neg_loc 1 (K := 1)
    fun i s _ ω ↦ by simp [H₀]
  let Q := girsanovMeasure P (indepStochasticExp hB (fun i t ω ↦ -H₀ i t ω)) 1
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_girsanovMeasure
      ((hB.supermartingale_indepStochasticExp hc hH₀_neg_loc).integrable 1)
      (.of_forall fun ω ↦ indepStochasticExp_nonneg hB _ 1 ω) hmart.2.2.2
  have hkl : InformationTheory.klDiv P Q = ENNReal.ofReal 1 := by
    rw [klDiv_indepGirsanov_eq hB hc hH₀_bi 1]
    have hqv (ω : Ω) : multiItoQuadVar H₀ 1 ω = 2 := by
      simp [multiItoQuadVar_apply, itoQuadVar_apply, H₀, Measure.real_def, nnvolume_Ioc]
    simp_rw [hqv, integral_const, smul_eq_mul]
    simp [Measure.real_def]
  let H : ℝ → Fin 2 → ℝ≥0 → Ω → ℝ := fun v i _ _ ↦ if i = 0 then v else 0
  have hH_add (v w : ℝ) (i : Fin 2) (t : ℝ≥0) (ω : Ω) :
      H (v + w) i t ω = H v i t ω + H w i t ω := by
    dsimp only [H]; split_ifs <;> ring
  have hH_smul (c v : ℝ) (i : Fin 2) (t : ℝ≥0) (ω : Ω) :
      H (c • v) i t ω = c * H v i t ω := by
    dsimp only [H]; split_ifs <;> simp
  have hH_loc (v : ℝ) (i : Fin 2) : LocallyBrownianIntegrable ℱ P (H v i) := by
    dsimp only [H]; split_ifs
    · exact ((brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const v⟩).locallyBrownianIntegrable
    · exact ((brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩).locallyBrownianIntegrable
  have hH_qv (v : ℝ) : ∀ᵐ ω ∂P, multiItoQuadVar (H v) 1 ω ≤ 1 ^ 2 * ‖v‖ ^ 2 :=
    .of_forall fun ω ↦ by
      have h0 : itoQuadVar (H v 0) 1 ω = v ^ 2 := by
        simp [H, itoQuadVar_apply, Measure.real_def, nnvolume_Ioc]
      have h1 : itoQuadVar (H v 1) 1 ω = 0 := by simp [H, itoQuadVar_apply]
      rw [multiItoQuadVar_apply, Fin.sum_univ_two, h0, h1, add_zero]
      simp [Real.norm_eq_abs, sq_abs]
  let φ : Ω → ℝ := fun ω ↦ B 0 1 ω
  have hφ : MemLp φ 2 P :=
    ((hB.coord_isFilteredPreBrownianReal 0).hasLaw_eval 1).memLp (memLp_id_gaussianReal 2)
  obtain ⟨L, hL_eq, hL_fderiv⟩ :=
    hasFDerivAt_integral_mul_indepStochasticExp_const hB hc 1 hH_add hH_smul hH_loc zero_le_one
      hH_qv hφ
  have hL1 : L 1 = 1 := by
    rw [hL_eq 1]
    have hM1 : multiLocalItoIntegral hB (H 1) 1 =ᵐ[P] φ := by
      have h0 := (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral_one_indist (hc 0)
      have h1 := (hB.coord_isFilteredPreBrownianReal 1).localItoIntegral_zero_indist (hc 1)
      filter_upwards [h0.ae_eq_eval 1, h1.ae_eq_eval 1] with ω hω0 hω1
      rw [multiLocalItoIntegral_apply, Fin.sum_univ_two]
      have heq0 : H 1 0 = 1 := rfl
      have heq1 : H 1 1 = 0 := rfl
      rw [heq0, heq1, hω0, hω1]
      simp [φ]
    have hae : (fun ω ↦ φ ω * multiLocalItoIntegral hB (H 1) 1 ω) =ᵐ[P] fun ω ↦ φ ω ^ 2 :=
      hM1.mono fun ω hω ↦ by dsimp only; rw [hω, sq]
    rw [integral_congr_ae hae]
    have hlaw := (hB.coord_isFilteredPreBrownianReal 0).hasLaw_eval 1
    have hmap : ∫ ω, φ ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂Measure.map φ P :=
      (integral_map hlaw.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable).symm
    rw [hmap, hlaw.map_eq]
    have hvar := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
    simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, sub_zero] at hvar
    simpa using hvar.symm
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, H₀, H, φ, L,
    inferInstance, hQ_prob, hkl, hL_eq, hL_fderiv, hL1⟩

end Witness

end ProbabilityTheory

end
