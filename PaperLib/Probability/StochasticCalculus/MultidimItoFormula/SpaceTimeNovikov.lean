module

public import PaperLib.Probability.StochasticCalculus.Novikov
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeIto

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.Local.Nonnegative
import TauCeti.Probability.Martingale.Local.UniformIntegrable

/-!
# Multidimensional Doléans–Dade Exponential and Novikov's Criterion

This module develops the multidimensional Doléans–Dade stochastic exponential and Novikov's
martingale criterion on arbitrary raw filtered probability spaces `(Ω, ℱ, P)` carrying finite
families `B : ι → ℝ≥0 → Ω → ℝ` of independent filtered continuous pre-Brownian motions, under
standard Lean axioms:

1. **Multidimensional Doléans–Dade stochastic exponential**
   (`ProbabilityTheory.multiStochasticExpGen`):
   $$\mathcal{E}(H \bullet B)_t(\omega)
     = \exp\!\left(\sum_{r \in \iota} (H_r \bullet B_r)_t(\omega)
       - \frac{1}{2} \sum_{r \in \iota} \int_{(0, t]} H_r(s, \omega)^2\,\mathrm{d}s\right)
     = \prod_{r \in \iota} \mathcal{E}(H_r \bullet B_r)_t(\omega),$$
   together with positivity, power scaling (`multiStochasticExpGen_rpow_indist`), strong
   predictability, sample-path continuity, stopping-time commutation, and the exponential Itô
   equation (`IsFilteredIndepPreBrownian.multiStochasticExpGen_eq_one_add_indist`).
2. **Bounded quadratic variation, supermartingale property, and Novikov's criterion**:
   * `IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_of_itoQuadVar_le`: uniform
     almost-sure boundedness `∑ r, itoQuadVar (H r) t ≤ M` implies that
     `multiStochasticExpGen hB H` is a true `L²(P)` martingale with unit expectation and second
     moment bounded by `exp M`.
   * `exists_isLocalizingSequence_sum_itoQuadVar_le`,
     `IsFilteredIndepPreBrownian.supermartingale_multiStochasticExpGen`,
     `IsFilteredIndepPreBrownian.integral_multiStochasticExpGen_le_one`,
     `IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_min_iff_integral_eq_one`,
     `IsFilteredIndepPreBrownian.integral_multiStochasticExpGen_smul_eq_one_of_novikov`,
     `IsFilteredIndepPreBrownian.integral_multiStochasticExpGen_eq_one_of_novikov`,
     `IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_min_of_novikov`,
     `IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_of_novikov`, and
     `IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_of_bdd_on_Ioc`.
3. **Nontrivial two-dimensional Wiener-space witness**:
   * `exists_piGluedWiener_multiStochasticExpGen_witness` on
     `piGluedWienerProcess (Fin 2)` with constant nonzero drift `![1, -1]`.

## Main declarations

* `ProbabilityTheory.multiStochasticExpGen`, `ProbabilityTheory.multiStochasticExpGen_eq_prod`,
  `ProbabilityTheory.multiStochasticExpGen_rpow_indist`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.multiStochasticExpGen_eq_one_add_indist`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_of_itoQuadVar_le`,
  `ProbabilityTheory.exists_isLocalizingSequence_sum_itoQuadVar_le`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.supermartingale_multiStochasticExpGen`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_multiStochasticExpGen_eq_one_of_novikov`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_min_of_novikov`.
* `ProbabilityTheory.exists_piGluedWiener_multiStochasticExpGen_witness`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Multidimensional Doléans–Dade Stochastic Exponential -/

section MultiStochasticExpGenDefs

/-- General filtered multidimensional Doléans–Dade stochastic exponential
$$\mathcal{E}(H \bullet B)_t = \exp\!\left(\sum_r (H_r \bullet B_r)_t
  - \frac{1}{2} \sum_r \int_0^t H_{r, s}^2\,\mathrm{d}s\right)$$
on an arbitrary filtered probability space `(Ω, ℱ, P)`. -/
def multiStochasticExpGen {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (H : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (multiLocalItoIntegral hB H t ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) t ω)

/-- Definitional unfolding of `ProbabilityTheory.multiStochasticExpGen`. -/
theorem multiStochasticExpGen_def {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (H : ι → ℝ≥0 → Ω → ℝ) :
    multiStochasticExpGen hB H = fun t ω ↦
      Real.exp (multiLocalItoIntegral hB H t ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) t ω) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.multiStochasticExpGen`. -/
@[simp, grind =]
theorem multiStochasticExpGen_apply {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (H : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    multiStochasticExpGen hB H t ω =
      Real.exp (multiLocalItoIntegral hB H t ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) t ω) := by
  rfl

/-- `multiStochasticExpGen hB H t ω` is everywhere strictly positive. -/
theorem multiStochasticExpGen_pos {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (H : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 < multiStochasticExpGen hB H t ω :=
  Real.exp_pos _

/-- `multiStochasticExpGen hB H t ω` is everywhere nonnegative. -/
theorem multiStochasticExpGen_nonneg {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (H : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ multiStochasticExpGen hB H t ω :=
  (multiStochasticExpGen_pos hB H t ω).le

/-- Product factorization of `multiStochasticExpGen hB H` into coordinate Doléans–Dade
exponentials. -/
theorem multiStochasticExpGen_eq_prod {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (H : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    multiStochasticExpGen hB H t ω =
      ∏ r : ι, (hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r) t ω := by
  simp only [multiStochasticExpGen_apply, multiLocalItoIntegral_apply,
    IsFilteredPreBrownianReal.stochasticExp_apply, ← Real.exp_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

/-- Power scaling identity for `multiStochasticExpGen`: for any `p : ℝ`,
`(multiStochasticExpGen hB H t) ^ p` is indistinguishable from
`multiStochasticExpGen hB (p • H) t * exp ((p * (p - 1) / 2) * ∑ r, itoQuadVar (H r) t)`. -/
theorem multiStochasticExpGen_rpow_indist {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) (p : ℝ) :
    (fun t ω ↦ (multiStochasticExpGen hB H t ω) ^ p) ≡ᵐ[P] fun t ω ↦
      multiStochasticExpGen hB (fun r s ω' ↦ p * H r s ω') t ω *
        Real.exp ((p * (p - 1) / 2) * ∑ r : ι, itoQuadVar (H r) t ω) := by
  have hall := ae_all_iff.mpr fun r : ι ↦
    (hB.coord_isFilteredPreBrownianReal r).stochasticExp_rpow_indist (hc r) (hH r) p
  filter_upwards [hall] with ω hω t
  rw [multiStochasticExpGen_eq_prod, ← Real.finsetProd_rpow Finset.univ _
    (fun r _ ↦ (hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _)]
  simp_rw [fun r ↦ hω r t, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  rw [multiStochasticExpGen_eq_prod]

/-- Strong predictability of `multiStochasticExpGen hB H` when every `H r` is strongly
predictable. -/
theorem isStronglyPredictable_multiStochasticExpGen {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, IsStronglyPredictable ℱ (H r)) :
    IsStronglyPredictable ℱ (multiStochasticExpGen hB H) := by
  have heq : multiStochasticExpGen hB H = fun t ω ↦
      ∏ r : ι, (hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r) t ω := by
    ext t ω; exact multiStochasticExpGen_eq_prod hB H t ω
  rw [heq]
  exact Finset.stronglyMeasurable_fun_prod _ fun r _ ↦
    (hB.coord_isFilteredPreBrownianReal r).isStronglyPredictable_stochasticExp (hH r)

/-- Strong `ℱ`-adaptedness of `multiStochasticExpGen hB H` when every `H r` is strongly
predictable. -/
theorem stronglyAdapted_multiStochasticExpGen {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, IsStronglyPredictable ℱ (H r)) :
    StronglyAdapted ℱ (multiStochasticExpGen hB H) :=
  (isStronglyPredictable_multiStochasticExpGen hB hH).stronglyAdapted

/-- Almost-sure sample-path continuity of `multiStochasticExpGen hB H`. -/
theorem ae_continuous_multiStochasticExpGen {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ multiStochasticExpGen hB H t ω) := by
  filter_upwards [hB.ae_continuous_multiLocalItoIntegral hc hH,
    ae_all_iff.mpr fun r ↦ ae_continuous_itoQuadVar (hH r)] with ω hcM hcQ
  dsimp only [multiStochasticExpGen]
  exact Real.continuous_exp.comp (hcM.sub (continuous_const.mul
    (continuous_finsetSum Finset.univ fun r _ ↦ hcQ r)))

/-- At time `0`, `multiStochasticExpGen hB H 0` equals `1` almost surely under `P`. -/
theorem multiStochasticExpGen_zero_time_ae_eq {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) :
    multiStochasticExpGen hB H 0 =ᵐ[P] 1 := by
  filter_upwards [ae_all_iff.mpr fun r ↦
      (hB.coord_isFilteredPreBrownianReal r).stochasticExp_zero_time_ae_eq (hc r) (hH r)]
    with ω hω
  rw [multiStochasticExpGen_eq_prod, Pi.one_apply]
  exact Finset.prod_eq_one fun r _ ↦ hω r

private lemma Ioc_ae_eq_Iic_nnvolume (t : ℝ≥0) : Ioc 0 t =ᵐ[nnvolume] Iic t := by
  rw [eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ≥0))] with s hs
  simp only [mem_compl_iff, mem_singleton_iff, Set.mem_Ioc, Set.mem_Iic] at hs ⊢
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pos_of_ne_zero hs, h⟩⟩

private lemma integral_Iic_eq_Ioc_nnvolume (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume :=
  (setIntegral_congr_set (Ioc_ae_eq_Iic_nnvolume t)).symm

private lemma integrableOn_Iic_iff_Ioc_nnvolume (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume :=
  (integrableOn_congr_set_ae (Ioc_ae_eq_Iic_nnvolume t)).symm

/-- Stopping-time commutation for `multiStochasticExpGen hB H`. -/
theorem stoppedProcess_multiStochasticExpGen_indist {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (multiStochasticExpGen hB H) τ ≡ᵐ[P]
      multiStochasticExpGen hB (fun r t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H r t ω else 0) := by
  filter_upwards [ae_all_iff.mpr fun r ↦
      (hB.coord_isFilteredPreBrownianReal r).stoppedProcess_stochasticExp_indist (hc r) (hH r) hτ]
    with ω hω t
  rw [show stoppedProcess (multiStochasticExpGen hB H) τ t ω =
      ∏ r : ι, stoppedProcess
        ((hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r)) τ t ω from
    multiStochasticExpGen_eq_prod hB H _ ω, multiStochasticExpGen_eq_prod]
  exact Finset.prod_congr rfl fun r _ ↦ hω r t

/-- **Exponential Itô equation for `multiStochasticExpGen`**: up to indistinguishability,
`multiStochasticExpGen hB H` equals
`1 + multiLocalItoIntegral hB (fun r s ω' ↦ multiStochasticExpGen hB H s ω' * H r s ω')`. -/
theorem IsFilteredIndepPreBrownian.multiStochasticExpGen_eq_one_add_indist
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) :
    multiStochasticExpGen hB H ≡ᵐ[P] fun t ω ↦
      1 + multiLocalItoIntegral hB
        (fun r s ω' ↦ multiStochasticExpGen hB H s ω' * H r s ω') t ω := by
  let Z := multiStochasticExpGen hB H
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_multiStochasticExpGen hB fun r ↦ (hH r).isStronglyPredictable
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) :=
    ae_continuous_multiStochasticExpGen hB hc hH
  have hZH_loc (r : ι) : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ Z s ω' * H r s ω') :=
    (hH r).mul_continuous_predictable hZ_pred hZ_cont
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ Real.exp (x 0)
  let hproj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hF : IsSpaceTimeC12 F := by
    have hc2 : ContDiff ℝ 2 (Function.uncurry F) :=
      Real.contDiff_exp.comp
        (hproj.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))).contDiff
    exact hc2.isSpaceTimeC12
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    WithLp.toLp 2
      (fun _ ↦ multiLocalItoIntegral hB H t ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) t ω)
  have hX_ad : Adapted ℱ X := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦
        (((hB.isStronglyPredictable_multiLocalItoIntegral H).stronglyAdapted t).sub
          ((Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
            (isStronglyPredictable_itoQuadVar
              (hH r).isStronglyPredictable).stronglyAdapted t).const_mul
            (1 / 2))).measurable)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hB.ae_continuous_multiLocalItoIntegral hc hH,
      ae_all_iff.mpr fun r ↦ ae_continuous_itoQuadVar (hH r)] with ω hcM hcQ
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ hcM.sub (continuous_const.mul
        (continuous_finsetSum Finset.univ fun r _ ↦ hcQ r)))
  let σX : Fin 1 → ι → ℝ≥0 → Ω → ℝ := fun _ r s ω ↦ H r s ω
  let bX : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ s ω ↦ -(1 / 2) * ∑ r : ι, (H r s ω) ^ 2
  have hbX (i : Fin 1) (N : ℕ) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX i s ω) (Iic (N : ℝ≥0)) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun r ↦ (hH r).ae_integrableOn_sq] with ω hω
    exact (integrable_finsetSum Finset.univ fun r _ ↦
      (integrableOn_Iic_iff_Ioc_nnvolume _ (N : ℝ≥0)).mpr (hω r (N : ℝ≥0))).const_mul (-(1 / 2))
  have hX_eq (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), ∀ i : Fin 1,
      X t ω i = X 0 ω i + multiLocalItoIntegral hB (σX i) t ω +
        ∫ s in Iic t, bX i s ω ∂nnvolume := by
    filter_upwards [hB.multiLocalItoIntegral_zero_time_ae_eq hc hH,
      ae_all_iff.mpr fun r ↦ (hH r).ae_integrableOn_sq] with ω h0 hsq t _ i
    fin_cases i
    have h0' : multiLocalItoIntegral hB H 0 ω = 0 := h0
    simp only [X, σX, bX, h0', itoQuadVar_zero_time]
    rw [integral_const_mul, integral_Iic_eq_Ioc_nnvolume,
      integral_finsetSum Finset.univ fun r _ ↦ hsq r t]
    simp only [itoQuadVar_apply, Finset.sum_const_zero]
    ring
  have hito (N : ℕ) := hB.ito_formula_spacetime_multidim hc hF (T := (N : ℝ≥0))
    hX_ad hX_cont (fun _ r ↦ hH r) (fun i ↦ hbX i N) (hX_eq N)
  have hgrad0 (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      spaceTimeGradCoord F 0 t x = Real.exp (x 0) := by
    have hcomp : HasFDerivAt (F t) (Real.exp (x 0) • hproj) x :=
      (Real.hasDerivAt_exp (hproj x)).comp_hasFDerivAt x hproj.hasFDerivAt
    rw [spaceTimeGradCoord_apply, hcomp.fderiv]
    simp [hproj]
  have hhess0 (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      spaceTimeHessCoord F 0 0 t x = Real.exp (x 0) := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        fderiv ℝ (F t) y (EuclideanSpace.single 0 1)) = fun y ↦ Real.exp (y 0) := by
      ext y; exact hgrad0 t y
    rw [spaceTimeHessCoord_apply, hfun]
    exact hgrad0 t x
  have hcongr_r (r : ι) :
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (fun s ω' ↦
        ∑ i : Fin 1, spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') * σX i r s ω')
      ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
        (fun s ω' ↦ Z s ω' * H r s ω') := by
    refine (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_congr_indist (hc r)
      (locallyBrownianIntegrable_spaceTimeGradCoord_mul hF hX_ad hX_cont (fun _ r ↦ hH r) r)
      (hZH_loc r).isStronglyPredictable fun _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        rw [Fin.sum_univ_one, hgrad0, predictableLeftSample_eq_of_continuous hcω s]
        rfl
  filter_upwards [ae_all_iff.mpr hito, ae_all_iff.mpr hcongr_r,
    multiStochasticExpGen_zero_time_ae_eq hB hc hH] with ω hN hcr h0 t
  obtain ⟨N, hleN⟩ := exists_nat_ge (t : ℝ)
  have htN := hN N t (NNReal.coe_le_coe.mp hleN)
  have hF_eq (u : ℝ≥0) : F (u : ℝ) (X u ω) = Z u ω := rfl
  have hZ0 : Z 0 ω = 1 := h0
  have hdrift0 : ∫ s in Iic t,
      (spaceTimeTimeDeriv F (s : ℝ) (X s ω) +
       ∑ i : Fin 1, spaceTimeGradCoord F i (s : ℝ) (X s ω) * bX i s ω +
       (1 / 2) * ∑ i : Fin 1, ∑ j : Fin 1,
         spaceTimeHessCoord F i j (s : ℝ) (X s ω) *
           (∑ r : ι, σX i r s ω * σX j r s ω)) ∂nnvolume = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    have htd : spaceTimeTimeDeriv F (s : ℝ) (X s ω) = 0 := by
      rw [spaceTimeTimeDeriv_apply]; exact deriv_const _ _
    simp only [Fin.sum_univ_one, htd, hgrad0, hhess0, bX, σX]
    ring
  have hstoch_eq : multiLocalItoIntegral hB (fun r s ω' ↦
      ∑ i : Fin 1,
        spaceTimeGradCoord F i (s : ℝ) (predictableLeftSample X s ω') * σX i r s ω') t ω =
      multiLocalItoIntegral hB (fun r s ω' ↦ Z s ω' * H r s ω') t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun r _ ↦ hcr r t
  rw [hF_eq t, hF_eq 0, hZ0, hdrift0, add_zero, hstoch_eq] at htN
  dsimp only [Z] at htN
  linarith

end MultiStochasticExpGenDefs

/-! ### Section 2: Martingale, Supermartingale, and Multidimensional Novikov Criterion -/

section MultiNovikov

private lemma prod_le_sum_pow_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hx : ∀ r, 0 ≤ x r) :
    ∏ r : ι, x r ≤ ∑ r : ι, (x r) ^ (Fintype.card ι) := by
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hprod : ∏ r : ι, x r ≤ (x r₀) ^ (Fintype.card ι) := by
    classical
    have hS (S : Finset ι) : ∏ j ∈ S, x j ≤ (x r₀) ^ S.card := by
      induction S using Finset.induction with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
        exact mul_le_mul (hr₀ j (Finset.mem_univ j)) ih
          (Finset.prod_nonneg fun i _ ↦ hx i) (hx r₀)
    simpa using hS Finset.univ
  exact hprod.trans (Finset.single_le_sum (fun r _ ↦ pow_nonneg (hx r) _) (Finset.mem_univ r₀))

private lemma prod_rpow_le_sum_rpow_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hx : ∀ r, 0 ≤ x r) (p : ℝ) :
    (∏ r : ι, x r) ^ p ≤ ∑ r : ι, (x r) ^ (p * (Fintype.card ι : ℝ)) := by
  rw [← Real.finsetProd_rpow Finset.univ x (fun r _ ↦ hx r)]
  have h1 := prod_le_sum_pow_card (fun r ↦ (x r) ^ p) fun r ↦ Real.rpow_nonneg (hx r) p
  refine h1.trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hx r)]

private lemma isStoppingTime_finset_inf_univ {κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {τ : κ → Ω → WithTop ℝ≥0}
    (hτ : ∀ i, IsStoppingTime ℱ (τ i)) :
    IsStoppingTime ℱ (fun ω ↦ Finset.univ.inf fun i ↦ τ i ω) := by
  classical
  have hS (S : Finset κ) : IsStoppingTime ℱ (fun ω ↦ S.inf fun i ↦ τ i ω) := by
    induction S using Finset.induction with
    | empty =>
      exact (fun (t : ℝ≥0) ↦ (@MeasurableSet.empty Ω (ℱ t)).congr
        (Set.ext fun _ ↦ iff_of_false False.elim fun h ↦ (WithTop.coe_lt_top t).not_ge h) :
        IsStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ℝ≥0)))
    | insert a s ha ih =>
      have heq : (fun ω ↦ (insert a s).inf fun i ↦ τ i ω) =
          (τ a) ⊓ fun ω ↦ s.inf fun i ↦ τ i ω := by
        ext ω; exact Finset.inf_insert
      rw [heq]
      exact (hτ a).min ih
  exact hS Finset.univ

private lemma tendsto_finset_inf_univ_top {κ : Type*} [Fintype κ]
    {f : κ → ℕ → WithTop ℝ≥0} (hf : ∀ i, Tendsto (f i) atTop (𝓝 ⊤)) :
    Tendsto (fun n ↦ Finset.univ.inf fun i ↦ f i n) atTop (𝓝 ⊤) := by
  classical
  have hS (S : Finset κ) : Tendsto (fun n ↦ S.inf fun i ↦ f i n) atTop (𝓝 ⊤) := by
    induction S using Finset.induction with
    | empty => simpa only [Finset.inf_empty] using tendsto_const_nhds
    | insert a s ha ih =>
      have heq : (fun n ↦ (insert a s).inf fun i ↦ f i n) =
          fun n ↦ f a n ⊓ s.inf fun i ↦ f i n := by
        ext n; exact Finset.inf_insert
      rw [heq]
      simpa only [top_inf_eq] using (hf a).min ih
  exact hS Finset.univ

private lemma locally_martingale_const_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} (c : ℝ) {X : ℝ≥0 → Ω → ℝ}
    (hX : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ c + X t ω) P := by
  obtain ⟨τ, hτ_loc, hmart⟩ := hX
  refine ⟨τ, hτ_loc, fun n ↦ ?_⟩
  have h1 : Martingale (fun _ (ω' : Ω) ↦ {ω'' | (⊥ : WithTop ℝ≥0) < τ n ω''}.indicator
      (fun _ ↦ c) ω') ℱ P := by
    have hm : StronglyMeasurable[ℱ 0]
        ({ω'' | (⊥ : WithTop ℝ≥0) < τ n ω''}.indicator (fun _ ↦ c)) :=
      stronglyMeasurable_const.indicator ((hτ_loc.isStoppingTime n).measurableSet_gt ⊥)
    refine ⟨fun t ↦ hm.mono (ℱ.mono bot_le), fun s t _ ↦ ?_⟩
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
      (hm.mono (ℱ.mono bot_le)) ((integrable_const ‖c‖).mono'
        (hm.mono (ℱ.le 0)).aestronglyMeasurable
        (.of_forall fun ω ↦ norm_indicator_le_norm_self _ ω)))
  have hpt (t : ℝ≥0) :
      ((fun ω' ↦ {ω'' | (⊥ : WithTop ℝ≥0) < τ n ω''}.indicator (fun _ ↦ c) ω') +
        stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator (X s)) (τ n) t) =
      stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator
        (fun ω ↦ c + X s ω)) (τ n) t := by
    ext ω
    dsimp only [Pi.add_apply, stoppedProcess]
    by_cases h : (⊥ : WithTop ℝ≥0) < τ n ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h, add_zero]
  refine (h1.add (hmart n)).congr (fun t ↦ ?_) fun t ↦ .of_forall fun ω ↦ congr_fun (hpt t) ω
  rw [← hpt t]
  exact (h1.stronglyAdapted t).add ((hmart n).stronglyAdapted t)

private lemma locally_martingale_multiStochasticExpGen
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (multiStochasticExpGen hB H) P := by
  have := hB.isProbabilityMeasure
  let Z := multiStochasticExpGen hB H
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_multiStochasticExpGen hB fun r ↦ (hH r).isStronglyPredictable
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) :=
    ae_continuous_multiStochasticExpGen hB hc hH
  have hK_loc (r : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ Z s ω * H r s ω) :=
    (hH r).mul_continuous_predictable hZ_pred hZ_cont
  have hI_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ
      (fun t ω ↦ 1 + multiLocalItoIntegral hB (fun r s ω' ↦ Z s ω' * H r s ω') t ω) P :=
    locally_martingale_const_add 1 (hB.locally_martingale_multiLocalItoIntegral hc hK_loc)
  exact hZ_pred.isStronglyProgressive.locally_martingale_of_indist hI_loc
    (hB.multiStochasticExpGen_eq_one_add_indist hc hH).symm

private lemma martingale_multiStochasticExpGen_of_itoQuadVar_le_aux
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {M : ℝ} (hQM : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∑ r : ι, itoQuadVar (H r) t ω ≤ M) :
    Martingale (multiStochasticExpGen hB H) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, multiStochasticExpGen hB H t ω ∂P = 1) ∧
      (∀ t : ℝ≥0, MemLp (multiStochasticExpGen hB H t) 2 P) := by
  classical
  have := hB.isProbabilityMeasure
  let Z := multiStochasticExpGen hB H
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_multiStochasticExpGen hB fun r ↦ (hH r).isStronglyPredictable
  have hZ_sa : StronglyAdapted ℱ Z := hZ_pred.stronglyAdapted
  have hQM_coord (r : ι) (t : ℝ≥0) : ∀ᵐ ω ∂P, itoQuadVar (H r) t ω ≤ M :=
    (hQM t).mono fun ω hω ↦ (Finset.single_le_sum (fun r' _ ↦
      itoQuadVar_nonneg (H r') t ω) (Finset.mem_univ r)).trans hω
  have hZ_memLp (t : ℝ≥0) (p : ℝ) (hp : 1 ≤ p) :
      MemLp (Z t) (ENNReal.ofReal p) P := by
    rcases isEmpty_or_nonempty ι with hemp | hne
    · have h1 : Z t = 1 := by ext ω; simp [Z]
      rw [h1]; exact memLp_const 1
    · have hp0 : 0 < p := zero_lt_one.trans_le hp
      let d : ℕ := Fintype.card ι
      have hd_pos : 1 ≤ d := Fintype.card_pos
      have hpd1 : 1 ≤ p * (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      have hterm (r : ι) : Integrable (fun ω ↦
          ((hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r) t ω) ^ (p * (d : ℝ))) P := by
        have hmem := ((hB.coord_isFilteredPreBrownianReal r).memLp_stochasticExp_of_itoQuadVar_le
          (hc r) (hH r) (hQM_coord r t) hpd1).1
        have hn := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal (by positivity)] at hn
        exact hn.congr (.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg
            ((hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _)])
      have hint_p : Integrable (fun ω ↦ (Z t ω) ^ p) P := by
        refine (integrable_finsetSum Finset.univ fun r _ ↦ hterm r).mono'
          ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
            ((hZ_sa t).mono (ℱ.le t)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
        have hnn := Real.rpow_nonneg (multiStochasticExpGen_nonneg hB H t ω) p
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, multiStochasticExpGen_eq_prod]
        exact prod_rpow_le_sum_rpow_card
          (fun r ↦ (hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r) t ω)
          (fun r ↦ (hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _) p
      have haesm : AEStronglyMeasurable (Z t) P := ((hZ_sa t).mono (ℱ.le t)).aestronglyMeasurable
      change eLpNorm (Z t) (ENNReal.ofReal p) P < ∞
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hp0.le]
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) (ne_of_lt ?_)
      rw [lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (multiStochasticExpGen_nonneg _ _ _ _),
          ENNReal.ofReal_rpow_of_pos (multiStochasticExpGen_pos _ _ _ _)],
        ← ofReal_integral_eq_lintegral_ofReal hint_p
          (.of_forall fun _ ↦ Real.rpow_nonneg (multiStochasticExpGen_nonneg _ _ _ _) _)]
      exact ENNReal.ofReal_lt_top
  obtain ⟨τ, hτ_loc, hmart_τ⟩ := locally_martingale_multiStochasticExpGen hB hc hH
  let Zn (n : ℕ) := stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator (Z s)) (τ n)
  have hZn_conv (u : ℝ≥0) :
      Integrable (Z u) P ∧ ∀ A : Set Ω,
        Tendsto (fun n ↦ ∫ ω in A, Zn n u ω ∂P) atTop (𝓝 (∫ ω in A, Z u ω ∂P)) := by
    have hlim_u : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Zn n u ω) atTop (𝓝 (Z u ω)) :=
      hτ_loc.toIsPreLocalizingSequence.ae_tendsto_stoppedProcess Z u
    rcases isEmpty_or_nonempty ι with hemp | hne
    · have h1 : Z = 1 := by ext s ω; simp [Z]
      have hb1 (n : ℕ) : ∫⁻ ω, ‖Zn n u ω‖ₑ ^ (2 : ℝ) ∂P ≤ 1 := by
        refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun ω ↦ ?_).trans_eq (by simp)
        dsimp only [Zn]; rw [h1, stoppedProcess_indicator_comm]
        refine (ENNReal.rpow_le_rpow (eNorm_indicator_le_eNorm_self _ ω) zero_le_two).trans_eq ?_
        dsimp only [stoppedProcess, Pi.one_apply]
        simp
      obtain ⟨hint, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
        one_lt_two ENNReal.one_ne_top
        (fun n ↦ (((hmart_τ n).stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable) hb1 hlim_u
      exact ⟨hint, hset⟩
    · let d : ℕ := Fintype.card ι
      have hd_pos : 1 ≤ d := Fintype.card_pos
      have h2d1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      let B_bd : ℝ≥0∞ :=
        ENNReal.ofReal (∑ _ : ι, Real.exp ((2 * (d : ℝ)) * (2 * (d : ℝ) - 1) / 2 * M))
      have hb_n (n : ℕ) : ∫⁻ ω, ‖Zn n u ω‖ₑ ^ (2 : ℝ) ∂P ≤ B_bd := by
        have hstop_r (r : ι) :
            stoppedProcess ((hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r))
              (τ n) u =ᵐ[P]
              (hB.coord_isFilteredPreBrownianReal r).stochasticExp
                (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u :=
          ((hB.coord_isFilteredPreBrownianReal r).stoppedProcess_stochasticExp_indist
            (hc r) (hH r) (hτ_loc.isStoppingTime n)).ae_eq_eval u
        have hq_cut (r : ι) : ∀ᵐ ω ∂P, itoQuadVar
            (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u ω ≤ M := by
          filter_upwards [(IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist
              (τ := τ n) (hH r)).ae_eq_eval u,
            ae_monotone_itoQuadVar (hH r), hQM_coord r u] with ω hqs hmono hqm
          rw [← hqs]
          by_cases htτ : (u : WithTop ℝ≥0) ≤ τ n ω
          · rw [stoppedProcess_eq_of_le htτ]; exact hqm
          · have hlt := lt_of_not_ge htτ
            cases hτ : τ n ω with
            | top => exact absurd (hτ ▸ le_top) htτ
            | coe v =>
              rw [stoppedProcess_eq_of_ge hlt.le, show (τ n ω).untopA = v by rw [hτ]; rfl]
              exact (hmono (WithTop.coe_le_coe.mp (hτ ▸ hlt.le))).trans hqm
        have hmom_res (r : ι) :=
          (hB.coord_isFilteredPreBrownianReal r).memLp_stochasticExp_of_itoQuadVar_le
            (hc r) ((hH r).ite_le (hτ_loc.isStoppingTime n)) (hq_cut r) h2d1
        have hmom_int (r : ι) :
            Integrable (fun ω ↦ ((hB.coord_isFilteredPreBrownianReal r).stochasticExp
              (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u ω) ^
                (2 * (d : ℝ))) P := by
          have hn := (hmom_res r).1.integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal (by positivity)] at hn
          exact hn.congr (.of_forall fun ω ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg
              ((hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _)])
        have hsq_int : Integrable (fun ω ↦ (stoppedProcess Z (τ n) u ω) ^ 2) P := by
          have hZstop : stoppedProcess Z (τ n) u =ᵐ[P]
              multiStochasticExpGen hB
                (fun r s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u :=
            (stoppedProcess_multiStochasticExpGen_indist hB hc hH
              (hτ_loc.isStoppingTime n)).ae_eq_eval u
          have hint2 : Integrable (fun ω ↦ (multiStochasticExpGen hB
              (fun r s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u ω) ^ (2 : ℝ)) P := by
            refine (integrable_finsetSum Finset.univ fun r _ ↦ hmom_int r).mono'
              ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
                ((stronglyAdapted_multiStochasticExpGen hB
                  (fun r ↦ ((hH r).ite_le (hτ_loc.isStoppingTime n)).isStronglyPredictable)
                  u).mono (ℱ.le u)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
            have hnn := Real.rpow_nonneg (multiStochasticExpGen_nonneg hB
              (fun r s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ n ω' then H r s ω' else 0) u ω) 2
            rw [Real.norm_eq_abs, abs_of_nonneg hnn, multiStochasticExpGen_eq_prod]
            exact prod_rpow_le_sum_rpow_card _ (fun r ↦
              (hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _) 2
          have hmem_cut : MemLp (multiStochasticExpGen hB
              (fun r s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u) 2 P :=
            (memLp_two_iff_integrable_sq
              ((stronglyAdapted_multiStochasticExpGen hB
                (fun r ↦ ((hH r).ite_le (hτ_loc.isStoppingTime n)).isStronglyPredictable)
                u).mono (ℱ.le u)).aestronglyMeasurable).mpr
              (hint2.congr (.of_forall fun ω ↦ by simp))
          exact (hmem_cut.ae_eq hZstop.symm).integrable_sq
        have hle_sum : (fun ω ↦ (stoppedProcess Z (τ n) u ω) ^ 2) ≤ᵐ[P]
            fun ω ↦ ∑ r : ι, ((hB.coord_isFilteredPreBrownianReal r).stochasticExp
              (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u ω) ^
                (2 * (d : ℝ)) := by
          filter_upwards [ae_all_iff.mpr hstop_r] with ω hω
          have hprod : (stoppedProcess Z (τ n) u ω) ^ 2 =
              ∏ r : ι, (stoppedProcess
                ((hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r))
                (τ n) u ω) ^ 2 := by
            rw [show stoppedProcess Z (τ n) u ω =
                ∏ r : ι, stoppedProcess
                  ((hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r)) (τ n) u ω from
              multiStochasticExpGen_eq_prod hB H _ ω, Finset.prod_pow]
          rw [hprod]
          have h1 := prod_le_sum_pow_card
            (fun r ↦ (stoppedProcess
              ((hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r))
              (τ n) u ω) ^ 2) (fun _ ↦ sq_nonneg _)
          refine h1.trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [hω r, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul
            ((hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _),
            Nat.cast_ofNat]
        calc ∫⁻ ω, ‖Zn n u ω‖ₑ ^ (2 : ℝ) ∂P
            ≤ ∫⁻ ω, ‖stoppedProcess Z (τ n) u ω‖ₑ ^ (2 : ℝ) ∂P := by
              refine lintegral_mono fun ω ↦ ?_
              dsimp only [Zn]; rw [stoppedProcess_indicator_comm]
              exact ENNReal.rpow_le_rpow (eNorm_indicator_le_eNorm_self _ ω) zero_le_two
          _ = ENNReal.ofReal (∫ ω, (stoppedProcess Z (τ n) u ω) ^ 2 ∂P) := by
              rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
              refine lintegral_congr fun ω ↦ ?_
              have hnn : 0 ≤ stoppedProcess Z (τ n) u ω :=
                multiStochasticExpGen_nonneg hB H _ ω
              rw [Real.eNorm_eq_ofReal hnn, ENNReal.rpow_two, ENNReal.ofReal_pow hnn 2]
          _ ≤ B_bd := by
              refine ENNReal.ofReal_le_ofReal ?_
              calc ∫ ω, (stoppedProcess Z (τ n) u ω) ^ 2 ∂P
                  ≤ ∫ ω, ∑ r : ι, ((hB.coord_isFilteredPreBrownianReal r).stochasticExp
                      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u ω) ^
                        (2 * (d : ℝ)) ∂P :=
                    integral_mono_ae hsq_int
                      (integrable_finsetSum Finset.univ fun r _ ↦ hmom_int r) hle_sum
                _ = ∑ r : ι, ∫ ω, ((hB.coord_isFilteredPreBrownianReal r).stochasticExp
                      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H r s ω else 0) u ω) ^
                        (2 * (d : ℝ)) ∂P :=
                    integral_finsetSum Finset.univ fun r _ ↦ hmom_int r
                _ ≤ ∑ _ : ι, Real.exp ((2 * (d : ℝ)) * (2 * (d : ℝ) - 1) / 2 * M) :=
                    Finset.sum_le_sum fun r _ ↦ (hmom_res r).2
      obtain ⟨hint, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
        one_lt_two ENNReal.ofReal_ne_top
        (fun n ↦ (((hmart_τ n).stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable) hb_n hlim_u
      exact ⟨hint, hset⟩
  have hmart : Martingale Z ℱ P := by
    refine ⟨hZ_sa, fun s t hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hZn_conv t).1
      (fun A _ _ ↦ (hZn_conv s).1.integrableOn) (fun A hA _ ↦ ?_)
      (hZ_sa s).aestronglyMeasurable).symm
    exact tendsto_nhds_unique ((hZn_conv s).2 A)
      (((hZn_conv t).2 A).congr fun n ↦ ((hmart_τ n).setIntegral_eq hst hA).symm)
  refine ⟨hmart, fun t ↦ ?_, fun t ↦ by simpa using hZ_memLp t 2 (by norm_num)⟩
  have h1 := hmart.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ] at h1
  rw [← h1, integral_congr_ae (multiStochasticExpGen_zero_time_ae_eq hB hc hH)]
  simp

/-- Bounded total quadratic variation implies `multiStochasticExpGen hB H` is a true `L²`
martingale with unit expectation and second moment bounded by `exp M`. -/
theorem IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_of_itoQuadVar_le
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {M : ℝ} (hQM : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∑ r : ι, itoQuadVar (H r) t ω ≤ M) :
    Martingale (multiStochasticExpGen hB H) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, multiStochasticExpGen hB H t ω ∂P = 1) ∧
      (∀ t : ℝ≥0, MemLp (multiStochasticExpGen hB H t) 2 P) ∧
      (∀ t : ℝ≥0, ∫ ω, (multiStochasticExpGen hB H t ω) ^ 2 ∂P ≤ Real.exp M) := by
  have := hB.isProbabilityMeasure
  obtain ⟨hmart, hint1, hmem2⟩ :=
    martingale_multiStochasticExpGen_of_itoQuadVar_le_aux hB hc hH hQM
  refine ⟨hmart, hint1, hmem2, fun t ↦ ?_⟩
  have h2H := martingale_multiStochasticExpGen_of_itoQuadVar_le_aux hB hc
    (fun r ↦ (hH r).const_mul 2) (M := 4 * M) fun u ↦ (hQM u).mono fun ω hω ↦ by
      have hq : (∑ r : ι, itoQuadVar (fun s ω' ↦ 2 * H r s ω') u ω) =
          4 * ∑ r : ι, itoQuadVar (H r) u ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [congr_fun₂ (itoQuadVar_const_mul 2 (H r)) u ω]; ring
      linarith
  have hle_ae : (fun ω ↦ (multiStochasticExpGen hB H t ω) ^ 2) ≤ᵐ[P]
      fun ω ↦ multiStochasticExpGen hB (fun r s ω' ↦ 2 * H r s ω') t ω * Real.exp M := by
    filter_upwards [(multiStochasticExpGen_rpow_indist hB hc hH 2).ae_eq_eval t, hQM t]
      with ω hpow hq
    rw [← Real.rpow_two, hpow, show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (multiStochasticExpGen_nonneg _ _ _ _)
  calc ∫ ω, (multiStochasticExpGen hB H t ω) ^ 2 ∂P
      ≤ ∫ ω, multiStochasticExpGen hB (fun r s ω' ↦ 2 * H r s ω') t ω * Real.exp M ∂P :=
        integral_mono_ae (hmem2 t).integrable_sq ((h2H.1.integrable t).mul_const _) hle_ae
    _ = Real.exp M := by rw [integral_mul_const, h2H.2.1 t, one_mul]

/-- Common localizing sequence bounding total quadratic variation `∑ r, itoQuadVar (H r)`
uniformly by `|ι| * (n + 1)` across a finite index family `ι`. -/
theorem exists_isLocalizingSequence_sum_itoQuadVar_le
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence ℱ τ P ∧ Monotone τ ∧ (∀ n ω, 0 < τ n ω) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∑ r : ι, itoQuadVar (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ n ω' then H r s ω' else 0) t ω ≤
          (Fintype.card ι : ℝ) * ((n : ℝ) + 1) := by
  have hloc (r : ι) := exists_isLocalizingSequence_itoQuadVar_le (hH r)
  choose τr hτr_loc hτr_mono hτr_pos hτr_qv using hloc
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := Finset.univ.inf fun r : ι ↦ τr r n ω
  have hτ_mono : Monotone τ := fun n₁ n₂ hn ω ↦
    Finset.le_inf fun r hr ↦ (Finset.inf_le hr).trans (hτr_mono r hn ω)
  have hτ_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun r ↦ (hτr_loc r).tendsto_top] with ω hω
    exact tendsto_finset_inf_univ_top hω
  refine ⟨τ,
    ⟨⟨fun n ↦ isStoppingTime_finset_inf_univ fun r ↦ (hτr_loc r).isStoppingTime n, hτ_top⟩,
      .of_forall fun ω n₁ n₂ hn ↦ hτ_mono hn ω⟩,
    hτ_mono,
    fun n ω ↦ (Finset.lt_inf_iff (WithTop.coe_lt_top (0 : ℝ≥0))).mpr fun r _ ↦ hτr_pos r n ω,
    fun n ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr fun r ↦ hτr_qv r n,
      ae_all_iff.mpr fun r ↦
        IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist (τ := τ n) (hH r),
      ae_all_iff.mpr fun r ↦
        IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist (τ := τr r n) (hH r),
      ae_all_iff.mpr fun r ↦ ae_monotone_itoQuadVar (hH r)]
      with ω hqv hst hstr hmono t
  have hle_r (r : ι) :
      itoQuadVar (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ n ω' then H r s ω' else 0) t ω ≤
        (n : ℝ) + 1 := by
    have h1 : itoQuadVar (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ n ω' then H r s ω' else 0) t ω ≤
        itoQuadVar (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τr r n ω' then H r s ω' else 0) t ω := by
      rw [← hst r t, ← hstr r t]
      have hτle : τ n ω ≤ τr r n ω := Finset.inf_le (Finset.mem_univ r)
      by_cases ht1 : (t : WithTop ℝ≥0) ≤ τ n ω
      · rw [stoppedProcess_eq_of_le ht1, stoppedProcess_eq_of_le (ht1.trans hτle)]
      · have hlt1 := lt_of_not_ge ht1
        cases h1' : τ n ω with
        | top => exact absurd (h1' ▸ le_top) ht1
        | coe u =>
          rw [stoppedProcess_eq_of_ge hlt1.le, show (τ n ω).untopA = u by rw [h1']; rfl]
          by_cases ht2 : (t : WithTop ℝ≥0) ≤ τr r n ω
          · rw [stoppedProcess_eq_of_le ht2]
            exact hmono r (WithTop.coe_le_coe.mp (h1' ▸ hlt1.le))
          · have hlt2 := lt_of_not_ge ht2
            cases h2' : τr r n ω with
            | top => exact absurd (h2' ▸ le_top) ht2
            | coe v =>
              rw [stoppedProcess_eq_of_ge hlt2.le, show (τr r n ω).untopA = v by rw [h2']; rfl]
              exact hmono r (WithTop.coe_le_coe.mp (h1' ▸ h2' ▸ hτle))
    exact h1.trans (hqv r t)
  calc ∑ r : ι, itoQuadVar (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ n ω' then H r s ω' else 0) t ω
      ≤ ∑ _ : ι, ((n : ℝ) + 1) := Finset.sum_le_sum fun r _ ↦ hle_r r
    _ = (Fintype.card ι : ℝ) * ((n : ℝ) + 1) := by simp; ring

/-- **Supermartingale property of multidimensional Doléans–Dade exponentials**: for any locally
Brownian-integrable `H`, `multiStochasticExpGen hB H` is a nonnegative `(ℱ, P)`-supermartingale
with `∫ ω, multiStochasticExpGen hB H t ω ∂P ≤ 1` for every `t : ℝ≥0`. -/
theorem IsFilteredIndepPreBrownian.supermartingale_multiStochasticExpGen
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) :
    Supermartingale (multiStochasticExpGen hB H) ℱ P := by
  have := hB.isProbabilityMeasure
  have h0_int : Integrable (multiStochasticExpGen hB H 0) P :=
    (integrable_const (1 : ℝ)).congr (multiStochasticExpGen_zero_time_ae_eq hB hc hH).symm
  exact (stronglyAdapted_multiStochasticExpGen hB fun r ↦ (hH r).isStronglyPredictable)
    |>.supermartingale_of_locally_martingale_of_nonneg
      (locally_martingale_multiStochasticExpGen hB hc hH)
      (.of_forall fun ω t ↦ multiStochasticExpGen_nonneg hB H t ω) h0_int

/-- Expectation of `multiStochasticExpGen hB H t` is always bounded above by `1`. -/
theorem IsFilteredIndepPreBrownian.integral_multiStochasticExpGen_le_one
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) (t : ℝ≥0) :
    ∫ ω, multiStochasticExpGen hB H t ω ∂P ≤ 1 := by
  have := hB.isProbabilityMeasure
  have hsup := hB.supermartingale_multiStochasticExpGen hc hH
  have h1 := hsup.setIntegral_le (zero_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ] at h1
  refine h1.trans_eq ?_
  rw [integral_congr_ae (multiStochasticExpGen_zero_time_ae_eq hB hc hH)]
  simp

/-- Stopped multidimensional exponential `t ↦ multiStochasticExpGen hB H (min t T)` is an
`(ℱ, P)`-martingale iff `∫ ω, multiStochasticExpGen hB H T ω ∂P = 1`. -/
theorem IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_min_iff_integral_eq_one
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) (T : ℝ≥0) :
    Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P ↔
      ∫ ω, multiStochasticExpGen hB H T ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hsup := hB.supermartingale_multiStochasticExpGen hc hH
  constructor
  · intro hmart
    have h0 := hmart.setIntegral_eq (i := 0) (j := T) bot_le MeasurableSet.univ
    simp only [setIntegral_univ, min_self, show min (0 : ℝ≥0) T = 0 from min_eq_left bot_le] at h0
    rw [← h0, integral_congr_ae (multiStochasticExpGen_zero_time_ae_eq hB hc hH)]; simp
  · intro hT1
    refine ⟨fun t ↦ (stronglyAdapted_multiStochasticExpGen hB
        (fun r ↦ (hH r).isStronglyPredictable) (min t T)).mono (ℱ.mono (min_le_left t T)),
      fun s t hst ↦ ?_⟩
    have hce_le :
        P[fun ω ↦ multiStochasticExpGen hB H (min t T) ω | ℱ s] ≤ᵐ[P]
          fun ω ↦ multiStochasticExpGen hB H (min s T) ω := by
      rcases le_total s T with hsT | hTs
      · simpa only [min_eq_left hsT] using hsup.2.1 (min s T) (min t T) (min_le_min_right T hst)
      · simp only [min_eq_right hTs, min_eq_right (hTs.trans hst)]
        exact (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
          ((stronglyAdapted_multiStochasticExpGen hB
            (fun r ↦ (hH r).isStronglyPredictable) T).mono (ℱ.mono hTs))
          (hsup.integrable T))).le
    have hint_le (u : ℝ≥0) (hu : u ≤ T) : ∫ ω, multiStochasticExpGen hB H u ω ∂P = 1 :=
      le_antisymm (hB.integral_multiStochasticExpGen_le_one hc hH u) <| by
        rw [← hT1]; simpa only [setIntegral_univ] using hsup.setIntegral_le hu MeasurableSet.univ
    have hdiff_zero : ∫ ω, (multiStochasticExpGen hB H (min s T) ω -
        P[fun ω' ↦ multiStochasticExpGen hB H (min t T) ω' | ℱ s] ω) ∂P = 0 := by
      rw [integral_sub (hsup.integrable (min s T)) integrable_condExp,
        integral_condExp (ℱ.le s), hint_le _ (min_le_right s T),
        hint_le _ (min_le_right t T), sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae (hce_le.mono fun _ hω ↦ sub_nonneg.mpr hω)
      ((hsup.integrable (min s T)).sub integrable_condExp)).mp hdiff_zero).mono
      fun _ hω ↦ (sub_eq_zero.mp hω).symm

/-- Sub-critical scaling step for multidimensional Novikov's criterion: under Novikov's condition
at horizon `T`, `multiStochasticExpGen hB (r • H) T` has expectation `1` for every `r ∈ (0, 1)`. -/
theorem IsFilteredIndepPreBrownian.integral_multiStochasticExpGen_smul_eq_one_of_novikov
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω)) P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ω, multiStochasticExpGen hB (fun k s ω' ↦ r * H k s ω') T ω ∂P = 1 := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_sum_itoQuadVar_le hH
  let Hn : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n k t ω ↦
    if (t : WithTop ℝ≥0) ≤ τ n ω then H k t ω else 0
  let rHn : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n k t ω ↦ r * Hn n k t ω
  have hHn_loc (n : ℕ) (k : ι) : LocallyBrownianIntegrable ℱ P (Hn n k) :=
    (hH k).ite_le (hτ_loc.isStoppingTime n)
  have hrHn_loc (n : ℕ) (k : ι) : LocallyBrownianIntegrable ℱ P (rHn n k) :=
    (hHn_loc n k).const_mul r
  let p : ℝ := (r * (2 - r))⁻¹
  let u : ℝ := 2 - r
  let v : ℝ := (2 - r) / (1 - r)
  have hr2 : 0 < 2 - r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hp_gt : 1 < p := one_lt_inv_iff₀.mpr ⟨mul_pos hr0 hr2, by nlinarith⟩
  have hu_gt : 1 < u := by linarith
  have huv : u.HolderConjugate v := by
    rw [Real.holderConjugate_iff]; refine ⟨hu_gt, ?_⟩; dsimp only [u, v]; field_simp; ring
  have hp_bound (n : ℕ) :
      ∫⁻ ω, ‖multiStochasticExpGen hB (rHn n) T ω‖ₑ ^ p ∂P ≤
        (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * ∑ k : ι, itoQuadVar (H k) T ω) ∂P)) ^ v⁻¹ := by
    have hfactor : ∀ᵐ ω ∂P, ‖multiStochasticExpGen hB (rHn n) T ω‖ₑ ^ p ≤
        (‖multiStochasticExpGen hB (Hn n) T ω‖ₑ ^ u⁻¹) *
          (ENNReal.ofReal (Real.exp ((1 / 2) * ∑ k : ι, itoQuadVar (H k) T ω))) ^ v⁻¹ := by
      have hmul_all := ae_all_iff.mpr fun k : ι ↦
        ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_const_mul_indist
          (hc k) r (hHn_loc n k)).ae_eq_eval T
      have hq_all := ae_all_iff.mpr fun k : ι ↦
        (IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist (τ := τ n) (hH k)).ae_eq_eval T
      have hmono_all := ae_all_iff.mpr fun k : ι ↦ ae_monotone_itoQuadVar (hH k)
      filter_upwards [hmul_all, hq_all, hmono_all] with ω hmul hqstop hqmono
      have hqv_le : ∑ k : ι, itoQuadVar (Hn n k) T ω ≤ ∑ k : ι, itoQuadVar (H k) T ω := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← hqstop k]
        by_cases hT : (T : WithTop ℝ≥0) ≤ τ n ω
        · rw [stoppedProcess_eq_of_le hT]
        · have hlt := lt_of_not_ge hT
          cases hτ : τ n ω with
          | top => exact absurd (hτ ▸ le_top) hT
          | coe s =>
            rw [stoppedProcess_eq_of_ge hlt.le, show (τ n ω).untopA = s by rw [hτ]; rfl]
            exact hqmono k (WithTop.coe_le_coe.mp (hτ ▸ hlt.le))
      rw [Real.eNorm_eq_ofReal (multiStochasticExpGen_nonneg _ _ _ _),
        Real.eNorm_eq_ofReal (multiStochasticExpGen_nonneg _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (multiStochasticExpGen_pos _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (multiStochasticExpGen_pos _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (multiStochasticExpGen_nonneg _ _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [multiStochasticExpGen_apply, multiLocalItoIntegral_apply]
      have hI_eq :
          (∑ k : ι, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (rHn n k) T ω) =
            r * ∑ k : ι, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (Hn n k) T ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hmul k
      have hQ_eq : (∑ k : ι, itoQuadVar (rHn n k) T ω) =
          r ^ 2 * ∑ k : ι, itoQuadVar (Hn n k) T ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦
          congr_fun₂ (itoQuadVar_const_mul r (Hn n k)) T ω
      rw [hI_eq, hQ_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      set I_n := ∑ k : ι, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (Hn n k) T ω
      set Q_n := ∑ k : ι, itoQuadVar (Hn n k) T ω
      set Q := ∑ k : ι, itoQuadVar (H k) T ω
      have hid : (r * I_n - (1 / 2) * (r ^ 2 * Q_n)) * p =
          (I_n - (1 / 2) * Q_n) * u⁻¹ + (1 / 2) * Q_n * v⁻¹ := by
        dsimp only [p, u, v]; field_simp; ring
      rw [hid]
      gcongr
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P huv
      ((((stronglyAdapted_multiStochasticExpGen hB (fun k ↦ (hHn_loc n k).isStronglyPredictable)
        T).mono (ℱ.le T)).aestronglyMeasurable.eNorm).pow_const u⁻¹)
      ((hNov.aemeasurable.ennreal_ofReal).pow_const v⁻¹)
    have hrew1 : (∫⁻ ω, (‖multiStochasticExpGen hB (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ ≤ 1 := by
      have hmart_n := hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hc (hHn_loc n)
        (fun t ↦ (hτ_qv n).mono fun ω hω ↦ hω t)
      rw [lintegral_congr fun ω ↦ by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (zero_lt_one.trans hu_gt).ne', ENNReal.rpow_one,
          Real.eNorm_eq_ofReal (multiStochasticExpGen_nonneg _ _ _ _)],
        ← ofReal_integral_eq_lintegral_ofReal (hmart_n.1.integrable T)
          (.of_forall fun _ ↦ multiStochasticExpGen_nonneg _ _ _ _),
        hmart_n.2.1 T, ENNReal.ofReal_one, ENNReal.one_rpow]
    have hrew2 :
        (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * ∑ k : ι, itoQuadVar (H k) T ω))) ^ v⁻¹) ^
            v ∂P) ^ v⁻¹ =
        (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * ∑ k : ι, itoQuadVar (H k) T ω) ∂P)) ^ v⁻¹ := by
      rw [lintegral_congr fun ω ↦ by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (div_pos hr2 h1r).ne', ENNReal.rpow_one],
        ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    calc ∫⁻ ω, ‖multiStochasticExpGen hB (rHn n) T ω‖ₑ ^ p ∂P
        ≤ _ := lintegral_mono_ae hfactor
      _ ≤ (∫⁻ ω, (‖multiStochasticExpGen hB (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ *
            (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) *
              ∑ k : ι, itoQuadVar (H k) T ω))) ^ v⁻¹) ^ v ∂P) ^ v⁻¹ := by
          simpa only [one_div, Pi.mul_apply] using hhol
      _ ≤ 1 * (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) *
            ∑ k : ι, itoQuadVar (H k) T ω) ∂P)) ^ v⁻¹ := by
          rw [hrew2]; gcongr
      _ = _ := one_mul _
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ multiStochasticExpGen hB (rHn n) T ω) atTop
      (𝓝 (multiStochasticExpGen hB (fun k s ω' ↦ r * H k s ω') T ω)) := by
    have hcongr (n : ℕ) :
        (fun k (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then r * H k t ω else 0) = rHn n := by
      ext k t ω; dsimp only [rHn, Hn]; split_ifs <;> ring
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr fun n ↦
        (stoppedProcess_multiStochasticExpGen_indist hB hc (fun k ↦ (hH k).const_mul r)
          (hτ_loc.isStoppingTime n)).ae_eq_eval T] with ω htop hstop
    refine tendsto_const_nhds.congr' <|
      (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ ?_
    have hs := hstop n; rw [stoppedProcess_eq_of_le hn.le, hcongr n] at hs; exact hs
  obtain ⟨_, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le hp_gt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (div_nonneg hr2.le h1r.le))
      ENNReal.ofReal_ne_top)
    (fun n ↦ ((stronglyAdapted_multiStochasticExpGen hB
      (fun k ↦ (hrHn_loc n k).isStronglyPredictable) T).mono (ℱ.le T)).aestronglyMeasurable)
    hp_bound hlim_ae
  refine tendsto_nhds_unique (by simpa only [setIntegral_univ] using hset univ)
    (tendsto_const_nhds.congr fun n ↦ ?_)
  exact ((hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hc (hrHn_loc n)
    (M := r ^ 2 * ((Fintype.card ι : ℝ) * ((n : ℝ) + 1))) fun t ↦
      (hτ_qv n).mono fun ω hω ↦ by
        have hq : (∑ k : ι, itoQuadVar (rHn n k) t ω) =
            r ^ 2 * ∑ k : ι, itoQuadVar (Hn n k) t ω := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦
            congr_fun₂ (itoQuadVar_const_mul r (Hn n k)) t ω
        rw [hq]
        exact mul_le_mul_of_nonneg_left (hω t) (sq_nonneg r)).2.1 T).symm

/-- **Multidimensional Novikov criterion (unit terminal expectation)**: if
`Integrable (fun ω ↦ Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω)) P`, then
`∫ ω, multiStochasticExpGen hB H T ω ∂P = 1`. -/
theorem IsFilteredIndepPreBrownian.integral_multiStochasticExpGen_eq_one_of_novikov
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω)) P) :
    ∫ ω, multiStochasticExpGen hB H T ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hle_one := hB.integral_multiStochasticExpGen_le_one hc hH T
  have hsup := hB.supermartingale_multiStochasticExpGen hc hH
  let E : ℝ := ∫ ω, multiStochasticExpGen hB H T ω ∂P
  let C : ℝ := ∫ ω, Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω) ∂P
  have hE_nonneg : 0 ≤ E := integral_nonneg fun _ ↦ multiStochasticExpGen_nonneg _ _ _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one <| by
    have h1 := integral_mono (integrable_const (1 : ℝ)) hNov fun ω ↦
      Real.one_le_exp (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun r _ ↦ itoQuadVar_nonneg (H r) T ω))
    simpa only [integral_const, probReal_univ, one_smul] using h1
  have hr_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 ≤ E ^ r * C ^ (1 - r) := by
    have hconj : r⁻¹.HolderConjugate (1 - r)⁻¹ := by
      rw [Real.holderConjugate_iff]
      refine ⟨one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩, ?_⟩; rw [inv_inv, inv_inv]; ring
    have h1 := hB.integral_multiStochasticExpGen_smul_eq_one_of_novikov hc hH hNov hr0 hr1
    have hfactor : ∀ᵐ ω ∂P,
        ENNReal.ofReal (multiStochasticExpGen hB (fun k s ω' ↦ r * H k s ω') T ω) ≤
        (ENNReal.ofReal (multiStochasticExpGen hB H T ω)) ^ r *
          (ENNReal.ofReal (Real.exp ((1 / 2) * ∑ k : ι, itoQuadVar (H k) T ω))) ^ (1 - r) := by
      have hmul_all := ae_all_iff.mpr fun k : ι ↦
        ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_const_mul_indist
          (hc k) r (hH k)).ae_eq_eval T
      filter_upwards [hmul_all] with ω hmul
      rw [ENNReal.ofReal_rpow_of_pos (multiStochasticExpGen_pos _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (multiStochasticExpGen_nonneg _ _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [multiStochasticExpGen_apply, multiLocalItoIntegral_apply]
      have hI_eq :
          (∑ k : ι, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
              (fun s ω' ↦ r * H k s ω') T ω) =
            r * ∑ k : ι, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H k) T ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hmul k
      have hQ_eq : (∑ k : ι, itoQuadVar (fun s ω' ↦ r * H k s ω') T ω) =
          r ^ 2 * ∑ k : ι, itoQuadVar (H k) T ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦
          congr_fun₂ (itoQuadVar_const_mul r (H k)) T ω
      rw [hI_eq, hQ_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      set I_tot := ∑ k : ι, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H k) T ω
      set Q_tot := ∑ k : ι, itoQuadVar (H k) T ω
      have hQ_nn : 0 ≤ Q_tot := Finset.sum_nonneg fun k _ ↦ itoQuadVar_nonneg (H k) T ω
      have hnn : 0 ≤ (1 / 2) * (1 - r) ^ 2 * Q_tot :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hQ_nn
      linarith [show (I_tot - (1 / 2) * Q_tot) * r + (1 / 2) * Q_tot * (1 - r) -
          (r * I_tot - (1 / 2) * (r ^ 2 * Q_tot)) =
          (1 / 2) * (1 - r) ^ 2 * Q_tot by ring]
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj
      (((hsup.integrable T).aemeasurable.ennreal_ofReal).pow_const r)
      ((hNov.aemeasurable.ennreal_ofReal).pow_const (1 - r))
    have hlint1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by
      have hlhs : (1 : ℝ≥0∞) =
          ∫⁻ ω, ENNReal.ofReal (multiStochasticExpGen hB (fun k s ω' ↦ r * H k s ω') T ω) ∂P := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((hB.supermartingale_multiStochasticExpGen hc (fun k ↦ (hH k).const_mul r)).integrable T)
          (.of_forall fun _ ↦ multiStochasticExpGen_nonneg _ _ _ _), h1, ENNReal.ofReal_one]
      have hrewE : (∫⁻ ω, ((ENNReal.ofReal (multiStochasticExpGen hB H T ω)) ^ r) ^ r⁻¹ ∂P) ^
            (1 / r⁻¹) = ENNReal.ofReal E ^ r := by
        rw [one_div, inv_inv, lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal (hsup.integrable T)
            (.of_forall fun _ ↦ multiStochasticExpGen_nonneg _ _ _ _)]
      have hrewC :
          (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) *
              ∑ k : ι, itoQuadVar (H k) T ω))) ^ (1 - r)) ^ (1 - r)⁻¹ ∂P) ^ (1 / (1 - r)⁻¹) =
            ENNReal.ofReal C ^ (1 - r) := by
        rw [show (1 : ℝ) / (1 - r)⁻¹ = 1 - r by rw [one_div, inv_inv], lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (sub_pos.mpr hr1).ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      calc (1 : ℝ≥0∞) = _ := hlhs
        _ ≤ _ := lintegral_mono_ae hfactor
        _ ≤ _ := by simpa only [Pi.mul_apply] using hhol
        _ = ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by rw [hrewE, hrewC]
    rw [ENNReal.ofReal_rpow_of_nonneg hE_nonneg hr0.le,
      ENNReal.ofReal_rpow_of_nonneg hC_pos.le (sub_pos.mpr hr1).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hE_nonneg _), ← ENNReal.ofReal_one] at hlint1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hE_nonneg _)
      (Real.rpow_nonneg hC_pos.le _))).mp hlint1
  have hE_pos : 0 < E := by
    by_contra hE0
    have hhalf := hr_ineq (r := 1 / 2) (by norm_num) (by norm_num)
    rw [le_antisymm (le_of_not_gt hE0) hE_nonneg, Real.zero_rpow (by norm_num), zero_mul] at hhalf
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ E ^ (1 - (n + 2 : ℝ)⁻¹) * C ^ (1 - (1 - (n + 2 : ℝ)⁻¹)))
      atTop (𝓝 E) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (n + 2 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ ↦ 1 - (1 - (n + 2 : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_zero, mul_one] using
      ((Real.continuousAt_const_rpow hE_pos.ne').tendsto.comp h1).mul
        ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp h2)
  exact le_antisymm hle_one <| ge_of_tendsto hlim (.of_forall fun n ↦ by
    have hn : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    exact hr_ineq (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))
      (sub_lt_self 1 (inv_pos.mpr hn)))

/-- **Multidimensional Novikov criterion (martingale on `[0, T]`)**: under Novikov's condition at
horizon `T`, `t ↦ multiStochasticExpGen hB H (min t T)` is a true `(ℱ, P)`-martingale. -/
theorem IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_min_of_novikov
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω)) P) :
    Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P :=
  (hB.martingale_multiStochasticExpGen_min_iff_integral_eq_one hc hH T).mpr
    (hB.integral_multiStochasticExpGen_eq_one_of_novikov hc hH hNov)

/-- **Global multidimensional Novikov criterion**: if Novikov's condition holds for all `T : ℝ≥0`,
`multiStochasticExpGen hB H` is a global `(ℱ, P)`-martingale. -/
theorem IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_of_novikov
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    (hNov : ∀ T : ℝ≥0,
      Integrable (fun ω ↦ Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω)) P) :
    Martingale (multiStochasticExpGen hB H) ℱ P := by
  refine ⟨stronglyAdapted_multiStochasticExpGen hB fun r ↦ (hH r).isStronglyPredictable,
    fun s t hst ↦ ?_⟩
  have hm := (hB.martingale_multiStochasticExpGen_min_of_novikov hc hH (hNov t)).condExp_ae_eq hst
  simpa only [min_self, min_eq_left hst] using hm

/-- **Bounded integrand criterion on `[0, T]`**: if `∀ r, ∀ s ∈ Ioc 0 T, ∀ ω, |H r s ω| ≤ K`, then
`t ↦ multiStochasticExpGen hB H (min t T)` is a true `(ℱ, P)`-martingale,
`∫ ω, multiStochasticExpGen hB H T ω ∂P = 1`, and `multiStochasticExpGen hB H T ∈ L^p(P)` for all
`p ≥ 1`. -/
theorem IsFilteredIndepPreBrownian.martingale_multiStochasticExpGen_of_bdd_on_Ioc
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    (T : ℝ≥0) {K : ℝ} (hHb : ∀ r, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H r s ω| ≤ K) :
    (∀ p : ℝ, 1 ≤ p → MemLp (multiStochasticExpGen hB H T) (ENNReal.ofReal p) P) ∧
      (∫ ω, multiStochasticExpGen hB H T ω ∂P = 1) ∧
      Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P := by
  have := hB.isProbabilityMeasure
  have hqv_coord (r : ι) : ∀ᵐ ω ∂P, itoQuadVar (H r) T ω ≤ K ^ 2 * (T : ℝ) :=
    (hH r).ae_integrableOn_sq.mono fun ω hsq ↦ by
      rw [itoQuadVar_apply]
      calc ∫ s in Ioc 0 T, (H r s ω) ^ 2 ∂nnvolume
          ≤ ∫ _ in Ioc 0 T, K ^ 2 ∂nnvolume :=
            setIntegral_mono_on (hsq T)
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun s hs ↦ by
                rw [← sq_abs (H r s ω)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hHb r s hs ω) 2
        _ = K ^ 2 * (T : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, mul_comm]
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω)) P := by
    have hsum_qv : ∀ᵐ ω ∂P, ∑ r : ι, itoQuadVar (H r) T ω ≤
        (Fintype.card ι : ℝ) * (K ^ 2 * (T : ℝ)) :=
      (ae_all_iff.mpr hqv_coord).mono fun ω hω ↦
        (Finset.sum_le_sum fun r _ ↦ hω r).trans_eq (by simp)
    refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
      (((Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
        (isStronglyPredictable_itoQuadVar (hH r).isStronglyPredictable).stronglyAdapted T).mono
        (ℱ.le T)).aestronglyMeasurable.const_mul _))
      (Real.exp ((1 / 2) * ((Fintype.card ι : ℝ) * (K ^ 2 * (T : ℝ)))))
      (hsum_qv.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by norm_num)))
  have hint1 := hB.integral_multiStochasticExpGen_eq_one_of_novikov hc hH hNov
  have hmart := (hB.martingale_multiStochasticExpGen_min_iff_integral_eq_one hc hH T).mpr hint1
  refine ⟨fun p hp ↦ ?_, hint1, hmart⟩
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have h1 : multiStochasticExpGen hB H T = 1 := by
      ext ω; simp
    rw [h1]; exact memLp_const 1
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    let d : ℕ := Fintype.card ι
    have hd_pos : 1 ≤ d := Fintype.card_pos
    have hpd1 : 1 ≤ p * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      nlinarith
    have hterm (r : ι) : Integrable (fun ω ↦
        ((hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r) T ω) ^ (p * (d : ℝ))) P := by
      have hmem := ((hB.coord_isFilteredPreBrownianReal r).memLp_stochasticExp_of_itoQuadVar_le
        (hc r) (hH r) (hqv_coord r) hpd1).1
      have hn := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by positivity)] at hn
      exact hn.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg
          ((hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _)])
    have hint_p : Integrable (fun ω ↦ (multiStochasticExpGen hB H T ω) ^ p) P := by
      refine (integrable_finsetSum Finset.univ fun r _ ↦ hterm r).mono'
        ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
          ((stronglyAdapted_multiStochasticExpGen hB
            (fun r ↦ (hH r).isStronglyPredictable) T).mono
            (ℱ.le T)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
      have hnn := Real.rpow_nonneg (multiStochasticExpGen_nonneg hB H T ω) p
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, multiStochasticExpGen_eq_prod]
      exact prod_rpow_le_sum_rpow_card
        (fun r ↦ (hB.coord_isFilteredPreBrownianReal r).stochasticExp (H r) T ω)
        (fun r ↦ (hB.coord_isFilteredPreBrownianReal r).stochasticExp_nonneg _ _ _) p
    have haesm : AEStronglyMeasurable (multiStochasticExpGen hB H T) P :=
      ((stronglyAdapted_multiStochasticExpGen hB
        (fun r ↦ (hH r).isStronglyPredictable) T).mono (ℱ.le T)).aestronglyMeasurable
    change eLpNorm (multiStochasticExpGen hB H T) (ENNReal.ofReal p) P < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) (ne_of_lt ?_)
    rw [lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (multiStochasticExpGen_nonneg _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (multiStochasticExpGen_pos _ _ _ _)],
      ← ofReal_integral_eq_lintegral_ofReal hint_p
        (.of_forall fun _ ↦ Real.rpow_nonneg (multiStochasticExpGen_nonneg _ _ _ _) _)]
    exact ENNReal.ofReal_lt_top

end MultiNovikov

/-! ### Section 3: Canonical Nontrivial Two-Dimensional Wiener-Space Witness -/

section MultiNovikovWitness

/-- **Canonical `[Nontrivial]` two-dimensional Wiener-space witness for `multiStochasticExpGen`**:
on `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with `piGluedWienerMeasure (Fin 2)` and the constant
nonzero drift `H i _ _ = ![1, -1] i`, `multiStochasticExpGen` is a strictly positive global
martingale with unit expectation at all times and nontrivial second moment `exp 2 > 1` at time
`1`. -/
theorem exists_piGluedWiener_multiStochasticExpGen_witness :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))))
      (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2))
        (piGluedWienerMeasure (Fin 2))),
      let H : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ := fun i _ _ ↦ ![1, -1] i
      Martingale (multiStochasticExpGen hB H) ℱ (piGluedWienerMeasure (Fin 2)) ∧
      (∀ t : ℝ≥0,
        ∫ ω, multiStochasticExpGen hB H t ω ∂(piGluedWienerMeasure (Fin 2)) = 1) ∧
      (∀ t ω, 0 < multiStochasticExpGen hB H t ω) ∧
      ∫ ω, (multiStochasticExpGen hB H 1 ω) ^ 2 ∂(piGluedWienerMeasure (Fin 2)) = Real.exp 2 ∧
      1 < ∫ ω, (multiStochasticExpGen hB H 1 ω) ^ 2 ∂(piGluedWienerMeasure (Fin 2)) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B := piGluedWienerProcess (Fin 2)
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
      fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
        have h01 := congrArg (fun ω : Ω ↦ ω 0 0 0) h
        norm_num at h01⟩
  have hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  let ℱ := Filtration.natural (fun u (ω : Ω) (i : Fin 2) ↦ B i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hc (r : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 2)).ae_continuous r
  let H : Fin 2 → ℝ≥0 → Ω → ℝ := fun i _ _ ↦ ![1, -1] i
  have hH (r : Fin 2) : LocallyBrownianIntegrable ℱ P (H r) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      exact memLp_const (![1, -1] r)⟩
  have hbdd (T : ℝ≥0) : ∀ r : Fin 2, ∀ s ∈ Set.Ioc 0 T, ∀ ω : Ω, |H r s ω| ≤ 1 := by
    intro r _ _ _; fin_cases r <;> simp [H]
  have hres (T : ℝ≥0) :=
    hB.martingale_multiStochasticExpGen_of_bdd_on_Ioc hc hH T (hbdd T)
  have hmart : Martingale (multiStochasticExpGen hB H) ℱ P := by
    refine ⟨stronglyAdapted_multiStochasticExpGen hB fun r ↦ (hH r).isStronglyPredictable,
      fun s t hst ↦ ?_⟩
    simpa only [min_self, min_eq_left hst] using (hres t).2.2.condExp_ae_eq hst
  have hqv1 (r : Fin 2) (ω : Ω) : itoQuadVar (H r) 1 ω = 1 := by
    rw [itoQuadVar_apply]
    have hsq : (fun s : ℝ≥0 ↦ (H r s ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext s; fin_cases r <;> simp [H]
    rw [hsq, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_one, ENNReal.toReal_one, mul_one]
  have h2H_bdd : ∀ r : Fin 2, ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω : Ω, |2 * H r s ω| ≤ 2 := by
    intro r _ _ _; fin_cases r <;> simp [H]
  have h2H_int1 : ∫ ω, multiStochasticExpGen hB (fun r s ω' ↦ 2 * H r s ω') 1 ω ∂P = 1 :=
    (hB.martingale_multiStochasticExpGen_of_bdd_on_Ioc hc
      (fun r ↦ (hH r).const_mul 2) 1 h2H_bdd).2.1
  have hsq_eq : ∫ ω, (multiStochasticExpGen hB H 1 ω) ^ 2 ∂P = Real.exp 2 := by
    have hae : (fun ω ↦ (multiStochasticExpGen hB H 1 ω) ^ 2) =ᵐ[P]
        fun ω ↦ multiStochasticExpGen hB (fun r s ω' ↦ 2 * H r s ω') 1 ω * Real.exp 2 := by
      filter_upwards [(multiStochasticExpGen_rpow_indist hB hc hH 2).ae_eq_eval 1] with ω hω
      rw [← Real.rpow_two, hω, show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul,
        Fin.sum_univ_two, hqv1 0 ω, hqv1 1 ω, show (1 : ℝ) + 1 = 2 by norm_num]
    rw [integral_congr_ae hae, integral_mul_const, h2H_int1, one_mul]
  refine ⟨hnt, ℱ, hB, hmart, fun t ↦ (hres t).2.1, multiStochasticExpGen_pos hB H, hsq_eq, ?_⟩
  rw [hsq_eq]
  exact Real.one_lt_exp_iff.mpr two_pos

end MultiNovikovWitness

end ProbabilityTheory

end
