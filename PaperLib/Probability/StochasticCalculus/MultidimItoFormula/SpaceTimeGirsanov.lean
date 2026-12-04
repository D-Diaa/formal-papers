module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeNovikov
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Algebra.BigOperators.Fin

/-!
# Multidimensional Space-Time Girsanov Drift-Transformation Theorem

This module establishes the multidimensional Girsanov change-of-measure theorem on arbitrary raw
filtered probability spaces `(Ω, ℱ, P)` carrying finite families `B : ι → ℝ≥0 → Ω → ℝ` of
independent filtered continuous pre-Brownian motions and locally Brownian-integrable predictable
drifts `H : ι → ℝ≥0 → Ω → ℝ`, under standard Lean axioms:

1. **Joint complex exponential martingale under Girsanov measure**
   (`IsFilteredIndepPreBrownian.martingale_jointLevyComplexExp_multiGirsanov`):
   For `Q = girsanovMeasure P (multiStochasticExpGen hB H) T`, when
   `t ↦ multiStochasticExpGen hB H (min t T)` is an `(ℱ, P)`-martingale, the multidimensional
   space-time Itô formula on bounded drifts followed by quadratic-variation localization and
   Scheffé dominated convergence shows that `jointLevyComplexExp θ B^H` is a complex
   `(ℱ, Q)`-martingale for every `θ : ι → ℝ`.
2. **Multidimensional Girsanov theorem**
   (`IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov`,
   `IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov_of_novikov`,
   `IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov_of_bdd_on_Ioc`):
   `Q` is a probability measure mutually absolutely continuous with `P`, and
   `B^H_r(t) = girsanovDrift (B r) (H r) T t` is a family of independent filtered continuous
   pre-Brownian motions on `(Ω, ℱ, Q)`.
3. **Canonical nontrivial two-dimensional witness**:
   `exists_piGluedWiener_girsanov_witness` on `Fin 2 → ℕ → C(unitInterval, ℝ)`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_jointLevyComplexExp_multiGirsanov`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov`
* `IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov_of_novikov`
* `IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov_of_bdd_on_Ioc`
* `ProbabilityTheory.exists_piGluedWiener_girsanov_witness`
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Joint Complex Exponential Martingale via Space-Time Itô and Localization -/

section MultiGirsanovHelpers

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

private lemma stoppedProcess_const_eq_min {Ω β : Type*} (X : ℝ≥0 → Ω → β) (T u : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) u ω = X (min u T) ω := by
  by_cases hu : u ≤ T
  · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hu),
      min_eq_left hu]
  · have hTu : T ≤ u := (lt_of_not_ge hu).le
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hTu),
      min_eq_right hTu]; rfl

private def multiGirsanovComplexExp {ι Ω : Type*} [Fintype ι] (B H : ι → ℝ≥0 → Ω → ℝ)
    (Z : ℝ≥0 → Ω → ℝ) (θ : ι → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I *
    ((∑ r : ι, θ r * (B r t ω - ∫ s in Ioc 0 t, H r s ω ∂nnvolume) : ℝ) : ℂ) +
    (1 / 2 : ℂ) * ((∑ r : ι, θ r ^ 2 : ℝ) : ℂ) * t) * (Z t ω : ℂ)

private lemma norm_multiGirsanovComplexExp {ι Ω : Type*} [Fintype ι] {B H : ι → ℝ≥0 → Ω → ℝ}
    {Z : ℝ≥0 → Ω → ℝ} {θ : ι → ℝ} {t : ℝ≥0} {ω : Ω} (hZ : 0 ≤ Z t ω) :
    ‖multiGirsanovComplexExp B H Z θ t ω‖ =
      Real.exp ((1 / 2) * (∑ r : ι, θ r ^ 2) * (t : ℝ)) * Z t ω := by
  rw [multiGirsanovComplexExp, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hZ]; congr 2
  have hcast : Complex.I *
      ((∑ r : ι, θ r * (B r t ω - ∫ s in Ioc 0 t, H r s ω ∂nnvolume) : ℝ) : ℂ) +
      (1 / 2 : ℂ) * ((∑ r : ι, θ r ^ 2 : ℝ) : ℂ) * (t : ℂ) =
      Complex.I * ((∑ r : ι, θ r * (B r t ω - ∫ s in Ioc 0 t, H r s ω ∂nnvolume) : ℝ) : ℂ) +
      (((1 / 2) * (∑ r : ι, θ r ^ 2) * (t : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_im, sub_zero, zero_add, Complex.ofReal_re]

private lemma multiGirsanovComplexExp_aestronglyMeasurable {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    (θ : ι → ℝ) (t : ℝ≥0) :
    AEStronglyMeasurable (multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ t) P := by
  have h1_pred : IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
    show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
      stronglyMeasurable_const
  have hI (r : ι) : StronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, H r s ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, H r s ω ∂nnvolume) =
        itoCovariation (H r) (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    exact heq ▸ ((isStronglyPredictable_itoCovariation (hH r).isStronglyPredictable
      h1_pred).stronglyAdapted t).mono (ℱ.le t)
  have hS : StronglyMeasurable
      (fun ω ↦ ∑ r : ι, θ r * (B r t ω - ∫ s in Ioc 0 t, H r s ω ∂nnvolume)) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
      ((((hB.coord_isFilteredPreBrownianReal r).adapted t).stronglyMeasurable.mono (ℱ.le t)).sub
        (hI r)).const_mul (θ r)
  have hZ : StronglyMeasurable (multiStochasticExpGen hB H t) :=
    (stronglyAdapted_multiStochasticExpGen hB
      (fun r ↦ (hH r).isStronglyPredictable) t).mono (ℱ.le t)
  have harg : StronglyMeasurable (fun ω ↦ Complex.I *
      ((∑ r : ι, θ r * (B r t ω - ∫ s in Ioc 0 t, H r s ω ∂nnvolume) : ℝ) : ℂ) +
      (1 / 2 : ℂ) * ((∑ r : ι, θ r ^ 2 : ℝ) : ℂ) * t) :=
    ((Complex.continuous_ofReal.comp_stronglyMeasurable hS).const_mul _).add
      stronglyMeasurable_const
  exact ((Complex.continuous_exp.comp_stronglyMeasurable harg).mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZ)).aestronglyMeasurable

private lemma lintegral_sq_norm_multiGirsanovComplexExp_le {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {M : ℝ}
    (hQM : ∀ w : ℝ≥0, ∀ᵐ ω ∂P, ∑ r : ι, itoQuadVar (H r) w ω ≤ M) (θ : ι → ℝ) (t : ℝ≥0) :
    ∫⁻ ω, ‖multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ t ω‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (Real.exp ((∑ r : ι, θ r ^ 2) * (t : ℝ) + M)) := by
  have := hB.isProbabilityMeasure
  have hmart := hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hc hH hQM
  have hpt (ω : Ω) :
      ‖multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ t ω‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp ((∑ r : ι, θ r ^ 2) * (t : ℝ)) *
        (multiStochasticExpGen hB H t ω) ^ 2) := by
    have hZnn := multiStochasticExpGen_nonneg hB H t ω
    rw [ENNReal.rpow_two, ← eNorm_pow, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      norm_pow, norm_multiGirsanovComplexExp hZnn, mul_pow, ← Real.exp_nat_mul]; congr 1
    rw [show ((2 : ℕ) : ℝ) * (1 / 2 * (∑ r : ι, θ r ^ 2) * (t : ℝ)) =
      (∑ r : ι, θ r ^ 2) * (t : ℝ) by push_cast; ring]
  calc ∫⁻ ω, ‖multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ t ω‖ₑ ^ (2 : ℝ) ∂P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ r : ι, θ r ^ 2) * (t : ℝ)) *
          (multiStochasticExpGen hB H t ω) ^ 2) ∂P := lintegral_congr hpt
    _ = ENNReal.ofReal (∫ ω, Real.exp ((∑ r : ι, θ r ^ 2) * (t : ℝ)) *
          (multiStochasticExpGen hB H t ω) ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((hmart.2.2.1 t).integrable_sq.const_mul _)
          (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).symm
    _ ≤ ENNReal.ofReal (Real.exp ((∑ r : ι, θ r ^ 2) * (t : ℝ) + M)) := by
        rw [integral_const_mul, Real.exp_add]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hmart.2.2.2 t) (Real.exp_pos _).le)

private lemma tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ ∫ s in Ioc 0 t, Hm m s ω ∂nnvolume) atTop
      (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) := by
  have h1_pred : IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
    show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
      stronglyMeasurable_const
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const 1⟩
  have hL1_prod : Tendsto (fun m ↦ eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 1
      ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hfin : ((timeMeasure t).prod P) univ ≠ ∞ := measure_ne_top _ _
    have hupper : Tendsto (fun m ↦
        eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          ((timeMeasure t).prod P univ) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ))) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hL2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
      fun m ↦ ?_
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (timeMeasure t).prod P) (p := 1) (q := 2)
        (by norm_num)
        (((hHm_bi m).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)).aestronglyMeasurable
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_prod (fun _ ↦ bot_le)
      fun m ↦ ?_)
  have hd := ((hHm_bi m).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)
  have hsm_I (G : ℝ≥0 → Ω → ℝ) (hG : IsStronglyPredictable ℱ G) :
      AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) P := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) =
        itoCovariation G (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    exact heq ▸ (((isStronglyPredictable_itoCovariation hG
      h1_pred).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm ((hsm_I (Hm m) (hHm_bi m).isStronglyPredictable).sub
      (hsm_I H hH_bi.isStronglyPredictable)),
    eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    lintegral_prod_symm _ hd.aestronglyMeasurable.eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [(hHm_bi m).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
    hH_bi.locallyBrownianIntegrable.ae_integrableOn_mul h1_loc] with ω h1 h2
  have h1' : IntegrableOn (fun s ↦ Hm m s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h1 t
  have h2' : IntegrableOn (fun s ↦ H s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h2 t
  rw [Pi.sub_apply, ← integral_sub h1' h2', timeMeasure_def, ← nnvolume_def]
  exact eNorm_integral_le_lintegral_eNorm _

private lemma tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ℕ → Ω → ℂ} {g : Ω → ℂ}
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hf_sm : ∀ n, AEStronglyMeasurable (f n) P) (hg_sm : AEStronglyMeasurable g P)
    (hu_int : ∀ n, Integrable (u n) P) (hv_int : Integrable v P) (hv_nn : 0 ≤ᵐ[P] v)
    (hf_le : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ u n ω) (hg_le : ∀ᵐ ω ∂P, ‖g ω‖ ≤ v ω)
    (hf_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hu_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (v ω)))
    (hu_eq : ∀ n, ∫ ω, u n ω ∂P = ∫ ω, v ω ∂P) (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop (𝓝 (∫ ω in A, g ω ∂P)) := by
  have hf_int (n : ℕ) : Integrable (f n) P := (hu_int n).mono' (hf_sm n) (hf_le n)
  have hg_int : Integrable g P := hv_int.mono' hg_sm hg_le
  have hd_int (n : ℕ) : Integrable (fun ω ↦ ‖f n ω - g ω‖) P := ((hf_int n).sub hg_int).norm
  have hw_int (n : ℕ) : Integrable (fun ω ↦ max (2 * v ω - (u n ω + v ω - ‖f n ω - g ω‖)) 0) P :=
    ((hv_int.const_mul 2).sub (((hu_int n).add hv_int).sub (hd_int n))).pos_part
  have hw_zero : Tendsto (fun n ↦
      ∫ ω, max (2 * v ω - (u n ω + v ω - ‖f n ω - g ω‖)) 0 ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ ↦ (0 : ℝ)) (fun ω ↦ 2 * v ω) (fun n ↦ (hw_int n).aestronglyMeasurable)
      (hv_int.const_mul 2)
      (fun n ↦ ((hf_le n).and (hg_le.and hv_nn)).mono fun ω ⟨h1, h2, hvω⟩ ↦ by
        change 0 ≤ v ω at hvω
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [norm_sub_le (f n ω) (g ω)]) (by linarith))
      ((hf_ae.and hu_ae).mono fun ω ⟨hfω, huω⟩ ↦ by
        have h1 := (huω.add (tendsto_const_nhds (x := v ω))).sub
          ((hfω.sub (tendsto_const_nhds (x := g ω))).norm)
        simpa only [sub_self, norm_zero, sub_zero, two_mul, max_self] using
          ((tendsto_const_nhds (x := 2 * v ω)).sub h1).max (tendsto_const_nhds (x := (0 : ℝ))))
  have hL1 : Tendsto (fun n ↦ ∫ ω, ‖f n ω - g ω‖ ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        have hsub1 : Integrable (fun ω ↦ u n ω + v ω) P := (hu_int n).add hv_int
        have hsub2 : Integrable (fun ω ↦ u n ω + v ω - ‖f n ω - g ω‖) P := hsub1.sub (hd_int n)
        have heq : ∫ ω, ‖f n ω - g ω‖ ∂P =
            ∫ ω, (2 * v ω - (u n ω + v ω - ‖f n ω - g ω‖)) ∂P := by
          rw [integral_sub (hv_int.const_mul 2) hsub2, integral_sub hsub1 (hd_int n),
            integral_add (hu_int n) hv_int, integral_const_mul, hu_eq n]; ring
        rw [heq]
        exact integral_mono ((hv_int.const_mul 2).sub hsub2) (hw_int n) fun _ ↦ le_max_left _ _)
      hw_zero
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hL1.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hf_int n).integrableOn hg_int.integrableOn]
  exact (norm_integral_le_integral_norm _).trans_lt
    ((setIntegral_le_integral (hd_int n) (.of_forall fun _ ↦ norm_nonneg _)).trans_lt hn)

private lemma setIntegral_multiGirsanovComplexExp_of_bdd
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {K : ℝ} (_hK : 0 ≤ K) (hHb : ∀ r u ω, |H r u ω| ≤ K)
    {M : ℝ} (hQM : ∀ w : ℝ≥0, ∀ᵐ ω ∂P, ∑ r : ι, itoQuadVar (H r) w ω ≤ M)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ t ω ∂P =
      ∫ ω in A, multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ s ω ∂P := by
  have := hB.isProbabilityMeasure
  have hZ_mart := hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hc hH hQM
  let c : ℝ := (1 / 2) * ∑ r : ι, θ r ^ 2
  let F (φ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ x ↦ Real.exp (x 1) * Real.cos (x 0 - φ)
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have hF (φ : ℝ) : IsSpaceTimeC12 (F φ) := by
    let π0 := p0.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
    let π1 := p1.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
    have hc2 : ContDiff ℝ 2 (Function.uncurry (F φ)) :=
      (Real.contDiff_exp.comp π1.contDiff).mul
        (Real.contDiff_cos.comp (π0.contDiff.sub contDiff_const))
    exact hc2.isSpaceTimeC12
  let Y0 : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∑ r : ι, θ r * (B r u ω - ∫ v in Ioc 0 u, H r v ω ∂nnvolume)
  let Y1 : ℝ≥0 → Ω → ℝ := fun u ω ↦
    multiLocalItoIntegral hB H u ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) u ω + c * (u : ℝ)
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun u ω ↦ WithLp.toLp 2 ![Y0 u ω, Y1 u ω]
  have h1_pred : IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
    show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
      stronglyMeasurable_const
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const 1⟩
  have hX_ad : Adapted ℱ X := fun u ↦ by
    have hI (r : ι) : StronglyMeasurable[ℱ u] (fun ω ↦ ∫ v in Ioc 0 u, H r v ω ∂nnvolume) := by
      have heq : (fun ω ↦ ∫ v in Ioc 0 u, H r v ω ∂nnvolume) =
          itoCovariation (H r) (1 : ℝ≥0 → Ω → ℝ) u := by ext ω; simp [itoCovariation_apply]
      exact heq ▸ (isStronglyPredictable_itoCovariation (hH r).isStronglyPredictable
        h1_pred).stronglyAdapted u
    let : MeasurableSpace Ω := ℱ u
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
        (((hB.coord_isFilteredPreBrownianReal r).adapted u).stronglyMeasurable.sub
          (hI r)).const_mul (θ r)).measurable
    · exact ((((hB.isStronglyPredictable_multiLocalItoIntegral H).stronglyAdapted u).sub
        ((Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
          (isStronglyPredictable_itoQuadVar (hH r).isStronglyPredictable).stronglyAdapted
            u).const_mul (1 / 2))).add_const (c * (u : ℝ))).measurable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω) := by
    filter_upwards [ae_all_iff.mpr hc,
      ae_all_iff.mpr fun r ↦ ae_continuous_itoCovariation (hH r) h1_loc,
      hB.ae_continuous_multiLocalItoIntegral hc hH,
      ae_all_iff.mpr fun r ↦ ae_continuous_itoQuadVar (hH r)]
      with ω hcB hcI hcM hcQ
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_finsetSum Finset.univ fun r _ ↦
        continuous_const.mul ((hcB r).sub ((hcI r).congr fun u ↦ by simp [itoCovariation_apply]))
    · exact (hcM.sub (continuous_const.mul
        (continuous_finsetSum Finset.univ fun r _ ↦ hcQ r))).add
        (continuous_const.mul NNReal.continuous_coe)
  let σX : Fin 2 → ι → ℝ≥0 → Ω → ℝ
    | 0, r, _, _ => θ r
    | 1, r, u, ω => H r u ω
  let bX : Fin 2 → ℝ≥0 → Ω → ℝ
    | 0, u, ω => - ∑ r : ι, θ r * H r u ω
    | 1, u, ω => - (1 / 2) * (∑ r : ι, (H r u ω) ^ 2) + c
  have hσX_loc (i : Fin 2) (r : ι) : LocallyBrownianIntegrable ℱ P (σX i r) := by
    fin_cases i
    · exact ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ by
        rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const (θ r)⟩
    · exact hH r
  have hH_int_Ioc (r : ι) (w : ℝ≥0) (ω : Ω) :
      IntegrableOn (fun u ↦ H r u ω) (Ioc 0 w) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((((hH r).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable) K
      (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hHb r u ω)
  have hbX (i : Fin 2) : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ bX i u ω) (Iic t) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun r ↦ (hH r).ae_integrableOn_sq] with ω hω
    fin_cases i <;> dsimp only [bX]
    · exact (integrable_finsetSum Finset.univ fun r _ ↦
        (integrableOn_Iic_iff_Ioc_nnvolume _ t).mpr ((hH_int_Ioc r t ω).const_mul (θ r))).neg
    · exact ((integrable_finsetSum Finset.univ fun r _ ↦
        (integrableOn_Iic_iff_Ioc_nnvolume _ t).mpr (hω r t)).const_mul (-(1 / 2))).add
        (integrableOn_const (by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top))
  have hX_eq : ∀ᵐ ω ∂P, ∀ u ≤ t, ∀ i : Fin 2,
      X u ω i = X 0 ω i + multiLocalItoIntegral hB (σX i) u ω +
        ∫ v in Iic u, bX i v ω ∂nnvolume := by
    have hconst_all := ae_all_iff.mpr fun r : ι ↦
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_const_indist
        (hc r) (stronglyMeasurable_const (b := θ r))
    filter_upwards [hconst_all, hB.multiLocalItoIntegral_zero_time_ae_eq hc hH,
      ae_all_iff.mpr fun r ↦ (hH r).ae_integrableOn_sq] with ω hconst h0 hsq u _ i
    fin_cases i
    · have hconst' (r : ι) : (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun _ _ ↦ θ r) u ω = θ r * (B r u ω - B r 0 ω) := hconst r u
      change Y0 u ω = Y0 0 ω + multiLocalItoIntegral hB (σX 0) u ω +
        ∫ v in Iic u, bX 0 v ω ∂nnvolume
      dsimp only [Y0, σX, bX]
      rw [integral_Iic_eq_Ioc_nnvolume, integral_neg,
        integral_finsetSum Finset.univ fun r _ ↦ (hH_int_Ioc r u ω).const_mul (θ r),
        multiLocalItoIntegral_apply]
      simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero,
        hconst', integral_const_mul]
      rw [← Finset.sum_add_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    · have h0' : multiLocalItoIntegral hB H 0 ω = 0 := h0
      change Y1 u ω = Y1 0 ω + multiLocalItoIntegral hB (σX 1) u ω +
        ∫ v in Iic u, bX 1 v ω ∂nnvolume
      dsimp only [Y1, σX, bX]
      have hsq_sum : IntegrableOn (fun v ↦ -(1 / 2) * ∑ r : ι, (H r v ω) ^ 2)
          (Ioc 0 u) nnvolume :=
        (integrable_finsetSum Finset.univ fun r _ ↦ hsq r u).const_mul (-(1 / 2))
      rw [h0', integral_Iic_eq_Ioc_nnvolume,
        integral_add hsq_sum (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
        integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hsq r u,
        setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal]
      simp only [itoQuadVar_apply, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure,
        Finset.sum_const_zero, NNReal.coe_zero, mul_zero]
      ring
  have hgrad (φ u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      spaceTimeGradCoord (F φ) 0 u x = -Real.exp (x 1) * Real.sin (x 0 - φ) ∧
      spaceTimeGradCoord (F φ) 1 u x = Real.exp (x 1) * Real.cos (x 0 - φ) := by
    have hf : HasFDerivAt (F φ u) _ x :=
      (HasFDerivAt.exp p1.hasFDerivAt).mul (HasFDerivAt.cos (p0.hasFDerivAt.sub_const φ))
    rw [spaceTimeGradCoord_apply, spaceTimeGradCoord_apply, hf.fderiv]
    exact ⟨by simp [p0, p1], by simp [p0, p1]; ring⟩
  have htd (φ u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : spaceTimeTimeDeriv (F φ) u x = 0 := by
    rw [spaceTimeTimeDeriv_apply]; exact deriv_const u _
  have hhess (φ u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      spaceTimeHessCoord (F φ) 0 0 u x = -Real.exp (x 1) * Real.cos (x 0 - φ) ∧
      spaceTimeHessCoord (F φ) 0 1 u x = -Real.exp (x 1) * Real.sin (x 0 - φ) ∧
      spaceTimeHessCoord (F φ) 1 0 u x = -Real.exp (x 1) * Real.sin (x 0 - φ) ∧
      spaceTimeHessCoord (F φ) 1 1 u x = Real.exp (x 1) * Real.cos (x 0 - φ) := by
    have hfun0 : (fun y ↦ fderiv ℝ (F φ u) y (EuclideanSpace.single 0 1)) =
        fun y ↦ -Real.exp (p1 y) * Real.sin (p0 y - φ) :=
      funext fun y ↦ by rw [← spaceTimeGradCoord_apply, (hgrad φ u y).1]; rfl
    have hfun1 : (fun y ↦ fderiv ℝ (F φ u) y (EuclideanSpace.single 1 1)) =
        fun y ↦ Real.exp (p1 y) * Real.cos (p0 y - φ) :=
      funext fun y ↦ by rw [← spaceTimeGradCoord_apply, (hgrad φ u y).2]; rfl
    have hd_0 : HasFDerivAt (fun y ↦ -Real.exp (p1 y) * Real.sin (p0 y - φ)) _ x :=
      (HasFDerivAt.exp p1.hasFDerivAt).neg.mul (HasFDerivAt.sin (p0.hasFDerivAt.sub_const φ))
    have hd_1 : HasFDerivAt (fun y ↦ Real.exp (p1 y) * Real.cos (p0 y - φ)) _ x :=
      (HasFDerivAt.exp p1.hasFDerivAt).mul (HasFDerivAt.cos (p0.hasFDerivAt.sub_const φ))
    rw [spaceTimeHessCoord_apply, spaceTimeHessCoord_apply, spaceTimeHessCoord_apply,
      spaceTimeHessCoord_apply, hfun0, hfun1, hd_0.fderiv, hd_1.fderiv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [p0, p1] <;> ring
  have hdrift_zero (φ : ℝ) (ω : Ω) (u : ℝ≥0) :
      spaceTimeTimeDeriv (F φ) (u : ℝ) (X u ω) +
      ∑ i : Fin 2, spaceTimeGradCoord (F φ) i (u : ℝ) (X u ω) * bX i u ω +
      (1 / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        spaceTimeHessCoord (F φ) i j (u : ℝ) (X u ω) * (∑ r : ι, σX i r u ω * σX j r u ω) = 0 := by
    obtain ⟨hg0, hg1⟩ := hgrad φ (u : ℝ) (X u ω)
    obtain ⟨hh00, hh01, hh10, hh11⟩ := hhess φ (u : ℝ) (X u ω)
    rw [htd φ (u : ℝ) (X u ω), Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, hg0, hg1, hh00, hh01, hh10, hh11]; dsimp only [bX, σX, c]
    rw [show ∑ r : ι, H r u ω * θ r = ∑ r : ι, θ r * H r u ω from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      show ∑ r : ι, θ r * θ r = ∑ r : ι, θ r ^ 2 from
        Finset.sum_congr rfl fun r _ ↦ (sq (θ r)).symm,
      show ∑ r : ι, H r u ω * H r u ω = ∑ r : ι, H r u ω ^ 2 from
        Finset.sum_congr rfl fun r _ ↦ (sq (H r u ω)).symm]; ring
  have hc_nn : 0 ≤ c := mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ sq_nonneg (θ r))
  have hexp_bound (u : ℝ≥0) (hu : u ≤ t) (ω : Ω) :
      Real.exp (X u ω 1) ≤ Real.exp (c * (t : ℝ)) * multiStochasticExpGen hB H u ω := by
    change Real.exp ((multiLocalItoIntegral hB H u ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) u ω) +
      c * (u : ℝ)) ≤ _
    rw [Real.exp_add, ← multiStochasticExpGen_apply hB H u ω, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) hc_nn))
      (multiStochasticExpGen_nonneg hB H u ω)
  have hF_bd (φ : ℝ) (u : ℝ≥0) (hu : u ≤ t) (ω : Ω) :
      |F φ (u : ℝ) (X u ω)| ≤ Real.exp (c * (t : ℝ)) * multiStochasticExpGen hB H u ω := by
    dsimp only [F]; rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
      (hexp_bound u hu ω)
  have hF_int_real (φ : ℝ) (u : ℝ≥0) (hu : u ≤ t) :
      Integrable (fun ω ↦ F φ (u : ℝ) (X u ω)) P :=
    ((hZ_mart.1.integrable u).const_mul (Real.exp (c * (t : ℝ)))).mono'
      ((((hF φ).continuous.comp
        ((continuous_const (y := (u : ℝ))).prodMk continuous_id)).stronglyMeasurable.comp_measurable
        ((hX_ad u).mono (ℱ.le u) le_rfl)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd φ u hu ω)
  have hset_F (φ : ℝ) :
      ∫ ω in A, F φ (t : ℝ) (X t ω) ∂P = ∫ ω in A, F φ (s : ℝ) (X s ω) ∂P := by
    have hito := hB.ito_formula_spacetime_multidim hc (hF φ) hX_ad hX_cont hσX_loc hbX hX_eq
    have hg_bd (i : Fin 2) (u : ℝ≥0) (ω : Ω) (hu : u ≤ t) :
        |spaceTimeGradCoord (F φ) i (u : ℝ) (X u ω)| ≤
          Real.exp (c * (t : ℝ)) * multiStochasticExpGen hB H u ω := by
      fin_cases i
      · change |spaceTimeGradCoord (F φ) 0 (u : ℝ) (X u ω)| ≤ _
        rw [(hgrad φ (u : ℝ) (X u ω)).1, neg_mul, abs_neg, abs_mul,
          abs_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans
          (hexp_bound u hu ω)
      · change |spaceTimeGradCoord (F φ) 1 (u : ℝ) (X u ω)| ≤ _
        rw [(hgrad φ (u : ℝ) (X u ω)).2, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
          (hexp_bound u hu ω)
    let G : ι → ℝ≥0 → Ω → ℝ := fun r u ω' ↦
      ∑ i : Fin 2, spaceTimeGradCoord (F φ) i (u : ℝ) (predictableLeftSample X u ω') * σX i r u ω'
    have hG_loc (r : ι) : LocallyBrownianIntegrable ℱ P (G r) :=
      locallyBrownianIntegrable_spaceTimeGradCoord_mul (hF φ) hX_ad hX_cont hσX_loc r
    let Φ : ι → ℝ≥0 → Ω → ℝ := fun r u ω' ↦
      (if (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then G r u ω' else 0) -
        (if (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then G r u ω' else 0)
    have hΦ_bi (r : ι) : BrownianIntegrable ℱ P (Φ r) := by
      have hpred : IsStronglyPredictable ℱ (Φ r) :=
        (((hG_loc r).ite_le (isStoppingTime_const ℱ t)).sub
          ((hG_loc r).ite_le (isStoppingTime_const ℱ s))).isStronglyPredictable
      refine ⟨hpred, fun W ↦ ?_⟩
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
      have haesm : AEStronglyMeasurable (Function.uncurry (Φ r))
          ((nnvolume.restrict (Ioc 0 W)).prod P) :=
        (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq haesm).mpr
        ⟨haesm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      change (∫⁻ z, ‖(Function.uncurry (Φ r) ^ 2) z‖ₑ
        ∂(nnvolume.restrict (Ioc 0 W)).prod P) < ∞
      rw [lintegral_prod _ (haesm.pow 2).eNorm]
      let C₀ : ℝ := (|θ r| + K) * Real.exp (c * (t : ℝ))
      have hconst : ∫⁻ u in Ioc 0 W, (∫⁻ ω, ‖Φ r u ω ^ 2‖ₑ ∂P) ∂nnvolume ≤
          ENNReal.ofReal ((W : ℝ) * (C₀ ^ 2 * Real.exp M)) := by
        calc ∫⁻ u in Ioc 0 W, (∫⁻ ω, ‖Φ r u ω ^ 2‖ₑ ∂P) ∂nnvolume
            ≤ ∫⁻ _ in Ioc 0 W, ENNReal.ofReal (C₀ ^ 2 * Real.exp M) ∂nnvolume := by
              refine lintegral_mono fun u ↦ ?_
              by_cases hust : u ∈ Ioc s t
              · have hut : u ≤ t := hust.2
                have hnot_s : ¬ (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) :=
                  WithTop.coe_le_coe.not.mpr (not_le_of_gt hust.1)
                have hle_t : (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hut
                have hsq_u_int : Integrable (fun ω ↦ (multiStochasticExpGen hB H u ω) ^ 2) P :=
                  (hZ_mart.2.2.1 u).integrable_sq
                calc ∫⁻ ω, ‖Φ r u ω ^ 2‖ₑ ∂P
                    ≤ ∫⁻ ω, ENNReal.ofReal (C₀ ^ 2 *
                        (multiStochasticExpGen hB H u ω) ^ 2) ∂P :=
                      lintegral_mono_ae (hX_cont.mono fun ω hcω ↦ by
                        have hΦ_eq : Φ r u ω =
                            ∑ i : Fin 2,
                              spaceTimeGradCoord (F φ) i (u : ℝ) (X u ω) * σX i r u ω := by
                          dsimp only [Φ, G]
                          rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_t h,
                            ite_eq_right_iff.mpr fun h ↦ absurd h hnot_s, sub_zero]
                          exact Finset.sum_congr rfl fun i _ ↦ by
                            rw [predictableLeftSample_eq_of_continuous hcω u]
                        rw [hΦ_eq, Real.eNorm_eq_ofReal (sq_nonneg _), ← sq_abs]
                        refine ENNReal.ofReal_le_ofReal
                          ((pow_le_pow_left₀ (b := C₀ * multiStochasticExpGen hB H u ω)
                            (abs_nonneg _) ?_ 2).trans_eq (by ring))
                        rw [Fin.sum_univ_two]
                        have h0_bd := hg_bd 0 u ω hut
                        have h1_bd := hg_bd 1 u ω hut
                        have hZ_nn := multiStochasticExpGen_nonneg hB H u ω
                        have hexp_nn := (Real.exp_pos (c * (t : ℝ))).le
                        calc |spaceTimeGradCoord (F φ) 0 (u : ℝ) (X u ω) * σX 0 r u ω +
                              spaceTimeGradCoord (F φ) 1 (u : ℝ) (X u ω) * σX 1 r u ω|
                            ≤ |spaceTimeGradCoord (F φ) 0 (u : ℝ) (X u ω) * θ r| +
                              |spaceTimeGradCoord (F φ) 1 (u : ℝ) (X u ω) * H r u ω| :=
                              abs_add_le _ _
                          _ ≤ (Real.exp (c * (t : ℝ)) * multiStochasticExpGen hB H u ω) * |θ r| +
                              (Real.exp (c * (t : ℝ)) * multiStochasticExpGen hB H u ω) * K := by
                              rw [abs_mul, abs_mul]
                              exact add_le_add (mul_le_mul_of_nonneg_right h0_bd (abs_nonneg _))
                                (mul_le_mul h1_bd (hHb r u ω) (abs_nonneg _)
                                  (mul_nonneg hexp_nn hZ_nn))
                          _ = C₀ * multiStochasticExpGen hB H u ω := by dsimp only [C₀]; ring)
                  _ = ENNReal.ofReal (∫ ω, C₀ ^ 2 * (multiStochasticExpGen hB H u ω) ^ 2 ∂P) :=
                      (ofReal_integral_eq_lintegral_ofReal (hsq_u_int.const_mul _)
                        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
                  _ ≤ ENNReal.ofReal (C₀ ^ 2 * Real.exp M) := by
                      rw [integral_const_mul]
                      exact ENNReal.ofReal_le_ofReal
                        (mul_le_mul_of_nonneg_left (hZ_mart.2.2.2 u) (sq_nonneg _))
              · have h0 : ∀ ω, Φ r u ω = 0 := fun ω ↦ by
                  dsimp only [Φ]
                  by_cases hus : u ≤ s
                  · rw [ite_eq_left_iff.mpr fun h ↦
                        absurd (WithTop.coe_le_coe.mpr (hus.trans hst)) h,
                      ite_eq_left_iff.mpr fun h ↦ absurd (WithTop.coe_le_coe.mpr hus) h, sub_self]
                  · have hgt : t < u := lt_of_not_ge fun hut ↦ hust ⟨lt_of_not_ge hus, hut⟩
                    rw [ite_eq_right_iff.mpr fun h ↦
                        absurd (WithTop.coe_le_coe.mp h) (not_le_of_gt hgt),
                      ite_eq_right_iff.mpr fun h ↦ absurd (WithTop.coe_le_coe.mp h) hus, sub_self]
                simp [h0]
          _ = ENNReal.ofReal ((W : ℝ) * (C₀ ^ 2 * Real.exp M)) := by
              rw [setLIntegral_const, nnvolume_Ioc, tsub_zero,
                ENNReal.ofReal_mul W.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hconst.trans_lt ENNReal.ofReal_lt_top
    have hM_mart : Martingale (indepMultiIto hB Φ) ℱ P := hB.martingale_indepMultiIto hc hΦ_bi
    have hM_s_zero : indepMultiIto hB Φ s =ᵐ[P] 0 := by
      have h0_r (r : ι) : (hB.coord_isFilteredPreBrownianReal r).itoIntegral (Φ r) s =ᵐ[P] 0 := by
        have hnorm0 :
            eLpNorm ((hB.coord_isFilteredPreBrownianReal r).itoIntegral (Φ r) s) 2 P = 0 := by
          rw [(hB.coord_isFilteredPreBrownianReal r).eLpNorm_itoIntegral_eq (hc r) (hΦ_bi r) s]
          refine eLpNorm_eq_zero_of_ae_zero ?_
          rw [timeMeasure_def, ← nnvolume_def]
          exact ae_iff.mpr <| by
            have hsub : {z : ℝ≥0 × Ω | Function.uncurry (Φ r) z ≠ 0} ⊆
                Set.Ioi s ×ˢ (Set.univ : Set Ω) := fun z hz ↦ by
              refine ⟨lt_of_not_ge fun (hle : z.1 ≤ s) ↦ hz ?_, Set.mem_univ _⟩
              change Φ r z.1 z.2 = 0; dsimp only [Φ]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (WithTop.coe_le_coe.mpr (hle.trans hst)) h,
                ite_eq_left_iff.mpr fun h ↦ absurd (WithTop.coe_le_coe.mpr hle) h, sub_self]
            refine measure_mono_null hsub ?_
            have hemp : Set.Ioi s ∩ Set.Ioc 0 s = (∅ : Set ℝ≥0) :=
              Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ hx2.2.not_gt hx1
            rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi, hemp,
              measure_empty, zero_mul]
        exact (eLpNorm_eq_zero_iff (by norm_num)).mp hnorm0
      filter_upwards [ae_all_iff.mpr h0_r] with ω hω
      rw [indepMultiIto_apply, Pi.zero_apply]; exact Finset.sum_eq_zero fun r _ ↦ hω r
    have hΦ_diff : multiLocalItoIntegral hB Φ t =ᵐ[P]
        fun ω ↦ multiLocalItoIntegral hB G t ω - multiLocalItoIntegral hB G s ω := by
      have hcoord (r : ι) :
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (Φ r) t =ᵐ[P]
          fun ω ↦ (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (G r) t ω -
            (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (G r) s ω := by
        filter_upwards [((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_sub_indist (hc r)
            ((hG_loc r).ite_le (isStoppingTime_const ℱ t))
            ((hG_loc r).ite_le (isStoppingTime_const ℱ s))).ae_eq_eval t,
          ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hc r)
            (hG_loc r) (isStoppingTime_const ℱ t)).ae_eq_eval t,
          ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hc r)
            (hG_loc r) (isStoppingTime_const ℱ s)).ae_eq_eval t] with ω h1 h2 h3
        change (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          ((fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then G r u ω' else 0) -
            (fun (u : ℝ≥0) ω' ↦
              if (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then G r u ω' else 0)) t ω = _
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3, stoppedProcess_const_eq_min, min_self,
          stoppedProcess_const_eq_min, min_eq_right hst]
      filter_upwards [ae_all_iff.mpr hcoord] with ω hω
      simp only [multiLocalItoIntegral_apply, hω, Finset.sum_sub_distrib]
    have hsub_ae : (fun ω ↦ F φ (t : ℝ) (X t ω) - F φ (s : ℝ) (X s ω)) =ᵐ[P]
        indepMultiIto hB Φ t := by
      filter_upwards [hito, hΦ_diff,
        (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hΦ_bi).ae_eq_eval t]
        with ω hito_ω hdiff hloc
      have ht_eq := hito_ω t le_rfl
      have hs_eq := hito_ω s hst
      rw [setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ hdrift_zero φ ω u, add_zero]
        at ht_eq hs_eq
      change F φ (t : ℝ) (X t ω) - F φ (s : ℝ) (X s ω) = indepMultiIto hB Φ t ω
      have hdiff' : multiLocalItoIntegral hB Φ t ω =
          multiLocalItoIntegral hB G t ω - multiLocalItoIntegral hB G s ω := hdiff
      have hloc' : multiLocalItoIntegral hB Φ t ω = indepMultiIto hB Φ t ω := hloc
      rw [← hloc', hdiff']; linarith
    have hset_diff : ∫ ω in A, (F φ (t : ℝ) (X t ω) - F φ (s : ℝ) (X s ω)) ∂P = 0 := by
      rw [setIntegral_congr_ae (ℱ.le s A hA) (hsub_ae.mono fun _ h _ ↦ h),
        ← hM_mart.setIntegral_eq hst hA,
        setIntegral_congr_ae (ℱ.le s A hA) (hM_s_zero.mono fun _ h _ ↦ h)]; simp
    rw [integral_sub (hF_int_real φ t le_rfl).integrableOn
      (hF_int_real φ s hst).integrableOn] at hset_diff
    exact sub_eq_zero.mp hset_diff
  have hM_re_im (u : ℝ≥0) (ω : Ω) :
      multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ u ω =
        (F 0 (u : ℝ) (X u ω) : ℂ) + Complex.I * (F (Real.pi / 2) (u : ℝ) (X u ω) : ℂ) := by
    have hcos_shift (y : ℝ) : Real.cos (y - Real.pi / 2) = Real.sin y := by
      rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    dsimp only [multiGirsanovComplexExp, F, X, Y0, Y1, c]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, multiStochasticExpGen_apply,
      sub_zero, hcos_shift]
    have hsplit :
        Complex.I * ((∑ r : ι, θ r * (B r u ω - ∫ v in Ioc 0 u, H r v ω ∂nnvolume) : ℝ) : ℂ) +
          (1 / 2 : ℂ) * ((∑ r : ι, θ r ^ 2 : ℝ) : ℂ) * (u : ℂ) =
        (((1 / 2) * (∑ r : ι, θ r ^ 2) * (u : ℝ) : ℝ) : ℂ) +
          ((∑ r : ι, θ r * (B r u ω - ∫ v in Ioc 0 u, H r v ω ∂nnvolume) : ℝ) : ℂ) *
            Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hexp_combine :
        Real.exp (multiLocalItoIntegral hB H u ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) u ω +
          (1 / 2) * (∑ r : ι, θ r ^ 2) * (u : ℝ)) =
        Real.exp ((1 / 2) * (∑ r : ι, θ r ^ 2) * (u : ℝ)) *
          Real.exp (multiLocalItoIntegral hB H u ω - (1 / 2) * ∑ r : ι, itoQuadVar (H r) u ω) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_combine]; push_cast; ring
  have hF_re_int (u : ℝ≥0) (hu : u ≤ t) :
      IntegrableOn (fun ω ↦ (F 0 (u : ℝ) (X u ω) : ℂ)) A P :=
    (hF_int_real 0 u hu).ofReal.integrableOn
  have hF_im_int (u : ℝ≥0) (hu : u ≤ t) :
      IntegrableOn (fun ω ↦ Complex.I * (F (Real.pi / 2) (u : ℝ) (X u ω) : ℂ)) A P :=
    ((hF_int_real (Real.pi / 2) u hu).ofReal.const_mul Complex.I).integrableOn
  simp_rw [hM_re_im]
  rw [integral_add (hF_re_int t le_rfl) (hF_im_int t le_rfl),
    integral_add (hF_re_int s hst) (hF_im_int s hst),
    integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal,
    hset_F 0, hset_F (Real.pi / 2)]

private lemma exists_seq_tendsto_ae_finset {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (S : Finset α) {f : α → ℕ → Ω → ℝ} {g : α → Ω → ℝ}
    (h : ∀ a ∈ S, TendstoInMeasure P (f a) atTop (g a)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ a ∈ S, ∀ᵐ ω ∂P, Tendsto (fun k ↦ f a (ψ k) ω) atTop (𝓝 (g a ω)) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨id, strictMono_id, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨ψ₁, hψ₁, hs⟩ := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    obtain ⟨ψ₂, hψ₂, ha'⟩ := ((h a (Finset.mem_insert_self a s)).comp
      hψ₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact ha'
    · exact (hs b hbs).mono fun ω hω ↦ hω.comp hψ₂.tendsto_atTop

private lemma exists_seq_tendsto_ae_three {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f₁ f₂ f₃ : ι → ℕ → Ω → ℝ} {g₁ g₂ g₃ : ι → Ω → ℝ}
    (h₁ : ∀ r, TendstoInMeasure P (f₁ r) atTop (g₁ r))
    (h₂ : ∀ r, TendstoInMeasure P (f₂ r) atTop (g₂ r))
    (h₃ : ∀ r, TendstoInMeasure P (f₃ r) atTop (g₃ r)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ r, ∀ᵐ ω ∂P, Tendsto (fun k ↦ f₁ r (ψ k) ω) atTop (𝓝 (g₁ r ω))) ∧
      (∀ r, ∀ᵐ ω ∂P, Tendsto (fun k ↦ f₂ r (ψ k) ω) atTop (𝓝 (g₂ r ω))) ∧
      (∀ r, ∀ᵐ ω ∂P, Tendsto (fun k ↦ f₃ r (ψ k) ω) atTop (𝓝 (g₃ r ω))) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨ψ₁, hψ₁, h1⟩ := exists_seq_tendsto_ae_finset (Finset.univ : Finset ι) fun r _ ↦ h₁ r
  obtain ⟨ψ₂, hψ₂, h2⟩ := exists_seq_tendsto_ae_finset (Finset.univ : Finset ι) fun r _ ↦
    (h₂ r).comp hψ₁.tendsto_atTop
  obtain ⟨ψ₃, hψ₃, h3⟩ := exists_seq_tendsto_ae_finset (Finset.univ : Finset ι) fun r _ ↦
    ((h₃ r).comp hψ₁.tendsto_atTop).comp hψ₂.tendsto_atTop
  refine ⟨ψ₁ ∘ ψ₂ ∘ ψ₃, hψ₁.comp (hψ₂.comp hψ₃),
    fun r ↦ (h1 r (Finset.mem_univ r)).mono fun _ h ↦ h.comp (hψ₂.comp hψ₃).tendsto_atTop,
    fun r ↦ (h2 r (Finset.mem_univ r)).mono fun _ h ↦ h.comp hψ₃.tendsto_atTop,
    fun r ↦ h3 r (Finset.mem_univ r)⟩

private lemma setIntegral_multiGirsanovComplexExp_of_itoQuadVar_le
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r))
    {M : ℝ} (hQM : ∀ w : ℝ≥0, ∀ᵐ ω ∂P, ∑ r : ι, itoQuadVar (H r) w ω ≤ M)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ t ω ∂P =
      ∫ ω in A, multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ s ω ∂P := by
  have := hB.isProbabilityMeasure
  let Hc : ℕ → ι → ℝ≥0 → Ω → ℝ := fun k r u ω ↦ max (-(k : ℝ)) (min (k : ℝ) (H r u ω))
  have hQM_coord (r : ι) (w : ℝ≥0) : ∀ᵐ ω ∂P, itoQuadVar (H r) w ω ≤ M :=
    (hQM w).mono fun ω hω ↦
      (Finset.single_le_sum (fun r' _ ↦ itoQuadVar_nonneg (H r') w ω)
        (Finset.mem_univ r)).trans hω
  have hclamp (r : ι) :=
    brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (hH r) (hQM_coord r)
  have hH_bi (r : ι) : BrownianIntegrable ℱ P (H r) := (hclamp r).1
  have hHc_pred (k : ℕ) (r : ι) : IsStronglyPredictable ℱ (Hc k r) := (hclamp r).2.1 k
  have hHc_bi (k : ℕ) (r : ι) : BrownianIntegrable ℱ P (Hc k r) := (hclamp r).2.2.1 k
  have hHc_abs (k : ℕ) (r : ι) (u : ℝ≥0) (ω : Ω) :
      |Hc k r u ω| ≤ (k : ℝ) ∧ |Hc k r u ω| ≤ |H r u ω| := (hclamp r).2.2.2.1 k u ω
  have hHc_conv (r : ι) (u : ℝ≥0) :
      Tendsto (fun k ↦ eLpNorm
        (Function.uncurry (Hc k r) - Function.uncurry (H r)) 2 ((timeMeasure u).prod P))
        atTop (𝓝 0) := (hclamp r).2.2.2.2 u
  have hHc_qv (k : ℕ) (w : ℝ≥0) : ∀ᵐ ω ∂P, ∑ r : ι, itoQuadVar (Hc k r) w ω ≤ M := by
    filter_upwards [ae_all_iff.mpr fun r ↦ (hH r).ae_integrableOn_sq, hQM w] with ω hsq hqw
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans hqw
    rw [itoQuadVar_apply, itoQuadVar_apply]
    exact setIntegral_mono_on ((hsq r w).mono'
      ((((hHc_pred k r).pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (hHc_abs k r u ω).2))
      (hsq r w) measurableSet_Ioc fun u _ ↦ sq_le_sq.mpr (hHc_abs k r u ω).2
  have heq_k (k : ℕ) :
      ∫ ω in A, multiGirsanovComplexExp B (Hc k) (multiStochasticExpGen hB (Hc k)) θ t ω ∂P =
        ∫ ω in A, multiGirsanovComplexExp B (Hc k) (multiStochasticExpGen hB (Hc k)) θ s ω ∂P :=
    setIntegral_multiGirsanovComplexExp_of_bdd hB hc
      (fun r ↦ (hHc_bi k r).locallyBrownianIntegrable) (Nat.cast_nonneg k)
      (fun r u ω ↦ (hHc_abs k r u ω).1) (hHc_qv k) θ hst hA
  have hI_coord (u : ℝ≥0) (r : ι) :
      TendstoInMeasure P
        (fun k ↦ (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (Hc k r) u)
        atTop ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) u) := by
    have h1 : TendstoInMeasure P
        (fun k ↦ (hB.coord_isFilteredPreBrownianReal r).itoIntegral (Hc k r) u)
        atTop ((hB.coord_isFilteredPreBrownianReal r).itoIntegral (H r) u) :=
      tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) <|
        (hHc_conv r u).congr fun k ↦ by
          change eLpNorm (Function.uncurry (Hc k r - H r)) 2 _ = _
          rw [← (hB.coord_isFilteredPreBrownianReal r).eLpNorm_itoIntegral_eq (hc r)
            ((hHc_bi k r).sub (hH_bi r)) u]
          exact eLpNorm_congr_ae
            (((hB.coord_isFilteredPreBrownianReal r).itoIntegral_sub_indist (hc r)
              (hHc_bi k r) (hH_bi r)).ae_eq_eval u)
    exact h1.congr
      (fun k ↦ (((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_eq_itoIntegral_indist
        (hc r) (hHc_bi k r)).ae_eq_eval u).symm)
      (((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_eq_itoIntegral_indist
        (hc r) (hH_bi r)).ae_eq_eval u).symm
  have hQ_coord (u : ℝ≥0) (r : ι) :
      TendstoInMeasure P (fun k ω ↦ itoQuadVar (Hc k r) u ω) atTop
        (fun ω ↦ itoQuadVar (H r) u ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun k ↦ (hHc_bi k r).memLp_timeMeasure u) ((hH_bi r).memLp_timeMeasure u)
      (hHc_conv r u)
  have hD_coord (u : ℝ≥0) (r : ι) :
      TendstoInMeasure P (fun k ω ↦ ∫ v in Ioc 0 u, Hc k r v ω ∂nnvolume) atTop
        (fun ω ↦ ∫ v in Ioc 0 u, H r v ω ∂nnvolume) :=
    tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm (fun k ↦ hHc_bi k r) (hH_bi r)
      (hHc_conv r u)
  obtain ⟨ψ₁, hψ₁, hIt, hQt, hDt⟩ :=
    exists_seq_tendsto_ae_three (hI_coord t) (hQ_coord t) (hD_coord t)
  obtain ⟨ψ₂, hψ₂, hIs, hQs, hDs⟩ := exists_seq_tendsto_ae_three
    (fun r ↦ (hI_coord s r).comp hψ₁.tendsto_atTop)
    (fun r ↦ (hQ_coord s r).comp hψ₁.tendsto_atTop)
    (fun r ↦ (hD_coord s r).comp hψ₁.tendsto_atTop)
  let ψ := ψ₁ ∘ ψ₂
  have hconv_u (u : ℝ≥0)
      (hIu : ∀ r, ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (Hc (ψ k) r) u ω)
        atTop (𝓝 ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) u ω)))
      (hQu : ∀ r, ∀ᵐ ω ∂P, Tendsto (fun k ↦ itoQuadVar (Hc (ψ k) r) u ω) atTop
        (𝓝 (itoQuadVar (H r) u ω)))
      (hDu : ∀ r, ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ v in Ioc 0 u, Hc (ψ k) r v ω ∂nnvolume) atTop
        (𝓝 (∫ v in Ioc 0 u, H r v ω ∂nnvolume))) :
      Tendsto (fun k ↦ ∫ ω in A, multiGirsanovComplexExp B (Hc (ψ k))
          (multiStochasticExpGen hB (Hc (ψ k))) θ u ω ∂P) atTop
        (𝓝 (∫ ω in A, multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ u ω ∂P)) := by
    have hM_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ multiGirsanovComplexExp B (Hc (ψ k))
        (multiStochasticExpGen hB (Hc (ψ k))) θ u ω) atTop
        (𝓝 (multiGirsanovComplexExp B H (multiStochasticExpGen hB H) θ u ω)) := by
      filter_upwards [ae_all_iff.mpr hIu, ae_all_iff.mpr hQu, ae_all_iff.mpr hDu]
        with ω hIω hQω hDω
      have hZ_tend : Tendsto (fun k ↦ multiStochasticExpGen hB (Hc (ψ k)) u ω) atTop
          (𝓝 (multiStochasticExpGen hB H u ω)) := by
        simp only [multiStochasticExpGen_apply, multiLocalItoIntegral_apply]
        exact (Real.continuous_exp.tendsto _).comp
          ((tendsto_finsetSum Finset.univ fun r _ ↦ hIω r).sub
            (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun r _ ↦ hQω r)))
      have hS_tend : Tendsto
          (fun k ↦ ∑ r : ι, θ r * (B r u ω - ∫ v in Ioc 0 u, Hc (ψ k) r v ω ∂nnvolume))
          atTop (𝓝 (∑ r : ι, θ r * (B r u ω - ∫ v in Ioc 0 u, H r v ω ∂nnvolume))) :=
        tendsto_finsetSum Finset.univ fun r _ ↦
          tendsto_const_nhds.mul (tendsto_const_nhds.sub (hDω r))
      exact ((Complex.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hS_tend)).add
          tendsto_const_nhds)).mul ((Complex.continuous_ofReal.tendsto _).comp hZ_tend)
    exact (tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (E := ℂ) one_lt_two
      ENNReal.ofReal_ne_top
      (fun k ↦ multiGirsanovComplexExp_aestronglyMeasurable hB
        (fun r ↦ (hHc_bi (ψ k) r).locallyBrownianIntegrable) θ u)
      (fun k ↦ lintegral_sq_norm_multiGirsanovComplexExp_le hB hc
        (fun r ↦ (hHc_bi (ψ k) r).locallyBrownianIntegrable) (hHc_qv (ψ k)) θ u)
      hM_ae).2.2 A
  have ht_conv := hconv_u t
    (fun r ↦ (hIt r).mono fun _ h ↦ h.comp hψ₂.tendsto_atTop)
    (fun r ↦ (hQt r).mono fun _ h ↦ h.comp hψ₂.tendsto_atTop)
    (fun r ↦ (hDt r).mono fun _ h ↦ h.comp hψ₂.tendsto_atTop)
  have hs_conv := hconv_u s hIs hQs hDs
  exact tendsto_nhds_unique ht_conv (hs_conv.congr fun k ↦ (heq_k (ψ k)).symm)

private lemma setIntegral_jointLevyComplexExp_girsanovDrift_mul_min
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, jointLevyComplexExp θ (fun r ↦ girsanovDrift (B r) (H r) T) t ω *
        (multiStochasticExpGen hB H (min t T) ω : ℂ) ∂P =
      ∫ ω in A, jointLevyComplexExp θ (fun r ↦ girsanovDrift (B r) (H r) T) s ω *
        (multiStochasticExpGen hB H (min s T) ω : ℂ) ∂P := by
  have := hB.isProbabilityMeasure
  let Ht (r : ι) (v : ℝ≥0) (ω : Ω) : ℝ := if (v : WithTop ℝ≥0) ≤ T then H r v ω else 0
  have hHt (r : ι) : LocallyBrownianIntegrable ℱ P (Ht r) :=
    (hH r).ite_le (isStoppingTime_const ℱ T)
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const 1⟩
  have hdrift_Ht (r : ι) (u : ℝ≥0) : ∀ᵐ ω ∂P,
      ∫ v in Ioc 0 u, Ht r v ω ∂nnvolume = ∫ v in Ioc 0 (min u T), H r v ω ∂nnvolume := by
    filter_upwards [(hH r).ae_integrableOn_mul h1_loc] with ω hω
    have hint_u : IntegrableOn (fun v ↦ H r v ω) (Ioc 0 u) nnvolume := by
      simpa only [Pi.one_apply, mul_one] using hω u
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min u T)) (min_le_left u T),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint_u.mono_set (Ioc_subset_Ioc_right (min_le_left u T))).congr_fun
          (fun v hv ↦ by
            have hvT : (v : WithTop ℝ≥0) ≤ T :=
              WithTop.coe_le_coe.mpr (hv.2.trans (min_le_right u T))
            dsimp only [Ht]
            exact (ite_eq_left_iff.mpr fun h ↦ absurd hvT h).symm) measurableSet_Ioc)
        ((integrableOn_zero (μ := nnvolume) (s := Ioc (min u T) u)).congr_fun
          (fun v hv ↦ by
            have hnot : ¬ (v : WithTop ℝ≥0) ≤ T := fun hle ↦
              hv.1.not_ge (le_min hv.2 (WithTop.coe_le_coe.mp hle))
            dsimp only [Ht]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm) measurableSet_Ioc)]
    have h1 : ∫ v in Ioc 0 (min u T), Ht r v ω ∂nnvolume =
        ∫ v in Ioc 0 (min u T), H r v ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        have hvT : (v : WithTop ℝ≥0) ≤ T :=
          WithTop.coe_le_coe.mpr (hv.2.trans (min_le_right u T))
        dsimp only [Ht]; exact ite_eq_left_iff.mpr fun h ↦ absurd hvT h
    have h2 : ∫ v in Ioc (min u T) u, Ht r v ω ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
        have hnot : ¬ (v : WithTop ℝ≥0) ≤ T := fun hle ↦
          hv.1.not_ge (le_min hv.2 (WithTop.coe_le_coe.mp hle))
        dsimp only [Ht]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [h1, h2, add_zero]
  have hM_eq (u : ℝ≥0) :
      multiGirsanovComplexExp B Ht (multiStochasticExpGen hB Ht) θ u =ᵐ[P]
        fun ω ↦ jointLevyComplexExp θ (fun r ↦ girsanovDrift (B r) (H r) T) u ω *
          (multiStochasticExpGen hB H (min u T) ω : ℂ) := by
    filter_upwards [ae_all_iff.mpr fun r ↦ hdrift_Ht r u,
      (stoppedProcess_multiStochasticExpGen_indist hB hc hH
        (isStoppingTime_const ℱ T)).ae_eq_eval u] with ω hd hZ
    rw [multiGirsanovComplexExp, jointLevyComplexExp_eq_exp, ← hZ, stoppedProcess_const_eq_min]
    congr 2
    simp_rw [girsanovDrift_apply, hd]
    push_cast; rfl
  rw [← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq t).mono fun _ h _ ↦ h),
    ← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq s).mono fun _ h _ ↦ h)]
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_sum_itoQuadVar_le hHt
  let Hn (n : ℕ) (r : ι) (v : ℝ≥0) (ω : Ω) : ℝ :=
    if (v : WithTop ℝ≥0) ≤ τ n ω then Ht r v ω else 0
  have hHn (n : ℕ) (r : ι) : LocallyBrownianIntegrable ℱ P (Hn n r) :=
    (hHt r).ite_le (hτ_loc.isStoppingTime n)
  have heq_n (n : ℕ) :
      ∫ ω in A, multiGirsanovComplexExp B (Hn n) (multiStochasticExpGen hB (Hn n)) θ t ω ∂P =
        ∫ ω in A, multiGirsanovComplexExp B (Hn n) (multiStochasticExpGen hB (Hn n)) θ s ω ∂P :=
    setIntegral_multiGirsanovComplexExp_of_itoQuadVar_le hB hc (hHn n)
      (fun w ↦ (hτ_qv n).mono fun ω hω ↦ hω w) θ hst hA
  have hZ_int_one (u : ℝ≥0) : ∫ ω, multiStochasticExpGen hB Ht u ω ∂P = 1 := by
    have h1 := hZ_mart.setIntegral_eq (zero_le (a := u)) MeasurableSet.univ
    simp only [setIntegral_univ, min_eq_left (zero_le (a := T))] at h1
    have h0 : ∫ ω, multiStochasticExpGen hB H 0 ω ∂P = 1 := by
      rw [integral_congr_ae (multiStochasticExpGen_zero_time_ae_eq hB hc hH)]; simp
    have hstop : multiStochasticExpGen hB Ht u =ᵐ[P]
        fun ω ↦ multiStochasticExpGen hB H (min u T) ω :=
      ((stoppedProcess_multiStochasticExpGen_indist hB hc hH
        (isStoppingTime_const ℱ T)).ae_eq_eval u).mono
        fun ω hω ↦ by rw [← hω, stoppedProcess_const_eq_min]
    rw [integral_congr_ae hstop, ← h1, h0]
  have hZn_mart (n : ℕ) := hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hc (hHn n)
    (fun w ↦ (hτ_qv n).mono fun ω hω ↦ hω w)
  have hconv (u : ℝ≥0) :
      Tendsto (fun n ↦ ∫ ω in A,
          multiGirsanovComplexExp B (Hn n) (multiStochasticExpGen hB (Hn n)) θ u ω ∂P) atTop
        (𝓝 (∫ ω in A, multiGirsanovComplexExp B Ht (multiStochasticExpGen hB Ht) θ u ω ∂P)) := by
    let C : ℝ := Real.exp ((1 / 2) * (∑ r : ι, θ r ^ 2) * (u : ℝ))
    have hZ_int_u : Integrable (multiStochasticExpGen hB Ht u) P := by
      refine (hZ_mart.integrable u).congr ?_
      filter_upwards [(stoppedProcess_multiStochasticExpGen_indist hB hc hH
        (isStoppingTime_const ℱ T)).ae_eq_eval u] with ω hω
      rw [← stoppedProcess_const_eq_min (multiStochasticExpGen hB H) T u ω, hω]
    refine tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral
      (u := fun n ω ↦ C * multiStochasticExpGen hB (Hn n) u ω)
      (v := fun ω ↦ C * multiStochasticExpGen hB Ht u ω)
      (fun n ↦ multiGirsanovComplexExp_aestronglyMeasurable hB (hHn n) θ u)
      (multiGirsanovComplexExp_aestronglyMeasurable hB hHt θ u)
      (fun n ↦ ((hZn_mart n).1.integrable u).const_mul C) (hZ_int_u.const_mul C)
      (.of_forall fun ω ↦
        mul_nonneg (Real.exp_pos _).le (multiStochasticExpGen_nonneg hB Ht u ω))
      (fun n ↦ .of_forall fun ω ↦
        le_of_eq (norm_multiGirsanovComplexExp (multiStochasticExpGen_nonneg hB (Hn n) u ω)))
      (.of_forall fun ω ↦
        le_of_eq (norm_multiGirsanovComplexExp (multiStochasticExpGen_nonneg hB Ht u ω)))
      ?_ ?_
      (fun n ↦ by rw [integral_const_mul, integral_const_mul, (hZn_mart n).2.1 u, hZ_int_one u]) A
    · filter_upwards [hτ_loc.tendsto_top,
        ae_all_iff.mpr fun n ↦ (stoppedProcess_multiStochasticExpGen_indist hB hc hHt
          (hτ_loc.isStoppingTime n)).ae_eq_eval u] with ω htop hZstop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top u))] with n hn
      have hZn : multiStochasticExpGen hB (Hn n) u ω = multiStochasticExpGen hB Ht u ω := by
        have h := hZstop n; rw [stoppedProcess_eq_of_le hn.le] at h; exact h.symm
      have hDn (r : ι) :
          ∫ v in Ioc 0 u, Hn n r v ω ∂nnvolume = ∫ v in Ioc 0 u, Ht r v ω ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
          have hvτ : (v : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr hv.2).trans hn.le
          dsimp only [Hn]; exact ite_eq_left_iff.mpr fun h ↦ absurd hvτ h
      dsimp only [multiGirsanovComplexExp]
      simp_rw [hZn, hDn]
    · filter_upwards [hτ_loc.tendsto_top,
        ae_all_iff.mpr fun n ↦ (stoppedProcess_multiStochasticExpGen_indist hB hc hHt
          (hτ_loc.isStoppingTime n)).ae_eq_eval u] with ω htop hZstop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top u))] with n hn
      have h := hZstop n; rw [stoppedProcess_eq_of_le hn.le] at h; rw [h]
  exact tendsto_nhds_unique (hconv t) ((hconv s).congr fun n ↦ (heq_n n).symm)

private lemma girsanovMeasure_multiStochasticExpGen_aux
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P) :
    Integrable (multiStochasticExpGen hB H T) P ∧ (0 ≤ᵐ[P] multiStochasticExpGen hB H T) ∧
      IsProbabilityMeasure (girsanovMeasure P (multiStochasticExpGen hB H) T) := by
  have := hB.isProbabilityMeasure
  have hZT_int : Integrable (multiStochasticExpGen hB H T) P := by
    simpa only [min_self] using hZ_mart.integrable T
  have hZT_nn : 0 ≤ᵐ[P] multiStochasticExpGen hB H T :=
    .of_forall fun ω ↦ multiStochasticExpGen_nonneg hB H T ω
  have hZT_one := (hB.martingale_multiStochasticExpGen_min_iff_integral_eq_one hc hH T).mp hZ_mart
  exact ⟨hZT_int, hZT_nn, isProbabilityMeasure_girsanovMeasure hZT_int hZT_nn hZT_one⟩

end MultiGirsanovHelpers

/-- **Joint complex exponential martingale under Girsanov measure**: when
`t ↦ multiStochasticExpGen hB H (min t T)` is an `(ℱ, P)`-martingale,
`jointLevyComplexExp θ (fun r ↦ girsanovDrift (B r) (H r) T)` is a complex `(ℱ, Q)`-martingale
for every `θ : ι → ℝ`, where `Q = girsanovMeasure P (multiStochasticExpGen hB H) T`. -/
theorem IsFilteredIndepPreBrownian.martingale_jointLevyComplexExp_multiGirsanov
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P) (θ : ι → ℝ) :
    Martingale (jointLevyComplexExp θ (fun r ↦ girsanovDrift (B r) (H r) T))
      ℱ (girsanovMeasure P (multiStochasticExpGen hB H) T) := by
  have := hB.isProbabilityMeasure
  obtain ⟨hZT_int, hZT_nn, _⟩ := girsanovMeasure_multiStochasticExpGen_aux hB hc hH hZ_mart
  let Z := multiStochasticExpGen hB H
  let Q := girsanovMeasure P Z T
  let BH : ι → ℝ≥0 → Ω → ℝ := fun r ↦ girsanovDrift (B r) (H r) T
  have hadp (r : ι) : Adapted ℱ (BH r) := fun t ↦
    (stronglyAdapted_girsanovDrift
      (fun u ↦ ((hB.coord_isFilteredPreBrownianReal r).adapted u).stronglyMeasurable)
      (hH r).isStronglyPredictable T t).measurable
  have hlevy_sm := stronglyAdapted_jointLevyComplexExp hadp θ
  have hlevy_int_Q (u : ℝ≥0) := integrable_jointLevyComplexExp (P := Q) hadp θ u
  have hbayes (u : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, jointLevyComplexExp θ BH u ω ∂Q =
        ∫ ω in A, jointLevyComplexExp θ BH u ω * (Z (min u T) ω : ℂ) ∂P := by
    rw [setIntegral_girsanovMeasure_eq hZT_int.aestronglyMeasurable.aemeasurable hZT_nn
      (ℱ.le u A hA)]
    let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    have hpull := condExp_stronglyMeasurable_bilin_of_bound L (ℱ.le u) (hlevy_sm u) hZT_int
      (Real.exp ((∑ r : ι, (θ r) ^ 2) * (u : ℝ) / 2))
      (.of_forall fun ω ↦ le_of_eq (norm_jointLevyComplexExp θ BH u ω))
    have hcond_Z : P[Z T | ℱ u] =ᵐ[P] Z (min u T) := by
      simpa only [min_eq_right (le_max_right u T)] using hZ_mart.condExp_ae_eq (le_max_left u T)
    have hint_prod : Integrable (fun ω ↦ Z T ω • jointLevyComplexExp θ BH u ω) P :=
      (hZT_int.const_mul (Real.exp ((∑ r : ι, (θ r) ^ 2) * (u : ℝ) / 2))).mono'
        (hZT_int.aestronglyMeasurable.smul ((hlevy_sm u).mono (ℱ.le u)).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (multiStochasticExpGen_nonneg hB H T ω),
            norm_jointLevyComplexExp θ BH u ω, mul_comm])
    rw [← setIntegral_condExp (ℱ.le u) hint_prod hA]
    refine setIntegral_congr_ae (ℱ.le u A hA) ?_
    filter_upwards [hpull, hcond_Z] with ω hp hcZ _
    dsimp only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    rw [hp, hcZ, Complex.real_smul, mul_comm]
  refine ⟨hlevy_sm, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (hlevy_int_Q t) (fun _ _ _ ↦ (hlevy_int_Q s).integrableOn) (fun A hA _ ↦ ?_)
    (hlevy_sm s).aestronglyMeasurable).symm⟩
  rw [hbayes s hA, hbayes t (ℱ.mono hst A hA)]
  exact (setIntegral_jointLevyComplexExp_girsanovDrift_mul_min hB hc hH hZ_mart θ hst hA).symm

/-! ### Section 2: Multidimensional Girsanov Drift-Transformation Theorem -/

section MultiGirsanovMain

private lemma charFun_map_toLp_eq_integral {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (θ : PiLp 2 (fun _ : ι ↦ ℝ)) :
    charFun (μ.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ Y i ω))) θ =
      ∫ ω, Complex.exp (Complex.I * ∑ i : ι, ((θ.ofLp i : ℝ) : ℂ) * (Y i ω : ℂ)) ∂μ := by
  have hm : Measurable (fun ω ↦ WithLp.toLp 2 (fun i ↦ Y i ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hY)
  rw [charFun_eq_integral_innerProbChar,
    integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply,
    Finset.sum_congr rfl (g := fun i ↦ θ.ofLp i * Y i ω) fun i _ ↦ by simp [RCLike.inner_apply]]
  congr 1; push_cast; ring

private lemma setIntegral_cexp_girsanovDrift_sub
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
    ∫ ω in A, Complex.exp (Complex.I * ∑ r : ι, (θ r : ℂ) *
        ((girsanovDrift (B r) (H r) T t ω - girsanovDrift (B r) (H r) T s ω : ℝ) : ℂ)) ∂Q =
      (Q.real A : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (∑ r : ι, (θ r : ℂ) ^ 2) *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
  obtain ⟨_, _, _⟩ := girsanovMeasure_multiStochasticExpGen_aux hB hc hH hZ_mart
  let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
  let BH : ι → ℝ≥0 → Ω → ℝ := fun r ↦ girsanovDrift (B r) (H r) T
  have hmart := hB.martingale_jointLevyComplexExp_multiGirsanov hc hH hZ_mart θ
  have hBH_sm (r : ι) (u : ℝ≥0) : StronglyMeasurable[ℱ u] (BH r u) :=
    stronglyAdapted_girsanovDrift
      (fun v ↦ ((hB.coord_isFilteredPreBrownianReal r).adapted v).stronglyMeasurable)
      (hH r).isStronglyPredictable T u
  let g (ω : Ω) : ℂ := Complex.exp (-(Complex.I * ∑ r : ι, (θ r : ℂ) * (BH r s ω : ℂ) +
    (1 / 2 : ℂ) * (∑ r : ι, (θ r : ℂ) ^ 2) * (t : ℂ)))
  have hg_sm : StronglyMeasurable[ℱ s] g :=
    Complex.continuous_exp.comp_stronglyMeasurable
      ((((Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hBH_sm r s)).const_mul _).const_mul _)
        |>.add stronglyMeasurable_const).neg)
  have hg_bd : ∀ ω, ‖g ω‖ ≤ Real.exp (-(1 / 2 * (∑ r : ι, θ r ^ 2) * (t : ℝ))) := fun ω ↦ by
    dsimp only [g]; rw [Complex.norm_exp]; refine le_of_eq (congrArg Real.exp ?_)
    have hcast : -(Complex.I * ∑ r : ι, (θ r : ℂ) * (BH r s ω : ℂ) +
        (1 / 2 : ℂ) * (∑ r : ι, (θ r : ℂ) ^ 2) * (t : ℂ)) =
        -(Complex.I * ((∑ r : ι, θ r * BH r s ω : ℝ) : ℂ) +
          ((1 / 2 * (∑ r : ι, θ r ^ 2) * (t : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, zero_add, Complex.ofReal_re]
  have hce : Q[fun ω ↦ g ω * jointLevyComplexExp θ BH t ω | ℱ s] =ᵐ[Q]
      fun ω ↦ g ω * jointLevyComplexExp θ BH s ω := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le s) hg_sm (hmart.integrable t) (Real.exp (-(1 / 2 * (∑ r : ι, θ r ^ 2) * (t : ℝ))))
      (.of_forall hg_bd)
    filter_upwards [hpull, hmart.condExp_ae_eq hst] with ω hp hm_ce
    dsimp only [ContinuousLinearMap.mul_apply'] at hp; rw [hp, hm_ce]
  have hlhs_eq (ω : Ω) : g ω * jointLevyComplexExp θ BH t ω =
      Complex.exp (Complex.I * ∑ r : ι, (θ r : ℂ) * ((BH r t ω - BH r s ω : ℝ) : ℂ)) := by
    rw [jointLevyComplexExp_eq_exp]; dsimp only [g]; rw [← Complex.exp_add]
    congr 1; simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]; ring
  have hrhs_eq (ω : Ω) : g ω * jointLevyComplexExp θ BH s ω =
      Complex.exp (-(1 / 2 : ℂ) * (∑ r : ι, (θ r : ℂ) ^ 2) * (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
    rw [jointLevyComplexExp_eq_exp]; dsimp only [g]; rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hint_prod : Integrable (fun ω ↦ g ω * jointLevyComplexExp θ BH t ω) Q :=
    ((hmart.integrable t).norm.const_mul
      (Real.exp (-(1 / 2 * (∑ r : ι, θ r ^ 2) * (t : ℝ))))).mono'
      ((hg_sm.mono (ℱ.le s)).aestronglyMeasurable.mul (hmart.integrable t).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg_bd ω) (norm_nonneg _))
  change ∫ ω in A, Complex.exp (Complex.I * ∑ r : ι, (θ r : ℂ) *
      ((BH r t ω - BH r s ω : ℝ) : ℂ)) ∂Q =
    (Q.real A : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (∑ r : ι, (θ r : ℂ) ^ 2) *
      (((t : ℝ) - (s : ℝ) : ℝ) : ℂ))
  simp_rw [← hlhs_eq]
  rw [← setIntegral_condExp (ℱ.le s) hint_prod hA,
    setIntegral_congr_ae (ℱ.le s A hA) ((hce.trans (.of_forall hrhs_eq)).mono fun _ h _ ↦ h),
    setIntegral_const, Complex.real_smul]

/-- **Multidimensional Girsanov Theorem**: if `t ↦ multiStochasticExpGen hB H (min t T)` is an
`(ℱ, P)`-martingale, then `Q = girsanovMeasure P (multiStochasticExpGen hB H) T` is a probability
measure mutually absolutely continuous with `P`, and `r ↦ girsanovDrift (B r) (H r) T` is an
independent filtered continuous pre-Brownian family on `(Ω, ℱ, Q)`. -/
theorem IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ multiStochasticExpGen hB H (min t T)) ℱ P) :
    let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredIndepPreBrownian ℱ (fun r ↦ girsanovDrift (B r) (H r) T) Q ∧
      (∀ r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift (B r) (H r) T t ω)) := by
  classical
  obtain ⟨hZT_int, _, hQ_prob⟩ := girsanovMeasure_multiStochasticExpGen_aux hB hc hH hZ_mart
  let Z := multiStochasticExpGen hB H
  let Q := girsanovMeasure P Z T
  let BH : ι → ℝ≥0 → Ω → ℝ := fun r ↦ girsanovDrift (B r) (H r) T
  have hQP : Q ≪ P := girsanovMeasure_absolutelyContinuous P Z T
  have hPQ : P ≪ Q := absolutelyContinuous_girsanovMeasure hZT_int.aestronglyMeasurable.aemeasurable
    (.of_forall fun ω ↦ multiStochasticExpGen_pos hB H T ω)
  have hadp (r : ι) : Adapted ℱ (BH r) := fun t ↦
    (stronglyAdapted_girsanovDrift
      (fun u ↦ ((hB.coord_isFilteredPreBrownianReal r).adapted u).stronglyMeasurable)
      (hH r).isStronglyPredictable T t).measurable
  have hpre (r : ι) : IsPreBrownianReal (BH r) Q := by
    have h0 : BH r 0 =ᵐ[Q] 0 := hQP.ae_eq <|
      (hB.coord_isFilteredPreBrownianReal r).eval_zero_ae_eq_zero.mono fun ω hω ↦ by
        simp [BH, girsanovDrift_apply, hω]
    refine ((isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp
      (hadp r) h0).mpr fun c ↦ ?_).toIsPreBrownianReal
    have hm := hB.martingale_jointLevyComplexExp_multiGirsanov hc hH hZ_mart (Function.update 0 r c)
    have heq : jointLevyComplexExp (Function.update 0 r c) BH = levyComplexExp c (BH r) := by
      ext u ω
      rw [jointLevyComplexExp_eq_exp, levyComplexExp_apply,
        Finset.sum_eq_single r
          (fun j _ hjr ↦ by rw [Function.update_of_ne hjr, Pi.zero_apply]; simp)
          (fun h ↦ absurd (Finset.mem_univ r) h),
        Finset.sum_eq_single r
          (fun j _ hjr ↦ by rw [Function.update_of_ne hjr, Pi.zero_apply]; simp)
          (fun h ↦ absurd (Finset.mem_univ r) h), Function.update_self]
      congr 1; ring
    rwa [heq] at hm
  refine ⟨hQ_prob, hQP, hPQ, ⟨hQ_prob, hpre, hadp, fun s t hst ↦ ?_⟩,
    fun r ↦ hQP (ae_continuous_girsanovDrift (hc r) (hH r) T)⟩
  let Δ (r : ι) (ω : Ω) : ℝ := BH r t ω - BH r s ω
  let Δ_lp (ω : Ω) : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 (fun r ↦ Δ r ω)
  have hΔ_m (r : ι) : Measurable (Δ r) :=
    ((hadp r t).mono (ℱ.le t) le_rfl).sub ((hadp r s).mono (ℱ.le s) le_rfl)
  have hΔ_lp_m : Measurable Δ_lp :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hΔ_m)
  have hcf_univ (θ : PiLp 2 (fun _ : ι ↦ ℝ)) : charFun (Q.map Δ_lp) θ =
      Complex.exp (-(1 / 2 : ℂ) * (∑ r : ι, ((θ.ofLp r : ℝ) : ℂ) ^ 2) *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
    rw [charFun_map_toLp_eq_integral Q hΔ_m θ]
    have hA := setIntegral_cexp_girsanovDrift_sub hB hc hH hZ_mart (fun r ↦ θ.ofLp r) hst
      (A := Set.univ) MeasurableSet.univ
    dsimp only at hA; rwa [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] at hA
  refine ⟨(iIndepFun_iff_charFun_pi (fun r ↦ (hΔ_m r).aemeasurable)).mpr fun θ ↦ ?_,
    (Indep_iff _ _ Q).mpr fun E₁ E₂ hE₁ hE₂ ↦ ?_⟩
  · rw [hcf_univ θ]
    have hcf_one (r : ι) : charFun (Q.map (Δ r)) (θ r) =
        Complex.exp (-(1 / 2 : ℂ) * ((θ r : ℝ) : ℂ) ^ 2 * (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      rw [charFun_eq_integral_innerProbChar,
        integral_map (hΔ_m r).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      have heq_int : (∫ ω, BoundedContinuousFunction.innerProbChar (θ r) (Δ r ω) ∂Q) =
          ∫ ω in Set.univ, Complex.exp (Complex.I * ∑ j : ι,
            ((Function.update (0 : ι → ℝ) r (θ r) j : ℝ) : ℂ) * (Δ j ω : ℂ)) ∂Q := by
        rw [setIntegral_univ]; refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only
        rw [BoundedContinuousFunction.innerProbChar_apply, RCLike.inner_apply, conj_trivial,
          Finset.sum_eq_single r
            (fun j _ hjr ↦ by rw [Function.update_of_ne hjr, Pi.zero_apply]; simp)
            (fun h ↦ absurd (Finset.mem_univ r) h), Function.update_self]
        congr 1; push_cast; ring
      rw [heq_int]
      have hA := setIntegral_cexp_girsanovDrift_sub hB hc hH hZ_mart
        (Function.update 0 r (θ.ofLp r)) hst (A := Set.univ) MeasurableSet.univ
      dsimp only at hA
      rw [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul,
        Finset.sum_eq_single r
          (fun j _ hjr ↦ by rw [Function.update_of_ne hjr, Pi.zero_apply]; simp)
          (fun h ↦ absurd (Finset.mem_univ r) h), Function.update_self] at hA
      rw [setIntegral_univ]; exact hA
    rw [Finset.prod_congr rfl fun r _ ↦ hcf_one r, ← Complex.exp_sum]
    congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
  · obtain ⟨S, hS_m, rfl⟩ := hE₁
    let S_lp : Set (PiLp 2 (fun _ : ι ↦ ℝ)) := WithLp.ofLp ⁻¹' S
    have hS_lp_m : MeasurableSet S_lp := (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable hS_m
    let μ₁ : Measure (PiLp 2 (fun _ : ι ↦ ℝ)) := (Q.restrict E₂).map Δ_lp
    let μ₂ : Measure (PiLp 2 (fun _ : ι ↦ ℝ)) := (Q E₂) • (Q.map Δ_lp)
    have : IsFiniteMeasure μ₂ := Measure.smul_finite _ (measure_ne_top Q E₂)
    have hμ_eq : μ₁ = μ₂ := Measure.ext_of_charFun (funext fun θ ↦ by
      have h1 : charFun μ₁ θ = (Q.real E₂ : ℂ) * Complex.exp (-(1 / 2 : ℂ) *
          (∑ r : ι, ((θ.ofLp r : ℝ) : ℂ) ^ 2) * (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
        rw [charFun_map_toLp_eq_integral (Q.restrict E₂) hΔ_m θ]
        exact setIntegral_cexp_girsanovDrift_sub hB hc hH hZ_mart (fun r ↦ θ.ofLp r) hst hE₂
      have h2 : charFun μ₂ θ = (Q.real E₂ : ℂ) * Complex.exp (-(1 / 2 : ℂ) *
          (∑ r : ι, ((θ.ofLp r : ℝ) : ℂ) ^ 2) * (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
        rw [charFun_eq_integral_innerProbChar, integral_smul_measure,
          ← charFun_eq_integral_innerProbChar, hcf_univ θ, Complex.real_smul, Measure.real_def]
      exact h1.trans h2.symm)
    have heval := congrArg (fun ν : Measure (PiLp 2 (fun _ : ι ↦ ℝ)) ↦ ν S_lp) hμ_eq
    dsimp only [μ₁, μ₂] at heval
    rw [Measure.map_apply hΔ_lp_m hS_lp_m, Measure.restrict_apply (hΔ_lp_m hS_lp_m),
      smul_apply, smul_eq_mul, Measure.map_apply hΔ_lp_m hS_lp_m,
      show Δ_lp ⁻¹' S_lp = (fun ω i ↦ Δ i ω) ⁻¹' S from rfl, mul_comm] at heval
    exact heval

/-- **Multidimensional Girsanov Theorem under Novikov's condition**: combines
`martingale_multiStochasticExpGen_min_of_novikov` with
`isFilteredIndepPreBrownian_multiGirsanov`. -/
theorem IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov_of_novikov
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∑ r : ι, itoQuadVar (H r) T ω)) P) :
    let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredIndepPreBrownian ℱ (fun r ↦ girsanovDrift (B r) (H r) T) Q ∧
      (∀ r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift (B r) (H r) T t ω)) :=
  hB.isFilteredIndepPreBrownian_multiGirsanov hc hH
    (hB.martingale_multiStochasticExpGen_min_of_novikov hc hH hNov)

/-- **Multidimensional Girsanov Theorem for bounded predictable drifts on `(0, T]`**: combines
`martingale_multiStochasticExpGen_of_bdd_on_Ioc` with
`isFilteredIndepPreBrownian_multiGirsanov`. -/
theorem IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_multiGirsanov_of_bdd_on_Ioc
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T : ℝ≥0} {K : ℝ}
    (hbdd : ∀ r, ∀ s ∈ Ioc 0 T, ∀ ω, |H r s ω| ≤ K) :
    let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredIndepPreBrownian ℱ (fun r ↦ girsanovDrift (B r) (H r) T) Q ∧
      (∀ r, ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift (B r) (H r) T t ω)) :=
  hB.isFilteredIndepPreBrownian_multiGirsanov hc hH
    (hB.martingale_multiStochasticExpGen_of_bdd_on_Ioc hc hH T hbdd).2.2

end MultiGirsanovMain

/-! ### Section 3: Canonical Nontrivial Two-Dimensional Wiener-Space Witness -/

section MultiGirsanovWitness

/-- **Canonical `[Nontrivial]` two-dimensional Wiener-space witness for Girsanov's theorem**:
on `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with `piGluedWienerMeasure (Fin 2)` and constant
drift `H i _ _ = ![1, -1] i` over horizon `T = 1`, the tilted measure `Q` is a probability measure
mutually absolutely continuous with `P`, `girsanovDrift (B r) (H r) 1` forms an independent
filtered continuous pre-Brownian family on `(ℱ, Q)`, and neither coordinate of `B^H` is
pre-Brownian under `P` nor is either coordinate of `B` pre-Brownian under `Q`. -/
theorem exists_piGluedWiener_girsanov_witness :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))))
      (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2))
        (piGluedWienerMeasure (Fin 2))),
      let P := piGluedWienerMeasure (Fin 2)
      let B := piGluedWienerProcess (Fin 2)
      let H : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ := fun i _ _ ↦ ![1, -1] i
      let Q := girsanovMeasure P (multiStochasticExpGen hB H) 1
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredIndepPreBrownian ℱ (fun r ↦ girsanovDrift (B r) (H r) 1) Q ∧
      (∀ r : Fin 2, ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift (B r) (H r) 1 t ω)) ∧
      (∀ r : Fin 2, ¬ IsPreBrownianReal (girsanovDrift (B r) (H r) 1) P) ∧
      (∀ r : Fin 2, ¬ IsPreBrownianReal (B r) Q) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B := piGluedWienerProcess (Fin 2)
  have hnt : Nontrivial Ω := ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
    fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
      have h01 := congrArg (fun ω : Ω ↦ ω 0 0 0) h; norm_num at h01⟩
  have hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  let ℱ := Filtration.natural (fun u (ω : Ω) (i : Fin 2) ↦ B i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hc (r : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 2)).ae_continuous r
  let H : Fin 2 → ℝ≥0 → Ω → ℝ := fun i _ _ ↦ ![1, -1] i
  have hH (r : Fin 2) : LocallyBrownianIntegrable ℱ P (H r) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const (![1, -1] r)⟩
  have hbdd : ∀ r : Fin 2, ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω : Ω, |H r s ω| ≤ 1 := by
    intro r _ _ _; fin_cases r <;> simp [H]
  obtain ⟨hQ_prob, hQP, hPQ, hBQ, hcQ⟩ :=
    hB.isFilteredIndepPreBrownian_multiGirsanov_of_bdd_on_Ioc hc hH hbdd
  let Q := girsanovMeasure P (multiStochasticExpGen hB H) 1
  have hdrift1 (r : Fin 2) (ω : Ω) : girsanovDrift (B r) (H r) 1 1 ω = B r 1 ω - (![1, -1] r) := by
    rw [girsanovDrift_apply, min_self]; simp [H, Measure.real_def, nnvolume_Ioc]
  have hmean_zero_of_pre {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X μ) :
      ∫ ω, X 1 ω ∂μ = 0 := by
    have hlaw := hX.hasLaw_eval 1
    have hmap := integral_map hlaw.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [← hmap, hlaw.map_eq]
    simp [integral_id_gaussianReal]
  have hc_ne (r : Fin 2) : (![1, -1] r : ℝ) ≠ 0 := by fin_cases r <;> norm_num
  have hnot_P (r : Fin 2) : ¬ IsPreBrownianReal (girsanovDrift (B r) (H r) 1) P := fun hP_r ↦ by
    have h0 := hmean_zero_of_pre hP_r
    have hBr_pre : IsPreBrownianReal (B r) P := (isFilteredIndepPreBrownian_iff.mp hB).2.1 r
    have hBr_int : Integrable (B r 1) P :=
      ((hBr_pre.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
    have hmean : ∫ ω, girsanovDrift (B r) (H r) 1 1 ω ∂P = - (![1, -1] r) := by
      simp_rw [hdrift1 r]
      rw [integral_sub hBr_int (integrable_const _), hmean_zero_of_pre hBr_pre, integral_const]
      simp [Measure.real_def]
    exact hc_ne r (by linarith)
  have hnot_Q (r : Fin 2) : ¬ IsPreBrownianReal (B r) Q := fun hQ_r ↦ by
    have h0 := hmean_zero_of_pre hQ_r
    have hBHr_pre := (isFilteredIndepPreBrownian_iff.mp hBQ).2.1 r
    have hBHr_int : Integrable (girsanovDrift (B r) (H r) 1 1) Q :=
      ((hBHr_pre.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
    have hB_eq (ω : Ω) : B r 1 ω = girsanovDrift (B r) (H r) 1 1 ω + (![1, -1] r) := by
      linarith [hdrift1 r ω]
    have hmean : ∫ ω, B r 1 ω ∂Q = ![1, -1] r := by
      simp_rw [hB_eq]
      rw [integral_add hBHr_int (integrable_const _), hmean_zero_of_pre hBHr_pre, integral_const]
      simp [Measure.real_def]
    exact hc_ne r (by linarith)
  exact ⟨hnt, ℱ, hB, hQ_prob, hQP, hPQ, hBQ, hcQ, hnot_P, hnot_Q⟩

end MultiGirsanovWitness

end ProbabilityTheory

end
