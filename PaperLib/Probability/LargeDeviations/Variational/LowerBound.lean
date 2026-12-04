module

public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.MeasureChange
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Variational Lower Bound and Gibbs Entropy Transfer via Multidimensional Girsanov

This module proves the lower-bound half of the Boué–Dupuis / Budhiraja–Dupuis variational
representation for bounded measurable functionals of finite-dimensional Brownian motion, together
with the path-law uniqueness and Gibbs entropy-transfer inequality used to pass from smooth
cylindrical approximations to general bounded measurable functionals:

1. **Path-law uniqueness on $C([0, T], \mathbb{R}^m)$**
   (`PaperLib.map_continuousPathOnIcc_eq_of_isIndepBrownian`): any two $m$-dimensional independent
   Brownian motions (`IsIndepBrownian`) induce the exact same Borel probability law on
   $C([0, T], \mathbb{R}^m)$ under `continuousPathOnIcc T`.
2. **Filtered Brownian motion is `IsIndepBrownian`**
   (`PaperLib.isIndepBrownian_of_isFilteredIndepPreBrownian`): any `IsFilteredIndepPreBrownian`
   with almost surely continuous paths satisfies `IsIndepBrownian`.
3. **Variational lower bound** (`PaperLib.budhiraja_dupuis_lower_bound`): for any bounded
   measurable functional $F$ on $C([0, T], \mathbb{R}^m)$ and any bounded-energy predictable
   control $v \in \mathcal{A}_b$,
   $$-\log \mathbb{E}_P\bigl[e^{-F(B)}\bigr] \le
     \mathbb{E}_P\left[\frac{1}{2}\int_0^T \|v(s)\|^2\,\mathrm{d}s + F(B^v)\right]$$
   via the multidimensional Girsanov theorem under Novikov's condition and Jensen's inequality.
4. **Gibbs entropy-transfer inequality** (`PaperLib.gibbs_entropy_transfer`): for any two bounded
   measurable functionals $F, G$ with $|F|, |G| \le C$, any $\alpha > 0$, and any bounded-energy
   predictable control $v$,
   $$\mathbb{E}_P\bigl[|F(B^v) - G(B^v)|\bigr] \le
     \frac{1}{\alpha}\left(\frac{1}{2}\mathbb{E}_P\int_0^T \|v(s)\|^2\,\mathrm{d}s\right) +
     e^{2 C \alpha}\,\mathbb{E}_P\bigl[|F(B) - G(B)|\bigr].$$

## Main results

* `PaperLib.aemeasurable_continuousPathOnIcc_of_isIndepBrownian`
* `PaperLib.map_continuousPathOnIcc_eq_of_isIndepBrownian`
* `PaperLib.isIndepBrownian_of_isFilteredIndepPreBrownian`
* `PaperLib.brownianIntegrable_stoppedControl`
* `PaperLib.multiItoQuadVar_stoppedControl_ae_eq`
* `PaperLib.budhiraja_dupuis_lower_bound`
* `PaperLib.gibbs_entropy_transfer`

## References

* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
* A. Budhiraja and P. Dupuis, *A variational representation for positive functionals of infinite
  dimensional Brownian motion*, Probab. Math. Statist. **20** (2000), no. 1, 39–61.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal NNReal

namespace PaperLib

/-! ### 1. Path-Law Uniqueness on $C([0, T], \mathbb{R}^m)$ -/

/-- For any independent Brownian motion `W` under `P`, the continuous path extraction
`continuousPathOnIcc T W` is `P`-a.e. Borel measurable into `C(Set.Icc 0 T, ℝ^m)`. -/
theorem aemeasurable_continuousPathOnIcc_of_isIndepBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) (T : ℝ≥0) :
    AEMeasurable (continuousPathOnIcc T W) P := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _
  have hcoord : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun k : Fin m ↦ W k t.1 ω)) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun k ↦ (hW.1.2.1 k).aemeasurable t.1)
  refine hcoord.congr ?_
  filter_upwards [ae_all_iff.mpr hW.2] with ω hω
  exact (continuousPathOnIcc_apply_of_continuous T hω t).symm

private lemma map_evalFinset_continuousPathOnIcc_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) (T : ℝ≥0)
    (I : Finset (Set.Icc (0 : ℝ≥0) T)) :
    (P.map (continuousPathOnIcc T W)).map (ContinuousMap.evalFinset I) =
      (Measure.pi fun _ : Fin m ↦
        (BrownianReal.projectiveFamily (I.image Subtype.val)).map
          (fun (f : (I.image Subtype.val) → ℝ) (t : I) ↦
            f ⟨t.1.1, Finset.mem_image_of_mem _ t.2⟩)).map
        (fun (f : Fin m → I → ℝ) (t : I) ↦ WithLp.toLp 2 (fun k ↦ f k t)) := by
  let _ : IsProbabilityMeasure P := hW.1.1
  let Φ : (Fin m → I → ℝ) → (I → EuclideanSpace ℝ (Fin m)) :=
    fun f t ↦ WithLp.toLp 2 (fun k ↦ f k t)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun t ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply t).comp (measurable_pi_apply k))
  let J : Finset ℝ≥0 := I.image Subtype.val
  let ψ : (J → ℝ) → (I → ℝ) := fun f t ↦ f ⟨t.1.1, Finset.mem_image_of_mem _ t.2⟩
  have hψ_meas : Measurable ψ :=
    measurable_pi_iff.mpr fun t ↦
      measurable_pi_apply (⟨t.1.1, Finset.mem_image_of_mem _ t.2⟩ : J)
  have hmW : AEMeasurable (continuousPathOnIcc T W) P :=
    aemeasurable_continuousPathOnIcc_of_isIndepBrownian hW T
  have hcoord_aem (k : Fin m) : AEMeasurable (fun ω (t : I) ↦ W k t.1.1 ω) P :=
    AEMeasurable.of_eval fun t ↦ (hW.1.2.1 k).aemeasurable t.1.1
  have hall_aem : AEMeasurable (fun ω (k : Fin m) (t : I) ↦ W k t.1.1 ω) P :=
    AEMeasurable.of_eval hcoord_aem
  have hae_eval : ContinuousMap.evalFinset I ∘ continuousPathOnIcc T W =ᵐ[P]
      Φ ∘ (fun ω k (t : I) ↦ W k t.1.1 ω) := by
    filter_upwards [ae_all_iff.mpr hW.2] with ω hω
    ext t k
    simp [Φ, ContinuousMap.evalFinset_apply, continuousPathOnIcc_apply_of_continuous T hω]
  have hind : iIndepFun (fun k ω (t : I) ↦ W k t.1.1 ω) P := by
    have hres_m : Measurable (fun (f : ℝ≥0 → ℝ) (t : I) ↦ f t.1.1) :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1.1
    exact hW.1.2.2.comp (fun _ ↦ fun (f : ℝ≥0 → ℝ) (t : I) ↦ f t.1.1) (fun _ ↦ hres_m)
  have hmarg (k : Fin m) :
      P.map (fun ω (t : I) ↦ W k t.1.1 ω) = (BrownianReal.projectiveFamily J).map ψ := by
    have hlawJ := (hW.1.2.1 k).hasLaw J
    have hcomp : (fun ω (t : I) ↦ W k t.1.1 ω) = ψ ∘ (fun ω ↦ J.restrict (W k · ω)) := by
      ext ω t; rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hlawJ.aemeasurable,
      hlawJ.map_eq]
  calc (P.map (continuousPathOnIcc T W)).map (ContinuousMap.evalFinset I)
      = P.map (ContinuousMap.evalFinset I ∘ continuousPathOnIcc T W) :=
        AEMeasurable.map_map_of_aemeasurable
          (ContinuousMap.measurable_evalFinset I).aemeasurable hmW
    _ = P.map (Φ ∘ (fun ω k (t : I) ↦ W k t.1.1 ω)) := Measure.map_congr hae_eval
    _ = (P.map (fun ω k (t : I) ↦ W k t.1.1 ω)).map Φ :=
        (AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hall_aem).symm
    _ = (Measure.pi fun k : Fin m ↦ P.map (fun ω (t : I) ↦ W k t.1.1 ω)).map Φ := by
        rw [hind.map_fun_eq_pi_map hcoord_aem]
    _ = (Measure.pi fun _ : Fin m ↦ (BrownianReal.projectiveFamily J).map ψ).map Φ := by
        simp_rw [hmarg]

/-- Any two `m`-dimensional independent Brownian motions induce the exact same Borel probability
law on `C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))`. -/
theorem map_continuousPathOnIcc_eq_of_isIndepBrownian {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {m : ℕ}
    {W₁ : Fin m → ℝ≥0 → Ω₁ → ℝ} {W₂ : Fin m → ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsIndepBrownian W₁ P₁) (hW₂ : IsIndepBrownian W₂ P₂) (T : ℝ≥0) :
    P₁.map (continuousPathOnIcc T W₁) = P₂.map (continuousPathOnIcc T W₂) := by
  let _ : IsProbabilityMeasure P₁ := hW₁.1.1
  let _ : IsProbabilityMeasure P₂ := hW₂.1.1
  have hm₁ : AEMeasurable (continuousPathOnIcc T W₁) P₁ :=
    aemeasurable_continuousPathOnIcc_of_isIndepBrownian hW₁ T
  let _ : IsProbabilityMeasure (P₁.map (continuousPathOnIcc T W₁)) :=
    (Measure.isProbabilityMeasure_map_iff hm₁).mpr hW₁.1.1
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro I
  rw [map_evalFinset_continuousPathOnIcc_eq hW₁ T I,
    map_evalFinset_continuousPathOnIcc_eq hW₂ T I]

/-- Every filtered independent pre-Brownian motion with almost surely continuous coordinate paths
is an `IsIndepBrownian`. -/
theorem isIndepBrownian_of_isFilteredIndepPreBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) :
    IsIndepBrownian B P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let H0 : Fin m → ℝ≥0 → Ω → ℝ := 0
  have hH0 (k : Fin m) : LocallyBrownianIntegrable ℱ P (H0 k) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ U ↦ by
      rw [NNReal.comap_volume_restrict_Ioc U, ← timeMeasure_def]
      exact memLp_const (0 : ℝ)⟩
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * multiItoQuadVar H0 0 ω)) P := by
    simp only [H0, multiItoQuadVar_zero, Pi.zero_apply, mul_zero, Real.exp_zero]
    exact integrable_const 1
  have hind := hB.isIndepBrownian_girsanovDrift_of_novikov hB_cont hH0 (T := 0) hNov
  have hB_eq : (fun k : Fin m ↦ girsanovDrift (B k) (H0 k) 0) = B :=
    funext fun k ↦ girsanovDrift_zero_drift (B k) 0
  have hQ_eq : girsanovMeasure P (indepStochasticExp hB H0) 0 = P := by
    refine Measure.ext fun s hs ↦ ?_
    rw [girsanovMeasure_apply P _ 0 hs]
    have hZ0 : indepStochasticExp hB H0 0 =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      indepStochasticExp_zero_time_ae_eq hB hB_cont hH0
    have hcongr : ∀ᵐ ω ∂P.restrict s, ENNReal.ofReal (indepStochasticExp hB H0 0 ω) = 1 :=
      (ae_restrict_of_ae hZ0).mono fun ω hω ↦ by rw [hω, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hcongr, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rwa [hB_eq, hQ_eq] at hind

/-! ### 2. Stopped Bounded Controls and Multidimensional Girsanov Integrability -/

/-- Stopping a bounded-energy predictable control `v` at `T` (with sign flip `-v_k 1_{[0, T]}`)
yields a globally `BrownianIntegrable` integrand in every coordinate `k : Fin m`. -/
theorem brownianIntegrable_stoppedControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {T : ℝ≥0} {N : ℝ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) (k : Fin m) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then -v s ω k else 0) := by
  let Hk : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then -v s ω k else 0
  have hpred : IsStronglyPredictable ℱ Hk := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have heq : Function.uncurry Hk =
        (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ -v p.1 p.2 k) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Hk, hs]
    change StronglyMeasurable[ℱ.predictable] _
    rw [heq]
    have hset : MeasurableSet[ℱ.predictable] (Set.Iic T ×ˢ (Set.univ : Set Ω)) := by
      have hcompl : (Set.Iic T ×ˢ (Set.univ : Set Ω)) =
          (Set.Ioi T ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext ⟨s, ω⟩; simp [not_lt]
      rw [hcompl]
      exact (measurableSet_predictable_Ioi_prod (i := T) MeasurableSet.univ).compl
    exact (hv.isStronglyPredictable k).neg.indicator hset
  refine ⟨hpred, fun U ↦ ?_⟩
  let μU : Measure ℝ≥0 := (volume.restrict (Set.Ioc 0 (U : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hμU_eq : μU = nnvolume.restrict (Set.Ioc 0 U) := by
    dsimp only [μU]; rw [NNReal.comap_volume_restrict_Ioc U, ← nnvolume_def]
  have hsm : AEStronglyMeasurable (Function.uncurry Hk) (μU.prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  change eLpNorm (Function.uncurry Hk) 2 (μU.prod P) < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hsm]
  have hmeas_sq : Measurable (fun p : ℝ≥0 × Ω ↦ (‖Function.uncurry Hk p‖ₑ) ^ (2 : ℝ≥0∞).toReal) :=
    (hpred.mono ℱ.predictable_le_prod).eNorm.pow_const _
  have hton := lintegral_prod_symm (μ := μU) (ν := P) _ hmeas_sq.aemeasurable
  rw [hton]
  have hinner : ∀ᵐ ω ∂P,
      ∫⁻ s, (‖Function.uncurry Hk (s, ω)‖ₑ) ^ (2 : ℝ≥0∞).toReal ∂μU ≤ ENNReal.ofReal (max N 0) := by
    filter_upwards [hv.ae_memLp, hv.ae_energy_le] with ω hlp hE
    rw [hμU_eq]
    have hle_Icc :
        ∫⁻ s in Set.Ioc 0 U, (‖Hk s ω‖ₑ) ^ (2 : ℝ≥0∞).toReal ∂nnvolume ≤
          ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (‖v s ω‖ ^ 2) ∂nnvolume := by
      calc ∫⁻ s in Set.Ioc 0 U, (‖Hk s ω‖ₑ) ^ (2 : ℝ≥0∞).toReal ∂nnvolume
          ≤ ∫⁻ s, (Set.Icc (0 : ℝ≥0) T).indicator
              (fun r ↦ ENNReal.ofReal (‖v r ω‖ ^ 2)) s ∂nnvolume := by
            rw [← lintegral_indicator measurableSet_Ioc]
            refine lintegral_mono fun s ↦ ?_
            by_cases hs : s ∈ Set.Ioc 0 U
            · rw [Set.indicator_of_mem hs]
              by_cases hsT : s ≤ T
              · have hsI : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨bot_le, hsT⟩
                rw [Set.indicator_of_mem hsI]
                simp only [Hk, hsT, ↓reduceIte, ENNReal.toReal_ofNat, ENNReal.rpow_two,
                  eNorm_neg, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
                  sq_abs]
                refine ENNReal.ofReal_le_ofReal ?_
                have hle_n : |v s ω k| ≤ ‖v s ω‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v s ω) k
                exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hle_n)
              · simp [Hk, hsT]
            · rw [Set.indicator_of_notMem hs]; exact zero_le
        _ = ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (‖v s ω‖ ^ 2) ∂nnvolume :=
            lintegral_indicator measurableSet_Icc _
    have hint_sq : IntegrableOn (fun s ↦ ‖v s ω‖ ^ 2) (Set.Icc 0 T) nnvolume :=
      hlp.norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)] at hle_Icc
    exact hle_Icc.trans (ENNReal.ofReal_le_ofReal (hE.trans (le_max_left N 0)))
  calc ∫⁻ ω, ∫⁻ s, (‖Function.uncurry Hk (s, ω)‖ₑ) ^ (2 : ℝ≥0∞).toReal ∂μU ∂P
      ≤ ∫⁻ _ω, ENNReal.ofReal (max N 0) ∂P := lintegral_mono_ae hinner
    _ = ENNReal.ofReal (max N 0) := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Almost-sure equality between `multiItoQuadVar` of a stopped bounded control and its
$L^2([0, T])$ energy integral. -/
theorem multiItoQuadVar_stoppedControl_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} {T : ℝ≥0} {N : ℝ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    ∀ᵐ ω ∂P,
      multiItoQuadVar (fun k s ω' ↦ if s ≤ T then -v s ω' k else 0) T ω =
        ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume := by
  filter_upwards [hv.ae_memLp] with ω hlp
  rw [multiItoQuadVar_apply]
  have hcoord_int (k : Fin m) :
      IntegrableOn (fun s ↦ (v s ω k) ^ 2) (Set.Icc 0 T) nnvolume := by
    simpa [IntegrableOn, Function.comp_def] using
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp' hlp).integrable_sq
  calc ∑ k : Fin m, itoQuadVar (fun r ω' ↦ if r ≤ T then -v r ω' k else 0) T ω
      = ∑ k : Fin m, ∫ s in Set.Icc 0 T, (v s ω k) ^ 2 ∂nnvolume := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [itoQuadVar_apply, ← restrict_Ioc_eq_restrict_Icc]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [hs.2]
    _ = ∫ s in Set.Icc 0 T, (∑ k : Fin m, (v s ω k) ^ 2) ∂nnvolume :=
        (integral_finsetSum Finset.univ fun k _ ↦ hcoord_int k).symm
    _ = ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]

/-! ### 3. Budhiraja–Dupuis Variational Lower Bound and Gibbs Entropy Transfer -/

/-- **Variational Lower Bound (Boué–Dupuis / Budhiraja–Dupuis)**: for any bounded Borel measurable
functional `F` on `C([0, T], ℝ^m)` and any bounded-energy predictable control `v`,
`-\log \mathbb{E}_P[e^{-F(B)}] \le \mathbb{E}_P[(1/2) \int_0^T \|v(s)\|^2 ds + F(B^v)]`. -/
theorem budhiraja_dupuis_lower_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} {F : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ}
    (hF_meas : Measurable F) {C : ℝ} (hF_bdd : ∀ w, |F w| ≤ C)
    {N : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) ≤
      ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
        F (continuousPathOnIcc T
          (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω)) ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let H : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if s ≤ T then -v s ω k else 0
  let Btilde : Fin m → ℝ≥0 → Ω → ℝ := fun k ↦ girsanovDrift (B k) (H k) T
  let Z : ℝ≥0 → Ω → ℝ := indepStochasticExp hB H
  let Q : Measure Ω := girsanovMeasure P Z T
  have hH_bi (k : Fin m) : BrownianIntegrable ℱ P (H k) :=
    brownianIntegrable_stoppedControl hv k
  have hH_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P (H k) :=
    (hH_bi k).locallyBrownianIntegrable
  have hQV_eq : ∀ᵐ ω ∂P,
      multiItoQuadVar H T ω = ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume :=
    multiItoQuadVar_stoppedControl_ae_eq hv
  have hQV_le : ∀ᵐ ω ∂P, multiItoQuadVar H T ω ≤ max N 0 := by
    filter_upwards [hQV_eq, hv.ae_energy_le] with ω h1 h2
    exact (h1.le.trans h2).trans (le_max_left N 0)
  have hQV_sm : StronglyMeasurable (multiItoQuadVar H T) :=
    ((isStronglyPredictable_multiItoQuadVar fun k ↦
      (hH_loc k).isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * multiItoQuadVar H T ω)) P := by
    refine Integrable.of_mem_Icc (0 : ℝ) (Real.exp ((1 / 2 : ℝ) * max N 0)) ?_ ?_
    · exact (Real.continuous_exp.comp_stronglyMeasurable
        (hQV_sm.const_mul (1 / 2 : ℝ))).aemeasurable
    · filter_upwards [hQV_le] with ω hω
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith)⟩
  have hGir_f := hB.isFilteredIndepPreBrownian_girsanovDrift_of_novikov hB_cont hH_loc hNov
  have hGir_b : IsIndepBrownian Btilde Q :=
    hB.isIndepBrownian_girsanovDrift_of_novikov hB_cont hH_loc hNov
  let _ : IsProbabilityMeasure Q := hGir_f.1
  have hB_ind : IsIndepBrownian B P := isIndepBrownian_of_isFilteredIndepPreBrownian hB hB_cont
  have hlaw_eq : P.map (continuousPathOnIcc T B) = Q.map (continuousPathOnIcc T Btilde) :=
    map_continuousPathOnIcc_eq_of_isIndepBrownian hB_ind hGir_b T
  have hB_meas : Measurable (continuousPathOnIcc T B) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (hB.coord_isFilteredPreBrownianReal k).adapted) hB_cont
  have hBt_meas : Measurable (continuousPathOnIcc T Btilde) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (stronglyAdapted_girsanovDrift
        ((hB.coord_isFilteredPreBrownianReal k).adapted.stronglyAdapted)
        (hH_loc k).isStronglyPredictable T).adapted)
      (fun k ↦ ae_continuous_girsanovDrift (hB_cont k) (hH_loc k) T)
  have hZ_sm : StronglyMeasurable (Z T) :=
    ((stronglyAdapted_indepStochasticExp hB fun k ↦ (hH_loc k).isStronglyPredictable) T).mono
      (ℱ.le T)
  have hZ_int : Integrable (Z T) P :=
    ((hB.memLp_indepStochasticExp_of_multiItoQuadVar_le hB_cont hH_loc hQV_le
      (p := 1) le_rfl).1).integrable (by norm_num)
  have hchange :
      ∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P =
        ∫ ω, Z T ω * Real.exp (-F (continuousPathOnIcc T Btilde ω)) ∂P := by
    have hsm_expF : AEStronglyMeasurable (fun w ↦ Real.exp (-F w))
        (P.map (continuousPathOnIcc T B)) :=
      (Real.continuous_exp.measurable.comp hF_meas.neg).aestronglyMeasurable
    have h1 : ∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P =
        ∫ w, Real.exp (-F w) ∂(P.map (continuousPathOnIcc T B)) :=
      (integral_map hB_meas.aemeasurable hsm_expF).symm
    have h2 : ∫ w, Real.exp (-F w) ∂(Q.map (continuousPathOnIcc T Btilde)) =
        ∫ ω, Real.exp (-F (continuousPathOnIcc T Btilde ω)) ∂Q :=
      integral_map hBt_meas.aemeasurable (hlaw_eq ▸ hsm_expF)
    have h3 : ∫ ω, Real.exp (-F (continuousPathOnIcc T Btilde ω)) ∂Q =
        ∫ ω, Z T ω * Real.exp (-F (continuousPathOnIcc T Btilde ω)) ∂P := by
      have hset := setIntegral_girsanovMeasure_eq (P := P) (Z := Z) (T := T)
        hZ_sm.aemeasurable (.of_forall fun ω ↦ indepStochasticExp_nonneg hB H T ω)
        MeasurableSet.univ (fun ω ↦ Real.exp (-F (continuousPathOnIcc T Btilde ω)))
      simpa only [setIntegral_univ, smul_eq_mul] using hset
    rw [h1, hlaw_eq, h2, h3]
  let M : Ω → ℝ := indepMultiIto hB H T
  let X : Ω → ℝ := fun ω ↦ M ω - (1 / 2 : ℝ) * multiItoQuadVar H T ω -
    F (continuousPathOnIcc T Btilde ω)
  have hM_int : Integrable M P := (hB.memLp_indepMultiIto hB_cont hH_bi T).integrable one_le_two
  have hQV_int : Integrable (multiItoQuadVar H T) P := by
    refine Integrable.of_mem_Icc 0 (max N 0) hQV_sm.aemeasurable ?_
    filter_upwards [hQV_le] with ω hω
    exact ⟨multiItoQuadVar_nonneg H T ω, hω⟩
  have hF_int : Integrable (fun ω ↦ F (continuousPathOnIcc T Btilde ω)) P :=
    Integrable.of_bound (hF_meas.comp hBt_meas).aestronglyMeasurable (max C 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hF_bdd _).trans (le_max_left C 0))
  have hX_int : Integrable X P := (hM_int.sub (hQV_int.const_mul (1 / 2 : ℝ))).sub hF_int
  have hexpX_ae : (fun ω ↦ Real.exp (X ω)) =ᵐ[P]
      fun ω ↦ Z T ω * Real.exp (-F (continuousPathOnIcc T Btilde ω)) := by
    filter_upwards [(hB.multiLocalItoIntegral_eq_indepMultiIto_indist hB_cont hH_bi).ae_eq_eval T]
      with ω hω
    dsimp only [X, M, Z]
    rw [indepStochasticExp_eq_exp_multiLocalItoIntegral, hω, ← Real.exp_add, sub_eq_add_neg]
  have hexpX_int : Integrable (Real.exp ∘ X) P := by
    refine Integrable.congr ?_ hexpX_ae.symm
    refine hZ_int.mul_const (Real.exp (max C 0)) |>.mono'
      ((hZ_sm.aestronglyMeasurable).mul
        (Real.continuous_exp.measurable.comp (hF_meas.neg.comp hBt_meas)).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (indepStochasticExp_nonneg hB H T ω),
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (indepStochasticExp_nonneg hB H T ω)
    have hle := neg_le_abs (F (continuousPathOnIcc T Btilde ω))
    exact hle.trans ((hF_bdd _).trans (le_max_left C 0))
  have hjensen : Real.exp (∫ ω, X ω ∂P) ≤ ∫ ω, Real.exp (X ω) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) hX_int hexpX_int
  have hX_integral :
      ∫ ω, X ω ∂P =
        -(∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
          F (continuousPathOnIcc T Btilde ω)) ∂P) := by
    have hM0 : ∫ ω, M ω ∂P = 0 := hB.integral_indepMultiIto_eq_zero hB_cont hH_bi T
    have hE_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) P :=
      (hQV_int.const_mul (1 / 2 : ℝ)).congr (hQV_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hE_eq : ∫ ω, (1 / 2 : ℝ) * multiItoQuadVar H T ω ∂P =
        ∫ ω, (1 / 2 : ℝ) * ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume ∂P :=
      integral_congr_ae (hQV_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hMQV : Integrable (fun ω ↦ M ω - (1 / 2 : ℝ) * multiItoQuadVar H T ω) P :=
      hM_int.sub (hQV_int.const_mul (1 / 2 : ℝ))
    dsimp only [X]
    rw [integral_sub hMQV hF_int,
      integral_sub hM_int (hQV_int.const_mul (1 / 2 : ℝ)), hM0, zero_sub, hE_eq,
      integral_add hE_int hF_int]
    ring
  have hRHS_eq : ∫ ω, Real.exp (X ω) ∂P = ∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P := by
    rw [integral_congr_ae hexpX_ae, ← hchange]
  rw [hX_integral, hRHS_eq] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  linarith

private lemma exp_le_one_add_mul_exp {u M : ℝ} (hu : 0 ≤ u) (huM : u ≤ M) :
    Real.exp u ≤ 1 + Real.exp M * u := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
    (f' := Real.exp) (s := Set.Icc 0 u) (C := Real.exp M)
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr (ht.2.trans huM))
    (convex_Icc 0 u) (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)
  rw [Real.exp_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu))] at hmv
  linarith

/-- **Gibbs entropy-transfer inequality**: for any bounded measurable functionals `F, G` with
`|F w| ≤ C` and `|G w| ≤ C`, any `α > 0`, and any bounded-energy predictable control `v`,
`E_P[|F(B^v) - G(B^v)|] ≤ (1 / α) * (1 / 2 * E_P[∫_0^T ‖v‖^2]) + exp(2 C α) * E_P[|F(B) - G(B)|]`.
-/
theorem gibbs_entropy_transfer {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} {F G : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G) {C : ℝ} (_hC : 0 ≤ C)
    (hF_bdd : ∀ w, |F w| ≤ C) (hG_bdd : ∀ w, |G w| ≤ C)
    {α : ℝ} (hα : 0 < α) {N : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : IsBoundedPredictableControl ℱ P m T N v) :
    ∫ ω, |F (continuousPathOnIcc T
        (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω) -
        G (continuousPathOnIcc T
        (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω)| ∂P ≤
      (1 / α) * ((1 / 2 : ℝ) * ∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P) +
        Real.exp (2 * C * α) *
          ∫ ω, |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)| ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Btilde : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T
  let D : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ := fun w ↦ |F w - G w|
  have hD_meas : Measurable D := continuous_abs.measurable.comp (hF_meas.sub hG_meas)
  have hD_bdd (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) : D w ≤ 2 * C := by
    calc |F w - G w| ≤ |F w| + |G w| := abs_sub _ _
      _ ≤ C + C := add_le_add (hF_bdd w) (hG_bdd w)
      _ = 2 * C := by ring
  let Φ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ := fun w ↦ -(α * D w)
  have hΦ_meas : Measurable Φ := (hD_meas.const_mul α).neg
  have hΦ_bdd (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) : |Φ w| ≤ 2 * C * α := by
    dsimp only [Φ]
    rw [abs_neg, abs_mul, abs_of_pos hα, abs_of_nonneg (abs_nonneg _)]
    calc α * D w ≤ α * (2 * C) := mul_le_mul_of_nonneg_left (hD_bdd w) hα.le
      _ = 2 * C * α := by ring
  have hlb := budhiraja_dupuis_lower_bound hℱ hB hB_cont hΦ_meas hΦ_bdd hv
  have hB_meas : Measurable (continuousPathOnIcc T B) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (hB.coord_isFilteredPreBrownianReal k).adapted) hB_cont
  have hH_loc (k : Fin m) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then -v s ω k else 0) :=
    (brownianIntegrable_stoppedControl hv k).locallyBrownianIntegrable
  have hBt_meas : Measurable (continuousPathOnIcc T Btilde) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (stronglyAdapted_girsanovDrift
        ((hB.coord_isFilteredPreBrownianReal k).adapted.stronglyAdapted)
        (hH_loc k).isStronglyPredictable T).adapted)
      (fun k ↦ ae_continuous_girsanovDrift (hB_cont k) (hH_loc k) T)
  have hDB_int : Integrable (fun ω ↦ D (continuousPathOnIcc T B ω)) P :=
    Integrable.of_bound (hD_meas.comp hB_meas).aestronglyMeasurable (2 * C)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hD_bdd _)
  have hDBt_int : Integrable (fun ω ↦ D (continuousPathOnIcc T Btilde ω)) P :=
    Integrable.of_bound (hD_meas.comp hBt_meas).aestronglyMeasurable (2 * C)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hD_bdd _)
  have hE_int : Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) P := by
    have hQV_sm : StronglyMeasurable
        (multiItoQuadVar (fun k s ω ↦ if s ≤ T then -v s ω k else 0) T) :=
      ((isStronglyPredictable_multiItoQuadVar fun k ↦
        (hH_loc k).isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)
    have hQV_eq := multiItoQuadVar_stoppedControl_ae_eq hv
    refine (Integrable.of_mem_Icc 0 (max N 0) hQV_sm.aemeasurable ?_).congr hQV_eq
    filter_upwards [hQV_eq, hv.ae_energy_le] with ω h1 h2
    exact ⟨multiItoQuadVar_nonneg _ T ω, (h1.le.trans h2).trans (le_max_left N 0)⟩
  have hexp_int : Integrable (fun ω ↦ Real.exp (α * D (continuousPathOnIcc T B ω))) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        ((hD_meas.comp hB_meas).const_mul α)).aestronglyMeasurable
      (Real.exp (2 * C * α))
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [hD_bdd (continuousPathOnIcc T B ω)]))
  have hlin_int :
      Integrable (fun ω ↦ 1 + Real.exp (2 * C * α) * (α * D (continuousPathOnIcc T B ω))) P :=
    (integrable_const 1).add ((hDB_int.const_mul α).const_mul (Real.exp (2 * C * α)))
  have hexp_le :
      ∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P ≤
        1 + Real.exp (2 * C * α) * α * ∫ ω, D (continuousPathOnIcc T B ω) ∂P := by
    have hpt (ω : Ω) :
        Real.exp (α * D (continuousPathOnIcc T B ω)) ≤
          1 + Real.exp (2 * C * α) * (α * D (continuousPathOnIcc T B ω)) :=
      exp_le_one_add_mul_exp (mul_nonneg hα.le (abs_nonneg _))
        (by nlinarith [hD_bdd (continuousPathOnIcc T B ω)])
    calc ∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P
        ≤ ∫ ω, (1 + Real.exp (2 * C * α) * (α * D (continuousPathOnIcc T B ω))) ∂P :=
          integral_mono hexp_int hlin_int hpt
      _ = (∫ _ω, (1 : ℝ) ∂P) +
            ∫ ω, Real.exp (2 * C * α) * (α * D (continuousPathOnIcc T B ω)) ∂P :=
          integral_add (integrable_const 1) ((hDB_int.const_mul α).const_mul _)
      _ = 1 + Real.exp (2 * C * α) * α * ∫ ω, D (continuousPathOnIcc T B ω) ∂P := by
          rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
          ring
  have hpos_int : 0 < ∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P := by
    have h1 : (1 : ℝ) ≤ ∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P := by
      calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P := by simp
        _ ≤ ∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P :=
            integral_mono (integrable_const 1) hexp_int fun ω ↦
              Real.one_le_exp (mul_nonneg hα.le (abs_nonneg _))
    linarith
  have hlog_le :
      Real.log (∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P) ≤
        Real.exp (2 * C * α) * α * ∫ ω, D (continuousPathOnIcc T B ω) ∂P := by
    calc Real.log (∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P)
        ≤ (∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P) - 1 :=
          Real.log_le_sub_one_of_pos hpos_int
      _ ≤ Real.exp (2 * C * α) * α * ∫ ω, D (continuousPathOnIcc T B ω) ∂P := by
          linarith [hexp_le]
  have hlb' :
      α * ∫ ω, D (continuousPathOnIcc T Btilde ω) ∂P ≤
        (1 / 2 : ℝ) * (∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P) +
          Real.log (∫ ω, Real.exp (α * D (continuousPathOnIcc T B ω)) ∂P) := by
    have hrhs_split :
        ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
            Φ (continuousPathOnIcc T Btilde ω)) ∂P =
          (1 / 2 : ℝ) * (∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P) -
            α * ∫ ω, D (continuousPathOnIcc T Btilde ω) ∂P := by
      have hΦ_int : Integrable (fun ω ↦ -(α * D (continuousPathOnIcc T Btilde ω))) P :=
        (hDBt_int.const_mul α).neg
      dsimp only [Φ]
      rw [integral_add (hE_int.const_mul (1 / 2 : ℝ)) hΦ_int,
        integral_const_mul, integral_neg, integral_const_mul]
      ring
    have hlhs_eq : (fun ω ↦ Real.exp (-Φ (continuousPathOnIcc T B ω))) =
        fun ω ↦ Real.exp (α * D (continuousPathOnIcc T B ω)) := by
      ext ω; simp [Φ]
    rw [hrhs_split, hlhs_eq] at hlb
    linarith
  have hcomb :
      α * ∫ ω, D (continuousPathOnIcc T Btilde ω) ∂P ≤
        (1 / 2 : ℝ) * (∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P) +
          Real.exp (2 * C * α) * α * ∫ ω, D (continuousPathOnIcc T B ω) ∂P := by
    linarith [hlb', hlog_le]
  have hdiv := (le_div_iff₀' hα).mpr hcomb
  calc ∫ ω, D (continuousPathOnIcc T Btilde ω) ∂P
      ≤ ((1 / 2 : ℝ) * (∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P) +
          Real.exp (2 * C * α) * α * ∫ ω, D (continuousPathOnIcc T B ω) ∂P) / α := hdiv
    _ = (1 / α) * ((1 / 2 : ℝ) * ∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P) +
          Real.exp (2 * C * α) * ∫ ω, D (continuousPathOnIcc T B ω) ∂P := by
        field_simp [hα.ne']

end PaperLib
