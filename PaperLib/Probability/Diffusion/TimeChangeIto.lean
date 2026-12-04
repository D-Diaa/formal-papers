module

public import PaperLib.Probability.Diffusion.TimeChangeReflected

import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.TimeMeasure

/-!
# Time-Changed Stochastic Integrals and Dominated Optional Sampling

This module develops continuous-time dominated optional sampling for almost-surely continuous
martingales together with the `L²` time-change identification theorem for Itô integrals against
`PaperLib.ProbabilityTheory.timeChangedBrownian` on an arbitrary filtered probability space carrying
a continuous filtered pre-Brownian motion:

1. **A.s.-continuous dominated optional sampling (`PaperLib.MeasureTheory.Martingale`)**:
   `setIntegral_stoppedValue_min_eq_of_le_continuous_ae` for bounded stopping times `σ ≤ τ ≤ T`
   when sample-path continuity holds `P`-almost surely.
2. **Time-change stochastic integral identification
   (`PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE`)**:
   `brownianIntegrable_timeChanged_comp` and `itoIntegral_timeChanged_comp_ae_eq`, identifying the
   `timeChangedBrownian` Itô integral of any `reflectedSDEFiltration`-Brownian-integrable `H`
   with the stopped original-time `B`-Itô integral of
   `H(C_v ω, ω) * (timeChangedVol μ σ (Y_v ω))⁻¹` evaluated at
   `(timeChangeInv B μ σ S_b S_0 t ω).untopA`.
   Includes the unit-integrand corollary `itoIntegral_timeChanged_one_ae_eq`.

## Main declarations

* `PaperLib.MeasureTheory.Martingale.setIntegral_stoppedValue_min_eq_of_le_continuous_ae`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.brownianIntegrable_timeChanged_comp`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.itoIntegral_timeChanged_comp_ae_eq`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.itoIntegral_timeChanged_one_ae_eq`
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal Interval NNReal Topology

namespace PaperLib

/-! ### Section 1: Dominated Optional Sampling for A.s. Continuous Martingales -/

namespace MeasureTheory.Martingale

/-- Finite-horizon set-integral optional sampling for an almost-surely continuous martingale `M`
uniformly dominated on `[0, T]` by an integrable bound `Y`, at stopping times `σ ≤ τ` over any
`ℱ_σ`-measurable event `A`. -/
theorem setIntegral_stoppedValue_min_eq_of_le_continuous_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) (hστ : ∀ ω, σ ω ≤ τ ω) (T : ℝ≥0)
    {Y : Ω → ℝ} (hY : Integrable Y P) (hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Y ω)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    Integrable (stoppedValue M (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      Integrable (stoppedValue M (fun ω ↦ min (σ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      ∫ ω in A, stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P =
        ∫ ω in A, stoppedValue M (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω ∂P := by
  let cut (ρ : Ω → WithTop ℝ≥0) ω : WithTop ℝ≥0 := min (ρ ω) (T : WithTop ℝ≥0)
  let seq (ρ : Ω → WithTop ℝ≥0) (n : ℕ) ω := cut (dyadicCeilTime n ∘ ρ) ω
  have hst {ρ} (hρ : IsStoppingTime ℱ ρ) n := (hρ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hcnt ρ n : (range (seq ρ n)).Countable := (countable_range_dyadicCeilTime ρ n).range_min
    ((countable_singleton _).mono range_const_subset)
  have hint {ρ} (hρ : IsStoppingTime ℱ ρ) n : Integrable (stoppedValue M (seq ρ n)) P :=
    hM.integrable_stoppedValue_of_countable_range (hst hρ n) (hcnt ρ n) fun _ ↦ min_le_right _ _
  have hset_n n : ∫ ω in A, stoppedValue M (seq τ n) ω ∂P =
      ∫ ω in A, stoppedValue M (seq σ n) ω ∂P := by
    have hce := hM.stoppedValue_min_ae_eq_condExp_of_countable_range (hst hτ n)
      (hσ.dyadicCeilTime n) (hcnt τ n) (countable_range_dyadicCeilTime σ n)
      (fun _ ↦ min_le_right _ _)
    have hseq : (fun ω ↦ min (dyadicCeilTime n (σ ω)) (seq τ n ω)) = seq σ n := funext fun ω ↦ by
      dsimp only [seq, cut, Function.comp_apply]
      rw [← min_assoc, min_eq_left (monotone_dyadicCeilTime n (hστ ω))]
    change (stoppedValue M fun ω ↦ min (dyadicCeilTime n (σ ω)) (seq τ n ω)) =ᵐ[P] _ at hce
    rw [hseq] at hce
    rw [← setIntegral_condExp (hσ.dyadicCeilTime n).measurableSpace_le (hint hτ n)
      (hσ.measurableSpace_mono (hσ.dyadicCeilTime n) (fun ω ↦ le_dyadicCeilTime n (σ ω)) A hA)]
    exact setIntegral_congr_ae (hσ.measurableSpace_le A hA) (hce.symm.mono fun _ h _ ↦ h)
  have hdom_cut ρ : ∀ᵐ ω ∂(P.restrict A), ‖stoppedValue M (cut ρ) ω‖ ≤ Y ω :=
    (ae_restrict_of_ae (s := A) hdom).mono fun ω hω ↦ by
      simpa only [stoppedValue, Real.norm_eq_abs] using hω _ ((WithTop.untopA_le_iff
        (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top T)).ne).mpr (min_le_right _ _))
  have hlim_cut ρ : ∀ᵐ ω ∂(P.restrict A),
      Tendsto (fun n ↦ stoppedValue M (seq ρ n) ω) atTop (𝓝 (stoppedValue M (cut ρ) ω)) :=
    (ae_restrict_of_ae (s := A) hcont).mono fun ω hcω ↦ by
      simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), seq, cut,
        Function.comp_apply] using
        tendsto_stoppedProcess_dyadicCeilTime M ρ T ω hcω.continuousAt.continuousWithinAt
  have hae {ρ} (hρ : IsStoppingTime ℱ ρ) n :=
    ((hint hρ n).integrableOn (s := A)).aestronglyMeasurable
  have hint_cut {ρ} (hρ : IsStoppingTime ℱ ρ) :
      Integrable (stoppedValue M (cut ρ)) (P.restrict A) :=
    hY.integrableOn.mono' (aestronglyMeasurable_of_tendsto_ae atTop (hae hρ) (hlim_cut ρ))
      (hdom_cut ρ)
  have hL {ρ} (hρ : IsStoppingTime ℱ ρ) := tendsto_integral_of_dominated_convergence Y
    (hae hρ) hY.integrableOn (fun n ↦ hdom_cut (dyadicCeilTime n ∘ ρ)) (hlim_cut ρ)
  have hL_τ := hL hτ; simp_rw [hset_n] at hL_τ
  exact ⟨hint_cut hτ, hint_cut hσ, tendsto_nhds_unique hL_τ (hL hσ)⟩

end MeasureTheory.Martingale

/-! ### Section 2: Martingale Energy Polarization and Time-Change Itô Identification -/

namespace ProbabilityTheory

private lemma intIicEq {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, g s ∂nnvolume = ∫ s in Set.Ioc 0 t, g s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma intIicSub {g : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hg : IntegrableOn g (Set.Ioc 0 b) nnvolume) :
    ∫ s in Iic b, g s ∂nnvolume - ∫ s in Iic a, g s ∂nnvolume =
      ∫ s in Set.Ioc a b, g s ∂nnvolume := by
  rw [intIicEq, intIicEq, ← Set.Ioc_union_Ioc_eq_Ioc zero_le hab,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg.mono_set (Set.Ioc_subset_Ioc_right hab)) (hg.mono_set (Set.Ioc_subset_Ioc_left zero_le)),
    add_sub_cancel_left]

private lemma integral_timeMeasure_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure T) = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure T,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private noncomputable def dyadicFloorApprox {Ω : Type*} (B n : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc (-(B * 2 ^ n : ℤ)) (B * 2 ^ n : ℤ),
    ((k : ℝ) / 2 ^ n) * (if Int.floor (2 ^ n * f ω) = k then 1 else 0)

private lemma measurable_dyadicFloorApprox {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : Measurable[m] f) (B n : ℕ) :
    Measurable[m] (dyadicFloorApprox B n f) :=
  let : MeasurableSpace Ω := m
  Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
    (Measurable.ite (Int.measurable_floor.comp (measurable_const.mul hf)
      (measurableSet_singleton k)) measurable_const measurable_const)

private lemma dyadicFloorApprox_sub_le {Ω : Type*} {B n : ℕ} {f : Ω → ℝ} {ω : Ω}
    (hx : |f ω| ≤ B) : |dyadicFloorApprox B n f ω - f ω| ≤ 1 / (2 : ℝ) ^ n := by
  have hx1 : -(B : ℝ) ≤ f ω := by linarith [(abs_le.mp hx).1]
  have hx2 : f ω ≤ (B : ℝ) := (abs_le.mp hx).2
  have h2p : (0 : ℝ) < 2 ^ n := by positivity
  have hmem : Int.floor (2 ^ n * f ω) ∈ Finset.Icc (-(B * 2 ^ n : ℤ)) (B * 2 ^ n : ℤ) := by
    rw [Finset.mem_Icc]; constructor
    · exact Int.le_floor.mpr (by push_cast; nlinarith)
    · have hlt : Int.floor (2 ^ n * f ω) < (B * 2 ^ n : ℤ) + 1 :=
        Int.floor_lt.mpr (by push_cast; nlinarith)
      omega
  dsimp only [dyadicFloorApprox]
  rw [Finset.sum_eq_single (Int.floor (2 ^ n * f ω)) (fun k _ hne ↦ by simp [hne.symm])
      (fun hm ↦ absurd hmem hm), ite_eq_left rfl, mul_one]
  have hlo : (Int.floor (2 ^ n * f ω) : ℝ) / 2 ^ n ≤ f ω :=
    (div_le_iff₀ h2p).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))
  have hhi : f ω < (Int.floor (2 ^ n * f ω) : ℝ) / 2 ^ n + 1 / 2 ^ n := by
    rw [← add_div, lt_div_iff₀ h2p, mul_comm]; exact Int.lt_floor_add_one _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

private lemma abs_dyadicFloorApprox_le {Ω : Type*} (B n : ℕ) (f : Ω → ℝ) (ω : Ω) :
    |dyadicFloorApprox B n f ω| ≤ |f ω| + 1 := by
  dsimp only [dyadicFloorApprox]
  by_cases hmem : Int.floor (2 ^ n * f ω) ∈ Finset.Icc (-(B * 2 ^ n : ℤ)) (B * 2 ^ n : ℤ)
  · rw [Finset.sum_eq_single (Int.floor (2 ^ n * f ω)) (fun k _ hne ↦ by simp [hne.symm])
        (fun hm ↦ absurd hmem hm), ite_eq_left rfl, mul_one]
    have h2p : (0 : ℝ) < 2 ^ n := by positivity
    have hhi : (Int.floor (2 ^ n * f ω) : ℝ) / 2 ^ n ≤ f ω :=
      (div_le_iff₀ h2p).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))
    have hlo : f ω < (Int.floor (2 ^ n * f ω) : ℝ) / 2 ^ n + 1 / 2 ^ n := by
      rw [← add_div, lt_div_iff₀ h2p, mul_comm]; exact Int.lt_floor_add_one _
    have h21 : (1 : ℝ) / 2 ^ n ≤ 1 :=
      div_le_self zero_le_one (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    exact abs_le.mpr ⟨by linarith [neg_abs_le (f ω)], by linarith [le_abs_self (f ω)]⟩
  · rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [show Int.floor (2 ^ n * f ω) ≠ k from fun he ↦ hmem (he ▸ hk)], abs_zero]
    positivity

private lemma martingale_itoIntegral_sq_sub_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W K : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hK : BrownianIntegrable ℱ P K)
    {B : ℝ} (_hB : 0 ≤ B) (hK_bd : ∀ s ω, |K s ω| ≤ B) :
    Martingale (fun t ω ↦ (hW.itoIntegral K t ω) ^ 2 -
      ∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let N := hW.itoIntegral K; let G2 s ω := 2 * N s ω * K s ω
  have hN_pred := hW.isStronglyPredictable_itoIntegral hc hK
  have hN_cont := hW.ae_continuous_itoIntegral hc hK
  have hN0 := hW.itoIntegral_zero_ae_eq hc hK
  have hG2_pred := (hN_pred.const_mul 2).mul hK.isStronglyPredictable
  have hG2_bi : BrownianIntegrable ℱ P G2 := by
    refine ⟨hG2_pred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    let Z ω := sSup ((fun u ↦ |N u ω|) '' Set.Icc 0 T)
    refine (((hW.memLp_sSup_abs_itoIntegral hc hK T).const_mul (2 * B)).comp_snd
      (timeMeasure T)).mono (hG2_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (by rw [Measure.prod_prod, timeMeasure_def,
        Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
        zero_mul] : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set _)) = 0),
      Measure.quasiMeasurePreserving_snd.ae hN_cont] with p hpT hcp
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, not_not] at hpT
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, Real.norm_eq_abs]
    have hNp : |N p.1 p.2| ≤ Z p.2 :=
      le_csSup (isCompact_Icc.image hcp.abs).bddAbove ⟨p.1, ⟨zero_le, hpT.2⟩, rfl⟩
    dsimp only [G2]; rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left hNp zero_le_two) (hK_bd p.1 p.2) (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hNp))).trans_eq (by ring)).trans
      (le_abs_self _)
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := funext fun x ↦ by simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ 2 := by rw [hd1]; ext; simp
  have hM_sa : StronglyAdapted ℱ
      (fun t ω ↦ N t ω ^ 2 - ∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume) := fun t ↦ by
    have hInt := (isStronglyPredictable_integral_sq hK.isStronglyPredictable).stronglyAdapted t
    have hI_eq : (fun ω ↦ ∫ s in Set.Ioc 0 t, (K s ω) ^ 2 ∂nnvolume) =
        fun ω ↦ ∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume := funext fun ω ↦ (intIicEq t).symm
    rw [hI_eq] at hInt
    exact ((hN_pred.stronglyAdapted t).pow 2).sub hInt
  refine (hW.martingale_itoIntegral hc hG2_bi).congr hM_sa fun t ↦ ?_
  have hito := hW.ito_formula_contDiff_predictable hc (by simpa using contDiff_id.pow 2) hN_pred
    hN_cont hK.locallyBrownianIntegrable (T := t) (b := 0) (.of_forall fun _ ↦ integrableOn_zero)
    (by filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hc hK, hN0] with ω hω h0 u _
        simp [hω u, h0])
  have hG2_eq : hW.localItoIntegral (fun s ω' ↦ deriv (fun x : ℝ ↦ x ^ 2) (N s ω') * K s ω')
      ≡ᵐ[P] hW.itoIntegral G2 := by
    rw [hd1]; exact hW.localItoIntegral_eq_itoIntegral_indist hc hG2_bi
  filter_upwards [hito, hG2_eq.ae_eq_eval t, hN0] with ω hitoω hlocω hN0ω
  have h0' : hW.itoIntegral K 0 ω = 0 := hN0ω; have h_eq := hitoω t le_rfl
  simp only [Pi.zero_apply, mul_zero, zero_add, hd2, one_div, mul_assoc] at h_eq
  rw [show (fun s ↦ (2 : ℝ)⁻¹ * (2 * K s ω ^ 2)) = fun s ↦ K s ω ^ 2 by ext; ring] at h_eq
  dsimp only [N] at *; rw [h0', zero_pow two_ne_zero, sub_zero] at h_eq
  rw [h_eq, hlocω, add_sub_cancel_right]

private lemma integrable_setIntegral_mul_Ioc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {K₁ K₂ : ℝ≥0 → Ω → ℝ}
    (hK₁ : BrownianIntegrable ℱ P K₁) (hK₂ : BrownianIntegrable ℱ P K₂)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hK₁_bd : ∀ s ω, |K₁ s ω| ≤ B₁) (hK₂_bd : ∀ s ω, |K₂ s ω| ≤ B₂)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) {M : ℝ≥0} (hτM : ∀ ω, τ ω ≤ (M : WithTop ℝ≥0)) (A : Set Ω) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume)
      (P.restrict A) := by
  have hσM (ω : Ω) : σ ω ≤ (M : WithTop ℝ≥0) := (hστ ω).trans (hτM ω)
  have hστ_u (ω : Ω) : (σ ω).untopA ≤ (τ ω).untopA := by
    rw [WithTop.untopA_le_iff (lt_of_le_of_lt (hσM ω) (WithTop.coe_lt_top M)).ne,
      WithTop.untopA_eq_untop (lt_of_le_of_lt (hτM ω) (WithTop.coe_lt_top M)).ne,
      WithTop.coe_untop]
    exact hστ ω
  have hτ_u (ω : Ω) : (τ ω).untopA ≤ M :=
    (WithTop.untopA_le_iff (lt_of_le_of_lt (hτM ω) (WithTop.coe_lt_top M)).ne).mpr (hτM ω)
  have hK_prog : IsStronglyProgressive ℱ (fun t ω ↦ ∫ s in Iic t, K₁ s ω * K₂ s ω ∂nnvolume) := by
    have hInt := isStronglyPredictable_integral_mul
      hK₁.isStronglyPredictable hK₂.isStronglyPredictable
    rw [show (fun t ω ↦ ∫ s in Set.Ioc 0 t, K₁ s ω * K₂ s ω ∂nnvolume) =
        fun t ω ↦ ∫ s in Iic t, K₁ s ω * K₂ s ω ∂nnvolume from funext fun t ↦
      funext fun ω ↦ (intIicEq t).symm] at hInt
    exact hInt.isStronglyProgressive
  have hm_at {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) :
      Measurable (fun ω ↦ ∫ s in Iic (ρ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume) :=
    (measurable_stoppedValue hK_prog hρ).mono hρ.measurableSpace_le le_rfl
  have h_int_loc (ω : Ω) (t : ℝ≥0) :
      IntegrableOn (fun s ↦ K₁ s ω * K₂ s ω) (Set.Ioc 0 t) nnvolume :=
    (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
      nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤) (C := B₁ * B₂)).mono'
      ((((hK₁.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).mul
        ((hK₂.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK₁_bd s ω) (hK₂_bd s ω) (abs_nonneg _) hB₁)
  have hm : Measurable (fun ω ↦
      ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume) =
        (fun ω ↦ ∫ s in Iic (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume) -
          fun ω ↦ ∫ s in Iic (σ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume :=
      funext fun ω ↦ (intIicSub (hστ_u ω) (h_int_loc ω _)).symm
    rw [heq]; exact (hm_at hτ).sub (hm_at hσ)
  refine (integrable_const (B₁ * B₂ * (M : ℝ))).mono' hm.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle := setIntegral_mono_on
    ((h_int_loc ω (τ ω).untopA).mono_set (Set.Ioc_subset_Ioc_left zero_le)).norm
    (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
      nnvolume (Set.Ioc (σ ω).untopA (τ ω).untopA) ≠ ⊤) (C := B₁ * B₂))
    measurableSet_Ioc fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK₁_bd s ω) (hK₂_bd s ω) (abs_nonneg _) hB₁
  rw [setIntegral_const, smul_eq_mul, measureReal_def, nnvolume_Ioc, ENNReal.coe_toReal] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (tsub_le_self.trans (hτ_u ω) :
    (τ ω).untopA - (σ ω).untopA ≤ M))
    (mul_nonneg hB₁ ((abs_nonneg _).trans (hK₂_bd 0 ω)))).trans_eq (mul_comm _ _))

private lemma setIntegral_sq_sub_itoIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W K : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hK : BrownianIntegrable ℱ P K)
    {B : ℝ} (hB : 0 ≤ B) (hK_bd : ∀ s ω, |K s ω| ≤ B)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) {M : ℝ≥0} (hτM : ∀ ω, τ ω ≤ (M : WithTop ℝ≥0))
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, (hW.itoIntegral K (τ ω).untopA ω - hW.itoIntegral K (σ ω).untopA ω) ^ 2 ∂P =
      ∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, (K s ω) ^ 2 ∂nnvolume ∂P := by
  let X := hW.itoIntegral K
  have hX_mart := hW.martingale_itoIntegral hc hK
  have hX_pred := hW.isStronglyPredictable_itoIntegral hc hK
  have hX_cont := hW.ae_continuous_itoIntegral hc hK
  let Z := fun ω ↦ sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 M)
  have hZ_mem : MemLp Z 2 P := hW.memLp_sSup_abs_itoIntegral hc hK M
  have hZ_int : Integrable Z P := hZ_mem.integrable one_le_two
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := hZ_mem.integrable_sq
  have hZ_bd : ∀ᵐ ω ∂P, ∀ u ≤ M, |X u ω| ≤ Z ω := hX_cont.mono fun ω hcp u hu ↦
    le_csSup (isCompact_Icc.image hcp.abs).bddAbove ⟨u, ⟨zero_le, hu⟩, rfl⟩
  have hσM : ∀ ω, σ ω ≤ (M : WithTop ℝ≥0) := fun ω ↦ (hστ ω).trans (hτM ω)
  have hcut_eq {ρ : Ω → WithTop ℝ≥0} (hρ : ∀ ω, ρ ω ≤ (M : WithTop ℝ≥0)) (ω : Ω) :
      (min (ρ ω) (M : WithTop ℝ≥0)).untopA = (ρ ω).untopA := by rw [min_eq_left (hρ ω)]
  have hστ_untop (ω : Ω) : (σ ω).untopA ≤ (τ ω).untopA := by
    rw [WithTop.untopA_le_iff (lt_of_le_of_lt (hσM ω) (WithTop.coe_lt_top M)).ne,
      WithTop.untopA_eq_untop (lt_of_le_of_lt (hτM ω) (WithTop.coe_lt_top M)).ne,
      WithTop.coe_untop]
    exact hστ ω
  have hXρ_m {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) :
      Measurable (fun ω ↦ X (ρ ω).untopA ω) :=
    (measurable_stoppedValue hX_pred.isStronglyProgressive hρ).mono hρ.measurableSpace_le le_rfl
  have hXρ_L2 {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ)
      (hρM : ∀ ω, ρ ω ≤ (M : WithTop ℝ≥0)) : MemLp (fun ω ↦ X (ρ ω).untopA ω) 2 P :=
    hZ_mem.mono (hXρ_m hρ).aestronglyMeasurable (hZ_bd.mono fun ω hω ↦ by
      simpa only [Real.norm_eq_abs] using (hω _ ((WithTop.untopA_le_iff (lt_of_le_of_lt (hρM ω)
        (WithTop.coe_lt_top M)).ne).mpr (hρM ω))).trans (le_abs_self _))
  have hXτ_L2 := hXρ_L2 hτ hτM; have hXσ_L2 := hXρ_L2 hσ hσM
  have hK2_int (t : ℝ≥0) (ω : Ω) : IntegrableOn (fun s ↦ (K s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
    have hKm : Measurable (fun s ↦ (K s ω) ^ 2) :=
      (((hK.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2)
    refine (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
      nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤) (C := B ^ 2)).mono'
      hKm.aestronglyMeasurable (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_bd s ω) 2)
  have hK2_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ ∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume) := by
    simp_rw [intIicEq]; exact continuous_integral_Ioc_of_forall_integrable fun t ↦ hK2_int t ω
  have hK2_bd (t : ℝ≥0) (ht : t ≤ M) (ω : Ω) :
      |∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume| ≤ B ^ 2 * (M : ℝ) := by
    rw [intIicEq, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
    have hle := setIntegral_mono_on (hK2_int t ω) (integrableOn_const (by
        rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
          nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤) (C := B ^ 2))
      measurableSet_Ioc fun s _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK_bd s ω) 2
    rw [setIntegral_const, smul_eq_mul, measureReal_def, nnvolume_Ioc, ENNReal.coe_toReal,
      tsub_zero] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
      (sq_nonneg B)).trans_eq (mul_comm _ _))
  let Q := fun t ω ↦ X t ω ^ 2 - ∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume
  have hQ_opt :=
    PaperLib.MeasureTheory.Martingale.setIntegral_stoppedValue_min_eq_of_le_continuous_ae
      (martingale_itoIntegral_sq_sub_integral hW hc hK hB hK_bd)
      (hX_cont.mono fun ω hcω ↦ (hcω.pow 2).sub (hK2_cont ω)) hσ hτ hστ M
      (hZ2_int.add (integrable_const (B ^ 2 * (M : ℝ))))
      (hZ_bd.mono fun ω hω t ht ↦ (abs_sub _ _).trans (add_le_add
        (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hω t ht) 2) (hK2_bd t ht ω))) hA
  have hQ_eq : ∫ ω in A, Q (τ ω).untopA ω ∂P = ∫ ω in A, Q (σ ω).untopA ω ∂P := by
    simpa only [stoppedValue, hcut_eq hτM, hcut_eq hσM] using hQ_opt.2.2
  have hK_Ioc_int {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ)
      (hρM : ∀ ω, ρ ω ≤ (M : WithTop ℝ≥0)) :
      Integrable (fun ω ↦ ∫ s in Iic (ρ ω).untopA, (K s ω) ^ 2 ∂nnvolume) (P.restrict A) := by
    have hK_prog : IsStronglyProgressive ℱ (fun t ω ↦ ∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume) := by
      have hInt := isStronglyPredictable_integral_sq hK.isStronglyPredictable
      rw [show (fun t ω ↦ ∫ s in Set.Ioc 0 t, (K s ω) ^ 2 ∂nnvolume) =
          fun t ω ↦ ∫ s in Iic t, (K s ω) ^ 2 ∂nnvolume from funext fun t ↦
        funext fun ω ↦ (intIicEq t).symm] at hInt
      exact hInt.isStronglyProgressive
    refine (integrable_const (B ^ 2 * (M : ℝ))).mono'
      ((measurable_stoppedValue hK_prog hρ).mono hρ.measurableSpace_le le_rfl).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hK2_bd _ ((WithTop.untopA_le_iff (lt_of_le_of_lt (hρM ω) (WithTop.coe_lt_top M)).ne).mpr
      (hρM ω)) ω
  have hK_eq : ∫ ω in A, (X (τ ω).untopA ω ^ 2 - X (σ ω).untopA ω ^ 2) ∂P =
      ∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, (K s ω) ^ 2 ∂nnvolume ∂P := by
    have hXτ_int : Integrable (fun ω ↦ X (τ ω).untopA ω ^ 2) (P.restrict A) :=
      hXτ_L2.integrable_sq.integrableOn
    have hXσ_int : Integrable (fun ω ↦ X (σ ω).untopA ω ^ 2) (P.restrict A) :=
      hXσ_L2.integrable_sq.integrableOn
    have hKτ_int := hK_Ioc_int hτ hτM; have hKσ_int := hK_Ioc_int hσ hσM
    dsimp only [Q] at hQ_eq
    rw [integral_sub hXτ_int hKτ_int, integral_sub hXσ_int hKσ_int] at hQ_eq
    rw [integral_sub hXτ_int hXσ_int]
    have hsub_int : ∫ ω in A, (∫ s in Iic (τ ω).untopA, (K s ω) ^ 2 ∂nnvolume -
        ∫ s in Iic (σ ω).untopA, (K s ω) ^ 2 ∂nnvolume) ∂P =
        ∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, (K s ω) ^ 2 ∂nnvolume ∂P :=
      setIntegral_congr_fun (hσ.measurableSpace_le A hA) fun ω _ ↦
        intIicSub (hστ_untop ω) (hK2_int (τ ω).untopA ω)
    rw [← hsub_int, integral_sub hKτ_int hKσ_int]; linarith
  have hXτ_A : Integrable (fun ω ↦ X (τ ω).untopA ω) (P.restrict A) :=
    (hXτ_L2.integrable one_le_two).integrableOn
  have hXσ_A : Integrable (fun ω ↦ X (σ ω).untopA ω) (P.restrict A) :=
    (hXσ_L2.integrable one_le_two).integrableOn
  have hcross : ∫ ω in A, X (σ ω).untopA ω * (X (τ ω).untopA ω - X (σ ω).untopA ω) ∂P = 0 := by
    let s (n : ℕ) (ω : Ω) := dyadicFloorApprox n n (fun ω' ↦ X (σ ω').untopA ω') ω
    have hXσ_m : Measurable[hσ.measurableSpace] (fun ω ↦ X (σ ω).untopA ω) :=
      measurable_stoppedValue hX_pred.isStronglyProgressive hσ
    have h_zero (n : ℕ) :
        ∫ ω in A, s n ω * (X (τ ω).untopA ω - X (σ ω).untopA ω) ∂P = 0 := by
      simp_rw [s, dyadicFloorApprox, Finset.sum_mul]
      rw [integral_finsetSum _ fun k _ ↦ ?_]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        let Bk : Set Ω := {ω | Int.floor (2 ^ n * X (σ ω).untopA ω) = k}
        have hBk : MeasurableSet[hσ.measurableSpace] Bk :=
          Int.measurable_floor.comp (measurable_const.mul hXσ_m) (measurableSet_singleton k)
        have hopt :=
          (PaperLib.MeasureTheory.Martingale.setIntegral_stoppedValue_min_eq_of_le_continuous_ae
            hX_mart hX_cont hσ hτ hστ M hZ_int hZ_bd (hA.inter hBk)).2.2
        simp only [stoppedValue, hcut_eq hτM, hcut_eq hσM] at hopt
        rw [show (fun ω ↦ ((k : ℝ) / 2 ^ n) * (if Int.floor (2 ^ n * X (σ ω).untopA ω) = k
            then 1 else 0) * (X (τ ω).untopA ω - X (σ ω).untopA ω)) =
            Bk.indicator (fun ω ↦ ((k : ℝ) / 2 ^ n) * (X (τ ω).untopA ω - X (σ ω).untopA ω))
            from funext fun ω ↦ by
              by_cases hk : Int.floor (2 ^ n * X (σ ω).untopA ω) = k
              · simp [Bk, hk]
              · simp [Bk, hk],
          setIntegral_indicator (hσ.measurableSpace_le _ hBk), integral_const_mul,
          integral_sub (IntegrableOn.mono_set hXτ_A Set.inter_subset_left)
            (IntegrableOn.mono_set hXσ_A Set.inter_subset_left), hopt, sub_self, mul_zero]
      · refine ((hXτ_A.sub hXσ_A).abs.const_mul |(k : ℝ) / 2 ^ n|).mono' ?_
            (.of_forall fun ω ↦ ?_)
        · have hf : Measurable (fun ω ↦ 2 ^ n * X (σ ω).untopA ω) :=
            measurable_const.mul (hXρ_m hσ)
          exact ((measurable_const.mul (Measurable.ite (Int.measurable_floor.comp hf
            (measurableSet_singleton k)) measurable_const measurable_const)).mul
              ((hXρ_m hτ).sub (hXρ_m hσ))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul]
          by_cases hk : Int.floor (2 ^ n * X (σ ω).untopA ω) = k
          · simp [hk]
          · simp [hk, mul_nonneg]
    have hsn_lim (ω : Ω) : Tendsto (fun n ↦ s n ω) atTop (𝓝 (X (σ ω).untopA ω)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge |X (σ ω).untopA ω|
      have hev : ∀ᶠ n : ℕ in atTop, |s n ω - X (σ ω).untopA ω| ≤ 1 / (2 : ℝ) ^ n := by
        filter_upwards [eventually_ge_atTop N] with n hn
        exact dyadicFloorApprox_sub_le (hN.trans (by exact_mod_cast hn))
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        hev (by simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num :
          (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)))
    have hF_meas (n : ℕ) :
        AEStronglyMeasurable (fun ω ↦ s n ω * (X (τ ω).untopA ω - X (σ ω).untopA ω))
          (P.restrict A) :=
      ((measurable_dyadicFloorApprox (hXρ_m hσ) n n).mul
        ((hXρ_m hτ).sub (hXρ_m hσ))).aestronglyMeasurable
    have hbd_int : Integrable (fun ω ↦ (Z ω + 1) * (2 * Z ω)) (P.restrict A) :=
      ((hZ2_int.const_mul 2).add (hZ_int.const_mul 2) |>.congr
        (.of_forall fun ω ↦ by dsimp; ring) |>.integrableOn)
    have hlim := tendsto_integral_of_dominated_convergence
      (fun ω ↦ (Z ω + 1) * (2 * Z ω)) hF_meas hbd_int
      (fun n ↦ (ae_restrict_of_ae (s := A) hZ_bd).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hσz : |X (σ ω).untopA ω| ≤ Z ω := hω _ ((WithTop.untopA_le_iff (lt_of_le_of_lt (hσM ω)
          (WithTop.coe_lt_top M)).ne).mpr (hσM ω))
        have hτz : |X (τ ω).untopA ω| ≤ Z ω := hω _ ((WithTop.untopA_le_iff (lt_of_le_of_lt (hτM ω)
          (WithTop.coe_lt_top M)).ne).mpr (hτM ω))
        exact mul_le_mul ((abs_dyadicFloorApprox_le n n _ ω).trans (add_le_add hσz le_rfl))
          ((abs_sub _ _).trans ((add_le_add hτz hσz).trans_eq (by ring))) (abs_nonneg _)
          (add_nonneg ((abs_nonneg _).trans hσz) zero_le_one))
      (.of_forall fun ω ↦ (hsn_lim ω).mul_const _)
    simp_rw [h_zero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hsq_exp : (fun ω ↦ (X (τ ω).untopA ω - X (σ ω).untopA ω) ^ 2) =
      fun ω ↦ (X (τ ω).untopA ω ^ 2 - X (σ ω).untopA ω ^ 2) -
        2 * (X (σ ω).untopA ω * (X (τ ω).untopA ω - X (σ ω).untopA ω)) :=
    funext fun ω ↦ by ring
  have hsub_int : Integrable (fun ω ↦ X (τ ω).untopA ω ^ 2 - X (σ ω).untopA ω ^ 2)
      (P.restrict A) := (hXτ_L2.integrable_sq.sub hXσ_L2.integrable_sq).integrableOn (s := A)
  have h12 : Integrable (fun ω ↦ 2 * (X (σ ω).untopA ω * (X (τ ω).untopA ω - X (σ ω).untopA ω)))
      (P.restrict A) :=
    ((hXσ_L2.integrable_mul (hXτ_L2.sub hXσ_L2)).const_mul 2).integrableOn (s := A)
  change ∫ ω in A, (X (τ ω).untopA ω - X (σ ω).untopA ω) ^ 2 ∂P = _
  rw [hsq_exp, integral_sub hsub_int h12, integral_const_mul, hcross, mul_zero, sub_zero, hK_eq]

private lemma setIntegral_mul_sub_itoIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W K₁ K₂ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hK₁ : BrownianIntegrable ℱ P K₁) (hK₂ : BrownianIntegrable ℱ P K₂)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hK₁_bd : ∀ s ω, |K₁ s ω| ≤ B₁) (hK₂_bd : ∀ s ω, |K₂ s ω| ≤ B₂)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : ∀ ω, σ ω ≤ τ ω) {M : ℝ≥0} (hτM : ∀ ω, τ ω ≤ (M : WithTop ℝ≥0))
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, (hW.itoIntegral K₁ (τ ω).untopA ω - hW.itoIntegral K₁ (σ ω).untopA ω) *
        (hW.itoIntegral K₂ (τ ω).untopA ω - hW.itoIntegral K₂ (σ ω).untopA ω) ∂P =
      ∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA,
        K₁ s ω * K₂ s ω ∂nnvolume ∂P := by
  have hσM : ∀ ω, σ ω ≤ (M : WithTop ℝ≥0) := fun ω ↦ (hστ ω).trans (hτM ω)
  have h_mem {K : ℝ≥0 → Ω → ℝ} (hK : BrownianIntegrable ℱ P K)
      {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) (hρM : ∀ ω, ρ ω ≤ (M : WithTop ℝ≥0)) :
      MemLp (fun ω ↦ hW.itoIntegral K (ρ ω).untopA ω) 2 P :=
    (hW.memLp_sSup_abs_itoIntegral hc hK M).mono
      ((measurable_stoppedValue (hW.isStronglyPredictable_itoIntegral hc hK).isStronglyProgressive
        hρ).mono hρ.measurableSpace_le le_rfl).aestronglyMeasurable
      ((hW.ae_continuous_itoIntegral hc hK).mono fun ω hcp ↦ by
        simpa only [Real.norm_eq_abs] using (le_csSup (isCompact_Icc.image hcp.abs).bddAbove
          ⟨(ρ ω).untopA, ⟨zero_le, (WithTop.untopA_le_iff (lt_of_le_of_lt (hρM ω)
            (WithTop.coe_lt_top M)).ne).mpr (hρM ω)⟩, rfl⟩).trans (le_abs_self _))
  have h1 := setIntegral_sq_sub_itoIntegral_eq hW hc hK₁ hB₁ hK₁_bd hσ hτ hστ hτM hA
  have h2 := setIntegral_sq_sub_itoIntegral_eq hW hc hK₂ hB₂ hK₂_bd hσ hτ hστ hτM hA
  have h3 := setIntegral_sq_sub_itoIntegral_eq hW hc (hK₁.sub hK₂) (add_nonneg hB₁ hB₂)
    (fun s ω ↦ (abs_sub _ _).trans (add_le_add (hK₁_bd s ω) (hK₂_bd s ω))) hσ hτ hστ hτM hA
  have h_ind : (fun ω ↦ (hW.itoIntegral (K₁ - K₂) (τ ω).untopA ω -
      hW.itoIntegral (K₁ - K₂) (σ ω).untopA ω) ^ 2) =ᵐ[P.restrict A]
      fun ω ↦ ((hW.itoIntegral K₁ (τ ω).untopA ω - hW.itoIntegral K₁ (σ ω).untopA ω) -
        (hW.itoIntegral K₂ (τ ω).untopA ω - hW.itoIntegral K₂ (σ ω).untopA ω)) ^ 2 :=
    (ae_restrict_of_ae (s := A) (hW.itoIntegral_sub_indist hc hK₁ hK₂)).mono fun ω hω ↦ by
      simp only [hω _, Pi.sub_apply]; congr 1; ring
  rw [integral_congr_ae h_ind] at h3
  have hd₁ : MemLp (fun ω ↦ hW.itoIntegral K₁ (τ ω).untopA ω - hW.itoIntegral K₁ (σ ω).untopA ω)
      2 (P.restrict A) := ((h_mem hK₁ hτ hτM).sub (h_mem hK₁ hσ hσM)).restrict A
  have hd₂ : MemLp (fun ω ↦ hW.itoIntegral K₂ (τ ω).untopA ω - hW.itoIntegral K₂ (σ ω).untopA ω)
      2 (P.restrict A) := ((h_mem hK₂ hτ hτM).sub (h_mem hK₂ hσ hσM)).restrict A
  have hl_exp : ∫ ω in A, ((hW.itoIntegral K₁ (τ ω).untopA ω - hW.itoIntegral K₁ (σ ω).untopA ω) -
        (hW.itoIntegral K₂ (τ ω).untopA ω - hW.itoIntegral K₂ (σ ω).untopA ω)) ^ 2 ∂P =
      (∫ ω in A, (hW.itoIntegral K₁ (τ ω).untopA ω - hW.itoIntegral K₁ (σ ω).untopA ω) ^ 2 ∂P) -
      2 * (∫ ω in A, (hW.itoIntegral K₁ (τ ω).untopA ω - hW.itoIntegral K₁ (σ ω).untopA ω) *
        (hW.itoIntegral K₂ (τ ω).untopA ω - hW.itoIntegral K₂ (σ ω).untopA ω) ∂P) +
      ∫ ω in A, (hW.itoIntegral K₂ (τ ω).untopA ω - hW.itoIntegral K₂ (σ ω).untopA ω) ^ 2 ∂P := by
    let d₁ ω := hW.itoIntegral K₁ (τ ω).untopA ω - hW.itoIntegral K₁ (σ ω).untopA ω
    let d₂ ω := hW.itoIntegral K₂ (τ ω).untopA ω - hW.itoIntegral K₂ (σ ω).untopA ω
    have hd1_sq : Integrable (fun ω ↦ d₁ ω ^ 2) (P.restrict A) := hd₁.integrable_sq
    have hd2_sq : Integrable (fun ω ↦ d₂ ω ^ 2) (P.restrict A) := hd₂.integrable_sq
    have hd212 : Integrable (fun ω ↦ 2 * (d₁ ω * d₂ ω)) (P.restrict A) :=
      (hd₁.integrable_mul hd₂).const_mul 2
    have hdsub : Integrable (fun ω ↦ d₁ ω ^ 2 - 2 * (d₁ ω * d₂ ω)) (P.restrict A) :=
      hd1_sq.sub hd212
    change ∫ ω in A, (d₁ ω - d₂ ω) ^ 2 ∂P = (∫ ω in A, d₁ ω ^ 2 ∂P) -
      2 * (∫ ω in A, d₁ ω * d₂ ω ∂P) + ∫ ω in A, d₂ ω ^ 2 ∂P
    rw [show (fun ω ↦ (d₁ ω - d₂ ω) ^ 2) = fun ω ↦ (d₁ ω ^ 2 - 2 * (d₁ ω * d₂ ω)) + d₂ ω ^ 2
        from funext fun _ ↦ by ring,
      integral_add hdsub hd2_sq, integral_sub hd1_sq hd212, integral_const_mul]
  have hr_exp : ∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA,
        ((K₁ - K₂) s ω) ^ 2 ∂nnvolume ∂P =
      (∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, (K₁ s ω) ^ 2 ∂nnvolume ∂P) -
      2 * (∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume ∂P) +
      ∫ ω in A, ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, (K₂ s ω) ^ 2 ∂nnvolume ∂P := by
    have h_inner (ω : Ω) : ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA,
        ((K₁ - K₂) s ω) ^ 2 ∂nnvolume =
        (∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, (K₁ s ω) ^ 2 ∂nnvolume -
          2 * ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume) +
        ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, (K₂ s ω) ^ 2 ∂nnvolume := by
      let J := Set.Ioc (σ ω).untopA (τ ω).untopA
      have hne : nnvolume J ≠ ⊤ := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
      have hm {K} (hK : BrownianIntegrable ℱ P K) : Measurable (fun s ↦ K s ω) :=
        (hK.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)
      have hi {K} (hK : BrownianIntegrable ℱ P K) B (hBd : ∀ s ω, |K s ω| ≤ B) :
          IntegrableOn (fun s ↦ K s ω ^ 2) J nnvolume :=
        (integrableOn_const hne (C := B ^ 2)).mono' ((hm hK).pow_const 2).aestronglyMeasurable
          (.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hBd s ω) 2)
      have h12 : IntegrableOn (fun s ↦ K₁ s ω * K₂ s ω) J nnvolume :=
        (integrableOn_const hne (C := B₁ * B₂)).mono' ((hm hK₁).mul (hm hK₂)).aestronglyMeasurable
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hK₁_bd s ω) (hK₂_bd s ω) (abs_nonneg _) hB₁)
      have h2s : IntegrableOn (fun s ↦ 2 * (K₁ s ω * K₂ s ω)) J nnvolume := h12.const_mul 2
      have hsub_s : IntegrableOn (fun s ↦ K₁ s ω ^ 2 - 2 * (K₁ s ω * K₂ s ω)) J nnvolume :=
        (hi hK₁ B₁ hK₁_bd).sub h2s
      rw [show (fun s ↦ ((K₁ - K₂) s ω) ^ 2) = fun s ↦ (K₁ s ω ^ 2 -
          2 * (K₁ s ω * K₂ s ω)) + K₂ s ω ^ 2 from funext fun _ ↦ by dsimp; ring,
        integral_add hsub_s (hi hK₂ B₂ hK₂_bd), integral_sub (hi hK₁ B₁ hK₁_bd) h2s,
        integral_const_mul]
    simp_rw [h_inner]
    have hsq_int {K B} (hK : BrownianIntegrable ℱ P K) (hB : 0 ≤ B) (hBd : ∀ s ω, |K s ω| ≤ B) :=
      (integrable_setIntegral_mul_Ioc hK hK hB hBd hBd hσ hτ hστ hτM A).congr
        (.of_forall fun _ ↦ setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (sq _).symm)
    have hK1_int := hsq_int hK₁ hB₁ hK₁_bd
    have hK12_int := integrable_setIntegral_mul_Ioc hK₁ hK₂ hB₁ hK₁_bd hK₂_bd hσ hτ hστ hτM A
    have h2_int : Integrable (fun ω ↦
        2 * ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume) (P.restrict A) :=
      hK12_int.const_mul 2
    have hsub_int2 : Integrable (fun ω ↦
        (∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω ^ 2 ∂nnvolume) -
        2 * ∫ s in Set.Ioc (σ ω).untopA (τ ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume) (P.restrict A) :=
      hK1_int.sub h2_int
    rw [integral_add hsub_int2 (hsq_int hK₂ hB₂ hK₂_bd), integral_sub hK1_int h2_int,
      integral_const_mul]
  linarith

namespace IsCompactPiecewiseSDE
variable {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}

private lemma timeChangeClock_eq_zero_iff {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (v : ℝ≥0) {ω : Ω}
    (hc : Continuous (fun u ↦ B u ω)) :
    timeChangeClock B μ σ S_b S_0 v ω = 0 ↔ v = 0 :=
  ⟨fun hv ↦ (h.strictMono_timeChangeClock S_b S_0 hc).injective
    (hv.trans (timeChangeClock_zero B μ σ S_b S_0 ω).symm),
   fun hv ↦ hv ▸ timeChangeClock_zero B μ σ S_b S_0 ω⟩

private lemma lt_timeChangeClock_iff {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (t v : ℝ≥0) {ω : Ω}
    (hc : Continuous (fun u ↦ B u ω)) :
    t < timeChangeClock B μ σ S_b S_0 v ω ↔
      timeChangeInv B μ σ S_b S_0 t ω < (v : WithTop ℝ≥0) := by
  have h1 : timeChangeInv B μ σ S_b S_0 t ω < (v : WithTop ℝ≥0) ↔
      (timeChangeInv B μ σ S_b S_0 t ω).untopA < v := by
    rw [← not_le, ← not_le, not_iff_not,
      ← WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 t ω)]
  calc t < timeChangeClock B μ σ S_b S_0 v ω
      ↔ timeChangeClock B μ σ S_b S_0 (timeChangeInv B μ σ S_b S_0 t ω).untopA ω <
          timeChangeClock B μ σ S_b S_0 v ω := by
        rw [h.timeChangeClock_untopA_timeChangeInv S_b S_0 t hc]
    _ ↔ (timeChangeInv B μ σ S_b S_0 t ω).untopA < v :=
        (h.strictMono_timeChangeClock S_b S_0 hc).lt_iff_lt
    _ ↔ timeChangeInv B μ σ S_b S_0 t ω < (v : WithTop ℝ≥0) := h1.symm

private lemma coe_le_timeChangeInv_iff {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (t v : ℝ≥0) {ω : Ω}
    (hc : Continuous (fun u ↦ B u ω)) :
    (v : WithTop ℝ≥0) ≤ timeChangeInv B μ σ S_b S_0 t ω ↔
      timeChangeClock B μ σ S_b S_0 v ω ≤ t := by
  rw [← not_lt, ← not_lt]; exact (h.lt_timeChangeClock_iff S_b S_0 t v hc).not.symm

private lemma measurable_timeChangeClock_pair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (had : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) ℱ.predictable
      (reflectedSDEFiltration h ℱ had hcont S_b S_0).predictable
      fun p ↦ (timeChangeClock B μ σ S_b S_0 p.1 p.2, p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let hst := h.isStoppingTime_timeChangeInv had hcont S_b S_0
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet ?_ ?_
  · intro A hA; rw [reflectedSDEFiltration_apply] at hA; rw [MeasurableSpace.map_def]
    have hA0 : MeasurableSet[ℱ 0] A := by
      have hm := ((hst 0).measurableSet A).mp hA |>.2 0
      simpa only [h.timeChangeInv_zero S_b S_0 (hcont _),
        WithTop.coe_zero, le_rfl, Set.ofPred_true, Set.inter_univ] using hm
    have hpre : (fun p : ℝ≥0 × Ω ↦ (timeChangeClock B μ σ S_b S_0 p.1 p.2, p.2)) ⁻¹'
        ({(0 : ℝ≥0)} ×ˢ A) = {(0 : ℝ≥0)} ×ˢ A := by
      ext ⟨v, ω⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        h.timeChangeClock_eq_zero_iff S_b S_0 v (hcont ω)]
    have h0 : ({(0 : ℝ≥0)} ×ˢ A) = {(⊥ : ℝ≥0)} ×ˢ A := rfl
    rw [← h0, hpre, h0]; exact measurableSet_predictable_singleton_bot_prod hA0
  · intro t A hA; rw [reflectedSDEFiltration_apply] at hA; rw [MeasurableSpace.map_def]
    have hpre : (fun p : ℝ≥0 × Ω ↦ (timeChangeClock B μ σ S_b S_0 p.1 p.2, p.2)) ⁻¹'
        (Set.Ioi t ×ˢ A) =
        {p : ℝ≥0 × Ω | timeChangeInv B μ σ S_b S_0 t p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} := by
      ext ⟨v, ω⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq,
        h.lt_timeChangeClock_iff S_b S_0 t v (hcont ω)]
    rw [hpre]; exact (hst t).measurableSet_predictable_lt_inter hA

private lemma isStronglyPredictable_inv_timeChangedVol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (had : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) :
    IsStronglyPredictable ℱ
      (fun r ω ↦ (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 r ω))⁻¹) :=
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  (h.measurable_timeChangedVol.inv.comp ((stronglyAdapted_skorokhodUpperReflect had hcont S_b S_0
    ).isStronglyPredictable_of_continuous (fun ω ↦ continuous_skorokhodUpperReflect S_b S_0
      (hcont ω))).measurable).stronglyMeasurable

private lemma integrable_inv_sq_timeChangedVol_timeMeasure {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (w : ℝ≥0) {ω : Ω}
    (hc : Continuous (fun v ↦ B v ω)) :
    Integrable (fun v ↦ ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω)) ^ 2)⁻¹)
      (timeMeasure w) := by
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  have hc1 : 0 < c1 := mul_pos (Real.exp_pos _) h.hc_σ
  refine (integrable_const ((c1 ^ 2)⁻¹)).mono' (((h.measurable_timeChangedVol.comp
    (continuous_skorokhodUpperReflect S_b S_0 hc).measurable).pow_const 2
      ).inv.aestronglyMeasurable) (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact inv_anti₀ (sq_pos_of_pos hc1) (pow_le_pow_left₀ hc1.le (h.timeChangedVol_ge _) 2)

private lemma setIntegral_Ioc_inv_sq_timeChangedVol_eq_clock {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (_h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (w : ℝ≥0) (ω : Ω) :
    ∫ v in Set.Ioc 0 w,
        ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω)) ^ 2)⁻¹ ∂nnvolume =
      (timeChangeClock B μ σ S_b S_0 w ω : ℝ) := by
  rw [show nnvolume.restrict (Set.Ioc 0 w) = timeMeasure w from
      by rw [timeMeasure_def, nnvolume_def], integral_timeMeasure_eq_intervalIntegral w]
  simpa only [timeChangeClock_apply, Real.toNNReal_coe] using (Real.coe_toNNReal _
    (intervalIntegral.integral_nonneg w.coe_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))).symm

private lemma setIntegral_Ioc_inv_sq_sub_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) {u v : ℝ≥0} (huv : u ≤ v)
    {ω : Ω} (hc : Continuous (fun r ↦ B r ω)) :
    ∫ r in Set.Ioc (timeChangeInv B μ σ S_b S_0 u ω).untopA
        (timeChangeInv B μ σ S_b S_0 v ω).untopA,
        ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 r ω)) ^ 2)⁻¹ ∂nnvolume =
      (v : ℝ) - u := by
  have hint : IntegrableOn
      (fun r ↦ ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 r ω)) ^ 2)⁻¹)
      (Set.Ioc 0 (timeChangeInv B μ σ S_b S_0 v ω).untopA) nnvolume := by
    rw [IntegrableOn, (show nnvolume.restrict (Set.Ioc 0 _) = timeMeasure _ from
      by rw [timeMeasure_def, nnvolume_def])]
    exact h.integrable_inv_sq_timeChangedVol_timeMeasure S_b S_0 _ hc
  rw [← intIicSub ((h.strictMono_untopA_timeChangeInv S_b S_0 hc).monotone huv) hint,
    intIicEq, intIicEq, h.setIntegral_Ioc_inv_sq_timeChangedVol_eq_clock,
    h.setIntegral_Ioc_inv_sq_timeChangedVol_eq_clock,
    h.timeChangeClock_untopA_timeChangeInv S_b S_0 _ hc,
    h.timeChangeClock_untopA_timeChangeInv S_b S_0 _ hc]

private lemma map_withDensity_timeChangeClock_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (T : ℝ≥0) {ω : Ω}
    (hc : Continuous (fun v ↦ B v ω)) :
    ((nnvolume.restrict (Set.Ioc 0 (timeChangeInv B μ σ S_b S_0 T ω).untopA)
      ).withDensity (fun v ↦ ENNReal.ofReal (((timeChangedVol μ σ
        (skorokhodUpperReflect B S_b S_0 v ω)) ^ 2)⁻¹))).map
        (fun v ↦ timeChangeClock B μ σ S_b S_0 v ω) = timeMeasure T := by
  let α := timeChangeInv B μ σ S_b S_0; let C := timeChangeClock B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let f (v : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (((σt (Y v ω)) ^ 2)⁻¹)
  have hC_meas : Measurable (fun v ↦ C v ω) := (h.continuous_timeChangeClock S_b S_0 hc).measurable
  have h_eval (u : ℝ≥0) : ∫⁻ v in Set.Ioc 0 u, f v ∂nnvolume = (C u ω : ℝ≥0∞) := by
    have htm : nnvolume.restrict (Set.Ioc 0 u) = timeMeasure u := by
      rw [timeMeasure_def, nnvolume_def]
    rw [htm, ← ofReal_integral_eq_lintegral_ofReal
        (h.integrable_inv_sq_timeChangedVol_timeMeasure S_b S_0 u hc)
        (.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _)), ← ENNReal.ofReal_coe_nnreal]
    congr 1; rw [← h.setIntegral_Ioc_inv_sq_timeChangedVol_eq_clock S_b S_0 u ω, htm]
  let ν := (nnvolume.restrict (Set.Ioc 0 (α T ω).untopA)).withDensity f
  have hν_univ : ν univ = (T : ℝ≥0∞) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h_eval]
    dsimp only [C, α]; rw [h.timeChangeClock_untopA_timeChangeInv S_b S_0 T hc]
  have : IsFiniteMeasure ν := ⟨hν_univ ▸ ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (ν.map fun v ↦ C v ω) := Measure.isFiniteMeasure_map ν _
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hpre : (fun v ↦ C v ω) ⁻¹' Iic t = Iic (α t ω).untopA := by
    ext v; rw [Set.mem_preimage, Set.mem_Iic, Set.mem_Iic]
    have heq := h.timeChangeClock_untopA_timeChangeInv S_b S_0 t hc
    exact ⟨fun hv ↦ (h.strictMono_timeChangeClock S_b S_0 hc).le_iff_le.mp (hv.trans heq.symm.le),
      fun hv ↦ ((h.strictMono_timeChangeClock S_b S_0 hc).monotone hv).trans_eq heq⟩
  have h_i1 : Set.Iic (α t ω).untopA ∩ Set.Ioc 0 (α T ω).untopA =
      Set.Ioc 0 (min (α t ω).untopA (α T ω).untopA) := by ext; simp [and_left_comm]
  have h_i2 : Set.Iic t ∩ Set.Ioc (0 : ℝ≥0) T = Set.Ioc 0 (min t T) := by
    ext; simp [and_left_comm]
  rw [Measure.map_apply hC_meas measurableSet_Iic, hpre, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, h_i1, h_eval,
    ← Monotone.map_min (h.strictMono_untopA_timeChangeInv S_b S_0 hc).monotone]
  dsimp only [C, α]
  rw [h.timeChangeClock_untopA_timeChangeInv S_b S_0 _ hc, timeMeasure_def,
    Measure.restrict_apply measurableSet_Iic, h_i2, ← nnvolume_def, nnvolume_Ioc, min_comm,
    tsub_zero]

private lemma setLIntegral_timeChanged_comp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (had : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) (T : ℝ≥0) (ω : Ω)
    {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable (reflectedSDEFiltration h ℱ had hcont S_b S_0) H) :
    ∫⁻ v in Set.Ioc 0 (timeChangeInv B μ σ S_b S_0 T ω).untopA,
        ‖H (timeChangeClock B μ σ S_b S_0 v ω) ω *
          (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω))⁻¹‖ₑ ^ (2 : ℝ) ∂nnvolume =
      ∫⁻ t in Set.Ioc 0 T, ‖H t ω‖ₑ ^ (2 : ℝ) ∂nnvolume := by
  have hcω := hcont ω
  let 𝒢 := reflectedSDEFiltration h ℱ had hcont S_b S_0
  let C := timeChangeClock B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let f (v : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (((σt (Y v ω)) ^ 2)⁻¹)
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp
    (((h.measurable_timeChangedVol.comp
      (continuous_skorokhodUpperReflect S_b S_0 hcω).measurable).pow_const 2).inv)
  have hH_meas : Measurable (fun t ↦ H t ω) :=
    (hH.mono 𝒢.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
  have h_enorm : (fun v ↦ ‖H (C v ω) ω * (σt (Y v ω))⁻¹‖ₑ ^ (2 : ℝ)) =
      f * fun v ↦ ‖((fun t ↦ H t ω) ∘ fun u ↦ C u ω) v‖ₑ ^ (2 : ℝ) := funext fun v ↦ by
    change _ = f v * ‖H (C v ω) ω‖ₑ ^ (2 : ℝ)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
      eNorm_mul, mul_pow, mul_comm]
    congr 1; rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, inv_pow]
  change ∫⁻ v in Set.Ioc 0 (timeChangeInv B μ σ S_b S_0 T ω).untopA,
      ‖H (C v ω) ω * (σt (Y v ω))⁻¹‖ₑ ^ (2 : ℝ) ∂nnvolume = _
  rw [h_enorm, ← lintegral_withDensity_eq_lintegral_mul _ hf_meas
      ((hH_meas.comp (h.continuous_timeChangeClock S_b S_0 hcω).measurable).eNorm.pow_const _)]
  dsimp only [Function.comp_apply]
  rw [← lintegral_map (hH_meas.eNorm.pow_const _)
      (h.continuous_timeChangeClock S_b S_0 hcω).measurable,
    h.map_withDensity_timeChangeClock_eq S_b S_0 T hcω, timeMeasure_def, ← nnvolume_def]

/-- A `reflectedSDEFiltration`-Brownian-integrable integrand pulled back by `(C v ω, ω)` and
multiplied by `(timeChangedVol (Y v ω))⁻¹` is `BrownianIntegrable` for `ℱ`. -/
theorem brownianIntegrable_timeChanged_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable (reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0) P H) :
    BrownianIntegrable ℱ P
      (fun v ω ↦ H (timeChangeClock B μ σ S_b S_0 v ω) ω *
        (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω))⁻¹) := by
  let 𝒢 := reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0
  let C := timeChangeClock B μ σ S_b S_0; let α := timeChangeInv B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let G v ω := H (C v ω) ω * (σt (Y v ω))⁻¹
  have hG_pred : IsStronglyPredictable ℱ G := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hH.isStronglyPredictable.comp_measurable
      (h.measurable_timeChangeClock_pair hB.adapted hcont S_b S_0)).mul
      (h.isStronglyPredictable_inv_timeChangedVol hB.adapted hcont S_b S_0)
  refine ⟨hG_pred, fun M ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  have hc1 : 0 < c1 := mul_pos (Real.exp_pos _) h.hc_σ
  let T : ℝ≥0 := ((c1 ^ 2)⁻¹).toNNReal * M + 1
  have hMT (ω : Ω) : M ≤ (α T ω).untopA := by
    have hcω := hcont ω
    rw [WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 T ω), ← not_lt]
    intro hlt
    have h_not : C M ω < T := by
      have hsub := h.timeChangeClock_sub_le S_b S_0 hcω (zero_le : 0 ≤ M)
      rw [timeChangeClock_zero, NNReal.coe_zero, sub_zero, sub_zero] at hsub
      rw [← NNReal.coe_lt_coe]; dsimp only [T]
      rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg c1)),
        NNReal.coe_one]
      linarith
    exact not_lt_of_ge ((h.timeChangeInv_le_coe_iff S_b S_0 T M hcω).mp hlt.le) h_not
  have h_eq : eLpNorm (Function.uncurry G) 2 ((timeMeasure M).prod P) ≤
      eLpNorm (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hH.isStronglyPredictable.mono 𝒢.predictable_le_prod).aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [lintegral_prod_symm _
        ((hG_pred.mono ℱ.predictable_le_prod).measurable.eNorm.pow_const _).aemeasurable,
      lintegral_prod_symm _ ((hH.isStronglyPredictable.mono
        𝒢.predictable_le_prod).measurable.eNorm.pow_const _).aemeasurable]
    refine lintegral_mono fun ω ↦ ?_
    rw [timeMeasure_def, timeMeasure_def, ← nnvolume_def]
    exact (lintegral_mono' (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (hMT ω)) le_rfl)
      le_rfl).trans_eq (h.setLIntegral_timeChanged_comp_eq hB.adapted hcont S_b S_0 T ω
        hH.isStronglyPredictable)
  exact h_eq.trans_lt (hH.memLp_timeMeasure T)

private lemma eLpNorm_timeChanged_comp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (had : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable (reflectedSDEFiltration h ℱ had hcont S_b S_0) H) :
    eLpNorm (fun p : ℝ≥0 × Ω ↦
        if (p.1 : WithTop ℝ≥0) ≤ timeChangeInv B μ σ S_b S_0 T p.2
          then H (timeChangeClock B μ σ S_b S_0 p.1 p.2) p.2 *
            (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 p.1 p.2))⁻¹
        else 0)
      2 ((timeMeasure ((Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ).toNNReal ^ 2 * T)).prod
        P) = eLpNorm (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  let 𝒢 := reflectedSDEFiltration h ℱ had hcont S_b S_0
  let C := timeChangeClock B μ σ S_b S_0; let α := timeChangeInv B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let C1 := Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ; let M : ℝ≥0 := C1.toNNReal ^ 2 * T
  let G_T (v : ℝ≥0) ω := if (v : WithTop ℝ≥0) ≤ α T ω then H (C v ω) ω * (σt (Y v ω))⁻¹ else 0
  have hG0_pred : IsStronglyPredictable ℱ (fun v ω ↦ H (C v ω) ω * (σt (Y v ω))⁻¹) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hH.comp_measurable (h.measurable_timeChangeClock_pair had hcont S_b S_0)).mul
      (h.isStronglyPredictable_inv_timeChangedVol had hcont S_b S_0)
  have hG_pred : IsStronglyPredictable ℱ G_T :=
    hG0_pred.ite_le (h.isStoppingTime_timeChangeInv had hcont S_b S_0 T)
  change eLpNorm (Function.uncurry G_T) 2 ((timeMeasure M).prod P) = _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hH.mono 𝒢.predictable_le_prod).aestronglyMeasurable, ENNReal.toReal_ofNat]
  congr 1
  rw [lintegral_prod_symm _
      ((hG_pred.mono ℱ.predictable_le_prod).measurable.eNorm.pow_const _).aemeasurable,
    lintegral_prod_symm _
      ((hH.mono 𝒢.predictable_le_prod).measurable.eNorm.pow_const _).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have hαM : (α T ω).untopA ≤ M :=
    (WithTop.untopA_le_iff (timeChangeInv_ne_top B μ σ S_b S_0 T ω)).mpr
      (h.timeChangeInv_le S_b S_0 T (hcont ω))
  rw [timeMeasure_def, timeMeasure_def, ← nnvolume_def]; simp only [Function.uncurry_apply_pair]
  rw [← h.setLIntegral_timeChanged_comp_eq had hcont S_b S_0 T ω hH,
    ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun v ↦ ?_
  by_cases hvM : v ∈ Set.Ioc 0 M
  · by_cases hvα : (v : WithTop ℝ≥0) ≤ α T ω
    · have hvu : v ≤ (α T ω).untopA :=
        (WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 T ω)).mpr hvα
      rw [indicator_of_mem hvM, indicator_of_mem (s := Set.Ioc 0 (α T ω).untopA) ⟨hvM.1, hvu⟩]
      dsimp only [G_T]; rw [ite_eq_left hvα]
    · rw [indicator_of_mem hvM, indicator_of_notMem (s := Set.Ioc 0 (α T ω).untopA) fun hvu ↦
        hvα ((WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 T ω)).mp hvu.2)]
      dsimp only [G_T]; rw [ite_eq_right hvα, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
  · rw [indicator_of_notMem hvM,
      indicator_of_notMem (s := Set.Ioc 0 (α T ω).untopA) fun hvu ↦ hvM ⟨hvu.1, hvu.2.trans hαM⟩]

private lemma isStronglyPredictable_Ioc_inv_vol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (had : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) (u v : ℝ≥0) {a : Ω → ℝ}
    (ha : StronglyMeasurable[(reflectedSDEFiltration h ℱ had hcont S_b S_0) u] a) :
    IsStronglyPredictable ℱ
      (fun r ω ↦ if timeChangeInv B μ σ S_b S_0 u ω < (r : WithTop ℝ≥0) ∧
          (r : WithTop ℝ≥0) ≤ timeChangeInv B μ σ S_b S_0 v ω
        then a ω * (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 r ω))⁻¹
      else 0) := by
  classical
  let α := timeChangeInv B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let hst := h.isStoppingTime_timeChangeInv had hcont S_b S_0
  have ha_st : StronglyMeasurable[(hst u).measurableSpace] a :=
    reflectedSDEFiltration_apply h ℱ had hcont S_b S_0 u ▸ ha
  have hind_m : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      if α u p.2 < (p.1 : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ α v p.2 then a p.2 else 0) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    intro S hS
    have h1 := (hst u).measurableSet_predictable_Ioc (hst v)
    have h2 := (hst u).measurableSet_predictable_Ioc_inter (hst v) (ha_st.measurable hS)
    have hpre : ((fun p : ℝ≥0 × Ω ↦
        if α u p.2 < (p.1 : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ α v p.2 then a p.2 else 0)
        ⁻¹' S) = if (0 : ℝ) ∈ S then
          {p | α u p.2 < (p.1 : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ α v p.2}ᶜ ∪
          {p | α u p.2 < (p.1 : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ α v p.2 ∧ p.2 ∈ a ⁻¹' S}
        else {p | α u p.2 < (p.1 : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ α v p.2 ∧
          p.2 ∈ a ⁻¹' S} := by
      ext ⟨r, ω⟩; simp only [Set.mem_preimage]
      by_cases h0 : (0 : ℝ) ∈ S
      · rw [ite_eq_left h0]; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
        split_ifs with hI <;> tauto
      · rw [ite_eq_right h0]; simp only [Set.mem_ofPred_eq]; split_ifs with hI <;> tauto
    rw [hpre]; split_ifs; exacts [h1.compl.union h2, h2]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hmul : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦
        (if α u p.2 < (p.1 : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ α v p.2 then a p.2 else 0) *
          (σt (Y p.1 p.2))⁻¹) :=
    hind_m.stronglyMeasurable.mul (h.isStronglyPredictable_inv_timeChangedVol had hcont S_b S_0)
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry fun (r : ℝ≥0) ω ↦
    if α u ω < (r : WithTop ℝ≥0) ∧ (r : WithTop ℝ≥0) ≤ α v ω
      then a ω * (σt (Y r ω))⁻¹ else 0)
  rw [show Function.uncurry (fun (r : ℝ≥0) ω ↦
      if α u ω < (r : WithTop ℝ≥0) ∧ (r : WithTop ℝ≥0) ≤ α v ω
        then a ω * (σt (Y r ω))⁻¹ else 0) =
      fun p : ℝ≥0 × Ω ↦
        (if α u p.2 < (p.1 : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ α v p.2 then a p.2 else 0) *
          (σt (Y p.1 p.2))⁻¹ from funext fun ⟨r, ω⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair]; split_ifs <;> simp_all]
  exact hmul

private lemma itoIntegral_step_timeChanged_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) {u v T : ℝ≥0} (huv : u ≤ v)
    (hvT : v ≤ T) {a : Ω → ℝ}
    (ha : StronglyMeasurable[(reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0) u] a)
    {Ca : ℝ} (hCa : 0 ≤ Ca) (ha_bd : ∀ ω, |a ω| ≤ Ca) :
    (fun ω ↦ a ω * (timeChangedBrownian hB μ σ S_b S_0 v ω -
        timeChangedBrownian hB μ σ S_b S_0 u ω)) =ᵐ[P]
      hB.itoIntegral
        (fun r ω ↦ if timeChangeInv B μ σ S_b S_0 u ω < (r : WithTop ℝ≥0) ∧
            (r : WithTop ℝ≥0) ≤ timeChangeInv B μ σ S_b S_0 v ω
          then a ω * (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 r ω))⁻¹
          else 0)
        ((Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ).toNNReal ^ 2 * T) := by
  let 𝒢 := reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0
  let Wb := timeChangedBrownian hB μ σ S_b S_0
  let hWb := isFilteredPreBrownianReal_timeChanged h hB hcont S_b S_0
  let α := timeChangeInv B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let hst := h.isStoppingTime_timeChangeInv hB.adapted hcont S_b S_0
  let C1 := Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  have hc1 : 0 < c1 := mul_pos (Real.exp_pos _) h.hc_σ
  let M : ℝ≥0 := C1.toNNReal ^ 2 * T; let K₁ (r : ℝ≥0) ω : ℝ := (σt (Y r ω))⁻¹
  let K₂ (r : ℝ≥0) ω : ℝ := if α u ω < (r : WithTop ℝ≥0) ∧ (r : WithTop ℝ≥0) ≤ α v ω
    then a ω * (σt (Y r ω))⁻¹ else 0
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcont
  have hK₁_bd (r : ℝ≥0) (ω : Ω) : |K₁ r ω| ≤ c1⁻¹ := by
    dsimp only [K₁]; rw [abs_of_nonneg (inv_nonneg.mpr (h.timeChangedVol_pos _).le)]
    exact inv_anti₀ hc1 (h.timeChangedVol_ge _)
  have hK₂_bd (r : ℝ≥0) (ω : Ω) : |K₂ r ω| ≤ Ca * c1⁻¹ := by
    dsimp only [K₂]; split_ifs
    · rw [abs_mul]; exact mul_le_mul (ha_bd ω) (hK₁_bd r ω) (abs_nonneg _) hCa
    · rw [abs_zero]; exact mul_nonneg hCa (inv_nonneg.mpr hc1.le)
  have hK₁_bi : BrownianIntegrable ℱ P K₁ :=
    ⟨h.isStronglyPredictable_inv_timeChangedVol hB.adapted hcont S_b S_0, fun _ ↦
      MemLp.of_bound
        ((h.isStronglyPredictable_inv_timeChangedVol hB.adapted hcont S_b S_0).mono
          ℱ.predictable_le_prod).aestronglyMeasurable c1⁻¹ (.of_forall fun ⟨r, ω⟩ ↦ by
            simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hK₁_bd r ω)⟩
  have hK₂_pred : IsStronglyPredictable ℱ K₂ :=
    h.isStronglyPredictable_Ioc_inv_vol hB.adapted hcont S_b S_0 u v ha
  have hK₂_bi : BrownianIntegrable ℱ P K₂ := ⟨hK₂_pred, fun _ ↦
    MemLp.of_bound (hK₂_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (Ca * c1⁻¹)
      (.of_forall fun ⟨r, ω⟩ ↦ by
        simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hK₂_bd r ω)⟩
  let I₁ := hB.itoIntegral K₁; let I₂ := hB.itoIntegral K₂
  have hα_uv (ω : Ω) : α u ω ≤ α v ω := h.monotone_timeChangeInv S_b S_0 (hcont ω) huv
  have hα_vM (ω : Ω) : α v ω ≤ (M : WithTop ℝ≥0) :=
    (h.monotone_timeChangeInv S_b S_0 (hcont ω) hvT).trans (h.timeChangeInv_le S_b S_0 T (hcont ω))
  have hI₂_u : (fun ω ↦ I₂ (α u ω).untopA ω) =ᵐ[P] 0 := by
    have hstop := (hB.stoppedProcess_itoIntegral_indist hcB hK₂_bi (hst u)).ae_eq_eval M
    have hzero := hB.itoIntegral_eq_zero_on_event_ae hcB (hK₂_bi.ite_le (hst u)) M
    filter_upwards [hstop, hzero] with ω hs hz
    have hle : α u ω ≤ (M : WithTop ℝ≥0) := (hα_uv ω).trans (hα_vM ω)
    have hI0 : hB.itoIntegral (fun (r : ℝ≥0) ω' ↦
        if (r : WithTop ℝ≥0) ≤ α u ω' then K₂ r ω' else 0) M ω = 0 := hz fun s _ ↦ by
      dsimp only [K₂]
      change (if (s : WithTop ℝ≥0) ≤ α u ω then
        if α u ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ α v ω then
          a ω * (σt (Y s ω))⁻¹ else 0 else 0) = 0
      by_cases hsu : (s : WithTop ℝ≥0) ≤ α u ω
      · rw [ite_eq_left hsu, ite_eq_right fun h12 ↦ not_lt_of_ge hsu h12.1]
      · rw [ite_eq_right hsu]
    have hs' := hs; rw [stoppedProcess_eq_of_ge hle] at hs'; exact hs'.trans hI0
  have hI₂_v : (fun ω ↦ I₂ (α v ω).untopA ω) =ᵐ[P] fun ω ↦ I₂ M ω := by
    have hstop := (hB.stoppedProcess_itoIntegral_indist hcB hK₂_bi (hst v)).ae_eq_eval M
    have hcut := (hB.itoIntegral_sub_indist hcB hK₂_bi (hK₂_bi.ite_le (hst v))).ae_eq_eval M
    have hzero := hB.itoIntegral_eq_zero_on_event_ae hcB (hK₂_bi.sub (hK₂_bi.ite_le (hst v))) M
    filter_upwards [hstop, hcut, hzero] with ω hs hc hz
    have h0 : hB.itoIntegral (K₂ - fun (r : ℝ≥0) ω' ↦
        if (r : WithTop ℝ≥0) ≤ α v ω' then K₂ r ω' else 0) M ω = 0 := hz fun s _ ↦ by
      dsimp only [Pi.sub_apply, K₂]
      change (if α u ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ α v ω then
          a ω * (σt (Y s ω))⁻¹ else 0) -
        (if (s : WithTop ℝ≥0) ≤ α v ω then
          if α u ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ α v ω then
            a ω * (σt (Y s ω))⁻¹ else 0 else 0) = 0
      by_cases hsv : (s : WithTop ℝ≥0) ≤ α v ω
      · rw [ite_eq_left hsv, sub_self]
      · rw [ite_eq_right hsv, ite_eq_right fun h12 ↦ hsv h12.2, sub_self]
    have hs' := hs; rw [stoppedProcess_eq_of_ge (hα_vM ω)] at hs'
    change hB.itoIntegral (K₂ - fun (r : ℝ≥0) ω' ↦
        if (r : WithTop ℝ≥0) ≤ α v ω' then K₂ r ω' else 0) M ω =
      hB.itoIntegral K₂ M ω - hB.itoIntegral (fun (r : ℝ≥0) ω' ↦
        if (r : WithTop ℝ≥0) ≤ α v ω' then K₂ r ω' else 0) M ω at hc
    dsimp only [I₂]; linarith
  have ha_L2 : MemLp a 2 P :=
    MemLp.of_bound ((ha.mono (𝒢.le u)).aestronglyMeasurable) Ca (.of_forall ha_bd)
  have hLHS_sq : ∫ ω, (a ω * (Wb v ω - Wb u ω)) ^ 2 ∂P = (∫ ω, a ω ^ 2 ∂P) * ((v : ℝ) - u) :=
    hWb.integral_sq_mul_sub huv ha
  have hRHS_sq : ∫ ω, (I₂ M ω) ^ 2 ∂P = (∫ ω, a ω ^ 2 ∂P) * ((v : ℝ) - u) := by
    rw [hB.integral_sq_itoIntegral hcB hK₂_bi M]
    have hK2_int : Integrable (fun p : ℝ≥0 × Ω ↦ (K₂ p.1 p.2) ^ 2) ((timeMeasure M).prod P) :=
      (hK₂_bi.memLp_timeMeasure M).integrable_sq
    rw [integral_prod_symm _ hK2_int]
    have h_inner (ω : Ω) : ∫ r, (K₂ r ω) ^ 2 ∂(timeMeasure M) = a ω ^ 2 * ((v : ℝ) - u) := by
      rw [timeMeasure_def, ← nnvolume_def]
      have h_eq : (fun r ↦ (K₂ r ω) ^ 2) =
          (Set.Ioc (α u ω).untopA (α v ω).untopA).indicator
            (fun r ↦ a ω ^ 2 * ((σt (Y r ω)) ^ 2)⁻¹) := by
        ext r; by_cases hr : r ∈ Set.Ioc (α u ω).untopA (α v ω).untopA
        · have h1 : α u ω < (r : WithTop ℝ≥0) := by
            rw [← not_le, ← WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 u ω),
              not_le]
            exact hr.1
          have h2 : (r : WithTop ℝ≥0) ≤ α v ω :=
            (WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 v ω)).mp hr.2
          rw [Set.indicator_of_mem hr]; dsimp only [K₂]; rw [ite_eq_left ⟨h1, h2⟩]; ring
        · rw [Set.indicator_of_notMem hr]
          have hnot : ¬ (α u ω < (r : WithTop ℝ≥0) ∧ (r : WithTop ℝ≥0) ≤ α v ω) := fun h12 ↦ by
            have h1' : (α u ω).untopA < r := by
              rw [← not_le, WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 u ω),
                not_le]
              exact h12.1
            exact hr ⟨h1', (WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 v ω)).mpr
              h12.2⟩
          dsimp only [K₂]; rw [ite_eq_right hnot, zero_pow two_ne_zero]
      have h_sub : Set.Ioc (α u ω).untopA (α v ω).untopA ⊆ Set.Ioc 0 M :=
        fun r hr ↦ ⟨zero_le.trans_lt hr.1, hr.2.trans ((WithTop.untopA_le_iff
          (timeChangeInv_ne_top B μ σ S_b S_0 v ω)).mpr (hα_vM ω))⟩
      rw [h_eq, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr h_sub,
        integral_const_mul, h.setIntegral_Ioc_inv_sq_sub_eq S_b S_0 huv (hcont ω)]
    simp_rw [h_inner]; rw [integral_mul_const]
  have h_cross : ∫ ω, a ω * (Wb v ω - Wb u ω) * I₂ M ω ∂P =
      (∫ ω, a ω ^ 2 ∂P) * ((v : ℝ) - u) := by
    let s (n : ℕ) (ω : Ω) := dyadicFloorApprox (Nat.ceil Ca) n a ω
    have ha_st : StronglyMeasurable[(hst u).measurableSpace] a :=
      reflectedSDEFiltration_apply h ℱ hB.adapted hcont S_b S_0 u ▸ ha
    have hΔW_int : Integrable (fun ω ↦ (Wb v ω - Wb u ω) * I₂ M ω) P :=
      ((hWb.memLp_eval v (by simp : (2 : ℝ≥0∞) ≠ ∞)).sub
        (hWb.memLp_eval u (by simp : (2 : ℝ≥0∞) ≠ ∞))).integrable_mul
        (hB.memLp_itoIntegral hcB hK₂_bi M)
    have h_step (n : ℕ) : ∫ ω, s n ω * ((Wb v ω - Wb u ω) * I₂ M ω) ∂P =
        ∫ ω, s n ω * (a ω * ((v : ℝ) - u)) ∂P := by
      simp_rw [s, dyadicFloorApprox, Finset.sum_mul]
      rw [integral_finsetSum _ fun k _ ↦ ?_, integral_finsetSum _ fun k _ ↦ ?_]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        let Bk : Set Ω := {ω | Int.floor (2 ^ n * a ω) = k}
        have hBk : MeasurableSet[(hst u).measurableSpace] Bk :=
          Int.measurable_floor.comp (measurable_const.mul ha_st.measurable)
            (measurableSet_singleton k)
        have hpol := setIntegral_mul_sub_itoIntegral_eq hB hcB hK₁_bi hK₂_bi
          (inv_nonneg.mpr hc1.le) (mul_nonneg hCa (inv_nonneg.mpr hc1.le))
          hK₁_bd hK₂_bd (hst u) (hst v) hα_uv hα_vM hBk
        have hL_ae : (fun ω ↦ (I₁ (α v ω).untopA ω - I₁ (α u ω).untopA ω) *
            (I₂ (α v ω).untopA ω - I₂ (α u ω).untopA ω)) =ᵐ[P.restrict Bk]
            fun ω ↦ (Wb v ω - Wb u ω) * I₂ M ω := by
          filter_upwards [ae_restrict_of_ae hI₂_u, ae_restrict_of_ae hI₂_v] with ω hu hv
          simp only [Wb, timeChangedBrownian_apply, stoppedValue, I₁, K₁, σt, Y, hu, hv,
            Pi.zero_apply, sub_zero]; rfl
        have hR_eq (ω : Ω) :
            ∫ s in Set.Ioc (α u ω).untopA (α v ω).untopA, K₁ s ω * K₂ s ω ∂nnvolume =
              a ω * ((v : ℝ) - u) := by
          have heq : Set.EqOn (fun r ↦ K₁ r ω * K₂ r ω)
              (fun r ↦ a ω * ((σt (Y r ω)) ^ 2)⁻¹)
              (Set.Ioc (α u ω).untopA (α v ω).untopA) := fun r hr ↦ by
            have h1 : α u ω < (r : WithTop ℝ≥0) := by
              rw [← not_le, ← WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 u ω),
                not_le]
              exact hr.1
            have h2 : (r : WithTop ℝ≥0) ≤ α v ω :=
              (WithTop.le_untopA_iff (timeChangeInv_ne_top B μ σ S_b S_0 v ω)).mp hr.2
            dsimp only [K₁, K₂]; rw [ite_eq_left ⟨h1, h2⟩]; ring
          rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul,
            h.setIntegral_Ioc_inv_sq_sub_eq S_b S_0 huv (hcont ω)]
        have hBk_G : MeasurableSet[𝒢 u] Bk :=
          reflectedSDEFiltration_apply h ℱ hB.adapted hcont S_b S_0 u ▸ hBk
        rw [integral_congr_ae hL_ae] at hpol
        rw [setIntegral_congr_fun (𝒢.le u _ hBk_G) fun ω _ ↦ hR_eq ω] at hpol
        have h_ind_eq (g : Ω → ℝ) :
            (fun ω ↦ ((k : ℝ) / 2 ^ n) * (if Int.floor (2 ^ n * a ω) = k then 1 else 0) * g ω) =
              Bk.indicator (fun ω ↦ ((k : ℝ) / 2 ^ n) * g ω) := funext fun ω ↦ by
          by_cases hk : Int.floor (2 ^ n * a ω) = k
          · simp [Bk, hk]
          · simp [Bk, hk]
        rw [h_ind_eq, h_ind_eq, integral_indicator (𝒢.le u _ hBk_G),
          integral_indicator (𝒢.le u _ hBk_G), integral_const_mul, integral_const_mul, hpol]
      · refine ((ha_L2.integrable one_le_two).abs.const_mul
            (|(k : ℝ) / 2 ^ n * ((v : ℝ) - u)|)).mono' ?_ (.of_forall fun ω ↦ ?_)
        · have hf : Measurable (fun ω ↦ 2 ^ n * a ω) :=
            measurable_const.mul (ha.mono (𝒢.le u)).measurable
          exact ((measurable_const.mul (Measurable.ite (Int.measurable_floor.comp hf
            (measurableSet_singleton k)) measurable_const measurable_const)).mul
            ((ha.mono (𝒢.le u)).measurable.mul measurable_const)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          by_cases hk : Int.floor (2 ^ n * a ω) = k
          · simp only [hk, ↓reduceIte, abs_one, mul_one]
            exact le_of_eq (by rw [abs_mul]; ring)
          · simp only [hk, ↓reduceIte, abs_zero, mul_zero, zero_mul]
            exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      · refine (hΔW_int.abs.const_mul |(k : ℝ) / 2 ^ n|).mono' ?_ (.of_forall fun ω ↦ ?_)
        · have hf : Measurable (fun ω ↦ 2 ^ n * a ω) :=
            measurable_const.mul (ha.mono (𝒢.le u)).measurable
          have hI2M_m : Measurable (fun ω ↦ I₂ M ω) :=
            (((hB.isStronglyPredictable_itoIntegral hcB hK₂_bi).stronglyAdapted M).mono
              (ℱ.le M)).measurable
          exact ((measurable_const.mul (Measurable.ite (Int.measurable_floor.comp hf
            (measurableSet_singleton k)) measurable_const measurable_const)).mul
            ((((hWb.adapted v).mono (𝒢.le v) le_rfl).sub
              ((hWb.adapted u).mono (𝒢.le u) le_rfl)).mul hI2M_m)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul]
          by_cases hk : Int.floor (2 ^ n * a ω) = k
          · simp [hk]
          · simp [hk, mul_nonneg]
    have hsn_lim (ω : Ω) : Tendsto (fun n ↦ s n ω) atTop (𝓝 (a ω)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ dyadicFloorApprox_sub_le ((ha_bd ω).trans (Nat.le_ceil Ca)))
        (by simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num :
          (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)))
    have hsn_bd (n : ℕ) (ω : Ω) : |s n ω| ≤ Ca + 1 :=
      (abs_dyadicFloorApprox_le (Nat.ceil Ca) n a ω).trans (add_le_add (ha_bd ω) le_rfl)
    have hs_m (n : ℕ) : Measurable (s n) :=
      measurable_dyadicFloorApprox (ha.mono (𝒢.le u)).measurable (Nat.ceil Ca) n
    have hF1_m (n : ℕ) :
        AEStronglyMeasurable (fun ω ↦ s n ω * ((Wb v ω - Wb u ω) * I₂ M ω)) P :=
      (hs_m n).aestronglyMeasurable.mul hΔW_int.aestronglyMeasurable
    have hF2_m (n : ℕ) :
        AEStronglyMeasurable (fun ω ↦ s n ω * (a ω * ((v : ℝ) - u))) P :=
      (hs_m n).aestronglyMeasurable.mul ((ha_L2.integrable one_le_two).mul_const _
        ).aestronglyMeasurable
    have hL1 := tendsto_integral_of_dominated_convergence
      (fun ω ↦ (Ca + 1) * |(Wb v ω - Wb u ω) * I₂ M ω|) hF1_m (hΔW_int.abs.const_mul (Ca + 1))
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hsn_bd n ω) (abs_nonneg _))
      (.of_forall fun ω ↦ (hsn_lim ω).mul_const _)
    have hL2 := tendsto_integral_of_dominated_convergence
      (fun _ ↦ (Ca + 1) * (Ca * ((v : ℝ) - u))) hF2_m (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))]
        exact mul_le_mul (hsn_bd n ω) (mul_le_mul_of_nonneg_right (ha_bd ω)
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)))
          (mul_nonneg (abs_nonneg (a ω)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)))
          (by positivity))
      (.of_forall fun ω ↦ (hsn_lim ω).mul_const _)
    simp_rw [h_step] at hL1
    have heq := tendsto_nhds_unique hL1 hL2
    rw [show (fun ω ↦ a ω * (Wb v ω - Wb u ω) * I₂ M ω) =
        fun ω ↦ a ω * ((Wb v ω - Wb u ω) * I₂ M ω) from funext fun _ ↦ by ring, heq]
    simp_rw [← mul_assoc, ← sq]; rw [integral_mul_const]
  have hdiff_mem : MemLp (fun ω ↦ a ω * (Wb v ω - Wb u ω) - I₂ M ω) 2 P :=
    (hWb.memLp_mul_sub huv ha ha_L2).sub (hB.memLp_itoIntegral hcB hK₂_bi M)
  have hdiff_zero : ∫ ω, (a ω * (Wb v ω - Wb u ω) - I₂ M ω) ^ 2 ∂P = 0 := by
    have h12 := (hWb.memLp_mul_sub huv ha ha_L2).integrable_mul (hB.memLp_itoIntegral hcB hK₂_bi M)
    rw [show (fun ω ↦ (a ω * (Wb v ω - Wb u ω) - I₂ M ω) ^ 2) =
        fun ω ↦ ((a ω * (Wb v ω - Wb u ω)) ^ 2 - 2 * (a ω * (Wb v ω - Wb u ω) * I₂ M ω)) +
          (I₂ M ω) ^ 2 from funext fun _ ↦ by ring,
      integral_add (f := fun ω ↦ (a ω * (Wb v ω - Wb u ω)) ^ 2 -
          2 * (a ω * (Wb v ω - Wb u ω) * I₂ M ω)) (g := fun ω ↦ (I₂ M ω) ^ 2)
        ((hWb.memLp_mul_sub huv ha ha_L2).integrable_sq.sub (h12.const_mul 2))
        (hB.memLp_itoIntegral hcB hK₂_bi M).integrable_sq,
      integral_sub (f := fun ω ↦ (a ω * (Wb v ω - Wb u ω)) ^ 2)
        (g := fun ω ↦ 2 * (a ω * (Wb v ω - Wb u ω) * I₂ M ω))
        (hWb.memLp_mul_sub huv ha ha_L2).integrable_sq (h12.const_mul 2),
      integral_const_mul, hLHS_sq, hRHS_sq, h_cross]
    ring
  have hae_sq : (fun ω ↦ (a ω * (Wb v ω - Wb u ω) - I₂ M ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_mem.integrable_sq).mp hdiff_zero
  exact hae_sq.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

private lemma itoIntegral_simpleHolding_timeChanged_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) (t : ℝ≥0)
    {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {Ca : ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[(reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0)
      (τ j)] (a j))
    (hCa : 0 ≤ Ca) (ha_bd : ∀ j < n, ∀ ω, |a j ω| ≤ Ca) :
    simpleGains τ n a (timeChangedBrownian hB μ σ S_b S_0) t =ᵐ[P]
      fun ω ↦ hB.itoIntegral
        (fun v ω' ↦ simpleHolding τ n a (timeChangeClock B μ σ S_b S_0 v ω') ω' *
          (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω'))⁻¹)
        (timeChangeInv B μ σ S_b S_0 t ω).untopA ω := by
  let 𝒢 := reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0
  let Wb := timeChangedBrownian hB μ σ S_b S_0
  let C := timeChangeClock B μ σ S_b S_0; let α := timeChangeInv B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let hst := h.isStoppingTime_timeChangeInv hB.adapted hcont S_b S_0
  let C1 := Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  have hc1 : 0 < c1 := mul_pos (Real.exp_pos _) h.hc_σ
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcont
  let M : ℝ≥0 := C1.toNNReal ^ 2 * t; let τ' j := min (τ j) t
  let a' j ω := if τ j ≤ t then a j ω else 0
  have hτ' j (hj : j < n) : τ' j ≤ τ' (j + 1) :=
    min_le_min_right t (hτ hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))
  have ha' j (hj : j < n) : StronglyMeasurable[𝒢 (τ' j)] (a' j) := by
    by_cases hjt : τ j ≤ t
    · rw [show a' j = a j from funext fun ω ↦ ite_eq_left hjt,
        show τ' j = τ j from min_eq_left hjt]; exact ha j hj
    · rw [show a' j = 0 from funext fun ω ↦ ite_eq_right hjt]; exact stronglyMeasurable_zero
  have ha'_bd j (hj : j < n) ω : |a' j ω| ≤ Ca := by
    dsimp only [a']; split_ifs; exacts [ha_bd j hj ω, by rw [abs_zero]; exact hCa]
  let G_j (j : ℕ) (r : ℝ≥0) ω : ℝ := if α (τ' j) ω < (r : WithTop ℝ≥0) ∧
      (r : WithTop ℝ≥0) ≤ α (τ' (j + 1)) ω then a' j ω * (σt (Y r ω))⁻¹ else 0
  have h_step j (hj : j < n) := h.itoIntegral_step_timeChanged_ae_eq hB hcont S_b S_0
    (hτ' j hj) (min_le_right _ _) (ha' j hj) hCa (ha'_bd j hj)
  have h_g_bi (j : ℕ) (hj : j < n) : BrownianIntegrable ℱ P (G_j j) := by
    have hp := h.isStronglyPredictable_Ioc_inv_vol hB.adapted hcont S_b S_0 (τ' j) (τ' (j + 1))
      (ha' j hj)
    refine ⟨hp, fun _ ↦ MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (Ca * c1⁻¹) (.of_forall fun p ↦ ?_)⟩
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs]; dsimp only [G_j]; split_ifs
    · rw [abs_mul]; exact mul_le_mul (ha'_bd j hj p.2) (by
        rw [abs_of_nonneg (inv_nonneg.mpr (h.timeChangedVol_pos _).le)]
        exact inv_anti₀ hc1 (h.timeChangedVol_ge _)) (abs_nonneg _) hCa
    · rw [abs_zero]; exact mul_nonneg hCa (inv_nonneg.mpr hc1.le)
  have hsum_bi (m : ℕ) (hm : m ≤ n) : BrownianIntegrable ℱ P (fun r ω ↦ ∑ j ∈ range m, G_j j r ω) ∧
      hB.itoIntegral (fun r ω ↦ ∑ j ∈ range m, G_j j r ω) ≡ᵐ[P]
        fun t ω ↦ ∑ j ∈ range m, hB.itoIntegral (G_j j) t ω := by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
        hB.itoIntegral_zero_indist hcB⟩
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm); have hgm := h_g_bi m hm
      simp_rw [Finset.sum_range_succ]
      refine ⟨ih1.add hgm, (hB.itoIntegral_add_indist hcB ih1 hgm).trans
        (ih2.mono fun ω hω u ↦ by
          change hB.itoIntegral (fun r ω' ↦ ∑ j ∈ range m, G_j j r ω') u ω +
            hB.itoIntegral (G_j m) u ω = _
          rw [hω u])⟩
  let G_full r ω := simpleHolding τ n a (C r ω) ω * (σt (Y r ω))⁻¹
  have ha₂ j (hj : j < n) : MemLp (a j) 2 P := MemLp.of_bound
    ((ha j hj).mono (𝒢.le _)).aestronglyMeasurable Ca (.of_forall (ha_bd j hj))
  have hG_bi := h.brownianIntegrable_timeChanged_comp hB hcont S_b S_0
    (brownianIntegrable_simpleHolding ha ha₂)
  let G_cut (r : ℝ≥0) ω := if (r : WithTop ℝ≥0) ≤ α t ω then G_full r ω else 0
  have hG_cut_bi : BrownianIntegrable ℱ P G_cut := hG_bi.ite_le (hst t)
  have h_match (r : ℝ≥0) (ω : Ω) (_ : 0 < r) : (∑ j ∈ range n, G_j j r ω) = G_cut r ω := by
    dsimp only [G_j, G_cut, G_full]
    by_cases hrt : (r : WithTop ℝ≥0) ≤ α t ω
    · rw [ite_eq_left hrt, simpleHolding_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have _ := Finset.mem_range.mp hj
      have hCr_le : C r ω ≤ t := (h.coe_le_timeChangeInv_iff S_b S_0 t r (hcont ω)).mp hrt
      have h_mem_iff : (α (τ' j) ω < (r : WithTop ℝ≥0) ∧ (r : WithTop ℝ≥0) ≤ α (τ' (j + 1)) ω) ↔
          C r ω ∈ Set.Ioc (τ j) (τ (j + 1)) := by
        rw [← h.lt_timeChangeClock_iff S_b S_0 (τ' j) r (hcont ω), Set.mem_Ioc,
          h.coe_le_timeChangeInv_iff S_b S_0 _ _ (hcont ω)]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(min_lt_iff.mp h1).resolve_right hCr_le.not_gt, ?_⟩
          rcases le_total (τ (j + 1)) t with h1t | ht1
          · exact h2.trans_eq (min_eq_left h1t)
          · exact hCr_le.trans ht1
        · rintro ⟨h1, h2⟩
          exact ⟨by simpa [τ', min_eq_left (h1.le.trans hCr_le)] using h1, le_min h2 hCr_le⟩
      by_cases hm : C r ω ∈ Set.Ioc (τ j) (τ (j + 1))
      · have hjt : τ j ≤ t := hm.1.le.trans hCr_le
        rw [ite_eq_left (h_mem_iff.mpr hm), Set.indicator_of_mem hm]
        simp only [a', ite_eq_left hjt]
      · rw [ite_eq_right (mt h_mem_iff.mp hm), Set.indicator_of_notMem hm, zero_mul]
    · rw [ite_eq_right hrt]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h12 ↦ hrt (h12.2.trans
        (h.monotone_timeChangeInv S_b S_0 (hcont ω) (min_le_right _ _)))
  have hcongr := (hB.itoIntegral_congr_indist hcB (hsum_bi n le_rfl).1
    hG_cut_bi.isStronglyPredictable fun T ↦ by
      have hnull : ((timeMeasure T).prod P) ({0} ×ˢ (univ : Set _)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨r, ω⟩ hp
      exact h_match r ω (pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩)).ae_eq_eval M
  have hstop := (hB.stoppedProcess_itoIntegral_indist hcB hG_bi (hst t)).ae_eq_eval M
  filter_upwards [(ae_ball_iff (Set.to_countable (Set.Iio n))).mpr fun j hj ↦ h_step j hj,
    (hsum_bi n le_rfl).2.ae_eq_eval M, hcongr, hstop] with ω hsteps hsum_ω hcon_ω hstop_ω
  rw [simpleGains_def]
  have h_sum_eq : ∑ j ∈ range n, a j ω * (Wb (min (τ (j + 1)) t) ω - Wb (min (τ j) t) ω) =
      ∑ j ∈ range n, a' j ω * (Wb (τ' (j + 1)) ω - Wb (τ' j) ω) :=
    Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [a', τ']; by_cases hjt : τ j ≤ t
      · simp [hjt]
      · have hj1 : t ≤ τ (j + 1) := (le_of_not_ge hjt).trans (hτ (Finset.mem_range.mp hj).le
          (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_succ j))
        simp [hjt, min_eq_right (le_of_not_ge hjt), min_eq_right hj1]
  rw [h_sum_eq, Finset.sum_congr rfl fun j hj ↦ hsteps j (Finset.mem_range.mp hj),
    ← hsum_ω, hcon_ω, ← hstop_ω,
    stoppedProcess_eq_of_ge ((h.timeChangeInv_le S_b S_0 t (hcont ω)).trans
      (WithTop.coe_le_coe.mpr le_rfl))]

/-- **Time-change stochastic integral identification**: the Itô integral of `H` against the
time-changed Brownian motion `timeChangedBrownian hB μ σ S_b S_0` is indistinguishable from the
original-time `B`-Itô integral of `H(C_v ω, ω) * (timeChangedVol μ σ (Y_v ω))⁻¹` evaluated at
`(timeChangeInv B μ σ S_b S_0 t ω).untopA`. -/
theorem itoIntegral_timeChanged_comp_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable (reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0) P H) :
    (isFilteredPreBrownianReal_timeChanged h hB hcont S_b S_0).itoIntegral H ≡ᵐ[P]
      fun t ω ↦ hB.itoIntegral
        (fun v ω' ↦ H (timeChangeClock B μ σ S_b S_0 v ω') ω' *
          (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω'))⁻¹)
        (timeChangeInv B μ σ S_b S_0 t ω).untopA ω := by
  let 𝒢 := reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0
  let Wb := timeChangedBrownian hB μ σ S_b S_0
  let hWb := isFilteredPreBrownianReal_timeChanged h hB hcont S_b S_0
  let C := timeChangeClock B μ σ S_b S_0; let α := timeChangeInv B μ σ S_b S_0
  let Y := skorokhodUpperReflect B S_b S_0; let σt := timeChangedVol μ σ
  let hst := h.isStoppingTime_timeChangeInv hB.adapted hcont S_b S_0
  let C1 := Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcont
  have hcWb := ae_continuous_timeChangedBrownian h hB hcont S_b S_0
  let G (v : ℝ≥0) ω := H (C v ω) ω * (σt (Y v ω))⁻¹
  have hG_bi := h.brownianIntegrable_timeChanged_comp hB hcont S_b S_0 hH
  have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ hB.itoIntegral G (α t ω).untopA ω) :=
    (hB.ae_continuous_itoIntegral hcB hG_bi).mono fun ω hω ↦
      hω.comp (h.continuous_untopA_timeChangeInv S_b S_0 (hcont ω))
  rw [indist_iff_forall_ae_eq (hWb.ae_continuous_itoIntegral hcWb hH) hcont_rhs]
  intro t
  let M : ℝ≥0 := C1.toNNReal ^ 2 * t
  obtain ⟨n, τ, a, Ca, _, hτ, ha, hCa_bd, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have h_ca (m : ℕ) : 0 ≤ max (Ca m) 0 := le_max_right _ _
  have ha_bd' (m j : ℕ) (hj : j < n m) ω : |a m j ω| ≤ max (Ca m) 0 :=
    (show |a m j ω| ≤ Ca m by simpa only [Real.norm_eq_abs] using hCa_bd m j hj ω).trans
      (le_max_left _ _)
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (𝒢.le _)).aestronglyMeasurable (max (Ca m) 0)
      (.of_forall (ha_bd' m j hj))
  let G_m (m : ℕ) (v : ℝ≥0) ω := simpleHolding (τ m) (n m) (a m) (C v ω) ω * (σt (Y v ω))⁻¹
  let Gm_t (m : ℕ) (v : ℝ≥0) ω := if (v : WithTop ℝ≥0) ≤ α t ω then G_m m v ω else 0
  let Gt (v : ℝ≥0) ω := if (v : WithTop ℝ≥0) ≤ α t ω then G v ω else 0
  have hG_t_bi : BrownianIntegrable ℱ P Gt := hG_bi.ite_le (hst t)
  have hGm_bi (m : ℕ) : BrownianIntegrable ℱ P (G_m m) := h.brownianIntegrable_timeChanged_comp
    hB hcont S_b S_0 (brownianIntegrable_simpleHolding (ha m) (ha₂ m))
  have hGm_t_bi (m : ℕ) : BrownianIntegrable ℱ P (Gm_t m) := (hGm_bi m).ite_le (hst t)
  have h_seq_rhs (m : ℕ) : hB.itoIntegral (Gm_t m) M =ᵐ[P]
      fun ω ↦ hB.itoIntegral (G_m m) (α t ω).untopA ω := by
    filter_upwards [(hB.stoppedProcess_itoIntegral_indist hcB (hGm_bi m) (hst t)).ae_eq_eval M]
      with ω hω
    rw [← stoppedProcess_eq_of_ge (u := hB.itoIntegral (G_m m))
      (h.timeChangeInv_le S_b S_0 t (hcont ω))]
    exact hω.symm
  have h_eq_lhs (m : ℕ) : simpleGains (τ m) (n m) (a m) Wb t =ᵐ[P] hB.itoIntegral (Gm_t m) M :=
    (h.itoIntegral_simpleHolding_timeChanged_ae_eq hB hcont S_b S_0 t (hτ m).monotoneOn
      (ha m) (h_ca m) (ha_bd' m)).trans (h_seq_rhs m).symm
  have h_lim_rhs : Tendsto (fun m ↦ eLpNorm (hB.itoIntegral (Gm_t m) M - hB.itoIntegral Gt M) 2 P)
      atTop (𝓝 0) := by
    have hnorm (m : ℕ) : eLpNorm (hB.itoIntegral (Gm_t m) M - hB.itoIntegral Gt M) 2 P =
        eLpNorm (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P) := by
      have hsub : hB.itoIntegral (Gm_t m) M - hB.itoIntegral Gt M =ᵐ[P]
          hB.itoIntegral (Gm_t m - Gt) M :=
        ((hB.itoIntegral_sub_indist hcB (hGm_t_bi m) hG_t_bi).ae_eq_eval M).symm
      rw [eLpNorm_congr_ae hsub, hB.eLpNorm_itoIntegral_eq hcB ((hGm_t_bi m).sub hG_t_bi) M]
      have hdiff_fn : Function.uncurry (Gm_t m - Gt) = fun p : ℝ≥0 × Ω ↦
          if (p.1 : WithTop ℝ≥0) ≤ α t p.2 then
            (simpleHolding (τ m) (n m) (a m) (C p.1 p.2) p.2 - H (C p.1 p.2) p.2) *
              (σt (Y p.1 p.2))⁻¹
          else 0 := by
        ext ⟨r, ω⟩; dsimp only [Function.uncurry, Pi.sub_apply, Gm_t, Gt, G_m, G]
        split_ifs <;> ring
      rw [hdiff_fn]
      have hH_sub : IsStronglyPredictable 𝒢
          (fun s ω ↦ simpleHolding (τ m) (n m) (a m) s ω - H s ω) :=
        (isStronglyPredictable_simpleHolding (ha m)).sub hH.isStronglyPredictable
      exact h.eLpNorm_timeChanged_comp_eq hB.adapted hcont S_b S_0 t hH_sub
    simp_rw [hnorm]; exact herr t
  have h_lim_lhs : Tendsto (fun m ↦ eLpNorm
      (hB.itoIntegral (Gm_t m) M - hWb.itoIntegral H t) 2 P) atTop (𝓝 0) :=
    ((hWb.isBrownianItoIntegral_itoIntegral hcWb hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)).congr fun m ↦
      eLpNorm_congr_ae (EventuallyEq.sub (h_eq_lhs m) EventuallyEq.rfl)
  have heq_M : hWb.itoIntegral H t =ᵐ[P] hB.itoIntegral Gt M :=
    ae_eq_of_tendsto_eLpNorm_two (fun m ↦ hB.memLp_itoIntegral hcB (hGm_t_bi m) M)
      (hWb.memLp_itoIntegral hcWb hH t) (hB.memLp_itoIntegral hcB hG_t_bi M) h_lim_lhs h_lim_rhs
  have hstop_rhs : hB.itoIntegral Gt M =ᵐ[P] fun ω ↦ hB.itoIntegral G (α t ω).untopA ω := by
    filter_upwards [(hB.stoppedProcess_itoIntegral_indist hcB hG_bi (hst t)).ae_eq_eval M] with ω hω
    rw [← stoppedProcess_eq_of_ge (u := hB.itoIntegral G)
      (h.timeChangeInv_le S_b S_0 t (hcont ω))]
    exact hω.symm
  exact heq_M.trans hstop_rhs

/-- Base-case corollary of `itoIntegral_timeChanged_comp_ae_eq`: integrating `1` against
`timeChangedBrownian hB μ σ S_b S_0` recovers it up to indistinguishability. -/
theorem itoIntegral_timeChanged_one_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) :
    (isFilteredPreBrownianReal_timeChanged h hB hcont S_b S_0).itoIntegral 1 ≡ᵐ[P]
      timeChangedBrownian hB μ σ S_b S_0 := by
  have h1 : BrownianIntegrable (reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0) P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine (h.itoIntegral_timeChanged_comp_ae_eq hB hcont S_b S_0 h1).trans (.of_forall fun ω t ↦ ?_)
  simp [timeChangedBrownian_apply, stoppedValue]

end IsCompactPiecewiseSDE
end ProbabilityTheory
end PaperLib
end
