module

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.GridExponential
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Doléans–Dade Stochastic Exponentials

This module defines and develops the basic calculus and bounded-integrand martingale theory of the
continuous Brownian Doléans–Dade stochastic exponential directly on
`TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral` and
`ProbabilityTheory.itoQuadVar`, without opaque proxy predicates or usual-conditions hypotheses:

1. **Definitions and algebraic calculus**: `ProbabilityTheory.doleansDadeExp` and
   `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp`, strict positivity, time-zero
   normalization, reduction to `TauCeti.Probability.exponentialMartingale` on constant integrands,
   stopping-time commutation, Yor's multiplicative identity, and the real power identity.
2. **Bounded-integrand `L²`-martingales**: passing from `TauCeti.Probability.gridExponential`
   along clamped `L²`-approximating simple holdings proves that `hW.stochasticExp H` is a true
   `L²`-martingale with `∫ (Z_t)^2 ≤ exp (K^2 t)` for every uniformly bounded predictable
   integrand `H`.
3. **Uniform-integrability and quadratic-variation convergence tools**: `Lᵖ`-to-`L¹` uniform
   integrability (`MeasureTheory.unifIntegrable_one_of_lintegral_rpow_le`), set-integral passage
   to the limit under uniform `Lᵖ` bounds, and convergence in measure of `itoQuadVar` under `L²`
   convergence of integrands.

## Main declarations

* `MeasureTheory.unifIntegrable_one_of_lintegral_rpow_le`,
  `MeasureTheory.tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le`,
  `ProbabilityTheory.tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm`,
  `ProbabilityTheory.exists_seq_simpleHolding_bdd_tendsto_eLpNorm`.
* `ProbabilityTheory.doleansDadeExp`, `ProbabilityTheory.doleansDadeExp_def`,
  `ProbabilityTheory.doleansDadeExp_apply`, `ProbabilityTheory.doleansDadeExp_pos`,
  `ProbabilityTheory.doleansDadeExp_nonneg`, `ProbabilityTheory.doleansDadeExp_zero`,
  `ProbabilityTheory.stoppedProcess_doleansDadeExp`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_def`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_apply`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_const_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stoppedProcess_stochasticExp_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_mul_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_rpow_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_stochasticExp_of_bdd`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Uniform-integrability and quadratic-variation convergence tools -/

namespace MeasureTheory

/-- A uniform `Lᵖ` (`p > 1`) moment bound implies `L¹` uniform integrability. -/
theorem unifIntegrable_one_of_lintegral_rpow_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : ℕ → Ω → E} {p : ℝ}
    (hp : 1 < p) {B : ℝ≥0∞} (hB : B ≠ ∞) (hf_meas : ∀ n, AEStronglyMeasurable (f n) P)
    (hbound : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ p ∂P ≤ B) : UnifIntegrable f 1 P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hα : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]; exact hp
  have hLq (n : ℕ) : eLpNorm (f n) (ENNReal.ofReal p) P ≤ B ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (hf_meas n), ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow (hbound n) (by positivity)
  have hM_ne_top : B ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hB
  rw [unifIntegrable_iff]
  intro ε hε
  by_cases hM0 : B ^ (1 / p) = 0
  · refine ⟨1, zero_lt_one, fun n s _ ↦ ?_⟩
    have hstep := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s) h1q
      (hf_meas n).restrict
    have hmono : eLpNorm (f n) (ENNReal.ofReal p) (P.restrict s) ≤ B ^ (1 / p) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hLq n)
    calc eLpNorm (f n) 1 (P.restrict s)
        ≤ B ^ (1 / p) * (P.restrict s Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal -
            1 / (ENNReal.ofReal p).toReal) :=
          hstep.trans (by gcongr)
      _ = 0 := by rw [hM0, zero_mul]
      _ ≤ ε := bot_le
  · let ε' : ℝ≥0∞ := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    have hε'_ne_top : ε' ≠ ∞ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
    let δ : ℝ≥0∞ := (ε' / B ^ (1 / p)) ^ (1 / (1 - 1 / p))
    have hdiv_pos : 0 < ε' / B ^ (1 / p) := ENNReal.div_pos hε'_pos.ne' hM_ne_top
    have hdiv_ne_top : ε' / B ^ (1 / p) ≠ ∞ := ENNReal.div_ne_top hε'_ne_top hM0
    refine ⟨δ, ENNReal.rpow_pos hdiv_pos hdiv_ne_top, fun n s hs ↦ ?_⟩
    have hstep := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s) h1q
      (hf_meas n).restrict
    have hmono : eLpNorm (f n) (ENNReal.ofReal p) (P.restrict s) ≤ B ^ (1 / p) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hLq n)
    have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal = 1 - 1 / p := by
      rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le]
    have hPs : P.restrict s Set.univ ≤ δ := by
      rwa [Measure.restrict_apply_univ]
    calc eLpNorm (f n) 1 (P.restrict s)
        ≤ B ^ (1 / p) * δ ^ (1 - 1 / p) := by
          rw [hexp] at hstep
          refine hstep.trans ?_
          gcongr
      _ = B ^ (1 / p) * (ε' / B ^ (1 / p)) := by
          dsimp only [δ]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hα.ne', ENNReal.rpow_one]
      _ = ε' := ENNReal.mul_div_cancel hM0 hM_ne_top
      _ ≤ ε := min_le_left ε 1

/-- An a.e.-convergent sequence of `Lᵖ`-bounded (`p > 1`) functions into a real normed space on a
finite measure space converges in `L¹(P)`, so its integrals over any set converge to the limit's
integral. -/
theorem tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → E} {g : Ω → E}
    {p : ℝ} (hp : 1 < p) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) P)
    (hbound : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ p ∂P ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ (∫⁻ ω, ‖g ω‖ₑ ^ p ∂P ≤ B) ∧ ∀ s : Set Ω,
      Tendsto (fun n ↦ ∫ ω in s, f n ω ∂P) atTop (𝓝 (∫ ω in s, g ω ∂P)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg_meas : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae atTop hf_meas hlim
  have hg_rpow : ∫⁻ ω, ‖g ω‖ₑ ^ p ∂P ≤ B := by
    have hlim_rpow : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖f n ω‖ₑ ^ p) atTop (𝓝 (‖g ω‖ₑ ^ p)) :=
      hlim.mono fun ω hω ↦
        (ENNReal.continuous_rpow_const.tendsto _).comp hω.eNorm
    calc ∫⁻ ω, ‖g ω‖ₑ ^ p ∂P
        = ∫⁻ ω, liminf (fun n ↦ ‖f n ω‖ₑ ^ p) atTop ∂P :=
          lintegral_congr_ae (hlim_rpow.mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖f n ω‖ₑ ^ p ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hf_meas n).eNorm.pow_const p
      _ ≤ liminf (fun _ : ℕ ↦ B) atTop := liminf_le_liminf (.of_forall hbound)
      _ = B := liminf_const B
  have hg_memLp_p : MemLp g (ENNReal.ofReal p) P := by
    change eLpNorm g (ENNReal.ofReal p) P < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hg_meas, ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hg_rpow.trans_lt hB.lt_top).ne
  have hg_memLp : MemLp g 1 P :=
    hg_memLp_p.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hUI : UnifIntegrable f 1 P := unifIntegrable_one_of_lintegral_rpow_le hp hB hf_meas hbound
  have hL1 : Tendsto (fun n ↦ eLpNorm (f n - g) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf_meas hg_memLp hUI hlim
  have hL1_real : Tendsto (fun n ↦ (eLpNorm (f n - g) 1 P).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
  have hf_int : ∀ n, Integrable (f n) P := fun n ↦ by
    have hmem : MemLp (f n) (ENNReal.ofReal p) P := by
      change eLpNorm (f n) (ENNReal.ofReal p) P < ∞
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (hf_meas n), ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        ((hbound n).trans_lt hB.lt_top).ne
    exact memLp_one_iff_integrable.mp
      (hmem.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le))
  refine ⟨memLp_one_iff_integrable.mp hg_memLp, hg_rpow, fun s ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1_real
  have hint_diff : Integrable (f n - g) P := (hf_int n).sub (memLp_one_iff_integrable.mp hg_memLp)
  rw [← integral_sub (hf_int n).integrableOn (memLp_one_iff_integrable.mp hg_memLp).integrableOn]
  calc ‖∫ ω in s, f n ω - g ω ∂P‖
      ≤ ∫ ω in s, ‖f n ω - g ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖f n ω - g ω‖ ∂P :=
        setIntegral_le_integral hint_diff.norm (.of_forall fun _ ↦ norm_nonneg _)
    _ = (eLpNorm (f n - g) 1 P).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        rfl

end MeasureTheory

namespace ProbabilityTheory

/-- If `h_m → H` in `L²((timeMeasure t).prod P)`, then `itoQuadVar (h_m) t → itoQuadVar H t` in
`L¹(P)` (hence in measure). -/
theorem tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {h : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hh : ∀ m, MemLp (Function.uncurry (h m)) 2 ((timeMeasure t).prod P))
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P))
    (ht : Tendsto (fun m ↦ eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ itoQuadVar (h m) t ω) atTop (fun ω ↦ itoQuadVar H t ω) := by
  have hL1 : Tendsto (fun m ↦ eLpNorm (fun ω ↦ itoQuadVar (h m) t ω - itoQuadVar H t ω) 1 P)
      atTop (𝓝 0) := by
    have hsum_le : ∀ m, eLpNorm (Function.uncurry (h m) + Function.uncurry H) 2
        ((timeMeasure t).prod P) ≤
        eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) +
        2 * eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) := fun m ↦ by
      have heq : Function.uncurry (h m) + Function.uncurry H =
          (Function.uncurry (h m) - Function.uncurry H) + (2 : ℝ) • Function.uncurry H := by
        ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [eLpNorm_const_smul]
      simp [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    have hupper : Tendsto (fun m ↦
        eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          (eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) +
            2 * eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P))) atTop (𝓝 0) := by
      have hfin : 0 + 2 * eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) ≠ ∞ := by
        simp only [zero_add]
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hH.eLpNorm_ne_top
      simpa only [zero_mul] using ENNReal.Tendsto.mul ht (Or.inr hfin)
        (ht.add tendsto_const_nhds) (Or.inr ENNReal.zero_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ bot_le) fun m ↦ ?_
    have hdiff_meas : AEStronglyMeasurable (fun ω ↦ itoQuadVar (h m) t ω - itoQuadVar H t ω) P := by
      have h1 : AEStronglyMeasurable (fun ω ↦ itoQuadVar (h m) t ω) P :=
        (hh m).integrable_sq.integral_prod_right.aestronglyMeasurable.congr
          (.of_forall fun ω ↦ by
            dsimp only; rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]; rfl)
      have h2 : AEStronglyMeasurable (fun ω ↦ itoQuadVar H t ω) P :=
        hH.integrable_sq.integral_prod_right.aestronglyMeasurable.congr
          (.of_forall fun ω ↦ by
            dsimp only; rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]; rfl)
      exact h1.sub h2
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_meas]
    have hae_hm : ∀ᵐ ω ∂P, Integrable (fun s ↦ (h m s ω) ^ 2) (timeMeasure t) :=
      (hh m).integrable_sq.prod_left_ae
    have hae_H : ∀ᵐ ω ∂P, Integrable (fun s ↦ (H s ω) ^ 2) (timeMeasure t) :=
      hH.integrable_sq.prod_left_ae
    have hstep1 : ∫⁻ ω, ‖itoQuadVar (h m) t ω - itoQuadVar H t ω‖ₑ ∂P ≤
        ∫⁻ p : ℝ≥0 × Ω, ‖(h m p.1 p.2 - H p.1 p.2)‖ₑ * ‖(h m p.1 p.2 + H p.1 p.2)‖ₑ
          ∂((timeMeasure t).prod P) := by
      rw [lintegral_prod_symm
        (fun p : ℝ≥0 × Ω ↦ ‖h m p.1 p.2 - H p.1 p.2‖ₑ * ‖h m p.1 p.2 + H p.1 p.2‖ₑ)
        (((hh m).sub hH).aestronglyMeasurable.eNorm.mul
          ((hh m).add hH).aestronglyMeasurable.eNorm)]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_hm, hae_H] with ω hωm hωH
      have hq1 : itoQuadVar (h m) t ω = ∫ s, (h m s ω) ^ 2 ∂(timeMeasure t) := by
        rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]
      have hq2 : itoQuadVar H t ω = ∫ s, (H s ω) ^ 2 ∂(timeMeasure t) := by
        rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]
      rw [hq1, hq2, ← integral_sub hωm hωH]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      refine lintegral_congr fun s ↦ ?_
      rw [show (h m s ω) ^ 2 - (H s ω) ^ 2 = (h m s ω - H s ω) * (h m s ω + H s ω) by ring,
        eNorm_mul]
    have hcs : ∫⁻ p : ℝ≥0 × Ω, ‖(h m p.1 p.2 - H p.1 p.2)‖ₑ * ‖(h m p.1 p.2 + H p.1 p.2)‖ₑ
        ∂((timeMeasure t).prod P) ≤
        eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          eLpNorm (Function.uncurry (h m) + Function.uncurry H) 2 ((timeMeasure t).prod P) := by
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ((timeMeasure t).prod P)
        (Real.HolderConjugate.two_two)
        (((hh m).sub hH).aestronglyMeasurable.eNorm)
        (((hh m).add hH).aestronglyMeasurable.eNorm)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
          ((hh m).sub hH).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
          ((hh m).add hH).aestronglyMeasurable]
      have hhol' : ∫⁻ p : ℝ≥0 × Ω,
          ‖h m p.1 p.2 - H p.1 p.2‖ₑ * ‖h m p.1 p.2 + H p.1 p.2‖ₑ ∂((timeMeasure t).prod P) ≤
          (∫⁻ a : ℝ≥0 × Ω, ‖(Function.uncurry (h m) - Function.uncurry H) a‖ₑ ^ (2 : ℝ)
            ∂((timeMeasure t).prod P)) ^ (1 / (2 : ℝ)) *
          (∫⁻ a : ℝ≥0 × Ω, ‖(Function.uncurry (h m) + Function.uncurry H) a‖ₑ ^ (2 : ℝ)
            ∂((timeMeasure t).prod P)) ^ (1 / (2 : ℝ)) := by
        refine (lintegral_congr
          (g := fun a ↦ ‖(Function.uncurry (h m) - Function.uncurry H) a‖ₑ *
            ‖(Function.uncurry (h m) + Function.uncurry H) a‖ₑ)
          fun ⟨s, ω⟩ ↦ rfl).trans_le ?_
        simpa only [Pi.mul_apply] using hhol
      simpa only [ENNReal.toReal_ofNat] using hhol'.trans_eq (by norm_num)
    refine hstep1.trans (hcs.trans ?_)
    gcongr
    exact hsum_le m
  exact tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hL1

end ProbabilityTheory

/-! ### Private clamping and grid-exponential helpers -/

section PrivateHelpers

/-- Clamping into `[-K, K]` is nonexpansive relative to any target in `[-K, K]`. -/
private lemma abs_clamp_sub_le {K x y : ℝ} (hK : 0 ≤ K) (hy : |y| ≤ K) :
    |max (-K) (min K x) - y| ≤ |x - y| := by
  rw [abs_le] at hy
  by_cases h1 : K ≤ x
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : x ≤ -K
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · push Not at h2
      rw [max_eq_right h2.le]

/-- Clamping into `[-K, K]` has absolute value bounded by both `K` and `|x|`. -/
private lemma abs_clamp_le {K x : ℝ} (hK : 0 ≤ K) :
    |max (-K) (min K x)| ≤ K ∧ |max (-K) (min K x)| ≤ |x| := by
  refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  simpa only [sub_zero] using abs_clamp_sub_le (y := 0) hK (by simpa [abs_zero] using hK)

/-- Split-grid realization of a bounded `simpleHolding` exponential at two times `s ≤ t`:
constructs a monotone grid `γ` and predictable coefficients `θ` on `[0, t]` such that
`gridExponential γ θ W` evaluates to `Z s` at step `n + 1` and `Z t` at step `2 * n + 1`. -/
private lemma simpleHolding_split_grid_eq {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    {s t : ℝ≥0} (hst : s ≤ t) :
    let γ : ℕ → ℝ≥0 := fun j ↦
      if j ≤ n then min (τ j) s
      else if j ≤ 2 * n + 1 then min (max (τ (j - (n + 1))) s) t
      else t
    let θ : ℕ → Ω → ℝ := fun j ω ↦
      if _ : j < n then (if τ j ≤ s then a j ω else 0)
      else if _ : n + 1 ≤ j ∧ j < 2 * n + 1 then
        (if τ (j - (n + 1)) ≤ t then a (j - (n + 1)) ω else 0)
      else 0
    let Z : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (simpleGains τ n a W u ω -
      (1 / 2) * itoQuadVar (simpleHolding τ n a) u ω)
    gridExponential γ θ W (n + 1) = Z s ∧ gridExponential γ θ W (2 * n + 1) = Z t := by
  intro γ θ Z
  have hZ_eq (u : ℝ≥0) (ω : Ω) :
      Z u ω = Real.exp (∑ j ∈ range n,
        (a j ω * (W (min (τ (j + 1)) u) ω - W (min (τ j) u) ω) -
          a j ω ^ 2 * ((min (τ (j + 1)) u : ℝ) - (min (τ j) u : ℝ)) / 2)) := by
    dsimp only [Z]
    rw [itoQuadVar_apply, nnvolume_def, setIntegral_sq_simpleHolding hτ a u ω,
      simpleGains_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · ext ω
    rw [gridExponential_def, sum_range_succ, hZ_eq]
    have hθn : θ n ω = 0 := by simp [θ]
    simp only [hθn, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_self, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n := mem_range.mp hj
    have hγj : γ j = min (τ j) s := by simp [γ, hj'.le]
    have hγj1 : γ (j + 1) = min (τ (j + 1)) s := by simp [γ, show j + 1 ≤ n by omega]
    rw [hγj, hγj1]
    by_cases hjs : τ j ≤ s
    · have hθj : θ j ω = a j ω := by simp [θ, hj', hjs]
      rw [hθj]; simp [NNReal.coe_min]
    · have hθj : θ j ω = 0 := by simp [θ, hj', hjs]
      have hsj : s ≤ τ j := le_of_not_ge hjs
      have hsj1 : s ≤ τ (j + 1) :=
        hsj.trans (hτ (mem_Iic.mpr hj'.le) (mem_Iic.mpr (by omega)) (Nat.le_succ j))
      rw [hθj, min_eq_right hsj, min_eq_right hsj1,
        min_eq_right (NNReal.coe_le_coe.mpr hsj), min_eq_right (NNReal.coe_le_coe.mpr hsj1)]
      ring
  · ext ω
    rw [gridExponential_def, hZ_eq]
    congr 1
    rw [show 2 * n + 1 = (n + 1) + n by omega, sum_range_add, sum_range_succ]
    have hθn : θ n ω = 0 := by simp [θ]
    simp only [hθn, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_self, add_zero, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := mem_range.mp hk
    have hstep : τ k ≤ τ (k + 1) :=
      hτ (mem_Iic.mpr hk'.le) (mem_Iic.mpr (by omega)) (Nat.le_succ k)
    have hγk : γ k = min (τ k) s := by simp [γ, hk'.le]
    have hγk1 : γ (k + 1) = min (τ (k + 1)) s := by simp [γ, show k + 1 ≤ n by omega]
    have hγnk : γ (n + 1 + k) = min (max (τ k) s) t := by
      simp [γ, show ¬ n + 1 + k ≤ n by omega, show n + 1 + k ≤ 2 * n + 1 by omega]
    have hγnk1 : γ (n + 1 + k + 1) = min (max (τ (k + 1)) s) t := by
      simp [γ, show ¬ n + 1 + k + 1 ≤ n by omega, show n + 1 + k + 1 ≤ 2 * n + 1 by omega,
        show n + 1 + k + 1 - (n + 1) = k + 1 by omega]
    rw [hγk, hγk1, hγnk, hγnk1]
    have hθ2_eq : θ (n + 1 + k) ω = if τ k ≤ t then a k ω else 0 := by
      have hnot : ¬ n + 1 + k < n := by omega
      have hcond : n + 1 ≤ n + 1 + k ∧ n + 1 + k < 2 * n + 1 := by omega
      simp only [θ, hnot, hcond, and_self, ↓reduceDIte, add_tsub_cancel_left]
    have hθ1_eq : θ k ω = if τ k ≤ s then a k ω else 0 := by simp [θ, hk']
    rw [hθ1_eq, hθ2_eq]
    by_cases h1 : τ (k + 1) ≤ s
    · have hk_s : τ k ≤ s := hstep.trans h1
      have hk_t : τ k ≤ t := hk_s.trans hst
      have hk1_t : τ (k + 1) ≤ t := h1.trans hst
      rw [ite_eq_left hk_s, ite_eq_left hk_t, min_eq_left hk_s, min_eq_left h1, max_eq_right hk_s,
        max_eq_right h1, min_eq_left hst, min_eq_left hk_t, min_eq_left hk1_t,
        min_eq_left (NNReal.coe_le_coe.mpr hk_t), min_eq_left (NNReal.coe_le_coe.mpr hk1_t)]
      ring
    · push Not at h1
      by_cases h2 : τ k ≤ s
      · have hk_t : τ k ≤ t := h2.trans hst
        rw [ite_eq_left h2, ite_eq_left hk_t, min_eq_left h2, min_eq_right h1.le, max_eq_right h2,
          min_eq_left hst, max_eq_left h1.le, min_eq_left hk_t,
          min_eq_left (NNReal.coe_le_coe.mpr hk_t), NNReal.coe_min]
        ring
      · push Not at h2
        rw [ite_eq_right (not_le_of_gt h2), min_eq_right h2.le, min_eq_right h1.le,
          max_eq_left h2.le, max_eq_left h1.le]
        by_cases h3 : τ k ≤ t
        · rw [ite_eq_left h3, min_eq_left h3,
            min_eq_left (NNReal.coe_le_coe.mpr h3), NNReal.coe_min]
          ring
        · push Not at h3
          have h4 : t ≤ τ (k + 1) := h3.le.trans hstep
          rw [ite_eq_right (not_le_of_gt h3), min_eq_right h3.le, min_eq_right h4,
            min_eq_right (NNReal.coe_le_coe.mpr h3.le), min_eq_right (NNReal.coe_le_coe.mpr h4)]
          ring

/-- Martingale set-integral identity, unit expectation, and uniform `L²` bound for the stochastic
exponential of a bounded `simpleHolding`, derived directly from
`TauCeti.Probability.gridExponential` via a `(2 * n + 1)`-step split grid. -/
private lemma simpleHolding_exp_grid_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ}
    (hK0 : 0 ≤ K) (hτ0 : τ 0 = 0) (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∀ ω, |a j ω| ≤ K) {s t : ℝ≥0} (hst : s ≤ t) :
    let Z : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (simpleGains τ n a W u ω -
      (1 / 2) * itoQuadVar (simpleHolding τ n a) u ω)
    (∀ A, MeasurableSet[ℱ s] A → ∫ ω in A, Z t ω ∂P = ∫ ω in A, Z s ω ∂P) ∧
      (∫ ω, Z t ω ∂P = 1) ∧
      MemLp (Z t) 2 P ∧
      (∫ ω, (Z t ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (t : ℝ))) := by
  intro Z
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let γ : ℕ → ℝ≥0 := fun j ↦
    if j ≤ n then min (τ j) s
    else if j ≤ 2 * n + 1 then min (max (τ (j - (n + 1))) s) t
    else t
  let θ : ℕ → Ω → ℝ := fun j ω ↦
    if _ : j < n then (if τ j ≤ s then a j ω else 0)
    else if _ : n + 1 ≤ j ∧ j < 2 * n + 1 then
      (if τ (j - (n + 1)) ≤ t then a (j - (n + 1)) ω else 0)
    else 0
  have hγ_mono : Monotone γ := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    dsimp only [γ]
    by_cases h1 : j < n
    · rw [ite_eq_left h1.le, ite_eq_left (by omega : j + 1 ≤ n)]
      exact min_le_min_right s (hτ (mem_Iic.mpr h1.le) (mem_Iic.mpr (by omega)) (Nat.le_succ j))
    · by_cases h2 : j = n
      · subst h2
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self, hτ0]
        exact (min_le_right _ _).trans (le_min (le_max_right _ _) hst)
      · by_cases h3 : j < 2 * n + 1
        · rw [ite_eq_right (by omega), ite_eq_left h3.le, ite_eq_right (by omega),
            ite_eq_left (by omega)]
          have hk : j - (n + 1) ≤ n := by omega
          have hk1 : j + 1 - (n + 1) ≤ n := by omega
          have hsub : j - (n + 1) ≤ j + 1 - (n + 1) := by omega
          exact min_le_min_right t
            (max_le_max_right s (hτ (mem_Iic.mpr hk) (mem_Iic.mpr hk1) hsub))
        · by_cases h4 : j = 2 * n + 1
          · subst h4
            rw [ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega),
              ite_eq_right (by omega)]
            exact min_le_right _ _
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]
  have hθ_meas : ∀ j, Measurable[ℱ (γ j)] (θ j) := by
    intro j
    by_cases h1 : j < n
    · have hγj : γ j = min (τ j) s := by simp [γ, h1.le]
      rw [hγj]
      by_cases hjs : τ j ≤ s
      · rw [min_eq_left hjs]
        have : θ j = a j := by ext ω; simp [θ, h1, hjs]
        rw [this]; exact (ha j h1).measurable
      · have : θ j = 0 := by ext ω; simp [θ, h1, hjs]
        rw [this]; exact measurable_const
    · by_cases h2 : n + 1 ≤ j ∧ j < 2 * n + 1
      · have hγj : γ j = min (max (τ (j - (n + 1))) s) t := by
          simp [γ, show ¬ j ≤ n by omega, h2.2.le]
        rw [hγj]
        by_cases hjt : τ (j - (n + 1)) ≤ t
        · have : θ j = a (j - (n + 1)) := by
            ext ω; simp only [θ, h1, h2, hjt, and_self, ↓reduceDIte, ↓reduceIte]
          rw [this]
          exact (ha (j - (n + 1)) (by omega)).measurable.mono
            (ℱ.mono (le_min (le_max_left _ _) hjt)) le_rfl
        · have : θ j = 0 := by
            ext ω; simp only [θ, h1, h2, hjt, and_self, ↓reduceDIte, ↓reduceIte, Pi.zero_apply]
          rw [this]; exact measurable_const
      · have : θ j = 0 := by
          ext ω; simp only [θ, h1, h2, ↓reduceDIte, Pi.zero_apply]
        rw [this]; exact measurable_const
  have hθ_bdd : ∀ j, ∀ᵐ ω ∂P, |θ j ω| ≤ K := fun j ↦ .of_forall fun ω ↦ by
    dsimp only [θ]
    split_ifs with h1 hjs h2 hjt
    · exact hb j h1 ω
    · simpa using hK0
    · exact hb (j - (n + 1)) (by omega) ω
    · simpa using hK0
    · simpa using hK0
  obtain ⟨hgrid_s, hgrid_t⟩ := simpleHolding_split_grid_eq (W := W) (a := a) hτ hst
  have hgrid_s' : gridExponential γ θ W (n + 1) = Z s := hgrid_s
  have hgrid_t' : gridExponential γ θ W (2 * n + 1) = Z t := hgrid_t
  have hγ_s : γ (n + 1) = s := by
    simp [γ, show ¬ n + 1 ≤ n by omega, show n + 1 ≤ 2 * n + 1 by omega, hτ0, hst]
  have hγ_0 : γ 0 = 0 := by simp [γ, hτ0]
  have hγ_end : γ (2 * n + 1) ≤ t := by
    simp only [γ, show ¬ 2 * n + 1 ≤ n by omega, le_rfl, ↓reduceIte]; exact min_le_right _ _
  refine ⟨fun A hA ↦ ?_, ?_, ?_, ?_⟩
  · have hmart := hW.martingale_gridExponential hγ_mono hθ_meas hθ_bdd
    have heq := hmart.setIntegral_eq (by omega : n + 1 ≤ 2 * n + 1)
      ((ℱ.measurableSet_comp_iff hγ_mono (n + 1)).mpr (hγ_s.symm ▸ hA))
    simpa only [hgrid_s', hgrid_t'] using heq.symm
  · simpa only [hgrid_t'] using hW.integral_gridExponential hγ_mono hθ_meas hθ_bdd (2 * n + 1)
  · simpa only [hgrid_t'] using hW.memLp_two_gridExponential hγ_mono hθ_meas hθ_bdd (2 * n + 1)
  · have hsq := hW.integral_sq_gridExponential_le hγ_mono hθ_meas hθ_bdd (2 * n + 1)
    rw [hgrid_t', hγ_0, NNReal.coe_zero, sub_zero] at hsq
    exact hsq.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hγ_end) (sq_nonneg K)))

/-- Pointwise clamping commutes with `simpleHolding` on any monotone partition. -/
private lemma simpleHolding_clamp_eq {Ω : Type*} {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ}
    (hK0 : 0 ≤ K) (hτ_mono : MonotoneOn τ (Set.Iic n)) (s : ℝ≥0) (ω : Ω) :
    simpleHolding τ n (fun j ω' ↦ max (-K) (min K (a j ω'))) s ω =
      max (-K) (min K (simpleHolding τ n a s ω)) := by
  by_cases hex : ∃ j ∈ range n, s ∈ Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, hsj⟩ := hex
    have huniq (b : ℕ → Ω → ℝ) : simpleHolding τ n b s ω = b j ω := by
      rw [simpleHolding_def, Finset.sum_eq_single j]
      · exact indicator_of_mem hsj _
      · intro k hk hkj
        refine indicator_of_notMem (fun hsk ↦ ?_) _
        have hj' := mem_range.mp hj
        have hk' := mem_range.mp hk
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · exact (hsj.1.trans_le hsk.2).not_ge
            (hτ_mono (mem_Iic.mpr (by omega)) (mem_Iic.mpr hj'.le) (by omega))
        · exact (hsk.1.trans_le hsj.2).not_ge
            (hτ_mono (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk'.le) (by omega))
      · intro h; exact absurd hj h
    rw [huniq (fun j ω' ↦ max (-K) (min K (a j ω'))), huniq a]
  · push Not at hex
    have hzero (b : ℕ → Ω → ℝ) : simpleHolding τ n b s ω = 0 := by
      rw [simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hex j hj) _
    rw [hzero (fun j ω' ↦ max (-K) (min K (a j ω'))), hzero a, min_eq_right hK0,
      max_eq_right (neg_nonpos.mpr hK0)]

end PrivateHelpers

namespace ProbabilityTheory

/-- Every uniformly bounded strongly predictable process admits a sequence of `[-K, K]`-bounded
simple holdings converging to it in `L²((timeMeasure T).prod P)` for every horizon `T : ℝ≥0`. -/
theorem exists_seq_simpleHolding_bdd_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ m, τ m 0 = 0) ∧ (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) ∧
      (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) ∧
      (∀ m j, j < n m → ∀ ω, |a m j ω| ≤ K) ∧
      ∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb p.1 p.2)⟩
  obtain ⟨n, τ, a, -, hτ0, hτ_strict, ha, -, herr⟩ := hH_bi.exists_seq_simpleHolding_tendsto_eLpNorm
  let a' : ℕ → ℕ → Ω → ℝ := fun m j ω ↦ max (-K) (min K (a m j ω))
  have ha'_sm (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (a' m j) :=
    (measurable_const.sup (measurable_const.inf (ha m j hj).measurable)).stronglyMeasurable
  have ha'_bdd (m j : ℕ) (_ : j < n m) (ω : Ω) : |a' m j ω| ≤ K := (abs_clamp_le hK0).1
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (n m)) := (hτ_strict m).monotoneOn
  have ha'_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (a' m)) :=
    brownianIntegrable_simpleHolding (P := P) (ha'_sm m)
      (fun j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω))
  refine ⟨n, τ, a', hτ0, hτ_mono, ha'_sm, ha'_bdd, fun T ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr T)
    (fun _ ↦ bot_le) fun m ↦ eLpNorm_mono_eNorm
      (((ha'_bi m).memLp_timeMeasure T).aestronglyMeasurable.sub
        (hH_bi.memLp_timeMeasure T).aestronglyMeasurable) fun p ↦ ?_
  rw [simpleHolding_clamp_eq hK0 (hτ_mono m) p.1 p.2]
  simpa only [Real.eNorm_eq_ofReal_abs] using
    ENNReal.ofReal_le_ofReal (abs_clamp_sub_le hK0 (hHb p.1 p.2))

end ProbabilityTheory

/-! ### Doléans–Dade exponential definitions and algebraic calculus -/

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The continuous **Doléans–Dade stochastic exponential** associated with a pair `(M, A)`:
`doleansDadeExp M A t ω = Real.exp (M t ω - (1 / 2) * A t ω)`. -/
def doleansDadeExp (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (M t ω - (1 / 2) * A t ω)

/-- Function-level unfolding lemma for `ProbabilityTheory.doleansDadeExp`. -/
theorem doleansDadeExp_def (M A : ℝ≥0 → Ω → ℝ) :
    doleansDadeExp M A = fun t ω ↦ Real.exp (M t ω - (1 / 2) * A t ω) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.doleansDadeExp`. -/
@[simp, grind =]
theorem doleansDadeExp_apply (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    doleansDadeExp M A t ω = Real.exp (M t ω - (1 / 2) * A t ω) := by rfl

/-- `doleansDadeExp` is strictly positive everywhere. -/
theorem doleansDadeExp_pos (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < doleansDadeExp M A t ω := Real.exp_pos _

/-- `doleansDadeExp` is nonnegative everywhere. -/
theorem doleansDadeExp_nonneg (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ doleansDadeExp M A t ω := (doleansDadeExp_pos M A t ω).le

/-- The Doléans–Dade exponential of `(0, 0)` is identically `1`. -/
@[simp]
theorem doleansDadeExp_zero : doleansDadeExp (0 : ℝ≥0 → Ω → ℝ) 0 = 1 := by
  ext t ω; simp

/-- Stopping commutes pointwise with `doleansDadeExp`. -/
@[simp, grind =]
theorem stoppedProcess_doleansDadeExp (M A : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (doleansDadeExp M A) τ =
      doleansDadeExp (stoppedProcess M τ) (stoppedProcess A τ) := by
  ext t ω; simp [stoppedProcess, doleansDadeExp_apply]

end ProbabilityTheory

/-! ### Brownian stochastic exponential: calculus, martingales, and Novikov's criterion -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H K : ℝ≥0 → Ω → ℝ}

/-- The **Brownian Doléans–Dade stochastic exponential** of `H` driven by `W`:
`hW.stochasticExp H t ω = exp (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω)`. -/
def stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  doleansDadeExp (hW.localItoIntegral H) (itoQuadVar H)

/-- Function-level unfolding lemma for `IsFilteredPreBrownianReal.stochasticExp`. -/
theorem stochasticExp_def (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) :
    hW.stochasticExp H = doleansDadeExp (hW.localItoIntegral H) (itoQuadVar H) := by rfl

/-- Pointwise evaluation formula for `IsFilteredPreBrownianReal.stochasticExp`. -/
@[simp, grind =]
theorem stochasticExp_apply (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    hW.stochasticExp H t ω = Real.exp (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω) := by
  rfl

/-- `hW.stochasticExp H` is strictly positive everywhere. -/
theorem stochasticExp_pos (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 < hW.stochasticExp H t ω :=
  doleansDadeExp_pos _ _ t ω

/-- `hW.stochasticExp H` is nonnegative everywhere. -/
theorem stochasticExp_nonneg (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ hW.stochasticExp H t ω :=
  (hW.stochasticExp_pos H t ω).le

/-- `hW.stochasticExp H` is strongly predictable on any raw filtration `ℱ` whenever `H` is. -/
theorem isStronglyPredictable_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : IsStronglyPredictable ℱ H) : IsStronglyPredictable ℱ (hW.stochasticExp H) :=
  Real.continuous_exp.comp_stronglyMeasurable <|
    (hW.isStronglyPredictable_localItoIntegral H).sub
      ((isStronglyPredictable_itoQuadVar hH).const_mul (1 / 2))

/-- `hW.stochasticExp H` is strongly adapted on `ℱ` whenever `H` is strongly predictable. -/
theorem stronglyAdapted_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : IsStronglyPredictable ℱ H) : StronglyAdapted ℱ (hW.stochasticExp H) :=
  (hW.isStronglyPredictable_stochasticExp hH).stronglyAdapted

/-- Sample paths of `hW.stochasticExp H` are `P`-a.s. continuous for
`H ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem ae_continuous_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.stochasticExp H t ω) := by
  filter_upwards [hW.ae_continuous_localItoIntegral hc hH, ae_continuous_itoQuadVar hH]
    with ω hI hQ
  exact Real.continuous_exp.comp (hI.sub (continuous_const.mul hQ))

/-- `hW.stochasticExp H 0 = 1` `P`-almost surely. -/
theorem stochasticExp_zero_time_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.stochasticExp H 0 =ᵐ[P] 1 := by
  filter_upwards [hW.localItoIntegral_zero_time_ae_eq hc hH] with ω h0
  simp [stochasticExp_apply, h0]

/-- The stochastic exponential of `0` is `P`-indistinguishable from `1`. -/
theorem stochasticExp_zero_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.stochasticExp 0 ≡ᵐ[P] 1 :=
  (hW.localItoIntegral_zero_indist hc).mono fun ω hω t ↦ by simp [stochasticExp_apply, hω t]

/-- On a constant integrand `c`, `hW.stochasticExp` agrees up to `P`-indistinguishability with
`TauCeti.Probability.exponentialMartingale c W`. -/
theorem stochasticExp_const_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) :
    hW.stochasticExp (fun _ _ ↦ c) ≡ᵐ[P] exponentialMartingale c W := by
  have hconst := hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ c) stronglyMeasurable_const
  filter_upwards [hconst, hW.eval_zero_ae_eq_zero] with ω hω hW0 t
  have hqv : itoQuadVar (fun _ _ ↦ c) t ω = c ^ 2 * (t : ℝ) := by
    rw [itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal, mul_comm]
  rw [stochasticExp_apply, hω t, hqv, exponentialMartingale_def, hW0, sub_zero]
  congr 1; ring

/-- Stopping `itoQuadVar H` at any `ℱ`-stopping time `τ` is `P`-indistinguishable from
`itoQuadVar (H · 1_{⟦0, τ⟧})`. -/
theorem stoppedProcess_itoQuadVar_indist (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} :
    stoppedProcess (itoQuadVar H) τ ≡ᵐ[P]
      itoQuadVar (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  filter_upwards [hH.ae_integrableOn_sq] with ω hsq t
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle, itoQuadVar_apply, itoQuadVar_apply]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hle)]
  · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ hlt) (not_lt_of_ge le_top)
    | coe u =>
      have hut : u < t := WithTop.coe_lt_coe.mp (hτ ▸ hlt)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        itoQuadVar_apply, itoQuadVar_apply]
      have hdisj : Disjoint (Ioc 0 u) (Ioc u t) :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
      have hunion : Ioc 0 u ∪ Ioc u t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc zero_le hut.le
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        ((hsq t).mono_set (Ioc_subset_Ioc_right hut.le) |>.congr_fun (fun s hs ↦ by
          rw [ite_eq_left (hτ ▸ WithTop.coe_le_coe.mpr hs.2)]) measurableSet_Ioc)
        ((integrableOn_zero (μ := nnvolume)).congr_fun (fun s hs ↦ by
          rw [ite_eq_right (hτ ▸ not_le_of_gt (WithTop.coe_lt_coe.mpr hs.1))]; simp)
          measurableSet_Ioc)]
      have h1 : ∫ s in Ioc 0 u,
          (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2 ∂nnvolume =
          ∫ s in Ioc 0 u, (H s ω) ^ 2 ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [ite_eq_left (hτ ▸ WithTop.coe_le_coe.mpr hs.2)]
      have h2 : ∫ s in Ioc u t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2 ∂nnvolume = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          rw [ite_eq_right (hτ ▸ not_le_of_gt (WithTop.coe_lt_coe.mpr hs.1))]; simp, integral_zero]
      rw [h1, h2, add_zero]

/-- **Stopping-time commutation of `stochasticExp`**: stopping `hW.stochasticExp H` at any
`ℱ`-stopping time `τ` is `P`-indistinguishable from `hW.stochasticExp (H · 1_{⟦0, τ⟧})`. -/
theorem stoppedProcess_stochasticExp_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (hW.stochasticExp H) τ ≡ᵐ[P]
      hW.stochasticExp (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  filter_upwards [hW.stoppedProcess_localItoIntegral_indist hc hH hτ,
    stoppedProcess_itoQuadVar_indist (τ := τ) hH] with ω hI hQ t
  rw [stochasticExp_def, stoppedProcess_doleansDadeExp, doleansDadeExp_apply,
    stochasticExp_apply, hI t, hQ t]

/-- **Yor's multiplicative identity** for Brownian Doléans–Dade stochastic exponentials. -/
theorem stochasticExp_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hK : LocallyBrownianIntegrable ℱ P K) :
    (fun t ω ↦ hW.stochasticExp H t ω * hW.stochasticExp K t ω) ≡ᵐ[P]
      fun t ω ↦ hW.stochasticExp (H + K) t ω * Real.exp (itoCovariation H K t ω) := by
  filter_upwards [hW.localItoIntegral_add_indist hc hH hK, hH.ae_integrableOn_sq,
    hK.ae_integrableOn_sq, hH.ae_integrableOn_mul hK] with ω hadd hHsq hKsq hHK t
  have hq : itoQuadVar (H + K) t ω =
      itoQuadVar H t ω + 2 * itoCovariation H K t ω + itoQuadVar K t ω := by
    simp only [itoQuadVar_apply, itoCovariation_apply, Pi.add_apply]
    have h12 : IntegrableOn (fun s ↦ (H s ω) ^ 2 + 2 * (H s ω * K s ω)) (Ioc 0 t) nnvolume :=
      (hHsq t).add ((hHK t).const_mul 2)
    calc ∫ s in Ioc 0 t, (H s ω + K s ω) ^ 2 ∂nnvolume
        = ∫ s in Ioc 0 t, ((H s ω) ^ 2 + 2 * (H s ω * K s ω)) + (K s ω) ^ 2 ∂nnvolume :=
          integral_congr_ae (.of_forall fun s ↦ by ring)
      _ = (∫ s in Ioc 0 t, (H s ω) ^ 2 + 2 * (H s ω * K s ω) ∂nnvolume) +
            ∫ s in Ioc 0 t, (K s ω) ^ 2 ∂nnvolume := integral_add h12 (hKsq t)
      _ = (∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) +
            2 * (∫ s in Ioc 0 t, H s ω * K s ω ∂nnvolume) +
            ∫ s in Ioc 0 t, (K s ω) ^ 2 ∂nnvolume := by
          rw [integral_add (hHsq t) ((hHK t).const_mul 2), integral_const_mul]
  rw [stochasticExp_apply, stochasticExp_apply, stochasticExp_apply, ← Real.exp_add,
    ← Real.exp_add, hadd t, Pi.add_apply, Pi.add_apply, hq]
  congr 1; ring

/-- **Real power identity** for Brownian Doléans–Dade stochastic exponentials. -/
theorem stochasticExp_rpow_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) (q : ℝ) :
    (fun t ω ↦ (hW.stochasticExp H t ω) ^ q) ≡ᵐ[P]
      fun t ω ↦ hW.stochasticExp (fun s ω' ↦ q * H s ω') t ω *
        Real.exp ((q * (q - 1) / 2) * itoQuadVar H t ω) := by
  filter_upwards [hW.localItoIntegral_const_mul_indist hc q hH] with ω hmul t
  rw [stochasticExp_apply, stochasticExp_apply, ← Real.exp_mul, ← Real.exp_add, hmul t,
    itoQuadVar_const_mul]
  congr 1; ring

/-- **Uniformly bounded predictable integrand**: `hW.stochasticExp H` is a true `L²`-martingale
satisfying `∫ (Z_t)^2 ≤ exp (K^2 t)` and `∫ Z_t = 1`. -/
theorem martingale_stochasticExp_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH_pred : IsStronglyPredictable ℱ H)
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    Martingale (hW.stochasticExp H) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, hW.stochasticExp H t ω ∂P = 1) ∧
      (∀ t : ℝ≥0, ∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (t : ℝ))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb p.1 p.2)⟩
  obtain ⟨n, τ, a', hτ0, hτ_mono, ha'_sm, ha'_bdd, herr'⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P) hH_pred hK0 hHb
  have ha'_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (a' m)) :=
    brownianIntegrable_simpleHolding (P := P) (ha'_sm m)
      (fun j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω))
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun m u ω ↦ Real.exp
    (simpleGains (τ m) (n m) (a' m) W u ω -
      (1 / 2) * itoQuadVar (simpleHolding (τ m) (n m) (a' m)) u ω)
  have hZ_meas (m : ℕ) (u : ℝ≥0) : AEStronglyMeasurable (Z m u) P := by
    have hG := (hW.memLp_simpleGains (hτ_mono m) (ha'_sm m)
      (fun j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω)) u)
      |>.aestronglyMeasurable
    have hQ : AEStronglyMeasurable
        (fun ω ↦ itoQuadVar (simpleHolding (τ m) (n m) (a' m)) u ω) P := by
      have hm := (ha'_bi m).memLp_timeMeasure u
      exact hm.integrable_sq.integral_prod_right.aestronglyMeasurable.congr
        (.of_forall fun ω ↦ by
          dsimp only; rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]; rfl)
    exact Real.continuous_exp.comp_aestronglyMeasurable (hG.sub (hQ.const_mul (1 / 2)))
  have hZ_conv (u : ℝ≥0) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ Z (φ k) u ω) atTop (𝓝 (hW.stochasticExp H u ω)) := by
    have hG_L2 : Tendsto (fun m ↦ eLpNorm
        (simpleGains (τ m) (n m) (a' m) W u - hW.itoIntegral H u) 2 P) atTop (𝓝 0) :=
      (hW.isBrownianItoIntegral_itoIntegral hc hH_bi).tendsto_simpleGains u n τ a' hτ_mono ha'_sm
        (fun m j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω)) (herr' u)
    have hG_meas : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (a' m) W u) atTop
        (hW.itoIntegral H u) :=
      tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hG_L2
    have hQ_meas : TendstoInMeasure P
        (fun m ω ↦ itoQuadVar (simpleHolding (τ m) (n m) (a' m)) u ω) atTop
        (fun ω ↦ itoQuadVar H u ω) :=
      tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun m ↦ (ha'_bi m).memLp_timeMeasure u) (hH_bi.memLp_timeMeasure u) (herr' u)
    obtain ⟨φ₁, hφ₁, hG_ae⟩ := hG_meas.exists_seq_tendsto_ae
    obtain ⟨φ₂, hφ₂, hQ_ae⟩ := (hQ_meas.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
    filter_upwards [hG_ae, hQ_ae, (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval u]
      with ω hGω hQω heq
    rw [stochasticExp_apply, heq]
    exact (Real.continuous_exp.tendsto _).comp
      ((hGω.comp hφ₂.tendsto_atTop).sub (tendsto_const_nhds.mul hQω))
  have hpair (s t : ℝ≥0) (hst : s ≤ t) :
      Integrable (hW.stochasticExp H t) P ∧
      (∀ A, MeasurableSet[ℱ s] A →
        ∫ ω in A, hW.stochasticExp H t ω ∂P = ∫ ω in A, hW.stochasticExp H s ω ∂P) ∧
      (∫ ω, hW.stochasticExp H t ω ∂P = 1) ∧
      (∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (t : ℝ))) := by
    have hG_t_meas : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (a' m) W t) atTop
        (hW.itoIntegral H t) :=
      tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
        ((hW.isBrownianItoIntegral_itoIntegral hc hH_bi).tendsto_simpleGains t n τ a' hτ_mono ha'_sm
          (fun m j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
            (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω)) (herr' t))
    have hQ_t_meas : TendstoInMeasure P
        (fun m ω ↦ itoQuadVar (simpleHolding (τ m) (n m) (a' m)) t ω) atTop
        (fun ω ↦ itoQuadVar H t ω) :=
      tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun m ↦ (ha'_bi m).memLp_timeMeasure t) (hH_bi.memLp_timeMeasure t) (herr' t)
    obtain ⟨φ₀, hφ₀, hs_ae⟩ := hZ_conv s
    obtain ⟨φ₁, hφ₁, hGt_ae⟩ := (hG_t_meas.comp hφ₀.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨φ₂, hφ₂, hQt_ae⟩ :=
      ((hQ_t_meas.comp hφ₀.tendsto_atTop).comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    let ψ : ℕ → ℕ := φ₀ ∘ φ₁ ∘ φ₂
    have ht_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z (ψ k) t ω) atTop (𝓝 (hW.stochasticExp H t ω)) := by
      filter_upwards [hGt_ae, hQt_ae,
        (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval t] with ω hGω hQω heq
      rw [stochasticExp_apply, heq]
      exact (Real.continuous_exp.tendsto _).comp
        ((hGω.comp hφ₂.tendsto_atTop).sub (tendsto_const_nhds.mul hQω))
    have hs_ae' : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z (ψ k) s ω) atTop (𝓝 (hW.stochasticExp H s ω)) :=
      hs_ae.mono fun ω hω ↦ hω.comp (hφ₁.comp hφ₂).tendsto_atTop
    have hL2_bd (u : ℝ≥0) (k : ℕ) :
        ∫⁻ ω, ‖Z (ψ k) u ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ))) := by
      have hprops := simpleHolding_exp_grid_props hW hK0 (hτ0 (ψ k)) (hτ_mono (ψ k))
        (ha'_sm (ψ k)) (ha'_bdd (ψ k)) (le_refl u)
      have hsq_int : Integrable (fun ω ↦ (Z (ψ k) u ω) ^ 2) P := hprops.2.2.1.integrable_sq
      have hcongr : (∫⁻ ω, ‖Z (ψ k) u ω‖ₑ ^ (2 : ℝ) ∂P) =
          ∫⁻ ω, ENNReal.ofReal ((Z (ψ k) u ω) ^ 2) ∂P := lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.rpow_two,
          ENNReal.ofReal_pow (Real.exp_pos _).le 2]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hprops.2.2.2
    obtain ⟨ht_int, ht_rpow, ht_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
      (one_lt_two) ENNReal.ofReal_ne_top (fun k ↦ hZ_meas (ψ k) t) (hL2_bd t) ht_ae
    obtain ⟨_, _, hs_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
      (one_lt_two) ENNReal.ofReal_ne_top (fun k ↦ hZ_meas (ψ k) s) (hL2_bd s) hs_ae'
    refine ⟨ht_int, fun A hA ↦ ?_, ?_, ?_⟩
    · refine tendsto_nhds_unique (ht_set A) ((hs_set A).congr fun k ↦ ?_)
      exact ((simpleHolding_exp_grid_props hW hK0 (hτ0 (ψ k)) (hτ_mono (ψ k))
        (ha'_sm (ψ k)) (ha'_bdd (ψ k)) hst).1 A hA).symm
    · have h1 := ht_set univ
      simp only [setIntegral_univ] at h1
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k ↦
        ((simpleHolding_exp_grid_props hW hK0 (hτ0 (ψ k)) (hτ_mono (ψ k))
          (ha'_sm (ψ k)) (ha'_bdd (ψ k)) hst).2.1).symm)
    · have hsq_int : Integrable (fun ω ↦ (hW.stochasticExp H t ω) ^ 2) P := by
        refine ⟨(ht_int.aestronglyMeasurable.pow 2), hasFiniteIntegral_iff_eNorm.mpr ?_⟩
        refine (lintegral_congr fun ω ↦ ?_).trans_lt (ht_rpow.trans_lt ENNReal.ofReal_lt_top)
        rw [eNorm_pow, ENNReal.rpow_two]
      have hof : ENNReal.ofReal (∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P) ≤
          ENNReal.ofReal (Real.exp (K ^ 2 * (t : ℝ))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
        refine (lintegral_congr fun ω ↦ ?_).trans_le ht_rpow
        rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg H t ω), ENNReal.rpow_two,
          ENNReal.ofReal_pow (hW.stochasticExp_nonneg H t ω) 2]
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hof
  refine ⟨⟨hW.stronglyAdapted_stochasticExp hH_pred, fun s t hst ↦ ?_⟩,
    fun t ↦ (hpair t t le_rfl).2.2.1, fun t ↦ (hpair t t le_rfl).2.2.2⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hpair t t le_rfl).1
    (fun A _ _ ↦ (hpair s s le_rfl).1.integrableOn)
    (fun A hA _ ↦ ((hpair s t hst).2.1 A hA).symm)
    (hW.stronglyAdapted_stochasticExp hH_pred s).aestronglyMeasurable).symm

end TauCeti.Probability.IsFilteredPreBrownianReal

end
