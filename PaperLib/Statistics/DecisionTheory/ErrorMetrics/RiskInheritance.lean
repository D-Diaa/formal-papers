module

public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.SupervisedLoss
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Inheritance of Regularity Properties by Population Risk Functionals

Inheritance of lower semicontinuity, continuity, Lipschitz continuity, local Lipschitz
continuity, and Fréchet differentiability from supervised loss functions to their population risk
functionals $\mathcal{R}_{L, P}(f) = \int_{X \times Y} L(x, y, f(x))\, \mathrm{d}P(x, y)$
under Nemitski growth conditions (Steinwart and Christmann, 2008, Chapters 2.2 and 2.4):

1. **Lower semicontinuity (`PaperLib.Statistics.riskENNReal_le_liminf_of_tendstoInMeasure`)**:
   Fatou-based lower semicontinuity on $\mathcal{L}_0(P_X)$ under convergence in $P_X$-measure.
2. **Integrability and continuity (`PaperLib.Statistics.integrable_loss_of_memLp_top`,
   `PaperLib.Statistics.integrable_loss_of_memLp`, `PaperLib.Statistics.continuous_risk_Lp_top`,
   `PaperLib.Statistics.continuous_risk_Lp`)**: integrability and continuity of
   $\mathcal{R}_{L, P}$ on $L_\infty(P_X)$ for $P$-integrable Nemitski losses and on $L_p(P_X)$
   ($1 \le p < \infty$) for $P$-integrable Nemitski losses of order $p$.
3. **Lipschitz and Fréchet regularity (`PaperLib.Statistics.lipschitzWith_risk_Lp_top`,
   `PaperLib.Statistics.locallyLipschitz_risk_Lp_top`,
   `PaperLib.Statistics.hasFDerivAt_risk_Lp_top`)**: uniform and local Lipschitz continuity of
   $\mathcal{R}_{L, P}$ on $L_\infty(P_X)$, together with its bounded linear Fréchet derivative
   $g \mapsto \int g(x) L'(x, y, f_0(x))\,\mathrm{d}P(x,y)$.

## Main declarations

* `PaperLib.Statistics.riskENNReal_le_liminf_of_tendstoInMeasure`.
* `PaperLib.Statistics.integrable_loss_of_memLp_top`,
  `PaperLib.Statistics.integrable_loss_of_memLp`, `PaperLib.Statistics.continuous_risk_Lp_top`,
  `PaperLib.Statistics.continuous_risk_Lp`.
* `PaperLib.Statistics.lipschitzWith_risk_Lp_top`,
  `PaperLib.Statistics.locallyLipschitz_risk_Lp_top`,
  `PaperLib.Statistics.hasFDerivAt_risk_Lp_top`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Statistics

/-! ### 1. Lower semicontinuity, integrability, and continuity on L_p -/

section RiskInheritance

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Lower semicontinuity of extended population risk under convergence in `P_X`-measure. -/
theorem riskENNReal_le_liminf_of_tendstoInMeasure
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hcont : IsContinuousLoss L)
    (P : Measure (X × Y)) {f_seq : ℕ → X → ℝ} {f : X → ℝ}
    (hf_meas : ∀ n, Measurable (f_seq n))
    (htend : TendstoInMeasure (P.map Prod.fst) f_seq atTop f) :
    riskENNReal L P f ≤ atTop.liminf (fun n ↦ riskENNReal L P (f_seq n)) := by
  obtain ⟨ns, hns_lim, hns_atTop⟩ :=
    exists_seq_tendsto_liminf (f := atTop) (u := fun n ↦ riskENNReal L P (f_seq n))
  have htend_ns : TendstoInMeasure (P.map Prod.fst) (f_seq ∘ ns) atTop f :=
    htend.comp hns_atTop
  obtain ⟨ms, hms_mono, hms_ae⟩ := htend_ns.exists_seq_tendsto_ae
  have hms_ae_prod : ∀ᵐ p ∂P, Tendsto (fun j ↦ f_seq (ns (ms j)) p.1) atTop (𝓝 (f p.1)) :=
    ae_of_ae_map (p := fun x ↦ Tendsto (fun j ↦ f_seq (ns (ms j)) x) atTop (𝓝 (f x)))
      measurable_fst.aemeasurable hms_ae
  have hloss_ae : ∀ᵐ p ∂P,
      Tendsto (fun j ↦ ENNReal.ofReal (L p.1 p.2 (f_seq (ns (ms j)) p.1))) atTop
        (𝓝 (ENNReal.ofReal (L p.1 p.2 (f p.1)))) := by
    filter_upwards [hms_ae_prod] with p hp
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((isContinuousLoss_iff.mp hcont p.1 p.2).continuousAt.tendsto.comp hp)
  have hmeas_j : ∀ j,
      Measurable (fun p : X × Y ↦ ENNReal.ofReal (L p.1 p.2 (f_seq (ns (ms j)) p.1))) :=
    fun j ↦ ENNReal.measurable_ofReal.comp (hL.measurable_eval (hf_meas (ns (ms j))))
  have hfatou :
      riskENNReal L P f ≤ atTop.liminf (fun j ↦ riskENNReal L P (f_seq (ns (ms j)))) := by
    have hliminf_eq :
        (fun p : X × Y ↦ ENNReal.ofReal (L p.1 p.2 (f p.1))) =ᵐ[P]
          fun p : X × Y ↦
            atTop.liminf (fun j ↦ ENNReal.ofReal (L p.1 p.2 (f_seq (ns (ms j)) p.1))) := by
      filter_upwards [hloss_ae] with p hp
      exact hp.liminf_eq.symm
    simp only [riskENNReal_apply]
    calc ∫⁻ p : X × Y, ENNReal.ofReal (L p.1 p.2 (f p.1)) ∂P
        = ∫⁻ p : X × Y, atTop.liminf
            (fun j ↦ ENNReal.ofReal (L p.1 p.2 (f_seq (ns (ms j)) p.1))) ∂P :=
          lintegral_congr_ae hliminf_eq
      _ ≤ atTop.liminf
            (fun j ↦ ∫⁻ p : X × Y, ENNReal.ofReal (L p.1 p.2 (f_seq (ns (ms j)) p.1)) ∂P) :=
          lintegral_liminf_le hmeas_j
  have hsub_lim :
      Tendsto (fun j ↦ riskENNReal L P (f_seq (ns (ms j)))) atTop
        (𝓝 (atTop.liminf (fun n ↦ riskENNReal L P (f_seq n)))) :=
    hns_lim.comp hms_mono.tendsto_atTop
  rwa [hsub_lim.liminf_eq] at hfatou

private lemma ae_abs_le_eLpNorm_top_toReal
    {μ : Measure X} {f : X → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ∞ μ).toReal := by
  have hlt : eLpNorm f ∞ μ < ∞ := hf.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hle : ENNReal.ofReal |f x| ≤ eLpNormEssSup f μ := by
    simpa [Real.eNorm_eq_ofReal_abs] using hx
  have hle_r := (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
  rwa [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hle_r

private lemma ae_abs_sub_le_dist_Lp_top
    {μ : Measure X} (f g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, |f x - g x| ≤ dist f g := by
  have hcoe : (⇑(f - g) : X → ℝ) =ᵐ[μ] ⇑f - ⇑g := Lp.coeFn_sub f g
  have hlt : eLpNorm (⇑(f - g)) ∞ μ < ∞ := Lp.eLpNorm_lt_top (f - g)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (f - g))] at hlt
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑(f - g)) (μ := μ), hcoe] with x hx hcx
  have hsub : ⇑(f - g) x = f x - g x := by simpa [Pi.sub_apply] using hcx
  have hle : ENNReal.ofReal |f x - g x| ≤ eLpNormEssSup (⇑(f - g)) μ := by
    rw [← hsub, ← Real.eNorm_eq_ofReal_abs]
    exact hx
  have hle_r := (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (f - g)), ← Lp.norm_def,
    ← dist_zero_right (f - g), dist_eq_norm, sub_zero, ← dist_eq_norm] at hle_r
  exact hle_r

/-- Integrability of `L(x, y, f(x))` for `f ∈ L∞(P_X)` when `L` is `P`-integrable Nemitski. -/
theorem integrable_loss_of_memLp_top
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) {P : Measure (X × Y)}
    [IsFiniteMeasure P] (hnem : IsPIntegrableNemitskiLoss P L)
    {f : X → ℝ} (hf : MemLp f ∞ (P.map Prod.fst)) :
    Integrable (fun p : X × Y ↦ L p.1 p.2 (f p.1)) P := by
  rcases isPIntegrableNemitskiLoss_iff.mp hnem with ⟨b, h, _, hb_int, _, hh_mono, _, hbound⟩
  let C : ℝ := (eLpNorm f ∞ (P.map Prod.fst)).toReal
  have hae_p : ∀ᵐ p ∂P, |f p.1| ≤ C :=
    ae_of_ae_map (p := fun x ↦ |f x| ≤ C) measurable_fst.aemeasurable
      (ae_abs_le_eLpNorm_top_toReal hf)
  have hmeas : AEStronglyMeasurable (fun p : X × Y ↦ L p.1 p.2 (f p.1)) P :=
    (hL.aemeasurable_eval hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (hb_int.add (integrable_const (h C))) hmeas ?_
  filter_upwards [hae_p] with p hp
  rw [Real.norm_of_nonneg (hL.nonneg p.1 p.2 (f p.1))]
  have h1 : b (p.1, p.2) + h |f p.1| ≤ b (p.1, p.2) + h C :=
    add_le_add_right (hh_mono (abs_nonneg (f p.1)) ((abs_nonneg (f p.1)).trans hp) hp)
      (b (p.1, p.2))
  exact (hbound p.1 p.2 (f p.1)).trans h1

/-- Integrability of `L(x, y, f(x))` for `f ∈ Lp(P_X)` (`p ∈ [1, ∞)`) when `L` is a `P`-integrable
Nemitski loss of order `p`. -/
theorem integrable_loss_of_memLp
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) {P : Measure (X × Y)}
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hnem : IsNemitskiLossOfOrder P p.toReal L)
    {f : X → ℝ} (hf : MemLp f p (P.map Prod.fst)) :
    Integrable (fun q : X × Y ↦ L q.1 q.2 (f q.1)) P := by
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  rcases isNemitskiLossOfOrder_iff.mp hnem with ⟨_, b, lam, _, hb_int, _, _, hbound⟩
  have hmeas : AEStronglyMeasurable (fun q : X × Y ↦ L q.1 q.2 (f q.1)) P :=
    (hL.aemeasurable_eval hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hint_x : Integrable (fun x : X ↦ |f x| ^ p.toReal) (P.map Prod.fst) := by
    simpa [Real.norm_eq_abs] using hf.integrable_norm_rpow hp_zero hp_top
  have hint_p : Integrable (fun q : X × Y ↦ |f q.1| ^ p.toReal) P :=
    hint_x.comp_measurable measurable_fst
  refine Integrable.mono' (hb_int.add (hint_p.const_mul lam)) hmeas ?_
  filter_upwards with q
  rw [Real.norm_of_nonneg (hL.nonneg q.1 q.2 (f q.1))]
  exact hbound q.1 q.2 (f q.1)

private lemma tendsto_integral_of_ae_tendsto_of_le_dominating
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hG_meas : ∀ n, AEStronglyMeasurable (G n) μ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hF_nn : ∀ n, ∀ᵐ a ∂μ, 0 ≤ F n a)
    (hFG : ∀ n, ∀ᵐ a ∂μ, F n a ≤ G n a)
    (hF_tend : ∀ᵐ a ∂μ, Tendsto (fun n ↦ F n a) atTop (𝓝 (f a)))
    (hG_tend : ∀ᵐ a ∂μ, Tendsto (fun n ↦ G n a) atTop (𝓝 (g a)))
    (hG_int : ∀ n, Integrable (G n) μ)
    (hg_int : Integrable g μ)
    (hG_int_tend : Tendsto (fun n ↦ ∫ a, G n a ∂μ) atTop (𝓝 (∫ a, g a ∂μ))) :
    Tendsto (fun n ↦ ∫ a, F n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
  have hF_int : ∀ n, Integrable (F n) μ := fun n ↦ by
    refine Integrable.mono' (hG_int n) (hF_meas n) ?_
    filter_upwards [hF_nn n, hFG n] with a ha0 haG
    rw [Real.norm_of_nonneg ha0]
    exact haG
  have hf_nn : ∀ᵐ a ∂μ, 0 ≤ f a := by
    have hae : ∀ᵐ a ∂μ, ∀ n, 0 ≤ F n a := ae_all_iff.mpr hF_nn
    filter_upwards [hae, hF_tend] with a ha0 hat
    exact ge_of_tendsto hat (Filter.Eventually.of_forall ha0)
  have hfg : ∀ᵐ a ∂μ, f a ≤ g a := by
    have hae : ∀ᵐ a ∂μ, ∀ n, F n a ≤ G n a := ae_all_iff.mpr hFG
    filter_upwards [hae, hF_tend, hG_tend] with a haF haFt haGt
    exact le_of_tendsto_of_tendsto haFt haGt (Filter.Eventually.of_forall haF)
  have hf_int : Integrable f μ := by
    refine Integrable.mono' hg_int hf_meas ?_
    filter_upwards [hf_nn, hfg] with a ha0 hag
    rw [Real.norm_of_nonneg ha0]
    exact hag
  have h_liminf_le : ∀ {H : ℕ → α → ℝ} {h : α → ℝ},
      (∀ n, AEStronglyMeasurable (H n) μ) →
      (∀ n, ∀ᵐ a ∂μ, 0 ≤ H n a) →
      (∀ᵐ a ∂μ, Tendsto (fun n ↦ H n a) atTop (𝓝 (h a))) →
      (∀ n, Integrable (H n) μ) → Integrable h μ →
      (atTop.IsCoboundedUnder (· ≥ ·) fun n ↦ ∫ a, H n a ∂μ) →
      (atTop.IsBoundedUnder (· ≥ ·) fun n ↦ ∫ a, H n a ∂μ) →
      ∫ a, h a ∂μ ≤ atTop.liminf (fun n ↦ ∫ a, H n a ∂μ) := by
    intro H h hH_meas hH_nn hH_tend hH_int hh_int hcob hbdd_ge
    obtain ⟨ns, hns_lim, hns_atTop⟩ :=
      exists_seq_tendsto_liminf (f := atTop) (u := fun n ↦ ∫ a, H n a ∂μ) hcob hbdd_ge
    have h_ae :
        (fun a ↦ ENNReal.ofReal (h a)) =ᵐ[μ]
          fun a ↦ atTop.liminf (fun j ↦ ENNReal.ofReal (H (ns j) a)) := by
      filter_upwards [hH_tend] with a ha
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (ha.comp hns_atTop)).liminf_eq.symm
    have hle : ∫⁻ a, ENNReal.ofReal (h a) ∂μ ≤
        atTop.liminf (fun j ↦ ∫⁻ a, ENNReal.ofReal (H (ns j) a) ∂μ) := by
      calc ∫⁻ a, ENNReal.ofReal (h a) ∂μ
          = ∫⁻ a, atTop.liminf (fun j ↦ ENNReal.ofReal (H (ns j) a)) ∂μ :=
            lintegral_congr_ae h_ae
        _ ≤ atTop.liminf (fun j ↦ ∫⁻ a, ENNReal.ofReal (H (ns j) a) ∂μ) :=
            lintegral_liminf_le' fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
              (hH_meas (ns j)).aemeasurable
    have hH_ofReal : (fun j ↦ ∫⁻ a, ENNReal.ofReal (H (ns j) a) ∂μ) =
        fun j ↦ ENNReal.ofReal (∫ a, H (ns j) a ∂μ) := funext fun j ↦
      (ofReal_integral_eq_lintegral_ofReal (hH_int (ns j)) (hH_nn (ns j))).symm
    have hh_ofReal : ∫⁻ a, ENNReal.ofReal (h a) ∂μ = ENNReal.ofReal (∫ a, h a ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hh_int
        (by
          have hae := ae_all_iff.mpr hH_nn
          filter_upwards [hae, hH_tend] with a ha0 hat
          exact ge_of_tendsto hat (Filter.Eventually.of_forall ha0))).symm
    rw [hh_ofReal, hH_ofReal] at hle
    have hlim_sub : Tendsto (fun j ↦ ENNReal.ofReal (∫ a, H (ns j) a ∂μ)) atTop
        (𝓝 (ENNReal.ofReal (atTop.liminf (fun n ↦ ∫ a, H n a ∂μ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hns_lim
    rw [hlim_sub.liminf_eq] at hle
    have hliminf_nn : 0 ≤ atTop.liminf (fun n ↦ ∫ a, H n a ∂μ) :=
      le_liminf_of_le hcob (Filter.Eventually.of_forall fun n ↦ integral_nonneg_of_ae (hH_nn n))
    exact (ENNReal.ofReal_le_ofReal_iff hliminf_nn).mp hle
  have hG_bdd_le : atTop.IsBoundedUnder (· ≤ ·) fun n ↦ ∫ a, G n a ∂μ :=
    hG_int_tend.isBoundedUnder_le
  have hF_bdd_le : atTop.IsBoundedUnder (· ≤ ·) fun n ↦ ∫ a, F n a ∂μ := by
    obtain ⟨B, hB⟩ := hG_bdd_le
    refine ⟨B, ?_⟩
    rw [eventually_map] at hB ⊢
    filter_upwards [hB] with n hn
    exact (integral_mono_ae (hF_int n) (hG_int n) (hFG n)).trans hn
  have hF_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) fun n ↦ ∫ a, F n a ∂μ :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
      integral_nonneg_of_ae (hF_nn n))⟩
  have h_liminf_F : ∫ a, f a ∂μ ≤ atTop.liminf (fun n ↦ ∫ a, F n a ∂μ) :=
    h_liminf_le hF_meas hF_nn hF_tend hF_int hf_int hF_bdd_le.isCoboundedUnder_ge hF_bdd_ge
  have hGF_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) fun n ↦ ∫ a, (G n a - F n a) ∂μ :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
      integral_nonneg_of_ae (by
        filter_upwards [hFG n] with a ha; exact sub_nonneg.mpr ha))⟩
  have hGF_bdd_le : atTop.IsBoundedUnder (· ≤ ·) fun n ↦ ∫ a, (G n a - F n a) ∂μ := by
    obtain ⟨B, hB⟩ := hG_bdd_le
    refine ⟨B, ?_⟩
    rw [eventually_map] at hB ⊢
    filter_upwards [hB] with n hn
    calc ∫ a, (G n a - F n a) ∂μ
        = ∫ a, G n a ∂μ - ∫ a, F n a ∂μ := integral_sub (hG_int n) (hF_int n)
      _ ≤ ∫ a, G n a ∂μ := sub_le_self _ (integral_nonneg_of_ae (hF_nn n))
      _ ≤ B := hn
  have h_liminf_GF : ∫ a, (g a - f a) ∂μ ≤
      atTop.liminf (fun n ↦ ∫ a, (G n a - F n a) ∂μ) :=
    h_liminf_le (fun n ↦ (hG_meas n).sub (hF_meas n))
      (fun n ↦ by
        filter_upwards [hFG n] with a ha
        exact sub_nonneg.mpr ha)
      (by
        filter_upwards [hG_tend, hF_tend] with a haG haF
        exact haG.sub haF)
      (fun n ↦ (hG_int n).sub (hF_int n)) (hg_int.sub hf_int)
      hGF_bdd_le.isCoboundedUnder_ge hGF_bdd_ge
  have h_limsup_F : atTop.limsup (fun n ↦ ∫ a, F n a ∂μ) ≤ ∫ a, f a ∂μ := by
    have hGF_eq : (fun n ↦ ∫ a, (G n a - F n a) ∂μ) =
        fun n ↦ ∫ a, G n a ∂μ - ∫ a, F n a ∂μ :=
      funext fun n ↦ integral_sub (hG_int n) (hF_int n)
    rw [hGF_eq, integral_sub hg_int hf_int] at h_liminf_GF
    have h_diff_bdd : atTop.IsBoundedUnder (· ≥ ·) fun n ↦ ∫ a, G n a ∂μ - ∫ a, F n a ∂μ :=
      ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
        sub_nonneg.mpr (integral_mono_ae (hF_int n) (hG_int n) (hFG n)))⟩
    have h_diff_bdd_le :
        atTop.IsBoundedUnder (· ≤ ·) fun n ↦ ∫ a, G n a ∂μ - ∫ a, F n a ∂μ := by
      simpa [hGF_eq] using hGF_bdd_le
    obtain ⟨ns, hns_lim, hns_atTop⟩ :=
      exists_seq_tendsto_limsup (f := atTop) (u := fun n ↦ ∫ a, F n a ∂μ)
        hF_bdd_ge.isCoboundedUnder_le hF_bdd_le
    have hns_sub : Tendsto (fun j ↦ ∫ a, G (ns j) a ∂μ - ∫ a, F (ns j) a ∂μ) atTop
        (𝓝 (∫ a, g a ∂μ - atTop.limsup (fun n ↦ ∫ a, F n a ∂μ))) :=
      (hG_int_tend.comp hns_atTop).sub hns_lim
    have h_map_cob :
        (Filter.map ns atTop).IsCoboundedUnder (· ≥ ·) fun n ↦ ∫ a, G n a ∂μ - ∫ a, F n a ∂μ :=
      (hns_atTop.isBoundedUnder_comp h_diff_bdd_le).isCoboundedUnder_ge
    have hle_ns : ∫ a, g a ∂μ - ∫ a, f a ∂μ ≤
        ∫ a, g a ∂μ - atTop.limsup (fun n ↦ ∫ a, F n a ∂μ) := by
      calc ∫ a, g a ∂μ - ∫ a, f a ∂μ
          ≤ atTop.liminf (fun n ↦ ∫ a, G n a ∂μ - ∫ a, F n a ∂μ) := h_liminf_GF
        _ ≤ atTop.liminf (fun j ↦ ∫ a, G (ns j) a ∂μ - ∫ a, F (ns j) a ∂μ) :=
            hns_atTop.liminf_le_liminf_comp h_map_cob h_diff_bdd
        _ = ∫ a, g a ∂μ - atTop.limsup (fun n ↦ ∫ a, F n a ∂μ) := hns_sub.liminf_eq
    linarith
  exact tendsto_of_le_liminf_of_limsup_le h_liminf_F h_limsup_F

/-- Continuity of `f ↦ risk L P f` on `L∞(P_X)` for continuous `P`-integrable Nemitski losses. -/
theorem continuous_risk_Lp_top
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hcont : IsContinuousLoss L)
    (P : Measure (X × Y)) [IsFiniteMeasure P] (hnem : IsPIntegrableNemitskiLoss P L) :
    Continuous (fun f : Lp ℝ ∞ (P.map Prod.fst) ↦ risk L P f) := by
  rw [continuous_iff_seqContinuous]
  intro f_seq f₀ hf_tend
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hf_tend
  rcases isPIntegrableNemitskiLoss_iff.mp hnem with ⟨b, h, _, hb_int, _, hh_mono, _, hbound⟩
  have htend_toReal : Tendsto (fun n ↦ (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal)
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf_tend |>.trans (by simp)
  have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, (eLpNorm (⇑(f_seq n)) ∞ (P.map Prod.fst)).toReal ≤ M := by
    have hbdd : IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal) :=
      htend_toReal.isBoundedUnder_le
    obtain ⟨B0, hB0⟩ := hbdd
    have hM0 : ∃ C0 : ℝ, ∀ n, (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal ≤ C0 := by
      rw [eventually_map, eventually_atTop] at hB0
      obtain ⟨N, hN⟩ := hB0
      refine ⟨max B0 ((Finset.range (N + 1)).sup' (by simp)
        fun k ↦ (eLpNorm (⇑(f_seq k) - ⇑f₀) ∞ (P.map Prod.fst)).toReal), fun n ↦ ?_⟩
      rcases le_or_gt N n with hn | hn
      · exact (hN n hn).trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun k ↦ (eLpNorm (⇑(f_seq k) - ⇑f₀) ∞ (P.map Prod.fst)).toReal)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)
    obtain ⟨C0, hC0⟩ := hM0
    let M := max 0 (C0 + (eLpNorm (⇑f₀) ∞ (P.map Prod.fst)).toReal)
    refine ⟨M, le_max_left _ _, fun n ↦ ?_⟩
    have htri : eLpNorm (⇑(f_seq n)) ∞ (P.map Prod.fst) ≤
        eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst) + eLpNorm (⇑f₀) ∞ (P.map Prod.fst) := by
      have heq : (⇑(f_seq n) : X → ℝ) = (⇑(f_seq n) - ⇑f₀) + ⇑f₀ := by ext x; simp
      nth_rw 1 [heq]
      exact eLpNorm_add_le le_top
    have hne_sub : eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst) ≠ ∞ := by
      have heq_sub : ⇑(f_seq n - f₀) =ᵐ[P.map Prod.fst] ⇑(f_seq n) - ⇑f₀ :=
        Lp.coeFn_sub (f_seq n) f₀
      rw [← eLpNorm_congr_ae heq_sub]
      exact Lp.eLpNorm_ne_top (f_seq n - f₀)
    have htri_r := (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top (f_seq n))
      (ENNReal.add_ne_top.mpr ⟨hne_sub, Lp.eLpNorm_ne_top f₀⟩)).mpr htri
    rw [ENNReal.toReal_add hne_sub (Lp.eLpNorm_ne_top f₀)] at htri_r
    have h_sum_le : (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal +
        (eLpNorm (⇑f₀) ∞ (P.map Prod.fst)).toReal ≤ M :=
      (add_le_add_left (hC0 n) ((eLpNorm (⇑f₀) ∞ (P.map Prod.fst)).toReal)).trans
        (le_max_right _ _)
    exact htri_r.trans h_sum_le
  obtain ⟨M, hM_nn, hM_bound⟩ := hB
  have hae_bound : ∀ n, ∀ᵐ p ∂P, |f_seq n p.1| ≤ M := fun n ↦ by
    have hae_x : ∀ᵐ x ∂(P.map Prod.fst), |f_seq n x| ≤ M := by
      filter_upwards [ae_abs_le_eLpNorm_top_toReal (Lp.memLp (f_seq n))] with x hx
      exact hx.trans (hM_bound n)
    exact ae_of_ae_map (p := fun x ↦ |f_seq n x| ≤ M) measurable_fst.aemeasurable hae_x
  have h_ae_tend : ∀ᵐ p ∂P, Tendsto (fun n ↦ f_seq n p.1) atTop (𝓝 (f₀ p.1)) := by
    have hae_diff : ∀ n, ∀ᵐ x ∂(P.map Prod.fst),
        |f_seq n x - f₀ x| ≤ (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal :=
      fun n ↦ by
        have heq_norm : (eLpNorm (⇑(f_seq n - f₀)) ∞ (P.map Prod.fst)).toReal =
            (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal := by
          rw [eLpNorm_congr_ae (Lp.coeFn_sub (f_seq n) f₀)]
        filter_upwards [ae_abs_sub_le_dist_Lp_top (f_seq n) f₀] with x hx
        rwa [dist_eq_norm, Lp.norm_def, heq_norm] at hx
    have hae_all : ∀ᵐ x ∂(P.map Prod.fst), ∀ n,
        |f_seq n x - f₀ x| ≤ (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal :=
      ae_all_iff.mpr hae_diff
    have hae_p : ∀ᵐ p ∂P, ∀ n,
        |f_seq n p.1 - f₀ p.1| ≤ (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal :=
      ae_of_ae_map
        (p := fun x ↦ ∀ n,
          |f_seq n x - f₀ x| ≤ (eLpNorm (⇑(f_seq n) - ⇑f₀) ∞ (P.map Prod.fst)).toReal)
        measurable_fst.aemeasurable hae_all
    filter_upwards [hae_p] with p hp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ hp n) htend_toReal
  simp only [Function.comp_def, risk_apply]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ b p + h M)
    (fun n ↦
      (hL.aemeasurable_eval (Lp.aestronglyMeasurable (f_seq n)).aemeasurable).aestronglyMeasurable)
    (hb_int.add (integrable_const (h M))) ?_ ?_
  · intro n
    filter_upwards [hae_bound n] with p hp
    rw [Real.norm_of_nonneg (hL.nonneg p.1 p.2 (f_seq n p.1))]
    have h1 := add_le_add_right (hh_mono (abs_nonneg _) hM_nn hp) (b (p.1, p.2))
    exact (hbound p.1 p.2 (f_seq n p.1)).trans (by simpa [add_comm] using h1)
  · filter_upwards [h_ae_tend] with p hp
    exact (isContinuousLoss_iff.mp hcont p.1 p.2).continuousAt.tendsto.comp hp

/-- Continuity of `f ↦ risk L P f` on `Lp(P_X)` for continuous `P`-integrable Nemitski losses of
order `p ∈ [1, ∞)`. -/
theorem continuous_risk_Lp
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hcont : IsContinuousLoss L)
    (P : Measure (X × Y)) {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hnem : IsNemitskiLossOfOrder P p.toReal L) :
    Continuous (fun f : Lp ℝ p (P.map Prod.fst) ↦ risk L P f) := by
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  have hp_real : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp1.out
  have hp_nn : 0 ≤ p.toReal := zero_le_one.trans hp_real
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  rcases isNemitskiLossOfOrder_iff.mp hnem with ⟨_, b, lam, _, hb_int, _, hlam, hbound⟩
  rw [continuous_iff_seqContinuous]
  intro f_seq f₀ hf_tend
  refine tendsto_of_subseq_tendsto (x := fun n ↦ risk L P (f_seq n))
    (f := 𝓝 (risk L P f₀)) (l := atTop) fun ns hns ↦ ?_
  have htend_ns : Tendsto (fun k ↦ f_seq (ns k)) atTop (𝓝 f₀) := hf_tend.comp hns
  have htend_meas : TendstoInMeasure (P.map Prod.fst) (fun k ↦ ⇑(f_seq (ns k))) atTop (⇑f₀) :=
    tendstoInMeasure_of_tendsto_Lp htend_ns
  obtain ⟨ms, hms_mono, hms_ae⟩ := htend_meas.exists_seq_tendsto_ae
  let g_seq : ℕ → Lp ℝ p (P.map Prod.fst) := fun j ↦ f_seq (ns (ms j))
  have hg_tend_Lp : Tendsto g_seq atTop (𝓝 f₀) :=
    htend_ns.comp hms_mono.tendsto_atTop
  have hg_ae : ∀ᵐ q ∂P, Tendsto (fun j ↦ g_seq j q.1) atTop (𝓝 (f₀ q.1)) :=
    ae_of_ae_map (p := fun x ↦ Tendsto (fun j ↦ g_seq j x) atTop (𝓝 (f₀ x)))
      measurable_fst.aemeasurable hms_ae
  let C : ℝ := lam * (2 : ℝ) ^ (p.toReal - 1)
  let F : ℕ → X × Y → ℝ := fun j q ↦ L q.1 q.2 (g_seq j q.1)
  let G : ℕ → X × Y → ℝ := fun j q ↦
    b q + C * (|g_seq j q.1 - f₀ q.1| ^ p.toReal + |f₀ q.1| ^ p.toReal)
  let F_lim : X × Y → ℝ := fun q ↦ L q.1 q.2 (f₀ q.1)
  let G_lim : X × Y → ℝ := fun q ↦ b q + C * |f₀ q.1| ^ p.toReal
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) P := fun j ↦
    (hL.aemeasurable_eval (Lp.aestronglyMeasurable (g_seq j)).aemeasurable).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable F_lim P :=
    (hL.aemeasurable_eval (Lp.aestronglyMeasurable f₀).aemeasurable).aestronglyMeasurable
  have hg_diff_int : ∀ j, Integrable (fun q : X × Y ↦ |g_seq j q.1 - f₀ q.1| ^ p.toReal) P :=
    fun j ↦ by
      have hmem : MemLp (⇑(g_seq j) - ⇑f₀) p (P.map Prod.fst) :=
        (Lp.memLp (g_seq j)).sub (Lp.memLp f₀)
      have hint_x : Integrable (fun x ↦ |g_seq j x - f₀ x| ^ p.toReal) (P.map Prod.fst) := by
        simpa [Real.norm_eq_abs] using hmem.integrable_norm_rpow hp_zero hp_top
      exact hint_x.comp_measurable measurable_fst
  have hf0_int : Integrable (fun q : X × Y ↦ |f₀ q.1| ^ p.toReal) P := by
    have hint_x : Integrable (fun x ↦ |f₀ x| ^ p.toReal) (P.map Prod.fst) := by
      simpa [Real.norm_eq_abs] using (Lp.memLp f₀).integrable_norm_rpow hp_zero hp_top
    exact hint_x.comp_measurable measurable_fst
  have hG_int : ∀ j, Integrable (G j) P := fun j ↦
    hb_int.add (((hg_diff_int j).add hf0_int).const_mul C)
  have hg_int : Integrable G_lim P :=
    hb_int.add (hf0_int.const_mul C)
  have hG_meas : ∀ j, AEStronglyMeasurable (G j) P := fun j ↦ (hG_int j).aestronglyMeasurable
  have hF_nn : ∀ j, ∀ᵐ q ∂P, 0 ≤ F j q := fun j ↦
    Filter.Eventually.of_forall fun q ↦ hL.nonneg q.1 q.2 (g_seq j q.1)
  have hFG : ∀ j, ∀ᵐ q ∂P, F j q ≤ G j q := fun j ↦ Filter.Eventually.of_forall fun q ↦ by
    have hpow : |g_seq j q.1| ^ p.toReal ≤
        (2 : ℝ) ^ (p.toReal - 1) * (|g_seq j q.1 - f₀ q.1| ^ p.toReal + |f₀ q.1| ^ p.toReal) := by
      have htri : |g_seq j q.1| ≤ |g_seq j q.1 - f₀ q.1| + |f₀ q.1| := by
        simpa [sub_add_cancel] using abs_add_le (g_seq j q.1 - f₀ q.1) (f₀ q.1)
      have h1 := ENNReal.rpow_add_le_mul_rpow_add_rpow
        (ENNReal.ofReal |g_seq j q.1 - f₀ q.1|) (ENNReal.ofReal |f₀ q.1|) hp_real
      have h_lhs : ENNReal.ofReal (|g_seq j q.1| ^ p.toReal) ≤
          (ENNReal.ofReal |g_seq j q.1 - f₀ q.1| + ENNReal.ofReal |f₀ q.1|) ^ p.toReal := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_nn]
        refine ENNReal.rpow_le_rpow ?_ hp_nn
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal htri
      have hr_nn : 0 ≤ (2 : ℝ) ^ (p.toReal - 1) *
          (|g_seq j q.1 - f₀ q.1| ^ p.toReal + |f₀ q.1| ^ p.toReal) :=
        mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      have h_rhs :
          (2 : ℝ≥0∞) ^ (p.toReal - 1) *
            (ENNReal.ofReal |g_seq j q.1 - f₀ q.1| ^ p.toReal +
              ENNReal.ofReal |f₀ q.1| ^ p.toReal) =
          ENNReal.ofReal ((2 : ℝ) ^ (p.toReal - 1) *
            (|g_seq j q.1 - f₀ q.1| ^ p.toReal + |f₀ q.1| ^ p.toReal)) := by
        rw [show (2 : ℝ≥0∞) ^ (p.toReal - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p.toReal - 1)) by
            rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two (sub_nonneg.mpr hp_real)]; norm_num,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_nn,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_nn,
          ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
      exact (ENNReal.ofReal_le_ofReal_iff hr_nn).mp (h_lhs.trans (h1.trans_eq h_rhs))
    have hb_le := hbound q.1 q.2 (g_seq j q.1)
    have hmul := mul_le_mul_of_nonneg_left hpow hlam.le
    calc F j q
        ≤ b q + lam * |g_seq j q.1| ^ p.toReal := hb_le
      _ ≤ b q + lam * ((2 : ℝ) ^ (p.toReal - 1) *
            (|g_seq j q.1 - f₀ q.1| ^ p.toReal + |f₀ q.1| ^ p.toReal)) := add_le_add_right hmul _
      _ = G j q := by simp [G, C, mul_assoc]
  have hF_tend : ∀ᵐ q ∂P, Tendsto (fun j ↦ F j q) atTop (𝓝 (F_lim q)) := by
    filter_upwards [hg_ae] with q hq
    exact (isContinuousLoss_iff.mp hcont q.1 q.2).continuousAt.tendsto.comp hq
  have hG_tend : ∀ᵐ q ∂P, Tendsto (fun j ↦ G j q) atTop (𝓝 (G_lim q)) := by
    filter_upwards [hg_ae] with q hq
    have hdiff_zero : Tendsto (fun j ↦ |g_seq j q.1 - f₀ q.1| ^ p.toReal) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ |g_seq j q.1 - f₀ q.1|) atTop (𝓝 0) := by
        simpa [sub_self] using (hq.sub_const (f₀ q.1)).abs
      exact h0.rpow_const_nhds_zero hp_pos
    have h_mul : Tendsto (fun j ↦ C * (|g_seq j q.1 - f₀ q.1| ^ p.toReal + |f₀ q.1| ^ p.toReal))
        atTop (𝓝 (C * |f₀ q.1| ^ p.toReal)) := by
      simpa using (tendsto_const_nhds (x := C)).mul (hdiff_zero.add tendsto_const_nhds)
    simpa [G, G_lim] using tendsto_const_nhds.add h_mul
  have hG_int_tend : Tendsto (fun j ↦ ∫ q, G j q ∂P) atTop (𝓝 (∫ q, G_lim q ∂P)) := by
    have heq_G : ∀ j, ∫ q, G j q ∂P =
        ∫ q, b q ∂P + C * (∫ q, |g_seq j q.1 - f₀ q.1| ^ p.toReal ∂P +
          ∫ q, |f₀ q.1| ^ p.toReal ∂P) := fun j ↦ by
      have hC_int : Integrable (fun q ↦ C * (|g_seq j q.1 - f₀ q.1| ^ p.toReal +
          |f₀ q.1| ^ p.toReal)) P := ((hg_diff_int j).add hf0_int).const_mul C
      calc ∫ q, G j q ∂P
          = ∫ q, b q ∂P +
              ∫ q, C * (|g_seq j q.1 - f₀ q.1| ^ p.toReal + |f₀ q.1| ^ p.toReal) ∂P :=
            integral_add hb_int hC_int
        _ = ∫ q, b q ∂P + C * (∫ q, |g_seq j q.1 - f₀ q.1| ^ p.toReal ∂P +
              ∫ q, |f₀ q.1| ^ p.toReal ∂P) := by
            rw [integral_const_mul, integral_add (hg_diff_int j) hf0_int]
    have heq_G_lim : ∫ q, G_lim q ∂P = ∫ q, b q ∂P + C * ∫ q, |f₀ q.1| ^ p.toReal ∂P := by
      calc ∫ q, G_lim q ∂P
          = ∫ q, b q ∂P + ∫ q, C * |f₀ q.1| ^ p.toReal ∂P :=
            integral_add hb_int (hf0_int.const_mul C)
        _ = ∫ q, b q ∂P + C * ∫ q, |f₀ q.1| ^ p.toReal ∂P := by rw [integral_const_mul]
    have hdiff_int_zero : Tendsto (fun j ↦ ∫ q : X × Y, |g_seq j q.1 - f₀ q.1| ^ p.toReal ∂P)
        atTop (𝓝 0) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hg_tend_Lp
      have h_int_eq : ∀ j, ∫ q : X × Y, |g_seq j q.1 - f₀ q.1| ^ p.toReal ∂P =
          (eLpNorm (⇑(g_seq j) - ⇑f₀) p (P.map Prod.fst)).toReal ^ p.toReal := fun j ↦ by
        have h_aesm :
            AEStronglyMeasurable (fun x ↦ |g_seq j x - f₀ x| ^ p.toReal) (P.map Prod.fst) :=
          ((Real.continuous_rpow_const hp_nn).comp _root_.continuous_abs).comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable (g_seq j)).sub (Lp.aestronglyMeasurable f₀))
        have hint_map : ∫ q : X × Y, |g_seq j q.1 - f₀ q.1| ^ p.toReal ∂P =
            ∫ x, |g_seq j x - f₀ x| ^ p.toReal ∂(P.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable h_aesm).symm
        rw [hint_map]
        have h_nn : ∀ᵐ x ∂(P.map Prod.fst), 0 ≤ |g_seq j x - f₀ x| ^ p.toReal :=
          Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
        have h_ofReal := integral_eq_lintegral_of_nonneg_ae h_nn h_aesm
        have h_elp := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_zero hp_top
          ((Lp.aestronglyMeasurable (g_seq j)).sub (Lp.aestronglyMeasurable f₀))
        have h_lint_eq : ∫⁻ x, ENNReal.ofReal (|g_seq j x - f₀ x| ^ p.toReal) ∂(P.map Prod.fst) =
            ∫⁻ x, ‖(⇑(g_seq j) - ⇑f₀) x‖ₑ ^ p.toReal ∂(P.map Prod.fst) := by
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_nn]
        rw [h_ofReal, h_lint_eq]
        have h_eq2 : (∫⁻ x, ‖(⇑(g_seq j) - ⇑f₀) x‖ₑ ^ p.toReal ∂(P.map Prod.fst)) =
            eLpNorm (⇑(g_seq j) - ⇑f₀) p (P.map Prod.fst) ^ p.toReal := by
          have := congrArg (· ^ p.toReal) h_elp
          change eLpNorm (⇑(g_seq j) - ⇑f₀) p (P.map Prod.fst) ^ p.toReal =
            ((∫⁻ a, ‖(⇑(g_seq j) - ⇑f₀) a‖ₑ ^ p.toReal ∂P.map Prod.fst) ^ (1 / p.toReal)) ^
              p.toReal at this
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at this
          exact this.symm
        rw [h_eq2, ← ENNReal.toReal_rpow]
      simp_rw [h_int_eq]
      have h_toReal : Tendsto (fun j ↦ (eLpNorm (⇑(g_seq j) - ⇑f₀) p (P.map Prod.fst)).toReal)
          atTop (𝓝 0) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_tend_Lp |>.trans (by simp)
      exact h_toReal.rpow_const_nhds_zero hp_pos
    simp_rw [heq_G, heq_G_lim]
    have h_mul : Tendsto
        (fun j ↦ C * (∫ q, |g_seq j q.1 - f₀ q.1| ^ p.toReal ∂P + ∫ q, |f₀ q.1| ^ p.toReal ∂P))
        atTop (𝓝 (C * ∫ q, |f₀ q.1| ^ p.toReal ∂P)) := by
      simpa using (tendsto_const_nhds (x := C)).mul (hdiff_int_zero.add tendsto_const_nhds)
    exact tendsto_const_nhds.add h_mul
  refine ⟨ms, ?_⟩
  simp only [risk_apply]
  change Tendsto (fun j ↦ ∫ q, F j q ∂P) atTop (𝓝 (∫ q, F_lim q ∂P))
  exact tendsto_integral_of_ae_tendsto_of_le_dominating hF_meas hG_meas hf_meas hF_nn hFG
    hF_tend hG_tend hG_int hg_int hG_int_tend


/-- Global Lipschitz continuity of `f ↦ risk L P f` on `L∞(P_X)` when `L` is uniformly
`K`-Lipschitz and `P`-integrable Nemitski. -/
theorem lipschitzWith_risk_Lp_top
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) {K : ℝ≥0} (hlip : IsLipschitzLoss L K)
    (P : Measure (X × Y)) [IsFiniteMeasure P] (hnem : IsPIntegrableNemitskiLoss P L) :
    LipschitzWith (K * (P Set.univ).toReal.toNNReal)
      (fun f : Lp ℝ ∞ (P.map Prod.fst) ↦ risk L P f) := by
  refine LipschitzWith.of_dist_le' (K := (K : ℝ) * P.real Set.univ) ?_ |>.weaken ?_
  · intro f g
    rw [Real.dist_eq, risk_apply, risk_apply,
      ← integral_sub (integrable_loss_of_memLp_top hL hnem (Lp.memLp f))
        (integrable_loss_of_memLp_top hL hnem (Lp.memLp g))]
    have hnorm_le : ‖∫ q : X × Y, (L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)) ∂P‖ ≤
        ∫ q : X × Y, ‖L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)‖ ∂P :=
      norm_integral_le_integral_norm _
    have hae_fg : ∀ᵐ q ∂P, |f q.1 - g q.1| ≤ dist f g :=
      ae_of_ae_map (p := fun x ↦ |f x - g x| ≤ dist f g) measurable_fst.aemeasurable
        (ae_abs_sub_le_dist_Lp_top f g)
    have hint_diff : Integrable (fun q : X × Y ↦ ‖L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)‖) P :=
      ((integrable_loss_of_memLp_top hL hnem (Lp.memLp f)).sub
        (integrable_loss_of_memLp_top hL hnem (Lp.memLp g))).norm
    have hle_const : ∫ q : X × Y, ‖L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)‖ ∂P ≤
        ∫ _ : X × Y, (K : ℝ) * dist f g ∂P := by
      refine integral_mono_ae hint_diff (integrable_const _) ?_
      filter_upwards [hae_fg] with q hq
      have hdist : dist (L q.1 q.2 (f q.1)) (L q.1 q.2 (g q.1)) ≤ (K : ℝ) * dist (f q.1) (g q.1) :=
        lipschitzWith_iff_dist_le_mul.mp (isLipschitzLoss_iff.mp hlip q.1 q.2) (f q.1) (g q.1)
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact hdist.trans (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hq) K.coe_nonneg)
    rw [integral_const, smul_eq_mul, measureReal_def] at hle_const
    rw [Real.norm_eq_abs] at hnorm_le
    calc |∫ q : X × Y, (L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)) ∂P|
        ≤ (P Set.univ).toReal * ((K : ℝ) * dist f g) := hnorm_le.trans hle_const
      _ = ((K : ℝ) * P.real Set.univ) * dist f g := by rw [measureReal_def]; ring
  · rw [Real.toNNReal_mul K.coe_nonneg, Real.toNNReal_coe, measureReal_def]

/-- Local Lipschitz continuity of `f ↦ risk L P f` on `L∞(P_X)` when `L` is uniformly locally
Lipschitz and `P`-integrable Nemitski (equivalently `riskENNReal L P 0 < ∞`). -/
theorem locallyLipschitz_risk_Lp_top
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hloc : IsLocallyLipschitzLoss L)
    (P : Measure (X × Y)) [IsFiniteMeasure P] (hnem : IsPIntegrableNemitskiLoss P L) :
    LocallyLipschitz (fun f : Lp ℝ ∞ (P.map Prod.fst) ↦ risk L P f) := by
  intro f₀
  let r₀ : ℝ := ‖f₀‖ + 1
  have hr₀ : 0 ≤ r₀ := by positivity
  obtain ⟨K, hK⟩ := isLocallyLipschitzLoss_iff.mp hloc r₀ hr₀
  refine ⟨K * (P Set.univ).toReal.toNNReal, Metric.ball f₀ 1,
    Metric.ball_mem_nhds f₀ zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le' (K := (K : ℝ) * P.real Set.univ) (fun f hf g hg ↦ ?_)
    |>.weaken ?_
  · have hae_ball : ∀ u ∈ Metric.ball f₀ 1, ∀ᵐ q ∂P, |u q.1| ≤ r₀ := fun u hu ↦ by
      have hu_norm : ‖u‖ ≤ r₀ := by
        calc ‖u‖ ≤ ‖f₀‖ + ‖f₀ - u‖ := norm_le_norm_add_norm_sub f₀ u
          _ ≤ ‖f₀‖ + 1 := by
            rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hu
            linarith
      have hae_x : ∀ᵐ x ∂(P.map Prod.fst), |u x| ≤ r₀ := by
        filter_upwards [ae_abs_le_eLpNorm_top_toReal (Lp.memLp u)] with x hx
        exact hx.trans ((by simpa [Lp.norm_def] using hu_norm))
      exact ae_of_ae_map (p := fun x ↦ |u x| ≤ r₀) measurable_fst.aemeasurable hae_x
    have hae_fg : ∀ᵐ q ∂P, |f q.1 - g q.1| ≤ dist f g :=
      ae_of_ae_map (p := fun x ↦ |f x - g x| ≤ dist f g) measurable_fst.aemeasurable
        (ae_abs_sub_le_dist_Lp_top f g)
    rw [Real.dist_eq, risk_apply, risk_apply,
      ← integral_sub (integrable_loss_of_memLp_top hL hnem (Lp.memLp f))
        (integrable_loss_of_memLp_top hL hnem (Lp.memLp g))]
    have hnorm_le : ‖∫ q : X × Y, (L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)) ∂P‖ ≤
        ∫ q : X × Y, ‖L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)‖ ∂P :=
      norm_integral_le_integral_norm _
    have hint_diff : Integrable (fun q : X × Y ↦ ‖L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)‖) P :=
      ((integrable_loss_of_memLp_top hL hnem (Lp.memLp f)).sub
        (integrable_loss_of_memLp_top hL hnem (Lp.memLp g))).norm
    have hle_const : ∫ q : X × Y, ‖L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)‖ ∂P ≤
        ∫ _ : X × Y, (K : ℝ) * dist f g ∂P := by
      refine integral_mono_ae hint_diff (integrable_const _) ?_
      filter_upwards [hae_ball f hf, hae_ball g hg, hae_fg] with q hqf hqg hq
      have hdist : dist (L q.1 q.2 (f q.1)) (L q.1 q.2 (g q.1)) ≤ (K : ℝ) * dist (f q.1) (g q.1) :=
        lipschitzOnWith_iff_dist_le_mul.mp (hK q.1 q.2) (f q.1) (abs_le.mp hqf)
          (g q.1) (abs_le.mp hqg)
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact hdist.trans (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hq) K.coe_nonneg)
    rw [integral_const, smul_eq_mul, measureReal_def] at hle_const
    rw [Real.norm_eq_abs] at hnorm_le
    calc |∫ q : X × Y, (L q.1 q.2 (f q.1) - L q.1 q.2 (g q.1)) ∂P|
        ≤ (P Set.univ).toReal * ((K : ℝ) * dist f g) := hnorm_le.trans hle_const
      _ = ((K : ℝ) * P.real Set.univ) * dist f g := by rw [measureReal_def]; ring
  · rw [Real.toNNReal_mul K.coe_nonneg, Real.toNNReal_coe, measureReal_def]

private lemma measurable_lossDeriv
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hdiff : IsDifferentiableLoss L) :
    Measurable (fun p : (X × Y) × ℝ ↦ lossDeriv L p.1.1 p.1.2 p.2) := by
  let S : ℕ → (X × Y) × ℝ → ℝ := fun n p ↦
    ((n : ℝ) + 1) * (L p.1.1 p.1.2 (p.2 + 1 / ((n : ℝ) + 1)) - L p.1.1 p.1.2 p.2)
  have hS_meas : ∀ n : ℕ, Measurable (S n) := fun n ↦ by
    have hshift : Measurable (fun p : (X × Y) × ℝ ↦ L p.1.1 p.1.2 (p.2 + 1 / ((n : ℝ) + 1))) :=
      hL.measurable.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact measurable_const.mul (hshift.sub hL.measurable)
  have hS_tend : Tendsto S atTop (𝓝 (fun p : (X × Y) × ℝ ↦ lossDeriv L p.1.1 p.1.2 p.2)) := by
    rw [tendsto_pi_nhds]
    intro p
    have hd : HasDerivAt (L p.1.1 p.1.2) (lossDeriv L p.1.1 p.1.2 p.2) p.2 := by
      rw [lossDeriv_apply]
      exact (isDifferentiableLoss_iff.mp hdiff p.1.1 p.1.2 p.2).hasDerivAt
    have hslope := hd.tendsto_slope_zero_right
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall fun n ↦ div_pos one_pos (by positivity))
    have hcomp := hslope.comp ht
    refine hcomp.congr fun n ↦ ?_
    simp [S, smul_eq_mul, one_div]
  exact measurable_of_tendsto_metrizable hS_meas hS_tend

/-- Fréchet differentiability of `f ↦ risk L P f` on `L∞(P_X)` when `L` is differentiable and
both `L` and `|lossDeriv L|` are `P`-integrable Nemitski losses. -/
theorem hasFDerivAt_risk_Lp_top
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hdiff : IsDifferentiableLoss L)
    (P : Measure (X × Y)) [IsFiniteMeasure P]
    (hnem : IsPIntegrableNemitskiLoss P L)
    (hnem' : IsPIntegrableNemitskiLoss P (fun x y t ↦ |lossDeriv L x y t|))
    (f₀ : Lp ℝ ∞ (P.map Prod.fst)) :
    ∃ D : Lp ℝ ∞ (P.map Prod.fst) →L[ℝ] ℝ,
      (∀ g : Lp ℝ ∞ (P.map Prod.fst),
        D g = ∫ q : X × Y, g q.1 * lossDeriv L q.1 q.2 (f₀ q.1) ∂P) ∧
      HasFDerivAt (fun f : Lp ℝ ∞ (P.map Prod.fst) ↦ risk L P f) D f₀ := by
  let dL : X → Y → ℝ → ℝ := fun x y t ↦ |lossDeriv L x y t|
  have hdL_meas : Measurable (fun p : (X × Y) × ℝ ↦ lossDeriv L p.1.1 p.1.2 p.2) :=
    measurable_lossDeriv hL hdiff
  have hL' : IsSupervisedLoss dL :=
    isSupervisedLoss_iff.mpr ⟨continuous_abs.measurable.comp hdL_meas, fun _ _ _ ↦ abs_nonneg _⟩
  have hdL0_int : Integrable (fun q : X × Y ↦ |lossDeriv L q.1 q.2 (f₀ q.1)|) P :=
    integrable_loss_of_memLp_top hL' hnem' (Lp.memLp f₀)
  have hdL0_meas : AEMeasurable (fun q : X × Y ↦ lossDeriv L q.1 q.2 (f₀ q.1)) P :=
    hdL_meas.comp_aemeasurable
      (measurable_id.aemeasurable.prodMk
        ((Lp.aestronglyMeasurable f₀).aemeasurable.comp_measurable measurable_fst))
  have hprod_int : ∀ g : Lp ℝ ∞ (P.map Prod.fst),
      Integrable (fun q : X × Y ↦ g q.1 * lossDeriv L q.1 q.2 (f₀ q.1)) P := fun g ↦ by
    have hg_meas : AEMeasurable (fun q : X × Y ↦ g q.1) P :=
      (Lp.aestronglyMeasurable g).aemeasurable.comp_measurable measurable_fst
    have hae_g : ∀ᵐ q ∂P, |g q.1| ≤ ‖g‖ :=
      ae_of_ae_map (p := fun x ↦ |g x| ≤ ‖g‖) measurable_fst.aemeasurable
        (by simpa [Lp.norm_def] using ae_abs_le_eLpNorm_top_toReal (Lp.memLp g))
    refine Integrable.mono' (hdL0_int.const_mul ‖g‖) (hg_meas.mul hdL0_meas).aestronglyMeasurable ?_
    filter_upwards [hae_g] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  let C0 : ℝ := ∫ q : X × Y, |lossDeriv L q.1 q.2 (f₀ q.1)| ∂P
  let Dlin : Lp ℝ ∞ (P.map Prod.fst) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ q : X × Y, g q.1 * lossDeriv L q.1 q.2 (f₀ q.1) ∂P
      map_add' := fun g₁ g₂ ↦ by
        have hcoe : (⇑(g₁ + g₂) : X → ℝ) =ᵐ[P.map Prod.fst] ⇑g₁ + ⇑g₂ := Lp.coeFn_add g₁ g₂
        have hae : ∀ᵐ q ∂P, (g₁ + g₂) q.1 * lossDeriv L q.1 q.2 (f₀ q.1) =
            g₁ q.1 * lossDeriv L q.1 q.2 (f₀ q.1) + g₂ q.1 * lossDeriv L q.1 q.2 (f₀ q.1) := by
          filter_upwards [ae_of_ae_map (p := fun x ↦ (g₁ + g₂) x = g₁ x + g₂ x)
            measurable_fst.aemeasurable hcoe] with q hq
          rw [hq, add_mul]
        rw [integral_congr_ae hae, integral_add (hprod_int g₁) (hprod_int g₂)]
      map_smul' := fun c g ↦ by
        have hcoe : (⇑(c • g) : X → ℝ) =ᵐ[P.map Prod.fst] c • ⇑g := Lp.coeFn_smul c g
        have hae : ∀ᵐ q ∂P, (c • g) q.1 * lossDeriv L q.1 q.2 (f₀ q.1) =
            c * (g q.1 * lossDeriv L q.1 q.2 (f₀ q.1)) := by
          filter_upwards [ae_of_ae_map (p := fun x ↦ (c • g) x = c * g x)
            measurable_fst.aemeasurable hcoe] with q hq
          rw [hq, mul_assoc]
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
  have hD_bound : ∀ g : Lp ℝ ∞ (P.map Prod.fst), ‖Dlin g‖ ≤ C0 * ‖g‖ := fun g ↦ by
    have hae_g : ∀ᵐ q ∂P, |g q.1| ≤ ‖g‖ :=
      ae_of_ae_map (p := fun x ↦ |g x| ≤ ‖g‖) measurable_fst.aemeasurable
        (by simpa [Lp.norm_def] using ae_abs_le_eLpNorm_top_toReal (Lp.memLp g))
    have hnorm : ‖Dlin g‖ ≤ ∫ q : X × Y, |g q.1 * lossDeriv L q.1 q.2 (f₀ q.1)| ∂P := by
      simpa [Dlin, Real.norm_eq_abs] using abs_integral_le_integral_abs
        (f := fun q : X × Y ↦ g q.1 * lossDeriv L q.1 q.2 (f₀ q.1)) (μ := P)
    have hint_norm : Integrable (fun q : X × Y ↦ |g q.1 * lossDeriv L q.1 q.2 (f₀ q.1)|) P :=
      (hprod_int g).norm
    have hmono : ∫ q : X × Y, |g q.1 * lossDeriv L q.1 q.2 (f₀ q.1)| ∂P ≤
        ∫ q : X × Y, ‖g‖ * |lossDeriv L q.1 q.2 (f₀ q.1)| ∂P := by
      refine integral_mono_ae hint_norm (hdL0_int.const_mul ‖g‖) ?_
      filter_upwards [hae_g] with q hq
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    rw [integral_const_mul, mul_comm ‖g‖ C0] at hmono
    exact hnorm.trans hmono
  let D : Lp ℝ ∞ (P.map Prod.fst) →L[ℝ] ℝ := Dlin.mkContinuous C0 hD_bound
  refine ⟨D, fun g ↦ rfl, ?_⟩
  rw [hasFDerivAt_iff_tendsto, Filter.tendsto_iff_seq_tendsto]
  intro f_seq hf_tend
  rcases isPIntegrableNemitskiLoss_iff.mp hnem' with
    ⟨b', h', _, hb'_int, hb'_nn, hh'_mono, hh'_nn, h'bound⟩
  let r₀ : ℝ := ‖f₀‖ + 1
  have hr₀_nn : 0 ≤ r₀ := by positivity
  let bound : X × Y → ℝ := fun q ↦ b' q + h' r₀ + |lossDeriv L q.1 q.2 (f₀ q.1)|
  have hbound_int : Integrable bound P :=
    (hb'_int.add (integrable_const (h' r₀))).add hdL0_int
  have hnorm_tend : Tendsto (fun n ↦ ‖f_seq n - f₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf_tend
  have hev_ball : ∀ᶠ n in atTop, ‖f_seq n - f₀‖ ≤ 1 :=
    (tendsto_order.1 hnorm_tend).2 1 zero_lt_one |>.mono fun n hn ↦ hn.le
  let Δ : ℕ → X × Y → ℝ := fun n q ↦
    ‖f_seq n - f₀‖⁻¹ *
      (L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) -
        (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1))
  have hΔ_eq : ∀ n, ‖f_seq n - f₀‖⁻¹ * ‖risk L P (f_seq n) - risk L P f₀ - D (f_seq n - f₀)‖ =
      ‖∫ q : X × Y, Δ n q ∂P‖ := fun n ↦ by
    have hint1 := integrable_loss_of_memLp_top hL hnem (Lp.memLp (f_seq n))
    have hint0 := integrable_loss_of_memLp_top hL hnem (Lp.memLp f₀)
    have hintD := hprod_int (f_seq n - f₀)
    have hcoe : (⇑(f_seq n - f₀) : X → ℝ) =ᵐ[P.map Prod.fst] ⇑(f_seq n) - ⇑f₀ :=
      Lp.coeFn_sub (f_seq n) f₀
    have hintD_eq : D (f_seq n - f₀) =
        ∫ q : X × Y, (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1) ∂P := by
      change ∫ q : X × Y, (f_seq n - f₀) q.1 * lossDeriv L q.1 q.2 (f₀ q.1) ∂P = _
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map (p := fun x ↦ (f_seq n - f₀) x = f_seq n x - f₀ x)
        measurable_fst.aemeasurable hcoe] with q hq
      rw [hq]
    have hintD' :
        Integrable (fun q : X × Y ↦ (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)) P := by
      refine hintD.congr ?_
      filter_upwards [ae_of_ae_map (p := fun x ↦ (f_seq n - f₀) x = f_seq n x - f₀ x)
        measurable_fst.aemeasurable hcoe] with q hq
      rw [hq]
    have hsub_int : risk L P (f_seq n) - risk L P f₀ - D (f_seq n - f₀) =
        ∫ q : X × Y, (L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) -
          (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)) ∂P := by
      rw [risk_apply, risk_apply, hintD_eq,
        ← integral_sub (f := fun p : X × Y ↦ L p.1 p.2 (f_seq n p.1))
          (g := fun p : X × Y ↦ L p.1 p.2 (f₀ p.1)) hint1 hint0,
        ← integral_sub (f := fun p : X × Y ↦ L p.1 p.2 (f_seq n p.1) - L p.1 p.2 (f₀ p.1))
          (g := fun q : X × Y ↦ (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1))
          (hint1.sub hint0) hintD']
    rw [hsub_int]
    have h_nonneg : 0 ≤ ‖f_seq n - f₀‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    calc ‖f_seq n - f₀‖⁻¹ *
          ‖∫ q : X × Y, (L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) -
            (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)) ∂P‖
        = ‖‖f_seq n - f₀‖⁻¹‖ *
            ‖∫ q : X × Y, (L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) -
              (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)) ∂P‖ := by
            rw [Real.norm_of_nonneg h_nonneg]
      _ = ‖‖f_seq n - f₀‖⁻¹ •
            ∫ q : X × Y, (L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) -
              (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)) ∂P‖ := by
            rw [norm_smul]
      _ = ‖∫ q : X × Y, Δ n q ∂P‖ := by
            rw [← integral_smul]
            rfl
  have hΔ_meas : ∀ n : ℕ, AEStronglyMeasurable (Δ n) P := fun n ↦ by
    have h1 : AEStronglyMeasurable (fun q : X × Y ↦ L q.1 q.2 (f_seq n q.1)) P :=
      (hL.aemeasurable_eval
        (Lp.aestronglyMeasurable (f_seq n)).aemeasurable).aestronglyMeasurable
    have h0 : AEStronglyMeasurable (fun q : X × Y ↦ L q.1 q.2 (f₀ q.1)) P :=
      (hL.aemeasurable_eval (Lp.aestronglyMeasurable f₀).aemeasurable).aestronglyMeasurable
    have hfdiff : AEMeasurable (fun q : X × Y ↦ f_seq n q.1 - f₀ q.1) P :=
      ((Lp.aestronglyMeasurable (f_seq n)).sub
        (Lp.aestronglyMeasurable f₀)).aemeasurable.comp_measurable measurable_fst
    exact ((h1.sub h0).sub (hfdiff.mul hdL0_meas).aestronglyMeasurable).const_mul _
  have hΔ_bound : ∀ᶠ n in atTop, ∀ᵐ q ∂P, ‖Δ n q‖ ≤ bound q := by
    filter_upwards [hev_ball] with n hn_ball
    have hae_diff : ∀ᵐ q ∂P, |f_seq n q.1 - f₀ q.1| ≤ ‖f_seq n - f₀‖ :=
      ae_of_ae_map (p := fun x ↦ |f_seq n x - f₀ x| ≤ ‖f_seq n - f₀‖) measurable_fst.aemeasurable
        (by simpa [dist_eq_norm] using ae_abs_sub_le_dist_Lp_top (f_seq n) f₀)
    have hae_f0 : ∀ᵐ q ∂P, |f₀ q.1| ≤ ‖f₀‖ :=
      ae_of_ae_map (p := fun x ↦ |f₀ x| ≤ ‖f₀‖) measurable_fst.aemeasurable
        (by simpa [Lp.norm_def] using ae_abs_le_eLpNorm_top_toReal (Lp.memLp f₀))
    filter_upwards [hae_diff, hae_f0] with q hqd hqf0
    by_cases hn0 : ‖f_seq n - f₀‖ = 0
    · simp only [Δ, hn0, inv_zero, zero_mul, norm_zero]
      exact add_nonneg (add_nonneg (hb'_nn q) (hh'_nn r₀ hr₀_nn)) (abs_nonneg _)
    · have hn_pos : 0 < ‖f_seq n - f₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn0)
      have hfn_le : |f_seq n q.1| ≤ r₀ := by
        calc |f_seq n q.1| ≤ |f₀ q.1| + |f_seq n q.1 - f₀ q.1| := by
              simpa [add_sub_cancel] using abs_add_le (f₀ q.1) (f_seq n q.1 - f₀ q.1)
          _ ≤ ‖f₀‖ + ‖f_seq n - f₀‖ := add_le_add hqf0 hqd
          _ ≤ r₀ := add_le_add_right hn_ball ‖f₀‖
      have hmvt : ∃ ξ : ℝ, |ξ| ≤ r₀ ∧
          |L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1)| ≤
            |f_seq n q.1 - f₀ q.1| * |lossDeriv L q.1 q.2 ξ| := by
        have h0r : ‖f₀‖ ≤ r₀ := by linarith
        have hdiff_pt := isDifferentiableLoss_iff.mp hdiff q.1 q.2
        rcases lt_trichotomy (f₀ q.1) (f_seq n q.1) with hlt | heq | hgt
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (L q.1 q.2)
            (fun z ↦ deriv (L q.1 q.2) z) hlt hdiff_pt.continuous.continuousOn
            fun z _ ↦ (hdiff_pt z).hasDerivAt
          refine ⟨ξ, abs_le.mpr ⟨by linarith [hξ_mem.1, neg_abs_le (f₀ q.1), hqf0.trans h0r],
            by linarith [hξ_mem.2, le_abs_self (f_seq n q.1), hfn_le]⟩, ?_⟩
          have hmul : L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) =
              (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 ξ := by
            rw [lossDeriv_apply, hξ_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
          rw [hmul, abs_mul]
        · exact ⟨f₀ q.1, hqf0.trans h0r, by simp [heq]⟩
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (L q.1 q.2)
            (fun z ↦ deriv (L q.1 q.2) z) hgt hdiff_pt.continuous.continuousOn
            fun z _ ↦ (hdiff_pt z).hasDerivAt
          refine ⟨ξ, abs_le.mpr ⟨by linarith [hξ_mem.1, neg_abs_le (f_seq n q.1), hfn_le],
            by linarith [hξ_mem.2, le_abs_self (f₀ q.1), hqf0.trans h0r]⟩, ?_⟩
          have hmul : L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) =
              (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 ξ := by
            have heq' := congrArg (· * (f₀ q.1 - f_seq n q.1)) hξ_eq
            change deriv (L q.1 q.2) ξ * (f₀ q.1 - f_seq n q.1) =
              ((L q.1 q.2 (f₀ q.1) - L q.1 q.2 (f_seq n q.1)) / (f₀ q.1 - f_seq n q.1)) *
                (f₀ q.1 - f_seq n q.1) at heq'
            rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at heq'
            rw [lossDeriv_apply]
            linarith
          rw [hmul, abs_mul]
      obtain ⟨ξ, hξ_le, hmv⟩ := hmvt
      have hd_le : |lossDeriv L q.1 q.2 ξ| ≤ b' q + h' r₀ :=
        (h'bound q.1 q.2 ξ).trans
          (add_le_add_right (hh'_mono (abs_nonneg ξ) hr₀_nn hξ_le) (b' q))
      have hratio_le : |f_seq n q.1 - f₀ q.1| / ‖f_seq n - f₀‖ ≤ 1 :=
        (div_le_one hn_pos).mpr hqd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_eq_div]
      calc |L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) -
              (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)| / ‖f_seq n - f₀‖
          ≤ (|L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1)| +
              |f_seq n q.1 - f₀ q.1| * |lossDeriv L q.1 q.2 (f₀ q.1)|) / ‖f_seq n - f₀‖ := by
            refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
            calc |L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1) -
                    (f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)|
                ≤ |L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1)| +
                    |(f_seq n q.1 - f₀ q.1) * lossDeriv L q.1 q.2 (f₀ q.1)| := abs_sub _ _
              _ = _ := by rw [abs_mul]
        _ ≤ (|f_seq n q.1 - f₀ q.1| * (b' q + h' r₀) +
              |f_seq n q.1 - f₀ q.1| * |lossDeriv L q.1 q.2 (f₀ q.1)|) / ‖f_seq n - f₀‖ := by
            refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
            exact add_le_add_left
              (hmv.trans (mul_le_mul_of_nonneg_left hd_le (abs_nonneg _))) _
        _ = (|f_seq n q.1 - f₀ q.1| / ‖f_seq n - f₀‖) *
              (b' q + h' r₀ + |lossDeriv L q.1 q.2 (f₀ q.1)|) := by ring
        _ ≤ 1 * (b' q + h' r₀ + |lossDeriv L q.1 q.2 (f₀ q.1)|) :=
            mul_le_mul_of_nonneg_right hratio_le
              (add_nonneg (add_nonneg (hb'_nn q) (hh'_nn r₀ hr₀_nn)) (abs_nonneg _))
        _ = bound q := one_mul _
  have hΔ_lim : ∀ᵐ q ∂P, Tendsto (fun n ↦ Δ n q) atTop (𝓝 0) := by
    have hae_all_diff : ∀ᵐ q ∂P, ∀ n, |f_seq n q.1 - f₀ q.1| ≤ ‖f_seq n - f₀‖ := by
      have hae_n : ∀ n, ∀ᵐ q ∂P, |f_seq n q.1 - f₀ q.1| ≤ ‖f_seq n - f₀‖ := fun n ↦
        ae_of_ae_map (p := fun x ↦ |f_seq n x - f₀ x| ≤ ‖f_seq n - f₀‖)
          measurable_fst.aemeasurable
          (by simpa [dist_eq_norm] using ae_abs_sub_le_dist_Lp_top (f_seq n) f₀)
      exact ae_all_iff.mpr hae_n
    filter_upwards [hae_all_diff] with q hq
    have h_abs_tend : Tendsto (fun n ↦ |Δ n q|) atTop (𝓝 0) := by
      have h_slope_diff :
          Tendsto (fun t : ℝ ↦
              |t⁻¹ * (L q.1 q.2 (f₀ q.1 + t) - L q.1 q.2 (f₀ q.1)) - lossDeriv L q.1 q.2 (f₀ q.1)|)
            (𝓝[≠] 0) (𝓝 0) := by
        have hs :=
          (isDifferentiableLoss_iff.mp hdiff q.1 q.2 (f₀ q.1)).hasDerivAt.tendsto_slope_zero
        rw [← lossDeriv_apply L q.1 q.2 (f₀ q.1)] at hs
        have hs0 : Tendsto (fun t : ℝ ↦
            t⁻¹ * (L q.1 q.2 (f₀ q.1 + t) - L q.1 q.2 (f₀ q.1)) - lossDeriv L q.1 q.2 (f₀ q.1))
            (𝓝[≠] 0) (𝓝 0) := by
          simpa [smul_eq_mul, sub_self] using hs.sub_const (lossDeriv L q.1 q.2 (f₀ q.1))
        simpa [abs_zero] using hs0.abs
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp h_slope_diff ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_tend δ hδ_pos
      refine ⟨N, fun n hn ↦ ?_⟩
      by_cases hfn0 : f_seq n q.1 = f₀ q.1
      · simp [Δ, hfn0, hε]
      · have hd_ne : f_seq n q.1 - f₀ q.1 ≠ 0 := sub_ne_zero.mpr hfn0
        have hn_pos : 0 < ‖f_seq n - f₀‖ :=
          lt_of_lt_of_le (abs_pos.mpr hd_ne) (hq n)
        have hd_lt : dist (f_seq n q.1 - f₀ q.1) 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          exact (hq n).trans_lt (by simpa [Real.dist_eq] using hN n hn)
        have h_est := hδ hd_ne hd_lt
        have hΔ_abs : |Δ n q| ≤
            |(f_seq n q.1 - f₀ q.1)⁻¹ * (L q.1 q.2 (f₀ q.1 + (f_seq n q.1 - f₀ q.1)) -
              L q.1 q.2 (f₀ q.1)) - lossDeriv L q.1 q.2 (f₀ q.1)| := by
          have h_fact : Δ n q = ((f_seq n q.1 - f₀ q.1) / ‖f_seq n - f₀‖) *
              ((f_seq n q.1 - f₀ q.1)⁻¹ * (L q.1 q.2 (f_seq n q.1) - L q.1 q.2 (f₀ q.1)) -
                lossDeriv L q.1 q.2 (f₀ q.1)) := by
            dsimp only [Δ]
            field_simp [hd_ne, hn_pos.ne']
          rw [h_fact, abs_mul, abs_div, abs_of_nonneg (norm_nonneg _), add_sub_cancel]
          exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn_pos).mpr (hq n))
        rw [Real.dist_eq, sub_zero, abs_abs] at h_est ⊢
        exact hΔ_abs.trans_lt h_est
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [sub_zero, Real.norm_eq_abs] using h_abs_tend
  have hint_zero : Tendsto (fun n ↦ ∫ q : X × Y, Δ n q ∂P) atTop (𝓝 (∫ _ : X × Y, (0 : ℝ) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence bound (.of_forall hΔ_meas)
      hΔ_bound hbound_int hΔ_lim
  simp only [integral_zero] at hint_zero
  have hnorm_zero : Tendsto (fun n ↦ ‖∫ q : X × Y, Δ n q ∂P‖) atTop (𝓝 0) := by
    simpa using hint_zero.norm
  have hgoal_seq : (fun n ↦ ‖f_seq n - f₀‖⁻¹ *
      |∫ p : X × Y, L p.1 p.2 (f_seq n p.1) ∂P - ∫ p : X × Y, L p.1 p.2 (f₀ p.1) ∂P -
        (D (f_seq n) - D f₀)|) =
      fun n ↦ ‖∫ q : X × Y, Δ n q ∂P‖ := funext fun n ↦ by
    rw [← D.map_sub (f_seq n) f₀, ← risk_apply L P (f_seq n), ← risk_apply L P f₀,
      ← Real.norm_eq_abs, hΔ_eq n]
  simpa [Function.comp_def, hgoal_seq] using hnorm_zero

end RiskInheritance

end PaperLib.Statistics
