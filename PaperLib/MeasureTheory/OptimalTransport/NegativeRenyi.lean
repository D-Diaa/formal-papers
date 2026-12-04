module

public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Divergence
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Convex.Uniform.Rpow

/-!
# Negative-Parameter Rényi Power Entropy

The negative-parameter Rényi power entropy $S_{N,\mu}(\nu) \in [0, \infty]$ of $\nu$ relative to
$\mu$ for $N < 0$, defined via the supercritical Hellinger integral $H_{1 - N^{-1}}(\nu \Vert \mu)$
(`InformationTheory.hellingerIntegral`).

## Main declarations

* `MeasureTheory.negRenyiEntropy`, `MeasureTheory.negRenyiEntropy_def`,
  `MeasureTheory.negRenyiEntropy_of_ac`, `MeasureTheory.negRenyiEntropy_of_not_ac`,
  `MeasureTheory.negRenyiEntropy_withDensity`, `MeasureTheory.negRenyiEntropy_self`,
  `MeasureTheory.one_le_negRenyiEntropy`, `MeasureTheory.negRenyiEntropy_lt_top_imp_ac`,
  `MeasureTheory.negRenyiEntropy_cond`, `MeasureTheory.negRenyiEntropy_mono_dim`,
  `MeasureTheory.negRenyiEntropy_le_of_le_smul`
* `MeasureTheory.negRenyiEntropy_map_le`, `MeasureTheory.measure_le_of_negRenyiEntropy`,
  `MeasureTheory.exists_delta_measure_compl_lt_of_negRenyiEntropy_le`,
  `MeasureTheory.isTightMeasureSet_of_negRenyiEntropy_le`,
  `MeasureTheory.rpow_mul_negRenyiEntropy_cond_le`
* `MeasureTheory.negRenyiEntropy_eq_iSup_boundedContinuousFunction`,
  `MeasureTheory.lowerSemicontinuous_negRenyiEntropy`, `MeasureTheory.negRenyiEntropy_le_liminf`,
  `MeasureTheory.tendsto_negRenyiEntropy_cond`
* `MeasureTheory.partitionAverage`, `MeasureTheory.partitionAverage_def`,
  `MeasureTheory.isProbabilityMeasure_partitionAverage`,
  `MeasureTheory.negRenyiEntropy_partitionAverage_le`,
  `MeasureTheory.wassersteinEDist_two_partitionAverage_le`
* `MeasureTheory.tendsto_integral_abs_rnDeriv_sub_of_tendsto_negRenyiEntropy`,
  `MeasureTheory.tendsto_lintegral_edist_rnDeriv_of_limsup_negRenyiEntropy`,
  `MeasureTheory.negRenyiEntropy_finTwo_witness`
-/

@[expose] public section

open Filter Function Set Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction ProbabilityTheory

namespace MeasureTheory

private lemma one_lt_one_sub_inv {N : ℝ} (hN : N < 0) : 1 < 1 - N⁻¹ := by
  linarith [inv_lt_zero.2 hN]

private lemma pos_one_sub_inv {N : ℝ} (hN : N < 0) : 0 < 1 - N⁻¹ :=
  zero_lt_one.trans (one_lt_one_sub_inv hN)

private lemma holderConjugate_one_sub_inv {N : ℝ} (hN : N < 0) :
    (1 - N⁻¹).HolderConjugate (1 - N) := by
  refine Real.holderConjugate_iff.2 ⟨one_lt_one_sub_inv hN, ?_⟩
  have hN1 : N - 1 ≠ 0 := by linarith
  have h1N : 1 - N ≠ 0 := by linarith
  rw [inv_eq_one_div, show 1 - N⁻¹ = (N - 1) / N by field_simp [hN.ne], one_div_div,
    inv_eq_one_div]
  field_simp [hN1, h1N]; ring

/-! ### Definition and basic evaluation API -/

section Basic
variable {X : Type*} [MeasurableSpace X]

/-- The **negative-parameter Rényi power entropy** $S_{N,\mu}(\nu) \in [0, \infty]$ of $\nu$
with respect to $\mu$ for $N < 0$, defined via `InformationTheory.hellingerIntegral`. -/
noncomputable def negRenyiEntropy (N : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  InformationTheory.hellingerIntegral (1 - N⁻¹) ν μ

/-- Definitional unfolding of `negRenyiEntropy` as `InformationTheory.hellingerIntegral`. -/
theorem negRenyiEntropy_def (N : ℝ) (μ ν : Measure X) :
    negRenyiEntropy N μ ν = InformationTheory.hellingerIntegral (1 - N⁻¹) ν μ := rfl

/-- For $N < 0$ and $\nu \ll \mu$, $S_{N,\mu}(\nu) = \int (d\nu/d\mu)^{1 - N^{-1}} \, d\mu$. -/
theorem negRenyiEntropy_of_ac {N : ℝ} (hN : N < 0) {μ ν : Measure X} (hνμ : ν ≪ μ) :
    negRenyiEntropy N μ ν = ∫⁻ x, ν.rnDeriv μ x ^ (1 - N⁻¹) ∂μ :=
  InformationTheory.hellingerIntegral_of_one_lt_of_ac (one_lt_one_sub_inv hN) hνμ

/-- For $N < 0$, $\nu \not\ll \mu$ forces $S_{N,\mu}(\nu) = \infty$. -/
theorem negRenyiEntropy_of_not_ac {N : ℝ} (hN : N < 0) {μ ν : Measure X} (h : ¬ ν ≪ μ) :
    negRenyiEntropy N μ ν = ⊤ :=
  InformationTheory.hellingerIntegral_of_one_lt_of_not_ac (one_lt_one_sub_inv hN) h

/-- For $N < 0$, $\sigma$-finite $\mu$, and a.e.-measurable $f$,
$S_{N,\mu}(f \, \mu) = \int f^{1 - N^{-1}} \, d\mu$. -/
theorem negRenyiEntropy_withDensity {N : ℝ} (hN : N < 0) {μ : Measure X} [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    negRenyiEntropy N μ (μ.withDensity f) = ∫⁻ x, f x ^ (1 - N⁻¹) ∂μ :=
  InformationTheory.hellingerIntegral_withDensity hf (pos_one_sub_inv hN)

/-- For $N < 0$ and $\sigma$-finite $\mu$, $S_{N,\mu}(\mu) = \mu(X)$. -/
@[simp, grind =]
theorem negRenyiEntropy_self {N : ℝ} (hN : N < 0) (μ : Measure X) [SigmaFinite μ] :
    negRenyiEntropy N μ μ = μ Set.univ :=
  InformationTheory.hellingerIntegral_self μ (pos_one_sub_inv hN).le

/-- For $N < 0$ and probability measures $\mu, \nu$, $1 \le S_{N,\mu}(\nu)$. -/
theorem one_le_negRenyiEntropy {N : ℝ} (hN : N < 0) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 1 ≤ negRenyiEntropy N μ ν :=
  InformationTheory.one_le_hellingerIntegral (one_lt_one_sub_inv hN)

/-- For $N < 0$, finiteness $S_{N,\mu}(\nu) < \infty$ implies $\nu \ll \mu$. -/
theorem negRenyiEntropy_lt_top_imp_ac {N : ℝ} (hN : N < 0) {μ ν : Measure X}
    (h : negRenyiEntropy N μ ν < ⊤) : ν ≪ μ :=
  by_contra fun hnot ↦ h.ne (negRenyiEntropy_of_not_ac hN hnot)

/-- For $N < 0$, $\sigma$-finite $\mu$, and measurable $B$ with $0 < \mu(B) < \infty$,
$S_{N,\mu}(\mu[\,\cdot \mid B]) = \mu(B)^{1/N}$. -/
theorem negRenyiEntropy_cond {N : ℝ} (hN : N < 0) {μ : Measure X} [SigmaFinite μ]
    {B : Set X} (hB : MeasurableSet B) (hμB : μ B ≠ 0) (hμB' : μ B ≠ ⊤) :
    negRenyiEntropy N μ (μ[|B]) = μ B ^ N⁻¹ := by
  have hp := pos_one_sub_inv hN
  have hcond_eq : μ[|B] = μ.withDensity (B.indicator fun _ ↦ (μ B)⁻¹) := by
    ext s hs; rw [cond_apply hB, withDensity_apply _ hs, lintegral_indicator hB,
      Measure.restrict_restrict hB, lintegral_const, Measure.restrict_apply_univ, Set.inter_comm]
  rw [hcond_eq, negRenyiEntropy_withDensity hN (measurable_const.indicator hB).aemeasurable,
    show (fun x ↦ B.indicator (fun _ ↦ (μ B)⁻¹) x ^ (1 - N⁻¹)) =
      B.indicator fun _ ↦ (μ B)⁻¹ ^ (1 - N⁻¹) from funext fun x ↦ by
        by_cases hx : x ∈ B <;> simp [hx, ENNReal.zero_rpow_of_pos hp],
    lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, ENNReal.inv_rpow,
    ← ENNReal.rpow_neg]
  conv_rhs => rw [show N⁻¹ = -(1 - N⁻¹) + 1 by ring]
  rw [ENNReal.rpow_add _ _ hμB hμB', ENNReal.rpow_one]

/-- **Dimension monotonicity**: for probability measures $\mu, \nu$ and $N_1 \le N_2 < 0$,
$S_{N_1,\mu}(\nu) \le S_{N_2,\mu}(\nu)$. -/
theorem negRenyiEntropy_mono_dim {N₁ N₂ : ℝ} (hN₁ : N₁ ≤ N₂) (hN₂ : N₂ < 0)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    negRenyiEntropy N₁ μ ν ≤ negRenyiEntropy N₂ μ ν := by
  have hN₁0 := hN₁.trans_lt hN₂
  by_cases hνμ : ν ≪ μ; swap; · rw [negRenyiEntropy_of_not_ac hN₂ hνμ]; exact le_top
  have hp₁ := pos_one_sub_inv hN₁0; have hp₂ := pos_one_sub_inv hN₂
  have hinv_le : N₂⁻¹ ≤ N₁⁻¹ := by
    rw [← neg_le_neg_iff, ← inv_neg, ← inv_neg]
    exact inv_anti₀ (neg_pos.2 hN₂) (neg_le_neg hN₁)
  set p₁ := 1 - N₁⁻¹; set p₂ := 1 - N₂⁻¹
  have hθ_le : p₁ / p₂ ≤ 1 := (div_le_one hp₂).2 (by linarith)
  rw [negRenyiEntropy_of_ac hN₁0 hνμ, negRenyiEntropy_of_ac hN₂ hνμ]
  have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    ((Measure.measurable_rnDeriv ν μ).pow_const p₂).aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (div_pos hp₁ hp₂).le (sub_nonneg.2 hθ_le)
    (add_sub_cancel _ 1)
  have hrew : (fun x ↦ ν.rnDeriv μ x ^ p₁) =
      fun x ↦ (ν.rnDeriv μ x ^ p₂) ^ (p₁ / p₂) * (1 : ℝ≥0∞) ^ (1 - p₁ / p₂) :=
    funext fun x ↦ by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₂.ne', ENNReal.one_rpow, mul_one]
  rw [hrew]
  have hle :
      ∫⁻ x, (ν.rnDeriv μ x ^ p₂) ^ (p₁ / p₂) * (1 : ℝ≥0∞) ^ (1 - p₁ / p₂) ∂μ ≤
        (∫⁻ x, ν.rnDeriv μ x ^ p₂ ∂μ) ^ (p₁ / p₂) := by
    simpa [lintegral_const, measure_univ, ENNReal.one_rpow] using hhold
  exact hle.trans <| (ENNReal.rpow_le_rpow_of_exponent_le
    ((negRenyiEntropy_of_ac hN₂ hνμ) ▸ one_le_negRenyiEntropy hN₂) hθ_le).trans_eq
    (ENNReal.rpow_one _)

/-- **Bounded-density upper bound**: if $\nu \le c \, \mu$ and $N < 0$, then
$S_{N,\mu}(\nu) \le c^{-N^{-1}} \nu(X)$. -/
theorem negRenyiEntropy_le_of_le_smul {N : ℝ} (hN : N < 0) {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0∞} (h : ν ≤ c • μ) :
    negRenyiEntropy N μ ν ≤ c ^ (-N⁻¹) * ν Set.univ := by
  have hνμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
    le_antisymm ((h s).trans (by simp [hμs])) bot_le
  have hsmul : c • μ = μ.withDensity (fun _ ↦ c) := by
    ext s hs; simp [smul_apply, smul_eq_mul]
  have hmono : ν.rnDeriv μ ≤ᵐ[μ] (μ.withDensity (fun _ ↦ c)).rnDeriv μ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν μ)
      fun s hs _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' hνμ hs, ← hsmul]
        exact (h s).trans_eq (by
          rw [hsmul, Measure.setLIntegral_rnDeriv' (withDensity_absolutelyContinuous μ _) hs])
  rw [negRenyiEntropy_of_ac hN hνμ, ← Measure.lintegral_rnDeriv hνμ,
    ← lintegral_const_mul _ (Measure.measurable_rnDeriv ν μ)]
  refine lintegral_mono_ae ?_
  filter_upwards [hmono, Measure.rnDeriv_withDensity μ measurable_const,
    Measure.rnDeriv_ne_top ν μ] with x h1 h2 hxtop
  rcases eq_or_ne (ν.rnDeriv μ x) 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos (pos_one_sub_inv hN)]
  · rw [show (1 : ℝ) - N⁻¹ = -N⁻¹ + 1 by ring, ENNReal.rpow_add _ _ h0 hxtop,
      ENNReal.rpow_one]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (h1.trans_eq h2)
      (neg_pos.2 (inv_lt_zero.2 hN)).le) _

private lemma rnDeriv_rpow_ae_ofReal {N : ℝ} (hN : N < 0) (μ ν : Measure X) [SigmaFinite ν] :
    (fun x ↦ ENNReal.ofReal ((ν.rnDeriv μ x).toReal ^ (1 - N⁻¹))) =ᵐ[μ]
      fun x ↦ ν.rnDeriv μ x ^ (1 - N⁻¹) := by
  filter_upwards [Measure.rnDeriv_ne_top ν μ] with x hx
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (pos_one_sub_inv hN).le,
    ENNReal.ofReal_toReal hx]

private lemma rnDeriv_rpow_integrable_of_negRenyiEntropy_lt_top {N : ℝ} (hN : N < 0)
    {μ ν : Measure X} [SigmaFinite ν] (hfin : negRenyiEntropy N μ ν < ⊤) :
    Integrable (fun x ↦ (ν.rnDeriv μ x).toReal ^ (1 - N⁻¹)) μ := by
  rw [negRenyiEntropy_of_ac hN (negRenyiEntropy_lt_top_imp_ac hN hfin)] at hfin
  exact ⟨((Measure.measurable_rnDeriv ν μ).ennreal_toReal.pow_const _).aestronglyMeasurable,
    (lintegral_congr_ae <| (rnDeriv_rpow_ae_ofReal hN μ ν).mono fun _ hx ↦
      (Real.eNorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans hx).trans_lt hfin⟩

private lemma negRenyiEntropy_eq_integral_rpow {N : ℝ} (hN : N < 0)
    {μ ν : Measure X} [SigmaFinite ν] (hfin : negRenyiEntropy N μ ν < ⊤) :
    (negRenyiEntropy N μ ν).toReal = ∫ x, (ν.rnDeriv μ x).toReal ^ (1 - N⁻¹) ∂μ := by
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ofReal_integral_eq_lintegral_ofReal
      (rnDeriv_rpow_integrable_of_negRenyiEntropy_lt_top hN hfin)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _),
    negRenyiEntropy_of_ac hN (negRenyiEntropy_lt_top_imp_ac hN hfin),
    lintegral_congr_ae (rnDeriv_rpow_ae_ofReal hN μ ν)]

private lemma integrable_rnDeriv_mul {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hνμ : ν ≪ μ) {g : X → ℝ} (hg : Integrable g ν) :
    Integrable (fun x ↦ (ν.rnDeriv μ x).toReal * g x) μ := by
  have h1 := (integrable_withDensity_iff_integrable_smul' (E := ℝ)
    (Measure.measurable_rnDeriv ν μ) (Measure.rnDeriv_lt_top ν μ) (g := g)).1
  rw [Measure.withDensity_rnDeriv_eq ν μ hνμ] at h1; simpa [smul_eq_mul] using h1 hg

private lemma integral_rnDeriv_mul {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hνμ : ν ≪ μ) (g : X → ℝ) :
    ∫ x, (ν.rnDeriv μ x).toReal * g x ∂μ = ∫ x, g x ∂ν := by
  have h1 := integral_withDensity_eq_integral_toReal_smul (E := ℝ)
    (Measure.measurable_rnDeriv ν μ) (Measure.rnDeriv_lt_top ν μ) g
  rw [Measure.withDensity_rnDeriv_eq ν μ hνμ] at h1; simpa [smul_eq_mul] using h1.symm

end Basic

/-! ### Pushforward contraction, tail control, tightness, and conditioning -/

section PushforwardTailCond
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Data-processing inequality**: for $N < 0$, finite measures $\mu, \nu$, and measurable
$p : X \to Y$, $S_{N, p_* \mu}(p_* \nu) \le S_{N,\mu}(\nu)$. -/
theorem negRenyiEntropy_map_le {N : ℝ} (hN : N < 0) {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : X → Y} (hp : Measurable p) :
    negRenyiEntropy N (μ.map p) (ν.map p) ≤ negRenyiEntropy N μ ν :=
  InformationTheory.hellingerIntegral_map_le (one_lt_one_sub_inv hN) hp

/-- **Hölder tail control**: for $N < 0$, finite $\mu$, $\sigma$-finite $\nu \ll \mu$, and any
$A \subseteq X$, $\nu(A) \le S_{N,\mu}(\nu)^{1/(1 - N^{-1})} \, \mu(A)^{1/(1 - N)}$. -/
theorem measure_le_of_negRenyiEntropy {N : ℝ} (hN : N < 0) {μ ν : Measure X}
    [IsFiniteMeasure μ] [SigmaFinite ν] (hνμ : ν ≪ μ) (A : Set X) :
    ν A ≤ negRenyiEntropy N μ ν ^ (1 / (1 - N⁻¹)) * μ A ^ (1 / (1 - N)) := by
  have hp₀ := pos_one_sub_inv hN
  have hpow : ν (toMeasurable μ A) ^ (1 - N⁻¹) ≤
      μ A ^ (-N⁻¹) * negRenyiEntropy N μ ν := by
    simpa [negRenyiEntropy_def, sub_sub_cancel_left] using
      InformationTheory.measure_rpow_le_measure_rpow_mul_hellingerIntegral
        (one_lt_one_sub_inv hN) hνμ (measurableSet_toMeasurable μ A)
  have hexp : (-N⁻¹) * (1 / (1 - N⁻¹)) = 1 / (1 - N) := by
    have h1 : 1 - N ≠ 0 := by linarith
    have hN1 : N - 1 ≠ 0 := by linarith
    rw [show 1 - N⁻¹ = (N - 1) / N by field_simp [hN.ne]]; field_simp [hN.ne, h1, hN1]; ring
  calc ν A ≤ (ν (toMeasurable μ A) ^ (1 - N⁻¹)) ^ (1 / (1 - N⁻¹)) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
        exact measure_mono (subset_toMeasurable μ A)
    _ ≤ (μ A ^ (-N⁻¹) * negRenyiEntropy N μ ν) ^ (1 / (1 - N⁻¹)) :=
        ENNReal.rpow_le_rpow hpow (one_div_pos.2 hp₀).le
    _ = negRenyiEntropy N μ ν ^ (1 / (1 - N⁻¹)) * μ A ^ (1 / (1 - N)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp₀).le, ← ENNReal.rpow_mul, hexp,
          mul_comm]

/-- Uniform tail-smallness from a uniform upper bound $S_{N,\mu}(\nu) \le C < \infty$. -/
theorem exists_delta_measure_compl_lt_of_negRenyiEntropy_le
    {N : ℝ} (hN : N < 0) {C : ℝ≥0∞} (hC : C ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ {μ ν : Measure X} [IsFiniteMeasure μ] [SigmaFinite ν],
      negRenyiEntropy N μ ν ≤ C → ∀ K : Set X, μ Kᶜ ≤ δ → ν Kᶜ < ε := by
  have hp₀ := pos_one_sub_inv hN; have hq₀ : 0 < 1 - N := by linarith
  let ε' := min ε 1; have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε't : ε' ≠ ⊤ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  let M := (C + 1) ^ (1 / (1 - N⁻¹))
  have hC1 : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩
  have hM0 : 0 < M := ENNReal.rpow_pos (by positivity) hC1
  have hMt : M ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.2 hp₀).le hC1).ne
  refine ⟨(ε' / 2 / M) ^ (1 - N), ENNReal.rpow_pos (ENNReal.div_pos
    (ENNReal.half_pos hε'0.ne').ne' hMt) (ENNReal.div_ne_top (ENNReal.div_ne_top hε't two_ne_zero)
    hM0.ne'), fun {μ ν} _ _ hle K hμK ↦ ?_⟩
  calc ν Kᶜ ≤ negRenyiEntropy N μ ν ^ (1 / (1 - N⁻¹)) * μ Kᶜ ^ (1 / (1 - N)) :=
      measure_le_of_negRenyiEntropy hN
        (negRenyiEntropy_lt_top_imp_ac hN (hle.trans_lt hC.lt_top)) Kᶜ
    _ ≤ M * ((ε' / 2 / M) ^ (1 - N)) ^ (1 / (1 - N)) := mul_le_mul' (ENNReal.rpow_le_rpow
        (hle.trans le_self_add) (one_div_pos.2 hp₀).le) (ENNReal.rpow_le_rpow hμK
        (one_div_pos.2 hq₀).le)
    _ = ε' / 2 := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀.ne', ENNReal.rpow_one,
        ENNReal.mul_div_cancel hM0.ne' hMt]
    _ < ε := (ENNReal.half_lt_self hε'0.ne' hε't).trans_le (min_le_left ε 1)

/-- **Tightness transfer**: if $\{\mu_i\}$ is tight and $\sup_i S_{N,\mu_i}(\nu_i) \le C < \infty$
for $N < 0$, then $\{\nu_i\}$ is tight. -/
theorem isTightMeasureSet_of_negRenyiEntropy_le [TopologicalSpace X]
    {ι : Type*} {N : ℝ} (hN : N < 0) {μ ν : ι → Measure X}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, SigmaFinite (ν i)]
    (htight : IsTightMeasureSet (Set.range μ))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hent : ∀ i, negRenyiEntropy N (μ i) (ν i) ≤ C) :
    IsTightMeasureSet (Set.range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢; intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ :=
    exists_delta_measure_compl_lt_of_negRenyiEntropy_le (X := X) hN hC hε
  obtain ⟨K, hKc, hK⟩ := htight δ hδ0
  exact ⟨K, hKc, by rintro _ ⟨i, rfl⟩; exact (hδ (hent i) K (hK (μ i) ⟨i, rfl⟩)).le⟩

/-- **Conditioning entropy bound**: for $N < 0$, $\sigma$-finite $\mu$, finite $\nu$, and measurable
$B$ with $\nu(B) \ne 0$, $\nu(B)^{1 - N^{-1}} S_{N,\mu}(\nu[\,\cdot \mid B]) \le S_{N,\mu}(\nu)$. -/
theorem rpow_mul_negRenyiEntropy_cond_le {N : ℝ} (hN : N < 0) {μ ν : Measure X}
    [SigmaFinite μ] [IsFiniteMeasure ν] {B : Set X} (hB : MeasurableSet B) (hνB : ν B ≠ 0) :
    ν B ^ (1 - N⁻¹) * negRenyiEntropy N μ (ν[|B]) ≤ negRenyiEntropy N μ ν := by
  have hp₀ := pos_one_sub_inv hN
  by_cases hνμ : ν ≪ μ; swap; · rw [negRenyiEntropy_of_not_ac hN hνμ]; exact le_top
  let f : X → ℝ≥0∞ := fun x ↦ (ν B)⁻¹ * B.indicator (ν.rnDeriv μ) x
  have hf_m : Measurable f := measurable_const.mul ((Measure.measurable_rnDeriv ν μ).indicator hB)
  have hcond_eq : ν[|B] = μ.withDensity f := by
    ext s hs; rw [cond_apply hB, withDensity_apply _ hs,
      lintegral_const_mul _ ((Measure.measurable_rnDeriv ν μ).indicator hB),
      lintegral_indicator hB, Measure.restrict_restrict hB, Set.inter_comm,
      Measure.setLIntegral_rnDeriv' hνμ (hs.inter hB)]
  rw [hcond_eq, negRenyiEntropy_withDensity (f := f) hN hf_m.aemeasurable,
    negRenyiEntropy_of_ac hN hνμ]
  simp_rw [f, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
  rw [lintegral_const_mul _ (((Measure.measurable_rnDeriv ν μ).indicator hB).pow_const _),
    ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
    ENNReal.mul_inv_cancel hνB (measure_ne_top ν B), ENNReal.one_rpow, one_mul]
  exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (indicator_le_self B _ x) hp₀.le

end PushforwardTailCond

/-! ### Young–Legendre variational duality, joint weak lower semicontinuity, and exhaustions -/

section VariationalAndLSC
variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma rpow_abs_sub_le_of_mem_Icc {q K a b : ℝ} (hq : 1 < q)
    (ha0 : 0 ≤ a) (haK : a ≤ K) (hb0 : 0 ≤ b) (hbK : b ≤ K) :
    |a ^ q - b ^ q| ≤ q * K ^ (q - 1) * |a - b| := by
  have hq0 := zero_lt_one.trans hq
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq.le)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.2 hq.le)) hq0.le)
    (convex_Icc 0 K) ⟨hb0, hbK⟩ ⟨ha0, haK⟩

private lemma young_sub_le_rpow {N r φ : ℝ} (hN : N < 0) (hr : 0 ≤ r) (hφ : 0 ≤ φ) :
    (1 - N⁻¹) * (r * φ) - (-N⁻¹) * φ ^ (1 - N) ≤ r ^ (1 - N⁻¹) := by
  have hpq := holderConjugate_one_sub_inv hN; have h1 : 1 - N ≠ 0 := by linarith
  have hmul := mul_le_mul_of_nonneg_left (Real.young_inequality_of_nonneg hr hφ hpq) hpq.pos.le
  rw [mul_add, mul_div_cancel₀ _ hpq.pos.ne', show (1 - N⁻¹) * (φ ^ (1 - N) / (1 - N)) =
    (-N⁻¹) * φ ^ (1 - N) by field_simp [hN.ne, h1]; ring] at hmul; linarith

omit [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
private noncomputable def bcfRpow {q : ℝ} (hq : 0 ≤ q) (φ : BoundedContinuousFunction X ℝ)
    (hφ : ∀ x, 0 ≤ φ x) : BoundedContinuousFunction X ℝ :=
  let C := (φ.isBounded_range.subset_closedBall 0).choose
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (φ x) ^ q)
    (φ.continuous.rpow_const fun _ ↦ Or.inr hq) ((max C 0) ^ q) fun x ↦ by
      have h1 := mem_closedBall_zero_iff.1
        ((φ.isBounded_range.subset_closedBall 0).choose_spec ⟨x, rfl⟩)
      rw [Real.norm_of_nonneg (hφ x)] at h1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hφ x) _)]
      exact Real.rpow_le_rpow (hφ x) (h1.trans (le_max_left C 0)) hq

omit [TopologicalSpace.PseudoMetrizableSpace X] in
private lemma negRenyiEntropy_variational_ge {N : ℝ} (hN : N < 0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (φ : BoundedContinuousFunction X ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂ν) -
        (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ)) ≤ negRenyiEntropy N μ ν := by
  by_cases htop : negRenyiEntropy N μ ν = ⊤; · rw [htop]; exact le_top
  have hfin := Ne.lt_top htop; have hνμ := negRenyiEntropy_lt_top_imp_ac hN hfin
  have hφq : Integrable (fun x ↦ (φ x) ^ (1 - N)) μ :=
    (bcfRpow (by linarith) φ hφ).integrable μ
  have hρφ := integrable_rnDeriv_mul hνμ (φ.integrable ν)
  rw [← ENNReal.ofReal_toReal htop, negRenyiEntropy_eq_integral_rpow hN hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_rnDeriv_mul hνμ (fun x ↦ φ x), ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hρφ.const_mul _) (hφq.const_mul _)]
  exact integral_mono ((hρφ.const_mul _).sub (hφq.const_mul _))
    (rnDeriv_rpow_integrable_of_negRenyiEntropy_lt_top hN hfin)
    fun x ↦ young_sub_le_rpow hN ENNReal.toReal_nonneg (hφ x)

private lemma negRenyiEntropy_variational_not_ac {N : ℝ} (hN : N < 0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hnot : ¬ ν ≪ μ) :
    ⊤ ≤ ⨆ (φ : BoundedContinuousFunction X ℝ) (_ : ∀ x, 0 ≤ φ x),
      ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂ν) - (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ)) := by
  have hp₀ := pos_one_sub_inv hN; have hneg : 0 < -N⁻¹ := neg_pos.2 (inv_lt_zero.2 hN)
  have hq₀ : 0 < 1 - N := by linarith
  obtain ⟨E, hE, hμE, hνE⟩ : ∃ E : Set X, MeasurableSet E ∧ μ E = 0 ∧ ν E ≠ 0 := by
    by_contra h; push Not at h; exact hnot (Measure.AbsolutelyContinuous.mk fun s hs ↦ h s hs)
  have hνE_pos := ENNReal.toReal_pos hνE (measure_ne_top ν E)
  obtain ⟨F, hFE, hF_cl, hνF⟩ := hE.exists_lt_isClosed_of_ne_top (measure_ne_top ν E) (by
    conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top ν E)]
    exact (ENNReal.ofReal_lt_ofReal_iff hνE_pos).2 (half_lt_self hνE_pos))
  refine le_of_forall_lt fun b hbtop ↦ ?_; obtain ⟨M, hM⟩ := exists_nat_gt b.toReal
  let δ : ℝ := (ν E).toReal / 2; have hδ_pos : 0 < δ := half_pos hνE_pos
  let c : ℝ := max 1 (((M : ℝ) + 2) / ((1 - N⁻¹) * δ))
  have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let ε : ℝ := 1 / ((-N⁻¹) * c ^ (1 - N) + 1); have hε_pos : 0 < ε := by positivity
  obtain ⟨U, hFU, hU_op, hμU⟩ := F.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (by rw [measure_mono_null hFE hμE]; exact ENNReal.ofReal_pos.2 hε_pos)
  let _uX : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  have _hcX : (uniformity X).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
  obtain ⟨g, hg0, hg1, hgr⟩ := exists_continuous_zero_one_of_isClosed hU_op.isClosed_compl hF_cl
    (disjoint_compl_left_iff.2 hFU)
  let φ : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ c * g x) (continuous_const.mul g.continuous) c fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (hgr x).1)]
      exact mul_le_of_le_one_right hc_pos.le (hgr x).2
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg hc_pos.le (hgr x).1
  have hν_lb : c * δ ≤ ∫ x, φ x ∂ν := by
    have h2 : ∫ x in F, φ x ∂ν = c * (ν F).toReal := by
      rw [setIntegral_congr_fun hF_cl.measurableSet fun x hx ↦ show φ x = c by simp [φ, hg1 hx],
        setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    exact (mul_le_mul_of_nonneg_left ((ENNReal.toReal_ofReal hδ_pos.le).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top ν F) hνF.le)) hc_pos.le).trans
      (h2 ▸ setIntegral_le_integral (φ.integrable ν) (ae_of_all _ hφ0))
  have hμ_ub : ∫ x, (φ x) ^ (1 - N) ∂μ ≤ c ^ (1 - N) * ε := by
    have hφq : Integrable (fun x ↦ (φ x) ^ (1 - N)) μ := (bcfRpow hq₀.le φ hφ0).integrable μ
    have h0 : ∫ x in Uᶜ, (φ x) ^ (1 - N) ∂μ = 0 := setIntegral_eq_zero_of_forall_eq_zero
      fun x hx ↦ by simp [φ, hg0 hx, Real.zero_rpow hq₀.ne']
    rw [← integral_add_compl hU_op.measurableSet hφq, h0, add_zero]
    have hle := setIntegral_mono_on hφq.integrableOn (integrableOn_const (measure_ne_top μ U))
      hU_op.measurableSet (f := fun x ↦ (φ x) ^ (1 - N)) (g := fun _ ↦ c ^ (1 - N)) fun x _ ↦
      Real.rpow_le_rpow (hφ0 x) (mul_le_of_le_one_right hc_pos.le (hgr x).2) hq₀.le
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      hμU.le).trans_eq (ENNReal.toReal_ofReal hε_pos.le)) (Real.rpow_nonneg hc_pos.le _))
  have h1 := (div_le_iff₀ (mul_pos hp₀ hδ_pos)).1 (le_max_right 1 _ : _ ≤ c)
  have h2 : (-N⁻¹) * (c ^ (1 - N) * ε) ≤ 1 := by
    dsimp [ε]; rw [← mul_assoc, mul_one_div, div_le_one (by positivity)]; linarith
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (φ : BoundedContinuousFunction X ℝ)
    (_ : ∀ x, 0 ≤ φ x) ↦ ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂ν) -
      (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ))) φ hφ0)
  rw [← ENNReal.ofReal_toReal hbtop.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith [ENNReal.toReal_nonneg (a := b)])).2
    (by nlinarith)

private lemma abs_sub_clamp_le {K a b : ℝ} (ha0 : 0 ≤ a) (haK : a ≤ K) :
    |a - max 0 (min K b)| ≤ |a - b| := by
  have hK0 : 0 ≤ K := ha0.trans haK
  rcases le_total b 0 with hb0 | hb0
  · rw [min_eq_right (hb0.trans hK0), max_eq_left hb0, sub_zero, abs_of_nonneg ha0,
      abs_of_nonneg (by linarith)]; linarith
  · rcases le_total b K with hbK | hbK
    · rw [min_eq_right hbK, max_eq_right hb0]
    · rw [min_eq_left hbK, max_eq_right hK0, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith

private lemma negRenyiEntropy_variational_ac_trunc {N : ℝ} (hN : N < 0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) (M : ℕ) :
    ∫⁻ x, ENNReal.ofReal (min (ν.rnDeriv μ x).toReal M ^ (1 - N⁻¹)) ∂μ ≤
      ⨆ (φ : BoundedContinuousFunction X ℝ) (_ : ∀ x, 0 ≤ φ x),
        ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂ν) - (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ)) := by
  have hp₀ := pos_one_sub_inv hN; have hneg : 0 < -N⁻¹ := neg_pos.2 (inv_lt_zero.2 hN)
  have hq : 1 < 1 - N := by linarith
  set ρM : X → ℝ := fun x ↦ min (ν.rnDeriv μ x).toReal (M : ℝ)
  have hρM0 : ∀ x, 0 ≤ ρM x := fun _ ↦ le_min ENNReal.toReal_nonneg (Nat.cast_nonneg M)
  have hρM_m : Measurable ρM :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.min measurable_const
  set ψ : X → ℝ := fun x ↦ ρM x ^ (-N⁻¹); set K : ℝ := (M : ℝ) ^ (-N⁻¹)
  have hK0 : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ Real.rpow_nonneg (hρM0 x) _
  have hψK : ∀ x, ψ x ≤ K := fun x ↦ Real.rpow_le_rpow (hρM0 x) (min_le_right _ _) hneg.le
  have hψ_sum : Integrable ψ (μ + ν) :=
    Integrable.of_bound (hρM_m.pow_const _).aestronglyMeasurable K (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hψ0 x)]; exact hψK x)
  have hρMp : Integrable (fun x ↦ ρM x ^ (1 - N⁻¹)) μ :=
    Integrable.of_bound (hρM_m.pow_const _).aestronglyMeasurable ((M : ℝ) ^ (1 - N⁻¹))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρM0 x) _)]
        exact Real.rpow_le_rpow (hρM0 x) (min_le_right _ _) hp₀.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hρMp
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hρM0 x) _)]
  set S : ℝ≥0∞ := ⨆ (φ : BoundedContinuousFunction X ℝ) (_ : ∀ x, 0 ≤ φ x),
    ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂ν) - (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ))
  by_cases hS : S = ⊤; · rw [hS]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hS]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set L : ℝ := (1 - N) * K ^ (-N); set denom : ℝ := (1 - N⁻¹) + (-N⁻¹) * L + 1
  have hL0 : 0 ≤ L := by positivity
  have hdenom : 0 < denom := by positivity
  set η : ℝ := ε / denom
  have _cn : CompletelyNormalSpace X := by
    let _uX : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
    have _hcX : (uniformity X).IsCountablyGenerated :=
      TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
    exact UniformSpace.completelyNormalSpace_of_isCountablyGenerated_uniformity
  obtain ⟨g, hg_dist, _⟩ :=
    hψ_sum.exists_boundedContinuous_integral_sub_le (div_pos hε hdenom)
  let φ : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max 0 (min K (g x))) (continuous_const.max (continuous_const.min g.continuous)) K
    fun x ↦ by rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le hK0 (min_le_left _ _)
  have hφ0 : ∀ x, 0 ≤ φ x := fun _ ↦ le_max_left _ _
  have hdiff : Integrable (fun x ↦ |ψ x - φ x|) (μ + ν) :=
    (hψ_sum.sub (φ.integrable (μ + ν))).abs
  have hdiff_sum : ∫ x, |ψ x - φ x| ∂(μ + ν) ≤ η :=
    (integral_mono hdiff (hψ_sum.sub (g.integrable (μ + ν))).norm fun x ↦
      (abs_sub_clamp_le (hψ0 x) (hψK x)).trans_eq (Real.norm_eq_abs _).symm).trans hg_dist
  have hadd := integral_add_measure (μ := μ) (ν := ν) hdiff.left_of_add_measure
    hdiff.right_of_add_measure
  have hdiff_μ : ∫ x, |ψ x - φ x| ∂μ ≤ η := by
    linarith [integral_nonneg (μ := ν) fun x ↦ abs_nonneg (ψ x - φ x)]
  have hdiff_ν : ∫ x, |ψ x - φ x| ∂ν ≤ η := by
    linarith [integral_nonneg (μ := μ) fun x ↦ abs_nonneg (ψ x - φ x)]
  have hψ_val_ν : ∫ x, ρM x ^ (1 - N⁻¹) ∂μ ≤ ∫ x, ψ x ∂ν := by
    rw [← integral_rnDeriv_mul hνμ ψ]
    refine integral_mono hρMp (integrable_rnDeriv_mul hνμ hψ_sum.right_of_add_measure) fun x ↦
      le_trans ?_ (mul_le_mul_of_nonneg_right (min_le_left _ (M : ℝ)) (hψ0 x))
    rcases eq_or_lt_of_le (hρM0 x) with h0 | hpos
    · rw [← h0, Real.zero_rpow hp₀.ne']; exact mul_nonneg (hρM0 x) (hψ0 x)
    · dsimp [ψ]
      rw [show (1 : ℝ) - N⁻¹ = 1 + (-N⁻¹) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hψq_eq : ∀ x, (ψ x) ^ (1 - N) = ρM x ^ (1 - N⁻¹) := fun x ↦ by
    dsimp [ψ]; rw [← Real.rpow_mul (hρM0 x)]; congr 1; field_simp [hN.ne]; ring
  have hφq : Integrable (fun x ↦ (φ x) ^ (1 - N)) μ :=
    (bcfRpow (zero_lt_one.trans hq).le φ hφ0).integrable μ
  have hν_err : ∫ x, ψ x ∂ν - ∫ x, φ x ∂ν ≤ η := by
    rw [← integral_sub hψ_sum.right_of_add_measure (φ.integrable ν)]
    exact (integral_mono (hψ_sum.right_of_add_measure.sub (φ.integrable ν))
      hdiff.right_of_add_measure fun _ ↦ le_abs_self _).trans hdiff_ν
  have hμ_err : ∫ x, (φ x) ^ (1 - N) ∂μ - ∫ x, ρM x ^ (1 - N⁻¹) ∂μ ≤ L * η := by
    have hψq_int : Integrable (fun x ↦ (ψ x) ^ (1 - N)) μ := by
      simpa only [hψq_eq] using hρMp
    rw [integral_congr_ae (ae_of_all _ fun x ↦ (hψq_eq x).symm), ← integral_sub hφq hψq_int]
    refine (integral_mono (hφq.sub hψq_int) (hdiff.left_of_add_measure.const_mul L) fun x ↦
      ?_).trans ((integral_const_mul L _).le.trans (mul_le_mul_of_nonneg_left hdiff_μ hL0))
    have hlip := rpow_abs_sub_le_of_mem_Icc hq (hφ0 x) (max_le hK0 (min_le_left _ _)) (hψ0 x)
      (hψK x)
    rw [show (1 - N) - 1 = -N by ring, abs_sub_comm (φ x) (ψ x)] at hlip
    exact (le_abs_self _).trans (by simpa [Pi.sub_apply] using hlip)
  have hval_le_S :
      (1 - N⁻¹) * (∫ x, φ x ∂ν) - (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ) ≤ S.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hS).1 <|
      le_iSup₂ (f := fun (φ : BoundedContinuousFunction X ℝ) (_ : ∀ x, 0 ≤ φ x) ↦
        ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂ν) -
          (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ))) φ hφ0
  have hη_mul : ((1 - N⁻¹) + (-N⁻¹) * L) * η ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hdenom]; nlinarith
  nlinarith

/-- **Young–Legendre variational representation**: on any pseudometrizable Borel space $X$, for
$N < 0$ and finite Borel measures $\mu, \nu$,
$S_{N,\mu}(\nu) = \sup_{\varphi \in C_b(X),\, \varphi \ge 0} \bigl((1 - N^{-1}) \int \varphi \, d\nu
- (-N^{-1}) \int \varphi^{1 - N} \, d\mu\bigr)_+$. -/
theorem negRenyiEntropy_eq_iSup_boundedContinuousFunction {N : ℝ} (hN : N < 0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    negRenyiEntropy N μ ν =
      ⨆ (φ : BoundedContinuousFunction X ℝ) (_ : ∀ x, 0 ≤ φ x),
        ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂ν) - (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂μ)) := by
  refine le_antisymm ?_ (iSup₂_le fun φ hφ ↦ negRenyiEntropy_variational_ge hN μ ν φ hφ)
  by_cases hνμ : ν ≪ μ
  swap; · rw [negRenyiEntropy_of_not_ac hN hνμ]; exact negRenyiEntropy_variational_not_ac hN μ ν hνμ
  rw [negRenyiEntropy_of_ac hN hνμ]; have hp₀ := pos_one_sub_inv hN
  refine le_trans (le_of_eq ?_) (iSup_le fun M ↦ negRenyiEntropy_variational_ac_trunc hN μ ν hνμ M)
  rw [← lintegral_iSup (fun M ↦ (((Measure.measurable_rnDeriv ν μ).ennreal_toReal.min
    measurable_const).pow_const _).ennreal_ofReal) fun m n hmn x ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min ENNReal.toReal_nonneg (Nat.cast_nonneg m))
      (min_le_min_left _ (Nat.cast_le.2 hmn)) hp₀.le)]
  refine lintegral_congr_ae <| (Measure.rnDeriv_ne_top ν μ).mono fun x hx ↦
    le_antisymm ?_ (iSup_le fun M ↦ ?_)
  · obtain ⟨M, hM⟩ := exists_nat_ge (ν.rnDeriv μ x).toReal
    refine le_trans ?_ (le_iSup (fun M : ℕ ↦
      ENNReal.ofReal (min (ν.rnDeriv μ x).toReal M ^ (1 - N⁻¹))) M)
    rw [min_eq_left hM, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp₀.le,
      ENNReal.ofReal_toReal hx]
  · rw [← ENNReal.ofReal_rpow_of_nonneg (le_min ENNReal.toReal_nonneg (Nat.cast_nonneg M)) hp₀.le]
    exact ENNReal.rpow_le_rpow
      ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_toReal hx)) hp₀.le

private lemma lowerSemicontinuous_negRenyiEntropy_finiteMeasure {N : ℝ} (hN : N < 0) :
    LowerSemicontinuous fun p : FiniteMeasure X × FiniteMeasure X ↦
      negRenyiEntropy N (p.1 : Measure X) (p.2 : Measure X) := by
  have hq₀ : 0 ≤ 1 - N := by linarith
  have heq : (fun p : FiniteMeasure X × FiniteMeasure X ↦
      negRenyiEntropy N (p.1 : Measure X) (p.2 : Measure X)) =
      fun p ↦ ⨆ (φ : BoundedContinuousFunction X ℝ) (_ : ∀ x, 0 ≤ φ x),
        ENNReal.ofReal ((1 - N⁻¹) * (∫ x, φ x ∂(p.2 : Measure X)) -
          (-N⁻¹) * (∫ x, (φ x) ^ (1 - N) ∂(p.1 : Measure X))) :=
    funext fun p ↦ negRenyiEntropy_eq_iSup_boundedContinuousFunction hN (p.1 : Measure X) _
  rw [heq]; refine lowerSemicontinuous_iSup fun φ ↦ lowerSemicontinuous_iSup fun hφ ↦ ?_
  exact (ENNReal.continuous_ofReal.comp ((continuous_const.mul
    ((FiniteMeasure.continuous_integral_boundedContinuousFunction φ).comp continuous_snd)).sub
    (continuous_const.mul ((FiniteMeasure.continuous_integral_boundedContinuousFunction
      (bcfRpow hq₀ φ hφ)).comp continuous_fst)))).lowerSemicontinuous

private lemma negRenyiEntropy_le_liminf_finiteMeasure {ι : Type*} {l : Filter ι} {N : ℝ}
    (hN : N < 0) {μs νs : ι → FiniteMeasure X} {μ ν : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    negRenyiEntropy N (μ : Measure X) (ν : Measure X) ≤
      liminf (fun i ↦ negRenyiEntropy N (μs i : Measure X) (νs i : Measure X)) l :=
  le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le (by isBoundedDefault) <|
    ((hμ.prodMk_nhds hν).eventually
      (lowerSemicontinuous_negRenyiEntropy_finiteMeasure hN (μ, ν) a ha)).mono fun _ h ↦ h.le

/-- **Joint weak lower semicontinuity**: on any pseudometrizable Borel space $X$ and for $N < 0$,
$(\mu, \nu) \mapsto S_{N,\mu}(\nu)$ is lower semicontinuous on
`ProbabilityMeasure X × ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_negRenyiEntropy {N : ℝ} (hN : N < 0) :
    LowerSemicontinuous fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      negRenyiEntropy N p.1.toMeasure p.2.toMeasure :=
  (lowerSemicontinuous_negRenyiEntropy_finiteMeasure (X := X) hN).comp
    ((ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_fst).prodMk
      (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd))

/-- **Weak limits do not increase negative-parameter Rényi power entropy**: along any filter $l$,
if $\mu_i \rightharpoonup \mu$ and $\nu_i \rightharpoonup \nu$ weakly, then
$S_{N,\mu}(\nu) \le \liminf_i S_{N,\mu_i}(\nu_i)$. -/
theorem negRenyiEntropy_le_liminf {ι : Type*} {l : Filter ι} {N : ℝ} (hN : N < 0)
    {μs νs : ι → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    negRenyiEntropy N μ.toMeasure ν.toMeasure ≤
      liminf (fun i ↦ negRenyiEntropy N (μs i).toMeasure (νs i).toMeasure) l :=
  negRenyiEntropy_le_liminf_finiteMeasure hN
    (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hμ)
    (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hν)

/-- **Exhaustion convergence**: for $N < 0$, finite Borel $\mu$, Borel probability $\nu$, and
measurable $B_n$ with $\nu(B_n) \to 1$, $\nu[\,\cdot \mid B_n] \rightharpoonup \nu$ weakly (in
`FiniteMeasure X`) and $S_{N,\mu}(\nu[\,\cdot \mid B_n]) \to S_{N,\mu}(\nu)$. -/
theorem tendsto_negRenyiEntropy_cond {N : ℝ} (hN : N < 0)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n))
    (hlim : Tendsto (fun n ↦ ν (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ @id (FiniteMeasure X) ⟨ν[|B n], inferInstance⟩) atTop
        (𝓝 (@id (FiniteMeasure X) ⟨ν, inferInstance⟩)) ∧
      Tendsto (fun n ↦ negRenyiEntropy N μ (ν[|B n])) atTop
        (𝓝 (negRenyiEntropy N μ ν)) := by
  have hev_ne0 : ∀ᶠ n in atTop, ν (B n) ≠ 0 :=
    hlim.eventually (isOpen_ne.mem_nhds one_ne_zero)
  let νs : ℕ → FiniteMeasure X := fun n ↦ ⟨ν[|B n], inferInstance⟩
  let νF : FiniteMeasure X := ⟨ν, inferInstance⟩
  have hweak : Tendsto νs atTop (𝓝 νF) := by
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have htoReal : Tendsto (fun n ↦ (ν (B n)).toReal) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ (ν (B n)).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) := by
        simpa only [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
      simpa using h1
    have hcompl : Tendsto (fun n ↦ (ν (B n)ᶜ).toReal) atTop (𝓝 0) := by
      simpa [prob_compl_eq_one_sub (hB _),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub htoReal
    have hset : Tendsto (fun n ↦ ∫ x in B n, f x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
      obtain ⟨C, hC⟩ := f.isBounded_range.subset_closedBall 0
      have hdiff : Tendsto (fun n ↦ (∫ x, f x ∂ν) - ∫ x in B n, f x ∂ν) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hcompl.const_mul (max C 0))
        rw [show (∫ x, f x ∂ν) - ∫ x in B n, f x ∂ν = ∫ x in (B n)ᶜ, f x ∂ν by
          linarith [integral_add_compl (hB n) (f.integrable ν)]]
        simpa [Measure.real, mul_comm] using norm_setIntegral_le_of_norm_le_const
          (measure_lt_top ν (B n)ᶜ) (f := fun x ↦ f x) (C := max C 0) fun x _ ↦
            (mem_closedBall_zero_iff.1 (hC ⟨x, rfl⟩)).trans (le_max_left C 0)
      simpa using (tendsto_const_nhds (x := ∫ x, f x ∂ν)).sub hdiff
    refine (by simpa using (htoReal.inv₀ one_ne_zero).mul hset :
      Tendsto (fun n ↦ (ν (B n)).toReal⁻¹ * ∫ x in B n, f x ∂ν) atTop
        (𝓝 (∫ x, f x ∂ν))).congr' (hev_ne0.mono fun n _ ↦ ?_)
    change (ν (B n)).toReal⁻¹ * ∫ x in B n, f x ∂ν = ∫ x, f x ∂(ν[|B n])
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  let μF : FiniteMeasure X := ⟨μ, inferInstance⟩
  refine ⟨hweak, tendsto_of_le_liminf_of_limsup_le
    (negRenyiEntropy_le_liminf_finiteMeasure hN (tendsto_const_nhds (x := μF)) hweak) ?_⟩
  by_cases htop : negRenyiEntropy N μ ν = ⊤; · rw [htop]; exact le_top
  have hp₀ := pos_one_sub_inv hN
  have hinv_rpow : Tendsto (fun n ↦ (ν (B n) ^ (1 - N⁻¹))⁻¹ * negRenyiEntropy N μ ν) atTop
      (𝓝 (negRenyiEntropy N μ ν)) := by
    have h1 : Tendsto (fun n ↦ ν (B n) ^ (1 - N⁻¹)) atTop (𝓝 ((1 : ℝ≥0∞) ^ (1 - N⁻¹))) := by
      simpa only [Function.comp_def] using
        ((ENNReal.continuous_rpow_const (y := 1 - N⁻¹)).tendsto 1).comp hlim
    simpa [one_div] using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_div (a := 1)
      (by simpa using h1) (Or.inl ENNReal.one_ne_top)) (Or.inr htop)
  refine (limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)).trans_eq
    hinv_rpow.limsup_eq
  filter_upwards [hev_ne0] with n hn
  refine (mul_le_mul_right
    (rpow_mul_negRenyiEntropy_cond_le hN (μ := μ) (hB n) hn) _).trans_eq' ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hn) (measure_ne_top ν (B n))).ne'
    (ENNReal.rpow_lt_top_of_nonneg hp₀.le (measure_ne_top ν (B n))).ne, one_mul]

end VariationalAndLSC

/-! ### Countable partition averaging -/

section PartitionAveraging

/-- The **partition-averaged measure** $\bar\nu := \sum_j \nu(B_j) \, \mu[\,\cdot \mid B_j]$. -/
noncomputable def partitionAverage {X ι : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (B : ι → Set X) : Measure X :=
  Measure.sum fun j ↦ ν (B j) • μ[|B j]

/-- Definitional unfolding of `partitionAverage`. -/
theorem partitionAverage_def {X ι : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (B : ι → Set X) :
    partitionAverage μ ν B = Measure.sum fun j ↦ ν (B j) • μ[|B j] := rfl

/-- On a countable measurable pairwise-disjoint partition covering $\nu$-a.e. of $X$ into cells
of positive finite $\mu$-measure, `partitionAverage μ ν B` is a probability measure. -/
theorem isProbabilityMeasure_partitionAverage {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {B : ι → Set X} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Disjoint on B))
    (hcov : ν (⋃ j, B j)ᶜ = 0) (hμ0 : ∀ j, μ (B j) ≠ 0) :
    IsProbabilityMeasure (partitionAverage μ ν B) := by
  refine ⟨?_⟩; rw [partitionAverage_def, Measure.sum_apply _ MeasurableSet.univ]
  have h1 : ∀ j, (ν (B j) • μ[|B j]) Set.univ = ν (B j) := fun j ↦ by
    rw [smul_apply, smul_eq_mul, cond_apply (hB j), Set.inter_univ,
      ENNReal.inv_mul_cancel (hμ0 j) (measure_ne_top μ (B j)), mul_one]
  simp_rw [h1, ← measure_iUnion hdisj hB]
  have huniv := measure_add_measure_compl (μ := ν) (MeasurableSet.iUnion hB)
  rwa [hcov, add_zero, measure_univ] at huniv

/-- **Partition-averaging entropy contraction**: averaging $\nu$ over a countable measurable
partition of positive finite $\mu$-measure cells does not increase $S_{N,\mu}$. -/
theorem negRenyiEntropy_partitionAverage_le {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {N : ℝ} (hN : N < 0) {μ ν : Measure X} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {B : ι → Set X} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Disjoint on B))
    (hμ0 : ∀ j, μ (B j) ≠ 0) :
    negRenyiEntropy N μ (partitionAverage μ ν B) ≤ negRenyiEntropy N μ ν := by
  by_cases hνμ : ν ≪ μ; swap; · rw [negRenyiEntropy_of_not_ac hN hνμ]; exact le_top
  have hp₀ := pos_one_sub_inv hN
  let f : ι → X → ℝ≥0∞ := fun j ↦ (B j).indicator fun _ ↦ ν (B j) * (μ (B j))⁻¹
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_const.indicator (hB j)
  have hsum_eq : partitionAverage μ ν B = μ.withDensity (fun x ↦ ∑' j, f j x) := by
    ext s hs; rw [partitionAverage_def, Measure.sum_apply _ hs, withDensity_apply _ hs,
      lintegral_tsum fun j ↦ (hf_meas j).aemeasurable.restrict]
    exact tsum_congr fun j ↦ by
      rw [smul_apply, smul_eq_mul, cond_apply (hB j), lintegral_indicator (hB j),
        setLIntegral_const, Measure.restrict_apply (hB j), Set.inter_comm, mul_assoc]
  rw [hsum_eq, negRenyiEntropy_withDensity hN (Measurable.tsum hf_meas).aemeasurable]
  have hdisj_pt : ∀ x, (∑' j, f j x) ^ (1 - N⁻¹) = ∑' j, f j x ^ (1 - N⁻¹) := fun x ↦ by
    by_cases hx : ∃ j, x ∈ B j
    · obtain ⟨j₀, hj₀⟩ := hx
      have hu : ∀ j, j ≠ j₀ → f j x = 0 := fun j hj ↦
        Set.indicator_of_notMem (fun hxj ↦ (hdisj hj).notMem_of_mem_left hxj hj₀) _
      rw [tsum_eq_single j₀ hu,
        tsum_eq_single j₀ fun j hj ↦ by rw [hu j hj, ENNReal.zero_rpow_of_pos hp₀]]
    · push Not at hx; have h0 : ∀ j, f j x = 0 := fun j ↦ Set.indicator_of_notMem (hx j) _
      simp_rw [h0, tsum_zero, ENNReal.zero_rpow_of_pos hp₀, tsum_zero]
  simp_rw [hdisj_pt]
  rw [lintegral_tsum fun j ↦ ((hf_meas j).pow_const _).aemeasurable,
    negRenyiEntropy_of_ac hN hνμ]
  refine (tsum_le_tsum fun j ↦ ?_).trans ((lintegral_iUnion hB hdisj _).symm.trans_le
    (setLIntegral_le_lintegral _ _))
  rw [show (fun x ↦ f j x ^ (1 - N⁻¹)) =
      (B j).indicator fun _ ↦ (ν (B j) * (μ (B j))⁻¹) ^ (1 - N⁻¹) from funext fun x ↦ by
        by_cases hx : x ∈ B j <;> simp [f, hx, ENNReal.zero_rpow_of_pos hp₀],
    lintegral_indicator (hB j), setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_assoc,
    show μ (B j) ^ (-(1 - N⁻¹)) * μ (B j) = μ (B j) ^ N⁻¹ by
      conv_rhs => rw [show N⁻¹ = -(1 - N⁻¹) + 1 by ring]
      rw [ENNReal.rpow_add _ _ (hμ0 j) (measure_ne_top μ (B j)), ENNReal.rpow_one]]
  have hLHS : ν (B j) ≤
      (∫⁻ x in B j, ν.rnDeriv μ x ^ (1 - N⁻¹) ∂μ) ^ (1 / (1 - N⁻¹)) *
        μ (B j) ^ (1 / (1 - N)) := by
    simpa [Measure.setLIntegral_rnDeriv' hνμ (hB j), Measure.restrict_apply_univ,
      ENNReal.one_rpow, lintegral_const] using ENNReal.lintegral_mul_le_Lp_mul_Lq
      (μ.restrict (B j)) (holderConjugate_one_sub_inv hN)
      (Measure.measurable_rnDeriv ν μ).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hpow_le := ENNReal.rpow_le_rpow hLHS hp₀.le; have h1 : 1 - N ≠ 0 := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul, show 1 / (1 - N) * (1 - N⁻¹) = -N⁻¹ by
      field_simp [hN.ne, h1]; ring] at hpow_le
  exact (mul_le_mul_left hpow_le _).trans_eq (by
    rw [mul_assoc, ← ENNReal.rpow_add _ _ (hμ0 j) (measure_ne_top μ (B j)), neg_add_cancel,
      ENNReal.rpow_zero, mul_one])

/-- **Partition-averaging quadratic Wasserstein bound**: if each cell $B_j$ of the countable
partition has extended diameter at most $D$, then $W_2(\nu, \bar\nu) \le D$. -/
theorem wassersteinEDist_two_partitionAverage_le {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Countable ι]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {B : ι → Set X} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Disjoint on B))
    (hcov : ν (⋃ j, B j)ᶜ = 0) (hμ0 : ∀ j, μ (B j) ≠ 0) {D : ℝ≥0∞}
    (hdiam : ∀ j, Metric.ediam (B j) ≤ D) :
    TauCeti.wassersteinEDist 2 ν (partitionAverage μ ν B) ≤ D := by
  let π : Measure (X × X) := Measure.sum fun j ↦ (ν.restrict (B j)).prod (μ[|B j])
  have hπ : TauCeti.IsCoupling π ν (partitionAverage μ ν B) := ⟨by
    ext s hs; rw [Measure.fst_sum, Measure.sum_apply _ hs]
    have hfst : ∀ j, ((ν.restrict (B j)).prod (μ[|B j])).fst s =
        ν.restrict (B j) s := fun j ↦ by
      rw [Measure.fst_apply hs, ← Set.prod_univ, Measure.prod_prod, cond_apply (hB j),
        Set.inter_univ, ENNReal.inv_mul_cancel (hμ0 j) (measure_ne_top μ (B j)), mul_one]
    simp_rw [hfst, ← Measure.sum_apply _ hs, ← Measure.restrict_iUnion hdisj hB,
      Measure.restrict_apply hs, Set.inter_comm s]
    have hpart := measure_inter_add_sdiff (μ := ν) s (MeasurableSet.iUnion hB)
    rwa [Set.inter_comm s, show s \ ⋃ j, B j = (⋃ j, B j)ᶜ ∩ s by ext x; simp [and_comm],
      measure_mono_null Set.inter_subset_left hcov, add_zero] at hpart, by
    ext s hs; rw [Measure.snd_sum, partitionAverage_def, Measure.sum_apply _ hs,
      Measure.sum_apply _ hs]
    exact tsum_congr fun j ↦ by
      rw [Measure.snd_apply hs, ← Set.univ_prod, Measure.prod_prod, Measure.restrict_apply_univ,
        smul_apply, smul_eq_mul]⟩
  refine (TauCeti.wassersteinEDist_le hπ 2).trans ?_
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)]
  calc (eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 π) ^ (2 : ℝ)
      = ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
        simpa using TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) ENNReal.ofNat_ne_top
          (measurable_edist (α := X)).aemeasurable
    _ = ∑' j, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂((ν.restrict (B j)).prod (μ[|B j])) :=
        lintegral_sum_measure _ _
    _ ≤ ∑' j, ∫⁻ _, D ^ (2 : ℝ) ∂((ν.restrict (B j)).prod (μ[|B j])) :=
        tsum_le_tsum fun j ↦ lintegral_mono_ae
          (((Measure.ae_prod_mem_iff_ae_ae_mem ((hB j).prod (hB j))).2
            ((ae_restrict_mem (hB j)).mono fun _ hx ↦ Measure.ae_smul_measure
              ((ae_restrict_mem (hB j)).mono fun _ hy ↦ ⟨hx, hy⟩) _)).mono fun _ hz ↦
            ENNReal.rpow_le_rpow (Metric.edist_le_of_ediam_le hz.1 hz.2 (hdiam j)) (by norm_num))
    _ = D ^ (2 : ℝ) := by
        simp_rw [lintegral_const]
        rw [ENNReal.tsum_mul_left, ← Measure.sum_apply _ MeasurableSet.univ,
          ← hπ.measure_univ_left, measure_univ, mul_one]

end PartitionAveraging

/-! ### Radon–Riesz $L^1$ density convergence via uniform convexity -/

section RadonRiesz
variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma abs_sub_rpow_le_two_rpow_mul_add {p a b : ℝ} (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hle : |a - b| ≤ 2 * max a b := abs_le.2
    ⟨by linarith [le_max_left a b, le_max_right a b],
      by linarith [le_max_left a b, le_max_right a b]⟩
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]
  exact (Real.rpow_le_rpow (abs_nonneg _) hle hp.le).trans
    ((Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))).trans_le
      (mul_le_mul_of_nonneg_left hmax (by positivity)))

omit [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X] in
private lemma rnDeriv_midpoint_ae {μ ν₁ ν₂ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    ((2⁻¹ : ℝ≥0) • (ν₁ + ν₂)).rnDeriv μ =ᵐ[μ]
      fun x ↦ (2⁻¹ : ℝ≥0∞) * (ν₁.rnDeriv μ x + ν₂.rnDeriv μ x) := by
  filter_upwards [Measure.rnDeriv_smul_left (ν₁ + ν₂) μ (2⁻¹ : ℝ≥0),
    Measure.rnDeriv_add ν₁ ν₂ μ] with x hsm had
  rw [hsm, Pi.smul_apply, had, Pi.add_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

omit [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X] in
private lemma negRenyiEntropy_midpoint_lt_top {N : ℝ} (hN : N < 0) {μ ν₁ ν₂ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h1 : negRenyiEntropy N μ ν₁ < ⊤) (h2 : negRenyiEntropy N μ ν₂ < ⊤) :
    negRenyiEntropy N μ ((2⁻¹ : ℝ≥0) • (ν₁ + ν₂)) < ⊤ := by
  have hp1 := one_lt_one_sub_inv hN
  have hν₁ := negRenyiEntropy_lt_top_imp_ac hN h1
  have hν₂ := negRenyiEntropy_lt_top_imp_ac hN h2
  rw [negRenyiEntropy_of_ac hN ((Measure.AbsolutelyContinuous.smul_left (hν₁.add hν₂) _).trans
    (Measure.AbsolutelyContinuous.mk fun _ _ hμs ↦ by simp [hμs]))]
  refine (lintegral_mono_ae
    (g := fun x ↦ (2⁻¹ : ℝ≥0∞) * ν₁.rnDeriv μ x ^ (1 - N⁻¹) +
      (2⁻¹ : ℝ≥0∞) * ν₂.rnDeriv μ x ^ (1 - N⁻¹))
    ((rnDeriv_midpoint_ae (μ := μ) (ν₁ := ν₁) (ν₂ := ν₂)).mono fun x hx ↦ ?_)).trans_lt ?_
  · rw [hx]
    simpa [mul_add] using ENNReal.rpow_arith_mean_le_arith_mean2_rpow (2⁻¹ : ℝ≥0∞)
      (2⁻¹ : ℝ≥0∞) (ν₁.rnDeriv μ x) (ν₂.rnDeriv μ x) ENNReal.inv_two_add_inv_two hp1.le
  · rw [lintegral_add_left (((Measure.measurable_rnDeriv _ _).pow_const _).const_mul _),
      lintegral_const_mul _ ((Measure.measurable_rnDeriv _ _).pow_const _),
      lintegral_const_mul _ ((Measure.measurable_rnDeriv _ _).pow_const _),
      ← negRenyiEntropy_of_ac hN hν₁, ← negRenyiEntropy_of_ac hN hν₂]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by norm_num) h1, ENNReal.mul_lt_top (by norm_num) h2⟩

/-- **Radon–Riesz $L^1$ density convergence (Bochner form)**: on a pseudometrizable Borel space
$X$ with Borel probability $\mu$, if $\nu_n \rightharpoonup \nu$ weakly and
$\limsup_{n \to \infty} S_{N,\mu}(\nu_n) \le S_{N,\mu}(\nu) < \infty$ ($N < 0$), then
$\int \lvert d\nu_n/d\mu - d\nu/d\mu \rvert \, d\mu \to 0$. -/
theorem tendsto_integral_abs_rnDeriv_sub_of_tendsto_negRenyiEntropy {N : ℝ} (hN : N < 0)
    {μ : Measure X} [IsProbabilityMeasure μ] {νs : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hweak : Tendsto νs atTop (𝓝 ν))
    (hlim : limsup (fun n ↦ negRenyiEntropy N μ (νs n).toMeasure) atTop ≤
      negRenyiEntropy N μ ν.toMeasure)
    (hfin : negRenyiEntropy N μ ν.toMeasure < ⊤) :
    Tendsto (fun n ↦ ∫ x, |((νs n : Measure X).rnDeriv μ x).toReal -
      ((ν : Measure X).rnDeriv μ x).toReal| ∂μ) atTop (𝓝 0) := by
  let _ := ‹TopologicalSpace.PseudoMetrizableSpace X›
  set p : ℝ := 1 - N⁻¹; have hp1 := one_lt_one_sub_inv hN; have hp₀ := zero_lt_one.trans hp1
  set ρs : ℕ → X → ℝ := fun n x ↦ ((νs n : Measure X).rnDeriv μ x).toReal
  set ρ : X → ℝ := fun x ↦ ((ν : Measure X).rnDeriv μ x).toReal
  have hρp := rnDeriv_rpow_integrable_of_negRenyiEntropy_lt_top hN hfin
  let νms : ℕ → FiniteMeasure X :=
    fun n ↦ (2⁻¹ : ℝ≥0) • ((νs n).toFiniteMeasure + ν.toFiniteMeasure)
  have hmid_liminf : negRenyiEntropy N μ ν.toMeasure ≤
      liminf (fun n ↦ negRenyiEntropy N μ (νms n : Measure X)) atTop := by
    let μF : FiniteMeasure X := ⟨μ, inferInstance⟩
    let νF : FiniteMeasure X := (2⁻¹ : ℝ≥0) • (ν.toFiniteMeasure + ν.toFiniteMeasure)
    have hνF_eq : (νF : Measure X) = ν.toMeasure := by
      ext s _; simp only [νF, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_add,
        smul_apply, add_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
      rw [← mul_two, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv two_ne_zero,
        ENNReal.coe_ofNat, mul_comm _ (2 : ℝ≥0∞), ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [← hνF_eq]
    exact negRenyiEntropy_le_liminf_finiteMeasure hN (tendsto_const_nhds (x := μF))
      (tendsto_const_nhds.smul
        ((ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hweak).add
          tendsto_const_nhds))
  have hev_lt : ∀ᶠ n in atTop, negRenyiEntropy N μ (νs n).toMeasure < ⊤ :=
    (eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (by
      conv_lhs => rw [← add_zero (negRenyiEntropy N μ ν.toMeasure)]
      exact ENNReal.add_lt_add_left hfin.ne zero_lt_one))).mono fun _ h ↦ h.trans_le le_top
  set S : ℝ := (negRenyiEntropy N μ ν.toMeasure).toReal
  have hS_pos : 0 < S :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_negRenyiEntropy hN)).ne' hfin.ne
  have hsub_p_of : ∀ n, negRenyiEntropy N μ (νs n).toMeasure < ⊤ →
      Integrable (fun x ↦ |ρs n x - ρ x| ^ p) μ := fun n hn_lt ↦
    Integrable.mono (((rnDeriv_rpow_integrable_of_negRenyiEntropy_lt_top hN hn_lt).add
      hρp).const_mul (2 ^ p)) (((continuous_abs.measurable.comp
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
        (Measure.measurable_rnDeriv _ _).ennreal_toReal)).pow_const _).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact abs_sub_rpow_le_two_rpow_mul_add hp₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hp_int_tendsto : Tendsto (fun n ↦ ∫ x, |ρs n x - ρ x| ^ p ∂μ) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ eventually_atTop.1 ?_
    let η : ℝ := ε / (8 * S)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, huc⟩ :=
      TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le (E := ℝ) hp1 hη
    let M : ℝ := 2 ^ p + 2 * (2 ^ (p - 1) + δ * η)
    let τ : ℝ := min S (δ * ε / (2 * M)); have hτ : 0 < τ := lt_min hS_pos (by positivity)
    have hsup_lt : limsup (fun n ↦ negRenyiEntropy N μ (νs n).toMeasure) atTop <
        negRenyiEntropy N μ ν.toMeasure + ENNReal.ofReal τ := lt_of_le_of_lt hlim (by
      conv_lhs => rw [← add_zero (negRenyiEntropy N μ ν.toMeasure)]
      exact ENNReal.add_lt_add_left hfin.ne (ENNReal.ofReal_pos.2 hτ))
    have hinf_gt : negRenyiEntropy N μ ν.toMeasure - ENNReal.ofReal (τ / 2) <
        liminf (fun n ↦ negRenyiEntropy N μ (νms n : Measure X)) atTop :=
      lt_of_lt_of_le (ENNReal.sub_lt_self hfin.ne
        (zero_lt_one.trans_le (one_le_negRenyiEntropy hN)).ne'
        (ENNReal.ofReal_pos.2 (half_pos hτ)).ne') hmid_liminf
    filter_upwards [hev_lt, eventually_lt_of_limsup_lt hsup_lt,
      eventually_lt_of_lt_liminf hinf_gt] with n hn_lt h1 h2
    let νm : Measure X := (νms n : Measure X)
    have hνm_fin : negRenyiEntropy N μ νm < ⊤ :=
      negRenyiEntropy_midpoint_lt_top hN hn_lt hfin
    have hmid_ae :
        ∀ᵐ x ∂μ, (2 : ℝ) ^ p * (νm.rnDeriv μ x).toReal ^ p = (ρs n x + ρ x) ^ p := by
      filter_upwards [rnDeriv_midpoint_ae (μ := μ) (ν₁ := (νs n : Measure X))
        (ν₂ := (ν : Measure X)), Measure.rnDeriv_ne_top (νs n : Measure X) μ,
        Measure.rnDeriv_ne_top (ν : Measure X) μ] with x hx hm1 hm2
      rw [show νm = (2⁻¹ : ℝ≥0) • ((νs n : Measure X) + (ν : Measure X)) from rfl, hx,
        ENNReal.toReal_mul, ENNReal.toReal_add hm1 hm2,
        show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by norm_num, ← Real.mul_rpow zero_le_two (by positivity)]
      dsimp [ρs, ρ]; congr 1; ring
    have hρnp := rnDeriv_rpow_integrable_of_negRenyiEntropy_lt_top hN hn_lt
    have hadd_p : Integrable (fun x ↦ (ρs n x + ρ x) ^ p) μ :=
      ((rnDeriv_rpow_integrable_of_negRenyiEntropy_lt_top hN hνm_fin).const_mul (2 ^ p)).congr
        hmid_ae
    have hsub_p := hsub_p_of n hn_lt
    have huc_int :
        2 ^ p * (negRenyiEntropy N μ νm).toReal + δ * (∫ x, |ρs n x - ρ x| ^ p ∂μ) ≤
          (2 ^ (p - 1) + δ * η) * ((negRenyiEntropy N μ (νs n).toMeasure).toReal + S) := by
      rw [negRenyiEntropy_eq_integral_rpow hN hνm_fin, negRenyiEntropy_eq_integral_rpow hN hn_lt,
        show S = ∫ x, ρ x ^ p ∂μ from negRenyiEntropy_eq_integral_rpow hN hfin,
        ← integral_const_mul, integral_congr_ae hmid_ae, ← integral_const_mul,
        ← integral_add hadd_p (hsub_p.const_mul δ), ← integral_add hρnp hρp,
        ← integral_const_mul]
      refine integral_mono (hadd_p.add (hsub_p.const_mul δ)) ((hρnp.add hρp).const_mul _)
        fun x ↦ ?_
      have hx := huc (ρs n x) (ρ x)
      rw [Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg ENNReal.toReal_nonneg] at hx
      exact hx
    have h1_real : (negRenyiEntropy N μ (νs n).toMeasure).toReal < S + τ := by
      rw [← ENNReal.ofReal_toReal hn_lt.ne, ← ENNReal.ofReal_toReal hfin.ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hτ.le] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h1
    have h2_real : S - τ / 2 < (negRenyiEntropy N μ νm).toReal := by
      have hp_diff : 0 < S - τ / 2 := by linarith [min_le_left S (δ * ε / (2 * M))]
      have hνm_pos : 0 < (negRenyiEntropy N μ νm).toReal :=
        ENNReal.toReal_pos (lt_of_le_of_lt zero_le h2).ne' hνm_fin.ne
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal hνm_fin.ne,
        ← ENNReal.ofReal_sub _ (half_pos hτ).le] at h2
      exact (ENNReal.ofReal_lt_ofReal_iff hνm_pos).1 (by simpa [max_eq_left hp_diff.le] using h2)
    have h2p_eq : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by rw [Real.rpow_sub_one two_ne_zero]; ring
    have hMτ : M * τ ≤ δ * ε / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * M)).1 (min_le_right S _ : τ ≤ _); linarith
    have hη_bd : δ * η * (2 * S) = δ * ε / 4 := by dsimp [η]; field_simp [hS_pos.ne']; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    exact lt_of_mul_lt_mul_left (show δ * (∫ x, |ρs n x - ρ x| ^ p ∂μ) < δ * ε by
      have h1' := mul_lt_mul_of_pos_left (by linarith :
        (negRenyiEntropy N μ (νs n).toMeasure).toReal + S < 2 * S + τ)
        (by positivity : 0 < 2 ^ (p - 1) + δ * η)
      have h2' := mul_lt_mul_of_pos_left h2_real (by positivity : (0 : ℝ) < 2 ^ p)
      dsimp [M] at hMτ; nlinarith [mul_pos hδ hε]) hδ.le
  suffices hlim_enn :
      Tendsto (fun n ↦ ENNReal.ofReal (∫ x, |ρs n x - ρ x| ∂μ)) atTop (𝓝 0) by
    simpa [ENNReal.toReal_zero] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn).congr fun n ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)
  have hpow_root :
      Tendsto (fun n ↦ (ENNReal.ofReal (∫ x, |ρs n x - ρ x| ^ p ∂μ)) ^ (1 / p))
        atTop (𝓝 0) := (ENNReal.zero_rpow_of_pos (one_div_pos.2 hp₀)) ▸
    ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hp_int_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_root
    (Eventually.of_forall fun _ ↦ zero_le) (hev_lt.mono fun n hn_lt ↦ ?_)
  have hint_abs : Integrable (fun x ↦ |ρs n x - ρ x|) μ :=
    ((Measure.integrable_toReal_rnDeriv).sub Measure.integrable_toReal_rnDeriv).abs
  rw [ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  have hmeas_abs : Measurable (fun x ↦ |ρs n x - ρ x|) :=
    continuous_abs.measurable.comp ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp1)
    hmeas_abs.ennreal_ofReal.aemeasurable (aemeasurable_const (b := 1))
  simp only [Pi.mul_apply, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one] at hhold
  refine hhold.trans (ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hp₀).le)
  rw [ofReal_integral_eq_lintegral_ofReal (hsub_p_of n hn_lt)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact lintegral_mono fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le).le

/-- **Radon–Riesz $L^1$ density convergence (extended distance form)**: under the hypotheses of
`tendsto_integral_abs_rnDeriv_sub_of_tendsto_negRenyiEntropy`,
$\int \mathrm{edist}(d\nu_n/d\mu, d\nu/d\mu) \, d\mu \to 0$. -/
theorem tendsto_lintegral_edist_rnDeriv_of_limsup_negRenyiEntropy {N : ℝ} (hN : N < 0)
    {μ : Measure X} [IsProbabilityMeasure μ] {νs : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hweak : Tendsto νs atTop (𝓝 ν))
    (hlim : limsup (fun n ↦ negRenyiEntropy N μ (νs n).toMeasure) atTop ≤
      negRenyiEntropy N μ ν.toMeasure)
    (hfin : negRenyiEntropy N μ ν.toMeasure < ⊤) :
    Tendsto (fun n ↦ ∫⁻ x, edist ((νs n : Measure X).rnDeriv μ x)
      ((ν : Measure X).rnDeriv μ x) ∂μ) atTop (𝓝 0) := by
  refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
    (tendsto_integral_abs_rnDeriv_sub_of_tendsto_negRenyiEntropy hN hweak hlim hfin)).congr
    fun n ↦ ?_
  have hint_abs : Integrable (fun x ↦ |((νs n : Measure X).rnDeriv μ x).toReal -
      ((ν : Measure X).rnDeriv μ x).toReal|) μ :=
    ((Measure.integrable_toReal_rnDeriv).sub Measure.integrable_toReal_rnDeriv).abs
  rw [ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top (νs n : Measure X) μ,
    Measure.rnDeriv_ne_top (ν : Measure X) μ] with x h1 h2
  lift (νs n : Measure X).rnDeriv μ x to ℝ≥0 using h1 with a
  lift (ν : Measure X).rnDeriv μ x to ℝ≥0 using h2 with b
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.edist_coe, edist_nndist,
    ← ENNReal.ofReal_coe_nnreal, NNReal.nndist_eq]
  rcases le_total a b with hle | hle
  · rw [tsub_eq_zero_of_le hle, max_eq_right zero_le, abs_of_nonpos (sub_nonpos.2
      (NNReal.coe_le_coe.2 hle)), neg_sub, NNReal.coe_sub hle]
  · rw [tsub_eq_zero_of_le hle, max_eq_left zero_le, abs_of_nonneg (sub_nonneg.2
      (NNReal.coe_le_coe.2 hle)), NNReal.coe_sub hle]

end RadonRiesz

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2` for $N = -1$: for $\mu = \frac{1}{2}\delta_0 +
\frac{1}{2}\delta_1$ and $\nu = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$, we have
$S_{-1,\mu}(\nu) = \frac{5}{4} \in (1, \infty)$. -/
theorem negRenyiEntropy_finTwo_witness :
    ∃ μ ν : Measure (Fin 2), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      negRenyiEntropy (-1) μ ν = 5 / 4 ∧ 1 < negRenyiEntropy (-1) μ ν := by
  let μ : Measure (Fin 2) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  let f : Fin 2 → ℝ≥0∞ := ![2⁻¹, 3 / 2]
  have h12 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by norm_num
  have h32 : (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by norm_num
  have h54 : (5 / 4 : ℝ≥0∞) = ((5 / 4 : ℝ≥0) : ℝ≥0∞) := by norm_num
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hμ0 : μ {0} = 2⁻¹ := by simp [μ]
  have hμ1 : μ {1} = 2⁻¹ := by simp [μ]
  have hν : IsProbabilityMeasure (μ.withDensity f) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
      Fin.sum_univ_two, hμ0, hμ1, show f 0 = 2⁻¹ from rfl, show f 1 = 3 / 2 from rfl,
      h12, h32, ← ENNReal.coe_one]; norm_cast; norm_num⟩
  have hent : negRenyiEntropy (-1) μ (μ.withDensity f) = 5 / 4 := by
    rw [negRenyiEntropy_withDensity (by norm_num) (Measurable.of_discrete).aemeasurable,
      lintegral_fintype, Fin.sum_univ_two, hμ0, hμ1, show f 0 = 2⁻¹ from rfl,
      show f 1 = 3 / 2 from rfl, show (1 : ℝ) - (-1 : ℝ)⁻¹ = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ENNReal.rpow_natCast, h12, h32, h54]; norm_cast; norm_num
  exact ⟨μ, μ.withDensity f, hμ, hν, hent, by
    rw [hent, h54, ← ENNReal.coe_one, ENNReal.coe_lt_coe]; norm_num⟩

end Witness

end MeasureTheory
