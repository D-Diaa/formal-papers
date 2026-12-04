module

public import PaperLib.Probability.RandomMeasure.StickBreaking

import PaperLib.Probability.Moments.MarkovKrein.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Pitman--Yor Process: Stick-Breaking Definition, Invariance, and Integrability

This module develops the two-parameter Pitman--Yor process `PY(α, θ, G)` (`0 ≤ α < 1`, `θ > -α`,
probability base measure `G`) on an arbitrary measurable space `(X, 𝒳)`: inhomogeneous Beta
stick-breaking laws, canonical Sethuraman realization and universal existence, almost-sure stick
decay and probability-measure realizations, pushforward/distributional/congruence invariance, exact
reduction to Ferguson's Dirichlet process at `α = 0`, Campbell first-moment formulas, almost-sure
`L^α` integrability (`α ∈ (0, 1)`), and explicit positive and negative witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.pitmanYorBetaLaw`, `ProbabilityTheory.pitmanYorSampleLaw`,
  `ProbabilityTheory.IsPitmanYorProcess`, `ProbabilityTheory.isPitmanYorProcess_def`,
  `ProbabilityTheory.isPitmanYorProcess_iff`
- `ProbabilityTheory.ae_tendsto_prod_one_sub_zero_pitmanYor`,
  `ProbabilityTheory.ae_hasSum_sethuramanWeight_eq_one_pitmanYor`,
  `ProbabilityTheory.ae_tsum_sethuramanWeight_eq_one_pitmanYor`,
  `ProbabilityTheory.isPitmanYorProcess_sethuramanMeasure`,
  `ProbabilityTheory.isPitmanYorProcess_canonical_sethuramanMeasure`,
  `ProbabilityTheory.exists_isPitmanYorProcess`
- `ProbabilityTheory.IsPitmanYorProcess.ae_isProbabilityMeasure`,
  `ProbabilityTheory.IsPitmanYorProcess.ae_apply_eq_zero`,
  `ProbabilityTheory.IsPitmanYorProcess.map`,
  `ProbabilityTheory.IsPitmanYorProcess.of_identDistrib`,
  `ProbabilityTheory.IsPitmanYorProcess.congr`
- `ProbabilityTheory.isPitmanYorProcess_zero_iff_isDirichletProcess`,
  `ProbabilityTheory.IsPitmanYorProcess.isDirichletProcess_of_zero`,
  `ProbabilityTheory.IsDirichletProcess.isPitmanYorProcess_of_zero`
- `ProbabilityTheory.IsPitmanYorProcess.lintegral_lintegral_eq`,
  `ProbabilityTheory.IsPitmanYorProcess.bind_eq`,
  `ProbabilityTheory.IsPitmanYorProcess.ae_integrable`,
  `ProbabilityTheory.IsPitmanYorProcess.integrable_integral`,
  `ProbabilityTheory.IsPitmanYorProcess.integral_integral_eq`,
  `ProbabilityTheory.ae_summable_sethuramanWeight_mul_abs_pitmanYor`,
  `ProbabilityTheory.IsPitmanYorProcess.ae_integrable_of_rpow_integrable`
- `ProbabilityTheory.isPitmanYorProcess_twoAtomDirichletMap`,
  `ProbabilityTheory.not_isPitmanYorProcess_const_restrict_Icc_volume`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Stick-breaking definition, sample law, and projections -/

section Definition

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The `n`-th stick-breaking proportion distribution `Beta(1 - α, θ + (n + 1) * α)` of a
Pitman--Yor process (`0 ≤ α < 1`, `θ > -α`, zero-indexed). -/
def pitmanYorBetaLaw (α θ : ℝ) (n : ℕ) : Measure ℝ :=
  betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)

/-- Defining equation for `pitmanYorBetaLaw`. -/
theorem pitmanYorBetaLaw_def (α θ : ℝ) (n : ℕ) :
    pitmanYorBetaLaw α θ n = betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α) := (rfl)

/-- At `α = 0`, `pitmanYorBetaLaw 0 θ n` reduces to the homogeneous `Beta(1, θ)` law. -/
@[simp, grind =]
theorem pitmanYorBetaLaw_zero (θ : ℝ) (n : ℕ) : pitmanYorBetaLaw 0 θ n = betaMeasure 1 θ := by
  simp [pitmanYorBetaLaw_def]

/-- Shifting the index `n` by one shifts the strength parameter from `θ` to `θ + α`. -/
@[simp]
theorem pitmanYorBetaLaw_succ (α θ : ℝ) (n : ℕ) :
    pitmanYorBetaLaw α θ (n + 1) = pitmanYorBetaLaw α (θ + α) n := by
  simp only [pitmanYorBetaLaw_def, Nat.cast_add, Nat.cast_one]
  congr 1; ring

/-- Each `pitmanYorBetaLaw α θ n` is a probability measure whenever `0 ≤ α < 1` and `-α < θ`. -/
theorem isProbabilityMeasure_pitmanYorBetaLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) (n : ℕ) : IsProbabilityMeasure (pitmanYorBetaLaw α θ n) := by
  rw [pitmanYorBetaLaw_def]
  exact isProbabilityMeasureBeta (sub_pos.mpr hα1) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- Canonical product probability law on `(ℕ → ℝ) × (ℕ → X)` driving Sethuraman's stick-breaking
construction for `PY(α, θ, G)`. -/
def pitmanYorSampleLaw (α θ : ℝ) (G : Measure X) : Measure ((ℕ → ℝ) × (ℕ → X)) :=
  (Measure.infinitePi (pitmanYorBetaLaw α θ)).prod (Measure.infinitePi fun _ : ℕ ↦ G)

/-- Defining equation for `pitmanYorSampleLaw`. -/
theorem pitmanYorSampleLaw_def (α θ : ℝ) (G : Measure X) :
    pitmanYorSampleLaw α θ G =
      (Measure.infinitePi (pitmanYorBetaLaw α θ)).prod (Measure.infinitePi fun _ : ℕ ↦ G) := (rfl)

/-- At `α = 0` and `θ > 0`, `pitmanYorSampleLaw 0 θ G` equals `sethuramanSampleLaw (ofReal θ • G)`
for any probability measure `G`. -/
theorem pitmanYorSampleLaw_zero (θ : ℝ) (hθ : 0 < θ) (G : Measure X) [IsProbabilityMeasure G] :
    pitmanYorSampleLaw 0 θ G = sethuramanSampleLaw (ENNReal.ofReal θ • G) := by
  rw [pitmanYorSampleLaw_def, sethuramanSampleLaw_def]
  have hbeta : pitmanYorBetaLaw 0 θ = fun _ : ℕ ↦ betaMeasure 1 θ :=
    funext fun n ↦ pitmanYorBetaLaw_zero θ n
  have hreal : (ENNReal.ofReal θ • G).real univ = θ := by
    simp [measureReal_def, hθ.le]
  have hnorm : ((ENNReal.ofReal θ • G) univ)⁻¹ • (ENNReal.ofReal θ • G) = G := by
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul]
    rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top, one_smul]
  simp only [hbeta, hreal, hnorm]

/-- For `0 ≤ α < 1`, `θ > -α`, and probability measure `G`, `pitmanYorSampleLaw α θ G` is a
probability measure. -/
theorem isProbabilityMeasure_pitmanYorSampleLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) (G : Measure X) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (pitmanYorSampleLaw α θ G) := by
  have _ (n : ℕ) : IsProbabilityMeasure (pitmanYorBetaLaw α θ n) :=
    isProbabilityMeasure_pitmanYorBetaLaw hα0 hα1 hθ n
  rw [pitmanYorSampleLaw_def]; infer_instance

/-- A measurable random measure `D : Ω → Measure X` is a **Pitman--Yor process** `PY(α, θ, G)`
under `P` if `P` and `G` are probability measures, `D` is Giry-measurable, `0 ≤ α < 1`,
`θ > -α`, and `P.map D` coincides with the pushforward of `pitmanYorSampleLaw α θ G` along the
Sethuraman stick-breaking map. -/
def IsPitmanYorProcess (P : Measure Ω) (D : Ω → Measure X) (α θ : ℝ) (G : Measure X) : Prop :=
  IsProbabilityMeasure P ∧ Measurable D ∧ IsProbabilityMeasure G ∧ 0 ≤ α ∧ α < 1 ∧ -α < θ ∧
    P.map D = (pitmanYorSampleLaw α θ G).map (fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2)

/-- Defining equation for `IsPitmanYorProcess`. -/
theorem isPitmanYorProcess_def (P : Measure Ω) (D : Ω → Measure X) (α θ : ℝ) (G : Measure X) :
    IsPitmanYorProcess P D α θ G = (IsProbabilityMeasure P ∧ Measurable D ∧ IsProbabilityMeasure G ∧
      0 ≤ α ∧ α < 1 ∧ -α < θ ∧
      P.map D = (pitmanYorSampleLaw α θ G).map
        (fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2)) := (rfl)

/-- Logical characterization of `IsPitmanYorProcess`. -/
@[simp, grind =]
theorem isPitmanYorProcess_iff {P : Measure Ω} {D : Ω → Measure X} {α θ : ℝ} {G : Measure X} :
    IsPitmanYorProcess P D α θ G ↔ IsProbabilityMeasure P ∧ Measurable D ∧ IsProbabilityMeasure G ∧
      0 ≤ α ∧ α < 1 ∧ -α < θ ∧
      P.map D = (pitmanYorSampleLaw α θ G).map
        (fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2) := (Iff.rfl)

section Projections
variable {P : Measure Ω} {D : Ω → Measure X} {α θ : ℝ} {G : Measure X}

/-- The ambient probability space measure of a Pitman--Yor process is a probability measure. -/
theorem IsPitmanYorProcess.isProbabilityMeasure (h : IsPitmanYorProcess P D α θ G) :
    IsProbabilityMeasure P := (isPitmanYorProcess_iff.mp h).1

/-- A Pitman--Yor process is Giry-measurable into `Measure X`. -/
@[fun_prop]
theorem IsPitmanYorProcess.measurable (h : IsPitmanYorProcess P D α θ G) : Measurable D :=
  (isPitmanYorProcess_iff.mp h).2.1

/-- The base measure of a Pitman--Yor process is a probability measure. -/
theorem IsPitmanYorProcess.isProbabilityMeasure_base (h : IsPitmanYorProcess P D α θ G) :
    IsProbabilityMeasure G := (isPitmanYorProcess_iff.mp h).2.2.1

/-- Lower bound `0 ≤ α` on the discount parameter of a Pitman--Yor process. -/
theorem IsPitmanYorProcess.alpha_nonneg (h : IsPitmanYorProcess P D α θ G) : 0 ≤ α :=
  (isPitmanYorProcess_iff.mp h).2.2.2.1

/-- Upper bound `α < 1` on the discount parameter of a Pitman--Yor process. -/
theorem IsPitmanYorProcess.alpha_lt_one (h : IsPitmanYorProcess P D α θ G) : α < 1 :=
  (isPitmanYorProcess_iff.mp h).2.2.2.2.1

/-- Lower bound `-α < θ` on the strength parameter of a Pitman--Yor process. -/
theorem IsPitmanYorProcess.neg_alpha_lt_theta (h : IsPitmanYorProcess P D α θ G) : -α < θ :=
  (isPitmanYorProcess_iff.mp h).2.2.2.2.2.1

/-- Uniqueness in Giry law: `P.map D` equals the pushforward of `pitmanYorSampleLaw α θ G` under
the Sethuraman map. -/
theorem IsPitmanYorProcess.map_eq_canonical (h : IsPitmanYorProcess P D α θ G) :
    P.map D = (pitmanYorSampleLaw α θ G).map
      (fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2) :=
  (isPitmanYorProcess_iff.mp h).2.2.2.2.2.2

/-- Any two Pitman--Yor processes `D₁, D₂ ~ PY(α, θ, G)` share the same Giry law on `Measure X`. -/
theorem IsPitmanYorProcess.map_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {D' : Ω' → Measure X} (h₁ : IsPitmanYorProcess P D α θ G)
    (h₂ : IsPitmanYorProcess P' D' α θ G) : P.map D = P'.map D' :=
  h₁.map_eq_canonical.trans h₂.map_eq_canonical.symm

end Projections
end Definition

/-! ### Almost-sure remainder decay, Sethuraman realizations, invariance, and Dirichlet limit -/

section StickBreakingProperties
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private lemma ae_mem_Ioo_pitmanYor {P : Measure Ω} {α θ : ℝ}
    {V : ℕ → Ω → ℝ} (hVl : ∀ n, HasLaw (V n) (pitmanYorBetaLaw α θ n) P) :
    ∀ᵐ ω ∂P, ∀ n, V n ω ∈ Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun n ↦ (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
    ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure _ _)

private lemma integral_one_sub_pitmanYorBetaLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) (j : ℕ) :
    ∫ v, (1 - v) ∂pitmanYorBetaLaw α θ j =
      1 - (1 - α) / (θ + (j : ℝ) * α + 1) := by
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  have hb : 0 < θ + ((j : ℝ) + 1) * α := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [pitmanYorBetaLaw_def]
  have _ := isProbabilityMeasureBeta ha hb
  rw [integral_sub (integrable_const 1)
      ((integrable_pow_betaMeasure ha hb 1).congr (ae_of_all _ fun _ ↦ pow_one _)),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_id_betaMeasure ha hb]
  have hden : θ + (j : ℝ) * α + 1 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hsum_eq : 1 - α + (θ + ((j : ℝ) + 1) * α) = θ + (j : ℝ) * α + 1 := by ring
  rw [hsum_eq]

private lemma tendsto_prod_one_sub_exp_pitmanYor {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) :
    Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - (1 - α) / (θ + (j : ℝ) * α + 1)))
      atTop (nhds 0) := by
  let a (j : ℕ) : ℝ := (1 - α) / (θ + (j : ℝ) * α + 1)
  have ha_nonneg (j : ℕ) : 0 ≤ a j := by
    have hden : 0 < θ + (j : ℝ) * α + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact div_nonneg (sub_nonneg.mpr hα1.le) hden.le
  have ha_le_one (j : ℕ) : a j ≤ 1 := by
    have hden : 0 < θ + (j : ℝ) * α + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact (div_le_one hden).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  have hprod_le (N : ℕ) :
      ∏ j ∈ Finset.range N, (1 - a j) ≤ Real.exp (-(∑ j ∈ Finset.range N, a j)) := by
    calc ∏ j ∈ Finset.range N, (1 - a j)
        ≤ ∏ j ∈ Finset.range N, Real.exp (-a j) := by
          gcongr with j hj
          · exact fun j _ ↦ sub_nonneg.mpr (ha_le_one j)
          · simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a j)
      _ = Real.exp (-(∑ j ∈ Finset.range N, a j)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hsum_top : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, a j) atTop atTop := by
    let c : ℝ := (1 - α) / (|θ| + 2)
    have hc : 0 < c := div_pos (sub_pos.mpr hα1) (by positivity)
    have hlb (j : ℕ) : c * (1 / ((j : ℝ) + 1)) ≤ a j := by
      have hden1 : 0 < θ + (j : ℝ) * α + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hden2 : 0 < |θ| + 2 := by positivity
      have hj1 : 0 < (j : ℝ) + 1 := by positivity
      have hle_den : θ + (j : ℝ) * α + 1 ≤ (|θ| + 2) * ((j : ℝ) + 1) := by
        nlinarith [le_abs_self θ, Nat.cast_nonneg (α := ℝ) j, hα0, hα1]
      dsimp [c, a]
      rw [mul_one_div, div_div, div_le_div_iff₀ (mul_pos hden2 hj1) hden1]
      exact mul_le_mul_of_nonneg_left hle_den (sub_nonneg.mpr hα1.le)
    have hdiv : Tendsto (fun N ↦ c * ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1))) atTop atTop :=
      Tendsto.const_mul_atTop hc Real.tendsto_sum_range_one_div_nat_succ_atTop
    refine tendsto_atTop_mono (fun N ↦ ?_) hdiv
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hlb j
  have hexp_zero : Tendsto (fun N ↦ Real.exp (-(∑ j ∈ Finset.range N, a j))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
  exact squeeze_zero (fun N ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (ha_le_one j))
    hprod_le hexp_zero

/-- **Almost-sure stick-remainder decay for Pitman--Yor.** For mutually independent
`V n ~ Beta(1 - α, θ + (n + 1) * α)` (`0 ≤ α < 1`, `θ > -α`), `∏_{j < N} (1 - V_j) → 0`
almost surely. -/
theorem ae_tendsto_prod_one_sub_zero_pitmanYor {P : Measure Ω} [IsProbabilityMeasure P]
    {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (pitmanYorBetaLaw α θ n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - V j ω)) atTop (nhds 0) := by
  have hmem := ae_mem_Ioo_pitmanYor hVl
  let U : ℕ → Ω → ℝ := fun j ω ↦ 1 - V j ω
  have hU_ind : iIndepFun U P := hVi.comp (fun _ x ↦ 1 - x) (fun _ ↦ by fun_prop)
  have hU_meas (j : ℕ) : AEStronglyMeasurable (U j) P :=
    ((measurable_const (a := (1 : ℝ))).sub
      (hVl j).aemeasurable.measurable_mk).aestronglyMeasurable.congr
      (by filter_upwards [(hVl j).aemeasurable.ae_eq_mk] with ω hω; simp [U, hω])
  have hU_int (j : ℕ) : ∫ ω, U j ω ∂P = 1 - (1 - α) / (θ + (j : ℝ) * α + 1) := by
    have hcomp := (hVl j).integral_comp (f := fun v : ℝ ↦ 1 - v)
      ((measurable_const (a := (1 : ℝ))).sub measurable_id).aestronglyMeasurable
    simpa [Function.comp_def, U] using hcomp.trans (integral_one_sub_pitmanYorBetaLaw hα0 hα1 hθ j)
  let R : ℕ → Ω → ℝ := fun N ω ↦ ∏ j ∈ Finset.range N, U j ω
  have hR_int (N : ℕ) :
      ∫ ω, R N ω ∂P = ∏ j ∈ Finset.range N, (1 - (1 - α) / (θ + (j : ℝ) * α + 1)) := by
    rw [show (fun ω ↦ R N ω) = fun ω ↦ ∏ j : Finset.range N, U j ω from
        funext fun ω ↦ (Finset.prod_coe_sort (Finset.range N) fun j ↦ U j ω).symm,
      (hU_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral fun j ↦ hU_meas j]
    rw [Finset.prod_coe_sort (Finset.range N) fun j ↦ ∫ ω, U j ω ∂P]
    exact Finset.prod_congr rfl fun j _ ↦ hU_int j
  have hR_meas (N : ℕ) : AEStronglyMeasurable (R N) P :=
    Finset.aestronglyMeasurable_fun_prod (Finset.range N) fun j _ ↦ hU_meas j
  let Rlim : Ω → ℝ := fun ω ↦ ⨅ N : ℕ, R N ω
  have h_anti : ∀ᵐ ω ∂P, Antitone (fun N ↦ R N ω) ∧ ∀ N, R N ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hmem] with ω hω
    have hU01 (j : ℕ) : U j ω ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hω j).2, sub_lt_self 1 (hω j).1⟩
    have h01 (N : ℕ) : R N ω ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun j _ ↦ (hU01 j).1.le,
        Finset.prod_le_one₀ (fun j _ ↦ (hU01 j).1.le) fun j _ ↦ (hU01 j).2.le⟩
    refine ⟨antitone_nat_of_succ_le fun N ↦ ?_, h01⟩
    change (∏ j ∈ Finset.range (N + 1), U j ω) ≤ R N ω
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (h01 N).1 (hU01 N).2.le
  have h_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N ↦ R N ω) atTop (nhds (Rlim ω)) :=
    h_anti.mono fun _ ⟨hanti, h01⟩ ↦
      tendsto_atTop_ciInf hanti ⟨0, forall_mem_range.mpr fun N ↦ (h01 N).1⟩
  have h_int_tendsto : Tendsto (fun N ↦ ∫ ω, R N ω ∂P) atTop (nhds (∫ ω, Rlim ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hR_meas (integrable_const 1)
      (fun N ↦ h_anti.mono fun _ ⟨_, h01⟩ ↦ (Real.norm_of_nonneg (h01 N).1).trans_le (h01 N).2)
      h_tendsto
  have h_prod_zero : Tendsto (fun N ↦ ∫ ω, R N ω ∂P) atTop (nhds 0) := by
    simpa [hR_int] using tendsto_prod_one_sub_exp_pitmanYor hα0 hα1 hθ
  have hRlim_int : Integrable Rlim P := Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop hR_meas h_tendsto) 1 <|
    h_anti.mono fun _ ⟨_, h01⟩ ↦ by
      rw [Real.norm_of_nonneg (le_ciInf fun N ↦ (h01 N).1)]
      exact ciInf_le_of_le ⟨0, forall_mem_range.mpr fun N ↦ (h01 N).1⟩ 0 (h01 0).2
  have hRlim_ae : Rlim =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (h_anti.mono fun _ ⟨_, h01⟩ ↦ le_ciInf fun N ↦ (h01 N).1)
      hRlim_int).mp (tendsto_nhds_unique h_int_tendsto h_prod_zero)
  filter_upwards [h_tendsto, hRlim_ae] with ω hω h0
  exact (show Rlim ω = 0 from h0) ▸ hω

/-- **Almost-sure unit weight sum (`HasSum` form) for Pitman--Yor.** -/
theorem ae_hasSum_sethuramanWeight_eq_one_pitmanYor {P : Measure Ω} [IsProbabilityMeasure P]
    {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (pitmanYorBetaLaw α θ n) P) :
    ∀ᵐ ω ∂P, HasSum (fun n ↦ sethuramanWeight (fun j ↦ V j ω) n) 1 := by
  filter_upwards [ae_mem_Ioo_pitmanYor hVl,
    ae_tendsto_prod_one_sub_zero_pitmanYor hα0 hα1 hθ hVi hVl] with ω hω hrem
  refine hasSum_iff_tendsto_nat_of_nonneg
    (sethuramanWeight_nonneg fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) 1 |>.mpr ?_
  simp_rw [sum_sethuramanWeight_range]; simpa using tendsto_const_nhds.sub hrem

/-- **Almost-sure unit weight sum (`tsum` form) for Pitman--Yor.** -/
theorem ae_tsum_sethuramanWeight_eq_one_pitmanYor {P : Measure Ω} [IsProbabilityMeasure P]
    {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (pitmanYorBetaLaw α θ n) P) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ sethuramanWeight (fun j ↦ V j ω) n) ∧
      (∑' n, sethuramanWeight (fun j ↦ V j ω) n) = 1 :=
  (ae_hasSum_sethuramanWeight_eq_one_pitmanYor hα0 hα1 hθ hVi hVl).mono
    fun _ h ↦ ⟨h.summable, h.tsum_eq⟩

private lemma pitmanYorSampleLaw_props {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (G : Measure X) [IsProbabilityMeasure G] :
    let P := pitmanYorSampleLaw α θ G
    IsProbabilityMeasure P ∧ IndepFun (Prod.fst : (ℕ → ℝ) × (ℕ → X) → ℕ → ℝ) Prod.snd P ∧
      iIndepFun (fun n (p : (ℕ → ℝ) × (ℕ → X)) ↦ p.1 n) P ∧
      (∀ n, HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.1 n) (pitmanYorBetaLaw α θ n) P) ∧
      iIndepFun (fun n (p : (ℕ → ℝ) × (ℕ → X)) ↦ p.2 n) P ∧
      (∀ n, HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.2 n) G P) := by
  intro P
  have _ (n : ℕ) : IsProbabilityMeasure (pitmanYorBetaLaw α θ n) :=
    isProbabilityMeasure_pitmanYorBetaLaw hα0 hα1 hθ n
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_pitmanYorSampleLaw hα0 hα1 hθ G
  let μV : Measure (ℕ → ℝ) := Measure.infinitePi (pitmanYorBetaLaw α θ)
  let μξ : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ G
  have hfst : MeasurePreserving Prod.fst P μV :=
    ⟨measurable_fst, by simp [P, pitmanYorSampleLaw_def, μV]⟩
  have hsnd : MeasurePreserving Prod.snd P μξ :=
    ⟨measurable_snd, by simp [P, pitmanYorSampleLaw_def, μξ]⟩
  have hVl (n : ℕ) :
      HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.1 n) (pitmanYorBetaLaw α θ n) P :=
    (measurePreserving_eval_infinitePi (pitmanYorBetaLaw α θ) n).comp_hasLaw hfst.hasLaw
  have hξl (n : ℕ) : HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.2 n) G P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) n).comp_hasLaw hsnd.hasLaw
  exact ⟨inferInstance, (indepFun_iff_hasLaw_prodMk_prod hfst.hasLaw hsnd.hasLaw).mpr
      ⟨measurable_id.aemeasurable, by simp [P, pitmanYorSampleLaw_def, μV, μξ]⟩,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hVl measurable_fst.aemeasurable).mpr hfst.hasLaw,
    hVl,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hξl measurable_snd.aemeasurable).mpr hsnd.hasLaw,
    hξl⟩

/-- **Canonical Pitman--Yor Sethuraman realization.** -/
theorem isPitmanYorProcess_canonical_sethuramanMeasure {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) (G : Measure X) [IsProbabilityMeasure G] :
    IsPitmanYorProcess (pitmanYorSampleLaw α θ G)
      (fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2) α θ G := by
  let _ := isProbabilityMeasure_pitmanYorSampleLaw hα0 hα1 hθ G
  exact ⟨inferInstance, measurable_sethuramanMeasure, inferInstance, hα0, hα1, hθ, rfl⟩

/-- **General Sethuraman realization of a Pitman--Yor process.** Given independent stick proportions
`V n ~ Beta(1 - α, θ + (n + 1)α)` and i.i.d. atom locations `ξ n ~ G`, independent of `V`, the
Sethuraman measure `sethuramanMeasure (V · ω) (ξ · ω)` is a `PY(α, θ, G)` process. -/
theorem isPitmanYorProcess_sethuramanMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) (G : Measure X)
    [IsProbabilityMeasure G] {V : ℕ → Ω → ℝ} {ξ : ℕ → Ω → X} (hVm : ∀ n, Measurable (V n))
    (hξm : ∀ n, Measurable (ξ n)) (hVξ : IndepFun (fun ω n ↦ V n ω) (fun ω n ↦ ξ n ω) P)
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (pitmanYorBetaLaw α θ n) P)
    (hξi : iIndepFun ξ P) (hξl : ∀ n, HasLaw (ξ n) G P) :
    IsPitmanYorProcess P
      (fun ω ↦ sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ ξ n ω)) α θ G := by
  have _ (n : ℕ) : IsProbabilityMeasure (pitmanYorBetaLaw α θ n) :=
    isProbabilityMeasure_pitmanYorBetaLaw hα0 hα1 hθ n
  have hmeas_pair : Measurable fun ω ↦ (fun n ↦ V n ω, fun n ↦ ξ n ω) :=
    (Measurable.of_eval hVm).prodMk (Measurable.of_eval hξm)
  have hlaw_V : HasLaw (fun ω n ↦ V n ω) (Measure.infinitePi (pitmanYorBetaLaw α θ)) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hVl (Measurable.of_eval hVm).aemeasurable).mp hVi
  have hlaw_ξ : HasLaw (fun ω n ↦ ξ n ω) (Measure.infinitePi fun _ : ℕ ↦ G) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hξl (Measurable.of_eval hξm).aemeasurable).mp hξi
  have hlaw_pair : HasLaw (fun ω ↦ (fun n ↦ V n ω, fun n ↦ ξ n ω))
      (pitmanYorSampleLaw α θ G) P := by
    rw [pitmanYorSampleLaw_def]; exact hVξ.hasLaw_prod hlaw_V hlaw_ξ
  refine ⟨inferInstance, measurable_sethuramanMeasure.comp hmeas_pair, inferInstance,
    hα0, hα1, hθ, ?_⟩
  change P.map ((fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2) ∘
    fun ω ↦ (fun n ↦ V n ω, fun n ↦ ξ n ω)) = _
  rw [← Measure.map_map measurable_sethuramanMeasure hmeas_pair, hlaw_pair.map_eq]

end StickBreakingProperties

/-- **Universal existence of Pitman--Yor processes.** On every measurable space `(X, 𝒳)`, for any
`0 ≤ α < 1`, `θ > -α`, and probability measure `G`, there exists a Pitman--Yor process
`D ~ PY(α, θ, G)` whose realizations are concentrated on countable subsets of `X` and are
almost surely probability measures. -/
theorem exists_isPitmanYorProcess.{u} {X : Type u} [MeasurableSpace X] {α θ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) (G : Measure X) [IsProbabilityMeasure G] :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (D : Ω → Measure X),
      IsPitmanYorProcess P D α θ G ∧
      (∀ ω, ∃ C : Set X, C.Countable ∧ ∀ B, MeasurableSet B → Disjoint B C → D ω B = 0) ∧
      (∀ᵐ ω ∂P, IsProbabilityMeasure (D ω)) := by
  have hPY := isPitmanYorProcess_canonical_sethuramanMeasure hα0 hα1 hθ G
  obtain ⟨hP, _, hVi, hVl, _, _⟩ := pitmanYorSampleLaw_props hα0 hα1 hθ G
  let _ := hP
  have hprob : ∀ᵐ p : (ℕ → ℝ) × (ℕ → X) ∂pitmanYorSampleLaw α θ G,
      IsProbabilityMeasure (sethuramanMeasure p.1 p.2) := by
    filter_upwards [ae_mem_Ioo_pitmanYor hVl,
      ae_tsum_sethuramanWeight_eq_one_pitmanYor hα0 hα1 hθ hVi hVl] with p hp ⟨hsum, htsum⟩
    refine ⟨?_⟩
    rw [sethuramanMeasure_apply _ _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (sethuramanWeight_nonneg fun k ↦ ⟨(hp k).1.le, (hp k).2.le⟩) hsum,
      htsum, ENNReal.ofReal_one]
  exact ⟨(ℕ → ℝ) × (ℕ → X), inferInstance, pitmanYorSampleLaw α θ G,
    fun p ↦ sethuramanMeasure p.1 p.2, hPY,
    fun p ↦ ⟨Set.range p.2, Set.countable_range p.2,
      fun _ hB hdisj ↦ sethuramanMeasure_apply_eq_zero_of_disjoint_range p.1 p.2 hB hdisj⟩,
    hprob⟩

section StickBreakingProperties
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Every Pitman--Yor process `D ~ PY(α, θ, G)` is almost surely a probability measure. -/
theorem IsPitmanYorProcess.ae_isProbabilityMeasure {P : Measure Ω} {D : Ω → Measure X}
    {α θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D α θ G) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure (D ω) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isProbabilityMeasure_base
  obtain ⟨hPcan, _, hVi, hVl, _, _⟩ :=
    pitmanYorSampleLaw_props h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta G
  let _ := hPcan
  have hcan_prob : ∀ᵐ p : (ℕ → ℝ) × (ℕ → X) ∂pitmanYorSampleLaw α θ G,
      IsProbabilityMeasure (sethuramanMeasure p.1 p.2) := by
    filter_upwards [ae_mem_Ioo_pitmanYor hVl,
      ae_tsum_sethuramanWeight_eq_one_pitmanYor h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta
        hVi hVl] with p hp ⟨hsum, htsum⟩
    refine ⟨?_⟩
    rw [sethuramanMeasure_apply _ _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (sethuramanWeight_nonneg fun k ↦ ⟨(hp k).1.le, (hp k).2.le⟩) hsum,
      htsum, ENNReal.ofReal_one]
  have hmap_ae := (ae_map_iff measurable_sethuramanMeasure.aemeasurable
    measurableSet_isProbabilityMeasure).mpr hcan_prob
  rw [← h.map_eq_canonical] at hmap_ae
  exact (ae_map_iff h.measurable.aemeasurable measurableSet_isProbabilityMeasure).mp hmap_ae

/-- Every `G`-null measurable set `B` satisfies `D ω B = 0` almost surely under
`D ~ PY(α, θ, G)`. -/
theorem IsPitmanYorProcess.ae_apply_eq_zero {P : Measure Ω} {D : Ω → Measure X}
    {α θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D α θ G) {B : Set X}
    (hB : MeasurableSet B) (hGB : G B = 0) : ∀ᵐ ω ∂P, D ω B = 0 := by
  let _ := h.isProbabilityMeasure
  let _ := h.isProbabilityMeasure_base
  obtain ⟨hPcan, _, _, _, _, hξl⟩ :=
    pitmanYorSampleLaw_props h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta G
  let _ := hPcan
  have hnot_all : ∀ᵐ p : (ℕ → ℝ) × (ℕ → X) ∂pitmanYorSampleLaw α θ G, ∀ n, p.2 n ∉ B :=
    ae_all_iff.mpr fun n ↦ by
      have hm_n : Measurable fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.2 n :=
        (measurable_pi_apply n).comp measurable_snd
      have hmap_eq := (hξl n).map_eq
      rw [ae_iff, show {p : (ℕ → ℝ) × (ℕ → X) | ¬ p.2 n ∉ B} = (fun p ↦ p.2 n) ⁻¹' B by
        ext; simp, ← Measure.map_apply hm_n hB, hmap_eq, hGB]
  have hcan0 : ∀ᵐ p : (ℕ → ℝ) × (ℕ → X) ∂pitmanYorSampleLaw α θ G,
      sethuramanMeasure p.1 p.2 B = 0 := by
    filter_upwards [hnot_all] with p hp
    rw [sethuramanMeasure_apply _ _ hB, tsum_eq_zero_iff]
    exact fun n ↦ by simp [hp n]
  have hEv : MeasurableSet {ν : Measure X | ν B = 0} :=
    (Measure.measurable_coe hB) (measurableSet_singleton 0)
  have hmap_ae := (ae_map_iff measurable_sethuramanMeasure.aemeasurable hEv).mpr hcan0
  rw [← h.map_eq_canonical] at hmap_ae
  exact (ae_map_iff h.measurable.aemeasurable hEv).mp hmap_ae

/-- **Pushforward invariance of Pitman--Yor processes.** Pushing `D ~ PY(α, θ, G)` forward along a
measurable map `q : X → Y` yields `q_* D ~ PY(α, θ, q_* G)`. -/
theorem IsPitmanYorProcess.map {Y : Type*} [MeasurableSpace Y] {P : Measure Ω}
    {D : Ω → Measure X} {α θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D α θ G)
    {q : X → Y} (hq : Measurable q) :
    IsPitmanYorProcess P (fun ω ↦ (D ω).map q) α θ (G.map q) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isProbabilityMeasure_base
  have _ : IsProbabilityMeasure (G.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  have hm : Measurable fun ω ↦ (D ω).map q := (Measure.measurable_map q hq).comp h.measurable
  refine ⟨inferInstance, hm, inferInstance, h.alpha_nonneg, h.alpha_lt_one,
    h.neg_alpha_lt_theta, ?_⟩
  have hm_map : Measurable fun ν : Measure X ↦ ν.map q := Measure.measurable_map q hq
  have hlhs : P.map (fun ω ↦ (D ω).map q) = (P.map D).map (fun ν : Measure X ↦ ν.map q) := by
    rw [Measure.map_map hm_map h.measurable]; rfl
  have hpush (v : ℕ → ℝ) (ξ : ℕ → X) :
      (sethuramanMeasure v ξ).map q = sethuramanMeasure v (q ∘ ξ) := by
    ext B hB
    rw [Measure.map_apply hq hB, sethuramanMeasure_apply _ _ (hq hB),
      sethuramanMeasure_apply _ _ hB]
    refine tsum_congr fun n ↦ ?_
    by_cases hxn : q (ξ n) ∈ B <;> simp [hxn]
  let mapQ : (ℕ → X) → (ℕ → Y) := fun ξ n ↦ q (ξ n)
  have hm_q : Measurable mapQ := Measurable.of_eval fun n ↦ hq.comp (measurable_pi_apply n)
  have hξ_pi : (Measure.infinitePi fun _ : ℕ ↦ G).map mapQ =
      Measure.infinitePi fun _ : ℕ ↦ G.map q := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hpre : mapQ ⁻¹' ((s : Set ℕ).pi t) = (s : Set ℕ).pi fun n ↦ q ⁻¹' t n := by
      ext ξ; simp [mapQ]
    rw [Measure.map_apply hm_q (.pi s.countable_toSet fun i _ ↦ ht i),
      hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ G) fun i _ ↦ hq (ht i)]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hq (ht i)).symm
  have hsample : (pitmanYorSampleLaw α θ G).map
      (fun p : (ℕ → ℝ) × (ℕ → X) ↦ (p.1, mapQ p.2)) = pitmanYorSampleLaw α θ (G.map q) := by
    have _ (n : ℕ) : IsProbabilityMeasure (pitmanYorBetaLaw α θ n) :=
      isProbabilityMeasure_pitmanYorBetaLaw h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta n
    rw [pitmanYorSampleLaw_def, pitmanYorSampleLaw_def]
    have hpm := Measure.map_prod_map (Measure.infinitePi (pitmanYorBetaLaw α θ))
      (Measure.infinitePi fun _ : ℕ ↦ G) measurable_id hm_q
    rw [Measure.map_id, hξ_pi] at hpm
    exact hpm.symm
  have hmap_eq :
      Measure.map ((fun p : (ℕ → ℝ) × (ℕ → Y) ↦ sethuramanMeasure p.1 p.2) ∘
          fun p : (ℕ → ℝ) × (ℕ → X) ↦ (p.1, mapQ p.2)) (pitmanYorSampleLaw α θ G) =
        Measure.map (fun p : (ℕ → ℝ) × (ℕ → Y) ↦ sethuramanMeasure p.1 p.2)
          (Measure.map (fun p : (ℕ → ℝ) × (ℕ → X) ↦ (p.1, mapQ p.2))
            (pitmanYorSampleLaw α θ G)) :=
    (Measure.map_map measurable_sethuramanMeasure
      (measurable_fst.prodMk (hm_q.comp measurable_snd))).symm
  rw [hlhs, h.map_eq_canonical, Measure.map_map hm_map measurable_sethuramanMeasure,
    ← hsample, ← hmap_eq]
  congr 1; funext p; exact hpush p.1 p.2

/-- **Distributional invariance of Pitman--Yor processes.** -/
theorem IsPitmanYorProcess.of_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {D : Ω → Measure X} {D' : Ω' → Measure X} {α θ : ℝ} {G : Measure X}
    (h : IsPitmanYorProcess P D α θ G) (hD' : Measurable D')
    (hLaw : IdentDistrib D D' P P') : IsPitmanYorProcess P' D' α θ G := by
  let _ := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure P' :=
    (hLaw.hasLaw (hasLaw_map h.measurable.aemeasurable)).isProbabilityMeasure
  exact ⟨inferInstance, hD', h.isProbabilityMeasure_base, h.alpha_nonneg, h.alpha_lt_one,
    h.neg_alpha_lt_theta, hLaw.map_eq.symm.trans h.map_eq_canonical⟩

/-- **Almost-sure congruence of Pitman--Yor processes.** -/
theorem IsPitmanYorProcess.congr {P : Measure Ω} {D D' : Ω → Measure X} {α θ : ℝ}
    {G : Measure X} (h : IsPitmanYorProcess P D α θ G) (hD' : Measurable D')
    (hDD' : D =ᵐ[P] D') : IsPitmanYorProcess P D' α θ G :=
  h.of_identDistrib hD' (.of_ae_eq h.measurable.aemeasurable hDD')

/-- **Equivalence with Ferguson's Dirichlet process at `α = 0`.** For `θ > 0` and probability base
measure `G`, `D ~ PY(0, θ, G)` if and only if `D ~ DP(ENNReal.ofReal θ • G)`. -/
theorem isPitmanYorProcess_zero_iff_isDirichletProcess {P : Measure Ω} {D : Ω → Measure X}
    {θ : ℝ} (hθ : 0 < θ) {G : Measure X} [IsProbabilityMeasure G] :
    IsPitmanYorProcess P D 0 θ G ↔ IsDirichletProcess P D (ENNReal.ofReal θ • G) := by
  have huniv_ne : (ENNReal.ofReal θ • G) univ ≠ 0 := by simp [hθ]
  have huniv_lt : (ENNReal.ofReal θ • G) univ < ∞ := by simp
  have hcan := isDirichletProcess_canonical_sethuramanMeasure huniv_ne huniv_lt
  constructor
  · intro h
    let _ := h.isProbabilityMeasure
    refine ⟨inferInstance, h.measurable, ⟨huniv_ne, huniv_lt⟩, ?_, ?_, ?_⟩
    · have hmap := (ae_map_iff measurable_sethuramanMeasure.aemeasurable
        measurableSet_isProbabilityMeasure).mpr hcan.ae_isProbabilityMeasure
      rw [← pitmanYorSampleLaw_zero θ hθ G, ← h.map_eq_canonical] at hmap
      exact (ae_map_iff h.measurable.aemeasurable measurableSet_isProbabilityMeasure).mp hmap
    · intro B hB hGB
      have hG0 : G B = 0 := by
        simpa [smul_apply, smul_eq_mul, (ENNReal.ofReal_pos.mpr hθ).ne'] using hGB
      exact h.ae_apply_eq_zero hB hG0
    · intro k _ A hA hd hu hpos
      let proj : Measure X → EuclideanSpace ℝ (Fin k) :=
        fun ν ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ ν.real (A i)
      have hm : Measurable proj :=
        (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
          (Measurable.of_eval fun i ↦
            ENNReal.measurable_toReal.comp (Measure.measurable_coe (hA i)))
      have hlaw_can := hcan.hasLaw_partition_fin hA hd hu hpos
      refine ⟨(hm.comp h.measurable).aemeasurable, ?_⟩
      change P.map (proj ∘ D) = _
      rw [← Measure.map_map hm h.measurable, h.map_eq_canonical, pitmanYorSampleLaw_zero θ hθ G,
        Measure.map_map hm measurable_sethuramanMeasure]
      exact hlaw_can.map_eq
  · intro h
    refine ⟨h.isProbabilityMeasure, h.measurable, inferInstance, le_rfl, zero_lt_one,
      by linarith, ?_⟩
    rw [pitmanYorSampleLaw_zero θ hθ G]
    exact PaperLib.ProbabilityTheory.IsDirichletProcess.map_eq h hcan

/-- Any `PY(0, θ, G)` process (`θ > 0`) is a Dirichlet process `DP(ENNReal.ofReal θ • G)`. -/
theorem IsPitmanYorProcess.isDirichletProcess_of_zero {P : Measure Ω} {D : Ω → Measure X}
    {θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D 0 θ G) :
    IsDirichletProcess P D (ENNReal.ofReal θ • G) := by
  let _ := h.isProbabilityMeasure_base
  have hθ : 0 < θ := by linarith [h.neg_alpha_lt_theta]
  exact (isPitmanYorProcess_zero_iff_isDirichletProcess hθ).mp h

/-- Any Dirichlet process `DP(α)` on `(X, 𝒳)` is a `PY(0, α.real Set.univ, (α Set.univ)⁻¹ • α)`
process. -/
theorem IsDirichletProcess.isPitmanYorProcess_of_zero {P : Measure Ω} {D : Ω → Measure X}
    {α : Measure X} (h : IsDirichletProcess P D α) :
    IsPitmanYorProcess P D 0 (α.real univ) ((α univ)⁻¹ • α) := by
  let _ := h.isFiniteMeasure_base
  have huniv_eq : ((α univ)⁻¹ • α) univ = 1 := by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.base_univ_ne_zero h.base_univ_lt_top.ne]
  have _ : IsProbabilityMeasure ((α univ)⁻¹ • α) := ⟨huniv_eq⟩
  have hsmul : ENNReal.ofReal (α.real univ) • ((α univ)⁻¹ • α) = α := by
    rw [ofReal_measureReal, smul_smul,
      ENNReal.mul_inv_cancel h.base_univ_ne_zero h.base_univ_lt_top.ne, one_smul]
  have hiff := isPitmanYorProcess_zero_iff_isDirichletProcess h.real_univ_pos
    (P := P) (D := D) (G := (α univ)⁻¹ • α)
  rw [hsmul] at hiff
  exact hiff.mpr h

end StickBreakingProperties

/-! ### Campbell first-moment formulas and almost-sure `L^α` integrability -/

section IntegrabilityAndCampbell
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private lemma tsum_lintegral_sethuramanWeight_pitmanYor {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) (G : Measure X) [IsProbabilityMeasure G] :
    (∑' n : ℕ, ∫⁻ p : (ℕ → ℝ) × (ℕ → X), ENNReal.ofReal (sethuramanWeight p.1 n)
        ∂pitmanYorSampleLaw α θ G) = 1 := by
  obtain ⟨hP, _, hVi, hVl, _, _⟩ := pitmanYorSampleLaw_props hα0 hα1 hθ G
  let _ := hP
  have hmeas (n : ℕ) : Measurable fun p : (ℕ → ℝ) × (ℕ → X) ↦
      ENNReal.ofReal (sethuramanWeight p.1 n) :=
    ENNReal.measurable_ofReal.comp ((measurable_sethuramanWeight n).comp measurable_fst)
  rw [← lintegral_tsum fun n ↦ (hmeas n).aemeasurable]
  have hae : (fun p : (ℕ → ℝ) × (ℕ → X) ↦ ∑' n, ENNReal.ofReal (sethuramanWeight p.1 n)) =ᵐ[
      pitmanYorSampleLaw α θ G] 1 := by
    filter_upwards [ae_mem_Ioo_pitmanYor hVl,
      ae_tsum_sethuramanWeight_eq_one_pitmanYor hα0 hα1 hθ hVi hVl] with p hp ⟨hsum, htsum⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (sethuramanWeight_nonneg fun k ↦ ⟨(hp k).1.le, (hp k).2.le⟩) hsum, htsum, ENNReal.ofReal_one]
    rfl
  rw [lintegral_congr_ae hae]; simp

/-- **Nonnegative Campbell first-moment formula for a Pitman--Yor process.** -/
theorem IsPitmanYorProcess.lintegral_lintegral_eq {P : Measure Ω} {D : Ω → Measure X}
    {α θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D α θ G) {f : X → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, ∫⁻ x, f x ∂D ω ∂P = ∫⁻ x, f x ∂G := by
  let _ := h.isProbabilityMeasure
  let _ := h.isProbabilityMeasure_base
  have hlint_meas : Measurable fun ν : Measure X ↦ ∫⁻ x, f x ∂ν := Measure.measurable_lintegral hf
  rw [← lintegral_map hlint_meas h.measurable, h.map_eq_canonical,
    lintegral_map hlint_meas measurable_sethuramanMeasure]
  simp_rw [lintegral_sethuramanMeasure _ _ hf]
  obtain ⟨hPcan, hVξ, _, _, _, hξl⟩ :=
    pitmanYorSampleLaw_props h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta G
  let _ := hPcan
  have hmeas_w (n : ℕ) : Measurable fun p : (ℕ → ℝ) × (ℕ → X) ↦
      ENNReal.ofReal (sethuramanWeight p.1 n) :=
    ENNReal.measurable_ofReal.comp ((measurable_sethuramanWeight n).comp measurable_fst)
  have hmeas_f (n : ℕ) : Measurable fun p : (ℕ → ℝ) × (ℕ → X) ↦ f (p.2 n) :=
    hf.comp ((measurable_pi_apply n).comp measurable_snd)
  have hmeas_wf (n : ℕ) : Measurable fun p : (ℕ → ℝ) × (ℕ → X) ↦
      ENNReal.ofReal (sethuramanWeight p.1 n) * f (p.2 n) :=
    (hmeas_w n).mul (hmeas_f n)
  have hind (n : ℕ) : IndepFun (fun p : (ℕ → ℝ) × (ℕ → X) ↦ ENNReal.ofReal (sethuramanWeight p.1 n))
      (fun p : (ℕ → ℝ) × (ℕ → X) ↦ f (p.2 n)) (pitmanYorSampleLaw α θ G) :=
    hVξ.comp (ENNReal.measurable_ofReal.comp (measurable_sethuramanWeight n))
      (hf.comp (measurable_pi_apply n))
  rw [lintegral_tsum fun n ↦ (hmeas_wf n).aemeasurable]
  have hterm (n : ℕ) :
      ∫⁻ p : (ℕ → ℝ) × (ℕ → X), ENNReal.ofReal (sethuramanWeight p.1 n) * f (p.2 n)
          ∂pitmanYorSampleLaw α θ G =
        (∫⁻ p, ENNReal.ofReal (sethuramanWeight p.1 n) ∂pitmanYorSampleLaw α θ G) *
          ∫⁻ x, f x ∂G :=
    (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hmeas_w n) (hmeas_f n) (hind n)).trans
      (by rw [((hξl n).lintegral_comp hf.aemeasurable).symm])
  simp_rw [hterm, ENNReal.tsum_mul_right,
    tsum_lintegral_sethuramanWeight_pitmanYor h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta G,
    one_mul]

/-- **Intensity measure of a Pitman--Yor process.** The Giry mixture `P.bind D` equals `G`. -/
theorem IsPitmanYorProcess.bind_eq {P : Measure Ω} {D : Ω → Measure X}
    {α θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D α θ G) : P.bind D = G := by
  ext B hB
  rw [Measure.bind_apply hB h.measurable.aemeasurable]
  have heq : (fun ω ↦ D ω B) = fun ω ↦ ∫⁻ x, B.indicator 1 x ∂D ω := by
    funext ω; exact (lintegral_indicator_one hB).symm
  rw [heq, h.lintegral_lintegral_eq (measurable_one.indicator hB)]
  exact lintegral_indicator_one hB

private lemma integrable_bind_of_integrable_base_py {P : Measure Ω} {D : Ω → Measure X}
    {α θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D α θ G)
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : Integrable f G) :
    Integrable f (P.bind D) :=
  h.bind_eq ▸ hf

/-- Every `G`-integrable Banach-valued function `f` is `D ω`-integrable for `P`-almost every `ω`. -/
theorem IsPitmanYorProcess.ae_integrable {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {D : Ω → Measure X} {α θ : ℝ} {G : Measure X}
    (h : IsPitmanYorProcess P D α θ G) {f : X → E} (hf : Integrable f G) :
    ∀ᵐ ω ∂P, Integrable f (D ω) := by
  have hbind := integrable_bind_of_integrable_base_py h hf
  exact ((Measure.integrable_bind_iff h.measurable hbind.1).mp hbind).1

/-- For every `G`-integrable Banach-valued function `f`, the random integral `ω ↦ ∫ x, f x ∂D ω` is
`P`-integrable. -/
theorem IsPitmanYorProcess.integrable_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {D : Ω → Measure X} {α θ : ℝ} {G : Measure X}
    (h : IsPitmanYorProcess P D α θ G) {f : X → E} (hf : Integrable f G) :
    Integrable (fun ω ↦ ∫ x, f x ∂D ω) P :=
  Measure.integrable_integral_bind h.measurable (integrable_bind_of_integrable_base_py h hf)

/-- **Bochner Campbell first-moment formula for a Pitman--Yor process.** -/
theorem IsPitmanYorProcess.integral_integral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {D : Ω → Measure X} {α θ : ℝ} {G : Measure X}
    (h : IsPitmanYorProcess P D α θ G) {f : X → E} (hf : Integrable f G) :
    ∫ ω, (∫ x, f x ∂D ω) ∂P = ∫ x, f x ∂G := by
  rw [← Measure.integral_bind h.measurable.aemeasurable
      (integrable_bind_of_integrable_base_py h hf), h.bind_eq]

private lemma harmonic_shifted_ge_log {J : ℕ} (hJ : 1 ≤ J) (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - Real.log (J : ℝ) ≤ ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + (J : ℝ)) := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hstep (j : ℕ) :
      Real.log ((j : ℝ) + (J : ℝ) + 1) - Real.log ((j : ℝ) + (J : ℝ)) ≤
        1 / ((j : ℝ) + (J : ℝ)) := by
    have hjJ : 0 < (j : ℝ) + (J : ℝ) := by positivity
    rw [← Real.log_div (by positivity) hjJ.ne',
      show ((j : ℝ) + (J : ℝ) + 1) / ((j : ℝ) + (J : ℝ)) = 1 + 1 / ((j : ℝ) + (J : ℝ)) by
        field_simp [hjJ.ne'],
      add_comm (1 : ℝ)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ((j : ℝ) + (J : ℝ)) + 1)]
  have htel :
      ∑ j ∈ Finset.range n, (Real.log ((j : ℝ) + (J : ℝ) + 1) - Real.log ((j : ℝ) + (J : ℝ))) =
        Real.log ((n : ℝ) + (J : ℝ)) - Real.log (J : ℝ) := by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp [add_comm]
      · rw [Finset.sum_range_succ, ih (by omega)]
        simp only [Nat.cast_add, Nat.cast_one]; ring_nf
  calc Real.log (n : ℝ) - Real.log (J : ℝ)
      ≤ Real.log ((n : ℝ) + (J : ℝ)) - Real.log (J : ℝ) := by
        gcongr; linarith
    _ = ∑ j ∈ Finset.range n,
          (Real.log ((j : ℝ) + (J : ℝ) + 1) - Real.log ((j : ℝ) + (J : ℝ))) := htel.symm
    _ ≤ ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + (J : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hstep j

private lemma lintegral_sethuramanWeight_le_rpow {P : Measure Ω} [IsProbabilityMeasure P]
    {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hθ : -α < θ) {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (pitmanYorBetaLaw α θ n) P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∫⁻ ω, ENNReal.ofReal (sethuramanWeight (fun k ↦ V k ω) n) ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-1 / α)) := by
  have hmem := ae_mem_Ioo_pitmanYor hVl
  let J : ℕ := Nat.ceil ((|θ| + 1) / α) + 1
  have hJ1 : 1 ≤ J := Nat.le_add_left 1 _
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  have hJ_bound : |θ| + 1 ≤ α * (J : ℝ) := by
    have hceil : (|θ| + 1) / α ≤ Nat.ceil ((|θ| + 1) / α) := Nat.le_ceil _
    rw [div_le_iff₀ hα] at hceil
    have : (Nat.ceil ((|θ| + 1) / α) : ℝ) ≤ (J : ℝ) := by
      dsimp only [J]; push_cast; linarith
    nlinarith
  let C : ℝ := ((1 - α) / α) * (J : ℝ) ^ ((1 - α) / α)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_nn : ∀ᵐ ω ∂P, 0 ≤ sethuramanWeight (fun k ↦ V k ω) n :=
    hmem.mono fun _ hω ↦ sethuramanWeight_nonneg (fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) n
  have hw_le1 : ∀ᵐ ω ∂P, sethuramanWeight (fun k ↦ V k ω) n ≤ 1 :=
    hmem.mono fun _ hω ↦ sethuramanWeight_le_one (fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) n
  have hw_meas : AEStronglyMeasurable (fun ω ↦ sethuramanWeight (fun k ↦ V k ω) n) P := by
    refine ((hVl n).aemeasurable.mul ?_).aestronglyMeasurable
    exact (Finset.aemeasurable_fun_prod (Finset.range n) fun j _ ↦
      aemeasurable_const.sub (hVl j).aemeasurable)
  have hw_intb : Integrable (fun ω ↦ sethuramanWeight (fun k ↦ V k ω) n) P :=
    Integrable.of_bound hw_meas 1 (by
      filter_upwards [hw_nn, hw_le1] with ω h0 h1
      rw [Real.norm_of_nonneg h0]; exact h1)
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (sethuramanWeight (fun k ↦ V k ω) n) ∂P =
      ENNReal.ofReal (∫ ω, sethuramanWeight (fun k ↦ V k ω) n ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hw_intb hw_nn).symm
  rw [hlint_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  let g : ℕ → Ω → ℝ := fun j ω ↦ if j = n then V j ω else 1 - V j ω
  have hg_ind : iIndepFun g P :=
    hVi.comp (fun j x ↦ if j = n then x else 1 - x) fun j ↦ by
      by_cases hj : j = n
      · simp only [hj, ite_true]; fun_prop
      · simp only [hj, ite_false]; fun_prop
  have hg_meas (j : ℕ) : AEStronglyMeasurable (g j) P := by
    by_cases hj : j = n
    · subst hj; simpa [g] using (hVl j).aemeasurable.aestronglyMeasurable
    · simp only [g, hj, ite_false]
      exact (aemeasurable_const.sub (hVl j).aemeasurable).aestronglyMeasurable
  have hprod_eq : (fun ω ↦ sethuramanWeight (fun k ↦ V k ω) n) =
      fun ω ↦ ∏ j : Finset.range (n + 1), g j ω := by
    funext ω
    rw [Finset.prod_coe_sort (Finset.range (n + 1)) fun j ↦ g j ω,
      Finset.prod_range_succ, sethuramanWeight_def, mul_comm]
    simp only [g, ite_true]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hj).ne]
  have hint_prod : ∫ ω, sethuramanWeight (fun k ↦ V k ω) n ∂P =
      (∫ ω, V n ω ∂P) * ∏ j ∈ Finset.range n, ∫ ω, (1 - V j ω) ∂P := by
    rw [hprod_eq, (hg_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral
      fun j ↦ hg_meas j, Finset.prod_coe_sort (Finset.range (n + 1)) fun j ↦ ∫ ω, g j ω ∂P,
      Finset.prod_range_succ, mul_comm]
    simp only [g, ite_true]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      simp only [(Finset.mem_range.mp hj).ne, ite_false]
  have hVn_int : ∫ ω, V n ω ∂P = (1 - α) / (θ + (n : ℝ) * α + 1) := by
    have ha : 0 < 1 - α := sub_pos.mpr hα1
    have hb : 0 < θ + ((n : ℝ) + 1) * α := by nlinarith
    have hcomp := (hVl n).integral_comp (f := id)
      (aestronglyMeasurable_id (μ := pitmanYorBetaLaw α θ n))
    rw [pitmanYorBetaLaw_def] at hcomp
    simpa [Function.comp_def, integral_id_betaMeasure ha hb,
      show 1 - α + (θ + ((n : ℝ) + 1) * α) = θ + (n : ℝ) * α + 1 by ring] using hcomp
  have hVn_le : ∫ ω, V n ω ∂P ≤ ((1 - α) / α) * (n : ℝ)⁻¹ := by
    have hden1 : 0 < θ + (n : ℝ) * α + 1 := by nlinarith
    rw [hVn_int, div_mul_eq_mul_div, div_le_div_iff₀ hden1 hα]
    have h1 : α ≤ (n : ℝ)⁻¹ * (θ + (n : ℝ) * α + 1) := by
      rw [inv_mul_eq_div, le_div_iff₀ hn_pos]
      nlinarith
    calc (1 - α) * α ≤ (1 - α) * ((n : ℝ)⁻¹ * (θ + (n : ℝ) * α + 1)) :=
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hα1.le)
      _ = (1 - α) * (n : ℝ)⁻¹ * (θ + (n : ℝ) * α + 1) := by ring
  have hUj_int (j : ℕ) : ∫ ω, (1 - V j ω) ∂P = 1 - (1 - α) / (θ + (j : ℝ) * α + 1) := by
    have hcomp := (hVl j).integral_comp (f := fun v : ℝ ↦ 1 - v)
      ((measurable_const (a := (1 : ℝ))).sub measurable_id).aestronglyMeasurable
    simpa [Function.comp_def] using hcomp.trans (integral_one_sub_pitmanYorBetaLaw hα.le hα1 hθ j)
  let u (j : ℕ) : ℝ := (1 - α) / (θ + (j : ℝ) * α + 1)
  have hu_le1 (j : ℕ) : u j ≤ 1 := by
    have hden : 0 < θ + (j : ℝ) * α + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact (div_le_one hden).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  have hu_lb (j : ℕ) : ((1 - α) / α) * (1 / ((j : ℝ) + (J : ℝ))) ≤ u j := by
    have hden1 : 0 < θ + (j : ℝ) * α + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hjJ : 0 < (j : ℝ) + (J : ℝ) := by positivity
    dsimp only [u]
    rw [div_mul_eq_mul_div, mul_one_div, div_div, div_le_div_iff₀ (mul_pos hjJ hα) hden1]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hα1.le)
    nlinarith [le_abs_self θ, hJ_bound]
  have hsum_lb : ((1 - α) / α) * (Real.log (n : ℝ) - Real.log (J : ℝ)) ≤
      ∑ j ∈ Finset.range n, u j := by
    calc ((1 - α) / α) * (Real.log (n : ℝ) - Real.log (J : ℝ))
        ≤ ((1 - α) / α) * ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + (J : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_shifted_ge_log hJ1 n hn) (by positivity)
      _ = ∑ j ∈ Finset.range n, ((1 - α) / α) * (1 / ((j : ℝ) + (J : ℝ))) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range n, u j := Finset.sum_le_sum fun j _ ↦ hu_lb j
  have hprod_le : ∏ j ∈ Finset.range n, ∫ ω, (1 - V j ω) ∂P ≤
      (J : ℝ) ^ ((1 - α) / α) * (n : ℝ) ^ (-((1 - α) / α)) := by
    simp_rw [hUj_int]
    calc ∏ j ∈ Finset.range n, (1 - u j)
        ≤ ∏ j ∈ Finset.range n, Real.exp (-u j) := by
          gcongr with j hj
          · exact fun j _ ↦ sub_nonneg.mpr (hu_le1 j)
          · simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u j)
      _ = Real.exp (-(∑ j ∈ Finset.range n, u j)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(((1 - α) / α) * (Real.log (n : ℝ) - Real.log (J : ℝ)))) :=
          Real.exp_le_exp.mpr (neg_le_neg hsum_lb)
      _ = Real.exp (((1 - α) / α) * Real.log (J : ℝ) + (-((1 - α) / α)) * Real.log (n : ℝ)) := by
          congr 1; ring
      _ = (J : ℝ) ^ ((1 - α) / α) * (n : ℝ) ^ (-((1 - α) / α)) := by
          rw [Real.exp_add, mul_comm _ (Real.log _), mul_comm _ (Real.log _),
            ← Real.rpow_def_of_pos hJ_pos, ← Real.rpow_def_of_pos hn_pos]
  calc ∫ ω, sethuramanWeight (fun k ↦ V k ω) n ∂P
      = (∫ ω, V n ω ∂P) * ∏ j ∈ Finset.range n, ∫ ω, (1 - V j ω) ∂P := hint_prod
    _ ≤ (((1 - α) / α) * (n : ℝ)⁻¹) *
          ((J : ℝ) ^ ((1 - α) / α) * (n : ℝ) ^ (-((1 - α) / α))) :=
        mul_le_mul hVn_le hprod_le
          (Finset.prod_nonneg fun j _ ↦ by rw [hUj_int]; exact sub_nonneg.mpr (hu_le1 j))
          (by positivity)
    _ = C * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-((1 - α) / α))) := by dsimp only [C]; ring
    _ = C * (n : ℝ) ^ (-1 / α) := by
        congr 1
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
        congr 1; field_simp [hα.ne']; ring

private lemma tsum_nat_rpow_neg_tail_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N) :
    (∑' n : ℕ, if N ≤ n then (n : ℝ) ^ (-p) else 0) ≤
      (1 + 1 / (p - 1)) * (N : ℝ) ^ (1 - p) := by
  let q : ℝ := p - 1
  have hq : 0 < q := sub_pos.mpr hp
  have hstep (k : ℕ) (hk : 2 ≤ k) :
      (k : ℝ) ^ (-p) ≤ (1 / q) * (((k - 1 : ℕ) : ℝ) ^ (-q) - (k : ℝ) ^ (-q)) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      exact_mod_cast this
    have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-q))
      (fun x : ℝ ↦ -q * x ^ (-q - 1)) (by linarith : ((k - 1 : ℕ) : ℝ) < (k : ℝ))
      (fun x hx ↦
        (Real.continuousAt_rpow_const x (-q) (Or.inl (by linarith [hx.1]))).continuousWithinAt)
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hc_pos : 0 < c := lt_trans hk1_pos hc.1
    have h1 : (k : ℝ) ^ (-p) ≤ c ^ (-q - 1) := by
      rw [show -q - 1 = -p by dsimp only [q]; ring]
      exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have h2 : (((k - 1 : ℕ) : ℝ) ^ (-q) - (k : ℝ) ^ (-q)) = q * c ^ (-q - 1) := by
      have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
      rw [hsub1, div_one] at hslope
      linarith
    rw [h2, one_div_mul_eq_div, mul_div_cancel_left₀ _ hq.ne']
    exact h1
  have htel_aux (K : ℕ) (hNK : N ≤ K) :
      ∑ k ∈ Finset.Ico (N + 1) (K + 1),
          (((k - 1 : ℕ) : ℝ) ^ (-q) - (k : ℝ) ^ (-q)) =
        (N : ℝ) ^ (-q) - (K : ℝ) ^ (-q) := by
    induction K, hNK using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih]
      simp only [Nat.add_sub_cancel]; ring
  have hpart (M : ℕ) :
      (∑ n ∈ Finset.range M, if N ≤ n then (n : ℝ) ^ (-p) else 0) ≤
        (1 + 1 / q) * (N : ℝ) ^ (1 - p) := by
    rcases le_or_gt M N with hMN | hNM
    · rw [Finset.sum_eq_zero fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hn; omega)]
      positivity
    · have hsplit :
          (∑ n ∈ Finset.range M, if N ≤ n then (n : ℝ) ^ (-p) else 0) =
            (N : ℝ) ^ (-p) + ∑ k ∈ Finset.Ico (N + 1) M, (k : ℝ) ^ (-p) := by
        rw [← Finset.sum_filter,
          show (Finset.range M).filter (fun n ↦ N ≤ n) = Finset.Ico N M by
            ext n; simp; omega,
          Finset.sum_eq_sum_Ico_succ_bot hNM]
      obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hNK : N ≤ K := by omega
      have htail_le :
          ∑ k ∈ Finset.Ico (N + 1) (K + 1), (k : ℝ) ^ (-p) ≤ (1 / q) * (N : ℝ) ^ (-q) := by
        calc ∑ k ∈ Finset.Ico (N + 1) (K + 1), (k : ℝ) ^ (-p)
            ≤ ∑ k ∈ Finset.Ico (N + 1) (K + 1),
                (1 / q) * (((k - 1 : ℕ) : ℝ) ^ (-q) - (k : ℝ) ^ (-q)) :=
              Finset.sum_le_sum fun k hk ↦ hstep k (by have := (Finset.mem_Ico.mp hk).1; omega)
          _ = (1 / q) * ((N : ℝ) ^ (-q) - (K : ℝ) ^ (-q)) := by
              rw [← Finset.mul_sum, htel_aux K hNK]
          _ ≤ (1 / q) * (N : ℝ) ^ (-q) := by
              gcongr; exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hN_le : (N : ℝ) ^ (-p) ≤ (N : ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by dsimp only [q]; linarith)
      rw [hsplit, show 1 - p = -q by dsimp only [q]; ring]
      nlinarith [show 0 < 1 / q from one_div_pos.mpr hq]
  exact Real.tsum_le_of_sum_range_le (fun n ↦ by split_ifs <;> positivity) hpart

private lemma mul_tsum_rpow_neg_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {y : ℝ} (hy : 0 ≤ y) :
    y * (∑' n : ℕ, if (1 ≤ n ∧ y ^ α ≤ (n : ℝ) + 1) then (n : ℝ) ^ (-1 / α) else 0) ≤
      2 ^ (1 / α) * (2 ^ (1 / α) + 1 + 1 / (1 / α - 1)) * (1 + y ^ α) := by
  let p : ℝ := 1 / α
  have hp : 1 < p := one_lt_one_div hα hα1
  have hsum_all : Summable fun n : ℕ ↦ (n : ℝ) ^ (-p) :=
    (Real.summable_nat_rpow).mpr (by linarith)
  by_cases hy2 : y ^ α ≤ 2
  · have hy_le : y ≤ (2 : ℝ) ^ (1 / α) := by
      calc y = (y ^ α) ^ (1 / α) := by
            rw [← Real.rpow_mul hy, mul_one_div_cancel hα.ne', Real.rpow_one]
        _ ≤ (2 : ℝ) ^ (1 / α) := Real.rpow_le_rpow (Real.rpow_nonneg hy α) hy2 (by positivity)
    have htsum_le :
        (∑' n : ℕ, if (1 ≤ n ∧ y ^ α ≤ (n : ℝ) + 1) then (n : ℝ) ^ (-1 / α) else 0) ≤
          (1 + 1 / (1 / α - 1)) := by
      have h1 := tsum_nat_rpow_neg_tail_le hp (N := 1) le_rfl
      simp only [Nat.cast_one, Real.one_rpow, mul_one, p] at h1
      simp_rw [← neg_div] at h1
      have hs1 : Summable fun n : ℕ ↦
          if (1 ≤ n ∧ y ^ α ≤ (n : ℝ) + 1) then (n : ℝ) ^ (-1 / α) else 0 := by
        refine hsum_all.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
        simp only [p, neg_div]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hs2 : Summable fun n : ℕ ↦ if 1 ≤ n then (n : ℝ) ^ (-1 / α) else 0 := by
        refine hsum_all.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
        simp only [p, neg_div]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      refine (hs1.tsum_le_tsum (fun n ↦ ?_) hs2).trans h1
      by_cases hn1 : 1 ≤ n
      · simp only [hn1, true_and, ite_true]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · simp [hn1]
    have hC1 : 0 ≤ 1 + 1 / (1 / α - 1) := by have : 0 < 1 / α - 1 := sub_pos.mpr hp; positivity
    have hC2 : 0 ≤ (2 : ℝ) ^ (1 / α) := by positivity
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / α) := Real.one_le_rpow (by norm_num) (by positivity)
    calc y * (∑' n : ℕ, if (1 ≤ n ∧ y ^ α ≤ (n : ℝ) + 1) then (n : ℝ) ^ (-1 / α) else 0)
        ≤ (2 : ℝ) ^ (1 / α) * (1 + 1 / (1 / α - 1)) :=
          mul_le_mul hy_le htsum_le (tsum_nonneg fun n ↦ by split_ifs <;> positivity) hC2
      _ = (2 : ℝ) ^ (1 / α) * (1 + 1 / (1 / α - 1)) := rfl
      _ ≤ (2 : ℝ) ^ (1 / α) * ((2 ^ (1 / α) + 1 + 1 / (1 / α - 1)) * (1 + y ^ α)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          have hyα : 0 ≤ y ^ α := Real.rpow_nonneg hy α
          nlinarith
      _ = 2 ^ (1 / α) * (2 ^ (1 / α) + 1 + 1 / (1 / α - 1)) * (1 + y ^ α) := by ring
  · push Not at hy2
    let N : ℕ := Nat.ceil (y ^ α - 1)
    have h1lt : (1 : ℝ) < y ^ α - 1 := by linarith
    have hN2 : 2 ≤ N := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast h1lt))
    have hN1 : 1 ≤ N := by omega
    have hN_ge : y ^ α - 1 ≤ (N : ℝ) := Nat.le_ceil _
    have hN_le : (N : ℝ) ≤ y ^ α := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hiff (n : ℕ) : (1 ≤ n ∧ y ^ α ≤ (n : ℝ) + 1) ↔ N ≤ n :=
      ⟨fun ⟨_, h⟩ ↦ Nat.ceil_le.mpr (by linarith),
       fun h ↦ ⟨le_trans hN1 h, by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h; linarith⟩⟩
    have htsum_eq :
        (∑' n : ℕ, if (1 ≤ n ∧ y ^ α ≤ (n : ℝ) + 1) then (n : ℝ) ^ (-1 / α) else 0) =
          ∑' n : ℕ, if N ≤ n then (n : ℝ) ^ (-1 / α) else 0 :=
      tsum_congr fun n ↦ by simp only [hiff n]
    rw [htsum_eq]
    have htail := tsum_nat_rpow_neg_tail_le hp hN1
    simp only [p] at htail
    simp_rw [← neg_div] at htail
    have hy_eq : y = (y ^ α) ^ (1 / α) := by
      rw [← Real.rpow_mul hy, mul_one_div_cancel hα.ne', Real.rpow_one]
    have hy_le_N : y ≤ (2 : ℝ) ^ (1 / α) * (N : ℝ) ^ (1 / α) := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have h2N : y ^ α ≤ 2 * (N : ℝ) := by linarith
      rw [hy_eq, ← Real.mul_rpow zero_le_two hN_pos.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hy α) h2N (by positivity)
    have hprod_le : y * (N : ℝ) ^ (1 - 1 / α) ≤ (2 : ℝ) ^ (1 / α) * (N : ℝ) := by
      calc y * (N : ℝ) ^ (1 - 1 / α)
          ≤ ((2 : ℝ) ^ (1 / α) * (N : ℝ) ^ (1 / α)) * (N : ℝ) ^ (1 - 1 / α) :=
            mul_le_mul_of_nonneg_right hy_le_N (Real.rpow_nonneg hN_pos.le _)
        _ = (2 : ℝ) ^ (1 / α) * ((N : ℝ) ^ (1 / α) * (N : ℝ) ^ (1 - 1 / α)) := by ring
        _ = (2 : ℝ) ^ (1 / α) * (N : ℝ) ^ (1 / α + (1 - 1 / α)) := by rw [← Real.rpow_add hN_pos]
        _ = (2 : ℝ) ^ (1 / α) * (N : ℝ) := by simp
    have hC1 : 0 < 1 + 1 / (1 / α - 1) := by have : 0 < 1 / α - 1 := sub_pos.mpr hp; positivity
    calc y * (∑' n : ℕ, if N ≤ n then (n : ℝ) ^ (-1 / α) else 0)
        ≤ y * ((1 + 1 / (1 / α - 1)) * (N : ℝ) ^ (1 - 1 / α)) :=
          mul_le_mul_of_nonneg_left htail hy
      _ = (1 + 1 / (1 / α - 1)) * (y * (N : ℝ) ^ (1 - 1 / α)) := by ring
      _ ≤ (1 + 1 / (1 / α - 1)) * ((2 : ℝ) ^ (1 / α) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le hC1.le
      _ = (2 : ℝ) ^ (1 / α) * ((1 + 1 / (1 / α - 1)) * (N : ℝ)) := by ring
      _ ≤ 2 ^ (1 / α) * (2 ^ (1 / α) + 1 + 1 / (1 / α - 1)) * (1 + y ^ α) := by
          rw [mul_assoc (2 ^ (1 / α))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / α) := by positivity
          have hyα : 0 ≤ y ^ α := Real.rpow_nonneg hy α
          nlinarith

/-- **Almost-sure `L^α` absolute summability for Pitman--Yor stick-breaking (`α ∈ (0, 1)`).** -/
theorem ae_summable_sethuramanWeight_mul_abs_pitmanYor {P : Measure Ω} [IsProbabilityMeasure P]
    {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hθ : -α < θ) {G : Measure X}
    [IsProbabilityMeasure G] {f : X → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun x ↦ |f x| ^ α) G) {V : ℕ → Ω → ℝ} {ξ : ℕ → Ω → X}
    (hVξ : IndepFun (fun ω n ↦ V n ω) (fun ω n ↦ ξ n ω) P)
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (pitmanYorBetaLaw α θ n) P)
    (hξl : ∀ n, HasLaw (ξ n) G P) :
    ∀ᵐ ω ∂P, Summable fun n ↦ sethuramanWeight (fun k ↦ V k ω) n * |f (ξ n ω)| := by
  have hmem := ae_mem_Ioo_pitmanYor hVl
  have hf_abs_meas : Measurable fun x : X ↦ |f x| := continuous_abs.measurable.comp hf_meas
  let S (n : ℕ) : Set X := {x : X | (n + 1 : ℝ) ≤ |f x| ^ α}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const (hf_abs_meas.pow_const α)
  have htsum_tail : (∑' n : ℕ, G (S n)) < ∞ := by
    have hbound (K : ℕ) : ∑ n ∈ Finset.range K, G (S n) ≤ ∫⁻ x, ENNReal.ofReal (|f x| ^ α) ∂G := by
      have hpt (x : X) :
          (∑ n ∈ Finset.range K, (S n).indicator (fun _ ↦ (1 : ℝ)) x) ≤ |f x| ^ α := by
        have hmem_iff (n : ℕ) : x ∈ S n ↔ (n : ℝ) + 1 ≤ |f x| ^ α := Iff.rfl
        let F := (Finset.range K).filter fun n : ℕ ↦ (n : ℝ) + 1 ≤ |f x| ^ α
        have hsub : F ⊆ Finset.range ⌊|f x| ^ α⌋₊ := fun n hn ↦ by
          simp only [F, Finset.mem_filter, Finset.mem_range] at hn ⊢
          exact Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hn.2))
        have hsum : (∑ n ∈ Finset.range K, (S n).indicator (fun _ ↦ (1 : ℝ)) x) = F.card := by
          rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hx : x ∈ S n
          · rw [indicator_of_mem hx, ite_eq_left_iff.mpr (fun h ↦ absurd ((hmem_iff n).mp hx) h)]
          · rw [indicator_of_notMem hx,
              ite_eq_right_iff.mpr (fun h ↦ absurd ((hmem_iff n).mpr h) hx)]
        exact hsum ▸ (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans
          (Nat.floor_le (Real.rpow_nonneg (abs_nonneg _) _))
      have hint_ind (n : ℕ) := (integrable_const (1 : ℝ)).indicator (hSm n) (μ := G)
      have hG_eq (n : ℕ) : G.real (S n) = ∫ x, (S n).indicator (fun _ ↦ (1 : ℝ)) x ∂G := by
        rw [integral_indicator_const (1 : ℝ) (hSm n), smul_eq_mul, mul_one]
      have hreal : ∑ n ∈ Finset.range K, G.real (S n) ≤ ∫ x, |f x| ^ α ∂G := by
        simp_rw [hG_eq]
        rw [← integral_finsetSum _ fun n _ ↦ hint_ind n]
        exact integral_mono (integrable_finsetSum _ fun n _ ↦ hint_ind n) hf hpt
      have hof (n : ℕ) : G (S n) = ENNReal.ofReal (G.real (S n)) :=
        (ofReal_measureReal (measure_ne_top G (S n))).symm
      calc ∑ n ∈ Finset.range K, G (S n)
          = ENNReal.ofReal (∑ n ∈ Finset.range K, G.real (S n)) := by
              simp_rw [hof]
              rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
        _ ≤ ENNReal.ofReal (∫ x, |f x| ^ α ∂G) := ENNReal.ofReal_le_ofReal hreal
        _ = ∫⁻ x, ENNReal.ofReal (|f x| ^ α) ∂G :=
              ofReal_integral_eq_lintegral_ofReal hf
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hfin_G : ∫⁻ x, ENNReal.ofReal (|f x| ^ α) ∂G < ∞ := by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] using hf.2
    exact (le_of_tendsto_of_tendsto (ENNReal.tendsto_nat_tsum _) tendsto_const_nhds
      (Eventually.of_forall hbound)).trans_lt hfin_G
  have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |f (ξ n ω)| ^ α < (n : ℝ) + 1 := by
    have htsum_P : (∑' n : ℕ, P (ξ n ⁻¹' S n)) ≠ ∞ := by
      simp_rw [show ∀ n, P (ξ n ⁻¹' S n) = G (S n) from fun n ↦ by
        rw [← Measure.map_apply_of_aemeasurable (hξl n).aemeasurable (hSm n), (hξl n).map_eq]]
      exact htsum_tail.ne
    filter_upwards [ae_eventually_notMem htsum_P] with ω hω
    filter_upwards [hω] with n hn
    simpa only [S, mem_preimage, Set.mem_ofPred_eq, not_le] using hn
  obtain ⟨C, hC_pos, hC_bound⟩ := lintegral_sethuramanWeight_le_rpow hα hα1 hθ hVi hVl
  let term (n : ℕ) (ω : Ω) : ℝ :=
    if 1 ≤ n ∧ |f (ξ n ω)| ^ α ≤ (n : ℝ) + 1 then
      sethuramanWeight (fun k ↦ V k ω) n * |f (ξ n ω)| else 0
  have hm_term (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (term n ω)) P := by
    let V' (k : ℕ) : Ω → ℝ := (hVl k).aemeasurable.mk (V k)
    let ξ' : Ω → X := (hξl n).aemeasurable.mk (ξ n)
    have hV'_meas (k : ℕ) : Measurable (V' k) := (hVl k).aemeasurable.measurable_mk
    have hξ'_meas : Measurable ξ' := (hξl n).aemeasurable.measurable_mk
    let g_mk : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
      (if 1 ≤ n ∧ |f (ξ' ω)| ^ α ≤ (n : ℝ) + 1 then
        sethuramanWeight (fun k ↦ V' k ω) n * |f (ξ' ω)| else 0)
    have hm_mk : Measurable g_mk := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hset_m : MeasurableSet {ω | 1 ≤ n ∧ |f (ξ' ω)| ^ α ≤ (n : ℝ) + 1} := by
        by_cases hn1 : 1 ≤ n
        · simp only [hn1, true_and]
          exact measurableSet_le ((hf_abs_meas.pow_const α).comp hξ'_meas) measurable_const
        · simp [hn1]
      exact Measurable.ite hset_m
        (((measurable_sethuramanWeight n).comp (Measurable.of_eval hV'_meas)).mul
          (hf_abs_meas.comp hξ'_meas)) measurable_const
    refine ⟨g_mk, hm_mk, ?_⟩
    have hae_V : ∀ᵐ ω ∂P, ∀ k, V k ω = V' k ω :=
      ae_all_iff.mpr fun k ↦ (hVl k).aemeasurable.ae_eq_mk
    filter_upwards [hae_V, (hξl n).aemeasurable.ae_eq_mk] with ω hVω hξω
    have hVfun : (fun k ↦ V k ω) = (fun k ↦ V' k ω) := funext hVω
    dsimp only [term, g_mk, ξ']
    rw [hVfun, hξω]
  have hlint_tsum : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (term n ω) ∂P < ∞ := by
    rw [lintegral_tsum hm_term]
    let D : ℝ := 2 ^ (1 / α) * (2 ^ (1 / α) + 1 + 1 / (1 / α - 1))
    have hD_pos : 0 < D := by
      have : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα hα1); positivity
    have hterm_le (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (term n ω) ∂P ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal
            (if 1 ≤ n ∧ |f x| ^ α ≤ (n : ℝ) + 1 then (n : ℝ) ^ (-1 / α) * |f x| else 0) ∂G := by
      by_cases hn1 : 1 ≤ n
      · let φ : (ℕ → ℝ) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (sethuramanWeight v n)
        let ψ : (ℕ → X) → ℝ≥0∞ := fun ξs ↦ ENNReal.ofReal
          (if |f (ξs n)| ^ α ≤ (n : ℝ) + 1 then |f (ξs n)| else 0)
        have hmφ : Measurable φ := ENNReal.measurable_ofReal.comp (measurable_sethuramanWeight n)
        have hmψ : Measurable ψ := ENNReal.measurable_ofReal.comp <|
          Measurable.ite (measurableSet_le ((hf_abs_meas.pow_const α).comp (measurable_pi_apply n))
            measurable_const) (hf_abs_meas.comp (measurable_pi_apply n)) measurable_const
        have hcomp_eq : (fun ω ↦ ENNReal.ofReal (term n ω)) =
            (fun ω ↦ φ (fun k ↦ V k ω) * ψ (fun k ↦ ξ k ω)) := by
          funext ω; dsimp only [term, φ, ψ]
          simp only [hn1, true_and]
          split_ifs
          · rw [ENNReal.ofReal_mul' (abs_nonneg _)]
          · simp
        have hφ_ae : AEMeasurable (φ ∘ fun ω k ↦ V k ω) P :=
          hmφ.comp_aemeasurable (AEMeasurable.of_eval fun k ↦ (hVl k).aemeasurable)
        have hψ_ae : AEMeasurable (ψ ∘ fun ω k ↦ ξ k ω) P :=
          hmψ.comp_aemeasurable (AEMeasurable.of_eval fun k ↦ (hξl k).aemeasurable)
        have hind_prod : ∫⁻ ω, φ (fun k ↦ V k ω) * ψ (fun k ↦ ξ k ω) ∂P =
            (∫⁻ ω, φ (fun k ↦ V k ω) ∂P) * ∫⁻ ω, ψ (fun k ↦ ξ k ω) ∂P := by
          have hind' := hVξ.comp hmφ hmψ
          let f' : Ω → ℝ≥0∞ := hφ_ae.mk (φ ∘ fun ω k ↦ V k ω)
          let g' : Ω → ℝ≥0∞ := hψ_ae.mk (ψ ∘ fun ω k ↦ ξ k ω)
          have hind_mk : IndepFun f' g' P :=
            hind'.congr hφ_ae.ae_eq_mk hψ_ae.ae_eq_mk
          calc ∫⁻ ω, φ (fun k ↦ V k ω) * ψ (fun k ↦ ξ k ω) ∂P
              = ∫⁻ ω, f' ω * g' ω ∂P :=
                lintegral_congr_ae (by
                  filter_upwards [hφ_ae.ae_eq_mk, hψ_ae.ae_eq_mk] with ω h1 h2
                  dsimp only [f', g']; rw [← h1, ← h2]; rfl)
            _ = (∫⁻ ω, f' ω ∂P) * ∫⁻ ω, g' ω ∂P :=
                lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
                  hφ_ae.measurable_mk hψ_ae.measurable_mk hind_mk
            _ = (∫⁻ ω, φ (fun k ↦ V k ω) ∂P) * ∫⁻ ω, ψ (fun k ↦ ξ k ω) ∂P :=
                congrArg₂ (· * ·) (lintegral_congr_ae hφ_ae.ae_eq_mk.symm)
                  (lintegral_congr_ae hψ_ae.ae_eq_mk.symm)
        rw [hcomp_eq, hind_prod]
        let g0 : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if |f x| ^ α ≤ (n : ℝ) + 1 then |f x| else 0)
        have hmg0 : Measurable g0 := ENNReal.measurable_ofReal.comp <|
          Measurable.ite (measurableSet_le (hf_abs_meas.pow_const α) measurable_const)
            hf_abs_meas measurable_const
        have hψ_law : ∫⁻ ω, g0 (ξ n ω) ∂P = ∫⁻ x, g0 x ∂G :=
          (hξl n).lintegral_comp hmg0.aemeasurable
        change (∫⁻ ω, φ (fun k ↦ V k ω) ∂P) * ∫⁻ ω, g0 (ξ n ω) ∂P ≤ _
        rw [hψ_law]
        calc (∫⁻ ω, φ (fun k ↦ V k ω) ∂P) * ∫⁻ x, g0 x ∂G
            ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-1 / α)) * ∫⁻ x, g0 x ∂G := by
              gcongr; exact hC_bound n hn1
          _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal
                (if 1 ≤ n ∧ |f x| ^ α ≤ (n : ℝ) + 1 then (n : ℝ) ^ (-1 / α) * |f x| else 0) ∂G := by
              rw [ENNReal.ofReal_mul hC_pos.le, mul_assoc, ← lintegral_const_mul _ hmg0]
              congr 1; refine lintegral_congr fun x ↦ ?_
              dsimp only [g0]
              simp only [hn1, true_and]
              split_ifs
              · rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
              · simp
      · simp [term, hn1]
    have hsum_le :
        (∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (term n ω) ∂P) ≤
          ENNReal.ofReal (C * D) * ∫⁻ x, ENNReal.ofReal (1 + |f x| ^ α) ∂G := by
      have hset_m (n : ℕ) : MeasurableSet {x : X | 1 ≤ n ∧ |f x| ^ α ≤ (n : ℝ) + 1} := by
        by_cases hn1 : 1 ≤ n
        · simp only [hn1, true_and]
          exact measurableSet_le (hf_abs_meas.pow_const α) measurable_const
        · simp [hn1]
      let gx (n : ℕ) (x : X) : ℝ≥0∞ := ENNReal.ofReal
        (if 1 ≤ n ∧ |f x| ^ α ≤ (n : ℝ) + 1 then (n : ℝ) ^ (-1 / α) * |f x| else 0)
      have hmgx (n : ℕ) : Measurable (gx n) :=
        ENNReal.measurable_ofReal.comp <|
          Measurable.ite (hset_m n) (measurable_const.mul hf_abs_meas) measurable_const
      let h1x : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 + |f x| ^ α)
      have hmh1x : Measurable h1x := ENNReal.measurable_ofReal.comp
        ((measurable_const (a := (1 : ℝ))).add (hf_abs_meas.pow_const α))
      calc ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (term n ω) ∂P
          ≤ ∑' n : ℕ, ENNReal.ofReal C * ∫⁻ x, gx n x ∂G :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal C * ∫⁻ x, ∑' n : ℕ, gx n x ∂G := by
            rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun n ↦ (hmgx n).aemeasurable]
        _ ≤ ENNReal.ofReal (C * D) * ∫⁻ x, h1x x ∂G := by
            rw [ENNReal.ofReal_mul hC_pos.le, mul_assoc, ← lintegral_const_mul _ hmh1x]
            refine mul_le_mul_of_nonneg_left (lintegral_mono fun x ↦ ?_) zero_le
            have hpt_sum : Summable fun n : ℕ ↦
                if 1 ≤ n ∧ |f x| ^ α ≤ (n : ℝ) + 1 then (n : ℝ) ^ (-1 / α) * |f x| else 0 := by
              have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ (-1 / α) * |f x| :=
                ((Real.summable_nat_rpow).mpr (by
                  have h1 : 1 < 1 / α := one_lt_one_div hα hα1
                  rw [neg_div]; linarith)).mul_right _
              refine hbase.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)
            dsimp only [gx, h1x]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity) hpt_sum,
              ← ENNReal.ofReal_mul hD_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hfactor : (∑' n : ℕ,
                if 1 ≤ n ∧ |f x| ^ α ≤ (n : ℝ) + 1 then (n : ℝ) ^ (-1 / α) * |f x| else 0) =
                |f x| * ∑' n : ℕ,
                  if 1 ≤ n ∧ |f x| ^ α ≤ (n : ℝ) + 1 then (n : ℝ) ^ (-1 / α) else 0 := by
              rw [← tsum_mul_left]
              exact tsum_congr fun n ↦ by split_ifs <;> ring
            rw [hfactor]
            exact mul_tsum_rpow_neg_le hα hα1 (abs_nonneg _)
    have hfin1 : ∫⁻ x, ENNReal.ofReal (1 + |f x| ^ α) ∂G < ∞ := by
      have h1 : Integrable (fun x ↦ 1 + |f x| ^ α) G := (integrable_const 1).add hf
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal
        (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))] using h1.2
    exact hsum_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin1)
  have hae_tsum_fin : ∀ᵐ ω ∂P, (∑' n : ℕ, ENNReal.ofReal (term n ω)) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hm_term) hlint_tsum.ne
  filter_upwards [hmem, hae_ev, hae_tsum_fin] with ω hω hev hfin
  have hw_nn (n : ℕ) : 0 ≤ sethuramanWeight (fun k ↦ V k ω) n :=
    sethuramanWeight_nonneg (fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) n
  have hterm_nn (n : ℕ) : 0 ≤ term n ω := by
    dsimp only [term]; split_ifs
    · exact mul_nonneg (hw_nn n) (abs_nonneg _)
    · exact le_rfl
  have hterm_sum : Summable fun n ↦ term n ω :=
    ENNReal.summable_toReal hfin.ne |>.congr fun n ↦ ENNReal.toReal_ofReal (hterm_nn n)
  refine hterm_sum.congr_atTop ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  simp [term, hn1, hn.le]

/-- **Almost-sure `L^α` integrability for a Pitman--Yor process (`α ∈ (0, 1)`).** If
`D ~ PY(α, θ, G)` with `0 < α` and `f : X → ℝ` is measurable with `∫ x, |f x| ^ α ∂G < ∞`,
then `f` is `D ω`-integrable for `P`-almost every `ω`. -/
theorem IsPitmanYorProcess.ae_integrable_of_rpow_integrable {P : Measure Ω} {D : Ω → Measure X}
    {α θ : ℝ} {G : Measure X} (h : IsPitmanYorProcess P D α θ G) (hα : 0 < α)
    {f : X → ℝ} (hf_meas : Measurable f) (hf : Integrable (fun x ↦ |f x| ^ α) G) :
    ∀ᵐ ω ∂P, Integrable f (D ω) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isProbabilityMeasure_base
  obtain ⟨hPcan, hVξ, hVi, hVl, _, hξl⟩ :=
    pitmanYorSampleLaw_props h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta G
  let _ := hPcan
  have hsum := ae_summable_sethuramanWeight_mul_abs_pitmanYor hα h.alpha_lt_one
    h.neg_alpha_lt_theta hf_meas hf hVξ hVi hVl hξl
  have hcan_int : ∀ᵐ p : (ℕ → ℝ) × (ℕ → X) ∂pitmanYorSampleLaw α θ G,
      Integrable f (sethuramanMeasure p.1 p.2) := by
    filter_upwards [ae_mem_Ioo_pitmanYor hVl, hsum] with p hp hsp
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, sethuramanMeasure_def, lintegral_sum_measure]
    have hw_nn (n : ℕ) : 0 ≤ sethuramanWeight p.1 n :=
      sethuramanWeight_nonneg (fun k ↦ ⟨(hp k).1.le, (hp k).2.le⟩) n
    have hpt (n : ℕ) :
        ∫⁻ x, ‖f x‖ₑ ∂(ENNReal.ofReal (sethuramanWeight p.1 n) • Measure.dirac (p.2 n)) =
          ENNReal.ofReal (sethuramanWeight p.1 n * |f (p.2 n)|) := by
      rw [lintegral_smul_measure, lintegral_dirac' _ hf_meas.eNorm, smul_eq_mul,
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (hw_nn n)]
    simp_rw [hpt]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (hw_nn n) (abs_nonneg _)) hsp]
    exact ENNReal.ofReal_lt_top
  have hEv : MeasurableSet {ν : Measure X | Integrable f ν} :=
    PaperLib.ProbabilityTheory.measurableSet_integrable_real hf_meas
  have hmap_ae := (ae_map_iff measurable_sethuramanMeasure.aemeasurable hEv).mpr hcan_int
  rw [← h.map_eq_canonical] at hmap_ae
  exact (ae_map_iff h.measurable.aemeasurable hEv).mp hmap_ae

end IntegrabilityAndCampbell

/-! ### Domain-authentic positive and negative witnesses on `ℝ` -/

section Witnesses

/-- **Explicit positive witness on `ℝ`.** Pushing `dirichletMeasure ![a₀, a₁]` (`a₀, a₁ > 0`) on
`EuclideanSpace ℝ (Fin 2)` forward along `twoAtomDirichletMap` yields a Pitman--Yor process
`PY(0, a₀ + a₁, ((a₀ + a₁)⁻¹) • twoAtomBaseMeasure a₀ a₁)` on `ℝ`. -/
theorem isPitmanYorProcess_twoAtomDirichletMap {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) :
    IsPitmanYorProcess (dirichletMeasure ![a₀, a₁]) twoAtomDirichletMap 0 (a₀ + a₁)
      ((ENNReal.ofReal (a₀ + a₁))⁻¹ • twoAtomBaseMeasure a₀ a₁) := by
  have hDP := isDirichletProcess_twoAtomDirichletMap h0 h1
  have huniv : twoAtomBaseMeasure a₀ a₁ univ = ENNReal.ofReal (a₀ + a₁) := by
    simp [twoAtomBaseMeasure_apply _ _ MeasurableSet.univ, ENNReal.ofReal_add h0.le h1.le]
  have hreal : (twoAtomBaseMeasure a₀ a₁).real univ = a₀ + a₁ := by
    rw [measureReal_def, huniv, ENNReal.toReal_ofReal (by linarith)]
  have hPY := hDP.isPitmanYorProcess_of_zero
  rwa [huniv, hreal] at hPY

/-- **Explicit negative witness on `ℝ`.** For any probability measure `P` on `ℝ` and any
parameters `α, θ : ℝ`, the constant random probability measure `fun _ ↦ volume.restrict (Icc 0 1)`
is not a Pitman--Yor process with base measure `volume.restrict (Icc 0 1)`. -/
theorem not_isPitmanYorProcess_const_restrict_Icc_volume (P : Measure ℝ)
    (α θ : ℝ) :
    ¬ IsPitmanYorProcess P (fun _ : ℝ ↦ volume.restrict (Icc (0 : ℝ) 1))
        α θ (volume.restrict (Icc (0 : ℝ) 1)) := by
  intro h
  let G : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure G := h.isProbabilityMeasure_base
  have ha : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  have hb : 0 < θ + ((0 : ℕ) + 1) * α := by simp; linarith [h.neg_alpha_lt_theta]
  let c : ℝ := (1 - α) / (2 * (1 - α + (θ + ((0 : ℕ) + 1) * α)))
  have hc_pos : 0 < c := by positivity
  have hc_half : c < 1 / 2 := by
    dsimp only [c]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let A : Set ℝ := Icc (0 : ℝ) (c / 2)
  have hGA : G A = ENNReal.ofReal (c / 2) := by
    change (volume.restrict (Icc (0 : ℝ) 1)) A = ENNReal.ofReal (c / 2)
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by linarith)),
      Real.volume_Icc, sub_zero]
  let E : Set (Measure ℝ) := {ν : Measure ℝ | ENNReal.ofReal c < ν A}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (Measure.measurable_coe measurableSet_Icc)
  have hPE : P ((fun _ : ℝ ↦ G) ⁻¹' E) = 0 := by
    have hnot : G ∉ E := by
      simp only [E, Set.mem_ofPred_eq, not_lt, hGA]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simp [show ((fun _ : ℝ ↦ G) ⁻¹' E) = ∅ by ext _; simp [hnot]]
  have hmap_E : (P.map fun _ : ℝ ↦ G) E = 0 := by
    rw [Measure.map_apply h.measurable hEm, hPE]
  rw [h.map_eq_canonical, Measure.map_apply measurable_sethuramanMeasure hEm] at hmap_E
  obtain ⟨hPcan, hVξ, _, hVl, _, hξl⟩ :=
    pitmanYorSampleLaw_props h.alpha_nonneg h.alpha_lt_one h.neg_alpha_lt_theta G
  let _ := hPcan
  have hsub : {p : (ℕ → ℝ) × (ℕ → ℝ) | c < p.1 0 ∧ p.2 0 ∈ A} ⊆
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ sethuramanMeasure p.1 p.2) ⁻¹' E := by
    rintro ⟨v, ξ⟩ ⟨hv0, hξ0⟩
    simp only [E, mem_preimage, Set.mem_ofPred_eq]
    calc ENNReal.ofReal c
        < ENNReal.ofReal (v 0) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hv0
      _ = ENNReal.ofReal (sethuramanWeight v 0) * A.indicator 1 (ξ 0) := by
          rw [sethuramanWeight_zero, indicator_of_mem hξ0, Pi.one_apply, mul_one]
      _ ≤ ∑' n, ENNReal.ofReal (sethuramanWeight v n) * A.indicator 1 (ξ n) :=
          le_tsum (fun n ↦ ENNReal.ofReal (sethuramanWeight v n) * A.indicator 1 (ξ n)) 0
      _ = sethuramanMeasure v ξ A := (sethuramanMeasure_apply v ξ measurableSet_Icc).symm
  have hpos_prod : 0 < pitmanYorSampleLaw α θ G
      {p : (ℕ → ℝ) × (ℕ → ℝ) | c < p.1 0 ∧ p.2 0 ∈ A} := by
    have hset_eq : {p : (ℕ → ℝ) × (ℕ → ℝ) | c < p.1 0 ∧ p.2 0 ∈ A} =
        ((fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 0) ⁻¹' Ioi c) ∩
        ((fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.2 0) ⁻¹' A) := by
      ext p; simp
    have hm1 : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 0 :=
      (measurable_pi_apply 0).comp measurable_fst
    have hm2 : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have hind0 : IndepFun (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 0)
        (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.2 0) (pitmanYorSampleLaw α θ G) :=
      hVξ.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
    rw [hset_eq, hind0.measure_inter_preimage_eq_mul (Ioi c) A measurableSet_Ioi measurableSet_Icc,
      ← Measure.map_apply hm1 measurableSet_Ioi, (hVl 0).map_eq,
      ← Measure.map_apply hm2 measurableSet_Icc, (hξl 0).map_eq, hGA]
    have hbeta_pos : 0 < pitmanYorBetaLaw α θ 0 (Ioi c) := by
      rw [pitmanYorBetaLaw_def]
      refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
      have _ := isProbabilityMeasureBeta ha hb
      have hae_le : ∀ᵐ v ∂betaMeasure (1 - α) (θ + ((0 : ℕ) + 1) * α), v ≤ c := by
        rw [ae_iff]; simpa [Ioi, not_le] using h0
      have hint_le : ∫ v, v ∂betaMeasure (1 - α) (θ + ((0 : ℕ) + 1) * α) ≤ c := by
        calc ∫ v, v ∂betaMeasure (1 - α) (θ + ((0 : ℕ) + 1) * α)
            ≤ ∫ _ : ℝ, c ∂betaMeasure (1 - α) (θ + ((0 : ℕ) + 1) * α) :=
              integral_mono_ae
                ((integrable_pow_betaMeasure ha hb 1).congr (ae_of_all _ fun _ ↦ pow_one _))
                (integrable_const c) hae_le
          _ = c := by rw [integral_const, measureReal_def, measure_univ]; simp
      rw [integral_id_betaMeasure ha hb] at hint_le
      have h2c : (1 - α) / (1 - α + (θ + ((0 : ℕ) + 1) * α)) = 2 * c := by
        dsimp only [c]; field_simp [show (1 - α + (θ + ((0 : ℕ) + 1) * α)) ≠ 0 by linarith]
      linarith
    exact ENNReal.mul_pos hbeta_pos.ne' (by simp [hc_pos])
  exact hpos_prod.ne' (le_antisymm ((measure_mono hsub).trans hmap_E.le) bot_le)

end Witnesses

end ProbabilityTheory
