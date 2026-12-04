module

public import PaperLib.InformationTheory.KullbackLeibler.ExtendedGibbsVariational
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Pi

/-!
# PAC-Bayes Variational Bounds and Dominating Exponential Envelopes

This module develops a measure-theoretic PAC-Bayes framework over arbitrary prior/posterior
probability spaces `Θ` and i.i.d. sample spaces `Fin n → W` equipped with product measure
`Measure.pi fun _ : Fin n ↦ P`, avoiding Bochner `0`-junk values and non-measurability pitfalls
across uncountable posterior families:

1. **Dominating `ℝ≥0∞` envelope (`InformationTheory.pacBayesEnvelope`) and `EReal` objective
   (`InformationTheory.pacBayesObj`)**: for a jointly measurable loss `h : Θ → W → ℝ` and
   parameter `lam : ℝ`, `pacBayesEnvelope π P h lam w` integrates
   `∏ i : Fin n, ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) / Z(θ')`
   against `π`, where `Z(θ') = ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P`.
   Infinite denominators are handled automatically via `ENNReal` division (`a / ⊤ = 0`), is
   jointly measurable in `w`, and integrates to at most `1` under `Measure.pi fun _ : Fin n ↦ P`
   (`InformationTheory.pacBayes_lintegral_envelope_le_one`). The upper-truncated objective
   `pacBayesObj π P h lam ρ η w` represents the `EReal` posterior expectation minus
   `klDiv ρ π`.
2. **Extended Donsker–Varadhan/Jensen bound for upper-bounded `EReal` functions**:
   `InformationTheory.exp_neg_lowerBoundedEIntegral_neg_sub_klDiv_le_lintegral_exp` proves via
   lower truncation `max · (-M)` and dominated convergence over
   `TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv` that for any measurable
   `f : Θ → EReal` bounded above by `C : ℝ`,
   `EReal.exp (-lowerBoundedEIntegral ρ (-f) (-C) - (klDiv ρ π : EReal)) ≤ ∫⁻ θ, (f θ).exp ∂π`.
   Applying this to the upper truncation of the log-likelihood factor yields
   `InformationTheory.pacBayes_exp_le_envelope` and the uncountable-supremum integral bound
   `InformationTheory.pacBayes_lintegral_iSup_le_one`.
3. **`1 - δ` PAC-Bayes confidence bounds**: Markov's inequality on the measurable dominating
   envelope (`InformationTheory.pacBayes_measure_envelope_le_ge_one_sub`) together with
   `measure_mono` yields the simultaneous `1 - δ` PAC-Bayes confidence bound
   `1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) {w | ∀ ρ η, pacBayesObj ... ≤ log δ⁻¹}`
   and its `Measure.real` and separated `klDiv` counterparts, alongside a nontrivial two-sample
   `Bool` witness.

## Main declarations

* `InformationTheory.pacBayesEnvelope`, `InformationTheory.pacBayesEnvelope_def`,
  `InformationTheory.measurable_pacBayesEnvelope`,
  `InformationTheory.pacBayes_lintegral_envelope_le_one`.
* `InformationTheory.pacBayesObj`, `InformationTheory.pacBayesObj_def`,
  `InformationTheory.pacBayesObj_of_klDiv_eq_top`,
  `InformationTheory.pacBayesObj_eq_sub_lintegral`,
  `InformationTheory.pacBayesObj_eq_integral_sub_klDiv`.
* `InformationTheory.exp_neg_lowerBoundedEIntegral_neg_sub_klDiv_le_lintegral_exp`,
  `InformationTheory.pacBayes_exp_le_envelope`,
  `InformationTheory.pacBayes_lintegral_iSup_le_one`.
* `InformationTheory.pacBayes_measure_envelope_le_ge_one_sub`,
  `InformationTheory.pacBayes_measureReal_envelope_le_ge_one_sub`,
  `InformationTheory.pacBayes_measure_forall_le_log_inv`,
  `InformationTheory.pacBayes_measureReal_forall_le_log_inv`.
* `InformationTheory.exists_bool_pacBayes_nontrivial_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

private lemma coe_max_real_ereal_pb (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h <;> simp [h]

private lemma coe_min_real_ereal_pb (a b : ℝ) :
    ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h <;> simp [h]

/-! ### Dominating `ℝ≥0∞` envelope and `EReal` PAC-Bayes objective -/

section EnvelopeAndObj

variable {Θ W : Type*} [MeasurableSpace Θ] [MeasurableSpace W]

/-- The **PAC-Bayes dominating `ℝ≥0∞` envelope** of a prior `π : Measure Θ`, data distribution
`P : Measure W`, loss `h : Θ → W → ℝ`, and inverse-temperature parameter `lam : ℝ` at an `n`-sample
`w : Fin n → W`: integrating the product likelihood factor divided by
`∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P` against `π`.
Infinite denominators are handled automatically by `ℝ≥0∞` division (`a / ⊤ = 0`). -/
noncomputable def pacBayesEnvelope {n : ℕ} (π : Measure Θ) (P : Measure W) (h : Θ → W → ℝ)
    (lam : ℝ) (w : Fin n → W) : ℝ≥0∞ :=
  ∫⁻ θ', ∏ i : Fin n,
    (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
      ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P) ∂π

/-- Definitional unfolding of `InformationTheory.pacBayesEnvelope`. -/
theorem pacBayesEnvelope_def {n : ℕ} (π : Measure Θ) (P : Measure W) (h : Θ → W → ℝ)
    (lam : ℝ) (w : Fin n → W) :
    pacBayesEnvelope π P h lam w =
      ∫⁻ θ', ∏ i : Fin n,
        (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
          ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P) ∂π := by
  rfl

/-- Under the zero prior measure, `pacBayesEnvelope` vanishes identically. -/
@[simp, grind =]
theorem pacBayesEnvelope_zero_measure {n : ℕ} (P : Measure W) (h : Θ → W → ℝ) (lam : ℝ)
    (w : Fin n → W) :
    pacBayesEnvelope (0 : Measure Θ) P h lam w = 0 := by
  simp [pacBayesEnvelope_def]

/-- For zero samples (`n = 0`) and a probability prior `π`, `pacBayesEnvelope` equals `1`. -/
@[simp, grind =]
theorem pacBayesEnvelope_zero_samples (π : Measure Θ) [IsProbabilityMeasure π] (P : Measure W)
    (h : Θ → W → ℝ) (lam : ℝ) (w : Fin 0 → W) :
    pacBayesEnvelope π P h lam w = 1 := by
  simp [pacBayesEnvelope_def]

/-- For a jointly measurable loss `h : Θ → W → ℝ` and `s`-finite `π, P`, `pacBayesEnvelope` is
measurable on `Fin n → W`. -/
theorem measurable_pacBayesEnvelope (n : ℕ) (π : Measure Θ) (P : Measure W) [SFinite π] [SFinite P]
    {h : Θ → W → ℝ} (hh : Measurable (Function.uncurry h)) (lam : ℝ) :
    Measurable (pacBayesEnvelope (n := n) π P h lam) := by
  have hm_den : Measurable fun θ' : Θ ↦ ∫⁻ w' : W, ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P :=
    Measurable.lintegral_prod_right
      (ENNReal.measurable_ofReal.comp ((hh.const_mul (-lam)).exp))
  have hm_joint : Measurable fun p : (Fin n → W) × Θ ↦
      ∏ i : Fin n, (ENNReal.ofReal (Real.exp (-lam * h p.2 (p.1 i))) /
        ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h p.2 w')) ∂P) := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦
      Measurable.div ?_ (hm_den.comp measurable_snd)
    have hcomp : Measurable fun p : (Fin n → W) × Θ ↦ h p.2 (p.1 i) :=
      hh.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    exact ENNReal.measurable_ofReal.comp ((hcomp.const_mul (-lam)).exp)
  exact hm_joint.lintegral_prod_right

/-- **Fundamental PAC-Bayes envelope expectation bound**: for probability measures `π` on `Θ`
and `P` on `W` and any jointly measurable loss `h : Θ → W → ℝ`, the expectation of
`pacBayesEnvelope π P h lam` under `Measure.pi fun _ : Fin n ↦ P` is at most `1`. -/
theorem pacBayes_lintegral_envelope_le_one {n : ℕ} (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Measure W) [IsProbabilityMeasure P] {h : Θ → W → ℝ} (hh : Measurable (Function.uncurry h))
    (lam : ℝ) :
    ∫⁻ w, pacBayesEnvelope π P h lam w ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  let Z : Θ → ℝ≥0∞ := fun θ' ↦ ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P
  have hm_den : Measurable Z :=
    Measurable.lintegral_prod_right (ENNReal.measurable_ofReal.comp ((hh.const_mul (-lam)).exp))
  have hm_joint : Measurable fun p : (Fin n → W) × Θ ↦
      ∏ i : Fin n, (ENNReal.ofReal (Real.exp (-lam * h p.2 (p.1 i))) / Z p.2) := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦
      Measurable.div ?_ (hm_den.comp measurable_snd)
    have hcomp : Measurable fun p : (Fin n → W) × Θ ↦ h p.2 (p.1 i) :=
      hh.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    exact ENNReal.measurable_ofReal.comp ((hcomp.const_mul (-lam)).exp)
  have hswap : ∫⁻ w, pacBayesEnvelope π P h lam w ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫⁻ θ', ∫⁻ w, ∏ i : Fin n, (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) / Z θ')
        ∂(Measure.pi fun _ : Fin n ↦ P) ∂π := by
    simp only [pacBayesEnvelope_def]
    exact lintegral_lintegral_swap hm_joint.aemeasurable
  rw [hswap]
  have hcoord_le : ∀ θ' : Θ,
      ∫⁻ w, ∏ i : Fin n, (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) / Z θ')
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := fun θ' ↦ by
    have hf_meas : ∀ _i : Fin n, Measurable fun w' : W ↦
        ENNReal.ofReal (Real.exp (-lam * h θ' w')) / Z θ' := fun _ ↦
      (ENNReal.measurable_ofReal.comp
        (((hh.comp (measurable_const.prodMk measurable_id)).const_mul (-lam)).exp)).div_const _
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ P) hf_meas]
    refine Finset.prod_le_one fun _ _ ↦ ?_
    by_cases hZtop : Z θ' = ⊤
    · simp [hZtop]
    · have hZ0 : Z θ' ≠ 0 := by
        intro h0
        have hae : (fun w' ↦ ENNReal.ofReal (Real.exp (-lam * h θ' w'))) =ᵐ[P] 0 :=
          (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
            (((hh.comp (measurable_const.prodMk measurable_id)).const_mul (-lam)).exp))).mp h0
        have heq : ∃ w' : W, ENNReal.ofReal (Real.exp (-lam * h θ' w')) = 0 := hae.exists
        obtain ⟨w', hw'⟩ := heq
        exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hw'
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ0)]
      exact (ENNReal.mul_inv_cancel hZ0 hZtop).le
  calc ∫⁻ θ', ∫⁻ w, ∏ i : Fin n, (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) / Z θ')
          ∂(Measure.pi fun _ : Fin n ↦ P) ∂π
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂π := lintegral_mono hcoord_le
    _ = 1 := by simp

/-- The **upper-truncated PAC-Bayes `EReal` objective** of prior `π`, data law `P`, loss `h`,
inverse temperature `lam`, posterior `ρ`, upper truncation threshold `η : ℝ`, and sample
`w : Fin n → W`:
`pacBayesObj π P h lam ρ η w =`
`-lowerBoundedEIntegral ρ (fun θ' ↦ -ENNReal.log (∏ i : Fin n, ...)) (-η) - (klDiv ρ π : EReal)`.
This avoids Bochner `0`-junk values when the log-likelihood factor is non-integrable or infinite
denominators occur. -/
noncomputable def pacBayesObj {n : ℕ} (π : Measure Θ) (P : Measure W) (h : Θ → W → ℝ)
    (lam : ℝ) (ρ : Measure Θ) (η : ℝ) (w : Fin n → W) : EReal :=
  -lowerBoundedEIntegral ρ (fun θ' ↦ -ENNReal.log (∏ i : Fin n,
    (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
      ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) (-η) -
    (klDiv ρ π : EReal)

/-- Definitional unfolding of `InformationTheory.pacBayesObj`. -/
theorem pacBayesObj_def {n : ℕ} (π : Measure Θ) (P : Measure W) (h : Θ → W → ℝ)
    (lam : ℝ) (ρ : Measure Θ) (η : ℝ) (w : Fin n → W) :
    pacBayesObj π P h lam ρ η w =
      -lowerBoundedEIntegral ρ (fun θ' ↦ -ENNReal.log (∏ i : Fin n,
        (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
          ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) (-η) -
        (klDiv ρ π : EReal) := by
  rfl

/-- Explicit single-`lintegral` representation of `pacBayesObj`, subtracting
`(∫⁻ θ', ((η : EReal) - min (ENNReal.log (...)) (η : EReal)).toENNReal ∂ρ : EReal)` and
`(klDiv ρ π : EReal)` from `(η : EReal)`. -/
theorem pacBayesObj_eq_sub_lintegral {n : ℕ} (π : Measure Θ) (P : Measure W) (h : Θ → W → ℝ)
    (lam : ℝ) (ρ : Measure Θ) (η : ℝ) (w : Fin n → W) :
    pacBayesObj π P h lam ρ η w =
      (η : EReal) -
        (∫⁻ θ', ((η : EReal) - min (ENNReal.log (∏ i : Fin n,
          (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
            ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) (η : EReal)).toENNReal
          ∂ρ : EReal) -
        (klDiv ρ π : EReal) := by
  have h_pt : ∀ a : EReal, max (-a) (-(η : EReal)) - (-(η : EReal)) =
      (η : EReal) - min a (η : EReal) := fun a ↦ by
    induction a using EReal.rec with
    | bot => simp
    | top => simp
    | coe r =>
      rcases le_total r η with hr | hr
      · rw [← coe_min_real_ereal_pb, min_eq_left hr, ← EReal.coe_neg r, ← EReal.coe_neg η,
          ← coe_max_real_ereal_pb, max_eq_left (neg_le_neg hr),
          ← EReal.coe_sub, ← EReal.coe_sub]
        congr 1; ring
      · rw [← coe_min_real_ereal_pb, min_eq_right hr, ← EReal.coe_neg r, ← EReal.coe_neg η,
          ← coe_max_real_ereal_pb, max_eq_right (neg_le_neg hr),
          ← EReal.coe_sub, ← EReal.coe_sub, sub_self, sub_self]
  rw [pacBayesObj_def, lowerBoundedEIntegral_def]
  simp only [EReal.coe_neg]
  have h_lint_eq : ∫⁻ θ', (max (-ENNReal.log (∏ i : Fin n,
      (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
        ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) (-(η : EReal)) -
        (-(η : EReal))).toENNReal ∂ρ =
      ∫⁻ θ', ((η : EReal) - min (ENNReal.log (∏ i : Fin n,
        (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
          ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) (η : EReal)).toENNReal ∂ρ :=
    lintegral_congr fun θ' ↦ by rw [h_pt]
  rw [h_lint_eq]
  generalize ∫⁻ θ', ((η : EReal) - min (ENNReal.log (∏ i : Fin n,
    (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
      ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) (η : EReal)).toENNReal ∂ρ = I
  induction I using ENNReal.recTopCoe with
  | top =>
    have h_ne_bot : -(η : EReal) ≠ ⊥ := by rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _
    rw [EReal.coe_ennreal_top, EReal.top_add_of_ne_bot h_ne_bot, EReal.neg_top,
      EReal.bot_sub, EReal.sub_top, EReal.bot_sub]
  | coe r =>
    refine congrArg (· - (klDiv ρ π : EReal)) ?_
    rw [← EReal.coe_ennreal_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ← EReal.coe_neg η, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub]
    congr 1; ring

/-- When `klDiv ρ π = ⊤`, `pacBayesObj` evaluates to `⊥`. -/
@[simp, grind =]
theorem pacBayesObj_of_klDiv_eq_top {n : ℕ} (π : Measure Θ) (P : Measure W) (h : Θ → W → ℝ)
    (lam : ℝ) (ρ : Measure Θ) (η : ℝ) (w : Fin n → W) (hkl : klDiv ρ π = ⊤) :
    pacBayesObj π P h lam ρ η w = ⊥ := by
  rw [pacBayesObj_def, hkl, EReal.coe_ennreal_top, EReal.sub_top]

/-- When the data log-MGFs `∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P` are finite
and the log-likelihood factor is `ρ`-integrable and bounded above by `η`, `pacBayesObj` reduces
to the classical Bochner integral minus `(klDiv ρ π).toReal`. -/
theorem pacBayesObj_eq_integral_sub_klDiv {n : ℕ} {π : Measure Θ} {P : Measure W}
    [IsProbabilityMeasure P] {h : Θ → W → ℝ} (hh : ∀ θ', AEMeasurable (h θ') P)
    (lam : ℝ) {ρ : Measure Θ} [IsProbabilityMeasure ρ] {η : ℝ} (w : Fin n → W)
    (hZfin : ∀ θ' : Θ, ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P ≠ ⊤)
    (hle : ∀ θ' : Θ,
      -lam * ∑ i : Fin n, h θ' (w i) -
        (n : ℝ) * Real.log (∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P).toReal ≤ η)
    (hint : Integrable (fun θ' : Θ ↦
      -lam * ∑ i : Fin n, h θ' (w i) -
        (n : ℝ) * Real.log (∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P).toReal) ρ)
    (hkl : klDiv ρ π ≠ ⊤) :
    pacBayesObj π P h lam ρ η w =
      ((∫ θ' : Θ, (-lam * ∑ i : Fin n, h θ' (w i) -
          (n : ℝ) * Real.log (∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P).toReal) ∂ρ -
        (klDiv ρ π).toReal : ℝ) : EReal) := by
  let Z : Θ → ℝ≥0∞ := fun θ' ↦ ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P
  let φ : Θ → ℝ := fun θ' ↦
    -lam * ∑ i : Fin n, h θ' (w i) - (n : ℝ) * Real.log (Z θ').toReal
  have hZpos : ∀ θ', 0 < (Z θ').toReal := fun θ' ↦ by
    refine ENNReal.toReal_pos ?_ (hZfin θ')
    intro h0
    have hm : AEMeasurable (fun w' ↦ ENNReal.ofReal (Real.exp (-lam * h θ' w'))) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_const.mul measurable_id).aemeasurable.comp_aemeasurable (hh θ') |>.exp)
    have hae := (lintegral_eq_zero_iff' hm).mp h0
    obtain ⟨w', hw'⟩ := hae.exists
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hw'
  have hlog_eq : ∀ θ', ENNReal.log (∏ i : Fin n,
      (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) / Z θ')) = (φ θ' : EReal) := fun θ' ↦ by
    have hZfin' : Z θ' ≠ ⊤ := hZfin θ'
    have hfac : ∀ i : Fin n, ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) / Z θ' =
        ENNReal.ofReal (Real.exp (-lam * h θ' (w i) - Real.log (Z θ').toReal)) := fun i ↦ by
      conv_lhs => rw [← ENNReal.ofReal_toReal hZfin', ← ENNReal.ofReal_div_of_pos (hZpos θ')]
      rw [Real.exp_sub, Real.exp_log (hZpos θ')]
    simp_rw [hfac]
    have hprod : ∏ i : Fin n, ENNReal.ofReal (Real.exp (-lam * h θ' (w i) -
        Real.log (Z θ').toReal)) = ENNReal.ofReal (Real.exp (φ θ')) := by
      have h_sum_eq : ∑ i : Fin n, (-lam * h θ' (w i) - Real.log (Z θ').toReal) = φ θ' := by
        simp [φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.mul_sum]
      rw [← h_sum_eq, Real.exp_sum]
      clear h_sum_eq
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [hprod, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  rw [pacBayesObj_eq_sub_lintegral]
  have h_integrand : ∀ θ', ((η : EReal) - min (ENNReal.log (∏ i : Fin n,
      (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) / Z θ'))) (η : EReal)).toENNReal =
      ENNReal.ofReal (η - φ θ') := fun θ' ↦ by
    rw [hlog_eq θ', ← coe_min_real_ereal_pb, min_eq_left (hle θ'), ← EReal.coe_sub,
      EReal.real_coe_toENNReal]
  have h_lint_eq : ∫⁻ θ', ((η : EReal) - min (ENNReal.log (∏ i : Fin n,
      (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
        ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) (η : EReal)).toENNReal ∂ρ =
      ∫⁻ θ', ENNReal.ofReal (η - φ θ') ∂ρ :=
    lintegral_congr h_integrand
  rw [h_lint_eq]
  have hint_sub : Integrable (fun θ' ↦ η - φ θ') ρ := (integrable_const η).sub hint
  have h_le_int : ∫ θ', φ θ' ∂ρ ≤ η := by
    have h_m := integral_mono hint (integrable_const η) hle
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_m
    exact h_m
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun θ' ↦ sub_nonneg.mpr (hle θ')),
    integral_sub (integrable_const η) hint, integral_const, probReal_univ, smul_eq_mul, one_mul,
    EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr h_le_int),
    ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1; ring

end EnvelopeAndObj

/-! ### Extended Donsker–Varadhan/Jensen bound for upper-bounded `EReal` functions -/

section ExtendedDonskerVaradhan

private lemma abs_max_le_abs (a : ℝ) {M : ℝ} (hM : 0 ≤ M) : |max a (-M)| ≤ |a| := by
  rcases le_total a 0 with ha | ha
  · rw [abs_of_nonpos (max_le ha (neg_nonpos.mpr hM)), abs_of_nonpos ha]
    exact neg_le_neg (le_max_left _ _)
  · rw [max_eq_left (le_trans (neg_nonpos.mpr hM) ha)]

private lemma sub_neg_ereal_eq_sub (C : ℝ) (x : EReal) :
    -x - ((-(C : ℝ) : ℝ) : EReal) = (C : EReal) - x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => norm_cast; ring

/-- **Extended Donsker–Varadhan inequality for upper-bounded `EReal` functions**: for any
probability measures `ρ, π` on `Θ` and measurable `f : Θ → EReal` bounded above by `C : ℝ`
(`∀ θ, f θ ≤ (C : EReal)`),
`EReal.exp (-lowerBoundedEIntegral ρ (-f) (-C) - (klDiv ρ π : EReal)) ≤ ∫⁻ θ, (f θ).exp ∂π`. -/
theorem exp_neg_lowerBoundedEIntegral_neg_sub_klDiv_le_lintegral_exp
    {Θ : Type*} [MeasurableSpace Θ] {ρ π : Measure Θ}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {f : Θ → EReal} (hf : Measurable f) {C : ℝ} (hC : ∀ θ, f θ ≤ (C : EReal)) :
    EReal.exp (-lowerBoundedEIntegral ρ (-f) (-C) - (klDiv ρ π : EReal)) ≤
      ∫⁻ θ, (f θ).exp ∂π := by
  by_cases hkl : klDiv ρ π = ⊤
  · rw [hkl, EReal.coe_ennreal_top, EReal.sub_top, EReal.exp_bot]
    exact zero_le
  have hpt_eq : ∀ θ : Θ, max (-f θ) ((-(C : ℝ) : ℝ) : EReal) - ((-(C : ℝ) : ℝ) : EReal) =
      (C : EReal) - f θ := fun θ ↦ by
    have h1 : ((-(C : ℝ) : ℝ) : EReal) ≤ -f θ := by
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hC θ)
    rw [max_eq_left h1, sub_neg_ereal_eq_sub]
  let I : ℝ≥0∞ := ∫⁻ θ, ((C : EReal) - f θ).toENNReal ∂ρ
  have hlbe_eq : lowerBoundedEIntegral ρ (-f) (-C) = (I : EReal) + ((-(C : ℝ) : ℝ) : EReal) := by
    rw [lowerBoundedEIntegral_def]
    exact congrArg (· + ((-(C : ℝ) : ℝ) : EReal))
      (congrArg (fun x : ℝ≥0∞ ↦ (x : EReal))
        (lintegral_congr fun θ ↦ congrArg EReal.toENNReal (hpt_eq θ)))
  by_cases hI : I = ⊤
  · rw [hlbe_eq, hI, EReal.coe_ennreal_top, EReal.top_add_coe, EReal.neg_top,
      EReal.bot_sub, EReal.exp_bot]
    exact zero_le
  have hI_meas : Measurable fun θ : Θ ↦ ((C : EReal) - f θ).toENNReal :=
    (measurable_const.sub hf).ereal_toENNReal
  have hae_ne_top : ∀ᵐ θ ∂ρ, ((C : EReal) - f θ).toENNReal < ⊤ :=
    ae_lt_top hI_meas hI
  have hae_ne_bot : ∀ᵐ θ ∂ρ, f θ ≠ ⊥ := by
    filter_upwards [hae_ne_top] with θ hθ hbot
    rw [hbot, EReal.sub_bot (EReal.coe_ne_bot C)] at hθ
    simp at hθ
  have hae_ne_top_f : ∀ θ, f θ ≠ ⊤ := fun θ ↦ (lt_of_le_of_lt (hC θ) (EReal.coe_lt_top C)).ne
  let f_real : Θ → ℝ := fun θ ↦ (f θ).toReal
  have hf_real_meas : Measurable f_real := hf.ereal_toReal
  have hae_f_eq : ∀ᵐ θ ∂ρ, f θ = (f_real θ : EReal) :=
    hae_ne_bot.mono fun θ hbot ↦ (EReal.coe_toReal (hae_ne_top_f θ) hbot).symm
  have h_sub_eq : ∀ᵐ θ ∂ρ, ((C : EReal) - f θ).toENNReal = ENNReal.ofReal (C - f_real θ) :=
    hae_f_eq.mono fun θ hθ ↦ by rw [hθ, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  have hC_sub_nn : ∀ᵐ θ ∂ρ, 0 ≤ C - f_real θ := hae_f_eq.mono fun θ hθ ↦ by
    have := hC θ
    rw [hθ, EReal.coe_le_coe_iff] at this
    linarith
  have h_sub_lint : ∫⁻ θ, ENNReal.ofReal (C - f_real θ) ∂ρ ≠ ⊤ := by
    rwa [← lintegral_congr_ae h_sub_eq]
  have h_sub_int : Integrable (fun θ ↦ C - f_real θ) ρ :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (measurable_const.sub hf_real_meas)).aemeasurable
      h_sub_lint).congr (hC_sub_nn.mono fun θ hθ ↦ ENNReal.toReal_ofReal hθ)
  have hf_real_int : Integrable f_real ρ := by
    have h1 := (integrable_const C).sub h_sub_int
    exact h1.congr (ae_of_all _ fun θ ↦ by simp)
  have hI_val : (I : ℝ≥0∞) = ENNReal.ofReal (C - ∫ θ, f_real θ ∂ρ) := by
    have h_int_eq : ∫ θ, (C - f_real θ) ∂ρ = C - ∫ θ, f_real θ ∂ρ := by
      have := integral_sub (integrable_const C) hf_real_int
      simpa [integral_const, probReal_univ, smul_eq_mul] using this
    rw [show I = ∫⁻ θ, ((C : EReal) - f θ).toENNReal ∂ρ from rfl, lintegral_congr_ae h_sub_eq,
      ← ofReal_integral_eq_lintegral_ofReal h_sub_int hC_sub_nn, h_int_eq]
  have h_lhs_val : -lowerBoundedEIntegral ρ (-f) (-C) - (klDiv ρ π : EReal) =
      ((∫ θ, f_real θ ∂ρ - (klDiv ρ π).toReal : ℝ) : EReal) := by
    have h_le_c : ∫ θ, f_real θ ∂ρ ≤ C := by
      have h_m := integral_mono_ae hf_real_int (integrable_const C)
        (hae_f_eq.mono fun θ hθ ↦ EReal.coe_le_coe_iff.mp (hθ ▸ hC θ))
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_m
      exact h_m
    rw [hlbe_eq, hI_val, EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr h_le_c),
      ← EReal.coe_add, ← EReal.coe_neg (C - ∫ θ, f_real θ ∂ρ + -C),
      ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_sub]
    congr 1; ring
  let M : ℕ → ℝ := fun m ↦ max (-C) 0 + (m : ℝ)
  have hM_nn : ∀ m : ℕ, 0 ≤ M m := fun m ↦ add_nonneg (le_max_right _ _) (Nat.cast_nonneg m)
  have hM_le_C : ∀ m : ℕ, -M m ≤ C := fun m ↦ by
    have h1 : -C ≤ M m := le_add_of_le_of_nonneg (le_max_left _ _) (Nat.cast_nonneg m)
    linarith
  let fm : ℕ → Θ → EReal := fun m θ ↦ max (f θ) ((-(M m) : ℝ) : EReal)
  let gm : ℕ → Θ → ℝ := fun m θ ↦ (fm m θ).toReal
  have hfm_meas : ∀ m, Measurable (fm m) := fun m ↦ hf.max measurable_const
  have hgm_meas : ∀ m, Measurable (gm m) := fun m ↦ (hfm_meas m).ereal_toReal
  have hgm_bounds : ∀ m θ, -M m ≤ gm m θ ∧ gm m θ ≤ C := fun m θ ↦ by
    have hbot_m : fm m θ ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_max_right _ _))
    have htop_m : fm m θ ≠ ⊤ :=
      (lt_of_le_of_lt (max_le (hC θ) (EReal.coe_le_coe_iff.mpr (hM_le_C m)))
        (EReal.coe_lt_top C)).ne
    have hcoe_eq : (gm m θ : EReal) = fm m θ := EReal.coe_toReal htop_m hbot_m
    exact ⟨EReal.coe_le_coe_iff.mp (hcoe_eq ▸ le_max_right _ _),
      EReal.coe_le_coe_iff.mp (hcoe_eq ▸ max_le (hC θ) (EReal.coe_le_coe_iff.mpr (hM_le_C m)))⟩
  have hgm_int_ρ : ∀ m, Integrable (gm m) ρ := fun m ↦
    (integrable_const (max (M m) |C|)).mono' (hgm_meas m).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hgm_bounds m θ).1, le_max_left (M m) |C|],
          (hgm_bounds m θ).2.trans ((le_abs_self C).trans (le_max_right _ _))⟩)
  have hexp_gm_int_π : ∀ m, Integrable (fun θ ↦ Real.exp (gm m θ)) π := fun m ↦
    (integrable_const (Real.exp C)).mono' (hgm_meas m).exp.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (hgm_bounds m θ).2)
  have hdv : ∀ m : ℕ, Real.exp (∫ θ, gm m θ ∂ρ - (klDiv ρ π).toReal) ≤
      ∫ θ, Real.exp (gm m θ) ∂π := fun m ↦ by
    have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hgm_int_ρ m) (hexp_gm_int_π m)
    have h2 : ∫ θ, gm m θ ∂ρ - Real.log (∫ θ, Real.exp (gm m θ) ∂π) ≤ (klDiv ρ π).toReal := by
      have := ENNReal.toReal_mono hkl h1
      by_cases hneg : ∫ θ, gm m θ ∂ρ - Real.log (∫ θ, Real.exp (gm m θ) ∂π) ≤ 0
      · exact hneg.trans ENNReal.toReal_nonneg
      · push Not at hneg
        rwa [ENNReal.toReal_ofReal hneg.le] at this
    rw [← Real.exp_log (integral_exp_pos (hexp_gm_int_π m))]
    exact Real.exp_le_exp.mpr (by linarith)
  have htend_lhs : Tendsto (fun m : ℕ ↦ Real.exp (∫ θ, gm m θ ∂ρ - (klDiv ρ π).toReal))
      atTop (𝓝 (Real.exp (∫ θ, f_real θ ∂ρ - (klDiv ρ π).toReal))) := by
    refine (Real.continuous_exp.tendsto _).comp ((Tendsto.sub ?_ tendsto_const_nhds))
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ |f_real θ|)
      (fun m ↦ (hgm_meas m).aestronglyMeasurable) hf_real_int.abs (fun m ↦ ?_) ?_
    · filter_upwards [hae_f_eq] with θ hθ
      have hgm_eq : gm m θ = max (f_real θ) (-M m) := by
        dsimp [gm, fm]
        rw [hθ, ← EReal.coe_neg (M m), ← coe_max_real_ereal_pb, EReal.toReal_coe]
      rw [Real.norm_eq_abs, hgm_eq]
      exact abs_max_le_abs (f_real θ) (hM_nn m)
    · filter_upwards [hae_f_eq] with θ hθ
      obtain ⟨N, hN⟩ := exists_nat_ge (-f_real θ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hle : -M m ≤ f_real θ := by
        have h1 : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        have h2 : -f_real θ ≤ M m := by dsimp [M]; linarith [le_max_right (-C) 0]
        linarith
      dsimp [gm, fm]
      rw [hθ, ← EReal.coe_neg (M m), max_eq_left (EReal.coe_le_coe_iff.mpr hle), EReal.toReal_coe]
  let fexp : Θ → ℝ := fun θ ↦ ((f θ).exp).toReal
  have hfexp_le : ∀ θ, (f θ).exp ≤ ENNReal.ofReal (Real.exp C) := fun θ ↦ by
    calc (f θ).exp ≤ EReal.exp (C : EReal) := EReal.exp_monotone (hC θ)
      _ = ENNReal.ofReal (Real.exp C) := EReal.exp_coe C
  have hfexp_ne_top : ∀ θ, (f θ).exp ≠ ⊤ := fun θ ↦
    (lt_of_le_of_lt (hfexp_le θ) ENNReal.ofReal_lt_top).ne
  have hfexp_meas : Measurable fexp := (EReal.measurable_exp.comp hf).ennreal_toReal
  have hfexp_int : Integrable fexp π :=
    (integrable_const (Real.exp C)).mono' hfexp_meas.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos C).le (hfexp_le θ))
  have htend_rhs : Tendsto (fun m : ℕ ↦ ∫ θ, Real.exp (gm m θ) ∂π) atTop (𝓝 (∫ θ, fexp θ ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp C)
      (fun m ↦ (hgm_meas m).exp.aestronglyMeasurable) (integrable_const _)
      (fun m ↦ ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (hgm_bounds m θ).2)
      (ae_of_all _ fun θ ↦ ?_)
    induction hθ : f θ using EReal.rec with
    | bot =>
      have hgm_eq : ∀ m, gm m θ = -M m := fun m ↦ by
        dsimp [gm, fm]
        rw [hθ, max_eq_right bot_le, ← EReal.coe_neg (M m), EReal.toReal_coe]
      have hfexp0 : fexp θ = 0 := by simp [fexp, hθ]
      simp_rw [hgm_eq, hfexp0]
      refine Real.tendsto_exp_atBot.comp ?_
      have hM_split : (fun m : ℕ ↦ -M m) = fun m : ℕ ↦ -max (-C) 0 + -(m : ℝ) := by
        ext m; dsimp [M]; ring
      rw [hM_split]
      exact tendsto_atBot_add_const_left _ (-max (-C) 0)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    | top => exact absurd hθ (hae_ne_top_f θ)
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_ge (-r)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hle : -M m ≤ r := by
        have h1 : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        dsimp [M]; linarith [le_max_right (-C) 0]
      have hgm_eq : gm m θ = r := by
        dsimp [gm, fm]
        rw [hθ, ← EReal.coe_neg (M m), max_eq_left (EReal.coe_le_coe_iff.mpr hle),
          EReal.toReal_coe]
      have hfexp_r : fexp θ = Real.exp r := by
        simp [fexp, hθ, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos r).le]
      rw [hgm_eq, hfexp_r]
  have hle_real : Real.exp (∫ θ, f_real θ ∂ρ - (klDiv ρ π).toReal) ≤ ∫ θ, fexp θ ∂π :=
    le_of_tendsto_of_tendsto' htend_lhs htend_rhs hdv
  rw [h_lhs_val, EReal.exp_coe]
  calc ENNReal.ofReal (Real.exp (∫ θ, f_real θ ∂ρ - (klDiv ρ π).toReal))
      ≤ ENNReal.ofReal (∫ θ, fexp θ ∂π) := ENNReal.ofReal_le_ofReal hle_real
    _ = ∫⁻ θ, ENNReal.ofReal (fexp θ) ∂π :=
        ofReal_integral_eq_lintegral_ofReal hfexp_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    _ = ∫⁻ θ, (f θ).exp ∂π := lintegral_congr fun θ ↦ ENNReal.ofReal_toReal (hfexp_ne_top θ)

/-- **Pointwise PAC-Bayes exponential-moment bound**: for probability measures `π, ρ` on `Θ`,
`P` on `W`, jointly measurable `h : Θ → W → ℝ`, and any threshold `η : ℝ` and sample `w`,
`EReal.exp (pacBayesObj π P h lam ρ η w) ≤ pacBayesEnvelope π P h lam w`. -/
theorem pacBayes_exp_le_envelope {Θ W : Type*} [MeasurableSpace Θ] [MeasurableSpace W]
    {n : ℕ} {π : Measure Θ} [IsProbabilityMeasure π] {P : Measure W} [IsProbabilityMeasure P]
    {h : Θ → W → ℝ} (hh : Measurable (Function.uncurry h)) (lam : ℝ)
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (η : ℝ) (w : Fin n → W) :
    EReal.exp (pacBayesObj π P h lam ρ η w) ≤ pacBayesEnvelope π P h lam w := by
  let q : Θ → ℝ≥0∞ := fun θ' ↦ ∏ i : Fin n,
    (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
      ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P)
  have hq_meas : Measurable q := by
    have hm_den : Measurable fun θ' : Θ ↦
        ∫⁻ w' : W, ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P :=
      Measurable.lintegral_prod_right
        (ENNReal.measurable_ofReal.comp ((hh.const_mul (-lam)).exp))
    refine Finset.measurable_prod Finset.univ fun i _ ↦ Measurable.div ?_ hm_den
    exact ENNReal.measurable_ofReal.comp
      (((hh.comp (measurable_id.prodMk measurable_const)).const_mul (-lam)).exp)
  let g : Θ → EReal := fun θ' ↦ ENNReal.log (q θ')
  let f : Θ → EReal := fun θ' ↦ min (g θ') (η : EReal)
  have hg_meas : Measurable g := ENNReal.measurable_log.comp hq_meas
  have hf_meas : Measurable f := hg_meas.min measurable_const
  have hlbe_eq : lowerBoundedEIntegral ρ (-g) (-η) = lowerBoundedEIntegral ρ (-f) (-η) := by
    rw [lowerBoundedEIntegral_def, lowerBoundedEIntegral_def]
    congr 2
    refine lintegral_congr fun θ' ↦ ?_
    congr 1
    have hpt : max (-g θ') ((-(η : ℝ) : ℝ) : EReal) = max (-f θ') ((-(η : ℝ) : ℝ) : EReal) := by
      dsimp [f]
      induction g θ' using EReal.rec with
      | bot => simp
      | top => simp
      | coe r =>
        rcases le_total r η with hr | hr
        · rw [← coe_min_real_ereal_pb, min_eq_left hr]
        · rw [← coe_min_real_ereal_pb, min_eq_right hr, ← EReal.coe_neg r, ← EReal.coe_neg η,
            ← coe_max_real_ereal_pb, max_eq_right (neg_le_neg hr), max_self]
    simpa [EReal.coe_neg] using congrArg (· - ((-(η : ℝ) : ℝ) : EReal)) hpt
  rw [pacBayesObj_def, show (fun θ' ↦ -ENNReal.log (∏ i : Fin n,
    (ENNReal.ofReal (Real.exp (-lam * h θ' (w i))) /
      ∫⁻ w', ENNReal.ofReal (Real.exp (-lam * h θ' w')) ∂P))) = -g from rfl, hlbe_eq]
  have hdv := exp_neg_lowerBoundedEIntegral_neg_sub_klDiv_le_lintegral_exp (ρ := ρ) (π := π)
    hf_meas (C := η) (fun θ' ↦ min_le_right _ _)
  refine hdv.trans (lintegral_mono fun θ' ↦ ?_)
  calc (f θ').exp ≤ (g θ').exp := EReal.exp_monotone (min_le_left _ _)
    _ = q θ' := ENNReal.exp_log (q θ')

/-- **Uncountable-supremum PAC-Bayes integral bound**: integrating the supremum over all
probability posteriors `ρ : ProbabilityMeasure Θ` and thresholds `η : ℕ` against the product
sample law `Measure.pi fun _ : Fin n ↦ P` yields at most `1`. -/
theorem pacBayes_lintegral_iSup_le_one {Θ W : Type*} [MeasurableSpace Θ] [MeasurableSpace W]
    {n : ℕ} (π : Measure Θ) [IsProbabilityMeasure π] (P : Measure W) [IsProbabilityMeasure P]
    {h : Θ → W → ℝ} (hh : Measurable (Function.uncurry h)) (lam : ℝ) :
    ∫⁻ w, ⨆ (ρ : ProbabilityMeasure Θ) (η : ℕ),
        EReal.exp (pacBayesObj π P h lam (ρ : Measure Θ) (η : ℝ) w)
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  calc ∫⁻ w, ⨆ (ρ : ProbabilityMeasure Θ) (η : ℕ),
          EReal.exp (pacBayesObj π P h lam (ρ : Measure Θ) (η : ℝ) w)
        ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ ∫⁻ w, pacBayesEnvelope π P h lam w ∂(Measure.pi fun _ : Fin n ↦ P) :=
        lintegral_mono fun w ↦ iSup₂_le fun ρ η ↦ pacBayes_exp_le_envelope hh lam ρ η w
    _ ≤ 1 := pacBayes_lintegral_envelope_le_one π P hh lam

end ExtendedDonskerVaradhan

/-! ### `1 - δ` PAC-Bayes confidence bounds -/

section ConfidenceBounds

variable {Θ W : Type*} [MeasurableSpace Θ] [MeasurableSpace W]

/-- **Measurable-envelope `1 - δ` PAC-Bayes confidence bound (`ℝ≥0∞` form)**. -/
theorem pacBayes_measure_envelope_le_ge_one_sub {n : ℕ} (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Measure W) [IsProbabilityMeasure P] {h : Θ → W → ℝ} (hh : Measurable (Function.uncurry h))
    (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 - ENNReal.ofReal δ ≤
      (Measure.pi fun _ : Fin n ↦ P) {w | pacBayesEnvelope π P h lam w ≤ ENNReal.ofReal δ⁻¹} := by
  let Pn : Measure (Fin n → W) := Measure.pi fun _ : Fin n ↦ P
  let E : Set (Fin n → W) := {w | pacBayesEnvelope π P h lam w ≤ ENNReal.ofReal δ⁻¹}
  have hm : Measurable (pacBayesEnvelope (n := n) π P h lam) :=
    measurable_pacBayesEnvelope n π P hh lam
  have hE : MeasurableSet E := measurableSet_le hm measurable_const
  have hcompl : Eᶜ = {w | ENNReal.ofReal δ⁻¹ < pacBayesEnvelope π P h lam w} := by
    ext w; simp [E]
  have hmarkov : Pn Eᶜ ≤ ENNReal.ofReal δ := by
    calc Pn Eᶜ ≤ Pn {w | ENNReal.ofReal δ⁻¹ ≤ pacBayesEnvelope π P h lam w} :=
          measure_mono fun w hw ↦ by
            rw [hcompl] at hw
            change ENNReal.ofReal δ⁻¹ < pacBayesEnvelope π P h lam w at hw
            exact hw.le
      _ ≤ (∫⁻ w, pacBayesEnvelope π P h lam w ∂Pn) / ENNReal.ofReal δ⁻¹ :=
          meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.mpr (inv_pos.mpr hδ)).ne'
            ENNReal.ofReal_ne_top
      _ ≤ 1 / ENNReal.ofReal δ⁻¹ :=
          ENNReal.div_le_div_right (pacBayes_lintegral_envelope_le_one π P hh lam) _
      _ = ENNReal.ofReal δ := by
          rw [one_div, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hδ), inv_inv]
  have hsum : Pn E + Pn Eᶜ = 1 := by
    rw [measure_add_measure_compl hE, measure_univ]
  have h_le : 1 ≤ Pn E + ENNReal.ofReal δ := hsum ▸ add_le_add le_rfl hmarkov
  exact tsub_le_iff_right.mpr h_le

/-- **Measurable-envelope `1 - δ` PAC-Bayes confidence bound (`Measure.real` form)**. -/
theorem pacBayes_measureReal_envelope_le_ge_one_sub {n : ℕ} (π : Measure Θ)
    [IsProbabilityMeasure π] (P : Measure W) [IsProbabilityMeasure P] {h : Θ → W → ℝ}
    (hh : Measurable (Function.uncurry h)) (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {w | pacBayesEnvelope π P h lam w ≤ ENNReal.ofReal δ⁻¹} := by
  have h := pacBayes_measure_envelope_le_ge_one_sub (n := n) π P hh lam hδ
  by_cases hδ1 : δ ≤ 1
  · have h_toReal := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hδ1) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hδ.le] at h_toReal
  · push Not at hδ1
    exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg

/-- **Simultaneous `1 - δ` PAC-Bayes confidence bound (`ℝ≥0∞` form)** over all probability
posteriors `ρ : ProbabilityMeasure Θ` and truncation thresholds `η : ℕ`, proved via `measure_mono`
from the measurable-envelope bound without assuming measurability of the quantified event. -/
theorem pacBayes_measure_forall_le_log_inv {n : ℕ} (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Measure W) [IsProbabilityMeasure P] {h : Θ → W → ℝ} (hh : Measurable (Function.uncurry h))
    (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 - ENNReal.ofReal δ ≤
      (Measure.pi fun _ : Fin n ↦ P)
        {w | ∀ (ρ : ProbabilityMeasure Θ) (η : ℕ),
          pacBayesObj π P h lam (ρ : Measure Θ) (η : ℝ) w ≤ (Real.log δ⁻¹ : EReal)} := by
  refine (pacBayes_measure_envelope_le_ge_one_sub (n := n) π P hh lam hδ).trans (measure_mono ?_)
  intro w hw ρ η
  rw [← EReal.exp_le_exp_iff, EReal.exp_coe, Real.exp_log (inv_pos.mpr hδ)]
  exact (pacBayes_exp_le_envelope hh lam ρ η w).trans hw

/-- **Simultaneous `1 - δ` PAC-Bayes confidence bound (`Measure.real` form)** over all probability
posteriors `ρ : ProbabilityMeasure Θ` and truncation thresholds `η : ℕ`. -/
theorem pacBayes_measureReal_forall_le_log_inv {n : ℕ} (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Measure W) [IsProbabilityMeasure P] {h : Θ → W → ℝ} (hh : Measurable (Function.uncurry h))
    (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {w | ∀ (ρ : ProbabilityMeasure Θ) (η : ℕ),
          pacBayesObj π P h lam (ρ : Measure Θ) (η : ℝ) w ≤ (Real.log δ⁻¹ : EReal)} := by
  refine (pacBayes_measureReal_envelope_le_ge_one_sub (n := n) π P hh lam hδ).trans ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw ρ η ↦ ?_)
  rw [← EReal.exp_le_exp_iff, EReal.exp_coe, Real.exp_log (inv_pos.mpr hδ)]
  exact (pacBayes_exp_le_envelope hh lam ρ η w).trans hw

end ConfidenceBounds

/-! ### Nontrivial `Bool` witness -/

section Witnesses

/-- **Nontrivial two-sample `Bool` witness**: under uniform prior `π = fairCoin` on `Bool`,
uniform data `P = fairCoin` on `Bool`, `0-1` classification loss `h θ w = if θ = w then 0 else 1`,
`lam = 2`, `n = 2`, and `δ = 3 / 4`, the envelope `pacBayesEnvelope` is strictly non-constant
(strictly greater than `δ⁻¹ = 4 / 3` on agreeing samples `![true, true]` and strictly less than `1`
on disagreeing samples `![true, false]`), the posterior `ρ = dirac true` satisfies `ρ ≠ π` and
`0 < klDiv ρ π`, and the `1 - δ = 1 / 4` PAC-Bayes confidence bound holds on a proper nonempty
event. -/
theorem exists_bool_pacBayes_nontrivial_witness :
    ∃ (π P : Measure Bool) (h : Bool → Bool → ℝ) (ρ : ProbabilityMeasure Bool)
      (w₁ w₂ : Fin 2 → Bool),
      IsProbabilityMeasure π ∧ IsProbabilityMeasure P ∧
      Measurable (Function.uncurry h) ∧
      (ρ : Measure Bool) ≠ π ∧
      0 < klDiv (ρ : Measure Bool) π ∧
      pacBayesEnvelope π P h 2 w₂ < 1 ∧
      ENNReal.ofReal ((3 / 4 : ℝ)⁻¹) < pacBayesEnvelope π P h 2 w₁ ∧
      (1 / 4 : ℝ) ≤
        (Measure.pi fun _ : Fin 2 ↦ P).real
          {w | ∀ (σ : ProbabilityMeasure Bool) (η : ℕ),
            pacBayesObj π P h 2 (σ : Measure Bool) (η : ℝ) w ≤
              (Real.log (3 / 4 : ℝ)⁻¹ : EReal)} := by
  let fairCoin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have hfc : IsProbabilityMeasure fairCoin := ⟨by
    simp only [fairCoin, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let h : Bool → Bool → ℝ := fun θ w ↦ if θ = w then 0 else 1
  have hne : Measure.dirac true ≠ fairCoin := fun heq ↦ by
    have h0 := congrArg (fun μ : Measure Bool ↦ μ {false}) heq
    simp [fairCoin] at h0
    exact (ENNReal.inv_ne_zero.mpr (by simp)) h0.symm
  have hkl_pos : 0 < klDiv (Measure.dirac true) fairCoin := by
    by_contra h0
    rw [not_lt, le_zero_iff, klDiv_eq_zero_iff] at h0
    exact hne h0
  have h_half : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp
  have h_fc_pt : ∀ b : Bool, fairCoin {b} = ENNReal.ofReal (1 / 2) := fun b ↦ by
    cases b <;> simp only [fairCoin, smul_apply, add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Bool.false_eq_true, Bool.true_eq_false, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_eq_true, Pi.one_apply, add_zero, zero_add, smul_eq_mul, mul_one, h_half]
  have h_Z : ∀ θ' : Bool,
      ∫⁻ w', ENNReal.ofReal (Real.exp (-(2 : ℝ) * h θ' w')) ∂fairCoin =
        ENNReal.ofReal ((1 + Real.exp (-2)) / 2) := fun θ' ↦ by
    rw [lintegral_countable' (μ := fairCoin), tsum_bool]
    cases θ' <;> simp only [h, h_fc_pt, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, Real.exp_zero, mul_one]
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
  refine ⟨fairCoin, fairCoin, h, ⟨Measure.dirac true, inferInstance⟩,
    ![true, true], ![true, false], hfc, hfc, .of_discrete, hne, hkl_pos,
    ?_, ?_, ?_⟩
  · have h_w2 : pacBayesEnvelope fairCoin fairCoin h 2 ![true, false] =
        ENNReal.ofReal (4 * Real.exp (-2) / (1 + Real.exp (-2)) ^ 2) := by
      rw [pacBayesEnvelope_def, lintegral_countable' (μ := fairCoin), tsum_bool]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h_Z, h_fc_pt, h, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
      rw [← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; ring
    rw [h_w2, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    have hexp_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hsq_pos : 0 < (1 - Real.exp (-2)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_lt1.ne')
    rw [div_lt_one (by positivity)]
    nlinarith
  · have h_w1 : pacBayesEnvelope fairCoin fairCoin h 2 ![true, true] =
        ENNReal.ofReal (2 * (1 + Real.exp (-4)) / (1 + Real.exp (-2)) ^ 2) := by
      rw [pacBayesEnvelope_def, lintegral_countable' (μ := fairCoin), tsum_bool]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h_Z, h_fc_pt, h, Bool.false_eq_true, ↓reduceIte, mul_zero,
        Real.exp_zero, mul_one]
      rw [← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp
      rw [show Real.exp (-2) ^ 2 = Real.exp (-4) by rw [← Real.exp_nat_mul]; norm_num]
      ring
    rw [h_w1, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hem2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num; exact he2)
    have h_sq : Real.exp (-2) ^ 2 = Real.exp (-4) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h_alg : (3 / 4 : ℝ)⁻¹ * (1 + Real.exp (-2)) ^ 2 =
        (4 / 3 : ℝ) * (1 + 2 * Real.exp (-2) + Real.exp (-4)) := by
      rw [← h_sq]; norm_num; ring
    rw [lt_div_iff₀ (by positivity), h_alg]
    linarith [Real.exp_pos (-4)]
  · have hpb := pacBayes_measureReal_forall_le_log_inv (n := 2) fairCoin fairCoin (h := h)
      .of_discrete 2 (by norm_num : (0 : ℝ) < 3 / 4)
    norm_num at hpb ⊢
    exact hpb

end Witnesses

end InformationTheory
