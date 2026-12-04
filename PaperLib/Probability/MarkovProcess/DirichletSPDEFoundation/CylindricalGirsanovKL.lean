module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovExp
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale
import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import PaperLib.Probability.VariationalSPDE.CylindricalQuadVar
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Process.StochasticInterval

/-!
# Cylindrical Girsanov Kullback–Leibler Bounds, Right-Invertible Diffusions, and Mode Drifts

Kullback–Leibler divergence formulas and data-processing bounds for tilted probability measures
`P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))` and finite-horizon continuous-path laws,
differentiation of the cylindrical exponential normalization to identify the tilted log-likelihood
identity, closed-form relative entropy bounds for bounded Hilbert–Schmidt integrands,
Hilbert–Schmidt norm bounds for uniformly right-invertible diffusions, and mode-wise Girsanov
Brownian-motion theorems under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.integral_log_girsanovMeasure_eq`,
  `PaperLib.ProbabilityTheory.klDiv_girsanovMeasure_eq_integral`: log-density identity and
  Kullback–Leibler divergence formula for tilted measures
  `P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))`.
* `PaperLib.ProbabilityTheory.klDiv_map_girsanovMeasure_le`,
  `PaperLib.ProbabilityTheory.klDiv_pathLawOn_girsanovMeasure_le`,
  `PaperLib.ProbabilityTheory.klDiv_pathLawOn_girsanovMeasure_le_of_measurable`: data-processing
  inequality via `InformationTheory.klDiv_comp_right_le`, specialized to measurable observables
  and finite-horizon continuous-path laws `pathLawOn`.
* `PaperLib.ProbabilityTheory.integral_mul_cylindricalStochasticExp_eq_quadVar`:
  differentiation of `s ↦ ∫ ω, cylindricalStochasticExp (s • M_v) (s • v) T T ω ∂P = 1` at
  `s = 1` dominated by the higher $L^p$ moment bounds of
  `martingale_cylindricalStochasticExp_of_hsNorm_le`.
* `PaperLib.ProbabilityTheory.klDiv_cylindricalStochasticExp_le`,
  `PaperLib.ProbabilityTheory.klDiv_pathLawOn_cylindricalStochasticExp_le`: integrability of
  `E_T * log E_T`, exact tilted quadratic-variation representation of `klDiv Q P`, and the
  quadratic bound `ENNReal.ofReal ((1 / 2) * R ^ 2 * T)`.
* `PaperLib.ProbabilityTheory.isHilbertSchmidt_innerSL`,
  `PaperLib.ProbabilityTheory.hilbertSchmidtNorm_innerSL_sq`,
  `PaperLib.ProbabilityTheory.hilbertSchmidtNorm_innerSL`,
  `PaperLib.ProbabilityTheory.hilbertSchmidtNorm_comp_right_le`,
  `PaperLib.ProbabilityTheory.isRightInvertibleDiffusion_hilbertSchmidtNorm_sq_le`,
  `PaperLib.ProbabilityTheory.isRightInvertibleDiffusion_comp_hilbertSchmidtNorm_sq_le`,
  `PaperLib.ProbabilityTheory.isRightInvertibleDiffusion_tsum_inner_eq`,
  `PaperLib.ProbabilityTheory.isStronglyProgressiveOn_rightInverse_shift`: Hilbert–Schmidt norm
  bounds, symmetric Parseval mode identity, and strong progressivity for right-invertible
  diffusions.
* `PaperLib.ProbabilityTheory.isBrownianReal_girsanovDrift_mode_of_hsNorm_le`: mode-wise
  Girsanov Brownian-motion theorem for general bounded Hilbert–Schmidt integrands via the
  exponential martingale Lévy characterization.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Kullback–Leibler Divergence for Girsanov Measures and Data Processing -/

section KLDivGirsanov

private lemma isProbabilityMeasure_withDensity_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf_int : Integrable f P) (hf_nn : 0 ≤ᵐ[P] f)
    (hf_one : ∫ ω, f ω ∂P = 1) :
    IsProbabilityMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hf_one, ENNReal.ofReal_one]⟩

private lemma absolutelyContinuous_withDensity_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf_aem : AEMeasurable f P) (hf_pos : ∀ᵐ ω ∂P, 0 < f ω) :
    P ≪ P.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) (P.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_aem.restrict
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hof] at hQs
  have hzero : ∀ᵐ ω ∂P.restrict s, False := by
    filter_upwards [hQs, ae_restrict_of_ae hf_pos] with ω h0 hpos
    exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
  rw [ae_iff] at hzero
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hzero
  exact hzero

private lemma setIntegral_withDensity_ofReal_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {f : Ω → ℝ}
    (hf_aem : AEMeasurable f P) (hf_nn : 0 ≤ᵐ[P] f) {A : Set Ω} (hA : MeasurableSet A)
    (g : Ω → E) :
    ∫ ω in A, g ω ∂(P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) =
      ∫ ω in A, (f ω) • g ω ∂P := by
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) (P.restrict A) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_aem.restrict
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hof
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g hA]
  refine setIntegral_congr_ae hA (hf_nn.mono fun ω hnn _ ↦ ?_)
  rw [ENNReal.toReal_ofReal hnn]

/-- Change-of-variables identity for `log (Z T)` under the tilted measure
`P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))`, handling `Z T ω = 0` via `Real.log 0 = 0` and
`0 * 0 = 0`. -/
theorem integral_log_girsanovMeasure_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_aem : AEMeasurable (Z T) P) (hZ_nn : 0 ≤ᵐ[P] Z T) :
    ∫ ω, Real.log (Z T ω) ∂(P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) =
      ∫ ω, Z T ω * Real.log (Z T ω) ∂P := by
  have h := setIntegral_withDensity_ofReal_eq hZ_aem hZ_nn MeasurableSet.univ
    (fun ω ↦ Real.log (Z T ω))
  simpa only [Measure.restrict_univ, smul_eq_mul] using h

/-- Whenever `Z T` is nonnegative `P`-a.e., integrable with `∫ Z T ∂P = 1`, and
`Z T * Real.log (Z T)` is `P`-integrable, the Kullback–Leibler divergence of
`P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))` relative to `P` equals
`ENNReal.ofReal (∫ ω, Z T ω * Real.log (Z T ω) ∂P)`. -/
theorem klDiv_girsanovMeasure_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_int : Integrable (Z T) P) (hZ_nn : 0 ≤ᵐ[P] Z T) (hZ_one : ∫ ω, Z T ω ∂P = 1)
    (hZ_log : Integrable (fun ω ↦ Z T ω * Real.log (Z T ω)) P) :
    InformationTheory.klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) P =
      ENNReal.ofReal (∫ ω, Z T ω * Real.log (Z T ω) ∂P) := by
  let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_withDensity_ofReal hZ_int hZ_nn hZ_one
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have h_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z T ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hZ_int.aestronglyMeasurable.aemeasurable
  have h_rn : (fun ω ↦ (Q.rnDeriv P ω).toReal) =ᵐ[P] Z T := by
    filter_upwards [Measure.rnDeriv_withDensity₀ P h_aem, hZ_nn] with ω hω hnn
    dsimp only [Q]
    rw [hω, ENNReal.toReal_ofReal hnn]
  have hkl_ae : (fun ω ↦ InformationTheory.klFun (Q.rnDeriv P ω).toReal) =ᵐ[P]
      fun ω ↦ Z T ω * Real.log (Z T ω) + 1 - Z T ω :=
    h_rn.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, InformationTheory.klFun_apply]
  have hkl_int_P : Integrable (fun ω ↦ InformationTheory.klFun (Q.rnDeriv P ω).toReal) P :=
    (integrable_congr hkl_ae).mpr ((hZ_log.add (integrable_const 1)).sub hZ_int)
  have hllr_int : Integrable (llr Q P) Q :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hQP).mp hkl_int_P
  rw [InformationTheory.klDiv_eq_integral_klFun]
  split_ifs with hcond
  · congr 1
    have hint1 : Integrable (fun ω ↦ Z T ω * Real.log (Z T ω) + 1) P :=
      hZ_log.add (integrable_const 1)
    have hadd : ∫ ω, (Z T ω * Real.log (Z T ω) + 1) ∂P =
        (∫ ω, Z T ω * Real.log (Z T ω) ∂P) + ∫ _ : Ω, (1 : ℝ) ∂P :=
      integral_add hZ_log (integrable_const 1)
    have hsub : ∫ ω, (Z T ω * Real.log (Z T ω) + 1 - Z T ω) ∂P =
        (∫ ω, (Z T ω * Real.log (Z T ω) + 1) ∂P) - ∫ ω, Z T ω ∂P :=
      integral_sub hint1 hZ_int
    rw [integral_congr_ae hkl_ae, hsub, hadd, integral_const, probReal_univ, one_smul, hZ_one]
    ring
  · exact absurd ⟨hQP, hllr_int⟩ hcond

/-- Data-processing inequality for `P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))` under any
measurable observable `Y : Ω → S`, proved directly via `InformationTheory.klDiv_comp_right_le`. -/
theorem klDiv_map_girsanovMeasure_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    [IsFiniteMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)))]
    {Y : Ω → S} (hY : Measurable Y) :
    InformationTheory.klDiv ((P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))).map Y) (P.map Y) ≤
      InformationTheory.klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) P := by
  have h := InformationTheory.klDiv_comp_right_le
    (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) P (Kernel.deterministic Y hY)
  simpa only [Measure.deterministic_comp_eq_map] using h

/-- Data-processing inequality for finite-horizon continuous-path laws `pathLawOn` under a
Girsanov change of measure. -/
theorem klDiv_pathLawOn_girsanovMeasure_le {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T₀ : ℝ≥0} (T : ℝ)
    [IsFiniteMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T₀ ω)))] {X : ℝ≥0 → Ω → S}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hmeas : Measurable (fun ω ↦ (⟨fun t ↦ X t ω, hcont ω⟩ : C(ℝ≥0, S)))) :
    InformationTheory.klDiv
        (pathLawOn T (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T₀ ω))) X hcont)
        (pathLawOn T P X hcont) ≤
      InformationTheory.klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T₀ ω))) P := by
  rw [pathLawOn_def, pathLawOn_def, pathLaw_def, pathLaw_def]
  have h1 := InformationTheory.klDiv_comp_right_le
    ((P.withDensity (fun ω ↦ ENNReal.ofReal (Z T₀ ω))).map
      (fun ω ↦ (⟨fun t ↦ X t ω, hcont ω⟩ : C(ℝ≥0, S))))
    (P.map (fun ω ↦ (⟨fun t ↦ X t ω, hcont ω⟩ : C(ℝ≥0, S))))
    (Kernel.deterministic (pathRestrict T) (measurable_pathRestrict T))
  simp only [Measure.deterministic_comp_eq_map] at h1
  exact h1.trans (klDiv_map_girsanovMeasure_le hmeas)

/-- Data-processing inequality for `pathLawOn` under a Girsanov change of measure when the state
space `S` is second-countable, regular, and Borel, and every marginal `X t` is measurable. -/
theorem klDiv_pathLawOn_girsanovMeasure_le_of_measurable {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [SecondCountableTopology S] [RegularSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T₀ : ℝ≥0} (T : ℝ)
    [IsFiniteMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T₀ ω)))] {X : ℝ≥0 → Ω → S}
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hmeas : ∀ t : ℝ≥0, Measurable (X t)) :
    InformationTheory.klDiv
        (pathLawOn T (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T₀ ω))) X hcont)
        (pathLawOn T P X hcont) ≤
      InformationTheory.klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T₀ ω))) P :=
  klDiv_pathLawOn_girsanovMeasure_le T hcont (ContinuousMap.measurable_iff_eval.mpr hmeas)

end KLDivGirsanov

/-! ### 2. Differentiation of Exponential Normalization and KL Divergence Bound -/

section CylindricalExpKL

private lemma integrableOn_hsNorm_sq_Ioo_of_bd {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T r : ℝ≥0}
    (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ))
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    {R : ℝ} (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ))) volume := by
  have hsq_p := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hv_prog hv_hs
  have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)))) :=
    (hsq_p.stronglyMeasurable_indicator_Icc.comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        simp [show s ∈ Set.Icc (0 : ℝ) T from ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩])
  refine (integrableOn_const (C := R ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hsm_s
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (hv_bd _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))) ω) 2

private lemma cylindricalQuadVar_le_of_hsNorm_le {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T r : ℝ≥0}
    (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ))
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    {R : ℝ} (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R) (ω : Ω) :
    cylindricalQuadVar v T r ω ≤ R ^ 2 * (min r T : ℝ) := by
  rw [cylindricalQuadVar_apply]
  have hsm := integrableOn_hsNorm_sq_Ioo_of_bd e v hv_prog hv_hs hv_bd (r := r) ω
  have hmono := setIntegral_mono_on hsm (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    measurableSet_Ioo fun s hs ↦ pow_le_pow_left₀
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (hv_bd _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))) ω) 2
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min r.coe_nonneg T.coe_nonneg)), sub_zero] at hmono
  exact hmono.trans_eq (mul_comm _ _)

/-- Differentiating `s ↦ ∫ ω, cylindricalStochasticExp (s • M_v) (s • v) T T ω ∂P = 1` at `s = 1`
under the $L^p$ moment domination of `martingale_cylindricalStochasticExp_of_hsNorm_le` yields the
exact log-weight identity
`∫ E_T * M_v T ∂P = ∫ E_T * cylindricalQuadVar v T T ∂P`. -/
theorem integral_mul_cylindricalStochasticExp_eq_quadVar
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) :
    ∫ ω, cylindricalStochasticExp M_v v T T ω * M_v T ω ∂P =
      ∫ ω, cylindricalStochasticExp M_v v T T ω * cylindricalQuadVar v T T ω ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let F (s : ℝ) (ω : Ω) : ℝ :=
    cylindricalStochasticExp (fun t ω ↦ s • M_v t ω) (fun t ω ↦ s • v t ω) T T ω
  let F' (s : ℝ) (ω : Ω) : ℝ := F s ω * (M_v T ω - s * cylindricalQuadVar v T T ω)
  have hsmul_prop (s : ℝ) := martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T
    (mul_nonneg (abs_nonneg s) hR)
    (fun r hr ω ↦ by
      rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv_bd r hr ω) (abs_nonneg s))
    (hMv.wSmul hβ s) (fun r ω ↦ congrArg (s • ·) (hMv_stop r ω))
  have hF_const (s : ℝ) : ∫ ω, F s ω ∂P = 1 := (hsmul_prop s).2.2.1 T
  have hF1_eq : F 1 = cylindricalStochasticExp M_v v T T := by
    ext ω; simp [F]
  have hF1_mem : MemLp (F 1) 2 P := by
    have h2 := ((hsmul_prop 1).2.2.2 (p := 2) one_le_two T).1
    dsimp only [F]
    simpa only [ENNReal.ofReal_ofNat] using h2
  have hE32_mem : MemLp (F (3 / 2 : ℝ)) 2 P := by
    have h2 := ((hsmul_prop (3 / 2 : ℝ)).2.2.2 (p := 2) one_le_two T).1
    dsimp only [F]
    simpa only [ENNReal.ofReal_ofNat] using h2
  have hM_mem : MemLp (M_v T) 2 P := hMv.hasContinuousSupMoment.memLp_eval le_rfl
  have hQ_sm : StronglyMeasurable (cylindricalQuadVar v T T) :=
    (stronglyAdapted_cylindricalQuadVar e hMv.isStronglyProgressiveOn
      (fun _ ht ↦ hMv.isHilbertSchmidt ht) T).mono (ℱ.le T)
  have hQ_bd (ω : Ω) : 0 ≤ cylindricalQuadVar v T T ω ∧
      cylindricalQuadVar v T T ω ≤ R ^ 2 * (T : ℝ) :=
    ⟨cylindricalQuadVar_nonneg _ _ _ _,
      (cylindricalQuadVar_le_of_hsNorm_le e v hMv.isStronglyProgressiveOn
        (fun _ ht ↦ hMv.isHilbertSchmidt ht) hv_bd (r := T) ω).trans_eq (by rw [min_self])⟩
  let C_Q : ℝ := R ^ 2 * (T : ℝ)
  have hC_Q : 0 ≤ C_Q := by positivity
  let bound (ω : Ω) : ℝ :=
    (1 + Real.exp ((9 / 8 : ℝ) * C_Q) * F (3 / 2 : ℝ) ω) *
      (‖M_v T ω‖ + (3 / 2 : ℝ) * C_Q)
  have hbound_int : Integrable bound P := by
    have h1 : MemLp (fun ω ↦ 1 + Real.exp ((9 / 8 : ℝ) * C_Q) * F (3 / 2 : ℝ) ω) 2 P :=
      (memLp_const (1 : ℝ)).add (hE32_mem.const_mul _)
    have h2 : MemLp (fun ω ↦ ‖M_v T ω‖ + (3 / 2 : ℝ) * C_Q) 2 P :=
      hM_mem.norm.add (memLp_const ((3 / 2 : ℝ) * C_Q))
    exact h1.integrable_mul h2
  have hF_meas : ∀ᶠ s in 𝓝 (1 : ℝ), AEStronglyMeasurable (F s) P :=
    Eventually.of_forall fun s ↦ ((hsmul_prop s).1 T).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 1) P :=
    hF1_mem.aestronglyMeasurable.mul
      (hM_mem.aestronglyMeasurable.sub (hQ_sm.aestronglyMeasurable.const_mul 1))
  have h_bound : ∀ᵐ ω ∂P, ∀ s ∈ Metric.ball (1 : ℝ) (1 / 2 : ℝ), ‖F' s ω‖ ≤ bound ω := by
    refine Eventually.of_forall fun ω s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    have hs_le : s ≤ 3 / 2 := by linarith
    have hF_eval (r : ℝ) : F r ω =
        Real.exp (r * M_v T ω - (1 / 2 : ℝ) * r ^ 2 * cylindricalQuadVar v T T ω) := by
      dsimp only [F]
      rw [cylindricalStochasticExp_apply, cylindricalQuadVar_smul, smul_eq_mul]
      ring_nf
    have hF_le : F s ω ≤ 1 + Real.exp ((9 / 8 : ℝ) * C_Q) * F (3 / 2 : ℝ) ω := by
      rw [hF_eval s, hF_eval (3 / 2 : ℝ)]
      have hQ0 := (hQ_bd ω).1
      have hQT := (hQ_bd ω).2
      rcases le_total 0 (M_v T ω) with hM0 | hM0
      · have hexp_le : s * M_v T ω - (1 / 2 : ℝ) * s ^ 2 * cylindricalQuadVar v T T ω ≤
            (9 / 8 : ℝ) * C_Q +
              ((3 / 2 : ℝ) * M_v T ω -
                (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2 * cylindricalQuadVar v T T ω) := by
          have h1 : s * M_v T ω ≤ (3 / 2 : ℝ) * M_v T ω :=
            mul_le_mul_of_nonneg_right hs_le hM0
          have h2 : 0 ≤ (1 / 2 : ℝ) * s ^ 2 * cylindricalQuadVar v T T ω := by positivity
          have h3 : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2 * cylindricalQuadVar v T T ω ≤
            (9 / 8 : ℝ) * C_Q := by
            nlinarith
          linarith
        have h_add := (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_add _ _)
        linarith [show (0 : ℝ) ≤ 1 by norm_num]
      · have hexp_le : s * M_v T ω - (1 / 2 : ℝ) * s ^ 2 * cylindricalQuadVar v T T ω ≤ 0 := by
          have h1 : s * M_v T ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hM0
          have h2 : 0 ≤ (1 / 2 : ℝ) * s ^ 2 * cylindricalQuadVar v T T ω := by positivity
          linarith
        have h1 : Real.exp (s * M_v T ω - (1 / 2 : ℝ) * s ^ 2 * cylindricalQuadVar v T T ω) ≤ 1 :=
          Real.exp_le_one_iff.mpr hexp_le
        have h2 : 0 ≤ Real.exp ((9 / 8 : ℝ) * C_Q) *
            Real.exp ((3 / 2 : ℝ) * M_v T ω -
              (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2 * cylindricalQuadVar v T T ω) := by positivity
        linarith
    have hfac_le : |M_v T ω - s * cylindricalQuadVar v T T ω| ≤ ‖M_v T ω‖ + (3 / 2 : ℝ) * C_Q := by
      have h1 := abs_sub (M_v T ω) (s * cylindricalQuadVar v T T ω)
      rw [abs_mul, abs_of_pos hs_pos, abs_of_nonneg (hQ_bd ω).1] at h1
      have h2 : s * cylindricalQuadVar v T T ω ≤ (3 / 2 : ℝ) * C_Q :=
        mul_le_mul hs_le (hQ_bd ω).2 (hQ_bd ω).1 (by norm_num)
      rw [Real.norm_eq_abs]
      linarith
    have hF_nn : 0 ≤ F s ω := cylindricalStochasticExp_nonneg _ _ _ _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hF_nn]
    exact mul_le_mul hF_le hfac_le (abs_nonneg _)
      (add_nonneg zero_le_one
        (mul_nonneg (Real.exp_pos _).le (cylindricalStochasticExp_nonneg _ _ _ _ _)))
  have h_diff : ∀ᵐ ω ∂P, ∀ s ∈ Metric.ball (1 : ℝ) (1 / 2 : ℝ), HasDerivAt (F · ω) (F' s ω) s := by
    refine Eventually.of_forall fun ω s _ ↦ ?_
    have hF_fun : (F · ω) = fun r : ℝ ↦
        Real.exp (r * M_v T ω - (1 / 2 : ℝ) * (r ^ 2 * cylindricalQuadVar v T T ω)) := by
      ext r
      dsimp only [F]
      rw [cylindricalStochasticExp_apply, cylindricalQuadVar_smul, smul_eq_mul]
    have h_inner : HasDerivAt
        (fun r : ℝ ↦ r * M_v T ω - (1 / 2 : ℝ) * (r ^ 2 * cylindricalQuadVar v T T ω))
        (M_v T ω - s * cylindricalQuadVar v T T ω) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * M_v T ω) (1 * M_v T ω) s :=
        (hasDerivAt_id s).mul_const (M_v T ω)
      have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r ^ 2 * cylindricalQuadVar v T T ω))
          ((1 / 2 : ℝ) * (2 * s ^ 1 * cylindricalQuadVar v T T ω)) s :=
        ((hasDerivAt_pow 2 s).mul_const (cylindricalQuadVar v T T ω)).const_mul (1 / 2 : ℝ)
      convert h1.sub h2 using 1
      ring
    rw [hF_fun]
    refine h_inner.exp.congr_deriv ?_
    dsimp only [F', F]
    rw [cylindricalStochasticExp_apply, cylindricalQuadVar_smul, smul_eq_mul]
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 1 (by norm_num)) hF_meas ((hsmul_prop 1).1 T) hF'_meas
    h_bound hbound_int h_diff
  have hzero_deriv : HasDerivAt (fun s : ℝ ↦ ∫ ω, F s ω ∂P) 0 1 := by
    rw [show (fun s : ℝ ↦ ∫ ω, F s ω ∂P) = fun _ : ℝ ↦ (1 : ℝ) from funext hF_const]
    exact hasDerivAt_const 1 1
  have h0 : ∫ ω, F' 1 ω ∂P = 0 := hderiv.unique hzero_deriv
  have hEM_int : Integrable (fun ω ↦ cylindricalStochasticExp M_v v T T ω * M_v T ω) P := by
    rw [← hF1_eq]; exact hF1_mem.integrable_mul hM_mem
  have hEQ_int :
      Integrable (fun ω ↦ cylindricalStochasticExp M_v v T T ω * cylindricalQuadVar v T T ω) P :=
    have hE_int : Integrable (cylindricalStochasticExp M_v v T T) P := hF1_eq ▸ (hsmul_prop 1).1 T
    (hE_int.bdd_mul hQ_sm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hQ_bd ω).1]; exact (hQ_bd ω).2)).congr
      (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hsub_zero : (∫ ω, cylindricalStochasticExp M_v v T T ω * M_v T ω ∂P) -
      (∫ ω, cylindricalStochasticExp M_v v T T ω * cylindricalQuadVar v T T ω ∂P) = 0 := by
    rw [← integral_sub hEM_int hEQ_int]
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans h0
    dsimp only [F']
    rw [hF1_eq, one_mul, mul_sub]
  exact sub_eq_zero.mp hsub_zero

/-- For a strongly progressive Hilbert–Schmidt integrand `v` uniformly bounded in Hilbert–Schmidt
norm by `R` on `[0, T]` with stopped Wiener integral `M_v` and stochastic exponential
`E := cylindricalStochasticExp M_v v T`:
1. `girsanovMeasure P E T` is a probability measure;
2. `ω ↦ E T ω * Real.log (E T ω)` is `P`-integrable;
3. `klDiv (girsanovMeasure P E T) P =
  ENNReal.ofReal ((1 / 2) * ∫ ω, cylindricalQuadVar v T T ω ∂(girsanovMeasure P E T))`;
4. `klDiv (girsanovMeasure P E T) P ≤ ENNReal.ofReal ((1 / 2) * R ^ 2 * (T : ℝ))`. -/
theorem klDiv_cylindricalStochasticExp_le
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) :
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    IsProbabilityMeasure Q ∧
    Integrable (fun ω ↦ E T ω * Real.log (E T ω)) P ∧
    InformationTheory.klDiv Q P =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, cylindricalQuadVar v T T ω ∂Q) ∧
    InformationTheory.klDiv Q P ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * R ^ 2 * (T : ℝ)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E Q
  obtain ⟨hE_int, _, hE_mean, hE_lp⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop
  have hET_nn : 0 ≤ᵐ[P] E T :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_nonneg _ _ _ _ _
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_withDensity_ofReal (hE_int T) hET_nn (hE_mean T)
  have hET_mem : MemLp (E T) 2 P := by
    simpa only [ENNReal.ofReal_ofNat] using (hE_lp (p := 2) one_le_two T).1
  have hM_mem : MemLp (M_v T) 2 P := hMv.hasContinuousSupMoment.memLp_eval le_rfl
  have hQV_sm : StronglyMeasurable (cylindricalQuadVar v T T) :=
    (stronglyAdapted_cylindricalQuadVar e hMv.isStronglyProgressiveOn
      (fun _ ht ↦ hMv.isHilbertSchmidt ht) T).mono (ℱ.le T)
  have hQV_bd (ω : Ω) : 0 ≤ cylindricalQuadVar v T T ω ∧
      cylindricalQuadVar v T T ω ≤ R ^ 2 * (T : ℝ) :=
    ⟨cylindricalQuadVar_nonneg _ _ _ _,
      (cylindricalQuadVar_le_of_hsNorm_le e v hMv.isStronglyProgressiveOn
        (fun _ ht ↦ hMv.isHilbertSchmidt ht) hv_bd (r := T) ω).trans_eq (by rw [min_self])⟩
  have hEM_int : Integrable (fun ω ↦ E T ω * M_v T ω) P := hET_mem.integrable_mul hM_mem
  have hEQ_int : Integrable (fun ω ↦ E T ω * cylindricalQuadVar v T T ω) P :=
    ((hE_int T).bdd_mul hQV_sm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hQV_bd ω).1]; exact (hQV_bd ω).2)).congr
      (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have h_log_eq (ω : Ω) : E T ω * Real.log (E T ω) =
      E T ω * M_v T ω - (1 / 2 : ℝ) * (E T ω * cylindricalQuadVar v T T ω) := by
    dsimp only [E]
    rw [cylindricalStochasticExp_apply, Real.log_exp]
    ring
  have hE_log_int : Integrable (fun ω ↦ E T ω * Real.log (E T ω)) P :=
    (hEM_int.sub (hEQ_int.const_mul (1 / 2 : ℝ))).congr
      (Eventually.of_forall fun ω ↦ (h_log_eq ω).symm)
  have hkl_raw := klDiv_girsanovMeasure_eq_integral (hE_int T) hET_nn (hE_mean T) hE_log_int
  have h_diff_id := integral_mul_cylindricalStochasticExp_eq_quadVar hβ e T hR hv_bd hMv hMv_stop
  have h_log_int_eq : ∫ ω, E T ω * Real.log (E T ω) ∂P =
      (1 / 2 : ℝ) * ∫ ω, E T ω * cylindricalQuadVar v T T ω ∂P := by
    rw [integral_congr_ae (Eventually.of_forall h_log_eq),
      integral_sub hEM_int (hEQ_int.const_mul (1 / 2 : ℝ)), integral_const_mul]
    change ∫ ω, E T ω * M_v T ω ∂P -
        (1 / 2 : ℝ) * ∫ ω, E T ω * cylindricalQuadVar v T T ω ∂P = _
    rw [h_diff_id]; ring
  have h_cov : ∫ ω, cylindricalQuadVar v T T ω ∂Q =
      ∫ ω, E T ω * cylindricalQuadVar v T T ω ∂P := by
    have h := setIntegral_withDensity_ofReal_eq (hE_int T).aestronglyMeasurable.aemeasurable
      hET_nn MeasurableSet.univ (cylindricalQuadVar v T T)
    simpa only [Measure.restrict_univ, smul_eq_mul] using h
  have hkl_qv : InformationTheory.klDiv Q P =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, cylindricalQuadVar v T T ω ∂Q) := by
    rw [hkl_raw, h_log_int_eq, h_cov]
  have hqv_Q_int : Integrable (cylindricalQuadVar v T T) Q :=
    Integrable.of_bound hQV_sm.aestronglyMeasurable (R ^ 2 * (T : ℝ))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hQV_bd ω).1]; exact (hQV_bd ω).2)
  have hqv_le : ∫ ω, cylindricalQuadVar v T T ω ∂Q ≤ R ^ 2 * (T : ℝ) := by
    calc ∫ ω, cylindricalQuadVar v T T ω ∂Q
        ≤ ∫ _ : Ω, R ^ 2 * (T : ℝ) ∂Q :=
          integral_mono hqv_Q_int (integrable_const _) fun ω ↦ (hQV_bd ω).2
      _ = R ^ 2 * (T : ℝ) := by simp
  refine ⟨hQ_prob, hE_log_int, hkl_qv, ?_⟩
  rw [hkl_qv]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Data-processing relative-entropy bound for `pathLawOn` under the bounded-integrand tilted
measure `P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T₀ T₀ ω))`. -/
theorem klDiv_pathLawOn_cylindricalStochasticExp_le
    {Ω κ U S : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [TopologicalSpace S]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T₀ : ℝ≥0) (T : ℝ)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T₀, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T₀ v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T₀) ω)
    {X : ℝ≥0 → Ω → S} (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hmeas : Measurable (fun ω ↦ (⟨fun t ↦ X t ω, hcont ω⟩ : C(ℝ≥0, S)))) :
    let E := cylindricalStochasticExp M_v v T₀
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T₀ ω))
    InformationTheory.klDiv (pathLawOn T Q X hcont) (pathLawOn T P X hcont) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * R ^ 2 * (T₀ : ℝ)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E Q
  obtain ⟨hQ_prob, _, _, hkl_le⟩ :=
    klDiv_cylindricalStochasticExp_le hβ e T₀ hR hv_bd hMv hMv_stop
  exact (klDiv_pathLawOn_girsanovMeasure_le T hcont hmeas).trans hkl_le

end CylindricalExpKL

/-! ### 3. Right-Invertible Diffusions and Mode-Wise Girsanov Theorem -/

section RightInvertibleAndGirsanovMode

/-- Every continuous linear functional `innerSL ℝ y : H →L[ℝ] ℝ` on a complete real inner product
space `H` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (y : H) : (innerSL ℝ y).IsHilbertSchmidt := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine (b.summable_norm_sq_inner y).congr fun k ↦ ?_
  rw [innerSL_apply_apply, real_inner_comm]

/-- Squared Hilbert–Schmidt norm of `innerSL ℝ y` equals `‖y‖ ^ 2`. -/
theorem hilbertSchmidtNorm_innerSL_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (y : H) : (innerSL ℝ y).hilbertSchmidtNorm ^ 2 = ‖y‖ ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [← (isHilbertSchmidt_innerSL y).tsum_norm_sq_apply b, ← b.tsum_norm_sq_inner y]
  refine tsum_congr fun k ↦ ?_
  rw [innerSL_apply_apply, real_inner_comm]

/-- Hilbert–Schmidt norm of `innerSL ℝ y` equals `‖y‖`. -/
theorem hilbertSchmidtNorm_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (y : H) : (innerSL ℝ y).hilbertSchmidtNorm = ‖y‖ := by
  have hsq := hilbertSchmidtNorm_innerSL_sq y
  have h1 := ContinuousLinearMap.hilbertSchmidtNorm_nonneg (innerSL ℝ y)
  nlinarith [norm_nonneg y]

/-- Right operator-ideal inequality for the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_comp_right_le {U F G : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {T : F →L[ℝ] G} (hT : T.IsHilbertSchmidt) (B : U →L[ℝ] F) :
    (T.comp B).hilbertSchmidtNorm ≤ ‖B‖ * T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ F
  have hle := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
    (ContinuousLinearMap.id ℝ G) T B b (hT.hilbertSchmidtEnergy_ne_top b)
  rw [ContinuousLinearMap.id_comp] at hle
  have h1 : ‖ContinuousLinearMap.id ℝ G‖ * T.hilbertSchmidtNorm * ‖B‖ ≤
      T.hilbertSchmidtNorm * ‖B‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg B)
    exact mul_le_of_le_one_left (ContinuousLinearMap.hilbertSchmidtNorm_nonneg T)
      ContinuousLinearMap.norm_id_le
  exact hle.trans (h1.trans_eq (mul_comm _ _))

/-- Connecting `IsRightInvertibleDiffusion ι σ C_inv` to a Hilbert–Schmidt bound on vector shifts
`v = innerSL ℝ (σ_inv t x h)`:
`‖innerSL ℝ (σ_inv t x h)‖_HS ^ 2 ≤ C_inv ^ 2 * ‖h‖ ^ 2`. -/
theorem isRightInvertibleDiffusion_hilbertSchmidtNorm_sq_le {H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ι : H₀ →L[ℝ] H} {σ : ℝ → H → (H₀ →L[ℝ] H)} {C_inv : ℝ}
    (hinv : IsRightInvertibleDiffusion ι σ C_inv) :
    ∃ (c_bound : ℝ) (σ_inv : ℝ → H → (H →L[ℝ] H)),
      0 < c_bound ∧ c_bound < C_inv ∧
      Measurable (fun p : ℝ × H × H ↦ σ_inv p.1 p.2.1 p.2.2) ∧
      ∀ t > 0, ∀ x h : H,
        (innerSL ℝ (σ_inv t x h)).IsHilbertSchmidt ∧
        (innerSL ℝ (σ_inv t x h)).hilbertSchmidtNorm ^ 2 ≤ C_inv ^ 2 * ‖h‖ ^ 2 := by
  rw [isRightInvertibleDiffusion_iff] at hinv
  obtain ⟨_, c_bound, σ_inv, hc0, hc1, hmeas, hprop⟩ := hinv
  refine ⟨c_bound, σ_inv, hc0, hc1, hmeas, fun t ht x h ↦ ⟨isHilbertSchmidt_innerSL _, ?_⟩⟩
  rw [hilbertSchmidtNorm_innerSL_sq]
  have hnorm : ‖σ_inv t x h‖ ≤ C_inv * ‖h‖ :=
    ((σ_inv t x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right ((hprop t ht x).1.trans hc1.le) (norm_nonneg h))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Connecting `IsRightInvertibleDiffusion ι σ C_inv` to a Hilbert–Schmidt composition bound:
for any Hilbert–Schmidt operator `A : U →L[ℝ] H`, `(σ_inv t x ∘L A)` is Hilbert–Schmidt with
`‖σ_inv t x ∘L A‖_HS ^ 2 ≤ C_inv ^ 2 * ‖A‖_HS ^ 2`. -/
theorem isRightInvertibleDiffusion_comp_hilbertSchmidtNorm_sq_le {U H H₀ : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ι : H₀ →L[ℝ] H} {σ : ℝ → H → (H₀ →L[ℝ] H)} {C_inv : ℝ}
    (hinv : IsRightInvertibleDiffusion ι σ C_inv) :
    ∃ (c_bound : ℝ) (σ_inv : ℝ → H → (H →L[ℝ] H)),
      0 < c_bound ∧ c_bound < C_inv ∧
      Measurable (fun p : ℝ × H × H ↦ σ_inv p.1 p.2.1 p.2.2) ∧
      ∀ t > 0, ∀ x : H, ∀ A : U →L[ℝ] H, A.IsHilbertSchmidt →
        ((σ_inv t x).comp A).IsHilbertSchmidt ∧
        ((σ_inv t x).comp A).hilbertSchmidtNorm ^ 2 ≤ C_inv ^ 2 * A.hilbertSchmidtNorm ^ 2 := by
  rw [isRightInvertibleDiffusion_iff] at hinv
  obtain ⟨_, c_bound, σ_inv, hc0, hc1, hmeas, hprop⟩ := hinv
  refine ⟨c_bound, σ_inv, hc0, hc1, hmeas, fun t ht x A hA ↦ ⟨hA.comp_left _, ?_⟩⟩
  have hle : ((σ_inv t x).comp A).hilbertSchmidtNorm ≤ C_inv * A.hilbertSchmidtNorm :=
    (hilbertSchmidtNorm_comp_left_le hA (σ_inv t x)).trans
      (mul_le_mul_of_nonneg_right ((hprop t ht x).1.trans hc1.le)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg A))
  simpa only [mul_pow] using
    pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hle 2

/-- Mode-wise Parseval inversion identity for `IsRightInvertibleDiffusion`: when `σ t x` is
symmetric on `(b, e₀)` with `ι (e₀ k) = b k`, the right-inverse shift `v = innerSL ℝ (σ_inv t x h)`
recovers the mode coordinate `⟪b j, h⟫_ℝ` as `∑' k, ⟪σ t x (e₀ k), b j⟫_ℝ * v (b k)`. -/
theorem isRightInvertibleDiffusion_tsum_inner_eq {H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ι : H₀ →L[ℝ] H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (b : HilbertBasis ℕ ℝ H) {e₀ : ℕ → H₀} (he₀ : ∀ k, ι (e₀ k) = b k)
    {σ_inv : ℝ → H → (H →L[ℝ] H)}
    {t : ℝ} {x h : H} (hsymm : IsSymmetricOnBasis b e₀ (σ t x))
    (hprop : ∃ (H_ext : Submodule ℝ H) (σ_ext : H_ext →ₗ[ℝ] H),
      (∀ u : H₀, ∃ hu : ι u ∈ H_ext, σ_ext ⟨ι u, hu⟩ = σ t x u) ∧
      (∀ u : H, ∃ hu : σ_inv t x u ∈ H_ext, σ_ext ⟨σ_inv t x u, hu⟩ = u) ∧
      (∀ v w : H_ext, ⟪σ_ext v, (w : H)⟫_ℝ = ⟪(v : H), σ_ext w⟫_ℝ)) (j : ℕ) :
    (∑' k : ℕ, ⟪σ t x (e₀ k), b j⟫_ℝ * (innerSL ℝ (σ_inv t x h)) (b k)) = ⟪b j, h⟫_ℝ := by
  rw [isSymmetricOnBasis_iff] at hsymm
  obtain ⟨H_ext, σ_ext, h_on_ι, h_right, h_sym⟩ := hprop
  obtain ⟨hbj, hbj_eq⟩ := h_on_ι (e₀ j)
  obtain ⟨hinv, hinv_eq⟩ := h_right h
  have hparseval : (∑' k : ℕ, ⟪σ t x (e₀ j), b k⟫_ℝ * ⟪b k, σ_inv t x h⟫_ℝ) =
      ⟪σ t x (e₀ j), σ_inv t x h⟫_ℝ :=
    b.tsum_inner_mul_inner (σ t x (e₀ j)) (σ_inv t x h)
  have hterm : (fun k : ℕ ↦ ⟪σ t x (e₀ k), b j⟫_ℝ * (innerSL ℝ (σ_inv t x h)) (b k)) =
      fun k : ℕ ↦ ⟪σ t x (e₀ j), b k⟫_ℝ * ⟪b k, σ_inv t x h⟫_ℝ := by
    ext k
    rw [hsymm k j, real_inner_comm (b k), innerSL_apply_apply, real_inner_comm (σ_inv t x h)]
  have hsub : (⟨ι (e₀ j), hbj⟩ : H_ext) = ⟨b j, he₀ j ▸ hbj⟩ := Subtype.ext (he₀ j)
  rw [hterm, hparseval, ← hbj_eq, hsub, h_sym ⟨b j, he₀ j ▸ hbj⟩ ⟨σ_inv t x h, hinv⟩, hinv_eq]

/-- Constructing a strongly progressive bounded Hilbert–Schmidt Girsanov integrand
`v s ω = if 0 < s then innerSL ℝ (σ_inv (s : ℝ) (X s ω) (h s ω)) else 0` from strongly
progressive processes `X` and `h` (`‖h s ω‖ ≤ R_h` on `[0, T]`) and a measurable right-inverse
`σ_inv`. -/
theorem isStronglyProgressiveOn_rightInverse_shift {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [SecondCountableTopology H] [BorelSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {σ_inv : ℝ → H → (H →L[ℝ] H)} {c_bound C_inv R_h : ℝ}
    (hc0 : 0 ≤ c_bound) (hc1 : c_bound ≤ C_inv)
    (hmeas : Measurable (fun p : ℝ × H × H ↦ σ_inv p.1 p.2.1 p.2.2))
    (hnorm : ∀ t > 0, ∀ x : H, ‖σ_inv t x‖ ≤ c_bound)
    {X h : ℝ≥0 → Ω → H}
    (hX_prog : IsStronglyProgressiveOn ℱ T X) (hh_prog : IsStronglyProgressiveOn ℱ T h)
    (hh_bd : ∀ s ≤ T, ∀ ω, ‖h s ω‖ ≤ R_h) :
    let v : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦
      if 0 < s then innerSL ℝ (σ_inv (s : ℝ) (X s ω) (h s ω)) else 0
    IsStronglyProgressiveOn ℱ T v ∧
      (∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt) ∧
      (∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ^ 2 ≤ C_inv ^ 2 * ‖h s ω‖ ^ 2) ∧
      (∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ C_inv * R_h) := by
  intro v
  have hprog : IsStronglyProgressiveOn ℱ T v := by
    intro t ht
    let mP : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
    have ht_meas : @Measurable (Set.Iic t × Ω) ℝ mP _ (fun p ↦ (p.1.1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        (continuous_subtype_val.measurable.comp (@measurable_fst (Set.Iic t) Ω _ (ℱ t)))
    have hX_meas : @Measurable (Set.Iic t × Ω) H mP _ (fun p ↦ X p.1.1 p.2) :=
      (hX_prog t ht).measurable
    have hh_meas : @Measurable (Set.Iic t × Ω) H mP _ (fun p ↦ h p.1.1 p.2) :=
      (hh_prog t ht).measurable
    have hcomp_meas : @Measurable (Set.Iic t × Ω) H mP _
        (fun p ↦ σ_inv (p.1.1 : ℝ) (X p.1.1 p.2) (h p.1.1 p.2)) :=
      hmeas.comp (ht_meas.prodMk (hX_meas.prodMk hh_meas))
    have hinner_sm : StronglyMeasurable[mP]
        (fun p : Set.Iic t × Ω ↦ innerSL ℝ (σ_inv (p.1.1 : ℝ) (X p.1.1 p.2) (h p.1.1 p.2))) :=
      (innerSL ℝ : H →L[ℝ] (H →L[ℝ] ℝ)).continuous.comp_stronglyMeasurable
        hcomp_meas.stronglyMeasurable
    have hp_meas : @Measurable (Set.Iic t × Ω) ℝ≥0 mP _ (fun p ↦ p.1.1) :=
      continuous_subtype_val.measurable.comp (@measurable_fst (Set.Iic t) Ω _ (ℱ t))
    have hset : @MeasurableSet (Set.Iic t × Ω) mP {p : Set.Iic t × Ω | (0 : ℝ≥0) < p.1.1} := by
      change @MeasurableSet (Set.Iic t × Ω) mP ((fun p : Set.Iic t × Ω ↦ p.1.1) ⁻¹' Set.Ioi 0)
      exact isOpen_Ioi.measurableSet.preimage hp_meas
    have heq : (fun p : Set.Iic t × Ω ↦ v p.1.1 p.2) =
        {p : Set.Iic t × Ω | (0 : ℝ≥0) < p.1.1}.indicator
          (fun p : Set.Iic t × Ω ↦ innerSL ℝ (σ_inv (p.1.1 : ℝ) (X p.1.1 p.2) (h p.1.1 p.2))) := by
      funext p
      by_cases hp : (0 : ℝ≥0) < p.1.1
      · simp only [v, hp, ↓reduceIte]
        exact (Set.indicator_of_mem hp
          (fun q : Set.Iic t × Ω ↦
            innerSL ℝ (σ_inv (q.1.1 : ℝ) (X q.1.1 q.2) (h q.1.1 q.2)))).symm
      · simp only [v, hp, ↓reduceIte]
        exact (Set.indicator_of_notMem hp
          (fun q : Set.Iic t × Ω ↦
            innerSL ℝ (σ_inv (q.1.1 : ℝ) (X q.1.1 q.2) (h q.1.1 q.2)))).symm
    rw [heq]
    exact hinner_sm.indicator hset
  have hhs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt := fun s _ ω ↦ by
    by_cases hs : 0 < s
    · simp only [v, hs, ↓reduceIte]; exact isHilbertSchmidt_innerSL _
    · simp only [v, hs, ↓reduceIte]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  have hnorm_le : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ C_inv * ‖h s ω‖ := fun s _ ω ↦ by
    by_cases hs : 0 < s
    · simp only [v, hs, ↓reduceIte, hilbertSchmidtNorm_innerSL]
      exact ((σ_inv (s : ℝ) (X s ω)).le_opNorm (h s ω)).trans
        (mul_le_mul_of_nonneg_right ((hnorm (s : ℝ) hs (X s ω)).trans hc1) (norm_nonneg _))
    · simp only [v, hs, ↓reduceIte, ContinuousLinearMap.hilbertSchmidtNorm_zero]
      exact mul_nonneg (hc0.trans hc1) (norm_nonneg _)
  refine ⟨hprog, hhs, fun s hs ω ↦ ?_, fun s hs ω ↦ ?_⟩
  · simpa only [mul_pow] using
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hnorm_le s hs ω) 2
  · exact (hnorm_le s hs ω).trans (mul_le_mul_of_nonneg_left (hh_bd s hs ω) (hc0.trans hc1))

private lemma integral_Ioc_nnvolume_eq_Icc_volume {u : ℝ≥0} (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc 0 u, f s ∂nnvolume =
      ∫ r in Set.Icc (0 : ℝ) (u : ℝ), f r.toNNReal := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hmap : nnvolume.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ici 0) := map_coe_nnvolume
  have heq_f : (Set.Ioc 0 u).indicator f =
      fun s : ℝ≥0 ↦ (Set.Ioc (0 : ℝ) (u : ℝ)).indicator (fun x : ℝ ↦ f x.toNNReal) (s : ℝ) := by
    ext s
    by_cases hs : s ∈ Set.Ioc 0 u
    · have hs' : (s : ℝ) ∈ Set.Ioc (0 : ℝ) (u : ℝ) :=
        ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
      simp [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    · have hs' : (s : ℝ) ∉ Set.Ioc (0 : ℝ) (u : ℝ) := fun h ↦
        hs ⟨NNReal.coe_pos.mp h.1, NNReal.coe_le_coe.mp h.2⟩
      simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  have hsub_Ici : Set.Ioc (0 : ℝ) (u : ℝ) ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [← integral_indicator measurableSet_Ioc, heq_f, ← he.integral_map, hmap,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub_Ici, ← integral_Icc_eq_integral_Ioc]

private lemma isCylindricalHSWienerIntegral_const_rankOne
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (j : κ) (θ : ℝ) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun _ _ ↦ θ • innerSL ℝ (e j))
      (fun t ω ↦ θ * (β j (min t T) ω - β j 0 ω)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let τ : ℕ → ℝ≥0 := fun i ↦ if i = 0 then 0 else T
  let Ψ : ℕ → Ω → (U →L[ℝ] ℝ) := fun _ _ ↦ θ • innerSL ℝ (e j)
  have hτ : MonotoneOn τ (Set.Iic 1) := by
    intro a _ b _ hab
    dsimp only [τ]
    split_ifs <;> simp_all
  have hstep := isCylindricalHSWienerIntegral_hsStepApprox hβ e T (n := 1) (F := {j}) hτ (Ψ := Ψ)
    (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ memLp_const _)
  have hJ_eq : (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ {j} 1 ω) =
      fun t ω ↦ θ * (β j (min t T) ω - β j 0 ω) := by
    ext t ω
    simp only [cylindricalElemIntegral_apply, Finset.range_one, Finset.sum_singleton, zero_add, τ,
      one_ne_zero, ↓reduceIte, zero_min, Ψ, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, smul_eq_mul, mul_one]
    rw [min_comm t T, mul_comm]
  rw [hJ_eq] at hstep
  have h_op_eq : (innerSL ℝ (e j)).smulRight ((θ • innerSL ℝ (e j)) (e j)) =
      θ • innerSL ℝ (e j) := by
    ext x
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_apply, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, smul_eq_mul, mul_one]
    ring
  refine hstep.congr_integrand_ae (isStronglyProgressiveOn_const ℱ T _)
    (fun _ _ _ ↦ (isHilbertSchmidt_innerSL _).smul θ) (Eventually.of_forall fun ω ↦ ?_)
  have hne0 : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with s hs hs0
  have hpos : (0 : ℝ) < s := lt_of_le_of_ne hs.1 hs0.symm
  by_cases hT0 : (0 : ℝ≥0) = T
  · rw [← hT0, NNReal.coe_zero] at hs
    exact absurd (le_antisymm hs.2 hs.1) hs0
  · simp only [hsStepApprox_def, Finset.range_one, Finset.sum_singleton, zero_add, τ, ↓reduceIte,
      one_ne_zero, NNReal.coe_zero, Ψ]
    have hmem : (s.toNNReal : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ) := by
      rw [Real.coe_toNNReal s hs.1]
      exact ⟨hpos, hs.2⟩
    rw [Set.indicator_of_mem hmem, h_op_eq]

private lemma setIntegral_girsanovDrift_mode_on_Icc
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) (j : κ)
    (θ : ℝ) {u v_t : ℝ≥0} (huv : u ≤ v_t) (hvT : v_t ≤ T)
    {B : Set Ω} (hB : MeasurableSet[ℱ u] B) :
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ v s ω (e j)
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ β j t ω - ∫ s in Set.Ioc 0 (min t T), H s ω ∂nnvolume
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    ∫ ω in B, levyComplexExp θ W v_t ω ∂Q = ∫ ω in B, levyComplexExp θ W u ω ∂Q := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro H W E Q
  obtain ⟨hE_int, hE_mart, _⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop
  have hET_nn : 0 ≤ᵐ[P] E T :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_nonneg _ _ _ _ _
  have hH_prog : IsStronglyProgressiveOn ℱ T H :=
    hMv.isStronglyProgressiveOn.comp_continuous (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous
  have hH_bd (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) : |H s ω| ≤ R := by
    have h1 : ‖v s ω (e j)‖ ≤ (v s ω).hilbertSchmidtNorm := by
      have hsq : ‖v s ω (e j)‖ ^ 2 ≤ (v s ω).hilbertSchmidtNorm ^ 2 := by
        rw [← (hMv.isHilbertSchmidt hs ω).tsum_norm_sq_apply e]
        exact ((hMv.isHilbertSchmidt hs ω).summable_norm_sq_apply e).le_tsum j
          fun _ _ ↦ sq_nonneg _
      have h0 : 0 ≤ (v s ω).hilbertSchmidtNorm := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
      nlinarith [norm_nonneg (v s ω (e j))]
    exact h1.trans (hv_bd s hs ω)
  have hadp_H (r : ℝ≥0) (hr : r ≤ T) :
      StronglyMeasurable[ℱ r] (fun ω ↦ ∫ s in Set.Ioc 0 (min r T), H s ω ∂nnvolume) := by
    have hsm := hH_prog.stronglyMeasurable_setIntegral_Icc hr
    have heq : (fun ω ↦ ∫ s in Set.Ioc 0 (min r T), H s ω ∂nnvolume) =
        fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (r : ℝ), H s.toNNReal ω := by
      ext ω; rw [min_eq_left hr]; exact integral_Ioc_nnvolume_eq_Icc_volume (fun s ↦ H s ω)
    rwa [heq]
  have hadp_drift (r : ℝ≥0) (hr : r ≤ T) : StronglyMeasurable[ℱ r] (W r) :=
    (hβ.isCylindricalPreBrownian.stronglyAdapted j r).sub (hadp_H r hr)
  have hL_sm (r : ℝ≥0) (hr : r ≤ T) :
      StronglyMeasurable[ℱ r] (levyComplexExp θ W r) := by
    rw [show levyComplexExp θ W r = fun ω ↦
        Complex.exp (Complex.I * θ * (W r ω : ℂ) + (1 / 2 : ℂ) * θ ^ 2 * (r : ℝ))
        from funext fun ω ↦ levyComplexExp_apply _ _ _ _]
    exact (Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp (hadp_drift r hr).measurable).const_mul
        (Complex.I * θ)).add_const _)).stronglyMeasurable
  have hbayes (r : ℝ≥0) (hr : r ≤ T) (hur : u ≤ r) :
      ∫ ω in B, levyComplexExp θ W r ω ∂Q =
        ∫ ω in B, levyComplexExp θ W r ω * (E r ω : ℂ) ∂P := by
    rw [setIntegral_withDensity_ofReal_eq (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      (ℱ.le u B hB)]
    let Mmul : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    have hpull := condExp_stronglyMeasurable_bilin_of_bound Mmul (ℱ.le r) (hL_sm r hr) (hE_int T)
      (Real.exp (θ ^ 2 * (r : ℝ) / 2))
      (Eventually.of_forall fun ω ↦ (norm_levyComplexExp θ W r ω).le)
    have hint_prod :
        Integrable (fun ω ↦ E T ω • levyComplexExp θ W r ω) P :=
      ((hE_int T).const_mul (Real.exp (θ ^ 2 * (r : ℝ) / 2))).mono'
        ((hE_int T).aestronglyMeasurable.smul
          ((hL_sm r hr).mono (ℱ.le r)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (cylindricalStochasticExp_nonneg _ _ _ _ _),
            norm_levyComplexExp θ W r ω, mul_comm])
    have hBr : MeasurableSet[ℱ r] B := ℱ.mono hur B hB
    rw [← setIntegral_condExp (ℱ.le r) hint_prod hBr]
    refine setIntegral_congr_ae (ℱ.le r B hBr) ?_
    filter_upwards [hpull, hE_mart.condExp_ae_eq hr] with ω hp hce _
    dsimp only [Mmul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    rw [hp, hce, Complex.real_smul, mul_comm]
  let w : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun _ _ ↦ θ • innerSL ℝ (e j)
  let M_w : ℝ≥0 → Ω → ℝ := fun t ω ↦ θ * (β j (min t T) ω - β j 0 ω)
  have hw_bd (s : ℝ≥0) (_ : s ≤ T) (ω : Ω) : (w s ω).hilbertSchmidtNorm ≤ |θ| := by
    dsimp only [w]
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs, hilbertSchmidtNorm_innerSL,
      e.orthonormal.1 j, mul_one]
  have hMw_int : IsCylindricalHSWienerIntegral ℱ P β e T w M_w :=
    isCylindricalHSWienerIntegral_const_rankOne hβ e T j θ
  have hMw_stop (t : ℝ≥0) (ω : Ω) : M_w t ω = M_w (min t T) ω := by simp [M_w]
  obtain ⟨_, hZ_mart, _⟩ := martingale_complexCylindricalExp_of_hsNorm_le hβ e T hR (abs_nonneg θ)
    hv_bd hw_bd hMv hMw_int hMv_stop hMw_stop
  have hinner_eval (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      (v s ω).hilbertSchmidtInner (w s ω) = θ * H s ω := by
    have hhs_v := hMv.isHilbertSchmidt hs ω
    have hhs_w := hMw_int.isHilbertSchmidt hs ω
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum hhs_v hhs_w e,
      tsum_eq_single j (fun k hkj ↦ by
        simp [w, innerSL_apply_apply, e.orthonormal.2 hkj.symm])]
    simp [w, innerSL_apply_apply, e.orthonormal.1 j, H]
  have hZ_eq (r : ℝ≥0) (hr : r ≤ T) :
      complexCylindricalExp M_v M_w v w T r =ᵐ[P]
        fun ω ↦ levyComplexExp θ W r ω * (E r ω : ℂ) := by
    filter_upwards [(hβ.isCylindricalPreBrownian.isPreBrownianReal j).eval_zero_ae_eq_zero]
      with ω h0
    have hw_qv : cylindricalQuadVar w T r ω = θ ^ 2 * (r : ℝ) := by
      rw [cylindricalQuadVar_apply, min_eq_left (NNReal.coe_le_coe.mpr hr)]
      have heq : ∫ s in Set.Ioo (0 : ℝ) (r : ℝ), (w s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
          ∫ _ in Set.Ioo (0 : ℝ) (r : ℝ), θ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        dsimp only [w]
        rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs,
          hilbertSchmidtNorm_innerSL, e.orthonormal.1 j, mul_one, sq_abs]
      rw [heq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal r.coe_nonneg, mul_comm]
    have h_cross :
        ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
          (v s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω) =
        θ * ∫ s in Set.Ioc 0 (min r T), H s ω ∂nnvolume := by
      rw [min_eq_left hr, integral_Ioc_nnvolume_eq_Icc_volume,
        min_eq_left (NNReal.coe_le_coe.mpr hr), Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        integral_Icc_eq_integral_Ioc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      exact hinner_eval s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hr) ω
    rw [complexCylindricalExp_apply, levyComplexExp_apply, hw_qv, h_cross]
    dsimp only [E, W]
    rw [cylindricalStochasticExp_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hMw_val : M_w r ω = θ * β j r ω := by
      dsimp only [M_w]; rw [min_eq_left hr, h0, sub_zero]
    rw [hMw_val]
    push_cast
    ring
  rw [hbayes v_t hvT huv, hbayes u (huv.trans hvT) le_rfl,
    ← setIntegral_congr_ae (ℱ.le u B hB) ((hZ_eq v_t hvT).mono fun _ h _ ↦ h),
    ← setIntegral_congr_ae (ℱ.le u B hB) ((hZ_eq u (huv.trans hvT)).mono fun _ h _ ↦ h)]
  exact (hZ_mart.setIntegral_eq huv hB).symm

private lemma stronglyAdapted_girsanovDrift_mode
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} (hv_prog : IsStronglyProgressiveOn ℱ T v) (j : κ) :
    StronglyAdapted ℱ
      (fun t ω ↦ β j t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e j) ∂nnvolume) := by
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ v s ω (e j)
  have hH_prog : IsStronglyProgressiveOn ℱ T H :=
    hv_prog.comp_continuous (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous
  intro r
  have hsm := (hH_prog.stronglyMeasurable_setIntegral_Icc (min_le_right r T)).mono
    (ℱ.mono (min_le_left r T))
  have heq : (fun ω ↦ ∫ s in Set.Ioc 0 (min r T), H s ω ∂nnvolume) =
      fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (min r T : ℝ≥0), H s.toNNReal ω := by
    ext ω; exact integral_Ioc_nnvolume_eq_Icc_volume (fun s ↦ H s ω)
  exact (hβ.isCylindricalPreBrownian.stronglyAdapted j r).sub (heq ▸ hsm)

private lemma setIntegral_girsanovDrift_mode_ge
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) (j : κ)
    (θ : ℝ) {u v_t : ℝ≥0} (hTu : T ≤ u) (huv : u ≤ v_t)
    {B : Set Ω} (hB : MeasurableSet[ℱ u] B) :
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ v s ω (e j)
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ β j t ω - ∫ s in Set.Ioc 0 (min t T), H s ω ∂nnvolume
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    ∫ ω in B, levyComplexExp θ W v_t ω ∂Q = ∫ ω in B, levyComplexExp θ W u ω ∂Q := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro H W E Q
  obtain ⟨hE_int, hE_mart, _⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop
  have hET_nn : 0 ≤ᵐ[P] E T :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_nonneg _ _ _ _ _
  have hWj := hβ.isCylindricalPreBrownian.isFilteredPreBrownianReal j
  have hW_sm := stronglyAdapted_girsanovDrift_mode hβ e T hMv.isStronglyProgressiveOn j
  have hadp : Adapted ℱ W := fun t ↦ (hW_sm t).measurable
  have hL_sm := hadp.stronglyAdapted_levyComplexExp θ
  let X : Ω → ℂ := fun ω ↦ (E T ω : ℂ) * levyComplexExp θ W u ω
  have hET_sm_u : StronglyMeasurable[ℱ u] (E T) :=
    (hE_mart.stronglyAdapted T).mono (ℱ.mono hTu)
  have hX_sm : StronglyMeasurable[ℱ u] X :=
    (Complex.continuous_ofReal.measurable.comp hET_sm_u.measurable).stronglyMeasurable.mul
      (hL_sm u)
  have hBX_sm : StronglyMeasurable[ℱ u] (B.indicator X) := hX_sm.indicator hB
  let D : Ω → ℝ := β j v_t - β j u
  have hDm : Measurable D :=
    ((hWj.adapted v_t).mono (ℱ.le v_t) le_rfl).sub ((hWj.adapted u).mono (ℱ.le u) le_rfl)
  let Y : Ω → ℂ := fun ω ↦
    Complex.exp (Complex.I * θ * D ω + (1 / 2 : ℂ) * θ ^ 2 * ((v_t : ℝ) - u))
  have hYm : StronglyMeasurable[.comap D inferInstance] Y :=
    (Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp (comap_measurable D)).const_mul
        (Complex.I * θ)).add_const _)).stronglyMeasurable
  have hY_meas : Measurable Y := hYm.measurable.mono hDm.comap_le le_rfl
  have hintY : ∫ ω, Y ω ∂P = 1 := by
    have hYeq : Y = fun ω ↦ Complex.exp ((1 / 2 : ℂ) * θ ^ 2 * ((v_t : ℝ) - u)) *
        Complex.exp ((θ : ℂ) * D ω * Complex.I) := by
      ext ω; simp only [Y, ← Complex.exp_add]; congr 1; ring
    rw [hYeq, integral_const_mul]
    have hcf : ∫ ω, Complex.exp ((θ : ℂ) * D ω * Complex.I) ∂P =
        charFun (gaussianReal 0 (v_t - u)) θ := by
      rw [← (hWj.hasLaw_sub_of_le huv).map_eq, charFun_apply_real,
        integral_map hDm.aemeasurable (by fun_prop)]
    rw [hcf, charFun_gaussianReal, ← Complex.exp_add]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_sub huv,
      Complex.ofReal_sub]
    convert Complex.exp_zero
    ring
  have hdiff (ω : Ω) : W v_t ω - W u ω = D ω := by
    dsimp only [W, D, Pi.sub_apply]
    rw [min_eq_right (hTu.trans huv), min_eq_right hTu]
    ring
  have hprod (ω : Ω) : E T ω • levyComplexExp θ W v_t ω = X ω * Y ω := by
    dsimp only [X, Y]
    rw [Complex.real_smul, mul_assoc]
    congr 1
    simp only [levyComplexExp_apply, ← Complex.exp_add]
    congr 1
    have := hdiff ω
    have hsub : W v_t ω = W u ω + D ω := by linarith
    rw [hsub]
    push_cast
    ring
  have hindep : IndepFun (B.indicator X) Y P := by
    have h1 := hWj.indepFun_sub huv hBX_sm.measurable
    have hf : Measurable (fun x : ℝ ↦
        Complex.exp (Complex.I * θ * x + (1 / 2 : ℂ) * θ ^ 2 * ((v_t : ℝ) - u))) :=
      Complex.continuous_exp.measurable.comp
        (((Complex.continuous_ofReal.measurable).const_mul (Complex.I * θ)).add_const _)
    exact h1.comp measurable_id hf
  have hLHS : ∫ ω in B, levyComplexExp θ W v_t ω ∂Q = ∫ ω, B.indicator X ω * Y ω ∂P := by
    rw [setIntegral_withDensity_ofReal_eq (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      (ℱ.le u B hB), ← integral_indicator (ℱ.le u B hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ B
    · dsimp only
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact hprod ω
    · simp only [Set.indicator_of_notMem hω, zero_mul]
  have hRHS : ∫ ω in B, levyComplexExp θ W u ω ∂Q = ∫ ω, B.indicator X ω ∂P := by
    rw [setIntegral_withDensity_ofReal_eq (hE_int T).aestronglyMeasurable.aemeasurable hET_nn
      (ℱ.le u B hB), ← integral_indicator (ℱ.le u B hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Complex.real_smul]
    · simp only [Set.indicator_of_notMem hω]
  rw [hLHS, hRHS, hindep.integral_fun_mul_eq_mul_integral
    ((hBX_sm.mono (ℱ.le u)).aestronglyMeasurable) hY_meas.aestronglyMeasurable,
    hintY, mul_one]

/-- **Mode-wise Girsanov Theorem for general bounded Hilbert–Schmidt integrands**: under the
tilted measure `Q = P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω))`,
each mode-wise shifted Brownian motion
`fun t ω ↦ β j t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e j) ∂nnvolume` is a continuous
filtered Brownian motion relative to `(ℱ, Q)`, with `Q ≪ P` and `P ≪ Q`. -/
theorem isBrownianReal_girsanovDrift_mode_of_hsNorm_le
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) (j : κ) :
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ v s ω (e j)
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ β j t ω - ∫ s in Set.Ioc 0 (min t T), H s ω ∂nnvolume
    let E := cylindricalStochasticExp M_v v T
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (E T ω))
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W Q ∧ IsBrownianReal W Q := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro H W E Q
  obtain ⟨hE_int, _, hE_mean, _⟩ :=
    martingale_cylindricalStochasticExp_of_hsNorm_le hβ e T hR hv_bd hMv hMv_stop
  have hET_nn : 0 ≤ᵐ[P] E T :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_nonneg _ _ _ _ _
  have hET_pos : ∀ᵐ ω ∂P, 0 < E T ω :=
    Eventually.of_forall fun ω ↦ cylindricalStochasticExp_pos _ _ _ _ _
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_withDensity_ofReal (hE_int T) hET_nn (hE_mean T)
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ Q :=
    absolutelyContinuous_withDensity_ofReal (hE_int T).aestronglyMeasurable.aemeasurable hET_pos
  have hW_sm := stronglyAdapted_girsanovDrift_mode hβ e T hMv.isStronglyProgressiveOn j
  have hadp : Adapted ℱ W := fun t ↦ (hW_sm t).measurable
  have h0 : W 0 =ᵐ[Q] 0 := hQP.ae_eq <|
    (hβ.isCylindricalPreBrownian.isPreBrownianReal j).eval_zero_ae_eq_zero.mono fun ω hω ↦ by
      simp [W, hω]
  have hQ_filt : IsFilteredPreBrownianReal ℱ W Q := by
    refine (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp h0).mpr fun θ ↦ ?_
    have hlevy_sm := hadp.stronglyAdapted_levyComplexExp θ
    have hlevy_int (u : ℝ≥0) : Integrable (levyComplexExp θ W u) Q :=
      hadp.integrable_levyComplexExp θ u
    refine ⟨hlevy_sm, fun s t hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hlevy_int t)
      (fun A _ _ ↦ (hlevy_int s).integrableOn) (fun B hB _ ↦ ?_)
      (hlevy_sm s).aestronglyMeasurable).symm
    rcases le_total t T with htT | hTt
    · exact (setIntegral_girsanovDrift_mode_on_Icc hβ e T hR hv_bd hMv hMv_stop j θ
        hst htT hB).symm
    · rcases le_total T s with hTs | hsT
      · exact (setIntegral_girsanovDrift_mode_ge hβ e T hR hv_bd hMv hMv_stop j θ
          hTs hst hB).symm
      · have hBT : MeasurableSet[ℱ T] B := ℱ.mono hsT B hB
        have h1 := setIntegral_girsanovDrift_mode_ge hβ e T hR hv_bd hMv hMv_stop j θ
          le_rfl hTt hBT
        have h2 := setIntegral_girsanovDrift_mode_on_Icc hβ e T hR hv_bd hMv hMv_stop j θ
          hsT le_rfl hB
        exact (h1.trans h2).symm
  have hH_prog : IsStronglyProgressiveOn ℱ T H :=
    hMv.isStronglyProgressiveOn.comp_continuous (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous
  have hH_bd (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) : |H s ω| ≤ R := by
    have h1 : ‖v s ω (e j)‖ ≤ (v s ω).hilbertSchmidtNorm := by
      have hsq : ‖v s ω (e j)‖ ^ 2 ≤ (v s ω).hilbertSchmidtNorm ^ 2 := by
        rw [← (hMv.isHilbertSchmidt hs ω).tsum_norm_sq_apply e]
        exact ((hMv.isHilbertSchmidt hs ω).summable_norm_sq_apply e).le_tsum j
          fun _ _ ↦ sq_nonneg _
      have h0_hs : 0 ≤ (v s ω).hilbertSchmidtNorm :=
        ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
      nlinarith [norm_nonneg (v s ω (e j))]
    exact h1.trans (hv_bd s hs ω)
  have hcont : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ W t ω) := fun ω ↦ by
    have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ H s.toNNReal ω)
        (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      (hH_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by simp [hs])
    have hint_on : IntegrableOn (fun s : ℝ ↦ H s.toNNReal ω) (Set.Icc (0 : ℝ) T) volume :=
      (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).mono' hsm_s
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact hH_bd _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
    have hprim : ContinuousOn (fun x : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) x, H s.toNNReal ω)
        (Set.Icc (0 : ℝ) T) :=
      intervalIntegral.continuousOn_primitive_Icc hint_on
    have hmin_cont : Continuous (fun t : ℝ≥0 ↦ ((min t T : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_id.min continuous_const)
    have hprim_nn : Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 (min t T), H s ω ∂nnvolume) := by
      have heq_int : (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 (min t T), H s ω ∂nnvolume) =
          fun t : ℝ≥0 ↦ ∫ s in Set.Icc (0 : ℝ) ((min t T : ℝ≥0) : ℝ), H s.toNNReal ω := by
        ext t
        exact integral_Ioc_nnvolume_eq_Icc_volume (fun s ↦ H s ω)
      rw [heq_int]
      exact hprim.comp_continuous hmin_cont fun t ↦
        ⟨(min t T).coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right t T)⟩
    exact (hβ.continuous_path j ω).sub hprim_nn
  exact ⟨hQ_prob, hQP, hPQ, hQ_filt, ⟨hQ_filt.toIsPreBrownianReal, Eventually.of_forall hcont⟩⟩


/-- Non-degenerate witness on `U := lp (fun _ : ℕ ↦ ℝ) 2` instantiating
`klDiv_cylindricalStochasticExp_le` and `isBrownianReal_girsanovDrift_mode_of_hsNorm_le` with
positive horizon `T = 1`, positive bound `R = 1`, and constant rank-one drift `e 0`. -/
private theorem witness_cylindricalGirsanovKL_l2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (T : ℝ≥0) (R : ℝ)
      (v : ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)) (M_v : ℝ≥0 → Ω → ℝ),
      0 < T ∧ 0 < R ∧ @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ β P ∧
      (∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R) ∧
      (let _ : MeasurableSpace Ω := mΩ
       let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
         separableSpace_of_hilbertBasis e
       let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω))
       IsCylindricalHSWienerIntegral ℱ P β e T v M_v ∧ (∀ t ω, M_v t ω = M_v (min t T) ω) ∧
       (∀ ω, 0 < cylindricalQuadVar v T T ω ∧ cylindricalQuadVar v T T ω ≤ R ^ 2 * (T : ℝ)) ∧
       InformationTheory.klDiv Q P =
         ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, cylindricalQuadVar v T T ω ∂Q) ∧
       InformationTheory.klDiv Q P ≤ ENNReal.ofReal ((1 / 2 : ℝ) * R ^ 2 * (T : ℝ)) ∧
       IsBrownianReal
         (fun t ω ↦ β 0 t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e 0) ∂nnvolume) Q) := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℕ
  let U := lp (fun _ : ℕ ↦ ℝ) 2
  let e : HilbertBasis ℕ ℝ U := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ U)
  let _ : TopologicalSpace.SeparableSpace U := separableSpace_of_hilbertBasis e
  let T : ℝ≥0 := 1; let R : ℝ := 1
  let v : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun _ _ ↦ (1 : ℝ) • innerSL ℝ (e 0)
  let M_v : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 : ℝ) * (β 0 (min t T) ω - β 0 0 ω)
  have hMv := isCylindricalHSWienerIntegral_const_rankOne hβ e T 0 1
  have hv_bd (s : ℝ≥0) (_ : s ≤ T) (ω : Ω) : (v s ω).hilbertSchmidtNorm ≤ R := by
    dsimp only [v, R]; rw [one_smul, hilbertSchmidtNorm_innerSL, e.orthonormal.1 0]
  have hMv_stop (t : ℝ≥0) (ω : Ω) : M_v t ω = M_v (min t T) ω := by simp [M_v]
  have hkl := klDiv_cylindricalStochasticExp_le hβ e T zero_le_one hv_bd hMv hMv_stop
  have hbm := isBrownianReal_girsanovDrift_mode_of_hsNorm_le hβ e T zero_le_one hv_bd hMv hMv_stop 0
  have hqv_eq (ω : Ω) : cylindricalQuadVar v T T ω = 1 := by
    rw [cylindricalQuadVar_apply, min_self]
    have heq : ∫ s in Set.Ioo (0 : ℝ) (T : ℝ), (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        ∫ _ in Set.Ioo (0 : ℝ) (1 : ℝ), (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [v]; rw [one_smul, hilbertSchmidtNorm_innerSL, e.orthonormal.1 0, one_pow]
    rw [heq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, mul_one]
  refine ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, T, R, v, M_v, zero_lt_one, zero_lt_one, hβ, hv_bd,
    hMv, hMv_stop, fun ω ↦ by rw [hqv_eq ω]; norm_num [R, T], hkl.2.2.1, hkl.2.2.2, hbm.2.2.2.2⟩

end RightInvertibleAndGirsanovMode

end PaperLib.ProbabilityTheory

end
