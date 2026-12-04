module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeGirsanov

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.Probability.Density

/-!
# Conditional Bayes Formula for Multidimensional Girsanov Measures

This module establishes the abstract and multidimensional stochastic-exponential conditional Bayes
(Kallianpur–Striebel) formulas under Girsanov change of measure on arbitrary raw filtered
probability spaces `(Ω, ℱ, P)`, under standard Lean axioms:

1. **Abstract conditional Bayes formula** (`condExp_girsanovMeasure_eq`):
   For a strictly positive `(ℱ, P)`-martingale `u ↦ Z (min u T)` on `[0, T]`, `0 ≤ t ≤ s ≤ T`, and
   an `ℱ s`-a.e. strongly measurable observable `Y` integrable under `Q = girsanovMeasure P Z T`,
   `Y * Z s` is `P`-integrable and `Q[Y | ℱ t] = P[Y * Z s | ℱ t] / Z t` holds both `P`-a.e. and
   `Q`-a.e.
2. **Stochastic-exponential increment forms**
   (`condExp_multiStochasticExpGen_girsanovMeasure_eq`,
   `condExp_multiStochasticExpGen_girsanovMeasure_eq_indicator`,
   `condExp_multiStochasticExpGen_girsanovMeasure_eq_of_ae_bdd`):
   Specializing `Z = multiStochasticExpGen hB H`, `Q[Y | ℱ t]` equals the `P`-conditional
   expectation of `Y` weighted by the exponential stochastic-integral increment over `(t, s]`,
   expressed either as a difference of local Itô integrals or via the indicator integrand
   `(Ioc t s).indicator`, with automatic integrability when `Y` is `P`-a.e. bounded.
3. **Canonical nontrivial two-dimensional witness**:
   `exists_piGluedWiener_condExp_girsanov_witness` on `Fin 2 → ℕ → C(unitInterval, ℝ)`.

## Main declarations

* `ProbabilityTheory.condExp_girsanovMeasure_eq`
* `ProbabilityTheory.condExp_multiStochasticExpGen_girsanovMeasure_eq`
* `ProbabilityTheory.condExp_multiStochasticExpGen_girsanovMeasure_eq_indicator`
* `ProbabilityTheory.condExp_multiStochasticExpGen_girsanovMeasure_eq_of_ae_bdd`
* `ProbabilityTheory.exists_piGluedWiener_condExp_girsanov_witness`
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Abstract and Stochastic-Exponential Conditional Bayes Formulas -/

section ConditionalBayes

private lemma stoppedProcess_const_eq_min {Ω β : Type*} (X : ℝ≥0 → Ω → β) (T u : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) u ω = X (min u T) ω := by
  by_cases hu : u ≤ T
  · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hu),
      min_eq_left hu]
  · have hTu : T ≤ u := (lt_of_not_ge hu).le
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hTu),
      min_eq_right hTu]; rfl

/-- **Conditional Bayes formula for `girsanovMeasure`**: if `u ↦ Z (min u T)` is a strictly
positive `(ℱ, P)`-martingale, `0 ≤ t ≤ s ≤ T`, and `Y` is `ℱ s`-a.e. strongly measurable and
integrable under `Q = girsanovMeasure P Z T`, then `Y * Z s` is `P`-integrable and
`Q[Y | ℱ t] = P[Y * Z s | ℱ t] / Z t` both `P`-a.e. and `Q`-a.e. -/
theorem condExp_girsanovMeasure_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} {T t s : ℝ≥0}
    (hZ_mart : Martingale (fun u ↦ Z (min u T)) ℱ P) (hZ_pos : ∀ u ω, 0 < Z u ω)
    (hts : t ≤ s) (hsT : s ≤ T) {Y : Ω → ℝ} (hY_sm : AEStronglyMeasurable[ℱ s] Y P)
    (hY_int : Integrable Y (girsanovMeasure P Z T)) :
    Integrable (fun ω ↦ Y ω * Z s ω) P ∧
      (girsanovMeasure P Z T)[Y | ℱ t] =ᵐ[P]
        (fun ω ↦ P[fun ω' ↦ Y ω' * Z s ω' | ℱ t] ω / Z t ω) ∧
      (girsanovMeasure P Z T)[Y | ℱ t] =ᵐ[girsanovMeasure P Z T]
        (fun ω ↦ P[fun ω' ↦ Y ω' * Z s ω' | ℱ t] ω / Z t ω) := by
  have hZT_int : Integrable (Z T) P := by simpa only [min_self] using hZ_mart.integrable T
  let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z T ω)
  have hw : AEMeasurable w P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hZT_int.aestronglyMeasurable.aemeasurable
  have : IsFiniteMeasure (P.withDensity w) :=
    isFiniteMeasure_withDensity_ofReal hZT_int.hasFiniteIntegral
  have hY_int' : Integrable Y (P.withDensity w) := by rwa [← girsanovMeasure_def]
  have htoReal : ∀ ω, (w ω).toReal = Z T ω := fun ω ↦ ENNReal.toReal_ofReal (hZ_pos T ω).le
  have hQ_div : (girsanovMeasure P Z T)[Y | ℱ t] =ᵐ[girsanovMeasure P Z T]
      fun ω ↦ P[fun ω' ↦ Z T ω' * Y ω' | ℱ t] ω / P[Z T | ℱ t] ω := by
    have h := condExp_withDensity_eq_div (ℱ.le t) hw hY_int'
    simp_rw [htoReal] at h
    rwa [← girsanovMeasure_def P Z T] at h
  have hPQ : P ≪ girsanovMeasure P Z T :=
    absolutelyContinuous_girsanovMeasure hZT_int.aestronglyMeasurable.aemeasurable
      (.of_forall (hZ_pos T))
  have hQP : girsanovMeasure P Z T ≪ P := girsanovMeasure_absolutelyContinuous P Z T
  have hZTY_int : Integrable (fun ω' ↦ Z T ω' * Y ω') P := by
    simpa only [smul_eq_mul] using
      (integrable_withDensity_ofReal_iff hZT_int.aestronglyMeasurable.aemeasurable
        (.of_forall fun ω ↦ (hZ_pos T ω).le)).mp hY_int'
  have hce_s : P[fun ω' ↦ Z T ω' * Y ω' | ℱ s] =ᵐ[P] fun ω' ↦ Y ω' * Z s ω' := by
    have hpull : P[(Z T) * Y | ℱ s] =ᵐ[P] P[Z T | ℱ s] * Y :=
      condExp_mul_of_aestronglyMeasurable_right hY_sm hZTY_int hZT_int
    have hZs : P[Z T | ℱ s] =ᵐ[P] Z s := by
      simpa only [min_self, min_eq_left hsT] using hZ_mart.condExp_ae_eq hsT
    filter_upwards [hpull, hZs] with ω hp hz
    change P[(Z T) * Y | ℱ s] ω = Y ω * Z s ω
    rw [hp, Pi.mul_apply, hz, mul_comm]
  have hYZs_int : Integrable (fun ω ↦ Y ω * Z s ω) P := integrable_condExp.congr hce_s
  have hnum : P[fun ω' ↦ Z T ω' * Y ω' | ℱ t] =ᵐ[P] P[fun ω' ↦ Y ω' * Z s ω' | ℱ t] :=
    (condExp_condExp_of_le (ℱ.mono hts) (ℱ.le s)).symm.trans (condExp_congr_ae hce_s)
  have hden : P[Z T | ℱ t] =ᵐ[P] Z t := by
    have htT : t ≤ T := hts.trans hsT
    simpa only [min_self, min_eq_left htT] using hZ_mart.condExp_ae_eq htT
  have hP_eq : (girsanovMeasure P Z T)[Y | ℱ t] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ Y ω' * Z s ω' | ℱ t] ω / Z t ω := by
    filter_upwards [hPQ.ae_eq hQ_div, hnum, hden] with ω hq hn hd
    rw [hq, hn, hd]
  exact ⟨hYZs_int, hP_eq, hQP.ae_eq hP_eq⟩

private lemma indicator_Ioc_eq_ite_sub {Ω : Type*} (G : ℝ≥0 → Ω → ℝ) {t s : ℝ≥0} (hts : t ≤ s) :
    (fun (u : ℝ≥0) ω' ↦ (Ioc t s).indicator (fun _ ↦ G u ω') u) =
      (fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then G u ω' else 0) -
        (fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then G u ω' else 0) := by
  ext u ω'
  dsimp only [Pi.sub_apply]
  by_cases hut : u ≤ t
  · rw [indicator_of_notMem (fun (h : u ∈ Ioc t s) ↦ hut.not_gt h.1),
      ite_eq_left_iff.mpr (fun h ↦ absurd (WithTop.coe_le_coe.mpr (hut.trans hts)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (WithTop.coe_le_coe.mpr hut) h), sub_self]
  · have htu : t < u := lt_of_not_ge hut
    by_cases hus : u ≤ s
    · rw [indicator_of_mem (show u ∈ Ioc t s from ⟨htu, hus⟩),
        ite_eq_left_iff.mpr (fun h ↦ absurd (WithTop.coe_le_coe.mpr hus) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd (WithTop.coe_le_coe.mp h) hut), sub_zero]
    · rw [indicator_of_notMem (fun (h : u ∈ Ioc t s) ↦ hus h.2),
        ite_eq_right_iff.mpr (fun h ↦ absurd (WithTop.coe_le_coe.mp h) hus),
        ite_eq_right_iff.mpr (fun h ↦ absurd (WithTop.coe_le_coe.mp h) hut), sub_self]

private lemma multiStochasticExpGen_div_ae_eq
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {t s : ℝ≥0} (hts : t ≤ s) :
    (fun ω ↦ multiStochasticExpGen hB H s ω * (multiStochasticExpGen hB H t ω)⁻¹) =ᵐ[P]
      (fun ω ↦ Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume)) ∧
    (fun ω ↦ Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume)) =ᵐ[P]
      multiStochasticExpGen hB (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s := by
  have := hB.isProbabilityMeasure
  have h1 : (fun ω ↦ multiStochasticExpGen hB H s ω * (multiStochasticExpGen hB H t ω)⁻¹) =ᵐ[P]
      fun ω ↦ Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) := by
    filter_upwards [ae_all_iff.mpr fun r ↦ (hH r).ae_integrableOn_sq] with ω hsq
    rw [← div_eq_mul_inv, multiStochasticExpGen_apply, multiStochasticExpGen_apply, ← Real.exp_sub]
    congr 1
    have hqv (r : ι) :
        itoQuadVar (H r) s ω - itoQuadVar (H r) t ω = ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume := by
      rw [itoQuadVar_apply, itoQuadVar_apply,
        ← Ioc_union_Ioc_eq_Ioc (zero_le (a := t)) hts,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hsq r s).mono_set (Ioc_subset_Ioc_right hts))
          ((hsq r s).mono_set (Ioc_subset_Ioc_left (zero_le (a := t))))]
      ring
    have hsum : ∑ r : ι, itoQuadVar (H r) s ω - ∑ r : ι, itoQuadVar (H r) t ω =
        ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ hqv r
    linarith
  have hind_stoch :
      multiLocalItoIntegral hB (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s =ᵐ[P]
        fun ω ↦ multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω := by
    have hcoord (r : ι) :
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s =ᵐ[P]
        fun ω ↦ (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) s ω -
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) t ω := by
      rw [indicator_Ioc_eq_ite_sub (H r) hts]
      filter_upwards [((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_sub_indist (hc r)
          ((hH r).ite_le (isStoppingTime_const ℱ s))
          ((hH r).ite_le (isStoppingTime_const ℱ t))).ae_eq_eval s,
        ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hc r)
          (hH r) (isStoppingTime_const ℱ s)).ae_eq_eval s,
        ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hc r)
          (hH r) (isStoppingTime_const ℱ t)).ae_eq_eval s] with ω hs_sub hs_s hs_t
      rw [hs_sub, Pi.sub_apply, Pi.sub_apply, hs_s, hs_t, stoppedProcess_const_eq_min, min_self,
        stoppedProcess_const_eq_min, min_eq_right hts]
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp only [multiLocalItoIntegral_apply, hω, Finset.sum_sub_distrib]
  refine ⟨h1, hind_stoch.symm.mono fun ω hω ↦ ?_⟩
  have hω' : multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω =
      multiLocalItoIntegral hB (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω := hω
  change Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
      (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) =
    multiStochasticExpGen hB (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω
  rw [multiStochasticExpGen_apply, hω']
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [itoQuadVar_apply]
  have hsq_ind : (fun u : ℝ≥0 ↦ ((Ioc t s).indicator (fun _ ↦ H r u ω) u) ^ 2) =
      (Ioc t s).indicator (fun u ↦ (H r u ω) ^ 2) := by
    ext u; by_cases hu : u ∈ Ioc t s <;> simp [hu]
  rw [hsq_ind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_left (zero_le (a := t)))]

/-- **Conditional Bayes formula for `multiStochasticExpGen` (difference form)**: under the
hypotheses of `isFilteredIndepPreBrownian_multiGirsanov`, for `0 ≤ t ≤ s ≤ T`,
`Q[Y | ℱ t]` equals the `P`-conditional expectation of `Y` weighted by the increment exponential
`exp ((multiLocalItoIntegral hB H s - multiLocalItoIntegral hB H t) - (1/2) ∑ r, ∫_{Ioc t s} H_r²)`
both `P`-a.e. and `Q`-a.e. -/
theorem condExp_multiStochasticExpGen_girsanovMeasure_eq
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T t s : ℝ≥0}
    (hZ_mart : Martingale (fun u ↦ multiStochasticExpGen hB H (min u T)) ℱ P)
    (hts : t ≤ s) (hsT : s ≤ T) {Y : Ω → ℝ}
    (hY_sm : AEStronglyMeasurable[ℱ s] Y P)
    (hY_int : Integrable Y (girsanovMeasure P (multiStochasticExpGen hB H) T))
    (hY_exp_int : Integrable (fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume)) P) :
    let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
    Q[Y | ℱ t] =ᵐ[P] P[fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) | ℱ t] ∧
    Q[Y | ℱ t] =ᵐ[Q] P[fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) | ℱ t] := by
  have := hB.isProbabilityMeasure
  let Z := multiStochasticExpGen hB H
  let Q := girsanovMeasure P Z T
  obtain ⟨hYZs_int, hbayes_P, _⟩ := condExp_girsanovMeasure_eq hZ_mart
    (multiStochasticExpGen_pos hB H) hts hsT hY_sm hY_int
  have hZt_inv_sm : StronglyMeasurable[ℱ t] (fun ω ↦ (Z t ω)⁻¹) := by
    have heq : (fun ω ↦ (Z t ω)⁻¹) =
        fun ω ↦ Real.exp (-(multiLocalItoIntegral hB H t ω -
          (1 / 2) * ∑ r : ι, itoQuadVar (H r) t ω)) := by
      ext ω; dsimp only [Z]; rw [multiStochasticExpGen_apply, Real.exp_neg]
    rw [heq]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((((hB.isStronglyPredictable_multiLocalItoIntegral H).stronglyAdapted t).sub
        ((Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
          (isStronglyPredictable_itoQuadVar (hH r).isStronglyPredictable).stronglyAdapted
            t).const_mul (1 / 2))).neg)
  have hprod_ae : ((fun ω ↦ Y ω * Z s ω) * (fun ω ↦ (Z t ω)⁻¹)) =ᵐ[P]
      fun ω ↦ Y ω * Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) :=
    (multiStochasticExpGen_div_ae_eq hB hc hH hts).1.mono fun ω hω ↦ by
      dsimp only [Pi.mul_apply, Z] at hω ⊢; rw [mul_assoc, hω]
  have hprod_int : Integrable ((fun ω ↦ Y ω * Z s ω) * (fun ω ↦ (Z t ω)⁻¹)) P :=
    hY_exp_int.congr hprod_ae.symm
  have hpull := condExp_mul_of_stronglyMeasurable_right hZt_inv_sm hprod_int hYZs_int
  have hP_eq : Q[Y | ℱ t] =ᵐ[P] P[fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) | ℱ t] := by
    filter_upwards [hbayes_P, hpull, condExp_congr_ae (m := ℱ t) hprod_ae] with ω hb hp hc_eq
    dsimp only [Pi.mul_apply] at hp
    rw [hb, div_eq_mul_inv, ← hp, hc_eq]
  exact ⟨hP_eq, (girsanovMeasure_absolutelyContinuous P Z T).ae_eq hP_eq⟩

/-- **Conditional Bayes formula for `multiStochasticExpGen` (indicator-integral form)**: equivalent
formulation of `condExp_multiStochasticExpGen_girsanovMeasure_eq` expressing the stochastic-integral
increment on `(t, s]` via `multiLocalItoIntegral hB (fun r u ω ↦ (Ioc t s).indicator ... u) s`. -/
theorem condExp_multiStochasticExpGen_girsanovMeasure_eq_indicator
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T t s : ℝ≥0}
    (hZ_mart : Martingale (fun u ↦ multiStochasticExpGen hB H (min u T)) ℱ P)
    (hts : t ≤ s) (hsT : s ≤ T) {Y : Ω → ℝ}
    (hY_sm : AEStronglyMeasurable[ℱ s] Y P)
    (hY_int : Integrable Y (girsanovMeasure P (multiStochasticExpGen hB H) T))
    (hY_exp_int : Integrable (fun ω ↦ Y ω * Real.exp (multiLocalItoIntegral hB
      (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume)) P) :
    let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
    Q[Y | ℱ t] =ᵐ[P] P[fun ω ↦ Y ω * Real.exp (multiLocalItoIntegral hB
      (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) | ℱ t] ∧
    Q[Y | ℱ t] =ᵐ[Q] P[fun ω ↦ Y ω * Real.exp (multiLocalItoIntegral hB
      (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) | ℱ t] := by
  have := hB.isProbabilityMeasure
  have hind_eq : (fun ω ↦ Y ω * Real.exp ((multiLocalItoIntegral hB H s ω -
        multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume)) =ᵐ[P]
      fun ω ↦ Y ω * Real.exp (multiLocalItoIntegral hB
        (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω -
          (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) := by
    filter_upwards [(multiStochasticExpGen_div_ae_eq hB hc hH hts).2] with ω hω
    have hω' : Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) =
      multiStochasticExpGen hB (fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u) s ω := hω
    change Y ω * Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) = _
    rw [hω', multiStochasticExpGen_apply]
    congr 1; congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [itoQuadVar_apply]
    have hsq_ind : (fun u : ℝ≥0 ↦ ((Ioc t s).indicator (fun _ ↦ H r u ω) u) ^ 2) =
        (Ioc t s).indicator (fun u ↦ (H r u ω) ^ 2) := by
      ext u; by_cases hu : u ∈ Ioc t s <;> simp [hu]
    rw [hsq_ind, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left (zero_le (a := t)))]
  obtain ⟨hP_diff, _⟩ := condExp_multiStochasticExpGen_girsanovMeasure_eq hB hc hH hZ_mart hts hsT
    hY_sm hY_int (hY_exp_int.congr hind_eq.symm)
  have hP_ind : (girsanovMeasure P (multiStochasticExpGen hB H) T)[Y | ℱ t] =ᵐ[P] _ :=
    hP_diff.trans (condExp_congr_ae hind_eq)
  exact ⟨hP_ind, (girsanovMeasure_absolutelyContinuous P _ T).ae_eq hP_ind⟩

/-- **Conditional Bayes formula for bounded observables**: when `Y` is `P`-a.e. bounded, all
integrability hypotheses of `condExp_multiStochasticExpGen_girsanovMeasure_eq` hold automatically
(even for unbounded `H ∈ LocallyBrownianIntegrable`) since `ℰ(1_{(t, s]} H • B)_s ∈ L¹(P)`. -/
theorem condExp_multiStochasticExpGen_girsanovMeasure_eq_of_ae_bdd
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω))
    (hH : ∀ r, LocallyBrownianIntegrable ℱ P (H r)) {T t s : ℝ≥0}
    (hZ_mart : Martingale (fun u ↦ multiStochasticExpGen hB H (min u T)) ℱ P)
    (hts : t ≤ s) (hsT : s ≤ T) {Y : Ω → ℝ}
    (hY_sm : AEStronglyMeasurable[ℱ s] Y P) {C : ℝ} (hY_bdd : ∀ᵐ ω ∂P, |Y ω| ≤ C) :
    let Q := girsanovMeasure P (multiStochasticExpGen hB H) T
    Q[Y | ℱ t] =ᵐ[P] P[fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) | ℱ t] ∧
    Q[Y | ℱ t] =ᵐ[Q] P[fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume) | ℱ t] := by
  have := hB.isProbabilityMeasure
  obtain ⟨_, hQP, _, _, _⟩ := hB.isFilteredIndepPreBrownian_multiGirsanov hc hH hZ_mart
  have hY_sm_mΩ : AEStronglyMeasurable Y P := hY_sm.mono (ℱ.le s)
  have hY_int : Integrable Y (girsanovMeasure P (multiStochasticExpGen hB H) T) :=
    Integrable.of_bound (hY_sm_mΩ.mono_ac hQP) C
      (hQP (hY_bdd.mono fun ω hω ↦ by rwa [Real.norm_eq_abs]))
  let H_Ioc : ι → ℝ≥0 → Ω → ℝ := fun r u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u
  have hH_Ioc (r : ι) : LocallyBrownianIntegrable ℱ P (H_Ioc r) := by
    change LocallyBrownianIntegrable ℱ P (fun u ω' ↦ (Ioc t s).indicator (fun _ ↦ H r u ω') u)
    rw [indicator_Ioc_eq_ite_sub (H r) hts]
    exact ((hH r).ite_le (isStoppingTime_const ℱ s)).sub
      ((hH r).ite_le (isStoppingTime_const ℱ t))
  have hZ_Ioc_int : Integrable (multiStochasticExpGen hB H_Ioc s) P :=
    (hB.supermartingale_multiStochasticExpGen hc hH_Ioc).integrable s
  have hdiv_eq := (multiStochasticExpGen_div_ae_eq hB hc hH hts).2
  have hexp_int : Integrable (fun ω ↦
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume)) P :=
    hZ_Ioc_int.congr hdiv_eq.symm
  have hY_exp_int : Integrable (fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H s ω - multiLocalItoIntegral hB H t ω) -
        (1 / 2) * ∑ r : ι, ∫ u in Ioc t s, (H r u ω) ^ 2 ∂nnvolume)) P :=
    (hexp_int.const_mul C).mono' (hY_sm_mΩ.mul hexp_int.aestronglyMeasurable)
      (hY_bdd.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right hω (Real.exp_pos _).le)
  exact condExp_multiStochasticExpGen_girsanovMeasure_eq hB hc hH hZ_mart hts hsT
    hY_sm hY_int hY_exp_int

end ConditionalBayes

/-! ### Section 2: Canonical Nontrivial Two-Dimensional Wiener-Space Witness -/

section ConditionalBayesWitness

/-- **Canonical `[Nontrivial]` two-dimensional Wiener-space witness for the conditional Bayes
formula**: on `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with `piGluedWienerMeasure (Fin 2)` and
constant drift `H i _ _ = ![1, -1] i` over horizon `T = 1`, for the non-constant observable
`Y ω = B 0 1 ω` and `t = 0 ≤ s = 1`, `Y` is `Q`-integrable with `∫ ω, Y ω ∂Q = 1 ≠ 0 = ∫ ω, Y ω ∂P`,
and `Q[Y | ℱ 0]` agrees `P`-a.e. and `Q`-a.e. with the Girsanov conditional Bayes formula. -/
theorem exists_piGluedWiener_condExp_girsanov_witness :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))))
      (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2))
        (piGluedWienerMeasure (Fin 2))),
      let P := piGluedWienerMeasure (Fin 2)
      let B := piGluedWienerProcess (Fin 2)
      let H : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ := fun i _ _ ↦ ![1, -1] i
      let Q := girsanovMeasure P (multiStochasticExpGen hB H) 1
      let Y : (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ := B 0 1
      Integrable Y Q ∧
      ∫ ω, Y ω ∂Q = 1 ∧ ∫ ω, Y ω ∂P = 0 ∧
      Q[Y | ℱ 0] =ᵐ[P] P[fun ω ↦ Y ω *
        Real.exp ((multiLocalItoIntegral hB H 1 ω - multiLocalItoIntegral hB H 0 ω) -
          (1 / 2) * ∑ r : Fin 2, ∫ u in Ioc (0 : ℝ≥0) 1, (H r u ω) ^ 2 ∂nnvolume) | ℱ 0] ∧
      Q[Y | ℱ 0] =ᵐ[Q] P[fun ω ↦ Y ω *
        Real.exp ((multiLocalItoIntegral hB H 1 ω - multiLocalItoIntegral hB H 0 ω) -
          (1 / 2) * ∑ r : Fin 2, ∫ u in Ioc (0 : ℝ≥0) 1, (H r u ω) ^ 2 ∂nnvolume) | ℱ 0] := by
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
  have hZ_mart := (hB.martingale_multiStochasticExpGen_of_bdd_on_Ioc hc hH 1 hbdd).2.2
  obtain ⟨hQ_prob, _, _, hBQ, _⟩ :=
    hB.isFilteredIndepPreBrownian_multiGirsanov_of_bdd_on_Ioc hc hH hbdd
  let Q := girsanovMeasure P (multiStochasticExpGen hB H) 1
  let Y : Ω → ℝ := B 0 1
  have hmean_zero {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X μ) :
      ∫ ω, X 1 ω ∂μ = 0 := by
    have hlaw := hX.hasLaw_eval 1
    have hmap := integral_map hlaw.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [← hmap, hlaw.map_eq]
    simp [integral_id_gaussianReal]
  have hB0_pre : IsPreBrownianReal (B 0) P := (isFilteredIndepPreBrownian_iff.mp hB).2.1 0
  have hBH0_pre : IsPreBrownianReal (girsanovDrift (B 0) (H 0) 1) Q :=
    (isFilteredIndepPreBrownian_iff.mp hBQ).2.1 0
  have hBH0_int : Integrable (girsanovDrift (B 0) (H 0) 1 1) Q :=
    ((hBH0_pre.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
  have hY_eq (ω : Ω) : Y ω = girsanovDrift (B 0) (H 0) 1 1 ω + 1 := by
    have hd : girsanovDrift (B 0) (H 0) 1 1 ω = B 0 1 ω - 1 := by
      rw [girsanovDrift_apply, min_self]; simp [H, Measure.real_def, nnvolume_Ioc]
    dsimp only [Y]; linarith
  have hY_int_Q : Integrable Y Q :=
    (hBH0_int.add (integrable_const 1)).congr (.of_forall fun ω ↦ (hY_eq ω).symm)
  have hY_mean_Q : ∫ ω, Y ω ∂Q = 1 := by
    simp_rw [hY_eq]
    rw [integral_add hBH0_int (integrable_const 1), hmean_zero hBH0_pre, integral_const]
    simp [Measure.real_def]
  have hY_mean_P : ∫ ω, Y ω ∂P = 0 := hmean_zero hB0_pre
  have hY_sm : AEStronglyMeasurable[ℱ 1] Y P :=
    ((hB.coord_isFilteredPreBrownianReal 0).adapted 1).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨hYZ_int, _, _⟩ := condExp_girsanovMeasure_eq hZ_mart
    (multiStochasticExpGen_pos hB H) (zero_le (a := 1)) le_rfl hY_sm hY_int_Q
  have hZ0_one : multiStochasticExpGen hB H 0 =ᵐ[P] 1 :=
    multiStochasticExpGen_zero_time_ae_eq hB hc hH
  have hexp_ae : (fun ω ↦ Y ω *
      Real.exp ((multiLocalItoIntegral hB H 1 ω - multiLocalItoIntegral hB H 0 ω) -
        (1 / 2) * ∑ r : Fin 2, ∫ u in Ioc (0 : ℝ≥0) 1, (H r u ω) ^ 2 ∂nnvolume)) =ᵐ[P]
      fun ω ↦ Y ω * multiStochasticExpGen hB H 1 ω := by
    filter_upwards [(multiStochasticExpGen_div_ae_eq hB hc hH (zero_le (a := (1 : ℝ≥0)))).1,
      hZ0_one] with ω hdiv hz0
    have hz0' : multiStochasticExpGen hB H 0 ω = 1 := hz0
    rw [← hdiv, hz0', inv_one, mul_one]
  obtain ⟨hce_P, hce_Q⟩ := condExp_multiStochasticExpGen_girsanovMeasure_eq hB hc hH hZ_mart
    (zero_le (a := 1)) le_rfl hY_sm hY_int_Q (hYZ_int.congr hexp_ae.symm)
  exact ⟨hnt, ℱ, hB, hY_int_Q, hY_mean_Q, hY_mean_P, hce_P, hce_Q⟩

end ConditionalBayesWitness

end ProbabilityTheory

end
