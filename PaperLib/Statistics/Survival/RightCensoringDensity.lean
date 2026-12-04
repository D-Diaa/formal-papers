/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.CompetingRisks

import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Observed-Data Joint Density Under Independent Continuous Right Censoring

Joint Radon–Nikodym density of the right-censored observable pair
`censoredObs T C ω = (min (T ω) (C ω), decide (T ω ≤ C ω))` with respect to the product reference
measure `volume.prod Measure.count` on `ℝ × Bool` when `T` and `C` are independent real random
variables admitting nonnegative Lebesgue densities `fT` and `fC`, formalized unconditionally under
standard Lean axioms.

## Main definitions

* `ProbabilityTheory.censoredObsDensity`: joint sub-density `(z, δ) ↦ fT z * SC z` if `δ = true`
  and `fC z * ST z` if `δ = false`.

## Main results

* `ProbabilityTheory.prob_tie_eq_zero_of_indepFun`: tie probability `P {ω | T ω = C ω} = 0` when
  `T` and `C` are independent and `P.map C` is atomless.
* `ProbabilityTheory.map_censoredObs_prod_singleton_true`,
  `ProbabilityTheory.map_censoredObs_prod_singleton_false`: observable sub-measure
  representations on measurable rectangles `B ×ˢ {true}` and `B ×ˢ {false}`.
* `ProbabilityTheory.map_censoredObs_eq_withDensity_censoredObsDensity`,
  `ProbabilityTheory.map_censoredObs_eq_withDensity_censoredObsDensity_of_hasLaw`: pushforward law
  `P.map (censoredObs T C) = (volume.prod Measure.count).withDensity ...`.
* `ProbabilityTheory.map_censoredObs_expMeasure`,
  `ProbabilityTheory.exists_censoredObsDensity_witness`: explicit exponential-censoring closed
  form and `Exp(1)` vs. `Exp(2)` witness.

## References

* J. D. Kalbfleisch and R. L. Prentice, *The Statistical Analysis of Failure Time Data* (2002),
  Wiley, doi:10.1002/9781118032985.
* J. P. Klein and M. L. Moeschberger, *Survival Analysis* (2003), Springer,
  doi:10.1007/b97377.
* P. K. Andersen, Ø. Borgan, R. D. Gill, and N. Keiding, *Statistical Models Based on Counting
  Processes* (1993), Springer, doi:10.1007/978-1-4612-4348-9.
* A. W. van der Vaart, *Asymptotic Statistics* (1998), Cambridge University Press,
  doi:10.1017/cbo9780511802256, ISBN 978-0-521-78450-4.

## Tags

survival analysis, right censoring, Radon-Nikodym density, exponential distribution
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Right-Censored Observed Density and Elementary Properties -/

section CensoredDensityDefs

/-- Joint observed-data density at `(z, δ) : ℝ × Bool` formed from failure density `fT`, censoring
density `fC`, and survival functions `ST` and `SC`: `fT z * SC z` on uncensored events (`δ = true`)
and `fC z * ST z` on censored events (`δ = false`). -/
@[expose] noncomputable def censoredObsDensity (fT fC ST SC : ℝ → ℝ) (p : ℝ × Bool) : ℝ :=
  if p.2 then fT p.1 * SC p.1 else fC p.1 * ST p.1

/-- Definitional expansion of `censoredObsDensity`. -/
theorem censoredObsDensity_def (fT fC ST SC : ℝ → ℝ) :
    censoredObsDensity fT fC ST SC =
      fun p ↦ if p.2 then fT p.1 * SC p.1 else fC p.1 * ST p.1 :=
  rfl

/-- Pointwise evaluation of `censoredObsDensity` at `p : ℝ × Bool`. -/
theorem censoredObsDensity_apply (fT fC ST SC : ℝ → ℝ) (p : ℝ × Bool) :
    censoredObsDensity fT fC ST SC p =
      if p.2 then fT p.1 * SC p.1 else fC p.1 * ST p.1 :=
  rfl

/-- Pointwise evaluation of `censoredObsDensity` on an uncensored observation `(z, true)`. -/
@[simp, grind =]
theorem censoredObsDensity_apply_true (fT fC ST SC : ℝ → ℝ) (z : ℝ) :
    censoredObsDensity fT fC ST SC (z, true) = fT z * SC z :=
  rfl

/-- Pointwise evaluation of `censoredObsDensity` on a censored observation `(z, false)`. -/
@[simp, grind =]
theorem censoredObsDensity_apply_false (fT fC ST SC : ℝ → ℝ) (z : ℝ) :
    censoredObsDensity fT fC ST SC (z, false) = fC z * ST z :=
  rfl

/-- `censoredObsDensity` is Borel measurable whenever `fT`, `fC`, `ST`, and `SC` are measurable. -/
@[fun_prop]
theorem measurable_censoredObsDensity {fT fC ST SC : ℝ → ℝ} (hfT : Measurable fT)
    (hfC : Measurable fC) (hST : Measurable ST) (hSC : Measurable SC) :
    Measurable (censoredObsDensity fT fC ST SC) := by
  rw [censoredObsDensity_def]
  have htrue : MeasurableSet {p : ℝ × Bool | p.2 = true} :=
    (MeasurableSet.singleton true).preimage measurable_snd
  exact Measurable.ite htrue ((hfT.comp measurable_fst).mul (hSC.comp measurable_fst))
    ((hfC.comp measurable_fst).mul (hST.comp measurable_fst))

/-- `censoredObsDensity` is a.e. measurable with respect to `volume.prod Measure.count` whenever
`fT`, `fC`, `ST`, and `SC` are Lebesgue a.e. measurable. -/
theorem aemeasurable_censoredObsDensity {fT fC ST SC : ℝ → ℝ}
    (hfT : AEMeasurable fT volume) (hfC : AEMeasurable fC volume)
    (hST : AEMeasurable ST volume) (hSC : AEMeasurable SC volume) :
    AEMeasurable (censoredObsDensity fT fC ST SC) (volume.prod Measure.count) := by
  refine ⟨censoredObsDensity (hfT.mk fT) (hfC.mk fC) (hST.mk ST) (hSC.mk SC),
    measurable_censoredObsDensity hfT.measurable_mk hfC.measurable_mk
      hST.measurable_mk hSC.measurable_mk, ?_⟩
  have hqmp : QuasiMeasurePreserving (Prod.fst : ℝ × Bool → ℝ)
      ((volume : Measure ℝ).prod (Measure.count : Measure Bool)) (volume : Measure ℝ) :=
    Measure.quasiMeasurePreserving_fst
  have hfst : ∀ᵐ p ∂((volume : Measure ℝ).prod (Measure.count : Measure Bool)),
      fT p.1 = hfT.mk fT p.1 ∧ fC p.1 = hfC.mk fC p.1 ∧
      ST p.1 = hST.mk ST p.1 ∧ SC p.1 = hSC.mk SC p.1 :=
    (hqmp.ae hfT.ae_eq_mk).and
      ((hqmp.ae hfC.ae_eq_mk).and ((hqmp.ae hST.ae_eq_mk).and (hqmp.ae hSC.ae_eq_mk)))
  filter_upwards [hfst] with ⟨z, b⟩ ⟨h1, h2, h3, h4⟩
  cases b <;> simp [h1, h2, h3, h4]

/-- Pointwise nonnegativity of `censoredObsDensity` under nonnegative component functions. -/
theorem censoredObsDensity_nonneg {fT fC ST SC : ℝ → ℝ}
    (hfT : ∀ z, 0 ≤ fT z) (hfC : ∀ z, 0 ≤ fC z)
    (hST : ∀ z, 0 ≤ ST z) (hSC : ∀ z, 0 ≤ SC z) (p : ℝ × Bool) :
    0 ≤ censoredObsDensity fT fC ST SC p := by
  rw [censoredObsDensity_apply]
  split_ifs
  · exact mul_nonneg (hfT p.1) (hSC p.1)
  · exact mul_nonneg (hfC p.1) (hST p.1)

end CensoredDensityDefs

/-! ### 2. Tie-Nullity and Sub-Measure Identities -/

section TieAndSubMeasures

/-- Under independent real random variables `T` and `C` where `P.map C` is atomless, ties occur
with probability zero: `P {ω | T ω = C ω} = 0`. -/
theorem prob_tie_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T C : Ω → ℝ} (hT : AEMeasurable T P) (hC : AEMeasurable C P)
    (hIndep : IndepFun T C P) [NullSingletonClass (P.map C)] :
    P {ω | T ω = C ω} = 0 := by
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {ω | T ω = C ω} = (fun ω ↦ (T ω, C ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hT.prodMk hC) hdiag,
    (indepFun_iff_map_prod_eq_prod_map_map hT hC).mp hIndep, Measure.prod_apply hdiag]
  simp_rw [show ∀ t : ℝ, (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {t} from
    fun t ↦ by ext c; simp [eq_comm]]
  simp [measure_singleton]

private lemma nullSingletonClass_of_eq_withDensity {f : ℝ → ℝ}
    {μ : Measure ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    NullSingletonClass μ := by
  refine ⟨fun x ↦ ?_⟩
  rw [hμ]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

private lemma setLIntegral_withDensity_ofReal_mul {f g : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_meas : Measurable g)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ x in B, ENNReal.ofReal (g x) ∂(volume.withDensity fun t ↦ ENNReal.ofReal (f t)) =
      ∫⁻ x in B, ENNReal.ofReal (f x * g x) ∂volume := by
  let f' := hf_meas.mk f
  have hwith : volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (f' t)) :=
    withDensity_congr_ae (hf_meas.ae_eq_mk.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hwith, setLIntegral_withDensity_eq_setLIntegral_mul volume
    hf_meas.measurable_mk.ennreal_ofReal hg_meas.ennreal_ofReal hB]
  refine setLIntegral_congr_fun_ae hB ?_
  filter_upwards [hf_meas.ae_eq_mk, hf_nn] with x hmk hnn _
  rw [Pi.mul_apply, ← hmk, ENNReal.ofReal_mul hnn]

/-- On uncensored rectangles `B ×ˢ {true}`, the pushforward of `censoredObs T C` under independent
continuous right censoring has Lebesgue density `fT z * survivalFun (P.map C) z`. -/
theorem map_censoredObs_prod_singleton_true {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T C : Ω → ℝ} (hT : AEMeasurable T P) (hC : AEMeasurable C P)
    (hIndep : IndepFun T C P) {fT fC : ℝ → ℝ}
    (hfT_meas : AEMeasurable fT volume) (hfT_nn : 0 ≤ᵐ[volume] fT)
    (hmapT : P.map T = volume.withDensity fun t ↦ ENNReal.ofReal (fT t))
    (hmapC : P.map C = volume.withDensity fun c ↦ ENNReal.ofReal (fC c))
    {B : Set ℝ} (hB : MeasurableSet B) :
    (P.map (censoredObs T C)) (B ×ˢ {true}) =
      ∫⁻ z in B, ENNReal.ofReal (fT z * survivalFun (P.map C) z) ∂volume := by
  have : IsProbabilityMeasure (P.map C) :=
    (Measure.isProbabilityMeasure_map_iff hC).mpr inferInstance
  have : NullSingletonClass (P.map C) := nullSingletonClass_of_eq_withDensity hmapC
  have hobs : AEMeasurable (censoredObs T C) P := aemeasurable_censoredObs hT hC
  have hrect : MeasurableSet (B ×ˢ ({true} : Set Bool)) := hB.prod (MeasurableSet.singleton true)
  let A : Set (ℝ × ℝ) := {p | p.1 ∈ B ∧ p.1 ≤ p.2}
  have hA : MeasurableSet A :=
    (hB.preimage measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
  have hpre : censoredObs T C ⁻¹' (B ×ˢ {true}) = (fun ω ↦ (T ω, C ω)) ⁻¹' A := by
    ext ω
    simp only [mem_preimage, mem_prod, mem_singleton_iff, censoredObs_apply, censoredTime_apply,
      eventIndicator_apply, decide_eq_true_eq, A, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hle⟩; exact ⟨min_eq_left hle ▸ hz, hle⟩
    · rintro ⟨ht, hle⟩; exact ⟨(min_eq_left hle).symm ▸ ht, hle⟩
  rw [Measure.map_apply_of_aemeasurable hobs hrect, hpre,
    ← Measure.map_apply_of_aemeasurable (hT.prodMk hC) hA,
    (indepFun_iff_map_prod_eq_prod_map_map hT hC).mp hIndep, Measure.prod_apply hA]
  have hinner : ∀ t : ℝ, (P.map C) (Prod.mk t ⁻¹' A) =
      B.indicator (fun t ↦ ENNReal.ofReal (survivalFun (P.map C) t)) t := fun t ↦ by
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht]
      have hsec : Prod.mk t ⁻¹' A = Set.Ici t := by ext c; simp [A, ht]
      have hunion : Set.Ici t = {t} ∪ Set.Ioi t := by
        ext c; simp [le_iff_eq_or_lt]
      have hdisj : Disjoint ({t} : Set ℝ) (Set.Ioi t) :=
        Set.disjoint_left.mpr fun c (hc1 : c = t) (hc2 : t < c) ↦ lt_irrefl t (hc1 ▸ hc2)
      rw [hsec, hunion, measure_union hdisj measurableSet_Ioi, measure_singleton, zero_add,
        ← ofReal_measureReal, ← survivalFun_eq_measureReal_Ioi]
    · rw [Set.indicator_of_notMem ht]
      have hsec : Prod.mk t ⁻¹' A = ∅ := by ext c; simp [A, ht]
      rw [hsec, measure_empty]
  simp_rw [hinner]
  rw [lintegral_indicator hB, hmapT]
  exact setLIntegral_withDensity_ofReal_mul hfT_meas hfT_nn
    (measurable_survivalFun (P.map C)) hB

/-- On censored rectangles `B ×ˢ {false}`, the pushforward of `censoredObs T C` under independent
continuous right censoring has Lebesgue density `fC z * survivalFun (P.map T) z`. -/
theorem map_censoredObs_prod_singleton_false {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T C : Ω → ℝ} (hT : AEMeasurable T P) (hC : AEMeasurable C P)
    (hIndep : IndepFun T C P) {fC : ℝ → ℝ}
    (hfC_meas : AEMeasurable fC volume) (hfC_nn : 0 ≤ᵐ[volume] fC)
    (hmapC : P.map C = volume.withDensity fun c ↦ ENNReal.ofReal (fC c))
    {B : Set ℝ} (hB : MeasurableSet B) :
    (P.map (censoredObs T C)) (B ×ˢ {false}) =
      ∫⁻ z in B, ENNReal.ofReal (fC z * survivalFun (P.map T) z) ∂volume := by
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT).mpr inferInstance
  have hobs : AEMeasurable (censoredObs T C) P := aemeasurable_censoredObs hT hC
  have hrect : MeasurableSet (B ×ˢ ({false} : Set Bool)) := hB.prod (MeasurableSet.singleton false)
  let A : Set (ℝ × ℝ) := {p | p.2 ∈ B ∧ p.2 < p.1}
  have hA : MeasurableSet A :=
    (hB.preimage measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have hpre : censoredObs T C ⁻¹' (B ×ˢ {false}) = (fun ω ↦ (T ω, C ω)) ⁻¹' A := by
    ext ω
    simp only [mem_preimage, mem_prod, mem_singleton_iff, censoredObs_apply, censoredTime_apply,
      eventIndicator_apply, decide_eq_false_iff_not, not_le, A, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hlt⟩; exact ⟨min_eq_right hlt.le ▸ hz, hlt⟩
    · rintro ⟨hc, hlt⟩; exact ⟨(min_eq_right hlt.le).symm ▸ hc, hlt⟩
  rw [Measure.map_apply_of_aemeasurable hobs hrect, hpre,
    ← Measure.map_apply_of_aemeasurable (hT.prodMk hC) hA,
    (indepFun_iff_map_prod_eq_prod_map_map hT hC).mp hIndep, Measure.prod_apply_symm hA]
  have hinner : ∀ c : ℝ, (P.map T) ((fun t ↦ (t, c)) ⁻¹' A) =
      B.indicator (fun c ↦ ENNReal.ofReal (survivalFun (P.map T) c)) c := fun c ↦ by
    by_cases hc : c ∈ B
    · rw [Set.indicator_of_mem hc]
      have hsec : (fun t ↦ (t, c)) ⁻¹' A = Set.Ioi c := by ext t; simp [A, hc]
      rw [hsec, ← ofReal_measureReal, ← survivalFun_eq_measureReal_Ioi]
    · rw [Set.indicator_of_notMem hc]
      have hsec : (fun t ↦ (t, c)) ⁻¹' A = ∅ := by ext t; simp [A, hc]
      rw [hsec, measure_empty]
  simp_rw [hinner]
  rw [lintegral_indicator hB, hmapC]
  exact setLIntegral_withDensity_ofReal_mul hfC_meas hfC_nn
    (measurable_survivalFun (P.map T)) hB

end TieAndSubMeasures

/-! ### 3. Joint Observed-Data Density Theorem -/

section JointDensityTheorem

private lemma withDensity_censoredObsDensity_prod_singleton {fT fC ST SC : ℝ → ℝ}
    (hfT_meas : AEMeasurable fT volume) (hfC_meas : AEMeasurable fC volume)
    (hST_meas : Measurable ST) (hSC_meas : Measurable SC)
    {B : Set ℝ} (hB : MeasurableSet B) (b : Bool) :
    ((volume.prod Measure.count).withDensity fun p ↦
        ENNReal.ofReal (censoredObsDensity fT fC ST SC p)) (B ×ˢ {b}) =
      ∫⁻ z in B, ENNReal.ofReal (censoredObsDensity fT fC ST SC (z, b)) ∂volume := by
  have hmeas : AEMeasurable (fun p : ℝ × Bool ↦
      ENNReal.ofReal (censoredObsDensity fT fC ST SC p))
      ((volume.prod Measure.count).restrict (B ×ˢ {b})) :=
    (aemeasurable_censoredObsDensity hfT_meas hfC_meas hST_meas.aemeasurable
      hSC_meas.aemeasurable).ennreal_ofReal.mono_ac Measure.restrict_le_self.absolutelyContinuous
  rw [withDensity_apply _ (hB.prod (MeasurableSet.singleton b)),
    setLIntegral_prod _ hmeas]
  refine setLIntegral_congr_fun hB fun z _ ↦ ?_
  rw [← lintegral_indicator (MeasurableSet.singleton b), lintegral_count]
  have hsum : ∑' d : Bool, ({b} : Set Bool).indicator
      (fun d ↦ ENNReal.ofReal (censoredObsDensity fT fC ST SC (z, d))) d =
      ENNReal.ofReal (censoredObsDensity fT fC ST SC (z, b)) := by
    rw [tsum_fintype]
    cases b <;> simp
  exact hsum

/-- **Observed-data joint density under independent continuous right censoring**: when `T` and `C`
are independent real random variables on a probability space `(Ω, P)` with nonnegative Lebesgue
densities `fT` and `fC`, the observed pair `censoredObs T C = (min T C, decide (T ≤ C))` has law
`((volume.prod Measure.count).withDensity (ENNReal.ofReal ∘ censoredObsDensity fT fC ST SC))` where
`ST = survivalFun (P.map T)` and `SC = survivalFun (P.map C)`. -/
theorem map_censoredObs_eq_withDensity_censoredObsDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T C : Ω → ℝ} (hT : AEMeasurable T P) (hC : AEMeasurable C P)
    (hIndep : IndepFun T C P) {fT fC : ℝ → ℝ}
    (hfT_meas : AEMeasurable fT volume) (hfC_meas : AEMeasurable fC volume)
    (hfT_nn : 0 ≤ᵐ[volume] fT) (hfC_nn : 0 ≤ᵐ[volume] fC)
    (hmapT : P.map T = volume.withDensity fun t ↦ ENNReal.ofReal (fT t))
    (hmapC : P.map C = volume.withDensity fun c ↦ ENNReal.ofReal (fC c)) :
    P.map (censoredObs T C) = (volume.prod Measure.count).withDensity fun p ↦
      ENNReal.ofReal (censoredObsDensity fT fC
        (survivalFun (P.map T)) (survivalFun (P.map C)) p) := by
  ext S hS
  let St : Set ℝ := (fun z : ℝ ↦ (z, true)) ⁻¹' S
  let Sf : Set ℝ := (fun z : ℝ ↦ (z, false)) ⁻¹' S
  have hSt : MeasurableSet St := hS.preimage (measurable_id.prodMk measurable_const)
  have hSf : MeasurableSet Sf := hS.preimage (measurable_id.prodMk measurable_const)
  have hS_eq : S = (St ×ˢ ({true} : Set Bool)) ∪ (Sf ×ˢ ({false} : Set Bool)) := by
    ext ⟨z, b⟩; cases b <;> simp [St, Sf]
  have hdisj : Disjoint (St ×ˢ ({true} : Set Bool)) (Sf ×ˢ ({false} : Set Bool)) :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      simp only [mem_prod, mem_singleton_iff] at h1 h2
      exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hSt_eq : (P.map (censoredObs T C)) (St ×ˢ {true}) =
      ((volume.prod Measure.count).withDensity fun p ↦ ENNReal.ofReal (censoredObsDensity fT fC
        (survivalFun (P.map T)) (survivalFun (P.map C)) p)) (St ×ˢ {true}) := by
    rw [map_censoredObs_prod_singleton_true hT hC hIndep hfT_meas hfT_nn hmapT hmapC hSt,
      withDensity_censoredObsDensity_prod_singleton hfT_meas hfC_meas
        (measurable_survivalFun _) (measurable_survivalFun _) hSt true]
    simp_rw [censoredObsDensity_apply_true]
  have hSf_eq : (P.map (censoredObs T C)) (Sf ×ˢ {false}) =
      ((volume.prod Measure.count).withDensity fun p ↦ ENNReal.ofReal (censoredObsDensity fT fC
        (survivalFun (P.map T)) (survivalFun (P.map C)) p)) (Sf ×ˢ {false}) := by
    rw [map_censoredObs_prod_singleton_false hT hC hIndep hfC_meas hfC_nn hmapC hSf,
      withDensity_censoredObsDensity_prod_singleton hfT_meas hfC_meas
        (measurable_survivalFun _) (measurable_survivalFun _) hSf false]
    simp_rw [censoredObsDensity_apply_false]
  rw [hS_eq, measure_union hdisj (hSf.prod (MeasurableSet.singleton false)),
    measure_union hdisj (hSf.prod (MeasurableSet.singleton false)), hSt_eq, hSf_eq]

/-- `HasLaw` formulation of `map_censoredObs_eq_withDensity_censoredObsDensity`. -/
theorem map_censoredObs_eq_withDensity_censoredObsDensity_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T C : Ω → ℝ} {μT μC : Measure ℝ}
    (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT fC : ℝ → ℝ} (hfT_meas : AEMeasurable fT volume) (hfC_meas : AEMeasurable fC volume)
    (hfT_nn : 0 ≤ᵐ[volume] fT) (hfC_nn : 0 ≤ᵐ[volume] fC)
    (hμT : μT = volume.withDensity fun t ↦ ENNReal.ofReal (fT t))
    (hμC : μC = volume.withDensity fun c ↦ ENNReal.ofReal (fC c)) :
    P.map (censoredObs T C) = (volume.prod Measure.count).withDensity fun p ↦
      ENNReal.ofReal (censoredObsDensity fT fC (survivalFun μT) (survivalFun μC) p) := by
  simpa only [hT.map_eq, hC.map_eq] using
    map_censoredObs_eq_withDensity_censoredObsDensity hT.aemeasurable hC.aemeasurable
      hIndep hfT_meas hfC_meas hfT_nn hfC_nn (hT.map_eq ▸ hμT) (hC.map_eq ▸ hμC)

end JointDensityTheorem

/-! ### 4. Explicit Exponential Right-Censoring Law and Witness -/

section ExponentialWitness

/-- Closed-form right-censored joint density for independent exponential lifetimes `T ~ Exp(r)`
and `C ~ Exp(s)` (`r, s > 0`): `r * exp (-(r + s) * z)` on `(z, true)` and
`s * exp (-(r + s) * z)` on `(z, false)` for `0 ≤ z` (and `0` for `z < 0`). -/
theorem map_censoredObs_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T C : Ω → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hIndep : IndepFun T C P) (hT : HasLaw T (expMeasure r) P) (hC : HasLaw C (expMeasure s) P) :
    P.map (censoredObs T C) = (volume.prod Measure.count).withDensity fun p ↦
      ENNReal.ofReal (if p.2 then if 0 ≤ p.1 then r * Real.exp (-(r + s) * p.1) else 0
        else if 0 ≤ p.1 then s * Real.exp (-(r + s) * p.1) else 0) := by
  have hμT : expMeasure r = volume.withDensity fun t ↦ ENNReal.ofReal (exponentialPDFReal r t) :=
    TauCeti.Probability.expMeasure_eq_withDensity r
  have hμC : expMeasure s = volume.withDensity fun c ↦ ENNReal.ofReal (exponentialPDFReal s c) :=
    TauCeti.Probability.expMeasure_eq_withDensity s
  rw [map_censoredObs_eq_withDensity_censoredObsDensity_of_hasLaw hIndep hT hC
    (measurable_exponentialPDFReal r).aemeasurable
    (measurable_exponentialPDFReal s).aemeasurable
    (ae_of_all _ (exponentialPDFReal_nonneg hr))
    (ae_of_all _ (exponentialPDFReal_nonneg hs)) hμT hμC]
  congr 1; ext ⟨z, b⟩
  have hf_eq : ∀ rate x : ℝ, exponentialPDFReal rate x =
      if 0 ≤ x then rate * Real.exp (-(rate * x)) else 0 := by
    intro rate x
    rw [exponentialPDFReal, gammaPDFReal]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  cases b <;> by_cases hz : 0 ≤ z
  · simp only [censoredObsDensity_apply_false, hf_eq s z,
      survivalFun_expMeasure_of_nonneg hr hz, hz, ite_true, Bool.false_eq_true, ite_false]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · simp [censoredObsDensity_apply_false, hf_eq s z, hz]
  · simp only [censoredObsDensity_apply_true, hf_eq r z,
      survivalFun_expMeasure_of_nonneg hs hz, hz, ite_true]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · simp [censoredObsDensity_apply_true, hf_eq r z, hz]

/-- Explicit non-degenerate witness of `map_censoredObs_eq_withDensity_censoredObsDensity` on
`ℝ × ℝ` with independent `T ~ Exp(1)` and `C ~ Exp(2)`: ties have probability `0` and the observed
joint density equals `exp (-3 * z)` when uncensored (`δ = true`) and `2 * exp (-3 * z)` when
censored (`δ = false`) on `z ≥ 0`. -/
theorem exists_censoredObsDensity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T C : Ω → ℝ), Measurable T ∧ Measurable C ∧ IndepFun T C P ∧
      P.map T = expMeasure 1 ∧ P.map C = expMeasure 2 ∧
      P {ω | T ω = C ω} = 0 ∧
      P.map (censoredObs T C) = (volume.prod Measure.count).withDensity fun p ↦
        ENNReal.ofReal (if p.2 then if 0 ≤ p.1 then Real.exp (-3 * p.1) else 0
          else if 0 ≤ p.1 then 2 * Real.exp (-3 * p.1) else 0) := by
  let P : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 2)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  have hT : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure 1) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hC : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure 2) P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hIndep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have htie : P {ω | ω.1 = ω.2} = 0 := by
    have : NullSingletonClass (P.map (Prod.snd : ℝ × ℝ → ℝ)) := by
      rw [hC.map_eq]; exact TauCeti.Probability.nullSingletonClass_expMeasure 2
    exact prob_tie_eq_zero_of_indepFun measurable_fst.aemeasurable
      measurable_snd.aemeasurable hIndep
  have hdens := map_censoredObs_expMeasure one_pos two_pos hIndep hT hC
  have h3 : -((1 : ℝ) + 2) = -3 := by norm_num
  simp only [one_mul, h3] at hdens
  exact ⟨ℝ × ℝ, inferInstance, P, inferInstance, Prod.fst, Prod.snd,
    measurable_fst, measurable_snd, hIndep, hT.map_eq, hC.map_eq, htie, hdens⟩

end ExponentialWitness

end ProbabilityTheory
