module

public import PaperLib.Probability.LevyProcess.AlphaStableProcess
public import PaperLib.Probability.LevyProcess.LevySupport.Basic

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# One-Sided Compensated Small-Jump Lévy Processes from Poisson Random Measures

Jump splitting of real Lévy measures and Poisson random measures, together with the adaptive
`L²`-shell construction of the canonical one-sided small-jump process on `(0, 1)`:

1. **Jump splitting**: `posLevyMeasure`, `negLevyMeasure`, `posJumpPRM`, `negJumpPRM`, and
   `canonicalPureJumpLaw`.
2. **One-sided small-jump process on `(0, 1)`**: adaptive `L²`-shell construction
   (`adaptiveShellCutoff`, `adaptiveShellBand`, `smallJumpGoodSet`, `oneSidedSmallJump`) for
   arbitrary `IsSpectrallyPositiveLevyMeasure μ`, yielding càdlàg spectrally positive paths,
   measurability, `L²` approximations, zero expectation, characteristic functions, and the Lévy
   property.

## Main definitions

* `PaperLib.ProbabilityTheory.posLevyMeasure`, `PaperLib.ProbabilityTheory.negLevyMeasure`,
  `PaperLib.ProbabilityTheory.posJumpPRM`, `PaperLib.ProbabilityTheory.negJumpPRM`,
  `PaperLib.ProbabilityTheory.canonicalPureJumpLaw`.
* `PaperLib.ProbabilityTheory.adaptiveShellCutoff`,
  `PaperLib.ProbabilityTheory.adaptiveShellBand`, `PaperLib.ProbabilityTheory.smallJumpGoodSet`,
  `PaperLib.ProbabilityTheory.oneSidedSmallJump`.

## Main results

* `PaperLib.ProbabilityTheory.isSpectrallyPositiveLevyMeasure_posLevyMeasure`,
  `PaperLib.ProbabilityTheory.isSpectrallyPositiveLevyMeasure_negLevyMeasure`,
  `PaperLib.ProbabilityTheory.indepFun_posJumpPRM_negJumpPRM`,
  `PaperLib.ProbabilityTheory.measurePreserving_posJumpPRM`,
  `PaperLib.ProbabilityTheory.measurePreserving_negJumpPRM`.
* `PaperLib.ProbabilityTheory.ae_smallJumpGoodSet`,
  `PaperLib.ProbabilityTheory.isSpectrallyPositivePath_oneSidedSmallJump`,
  `PaperLib.ProbabilityTheory.lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le`,
  `PaperLib.ProbabilityTheory.integral_oneSidedSmallJump_eq_zero`,
  `PaperLib.ProbabilityTheory.charFun_map_oneSidedSmallJump`,
  `PaperLib.ProbabilityTheory.isLevyProcess_oneSidedSmallJump`.

## References

* D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press,
  2009, DOI: `10.1017/CBO9780511809781`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: `10.1007/978-3-030-61871-1`.
* R. C. Dalang and T. Humeau, *Lévy processes and Lévy white noise as tempered distributions*,
  Ann. Probab. **45** (2017), 4389–4418, DOI: `10.1214/16-AOP1168`.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Springer,
  2003, DOI: `10.1007/978-3-662-05265-5`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability (IsPoissonRandomMeasure compoundPoissonMeasure finitePoissonLaw)
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Jump splitting of real Lévy measures and Poisson random measures -/

section JumpSplitting

/-- Positive jump intensity `ν|_{(0, ∞)}`. -/
def posLevyMeasure (ν : Measure ℝ) : Measure ℝ := ν.restrict (Ioi 0)

/-- Defining equation for `PaperLib.ProbabilityTheory.posLevyMeasure`. -/
theorem posLevyMeasure_def (ν : Measure ℝ) : posLevyMeasure ν = ν.restrict (Ioi 0) := by rfl

@[simp, grind =] theorem posLevyMeasure_apply (ν : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    posLevyMeasure ν s = ν (s ∩ Ioi 0) := by rw [posLevyMeasure_def, Measure.restrict_apply hs]

/-- Positive jump intensity reflected to `(0, ∞)`: pushforward of `ν|_{(-∞, 0)}` under `Neg.neg`.
-/
def negLevyMeasure (ν : Measure ℝ) : Measure ℝ := (ν.restrict (Iio 0)).map Neg.neg

/-- Defining equation for `PaperLib.ProbabilityTheory.negLevyMeasure`. -/
theorem negLevyMeasure_def (ν : Measure ℝ) :
    negLevyMeasure ν = (ν.restrict (Iio 0)).map Neg.neg := by rfl

@[simp, grind =] theorem negLevyMeasure_apply (ν : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    negLevyMeasure ν s = ν (Neg.neg ⁻¹' s ∩ Iio 0) := by
  rw [negLevyMeasure_def, Measure.map_apply measurable_neg hs, Measure.restrict_apply
    (measurable_neg hs)]

instance instSigmaFinitePosLevyMeasure (ν : Measure ℝ) [SigmaFinite ν] :
    SigmaFinite (posLevyMeasure ν) := by rw [posLevyMeasure_def]; infer_instance

instance instSigmaFiniteNegLevyMeasure (ν : Measure ℝ) [SigmaFinite ν] :
    SigmaFinite (negLevyMeasure ν) := by
  rw [negLevyMeasure_def]; exact ⟨⟨{
    set := fun n ↦ Neg.neg ⁻¹' spanningSets (ν.restrict (Iio 0)) n
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.map_apply measurable_neg
        (measurable_neg (measurableSet_spanningSets (ν.restrict (Iio 0)) n)), Set.preimage_preimage]
      simpa using measure_spanningSets_lt_top (ν.restrict (Iio 0)) n
    spanning := by
      ext x; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      have h := (iUnion_spanningSets (ν.restrict (Iio 0))).symm ▸ mem_univ (-x)
      simpa only [mem_iUnion, neg_neg] using h }⟩⟩

/-- `posLevyMeasure ν` is a spectrally positive Lévy measure whenever `ν` is a Lévy measure. -/
theorem isSpectrallyPositiveLevyMeasure_posLevyMeasure {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsSpectrallyPositiveLevyMeasure (posLevyMeasure ν) := by
  refine isSpectrallyPositiveLevyMeasure_iff.mpr ⟨hν.restrict (Ioi 0), ?_⟩
  rw [posLevyMeasure_apply ν measurableSet_Iic,
    show (Iic (0 : ℝ) ∩ Ioi 0) = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
      not_lt_of_ge h.1 h.2, measure_empty]

/-- `negLevyMeasure ν` is a spectrally positive Lévy measure whenever `ν` is a Lévy measure. -/
theorem isSpectrallyPositiveLevyMeasure_negLevyMeasure {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsSpectrallyPositiveLevyMeasure (negLevyMeasure ν) := by
  have hIic : negLevyMeasure ν (Iic 0) = 0 := by
    rw [negLevyMeasure_apply ν measurableSet_Iic, show Neg.neg ⁻¹' Iic (0 : ℝ) ∩ Iio 0 = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt h.2 (by simpa using h.1), measure_empty]
  refine isSpectrallyPositiveLevyMeasure_iff.mpr ⟨isLevyMeasure_iff.mpr
    ⟨measure_mono_null (singleton_subset_iff.mpr le_rfl) hIic, ?_⟩, hIic⟩
  rw [negLevyMeasure_def, lintegral_map (by fun_prop) measurable_neg]; simp only [norm_neg]
  exact (setLIntegral_le_lintegral _ _).trans_lt hν.2

/-- Positive-jump restriction of a point measure `ω : Measure (ℝ × ℝ)` to `univ ×ˢ (0, ∞)`. -/
def posJumpPRM (ω : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) := ω.restrict (univ ×ˢ Ioi 0)

/-- Defining equation for `PaperLib.ProbabilityTheory.posJumpPRM`. -/
theorem posJumpPRM_def (ω : Measure (ℝ × ℝ)) :
    posJumpPRM ω = ω.restrict (univ ×ˢ Ioi 0) := by rfl

@[fun_prop] theorem measurable_posJumpPRM : Measurable posJumpPRM :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa [posJumpPRM_def, Measure.restrict_apply hA] using
      Measure.measurable_coe (hA.inter (MeasurableSet.univ.prod measurableSet_Ioi))

/-- Reflected negative-jump point measure: pushforward of `ω|_{univ ×ˢ (-∞, 0)}` under
`(t, x) ↦ (t, -x)`. -/
def negJumpPRM (ω : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (ω.restrict (univ ×ˢ Iio 0)).map (Prod.map id Neg.neg)

/-- Defining equation for `PaperLib.ProbabilityTheory.negJumpPRM`. -/
theorem negJumpPRM_def (ω : Measure (ℝ × ℝ)) :
    negJumpPRM ω = (ω.restrict (univ ×ˢ Iio 0)).map (Prod.map id Neg.neg) := by rfl

@[fun_prop] theorem measurable_negJumpPRM : Measurable negJumpPRM := by
  exact (Measure.measurable_map _ (measurable_id.prodMap measurable_neg)).comp <|
    Measure.measurable_measure.mpr fun A hA ↦ by
      simpa [Measure.restrict_apply hA] using
        Measure.measurable_coe (hA.inter (MeasurableSet.univ.prod measurableSet_Iio))

/-- Canonical Poisson random measure law on `Measure (ℝ × ℝ)` with intensity `dt ⊗ ν`. -/
def canonicalPureJumpLaw (ν : Measure ℝ) : Measure (Measure (ℝ × ℝ)) := by
  classical exact if h : SigmaFinite ν then
    let _ := h; ((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.canonicalPureJumpLaw` under `SigmaFinite ν`.
-/
theorem canonicalPureJumpLaw_def (ν : Measure ℝ) [hν : SigmaFinite ν] :
    canonicalPureJumpLaw ν = ((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw := by
  classical simp [canonicalPureJumpLaw, hν]

instance instIsProbabilityMeasureCanonicalPureJumpLaw (ν : Measure ℝ) [SigmaFinite ν] :
    IsProbabilityMeasure (canonicalPureJumpLaw ν) := by
  rw [canonicalPureJumpLaw_def]; infer_instance

/-- Every Lévy measure `ν` makes `canonicalPureJumpLaw ν` a probability measure. -/
theorem isProbabilityMeasure_canonicalPureJumpLaw {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsProbabilityMeasure (canonicalPureJumpLaw ν) :=
  let _ := hν.sigmaFinite; instIsProbabilityMeasureCanonicalPureJumpLaw ν

private theorem isPRM_poissonLaw_prod {ν : Measure ℝ} [SigmaFinite ν] :
    IsPoissonRandomMeasure (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) id
      ((volume.restrict (Ioi (0 : ℝ))).prod ν) :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf

/-- Under `canonicalPureJumpLaw ν`, the identity map is a PRM with intensity `dt ⊗ ν`. -/
theorem isPRM_canonicalPureJumpLaw {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsPoissonRandomMeasure (canonicalPureJumpLaw ν) id
      ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
  let _ := hν.sigmaFinite; rw [canonicalPureJumpLaw_def]; exact isPRM_poissonLaw_prod

/-- Under `canonicalPureJumpLaw ν`, `posJumpPRM` is a PRM with intensity `dt ⊗ posLevyMeasure ν`.
-/
theorem isPRM_posJumpPRM {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsPoissonRandomMeasure (canonicalPureJumpLaw ν) posJumpPRM
      ((volume.restrict (Ioi (0 : ℝ))).prod (posLevyMeasure ν)) := by
  let _ := hν.sigmaFinite
  rw [show (volume.restrict (Ioi (0 : ℝ))).prod (posLevyMeasure ν) =
      ((volume.restrict (Ioi (0 : ℝ))).prod ν).restrict (univ ×ˢ Ioi 0) by
    simpa only [Measure.restrict_univ, posLevyMeasure_def] using
      (Measure.prod_restrict (μ := volume.restrict (Ioi (0 : ℝ))) (ν := ν) univ (Ioi 0))]
  exact (isPRM_canonicalPureJumpLaw hν).restrict (MeasurableSet.univ.prod measurableSet_Ioi)

/-- Under `canonicalPureJumpLaw ν`, `negJumpPRM` is a PRM with intensity `dt ⊗ negLevyMeasure ν`.
-/
theorem isPRM_negJumpPRM {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsPoissonRandomMeasure (canonicalPureJumpLaw ν) negJumpPRM
      ((volume.restrict (Ioi (0 : ℝ))).prod (negLevyMeasure ν)) := by
  let _ := hν.sigmaFinite
  have hint : Measure.map (Prod.map id Neg.neg)
      (((volume.restrict (Ioi (0 : ℝ))).prod ν).restrict (univ ×ˢ Iio 0)) =
      (volume.restrict (Ioi (0 : ℝ))).prod (negLevyMeasure ν) := by
    rw [show ((volume.restrict (Ioi (0 : ℝ))).prod ν).restrict (univ ×ˢ Iio 0) =
        (volume.restrict (Ioi (0 : ℝ))).prod (ν.restrict (Iio 0)) by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := volume.restrict (Ioi (0 : ℝ))) (ν := ν) univ (Iio 0)).symm,
      ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id, negLevyMeasure_def]
  rw [← hint]
  exact ((isPRM_canonicalPureJumpLaw hν).restrict
    (MeasurableSet.univ.prod measurableSet_Iio)).map (measurable_id.prodMap measurable_neg)

/-- `posJumpPRM` and `negJumpPRM` are independent under `canonicalPureJumpLaw ν`. -/
theorem indepFun_posJumpPRM_negJumpPRM {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IndepFun posJumpPRM negJumpPRM (canonicalPureJumpLaw ν) := by
  exact ((isPRM_canonicalPureJumpLaw hν).indepFun_restrict
    (MeasurableSet.univ.prod measurableSet_Ioi)
    (MeasurableSet.univ.prod measurableSet_Iio)
    (Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)))).comp
    measurable_id (Measure.measurable_map _ (measurable_id.prodMap measurable_neg))

/-- `posJumpPRM` is measure-preserving from `canonicalPureJumpLaw ν` to
`canonicalPureJumpLaw (posLevyMeasure ν)`. -/
theorem measurePreserving_posJumpPRM {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    MeasurePreserving posJumpPRM (canonicalPureJumpLaw ν)
      (canonicalPureJumpLaw (posLevyMeasure ν)) :=
  ⟨measurable_posJumpPRM, by simpa only [Measure.map_id] using ((isPRM_posJumpPRM hν).identDistrib
    (isPRM_canonicalPureJumpLaw (isSpectrallyPositiveLevyMeasure_posLevyMeasure hν).1)).map_eq⟩

/-- `negJumpPRM` is measure-preserving from `canonicalPureJumpLaw ν` to
`canonicalPureJumpLaw (negLevyMeasure ν)`. -/
theorem measurePreserving_negJumpPRM {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    MeasurePreserving negJumpPRM (canonicalPureJumpLaw ν)
      (canonicalPureJumpLaw (negLevyMeasure ν)) :=
  ⟨measurable_negJumpPRM, by simpa only [Measure.map_id] using ((isPRM_negJumpPRM hν).identDistrib
    (isPRM_canonicalPureJumpLaw (isSpectrallyPositiveLevyMeasure_negLevyMeasure hν).1)).map_eq⟩

end JumpSplitting

/-! ### Shared compensated PRM band helpers -/

section BandHelpers

private theorem measurable_prmLinteg' {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in A, ENNReal.ofReal p.2 ∂ω) := by
  simpa only [lintegral_indicator hA, comp_apply] using Measure.measurable_lintegral
    ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hA)

private theorem prmLinteg_ne_top_of_le' {B : Set ℝ} {t u : ℝ} (htu : t ≤ u)
    {ω : Measure (ℝ × ℝ)} (h : ∫⁻ p in Ioc (0 : ℝ) u ×ˢ B, ENNReal.ofReal p.2 ∂ω < ∞) :
    ∫⁻ p in Ioc (0 : ℝ) t ×ˢ B, ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
  ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right htu) Subset.rfl)).trans_lt h).ne

private theorem prmLinteg_Ioc_toReal_sub' {B : Set ℝ} (hB : MeasurableSet B) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {ω : Measure (ℝ × ℝ)}
    (ht_fin : ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω ≠ ∞) :
    (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal -
        (∫⁻ p in Ioc 0 s ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal =
      (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal := by
  have hadd : ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω =
      (∫⁻ p in Ioc 0 s ×ˢ B, ENNReal.ofReal p.2 ∂ω) +
        ∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω := by
    rw [show Ioc 0 t ×ˢ B = (Ioc 0 s ×ˢ B) ∪ (Ioc s t ×ˢ B) by
          rw [← union_prod, Ioc_union_Ioc_eq_Ioc hs hst],
      lintegral_union (measurableSet_Ioc.prod hB) (Set.disjoint_prod.mpr (Or.inl
        (disjoint_left.mpr fun x (h1 : x ∈ Ioc 0 s) (h2 : x ∈ Ioc s t) ↦
          not_lt_of_ge h1.2 h2.1)))]
  rw [hadd, ENNReal.toReal_add (fun h ↦ ht_fin (by rw [hadd, h, top_add]))
    (fun h ↦ ht_fin (by rw [hadd, h, add_top])), add_sub_cancel_left]

private theorem lintegral_restrict_Ioc_prod' {B : Set ℝ} (hB : MeasurableSet B) (s t : ℝ)
    (ω : Measure (ℝ × ℝ)) :
    ∫⁻ p in univ ×ˢ B, ENNReal.ofReal p.2 ∂(ω.restrict (Ioc s t ×ˢ univ)) =
      ∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hB), Set.prod_inter_prod, univ_inter,
    inter_univ]

private theorem ae_finite_prmBand' {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBint : IntegrableOn id B ν) :
    ∀ᵐ ω ∂((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal p.2 ∂ω < ∞ := by
  rw [ae_all_iff]; intro n
  refine ae_lt_top (measurable_prmLinteg' (measurableSet_Ioc.prod hB)) (ne_of_lt ?_)
  let g : ℝ × ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) n ×ˢ B).indicator (fun p ↦ ENNReal.ofReal p.2)
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp measurable_snd).indicator (measurableSet_Ioc.prod hB)
  rw [show (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal p.2 ∂ω) =
      fun ω ↦ ∫⁻ p, g p ∂ω from funext fun ω ↦ (lintegral_indicator (measurableSet_Ioc.prod hB)
        _).symm, ← Measure.lintegral_join hg.aemeasurable, Measure.join_poissonLaw,
    lintegral_indicator (measurableSet_Ioc.prod hB), ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
  rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ x) hBint
    (by filter_upwards [ae_restrict_mem hB] with x hx using (hBpos hx).le)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem hasLaw_lintegral_toReal_finitePoissonLaw' {r : ℝ≥0} {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hQ0 : Q (Iio 0) = 0) :
    HasLaw (fun ξ : Measure ℝ ↦ (∫⁻ x, ENNReal.ofReal x ∂ξ).toReal)
      (compoundPoissonMeasure r Q) (finitePoissonLaw r Q) := by
  have hm_eval : Measurable (fun ξ : Measure ℝ ↦ (∫⁻ x, ENNReal.ofReal x ∂ξ).toReal) :=
    (Measure.measurable_lintegral ENNReal.measurable_ofReal).ennreal_toReal
  have hm_sum : Measurable (fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) :=
    measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n) fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  refine ⟨hm_eval.aemeasurable, ?_⟩
  rw [TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi, Measure.map_map hm_eval hm_sum,
    Measure.map_congr (g := fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i) ?_,
    TauCeti.Probability.map_sum_range_prod_poissonMeasure]
  have hnn : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ i : ℕ, 0 ≤ x i := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval_infinitePi _ i).quasiMeasurePreserving.ae
      (by rw [ae_iff]; exact measure_mono_null (fun y hy ↦ not_le.mp hy) hQ0)
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hnn] with ⟨n, x⟩ hx
  have hsum : ∫⁻ y, ENNReal.ofReal y ∂(∑ i ∈ Finset.range n, Measure.dirac (x i)) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (x i) := by
    classical induction Finset.range n using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure,
        lintegral_dirac' _ ENNReal.measurable_ofReal, ih]
  simp only [comp_apply, hsum, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hx i)

private theorem hasLaw_prmJumpSum_Ioc' {ν : Measure ℝ} [SigmaFinite ν] {B : Set ℝ}
    (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞) {s t : ℝ} (hs : 0 ≤ s) :
    HasLaw (fun ω : Measure (ℝ × ℝ) ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal)
      (compoundPoissonMeasure (((ENNReal.ofReal (t - s) • ν.restrict B) univ).toNNReal)
        (ProbabilityTheory.cond (ENNReal.ofReal (t - s) • ν.restrict B) univ))
      (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod ν
  let A := Ioc s t ×ˢ B; let μ := ENNReal.ofReal (t - s) • ν.restrict B
  have hmap_int : (Λ.restrict A).map Prod.snd = μ := by
    ext U hU; rw [Measure.map_apply measurable_snd hU, Measure.restrict_apply (measurable_snd hU),
      show Prod.snd ⁻¹' U ∩ A = Ioc s t ×ˢ (U ∩ B) by ext ⟨a, b⟩; simp [A]; tauto,
      Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
      Real.volume_Ioc, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hU]
  have hμfin : μ univ < ∞ := by
    simpa [μ, FunLike.coe_smul] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  have hPRM_snd : IsPoissonRandomMeasure Λ.poissonLaw (fun ω ↦ (ω.restrict A).map Prod.snd) μ :=
    hmap_int ▸ (isPRM_poissonLaw_prod.restrict (measurableSet_Ioc.prod hB)).map measurable_snd
  rw [show (fun ω : Measure (ℝ × ℝ) ↦ (∫⁻ p in A, ENNReal.ofReal p.2 ∂ω).toReal) =
      (fun ξ ↦ (∫⁻ x, ENNReal.ofReal x ∂ξ).toReal) ∘ (fun ω ↦ (ω.restrict A).map Prod.snd) from
    funext fun ω ↦ by simp [A, lintegral_map ENNReal.measurable_ofReal measurable_snd]]
  by_cases hμ0 : μ univ = 0
  · rw [hμ0, ENNReal.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero]
    have h0 := hPRM_snd.hasLaw MeasurableSet.univ (by simp [hμ0])
    rw [hμ0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at h0
    exact hasLaw_dirac_of_ae_eq (((ae_map_iff h0.aemeasurable (measurableSet_singleton 0)).mp
      (by rw [h0.map_eq]; simp)).mono fun ω hω ↦ by simp [Measure.measure_univ_eq_zero.mp hω])
  · have : IsFiniteMeasure μ := ⟨hμfin⟩
    have : IsProbabilityMeasure (ProbabilityTheory.cond μ univ) := cond_isProbabilityMeasure hμ0
    have hPRM_fin : IsPoissonRandomMeasure
        (finitePoissonLaw (μ univ).toNNReal (ProbabilityTheory.cond μ univ)) id μ := by
      have hsmul : ((μ univ).toNNReal : ℝ≥0∞) • ProbabilityTheory.cond μ univ = μ := by
        rw [ProbabilityTheory.cond, Measure.restrict_univ, smul_smul, ENNReal.coe_toNNReal hμfin.ne,
          ENNReal.mul_inv_cancel hμ0 hμfin.ne, one_smul]
      simpa only [hsmul] using TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
        measurable_id (fun _ hf ↦ TauCeti.Probability.laplaceFunctional_finitePoissonLaw
          (μ univ).toNNReal (ProbabilityTheory.cond μ univ) hf)
    have hcond0 : ProbabilityTheory.cond μ univ (Iio 0) = 0 := by
      rw [ProbabilityTheory.cond_apply MeasurableSet.univ, univ_inter]
      have hemp : Iio (0 : ℝ) ∩ B = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦ not_lt_of_ge h1.le (hBpos h2)
      simp [μ, Measure.restrict_apply measurableSet_Iio, hemp]
    exact ((hPRM_snd.identDistrib hPRM_fin).symm.comp
      (Measure.measurable_lintegral ENNReal.measurable_ofReal).ennreal_toReal).hasLaw
      (hasLaw_lintegral_toReal_finitePoissonLaw' hcond0)

private theorem charFun_map_prmCompBand_Ioc {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞)
    (hBint : IntegrableOn id B ν) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u : ℝ) :
    charFun ((((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw).map
        (fun ω : Measure (ℝ × ℝ) ↦
          (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal -
            (t - s) * ∫ x in B, x ∂ν)) u =
      Complex.exp ((t - s : ℝ) * ∫ x in B,
        (Complex.exp ((u * x : ℝ) * Complex.I) - 1 - ((u * x : ℝ) : ℂ) * Complex.I) ∂ν) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw
  let J : Measure (ℝ × ℝ) → ℝ := fun ω ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal
  let c : ℝ := (t - s) * ∫ x in B, x ∂ν; let μ := ENNReal.ofReal (t - s) • ν.restrict B
  have : IsFiniteMeasure μ :=
    ⟨by simpa [μ, FunLike.coe_smul] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin⟩
  have hJm : Measurable J := (measurable_prmLinteg' (measurableSet_Ioc.prod hB)).ennreal_toReal
  have hJcf : charFun (P.map J) u =
      Complex.exp ((t - s : ℝ) * ∫ x in B, (Complex.exp ((u * x : ℝ) * Complex.I) - 1) ∂ν) := by
    rw [(hasLaw_prmJumpSum_Ioc' hB hBpos hBfin hs).map_eq,
      TauCeti.Probability.charFun_compoundPoissonMeasure_cond μ u]
    congr 1; simp only [μ, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hst),
      Complex.real_smul, Real.inner_apply]
    congr 1; exact setIntegral_congr_fun hB fun x _ ↦ by rw [mul_comm x u]
  have h1 : charFun (P.map (fun ω ↦ J ω - c)) u =
      Complex.exp (-(u * c : ℝ) * Complex.I) * charFun (P.map J) u := by
    have hJc : AEMeasurable (fun ω ↦ J ω - c) P := (hJm.sub measurable_const).aemeasurable
    rw [charFun_apply_real, integral_map hJc (by fun_prop),
      charFun_apply_real, integral_map hJm.aemeasurable (by fun_prop), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1; simp [J, c]; ring)
  rw [h1, hJcf, ← Complex.exp_add]; congr 1
  have : IsFiniteMeasure (ν.restrict B) := ⟨by simpa using hBfin⟩
  have hi1 : IntegrableOn (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I) - 1) B ν :=
    Integrable.mono' (integrable_const (2 : ℝ)) (by fun_prop) (ae_of_all _ fun x ↦
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
  have hid_u : Integrable (fun x : ℝ ↦ u * x) (ν.restrict B) := hBint.const_mul u
  have hi2 : IntegrableOn (fun x : ℝ ↦ ((u * x : ℝ) : ℂ) * Complex.I) B ν :=
    (Complex.ofRealCLM.integrable_comp hid_u).mul_const Complex.I
  have hcr := Complex.ofRealCLM.integral_comp_comm hid_u; dsimp [Complex.ofRealCLM] at hcr; symm
  rw [integral_sub hi1 hi2, integral_mul_const, hcr, integral_const_mul, Complex.ofReal_mul]
  simp only [c, Complex.ofReal_mul, Complex.ofReal_sub]; ring

private theorem prmCompBand_moments' {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞)
    (hBint : IntegrableOn id B ν) (hBsq : IntegrableOn (fun x : ℝ ↦ x ^ 2) B ν)
    {t : ℝ} (ht : 0 ≤ t) :
    (Integrable (prmCompBand ν B t) (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) ∧
      ∫ ω, prmCompBand ν B t ω ∂(((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) = 0) ∧
      (MemLp (prmCompBand ν B t) 2 (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) ∧
        ∫ ω, (prmCompBand ν B t ω) ^ 2 ∂(((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) =
          t * ∫ x in B, x ^ 2 ∂ν) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw
  let J : Measure (ℝ × ℝ) → ℝ := fun ω ↦ (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal
  let μ := ENNReal.ofReal t • ν.restrict B
  have hμfin : μ univ < ∞ := by
    simpa [μ, FunLike.coe_smul] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  have : IsFiniteMeasure μ := ⟨hμfin⟩
  have hlaw := by simpa only [sub_zero] using hasLaw_prmJumpSum_Ioc' hB hBpos hBfin le_rfl (t := t)
  have hμ_int (g : ℝ → ℝ) : ∫ x, g x ∂μ = t * ∫ x in B, g x ∂ν := by
    simp [μ, integral_smul_measure, ENNReal.toReal_ofReal ht, smul_eq_mul]
  have hJ_mom : (Integrable J P ∧ ∫ ω, J ω ∂P = t * ∫ x in B, x ∂ν) ∧
      (MemLp J 2 P ∧ variance J P = t * ∫ x in B, x ^ 2 ∂ν) := by
    by_cases hμ0 : μ univ = 0
    · have hlaw0 : HasLaw J (Measure.dirac 0) P := by simpa [J, P, μ, hμ0] using hlaw
      have hd1 : Integrable id (P.map J) := hlaw0.map_eq ▸ integrable_dirac (by simp)
      have hd2 : MemLp id 2 (P.map J) := by
        rw [hlaw0.map_eq, memLp_two_iff_integrable_sq aestronglyMeasurable_id]
        exact integrable_dirac (by simp)
      exact ⟨⟨(integrable_map_measure hd1.aestronglyMeasurable hlaw0.aemeasurable).mp hd1, by
          rw [hlaw0.integral_eq, integral_dirac, ← hμ_int (fun x ↦ x)]
          simp [Measure.measure_univ_eq_zero.mp hμ0]⟩,
        ⟨(memLp_map_measure_iff hd2.aestronglyMeasurable hlaw0.aemeasurable).mp hd2, by
          rw [hlaw0.variance_eq, variance_dirac, ← hμ_int (fun x ↦ x ^ 2)]
          simp [Measure.measure_univ_eq_zero.mp hμ0]⟩⟩
    · have : IsProbabilityMeasure (ProbabilityTheory.cond μ univ) := cond_isProbabilityMeasure hμ0
      have hcond_sc (g : ℝ → ℝ) : ((μ univ).toNNReal : ℝ) *
            ∫ x, g x ∂ProbabilityTheory.cond μ univ = t * ∫ x in B, g x ∂ν := by
        rw [ENNReal.coe_toNNReal_eq_toReal, ProbabilityTheory.cond, Measure.restrict_univ,
          integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hμ0, hμfin.ne⟩), one_mul, hμ_int]
      have hcond1 : Integrable id (ProbabilityTheory.cond μ univ) := by
        rw [ProbabilityTheory.cond, Measure.restrict_univ]
        exact (hBint.smul_measure ENNReal.ofReal_ne_top).smul_measure (ENNReal.inv_ne_top.mpr hμ0)
      have hcond2 : MemLp id 2 (ProbabilityTheory.cond μ univ) := by
        rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, ProbabilityTheory.cond,
          Measure.restrict_univ]
        exact (hBsq.smul_measure ENNReal.ofReal_ne_top).smul_measure (ENNReal.inv_ne_top.mpr hμ0)
      have hm1 := hlaw.map_eq ▸ TauCeti.Probability.integrable_id_compoundPoissonMeasure hcond1 _
      have hm2 := hlaw.map_eq ▸ TauCeti.Probability.memLp_two_id_compoundPoissonMeasure hcond2 _
      exact ⟨⟨(integrable_map_measure hm1.aestronglyMeasurable hlaw.aemeasurable).mp hm1, by
          rw [TauCeti.Probability.integral_of_hasLaw_compoundPoissonMeasure hcond1 hlaw,
            smul_eq_mul]; exact hcond_sc (fun x ↦ x)⟩,
        ⟨(memLp_map_measure_iff hm2.aestronglyMeasurable hlaw.aemeasurable).mp hm2, by
          rw [TauCeti.Probability.variance_of_hasLaw_compoundPoissonMeasure hlaw]
          exact hcond_sc (fun x ↦ x ^ 2)⟩⟩
  have hcb : prmCompBand ν B t = J - fun _ ↦ t * ∫ x in B, x ∂ν :=
    funext fun ω ↦ by simp [prmCompBand_def, ht, J]
  refine ⟨⟨hcb ▸ hJ_mom.1.1.sub (integrable_const _), by
    rw [hcb]; simpa [hJ_mom.1.2, integral_const, probReal_univ] using
      integral_sub hJ_mom.1.1 (integrable_const (t * ∫ x in B, x ∂ν))⟩,
    ⟨hcb ▸ hJ_mom.2.1.sub (memLp_const _), ?_⟩⟩
  rw [show (fun ω ↦ (prmCompBand ν B t ω) ^ 2) = fun ω ↦ (J ω - ∫ x, J x ∂P) ^ 2 from
    funext fun ω ↦ by simp [prmCompBand_def, ht, P, J, hJ_mom.1.2],
    ← variance_eq_integral hJ_mom.2.1.aemeasurable]; exact hJ_mom.2.2

private theorem tendstoUniformlyOn_isSpectrallyPositivePath' {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, IsSpectrallyPositivePath (f n))
    (hunif : ∀ N : ℕ, TendstoUniformlyOn f g atTop (Icc (0 : ℝ) N)) :
    IsSpectrallyPositivePath g := by
  have hrc : ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 ↦ g (s : ℝ)) (Ioi t) t := by
    intro t; obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (hunif N) (ε / 3) (by linarith)).exists
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hf n).1.isRightContinuous t) (ε / 3) (by linarith)
    refine ⟨min δ ((N : ℝ) - t), lt_min hδ (sub_pos.mpr hN), fun s (hs : t < s) hdist ↦ ?_⟩
    have hsN : (s : ℝ) ≤ N := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))] at hdist
      linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
    linarith [hn s ⟨s.2, hsN⟩, hn t ⟨t.2, hN.le⟩, hδ_lt hs (hdist.trans_le (min_le_left _ _)),
      dist_triangle (g s) (f n s) (g t), dist_triangle (f n s) (f n t) (g t),
      dist_comm (f n t) (g t)]
  have hll : ∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto g (𝓝[<] t) (𝓝 L) ∧ L ≤ g t := by
    intro t ht; obtain ⟨N, hN⟩ := exists_nat_ge t
    have hcauchy : CauchySeq (fun n ↦ pathLeftLim (f n) t) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif N) (ε / 4) (by linarith))
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hIoo : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (0 : ℝ) t := Ioo_mem_nhdsLT ht
      obtain ⟨s, hsIoo, hsm, hsn⟩ := (hIoo.and (((tendsto_pathLeftLim (hf m).1 ht).eventually
        (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))).and ((tendsto_pathLeftLim (hf n).1
        ht).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))))).exists
      linarith [hM m hm s ⟨hsIoo.1.le, hsIoo.2.le.trans hN⟩,
        hM n hn s ⟨hsIoo.1.le, hsIoo.2.le.trans hN⟩,
        dist_triangle (pathLeftLim (f m) t) (f m s) (pathLeftLim (f n) t),
        dist_triangle (f m s) (g s) (pathLeftLim (f n) t),
        dist_triangle (g s) (f n s) (pathLeftLim (f n) t),
        dist_comm (pathLeftLim (f m) t) (f m s), dist_comm (f m s) (g s)]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, ?_, le_of_tendsto_of_tendsto hL ((hunif N).tendsto_at ⟨ht.le, hN⟩)
      (.of_forall fun n ↦ (hf n).2 ht)⟩
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hunif N) (ε / 3) (by linarith)).and
      (hL.eventually (Metric.ball_mem_nhds L (by linarith : 0 < ε / 3)))).exists
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_pathLeftLim (hf n).1 ht) (ε / 3) (by linarith)
    refine ⟨min δ t, lt_min hδ ht, fun s (hs : s < t) hdist ↦ ?_⟩
    have hs0 : 0 ≤ s := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs)] at hdist
      linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
    linarith [hn1 s ⟨hs0, hs.le.trans hN⟩, hδ_lt hs (hdist.trans_le (min_le_left _ _)),
      dist_triangle (g s) (f n s) L, dist_triangle (f n s) (pathLeftLim (f n) t) L]
  refine ⟨⟨hrc, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
    · exact ⟨g 0, by rw [nhdsWithin, show Iio (0 : ℝ≥0) = ∅ by ext s; simp]; simp⟩
    · obtain ⟨L, hL, -⟩ := hll (t : ℝ) ht
      exact ⟨L, hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (NNReal.continuous_coe.tendsto t |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hs ↦ NNReal.coe_lt_coe.mpr hs))⟩
  · obtain ⟨L, hL, hLle⟩ := hll t ht; rwa [pathLeftLim_eq_of_tendsto ht hL]

end BandHelpers

/-! ### Part 2: One-sided small-jump process on `(0, 1)` -/

section OneSidedSmallJump

private lemma exists_small_cutoff_sq {μ : Measure ℝ} (hμ : IsSpectrallyPositiveLevyMeasure μ)
    {prev : ℝ} (hprev : 0 < prev) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ prev / 2 ∧ ∫ x in Ioc (0 : ℝ) a, x ^ 2 ∂μ ≤ δ := by
  have hsq1 : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc (0 : ℝ) 1) μ :=
    (IsLevyMeasure.integrableOn_sq_abs_le hμ.1 1).mono_set fun x hx ↦ by
      simpa [abs_of_pos hx.1] using hx.2
  let r (n : ℕ) : ℝ := min (prev / 2) ((2 : ℝ)⁻¹ ^ (n + 1))
  have hr_pos (n : ℕ) : 0 < r n := lt_min (by positivity) (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n ↦ (hr_pos n).le)
    (fun n ↦ min_le_right _ _)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))
  have hdom : Tendsto (fun n : ℕ ↦ ∫ x, (Ioc (0 : ℝ) (r n)).indicator (fun y ↦ y ^ 2) x ∂μ)
      atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (Ioc (0 : ℝ) 1).indicator (fun y : ℝ ↦ y ^ 2) x)
      (fun n ↦ (continuous_pow 2).aestronglyMeasurable.indicator measurableSet_Ioc)
      (hsq1.integrable_indicator measurableSet_Ioc)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact indicator_le_indicator_of_subset (Ioc_subset_Ioc_right
          ((min_le_right (prev / 2) _).trans (pow_le_one₀ (by positivity) (by norm_num))))
          (fun _ ↦ sq_nonneg _) x)
      (ae_of_all _ fun x ↦ by
        by_cases hx : 0 < x
        · obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_lim.eventually (Iio_mem_nhds hx))
          exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦
            (indicator_of_notMem (fun (h : x ∈ Ioc (0 : ℝ) (r n)) ↦
              not_lt_of_ge h.2 (hN n hn)) _).symm⟩)
        · exact tendsto_const_nhds.congr' (.of_forall fun n ↦
            (indicator_of_notMem (fun (h : x ∈ Ioc (0 : ℝ) (r n)) ↦ hx h.1) _).symm))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdom.eventually (Iic_mem_nhds hδ))
  exact ⟨r N, hr_pos N, min_le_left _ _, by
    simpa only [integral_indicator measurableSet_Ioc] using hN N le_rfl⟩

/-- Adaptive shell cutoffs `1 = a₀ > a₁ > ... > 0` for a real measure `μ`, satisfying
`a_{m+1} ≤ a_m / 2` and `∫_{(0, a_{m+1}]} x² dμ ≤ 8^{-(m+1)}` whenever `μ` is a spectrally
positive Lévy measure. -/
def adaptiveShellCutoff (μ : Measure ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => by
    classical
    exact if h : ∃ a : ℝ, 0 < a ∧ a ≤ adaptiveShellCutoff μ m / 2 ∧
        ∫ x in Ioc (0 : ℝ) a, x ^ 2 ∂μ ≤ (8 : ℝ)⁻¹ ^ (m + 1) then
      Classical.choose h else adaptiveShellCutoff μ m / 2

@[simp, grind =]
theorem adaptiveShellCutoff_zero (μ : Measure ℝ) : adaptiveShellCutoff μ 0 = 1 := by rfl

/-- Step recurrence for `PaperLib.ProbabilityTheory.adaptiveShellCutoff`. -/
theorem adaptiveShellCutoff_succ (μ : Measure ℝ) (m : ℕ) :
    adaptiveShellCutoff μ (m + 1) = by
      classical
      exact if h : ∃ a : ℝ, 0 < a ∧ a ≤ adaptiveShellCutoff μ m / 2 ∧
          ∫ x in Ioc (0 : ℝ) a, x ^ 2 ∂μ ≤ (8 : ℝ)⁻¹ ^ (m + 1) then
        Classical.choose h else adaptiveShellCutoff μ m / 2 := by rfl

/-- Every adaptive shell cutoff is strictly positive. -/
theorem adaptiveShellCutoff_pos (μ : Measure ℝ) (k : ℕ) : 0 < adaptiveShellCutoff μ k := by
  classical
  induction k with
  | zero => simp
  | succ m ih =>
    rw [adaptiveShellCutoff_succ]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · positivity

/-- Each adaptive shell cutoff is at most half of the previous cutoff. -/
theorem adaptiveShellCutoff_succ_le_half (μ : Measure ℝ) (m : ℕ) :
    adaptiveShellCutoff μ (m + 1) ≤ adaptiveShellCutoff μ m / 2 := by
  classical rw [adaptiveShellCutoff_succ]; split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · exact le_rfl

/-- The adaptive shell cutoffs are strictly decreasing. -/
theorem adaptiveShellCutoff_strictAnti (μ : Measure ℝ) : StrictAnti (adaptiveShellCutoff μ) :=
  strictAnti_nat_of_succ_lt fun m ↦
    (adaptiveShellCutoff_succ_le_half μ m).trans_lt (half_lt_self (adaptiveShellCutoff_pos μ m))

/-- Upper bound `adaptiveShellCutoff μ k ≤ 2^{-k}` for all `k`. -/
theorem adaptiveShellCutoff_le_half_pow (μ : Measure ℝ) (k : ℕ) :
    adaptiveShellCutoff μ k ≤ (2 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    refine (adaptiveShellCutoff_succ_le_half μ m).trans ?_
    rw [pow_succ, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right ih (by positivity)

/-- Every adaptive shell cutoff lies in `(0, 1]`. -/
theorem adaptiveShellCutoff_le_one (μ : Measure ℝ) (k : ℕ) : adaptiveShellCutoff μ k ≤ 1 :=
  (adaptiveShellCutoff_le_half_pow μ k).trans (pow_le_one₀ (by positivity) (by norm_num))

/-- The adaptive shell cutoffs converge to `0`. -/
theorem tendsto_adaptiveShellCutoff_zero (μ : Measure ℝ) :
    Tendsto (adaptiveShellCutoff μ) atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (adaptiveShellCutoff_pos μ k).le) (adaptiveShellCutoff_le_half_pow μ)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

/-- For a spectrally positive Lévy measure `μ`, the quadratic mass on `(0, a_{m+1}]` is at most
`8^{-(m+1)}`. -/
theorem integral_sq_Ioc_adaptiveShellCutoff_le {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) (m : ℕ) :
    ∫ x in Ioc (0 : ℝ) (adaptiveShellCutoff μ (m + 1)), x ^ 2 ∂μ ≤ (8 : ℝ)⁻¹ ^ (m + 1) := by
  classical
  have hex := exists_small_cutoff_sq hμ (adaptiveShellCutoff_pos μ m)
    (by positivity : (0 : ℝ) < (8 : ℝ)⁻¹ ^ (m + 1))
  simp only [adaptiveShellCutoff_succ, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2.2

/-- The `k`-th adaptive small-jump band `[a_{k+1}, a_k) ⊆ (0, 1)`. -/
def adaptiveShellBand (μ : Measure ℝ) (k : ℕ) : Set ℝ :=
  Ico (adaptiveShellCutoff μ (k + 1)) (adaptiveShellCutoff μ k)

/-- Defining equation for `PaperLib.ProbabilityTheory.adaptiveShellBand`. -/
theorem adaptiveShellBand_def (μ : Measure ℝ) (k : ℕ) :
    adaptiveShellBand μ k = Ico (adaptiveShellCutoff μ (k + 1)) (adaptiveShellCutoff μ k) := by rfl

private theorem measurableSet_adaptiveShellBand (μ : Measure ℝ) (k : ℕ) :
    MeasurableSet (adaptiveShellBand μ k) := measurableSet_Ico

private theorem adaptiveShellBand_subset_Ioo (μ : Measure ℝ) (k : ℕ) :
    adaptiveShellBand μ k ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨(adaptiveShellCutoff_pos μ (k + 1)).trans_le hx.1,
    hx.2.trans_le (adaptiveShellCutoff_le_one μ k)⟩

private theorem adaptiveShellBand_subset_Ioc_cutoff (μ : Measure ℝ) (k : ℕ) :
    adaptiveShellBand μ k ⊆ Ioc (0 : ℝ) (adaptiveShellCutoff μ k) := fun _ hx ↦
  ⟨(adaptiveShellCutoff_pos μ (k + 1)).trans_le hx.1, hx.2.le⟩

/-- Finite mass of a spectrally positive Lévy measure away from zero. -/
theorem measure_lt_top_of_subset_Ici {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {B : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hB : B ⊆ Ici r) : μ B < ∞ :=
  (measure_mono fun x hx ↦ show r / 2 < |x| by
    rw [abs_of_pos (hr.trans_le (hB hx))]; linarith [show r ≤ x from hB hx]).trans_lt
      (IsLevyMeasure.measure_abs_gt_lt_top hμ.1 (half_pos hr))

/-- First-moment integrability on bounded subsets of `[r, 1)` with `0 < r`. -/
theorem integrableOn_id_of_subset_Ico_one {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {B : Set ℝ} (hB : MeasurableSet B)
    {r : ℝ} (hr : 0 < r) (hBsub : B ⊆ Ico r 1) : IntegrableOn id B μ := by
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by simpa using measure_lt_top_of_subset_Ici hμ hr fun x hx ↦ (hBsub hx).1⟩
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_restrict_mem hB] with x hx
  dsimp only [id_eq]; rw [Real.norm_eq_abs, abs_of_pos (hr.trans_le (hBsub hx).1)]
  exact (hBsub hx).2.le

/-- Second-moment integrability on subsets of `(0, 1]`. -/
theorem integrableOn_sq_of_subset_Ioc {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {B : Set ℝ} (hB : B ⊆ Ioc 0 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2) B μ :=
  (IsLevyMeasure.integrableOn_sq_abs_le hμ.1 1).mono_set fun x hx ↦ by
    simpa [abs_of_pos (hB hx).1] using (hB hx).2

private theorem integral_sq_adaptiveShellBand_le {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) (m : ℕ) :
    ∫ x in adaptiveShellBand μ (m + 1), x ^ 2 ∂μ ≤ (8 : ℝ)⁻¹ ^ (m + 1) :=
  (setIntegral_mono_set
    (integrableOn_sq_of_subset_Ioc hμ (Ioc_subset_Ioc_right (adaptiveShellCutoff_le_one μ (m + 1))))
    (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (adaptiveShellBand_subset_Ioc_cutoff μ (m + 1)))).trans
    (integral_sq_Ioc_adaptiveShellCutoff_le hμ m)

/-- Full-measure Borel event on which every adaptive small-jump shell is locally finite and
satisfies the uniform geometric Borel–Cantelli envelope on compact time intervals `[0, N]`. -/
def smallJumpGoodSet (μ : Measure ℝ) : Set (Measure (ℝ × ℝ)) :=
  {ω | (∀ k N : ℕ,
      ∫⁻ p in Ioc (0 : ℝ) N ×ˢ adaptiveShellBand μ k, ENNReal.ofReal p.2 ∂ω < ∞) ∧
    (∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
      |prmCompBand μ (adaptiveShellBand μ k) q ω| ≤ (2 : ℝ)⁻¹ ^ k)}

/-- Defining equation for `PaperLib.ProbabilityTheory.smallJumpGoodSet`. -/
theorem smallJumpGoodSet_def (μ : Measure ℝ) :
    smallJumpGoodSet μ = {ω | (∀ k N : ℕ,
        ∫⁻ p in Ioc (0 : ℝ) N ×ˢ adaptiveShellBand μ k, ENNReal.ofReal p.2 ∂ω < ∞) ∧
      (∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
        |prmCompBand μ (adaptiveShellBand μ k) q ω| ≤ (2 : ℝ)⁻¹ ^ k)} := by rfl

/-- `smallJumpGoodSet μ` is measurable in `Measure (ℝ × ℝ)`. -/
theorem measurableSet_smallJumpGoodSet (μ : Measure ℝ) : MeasurableSet (smallJumpGoodSet μ) := by
  have h1 : MeasurableSet {ω : Measure (ℝ × ℝ) | ∀ k N : ℕ,
      ∫⁻ p in Ioc (0 : ℝ) N ×ˢ adaptiveShellBand μ k, ENNReal.ofReal p.2 ∂ω < ∞} := by
    simp only [ofPred_forall]
    exact .iInter fun k ↦ .iInter fun N ↦ measurableSet_lt
      (measurable_prmLinteg' (measurableSet_Ioc.prod (measurableSet_adaptiveShellBand μ k)))
      measurable_const
  have h2 : MeasurableSet {ω : Measure (ℝ × ℝ) | ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ,
      (q : ℝ) ∈ Icc (0 : ℝ) N →
        |prmCompBand μ (adaptiveShellBand μ k) q ω| ≤ (2 : ℝ)⁻¹ ^ k} := by
    simp only [ofPred_forall, ofPred_exists]
    exact .iInter fun N ↦ .iUnion fun K ↦ .iInter fun k ↦ .iInter fun _ ↦ .iInter fun q ↦
      .iInter fun _ ↦ measurableSet_le (continuous_abs.measurable.comp
        (measurable_prmCompBand (measurableSet_adaptiveShellBand μ k) q)) measurable_const
  exact h1.inter h2

private theorem prmCompBand_restrict_Ioo {μ : Measure ℝ} {B : Set ℝ}
    (hBm : MeasurableSet B) (hB : B ⊆ Ioo 0 1) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    prmCompBand μ B t (ω.restrict (univ ×ˢ Ioo 0 1)) = prmCompBand μ B t ω := by
  simp only [prmCompBand_def]
  split_ifs with ht
  · congr 2
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod hBm), Set.prod_inter_prod, inter_univ,
      inter_eq_self_of_subset_left hB]
  · rfl

private theorem mem_smallJumpGoodSet_restrict_Ioo_iff (μ : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    ω.restrict (univ ×ˢ Ioo 0 1) ∈ smallJumpGoodSet μ ↔ ω ∈ smallJumpGoodSet μ := by
  have heq (k : ℕ) (t : ℝ) :
      ∫⁻ p in Ioc 0 t ×ˢ adaptiveShellBand μ k, ENNReal.ofReal p.2
          ∂(ω.restrict (univ ×ˢ Ioo 0 1)) =
        ∫⁻ p in Ioc 0 t ×ˢ adaptiveShellBand μ k, ENNReal.ofReal p.2 ∂ω := by
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod (measurableSet_adaptiveShellBand μ k)),
      Set.prod_inter_prod, inter_univ,
      inter_eq_self_of_subset_left (adaptiveShellBand_subset_Ioo μ k)]
  simp only [smallJumpGoodSet_def, mem_ofPred_eq, heq,
    prmCompBand_restrict_Ioo (measurableSet_adaptiveShellBand μ _)
      (adaptiveShellBand_subset_Ioo μ _)]

/-- `smallJumpGoodSet μ` has full measure under `canonicalPureJumpLaw μ` whenever `μ` is a
spectrally positive Lévy measure. -/
theorem ae_smallJumpGoodSet {μ : Measure ℝ} (hμ : IsSpectrallyPositiveLevyMeasure μ) :
    ∀ᵐ ω ∂canonicalPureJumpLaw μ, ω ∈ smallJumpGoodSet μ := by
  let _ := hμ.1.sigmaFinite
  rw [canonicalPureJumpLaw_def]
  have h1 := ae_all_iff.mpr fun k ↦
    ae_finite_prmBand' (ν := μ) (measurableSet_adaptiveShellBand μ k)
      (fun _ hx ↦ (adaptiveShellBand_subset_Ioo μ k hx).1)
      (integrableOn_id_of_subset_Ico_one hμ (measurableSet_adaptiveShellBand μ k)
        (adaptiveShellCutoff_pos μ (k + 1)) (Ico_subset_Ico_right (adaptiveShellCutoff_le_one μ k)))
  have h2 : ∀ᵐ ω ∂((volume.restrict (Ioi (0 : ℝ))).prod μ).poissonLaw,
      ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
        |prmCompBand μ (adaptiveShellBand μ k) q ω| ≤ (2 : ℝ)⁻¹ ^ k := by
    rw [ae_all_iff]; intro N
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod μ).poissonLaw
    let E (k : ℕ) : Set (Measure (ℝ × ℝ)) := {ω | ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N ∧
      (2 : ℝ)⁻¹ ^ k < |prmCompBand μ (adaptiveShellBand μ k) q ω|}
    let C : ℝ := max 1 (N : ℝ)
    have hterm (k : ℕ) : P (E k) ≤ ENNReal.ofReal (C * (2 : ℝ)⁻¹ ^ k) := by
      cases k with
      | zero =>
        refine (prob_le_one (μ := P)).trans ?_
        simp [C]
      | succ m =>
        have hdoob := doob_prmCompBand (ν := μ) (B := adaptiveShellBand μ (m + 1))
          (measurableSet_adaptiveShellBand μ (m + 1))
          (fun _ hx ↦ (adaptiveShellBand_subset_Ioo μ (m + 1) hx).1)
          (measure_lt_top_of_subset_Ici hμ (adaptiveShellCutoff_pos μ (m + 2)) fun _ hx ↦ hx.1)
          (integrableOn_id_of_subset_Ico_one hμ (measurableSet_adaptiveShellBand μ (m + 1))
            (adaptiveShellCutoff_pos μ (m + 2))
            (Ico_subset_Ico_right (adaptiveShellCutoff_le_one μ (m + 1))))
          (integrableOn_sq_of_subset_Ioc hμ
            (fun _ hx ↦ Ioo_subset_Ioc_self (adaptiveShellBand_subset_Ioo μ (m + 1) hx)))
          (N : ℝ≥0) (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1))
        refine (measure_mono fun ω hω ↦ by
          rcases hω with ⟨q, hq, hgt⟩; exact ⟨⟨(q : ℝ), hq.1⟩, hq.2, hgt⟩).trans
          (hdoob.trans (ENNReal.ofReal_le_ofReal ?_))
        have hnum : (N : ℝ) * ∫ x in adaptiveShellBand μ (m + 1), x ^ 2 ∂μ ≤
            C * (8 : ℝ)⁻¹ ^ (m + 1) :=
          mul_le_mul (le_max_right 1 (N : ℝ)) (integral_sq_adaptiveShellBand_le hμ m)
            (setIntegral_nonneg (measurableSet_adaptiveShellBand μ (m + 1)) fun _ _ ↦ sq_nonneg _)
            (by positivity : 0 ≤ C)
        refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq ?_
        rw [mul_div_assoc, ← pow_mul, mul_comm (m + 1) 2, pow_mul,
          show ((2 : ℝ)⁻¹ ^ 2) = (4 : ℝ)⁻¹ by norm_num, ← div_pow,
          show (8 : ℝ)⁻¹ / (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
    have hsum_ne : ∑' k, P (E k) ≠ ∞ := by
      refine ne_of_lt ((tsum_le_tsum hterm).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C)]
      exact ENNReal.ofReal_lt_top
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ limsup E atTop by
      rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using
        measure_limsup_atTop_eq_zero hsum_ne] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
    obtain ⟨K, hK⟩ := hω
    exact ⟨K, fun k hk q hq ↦ not_lt.mp fun hgt ↦ hK k hk ⟨q, hq, hgt⟩⟩
  filter_upwards [h1, h2] with ω hω1 hω2; exact ⟨hω1, hω2⟩

/-- Canonical one-sided small-jump process on `(0, 1)` for a spectrally positive Lévy measure `μ`,
constructed by summing the compensated adaptive shell processes on `smallJumpGoodSet μ`. -/
def oneSidedSmallJump (μ : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ := by
  classical
  exact if IsSpectrallyPositiveLevyMeasure μ ∧ 0 ≤ t then
    (smallJumpGoodSet μ).indicator
      (fun ω ↦ ∑' k : ℕ, prmCompBand μ (adaptiveShellBand μ k) t ω) ω
  else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.oneSidedSmallJump`. -/
theorem oneSidedSmallJump_def (μ : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    oneSidedSmallJump μ t ω = by
      classical
      exact if IsSpectrallyPositiveLevyMeasure μ ∧ 0 ≤ t then
        (smallJumpGoodSet μ).indicator
          (fun ω ↦ ∑' k : ℕ, prmCompBand μ (adaptiveShellBand μ k) t ω) ω
      else 0 := by rfl

@[simp, grind =]
theorem oneSidedSmallJump_zero (μ : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    oneSidedSmallJump μ 0 ω = 0 := by
  classical rw [oneSidedSmallJump_def]; split_ifs with h
  · by_cases hω : ω ∈ smallJumpGoodSet μ <;> simp [hω]
  · rfl

/-- `oneSidedSmallJump μ t ω` factors identically through the small-jump restriction
`ω.restrict (univ ×ˢ Ioo 0 1)`. -/
theorem oneSidedSmallJump_restrict_Ioo (μ : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    oneSidedSmallJump μ t (ω.restrict (univ ×ˢ Ioo 0 1)) = oneSidedSmallJump μ t ω := by
  classical
  rw [oneSidedSmallJump_def, oneSidedSmallJump_def]; split_ifs with h
  · by_cases hω : ω ∈ smallJumpGoodSet μ
    · have hω' := (mem_smallJumpGoodSet_restrict_Ioo_iff μ ω).mpr hω
      rw [indicator_of_mem hω', indicator_of_mem hω]
      exact tsum_congr fun k ↦ prmCompBand_restrict_Ioo
        (measurableSet_adaptiveShellBand μ k) (adaptiveShellBand_subset_Ioo μ k) t ω
    · have hω' : ω.restrict (univ ×ˢ Ioo 0 1) ∉ smallJumpGoodSet μ :=
        fun hc ↦ hω ((mem_smallJumpGoodSet_restrict_Ioo_iff μ ω).mp hc)
      rw [indicator_of_notMem hω', indicator_of_notMem hω]
  · rfl

private theorem abs_prmCompBand_le_half_pow_of_good {μ : Measure ℝ}
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ smallJumpGoodSet μ) (N : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) N,
      |prmCompBand μ (adaptiveShellBand μ k) t ω| ≤ (2 : ℝ)⁻¹ ^ k := by
  obtain ⟨K, hK⟩ := hω.2 N
  refine ⟨K, fun k hk t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | htlt
  · simpa using hK k hk (N : ℚ) ⟨by positivity, by simp⟩
  · by_contra hgt; push Not at hgt; let tt : ℝ≥0 := ⟨t, ht.1⟩
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((prmCompBand_isSpectrallyPositivePath_of_finite (ν := μ)
        (measurableSet_adaptiveShellBand μ k) (hω.1 k)).1.isRightContinuous tt)
      (|prmCompBand μ (adaptiveShellBand μ k) t ω| - (2 : ℝ)⁻¹ ^ k) (sub_pos.mpr hgt)
    obtain ⟨q, hqt, hqlt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hδ) htlt)
    have hqN : (q : ℝ) ∈ Icc (0 : ℝ) N := ⟨ht.1.trans hqt.le, (hqlt.trans_le (min_le_right _ _)).le⟩
    let qt : ℝ≥0 := ⟨(q : ℝ), hqN.1⟩
    have hval := hδ_lt (NNReal.coe_lt_coe.mp (show (tt : ℝ) < (qt : ℝ) from hqt))
      (by rw [NNReal.dist_eq, show (qt : ℝ) = (q : ℝ) from rfl, show (tt : ℝ) = t from rfl,
            abs_of_pos (sub_pos.mpr hqt)]; linarith [hqlt.trans_le (min_le_left _ _)])
    simp only [Real.dist_eq, show (qt : ℝ) = (q : ℝ) from rfl, show (tt : ℝ) = t from rfl] at hval
    rw [abs_sub_comm] at hval
    linarith [hK k hk q hqN, abs_sub_abs_le_abs_sub (prmCompBand μ (adaptiveShellBand μ k) t ω)
      (prmCompBand μ (adaptiveShellBand μ k) q ω)]

private theorem summable_prmCompBand_adaptive_of_good {μ : Measure ℝ}
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ smallJumpGoodSet μ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ ↦ prmCompBand μ (adaptiveShellBand μ k) t ω) := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨K, hK⟩ := abs_prmCompBand_le_half_pow_of_good hω N
  refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one (by positivity)
    (by norm_num) : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop K] with k hk using hK k hk t ⟨ht, hN⟩

private theorem lintegral_Ico_cutoff_lt_top_of_good {μ : Measure ℝ}
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ smallJumpGoodSet μ) (n N : ℕ) :
    ∫⁻ p in Ioc (0 : ℝ) N ×ˢ Ico (adaptiveShellCutoff μ n) 1, ENNReal.ofReal p.2 ∂ω < ∞ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hdisj : Disjoint (adaptiveShellBand μ m) (Ico (adaptiveShellCutoff μ m) 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    rw [show Ico (adaptiveShellCutoff μ (m + 1)) 1 =
        adaptiveShellBand μ m ∪ Ico (adaptiveShellCutoff μ m) 1 by
      rw [adaptiveShellBand_def, Ico_union_Ico_eq_Ico
        (adaptiveShellCutoff_strictAnti μ (Nat.lt_succ_self m)).le
        (adaptiveShellCutoff_le_one μ m)],
      prod_union, lintegral_union (measurableSet_Ioc.prod measurableSet_Ico)
        (Set.disjoint_prod.mpr (Or.inr hdisj))]
    exact ENNReal.add_lt_top.mpr ⟨hω.1 m N, ih⟩

private theorem prmCompBand_Ico_cutoff_eq_sum {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {ω : Measure (ℝ × ℝ)} (hω : ω ∈ smallJumpGoodSet μ)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    prmCompBand μ (Ico (adaptiveShellCutoff μ n) 1) t ω =
      ∑ k ∈ Finset.range n, prmCompBand μ (adaptiveShellBand μ k) t ω := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  induction n with
  | zero => simp [prmCompBand_def]
  | succ m ih =>
    have hdisj : Disjoint (adaptiveShellBand μ m) (Ico (adaptiveShellCutoff μ m) 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hset : Ico (adaptiveShellCutoff μ (m + 1)) 1 =
        adaptiveShellBand μ m ∪ Ico (adaptiveShellCutoff μ m) 1 := by
      rw [adaptiveShellBand_def, Ico_union_Ico_eq_Ico
        (adaptiveShellCutoff_strictAnti μ (Nat.lt_succ_self m)).le
        (adaptiveShellCutoff_le_one μ m)]
    have hlin : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ Ico (adaptiveShellCutoff μ (m + 1)) 1,
          ENNReal.ofReal p.2 ∂ω = (∫⁻ p in Ioc 0 t ×ˢ adaptiveShellBand μ m,
            ENNReal.ofReal p.2 ∂ω) +
          ∫⁻ p in Ioc 0 t ×ˢ Ico (adaptiveShellCutoff μ m) 1, ENNReal.ofReal p.2 ∂ω := by
      rw [hset, prod_union, lintegral_union (measurableSet_Ioc.prod measurableSet_Ico)
        (Set.disjoint_prod.mpr (Or.inr hdisj))]
    have hint : ∫ x in Ico (adaptiveShellCutoff μ (m + 1)) 1, x ∂μ =
        (∫ x in adaptiveShellBand μ m, x ∂μ) +
          ∫ x in Ico (adaptiveShellCutoff μ m) 1, x ∂μ := by
      rw [hset]
      exact setIntegral_union hdisj measurableSet_Ico
        (integrableOn_id_of_subset_Ico_one hμ (measurableSet_adaptiveShellBand μ m)
          (adaptiveShellCutoff_pos μ (m + 1))
          (Ico_subset_Ico_right (adaptiveShellCutoff_le_one μ m)))
        (integrableOn_id_of_subset_Ico_one hμ measurableSet_Ico
          (adaptiveShellCutoff_pos μ m) Subset.rfl)
    rw [Finset.sum_range_succ, ← ih]
    simp only [prmCompBand_def, ht, ↓reduceIte, hlin,
      ENNReal.toReal_add (prmLinteg_ne_top_of_le' hN (hω.1 m N))
        (prmLinteg_ne_top_of_le' hN (lintegral_Ico_cutoff_lt_top_of_good hω m N)), hint]
    ring

private theorem tendstoUniformlyOn_prmCompBand_oneSidedSmallJump {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {ω : Measure (ℝ × ℝ)} (hω : ω ∈ smallJumpGoodSet μ)
    (N : ℕ) :
    TendstoUniformlyOn (fun n t ↦ prmCompBand μ (Ico (adaptiveShellCutoff μ n) 1) t ω)
      (oneSidedSmallJump μ · ω) atTop (Icc (0 : ℝ) N) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨K, hK⟩ := abs_prmCompBand_le_half_pow_of_good hω N
  have hsum_half : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have htail : Tendsto (fun n : ℕ ↦ ∑' k, (2 : ℝ)⁻¹ ^ (n + k)) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∑' k, (2 : ℝ)⁻¹ ^ (n + k)) =
        (∑' k, (2 : ℝ)⁻¹ ^ k) - ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ k := by
      have h1 := hsum_half.sum_add_tsum_nat_add n
      have h2 : (∑' k, (2 : ℝ)⁻¹ ^ (n + k)) = ∑' k, (2 : ℝ)⁻¹ ^ (k + n) :=
        tsum_congr fun k ↦ by rw [add_comm]
      linarith
    simp_rw [heq]
    have ht0 := (tendsto_const_nhds (x := ∑' k, (2 : ℝ)⁻¹ ^ k)).sub
      hsum_half.hasSum.tendsto_sum_nat
    simp_rw [inv_pow] at ht0
    simpa [sub_self] using ht0
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htail.eventually (Iio_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (max K M)] with n hn t ht
  classical
  rw [prmCompBand_Ico_cutoff_eq_sum hμ hω ht.1 n, oneSidedSmallJump_def,
    ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hμ, ht.1⟩ hc), indicator_of_mem hω]
  let z (k : ℕ) := prmCompBand μ (adaptiveShellBand μ k) t ω
  have hs : Summable z := summable_prmCompBand_adaptive_of_good hω ht.1
  have hsplit := hs.sum_add_tsum_nat_add n
  have hcomm : (∑' k, z (n + k)) = ∑' k, z (k + n) := tsum_congr fun k ↦ by rw [add_comm]
  rw [Real.dist_eq, show (∑' k, z k) - ∑ k ∈ Finset.range n, z k = ∑' k, z (n + k) by linarith]
  have hsn := hs.comp_injective (add_right_injective n)
  exact ((norm_tsum_le_tsum_norm hsn.norm).trans (hsn.norm.tsum_le_tsum (fun k ↦
    hK (n + k) ((le_max_left K M).trans hn |>.trans (Nat.le_add_right n k)) t ht)
    (hsum_half.comp_injective (add_right_injective n)))).trans_lt
    (hM n ((le_max_right K M).trans hn))

/-- Every path of `oneSidedSmallJump μ` is spectrally positive (in particular càdlàg). -/
theorem isSpectrallyPositivePath_oneSidedSmallJump (μ : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    IsSpectrallyPositivePath (oneSidedSmallJump μ · ω) := by
  by_cases h : IsSpectrallyPositiveLevyMeasure μ ∧ ω ∈ smallJumpGoodSet μ
  · exact tendstoUniformlyOn_isSpectrallyPositivePath' (fun n ↦
      prmCompBand_isSpectrallyPositivePath_of_finite measurableSet_Ico
        (lintegral_Ico_cutoff_lt_top_of_good h.2 n))
      (tendstoUniformlyOn_prmCompBand_oneSidedSmallJump h.1 h.2)
  · rw [show (oneSidedSmallJump μ · ω) = fun _ ↦ 0 from funext fun t ↦ by
      classical rw [oneSidedSmallJump_def]
      split_ifs with ht
      · exact indicator_of_notMem (fun hω ↦ h ⟨ht.1, hω⟩) _
      · rfl]
    exact ⟨IsCadlag.const, fun t ht ↦ by rw [pathLeftLim_eq_of_tendsto ht tendsto_const_nhds]⟩

/-- Every path of `oneSidedSmallJump μ` is càdlàg on `[0, ∞)`. -/
theorem isCadlag_oneSidedSmallJump (μ : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    IsCadlag (fun t : ℝ≥0 ↦ oneSidedSmallJump μ (t : ℝ) ω) :=
  (isSpectrallyPositivePath_oneSidedSmallJump μ ω).1

/-- Pointwise measurability of `oneSidedSmallJump μ t`. -/
@[fun_prop]
theorem measurable_oneSidedSmallJump (μ : Measure ℝ) (t : ℝ) :
    Measurable (oneSidedSmallJump μ t) := by
  classical
  by_cases h : IsSpectrallyPositiveLevyMeasure μ ∧ 0 ≤ t
  · rw [show oneSidedSmallJump μ t = (smallJumpGoodSet μ).indicator
        (fun ω ↦ limUnder atTop fun n ↦ prmCompBand μ (Ico (adaptiveShellCutoff μ n) 1) t ω) from
      funext fun ω ↦ by
        by_cases hω : ω ∈ smallJumpGoodSet μ
        · rw [indicator_of_mem hω]
          obtain ⟨N, hN⟩ := exists_nat_ge t
          exact ((tendstoUniformlyOn_prmCompBand_oneSidedSmallJump h.1 hω N).tendsto_at
            ⟨h.2, hN⟩).limUnder_eq.symm
        · simp [oneSidedSmallJump_def, h, hω]]
    exact (StronglyMeasurable.limUnder fun n ↦ (measurable_prmCompBand measurableSet_Ico
      t).stronglyMeasurable).measurable.indicator (measurableSet_smallJumpGoodSet μ)
  · rw [show oneSidedSmallJump μ t = fun _ ↦ 0 from funext fun ω ↦ by
      rw [oneSidedSmallJump_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]]
    exact measurable_const

private theorem lintegral_enorm_sq_prmCompBand_sub_le {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {B₁ B₂ : Set ℝ}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hB₁sub : B₁ ⊆ Ico r₁ 1) (hB₂sub : B₂ ⊆ B₁) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (prmCompBand μ B₁ t ω - prmCompBand μ B₂ t ω) ^ 2 ∂canonicalPureJumpLaw μ =
      t * ∫ x in B₁ \ B₂, x ^ 2 ∂μ := by
  let _ := hμ.1.sigmaFinite
  let P := canonicalPureJumpLaw μ
  let C := B₁ \ B₂
  have hCm : MeasurableSet C := hB₁.diff hB₂
  have hCsub : C ⊆ Ico r₁ 1 := sdiff_subset.trans hB₁sub
  have hae_fin := ae_finite_prmBand' (ν := μ) hB₁ (fun _ hx ↦ hr₁.trans_le (hB₁sub hx).1)
    (integrableOn_id_of_subset_Ico_one hμ hB₁ hr₁ hB₁sub)
  rw [← canonicalPureJumpLaw_def] at hae_fin
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hae_sub : (fun ω ↦ prmCompBand μ B₁ t ω - prmCompBand μ B₂ t ω) =ᵐ[P]
      prmCompBand μ C t := by
    filter_upwards [hae_fin] with ω hω
    have hfinB₂ : ∫⁻ p in Ioc 0 t ×ˢ B₂, ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
      ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hN) hB₂sub)).trans_lt (hω N)).ne
    have hfinC : ∫⁻ p in Ioc 0 t ×ˢ C, ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
      ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hN) sdiff_subset)).trans_lt
        (hω N)).ne
    have hlin : ∫⁻ p in Ioc 0 t ×ˢ B₁, ENNReal.ofReal p.2 ∂ω =
        (∫⁻ p in Ioc 0 t ×ˢ B₂, ENNReal.ofReal p.2 ∂ω) +
          ∫⁻ p in Ioc 0 t ×ˢ C, ENNReal.ofReal p.2 ∂ω := by
      rw [show B₁ = B₂ ∪ C from (union_sdiff_cancel hB₂sub).symm, prod_union,
        lintegral_union (measurableSet_Ioc.prod hCm)
          (Set.disjoint_prod.mpr (Or.inr disjoint_sdiff_self_right))]
    have hint : ∫ x in B₁, x ∂μ = (∫ x in B₂, x ∂μ) + ∫ x in C, x ∂μ := by
      rw [show B₁ = B₂ ∪ C from (union_sdiff_cancel hB₂sub).symm]
      exact setIntegral_union disjoint_sdiff_self_right hCm
        (integrableOn_id_of_subset_Ico_one hμ hB₂ hr₁ (hB₂sub.trans hB₁sub))
        (integrableOn_id_of_subset_Ico_one hμ hCm hr₁ hCsub)
    simp only [prmCompBand_def, ht, ↓reduceIte, hlin, ENNReal.toReal_add hfinB₂ hfinC, hint]
    ring
  have hm := prmCompBand_moments' (ν := μ) hCm (fun _ hx ↦ hr₁.trans_le (hCsub hx).1)
    (measure_lt_top_of_subset_Ici hμ hr₁ fun _ hx ↦ (hCsub hx).1)
    (integrableOn_id_of_subset_Ico_one hμ hCm hr₁ hCsub)
    (integrableOn_sq_of_subset_Ioc hμ fun _ hx ↦ ⟨hr₁.trans_le (hCsub hx).1, (hCsub hx).2.le⟩) ht
  simp only [← canonicalPureJumpLaw_def] at hm
  exact (integral_congr_ae (hae_sub.mono fun ω hω ↦ congrArg (· ^ 2) hω)).trans hm.2.2

/-- `L²` approximation of `oneSidedSmallJump μ t` by finite-band compensated sums
`prmCompBand μ (Ico ε 1) t`. -/
theorem lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∫⁻ ω, ‖oneSidedSmallJump μ t ω - prmCompBand μ (Ico ε 1) t ω‖ₑ ^ 2
        ∂canonicalPureJumpLaw μ ≤
      ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) ε, x ^ 2 ∂μ) := by
  let _ := hμ.1.sigmaFinite
  let P := canonicalPureJumpLaw μ
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hμ.1
  let B (n : ℕ) : Set ℝ := Ico (adaptiveShellCutoff μ n) 1
  have hBm (n : ℕ) : MeasurableSet (B n) := measurableSet_Ico
  have hε_sq : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioo (0 : ℝ) ε) μ :=
    (IsLevyMeasure.integrableOn_sq_abs_le hμ.1 ε).mono_set fun x hx ↦ by
      simpa [abs_of_pos hx.1] using hx.2.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_adaptiveShellCutoff_zero μ).eventually
    (Iic_mem_nhds hε))
  have hbound (n : ℕ) (hn : N ≤ n) :
      ∫⁻ ω, ‖prmCompBand μ (B n) t ω - prmCompBand μ (Ico ε 1) t ω‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) ε, x ^ 2 ∂μ) := by
    have hsub : Ico ε 1 ⊆ B n := by
      rcases le_total 1 ε with h1ε | _
      · rw [Ico_eq_empty (not_lt.mpr h1ε)]; exact empty_subset _
      · exact Ico_subset_Ico_left (hN n hn)
    have hsq_eq := lintegral_enorm_sq_prmCompBand_sub_le hμ (hBm n) measurableSet_Ico
      (adaptiveShellCutoff_pos μ n) Subset.rfl hsub ht
    have hm1 := (prmCompBand_moments' (ν := μ) (hBm n)
      (fun _ hx ↦ (adaptiveShellCutoff_pos μ n).trans_le hx.1)
      (measure_lt_top_of_subset_Ici hμ (adaptiveShellCutoff_pos μ n) fun _ hx ↦ hx.1)
      (integrableOn_id_of_subset_Ico_one hμ (hBm n) (adaptiveShellCutoff_pos μ n) Subset.rfl)
      (integrableOn_sq_of_subset_Ioc hμ fun _ hx ↦
        ⟨(adaptiveShellCutoff_pos μ n).trans_le hx.1, hx.2.le⟩) ht).2.1
    have hm2 := (prmCompBand_moments' (ν := μ) measurableSet_Ico
      (fun _ hx ↦ hε.trans_le hx.1)
      (measure_lt_top_of_subset_Ici hμ hε fun _ hx ↦ hx.1)
      (integrableOn_id_of_subset_Ico_one hμ measurableSet_Ico hε Subset.rfl)
      (integrableOn_sq_of_subset_Ioc hμ fun _ hx ↦ ⟨hε.trans_le hx.1, hx.2.le⟩) ht).2.1
    simp only [← canonicalPureJumpLaw_def] at hm1 hm2
    have hm_diff : Integrable (fun ω ↦ (prmCompBand μ (B n) t ω - prmCompBand μ (Ico ε 1) t ω) ^ 2)
        P := (hm1.sub hm2).integrable_sq
    have hlint_eq : ∫⁻ ω, ‖prmCompBand μ (B n) t ω - prmCompBand μ (Ico ε 1) t ω‖ₑ ^ 2 ∂P =
        ∫⁻ ω, ENNReal.ofReal ((prmCompBand μ (B n) t ω - prmCompBand μ (Ico ε 1) t ω) ^ 2) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hm_diff (ae_of_all _ fun _ ↦ sq_nonneg _),
      hsq_eq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hε_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun x hx ↦ ?_)) ht)
    rcases le_total 1 ε with h1ε | hε1
    · exact ⟨(adaptiveShellCutoff_pos μ n).trans_le hx.1.1, hx.1.2.trans_le h1ε⟩
    · exact ⟨(adaptiveShellCutoff_pos μ n).trans_le hx.1.1, lt_of_not_ge fun hge ↦
        hx.2 ⟨hge, hx.1.2⟩⟩
  have hae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ‖prmCompBand μ (B n) t ω - prmCompBand μ (Ico ε 1) t ω‖ₑ ^ 2)
        atTop (𝓝 (‖oneSidedSmallJump μ t ω - prmCompBand μ (Ico ε 1) t ω‖ₑ ^ 2)) := by
    filter_upwards [ae_smallJumpGoodSet hμ] with ω hω
    obtain ⟨M, hM⟩ := exists_nat_ge t
    have hlim := ((tendstoUniformlyOn_prmCompBand_oneSidedSmallJump hμ hω M).tendsto_at
      ⟨ht, hM⟩).sub_const (prmCompBand μ (Ico ε 1) t ω)
    exact (((ENNReal.continuous_pow 2).comp continuous_eNorm).continuousAt.tendsto.comp hlim)
  refine (le_of_eq (lintegral_congr_ae (Filter.Eventually.mono hae_lim fun ω hω ↦
    (hω.comp (tendsto_add_atTop_nat N)).liminf_eq.symm))).trans
    ((lintegral_liminf_le fun n ↦ (((measurable_prmCompBand (hBm (n + N)) t).sub
      (measurable_prmCompBand measurableSet_Ico t)).eNorm).pow_const 2).trans ?_)
  exact Filter.liminf_le_of_frequently_le
    ((Eventually.of_forall fun n ↦ hbound (n + N) (Nat.le_add_left N n)).frequently)

/-- `oneSidedSmallJump μ t` belongs to `L²(canonicalPureJumpLaw μ)` for every `t : ℝ`. -/
theorem memLp_two_oneSidedSmallJump {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) (t : ℝ) :
    MemLp (oneSidedSmallJump μ t) 2 (canonicalPureJumpLaw μ) := by
  by_cases ht : 0 ≤ t
  · have hle := lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le hμ ht one_pos
    have hzero : prmCompBand μ (Ico (1 : ℝ) 1) t = fun _ ↦ 0 := by
      ext ω; simp [prmCompBand_def]
    rw [hzero] at hle; simp only [sub_zero] at hle
    have hlt := hle.trans_lt ENNReal.ofReal_lt_top
    rw [memLp_two_iff_integrable_sq (measurable_oneSidedSmallJump μ t).aestronglyMeasurable]
    refine ⟨((measurable_oneSidedSmallJump μ t).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ ω, ‖oneSidedSmallJump μ t ω ^ 2‖ₑ ∂canonicalPureJumpLaw μ) =
        ∫⁻ ω, ‖oneSidedSmallJump μ t ω‖ₑ ^ 2 ∂canonicalPureJumpLaw μ :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (sq_nonneg _), Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rwa [hcongr]
  · rw [show oneSidedSmallJump μ t = fun _ ↦ 0 from funext fun ω ↦ by
      classical rw [oneSidedSmallJump_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2 ht)]]
    exact MemLp.zero

/-- `oneSidedSmallJump μ t` has zero expectation under `canonicalPureJumpLaw μ`. -/
theorem integral_oneSidedSmallJump_eq_zero {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) (t : ℝ) :
    ∫ ω, oneSidedSmallJump μ t ω ∂canonicalPureJumpLaw μ = 0 := by
  by_cases ht : 0 ≤ t
  · let _ := hμ.1.sigmaFinite; let P := canonicalPureJumpLaw μ
    let _ := isProbabilityMeasure_canonicalPureJumpLaw hμ.1
    have hX_int : Integrable (oneSidedSmallJump μ t) P :=
      (memLp_two_oneSidedSmallJump hμ t).integrable one_le_two
    have hzero (δ : ℝ) (hδ : 0 < δ) : |∫ ω, oneSidedSmallJump μ t ω ∂P| ≤ δ := by
      have hpow : Tendsto (fun m : ℕ ↦ t * (8 : ℝ)⁻¹ ^ (m + 1)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (8 : ℝ)⁻¹)
          (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul t
      obtain ⟨m, hm⟩ := eventually_atTop.mp (hpow.eventually (Iio_mem_nhds
        (by positivity : 0 < δ ^ 2)))
      let a := adaptiveShellCutoff μ (m + 1)
      have ha_pos : 0 < a := adaptiveShellCutoff_pos μ (m + 1)
      let S := prmCompBand μ (Ico a 1) t
      have hSm := prmCompBand_moments' (ν := μ) measurableSet_Ico (fun _ hx ↦ ha_pos.trans_le hx.1)
        (measure_lt_top_of_subset_Ici hμ ha_pos fun _ hx ↦ hx.1)
        (integrableOn_id_of_subset_Ico_one hμ measurableSet_Ico ha_pos Subset.rfl)
        (integrableOn_sq_of_subset_Ioc hμ fun _ hx ↦ ⟨ha_pos.trans_le hx.1, hx.2.le⟩) ht
      simp only [← canonicalPureJumpLaw_def] at hSm
      have hdiff_sq : Integrable (fun ω ↦ (oneSidedSmallJump μ t ω - S ω) ^ 2) P :=
        ((memLp_two_oneSidedSmallJump hμ t).sub hSm.2.1).integrable_sq
      have hL2_real : ∫ ω, (oneSidedSmallJump μ t ω - S ω) ^ 2 ∂P ≤ δ ^ 2 := by
        refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg δ)).mp ?_
        rw [ofReal_integral_eq_lintegral_ofReal hdiff_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
          show (∫⁻ ω, ENNReal.ofReal ((oneSidedSmallJump μ t ω - S ω) ^ 2) ∂P) =
              ∫⁻ ω, ‖oneSidedSmallJump μ t ω - S ω‖ₑ ^ 2 ∂P from lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]]
        refine (lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le hμ ht ha_pos).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hIoo : ∫ x in Ioo (0 : ℝ) a, x ^ 2 ∂μ ≤ (8 : ℝ)⁻¹ ^ (m + 1) :=
          (setIntegral_mono_set (integrableOn_sq_of_subset_Ioc hμ
            (Ioc_subset_Ioc_right (adaptiveShellCutoff_le_one μ (m + 1))))
            (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall Ioo_subset_Ioc_self)).trans
            (integral_sq_Ioc_adaptiveShellCutoff_le hμ m)
        exact (mul_le_mul_of_nonneg_left hIoo ht).trans (hm m le_rfl).le
      have hL1 : ∫ ω, |oneSidedSmallJump μ t ω - S ω| ∂P ≤ δ := by
        have hpt (ω : Measure (ℝ × ℝ)) : |oneSidedSmallJump μ t ω - S ω| ≤
            δ / 2 + (oneSidedSmallJump μ t ω - S ω) ^ 2 / (2 * δ) := by
          rw [← sub_nonneg]; field_simp; nlinarith [sq_nonneg
            (|oneSidedSmallJump μ t ω - S ω| - δ), sq_abs (oneSidedSmallJump μ t ω - S ω)]
        refine (integral_mono (hX_int.sub hSm.1.1).abs
          ((integrable_const (δ / 2)).add (hdiff_sq.div_const (2 * δ))) hpt).trans ?_
        change ∫ ω, (δ / 2 + (oneSidedSmallJump μ t ω - S ω) ^ 2 / (2 * δ)) ∂P ≤ δ
        rw [integral_add (integrable_const _) (hdiff_sq.div_const _), integral_const,
          probReal_univ, one_smul, integral_div]
        have h1 : (∫ ω, (oneSidedSmallJump μ t ω - S ω) ^ 2 ∂P) / (2 * δ) ≤ δ ^ 2 / (2 * δ) :=
          div_le_div_of_nonneg_right hL2_real (by positivity)
        have h2 : δ / 2 + δ ^ 2 / (2 * δ) = δ := by field_simp; ring
        linarith
      calc |∫ ω, oneSidedSmallJump μ t ω ∂P|
          = |∫ ω, (oneSidedSmallJump μ t ω - S ω) ∂P| := by
            rw [integral_sub hX_int hSm.1.1, hSm.1.2, sub_zero]
        _ ≤ ∫ ω, |oneSidedSmallJump μ t ω - S ω| ∂P := abs_integral_le_integral_abs
        _ ≤ δ := hL1
    exact abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by
      simpa using hzero δ hδ) (abs_nonneg _))
  · rw [show oneSidedSmallJump μ t = fun _ ↦ 0 from funext fun ω ↦ by
      classical rw [oneSidedSmallJump_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2 ht)]]
    simp

private theorem norm_cexp_mul_I_sub_one_sub_le' (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have h1 := Complex.norm_exp_sub_one_sub_id_le
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ : ‖(θ : ℂ) * Complex.I‖ ≤ 1)
    rw [show ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 by simp [Complex.norm_real, Real.norm_eq_abs]] at h1
    nlinarith [sq_nonneg θ]
  · have hgt : 1 < |θ| := not_le.mp hθ
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |θ| :=
          add_le_add (norm_sub_le _ _) (by simp [Complex.norm_real, Real.norm_eq_abs])
      _ = 2 + |θ| := by rw [hexp, norm_one]; ring
      _ ≤ 3 * θ ^ 2 := by nlinarith [sq_abs θ]

private theorem charFun_map_oneSidedSmallJump_sub {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u : ℝ) :
    charFun ((canonicalPureJumpLaw μ).map
        (fun ω ↦ oneSidedSmallJump μ t ω - oneSidedSmallJump μ s ω)) u =
      Complex.exp ((t - s : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
        (Complex.exp ((u * x : ℝ) * Complex.I) - 1 - ((u * x : ℝ) : ℂ) * Complex.I) ∂μ) := by
  let _ := hμ.1.sigmaFinite; let P := canonicalPureJumpLaw μ
  let B (n : ℕ) : Set ℝ := Ico (adaptiveShellCutoff μ n) 1
  let Δ (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ :=
    (∫⁻ p in Ioc s t ×ˢ B n, ENNReal.ofReal p.2 ∂ω).toReal - (t - s) * ∫ x in B n, x ∂μ
  have hΔ_meas (n : ℕ) : Measurable (Δ n) :=
    (measurable_prmLinteg' (measurableSet_Ioc.prod measurableSet_Ico)).ennreal_toReal.sub
      measurable_const
  have hΔ_cf (n : ℕ) : charFun (P.map (Δ n)) u = Complex.exp ((t - s : ℝ) * ∫ x in B n,
      (Complex.exp ((u * x : ℝ) * Complex.I) - 1 - ((u * x : ℝ) : ℂ) * Complex.I) ∂μ) := by
    simpa only [P, canonicalPureJumpLaw_def] using charFun_map_prmCompBand_Ioc (ν := μ)
      measurableSet_Ico (fun _ hx ↦ (adaptiveShellCutoff_pos μ n).trans_le hx.1)
      (measure_lt_top_of_subset_Ici hμ (adaptiveShellCutoff_pos μ n) fun _ hx ↦ hx.1)
      (integrableOn_id_of_subset_Ico_one hμ measurableSet_Ico
        (adaptiveShellCutoff_pos μ n) Subset.rfl) hs hst u
  have hcf_tend : Tendsto (fun n ↦ charFun (P.map (Δ n)) u) atTop
      (𝓝 (charFun (P.map (fun ω ↦ oneSidedSmallJump μ t ω - oneSidedSmallJump μ s ω)) u)) := by
    have hY_sub : AEMeasurable (fun ω ↦ oneSidedSmallJump μ t ω - oneSidedSmallJump μ s ω) P :=
      ((measurable_oneSidedSmallJump μ t).sub (measurable_oneSidedSmallJump μ s)).aemeasurable
    simp_rw [charFun_apply_real]; rw [integral_map hY_sub (by fun_prop)]
    simp_rw [show ∀ n, ∫ x, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂P.map (Δ n) =
        ∫ ω, Complex.exp ((u : ℂ) * (Δ n ω : ℂ) * Complex.I) ∂P from
      fun n ↦ integral_map (hΔ_meas n).aemeasurable (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ by fun_prop)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [ae_smallJumpGoodSet hμ] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have hlim := tendstoUniformlyOn_prmCompBand_oneSidedSmallJump hμ hω N
    have hsub (n : ℕ) : prmCompBand μ (B n) t ω - prmCompBand μ (B n) s ω = Δ n ω := by
      have hpr := prmLinteg_Ioc_toReal_sub' (B := B n) measurableSet_Ico hs hst
        (prmLinteg_ne_top_of_le' hN (lintegral_Ico_cutoff_lt_top_of_good hω n N))
      simp only [prmCompBand_def, hs, hs.trans hst, ↓reduceIte, Δ]; linarith
    exact ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).tendsto _).comp (((hlim.tendsto_at ⟨hs.trans hst, hN⟩).sub
      (hlim.tendsto_at ⟨hs, hst.trans hN⟩)).congr hsub)
  let g (x : ℝ) : ℂ :=
    Complex.exp ((u * x : ℝ) * Complex.I) - 1 - ((u * x : ℝ) : ℂ) * Complex.I
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) μ := by
    refine ((integrableOn_sq_of_subset_Ioc hμ Ioo_subset_Ioc_self).const_mul (3 * u ^ 2)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    exact (norm_cexp_mul_I_sub_one_sub_le' (u * x)).trans_eq (by ring)
  have hdom : Tendsto (fun n ↦ ∫ x, (B n).indicator g x ∂(μ.restrict (Ioo (0 : ℝ) 1)))
      atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ico) hg_int.norm
      (fun n ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self g x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact tendsto_const_nhds.congr' (((tendsto_adaptiveShellCutoff_zero μ).eventually
      (Iic_mem_nhds hx.1)).mono fun n hn ↦
        (indicator_of_mem (show x ∈ B n from ⟨hn, hx.2⟩) g).symm)
  refine tendsto_nhds_unique hcf_tend ((Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := ((t - s : ℝ) : ℂ))).mul hdom)).congr fun n ↦ ?_)
  rw [comp_apply, hΔ_cf n, integral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico,
    inter_eq_self_of_subset_left (Ico_subset_Ioo_left (adaptiveShellCutoff_pos μ n))]

/-- Exact characteristic function of `oneSidedSmallJump μ t` under `canonicalPureJumpLaw μ`. -/
theorem charFun_map_oneSidedSmallJump {μ : Measure ℝ} (hμ : IsSpectrallyPositiveLevyMeasure μ)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun ((canonicalPureJumpLaw μ).map (oneSidedSmallJump μ t)) u =
      Complex.exp ((t : ℂ) * ∫ x in Ioo (0 : ℝ) 1,
        (Complex.exp ((u * x : ℝ) * Complex.I) - 1 - ((u * x : ℝ) : ℂ) * Complex.I) ∂μ) := by
  simpa [oneSidedSmallJump_zero] using charFun_map_oneSidedSmallJump_sub hμ le_rfl ht u

/-- `oneSidedSmallJump μ` is a canonical càdlàg spectrally positive Lévy process under
`canonicalPureJumpLaw μ`. -/
theorem isLevyProcess_oneSidedSmallJump {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) :
    IsLevyProcess (canonicalPureJumpLaw μ) (oneSidedSmallJump μ) := by
  let _ := hμ.1.sigmaFinite; let P := canonicalPureJumpLaw μ; let Y := oneSidedSmallJump μ
  have hP := isProbabilityMeasure_canonicalPureJumpLaw hμ.1
  have hstat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      P.map (fun ω ↦ Y t ω - Y s ω) = P.map (Y (t - s)) := fun s t hs hst ↦
    Measure.ext_of_charFun <| funext fun u ↦ by
      rw [charFun_map_oneSidedSmallJump_sub hμ hs hst u,
        charFun_map_oneSidedSmallJump hμ (sub_nonneg.mpr hst) u]
  have hindep : HasIndepIncrements (fun t : ℝ≥0 ↦ Y t) P := by
    intro n t ht
    have hdisj : Pairwise (Disjoint on fun i : Fin n ↦
        Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ (univ : Set ℝ)) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j with H
      · exact (H j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      exact Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge
        (h1.2.trans (NNReal.coe_le_coe.mpr (ht (Fin.succ_le_castSucc_iff.mpr hlt)))) h2.1))
    let φ (i : Fin n) (ξ : Measure (ℝ × ℝ)) : ℝ := limUnder atTop fun k ↦
      (∫⁻ p in univ ×ˢ Ico (adaptiveShellCutoff μ k) 1, ENNReal.ofReal p.2 ∂ξ).toReal -
        ((t i.succ : ℝ) - (t i.castSucc : ℝ)) * ∫ x in Ico (adaptiveShellCutoff μ k) 1, x ∂μ
    refine (((isPRM_canonicalPureJumpLaw hμ.1).iIndepFun_restrict
      (fun _ ↦ measurableSet_Ioc.prod .univ) hdisj).comp φ fun i ↦
        (StronglyMeasurable.limUnder fun k ↦ ((measurable_prmLinteg'
          (MeasurableSet.univ.prod measurableSet_Ico)).ennreal_toReal.sub
          measurable_const).stronglyMeasurable).measurable).congr fun i ↦ ?_
    filter_upwards [ae_smallJumpGoodSet hμ] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge (t i.succ : ℝ)
    have hst : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) :=
      NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))
    have hlim := tendstoUniformlyOn_prmCompBand_oneSidedSmallJump hμ hω N
    refine (((hlim.tendsto_at ⟨NNReal.coe_nonneg _, hN⟩).sub
        (hlim.tendsto_at ⟨NNReal.coe_nonneg _, hst.trans hN⟩)).congr fun k ↦ ?_).limUnder_eq
    have hpr := prmLinteg_Ioc_toReal_sub' (B := Ico (adaptiveShellCutoff μ k) 1) measurableSet_Ico
      (NNReal.coe_nonneg _) hst (prmLinteg_ne_top_of_le' hN
        (lintegral_Ico_cutoff_lt_top_of_good hω k N))
    simp only [prmCompBand_def, NNReal.coe_nonneg, ↓reduceIte,
      lintegral_restrict_Ioc_prod' measurableSet_Ico, id_eq]; linarith
  have hcont : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖Y s ω - Y t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    let I := ∫ x in Ioo (0 : ℝ) 1, x ^ 2 ∂μ
    have hlim_rhs : Tendsto (fun s : ℝ ↦
        ENNReal.ofReal (|s - t| * I) / ENNReal.ofReal (ε ^ 2)) (𝓝[Ici 0] t) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (|s - t| * I)) (𝓝[Ici 0] t) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ ENNReal.ofReal (|s - t| * I)) :=
          ENNReal.continuous_ofReal.comp (((continuous_sub_right t).abs).mul continuous_const)
        simpa [sub_self, abs_zero, zero_mul, ENNReal.ofReal_zero] using
          (hc.tendsto t).mono_left nhdsWithin_le_nhds
      simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const h0
        (Or.inr (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    have hstat_eq : P {ω | ε < ‖Y s ω - Y t ω‖} = P {ω | ε < ‖Y |s - t| ω‖} := by
      have hU : MeasurableSet {x : ℝ | ε < ‖x‖} :=
        measurableSet_lt measurable_const continuous_norm.measurable
      rcases le_total t s with hts | hst
      · have hm_sub : Measurable (fun ω ↦ Y s ω - Y t ω) :=
          (measurable_oneSidedSmallJump μ s).sub (measurable_oneSidedSmallJump μ t)
        have h1 := congrArg (fun ν : Measure ℝ ↦ ν {x | ε < ‖x‖}) (hstat ht hts)
        rw [Measure.map_apply hm_sub hU,
          Measure.map_apply (measurable_oneSidedSmallJump μ (s - t)) hU] at h1
        simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using h1
      · have hm_sub : Measurable (fun ω ↦ Y t ω - Y s ω) :=
          (measurable_oneSidedSmallJump μ t).sub (measurable_oneSidedSmallJump μ s)
        have h1 := congrArg (fun ν : Measure ℝ ↦ ν {x | ε < ‖x‖}) (hstat hs hst)
        rw [Measure.map_apply hm_sub hU,
          Measure.map_apply (measurable_oneSidedSmallJump μ (t - s)) hU] at h1
        simpa [preimage_ofPred_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, norm_sub_rev]
          using h1
    have hcheb : ENNReal.ofReal (ε ^ 2) * P {ω | ε < ‖Y |s - t| ω‖} ≤
        ∫⁻ ω, ‖Y |s - t| ω‖ₑ ^ 2 ∂P := by
      have hsub_ev : {ω | ε < ‖Y |s - t| ω‖} ⊆
          {ω | ENNReal.ofReal (ε ^ 2) ≤ ‖Y |s - t| ω‖ₑ ^ 2} := fun ω (hω : ε < ‖Y |s - t| ω‖) ↦ by
        change ENNReal.ofReal (ε ^ 2) ≤ ‖Y |s - t| ω‖ₑ ^ 2
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (by gcongr)
      exact (mul_le_mul_right (measure_mono hsub_ev) _).trans (mul_meas_ge_le_lintegral₀
        (((measurable_oneSidedSmallJump μ |s - t|).eNorm).pow_const 2).aemeasurable _)
    have hL2 := lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le hμ (abs_nonneg (s - t))
      one_pos
    have hzero : prmCompBand μ (Ico (1 : ℝ) 1) |s - t| = fun _ ↦ 0 := by
      ext ω; simp [prmCompBand_def]
    rw [hzero] at hL2; simp only [sub_zero] at hL2
    rw [hstat_eq]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))))
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hcheb.trans hL2)
  exact ⟨⟨hP, fun t _ ↦ measurable_oneSidedSmallJump μ t,
      ae_of_all _ (oneSidedSmallJump_zero μ), hindep, hstat, hcont⟩,
    isCadlag_oneSidedSmallJump μ, oneSidedSmallJump_zero μ⟩

end OneSidedSmallJump

end PaperLib.ProbabilityTheory
