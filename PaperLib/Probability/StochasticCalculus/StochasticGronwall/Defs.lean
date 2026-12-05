module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.Process.Filtration.NullAugmentation

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import PaperLib.Probability.StochasticProcess.Optional.Hierarchy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.StochasticInterval

/-!
# Foundations for Stochastic Gronwall Inequalities in Random Time Horizons

Cumulative-integral, weighted function space, and usual-augmentation infrastructure for
stochastic Gronwall inequalities and BSDE comparison in random horizons:

1. `PaperLib.ProbabilityTheory.cumulativeIntegral` and
   `PaperLib.ProbabilityTheory.cumulativeIntegralAt`, with monotonicity, left-continuity, blowup
   at `⊤`, progressive/predictable measurability, and `hτ.measurableSpace`-measurability.
2. Canonical weighted spaces `MemWeightedStoppingLp`, `MemWeightedSupProcess`,
   `MemWeightedIntProcess`, and `MemWeightedPredictable`, with subtraction/posPart closure,
   bounded-integral embedding, and coordinatewise `LocallyBrownianIntegrable`.
3. Usual-augmentation invariance (`IsFilteredIndepPreBrownian.toNullAugment`,
   `toRightCont_nullAugment`,
   `IsIndepBrownian.isFilteredIndepPreBrownian_rightCont_nullAugment_natural`).

## Main definitions

* `PaperLib.ProbabilityTheory.cumulativeIntegral`
* `PaperLib.ProbabilityTheory.cumulativeIntegralAt`
* `PaperLib.ProbabilityTheory.MemWeightedStoppingLp`
* `PaperLib.ProbabilityTheory.MemWeightedSupProcess`
* `PaperLib.ProbabilityTheory.MemWeightedIntProcess`
* `PaperLib.ProbabilityTheory.MemWeightedPredictable`

## Main results

* `PaperLib.ProbabilityTheory.cumulativeIntegral_zero`, `monotone_cumulativeIntegral`,
  `cumulativeIntegralAt_const`, `cumulativeIntegral_le_cumulativeIntegralAt`,
  `cumulativeIntegralAt_eq_top_of_pos_of_eq_top`, `measurable_cumulativeIntegral`,
  `isProgressive_cumulativeIntegral`, `measurable_cumulativeIntegralAt`.
* `PaperLib.ProbabilityTheory.MemWeightedIntProcess.sub`, `MemWeightedIntProcess.posPart`,
  `MemWeightedIntProcess.of_memWeightedSupProcess`,
  `MemWeightedPredictable.locallyBrownianIntegrable_coord`.
* `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.toNullAugment`,
  `toRightCont_nullAugment`,
  `IsIndepBrownian.isFilteredIndepPreBrownian_rightCont_nullAugment_natural`.

## References

* Ph. Briand, B. Delyon, Y. Hu, E. Pardoux, and L. Stoica, *Lp solutions of backward stochastic
  differential equations*, Stochastic Processes Appl. 108 (2003), no. 1, 109–129.
* M. Scheutzow, *A Stochastic Gronwall Lemma*, Infin. Dimens. Anal. Quantum Probab. Relat. Top.
  16 (2013), no. 2, 1350019.
* J. Zhang, *Backward Stochastic Differential Equations*, Springer, 2017.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Pathwise cumulative integrals `cumulativeIntegral` and `cumulativeIntegralAt` -/

section CumulativeIntegral

variable {Ω : Type*}

/-- Pathwise cumulative Lebesgue integral of `ENNReal.ofReal (a s ω)` over `Set.Ioc 0 t`. -/
@[expose] noncomputable def cumulativeIntegral (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (a s ω) ∂nnvolume

theorem cumulativeIntegral_def (a : ℝ≥0 → Ω → ℝ) :
    cumulativeIntegral a = fun t ω ↦ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (a s ω) ∂nnvolume := rfl

@[grind =] theorem cumulativeIntegral_apply (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cumulativeIntegral a t ω = ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (a s ω) ∂nnvolume := rfl

/-- Pathwise cumulative Lebesgue integral of `ENNReal.ofReal (a s ω)` over
`{s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}`. -/
@[expose] noncomputable def cumulativeIntegralAt (a : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a s ω) ∂nnvolume

theorem cumulativeIntegralAt_def (a : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    cumulativeIntegralAt a τ = fun ω ↦ ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal (a s ω) ∂nnvolume := rfl

@[grind =] theorem cumulativeIntegralAt_apply (a : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) : cumulativeIntegralAt a τ ω =
      ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a s ω) ∂nnvolume := rfl

theorem cumulativeIntegral_zero (a : ℝ≥0 → Ω → ℝ) (ω : Ω) : cumulativeIntegral a 0 ω = 0 := by
  simp [cumulativeIntegral_apply]

theorem monotone_cumulativeIntegral (a : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun t ↦ cumulativeIntegral a t ω) := fun _ _ hst ↦
  lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)

private lemma nnvolume_restrict_Ioc_eq_Iic (t : ℝ≥0) :
    nnvolume.restrict (Set.Ioc 0 t) = nnvolume.restrict (Set.Iic t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma nnvolume_restrict_pos_le_eq_le (u : WithTop ℝ≥0) :
    nnvolume.restrict {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ u} =
      nnvolume.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ u} := by
  have hdiff : {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ u} =
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ u} \ {(0 : ℝ≥0)} := by ext s; simp [pos_iff_ne_zero, and_comm]
  rw [hdiff, Measure.restrict_congr_set]
  exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 0))

theorem cumulativeIntegral_eq_lintegral_Iic (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cumulativeIntegral a t ω = ∫⁻ s in Set.Iic t, ENNReal.ofReal (a s ω) ∂nnvolume := by
  rw [cumulativeIntegral_apply, nnvolume_restrict_Ioc_eq_Iic]

theorem cumulativeIntegralAt_eq_lintegral_le (a : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    cumulativeIntegralAt a τ ω =
      ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a s ω) ∂nnvolume := by
  rw [cumulativeIntegralAt_apply, nnvolume_restrict_pos_le_eq_le]

theorem isLeftContinuous_cumulativeIntegral (a : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    IsLeftContinuous (fun t ↦ cumulativeIntegral a t ω) := by
  simpa only [cumulativeIntegral_eq_lintegral_Iic] using
    nnvolume.isLeftContinuous_setLIntegral_Iic (fun s ↦ ENNReal.ofReal (a s ω))

theorem cumulativeIntegralAt_const (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cumulativeIntegralAt a (fun _ ↦ (t : WithTop ℝ≥0)) ω = cumulativeIntegral a t ω := by
  rw [cumulativeIntegralAt_apply, cumulativeIntegral_apply]; congr 2; ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, and_congr_right_iff]; exact fun _ ↦ WithTop.coe_le_coe

theorem cumulativeIntegralAt_coe (a : ℝ≥0 → Ω → ℝ) {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hτ : τ ω = t) : cumulativeIntegralAt a τ ω = cumulativeIntegral a t ω := by
  rw [cumulativeIntegralAt_apply, cumulativeIntegral_apply, hτ]; congr 2; ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, and_congr_right_iff]; exact fun _ ↦ WithTop.coe_le_coe

theorem cumulativeIntegral_le_cumulativeIntegralAt (a : ℝ≥0 → Ω → ℝ) {τ : Ω → WithTop ℝ≥0}
    {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
    cumulativeIntegral a t ω ≤ cumulativeIntegralAt a τ ω :=
  lintegral_mono_set fun _ hs ↦ ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans ht⟩

theorem cumulativeIntegralAt_mono (a : ℝ≥0 → Ω → ℝ) {σ τ : Ω → WithTop ℝ≥0}
    (hστ : σ ≤ τ) (ω : Ω) : cumulativeIntegralAt a σ ω ≤ cumulativeIntegralAt a τ ω :=
  lintegral_mono_set fun _ hs ↦ ⟨hs.1, hs.2.trans (hστ ω)⟩

/-- If `a · ω` is uniformly bounded below by `ε > 0` and `τ ω = ⊤`, then
`cumulativeIntegralAt a τ ω = ⊤`. -/
theorem cumulativeIntegralAt_eq_top_of_pos_of_eq_top {a : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {ω : Ω} {ε : ℝ} (hε : 0 < ε) (ha : ∀ t, ε ≤ a t ω) (hτ : τ ω = ⊤) :
    cumulativeIntegralAt a τ ω = ⊤ := by
  have hsub (n : ℕ) : ((n : ℝ≥0∞) * ENNReal.ofReal ε) ≤ cumulativeIntegralAt a τ ω := by
    calc ((n : ℝ≥0∞) * ENNReal.ofReal ε)
        = ENNReal.ofReal ε * nnvolume (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)) := by
          rw [nnvolume_Ioc, tsub_zero, ENNReal.coe_natCast, mul_comm]
      _ = ∫⁻ _ in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), ENNReal.ofReal ε ∂nnvolume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), ENNReal.ofReal (a s ω) ∂nnvolume :=
          lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (ha s)
      _ ≤ cumulativeIntegralAt a τ ω := lintegral_mono_set fun _ hs ↦ ⟨hs.1, hτ ▸ le_top⟩
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * ENNReal.ofReal ε) atTop (𝓝 ⊤) := by
    have h := ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top
      (Or.inl ENNReal.top_ne_zero) (b := ENNReal.ofReal ε)
    rwa [ENNReal.top_mul (ENNReal.ofReal_pos.mpr hε).ne'] at h
  exact eq_top_iff.mpr (le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hsub)

/-- Representation of `cumulativeIntegralAt a τ ω` as the monotone supremum of stopped values of
`cumulativeIntegral a` at `min (τ ·) n`. -/
theorem cumulativeIntegralAt_eq_iSup_stoppedValue (a : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) :
    cumulativeIntegralAt a τ ω =
      ⨆ n : ℕ, stoppedValue (cumulativeIntegral a)
        (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω := by
  have huntop (u : ℝ≥0) : (u : WithTop ℝ≥0).untopA = u := by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]; rfl
  cases hτ : τ ω with
  | top =>
    have hEq (n : ℕ) : stoppedValue (cumulativeIntegral a)
        (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω = cumulativeIntegral a n ω := by
      have hm : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = ((n : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hτ]; simp
      rw [stoppedValue, hm, huntop]
    have hset : {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω} =
        ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) := by
      ext s; simp only [hτ, le_top, and_true, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioc]
      exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_ge s; ⟨n, hs, hn⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
    simp_rw [hEq]; rw [cumulativeIntegralAt_apply, hset, setLIntegral_iUnion_of_directed]
    · simp only [cumulativeIntegral_apply]
    · exact Monotone.directed_le fun n m hnm ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hnm)
  | coe t =>
    refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · obtain ⟨n, hn⟩ := exists_nat_ge t; refine le_iSup_of_le n ?_
      have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
        rw [hτ]; exact min_eq_left (WithTop.coe_le_coe.mpr hn)
      rw [stoppedValue, hmin, huntop, cumulativeIntegralAt_coe a hτ]
    · have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = ((min t n : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hτ, ← WithTop.coe_min]
      rw [stoppedValue, hmin, huntop]
      exact cumulativeIntegral_le_cumulativeIntegralAt a (hmin ▸ min_le_left _ _)

section Measurability

variable {mΩ : MeasurableSpace Ω}

/-- Joint measurability of `cumulativeIntegral a` from joint measurability of `a`. -/
theorem measurable_cumulativeIntegral_of_measurable {a : ℝ≥0 → Ω → ℝ}
    (ha : Measurable (Function.uncurry a)) :
    Measurable (Function.uncurry (cumulativeIntegral a)) := by
  have heq : Function.uncurry (cumulativeIntegral a) = fun p : ℝ≥0 × Ω ↦
      ∫⁻ s : ℝ≥0, (if 0 < s ∧ s ≤ p.1 then ENNReal.ofReal (a s p.2) else 0) ∂nnvolume := by
    ext ⟨t, ω⟩
    have hind : (fun s : ℝ≥0 ↦ if 0 < s ∧ s ≤ t then ENNReal.ofReal (a s ω) else 0) =
        (Set.Ioc 0 t).indicator (fun s ↦ ENNReal.ofReal (a s ω)) := by
      ext s; by_cases hs : 0 < s ∧ s ≤ t
      · rw [ite_eq_left hs, Set.indicator_of_mem hs]
      · rw [ite_eq_right hs, Set.indicator_of_notMem hs]
    rw [Function.uncurry_apply_pair, cumulativeIntegral_apply, hind,
      lintegral_indicator measurableSet_Ioc]
  rw [heq]
  have hset : MeasurableSet {q : (ℝ≥0 × Ω) × ℝ≥0 | 0 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  exact (Measurable.ite hset (ENNReal.continuous_ofReal.measurable.comp
    (ha.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    measurable_const).lintegral_prod_right'

/-- Strong `ℱ`-predictability of `cumulativeIntegral a` when `a` is `ℱ`-progressive. -/
theorem isStronglyPredictable_cumulativeIntegral {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha : IsProgressive ℱ a) : IsStronglyPredictable ℱ (cumulativeIntegral a) := by
  have hEq : cumulativeIntegral a =
      fun t ω ↦ ∫⁻ s in Set.Iic t, ENNReal.ofReal (a s ω) ∂nnvolume := by
    ext t ω; exact cumulativeIntegral_eq_lintegral_Iic a t ω
  rw [hEq]; refine IsProgressive.isStronglyPredictable_setLIntegral_Iic (fun t ↦ ?_) nnvolume
  let : MeasurableSpace Ω := ℱ t; exact ENNReal.continuous_ofReal.measurable.comp (ha t)

theorem isProgressive_cumulativeIntegral {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha : IsProgressive ℱ a) : IsProgressive ℱ (cumulativeIntegral a) :=
  (isStronglyPredictable_cumulativeIntegral ha).isStronglyProgressive.isProgressive

theorem measurable_cumulativeIntegral {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha : IsProgressive ℱ a) : Measurable (Function.uncurry (cumulativeIntegral a)) :=
  (isProgressive_cumulativeIntegral ha).measurable

/-- `Measurable[hτ.measurableSpace] (cumulativeIntegralAt a τ)` under `IsProgressive ℱ a` and
`IsStoppingTime ℱ τ`. -/
theorem measurable_cumulativeIntegralAt {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha : IsProgressive ℱ a) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (cumulativeIntegralAt a τ) := by
  have hEq : cumulativeIntegralAt a τ = fun ω ↦ ⨆ n : ℕ, stoppedValue (cumulativeIntegral a)
      (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω := by
    ext ω; exact cumulativeIntegralAt_eq_iSup_stoppedValue a τ ω
  rw [hEq]; let : MeasurableSpace Ω := hτ.measurableSpace; refine Measurable.iSup fun n ↦ ?_
  have hmin_st := hτ.min_const n
  exact (measurable_stoppedValue
    (isStronglyPredictable_cumulativeIntegral ha).isStronglyProgressive hmin_st).mono
    (hmin_st.measurableSpace_mono hτ fun _ ↦ min_le_left _ _) le_rfl

theorem measurable_cumulativeIntegralAt_ambient {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha : IsProgressive ℱ a) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable (cumulativeIntegralAt a τ) :=
  (measurable_cumulativeIntegralAt ha hτ).mono hτ.measurableSpace_le le_rfl

end Measurability

end CumulativeIntegral

/-! ### Canonical weighted function spaces -/

section WeightedSpaces

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Weighted stopping-time space $L_\theta^p(\mathcal{F}_\tau)$: real-valued
$\mathcal{F}_\tau$-strongly measurable random variables $\xi$ with
$\mathbb{E}[\exp(\frac{p}{2}\theta A_\tau) |\xi|^p] < \infty$. -/
@[expose] def MemWeightedStoppingLp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (a : ℝ≥0 → Ω → ℝ) (p θ : ℝ) (ξ : Ω → ℝ) : Prop :=
  StronglyMeasurable[hτ.measurableSpace] ξ ∧
    ∫⁻ ω, EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegralAt a τ ω : EReal)) *
      ENNReal.ofReal (|ξ ω| ^ p) ∂P < ⊤

theorem memWeightedStoppingLp_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (a : ℝ≥0 → Ω → ℝ) (p θ : ℝ) (ξ : Ω → ℝ) :
    MemWeightedStoppingLp ℱ P hτ a p θ ξ = (StronglyMeasurable[hτ.measurableSpace] ξ ∧
      ∫⁻ ω, EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegralAt a τ ω : EReal)) *
        ENNReal.ofReal (|ξ ω| ^ p) ∂P < ⊤) := rfl

/-- Weighted supremum space $H_{\tau,\theta}^p(\mathbb{R})$: adapted càdlàg processes $Y$ with
$\mathbb{E}[\sup_{0 \le t \le \tau} \exp(\frac{p}{2}\theta A_t) |Y_t|^p] < \infty$. -/
@[expose] def MemWeightedSupProcess (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (a : ℝ≥0 → Ω → ℝ) (p θ : ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted ℱ Y ∧ (∀ ω, IsCadlag (fun t ↦ Y t ω)) ∧
    ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
      EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal (|Y t ω| ^ p)) ∂P < ⊤

theorem memWeightedSupProcess_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (a : ℝ≥0 → Ω → ℝ) (p θ : ℝ) (Y : ℝ≥0 → Ω → ℝ) :
    MemWeightedSupProcess ℱ P τ a p θ Y = (Adapted ℱ Y ∧ (∀ ω, IsCadlag (fun t ↦ Y t ω)) ∧
      ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
        EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
          ENNReal.ofReal (|Y t ω| ^ p)) ∂P < ⊤) := rfl

/-- Weighted integral space $H_{\tau,\theta}^{p,a}(\mathbb{R})$: adapted càdlàg processes $Y$ with
$\mathbb{E}[(\int_0^\tau a_t \exp(\frac{\theta}{2} A_t) |Y_t|\,\mathrm{d}t)^p] < \infty$. -/
@[expose] def MemWeightedIntProcess (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (a : ℝ≥0 → Ω → ℝ) (p θ : ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted ℱ Y ∧ (∀ ω, IsCadlag (fun t ↦ Y t ω)) ∧
    ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
      EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p ∂P < ⊤

theorem memWeightedIntProcess_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (a : ℝ≥0 → Ω → ℝ) (p θ : ℝ) (Y : ℝ≥0 → Ω → ℝ) :
    MemWeightedIntProcess ℱ P τ a p θ Y = (Adapted ℱ Y ∧ (∀ ω, IsCadlag (fun t ↦ Y t ω)) ∧
      ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
        EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p ∂P < ⊤) := rfl

/-- Weighted predictable space $M_{\tau,\theta}^p(\mathbb{R}^{1\times d})$: strongly predictable
$\mathbb{R}^d$-valued processes $Z$ with
$\mathbb{E}[(\int_0^\tau \exp(\theta A_t) \|Z_t\|^2\,\mathrm{d}t)^{p/2}] < \infty$. -/
@[expose] def MemWeightedPredictable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (a : ℝ≥0 → Ω → ℝ) (d : ℕ) (p θ : ℝ) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsStronglyPredictable ℱ Z ∧
    ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
      EReal.exp ((θ : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal (‖Z t ω‖ ^ 2) ∂nnvolume) ^ (p / 2) ∂P < ⊤

theorem memWeightedPredictable_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (τ : Ω → WithTop ℝ≥0) (a : ℝ≥0 → Ω → ℝ) (d : ℕ) (p θ : ℝ)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    MemWeightedPredictable ℱ P τ a d p θ Z = (IsStronglyPredictable ℱ Z ∧
      ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
        EReal.exp ((θ : EReal) * (cumulativeIntegral a t ω : EReal)) *
          ENNReal.ofReal (‖Z t ω‖ ^ 2) ∂nnvolume) ^ (p / 2) ∂P < ⊤) := rfl

section WeightedSpaceAPI
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0} {a : ℝ≥0 → Ω → ℝ}
  {p θ : ℝ}

@[grind =] theorem memWeightedStoppingLp_iff {hτ : IsStoppingTime ℱ τ} {ξ : Ω → ℝ} :
    MemWeightedStoppingLp ℱ P hτ a p θ ξ ↔ StronglyMeasurable[hτ.measurableSpace] ξ ∧
      ∫⁻ ω, EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegralAt a τ ω : EReal)) *
        ENNReal.ofReal (|ξ ω| ^ p) ∂P < ⊤ := Iff.rfl

theorem MemWeightedStoppingLp.stronglyMeasurable {hτ : IsStoppingTime ℱ τ} {ξ : Ω → ℝ}
    (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ) : StronglyMeasurable[hτ.measurableSpace] ξ := hξ.1

theorem MemWeightedStoppingLp.lintegral_lt_top {hτ : IsStoppingTime ℱ τ} {ξ : Ω → ℝ}
    (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ) :
    ∫⁻ ω, EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegralAt a τ ω : EReal)) *
      ENNReal.ofReal (|ξ ω| ^ p) ∂P < ⊤ := hξ.2

@[grind =] theorem memWeightedSupProcess_iff {Y : ℝ≥0 → Ω → ℝ} :
    MemWeightedSupProcess ℱ P τ a p θ Y ↔ Adapted ℱ Y ∧ (∀ ω, IsCadlag (fun t ↦ Y t ω)) ∧
      ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
        EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
          ENNReal.ofReal (|Y t ω| ^ p)) ∂P < ⊤ := Iff.rfl

theorem MemWeightedSupProcess.adapted {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedSupProcess ℱ P τ a p θ Y) : Adapted ℱ Y := hY.1

theorem MemWeightedSupProcess.isCadlag {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedSupProcess ℱ P τ a p θ Y) : ∀ ω, IsCadlag (fun t ↦ Y t ω) := hY.2.1

theorem MemWeightedSupProcess.lintegral_lt_top {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedSupProcess ℱ P τ a p θ Y) :
    ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
      EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal (|Y t ω| ^ p)) ∂P < ⊤ := hY.2.2

@[grind =] theorem memWeightedIntProcess_iff {Y : ℝ≥0 → Ω → ℝ} :
    MemWeightedIntProcess ℱ P τ a p θ Y ↔ Adapted ℱ Y ∧ (∀ ω, IsCadlag (fun t ↦ Y t ω)) ∧
      ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
        EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p ∂P < ⊤ := Iff.rfl

theorem MemWeightedIntProcess.adapted {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedIntProcess ℱ P τ a p θ Y) : Adapted ℱ Y := hY.1

theorem MemWeightedIntProcess.isCadlag {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedIntProcess ℱ P τ a p θ Y) : ∀ ω, IsCadlag (fun t ↦ Y t ω) := hY.2.1

theorem MemWeightedIntProcess.lintegral_lt_top {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedIntProcess ℱ P τ a p θ Y) :
    ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
      EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p ∂P < ⊤ := hY.2.2

@[grind =] theorem memWeightedPredictable_iff {d : ℕ}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    MemWeightedPredictable ℱ P τ a d p θ Z ↔ IsStronglyPredictable ℱ Z ∧
      ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
        EReal.exp ((θ : EReal) * (cumulativeIntegral a t ω : EReal)) *
          ENNReal.ofReal (‖Z t ω‖ ^ 2) ∂nnvolume) ^ (p / 2) ∂P < ⊤ := Iff.rfl

theorem MemWeightedPredictable.isStronglyPredictable {d : ℕ}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : MemWeightedPredictable ℱ P τ a d p θ Z) :
    IsStronglyPredictable ℱ Z := hZ.1

theorem MemWeightedPredictable.lintegral_lt_top {d : ℕ}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : MemWeightedPredictable ℱ P τ a d p θ Z) :
    ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
      EReal.exp ((θ : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal (‖Z t ω‖ ^ 2) ∂nnvolume) ^ (p / 2) ∂P < ⊤ := hZ.2

end WeightedSpaceAPI

private lemma measurable_adapted_cadlag {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY_ad : Adapted ℱ Y) (hY_cad : ∀ ω, IsCadlag (fun t ↦ Y t ω)) :
    Measurable (Function.uncurry Y) :=
  (hY_ad.isOptional_real_of_isCadlag hY_cad).isProgressive_nnreal.measurable

private lemma measurable_setLIntegral_le {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ)
    {f : ℝ≥0 → Ω → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun ω ↦ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, f t ω ∂nnvolume) := by
  have hEq (ω : Ω) : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, f t ω ∂nnvolume) =
      ∫⁻ t : ℝ≥0, (if (t : WithTop ℝ≥0) ≤ τ ω then f t ω else 0) ∂nnvolume := by
    have hind : (fun t : ℝ≥0 ↦ if (t : WithTop ℝ≥0) ≤ τ ω then f t ω else 0) =
        {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (fun t ↦ f t ω) := by
      ext t; by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left ht, Set.indicator_of_mem ht]
      · rw [ite_eq_right ht, Set.indicator_of_notMem ht]
    rw [hind, lintegral_indicator
      (measurableSet_le WithTop.continuous_coe.measurable measurable_const)]
  simp_rw [funext hEq]
  have hset : MeasurableSet {q : ℝ≥0 × Ω | (q.1 : WithTop ℝ≥0) ≤ τ q.2} :=
    measurableSet_le (WithTop.continuous_coe.measurable.comp measurable_fst)
      (hτ.comp measurable_snd)
  exact (Measurable.ite hset hf measurable_const).lintegral_prod_left'

/-- Closure of `MemWeightedIntProcess` under subtraction for `0 ≤ p`, jointly measurable `a`,
and measurable random time `τ`. -/
theorem MemWeightedIntProcess.sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {τ : Ω → WithTop ℝ≥0} {a : ℝ≥0 → Ω → ℝ} {p θ : ℝ} {Y₁ Y₂ : ℝ≥0 → Ω → ℝ}
    (hY₁ : MemWeightedIntProcess ℱ P τ a p θ Y₁) (hY₂ : MemWeightedIntProcess ℱ P τ a p θ Y₂)
    (hp : 0 ≤ p) (ha : Measurable (Function.uncurry a)) (hτ : Measurable τ) :
    MemWeightedIntProcess ℱ P τ a p θ (Y₁ - Y₂) := by
  refine ⟨fun t ↦ (hY₁.adapted t).sub (hY₂.adapted t),
    fun ω ↦ (hY₁.isCadlag ω).sub (hY₂.isCadlag ω), ?_⟩
  let w : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ ENNReal.ofReal (a t ω) *
    EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal))
  have hw_meas : Measurable (Function.uncurry w) :=
    (ENNReal.continuous_ofReal.measurable.comp ha).mul (EReal.measurable_exp.comp
      (measurable_const.mul
        (measurable_coe_ennreal_ereal.comp (measurable_cumulativeIntegral_of_measurable ha))))
  let I (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
    ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, w t ω * ENNReal.ofReal |Y t ω| ∂nnvolume
  have hI_meas : Measurable (I Y₁) := measurable_setLIntegral_le hτ
    (hw_meas.mul (ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.comp (measurable_adapted_cadlag hY₁.adapted hY₁.isCadlag))))
  have hinner (ω : Ω) : I (Y₁ - Y₂) ω ≤ I Y₁ ω + I Y₂ ω := by
    have hm1 : Measurable (fun t : ℝ≥0 ↦ w t ω * ENNReal.ofReal |Y₁ t ω|) :=
      (hw_meas.comp (measurable_id.prodMk measurable_const)).mul
        (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
          ((measurable_adapted_cadlag hY₁.adapted hY₁.isCadlag).comp
            (measurable_id.prodMk measurable_const))))
    calc I (Y₁ - Y₂) ω ≤ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
            (w t ω * ENNReal.ofReal |Y₁ t ω| + w t ω * ENNReal.ofReal |Y₂ t ω|) ∂nnvolume := by
          refine lintegral_mono fun t ↦ ?_
          rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          gcongr; exact abs_sub _ _
      _ = I Y₁ ω + I Y₂ ω := lintegral_add_left hm1 _
  calc ∫⁻ ω, (I (Y₁ - Y₂) ω) ^ p ∂P
      ≤ ∫⁻ ω, 2 ^ p * ((I Y₁ ω) ^ p + (I Y₂ ω) ^ p) ∂P := lintegral_mono fun ω ↦
        (ENNReal.rpow_le_rpow (hinner ω) hp).trans
          (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (I Y₁ ω) (I Y₂ ω) hp)
    _ = 2 ^ p * ((∫⁻ ω, (I Y₁ ω) ^ p ∂P) + ∫⁻ ω, (I Y₂ ω) ^ p ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofNat_ne_top),
          lintegral_add_left (hI_meas.pow_const p)]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofNat_ne_top).lt_top
        (ENNReal.add_lt_top.mpr ⟨hY₁.lintegral_lt_top, hY₂.lintegral_lt_top⟩)

/-- Closure of `MemWeightedIntProcess` under taking the positive part `fun t ω ↦ max (Y t ω) 0`
when `0 ≤ p`. -/
theorem MemWeightedIntProcess.posPart {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {τ : Ω → WithTop ℝ≥0} {a : ℝ≥0 → Ω → ℝ} {p θ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedIntProcess ℱ P τ a p θ Y) (hp : 0 ≤ p) :
    MemWeightedIntProcess ℱ P τ a p θ (fun t ω ↦ max (Y t ω) 0) := by
  refine ⟨fun t ↦ (hY.adapted t).max measurable_const,
    fun ω ↦ (hY.isCadlag ω).continuous_comp (continuous_id.max continuous_const), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
    (lintegral_mono fun t ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) hp)
    hY.lintegral_lt_top
  dsimp only; rcases le_total 0 (Y t ω) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, abs_zero]; exact abs_nonneg _

/-- Embedding $H_{\tau,\theta}^p(\mathbb{R}) \subseteq H_{\tau,\theta}^{p,a}(\mathbb{R})$ when
`cumulativeIntegralAt a τ ≤ ENNReal.ofReal M` `P`-almost surely with `0 ≤ M` and `0 < p`. -/
theorem MemWeightedIntProcess.of_memWeightedSupProcess {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {τ : Ω → WithTop ℝ≥0} {a : ℝ≥0 → Ω → ℝ} {p θ M : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : MemWeightedSupProcess ℱ P τ a p θ Y) (hp : 0 < p) (hM : 0 ≤ M)
    (ha_bound : ∀ᵐ ω ∂P, cumulativeIntegralAt a τ ω ≤ ENNReal.ofReal M) :
    MemWeightedIntProcess ℱ P τ a p θ Y := by
  refine ⟨hY.adapted, hY.isCadlag, ?_⟩
  let M' : ℝ := M + 1
  let c : ℝ≥0∞ := (ENNReal.ofReal M') ^ p
  have hc_pos : 0 < c :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ENNReal.ofReal_ne_top
  have hc_top : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  let Sup (ω : Ω) : ℝ≥0∞ := ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
    EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal (|Y t ω| ^ p)
  have hpt : ∀ᵐ ω ∂P, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
      EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p ≤ c * Sup ω := by
    filter_upwards [ha_bound] with ω hω
    have hω' : cumulativeIntegralAt a τ ω ≤ ENNReal.ofReal M' :=
      hω.trans (ENNReal.ofReal_le_ofReal (by linarith))
    rcases eq_or_lt_of_le (le_top : Sup ω ≤ ⊤) with hsup | hsup
    · rw [hsup, ENNReal.mul_top hc_pos.ne']; exact le_top
    · have hinv_top : (Sup ω) ^ p⁻¹ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) hsup.ne
      have hterm (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
          EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
            ENNReal.ofReal |Y t ω| ≤ (Sup ω) ^ p⁻¹ := by
        rw [← ENNReal.rpow_rpow_inv hp.ne' (EReal.exp _ * _)]
        refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hp.le)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← EReal.exp_mul, mul_comm _ (p : EReal),
          ← mul_assoc, ← EReal.coe_mul, show p * (θ / 2) = p / 2 * θ by ring,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
        exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
      have hint_le : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
          EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
          ENNReal.ofReal |Y t ω| ∂nnvolume) ≤ ENNReal.ofReal M' * (Sup ω) ^ p⁻¹ := by
        calc _ ≤ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
                ENNReal.ofReal (a t ω) * (Sup ω) ^ p⁻¹ ∂nnvolume := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem
                (measurableSet_le WithTop.continuous_coe.measurable measurable_const)] with t ht
              rw [mul_assoc]; gcongr; exact hterm t ht
          _ = cumulativeIntegralAt a τ ω * (Sup ω) ^ p⁻¹ := by
              rw [lintegral_mul_const' _ _ hinv_top, cumulativeIntegralAt_eq_lintegral_le]
          _ ≤ ENNReal.ofReal M' * (Sup ω) ^ p⁻¹ := by gcongr
      calc _ ≤ (ENNReal.ofReal M' * (Sup ω) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow hint_le hp.le
        _ = c * Sup ω := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne']
  calc _ ≤ ∫⁻ ω, c * Sup ω ∂P := lintegral_mono_ae hpt
    _ = c * ∫⁻ ω, Sup ω ∂P := lintegral_const_mul' c Sup hc_top
    _ < ⊤ := ENNReal.mul_lt_top hc_top.lt_top hY.lintegral_lt_top

/-- Cutting off each coordinate `Z · i` of `Z ∈ MemWeightedPredictable` at a stopping time `τ`
yields a `TauCeti.LocallyBrownianIntegrable` integrand whenever `0 < p` and `0 ≤ θ`. -/
theorem MemWeightedPredictable.locallyBrownianIntegrable_coord {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {τ : Ω → WithTop ℝ≥0} {a : ℝ≥0 → Ω → ℝ} {d : ℕ} {p θ : ℝ}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : MemWeightedPredictable ℱ P τ a d p θ Z)
    (hp : 0 < p) (hθ : 0 ≤ θ) (hτ : IsStoppingTime ℱ τ) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then Z t ω i else 0) := by
  have hcut_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then Z t ω i else 0) :=
    IsStronglyPredictable.ite_le ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ)
      i).comp_stronglyMeasurable hZ.isStronglyPredictable) hτ
  refine ⟨hcut_pred, ?_⟩
  let g (ω : Ω) : ℝ≥0∞ := ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal (‖Z t ω‖ ^ 2) ∂nnvolume
  have hg_meas : Measurable g := measurable_setLIntegral_le hτ.measurable'
    (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp
      (hZ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const 2))
  have hg_le (ω : Ω) : g ω ≤ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
      EReal.exp ((θ : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal (‖Z t ω‖ ^ 2) ∂nnvolume := lintegral_mono fun t ↦ by
    have hexp : 1 ≤ EReal.exp ((θ : EReal) * (cumulativeIntegral a t ω : EReal)) :=
      EReal.one_le_exp_iff.mpr (mul_nonneg (EReal.coe_nonneg.mpr hθ) (EReal.coe_ennreal_nonneg _))
    calc ENNReal.ofReal (‖Z t ω‖ ^ 2) = 1 * ENNReal.ofReal (‖Z t ω‖ ^ 2) := (one_mul _).symm
      _ ≤ _ := by gcongr
  have hg_lt : ∫⁻ ω, (g ω) ^ (p / 2) ∂P < ⊤ :=
    (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hg_le ω) (by positivity)).trans_lt
      hZ.lintegral_lt_top
  have hae : ∀ᵐ ω ∂P, g ω < ⊤ := by
    filter_upwards [ae_lt_top (hg_meas.pow_const (p / 2)) hg_lt.ne] with ω hω
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hω; exact lt_irrefl ⊤ hω
  filter_upwards [hae] with ω hgω T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hsm : AEStronglyMeasurable
      (fun t : ℝ≥0 ↦ if (t : WithTop ℝ≥0) ≤ τ ω then Z t ω i else 0)
      (nnvolume.restrict (Set.Ioc 0 T)) :=
    ((hcut_pred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hsm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine lt_of_le_of_lt ?_ hgω
  rw [← lintegral_indicator measurableSet_Ioc]; dsimp only [g]
  rw [← lintegral_indicator (measurableSet_le WithTop.continuous_coe.measurable measurable_const)]
  refine lintegral_mono fun t ↦ ?_
  dsimp only; by_cases htT : t ∈ Set.Ioc 0 T
  · rw [Set.indicator_of_mem htT]; by_cases htτ : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [ite_eq_left htτ, Set.indicator_of_mem htτ, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Z t ω) i) 2)
    · rw [ite_eq_right htτ, eNorm_zero, zero_pow two_ne_zero]; exact zero_le
  · rw [Set.indicator_of_notMem htT]; exact zero_le

end WeightedSpaces

/-! ### Usual-augmentation invariance for multidimensional Brownian motion -/

section UsualAugmentation

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}

/-- Preservation of `IsFilteredIndepPreBrownian` under completion and null-augmentation. -/
theorem IsFilteredIndepPreBrownian.toNullAugment (hW : IsFilteredIndepPreBrownian ℱ W P) :
    @IsFilteredIndepPreBrownian ι (NullMeasurableSpace Ω P) inferInstance (ℱ.nullAugment P)
      (fun i t (ω : NullMeasurableSpace Ω P) ↦ W i t ω) P.completion := by
  have := hW.isProbabilityMeasure
  have hprob : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  refine ⟨hprob, fun i ↦ ⟨fun I ↦ ((hW.2.1 i).hasLaw I).completion⟩,
    fun i t ↦ (hW.2.2.1 i t).mono (ℱ.le_nullAugment P t) le_rfl, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S E hE
    have hcoe (A : Set (NullMeasurableSpace Ω P)) : P.completion A = P A :=
      Measure.completion_apply P A
    simp_rw [hcoe]; exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hW.2.2.2 hst).1 S hE
  · have hind : Indep (MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance)
        (ℱ.nullAugment P s) P := by
      rw [Filtration.nullAugment_apply]; exact (hW.2.2.2 hst).2.eventuallyMeasurableSpace_right
    change @Indep (NullMeasurableSpace Ω P) (MeasurableSpace.comap
      (fun (ω : NullMeasurableSpace Ω P) i ↦ W i t ω - W i s ω) inferInstance)
      (ℱ.nullAugment P s) inferInstance P.completion
    exact indep_completion_iff.mpr hind

/-- Preservation of countable-dimensional `IsFilteredIndepPreBrownian` under the usual
augmentation `(ℱ.nullAugment P).rightCont`. -/
theorem IsFilteredIndepPreBrownian.toRightCont_nullAugment [Countable ι]
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ i s, ∀ᵐ ω ∂P, ContinuousWithinAt (W i · ω) (Set.Ioi s) s) :
    @IsFilteredIndepPreBrownian ι (NullMeasurableSpace Ω P) inferInstance
      (ℱ.nullAugment P).rightCont (fun i t (ω : NullMeasurableSpace Ω P) ↦ W i t ω)
      P.completion :=
  (IsFilteredIndepPreBrownian.toNullAugment hW).rightCont hcont

/-- A countable-dimensional independent Brownian motion with measurable joint time-slices is
filtered independent pre-Brownian relative to its usual augmented natural filtration. -/
theorem IsIndepBrownian.isFilteredIndepPreBrownian_rightCont_nullAugment_natural [Countable ι]
    (hW : IsIndepBrownian W P) (hmeas : ∀ t, StronglyMeasurable (fun ω i ↦ W i t ω)) :
    @IsFilteredIndepPreBrownian ι (NullMeasurableSpace Ω P) inferInstance
      ((Filtration.natural (fun u ω i ↦ W i u ω) hmeas).nullAugment P).rightCont
      (fun i t (ω : NullMeasurableSpace Ω P) ↦ W i t ω) P.completion :=
  IsFilteredIndepPreBrownian.toRightCont_nullAugment
    (hW.toIsIndepPreBrownian.isFilteredIndepPreBrownian_natural hmeas)
    fun i _ ↦ (hW.ae_continuous i).mono fun _ hω ↦ hω.continuousAt.continuousWithinAt

end UsualAugmentation

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma not_isCadlag_spike_at_one :
    ¬ IsCadlag (fun t : ℝ≥0 ↦ if t = 1 then (1 : ℝ) else 0) := fun hc ↦ by
  have hev : (fun t : ℝ≥0 ↦ if t = 1 then (1 : ℝ) else 0) =ᶠ[𝓝[>] (1 : ℝ≥0)] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t); simp [ht.ne']
  have heq := tendsto_nhds_unique (hc.isRightContinuous 1) (tendsto_const_nhds.congr' hev.symm)
  norm_num at heq

private lemma erealExp_one_ne_top : EReal.exp ((1 : ℝ) : EReal) ≠ ⊤ := by
  rw [EReal.exp_coe]; exact ENNReal.ofReal_ne_top

private lemma lintegral_erealExp_const_Iic_top {c : ℝ} (hc : 0 ≤ c) (ω : ℝ) :
    ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)},
      EReal.exp ((c : EReal) * (cumulativeIntegral (fun _ _ ↦ (1 : ℝ)) t ω : EReal)) ∂nnvolume =
      ⊤ := by
  refine eq_top_iff.mpr (le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top
    tendsto_const_nhds fun n ↦ ?_)
  calc (n : ℝ≥0∞) = ∫⁻ _ in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), 1 ∂nnvolume := by
        rw [setLIntegral_const, nnvolume_Ioc, tsub_zero, ENNReal.coe_natCast, one_mul]
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), EReal.exp ((c : EReal) *
        (cumulativeIntegral (fun _ _ ↦ (1 : ℝ)) t ω : EReal)) ∂nnvolume :=
        lintegral_mono fun _ ↦ EReal.one_le_exp_iff.mpr
          (mul_nonneg (EReal.coe_nonneg.mpr hc) (EReal.coe_ennreal_nonneg _))
    _ ≤ _ := lintegral_mono_set fun _ _ ↦ by change (_ : WithTop ℝ≥0) ≤ ⊤; exact le_top

private lemma isCadlag_if_ge_one (c : ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then c else 0) := ⟨fun t ↦ by
  by_cases ht : (1 : ℝ≥0) ≤ t
  · exact (continuousWithinAt_const (b := c)).congr (fun s hs ↦ by simp [ht.trans hs.le])
      (by simp [ht])
  · push Not at ht; exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s (hs : s < 1); simp [hs.not_ge])
      (by simp [ht.not_ge]), fun t ↦ by
  by_cases ht : (1 : ℝ≥0) < t
  · exact ⟨c, tendsto_const_nhds.congr' (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s (hs : 1 < s); simp [hs.le])⟩
  · push Not at ht; exact ⟨0, tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t); simp [(hs.trans_le ht).not_ge])⟩⟩

/-- **Positive witness on Wiener space**: nontrivial random elements inhabit
`MemWeightedStoppingLp`, `MemWeightedSupProcess`, `MemWeightedIntProcess`,
`MemWeightedPredictable`, and `LocallyBrownianIntegrable`, and `piGluedWienerProcess (Fin 2)`
satisfies `IsFilteredIndepPreBrownian` on the usual augmented natural filtration. -/
private theorem exists_nontrivial_weightedSpace_witnesses :
    ∃ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁) (P₁ : @Measure Ω₁ m₁)
      (_ : @IsProbabilityMeasure Ω₁ m₁ P₁) (ℱ₁ : Filtration ℝ≥0 m₁)
      (τ₁ : Ω₁ → WithTop ℝ≥0) (hτ₁ : IsStoppingTime ℱ₁ τ₁)
      (a₁ : ℝ≥0 → Ω₁ → ℝ) (ξ₁ : Ω₁ → ℝ) (Y₁ : ℝ≥0 → Ω₁ → ℝ)
      (Z₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω₁ ∧ ξ₁ ≠ 0 ∧ Y₁ ≠ 0 ∧ Z₁ ≠ 0 ∧
        MemWeightedStoppingLp ℱ₁ P₁ hτ₁ a₁ 2 1 ξ₁ ∧
        MemWeightedSupProcess ℱ₁ P₁ τ₁ a₁ 2 1 Y₁ ∧
        MemWeightedIntProcess ℱ₁ P₁ τ₁ a₁ 2 1 Y₁ ∧
        MemWeightedPredictable ℱ₁ P₁ τ₁ a₁ 2 2 1 Z₁ ∧
        (∀ i : Fin 2, LocallyBrownianIntegrable ℱ₁ P₁
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ₁ ω then Z₁ t ω i else 0)) ∧
        (∃ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂) (P₂ : @Measure Ω₂ m₂)
          (ℱ₂ : Filtration ℝ≥0 (@NullMeasurableSpace.instMeasurableSpace Ω₂ m₂ P₂))
          (W₂ : Fin 2 → ℝ≥0 → NullMeasurableSpace Ω₂ P₂ → ℝ),
          Nontrivial Ω₂ ∧ @IsFilteredIndepPreBrownian (Fin 2) (NullMeasurableSpace Ω₂ P₂)
            inferInstance ℱ₂ W₂ P₂.completion) := by
  classical
  let Ω₁ := ℕ → C(unitInterval, ℝ)
  let hm₁ : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₁ := Filtration.natural gluedWienerProcess hm₁
  let τ₁ : Ω₁ → WithTop ℝ≥0 := fun _ ↦ (1 : ℝ≥0)
  let hτ₁ : IsStoppingTime ℱ₁ τ₁ := isStoppingTime_const ℱ₁ 1
  let a₁ : ℝ≥0 → Ω₁ → ℝ := fun _ _ ↦ 1
  let ξ₁ : Ω₁ → ℝ := gluedWienerProcess 1
  let Y₁ : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ if (1 : ℝ≥0) ≤ t then gluedWienerProcess 1 ω else 0
  let Z₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin 2) := fun t _ ↦
    WithLp.toLp 2 (fun _ : Fin 2 ↦ if t ≤ 1 then 1 else (0 : ℝ))
  have hnt₁ : Nontrivial Ω₁ := ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : Ω₁ ↦ f 0 0) h)⟩
  have hξ_ne : ξ₁ ≠ 0 := fun h ↦ by
    have h1 := congrFun h (fun _ : ℕ ↦ ⟨fun u : unitInterval ↦ (u : ℝ), continuous_subtype_val⟩)
    simp only [ξ₁, Pi.zero_apply] at h1; rw [gluedWienerProcess_const_coe] at h1; norm_num at h1
  have hY_ne : Y₁ ≠ 0 := fun h ↦ hξ_ne (by
    ext ω; have := congrFun (congrFun h 1) ω; simpa [Y₁, ξ₁] using this)
  have hZ_ne : Z₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0) (congrFun (congrFun h 0) 0)
    simp [Z₁] at this
  have hcum_t (t : ℝ≥0) (ω : Ω₁) : cumulativeIntegral a₁ t ω = (t : ℝ≥0∞) := by
    rw [cumulativeIntegral_apply]; simp [a₁, nnvolume_Ioc]
  have hcum_τ (ω : Ω₁) : cumulativeIntegralAt a₁ τ₁ ω = 1 := by
    rw [cumulativeIntegralAt_const, hcum_t]; simp
  have hW1_L2 : ∫⁻ ω, ENNReal.ofReal (|ξ₁ ω| ^ (2 : ℝ)) ∂stdWienerInfinitePi < ⊤ := by
    have hlt := ((isPreBrownianReal_gluedWienerProcess.hasLaw_eval 1).memLp
      (memLp_id_gaussianReal' 2 (by simp))).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hm₁ 1).aestronglyMeasurable] at hlt
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)] using hlt
  have hξ_mem : MemWeightedStoppingLp ℱ₁ stdWienerInfinitePi hτ₁ a₁ 2 1 ξ₁ := by
    refine ⟨?_, ?_⟩
    · let : MeasurableSpace Ω₁ := hτ₁.measurableSpace
      rw [show (hτ₁.measurableSpace : MeasurableSpace Ω₁) = ℱ₁ 1 from
        IsStoppingTime.measurableSpace_const ℱ₁ 1]; exact Filtration.stronglyAdapted_natural hm₁ 1
    · have heq (ω : Ω₁) : EReal.exp (((2 / 2 * 1 : ℝ) : EReal) *
          (cumulativeIntegralAt a₁ τ₁ ω : EReal)) * ENNReal.ofReal (|ξ₁ ω| ^ (2 : ℝ)) =
          EReal.exp ((1 : ℝ) : EReal) * ENNReal.ofReal (|ξ₁ ω| ^ (2 : ℝ)) := by
        rw [hcum_τ]; norm_num [ENNReal.coe_one]
      rw [lintegral_congr heq, lintegral_const_mul' _ _ erealExp_one_ne_top]
      exact ENNReal.mul_lt_top erealExp_one_ne_top.lt_top hW1_L2
  have hY_ad : Adapted ℱ₁ Y₁ := fun t _ hs ↦ by
    by_cases ht : (1 : ℝ≥0) ≤ t
    · simp only [Y₁, ht, ↓reduceIte]
      exact ℱ₁.mono ht _ ((Filtration.stronglyAdapted_natural hm₁ 1).measurable hs)
    · simp only [Y₁, ht, ↓reduceIte]; exact MeasurableSet.const _
  have hY_sup : MemWeightedSupProcess ℱ₁ stdWienerInfinitePi τ₁ a₁ 2 1 Y₁ := by
    refine ⟨hY_ad, fun ω ↦ isCadlag_if_ge_one (ξ₁ ω), ?_⟩
    have hbound (ω : Ω₁) : (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ₁ ω),
        EReal.exp (((2 / 2 * 1 : ℝ) : EReal) * (cumulativeIntegral a₁ t ω : EReal)) *
          ENNReal.ofReal (|Y₁ t ω| ^ (2 : ℝ))) ≤
        EReal.exp ((1 : ℝ) : EReal) * ENNReal.ofReal (|ξ₁ ω| ^ (2 : ℝ)) := by
      refine iSup₂_le fun t ht ↦ ?_; rw [hcum_t t ω]
      by_cases h1t : (1 : ℝ≥0) ≤ t
      · obtain rfl : t = 1 := le_antisymm (WithTop.coe_le_coe.mp ht) h1t; simp [Y₁, ξ₁]
      · simp [Y₁, h1t]
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_const_mul' _ _ erealExp_one_ne_top]
    exact ENNReal.mul_lt_top erealExp_one_ne_top.lt_top hW1_L2
  have hY_int : MemWeightedIntProcess ℱ₁ stdWienerInfinitePi τ₁ a₁ 2 1 Y₁ :=
    MemWeightedIntProcess.of_memWeightedSupProcess hY_sup zero_lt_two zero_le_one
      (Eventually.of_forall fun ω ↦ by rw [hcum_τ]; simp)
  have hZ_pred : IsStronglyPredictable ℱ₁ Z₁ :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun _ ↦
      Measurable.ite measurableSet_Iic measurable_const measurable_const)).comp
        ℱ₁.measurable_fst_predictable).stronglyMeasurable
  have hZ_mem : MemWeightedPredictable ℱ₁ stdWienerInfinitePi τ₁ a₁ 2 2 1 Z₁ := by
    refine ⟨hZ_pred, ?_⟩
    have hpt (ω : Ω₁) : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ₁ ω},
        EReal.exp ((1 : EReal) * (cumulativeIntegral a₁ t ω : EReal)) *
          ENNReal.ofReal (‖Z₁ t ω‖ ^ 2) ∂nnvolume) ^ ((2 : ℝ) / 2) ≤
        EReal.exp ((1 : ℝ) : EReal) * ENNReal.ofReal 2 := by
      have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ₁ ω} = Set.Iic (1 : ℝ≥0) := by
        ext t; exact WithTop.coe_le_one
      rw [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one, hset]
      calc _ ≤ ∫⁻ _ in Set.Iic (1 : ℝ≥0),
            EReal.exp ((1 : ℝ) : EReal) * ENNReal.ofReal 2 ∂nnvolume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Iic] with t (ht : t ≤ 1)
            refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal ?_)
            · rw [hcum_t t ω, one_mul]
              exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
                (ENNReal.coe_le_one_iff.mpr ht))
            · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Z₁, ht]; norm_num
        _ = EReal.exp ((1 : ℝ) : EReal) * ENNReal.ofReal 2 := by
            rw [setLIntegral_const, nnvolume_Iic, ENNReal.coe_one, mul_one]
    refine (lintegral_mono hpt).trans_lt ?_; rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top erealExp_one_ne_top.lt_top ENNReal.ofReal_lt_top
  let Ω₂ := Fin 2 → ℕ → C(unitInterval, ℝ)
  let hm₂ : ∀ t, StronglyMeasurable (fun ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i t ω) :=
    fun t ↦ (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  exact ⟨Ω₁, inferInstance, stdWienerInfinitePi, inferInstance, ℱ₁, τ₁, hτ₁, a₁, ξ₁, Y₁, Z₁,
    hnt₁, hξ_ne, hY_ne, hZ_ne, hξ_mem, hY_sup, hY_int, hZ_mem,
    fun i ↦ hZ_mem.locallyBrownianIntegrable_coord zero_lt_two zero_le_one hτ₁ i,
    ⟨Ω₂, inferInstance, piGluedWienerMeasure (Fin 2),
      ((Filtration.natural (fun u ω i ↦ piGluedWienerProcess (Fin 2) i u ω)
        hm₂).nullAugment (piGluedWienerMeasure (Fin 2))).rightCont,
      fun i t ω ↦ piGluedWienerProcess (Fin 2) i t ω, inferInstance,
      IsIndepBrownian.isFilteredIndepPreBrownian_rightCont_nullAugment_natural
        (isIndepBrownian_piGluedWienerProcess (Fin 2)) hm₂⟩⟩

/-- **Negative witnesses on nontrivial spaces**: on `(ℝ, gaussianReal 0 1)`, infinite cumulative
integrals at `τ = ⊤`, non-measurable terminal values, non-càdlàg paths, and optional
non-predictable processes each violate membership in the corresponding weighted spaces. -/
private theorem exists_nontrivial_weightedSpace_neg_witnesses :
    ∃ (ℱ₀ ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      (τ_top τ₁ : ℝ → WithTop ℝ≥0)
      (hτ_top : IsStoppingTime ℱ₀ τ_top) (hτ₀ : IsStoppingTime ℱ₀ (fun _ ↦ (0 : ℝ≥0)))
      (_ : IsStoppingTime ℱ₁ τ₁) (Y_nc : ℝ≥0 → ℝ → ℝ)
      (Z_np : ℝ≥0 → ℝ → EuclideanSpace ℝ (Fin 1)),
      Nontrivial ℝ ∧
        ¬ MemWeightedStoppingLp ℱ₀ (gaussianReal 0 1) hτ_top (fun _ _ ↦ 1) 2 1 (fun _ ↦ 1) ∧
        ¬ MemWeightedStoppingLp ℱ₀ (gaussianReal 0 1) hτ₀ (fun _ _ ↦ 1) 2 0 id ∧
        ¬ MemWeightedSupProcess ℱ₀ (gaussianReal 0 1) τ_top (fun _ _ ↦ 1) 2 1 (fun _ _ ↦ 1) ∧
        ¬ MemWeightedSupProcess ℱ₀ (gaussianReal 0 1) (fun _ ↦ (1 : ℝ≥0))
            (fun _ _ ↦ 1) 2 1 Y_nc ∧
        ¬ MemWeightedIntProcess ℱ₀ (gaussianReal 0 1) τ_top (fun _ _ ↦ 1) 2 1 (fun _ _ ↦ 1) ∧
        ¬ MemWeightedIntProcess ℱ₀ (gaussianReal 0 1) (fun _ ↦ (1 : ℝ≥0))
            (fun _ _ ↦ 1) 2 1 Y_nc ∧
        ¬ MemWeightedPredictable ℱ₀ (gaussianReal 0 1) τ_top (fun _ _ ↦ 1) 1 2 1
            (fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ 1)) ∧
        ¬ MemWeightedPredictable ℱ₁ (gaussianReal 0 1) τ₁ (fun _ _ ↦ 1) 1 2 0 Z_np := by
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl, fun _ ↦ bot_le⟩
  let ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    ⟨fun t ↦ if t < 1 then (⊥ : MeasurableSpace ℝ) else (inferInstance : MeasurableSpace ℝ),
      fun i j hij ↦ by
        dsimp only; by_cases hi : i < 1 <;> by_cases hj : j < 1
        · simp only [hi, hj, ↓reduceIte, le_rfl]
        · simp only [hi, hj, ↓reduceIte, bot_le]
        · exact absurd (lt_of_le_of_lt hij hj) hi
        · simp only [hi, hj, ↓reduceIte, le_rfl],
      fun t ↦ by split_ifs; exacts [bot_le, le_rfl]⟩
  let τ_top : ℝ → WithTop ℝ≥0 := fun _ ↦ ⊤
  let hτ_top : IsStoppingTime ℱ₀ τ_top := fun t ↦ by simp [τ_top]
  let hτ₀ : IsStoppingTime ℱ₀ (fun _ ↦ (0 : ℝ≥0)) := isStoppingTime_const ℱ₀ 0
  let τ₁ : ℝ → WithTop ℝ≥0 := fun _ ↦ (1 : ℝ≥0)
  let hτ₁ : IsStoppingTime ℱ₁ τ₁ := isStoppingTime_const ℱ₁ 1
  let Y_nc : ℝ≥0 → ℝ → ℝ := fun t _ ↦ if t = 1 then 1 else 0
  let Z_np : ℝ≥0 → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if t = 1 ∧ 0 ≤ ω then 1 else 0)
  have htop_cum (ω : ℝ) : cumulativeIntegralAt (fun _ _ ↦ (1 : ℝ)) τ_top ω = ⊤ :=
    cumulativeIntegralAt_eq_top_of_pos_of_eq_top zero_lt_one (fun _ ↦ le_rfl) rfl
  have hcum_t (t : ℝ≥0) (ω : ℝ) : cumulativeIntegral (fun _ _ ↦ (1 : ℝ)) t ω = (t : ℝ≥0∞) := by
    rw [cumulativeIntegral_apply]; simp [nnvolume_Ioc]
  refine ⟨ℱ₀, ℱ₁, τ_top, τ₁, hτ_top, hτ₀, hτ₁, Y_nc, Z_np, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hlt := h.lintegral_lt_top; simp_rw [htop_cum] at hlt
    simp [EReal.coe_ennreal_top] at hlt
  · intro h; have hsm := h.stronglyMeasurable; rw [IsStoppingTime.measurableSpace_const] at hsm
    rcases MeasurableSpace.measurableSet_bot_iff.mp
        (hsm.measurable (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))) with h0 | h1
    · have hmem : (0 : ℝ) ∈ id ⁻¹' Set.Ici (0 : ℝ) := le_rfl; rw [h0] at hmem; exact hmem
    · have hmem : (-1 : ℝ) ∈ id ⁻¹' Set.Ici (0 : ℝ) := h1 ▸ Set.mem_univ _; norm_num at hmem
  · intro h; have hlt := h.lintegral_lt_top
    have hsup (ω : ℝ) : (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ_top ω),
        EReal.exp (((2 / 2 * 1 : ℝ) : EReal) * (cumulativeIntegral (fun _ _ ↦ 1) t ω : EReal)) *
          ENNReal.ofReal (|(1 : ℝ)| ^ (2 : ℝ))) = ⊤ := by
      refine eq_top_iff.mpr (le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top
        tendsto_const_nhds fun n ↦ le_trans ?_ (le_iSup₂ (n : ℝ≥0) (le_top : _ ≤ τ_top ω)))
      rw [hcum_t (n : ℝ≥0) ω]
      simp only [show (2 / 2 * 1 : ℝ) = 1 by norm_num, EReal.coe_one, one_mul, abs_one,
        Real.one_rpow, ENNReal.ofReal_one, mul_one, ENNReal.coe_natCast]
      rw [show ((n : ℝ≥0∞) : EReal) = ((n : ℝ) : EReal) from rfl, EReal.exp_coe,
        ← ENNReal.ofReal_natCast n]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (n : ℝ)])
    simp_rw [hsup] at hlt; simp at hlt
  · intro h; exact not_isCadlag_spike_at_one (h.isCadlag 0)
  · intro h; have hlt := h.lintegral_lt_top
    have hinf (ω : ℝ) : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ_top ω}, ENNReal.ofReal (1 : ℝ) *
        EReal.exp (((1 / 2 : ℝ) : EReal) * (cumulativeIntegral (fun _ _ ↦ 1) t ω : EReal)) *
        ENNReal.ofReal |(1 : ℝ)| ∂nnvolume) ^ (2 : ℝ) = ⊤ := by
      have heq : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ_top ω}, ENNReal.ofReal (1 : ℝ) *
          EReal.exp (((1 / 2 : ℝ) : EReal) * (cumulativeIntegral (fun _ _ ↦ 1) t ω : EReal)) *
          ENNReal.ofReal |(1 : ℝ)| ∂nnvolume) = ⊤ := by
        simpa only [ENNReal.ofReal_one, one_mul, abs_one, mul_one] using
          lintegral_erealExp_const_Iic_top (by positivity : (0 : ℝ) ≤ 1 / 2) ω
      rw [heq, ENNReal.top_rpow_of_pos zero_lt_two]
    simp_rw [hinf] at hlt; simp at hlt
  · intro h; exact not_isCadlag_spike_at_one (h.isCadlag 0)
  · intro h; have hlt := h.lintegral_lt_top
    have hinf (ω : ℝ) : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ_top ω},
        EReal.exp (((1 : ℝ) : EReal) * (cumulativeIntegral (fun _ _ ↦ 1) t ω : EReal)) *
          ENNReal.ofReal (‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2) ∂nnvolume) ^
          ((2 : ℝ) / 2) = ⊤ := by
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [hnorm, show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.ofReal_one]
      dsimp only [τ_top]
      simpa only [mul_one] using lintegral_erealExp_const_Iic_top zero_le_one ω
    dsimp only at hlt; rw [lintegral_congr hinf] at hlt; simp at hlt
  · intro h
    have hm_set : MeasurableSet[ℱ₁.predictable] ({(1 : ℝ≥0)} ×ˢ Set.Ici (0 : ℝ)) := by
      have hpre : Function.uncurry Z_np ⁻¹'
          {v : EuclideanSpace ℝ (Fin 1) | v 0 = 1} = {(1 : ℝ≥0)} ×ˢ Set.Ici (0 : ℝ) := by
        ext ⟨t, ω⟩; simp [Z_np]
      rw [← hpre]; exact h.isStronglyPredictable.measurable
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable (measurableSet_singleton 1))
    let φ : ℝ≥0 × ℝ → ℝ≥0 × ℝ := fun p ↦ if p.1 ≤ 1 then (p.1, 0) else p
    have hle : ℱ₁.predictable ≤ MeasurableSpace.comap φ ⊤ := by
      refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) fun s A hA ↦ ?_
      · change MeasurableSet[if (0 : ℝ≥0) < 1 then (⊥ : MeasurableSpace ℝ) else
            inferInstance] A at hA
        rw [ite_eq_left zero_lt_one] at hA
        rcases MeasurableSpace.measurableSet_bot_iff.mp hA with h0 | h1
        · rw [h0]; simp
        · rw [h1]; refine ⟨{0} ×ˢ Set.univ, trivial, ?_⟩
          ext ⟨t, ω⟩; by_cases ht1 : t ≤ 1 <;> simp [φ, ht1]
      · by_cases hs : s < 1
        · change MeasurableSet[if s < 1 then (⊥ : MeasurableSpace ℝ) else inferInstance] A at hA
          rw [ite_eq_left hs] at hA
          rcases MeasurableSpace.measurableSet_bot_iff.mp hA with h0 | h1
          · rw [h0]; simp
          · rw [h1]; refine ⟨Set.Ioi s ×ˢ Set.univ, trivial, ?_⟩
            ext ⟨t, ω⟩; by_cases ht1 : t ≤ 1 <;> simp [φ, ht1]
        · push Not at hs; refine ⟨Set.Ioi s ×ˢ A, trivial, ?_⟩; ext ⟨t, ω⟩
          by_cases ht1 : t ≤ 1
          · have hnst : ¬ s < t := not_lt_of_ge (ht1.trans hs); simp [φ, ht1, hnst]
          · simp [φ, ht1]
    obtain ⟨S, -, hS⟩ := hle _ hm_set
    have h0 : φ ((1 : ℝ≥0), (0 : ℝ)) ∈ S := by
      have : ((1 : ℝ≥0), (0 : ℝ)) ∈ φ ⁻¹' S := by rw [hS]; simp
      exact this
    have h1 : ((1 : ℝ≥0), (-1 : ℝ)) ∈ φ ⁻¹' S := by simpa [φ] using h0
    rw [hS] at h1; norm_num at h1

end Witnesses

end PaperLib.ProbabilityTheory
