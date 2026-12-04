module

public import PaperLib.Probability.LargeDeviations.SetMapRate
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight

import Mathlib.MeasureTheory.Measure.Support

/-!
# Large Deviation $\Gamma$-Convergence Space $\mathcal{W}(X)$ and Cocompact Equicoercivity

This module constructs Mariani's unified large-deviation space $\mathcal{W}(X)$ embedding into the
regular set-map space $\mathcal{L}(X)$ (`RegularSetMapSpace X`) and characterizes tightness and
cocompact equicoercivity in terms of `IsTightMeasureSet` and `IsExponentiallyTight`:

1. **Equivalence relation $\sim$ and unified space `LDGammaQuotient X`**:
   - For inner-regular probability measures on a Hausdorff space with measurable open sets, any
     measure taking values in $\{0, 1\}$ on compact sets is a Dirac mass
     (`eq_dirac_of_measure_compact_eq_zero_or_one`, without `HereditarilyLindelofSpace`).
   - On `(0, ∞) × ProbabilityMeasure X`, $(a, \mu) \sim (a', \mu')$ iff $(a, \mu) = (a', \mu')$
     or $\mu = \mu' = \delta_x$, which is equivalent to
     `logMeasureSetMap a μ = logMeasureSetMap a' μ'`
     (`scaledMeasureRel_iff_logMeasureSetMap_eq`).
   - Exact overlap between measures and rate functionals:
     `logMeasureSetMap a μ = infRateSetMap I ↔ ∃ x, μ = δ_x ∧ I = indicator ({x}ᶜ) ⊤`
     (`logMeasureSetMap_eq_infRateSetMap_iff_dirac`).
   - The intrinsic quotient `LDGammaQuotient X` of `((0, ∞) × ProbabilityMeasure X) ⊕ LSCMap X`
     embeds topologically into `RegularSetMapSpace X` (via `ldGammaQuotientToRegularSetMap`) and
     is `T0Space` and `T1Space`.
2. **Tightness and cocompact equicoercivity**:
   - `IsTightSetMapSeq` and its equivalence with `IsTightMeasureSet` at fixed positive speed
     (`isTightSetMapSeq_logMeasureSetMap_iff_isTightMeasureSet`).
   - `IsCocompactCoerciveSetMapSeq`, `IsCocompactEquicoerciveSet`, and
     `IsCocompactEquicoerciveLDSet`, together with the exact equivalence
     `isCocompactCoerciveSetMapSeq_logMeasureSetMap_iff_isExponentiallyTight` linking cocompact
     coercivity of $l_{a_n,\mu_n}$ with `IsExponentiallyTight atTop (invSpeed a) μ`.
3. **Dal Maso equicoercivity vacuity and locally compact metrizability** (with Polish-space
   metrizability under a uniform positive speed lower bound in
   `PaperLib.Probability.LargeDeviations.LDGammaMetrizable` and the Baire-space counterexample
   in `PaperLib.Probability.LargeDeviations.LDGammaCounterexample`):
   - **Equicoercivity vacuity on `Compacts X`
     (`compactSpace_of_isEquicoerciveSet_regularSetMap`)**: literal Dal Maso sublevel
     equicoercivity (`LSCMap.IsEquicoerciveSet`) on `Compacts X` forces `CompactSpace X` whenever
     any member takes a finite value (witnessed concretely on `ℝ` by
     `ofLogMeasure 1 (dirac 0)` in `not_isEquicoerciveSet_dirac_real`).
   - **Locally compact metrizability (`metrizableSpace_regularSetMap_of_locallyCompact`)**: on
     any locally compact, Hausdorff, second-countable space $X$, the entire space
     `RegularSetMapSpace X` (and hence `LDGammaQuotient X` and every subspace of it) is
     `MetrizableSpace`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Probability.LargeDeviations.eq_dirac_of_measure_compact_eq_zero_or_one`,
  `PaperLib.Probability.LargeDeviations.biInf_disjoint_logMeasureSetMap_eq`,
  `PaperLib.Probability.LargeDeviations.ScaledMeasureRel`,
  `PaperLib.Probability.LargeDeviations.ScaledMeasureSetoid`,
  `PaperLib.Probability.LargeDeviations.ScaledMeasureSpace`,
  `PaperLib.Probability.LargeDeviations.scaledMeasureRel_iff_logMeasureSetMap_eq`,
  `PaperLib.Probability.LargeDeviations.logMeasureSetMap_eq_infRateSetMap_iff_dirac`.
- `PaperLib.Probability.LargeDeviations.LDGammaRaw`,
  `PaperLib.Probability.LargeDeviations.ldGammaRawToSetMap`,
  `PaperLib.Probability.LargeDeviations.LDGammaSetoid`,
  `PaperLib.Probability.LargeDeviations.LDGammaQuotient`,
  `PaperLib.Probability.LargeDeviations.ldGammaMeasure`,
  `PaperLib.Probability.LargeDeviations.ldGammaRate`,
  `PaperLib.Probability.LargeDeviations.ldGammaQuotientToSetMap`,
  `PaperLib.Probability.LargeDeviations.ldGammaQuotientToSetMap_injective`,
  `PaperLib.Probability.LargeDeviations.ldGammaMeasure_eq_iff`,
  `PaperLib.Probability.LargeDeviations.ldGammaMeasure_eq_ldGammaRate_iff`,
  `PaperLib.Probability.LargeDeviations.ldGammaRate_injective`,
  `PaperLib.Probability.LargeDeviations.ldGammaQuotientToRegularSetMap`,
  `PaperLib.Probability.LargeDeviations.isEmbedding_ldGammaQuotientToRegularSetMap`,
  `PaperLib.Probability.LargeDeviations.instT1SpaceLDGammaQuotient`.
- `PaperLib.Probability.LargeDeviations.IsTightSetMapSeq`,
  `PaperLib.Probability.LargeDeviations.IsCocompactCoerciveSetMapSeq`,
  `PaperLib.Probability.LargeDeviations.IsCocompactEquicoerciveSet`,
  `PaperLib.Probability.LargeDeviations.IsCocompactEquicoerciveLDSet`,
  `PaperLib.Probability.LargeDeviations.isTightSetMapSeq_logMeasureSetMap_iff_isTightMeasureSet`,
  and (in `PaperLib.Probability.LargeDeviations`)
  `isCocompactCoerciveSetMapSeq_logMeasureSetMap_iff_isExponentiallyTight`.
- `PaperLib.Probability.LargeDeviations.compactSpace_of_isEquicoerciveSet_regularSetMap`,
  `PaperLib.Probability.LargeDeviations.not_isEquicoerciveSet_dirac_real`,
  `PaperLib.Probability.LargeDeviations.metrizableSpace_regularSetMap_of_locallyCompact`,
  `PaperLib.Probability.LargeDeviations.metrizableSpace_ldGammaQuotient_of_locallyCompact`.

## References

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, New York, 1999,
  doi:10.1002/9780470316962.
- G. Dal Maso, *An Introduction to $\Gamma$-Convergence*, Birkhäuser Boston, 1993,
  doi:10.1007/978-1-4612-0327-8.
- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  New York, 1998, doi:10.1007/978-1-4612-5320-4.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.Probability.LargeDeviations

/-! ### Part 1: Dirac Characterization, Equivalence Relation $\sim$, and `LDGammaQuotient` -/

section Identification

variable {X : Type*}

/-- If an inner-regular probability measure `μ` on a Hausdorff space with measurable open sets
takes only the values `0` and `1` on compact sets, then `μ = Measure.dirac x` for a unique
`x : X`. -/
theorem eq_dirac_of_measure_compact_eq_zero_or_one [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.InnerRegular] (h01 : ∀ K : Compacts X, μ (K : Set X) = 0 ∨ μ (K : Set X) = 1) :
    ∃! x : X, μ = Measure.dirac x := by
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : μ Set.univ = 1 := measure_univ
    have h0 : μ Set.univ = 0 := by
      have hc : (μ.support)ᶜ = Set.univ := by rw [hemp, compl_empty]
      simpa [hc] using Measure.measure_compl_support_of_innerRegular (μ := μ)
    exact zero_ne_one (h0.symm.trans h1)
  obtain ⟨x, hx⟩ := hsupp_ne
  have hμx : μ = Measure.dirac x := by
    have hsupp : μ.support ⊆ {x} := by
      intro y hy
      by_contra hyx
      obtain ⟨V, U, hVopen, hUopen, hxV, hyU, hdisj⟩ := t2_separation (Ne.symm hyx)
      have hμV : 0 < μ V := (Measure.mem_support_iff_forall x).1 hx V (hVopen.mem_nhds hxV)
      obtain ⟨K, hKV, hKcomp, hμKpos⟩ :=
        Measure.InnerRegular.innerRegular hVopen.measurableSet 0 hμV
      have hμK1 : μ K = 1 := (h01 ⟨K, hKcomp⟩).resolve_left hμKpos.ne'
      have hUKc : U ⊆ Kᶜ := hdisj.symm.subset_compl_right.trans (compl_subset_compl.2 hKV)
      have hμKc : μ Kᶜ = 0 := by
        rw [prob_compl_eq_one_sub hKcomp.isClosed.measurableSet, hμK1, tsub_self]
      have hμU0 : μ U = 0 := le_antisymm ((measure_mono hUKc).trans hμKc.le) zero_le
      exact ((Measure.mem_support_iff_forall y).1 hy U (hUopen.mem_nhds hyU)).ne' hμU0
    have hcompl0 : μ ({x} : Set X)ᶜ = 0 :=
      le_antisymm ((measure_mono (compl_subset_compl.2 hsupp)).trans
        (Measure.measure_compl_support_of_innerRegular (μ := μ)).le) zero_le
    ext A hA
    by_cases hxA : x ∈ A
    · rw [Measure.dirac_apply' x hA, Set.indicator_of_mem hxA, Pi.one_apply]
      have huniv : A ∪ ({x} : Set X)ᶜ = Set.univ := by
        ext z; by_cases hzx : z = x <;> simp [hzx, hxA]
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = μ (A ∪ ({x} : Set X)ᶜ) := by rw [huniv, measure_univ]
        _ ≤ μ A + μ ({x} : Set X)ᶜ := measure_union_le _ _
        _ = μ A := by rw [hcompl0, add_zero]
    · rw [Measure.dirac_apply' x hA, Set.indicator_of_notMem hxA]
      have hsub : A ⊆ ({x} : Set X)ᶜ := fun z hz hzx ↦ hxA (mem_singleton_iff.1 hzx ▸ hz)
      exact le_antisymm ((measure_mono hsub).trans hcompl0.le) zero_le
  refine ⟨x, hμx, fun y hy ↦ ?_⟩
  have hdir : Measure.dirac x ({x} : Set X) = Measure.dirac y ({x} : Set X) :=
    congrArg (fun ν : Measure X ↦ ν ({x} : Set X)) (hμx.symm.trans hy)
  rw [Measure.dirac_apply' x isClosed_singleton.measurableSet,
    Measure.dirac_apply' y isClosed_singleton.measurableSet,
    Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply] at hdir
  by_contra hyx
  rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.1 hyx)] at hdir
  exact one_ne_zero hdir

/-- For an inner-regular measure `μ` and `0 < a`, the infimum of `logMeasureSetMap a μ C` over
compact sets `C` disjoint from `K` equals the scaled logarithmic measure of `Kᶜ`. -/
theorem biInf_disjoint_logMeasureSetMap_eq [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {a : ℝ} (ha : 0 < a) (μ : Measure X) [μ.InnerRegular]
    (K : Compacts X) :
    (⨅ (C : Compacts X) (_ : Disjoint (C : Set X) (K : Set X)), logMeasureSetMap a μ C) =
      (-(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)ᶜ))).toENNReal := by
  have hKc : MeasurableSet (K : Set X)ᶜ := K.isCompact.isClosed.measurableSet.compl
  have hsup : μ (K : Set X)ᶜ =
      ⨆ (C : Compacts X) (_ : Disjoint (C : Set X) (K : Set X)), μ (C : Set X) := by
    rw [Measure.InnerRegular.innerRegular.measure_eq_iSup hKc]
    refine le_antisymm (iSup₂_le fun S hSK ↦ iSup_le fun hSc ↦ ?_)
      (iSup₂_le fun C hdisj ↦ ?_)
    · exact le_iSup₂_of_le (⟨S, hSc⟩ : Compacts X)
        (subset_compl_iff_disjoint_right.1 hSK) le_rfl
    · exact le_iSup₂_of_le (C : Set X) hdisj.subset_compl_right (le_iSup_of_le C.isCompact le_rfl)
  refine le_antisymm ?_ (le_iInf₂ fun C hdisj ↦ ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact le_top
    lift c to ℝ≥0 using hc_top
    by_cases hgt : ENNReal.ofReal (Real.exp (-a * (c : ℝ))) < μ (K : Set X)ᶜ
    · rw [hsup] at hgt
      obtain ⟨C, hC⟩ := lt_iSup_iff.1 hgt
      obtain ⟨hdisj, hμC⟩ := lt_iSup_iff.1 hC
      exact (iInf₂_le C hdisj).trans ((logMeasureSetMap_le_coe_iff ha μ C c).2 hμC.le)
    · push Not at hgt
      exfalso
      have hlog : ENNReal.log (μ (K : Set X)ᶜ) ≤ ((-a * (c : ℝ) : ℝ) : EReal) := by
        have := ENNReal.log_monotone hgt
        rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at this
      have hmul : (((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)ᶜ)) ≤
          ((-(c : ℝ) : ℝ) : EReal) := by
        calc ((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)ᶜ)
            ≤ ((a⁻¹ : ℝ) : EReal) * ((-a * (c : ℝ) : ℝ) : EReal) :=
              mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 (inv_nonneg.2 ha.le))
          _ = (((a⁻¹ * (-a * (c : ℝ)) : ℝ) : EReal)) := (EReal.coe_mul _ _).symm
          _ = ((-(c : ℝ) : ℝ) : EReal) := by congr 1; field_simp [ha.ne']
      have hneg : ((c : ℝ≥0∞) : EReal) ≤
          -(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)ᶜ)) := by
        have h1 := EReal.neg_le_neg_iff.2 hmul
        rw [EReal.coe_neg, neg_neg] at h1
        exact h1
      have hle : (c : ℝ≥0∞) ≤
          (-(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)ᶜ))).toENNReal := by
        simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hneg
      exact hc.not_ge hle
  · rw [logMeasureSetMap_eq_of_pos ha]
    refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 ?_)
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hdisj.subset_compl_right))
      (EReal.coe_nonneg.2 (inv_nonneg.2 ha.le))

private lemma measure_compact_eq_zero_or_one_of_logMeasureSetMap_eq_of_lt [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {a a' : ℝ} (ha : 0 < a)
    (hlt : a < a') (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [μ.InnerRegular] [μ'.InnerRegular] (heq : logMeasureSetMap a μ = logMeasureSetMap a' μ')
    (K : Compacts X) :
    μ (K : Set X) = 0 ∨ μ (K : Set X) = 1 := by
  have ha' : 0 < a' := ha.trans hlt
  by_contra! hnot
  obtain ⟨hne0, hne1⟩ := hnot
  have hμK_pos : 0 < μ (K : Set X) := pos_iff_ne_zero.2 hne0
  have hμK_lt1 : μ (K : Set X) < 1 := lt_of_le_of_ne prob_le_one hne1
  have hμKc_pos : 0 < μ (K : Set X)ᶜ := by
    rw [prob_compl_eq_one_sub K.isCompact.isClosed.measurableSet]; exact tsub_pos_of_lt hμK_lt1
  have hμKc_lt1 : μ (K : Set X)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub K.isCompact.isClosed.measurableSet]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne0
  have hstrict : ∀ {A : Set X},
      (-(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ A))).toENNReal =
        (-(((a'⁻¹ : ℝ) : EReal) * ENNReal.log (μ' A))).toENNReal →
      0 < μ A → μ A < 1 → μ' A < μ A := by
    intro A hAeq hApos hAlt1
    have hA_top : μ A ≠ ⊤ := hAlt1.ne_top
    have hA_rpos : 0 < (μ A).toReal := ENNReal.toReal_pos hApos.ne' hA_top
    have hA_rlt1 : (μ A).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hA_top ENNReal.one_ne_top).2 hAlt1
    have hlog_neg : Real.log (μ A).toReal < 0 := Real.log_neg hA_rpos hA_rlt1
    have hlhs : (-(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ A))).toENNReal =
        ENNReal.ofReal (-(a⁻¹ * Real.log (μ A).toReal)) := by
      rw [ENNReal.log_pos_real hApos.ne' hA_top, ← EReal.coe_mul, ← EReal.coe_neg]; rfl
    have hA'_ne0 : μ' A ≠ 0 := by
      intro h0
      rw [hlhs, h0, ENNReal.log_zero,
        EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 ha'))] at hAeq
      simp at hAeq
    have hA'_top : μ' A ≠ ⊤ := measure_ne_top μ' A
    have hA'_rpos : 0 < (μ' A).toReal := ENNReal.toReal_pos hA'_ne0 hA'_top
    have hA'_rle1 : (μ' A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ') (s := A))
    have hrhs : (-(((a'⁻¹ : ℝ) : EReal) * ENNReal.log (μ' A))).toENNReal =
        ENNReal.ofReal (-(a'⁻¹ * Real.log (μ' A).toReal)) := by
      rw [ENNReal.log_pos_real hA'_ne0 hA'_top, ← EReal.coe_mul, ← EReal.coe_neg]; rfl
    rw [hlhs, hrhs] at hAeq
    have hpos_lhs : 0 < -(a⁻¹ * Real.log (μ A).toReal) :=
      neg_pos.2 (mul_neg_of_pos_of_neg (inv_pos.2 ha) hlog_neg)
    have hnonneg_rhs : 0 ≤ -(a'⁻¹ * Real.log (μ' A).toReal) :=
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ha'.le)
        (Real.log_nonpos hA'_rpos.le hA'_rle1))
    have hreal_eq : -(a⁻¹ * Real.log (μ A).toReal) = -(a'⁻¹ * Real.log (μ' A).toReal) :=
      (ENNReal.ofReal_eq_ofReal_iff hpos_lhs.le hnonneg_rhs).1 hAeq
    have hlog_lt : Real.log (μ' A).toReal < Real.log (μ A).toReal := by
      have h1 : a' * (a⁻¹ * Real.log (μ A).toReal) = Real.log (μ' A).toReal := by
        have := congrArg (fun t : ℝ ↦ a' * (-t)) hreal_eq
        field_simp [ha'.ne'] at this ⊢
        linarith
      rw [← h1]
      have hratio : 1 < a' * a⁻¹ := by
        rw [← div_eq_mul_inv, one_lt_div ha]; exact hlt
      nlinarith
    rw [← ENNReal.ofReal_toReal hA'_top, ← ENNReal.ofReal_toReal hA_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hA_rpos).2
      ((Real.log_lt_log_iff hA'_rpos hA_rpos).1 hlog_lt)
  have hK_eq : (-(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)))).toENNReal =
      (-(((a'⁻¹ : ℝ) : EReal) * ENNReal.log (μ' (K : Set X)))).toENNReal := by
    have := congrFun heq K
    rwa [logMeasureSetMap_eq_of_pos ha, logMeasureSetMap_eq_of_pos ha'] at this
  have hKc_eq : (-(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)ᶜ))).toENNReal =
      (-(((a'⁻¹ : ℝ) : EReal) * ENNReal.log (μ' (K : Set X)ᶜ))).toENNReal := by
    rw [← biInf_disjoint_logMeasureSetMap_eq ha μ K,
      ← biInf_disjoint_logMeasureSetMap_eq ha' μ' K, heq]
  have hlt1 := hstrict hK_eq hμK_pos hμK_lt1
  have hlt2 := hstrict hKc_eq hμKc_pos hμKc_lt1
  have hsum := ENNReal.add_lt_add hlt1 hlt2
  rw [measure_add_measure_compl K.isCompact.isClosed.measurableSet,
    measure_add_measure_compl K.isCompact.isClosed.measurableSet,
    measure_univ, measure_univ] at hsum
  exact lt_irrefl 1 hsum

/-- Mariani's equivalence relation `(a, μ) ~ (a', μ')` on `(0, ∞) × ProbabilityMeasure X`:
identifying identical pairs and all positive-speed scalings of the same Dirac mass. -/
@[expose]
def ScaledMeasureRel [MeasurableSpace X]
    (p q : {a : ℝ // 0 < a} × ProbabilityMeasure X) : Prop :=
  p = q ∨ ∃ x : X, (p.2 : Measure X) = Measure.dirac x ∧ (q.2 : Measure X) = Measure.dirac x

/-- Definitional expansion of `ScaledMeasureRel`. -/
theorem scaledMeasureRel_def [MeasurableSpace X]
    (p q : {a : ℝ // 0 < a} × ProbabilityMeasure X) :
    ScaledMeasureRel p q =
      (p = q ∨ ∃ x : X, (p.2 : Measure X) = Measure.dirac x ∧
        (q.2 : Measure X) = Measure.dirac x) :=
  rfl

/-- Logical characterization of `ScaledMeasureRel`. -/
@[grind =]
theorem scaledMeasureRel_iff [MeasurableSpace X]
    {p q : {a : ℝ // 0 < a} × ProbabilityMeasure X} :
    ScaledMeasureRel p q ↔
      p = q ∨ ∃ x : X, (p.2 : Measure X) = Measure.dirac x ∧
        (q.2 : Measure X) = Measure.dirac x :=
  Iff.rfl

/-- `ScaledMeasureRel` is an equivalence relation. -/
theorem equivalence_scaledMeasureRel [MeasurableSpace X] :
    Equivalence (ScaledMeasureRel (X := X)) where
  refl _ := Or.inl rfl
  symm := by
    rintro _ _ (rfl | ⟨x, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, h2, h1⟩
  trans := by
    rintro _ _ _ (rfl | ⟨x, h1, h2⟩) (rfl | ⟨y, h3, h4⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨y, h3, h4⟩
    · exact Or.inr ⟨x, h1, h2⟩
    · exact Or.inr ⟨x, h1, h4.trans (h3.symm.trans h2)⟩

/-- Setoid on `{a : ℝ // 0 < a} × ProbabilityMeasure X` generated by `ScaledMeasureRel`. -/
@[expose]
def ScaledMeasureSetoid (X : Type*) [MeasurableSpace X] :
    Setoid ({a : ℝ // 0 < a} × ProbabilityMeasure X) :=
  ⟨ScaledMeasureRel, equivalence_scaledMeasureRel⟩

/-- Mariani's space $\mathcal{U}(X) := ((0, \infty) \times \mathcal{P}(X)) / {\sim}$. -/
@[expose]
def ScaledMeasureSpace (X : Type*) [MeasurableSpace X] : Type _ :=
  Quotient (ScaledMeasureSetoid X)

/-- **Exact equivalence characterization of $\sim$**: for inner-regular probability measures on a
Hausdorff space with measurable open sets, `(a, μ) ~ (a', μ') ↔ logMeasureSetMap a μ =
logMeasureSetMap a' μ'`. -/
theorem scaledMeasureRel_iff_logMeasureSetMap_eq [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (p q : {a : ℝ // 0 < a} × ProbabilityMeasure X)
    (hp : (p.2 : Measure X).InnerRegular) (hq : (q.2 : Measure X).InnerRegular) :
    ScaledMeasureRel p q ↔
      logMeasureSetMap (p.1 : ℝ) (p.2 : Measure X) =
        logMeasureSetMap (q.1 : ℝ) (q.2 : Measure X) := by
  have : (p.2 : Measure X).InnerRegular := hp
  have : (q.2 : Measure X).InnerRegular := hq
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro (rfl | ⟨x, hpx, hqx⟩)
    · rfl
    · rw [hpx, hqx]; exact logMeasureSetMap_dirac_eq p.1.2 q.1.2 x
  · rcases lt_trichotomy (p.1 : ℝ) (q.1 : ℝ) with hlt | ha_eq | hgt
    · obtain ⟨x, hpx, -⟩ := eq_dirac_of_measure_compact_eq_zero_or_one (p.2 : Measure X)
        (measure_compact_eq_zero_or_one_of_logMeasureSetMap_eq_of_lt p.1.2 hlt
          (p.2 : Measure X) (q.2 : Measure X) heq)
      have hqx : (q.2 : Measure X) = Measure.dirac x := by
        have hdir : (Measure.dirac x).InnerRegular := hpx ▸ inferInstance
        exact logMeasureSetMap_injective_measure q.1.2 (by
          rw [← heq, hpx, logMeasureSetMap_dirac_eq p.1.2 q.1.2 x])
      exact Or.inr ⟨x, hpx, hqx⟩
    · have hpq : (p.2 : Measure X) = (q.2 : Measure X) := by
        rw [ha_eq] at heq
        exact logMeasureSetMap_injective_measure q.1.2 heq
      exact Or.inl (Prod.ext (Subtype.ext ha_eq) (Subtype.ext hpq))
    · obtain ⟨x, hqx, -⟩ := eq_dirac_of_measure_compact_eq_zero_or_one (q.2 : Measure X)
        (measure_compact_eq_zero_or_one_of_logMeasureSetMap_eq_of_lt q.1.2 hgt
          (q.2 : Measure X) (p.2 : Measure X) heq.symm)
      have hpx : (p.2 : Measure X) = Measure.dirac x := by
        have hdir : (Measure.dirac x).InnerRegular := hqx ▸ inferInstance
        exact logMeasureSetMap_injective_measure p.1.2 (by
          rw [heq, hqx, logMeasureSetMap_dirac_eq q.1.2 p.1.2 x])
      exact Or.inr ⟨x, hpx, hqx⟩

/-- **Exact overlap between measures and rate functionals**: for an inner-regular probability
measure `μ` on a Hausdorff space with measurable open sets, `0 < a`, and `I : X → ℝ≥0∞`,
`logMeasureSetMap a μ = infRateSetMap I` holds if and only if `μ = Measure.dirac x` and
`I = Set.indicator ({x}ᶜ) (fun _ ↦ ⊤)` for some `x : X`. -/
theorem logMeasureSetMap_eq_infRateSetMap_iff_dirac [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {a : ℝ} (ha : 0 < a) (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.InnerRegular] (I : X → ℝ≥0∞) :
    logMeasureSetMap a μ = infRateSetMap I ↔
      ∃ x : X, μ = Measure.dirac x ∧ I = Set.indicator ({x}ᶜ) (fun _ ↦ (⊤ : ℝ≥0∞)) := by
  refine ⟨fun heq ↦ ?_,
    fun ⟨x, hμ, hI⟩ ↦ hμ ▸ hI ▸ logMeasureSetMap_dirac_eq_infRateSetMap_indicator ha x⟩
  have h01 : ∀ K : Compacts X, μ (K : Set X) = 0 ∨ μ (K : Set X) = 1 := by
    intro K
    by_cases hK0 : μ (K : Set X) = 0
    · exact Or.inl hK0
    · refine Or.inr ?_
      have hKc0 : μ (K : Set X)ᶜ = 0 := by
        rw [Measure.InnerRegular.innerRegular.measure_eq_iSup
          K.isCompact.isClosed.measurableSet.compl]
        refine iSup₂_eq_bot.2 fun S hSK ↦ iSup_eq_bot.2 fun hSc ↦ ?_
        let C : Compacts X := ⟨S, hSc⟩
        have hdisj : Disjoint (K : Set X) S := (subset_compl_iff_disjoint_right.1 hSK).symm
        have hsup := congrFun heq (K ⊔ C)
        rw [infRateSetMap_sup, ← heq] at hsup
        rcases min_choice (logMeasureSetMap a μ K) (logMeasureSetMap a μ C) with hmin | hmin
        · rw [hmin] at hsup
          have hμeq := measure_eq_of_logMeasureSetMap_eq ha prob_le_one prob_le_one hsup
          change μ ((K : Set X) ∪ S) = μ (K : Set X) at hμeq
          rw [measure_union hdisj hSc.isClosed.measurableSet] at hμeq
          exact (ENNReal.add_right_inj (measure_ne_top μ (K : Set X))).1 (by simpa using hμeq)
        · rw [hmin] at hsup
          have hμeq := measure_eq_of_logMeasureSetMap_eq ha prob_le_one prob_le_one hsup
          change μ ((K : Set X) ∪ S) = μ S at hμeq
          rw [measure_union hdisj hSc.isClosed.measurableSet, add_comm] at hμeq
          exact (hK0 ((ENNReal.add_right_inj (measure_ne_top μ S)).1 (by simpa using hμeq))).elim
      have hsum := measure_add_measure_compl (μ := μ) K.isCompact.isClosed.measurableSet
      rwa [hKc0, add_zero, measure_univ] at hsum
  obtain ⟨x, hμx, -⟩ := eq_dirac_of_measure_compact_eq_zero_or_one μ h01
  refine ⟨x, hμx, infRateSetMap_injective ?_⟩
  rw [← heq, hμx, logMeasureSetMap_dirac_eq_infRateSetMap_indicator ha x]

/-- Raw disjoint union `((0, ∞) × ProbabilityMeasure X) ⊕ LSCMap X` before identifying Dirac
measures across speeds and with singleton indicator rate functions. -/
abbrev LDGammaRaw (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Type _ :=
  ({a : ℝ // 0 < a} × ProbabilityMeasure X) ⊕ LSCMap X

/-- Map from `LDGammaRaw X` to compact set-maps `Compacts X → ℝ≥0∞`, sending `(a, μ) ↦ l_{a,μ}`
and `I ↦ l_I`. -/
@[expose]
noncomputable def ldGammaRawToSetMap [TopologicalSpace X] [MeasurableSpace X] :
    LDGammaRaw X → (Compacts X → ℝ≥0∞) :=
  Sum.elim (fun p : {a : ℝ // 0 < a} × ProbabilityMeasure X ↦
    logMeasureSetMap (p.1 : ℝ) (p.2 : Measure X)) (fun I : LSCMap X ↦ infRateSetMap I)

/-- Definitional expansion of `ldGammaRawToSetMap`. -/
theorem ldGammaRawToSetMap_def [TopologicalSpace X] [MeasurableSpace X] :
    ldGammaRawToSetMap (X := X) =
      Sum.elim (fun p : {a : ℝ // 0 < a} × ProbabilityMeasure X ↦
        logMeasureSetMap (p.1 : ℝ) (p.2 : Measure X)) (fun I : LSCMap X ↦ infRateSetMap I) :=
  rfl

/-- Evaluation of `ldGammaRawToSetMap` on a scaled probability measure. -/
@[simp, grind =]
theorem ldGammaRawToSetMap_inl [TopologicalSpace X] [MeasurableSpace X]
    (p : {a : ℝ // 0 < a} × ProbabilityMeasure X) :
    ldGammaRawToSetMap (Sum.inl p) = logMeasureSetMap (p.1 : ℝ) (p.2 : Measure X) :=
  rfl

/-- Evaluation of `ldGammaRawToSetMap` on a lower semicontinuous functional. -/
@[simp, grind =]
theorem ldGammaRawToSetMap_inr [TopologicalSpace X] [MeasurableSpace X] (I : LSCMap X) :
    ldGammaRawToSetMap (Sum.inr I) = infRateSetMap I :=
  rfl

/-- Kernel setoid on `LDGammaRaw X` identifying elements with equal compact set-maps. -/
@[expose]
noncomputable def LDGammaSetoid (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :
    Setoid (LDGammaRaw X) :=
  Setoid.ker (ldGammaRawToSetMap (X := X))

/-- Mariani's unified large-deviation space $\mathcal{W}(X)$: the intrinsic quotient of
`((0, ∞) × ProbabilityMeasure X) ⊕ LSCMap X` by equality of compact set-maps. -/
@[expose]
def LDGammaQuotient (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Type _ :=
  Quotient (LDGammaSetoid X)

/-- Canonical constructor for scaled probability measures in `LDGammaQuotient X`. -/
@[expose]
noncomputable def ldGammaMeasure [TopologicalSpace X] [MeasurableSpace X] (a : {a : ℝ // 0 < a})
    (μ : ProbabilityMeasure X) : LDGammaQuotient X :=
  Quotient.mk (LDGammaSetoid X) (Sum.inl (a, μ))

/-- Canonical constructor for lower semicontinuous rate functionals in `LDGammaQuotient X`. -/
@[expose]
noncomputable def ldGammaRate [TopologicalSpace X] [MeasurableSpace X] (I : LSCMap X) :
    LDGammaQuotient X :=
  Quotient.mk (LDGammaSetoid X) (Sum.inr I)

/-- Canonical set-map evaluation `LDGammaQuotient X → (Compacts X → ℝ≥0∞)`. -/
@[expose]
noncomputable def ldGammaQuotientToSetMap [TopologicalSpace X] [MeasurableSpace X]
    (w : LDGammaQuotient X) : Compacts X → ℝ≥0∞ :=
  Quotient.liftOn w ldGammaRawToSetMap (fun _ _ h ↦ h)

/-- Evaluation of `ldGammaQuotientToSetMap` on a scaled probability measure. -/
@[simp, grind =]
theorem ldGammaQuotientToSetMap_measure [TopologicalSpace X] [MeasurableSpace X]
    (a : {a : ℝ // 0 < a}) (μ : ProbabilityMeasure X) :
    ldGammaQuotientToSetMap (ldGammaMeasure a μ) = logMeasureSetMap (a : ℝ) (μ : Measure X) :=
  rfl

/-- Evaluation of `ldGammaQuotientToSetMap` on a rate functional. -/
@[simp, grind =]
theorem ldGammaQuotientToSetMap_rate [TopologicalSpace X] [MeasurableSpace X] (I : LSCMap X) :
    ldGammaQuotientToSetMap (ldGammaRate I) = infRateSetMap I :=
  rfl

/-- `ldGammaQuotientToSetMap` is unconditionally injective on `LDGammaQuotient X`. -/
theorem ldGammaQuotientToSetMap_injective [TopologicalSpace X] [MeasurableSpace X] :
    Function.Injective (ldGammaQuotientToSetMap (X := X)) := by
  intro w₁ w₂
  refine Quotient.inductionOn₂ w₁ w₂ fun _ _ h ↦ Quotient.sound h

/-- Equality of two measure classes in `LDGammaQuotient X` coincides with `ScaledMeasureRel`
for inner-regular measures on Hausdorff spaces. -/
theorem ldGammaMeasure_eq_iff [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (a b : {a : ℝ // 0 < a}) (μ ν : ProbabilityMeasure X)
    (hμ : (μ : Measure X).InnerRegular) (hν : (ν : Measure X).InnerRegular) :
    ldGammaMeasure a μ = ldGammaMeasure b ν ↔ ScaledMeasureRel (a, μ) (b, ν) := by
  rw [← ldGammaQuotientToSetMap_injective.eq_iff, ldGammaQuotientToSetMap_measure,
    ldGammaQuotientToSetMap_measure, scaledMeasureRel_iff_logMeasureSetMap_eq (a, μ) (b, ν) hμ hν]

/-- Equality between a measure class and a rate class in `LDGammaQuotient X` holds iff the
measure is a Dirac mass `δ_x` and the rate is `LSCMap.indicatorClosed {x}`. -/
theorem ldGammaMeasure_eq_ldGammaRate_iff [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (a : {a : ℝ // 0 < a}) (μ : ProbabilityMeasure X)
    [(μ : Measure X).InnerRegular] (I : LSCMap X) :
    ldGammaMeasure a μ = ldGammaRate I ↔
      ∃ x : X, (μ : Measure X) = Measure.dirac x ∧
        I = LSCMap.indicatorClosed (C := ({x} : Set X)) isClosed_singleton := by
  rw [← ldGammaQuotientToSetMap_injective.eq_iff, ldGammaQuotientToSetMap_measure,
    ldGammaQuotientToSetMap_rate, logMeasureSetMap_eq_infRateSetMap_iff_dirac a.2]
  constructor <;> rintro ⟨x, hμ, hI⟩
  · refine ⟨x, hμ, LSCMap.ext fun y ↦ ?_⟩
    rw [hI]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  · refine ⟨x, hμ, funext fun y ↦ ?_⟩
    rw [hI]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]

/-- `ldGammaRate` is unconditionally injective on `LSCMap X`. -/
theorem ldGammaRate_injective [TopologicalSpace X] [MeasurableSpace X] :
    Function.Injective (ldGammaRate (X := X)) := fun _ _ h ↦
  DFunLike.coe_injective (infRateSetMap_injective (congrArg ldGammaQuotientToSetMap h))

/-- Canonical embedding `LDGammaQuotient X → RegularSetMapSpace X` on any pseudometrizable Borel
space (where every probability measure is outer regular). -/
@[expose]
noncomputable def ldGammaQuotientToRegularSetMap [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (w : LDGammaQuotient X) : RegularSetMapSpace X :=
  Quotient.liftOn w
    (Sum.elim (fun p : {a : ℝ // 0 < a} × ProbabilityMeasure X ↦
        RegularSetMapSpace.ofLogMeasure (p.1 : ℝ) (p.2 : Measure X))
      RegularSetMapSpace.ofInfRate)
    (fun a b h ↦ RegularSetMapSpace.ext fun K ↦ by
      rcases a with p | I <;> rcases b with q | J <;> exact congrFun h K)

/-- Coercion of `ldGammaQuotientToRegularSetMap` agrees with `ldGammaQuotientToSetMap`. -/
@[simp, grind =]
theorem ldGammaQuotientToRegularSetMap_apply [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (w : LDGammaQuotient X) (K : Compacts X) :
    ldGammaQuotientToRegularSetMap w K = ldGammaQuotientToSetMap w K := by
  refine Quotient.inductionOn w fun a ↦ ?_
  rcases a with p | I <;> rfl

/-- `ldGammaQuotientToRegularSetMap` is injective on every pseudometrizable Borel space. -/
theorem ldGammaQuotientToRegularSetMap_injective [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Function.Injective (ldGammaQuotientToRegularSetMap (X := X)) := fun _ _ h ↦
  ldGammaQuotientToSetMap_injective (funext fun K ↦ by
    simpa only [ldGammaQuotientToRegularSetMap_apply] using DFunLike.congr_fun h K)

/-- Induced topology on `LDGammaQuotient X` from `RegularSetMapSpace X`. -/
noncomputable instance instTopologicalSpaceLDGammaQuotient [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] :
    TopologicalSpace (LDGammaQuotient X) :=
  TopologicalSpace.induced ldGammaQuotientToRegularSetMap inferInstance

/-- `ldGammaQuotientToRegularSetMap` is a topological embedding. -/
theorem isEmbedding_ldGammaQuotientToRegularSetMap [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Topology.IsEmbedding (ldGammaQuotientToRegularSetMap (X := X)) :=
  ⟨⟨rfl⟩, ldGammaQuotientToRegularSetMap_injective⟩

/-- `LDGammaQuotient X` is `T1Space` (hence `T0Space`) on every pseudometrizable Borel space. -/
instance instT1SpaceLDGammaQuotient [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    T1Space (LDGammaQuotient X) :=
  isEmbedding_ldGammaQuotientToRegularSetMap.t1Space

end Identification

/-! ### Part 2: Tightness, Cocompact Equicoercivity, and Exponential Tightness -/

section CocompactEquicoercivity

variable {X : Type*} [TopologicalSpace X]

/-- A sequence of compact set-maps `l : ℕ → Compacts X → ℝ≥0∞` is *tight* (for fixed-speed
tightness of probability measures) if for every `ε : ℝ≥0` with `0 < ε` there exists a compact set
`K : Compacts X` such that `l n K ≤ ε` for all `n`. -/
@[expose]
def IsTightSetMapSeq (l : ℕ → Compacts X → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ K : Compacts X, ∀ n : ℕ, l n K ≤ (ε : ℝ≥0∞)

/-- Definitional expansion of `IsTightSetMapSeq`. -/
theorem isTightSetMapSeq_def (l : ℕ → Compacts X → ℝ≥0∞) :
    IsTightSetMapSeq l =
      ∀ ε : ℝ≥0, 0 < ε → ∃ K : Compacts X, ∀ n : ℕ, l n K ≤ (ε : ℝ≥0∞) :=
  rfl

/-- Logical characterization of `IsTightSetMapSeq`. -/
@[grind =]
theorem isTightSetMapSeq_iff {l : ℕ → Compacts X → ℝ≥0∞} :
    IsTightSetMapSeq l ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ K : Compacts X, ∀ n : ℕ, l n K ≤ (ε : ℝ≥0∞) :=
  Iff.rfl

/-- For fixed positive speed `a > 0`, tightness of `n ↦ logMeasureSetMap a (μ n)` is equivalent
to Prokhorov tightness `IsTightMeasureSet (Set.range μ)` of probability measures. -/
theorem isTightSetMapSeq_logMeasureSetMap_iff_isTightMeasureSet [MeasurableSpace X] {a : ℝ}
    (ha : 0 < a) (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] [T2Space X]
    [OpensMeasurableSpace X] :
    IsTightSetMapSeq (fun n ↦ logMeasureSetMap a (μ n)) ↔
      IsTightMeasureSet (Set.range μ) := by
  rw [isTightSetMapSeq_iff, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h δ hδ
    by_cases hδ1 : 1 ≤ δ
    · refine ⟨∅, isCompact_empty, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact prob_le_one.trans hδ1
    · push Not at hδ1
      have h1sub_ne : (1 : ℝ≥0∞) - δ ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
      have h1sub_pos : 0 < (1 - δ).toReal := by
        rw [ENNReal.toReal_pos_iff]
        exact ⟨tsub_pos_of_lt hδ1, h1sub_ne.lt_top⟩
      have h1sub_lt1 : (1 - δ).toReal < 1 := by
        have hlt : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'
        simpa using (ENNReal.toReal_lt_toReal h1sub_ne ENNReal.one_ne_top).2 hlt
      have hε_pos : 0 < -Real.log (1 - δ).toReal / a :=
        div_pos (neg_pos.2 (Real.log_neg h1sub_pos h1sub_lt1)) ha
      let ε : ℝ≥0 := ⟨-Real.log (1 - δ).toReal / a, hε_pos.le⟩
      obtain ⟨K, hK⟩ := h ε hε_pos
      refine ⟨K, K.isCompact, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle := (logMeasureSetMap_le_coe_iff ha (μ n) K ε).1 (hK n)
      have hexp : Real.exp (-a * (ε : ℝ)) = (1 - δ).toReal := by
        have hmul : -a * (ε : ℝ) = Real.log (1 - δ).toReal := by
          change -a * (-Real.log (1 - δ).toReal / a) = Real.log (1 - δ).toReal
          field_simp [ha.ne']
        rw [hmul, Real.exp_log h1sub_pos]
      rw [hexp, ENNReal.ofReal_toReal h1sub_ne] at hle
      rw [prob_compl_eq_one_sub K.isCompact.isClosed.measurableSet]
      exact tsub_le_iff_right.2 (by
        have := add_le_add_right hle δ
        rwa [add_tsub_cancel_of_le hδ1.le] at this)
  · intro h ε hε
    have hexp_lt1 : Real.exp (-a * (ε : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      nlinarith
    let δ : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-a * (ε : ℝ)))
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.2 (sub_pos.2 hexp_lt1)
    obtain ⟨K, hKc, hK⟩ := h δ hδ_pos
    refine ⟨⟨K, hKc⟩, fun n ↦ (logMeasureSetMap_le_coe_iff ha (μ n) ⟨K, hKc⟩ ε).2 ?_⟩
    have hKc_le : μ n Kᶜ ≤ δ := hK (μ n) ⟨n, rfl⟩
    rw [prob_compl_eq_one_sub hKc.isClosed.measurableSet] at hKc_le
    have hadd : ENNReal.ofReal (Real.exp (-a * (ε : ℝ))) + δ = 1 := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.2 hexp_lt1.le),
        add_sub_cancel, ENNReal.ofReal_one]
    have hle1 : 1 ≤ μ n K + δ := by
      have := add_le_add_left hKc_le (μ n K)
      rw [tsub_add_cancel_of_le prob_le_one, add_comm] at this
      exact this
    rw [← hadd] at hle1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hle1

/-- Cocompact coercivity for a sequence of compact set-maps `l : ℕ → Compacts X → ℝ≥0∞`:
for every finite threshold `M : ℝ≥0`, there exists a compact set `K : Compacts X` such that
eventually `M ≤ l n C` for every compact `C` disjoint from `K`. -/
@[expose]
def IsCocompactCoerciveSetMapSeq (l : ℕ → Compacts X → ℝ≥0∞) : Prop :=
  ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ᶠ n in atTop,
    ∀ C : Compacts X, Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ l n C

/-- Definitional expansion of `IsCocompactCoerciveSetMapSeq`. -/
theorem isCocompactCoerciveSetMapSeq_def (l : ℕ → Compacts X → ℝ≥0∞) :
    IsCocompactCoerciveSetMapSeq l =
      ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ᶠ n in atTop,
        ∀ C : Compacts X, Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ l n C :=
  rfl

/-- Logical characterization of `IsCocompactCoerciveSetMapSeq`. -/
@[grind =]
theorem isCocompactCoerciveSetMapSeq_iff {l : ℕ → Compacts X → ℝ≥0∞} :
    IsCocompactCoerciveSetMapSeq l ↔
      ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ᶠ n in atTop,
        ∀ C : Compacts X, Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ l n C :=
  Iff.rfl

/-- **Key equivalence with exponential tightness**: for inner-regular measures `μ n` on a Hausdorff
space with measurable open sets and a diverging speed `a n → +∞`, cocompact coercivity of
`n ↦ logMeasureSetMap (a n) (μ n)` is equivalent to `IsExponentiallyTight atTop (invSpeed a) μ`. -/
theorem isCocompactCoerciveSetMapSeq_logMeasureSetMap_iff_isExponentiallyTight [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {μ : ℕ → Measure X} [∀ n, (μ n).InnerRegular] :
    IsCocompactCoerciveSetMapSeq (fun n ↦ logMeasureSetMap (a n) (μ n)) ↔
      IsExponentiallyTight atTop (invSpeed a) μ := by
  rw [isCocompactCoerciveSetMapSeq_iff, isExponentiallyTight_def]
  constructor
  · intro h M
    obtain ⟨K, hK⟩ := h (M + 1)
    refine ⟨K, K.isCompact, ?_⟩
    have hev_pos : ∀ᶠ n in atTop, 0 < a n := ha.eventually_gt_atTop 0
    have hle : limsup (fun n ↦ ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n (K : Set X)ᶜ))
        atTop ≤ -(((M + 1 : ℝ≥0) : ℝ) : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev_pos, hK] with n hna hKn
      have hbi : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≤
          (-((((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (K : Set X)ᶜ))).toENNReal := by
        rw [← biInf_disjoint_logMeasureSetMap_eq hna (μ n) K]
        exact le_iInf₂ hKn
      have hpos : (0 : ℝ≥0) < M + 1 := by positivity
      have hneg_nonneg : 0 ≤ -((((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (K : Set X)ᶜ)) := by
        by_contra hlt
        push Not at hlt
        have h0 := EReal.toENNReal_eq_zero_iff.2 hlt.le
        rw [h0] at hbi
        exact (ENNReal.coe_pos.2 hpos).not_ge hbi
      have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.2 hbi
      rw [EReal.coe_toENNReal hneg_nonneg] at hcoe
      rw [coe_invSpeed_of_nonneg hna.le]
      have hneg := EReal.neg_le_neg_iff.2 hcoe
      rw [neg_neg] at hneg
      exact hneg
    refine hle.trans_lt ?_
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff, neg_lt_neg_iff]
    exact_mod_cast lt_add_one M
  · intro h M
    obtain ⟨K, hKc, hK⟩ := h M
    refine ⟨⟨K, hKc⟩, ?_⟩
    have hev_lt : ∀ᶠ n in atTop,
        ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n Kᶜ) < -((M : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt hK
    filter_upwards [ha.eventually_gt_atTop 0, hev_lt] with n hna hn C hdisj
    rw [logMeasureSetMap_eq_of_pos hna]
    have hmono : (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (C : Set X)) ≤ -((M : ℝ) : EReal) := by
      calc (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (C : Set X))
          ≤ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n Kᶜ) :=
            mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hdisj.subset_compl_right))
              (EReal.coe_nonneg.2 (inv_nonneg.2 hna.le))
        _ = ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n Kᶜ) := by
            rw [coe_invSpeed_of_nonneg hna.le]
        _ ≤ -((M : ℝ) : EReal) := hn.le
    have hneg : ((M : ℝ≥0∞) : EReal) ≤
        -((((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (C : Set X))) := by
      have h1 := EReal.neg_le_neg_iff.2 hmono
      rw [neg_neg] at h1
      exact h1
    simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hneg

/-- Cocompact equicoercivity for a set of regular set-maps `E ⊆ RegularSetMapSpace X`:
for every finite threshold `M : ℝ≥0`, there exists a compact set `K : Compacts X` such that
`M ≤ l C` for every `l ∈ E` and every compact `C` disjoint from `K`. -/
@[expose]
def IsCocompactEquicoerciveSet (E : Set (RegularSetMapSpace X)) : Prop :=
  ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ l ∈ E, ∀ C : Compacts X,
    Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ l C

/-- Definitional expansion of `IsCocompactEquicoerciveSet`. -/
theorem isCocompactEquicoerciveSet_def (E : Set (RegularSetMapSpace X)) :
    IsCocompactEquicoerciveSet E =
      ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ l ∈ E, ∀ C : Compacts X,
        Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ l C :=
  rfl

/-- Logical characterization of `IsCocompactEquicoerciveSet`. -/
@[grind =]
theorem isCocompactEquicoerciveSet_iff {E : Set (RegularSetMapSpace X)} :
    IsCocompactEquicoerciveSet E ↔
      ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ l ∈ E, ∀ C : Compacts X,
        Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ l C :=
  Iff.rfl

/-- Cocompact equicoercivity for a subset `E ⊆ LDGammaQuotient X`: its image under
`ldGammaQuotientToSetMap` satisfies the uniform cocompact lower bound. -/
@[expose]
def IsCocompactEquicoerciveLDSet [MeasurableSpace X] (E : Set (LDGammaQuotient X)) : Prop :=
  ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ w ∈ E, ∀ C : Compacts X,
    Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ ldGammaQuotientToSetMap w C

/-- Definitional expansion of `IsCocompactEquicoerciveLDSet`. -/
theorem isCocompactEquicoerciveLDSet_def [MeasurableSpace X] (E : Set (LDGammaQuotient X)) :
    IsCocompactEquicoerciveLDSet E =
      ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ w ∈ E, ∀ C : Compacts X,
        Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ ldGammaQuotientToSetMap w C :=
  rfl

/-- Logical characterization of `IsCocompactEquicoerciveLDSet`. -/
@[grind =]
theorem isCocompactEquicoerciveLDSet_iff [MeasurableSpace X] {E : Set (LDGammaQuotient X)} :
    IsCocompactEquicoerciveLDSet E ↔
      ∀ M : ℝ≥0, ∃ K : Compacts X, ∀ w ∈ E, ∀ C : Compacts X,
        Disjoint (C : Set X) (K : Set X) → (M : ℝ≥0∞) ≤ ldGammaQuotientToSetMap w C :=
  Iff.rfl

/-- On any pseudometrizable Borel space, `IsCocompactEquicoerciveLDSet E` coincides with
`IsCocompactEquicoerciveSet (ldGammaQuotientToRegularSetMap '' E)`. -/
theorem isCocompactEquicoerciveLDSet_iff_image [PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set (LDGammaQuotient X)} :
    IsCocompactEquicoerciveLDSet E ↔
      IsCocompactEquicoerciveSet (ldGammaQuotientToRegularSetMap '' E) := by
  simp [IsCocompactEquicoerciveLDSet, IsCocompactEquicoerciveSet]

end CocompactEquicoercivity

/-! ### Part 3: Dal Maso Equicoercivity Vacuity and Locally Compact Metrizability -/

section EquicoercivityAndLocallyCompactMetrizability

variable {X : Type*} [TopologicalSpace X]

/-- **Vacuity of literal Dal Maso sublevel equicoercivity on `Compacts X`**:
if `E ⊆ RegularSetMapSpace X` contains at least one set-map `l` attaining a finite value `l K < ⊤`
and its image in `LSCMap (Compacts X)` is Dal Maso equicoercive (`LSCMap.IsEquicoerciveSet`), then
`X` must be compact (`CompactSpace X`). -/
theorem compactSpace_of_isEquicoerciveSet_regularSetMap {E : Set (RegularSetMapSpace X)}
    (hl : ∃ l ∈ E, ∃ K : Compacts X, l K < ⊤)
    (heq : LSCMap.IsEquicoerciveSet (RegularSetMapSpace.toLSCMap '' E)) :
    CompactSpace X := by
  obtain ⟨l, hlE, K, hKlt⟩ := hl
  lift l K to ℝ≥0 using hKlt.ne with t ht
  obtain ⟨𝒜, h𝒜comp, h𝒜sub⟩ := heq t
  have hUcomp : IsCompact (⋃ C ∈ 𝒜, (C : Set X)) :=
    Compacts.isCompact_biUnion_coe_of_isCompact h𝒜comp
  have huniv : (Set.univ : Set X) = ⋃ C ∈ 𝒜, (C : Set X) := by
    refine subset_antisymm (fun x _ ↦ ?_) (subset_univ _)
    have hle : l (K ⊔ {x}) ≤ (t : ℝ≥0∞) := ht ▸ l.antitone le_sup_left
    have hmem : K ⊔ {x} ∈ 𝒜 := h𝒜sub l.toLSCMap ⟨l, hlE, rfl⟩ (K ⊔ {x}) hle
    exact mem_biUnion hmem (Or.inr rfl)
  exact isCompact_univ_iff.1 (huniv ▸ hUcomp)

/-- Concrete non-compactness separation on `ℝ`: the singleton `{ofLogMeasure 1 (dirac 0)}`
is cocompact-equicoercive, yet NOT Dal Maso equicoercive on `Compacts ℝ`. -/
theorem not_isEquicoerciveSet_dirac_real :
    IsCocompactEquicoerciveSet {RegularSetMapSpace.ofLogMeasure 1 (Measure.dirac (0 : ℝ))} ∧
      ¬ LSCMap.IsEquicoerciveSet
          (RegularSetMapSpace.toLSCMap ''
            {RegularSetMapSpace.ofLogMeasure 1 (Measure.dirac (0 : ℝ))}) := by
  refine ⟨fun M ↦ ⟨{0}, fun l hl C hdisj ↦ ?_⟩, fun heq ↦ ?_⟩
  · rw [mem_singleton_iff] at hl; subst hl
    have h0 : (0 : ℝ) ∉ C := fun h ↦ Set.disjoint_left.1 hdisj h rfl
    simp [logMeasureSetMap_dirac_of_notMem zero_lt_one h0]
  · have hcomp : CompactSpace ℝ := compactSpace_of_isEquicoerciveSet_regularSetMap
      ⟨RegularSetMapSpace.ofLogMeasure 1 (Measure.dirac (0 : ℝ)), rfl, {0}, by simp⟩ heq
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ) hcomp

/-- **Unconditional metrizability on locally compact spaces**: if `X` is locally
compact, Hausdorff, and second-countable, then `RegularSetMapSpace X` is metrizable. -/
theorem metrizableSpace_regularSetMap_of_locallyCompact
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace (RegularSetMapSpace X) := by
  have : TopologicalSpace.MetrizableSpace (LSCMap (Compacts X)) :=
    LSCMap.metrizableSpace_of_locallyCompact
  exact RegularSetMapSpace.isEmbedding_toLSCMap.metrizableSpace

/-- **Metrizability of `LDGammaQuotient X` on locally compact spaces**: if `X` is locally
compact, Hausdorff, and second-countable (with Borel $\sigma$-algebra), then the entire unified
space `LDGammaQuotient X` (and every subset of it) is metrizable. -/
theorem metrizableSpace_ldGammaQuotient_of_locallyCompact
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] :
    TopologicalSpace.MetrizableSpace (LDGammaQuotient X) := by
  have : TopologicalSpace.MetrizableSpace (RegularSetMapSpace X) :=
    metrizableSpace_regularSetMap_of_locallyCompact
  exact isEmbedding_ldGammaQuotientToRegularSetMap.metrizableSpace

end EquicoercivityAndLocallyCompactMetrizability

end PaperLib.Probability.LargeDeviations
