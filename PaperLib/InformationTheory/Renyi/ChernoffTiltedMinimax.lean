module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Renyi.ChernoffInformation
public import PaperLib.InformationTheory.Renyi.SkewedBhattacharyya
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet Chernoff Information, Tilted Equalization, and Minimax Identity

Real-valued finite-alphabet Chernoff information `pmfChernoffInfo`, bridge between finite-sum
`discreteKLDiv` and measure-level `klDiv`, tilted exponential equalization at the optimal Chernoff
exponent `exists_chernoffInfo_tilted_eq`, the Cover–Thomas minimax identity
`pmfChernoffInfo_eq_sInf_max_discreteKLDiv`, and a non-vacuous witness on `Bool`.

## Main declarations

* `InformationTheory.discreteKLDiv_toProbDist_eq_toReal_klDiv`,
  `InformationTheory.pmfChernoffInfo`, `InformationTheory.pmfChernoffInfo_def`,
  `InformationTheory.pmfChernoffInfo_comm`, `InformationTheory.pmfChernoffInfo_self`,
  `InformationTheory.ofReal_pmfChernoffInfo`, `InformationTheory.pmfChernoffInfo_nonneg`,
  `InformationTheory.pmfChernoffInfo_pos_of_ne`,
  `InformationTheory.pmfChernoffInfo_le_toReal_klDiv`.
* `InformationTheory.exists_chernoffInfo_tilted_eq`,
  `InformationTheory.pmfChernoffInfo_eq_sInf_max_discreteKLDiv`.
* `InformationTheory.exists_bool_pmfChernoffInfo_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

section FinitePMF

variable {Y : Type*} [Fintype Y]

/-- Real-valued **finite-alphabet Chernoff information**
$C(p \Vert q) = \sup_{\beta \in [0, 1]} \mathcal{B}_\beta(p \Vert q) \in \mathbb{R}$
for probability mass functions $p, q \in \mathrm{PMF}(Y)$. -/
noncomputable def pmfChernoffInfo (p q : PMF Y) : ℝ :=
  sSup ((fun β : ℝ ↦ pmfSkewedBhattacharyyaDiv β p q) '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `pmfChernoffInfo`. -/
theorem pmfChernoffInfo_def (p q : PMF Y) :
    pmfChernoffInfo p q =
      sSup ((fun β : ℝ ↦ pmfSkewedBhattacharyyaDiv β p q) '' Set.Icc (0 : ℝ) 1) := by
  unfold pmfChernoffInfo; rfl

private lemma pmfSkewedBhattacharyyaCoeff_continuous_full {p q : PMF Y}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    Continuous (fun β : ℝ ↦ pmfSkewedBhattacharyyaCoeff β p q) := by
  classical
  have hp_pos : ∀ y : Y, 0 < (p y).toReal := fun y ↦
    ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
  have hq_pos : ∀ y : Y, 0 < (q y).toReal := fun y ↦
    ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
  simp_rw [pmfSkewedBhattacharyyaCoeff_def]
  have hcont_s : ∀ s : Finset Y,
      Continuous (fun β : ℝ ↦ ∑ y ∈ s, (p y).toReal ^ β * (q y).toReal ^ (1 - β)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert y s hys ih =>
      simp_rw [Finset.sum_insert hys]
      exact (((Real.continuous_const_rpow (hp_pos y).ne').mul
        ((Real.continuous_const_rpow (hq_pos y).ne').comp
          (continuous_const.sub continuous_id)))).add ih
  exact hcont_s Finset.univ

private lemma pmfSkewedBhattacharyyaDiv_continuous_full {p q : PMF Y}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    Continuous (fun β : ℝ ↦ pmfSkewedBhattacharyyaDiv β p q) := by
  simp_rw [pmfSkewedBhattacharyyaDiv_def]
  refine Continuous.neg ?_
  refine Continuous.log (pmfSkewedBhattacharyyaCoeff_continuous_full hp hq) fun β ↦ ?_
  exact (pmfSkewedBhattacharyyaCoeff_pos_of_pos (β := β) p q hq).ne'

/-- Symmetry of finite-alphabet Chernoff information: $C(p \Vert q) = C(q \Vert p)$. -/
theorem pmfChernoffInfo_comm (p q : PMF Y) :
    pmfChernoffInfo p q = pmfChernoffInfo q p := by
  have himg : (fun β : ℝ ↦ pmfSkewedBhattacharyyaDiv β p q) '' Set.Icc (0 : ℝ) 1 =
      (fun β : ℝ ↦ pmfSkewedBhattacharyyaDiv β q p) '' Set.Icc (0 : ℝ) 1 := by
    ext r
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨1 - β, ⟨sub_nonneg.2 hβ.2, sub_le_self 1 hβ.1⟩,
        pmfSkewedBhattacharyyaDiv_one_sub β q p⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨1 - β, ⟨sub_nonneg.2 hβ.2, sub_le_self 1 hβ.1⟩,
        pmfSkewedBhattacharyyaDiv_one_sub β p q⟩
  rw [pmfChernoffInfo_def, pmfChernoffInfo_def, himg]

/-- Self Chernoff information vanishes for full-support `PMF`s. -/
@[simp]
theorem pmfChernoffInfo_self {p : PMF Y} (hp : ∀ y, 0 < p y) :
    pmfChernoffInfo p p = 0 := by
  rw [pmfChernoffInfo_def]
  have _ := hp
  have himg : (fun β : ℝ ↦ pmfSkewedBhattacharyyaDiv β p p) '' Set.Icc (0 : ℝ) 1 = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨β, _, rfl⟩
      rcases eq_or_ne β 0 with rfl | hβ0
      · nth_rw 1 [← sub_self (1 : ℝ)]
        rw [pmfSkewedBhattacharyyaDiv_one_sub, pmfSkewedBhattacharyyaDiv_one_self]
      · exact pmfSkewedBhattacharyyaDiv_self hβ0 p
    · rintro rfl
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, pmfSkewedBhattacharyyaDiv_one_self p⟩
  rw [himg, csSup_singleton]

/-- Bridge between finite-sum `discreteKLDiv` of `PMF.toProbDist` and `(klDiv · ·).toReal`
whenever the reference `PMF` has full support. -/
theorem discreteKLDiv_toProbDist_eq_toReal_klDiv
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {p q : PMF Y} (hq : ∀ y, 0 < q y) :
    discreteKLDiv p.toProbDist q.toProbDist = (klDiv p.toMeasure q.toMeasure).toReal := by
  have hq_meas : ∀ y : Y, q.toMeasure {y} ≠ 0 := fun y ↦ by
    rw [q.toMeasure_apply_singleton y (measurableSet_singleton y)]
    exact (hq y).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_meas]
  have huniv_p : p.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have huniv_q : q.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have hsum_nn : 0 ≤ ∑ y : Y,
      p.toMeasure.real {y} * Real.log (p.toMeasure.real {y} / q.toMeasure.real {y}) := by
    have hpre : ∀ y : Y, p.toMeasure.real {y} = p.toProbDist y := fun y ↦ by
      rw [Measure.real, p.toMeasure_apply_singleton y (measurableSet_singleton y),
        PMF.toProbDist_apply]
    have hqre : ∀ y : Y, q.toMeasure.real {y} = q.toProbDist y := fun y ↦ by
      rw [Measure.real, q.toMeasure_apply_singleton y (measurableSet_singleton y),
        PMF.toProbDist_apply]
    simp_rw [hpre, hqre]
    rw [← discreteKLDiv_eq_sum]
    exact discreteKLDiv_nonneg p.toProbDist_nonneg q.toProbDist_nonneg
      p.sum_toReal_eq_one q.sum_toReal_eq_one fun y hy ↦
        False.elim ((ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)).ne' hy)
  rw [huniv_p, huniv_q, add_sub_cancel_right, ENNReal.toReal_ofReal hsum_nn, discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.real,
    p.toMeasure_apply_singleton y (measurableSet_singleton y),
    q.toMeasure_apply_singleton y (measurableSet_singleton y),
    PMF.toProbDist_apply, PMF.toProbDist_apply]

/-- Identification of `ENNReal.ofReal (pmfChernoffInfo p q)` with measure-level
`chernoffInfo p.toMeasure q.toMeasure` for full-support `PMF`s. -/
theorem ofReal_pmfChernoffInfo [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    ENNReal.ofReal (pmfChernoffInfo p q) = chernoffInfo p.toMeasure q.toMeasure := by
  have hcont := pmfSkewedBhattacharyyaDiv_continuous_full hp hq
  have hbdd : BddAbove ((fun β : ℝ ↦ pmfSkewedBhattacharyyaDiv β p q) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hcont).bddAbove
  have hle_Icc : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      pmfSkewedBhattacharyyaDiv β p q ≤ pmfChernoffInfo p q := fun β hβ ↦
    le_csSup hbdd ⟨β, hβ, rfl⟩
  have hfin : chernoffInfo p.toMeasure q.toMeasure ≠ ∞ := by
    rw [ne_eq, chernoffInfo_eq_top_iff_mutuallySingular]
    intro ⟨S, _, hpS, hqSc⟩
    obtain ⟨y, _⟩ := p.support_nonempty
    by_cases hyS : y ∈ S
    · have : p.toMeasure {y} ≤ p.toMeasure S := measure_mono (Set.singleton_subset_iff.2 hyS)
      rw [hpS, nonpos_iff_eq_zero,
        p.toMeasure_apply_singleton y (measurableSet_singleton y)] at this
      exact (hp y).ne' this
    · have : q.toMeasure {y} ≤ q.toMeasure Sᶜ :=
        measure_mono (Set.singleton_subset_iff.2 hyS)
      rw [hqSc, nonpos_iff_eq_zero,
        q.toMeasure_apply_singleton y (measurableSet_singleton y)] at this
      exact (hq y).ne' this
  have hIoo_le : ∀ β ∈ Set.Ioo (0 : ℝ) 1,
      pmfSkewedBhattacharyyaDiv β p q ≤ (chernoffInfo p.toMeasure q.toMeasure).toReal := by
    intro β hβ
    have h1 := skewedBhattacharyyaDiv_le_chernoffInfo hβ.1 hβ.2 p.toMeasure q.toMeasure
    rw [← ofReal_pmfSkewedBhattacharyyaDiv hβ.1 hβ.2
      (pmfSkewedBhattacharyyaCoeff_pos_of_pos p q hq)] at h1
    have h2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 h1
    rwa [ENNReal.toReal_ofReal (pmfSkewedBhattacharyyaDiv_nonneg hβ.1 hβ.2
      (pmfSkewedBhattacharyyaCoeff_pos_of_pos p q hq))] at h2
  have h0_eq : pmfSkewedBhattacharyyaDiv 0 p q = 0 := by
    rw [pmfSkewedBhattacharyyaDiv_def, pmfSkewedBhattacharyyaCoeff_def]
    have hsum1 : ∑ y : Y, (p y).toReal ^ (0 : ℝ) * (q y).toReal ^ (1 - (0 : ℝ)) = 1 := by
      simp_rw [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
      exact q.sum_toReal_eq_one
    rw [hsum1, Real.log_one, neg_zero]
  have h1_eq : pmfSkewedBhattacharyyaDiv 1 p q = 0 := by
    rw [pmfSkewedBhattacharyyaDiv_def, pmfSkewedBhattacharyyaCoeff_def]
    simp_rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, p.sum_toReal_eq_one, Real.log_one,
      neg_zero]
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_le_iff_le_toReal hfin, pmfChernoffInfo_def]
    refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
    rintro r ⟨β, hβ, rfl⟩
    dsimp only
    rcases hβ.1.eq_or_lt with rfl | hβ0
    · rw [h0_eq]; exact ENNReal.toReal_nonneg
    rcases hβ.2.eq_or_lt with rfl | hβ1
    · rw [h1_eq]; exact ENNReal.toReal_nonneg
    exact hIoo_le β ⟨hβ0, hβ1⟩
  · rw [chernoffInfo_def]
    refine iSup_le fun β ↦ ?_
    rw [← ofReal_pmfSkewedBhattacharyyaDiv β.2.1 β.2.2
      (pmfSkewedBhattacharyyaCoeff_pos_of_pos p q hq)]
    exact ENNReal.ofReal_le_ofReal (hle_Icc β.1 ⟨β.2.1.le, β.2.2.le⟩)

/-- Nonnegativity of `pmfChernoffInfo p q` for full-support `PMF`s. -/
theorem pmfChernoffInfo_nonneg {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    0 ≤ pmfChernoffInfo p q := by
  have h00 : (0 : ℝ) ≤ pmfSkewedBhattacharyyaDiv (1 / 2) p q :=
    pmfSkewedBhattacharyyaDiv_nonneg (by norm_num) (by norm_num)
      (pmfSkewedBhattacharyyaCoeff_pos_of_pos p q hq)
  have hle : pmfSkewedBhattacharyyaDiv (1 / 2) p q ≤ pmfChernoffInfo p q :=
    le_csSup ((isCompact_Icc.image (pmfSkewedBhattacharyyaDiv_continuous_full hp hq)).bddAbove)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  exact h00.trans hle

/-- Strict positivity $0 < C(p \Vert q)$ for distinct full-support `PMF`s. -/
theorem pmfChernoffInfo_pos_of_ne {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (hne : p ≠ q) : 0 < pmfChernoffInfo p q := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hpos : 0 < chernoffInfo p.toMeasure q.toMeasure :=
    pos_iff_ne_zero.2 fun h0 ↦ hne (PMF.toMeasure_inj.1 ((chernoffInfo_eq_zero_iff _ _).1 h0))
  rw [← ofReal_pmfChernoffInfo hp hq, ENNReal.ofReal_pos] at hpos
  exact hpos

/-- Upper bound $C(p \Vert q) \le D_{\mathrm{KL}}(p \Vert q)$ for full-support `PMF`s. -/
theorem pmfChernoffInfo_le_toReal_klDiv {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    pmfChernoffInfo p q ≤ discreteKLDiv p.toProbDist q.toProbDist := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hle : chernoffInfo p.toMeasure q.toMeasure ≤ klDiv p.toMeasure q.toMeasure :=
    chernoffInfo_le_klDiv p.toMeasure q.toMeasure
  have hkl_ne_top : klDiv p.toMeasure q.toMeasure ≠ ∞ := by
    refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_) Integrable.of_finite
    have hemp : s = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hys
      have := (measure_mono (Set.singleton_subset_iff.2 hys)).trans_eq hqs
      rw [nonpos_iff_eq_zero, q.toMeasure_apply_singleton y (measurableSet_singleton y)] at this
      exact (hq y).ne' this
    simp [hemp]
  rw [← ofReal_pmfChernoffInfo hp hq] at hle
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hkl_ne_top).2 hle
  rw [ENNReal.toReal_ofReal (pmfChernoffInfo_nonneg hp hq),
    ← discreteKLDiv_toProbDist_eq_toReal_klDiv hq] at htr
  exact htr

private noncomputable def bhattCoeffFn (p q : PMF Y) (β : ℝ) : ℝ :=
  ∑ y : Y, (p y).toReal ^ β * (q y).toReal ^ (1 - β)

private noncomputable def bhattCoeffDerivFn (p q : PMF Y) (β : ℝ) : ℝ :=
  ∑ y : Y, (p y).toReal ^ β * (q y).toReal ^ (1 - β) *
    Real.log ((p y).toReal / (q y).toReal)

private lemma bhattCoeffFn_pos {p q : PMF Y} (hq : ∀ y, 0 < q y) (β : ℝ) :
    0 < bhattCoeffFn p q β :=
  pmfSkewedBhattacharyyaCoeff_pos_of_pos p q hq

private lemma hasDerivAt_bhattCoeffFn {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (β : ℝ) : HasDerivAt (bhattCoeffFn p q) (bhattCoeffDerivFn p q β) β := by
  unfold bhattCoeffFn bhattCoeffDerivFn
  refine HasDerivAt.fun_sum fun y _ ↦ ?_
  have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
  have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
  have hp_d : HasDerivAt (fun t : ℝ ↦ (p y).toReal ^ t)
      (Real.log (p y).toReal * 1 * (p y).toReal ^ β) β :=
    (hasDerivAt_id β).const_rpow hpy
  have hq_d : HasDerivAt (fun t : ℝ ↦ (q y).toReal ^ (1 - t))
      (Real.log (q y).toReal * (-1) * (q y).toReal ^ (1 - β)) β :=
    ((hasDerivAt_id β).const_sub (1 : ℝ)).const_rpow hqy
  convert hp_d.mul hq_d using 1
  rw [Real.log_div hpy.ne' hqy.ne']
  ring

private lemma bhattCoeffDerivFn_zero {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    bhattCoeffDerivFn p q 0 = -discreteKLDiv q.toProbDist p.toProbDist := by
  rw [bhattCoeffDerivFn, discreteKLDiv_eq_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
  have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
  simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one, PMF.toProbDist_apply]
  rw [Real.log_div hpy.ne' hqy.ne', Real.log_div hqy.ne' hpy.ne']
  ring

private lemma bhattCoeffDerivFn_one {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    bhattCoeffDerivFn p q 1 = discreteKLDiv p.toProbDist q.toProbDist := by
  rw [bhattCoeffDerivFn, discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have _ := hp y
  have _ := hq y
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, PMF.toProbDist_apply]

private lemma discreteKLDiv_pos_of_ne {p q : PMF Y} (hq : ∀ y, 0 < q y) (hne : p ≠ q) :
    0 < discreteKLDiv p.toProbDist q.toProbDist := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [discreteKLDiv_toProbDist_eq_toReal_klDiv hq]
  have hkl_ne_top : klDiv p.toMeasure q.toMeasure ≠ ∞ := by
    refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_) Integrable.of_finite
    have hemp : s = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hys
      have := (measure_mono (Set.singleton_subset_iff.2 hys)).trans_eq hqs
      rw [nonpos_iff_eq_zero, q.toMeasure_apply_singleton y (measurableSet_singleton y)] at this
      exact (hq y).ne' this
    simp [hemp]
  have hkl_pos : 0 < klDiv p.toMeasure q.toMeasure :=
    pos_iff_ne_zero.2 fun h0 ↦ hne (PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h0))
  exact ENNReal.toReal_pos hkl_pos.ne' hkl_ne_top

private lemma exists_bhattCoeffFn_min_Ioo {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (hne : p ≠ q) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      IsMinOn (bhattCoeffFn p q) (Set.Icc (0 : ℝ) 1) β ∧
      bhattCoeffDerivFn p q β = 0 := by
  have hcont : Continuous (bhattCoeffFn p q) := pmfSkewedBhattacharyyaCoeff_continuous_full hp hq
  obtain ⟨β, hβ_mem, hβ_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hcont.continuousOn
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have hderiv0 := hasDerivAt_bhattCoeffFn hp hq 0
    have hd_neg : bhattCoeffDerivFn p q 0 < 0 := by
      rw [bhattCoeffDerivFn_zero hp hq, neg_lt_zero]
      exact discreteKLDiv_pos_of_ne hp hne.symm
    have htend : Tendsto (fun t : ℝ ↦ (bhattCoeffFn p q t - bhattCoeffFn p q 0) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (bhattCoeffDerivFn p q 0)) := by
      have hts := hderiv0.tendsto_slope_zero
      simp only [zero_add, smul_eq_mul] at hts
      simpa only [inv_mul_eq_div] using
        hts.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.1 ht))
    have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (bhattCoeffFn p q t - bhattCoeffFn p q 0) / t < 0 :=
      htend.eventually (gt_mem_nhds hd_neg)
    have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, ht_neg, ht_Ioo⟩ := (hev_neg.and hev_mem).exists
    have hlt : bhattCoeffFn p q t < bhattCoeffFn p q 0 := by
      have h1 := mul_neg_of_neg_of_pos ht_neg ht_Ioo.1
      rw [div_mul_cancel₀ _ ht_Ioo.1.ne'] at h1
      linarith
    exact absurd (hβ_min ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩) (not_le.2 hlt)
  have hβ1 : β ≠ 1 := by
    rintro rfl
    have hderiv1 := hasDerivAt_bhattCoeffFn hp hq 1
    have hd_pos : 0 < bhattCoeffDerivFn p q 1 := by
      rw [bhattCoeffDerivFn_one hp hq]
      exact discreteKLDiv_pos_of_ne hq hne
    have htend : Tendsto (fun t : ℝ ↦ (bhattCoeffFn p q t - bhattCoeffFn p q 1) / (t - 1))
        (𝓝[<] (1 : ℝ)) (𝓝 (bhattCoeffDerivFn p q 1)) := by
      have hts := (hderiv1.hasDerivWithinAt (s := Set.Iio 1)).tendsto_slope
      have hnh : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Iio (1 : ℝ)] 1 ⊓ 𝓟 {1}ᶜ :=
        le_inf le_rfl (le_principal_iff.2 (eventually_nhdsWithin_of_forall fun _ ht ↦ ne_of_lt ht))
      refine (hts.mono_left hnh).congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope_def_field]
    have hev_pos : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        0 < (bhattCoeffFn p q t - bhattCoeffFn p q 1) / (t - 1) :=
      htend.eventually (lt_mem_nhds hd_pos)
    have hev_mem : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨t, ht_pos, ht_Ioo⟩ := (hev_pos.and hev_mem).exists
    have hlt : bhattCoeffFn p q t < bhattCoeffFn p q 1 := by
      have h1 := mul_neg_of_pos_of_neg ht_pos (sub_neg.2 ht_Ioo.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 ht_Ioo.2.ne)] at h1
      linarith
    exact absurd (hβ_min ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩) (not_le.2 hlt)
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hβ_mem.1 (Ne.symm hβ0), lt_of_le_of_ne hβ_mem.2 hβ1⟩
  have hloc : IsLocalMin (bhattCoeffFn p q) β :=
    hβ_min.isLocalMin (Icc_mem_nhds hβ_Ioo.1 hβ_Ioo.2)
  exact ⟨β, hβ_Ioo, hβ_min, (hasDerivAt_bhattCoeffFn hp hq β).deriv ▸ hloc.deriv_eq_zero⟩

/-- **Tilted exponential equalization at the Chernoff exponent**: for distinct full-support
probability mass functions $p, q \in \mathrm{PMF}(Y)$, there exists $\beta \in (0, 1)$ such that
the normalized exponential tilt $r_\beta(y) = p(y)^\beta q(y)^{1-\beta} / C_\beta(p \Vert q)$
satisfies $D_{\mathrm{KL}}(r_\beta \Vert p) = D_{\mathrm{KL}}(r_\beta \Vert q) = C(p \Vert q)$. -/
theorem exists_chernoffInfo_tilted_eq {p q : PMF Y} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (hne : p ≠ q) :
    ∃ r : PMF Y,
      (∀ y, 0 < r y) ∧
      discreteKLDiv r.toProbDist p.toProbDist = pmfChernoffInfo p q ∧
      discreteKLDiv r.toProbDist q.toProbDist = pmfChernoffInfo p q := by
  obtain ⟨β, hβ_Ioo, hβ_min, hderiv0⟩ := exists_bhattCoeffFn_min_Ioo hp hq hne
  set Z : ℝ := bhattCoeffFn p q β
  have hZ_pos : 0 < Z := bhattCoeffFn_pos hq β
  have hsum_Z : ∑ y : Y, (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z = 1 := by
    rw [← Finset.sum_div,
      show ∑ y : Y, (p y).toReal ^ β * (q y).toReal ^ (1 - β) = Z from rfl,
      div_self hZ_pos.ne']
  have hweights_nn : ∀ y : Y, 0 ≤ (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z := fun y ↦
    div_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hZ_pos.le
  have hr_prob : IsProbDist (fun y : Y ↦ (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z) :=
    isProbDist_iff.2 ⟨hweights_nn, hsum_Z⟩
  let r : PMF Y := hr_prob.toPMF
  have hr_pos : ∀ y : Y, 0 < r y := fun y ↦ by
    have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
    have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
    have hw_pos : 0 < (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z :=
      div_pos (mul_pos (Real.rpow_pos_of_pos hpy _) (Real.rpow_pos_of_pos hqy _)) hZ_pos
    rw [IsProbDist.toPMF_apply, ENNReal.ofReal_pos]
    exact hw_pos
  have hr_toReal : ∀ y : Y, r.toProbDist y = (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z :=
    fun y ↦ by simp [r, PMF.toProbDist_apply, ENNReal.toReal_ofReal (hweights_nn y)]
  have hchern_eq : pmfChernoffInfo p q = -Real.log Z := by
    have hcont := pmfSkewedBhattacharyyaDiv_continuous_full hp hq
    have hbdd : BddAbove ((fun b : ℝ ↦ pmfSkewedBhattacharyyaDiv b p q) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image hcont).bddAbove
    refine le_antisymm ?_ ?_
    · rw [pmfChernoffInfo_def]
      refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      dsimp only
      rw [pmfSkewedBhattacharyyaDiv_def, neg_le_neg_iff]
      exact Real.log_le_log hZ_pos (hβ_min hb)
    · exact le_csSup hbdd ⟨β, ⟨hβ_Ioo.1.le, hβ_Ioo.2.le⟩, rfl⟩
  have hkl_p : discreteKLDiv r.toProbDist p.toProbDist = -Real.log Z := by
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ y : Y,
        r.toProbDist y * Real.log (r.toProbDist y / p.toProbDist y) =
          r.toProbDist y * (-Real.log Z + (1 - β) * Real.log ((q y).toReal / (p y).toReal)) := by
      intro y
      have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
      have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
      have hratio : r.toProbDist y / p.toProbDist y =
          Z⁻¹ * ((q y).toReal / (p y).toReal) ^ (1 - β) := by
        rw [hr_toReal y, PMF.toProbDist_apply]
        have hpow : (p y).toReal ^ β / (p y).toReal = (p y).toReal ^ (-(1 - β)) := by
          nth_rw 2 [← Real.rpow_one (p y).toReal]
          rw [← Real.rpow_sub hpy]
          congr 1; ring
        rw [Real.div_rpow hqy.le hpy.le, div_eq_mul_inv]
        calc
          (p y).toReal ^ β * (q y).toReal ^ (1 - β) * Z⁻¹ * (p y).toReal⁻¹ =
              Z⁻¹ * ((q y).toReal ^ (1 - β) * ((p y).toReal ^ β / (p y).toReal)) := by ring
          _ = Z⁻¹ * ((q y).toReal ^ (1 - β) * ((p y).toReal ^ (1 - β))⁻¹) := by
              rw [hpow, Real.rpow_neg hpy.le]
      rw [hratio, Real.log_mul (inv_ne_zero hZ_pos.ne')
          (Real.rpow_pos_of_pos (div_pos hqy hpy) _).ne',
        Real.log_inv, Real.log_rpow (div_pos hqy hpy)]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.toProbDist_apply,
      r.sum_toReal_eq_one, one_mul]
    have hzero_term : ∑ y : Y,
        (r y).toReal * ((1 - β) * Real.log ((q y).toReal / (p y).toReal)) = 0 := by
      have h1 : ∀ y : Y,
          (r y).toReal * ((1 - β) * Real.log ((q y).toReal / (p y).toReal)) =
            (-(1 - β) / Z) * ((p y).toReal ^ β * (q y).toReal ^ (1 - β) *
              Real.log ((p y).toReal / (q y).toReal)) := fun y ↦ by
        have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
        have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
        rw [← PMF.toProbDist_apply r y, hr_toReal y,
          Real.log_div hqy.ne' hpy.ne', Real.log_div hpy.ne' hqy.ne']
        ring
      simp_rw [h1, ← Finset.mul_sum]
      change (-(1 - β) / Z) * bhattCoeffDerivFn p q β = 0
      rw [hderiv0, mul_zero]
    rw [hzero_term, add_zero]
  have hkl_q : discreteKLDiv r.toProbDist q.toProbDist = -Real.log Z := by
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ y : Y,
        r.toProbDist y * Real.log (r.toProbDist y / q.toProbDist y) =
          r.toProbDist y * (-Real.log Z + β * Real.log ((p y).toReal / (q y).toReal)) := by
      intro y
      have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
      have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
      have hratio : r.toProbDist y / q.toProbDist y =
          Z⁻¹ * ((p y).toReal / (q y).toReal) ^ β := by
        rw [hr_toReal y, PMF.toProbDist_apply]
        have hpow : (q y).toReal ^ (1 - β) / (q y).toReal = (q y).toReal ^ (-β) := by
          nth_rw 2 [← Real.rpow_one (q y).toReal]
          rw [← Real.rpow_sub hqy]
          congr 1; ring
        rw [Real.div_rpow hpy.le hqy.le, div_eq_mul_inv]
        calc
          (p y).toReal ^ β * (q y).toReal ^ (1 - β) * Z⁻¹ * (q y).toReal⁻¹ =
              Z⁻¹ * ((p y).toReal ^ β * ((q y).toReal ^ (1 - β) / (q y).toReal)) := by ring
          _ = Z⁻¹ * ((p y).toReal ^ β * ((q y).toReal ^ β)⁻¹) := by
              rw [hpow, Real.rpow_neg hqy.le]
      rw [hratio, Real.log_mul (inv_ne_zero hZ_pos.ne')
          (Real.rpow_pos_of_pos (div_pos hpy hqy) _).ne',
        Real.log_inv, Real.log_rpow (div_pos hpy hqy)]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.toProbDist_apply,
      r.sum_toReal_eq_one, one_mul]
    have hzero_term : ∑ y : Y,
        (r y).toReal * (β * Real.log ((p y).toReal / (q y).toReal)) = 0 := by
      have h1 : ∀ y : Y,
          (r y).toReal * (β * Real.log ((p y).toReal / (q y).toReal)) =
            (β / Z) * ((p y).toReal ^ β * (q y).toReal ^ (1 - β) *
              Real.log ((p y).toReal / (q y).toReal)) := fun y ↦ by
        rw [← PMF.toProbDist_apply r y, hr_toReal y]; ring
      simp_rw [h1, ← Finset.mul_sum]
      change (β / Z) * bhattCoeffDerivFn p q β = 0
      rw [hderiv0, mul_zero]
    rw [hzero_term, add_zero]
  exact ⟨r, hr_pos, hkl_p.trans hchern_eq.symm, hkl_q.trans hchern_eq.symm⟩

/-- **Cover–Thomas minimax characterization of Chernoff information**: for full-support
$p, q \in \mathrm{PMF}(Y)$,
$C(p \Vert q) = \inf_{r} \max(D_{\mathrm{KL}}(r \Vert p), D_{\mathrm{KL}}(r \Vert q))$. -/
theorem pmfChernoffInfo_eq_sInf_max_discreteKLDiv {p q : PMF Y}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    pmfChernoffInfo p q =
      ⨅ r : PMF Y, max (discreteKLDiv r.toProbDist p.toProbDist)
        (discreteKLDiv r.toProbDist q.toProbDist) := by
  have _ : Nonempty (PMF Y) := ⟨p⟩
  have hbdd : BddBelow (Set.range fun r : PMF Y ↦
      max (discreteKLDiv r.toProbDist p.toProbDist) (discreteKLDiv r.toProbDist q.toProbDist)) :=
    ⟨0, by
      rintro _ ⟨r, rfl⟩
      exact le_max_of_le_left <| discreteKLDiv_nonneg r.toProbDist_nonneg p.toProbDist_nonneg
        r.sum_toReal_eq_one p.sum_toReal_eq_one fun y hy ↦
          False.elim ((ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)).ne' hy)⟩
  by_cases hpq : p = q
  · subst hpq
    rw [pmfChernoffInfo_self hp]
    refine le_antisymm (le_ciInf fun r ↦ ?_) ?_
    · exact le_max_of_le_left <| discreteKLDiv_nonneg r.toProbDist_nonneg p.toProbDist_nonneg
        r.sum_toReal_eq_one p.sum_toReal_eq_one fun y hy ↦
          False.elim ((ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)).ne' hy)
    · refine (ciInf_le hbdd p).trans_eq ?_
      simp [discreteKLDiv_self]
  · obtain ⟨β, hβ_Ioo, hβ_min, _⟩ := exists_bhattCoeffFn_min_Ioo hp hq hpq
    obtain ⟨r₀, _, hr₀_p, hr₀_q⟩ := exists_chernoffInfo_tilted_eq hp hq hpq
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun r ↦ ?_
      set Z : ℝ := bhattCoeffFn p q β
      have hZ_pos : 0 < Z := bhattCoeffFn_pos hq β
      have hweights_nn : ∀ y : Y, 0 ≤ (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z := fun y ↦
        div_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hZ_pos.le
      have hsum_Z : ∑ y : Y, (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z = 1 := by
        rw [← Finset.sum_div,
          show ∑ y : Y, (p y).toReal ^ β * (q y).toReal ^ (1 - β) = Z from rfl,
          div_self hZ_pos.ne']
      let r_tilt : PMF Y := (isProbDist_iff.2 ⟨hweights_nn, hsum_Z⟩).toPMF
      have hrt_toReal : ∀ y : Y,
          r_tilt.toProbDist y = (p y).toReal ^ β * (q y).toReal ^ (1 - β) / Z := fun y ↦ by
        simp [r_tilt, PMF.toProbDist_apply, ENNReal.toReal_ofReal (hweights_nn y)]
      have hrt_pos : ∀ y : Y, r_tilt.toProbDist y = 0 → r.toProbDist y = 0 := fun y hy ↦ by
        exfalso
        have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
        have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
        rw [hrt_toReal] at hy
        exact (div_pos (mul_pos (Real.rpow_pos_of_pos hpy _) (Real.rpow_pos_of_pos hqy _))
          hZ_pos).ne' hy
      have hkl_nonneg : 0 ≤ discreteKLDiv r.toProbDist r_tilt.toProbDist :=
        discreteKLDiv_nonneg r.toProbDist_nonneg r_tilt.toProbDist_nonneg r.sum_toReal_eq_one
          r_tilt.sum_toReal_eq_one hrt_pos
      have hid : β * discreteKLDiv r.toProbDist p.toProbDist +
            (1 - β) * discreteKLDiv r.toProbDist q.toProbDist =
          discreteKLDiv r.toProbDist r_tilt.toProbDist - Real.log Z := by
        simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hr_sum1 : ∑ y : Y, (r y).toReal = 1 := r.sum_toReal_eq_one
        have hterm : ∀ y : Y,
            β * (r.toProbDist y * Real.log (r.toProbDist y / (p y).toReal)) +
              (1 - β) * (r.toProbDist y * Real.log (r.toProbDist y / (q y).toReal)) =
            r.toProbDist y * Real.log (r.toProbDist y / r_tilt.toProbDist y) -
              r.toProbDist y * Real.log Z := fun y ↦ by
          rcases eq_or_lt_of_le (r.toProbDist_nonneg y) with hy0 | hy_pos
          · rw [← hy0]
            simp
          · have hpy : 0 < (p y).toReal := ENNReal.toReal_pos (hp y).ne' (p.apply_ne_top y)
            have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)
            have hrty_pos : 0 < r_tilt.toProbDist y := by
              rw [hrt_toReal]
              exact div_pos (mul_pos (Real.rpow_pos_of_pos hpy _) (Real.rpow_pos_of_pos hqy _))
                hZ_pos
            rw [Real.log_div hy_pos.ne' hpy.ne', Real.log_div hy_pos.ne' hqy.ne',
              Real.log_div hy_pos.ne' hrty_pos.ne', hrt_toReal y,
              Real.log_div (mul_pos (Real.rpow_pos_of_pos hpy _)
                (Real.rpow_pos_of_pos hqy _)).ne' hZ_pos.ne',
              Real.log_mul (Real.rpow_pos_of_pos hpy _).ne' (Real.rpow_pos_of_pos hqy _).ne',
              Real.log_rpow hpy, Real.log_rpow hqy]
            ring
        simp_rw [PMF.toProbDist_apply] at hterm ⊢
        calc
          ∑ y : Y, (β * ((r y).toReal * Real.log ((r y).toReal / (p y).toReal)) +
              (1 - β) * ((r y).toReal * Real.log ((r y).toReal / (q y).toReal)))
              = ∑ y : Y, ((r y).toReal * Real.log ((r y).toReal / (r_tilt y).toReal) -
                  (r y).toReal * Real.log Z) := Finset.sum_congr rfl fun y _ ↦ hterm y
          _ = (∑ y : Y, (r y).toReal * Real.log ((r y).toReal / (r_tilt y).toReal)) -
                (∑ y : Y, (r y).toReal) * Real.log Z := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = (∑ y : Y, (r y).toReal * Real.log ((r y).toReal / (r_tilt y).toReal)) -
                Real.log Z := by
              rw [hr_sum1, one_mul]
      have hchern_eq : pmfChernoffInfo p q = -Real.log Z := by
        have hcont := pmfSkewedBhattacharyyaDiv_continuous_full hp hq
        have hbddC :
            BddAbove ((fun b : ℝ ↦ pmfSkewedBhattacharyyaDiv b p q) '' Set.Icc (0 : ℝ) 1) :=
          (isCompact_Icc.image hcont).bddAbove
        refine le_antisymm ?_ (le_csSup hbddC ⟨β, ⟨hβ_Ioo.1.le, hβ_Ioo.2.le⟩, rfl⟩)
        rw [pmfChernoffInfo_def]
        refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
        rintro _ ⟨b, hb, rfl⟩
        dsimp only
        rw [pmfSkewedBhattacharyyaDiv_def, neg_le_neg_iff]
        exact Real.log_le_log hZ_pos (hβ_min hb)
      have hconv : β * discreteKLDiv r.toProbDist p.toProbDist +
            (1 - β) * discreteKLDiv r.toProbDist q.toProbDist ≤
          max (discreteKLDiv r.toProbDist p.toProbDist)
            (discreteKLDiv r.toProbDist q.toProbDist) := by
        calc
          β * discreteKLDiv r.toProbDist p.toProbDist +
              (1 - β) * discreteKLDiv r.toProbDist q.toProbDist
              ≤ β * max (discreteKLDiv r.toProbDist p.toProbDist)
                  (discreteKLDiv r.toProbDist q.toProbDist) +
                (1 - β) * max (discreteKLDiv r.toProbDist p.toProbDist)
                  (discreteKLDiv r.toProbDist q.toProbDist) := by
              gcongr
              · exact hβ_Ioo.1.le
              · exact le_max_left _ _
              · exact sub_nonneg.2 hβ_Ioo.2.le
              · exact le_max_right _ _
          _ = max (discreteKLDiv r.toProbDist p.toProbDist)
                (discreteKLDiv r.toProbDist q.toProbDist) := by ring
      linarith
    · refine (ciInf_le hbdd r₀).trans_eq ?_
      rw [hr₀_p, hr₀_q, max_self]

end FinitePMF

section Witness

private noncomputable def boolBernoulliPMF (a : ℝ≥0) (ha : a ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (a : ℝ≥0∞) else ((1 - a : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add, add_tsub_cancel_of_le ha,
      ENNReal.coe_one])

private lemma boolBernoulliPMF_toReal_true {a : ℝ≥0} (ha : a ≤ 1) :
    (boolBernoulliPMF a ha true).toReal = a := by
  simp [boolBernoulliPMF]

private lemma boolBernoulliPMF_toReal_false {a : ℝ≥0} (ha : a ≤ 1) :
    (boolBernoulliPMF a ha false).toReal = 1 - a := by
  rw [boolBernoulliPMF, PMF.ofFintype_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_toReal, NNReal.coe_sub ha,
    NNReal.coe_one]

private lemma boolBernoulliPMF_pos {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) (b : Bool) :
    0 < boolBernoulliPMF a ha1.le b := by
  cases b
  · simp [boolBernoulliPMF, ha1]
  · simp [boolBernoulliPMF, ha0]

/-- Concrete witness on `Bool` showing distinct full-support `PMF`s with equalized tilted
distribution and `0 < pmfChernoffInfo p q < discreteKLDiv p.toProbDist q.toProbDist`. -/
theorem exists_bool_pmfChernoffInfo_witness :
    ∃ p q : PMF Bool,
      (∀ b, 0 < p b) ∧ (∀ b, 0 < q b) ∧ p ≠ q ∧
      0 < pmfChernoffInfo p q ∧
      pmfChernoffInfo p q < discreteKLDiv p.toProbDist q.toProbDist ∧
      ∃ r : PMF Bool,
        discreteKLDiv r.toProbDist p.toProbDist = pmfChernoffInfo p q ∧
        discreteKLDiv r.toProbDist q.toProbDist = pmfChernoffInfo p q := by
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h34 : (3 / 4 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≤ 1)
  let p : PMF Bool := boolBernoulliPMF (1 / 4) h14
  let q : PMF Bool := boolBernoulliPMF (3 / 4) h34
  have hp_pos : ∀ b, 0 < p b := boolBernoulliPMF_pos (by norm_num) (by norm_num)
  have hq_pos : ∀ b, 0 < q b := boolBernoulliPMF_pos (by norm_num) (by norm_num)
  have hne : p ≠ q := fun heq ↦ by
    have ht := congrArg (fun r : PMF Bool ↦ (r true).toReal) heq
    rw [boolBernoulliPMF_toReal_true h14, boolBernoulliPMF_toReal_true h34] at ht
    norm_num at ht
  obtain ⟨r, _, hrp, hrq⟩ := exists_chernoffInfo_tilted_eq hp_pos hq_pos hne
  have hcoeff : pmfSkewedBhattacharyyaCoeff (1 / 2) p q = Real.sqrt 3 / 2 := by
    rw [pmfSkewedBhattacharyyaCoeff_def, Fintype.sum_bool,
      boolBernoulliPMF_toReal_true h14, boolBernoulliPMF_toReal_false h14,
      boolBernoulliPMF_toReal_true h34, boolBernoulliPMF_toReal_false h34]
    have hs34 : (3 / 4 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 3 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    norm_num only [hsub, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [hs34]
    ring
  have h12_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hchern_eq : pmfChernoffInfo p q = -Real.log (Real.sqrt 3 / 2) := by
    have hle_amgm : ∀ β ∈ Set.Icc (0 : ℝ) 1,
        pmfSkewedBhattacharyyaDiv β p q ≤ -Real.log (Real.sqrt 3 / 2) := by
      intro β _
      rw [pmfSkewedBhattacharyyaDiv_def, neg_le_neg_iff]
      refine Real.log_le_log (by positivity) ?_
      rw [pmfSkewedBhattacharyyaCoeff_def, Fintype.sum_bool,
        boolBernoulliPMF_toReal_true h14, boolBernoulliPMF_toReal_false h14,
        boolBernoulliPMF_toReal_true h34, boolBernoulliPMF_toReal_false h34]
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      set u : ℝ := (3 / 4 : ℝ) ^ β * (1 / 4 : ℝ) ^ (1 - β)
      set v : ℝ := (1 / 4 : ℝ) ^ β * (3 / 4 : ℝ) ^ (1 - β)
      have hu_pos : 0 < u := by positivity
      have hv_pos : 0 < v := by positivity
      have huv : u * v = 3 / 16 := by
        dsimp [u, v]
        calc
          ((3 / 4 : ℝ) ^ β * (1 / 4 : ℝ) ^ (1 - β)) *
              ((1 / 4 : ℝ) ^ β * (3 / 4 : ℝ) ^ (1 - β))
              = ((3 / 4 : ℝ) ^ β * (3 / 4 : ℝ) ^ (1 - β)) *
                  ((1 / 4 : ℝ) ^ β * (1 / 4 : ℝ) ^ (1 - β)) := by ring
          _ = (3 / 4 : ℝ) * (1 / 4 : ℝ) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                add_sub_cancel, Real.rpow_one, Real.rpow_one]
          _ = 3 / 16 := by norm_num
      have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (u * v) = Real.sqrt 3 / 4 := by
        rw [huv, Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hsum : Real.sqrt 3 / 2 ≤ u + v := by
        nlinarith [Real.sq_sqrt hu_pos.le, Real.sq_sqrt hv_pos.le,
          Real.sqrt_mul hu_pos.le v, hrt]
      simpa [add_comm] using hsum
    have hbdd : BddAbove ((fun b : ℝ ↦ pmfSkewedBhattacharyyaDiv b p q) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image (pmfSkewedBhattacharyyaDiv_continuous_full hp_pos hq_pos)).bddAbove
    have hle_sup : pmfChernoffInfo p q ≤ -Real.log (Real.sqrt 3 / 2) := by
      rw [pmfChernoffInfo_def]
      refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      exact hle_amgm b hb
    have hge_sup : -Real.log (Real.sqrt 3 / 2) ≤ pmfChernoffInfo p q := by
      calc
        -Real.log (Real.sqrt 3 / 2) = pmfSkewedBhattacharyyaDiv (1 / 2) p q := by
            rw [pmfSkewedBhattacharyyaDiv_def, hcoeff]
        _ ≤ pmfChernoffInfo p q := le_csSup hbdd ⟨1 / 2, h12_mem, rfl⟩
    exact le_antisymm hle_sup hge_sup
  have hkl_val : discreteKLDiv p.toProbDist q.toProbDist = Real.log (Real.sqrt 3) := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_bool, PMF.toProbDist_apply, PMF.toProbDist_apply,
      PMF.toProbDist_apply, PMF.toProbDist_apply,
      boolBernoulliPMF_toReal_true h14, boolBernoulliPMF_toReal_false h14,
      boolBernoulliPMF_toReal_true h34, boolBernoulliPMF_toReal_false h34]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv, Real.sqrt_eq_rpow,
      Real.log_rpow (by norm_num)]
    ring
  have hkl_gt : pmfChernoffInfo p q < discreteKLDiv p.toProbDist q.toProbDist := by
    rw [hchern_eq, hkl_val, ← Real.log_inv, inv_div]
    refine Real.log_lt_log (by positivity) ?_
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨p, q, hp_pos, hq_pos, hne,
    pmfChernoffInfo_pos_of_ne hp_pos hq_pos hne, hkl_gt, r, hrp, hrq⟩

end Witness

end InformationTheory
