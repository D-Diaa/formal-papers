module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Independence.Basic

import TauCeti.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Exchangeable Weighted Conformal Prediction Gap and Covariate Shift

Finite-sample coverage bounds for weighted conformal prediction under non-exchangeability and
likelihood-ratio covariate shift, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All public declarations live in `namespace PaperLib.Statistics.DecisionTheory`.

## Main definitions

* `weightedConformalQuantile`: weighted empirical conformal quantile
  `Q_level(∑ wCalib_i δ_{s_i} + wTest δ_{+∞})` in `EReal`.
* `conformalPredictionSet`: weighted conformal prediction set `{y ∈ Yset | score x y ≤ q}`.
* `jointScoreLaw` and `swappedJointScoreLaw`: joint score distribution and calibration-test
  swapped distribution.
* `weightedConformalTVPenalty`: total-variation non-exchangeability penalty.

## Main results

* `barberCandes_weightedConformal_tvGap`: Barber–Candès–Ramdas–Tibshirani non-exchangeable
  coverage gap `≥ 1 - α - weightedConformalTVPenalty`.
* `barberCandes_weightedConformal_exchangeable_collapse`: exact `1 - α` collapse under pairwise
  calibration-test swap invariance.
* `barberCandes_weightedConformal_indep_marginal_tvGap`: independent non-identical marginal
  total-variation coverage lower bound.
* `covariateShift_weightedConformal_exact_coverage`: exact finite-sample coverage under
  likelihood-ratio covariate shift.

## References

* Rina Foygel Barber, Emmanuel J. Candès, Aaditya Ramdas, and Ryan J. Tibshirani,
  *Conformal prediction beyond exchangeability*, The Annals of Statistics 51 (2023), no. 2,
  816–845, DOI `10.1214/23-aos2276`.
* Ryan J. Tibshirani, Rina Foygel Barber, Emmanuel J. Candès, and Aaditya Ramdas,
  *Conformal prediction under covariate shift*, Advances in Neural Information Processing Systems
  32 (2019).
-/

public section
noncomputable section

namespace PaperLib.Statistics.DecisionTheory

open MeasureTheory ProbabilityTheory Statistics
open scoped BigOperators ENNReal NNReal

/-- Weighted empirical conformal quantile `Q_level(∑ wCalib_i δ_{s_i} + wTest δ_{+∞})` in
`EReal`. -/
def weightedConformalQuantile {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (level : ℝ) : EReal :=
  sInf {t : EReal |
    level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
      if t = ⊤ then wTest else 0}

/-- Definitional equality for `weightedConformalQuantile`. -/
theorem weightedConformalQuantile_def {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (level : ℝ) :
    weightedConformalQuantile wCalib wTest s level =
      sInf {t : EReal |
        level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
          if t = ⊤ then wTest else 0} := by rfl

private lemma weightedConformalMass_bot {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ ⊥, wCalib i) +
      (if (⊥ : EReal) = ⊤ then wTest else 0) = 0 := by
  have hemp : (Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ ⊥) = ∅ := by
    ext i; simp [EReal.coe_ne_bot]
  rw [hemp, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h bot_ne_top, add_zero]

private lemma weightedConformalMass_coe {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (r : ℝ) :
    (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ (r : EReal), wCalib i) +
      (if (r : EReal) = ⊤ then wTest else 0) =
    ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s i ≤ r, wCalib i := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (EReal.coe_ne_top r), add_zero]
  simp only [EReal.coe_le_coe_iff]

/-- At any positive target level `0 < level`, `weightedConformalQuantile` is strictly above
`⊥`. -/
theorem weightedConformalQuantile_ne_bot {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) {level : ℝ} (hlevel : 0 < level) :
    weightedConformalQuantile wCalib wTest s level ≠ ⊥ := by
  rw [weightedConformalQuantile_def]
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with hemp | hne
  · have hle : ⊤ ≤ sInf {t : EReal |
        level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
          if t = ⊤ then wTest else 0} := by
      refine le_sInf fun t ht ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at ht
      rw [hemp, Finset.filter_empty, Finset.sum_empty, zero_add] at ht
      by_cases htop : t = ⊤
      · exact htop ▸ le_rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop] at ht; linarith
    intro hbot
    rw [hbot, top_le_iff] at hle
    exact bot_ne_top hle
  · let m : ℝ := Finset.univ.inf' hne s
    have hm_le : (m : EReal) ≤ sInf {t : EReal |
        level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
          if t = ⊤ then wTest else 0} := by
      refine le_sInf fun t ht ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at ht
      induction t using EReal.rec with
      | bot =>
        rw [weightedConformalMass_bot] at ht; linarith
      | coe r =>
        rw [weightedConformalMass_coe] at ht
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        have hemp : (Finset.univ.filter fun i : Fin n ↦ s i ≤ r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          exact not_le_of_gt (lt_of_lt_of_le (not_le.mp hlt) (Finset.inf'_le s (Finset.mem_univ i)))
        rw [hemp, Finset.sum_empty] at ht
        linarith
      | top => exact le_top
    intro hbot
    rw [hbot, le_bot_iff] at hm_le
    exact EReal.coe_ne_bot m hm_le

/-- Finiteness criterion: for nonnegative calibration weights, `weightedConformalQuantile < ⊤`
if and only if `level ≤ ∑ i, wCalib i`. -/
theorem weightedConformalQuantile_lt_top_iff {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest : ℝ) (s : Fin n → ℝ) (level : ℝ) :
    weightedConformalQuantile wCalib wTest s level < ⊤ ↔ level ≤ ∑ i, wCalib i := by
  rw [weightedConformalQuantile_def]
  constructor
  · intro hlt
    obtain ⟨t, ht, htt⟩ := sInf_lt_iff.mp hlt
    dsimp only [Set.mem_ofPred_eq] at ht
    induction t using EReal.rec with
    | bot =>
      rw [weightedConformalMass_bot] at ht
      exact ht.trans (Finset.sum_nonneg fun i _ ↦ hw i)
    | coe r =>
      rw [weightedConformalMass_coe] at ht
      exact ht.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ hw i)
    | top => exact (lt_irrefl ⊤ htt).elim
  · intro hle
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with hemp | hne
    · refine (sInf_le (a := ((0 : ℝ) : EReal)) ?_).trans_lt (EReal.coe_lt_top 0)
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_coe, hemp, Finset.filter_empty, Finset.sum_empty]
      simpa [hemp] using hle
    · let M : ℝ := Finset.univ.sup' hne s
      refine (sInf_le (a := (M : EReal)) ?_).trans_lt (EReal.coe_lt_top M)
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_coe,
        Finset.filter_eq_self.mpr fun i hi ↦ Finset.le_sup' s hi]
      exact hle

/-- Whenever `∑ i, wCalib i < level` (with `0 ≤ wCalib`), `weightedConformalQuantile` equals
`⊤`. -/
theorem weightedConformalQuantile_eq_top_of_gt {n : ℕ} {wCalib : Fin n → ℝ}
    {wTest : ℝ} {s : Fin n → ℝ} {level : ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (hgt : ∑ i, wCalib i < level) :
    weightedConformalQuantile wCalib wTest s level = ⊤ := by
  rw [← not_lt_top_iff, weightedConformalQuantile_lt_top_iff hw, not_le]
  exact hgt

/-- Weighted conformal prediction set `{y ∈ Yset | score x y ≤ q}`. -/
def conformalPredictionSet {X Y : Type*} (Yset : Set Y) (score : X → Y → ℝ)
    (q : EReal) (x : X) : Set Y :=
  {y ∈ Yset | (score x y : EReal) ≤ q}

/-- Definitional equality for `conformalPredictionSet`. -/
theorem conformalPredictionSet_def {X Y : Type*} (Yset : Set Y) (score : X → Y → ℝ)
    (q : EReal) (x : X) :
    conformalPredictionSet Yset score q x = {y ∈ Yset | (score x y : EReal) ≤ q} := by rfl

/-- Membership characterization for `conformalPredictionSet`. -/
@[simp]
theorem mem_conformalPredictionSet_iff {X Y : Type*} {Yset : Set Y} {score : X → Y → ℝ}
    {q : EReal} {x : X} {y : Y} :
    y ∈ conformalPredictionSet Yset score q x ↔ y ∈ Yset ∧ (score x y : EReal) ≤ q := by
  rw [conformalPredictionSet_def]; rfl

/-- Joint distribution of `(n + 1)` nonconformity scores `S : Fin (n + 1) → Ω → ℝ`. -/
def jointScoreLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) : Measure (Fin (n + 1) → ℝ) :=
  P.map fun ω j ↦ S j ω

/-- Joint distribution of scores with calibration index `i` swapped with test index
`Fin.last n`. -/
def swappedJointScoreLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (i : Fin n) : Measure (Fin (n + 1) → ℝ) :=
  P.map fun ω j ↦ S (Equiv.swap i.castSucc (Fin.last n) j) ω

/-- Definitional equality for `jointScoreLaw`. -/
theorem jointScoreLaw_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) :
    jointScoreLaw P S = P.map fun ω j ↦ S j ω := by rfl

/-- Definitional equality for `swappedJointScoreLaw`. -/
theorem swappedJointScoreLaw_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (i : Fin n) :
    swappedJointScoreLaw P S i =
      P.map fun ω j ↦ S (Equiv.swap i.castSucc (Fin.last n) j) ω := by rfl

/-- Total-variation non-exchangeability penalty
`(1 / 2) * ∑ i : Fin n, wCalib i * tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i)`. -/
def weightedConformalTVPenalty {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
    wCalib i * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i)

/-- Definitional equality for `weightedConformalTVPenalty`. -/
theorem weightedConformalTVPenalty_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ) :
    weightedConformalTVPenalty P S wCalib =
      (1 / 2 : ℝ) * ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) := by rfl

/-- Pointwise evaluation of `weightedConformalTVPenalty`. -/
@[simp]
theorem weightedConformalTVPenalty_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ) :
    weightedConformalTVPenalty P S wCalib =
      (1 / 2 : ℝ) * ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) := by rfl

/-- Nonnegativity of `weightedConformalTVPenalty` for nonnegative calibration weights. -/
theorem weightedConformalTVPenalty_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i) :
    0 ≤ weightedConformalTVPenalty P S wCalib :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) tvDist_nonneg)

/-- Vanishing of `weightedConformalTVPenalty` under pairwise calibration-test swap invariance. -/
theorem weightedConformalTVPenalty_eq_zero_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ)
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    weightedConformalTVPenalty P S wCalib = 0 := by
  rw [weightedConformalTVPenalty_def, Finset.sum_eq_zero fun i _ ↦ by
    rw [hexch i, tvDist_self, mul_zero], mul_zero]

private lemma weightedConformalQuantile_lt_coe_iff {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest : ℝ) (s : Fin n → ℝ) (level y : ℝ) :
    weightedConformalQuantile wCalib wTest s level < (y : EReal) ↔
      ∃ t : ℝ, t < y ∧ level ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s i ≤ t, wCalib i := by
  rw [weightedConformalQuantile_def, sInf_lt_iff]
  by_cases hpos : 0 < level
  · constructor
    · rintro ⟨t, ht, hty⟩
      dsimp only [Set.mem_ofPred_eq] at ht
      induction t using EReal.rec with
      | bot =>
        rw [weightedConformalMass_bot] at ht; linarith
      | coe r =>
        rw [weightedConformalMass_coe] at ht
        exact ⟨r, EReal.coe_lt_coe_iff.mp hty, ht⟩
      | top => exact absurd hty (not_lt_of_ge le_top)
    · rintro ⟨t, hty, ht⟩
      refine ⟨(t : EReal), ?_, EReal.coe_lt_coe_iff.mpr hty⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_coe]
      exact ht
  · have hle0 : level ≤ 0 := le_of_not_gt hpos
    constructor
    · intro _
      exact ⟨y - 1, by linarith, hle0.trans (Finset.sum_nonneg fun i _ ↦ hw i)⟩
    · intro _
      refine ⟨⊥, ?_, EReal.bot_lt_coe y⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_bot]
      exact hle0

private lemma weightedConformalQuantile_lt_iff_exists_subset {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest : ℝ) (s : Fin n → ℝ) (level y : ℝ) :
    weightedConformalQuantile wCalib wTest s level < (y : EReal) ↔
      level ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s i < y, wCalib i := by
  rw [weightedConformalQuantile_lt_coe_iff hw]
  constructor
  · rintro ⟨t, hty, ht⟩
    exact ht.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hty⟩)
      fun i _ _ ↦ hw i)
  · intro hle
    set A := Finset.univ.filter fun i : Fin n ↦ s i < y
    by_cases hne : A.Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := A.exists_max_image s hne
      refine ⟨s i₀, (Finset.mem_filter.mp hi₀).2, hle.trans ?_⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax i hi⟩)
        fun i _ _ ↦ hw i
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hA0, Finset.sum_empty] at hle
      exact ⟨y - 1, by linarith, hle.trans (Finset.sum_nonneg fun i _ ↦ hw i)⟩

private lemma measurableSet_weightedConformal_bad {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest level : ℝ) :
    MeasurableSet {v : Fin (n + 1) → ℝ |
      weightedConformalQuantile wCalib wTest (v ∘ Fin.castSucc) level <
        (v (Fin.last n) : EReal)} := by
  have hEq : {v : Fin (n + 1) → ℝ |
      weightedConformalQuantile wCalib wTest (v ∘ Fin.castSucc) level <
        (v (Fin.last n) : EReal)} =
      {v : Fin (n + 1) → ℝ |
        level ≤ ∑ i : Fin n, if v i.castSucc < v (Fin.last n) then wCalib i else 0} :=
    Set.ext fun v ↦ by
      simp only [Set.mem_ofPred_eq, weightedConformalQuantile_lt_iff_exists_subset hw,
        Finset.sum_filter]
      rfl
  rw [hEq]
  refine measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ ↦ ?_)
  exact Measurable.ite
    (measurableSet_lt (measurable_pi_apply i.castSucc) (measurable_pi_apply (Fin.last n)))
    measurable_const measurable_const

private lemma abs_measureReal_sub_le_half_tvDist {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set 𝓧} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  have hcompl : μ.real sᶜ - ν.real sᶜ = -(μ.real s - ν.real s) := by
    rw [probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs]; ring
  have h1 : |μ.real s - ν.real s| ≤ MeasureTheory.tvDist (μ.restrict s) (ν.restrict s) := by
    obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.restrict s) (ν.restrict s)
    rw [hA.tvDist_eq]
    have hμA : (μ.restrict s).real A ≤ (ν.restrict s).real A := by
      have h1' : (μ.restrict s) A ≤ (ν.restrict s) A := by
        simpa only [Measure.restrict_apply_univ] using hA.le_on Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1'
    have hνAc : (ν.restrict s).real Aᶜ ≤ (μ.restrict s).real Aᶜ := by
      have h2' : (ν.restrict s) Aᶜ ≤ (μ.restrict s) Aᶜ := by
        simpa only [Measure.restrict_apply_univ] using hA.ge_on_compl Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h2'
    have hsumμ : (μ.restrict s).real A + (μ.restrict s).real Aᶜ = μ.real s := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    have hsumν : (ν.restrict s).real A + (ν.restrict s).real Aᶜ = ν.real s := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    rw [abs_le]; constructor <;> linarith
  have h2 : |μ.real sᶜ - ν.real sᶜ| ≤ MeasureTheory.tvDist (μ.restrict sᶜ) (ν.restrict sᶜ) := by
    obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.restrict sᶜ) (ν.restrict sᶜ)
    rw [hA.tvDist_eq]
    have hμA : (μ.restrict sᶜ).real A ≤ (ν.restrict sᶜ).real A := by
      have h1' : (μ.restrict sᶜ) A ≤ (ν.restrict sᶜ) A := by
        simpa only [Measure.restrict_apply_univ] using hA.le_on Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1'
    have hνAc : (ν.restrict sᶜ).real Aᶜ ≤ (μ.restrict sᶜ).real Aᶜ := by
      have h2' : (ν.restrict sᶜ) Aᶜ ≤ (μ.restrict sᶜ) Aᶜ := by
        simpa only [Measure.restrict_apply_univ] using hA.ge_on_compl Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h2'
    have hsumμ : (μ.restrict sᶜ).real A + (μ.restrict sᶜ).real Aᶜ = μ.real sᶜ := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    have hsumν : (ν.restrict sᶜ).real A + (ν.restrict sᶜ).real Aᶜ = ν.real sᶜ := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    rw [abs_le]; constructor <;> linarith
  rw [hcompl, abs_neg] at h2
  have hadd := MeasureTheory.tvDist_restrict_add_compl (μ := μ) (ν := ν) hs
  linarith

private lemma barberCandes_deterministic_strange_weight_le {n : ℕ}
    {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : 0 ≤ α)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (v : Fin (n + 1) → ℝ) :
    let wFull : Fin (n + 1) → ℝ := Fin.snoc wCalib wTest
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦
      weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ v (Equiv.swap j (Fin.last n) i.castSucc)) (1 - α) < (v j : EReal)),
      wFull j ≤ α := by
  intro wFull
  set Sbad := Finset.univ.filter fun j : Fin (n + 1) ↦
    weightedConformalQuantile wCalib wTest
      (fun i : Fin n ↦ v (Equiv.swap j (Fin.last n) i.castSucc)) (1 - α) < (v j : EReal)
  by_cases hne : Sbad.Nonempty
  · obtain ⟨j₀, hj₀, hmin⟩ := Sbad.exists_min_image v hne
    have hbad : weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ v (Equiv.swap j₀ (Fin.last n) i.castSucc)) (1 - α) < (v j₀ : EReal) :=
      (Finset.mem_filter.mp hj₀).2
    rw [weightedConformalQuantile_lt_iff_exists_subset hw] at hbad
    set Igood := Finset.univ.filter fun i : Fin n ↦
      v (Equiv.swap j₀ (Fin.last n) i.castSucc) < v j₀
    have hle_good : ∑ i ∈ Igood, wCalib i ≤ ∑ k ∈ Sbadᶜ, wFull k := by
      have himg : ∑ i ∈ Igood, wCalib i ≤
          ∑ i ∈ Igood, wFull (Equiv.swap j₀ (Fin.last n) i.castSucc) :=
        Finset.sum_le_sum fun i _ ↦ by
          by_cases h : i.castSucc = j₀
          · rw [h, Equiv.swap_apply_left]; simpa [wFull] using hw_le i
          · rw [Equiv.swap_apply_of_ne_of_ne h (Fin.castSucc_ne_last i)]
            simp [wFull]
      refine himg.trans ?_
      have hmaps : ∀ i ∈ Igood, Equiv.swap j₀ (Fin.last n) i.castSucc ∈ Sbadᶜ := fun i hi ↦ by
        rw [Finset.mem_compl]
        intro hmem
        exact not_le_of_gt (Finset.mem_filter.mp hi).2 (hmin _ hmem)
      have hinj : Set.InjOn (fun i : Fin n ↦ Equiv.swap j₀ (Fin.last n) i.castSucc) Igood :=
        fun _ _ _ _ h ↦ Fin.castSucc_injective n ((Equiv.swap j₀ (Fin.last n)).injective h)
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmaps) fun k _ _ ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [wFull, Fin.snoc_last]
        cases n with
        | zero => simp at hsum; linarith
        | succ n' => exact (hw 0).trans (hw_le 0)
      · simpa [wFull] using hw i
    have htot : ∑ k ∈ Sbad, wFull k + ∑ k ∈ Sbadᶜ, wFull k = 1 := by
      rw [Finset.sum_add_sum_compl, Fin.sum_univ_castSucc]
      simpa [wFull] using hsum
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hα

private lemma weightedConformal_score_tvGap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j)) :
    1 - α - weightedConformalTVPenalty P S wCalib ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  let Ebad : Set (Fin (n + 1) → ℝ) := {v | weightedConformalQuantile wCalib wTest
    (v ∘ Fin.castSucc) (1 - α) < (v (Fin.last n) : EReal)}
  have hEbad : MeasurableSet Ebad := measurableSet_weightedConformal_bad hw wTest (1 - α)
  have hS_pi : Measurable fun ω (j : Fin (n + 1)) ↦ S j ω := Measurable.of_eval hS
  have hP_joint : IsProbabilityMeasure (jointScoreLaw P S) :=
    (Measure.isProbabilityMeasure_map_iff hS_pi.aemeasurable).mpr inferInstance
  have hP_swap : ∀ i : Fin n, IsProbabilityMeasure (swappedJointScoreLaw P S i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun j ↦ hS (Equiv.swap i.castSucc (Fin.last n) j)).aemeasurable).mpr
      inferInstance
  let wFull : Fin (n + 1) → ℝ := Fin.snoc wCalib wTest
  have hbad_int : ∑ j : Fin (n + 1), wFull j *
      P.real {ω | weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ S (Equiv.swap j (Fin.last n) i.castSucc) ω) (1 - α) < (S j ω : EReal)} ≤
      α := by
    let F : Fin (n + 1) → Set Ω := fun j ↦ {ω | weightedConformalQuantile wCalib wTest
      (fun i : Fin n ↦ S (Equiv.swap j (Fin.last n) i.castSucc) ω) (1 - α) < (S j ω : EReal)}
    have hF_meas : ∀ j, MeasurableSet (F j) := fun j ↦ by
      have hpre : F j = (fun ω l ↦ S (Equiv.swap j (Fin.last n) l) ω) ⁻¹' Ebad :=
        Set.ext fun ω ↦ by simp [F, Ebad, Function.comp_def]
      rw [hpre]
      exact hEbad.preimage (Measurable.of_eval fun l ↦ hS _)
    have hsum_eq : ∑ j : Fin (n + 1), wFull j * P.real (F j) =
        ∫ ω, ∑ j : Fin (n + 1), (F j).indicator (fun _ ↦ wFull j) ω ∂P := by
      rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hF_meas j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_indicator_const _ (hF_meas j), smul_eq_mul, mul_comm]
    rw [hsum_eq]
    calc ∫ ω, ∑ j : Fin (n + 1), (F j).indicator (fun _ ↦ wFull j) ω ∂P
        ≤ ∫ _ : Ω, α ∂P := by
          refine integral_mono
            (integrable_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hF_meas j))
            (integrable_const α) fun ω ↦ ?_
          have hfilt : ∑ j : Fin (n + 1), (F j).indicator (fun _ ↦ wFull j) ω =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ ω ∈ F j), wFull j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Set.indicator_apply]
          rw [hfilt]
          exact barberCandes_deterministic_strange_weight_le hα.1.le hw hw_le hsum (fun j ↦ S j ω)
      _ = α := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlaw_last : P.real {ω | weightedConformalQuantile wCalib wTest
      (fun i : Fin n ↦ S (Equiv.swap (Fin.last n) (Fin.last n) i.castSucc) ω) (1 - α) <
      (S (Fin.last n) ω : EReal)} = (jointScoreLaw P S).real Ebad := by
    have hpre : {ω | weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ S (Equiv.swap (Fin.last n) (Fin.last n) i.castSucc) ω) (1 - α) <
        (S (Fin.last n) ω : EReal)} = (fun ω l ↦ S l ω) ⁻¹' Ebad :=
      Set.ext fun ω ↦ by simp [Ebad, Function.comp_def]
    rw [hpre, jointScoreLaw_def, Measure.real, Measure.real, Measure.map_apply hS_pi hEbad]
  have hlaw_swap : ∀ i : Fin n, P.real {ω | weightedConformalQuantile wCalib wTest
      (fun l : Fin n ↦ S (Equiv.swap i.castSucc (Fin.last n) l.castSucc) ω) (1 - α) <
      (S i.castSucc ω : EReal)} = (swappedJointScoreLaw P S i).real Ebad := fun i ↦ by
    have hpre : {ω | weightedConformalQuantile wCalib wTest
        (fun l : Fin n ↦ S (Equiv.swap i.castSucc (Fin.last n) l.castSucc) ω) (1 - α) <
        (S i.castSucc ω : EReal)} =
        (fun ω l ↦ S (Equiv.swap i.castSucc (Fin.last n) l) ω) ⁻¹' Ebad :=
      Set.ext fun ω ↦ by simp [Ebad, Function.comp_def]
    rw [hpre, swappedJointScoreLaw_def, Measure.real, Measure.real,
      Measure.map_apply (Measurable.of_eval fun l ↦ hS _) hEbad]
  rw [Fin.sum_univ_castSucc] at hbad_int
  simp only [wFull, Fin.snoc_castSucc, Fin.snoc_last, hlaw_last, hlaw_swap] at hbad_int
  have htv_sum : ∑ i : Fin n, wCalib i * (jointScoreLaw P S).real Ebad ≤
      (∑ i : Fin n, wCalib i * (swappedJointScoreLaw P S i).real Ebad) +
        weightedConformalTVPenalty P S wCalib := by
    rw [weightedConformalTVPenalty_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff := (abs_le.mp (abs_measureReal_sub_le_half_tvDist
      (jointScoreLaw P S) (swappedJointScoreLaw P S i) hEbad)).2
    have := mul_le_mul_of_nonneg_left hdiff (hw i)
    linarith
  have hbad_le : (jointScoreLaw P S).real Ebad ≤ α + weightedConformalTVPenalty P S wCalib := by
    have hmul1 : (jointScoreLaw P S).real Ebad =
        (∑ i : Fin n, wCalib i * (jointScoreLaw P S).real Ebad) +
          wTest * (jointScoreLaw P S).real Ebad := by
      rw [← Finset.sum_mul, ← add_mul, hsum, one_mul]
    linarith
  have hcov_compl : {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} =
      ((fun ω l ↦ S l ω) ⁻¹' Ebad)ᶜ := Set.ext fun ω ↦ by simp [Ebad, Function.comp_def]
  rw [hcov_compl, probReal_compl_eq_one_sub (hEbad.preimage hS_pi)]
  have hpre_eq : P.real ((fun ω l ↦ S l ω) ⁻¹' Ebad) = (jointScoreLaw P S).real Ebad := by
    rw [jointScoreLaw_def, Measure.real, Measure.real, Measure.map_apply hS_pi hEbad]
  linarith

/-- **Barber–Candès–Ramdas–Tibshirani Non-Exchangeable Weighted Conformal Coverage Gap** (2023):
For arbitrary score observations and calibration weights `wCalib i ≤ wTest` summing with `wTest`
to `1`, both the score-level and prediction-set-level coverage probabilities are at least
`1 - α - weightedConformalTVPenalty P S wCalib`. -/
theorem barberCandes_weightedConformal_tvGap {Ω X Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (Yset : Set Y) (score : X → Y → ℝ)
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1)
    (hS : ∀ j, Measurable fun ω ↦ score (XObs j ω) (YObs j ω))
    (hYmem : ∀ ω, YObs (Fin.last n) ω ∈ Yset) :
    let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ score (XObs j ω) (YObs j ω)
    (1 - α - weightedConformalTVPenalty P S wCalib ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)}) ∧
    (1 - α - weightedConformalTVPenalty P S wCalib ≤
      P.real {ω | YObs (Fin.last n) ω ∈
        conformalPredictionSet Yset score
          (weightedConformalQuantile wCalib wTest
            (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - α))
          (XObs (Fin.last n) ω)}) := by
  intro S
  have hscore := weightedConformal_score_tvGap (P := P) hα hw hw_le hsum hS
  refine ⟨hscore, ?_⟩
  have hset : {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} =
      {ω | YObs (Fin.last n) ω ∈
        conformalPredictionSet Yset score
          (weightedConformalQuantile wCalib wTest
            (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - α))
          (XObs (Fin.last n) ω)} :=
    Set.ext fun ω ↦ by simp [S, mem_conformalPredictionSet_iff, hYmem ω]
  rwa [← hset]

/-- Under pairwise swap-exchangeability, the Barber–Candès–Ramdas–Tibshirani coverage gap
collapses to the exact `1 - α` finite-sample coverage guarantee. -/
theorem barberCandes_weightedConformal_exchangeable_collapse {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    weightedConformalTVPenalty P S wCalib = 0 ∧
    1 - α ≤ P.real {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have h0 := weightedConformalTVPenalty_eq_zero_of_exchangeable P S wCalib hexch
  have hgap := weightedConformal_score_tvGap (P := P) hα hw hw_le hsum hS
  rw [h0, sub_zero] at hgap
  exact ⟨h0, hgap⟩

private lemma tvDist_map_le {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : 𝓧 → 𝓨} (hf : Measurable f) :
    MeasureTheory.tvDist (μ.map f) (ν.map f) ≤ MeasureTheory.tvDist μ ν := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.map f) (ν.map f)
  rw [hA.tvDist_eq]
  have h1 : (ν.map f).real A - (μ.map f).real A = ν.real (f ⁻¹' A) - μ.real (f ⁻¹' A) := by
    simp [Measure.real, Measure.map_apply hf hA.measurableSet]
  have h2 : (μ.map f).real Aᶜ - (ν.map f).real Aᶜ = μ.real (f ⁻¹' A)ᶜ - ν.real (f ⁻¹' A)ᶜ := by
    simp [Measure.real, Measure.map_apply hf hA.measurableSet.compl, Set.preimage_compl]
  rw [h1, h2]
  have hle1 := abs_measureReal_sub_le_half_tvDist μ ν (hA.measurableSet.preimage hf)
  have hle2 := abs_measureReal_sub_le_half_tvDist μ ν (hA.measurableSet.preimage hf).compl
  rw [abs_le] at hle1 hle2
  linarith

private lemma tvDist_prod_right_le {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (ν₁ ν₂ : Measure 𝓨) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasureTheory.tvDist (μ.prod ν₁) (μ.prod ν₂) ≤ MeasureTheory.tvDist ν₁ ν₂ := by
  obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.prod ν₁) (μ.prod ν₂)
  rw [hA.tvDist_eq]
  have hdiff : ∀ s : Set (𝓧 × 𝓨), MeasurableSet s →
      |(μ.prod ν₁).real s - (μ.prod ν₂).real s| ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist ν₁ ν₂ := by
    intro s hs
    have hprod : ∀ ν : Measure 𝓨, [IsProbabilityMeasure ν] →
        (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := fun ν _ ↦ by
      rw [Measure.real, Measure.prod_apply hs]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
        ((measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable)]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    rw [hprod ν₁, hprod ν₂, ← integral_sub]
    · calc |∫ x, (ν₁.real (Prod.mk x ⁻¹' s) - ν₂.real (Prod.mk x ⁻¹' s)) ∂μ|
          ≤ ∫ x, |ν₁.real (Prod.mk x ⁻¹' s) - ν₂.real (Prod.mk x ⁻¹' s)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : 𝓧, (1 / 2 : ℝ) * MeasureTheory.tvDist ν₁ ν₂ ∂μ := by
            refine integral_mono ?_ (integrable_const _) fun x ↦
              abs_measureReal_sub_le_half_tvDist ν₁ ν₂ (hs.preimage measurable_prodMk_left)
            exact Integrable.of_bound
              (continuous_abs.measurable.comp
                ((measurable_measure_prodMk_left hs).ennreal_toReal.sub
                  (measurable_measure_prodMk_left hs).ennreal_toReal)).aestronglyMeasurable
              2 (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                have h1 : 0 ≤ ν₁.real (Prod.mk x ⁻¹' s) := measureReal_nonneg
                have h2 : ν₁.real (Prod.mk x ⁻¹' s) ≤ 1 := measureReal_le_one
                have h3 : 0 ≤ ν₂.real (Prod.mk x ⁻¹' s) := measureReal_nonneg
                have h4 : ν₂.real (Prod.mk x ⁻¹' s) ≤ 1 := measureReal_le_one
                rw [abs_le]; constructor <;> linarith)
        _ = (1 / 2 : ℝ) * MeasureTheory.tvDist ν₁ ν₂ := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    · exact Integrable.of_bound
        (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    · exact Integrable.of_bound
        (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h1 := (abs_le.mp (hdiff A hA.measurableSet)).1
  have h2 := (abs_le.mp (hdiff Aᶜ hA.measurableSet.compl)).2
  linarith

private lemma tvDist_prod_swap_le {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist (μ.prod ν) (ν.prod μ) ≤ 2 * MeasureTheory.tvDist μ ν := by
  have h1 : MeasureTheory.tvDist (μ.prod ν) (μ.prod μ) ≤ MeasureTheory.tvDist ν μ :=
    tvDist_prod_right_le μ ν μ
  have h2 : MeasureTheory.tvDist (μ.prod μ) (ν.prod μ) ≤ MeasureTheory.tvDist μ ν := by
    have hsw2 : MeasureTheory.tvDist (μ.prod μ) (ν.prod μ) ≤
        MeasureTheory.tvDist (μ.prod μ) (μ.prod ν) := by
      have : (μ.prod μ) = (μ.prod μ).map Prod.swap := Measure.prod_swap.symm
      have hν : (ν.prod μ) = (μ.prod ν).map Prod.swap := Measure.prod_swap.symm
      conv_lhs => rw [this, hν]
      exact tvDist_map_le (μ.prod μ) (μ.prod ν) measurable_swap
    exact hsw2.trans (tvDist_prod_right_le μ μ ν)
  have htri := tvDist_triangle (μ.prod ν) (μ.prod μ) (ν.prod μ)
  rw [tvDist_comm ν μ] at h1
  linarith

/-- Independent non-identical marginal TV coverage lower bound. -/
theorem barberCandes_weightedConformal_indep_marginal_tvGap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j))
    (hindep : iIndepFun S P) :
    1 - α - ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (P.map (S i.castSucc)) (P.map (S (Fin.last n))) ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hgap := weightedConformal_score_tvGap (P := P) hα hw hw_le hsum hS
  have hpen : weightedConformalTVPenalty P S wCalib ≤
      ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (P.map (S i.castSucc)) (P.map (S (Fin.last n))) := by
    rw [weightedConformalTVPenalty_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hPi : jointScoreLaw P S = Measure.pi fun j ↦ P.map (S j) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS j).aemeasurable).mp hindep
    have hPi_sw : swappedJointScoreLaw P S i =
        Measure.pi fun j ↦ P.map (S (Equiv.swap i.castSucc (Fin.last n) j)) := by
      have hind_sw : iIndepFun (fun j ↦ S (Equiv.swap i.castSucc (Fin.last n) j)) P :=
        hindep.precomp (Equiv.swap i.castSucc (Fin.last n)).injective
      exact (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS _).aemeasurable).mp hind_sw
    let rest := {j : Fin (n + 1) // j ≠ i.castSucc ∧ j ≠ Fin.last n}
    let μRest : Measure (rest → ℝ) := Measure.pi fun j : rest ↦ P.map (S j.1)
    let μi : Measure ℝ := P.map (S i.castSucc)
    let μl : Measure ℝ := P.map (S (Fin.last n))
    have : ∀ j : Fin (n + 1), IsProbabilityMeasure (P.map (S j)) := fun j ↦
      (Measure.isProbabilityMeasure_map_iff (hS j).aemeasurable).mpr inferInstance
    have hreasm : Measurable (fun p : (rest → ℝ) × (ℝ × ℝ) ↦ fun j : Fin (n + 1) ↦
        if h1 : j = i.castSucc then p.2.1
        else if h2 : j = Fin.last n then p.2.2
        else p.1 ⟨j, h1, h2⟩) :=
      Measurable.of_eval fun j ↦ by
        split_ifs
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd
        · exact (measurable_pi_apply _).comp measurable_fst
    let f : (rest → ℝ) × (ℝ × ℝ) → (Fin (n + 1) → ℝ) := fun p j ↦
      if h1 : j = i.castSucc then p.2.1
      else if h2 : j = Fin.last n then p.2.2
      else p.1 ⟨j, h1, h2⟩
    have hmap1 : (μRest.prod (μi.prod μl)).map f = Measure.pi fun j ↦ P.map (S j) := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hreasm (MeasurableSet.univ_pi hs)]
      have hpre : f ⁻¹' Set.univ.pi s =
          (Set.univ.pi fun j : rest ↦ s j.1) ×ˢ (s i.castSucc ×ˢ s (Fin.last n)) := by
        ext ⟨r, a, b⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, f]
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, ?_, ?_⟩
          · have hj := h j.1
            split_ifs at hj with h1 h2
            · exact absurd h1 j.2.1
            · exact absurd h2 j.2.2
            · exact hj
          · simpa using h i.castSucc
          · have hl := h (Fin.last n)
            split_ifs at hl with h1 h2
            · exact absurd h1 (Fin.castSucc_ne_last i).symm
            · exact hl
            · exact absurd rfl h2
        · rintro ⟨hr, ha, hb⟩ j
          split_ifs with h1 h2
          · subst h1; exact ha
          · subst h2; exact hb
          · exact hr ⟨j, h1, h2⟩
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
      have hprod_split : ∏ j : Fin (n + 1), P.map (S j) (s j) =
          (∏ j : rest, P.map (S j.1) (s j.1)) * (μi (s i.castSucc) * μl (s (Fin.last n))) := by
        have hpart : (Finset.univ : Finset (Fin (n + 1))) =
            (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n) ∪
              {i.castSucc, Fin.last n} := by
          ext j; simp; tauto
        rw [hpart, Finset.prod_union, Finset.prod_pair (Fin.castSucc_ne_last i)]
        · congr 1
          exact Finset.prod_subtype
            (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n)
            (fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            (fun j ↦ P.map (S j) (s j))
        · rw [Finset.disjoint_right]
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not]
          exact hj
      exact hprod_split.symm
    have hmap2 : (μRest.prod (μl.prod μi)).map f =
        Measure.pi fun j ↦ P.map (S (Equiv.swap i.castSucc (Fin.last n) j)) := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hreasm (MeasurableSet.univ_pi hs)]
      have hpre : f ⁻¹' Set.univ.pi s =
          (Set.univ.pi fun j : rest ↦ s j.1) ×ˢ (s i.castSucc ×ˢ s (Fin.last n)) := by
        ext ⟨r, a, b⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, f]
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, by simpa using h i.castSucc, ?_⟩
          · have hj := h j.1
            split_ifs at hj with h1 h2
            · exact absurd h1 j.2.1
            · exact absurd h2 j.2.2
            · exact hj
          · have hl := h (Fin.last n)
            split_ifs at hl with h1 h2
            · exact absurd h1 (Fin.castSucc_ne_last i).symm
            · exact hl
            · exact absurd rfl h2
        · rintro ⟨hr, ha, hb⟩ j
          split_ifs with h1 h2
          · subst h1; exact ha
          · subst h2; exact hb
          · exact hr ⟨j, h1, h2⟩
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
      have hpart : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n) ∪
            {i.castSucc, Fin.last n} := by ext j; simp; tauto
      rw [hpart, Finset.prod_union, Finset.prod_pair (Fin.castSucc_ne_last i)]
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hsub_eq : ∏ j ∈ Finset.univ.filter (fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n),
            P.map (S (Equiv.swap i.castSucc (Fin.last n) j)) (s j) =
            ∏ j ∈ Finset.univ.filter (fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n),
              P.map (S j) (s j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            rw [Equiv.swap_apply_of_ne_of_ne hj'.1 hj'.2]
        rw [hsub_eq]
        have hprod_rest : (∏ j : rest, P.map (S j.1) (s j.1)) =
            ∏ j ∈ Finset.univ.filter (fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n),
              P.map (S j) (s j) :=
          (Finset.prod_subtype (p := fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n)
            (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n)
            (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            (fun j ↦ P.map (S j) (s j))).symm
        rw [← hprod_rest]
      · rw [Finset.disjoint_right]
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not]
        exact hj
    have htv_le : MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) ≤
        2 * MeasureTheory.tvDist μi μl := by
      rw [hPi, hPi_sw, ← hmap1, ← hmap2]
      exact (tvDist_map_le _ _ hreasm).trans
        ((tvDist_prod_right_le μRest _ _).trans (tvDist_prod_swap_le μi μl))
    have := mul_le_mul_of_nonneg_left htv_le (hw i)
    linarith
  linarith

/-- **Likelihood-Ratio Covariate-Shift Exact Weighted Conformal Coverage**
(Tibshirani–Barber–Candès–Ramdas 2019):
If calibration points `Z_1, ..., Z_n ~ P₀` and test point `Z_{n+1} ~ w · P₀` are independent with
strictly positive measurable likelihood ratio `w : α → ℝ≥0` (`∫⁻ w ∂P₀ = 1`), then the
likelihood-ratio weighted conformal quantile achieves exact finite-sample coverage `≥ 1 - α₀`
for every `α₀ ∈ (0, 1)`. -/
theorem covariateShift_weightedConformal_exact_coverage {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {n : ℕ} {Z : Fin (n + 1) → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {w : α → ℝ≥0} (hw : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_int : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ = 1)
    (hZ_meas : ∀ j : Fin (n + 1), Measurable (Z j))
    (hindep : iIndepFun Z P)
    (hcal : ∀ i : Fin n, P.map (Z i.castSucc) = P₀)
    (htest : P.map (Z (Fin.last n)) = P₀.withDensity (fun x ↦ (w x : ℝ≥0∞)))
    {V : α → ℝ} (hV : Measurable V) {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α₀ ≤ P.real {ω | (V (Z (Fin.last n) ω) : EReal) ≤
      weightedConformalQuantile
        (fun i : Fin n ↦ (w (Z i.castSucc ω) : ℝ) / ∑ j : Fin (n + 1), (w (Z j ω) : ℝ))
        ((w (Z (Fin.last n) ω) : ℝ) / ∑ j : Fin (n + 1), (w (Z j ω) : ℝ))
        (fun i : Fin n ↦ V (Z i.castSucc ω)) (1 - α₀)} := by
  let μ₀ : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ P₀
  have hPmap : P.map (fun ω j ↦ Z j ω) =
      μ₀.withDensity (fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hZ_meas j).aemeasurable).mp hindep]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hprod_eq : (∏ j : Fin (n + 1), P.map (Z j) (s j)) =
        (∏ i : Fin n, P₀ (s i.castSucc)) * ∫⁻ x in s (Fin.last n), (w x : ℝ≥0∞) ∂P₀ := by
      rw [Fin.prod_univ_castSucc, htest, withDensity_apply _ (hs (Fin.last n))]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hcal i]
    rw [hprod_eq]
    have hlhs : ∫⁻ z in Set.univ.pi s, (w (z (Fin.last n)) : ℝ≥0∞) ∂μ₀ =
        ∫⁻ z, (∏ i : Fin n, (s i.castSucc).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i.castSucc)) *
          (s (Fin.last n)).indicator (fun x ↦ (w x : ℝ≥0∞)) (z (Fin.last n)) ∂μ₀ := by
      rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Set.univ.pi s
      · have hzi : ∀ i, z i ∈ s i := Set.mem_univ_pi.mp hz
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hzi (Fin.last n)),
          Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hzi i.castSucc) _, one_mul]
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_univ_pi, not_forall] at hz
        rcases hz with ⟨j, hj⟩
        refine Fin.lastCases ?_ (fun i hi ↦ ?_) j hj
        · intro hlast; rw [Set.indicator_of_notMem hlast, mul_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), zero_mul]
    rw [hlhs]
    have hpi_ind : ∫⁻ z, ∏ j : Fin (n + 1),
        (if j = Fin.last n then (s j).indicator (fun x ↦ (w x : ℝ≥0∞)) (z j)
         else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z j)) ∂μ₀ =
        ∏ j : Fin (n + 1), ∫⁻ x,
          (if j = Fin.last n then (s j).indicator (fun x ↦ (w x : ℝ≥0∞)) x
           else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂P₀ :=
      TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ P₀)
        (f := fun j x ↦ if j = Fin.last n then (s j).indicator (fun y ↦ (w y : ℝ≥0∞)) x
          else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
        fun j ↦ by
          by_cases hj : j = Fin.last n
          · simp only [hj, ↓reduceIte]
            exact hw.coe_nnreal_ennreal.indicator (hs (Fin.last n))
          · simp only [hj, ↓reduceIte]
            exact measurable_const.indicator (hs j)
    have hintegrand_eq : (fun z : Fin (n + 1) → α ↦
        (∏ i : Fin n, (s i.castSucc).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i.castSucc)) *
          (s (Fin.last n)).indicator (fun x ↦ (w x : ℝ≥0∞)) (z (Fin.last n))) =
        fun z ↦ ∏ j : Fin (n + 1),
          (if j = Fin.last n then (s j).indicator (fun x ↦ (w x : ℝ≥0∞)) (z j)
           else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z j)) := funext fun z ↦ by
      rw [Fin.prod_univ_castSucc]
      simp only [↓reduceIte, Fin.castSucc_ne_last]
    rw [hintegrand_eq, hpi_ind, Fin.prod_univ_castSucc]
    simp only [↓reduceIte, Fin.castSucc_ne_last, lintegral_indicator (hs (Fin.last n))]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ lintegral_indicator_one (hs i.castSucc)
  let Q : (Fin (n + 1) → α) → EReal := fun z ↦
    sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ |
      (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ V (z j) ≤ r, (w (z j) : ℝ)})
  have hQ_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → α),
      Q (z ∘ σ) = Q z := fun σ z ↦ by
    dsimp only [Q]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine exists_congr fun r ↦ and_congr_left fun _ ↦ ?_
    have hsum_w : ∑ j : Fin (n + 1), (w ((z ∘ σ) j) : ℝ) = ∑ j : Fin (n + 1), (w (z j) : ℝ) :=
      Equiv.sum_comp σ (fun j ↦ (w (z j) : ℝ))
    have hsf : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ V ((z ∘ σ) j) ≤ r),
        (w ((z ∘ σ) j) : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ V (z j) ≤ r), (w (z j) : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Equiv.sum_comp σ (fun j ↦ if V (z j) ≤ r then (w (z j) : ℝ) else 0)
    rw [hsum_w, hsf]
  have hQ_le_wQ : ∀ z : Fin (n + 1) → α,
      Q z ≤ weightedConformalQuantile
        (fun i : Fin n ↦ (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
        ((w (z (Fin.last n)) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
        (fun i : Fin n ↦ V (z i.castSucc)) (1 - α₀) := fun z ↦ by
    have hsum_pos : 0 < ∑ j : Fin (n + 1), (w (z j) : ℝ) :=
      Finset.sum_pos (fun j _ ↦ NNReal.coe_pos.mpr (hw_pos _)) Finset.univ_nonempty
    rw [weightedConformalQuantile_def]
    refine le_sInf fun t ht ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at ht
    induction t using EReal.rec with
    | bot =>
      exfalso
      have hemp : (Finset.univ.filter fun i : Fin n ↦
          (V (z i.castSucc) : EReal) ≤ ⊥) = ∅ := by
        ext i; simp [EReal.coe_ne_bot]
      rw [hemp, Finset.sum_empty,
        ite_eq_right_iff.mpr fun h ↦ absurd h bot_ne_top, add_zero] at ht
      linarith [hα₀.2]
    | coe r =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (EReal.coe_ne_top r), add_zero] at ht
      have hr : 1 - α₀ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ V (z i.castSucc) ≤ r,
          (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ) := by
        simpa [EReal.coe_le_coe_iff] using ht
      refine sInf_le ⟨r, ?_, rfl⟩
      have hmul : (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) ≤
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ V (z i.castSucc) ≤ r, (w (z i.castSucc) : ℝ) :=
        (mul_le_mul_of_nonneg_right hr hsum_pos.le).trans_eq <| by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ hsum_pos.ne'
      refine hmul.trans ?_
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      have : (0 : ℝ) ≤ if V (z (Fin.last n)) ≤ r then (w (z (Fin.last n)) : ℝ) else 0 := by
        split_ifs <;> positivity
      linarith
    | top => exact le_top
  have hpt : ∀ z : Fin (n + 1) → α,
      ENNReal.ofReal (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) ≤
        ∑ j : Fin (n + 1), if (V (z j) : EReal) ≤ Q z then (w (z j) : ℝ≥0∞) else 0 := fun z ↦ by
    have hreal : (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) ≤
        ∑ j : Fin (n + 1), if (V (z j) : EReal) ≤ Q z then (w (z j) : ℝ) else 0 := by
      set supV : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V (z j))
      set infV : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ V (z j))
      have hle_fin : Q z ≤ (supV : EReal) := by
        refine sInf_le ⟨supV, ?_, rfl⟩
        have hall : (Finset.univ.filter fun j : Fin (n + 1) ↦ V (z j) ≤ supV) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ ↦ Finset.le_sup' (fun l ↦ V (z l)) (Finset.mem_univ j)
        dsimp only [Set.mem_ofPred_eq]
        rw [hall]
        nlinarith [hα₀.1, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
          (NNReal.coe_nonneg (w (z j)))]
      have hge_fin : (infV : EReal) ≤ Q z := by
        refine le_sInf ?_
        rintro _ ⟨r, hr, rfl⟩
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        have hempty : (Finset.univ.filter fun j : Fin (n + 1) ↦ V (z j) ≤ r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          exact not_le_of_gt (lt_of_lt_of_le (lt_of_not_ge hlt)
            (Finset.inf'_le (fun l ↦ V (z l)) (Finset.mem_univ j)))
        dsimp only [Set.mem_ofPred_eq] at hr
        rw [hempty, Finset.sum_empty] at hr
        have hpos : 0 < (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) :=
          mul_pos (by linarith [hα₀.2])
            (Finset.sum_pos (fun j _ ↦ NNReal.coe_pos.mpr (hw_pos _)) Finset.univ_nonempty)
        linarith
      set qR : ℝ := (Q z).toReal
      have hqR : (qR : EReal) = Q z :=
        EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_fin)
          (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge_fin)
      have hstrict_lt : ∃ ε : ℝ, 0 < ε ∧
          ∀ j : Fin (n + 1), V (z j) ≤ qR + ε → V (z j) ≤ qR := by
        set B := Finset.univ.filter fun j : Fin (n + 1) ↦ qR < V (z j)
        by_cases hB : B.Nonempty
        · obtain ⟨j₀, hj₀, hmin⟩ := B.exists_min_image (fun j ↦ V (z j)) hB
          refine ⟨(V (z j₀) - qR) / 2, by linarith [(Finset.mem_filter.mp hj₀).2], fun j hj ↦ ?_⟩
          by_contra hgt
          have hmem : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩
          linarith [hmin j hmem, (Finset.mem_filter.mp hj₀).2]
        · refine ⟨1, zero_lt_one, fun j _ ↦ ?_⟩
          by_contra hgt
          exact hB ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩⟩
      obtain ⟨ε, hε, hstep⟩ := hstrict_lt
      have hlt : Q z < ((qR + ε : ℝ) : EReal) := by
        rw [← hqR, EReal.coe_lt_coe_iff]; linarith
      obtain ⟨_, ⟨r, hr, rfl⟩, hrr⟩ := sInf_lt_iff.mp hlt
      have hrle : r ≤ qR + ε := (EReal.coe_lt_coe_iff.mp hrr).le
      refine hr.trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; rw [← hqR, EReal.coe_le_coe_iff]; exact hstep j (h1.trans hrle)
      · exact NNReal.coe_nonneg _
      · exact le_rfl
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by linarith [hα₀.2]),
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ NNReal.coe_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by split_ifs <;> positivity)] at hof
    simp only [ENNReal.ofReal_coe_nnreal, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero] at hof
    exact hof
  let Egood : Set (Fin (n + 1) → α) := {z | (V (z (Fin.last n)) : EReal) ≤
    weightedConformalQuantile
      (fun i : Fin n ↦ (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
      ((w (z (Fin.last n)) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
      (fun i : Fin n ↦ V (z i.castSucc)) (1 - α₀)}
  have hEgood_meas : MeasurableSet Egood := by
    have hcomp : Egoodᶜ = {z | (1 - α₀) ≤
        ∑ i : Fin n, if V (z i.castSucc) < V (z (Fin.last n)) then
          (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ) else 0} := Set.ext fun z ↦ by
      simp only [Egood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [weightedConformalQuantile_lt_iff_exists_subset
        (fun i ↦ div_nonneg (NNReal.coe_nonneg _)
          (Finset.sum_nonneg fun j _ ↦ NNReal.coe_nonneg _)), Finset.sum_filter]
    rw [← compl_compl Egood, hcomp]
    refine MeasurableSet.compl (measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
        (measurableSet_lt (hV.comp (measurable_pi_apply i.castSucc))
          (hV.comp (measurable_pi_apply (Fin.last n))))
        ((hw.coe_nnreal_real.comp (measurable_pi_apply i.castSucc)).div
          (Finset.measurable_fun_sum _ fun j _ ↦ hw.coe_nnreal_real.comp (measurable_pi_apply j)))
        measurable_const))
  have hEQ_sub : ∀ z : Fin (n + 1) → α, ∀ j : Fin (n + 1),
      (V (z j) : EReal) ≤ Q z → (z ∘ Equiv.swap j (Fin.last n)) ∈ Egood := fun z j hj ↦ by
    have h1 : (V ((z ∘ Equiv.swap j (Fin.last n)) (Fin.last n)) : EReal) ≤
        Q (z ∘ Equiv.swap j (Fin.last n)) := by
      simpa [Function.comp_apply, hQ_perm] using hj
    exact h1.trans (hQ_le_wQ _)
  have hpt_good : ∀ z : Fin (n + 1) → α,
      ENNReal.ofReal (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) ≤
        ∑ j : Fin (n + 1), Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞))
          (z ∘ Equiv.swap j (Fin.last n)) := fun z ↦
    (hpt z).trans <| Finset.sum_le_sum fun j _ ↦ by
      split_ifs with hj
      · rw [Set.indicator_of_mem (hEQ_sub z j hj)]; simp [Function.comp_apply]
      · exact zero_le
  have hμ₀_perm : ∀ σ : Equiv.Perm (Fin (n + 1)),
      μ₀.map (fun z : Fin (n + 1) → α ↦ z ∘ σ) = μ₀ := fun σ ↦ by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval (f := fun z : Fin (n + 1) → α ↦ z ∘ σ)
      fun j ↦ measurable_pi_apply (σ j)) (MeasurableSet.univ_pi hs)]
    have hpre : (fun z : Fin (n + 1) → α ↦ z ∘ σ) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j ↦ s (σ.symm j) := Set.ext fun z ↦ by
      simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
      exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ by simpa using h (σ j)⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp σ.symm (fun j ↦ P₀ (s j))
  have hlint_le := lintegral_mono (μ := μ₀) hpt_good
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum (f := fun j (z : Fin (n + 1) → α) ↦ (w (z j) : ℝ≥0∞)) _
      (fun j _ ↦ hw.coe_nnreal_ennreal.comp (measurable_pi_apply j)),
    lintegral_finsetSum
      (f := fun j (z : Fin (n + 1) → α) ↦
        Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞)) (z ∘ Equiv.swap j (Fin.last n)))
      _ (fun j _ ↦
        ((hw.coe_nnreal_ennreal.comp (measurable_pi_apply (Fin.last n))).indicator
          hEgood_meas).comp
          (Measurable.of_eval (f := fun z : Fin (n + 1) → α ↦ z ∘ Equiv.swap j (Fin.last n))
            fun l ↦ measurable_pi_apply _))] at hlint_le
  have hlhs_val : ∑ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = ((n + 1 : ℕ) : ℝ≥0∞) := by
    have heach : ∀ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = 1 := fun j ↦ by
      have hmap_j : μ₀.map (fun z : Fin (n + 1) → α ↦ z j) = P₀ :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P₀) j).map_eq
      rw [← hw_int, ← hmap_j, lintegral_map hw.coe_nnreal_ennreal (measurable_pi_apply j)]
    simp [heach]
  have hrhs_val : ∑ j : Fin (n + 1),
      ∫⁻ z, Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞))
        (z ∘ Equiv.swap j (Fin.last n)) ∂μ₀ =
      ((n + 1 : ℕ) : ℝ≥0∞) * P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := by
    have heach : ∀ j : Fin (n + 1),
        ∫⁻ z, Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞))
          (z ∘ Equiv.swap j (Fin.last n)) ∂μ₀ = P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := fun j ↦ by
      rw [← lintegral_map
        (f := Egood.indicator fun y : Fin (n + 1) → α ↦ (w (y (Fin.last n)) : ℝ≥0∞))
        (g := fun z : Fin (n + 1) → α ↦ z ∘ Equiv.swap j (Fin.last n))
        ((hw.coe_nnreal_ennreal.comp (measurable_pi_apply (Fin.last n))).indicator hEgood_meas)
        (Measurable.of_eval (f := fun z : Fin (n + 1) → α ↦ z ∘ Equiv.swap j (Fin.last n))
          fun l ↦ measurable_pi_apply _),
        hμ₀_perm (Equiv.swap j (Fin.last n)), lintegral_indicator hEgood_meas,
        ← withDensity_apply _ hEgood_meas, ← hPmap,
        Measure.map_apply (Measurable.of_eval hZ_meas) hEgood_meas]
    simp [heach]
  rw [hlhs_val, hrhs_val] at hlint_le
  have hcov_enn : ENNReal.ofReal (1 - α₀) ≤ P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := by
    have hmul : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - α₀) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := by
      rwa [mul_comm] at hlint_le
    exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).mp hmul
  have htoReal := ENNReal.toReal_mono (measure_ne_top P _) hcov_enn
  rw [ENNReal.toReal_ofReal (by linarith [hα₀.2])] at htoReal
  exact htoReal

/-- Concrete non-vacuity witness on `Bool` with `n = 2`, `wCalib = ![1/3, 1/3]`, `wTest = 1/3`,
and `α = 1/2`, exhibiting strictly finite quantiles everywhere, a strictly positive TV penalty
`0 < weightedConformalTVPenalty`, and the Barber–Candès coverage gap bound. -/
private theorem exists_barberCandes_tvGap_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (S : Fin 3 → Bool → ℝ) (wCalib : Fin 2 → ℝ) (wTest α : ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i, 0 ≤ wCalib i) ∧ (∀ i, wCalib i ≤ wTest) ∧
      (∑ i, wCalib i) + wTest = 1 ∧ (∀ j, Measurable (S j)) ∧
      (∀ ω, weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α) < ⊤) ∧
      (∀ ω, weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α) ≠ ⊥) ∧
      0 < weightedConformalTVPenalty P S wCalib ∧
      1 - α - weightedConformalTVPenalty P S wCalib ≤
        P.real {ω | (S (Fin.last 2) ω : EReal) ≤
          weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, ENNReal.inv_two_add_inv_two]
  let S : Fin 3 → Bool → ℝ := fun j b ↦ if j = 0 then 0 else if b then 0 else 1
  let wCalib : Fin 2 → ℝ := ![1 / 3, 1 / 3]
  have hw : ∀ i : Fin 2, 0 ≤ wCalib i := fun i ↦ by fin_cases i <;> norm_num [wCalib]
  have hw_le : ∀ i : Fin 2, wCalib i ≤ (1 / 3 : ℝ) := fun i ↦ by fin_cases i <;> norm_num [wCalib]
  have hsum : (∑ i : Fin 2, wCalib i) + (1 / 3 : ℝ) = 1 := by simp [wCalib]; norm_num
  have hS_meas : Measurable (fun ω j ↦ S j ω) := Measurable.of_eval fun _ ↦ measurable_of_finite _
  have hS_sw_meas : Measurable (fun ω j ↦ S (Equiv.swap (0 : Fin 2).castSucc (Fin.last 2) j) ω) :=
    Measurable.of_eval fun _ ↦ measurable_of_finite _
  refine ⟨P, hP, S, wCalib, 1 / 3, 1 / 2, by norm_num, hw, hw_le, hsum,
    fun _ ↦ measurable_of_finite _, ?_, ?_, ?_, ?_⟩
  · intro ω
    rw [weightedConformalQuantile_lt_top_iff hw]
    simp [wCalib]; norm_num
  · intro ω
    exact weightedConformalQuantile_ne_bot wCalib (1 / 3) _ (by norm_num)
  · rw [weightedConformalTVPenalty_def, Fin.sum_univ_two]
    have hne : jointScoreLaw P S ≠ swappedJointScoreLaw P S 0 := by
      intro hEq
      let v : Fin 3 → ℝ := fun j ↦ if j = 0 then 0 else 1
      have h1 : jointScoreLaw P S {v} = 2⁻¹ := by
        rw [jointScoreLaw_def, Measure.map_apply hS_meas (measurableSet_singleton _)]
        have hpre : (fun ω j ↦ S j ω) ⁻¹' {v} = {false} := by
          ext b
          cases b
          · simp only [Set.mem_preimage, Set.mem_singleton_iff, iff_true]
            ext j
            by_cases hj : j = 0 <;> simp [S, v, hj]
          · simp only [Set.mem_preimage, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
            intro h
            have h1' := congrFun h 1
            simp [S, v] at h1'
        rw [hpre]
        simp [P]
      have h2 : swappedJointScoreLaw P S 0 {v} = 0 := by
        rw [swappedJointScoreLaw_def, Measure.map_apply hS_sw_meas (measurableSet_singleton _)]
        have hpre : (fun ω j ↦ S (Equiv.swap (0 : Fin 2).castSucc (Fin.last 2) j) ω) ⁻¹'
            {v} = ∅ := by
          ext b
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro h
          cases b
          · have h0 := congrFun h 0
            simp [S, v] at h0
          · have h1' := congrFun h 1
            simp [S, v] at h1'
        rw [hpre, measure_empty]
      rw [hEq, h2] at h1
      exact ENNReal.zero_ne_top (by
        have h0' : (2⁻¹ : ℝ≥0∞) = 0 := h1.symm
        simpa using (ENNReal.inv_eq_zero.mp h0'))
    have hP1 : IsProbabilityMeasure (jointScoreLaw P S) := by
      rw [jointScoreLaw_def]
      exact (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
    have hP2 : IsProbabilityMeasure (swappedJointScoreLaw P S 0) := by
      rw [swappedJointScoreLaw_def]
      exact (Measure.isProbabilityMeasure_map_iff hS_sw_meas.aemeasurable).mpr inferInstance
    have hpos : 0 < MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S 0) :=
      lt_of_le_of_ne tvDist_nonneg (Ne.symm (mt tvDist_eq_zero_iff.mp hne))
    have h0 : 0 < wCalib 0 * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S 0)
      :=
      mul_pos (by norm_num [wCalib]) hpos
    have h1 : 0 ≤ wCalib 1 * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S 1)
      :=
      mul_nonneg (hw 1) tvDist_nonneg
    linarith
  · exact weightedConformal_score_tvGap (P := P) (by norm_num) hw hw_le hsum
      fun _ ↦ measurable_of_finite _

/-- Concrete non-vacuity witness for `covariateShift_weightedConformal_exact_coverage` on `Bool`
with uniform calibration law `P₀` and likelihood ratio `w false = 1/2`, `w true = 3/2`. -/
private theorem exists_covariateShift_weightedConformal_witness :
    ∃ (P₀ : Measure Bool) (_ : IsProbabilityMeasure P₀)
      (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (w : Bool → ℝ≥0) (V : Bool → ℝ),
      Measurable w ∧ (∀ x, 0 < w x) ∧ ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ = 1 ∧
      w false ≠ w true ∧
      iIndepFun (fun j (ω : Fin 2 → Bool) ↦ ω j) P ∧
      (∀ i : Fin 1, P.map (fun ω ↦ ω i.castSucc) = P₀) ∧
      P.map (fun ω ↦ ω (Fin.last 1)) = P₀.withDensity (fun x ↦ (w x : ℝ≥0∞)) ∧
      Measurable V ∧
      1 / 2 ≤ P.real {ω | (V (ω (Fin.last 1)) : EReal) ≤
        weightedConformalQuantile
          (fun i : Fin 1 ↦ (w (ω i.castSucc) : ℝ) / ∑ j : Fin 2, (w (ω j) : ℝ))
          ((w (ω (Fin.last 1)) : ℝ) / ∑ j : Fin 2, (w (ω j) : ℝ))
          (fun i : Fin 1 ↦ V (ω i.castSucc)) (1 / 2)} := by
  let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  let w : Bool → ℝ≥0 := fun b ↦ if b then 3 / 2 else 1 / 2
  have hw : Measurable w := measurable_of_finite _
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by cases x <;> norm_num [w]
  have hw_int : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ = 1 := by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [lintegral_dirac, smul_eq_mul]
    have hc : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    rw [hc, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_one,
      ENNReal.coe_inj]
    simp [w]; norm_num
  have hw_ne : w false ≠ w true := by simp [w]; norm_num
  let P₁ : Measure Bool := P₀.withDensity fun x ↦ (w x : ℝ≥0∞)
  have hP₁ : IsProbabilityMeasure P₁ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hw_int⟩
  let μ : Fin 2 → Measure Bool := Fin.snoc (α := fun _ ↦ Measure Bool) (fun _ : Fin 1 ↦ P₀) P₁
  have hμ : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun j ↦ by
    fin_cases j
    · change IsProbabilityMeasure (μ (0 : Fin 1).castSucc)
      dsimp only [μ]; rw [Fin.snoc_castSucc]; exact hP₀
    · change IsProbabilityMeasure (μ (Fin.last 1))
      dsimp only [μ]; rw [Fin.snoc_last]; exact hP₁
  let P : Measure (Fin 2 → Bool) := Measure.pi μ
  have hP : IsProbabilityMeasure P := inferInstance
  let Z : Fin 2 → (Fin 2 → Bool) → Bool := fun j ω ↦ ω j
  have hZ_meas : ∀ j : Fin 2, Measurable (Z j) := fun j ↦ measurable_pi_apply j
  have hmap : ∀ j : Fin 2, P.map (Z j) = μ j := fun j ↦
    (MeasureTheory.measurePreserving_eval μ j).map_eq
  have hindep : iIndepFun Z P :=
    (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hZ_meas j).aemeasurable).mpr <| by
      have hid : (fun ω j ↦ Z j ω) = id := rfl
      rw [hid, Measure.map_id]
      exact congrArg Measure.pi (funext fun j ↦ (hmap j).symm)
  have hcal : ∀ i : Fin 1, P.map (Z i.castSucc) = P₀ := fun i ↦ by
    rw [hmap i.castSucc]; simp [μ]
  have htest : P.map (Z (Fin.last 1)) = P₀.withDensity fun x ↦ (w x : ℝ≥0∞) := by
    rw [hmap (Fin.last 1)]; dsimp only [μ]; rw [Fin.snoc_last]
  let V : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hV : Measurable V := measurable_of_finite _
  have hcov := covariateShift_weightedConformal_exact_coverage (n := 1) (P := P) (P₀ := P₀)
    hw hw_pos hw_int hZ_meas hindep hcal htest hV (α₀ := 1 / 2) (by norm_num)
  norm_num at hcov
  exact ⟨P₀, hP₀, P, hP, w, V, hw, hw_pos, hw_int, hw_ne, hindep, hcal, htest, hV, hcov⟩

end PaperLib.Statistics.DecisionTheory
