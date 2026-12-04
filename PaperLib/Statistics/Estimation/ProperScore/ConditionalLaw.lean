module

public import PaperLib.Statistics.Estimation.ProperScore.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# One-Hot Conditional Laws and Sub-σ-Algebra Conditional Entropy

Foundational theory of discrete conditional distributions
`PaperLib.ProbabilityTheory.condProbLaw` of a finite-valued random variable `Y : Ω → 𝒴` given a
sub-σ-algebra `m ≤ m₀` on a probability space `(Ω, m₀, P)`, together with sub-σ-algebra
conditional Shannon entropy `PaperLib.InformationTheory.subalgebraCondEntropy` and conditional
mutual information `PaperLib.InformationTheory.subalgebraCondMutualInfo`:

1. **One-hot conditional law (`PaperLib.ProbabilityTheory.condProbLaw`)**:
   - Everywhere `m`-measurable representative taking values in `{p : 𝒴 → ℝ | IsProbDist p}`
     (`PaperLib.ProbabilityTheory.measurable_condProbLaw`,
     `PaperLib.ProbabilityTheory.isProbDist_condProbLaw`,
     `PaperLib.ProbabilityTheory.condProbLawProb`).
   - Almost-sure agreement with coordinatewise conditional expectations of one-hot indicators
     (`PaperLib.ProbabilityTheory.condProbLaw_ae_eq_condExp`,
     `PaperLib.ProbabilityTheory.condProbLaw_ae_eq_condExp_indicator`).
   - Set-integral characterization and almost-sure uniqueness
     (`PaperLib.ProbabilityTheory.setIntegral_condProbLaw`,
     `PaperLib.ProbabilityTheory.condProbLaw_ae_eq_iff_setIntegral`,
     `PaperLib.ProbabilityTheory.condProbLaw_ae_eq_of_setIntegral`).
   - Tower property across nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`
     (`PaperLib.ProbabilityTheory.condProbLaw_tower`).
   - Disintegration identity
     `∫ ω, ℓ (f ω) (Y ω) ∂P = ∫ ω, expectedScore ℓ (f ω) (condProbLaw P Y m hm ω) ∂P`
     and conditional Bayes optimality for proper and strictly proper losses
     (`PaperLib.ProbabilityTheory.integral_loss_eq_integral_expectedScore`,
     `PaperLib.ProbabilityTheory.integral_expectedScore_condProbLaw_le`,
     `PaperLib.ProbabilityTheory.ae_eq_condProbLaw_of_integral_eq`).
2. **Sub-σ-algebra conditional Shannon entropy & expected KL gap**:
   - Sub-σ-algebra conditional Shannon entropy `PaperLib.InformationTheory.subalgebraCondEntropy`,
     bounds `0 ≤ subalgebraCondEntropy P Y m hm ≤ Real.log (Fintype.card 𝒴)`, and bridge to
     finite-alphabet conditional entropy when `m = m𝒱.comap V`
     (`PaperLib.InformationTheory.subalgebraCondEntropy_comap`).
   - Almost-sure support inclusion `supp(Q_ℬ(ω)) ⊆ supp(Q_𝒜(ω))` for `m₁ ≤ m₂ ≤ m₀`
     (`PaperLib.InformationTheory.ae_support_condProbLaw_subset`).
   - Exact expected Kullback–Leibler entropy-gap identity
     `∫ ω, (klDiv (Q_ℬ ω).toPMF.toMeasure (Q_𝒜 ω).toPMF.toMeasure).toReal ∂P =`
     `subalgebraCondEntropy P Y m₁ hm₁ - subalgebraCondEntropy P Y m₂ hm₂`
     (`PaperLib.InformationTheory.integral_toReal_klDiv_condProbLaw_eq_sub`,
     `PaperLib.InformationTheory.lintegral_klDiv_condProbLaw_eq_ofReal_sub`), monotonicity of
     conditional entropy, and equality characterization
     (`PaperLib.InformationTheory.subalgebraCondEntropy_eq_iff`).

## Main declarations

- `PaperLib.ProbabilityTheory.condProbLaw`, `PaperLib.ProbabilityTheory.condProbLaw_def`,
  `PaperLib.ProbabilityTheory.measurable_condProbLaw`,
  `PaperLib.ProbabilityTheory.isProbDist_condProbLaw`,
  `PaperLib.ProbabilityTheory.condProbLawProb`, `PaperLib.ProbabilityTheory.coe_condProbLawProb`,
  `PaperLib.ProbabilityTheory.measurable_condProbLawProb`,
  `PaperLib.ProbabilityTheory.condProbLaw_ae_eq_condExp`,
  `PaperLib.ProbabilityTheory.condProbLaw_ae_eq_condExp_indicator`,
  `PaperLib.ProbabilityTheory.setIntegral_condProbLaw`,
  `PaperLib.ProbabilityTheory.condProbLaw_ae_eq_iff_setIntegral`,
  `PaperLib.ProbabilityTheory.condProbLaw_ae_eq_of_setIntegral`,
  `PaperLib.ProbabilityTheory.condProbLaw_tower`,
  `PaperLib.ProbabilityTheory.integral_loss_eq_integral_expectedScore`,
  `PaperLib.ProbabilityTheory.integral_expectedScore_condProbLaw_le`,
  `PaperLib.ProbabilityTheory.ae_eq_condProbLaw_of_integral_eq`.
- `PaperLib.InformationTheory.subalgebraCondEntropy`,
  `PaperLib.InformationTheory.subalgebraCondEntropy_def`,
  `PaperLib.InformationTheory.subalgebraCondEntropy_nonneg`,
  `PaperLib.InformationTheory.subalgebraCondEntropy_le_log_card`,
  `PaperLib.InformationTheory.subalgebraCondEntropy_comap`,
  `PaperLib.InformationTheory.ae_support_condProbLaw_subset`,
  `PaperLib.InformationTheory.lintegral_klDiv_condProbLaw_eq_ofReal_sub`,
  `PaperLib.InformationTheory.integral_toReal_klDiv_condProbLaw_eq_sub`,
  `PaperLib.InformationTheory.subalgebraCondEntropy_anti`,
  `PaperLib.InformationTheory.subalgebraCondEntropy_eq_iff`,
  `PaperLib.InformationTheory.subalgebraCondMutualInfo`,
  `PaperLib.InformationTheory.subalgebraCondMutualInfo_def`,
  `PaperLib.InformationTheory.subalgebraCondMutualInfo_nonneg`,
  `PaperLib.InformationTheory.subalgebraCondMutualInfo_eq_integral_toReal_klDiv`.

## References

- T. Gneiting and A. E. Raftery, *Strictly Proper Scoring Rules, Prediction, and Estimation*,
  J. Amer. Statist. Assoc. 102 (2007), no. 477, 359–378, doi:10.1198/016214506000001437.
- L. J. Savage, *Elicitation of Personal Probabilities and Expectations*,
  J. Amer. Statist. Assoc. 66 (1971), no. 336, 783–801, doi:10.1080/01621459.1971.10482346.
- M. J. Schervish, *A General Method for Comparing Probability Assessors*,
  Ann. Statist. (1989), doi:10.1214/aos/1176347398.
- M. J. Schervish, *Theory of Statistics*, Springer, 1995, doi:10.1007/978-1-4612-4250-5.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace PaperLib.ProbabilityTheory

/-! ### One-Hot Conditional Law on a Sub-σ-Algebra -/

section CondProbLaw

variable {Ω 𝒴 : Type*} {m₀ : MeasurableSpace Ω}

private noncomputable def rawCondProbLaw (P : Measure Ω) (Y : Ω → 𝒴)
    (m : MeasurableSpace Ω) (ω : Ω) (y : 𝒴) : ℝ :=
  P[fun ω' ↦ onehot (Y ω') y | m] ω

private lemma measurable_rawCondProbLaw (P : Measure Ω) (Y : Ω → 𝒴)
    (m : MeasurableSpace Ω) :
    @Measurable Ω (𝒴 → ℝ) m _ (rawCondProbLaw P Y m) := by
  rw [measurable_pi_iff]
  intro y
  exact (stronglyMeasurable_condExp (μ := P) (m := m) (f := fun ω' ↦ onehot (Y ω') y)).measurable

private lemma integrable_onehot_coord [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y) (y : 𝒴) :
    Integrable (fun ω ↦ onehot (Y ω) y) P := by
  have hm : Measurable (fun ω ↦ onehot (Y ω) y) :=
    ((measurable_pi_iff.mp measurable_onehot) y).comp hY
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · classical
    rw [onehot_apply]
    split_ifs <;> norm_num
  · classical
    rw [onehot_apply]
    split_ifs <;> norm_num

private lemma condExp_finset_sum_ae {ι : Type*} (s : Finset ι) (P : Measure Ω)
    (m : MeasurableSpace Ω) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[∑ i ∈ s, f i | m] =ᵐ[P] ∑ i ∈ s, P[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [condExp_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (∑ i ∈ s, f i) P :=
      integrable_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    filter_upwards [condExp_add ha_int hs_int m,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]

private lemma ae_isProbDist_rawCondProbLaw [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    ∀ᵐ ω ∂P, IsProbDist (rawCondProbLaw P Y m ω) := by
  have hnonneg : ∀ y : 𝒴, ∀ᵐ ω ∂P, 0 ≤ rawCondProbLaw P Y m ω y := by
    intro y
    refine condExp_nonneg (ae_of_all _ fun ω ↦ ?_)
    classical
    change (0 : ℝ) ≤ onehot (Y ω) y
    rw [onehot_apply]
    split_ifs <;> norm_num
  have hsum_ce :
      P[∑ y : 𝒴, fun ω ↦ onehot (Y ω) y | m] =ᵐ[P]
        ∑ y : 𝒴, P[fun ω ↦ onehot (Y ω) y | m] :=
    condExp_finset_sum_ae Finset.univ P m fun y _ ↦ integrable_onehot_coord P hY y
  have hsum_one_fn : (∑ y : 𝒴, fun ω ↦ onehot (Y ω) y) = fun _ : Ω ↦ (1 : ℝ) := by
    ext ω
    rw [Finset.sum_apply]
    exact (isProbDist_onehot (Y ω)).sum_eq_one
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | m] = fun _ : Ω ↦ (1 : ℝ) :=
    condExp_const hm (1 : ℝ)
  have hsum : ∀ᵐ ω ∂P, ∑ y : 𝒴, rawCondProbLaw P Y m ω y = 1 := by
    filter_upwards [hsum_ce] with ω hω
    have hω' : (∑ y : 𝒴, P[fun ω' ↦ onehot (Y ω') y | m]) ω =
        P[∑ y : 𝒴, fun ω' ↦ onehot (Y ω') y | m] ω := hω.symm
    rw [Finset.sum_apply] at hω'
    rw [hsum_one_fn, hconst] at hω'
    exact hω'
  filter_upwards [ae_all_iff.mpr hnonneg, hsum] with ω h1 h2
  exact ⟨h1, h2⟩

private noncomputable def fallbackProbDist (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) : 𝒴 → ℝ :=
  onehot (Y (MeasureTheory.nonempty_of_isProbabilityMeasure P).some)

private lemma isProbDist_fallbackProbDist [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) : IsProbDist (fallbackProbDist P Y) := by
  dsimp only [fallbackProbDist]
  exact isProbDist_onehot _

/-- Canonical `m`-measurable conditional distribution $Q_m(\omega)(y) = P(Y = y \mid m)(\omega)$
of a discrete random variable `Y : Ω → 𝒴` given a sub-σ-algebra `m ≤ m₀`, modified on the
`m`-measurable `P`-null set where `rawCondProbLaw` leaves the probability simplex so that
`condProbLaw P Y m hm ω` belongs to `{p : 𝒴 → ℝ | IsProbDist p}` for **every** `ω : Ω`. -/
noncomputable def condProbLaw [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (_hm : m ≤ m₀) (ω : Ω) : 𝒴 → ℝ := by
  classical
  exact if IsProbDist (fun y ↦ P[fun ω' ↦ onehot (Y ω') y | m] ω) then
    fun y ↦ P[fun ω' ↦ onehot (Y ω') y | m] ω
  else
    onehot (Y (MeasureTheory.nonempty_of_isProbabilityMeasure P).some)

private lemma condProbLaw_eq_ite_raw [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) (ω : Ω) :
    condProbLaw P Y m hm ω = by
      classical
      exact if IsProbDist (rawCondProbLaw P Y m ω) then rawCondProbLaw P Y m ω
        else fallbackProbDist P Y := by
  rfl

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.condProbLaw`. -/
lemma condProbLaw_def [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) (ω : Ω) :
    condProbLaw P Y m hm ω = by
      classical
      exact if IsProbDist (fun y ↦ P[fun ω' ↦ onehot (Y ω') y | m] ω) then
        fun y ↦ P[fun ω' ↦ onehot (Y ω') y | m] ω
      else
        onehot (Y (MeasureTheory.nonempty_of_isProbabilityMeasure P).some) := by
  rfl

/-- Every value `condProbLaw P Y m hm ω` is a probability distribution on `𝒴`. -/
lemma isProbDist_condProbLaw [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) (ω : Ω) :
    IsProbDist (condProbLaw P Y m hm ω) := by
  classical
  rw [condProbLaw_eq_ite_raw]
  split_ifs with hp
  · exact hp
  · exact isProbDist_fallbackProbDist P Y

/-- `condProbLaw P Y m hm` is `m`-measurable into the product space `𝒴 → ℝ`. -/
lemma measurable_condProbLaw [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) :
    @Measurable Ω (𝒴 → ℝ) m _ (condProbLaw P Y m hm) := by
  classical
  have hraw := measurable_rawCondProbLaw P Y m
  let S : Set Ω := {ω | IsProbDist (rawCondProbLaw P Y m ω)}
  have hs : MeasurableSet[m] S := hraw isClosed_setOf_isProbDist.measurableSet
  have heq : condProbLaw P Y m hm =
      S.piecewise (rawCondProbLaw P Y m) (fun _ ↦ fallbackProbDist P Y) := by
    ext ω y
    by_cases hω : ω ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hω, condProbLaw_eq_ite_raw]
      exact congrFun (ite_eq_left hω) y
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω, condProbLaw_eq_ite_raw]
      exact congrFun (ite_eq_right hω) y
  rw [heq]
  exact Measurable.piecewise hs hraw measurable_const

/-- Simplex-valued version of `PaperLib.ProbabilityTheory.condProbLaw`. -/
noncomputable def condProbLawProb [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) (ω : Ω) :
    {p : 𝒴 → ℝ // IsProbDist p} :=
  ⟨condProbLaw P Y m hm ω, isProbDist_condProbLaw P Y m hm ω⟩

/-- Coercion of `PaperLib.ProbabilityTheory.condProbLawProb` to `𝒴 → ℝ` equals `condProbLaw`. -/
@[simp, grind =]
lemma coe_condProbLawProb [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) (ω : Ω) :
    (condProbLawProb P Y m hm ω : 𝒴 → ℝ) = condProbLaw P Y m hm ω := by
  rfl

/-- `condProbLawProb P Y m hm` is `m`-measurable into the subtype `{p : 𝒴 → ℝ // IsProbDist p}`. -/
lemma measurable_condProbLawProb [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) :
    @Measurable Ω {p : 𝒴 → ℝ // IsProbDist p} m _ (condProbLawProb P Y m hm) :=
  (measurable_condProbLaw P Y m hm).subtype_mk

private lemma condProbLaw_ae_eq_raw [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    condProbLaw P Y m hm =ᵐ[P] rawCondProbLaw P Y m := by
  filter_upwards [ae_isProbDist_rawCondProbLaw P hY hm] with ω hω
  classical
  rw [condProbLaw_eq_ite_raw]
  exact ite_eq_left hω

/-- Coordinatewise, `condProbLaw P Y m hm · y` agrees `P`-almost surely with the conditional
expectation `P[fun ω ↦ onehot (Y ω) y | m]`. -/
theorem condProbLaw_ae_eq_condExp [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (y : 𝒴) :
    (fun ω ↦ condProbLaw P Y m hm ω y) =ᵐ[P] P[fun ω ↦ onehot (Y ω) y | m] := by
  filter_upwards [condProbLaw_ae_eq_raw P hY hm] with ω hω
  exact congrFun hω y

/-- Coordinatewise, `condProbLaw P Y m hm · y` agrees `P`-almost surely with the conditional
expectation of the event indicator `(Y ⁻¹' {y}).indicator 1`. -/
theorem condProbLaw_ae_eq_condExp_indicator [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ m₀) (y : 𝒴) :
    (fun ω ↦ condProbLaw P Y m hm ω y) =ᵐ[P]
      P[(Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) | m] := by
  have hind : (fun ω ↦ onehot (Y ω) y) = (Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hy : Y ω = y
    · simp [hy]
    · simp [onehot_apply_ne (Ne.symm hy), hy]
  rw [← hind]
  exact condProbLaw_ae_eq_condExp P hY hm y

/-- Set-integral identity for each coordinate of `condProbLaw`: for every `A ∈ m` and `y ∈ 𝒴`,
`∫ ω in A, condProbLaw P Y m hm ω y ∂P = P.real (A ∩ Y ⁻¹' {y})`. -/
theorem setIntegral_condProbLaw [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {A : Set Ω} (hA : MeasurableSet[m] A) (y : 𝒴) :
    ∫ ω in A, condProbLaw P Y m hm ω y ∂P = P.real (A ∩ Y ⁻¹' {y}) := by
  have hae := condProbLaw_ae_eq_condExp_indicator P hY hm y
  rw [setIntegral_congr_ae (hm A hA) (hae.mono fun ω hω _ ↦ hω)]
  have hint_ind : Integrable ((Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hY (measurableSet_singleton y))
  rw [setIntegral_condExp hm hint_ind hA, integral_indicator (hY (measurableSet_singleton y)),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.real,
    Measure.restrict_apply (hY (measurableSet_singleton y)), Set.inter_comm]

/-- Set-integral characterization of `condProbLaw`: an `m`-measurable function `Q : Ω → 𝒴 → ℝ`
agrees `P`-almost surely with `condProbLaw P Y m hm` if and only if
`∫ ω in A, Q ω y ∂P = P.real (A ∩ Y ⁻¹' {y})` for every `A ∈ m` and `y ∈ 𝒴`. -/
theorem condProbLaw_ae_eq_iff_setIntegral [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Q : Ω → 𝒴 → ℝ} (hQm : @Measurable Ω (𝒴 → ℝ) m _ Q)
    (hQint : ∀ y : 𝒴, Integrable (fun ω ↦ Q ω y) P) :
    Q =ᵐ[P] condProbLaw P Y m hm ↔
      ∀ (A : Set Ω), MeasurableSet[m] A → ∀ y : 𝒴,
        ∫ ω in A, Q ω y ∂P = P.real (A ∩ Y ⁻¹' {y}) := by
  constructor
  · intro hae A hA y
    rw [setIntegral_congr_ae (hm A hA) (hae.mono fun ω hω _ ↦ congrFun hω y)]
    exact setIntegral_condProbLaw P hY hm hA y
  · intro hset
    have hcoord : ∀ y : 𝒴, (fun ω ↦ Q ω y) =ᵐ[P] fun ω ↦ condProbLaw P Y m hm ω y := by
      intro y
      have hce : (fun ω ↦ Q ω y) =ᵐ[P] P[(Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) | m] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq hm
          ((integrable_const (1 : ℝ)).indicator (hY (measurableSet_singleton y)))
          (fun A _ _ ↦ (hQint y).integrableOn)
          (fun A hA _ ↦ ?_)
          ((measurable_pi_iff.mp hQm y).stronglyMeasurable.aestronglyMeasurable)
        rw [hset A hA y, integral_indicator (hY (measurableSet_singleton y)),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.real,
          Measure.restrict_apply (hY (measurableSet_singleton y)), Set.inter_comm]
      exact hce.trans (condProbLaw_ae_eq_condExp_indicator P hY hm y).symm
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    ext y
    exact hω y

/-- Uniqueness up to `P`-almost sure equality: if `U, V : Ω → 𝒴 → ℝ` are `m`-measurable,
coordinatewise `P`-integrable, and satisfy `∫ ω in A, U ω y ∂P = P.real (A ∩ Y ⁻¹' {y})` and
`∫ ω in A, V ω y ∂P = P.real (A ∩ Y ⁻¹' {y})` for all `A ∈ m` and `y ∈ 𝒴`, then `U =ᵐ[P] V`. -/
theorem condProbLaw_ae_eq_of_setIntegral [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {U V : Ω → 𝒴 → ℝ} (hUm : @Measurable Ω (𝒴 → ℝ) m _ U)
    (hUint : ∀ y : 𝒴, Integrable (fun ω ↦ U ω y) P)
    (hVm : @Measurable Ω (𝒴 → ℝ) m _ V)
    (hVint : ∀ y : 𝒴, Integrable (fun ω ↦ V ω y) P)
    (hU : ∀ A, MeasurableSet[m] A → ∀ y, ∫ ω in A, U ω y ∂P = P.real (A ∩ Y ⁻¹' {y}))
    (hV : ∀ A, MeasurableSet[m] A → ∀ y, ∫ ω in A, V ω y ∂P = P.real (A ∩ Y ⁻¹' {y})) :
    U =ᵐ[P] V := by
  cases nonempty_fintype 𝒴
  exact ((condProbLaw_ae_eq_iff_setIntegral P hY hm hUm hUint).mpr hU).trans
    ((condProbLaw_ae_eq_iff_setIntegral P hY hm hVm hVint).mpr hV).symm

/-- **Tower property** of one-hot conditional laws: for nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`,
conditioning `condProbLaw P Y m₂ hm₂ · y` on `m₁` recovers `condProbLaw P Y m₁ hm₁ · y`
`P`-almost surely. -/
theorem condProbLaw_tower [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (y : 𝒴) :
    P[fun ω ↦ condProbLaw P Y m₂ hm₂ ω y | m₁] =ᵐ[P]
      fun ω ↦ condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω y := by
  have hcongr :
      P[fun ω ↦ condProbLaw P Y m₂ hm₂ ω y | m₁] =ᵐ[P]
        P[P[fun ω ↦ onehot (Y ω) y | m₂] | m₁] :=
    condExp_congr_ae (condProbLaw_ae_eq_condExp P hY hm₂ y)
  exact hcongr.trans ((condExp_condExp_of_le hm₁₂ hm₂).trans
    (condProbLaw_ae_eq_condExp P hY (hm₁₂.trans hm₂) y).symm)

/-- **Disintegration identity for expected losses**: for any `m`-measurable predictor
`f : Ω → 𝒴 → ℝ` and loss `ℓ : (𝒴 → ℝ) → 𝒴 → ℝ` such that `ω ↦ ℓ (f ω) y` is `m`-measurable and
`P`-integrable for every `y ∈ 𝒴`, `ω ↦ ℓ (f ω) (Y ω)` is `P`-integrable and
`∫ ω, ℓ (f ω) (Y ω) ∂P =`
`∫ ω, PaperLib.Statistics.expectedScore ℓ (f ω) (condProbLaw P Y m hm ω) ∂P`. -/
theorem integral_loss_eq_integral_expectedScore [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ} {f : Ω → 𝒴 → ℝ}
    (hfm : ∀ y : 𝒴, @Measurable Ω ℝ m _ (fun ω ↦ ℓ (f ω) y))
    (hfint : ∀ y : 𝒴, Integrable (fun ω ↦ ℓ (f ω) y) P) :
    Integrable (fun ω ↦ ℓ (f ω) (Y ω)) P ∧
      ∫ ω, ℓ (f ω) (Y ω) ∂P =
        ∫ ω, Statistics.expectedScore ℓ (f ω) (condProbLaw P Y m hm ω) ∂P := by
  have hdecomp :
      (fun ω ↦ ℓ (f ω) (Y ω)) = ∑ y : 𝒴, fun ω ↦ ℓ (f ω) y * onehot (Y ω) y := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (Y ω)]
    · simp
    · intro y _ hy
      rw [onehot_apply_ne hy, mul_zero]
    · intro hy
      exact absurd (Finset.mem_univ (Y ω)) hy
  have hterm_int : ∀ y : 𝒴, Integrable (fun ω ↦ ℓ (f ω) y * onehot (Y ω) y) P := by
    intro y
    have hmul : Integrable (fun ω ↦ onehot (Y ω) y * ℓ (f ω) y) P := by
      refine (hfint y).bdd_mul (c := 1) ?_ ?_
      · exact (((measurable_pi_iff.mp measurable_onehot) y).comp hY).aestronglyMeasurable
      · refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · classical
          rw [onehot_apply]
          split_ifs <;> norm_num
        · classical
          rw [onehot_apply]
          split_ifs <;> norm_num
    simpa only [mul_comm] using hmul
  have hterm_q_int :
      ∀ y : 𝒴, Integrable (fun ω ↦ condProbLaw P Y m hm ω y * ℓ (f ω) y) P := by
    intro y
    refine (hfint y).bdd_mul (c := 1) ?_ ?_
    · exact (((measurable_pi_iff.mp (measurable_condProbLaw P Y m hm)) y).mono hm
        le_rfl).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      have hp := isProbDist_condProbLaw P Y m hm ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
      exact hp.le_one y
  have hterm_eq :
      ∀ y : 𝒴,
        ∫ ω, ℓ (f ω) y * onehot (Y ω) y ∂P =
          ∫ ω, condProbLaw P Y m hm ω y * ℓ (f ω) y ∂P := by
    intro y
    have hsm : StronglyMeasurable[m] (fun ω ↦ ℓ (f ω) y) := (hfm y).stronglyMeasurable
    have hpull :
        P[fun ω ↦ ℓ (f ω) y * onehot (Y ω) y | m] =ᵐ[P]
          fun ω ↦ ℓ (f ω) y * P[fun ω' ↦ onehot (Y ω') y | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hsm (hterm_int y) (integrable_onehot_coord P hY y)
    calc
      ∫ ω, ℓ (f ω) y * onehot (Y ω) y ∂P
          = ∫ ω, P[fun ω' ↦ ℓ (f ω') y * onehot (Y ω') y | m] ω ∂P :=
            (integral_condExp hm).symm
      _ = ∫ ω, ℓ (f ω) y * P[fun ω' ↦ onehot (Y ω') y | m] ω ∂P :=
            integral_congr_ae hpull
      _ = ∫ ω, condProbLaw P Y m hm ω y * ℓ (f ω) y ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [condProbLaw_ae_eq_condExp P hY hm y] with ω hω
            rw [hω, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hdecomp]
    exact integrable_finsetSum' _ fun y _ ↦ hterm_int y
  · have hdecomp_pt :
        (fun ω ↦ ℓ (f ω) (Y ω)) = fun ω ↦ ∑ y : 𝒴, ℓ (f ω) y * onehot (Y ω) y :=
      funext fun ω ↦ by simpa only [Finset.sum_apply] using congrFun hdecomp ω
    rw [hdecomp_pt, integral_finsetSum _ fun y _ ↦ hterm_int y]
    simp_rw [hterm_eq, ← integral_finsetSum _ fun y _ ↦ hterm_q_int y,
      Statistics.expectedScore_def]

/-- **Conditional Bayes optimality of `condProbLaw`** for any proper loss `ℓ`: among all
`m`-measurable simplex-valued predictors `f`, `condProbLaw P Y m hm` minimizes expected loss. -/
theorem integral_expectedScore_condProbLaw_le [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ} (hℓ : Statistics.IsProperLoss ℓ)
    {f : Ω → 𝒴 → ℝ} (hf_prob : ∀ ω, IsProbDist (f ω))
    (hfm : ∀ y : 𝒴, @Measurable Ω ℝ m _ (fun ω ↦ ℓ (f ω) y))
    (hfint : ∀ y : 𝒴, Integrable (fun ω ↦ ℓ (f ω) y) P)
    (hQm : ∀ y : 𝒴, @Measurable Ω ℝ m _ (fun ω ↦ ℓ (condProbLaw P Y m hm ω) y))
    (hQint : ∀ y : 𝒴, Integrable (fun ω ↦ ℓ (condProbLaw P Y m hm ω) y) P) :
    ∫ ω, ℓ (condProbLaw P Y m hm ω) (Y ω) ∂P ≤ ∫ ω, ℓ (f ω) (Y ω) ∂P := by
  rw [(integral_loss_eq_integral_expectedScore P hY hm hQm hQint).2,
    (integral_loss_eq_integral_expectedScore P hY hm hfm hfint).2]
  have hint_q :
      Integrable (fun ω ↦ Statistics.expectedScore ℓ (condProbLaw P Y m hm ω)
        (condProbLaw P Y m hm ω)) P := by
    simp_rw [Statistics.expectedScore_def]
    refine integrable_finsetSum _ fun y _ ↦ (hQint y).bdd_mul (c := 1) ?_ ?_
    · exact (((measurable_pi_iff.mp (measurable_condProbLaw P Y m hm)) y).mono hm
        le_rfl).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      have hp := isProbDist_condProbLaw P Y m hm ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
      exact hp.le_one y
  have hint_p :
      Integrable (fun ω ↦ Statistics.expectedScore ℓ (f ω) (condProbLaw P Y m hm ω)) P := by
    simp_rw [Statistics.expectedScore_def]
    refine integrable_finsetSum _ fun y _ ↦ (hfint y).bdd_mul (c := 1) ?_ ?_
    · exact (((measurable_pi_iff.mp (measurable_condProbLaw P Y m hm)) y).mono hm
        le_rfl).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      have hp := isProbDist_condProbLaw P Y m hm ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
      exact hp.le_one y
  refine integral_mono hint_q hint_p fun ω ↦ ?_
  rw [← Statistics.generalizedEntropy_def]
  exact hℓ.le_expectedScore (hf_prob ω) (isProbDist_condProbLaw P Y m hm ω)

/-- Under a **strictly proper** loss `ℓ`, any `m`-measurable simplex-valued predictor `f` achieving
the same expected loss as `condProbLaw P Y m hm` agrees with `condProbLaw P Y m hm` `P`-almost
surely. -/
theorem ae_eq_condProbLaw_of_integral_eq [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ} (hℓ : Statistics.IsStrictlyProperLoss ℓ)
    {f : Ω → 𝒴 → ℝ} (hf_prob : ∀ ω, IsProbDist (f ω))
    (hfm : ∀ y : 𝒴, @Measurable Ω ℝ m _ (fun ω ↦ ℓ (f ω) y))
    (hfint : ∀ y : 𝒴, Integrable (fun ω ↦ ℓ (f ω) y) P)
    (hQm : ∀ y : 𝒴, @Measurable Ω ℝ m _ (fun ω ↦ ℓ (condProbLaw P Y m hm ω) y))
    (hQint : ∀ y : 𝒴, Integrable (fun ω ↦ ℓ (condProbLaw P Y m hm ω) y) P)
    (heq : ∫ ω, ℓ (f ω) (Y ω) ∂P = ∫ ω, ℓ (condProbLaw P Y m hm ω) (Y ω) ∂P) :
    f =ᵐ[P] condProbLaw P Y m hm := by
  rw [(integral_loss_eq_integral_expectedScore P hY hm hfm hfint).2,
    (integral_loss_eq_integral_expectedScore P hY hm hQm hQint).2] at heq
  have hint_q :
      Integrable (fun ω ↦ Statistics.expectedScore ℓ (condProbLaw P Y m hm ω)
        (condProbLaw P Y m hm ω)) P := by
    simp_rw [Statistics.expectedScore_def]
    refine integrable_finsetSum _ fun y _ ↦ (hQint y).bdd_mul (c := 1) ?_ ?_
    · exact (((measurable_pi_iff.mp (measurable_condProbLaw P Y m hm)) y).mono hm
        le_rfl).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      have hp := isProbDist_condProbLaw P Y m hm ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
      exact hp.le_one y
  have hint_p :
      Integrable (fun ω ↦ Statistics.expectedScore ℓ (f ω) (condProbLaw P Y m hm ω)) P := by
    simp_rw [Statistics.expectedScore_def]
    refine integrable_finsetSum _ fun y _ ↦ (hfint y).bdd_mul (c := 1) ?_ ?_
    · exact (((measurable_pi_iff.mp (measurable_condProbLaw P Y m hm)) y).mono hm
        le_rfl).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      have hp := isProbDist_condProbLaw P Y m hm ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
      exact hp.le_one y
  have hdiff_int :
      Integrable (fun ω ↦ Statistics.scoreDivergence ℓ (f ω) (condProbLaw P Y m hm ω)) P := by
    simp_rw [Statistics.scoreDivergence_def, Statistics.generalizedEntropy_def]
    exact hint_p.sub hint_q
  have hdiff_zero :
      ∫ ω, Statistics.scoreDivergence ℓ (f ω) (condProbLaw P Y m hm ω) ∂P = 0 := by
    simp only [Statistics.scoreDivergence_def, Statistics.generalizedEntropy_def]
    rw [integral_sub hint_p hint_q, heq, sub_self]
  have hae_div :
      (fun ω ↦ Statistics.scoreDivergence ℓ (f ω) (condProbLaw P Y m hm ω)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ hℓ.isProperLoss.scoreDivergence_nonneg (hf_prob ω)
        (isProbDist_condProbLaw P Y m hm ω)) hdiff_int).mp hdiff_zero
  filter_upwards [hae_div] with ω hω
  exact (hℓ.scoreDivergence_eq_zero_iff (hf_prob ω) (isProbDist_condProbLaw P Y m hm ω)).mp hω

end CondProbLaw

end PaperLib.ProbabilityTheory

namespace PaperLib.InformationTheory

open PaperLib.ProbabilityTheory

/-! ### Sub-σ-Algebra Conditional Shannon Entropy and Expected KL Gap -/

section SubalgebraCondEntropy

variable {Ω 𝒴 : Type*} {m₀ : MeasurableSpace Ω}

private noncomputable def simplexShannonEntropy [Fintype 𝒴] (p : 𝒴 → ℝ) : ℝ :=
  ∑ y : 𝒴, Real.negMulLog (p y)

private lemma continuous_simplexShannonEntropy [Fintype 𝒴] :
    Continuous (simplexShannonEntropy (𝒴 := 𝒴)) :=
  continuous_finsetSum _ fun y _ ↦ Real.continuous_negMulLog.comp (continuous_apply y)

private lemma simplexShannonEntropy_eq_pmfShannonEntropyReal [Fintype 𝒴] {p : 𝒴 → ℝ}
    (hp : IsProbDist p) :
    simplexShannonEntropy p = pmfShannonEntropyReal hp.toPMF := by
  rw [simplexShannonEntropy, pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hp.toReal_toPMF_apply y]

private lemma integrable_simplexShannonEntropy_condProbLaw [Fintype 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) :
    Integrable (fun ω ↦ simplexShannonEntropy (condProbLaw P Y m hm ω)) P := by
  have hm_meas : @Measurable Ω ℝ m₀ _ (fun ω ↦ simplexShannonEntropy (condProbLaw P Y m hm ω)) :=
    continuous_simplexShannonEntropy.measurable.comp
      ((measurable_condProbLaw P Y m hm).mono (ma := m) (ma' := m₀) hm le_rfl)
  refine Integrable.of_bound hm_meas.aestronglyMeasurable (Real.log (Fintype.card 𝒴))
    (ae_of_all _ fun ω ↦ ?_)
  have hp := isProbDist_condProbLaw P Y m hm ω
  rw [simplexShannonEntropy_eq_pmfShannonEntropyReal hp, Real.norm_eq_abs,
    abs_of_nonneg (pmfShannonEntropyReal_nonneg hp.toPMF)]
  exact pmfShannonEntropyReal_le_log_card hp.toPMF

/-- **Sub-σ-algebra conditional Shannon entropy** $H(Y \mid m) = \mathbb{E}[H(Q_m)]$ of a
finite-valued random variable `Y : Ω → 𝒴` given a sub-σ-algebra `m ≤ m₀`. -/
noncomputable def subalgebraCondEntropy [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) : ℝ :=
  ∫ ω, pmfShannonEntropyReal (isProbDist_condProbLaw P Y m hm ω).toPMF ∂P

/-- Definitional unfolding of `PaperLib.InformationTheory.subalgebraCondEntropy`. -/
lemma subalgebraCondEntropy_def [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) :
    subalgebraCondEntropy P Y m hm =
      ∫ ω, pmfShannonEntropyReal (isProbDist_condProbLaw P Y m hm ω).toPMF ∂P := by
  rfl

/-- `subalgebraCondEntropy P Y m hm` is nonnegative. -/
theorem subalgebraCondEntropy_nonneg [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) :
    0 ≤ subalgebraCondEntropy P Y m hm :=
  integral_nonneg fun _ ↦ pmfShannonEntropyReal_nonneg _

/-- `subalgebraCondEntropy P Y m hm` is bounded above by `Real.log (Fintype.card 𝒴)`. -/
theorem subalgebraCondEntropy_le_log_card [Fintype 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → 𝒴) (m : MeasurableSpace Ω) (hm : m ≤ m₀) :
    subalgebraCondEntropy P Y m hm ≤ Real.log (Fintype.card 𝒴) := by
  have hint :
      Integrable (fun ω ↦ pmfShannonEntropyReal (isProbDist_condProbLaw P Y m hm ω).toPMF) P := by
    convert integrable_simplexShannonEntropy_condProbLaw P Y m hm using 1
    ext ω
    exact (simplexShannonEntropy_eq_pmfShannonEntropyReal _).symm
  calc
    subalgebraCondEntropy P Y m hm
        ≤ ∫ _ : Ω, Real.log (Fintype.card 𝒴) ∂P :=
          integral_mono hint (integrable_const _) fun ω ↦ pmfShannonEntropyReal_le_log_card _
    _ = Real.log (Fintype.card 𝒴) := by simp

private lemma const_on_preimage_of_measurable_comap {𝒱 : Type*} [m𝒱 : MeasurableSpace 𝒱]
    {V : Ω → 𝒱} {f : Ω → ℝ}
    (hf : @Measurable Ω ℝ (m𝒱.comap V) _ f) {v : 𝒱} {ω₁ ω₂ : Ω}
    (h1 : V ω₁ = v) (h2 : V ω₂ = v) : f ω₁ = f ω₂ := by
  have hpre : MeasurableSet[m𝒱.comap V] (f ⁻¹' {f ω₁}) := hf (measurableSet_singleton (f ω₁))
  rcases hpre with ⟨s, _, hs⟩
  have hmem1 : V ω₁ ∈ s := by
    change ω₁ ∈ V ⁻¹' s
    rw [hs]
    exact Set.mem_singleton (f ω₁)
  rw [h1] at hmem1
  have hmem2 : ω₂ ∈ V ⁻¹' s := by
    change V ω₂ ∈ s
    rwa [h2]
  rw [hs] at hmem2
  exact hmem2.symm

/-- **Bridge to finite-alphabet conditional Shannon entropy**: when `m = m𝒱.comap V` for a
measurable random variable `V : Ω → 𝒱` into a finite measurable singleton space `𝒱`,
`subalgebraCondEntropy P Y (m𝒱.comap V) hV.comap_le` equals the fiber-averaged entropy
`∑ v : 𝒱, P.real (V ⁻¹' {v}) * pmfShannonEntropyReal ...`. -/
theorem subalgebraCondEntropy_comap [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {𝒱 : Type*} [Fintype 𝒱] [m𝒱 : MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {V : Ω → 𝒱} (hV : Measurable V) :
    ∃ condPMF : ∀ v : 𝒱, P.real (V ⁻¹' {v}) ≠ 0 → PMF 𝒴,
      (∀ (v : 𝒱) (hv : P.real (V ⁻¹' {v}) ≠ 0) (y : 𝒴),
        (condPMF v hv y).toReal = P.real (V ⁻¹' {v} ∩ Y ⁻¹' {y}) / P.real (V ⁻¹' {v})) ∧
      subalgebraCondEntropy P Y (m𝒱.comap V) hV.comap_le =
        ∑ v : 𝒱, if hv : P.real (V ⁻¹' {v}) = 0 then 0
          else P.real (V ⁻¹' {v}) * pmfShannonEntropyReal (condPMF v hv) := by
  classical
  have hfib_prob : ∀ (v : 𝒱), P.real (V ⁻¹' {v}) ≠ 0 →
      IsProbDist (fun y : 𝒴 ↦ P.real (V ⁻¹' {v} ∩ Y ⁻¹' {y}) / P.real (V ⁻¹' {v})) := by
    intro v hv
    have hv_pos : 0 < P.real (V ⁻¹' {v}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hv)
    refine ⟨fun y ↦ div_nonneg measureReal_nonneg hv_pos.le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq hv]
    have hdisj : Pairwise (Function.onFun Disjoint fun y : 𝒴 ↦ V ⁻¹' {v} ∩ Y ⁻¹' {y}) := by
      intro y₁ y₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hunion : (⋃ y : 𝒴, V ⁻¹' {v} ∩ Y ⁻¹' {y}) = V ⁻¹' {v} := by
      ext ω
      simp
    rw [← measureReal_biUnion_finset (s := Finset.univ)
      (fun y₁ _ y₂ _ hne ↦ hdisj hne)
      (fun y _ ↦ (hV (measurableSet_singleton v)).inter (hY (measurableSet_singleton y)))]
    simp [hunion]
  refine ⟨fun v hv ↦ (hfib_prob v hv).toPMF,
    fun v hv y ↦ (hfib_prob v hv).toReal_toPMF_apply y, ?_⟩
  let Q := condProbLaw P Y (m𝒱.comap V) hV.comap_le
  have hconst_fib : ∀ (v : 𝒱) (hv : P.real (V ⁻¹' {v}) ≠ 0),
      ∀ ω ∈ V ⁻¹' {v},
        Q ω = (hfib_prob v hv).toPMF.toProbDist := by
    intro v hv ω₀ hω₀
    have hfv : MeasurableSet[m𝒱.comap V] (V ⁻¹' {v}) := ⟨{v}, measurableSet_singleton v, rfl⟩
    ext y
    have hQm : @Measurable Ω ℝ (m𝒱.comap V) _ (fun ω ↦ Q ω y) :=
      (measurable_pi_apply y).comp (measurable_condProbLaw P Y (m𝒱.comap V) hV.comap_le)
    have hg_const : ∀ ω ∈ V ⁻¹' {v}, Q ω y = Q ω₀ y := fun ω hω ↦
      const_on_preimage_of_measurable_comap hQm hω hω₀
    have hint_fib : ∫ ω in V ⁻¹' {v}, Q ω y ∂P = P.real (V ⁻¹' {v}) * Q ω₀ y := by
      calc
        ∫ ω in V ⁻¹' {v}, Q ω y ∂P
            = ∫ _ in V ⁻¹' {v}, Q ω₀ y ∂P :=
              setIntegral_congr_fun (hV (measurableSet_singleton v)) hg_const
        _ = P.real (V ⁻¹' {v}) * Q ω₀ y := by
              rw [setIntegral_const, smul_eq_mul]
    rw [setIntegral_condProbLaw P hY hV.comap_le hfv y] at hint_fib
    have hgv : Q ω₀ y = P.real (V ⁻¹' {v} ∩ Y ⁻¹' {y}) / P.real (V ⁻¹' {v}) := by
      rw [eq_div_iff hv, mul_comm]
      exact hint_fib.symm
    rw [hgv, (hfib_prob v hv).toProbDist_toPMF]
  have hpart : (⋃ v : 𝒱, V ⁻¹' {v}) = Set.univ := by
    ext ω; simp
  have hdisjV : Pairwise (Function.onFun Disjoint fun v : 𝒱 ↦ V ⁻¹' {v}) := by
    intro v₁ v₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hint_total :
      Integrable (fun ω ↦ pmfShannonEntropyReal (isProbDist_condProbLaw P Y (m𝒱.comap V)
        hV.comap_le ω).toPMF) P := by
    convert integrable_simplexShannonEntropy_condProbLaw P Y (m𝒱.comap V) hV.comap_le using 1
    ext ω
    exact (simplexShannonEntropy_eq_pmfShannonEntropyReal _).symm
  rw [subalgebraCondEntropy_def, ← setIntegral_univ, ← hpart,
    integral_iUnion (fun v ↦ hV (measurableSet_singleton v)) hdisjV hint_total.integrableOn,
    tsum_fintype]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : P.real (V ⁻¹' {v}) = 0
  · rw [dite_eq_left hv]
    have hnull : P (V ⁻¹' {v}) = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hv
      exact hv.resolve_right (measure_ne_top P _)
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  · rw [dite_eq_right hv]
    have hcongr_v :
        Set.EqOn
          (fun ω ↦ pmfShannonEntropyReal (isProbDist_condProbLaw P Y (m𝒱.comap V)
            hV.comap_le ω).toPMF)
          (fun _ ↦ pmfShannonEntropyReal ((hfib_prob v hv).toPMF))
          (V ⁻¹' {v}) := by
      intro ω hmem
      have hpmf : (isProbDist_condProbLaw P Y (m𝒱.comap V) hV.comap_le ω).toPMF =
          (hfib_prob v hv).toPMF := by
        refine PMF.ext fun y ↦ ?_
        rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply]
        have hcoord := congrFun (hconst_fib v hv ω hmem) y
        rw [IsProbDist.toProbDist_toPMF] at hcoord
        exact congrArg ENNReal.ofReal hcoord
      dsimp only
      rw [hpmf]
    rw [setIntegral_congr_fun (hV (measurableSet_singleton v)) hcongr_v,
      setIntegral_const, smul_eq_mul]

/-- **Almost-sure support inclusion** under sub-σ-algebra refinement `m₁ ≤ m₂ ≤ m₀`:
`supp (condProbLaw P Y m₂ hm₂ ω).toPMF ⊆ supp (condProbLaw P Y m₁ hm₁ ω).toPMF` for `P`-almost
every `ω : Ω`. -/
theorem ae_support_condProbLaw_subset [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    ∀ᵐ ω ∂P,
      (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.support ⊆
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.support := by
  have hy_ae : ∀ y : 𝒴, ∀ᵐ ω ∂P,
      condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω y = 0 →
        condProbLaw P Y m₂ hm₂ ω y = 0 := by
    intro y
    let E : Set Ω := {ω | condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω y = 0}
    have hE : MeasurableSet[m₁] E :=
      ((measurable_pi_apply y).comp
        (measurable_condProbLaw P Y m₁ (hm₁₂.trans hm₂))) (measurableSet_singleton 0)
    have hint2 : Integrable (fun ω ↦ condProbLaw P Y m₂ hm₂ ω y) P := by
      refine Integrable.of_bound
        ((((measurable_pi_iff.mp (measurable_condProbLaw P Y m₂ hm₂)) y).mono
          (ma := m₂) (ma' := m₀) hm₂ le_rfl).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
      have hp := isProbDist_condProbLaw P Y m₂ hm₂ ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
      exact hp.le_one y
    have htower := condProbLaw_tower P hY hm₁₂ hm₂ y
    have hset0 : ∫ ω in E, condProbLaw P Y m₂ hm₂ ω y ∂P = 0 := by
      calc
        ∫ ω in E, condProbLaw P Y m₂ hm₂ ω y ∂P
            = ∫ ω in E, P[fun ω' ↦ condProbLaw P Y m₂ hm₂ ω' y | m₁] ω ∂P :=
              (setIntegral_condExp (μ := P) (hm₁₂.trans hm₂) hint2 hE).symm
        _ = ∫ ω in E, condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω y ∂P :=
              setIntegral_congr_ae ((hm₁₂.trans hm₂) E hE) (htower.mono fun ω hω _ ↦ hω)
        _ = ∫ _ in E, (0 : ℝ) ∂P :=
              setIntegral_congr_fun ((hm₁₂.trans hm₂) E hE) fun _ hω ↦ hω
        _ = 0 := integral_zero _ _
    have hae_E : ∀ᵐ ω ∂P.restrict E, condProbLaw P Y m₂ hm₂ ω y = 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun ω ↦ (isProbDist_condProbLaw P Y m₂ hm₂ ω).nonneg y)
        hint2.integrableOn).mp hset0
    rw [ae_restrict_iff' ((hm₁₂.trans hm₂) E hE)] at hae_E
    exact hae_E
  filter_upwards [ae_all_iff.mpr hy_ae] with ω hω y hy
  rw [PMF.mem_support_iff, IsProbDist.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy ⊢
  by_contra! hle
  have h0 : condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω y = 0 :=
    le_antisymm hle ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).nonneg y)
  linarith [hω y h0]

private noncomputable def truncLogInv (n : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then min (-Real.log t) (n : ℝ) else (n : ℝ)

private lemma measurable_truncLogInv (n : ℕ) : Measurable (truncLogInv n) := by
  unfold truncLogInv
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (Real.measurable_log.neg).min measurable_const

private lemma truncLogInv_nonneg (n : ℕ) {t : ℝ} (ht1 : t ≤ 1) : 0 ≤ truncLogInv n t := by
  unfold truncLogInv
  split_ifs with hpos
  · exact le_min (neg_nonneg.mpr (Real.log_nonpos hpos.le ht1)) (Nat.cast_nonneg n)
  · exact Nat.cast_nonneg n

private lemma truncLogInv_le_nat (n : ℕ) (t : ℝ) : truncLogInv n t ≤ n := by
  unfold truncLogInv
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

private lemma truncLogInv_monotone {t : ℝ} :
    Monotone (fun n : ℕ ↦ ENNReal.ofReal (truncLogInv n t)) := by
  intro a b hab
  apply ENNReal.ofReal_le_ofReal
  unfold truncLogInv
  split_ifs
  · exact min_le_min le_rfl (Nat.cast_le.mpr hab)
  · exact Nat.cast_le.mpr hab

private lemma tendsto_ofReal_truncLogInv {t : ℝ} (ht0 : 0 ≤ t) :
    Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (truncLogInv n t)) Filter.atTop
      (nhds (-ENNReal.log (ENNReal.ofReal t)).toENNReal) := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · have hlim :
        Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)) Filter.atTop (nhds ⊤) := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.tendsto_nat_nhds_top
    have heq : (fun n : ℕ ↦ ENNReal.ofReal (truncLogInv n 0)) =
        fun n : ℕ ↦ ENNReal.ofReal (n : ℝ) := by
      ext n
      simp [truncLogInv]
    rw [heq]
    simpa using hlim
  · have htarget : (-ENNReal.log (ENNReal.ofReal t)).toENNReal = ENNReal.ofReal (-Real.log t) := by
      rw [ENNReal.log_ofReal, ite_eq_right (not_le.mpr hpos)]
      simp
    rw [htarget]
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (-Real.log t)) fun n hn ↦ ?_
    have hle_n : -Real.log t ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    simp [truncLogInv, hpos, min_eq_left hle_n]

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    {l : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def discreteSimplexKL [Fintype 𝒴] (q p : 𝒴 → ℝ) : ℝ :=
  ∑ y : 𝒴, q y * Real.log (q y / p y)

private lemma measurable_discreteSimplexKL [Fintype 𝒴] :
    Measurable (fun pq : (𝒴 → ℝ) × (𝒴 → ℝ) ↦ discreteSimplexKL pq.1 pq.2) := by
  refine Finset.measurable_sum _ fun y _ ↦ ?_
  have hq : Measurable (fun pq : (𝒴 → ℝ) × (𝒴 → ℝ) ↦ pq.1 y) :=
    (measurable_pi_apply y).comp measurable_fst
  have hp : Measurable (fun pq : (𝒴 → ℝ) × (𝒴 → ℝ) ↦ pq.2 y) :=
    (measurable_pi_apply y).comp measurable_snd
  exact hq.mul (Real.measurable_log.comp (hq.div hp))

private lemma klDiv_condProbLaw_ae_eq_ofReal_discreteSimplexKL [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    (fun ω ↦
      klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal
        (discreteSimplexKL (condProbLaw P Y m₂ hm₂ ω)
          (condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω)) := by
  filter_upwards [ae_support_condProbLaw_subset P hY hm₁₂ hm₂] with ω hsub
  have hp₂ := isProbDist_condProbLaw P Y m₂ hm₂ ω
  have hp₁ := isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω
  have hcross := Statistics.extExpectedScore_extLogLoss_eq_add_klDiv hp₁ hp₂
  rw [Statistics.extExpectedScore_extLogLoss_eq_pmfCrossEntropy hp₁ hp₂,
    pmfCrossEntropy_fintype hsub,
    Statistics.extGeneralizedEntropy_extLogLoss_eq_ofReal_pmfShannonEntropyReal hp₂,
    pmfShannonEntropyReal_def] at hcross
  have hsum_diff :
      (∑ y : 𝒴, -(hp₂.toPMF y).toReal * Real.log (hp₁.toPMF y).toReal) =
        (∑ y : 𝒴, Real.negMulLog (hp₂.toPMF y).toReal) +
          discreteSimplexKL (condProbLaw P Y m₂ hm₂ ω)
            (condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω) := by
    rw [discreteSimplexKL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hp₂.toReal_toPMF_apply, hp₁.toReal_toPMF_apply, Real.negMulLog]
    by_cases h2 : condProbLaw P Y m₂ hm₂ ω y = 0
    · simp [h2]
    · have hsupp2 : y ∈ hp₂.toPMF.support := by
        rw [PMF.mem_support_iff, hp₂.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact lt_of_le_of_ne (hp₂.nonneg y) (Ne.symm h2)
      have hsupp1 := hsub hsupp2
      rw [PMF.mem_support_iff, hp₁.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hsupp1
      rw [Real.log_div h2 hsupp1.ne']
      ring
  have hkl_nonneg :
      0 ≤ discreteSimplexKL (condProbLaw P Y m₂ hm₂ ω)
        (condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω) := by
    have hgibbs := pmfShannonEntropy_le_pmfCrossEntropy hp₂.toPMF hp₁.toPMF
    rw [pmfCrossEntropy_fintype hsub, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      pmfShannonEntropyReal_def] at hgibbs
    have hnonneg_cross :
        0 ≤ ∑ y : 𝒴, -(hp₂.toPMF y).toReal * Real.log (hp₁.toPMF y).toReal := by
      refine Finset.sum_nonneg fun y _ ↦ ?_
      by_cases h2 : hp₂.toPMF y = 0
      · simp [h2]
      · have h1 := hsub ((hp₂.toPMF.mem_support_iff y).2 h2)
        have h1_pos : 0 < (hp₁.toPMF y).toReal :=
          ENNReal.toReal_pos h1 (hp₁.toPMF.apply_ne_top y)
        have h1_le : (hp₁.toPMF y).toReal ≤ 1 :=
          ENNReal.toReal_mono ENNReal.one_ne_top (hp₁.toPMF.coe_le_one y)
        nlinarith [ENNReal.toReal_nonneg (a := hp₂.toPMF y), Real.log_nonpos h1_pos.le h1_le]
    have hle_real := (ENNReal.ofReal_le_ofReal_iff hnonneg_cross).mp hgibbs
    linarith [hsum_diff]
  have hsh_nonneg : 0 ≤ ∑ y : 𝒴, Real.negMulLog (hp₂.toPMF y).toReal := by
    rw [← pmfShannonEntropyReal_def]
    exact pmfShannonEntropyReal_nonneg hp₂.toPMF
  rw [hsum_diff, ENNReal.ofReal_add hsh_nonneg hkl_nonneg] at hcross
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hcross.symm

/-- **Extended expected Kullback–Leibler entropy-gap identity** in `[0, ∞]`: for nested
sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`,
`∫⁻ ω, klDiv (Q_{m₂} ω).toPMF.toMeasure (Q_{m₁} ω).toPMF.toMeasure ∂P =
  ENNReal.ofReal (subalgebraCondEntropy P Y m₁ hm₁ - subalgebraCondEntropy P Y m₂ hm₂)`. -/
theorem lintegral_klDiv_condProbLaw_eq_ofReal_sub [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    ∫⁻ ω,
      klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure ∂P =
      ENNReal.ofReal
        (subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) - subalgebraCondEntropy P Y m₂ hm₂) := by
  let Q₁ := condProbLaw P Y m₁ (hm₁₂.trans hm₂)
  let Q₂ := condProbLaw P Y m₂ hm₂
  have hQ₁_meas0 : @Measurable Ω (𝒴 → ℝ) m₀ _ Q₁ :=
    (measurable_condProbLaw P Y m₁ (hm₁₂.trans hm₂)).mono
      (ma := m₁) (ma' := m₀) (hm₁₂.trans hm₂) le_rfl
  have hQ₂_meas0 : @Measurable Ω (𝒴 → ℝ) m₀ _ Q₂ :=
    (measurable_condProbLaw P Y m₂ hm₂).mono (ma := m₂) (ma' := m₀) hm₂ le_rfl
  have hcross_mct :
      ∫⁻ ω, Statistics.extExpectedScore Statistics.extLogLoss (Q₁ ω) (Q₂ ω) ∂P =
        ∫⁻ ω, Statistics.extGeneralizedEntropy Statistics.extLogLoss (Q₁ ω) ∂P := by
    let F₂ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ∑ y : 𝒴, ENNReal.ofReal (Q₂ ω y) * ENNReal.ofReal (truncLogInv n (Q₁ ω y))
    let F₁ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ∑ y : 𝒴, ENNReal.ofReal (Q₁ ω y) * ENNReal.ofReal (truncLogInv n (Q₁ ω y))
    have hF₂_meas : ∀ n, @Measurable Ω ℝ≥0∞ m₀ _ (F₂ n) := by
      intro n
      refine Finset.measurable_sum _ fun y _ ↦ ?_
      exact (ENNReal.measurable_ofReal.comp ((measurable_pi_apply y).comp hQ₂_meas0)).mul
        (ENNReal.measurable_ofReal.comp ((measurable_truncLogInv n).comp
          ((measurable_pi_apply y).comp hQ₁_meas0)))
    have hF₁_meas : ∀ n, @Measurable Ω ℝ≥0∞ m₀ _ (F₁ n) := by
      intro n
      refine Finset.measurable_sum _ fun y _ ↦ ?_
      exact (ENNReal.measurable_ofReal.comp ((measurable_pi_apply y).comp hQ₁_meas0)).mul
        (ENNReal.measurable_ofReal.comp ((measurable_truncLogInv n).comp
          ((measurable_pi_apply y).comp hQ₁_meas0)))
    have hF₂_mono : Monotone F₂ := fun a b hab ω ↦
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (truncLogInv_monotone hab) zero_le
    have hF₁_mono : Monotone F₁ := fun a b hab ω ↦
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (truncLogInv_monotone hab) zero_le
    have hF₂_tendsto : ∀ ω, Filter.Tendsto (fun n ↦ F₂ n ω) Filter.atTop
        (nhds (Statistics.extExpectedScore Statistics.extLogLoss (Q₁ ω) (Q₂ ω))) := by
      intro ω
      rw [Statistics.extExpectedScore_def]
      simp_rw [Statistics.extLogLoss_def]
      refine tendsto_finset_sum_ennreal _ fun y _ ↦ ?_
      exact ENNReal.Tendsto.const_mul
        (tendsto_ofReal_truncLogInv
          ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).nonneg y))
        (Or.inr ENNReal.ofReal_ne_top)
    have hF₁_tendsto : ∀ ω, Filter.Tendsto (fun n ↦ F₁ n ω) Filter.atTop
        (nhds (Statistics.extGeneralizedEntropy Statistics.extLogLoss (Q₁ ω))) := by
      intro ω
      rw [Statistics.extGeneralizedEntropy_def, Statistics.extExpectedScore_def]
      simp_rw [Statistics.extLogLoss_def]
      refine tendsto_finset_sum_ennreal _ fun y _ ↦ ?_
      exact ENNReal.Tendsto.const_mul
        (tendsto_ofReal_truncLogInv
          ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).nonneg y))
        (Or.inr ENNReal.ofReal_ne_top)
    have hstep_n : ∀ n : ℕ, ∫⁻ ω, F₂ n ω ∂P = ∫⁻ ω, F₁ n ω ∂P := by
      intro n
      have hF₂_eq_ofReal : ∀ ω, F₂ n ω =
          ENNReal.ofReal (∑ y : 𝒴, Q₂ ω y * truncLogInv n (Q₁ ω y)) := by
        intro ω
        have hnonneg : ∀ y ∈ (Finset.univ : Finset 𝒴),
            0 ≤ Q₂ ω y * truncLogInv n (Q₁ ω y) := fun y _ ↦
          mul_nonneg ((isProbDist_condProbLaw P Y m₂ hm₂ ω).nonneg y)
            (truncLogInv_nonneg n ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).le_one y))
        rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ENNReal.ofReal_mul ((isProbDist_condProbLaw P Y m₂ hm₂ ω).nonneg y)]
      have hF₁_eq_ofReal : ∀ ω, F₁ n ω =
          ENNReal.ofReal (∑ y : 𝒴, Q₁ ω y * truncLogInv n (Q₁ ω y)) := by
        intro ω
        have hnonneg : ∀ y ∈ (Finset.univ : Finset 𝒴),
            0 ≤ Q₁ ω y * truncLogInv n (Q₁ ω y) := fun y _ ↦
          mul_nonneg ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).nonneg y)
            (truncLogInv_nonneg n ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).le_one y))
        rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ENNReal.ofReal_mul ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).nonneg y)]
      have hint_term₂ : ∀ y : 𝒴,
          Integrable (fun ω ↦ truncLogInv n (Q₁ ω y) * Q₂ ω y) P := by
        intro y
        have hQ₂_int : Integrable (fun ω ↦ Q₂ ω y) P := by
          refine Integrable.of_bound
            (((measurable_pi_apply y).comp hQ₂_meas0).aestronglyMeasurable) 1
            (ae_of_all _ fun ω ↦ ?_)
          have hp := isProbDist_condProbLaw P Y m₂ hm₂ ω
          rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
          exact hp.le_one y
        refine hQ₂_int.bdd_mul (c := n) ?_ ?_
        · exact ((measurable_truncLogInv n).comp
            ((measurable_pi_apply y).comp hQ₁_meas0)).aestronglyMeasurable
        · refine ae_of_all _ fun ω ↦ ?_
          have h0 := truncLogInv_nonneg n
            ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).le_one y)
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          exact truncLogInv_le_nat n _
      have hint_term₁ : ∀ y : 𝒴,
          Integrable (fun ω ↦ truncLogInv n (Q₁ ω y) * Q₁ ω y) P := by
        intro y
        have hQ₁_int : Integrable (fun ω ↦ Q₁ ω y) P := by
          refine Integrable.of_bound
            (((measurable_pi_apply y).comp hQ₁_meas0).aestronglyMeasurable) 1
            (ae_of_all _ fun ω ↦ ?_)
          have hp := isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω
          rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
          exact hp.le_one y
        refine hQ₁_int.bdd_mul (c := n) ?_ ?_
        · exact ((measurable_truncLogInv n).comp
            ((measurable_pi_apply y).comp hQ₁_meas0)).aestronglyMeasurable
        · refine ae_of_all _ fun ω ↦ ?_
          have h0 := truncLogInv_nonneg n
            ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).le_one y)
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          exact truncLogInv_le_nat n _
      have hreal_eq :
          ∫ ω, (∑ y : 𝒴, Q₂ ω y * truncLogInv n (Q₁ ω y)) ∂P =
            ∫ ω, (∑ y : 𝒴, Q₁ ω y * truncLogInv n (Q₁ ω y)) ∂P := by
        simp_rw [mul_comm (Q₂ _ _) _, mul_comm (Q₁ _ _) _]
        rw [integral_finsetSum _ fun y _ ↦ hint_term₂ y,
          integral_finsetSum _ fun y _ ↦ hint_term₁ y]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsm : StronglyMeasurable[m₁] (fun ω ↦ truncLogInv n (Q₁ ω y)) :=
          ((measurable_truncLogInv n).comp
            ((measurable_pi_apply y).comp
              (measurable_condProbLaw P Y m₁ (hm₁₂.trans hm₂)))).stronglyMeasurable
        have hQ₂_int : Integrable (fun ω ↦ Q₂ ω y) P := by
          refine Integrable.of_bound
            (((measurable_pi_apply y).comp hQ₂_meas0).aestronglyMeasurable) 1
            (ae_of_all _ fun ω ↦ ?_)
          have hp := isProbDist_condProbLaw P Y m₂ hm₂ ω
          rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
          exact hp.le_one y
        have hpull := condExp_mul_of_stronglyMeasurable_left hsm (hint_term₂ y) hQ₂_int
        calc
          ∫ ω, truncLogInv n (Q₁ ω y) * Q₂ ω y ∂P
              = ∫ ω, P[fun ω' ↦ truncLogInv n (Q₁ ω' y) * Q₂ ω' y | m₁] ω ∂P :=
                (integral_condExp (hm₁₂.trans hm₂)).symm
          _ = ∫ ω, truncLogInv n (Q₁ ω y) * P[fun ω' ↦ Q₂ ω' y | m₁] ω ∂P :=
                integral_congr_ae hpull
          _ = ∫ ω, truncLogInv n (Q₁ ω y) * Q₁ ω y ∂P := by
                refine integral_congr_ae ?_
                filter_upwards [condProbLaw_tower P hY hm₁₂ hm₂ y] with ω hω
                rw [hω]
      simp_rw [hF₂_eq_ofReal, hF₁_eq_ofReal]
      rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_finsetSum _ fun y _ ↦ by
              simpa only [mul_comm] using hint_term₂ y)
            (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun y _ ↦
              mul_nonneg ((isProbDist_condProbLaw P Y m₂ hm₂ ω).nonneg y)
                (truncLogInv_nonneg n
                  ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).le_one y))),
          ← ofReal_integral_eq_lintegral_ofReal
            (integrable_finsetSum _ fun y _ ↦ by
              simpa only [mul_comm] using hint_term₁ y)
            (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun y _ ↦
              mul_nonneg ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).nonneg y)
                (truncLogInv_nonneg n
                  ((isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).le_one y))),
          hreal_eq]
    have hlim₂ := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
      (fun n ↦ (hF₂_meas n).aemeasurable) (ae_of_all _ fun ω a b hab ↦ hF₂_mono hab ω)
      (ae_of_all _ hF₂_tendsto)
    have hlim₁ := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
      (fun n ↦ (hF₁_meas n).aemeasurable) (ae_of_all _ fun ω a b hab ↦ hF₁_mono hab ω)
      (ae_of_all _ hF₁_tendsto)
    simp_rw [hstep_n] at hlim₂
    exact tendsto_nhds_unique hlim₂ hlim₁
  have hpointwise : ∀ ω,
      Statistics.extExpectedScore Statistics.extLogLoss (Q₁ ω) (Q₂ ω) =
        ENNReal.ofReal (pmfShannonEntropyReal (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF) +
          klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
            (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure := by
    intro ω
    rw [Statistics.extExpectedScore_extLogLoss_eq_add_klDiv
      (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω)
      (isProbDist_condProbLaw P Y m₂ hm₂ ω),
      Statistics.extGeneralizedEntropy_extLogLoss_eq_ofReal_pmfShannonEntropyReal
      (isProbDist_condProbLaw P Y m₂ hm₂ ω)]
  have hRHS_eq :
      ∫⁻ ω, Statistics.extGeneralizedEntropy Statistics.extLogLoss (Q₁ ω) ∂P =
        ENNReal.ofReal (subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂)) := by
    have h_eq :
        (fun ω ↦ Statistics.extGeneralizedEntropy Statistics.extLogLoss (Q₁ ω)) =
          fun ω ↦ ENNReal.ofReal
            (pmfShannonEntropyReal (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF) :=
      funext fun ω ↦
        Statistics.extGeneralizedEntropy_extLogLoss_eq_ofReal_pmfShannonEntropyReal
          (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω)
    rw [h_eq]
    have hint₁ :
        Integrable (fun ω ↦ pmfShannonEntropyReal
          (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF) P := by
      convert integrable_simplexShannonEntropy_condProbLaw P Y m₁ (hm₁₂.trans hm₂) using 1
      ext ω
      exact (simplexShannonEntropy_eq_pmfShannonEntropyReal _).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hint₁
      (ae_of_all _ fun _ ↦ pmfShannonEntropyReal_nonneg _), subalgebraCondEntropy_def]
  have hH₂_eq :
      ∫⁻ ω, ENNReal.ofReal (pmfShannonEntropyReal
        (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF) ∂P =
        ENNReal.ofReal (subalgebraCondEntropy P Y m₂ hm₂) := by
    have hint₂ :
        Integrable (fun ω ↦ pmfShannonEntropyReal
          (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF) P := by
      convert integrable_simplexShannonEntropy_condProbLaw P Y m₂ hm₂ using 1
      ext ω
      exact (simplexShannonEntropy_eq_pmfShannonEntropyReal _).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hint₂
      (ae_of_all _ fun _ ↦ pmfShannonEntropyReal_nonneg _), subalgebraCondEntropy_def]
  have hH₂_meas :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (pmfShannonEntropyReal
        (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF)) P := by
    have hm_eq :
        (fun ω ↦ ENNReal.ofReal (pmfShannonEntropyReal
          (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF)) =
          fun ω ↦ ENNReal.ofReal (simplexShannonEntropy (Q₂ ω)) := by
      ext ω
      rw [simplexShannonEntropy_eq_pmfShannonEntropyReal]
    rw [hm_eq]
    exact (ENNReal.measurable_ofReal.comp
      (continuous_simplexShannonEntropy.measurable.comp hQ₂_meas0)).aemeasurable
  have hsum_lint :
      ENNReal.ofReal (subalgebraCondEntropy P Y m₂ hm₂) +
        ∫⁻ ω,
          klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
            (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure ∂P =
        ENNReal.ofReal (subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂)) := by
    rw [← hH₂_eq, ← hRHS_eq, ← hcross_mct]
    simp_rw [hpointwise]
    exact (lintegral_add_left' hH₂_meas _).symm
  have hle_ent :
      subalgebraCondEntropy P Y m₂ hm₂ ≤ subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) := by
    have hle_ofReal :
        ENNReal.ofReal (subalgebraCondEntropy P Y m₂ hm₂) ≤
          ENNReal.ofReal (subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂)) := by
      rw [← hsum_lint]
      exact le_self_add
    exact (ENNReal.ofReal_le_ofReal_iff (subalgebraCondEntropy_nonneg P Y m₁ (hm₁₂.trans hm₂))).mp
      hle_ofReal
  have hsub_add :
      ENNReal.ofReal (subalgebraCondEntropy P Y m₂ hm₂) +
        ENNReal.ofReal
          (subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) - subalgebraCondEntropy P Y m₂ hm₂) =
        ENNReal.ofReal (subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂)) := by
    rw [← ENNReal.ofReal_add (subalgebraCondEntropy_nonneg P Y m₂ hm₂)
      (sub_nonneg.mpr hle_ent), add_sub_cancel]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hsum_lint.trans hsub_add.symm)

private lemma aemeasurable_klDiv_condProbLaw [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    AEMeasurable (fun ω ↦
      klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure) P := by
  have hae_kl := klDiv_condProbLaw_ae_eq_ofReal_discreteSimplexKL P hY hm₁₂ hm₂
  have hQ₁_meas0 : @Measurable Ω (𝒴 → ℝ) m₀ _ (condProbLaw P Y m₁ (hm₁₂.trans hm₂)) :=
    (measurable_condProbLaw P Y m₁ (hm₁₂.trans hm₂)).mono
      (ma := m₁) (ma' := m₀) (hm₁₂.trans hm₂) le_rfl
  have hQ₂_meas0 : @Measurable Ω (𝒴 → ℝ) m₀ _ (condProbLaw P Y m₂ hm₂) :=
    (measurable_condProbLaw P Y m₂ hm₂).mono (ma := m₂) (ma' := m₀) hm₂ le_rfl
  exact (ENNReal.measurable_ofReal.comp
    (measurable_discreteSimplexKL.comp (hQ₂_meas0.prodMk hQ₁_meas0))).aemeasurable.congr
    hae_kl.symm

/-- **Monotonicity of conditional entropy**: refining the conditioning sub-σ-algebra `m₁ ≤ m₂`
cannot increase conditional Shannon entropy
(`subalgebraCondEntropy P Y m₂ ≤ subalgebraCondEntropy P Y m₁`). -/
theorem subalgebraCondEntropy_anti [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    subalgebraCondEntropy P Y m₂ hm₂ ≤ subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) := by
  have hlint := lintegral_klDiv_condProbLaw_eq_ofReal_sub P hY hm₁₂ hm₂
  by_contra hlt
  push Not at hlt
  have hzero :
      ∫⁻ ω,
        klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
          (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure ∂P = 0 := by
    rw [hlint, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hlt.le)]
  have hae0 := (lintegral_eq_zero_iff' (aemeasurable_klDiv_condProbLaw P hY hm₁₂ hm₂)).mp hzero
  have hae_eq : condProbLaw P Y m₂ hm₂ =ᵐ[P] condProbLaw P Y m₁ (hm₁₂.trans hm₂) := by
    filter_upwards [hae0] with ω hω
    have hpmf : (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF =
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF :=
      PMF.toMeasure_inj.mp ((klDiv_eq_zero_iff).mp hω)
    have hprob := congrArg PMF.toProbDist hpmf
    simpa only [IsProbDist.toProbDist_toPMF] using hprob
  have heq_ent :
      subalgebraCondEntropy P Y m₂ hm₂ = subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) := by
    rw [subalgebraCondEntropy_def, subalgebraCondEntropy_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_eq] with ω hω
    have hpmf : (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF =
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF := by
      ext y
      rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, congrFun hω y]
    rw [hpmf]
  linarith

/-- **Real-valued expected Kullback–Leibler entropy-gap identity**: for nested sub-σ-algebras
`m₁ ≤ m₂ ≤ m₀`,
`∫ ω, (klDiv (Q_{m₂} ω).toPMF.toMeasure (Q_{m₁} ω).toPMF.toMeasure).toReal ∂P =
  subalgebraCondEntropy P Y m₁ hm₁ - subalgebraCondEntropy P Y m₂ hm₂`. -/
theorem integral_toReal_klDiv_condProbLaw_eq_sub [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    ∫ ω,
      (klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure).toReal ∂P =
      subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) - subalgebraCondEntropy P Y m₂ hm₂ := by
  have hlint := lintegral_klDiv_condProbLaw_eq_ofReal_sub P hY hm₁₂ hm₂
  have hne_top :
      ∫⁻ ω,
        klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
          (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure ∂P ≠ ⊤ := by
    rw [hlint]
    exact ENNReal.ofReal_ne_top
  have hae_kl := klDiv_condProbLaw_ae_eq_ofReal_discreteSimplexKL P hY hm₁₂ hm₂
  have hae_eq_ofReal_toReal :
      (fun ω ↦ ENNReal.ofReal
        (klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
          (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure).toReal) =ᵐ[P]
        fun ω ↦
          klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
            (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure := by
    filter_upwards [hae_kl] with ω hω
    rw [hω, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  have h_eq_lint :
      ENNReal.ofReal
        (∫ ω,
          (klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
            (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure).toReal ∂P) =
        ∫⁻ ω,
          klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
            (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure ∂P :=
    (ofReal_integral_eq_lintegral_ofReal
      (integrable_toReal_of_lintegral_ne_top (aemeasurable_klDiv_condProbLaw P hY hm₁₂ hm₂) hne_top)
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).trans
      (lintegral_congr_ae hae_eq_ofReal_toReal)
  have hnonneg :
      0 ≤ subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) - subalgebraCondEntropy P Y m₂ hm₂ :=
    sub_nonneg.mpr (subalgebraCondEntropy_anti P hY hm₁₂ hm₂)
  have hfinal := congrArg ENNReal.toReal (h_eq_lint.trans hlint)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal hnonneg] at hfinal

/-- **Equality criterion for conditional entropy**: for `m₁ ≤ m₂ ≤ m₀`,
`subalgebraCondEntropy P Y m₂ hm₂ = subalgebraCondEntropy P Y m₁ hm₁` if and only if
`condProbLaw P Y m₂ hm₂ =ᵐ[P] condProbLaw P Y m₁ hm₁`. -/
theorem subalgebraCondEntropy_eq_iff [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    subalgebraCondEntropy P Y m₂ hm₂ = subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) ↔
      condProbLaw P Y m₂ hm₂ =ᵐ[P] condProbLaw P Y m₁ (hm₁₂.trans hm₂) := by
  constructor
  · intro heq
    have hlint := lintegral_klDiv_condProbLaw_eq_ofReal_sub P hY hm₁₂ hm₂
    rw [heq, sub_self, ENNReal.ofReal_zero] at hlint
    have hae0 := (lintegral_eq_zero_iff' (aemeasurable_klDiv_condProbLaw P hY hm₁₂ hm₂)).mp hlint
    filter_upwards [hae0] with ω hω
    have hpmf : (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF =
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF :=
      PMF.toMeasure_inj.mp ((klDiv_eq_zero_iff).mp hω)
    have hprob := congrArg PMF.toProbDist hpmf
    simpa only [IsProbDist.toProbDist_toPMF] using hprob
  · intro hae
    rw [subalgebraCondEntropy_def, subalgebraCondEntropy_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hpmf : (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF =
        (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF := by
      ext y
      have hcoord := congrFun hω y
      rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, hcoord]
    rw [hpmf]

/-- **Sub-σ-algebra conditional mutual information**
$I(Y; m_2 \mid m_1) = H(Y \mid m_1) - H(Y \mid m_2)$ for nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`. -/
noncomputable def subalgebraCondMutualInfo [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) : ℝ :=
  subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) - subalgebraCondEntropy P Y m₂ hm₂

/-- Definitional unfolding of `PaperLib.InformationTheory.subalgebraCondMutualInfo`. -/
lemma subalgebraCondMutualInfo_def [Fintype 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → 𝒴) {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    subalgebraCondMutualInfo P Y hm₁₂ hm₂ =
      subalgebraCondEntropy P Y m₁ (hm₁₂.trans hm₂) - subalgebraCondEntropy P Y m₂ hm₂ := by
  rfl

/-- Nonnegativity of `PaperLib.InformationTheory.subalgebraCondMutualInfo`. -/
theorem subalgebraCondMutualInfo_nonneg [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    0 ≤ subalgebraCondMutualInfo P Y hm₁₂ hm₂ :=
  sub_nonneg.mpr (subalgebraCondEntropy_anti P hY hm₁₂ hm₂)

/-- `subalgebraCondMutualInfo P Y hm₁₂ hm₂` equals the expected Kullback–Leibler divergence
`∫ ω, (klDiv (Q_{m₂} ω).toPMF.toMeasure (Q_{m₁} ω).toPMF.toMeasure).toReal ∂P`. -/
theorem subalgebraCondMutualInfo_eq_integral_toReal_klDiv [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    subalgebraCondMutualInfo P Y hm₁₂ hm₂ =
      ∫ ω,
        (klDiv (isProbDist_condProbLaw P Y m₂ hm₂ ω).toPMF.toMeasure
          (isProbDist_condProbLaw P Y m₁ (hm₁₂.trans hm₂) ω).toPMF.toMeasure).toReal ∂P :=
  (integral_toReal_klDiv_condProbLaw_eq_sub P hY hm₁₂ hm₂).symm

end SubalgebraCondEntropy

end PaperLib.InformationTheory
