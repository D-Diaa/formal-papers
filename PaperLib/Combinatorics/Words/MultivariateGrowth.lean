module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Computability.Language
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# Multivariate Growth Indicatrices, Analytic Exponents, and Directional Counting

Following Jean-François Quint's cone growth indicatrice construction (2002) and Rostislav
Grigorchuk and Jean-François Quint, *Directional counting for regular languages* (preprint, 2023),
this module develops the foundational definitions, regularity properties, and explicit singleton
and empty-language examples for multivariate directional growth of formal languages and
nonnegative multi-index power series:

1. **Letter-frequency vectors, multivariate coefficients, and formal generating series**:
   `Language.letterCountVec`, `Language.mvCoeff`, `Language.mvCoeffReal`, and
   `Language.formalMvSeries` on `MvPowerSeries`.
2. **Cone growth rates, multivariate indicatrices, and directional growth exponents**:
   `Language.vecL1Norm`, `Language.IsOpenCone`, `Language.coneAnnulusSet`,
   `Language.measurableSet_coneAnnulusSet`, `Language.mvSeriesMeasure`,
   `Language.mvConeGrowthRate`, `Language.mvGrowthIndicatrice`, `Language.mvGrowthExponent`,
   `Language.langGrowthIndicatrice`, `Language.langGrowthExponent`, `Language.posOrthant`, and
   `Language.nonnegIndicatriceDomain`.
3. **Real-analytic directional growth exponents and irrational-direction neighborhood asymptotics**:
   `Language.HasAnalyticDirectionalGrowthOn`, `Language.HasAnalyticDirectionalGrowth`,
   `Language.HasAnalyticGrowthExponent`, regularity and composition consequences (`ContDiffOn`,
   `ContinuousOn`, analytic curve composition), `Language.IsRationalDirection`,
   `Language.neighborhoodFinset`, `Language.neighborhoodCoeffSum`,
   `Language.HasIrrationalNeighborhoodAsymptoticOn`,
   `Language.HasDirectionalNeighborhoodAsymptotic`, and
   `Language.HasIrrationalNeighborhoodAsymptotic`.
4. **Explicit examples**:
   the full language over a singleton alphabet (`Language.langGrowthIndicatrice_top_unique`,
   `Language.langGrowthExponent_top_unique`, `Language.hasAnalyticGrowthExponent_top_unique`,
   `Language.hasIrrationalNeighborhoodAsymptotic_top_unique`) and the failure of the
   irrational-direction neighborhood asymptotic for the empty language
   (`Language.not_hasIrrationalNeighborhoodAsymptoticOn_zero_fin2`).

## Main declarations

* `Language.letterCountVec`, `Language.mvCoeff`, `Language.mvCoeffReal`, `Language.formalMvSeries`:
  letter-occurrence vectors, multivariate language coefficients, and formal power series.
* `Language.vecL1Norm`, `Language.IsOpenCone`, `Language.coneAnnulusSet`,
  `Language.measurableSet_coneAnnulusSet`, `Language.mvSeriesMeasure`,
  `Language.mvConeGrowthRate`, `Language.mvGrowthIndicatrice`, `Language.mvGrowthExponent`,
  `Language.langGrowthIndicatrice`, `Language.langGrowthExponent`:
  Quint's cone growth rate, directional indicatrice, and directional growth exponent.
* `Language.posOrthant`, `Language.nonnegIndicatriceDomain`,
  `Language.HasAnalyticDirectionalGrowthOn`, `Language.HasAnalyticDirectionalGrowth`,
  `Language.HasAnalyticGrowthExponent`:
  real-analyticity predicates for directional growth exponents and their smoothness consequences.
* `Language.IsRationalDirection`, `Language.neighborhoodFinset`, `Language.neighborhoodCoeffSum`,
  `Language.HasIrrationalNeighborhoodAsymptoticOn`,
  `Language.HasDirectionalNeighborhoodAsymptotic`,
  `Language.HasIrrationalNeighborhoodAsymptotic`:
  bounded-neighborhood coefficient sums and irrational-direction two-sided asymptotics.
* `Language.langGrowthIndicatrice_top_unique`, `Language.langGrowthExponent_top_unique`,
  `Language.hasAnalyticGrowthExponent_top_unique`,
  `Language.hasIrrationalNeighborhoodAsymptotic_top_unique`,
  `Language.not_hasIrrationalNeighborhoodAsymptoticOn_zero_fin2`:
  explicit evaluations for the singleton-alphabet full language and the empty language.
-/

@[expose] public section

namespace Language

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Letter-Frequency Vectors, Multivariate Coefficients, and Formal Series -/

section MultivariateCoefficients

/-- The letter-frequency vector of a finite word `w : List α`, recording the multiplicity
`w.count a` of each alphabet symbol `a : α`. -/
def letterCountVec {α : Type*} [DecidableEq α] (w : List α) : α → ℕ :=
  fun a ↦ w.count a

theorem letterCountVec_def {α : Type*} [DecidableEq α] (w : List α) :
    letterCountVec w = fun a ↦ w.count a := rfl

@[simp]
theorem letterCountVec_apply {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    letterCountVec w a = w.count a := rfl

@[simp]
theorem letterCountVec_nil {α : Type*} [DecidableEq α] :
    letterCountVec ([] : List α) = 0 := by
  ext a
  simp

@[simp]
theorem letterCountVec_singleton {α : Type*} [DecidableEq α] (a : α) :
    letterCountVec [a] = Pi.single a 1 := by
  ext b
  by_cases h : b = a
  · subst h
    simp
  · simp [h, Ne.symm h]

@[simp]
theorem letterCountVec_append {α : Type*} [DecidableEq α] (u v : List α) :
    letterCountVec (u ++ v) = letterCountVec u + letterCountVec v := by
  ext a
  simp [List.count_append]

@[simp]
theorem letterCountVec_reverse {α : Type*} [DecidableEq α] (w : List α) :
    letterCountVec w.reverse = letterCountVec w := by
  ext a
  simp

/-- The sum of all coordinates of `letterCountVec w` over a finite alphabet equals `w.length`. -/
theorem sum_letterCountVec_eq_length {α : Type*} [Fintype α] [DecidableEq α] (w : List α) :
    ∑ a : α, letterCountVec w a = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hcons : ∀ a : α,
        letterCountVec (x :: xs) a = letterCountVec xs a + (if a = x then 1 else 0) := by
      intro a
      by_cases h : a = x
      · subst h
        simp [letterCountVec]
      · simp [letterCountVec, Ne.symm h, h]
    simp_rw [hcons, Finset.sum_add_distrib]
    rw [ih, Finset.sum_ite_eq' Finset.univ x (fun _ ↦ (1 : ℕ))]
    simp

/-- Over a finite alphabet `α`, only finitely many words have a prescribed letter-count vector
`m : α → ℕ`. -/
theorem finite_setOf_letterCountVec_eq {α : Type*} [Finite α] [DecidableEq α] (m : α → ℕ) :
    {w : List α | letterCountVec w = m}.Finite := by
  cases nonempty_fintype α
  let n := ∑ a : α, m a
  have hsub : {w : List α | letterCountVec w = m} ⊆ {w : List α | w.length = n} := by
    intro w hw
    change w.length = n
    rw [← sum_letterCountVec_eq_length w, hw]
  refine Set.Finite.subset ?_ hsub
  let e : {w : List α // w.length = n} ≃ (Fin n → α) :=
    { toFun := fun w i ↦ w.1[i.1]'(by omega)
      invFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      left_inv := fun w ↦ Subtype.ext <| List.ext_getElem (by simp [w.2]) fun _ _ _ ↦ by simp
      right_inv := fun f ↦ by ext i; simp }
  have : Finite {w : List α // w.length = n} := Finite.of_equiv (Fin n → α) e.symm
  exact Set.toFinite {w : List α | w.length = n}

/-- Number of words `w ∈ L` having letter-frequency vector `letterCountVec w = m`. -/
noncomputable def mvCoeff {α : Type*} [DecidableEq α] (L : Language α) (m : α → ℕ) : ℕ :=
  Nat.card {w : List α | w ∈ L ∧ letterCountVec w = m}

theorem mvCoeff_def {α : Type*} [DecidableEq α] (L : Language α) (m : α → ℕ) :
    mvCoeff L m = Nat.card {w : List α | w ∈ L ∧ letterCountVec w = m} := rfl

/-- Real-valued multivariate language coefficient `(mvCoeff L m : ℝ)`. -/
noncomputable def mvCoeffReal {α : Type*} [DecidableEq α] (L : Language α) (m : α → ℕ) : ℝ :=
  (mvCoeff L m : ℝ)

theorem mvCoeffReal_def {α : Type*} [DecidableEq α] (L : Language α) (m : α → ℕ) :
    mvCoeffReal L m = (mvCoeff L m : ℝ) := rfl

theorem mvCoeffReal_nonneg {α : Type*} [DecidableEq α] (L : Language α) (m : α → ℕ) :
    0 ≤ mvCoeffReal L m :=
  Nat.cast_nonneg _

theorem mvCoeff_zero_of_nil_mem {α : Type*} [Finite α] [DecidableEq α] {L : Language α}
    (hnil : ([] : List α) ∈ L) : mvCoeff L 0 = 1 := by
  cases nonempty_fintype α
  have hset : {w : List α | w ∈ L ∧ letterCountVec w = 0} = {[]} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hw0⟩
      have hlen : w.length = 0 := by
        rw [← sum_letterCountVec_eq_length w, hw0]
        simp
      exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl
      exact ⟨hnil, letterCountVec_nil⟩
  rw [mvCoeff_def, hset]
  simp

theorem mvCoeff_zero_of_nil_notMem {α : Type*} [DecidableEq α] {L : Language α}
    (hnil : ([] : List α) ∉ L) : mvCoeff L 0 = 0 := by
  have hset : {w : List α | w ∈ L ∧ letterCountVec w = 0} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hwL hw0
    cases w with
    | nil => exact hnil hwL
    | cons a tl =>
      have ha : letterCountVec (a :: tl) a = 0 := congr_fun hw0 a
      simp [letterCountVec] at ha
  rw [mvCoeff_def, hset]
  simp

@[simp]
theorem mvCoeff_bot {α : Type*} [DecidableEq α] (m : α → ℕ) :
    mvCoeff (⊥ : Language α) m = 0 := by
  have hset : {w : List α | w ∈ (⊥ : Language α) ∧ letterCountVec w = m} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hw ↦ hw.1
  rw [mvCoeff_def, hset]
  simp

/-- For the full language `⊤` over a singleton alphabet `[Unique α]`, every multi-index `m`
is achieved by a unique word, so `mvCoeff ⊤ m = 1`. -/
theorem mvCoeff_top_unique {α : Type*} [Unique α] [DecidableEq α] (m : α → ℕ) :
    mvCoeff (⊤ : Language α) m = 1 := by
  have hset : {w : List α | w ∈ (⊤ : Language α) ∧ letterCountVec w = m} =
      {List.replicate (m default) default} := by
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hw⟩
      apply List.ext_getElem
      · rw [List.length_replicate, ← sum_letterCountVec_eq_length w, Fintype.sum_unique, hw]
      · intro i _ _
        simp [Unique.eq_default]
    · rintro rfl
      refine ⟨trivial, ?_⟩
      ext a
      rw [Unique.eq_default a]
      simp [letterCountVec]
  rw [mvCoeff_def, hset]
  simp

private lemma count_eq_card_filter_univ {n : ℕ} (f : Fin n → Fin 2) (b : Fin 2) :
    (List.ofFn f).count b = (Finset.univ.filter fun i : Fin n ↦ f i = b).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, ← ih]
    by_cases h : f 0 = b <;> simp [h, Nat.add_comm]

/-- For the full binary language `⊤ : Language (Fin 2)`, `mvCoeff ⊤ m` equals the binomial
coefficient `Nat.choose (m 0 + m 1) (m 0)`. -/
theorem mvCoeff_top_fin2 (m : Fin 2 → ℕ) :
    mvCoeff (⊤ : Language (Fin 2)) m = Nat.choose (m 0 + m 1) (m 0) := by
  let n := m 0 + m 1
  let e1 : {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ letterCountVec w = m} ≃
      {S : Finset (Fin n) // S.card = m 0} :=
    { toFun := fun w ↦
        have hlen : w.1.length = n := by
          rw [← sum_letterCountVec_eq_length w.1, w.2.2, Fin.sum_univ_two]
        ⟨Finset.univ.filter fun i : Fin n ↦ w.1[i.1]'(hlen.symm ▸ i.2) = 0, by
          have hw_eq : w.1 = List.ofFn (fun i : Fin n ↦ w.1[i.1]'(hlen.symm ▸ i.2)) := by
            apply List.ext_getElem (by simp [hlen])
            intro i hi1 hi2
            simp
          have hc := congr_fun w.2.2 0
          rw [letterCountVec_apply, hw_eq, count_eq_card_filter_univ] at hc
          exact hc⟩
      invFun := fun S ↦
        ⟨List.ofFn (fun i : Fin n ↦ if i ∈ S.1 then 0 else 1), ⟨trivial, by
          have hc0 : (List.ofFn (fun i : Fin n ↦ if i ∈ S.1 then (0 : Fin 2) else 1)).count 0 =
              m 0 := by
            rw [count_eq_card_filter_univ]
            have hfilt : (Finset.univ.filter fun i : Fin n ↦
                (if i ∈ S.1 then (0 : Fin 2) else 1) = 0) = S.1 := by
              ext i
              simp
            rw [hfilt, S.2]
          have hsum := sum_letterCountVec_eq_length
            (List.ofFn (fun i : Fin n ↦ if i ∈ S.1 then (0 : Fin 2) else 1))
          rw [List.length_ofFn, Fin.sum_univ_two, letterCountVec_apply, letterCountVec_apply,
            hc0] at hsum
          ext i
          fin_cases i
          · exact hc0
          · change (List.ofFn (fun j : Fin n ↦ if j ∈ S.1 then (0 : Fin 2) else 1)).count 1 = m 1
            omega⟩⟩
      left_inv := fun w ↦ by
        apply Subtype.ext
        apply List.ext_getElem
        · have hlen : w.1.length = n := by
            rw [← sum_letterCountVec_eq_length w.1, w.2.2, Fin.sum_univ_two]
          simp [hlen]
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
          generalize w.1[i]'hi2 = x
          fin_cases x <;> rfl
      right_inv := fun S ↦ by
        apply Subtype.ext
        ext i
        simp }
  let e2 : {S : Finset (Fin n) // S.card = m 0} ≃
      (Finset.powersetCard (m 0) (Finset.univ : Finset (Fin n))) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [mvCoeff_def, Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Formal multivariate generating series `∑ m, (mvCoeff L m : R) X^m` of a formal language `L`
over a semiring `R`. -/
noncomputable def formalMvSeries {α : Type*} [DecidableEq α] (R : Type*) [Semiring R]
    (L : Language α) : MvPowerSeries α R :=
  fun s ↦ (mvCoeff L (fun a ↦ s a) : R)

theorem formalMvSeries_def {α : Type*} [DecidableEq α] (R : Type*) [Semiring R]
    (L : Language α) :
    formalMvSeries R L = fun s ↦ (mvCoeff L (fun a ↦ s a) : R) := rfl

@[simp]
theorem coeff_formalMvSeries {α : Type*} [DecidableEq α] (R : Type*) [CommSemiring R]
    (L : Language α) (s : α →₀ ℕ) :
    MvPowerSeries.coeff s (formalMvSeries R L) = (mvCoeff L (fun a ↦ s a) : R) := rfl

end MultivariateCoefficients

/-! ### 2. Quint Cone Growth Rate, Multivariate Indicatrice, and Growth Exponent -/

section ConeGrowthIndicatrice

/-- Standard `ℓ₁`-norm `∑ i, |x i|` on `ι → ℝ`. -/
def vecL1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i : ι, |x i|

theorem vecL1Norm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    vecL1Norm x = ∑ i : ι, |x i| := rfl

@[simp]
theorem vecL1Norm_zero {ι : Type*} [Fintype ι] :
    vecL1Norm (0 : ι → ℝ) = 0 := by
  simp [vecL1Norm]

theorem vecL1Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem vecL1Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    vecL1Norm (c • x) = |c| * vecL1Norm x := by
  simp [vecL1Norm, abs_mul, Finset.mul_sum]

@[simp]
theorem vecL1Norm_eq_zero_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    vecL1Norm x = 0 ↔ x = 0 := by
  rw [vecL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (x i))]
  simp [funext_iff]

theorem vecL1Norm_pos_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    0 < vecL1Norm x ↔ x ≠ 0 := by
  constructor
  · rintro hx rfl
    simp at hx
  · intro hx
    exact lt_of_le_of_ne (vecL1Norm_nonneg x) (Ne.symm (vecL1Norm_eq_zero_iff.not.mpr hx))

theorem vecL1Norm_of_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    vecL1Norm x = ∑ i : ι, x i := by
  simp [vecL1Norm, fun i ↦ abs_of_nonneg (hx i)]

/-- An open linear cone `C ⊆ ι → ℝ` is an open subset closed under strictly positive scalar
multiplication. -/
def IsOpenCone {ι : Type*} (C : Set (ι → ℝ)) : Prop :=
  IsOpen C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C

theorem isOpenCone_def {ι : Type*} (C : Set (ι → ℝ)) :
    IsOpenCone C = (IsOpen C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) := rfl

theorem isOpenCone_iff {ι : Type*} {C : Set (ι → ℝ)} :
    IsOpenCone C ↔ IsOpen C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C := Iff.rfl

/-- Closed unit-width `ℓ₁`-annular cone slice `{x ∈ C | R ≤ vecL1Norm x ∧ vecL1Norm x ≤ R + 1}`. -/
def coneAnnulusSet {ι : Type*} [Fintype ι] (C : Set (ι → ℝ)) (R : ℝ) : Set (ι → ℝ) :=
  {x ∈ C | R ≤ vecL1Norm x ∧ vecL1Norm x ≤ R + 1}

theorem coneAnnulusSet_def {ι : Type*} [Fintype ι] (C : Set (ι → ℝ)) (R : ℝ) :
    coneAnnulusSet C R = {x ∈ C | R ≤ vecL1Norm x ∧ vecL1Norm x ≤ R + 1} := rfl

@[simp]
theorem mem_coneAnnulusSet_iff {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)} {R : ℝ} {x : ι → ℝ} :
    x ∈ coneAnnulusSet C R ↔ x ∈ C ∧ R ≤ vecL1Norm x ∧ vecL1Norm x ≤ R + 1 := Iff.rfl

/-- The annular cone slice `coneAnnulusSet C R` is measurable whenever `C` is open. -/
theorem measurableSet_coneAnnulusSet {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hC : IsOpen C) (R : ℝ) : MeasurableSet (coneAnnulusSet C R) := by
  have hcont : Continuous (vecL1Norm : (ι → ℝ) → ℝ) := by
    rw [show (vecL1Norm : (ι → ℝ) → ℝ) = fun x ↦ ∑ i : ι, |x i| from funext vecL1Norm_def]
    fun_prop
  have heq : coneAnnulusSet C R = C ∩ ({x | R ≤ vecL1Norm x} ∩ {x | vecL1Norm x ≤ R + 1}) := by
    ext x
    simp [mem_coneAnnulusSet_iff]
  exact heq ▸ hC.measurableSet.inter ((isClosed_le continuous_const hcont).inter
    (isClosed_le hcont continuous_const)).measurableSet

/-- Discrete measure on `ι → ℝ` assigning weight `ENNReal.ofReal (f m)` to each integer lattice
point `fun i ↦ (m i : ℝ)`. -/
noncomputable def mvSeriesMeasure {ι : Type*} (f : (ι → ℕ) → ℝ) : Measure (ι → ℝ) :=
  Measure.sum fun m : ι → ℕ ↦ ENNReal.ofReal (f m) • Measure.dirac (fun i ↦ (m i : ℝ))

theorem mvSeriesMeasure_def {ι : Type*} (f : (ι → ℕ) → ℝ) :
    mvSeriesMeasure f =
      Measure.sum fun m : ι → ℕ ↦ ENNReal.ofReal (f m) • Measure.dirac (fun i ↦ (m i : ℝ)) := rfl

/-- Pointwise evaluation of `mvSeriesMeasure f` on any measurable subset `S ⊆ ι → ℝ`. -/
theorem mvSeriesMeasure_apply {ι : Type*} (f : (ι → ℕ) → ℝ) {S : Set (ι → ℝ)}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    mvSeriesMeasure f S =
      ∑' m : ι → ℕ, if (fun i ↦ (m i : ℝ)) ∈ S then ENNReal.ofReal (f m) else 0 := by
  rw [mvSeriesMeasure_def, Measure.sum_apply _ hS]
  refine tsum_congr fun m ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases hm : (fun i ↦ (m i : ℝ)) ∈ S <;> simp [hm]

/-- Quint's exponential cone growth rate
`limsup_{R → ∞} R⁻¹ * log (mvSeriesMeasure f (coneAnnulusSet C R))` for an open linear cone
`C ⊆ ι → ℝ`. -/
noncomputable def mvConeGrowthRate {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (C : Set (ι → ℝ)) : EReal :=
  Filter.limsup
    (fun R : ℝ ↦ ((R⁻¹ : ℝ) : EReal) * ENNReal.log (mvSeriesMeasure f (coneAnnulusSet C R)))
    atTop

theorem mvConeGrowthRate_def {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (C : Set (ι → ℝ)) :
    mvConeGrowthRate f C = Filter.limsup
      (fun R : ℝ ↦ ((R⁻¹ : ℝ) : EReal) * ENNReal.log (mvSeriesMeasure f (coneAnnulusSet C R)))
      atTop := rfl

/-- Quint's directional multivariate growth indicatrice `ψ_f(r)` for a multi-index coefficient
family `f : (ι → ℕ) → ℝ`: equals `0` at `r = 0` and
`‖r‖₁ * inf_{C ∋ r} mvConeGrowthRate f C` over open linear cones `C` containing `r ≠ 0`. -/
noncomputable def mvGrowthIndicatrice {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (r : ι → ℝ) : EReal := by
  classical
  exact if r = 0 then 0
    else ((vecL1Norm r : ℝ) : EReal) *
      sInf {mvConeGrowthRate f C | (C : Set (ι → ℝ)) (_ : IsOpenCone C) (_ : r ∈ C)}

@[simp]
theorem mvGrowthIndicatrice_zero {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) :
    mvGrowthIndicatrice f 0 = 0 := by
  classical
  simp [mvGrowthIndicatrice]

theorem mvGrowthIndicatrice_of_ne_zero {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) {r : ι → ℝ} (hr : r ≠ 0) :
    mvGrowthIndicatrice f r =
      ((vecL1Norm r : ℝ) : EReal) *
        sInf {mvConeGrowthRate f C | (C : Set (ι → ℝ)) (_ : IsOpenCone C) (_ : r ∈ C)} := by
  classical
  simp [mvGrowthIndicatrice, hr]

/-- Directional multivariate growth exponent `φ_f(r) = exp (mvGrowthIndicatrice f r) ∈ ℝ≥0∞`. -/
noncomputable def mvGrowthExponent {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (r : ι → ℝ) : ℝ≥0∞ :=
  EReal.exp (mvGrowthIndicatrice f r)

theorem mvGrowthExponent_def {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) (r : ι → ℝ) :
    mvGrowthExponent f r = EReal.exp (mvGrowthIndicatrice f r) := rfl

@[simp]
theorem mvGrowthExponent_zero {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) :
    mvGrowthExponent f 0 = 1 := by
  simp [mvGrowthExponent]

/-- Directional multivariate growth indicatrice `ψ_L(r)` of a formal language `L : Language α`. -/
noncomputable def langGrowthIndicatrice {α : Type*} [Fintype α] [DecidableEq α]
    (L : Language α) (r : α → ℝ) : EReal :=
  mvGrowthIndicatrice (mvCoeffReal L) r

theorem langGrowthIndicatrice_def {α : Type*} [Fintype α] [DecidableEq α]
    (L : Language α) (r : α → ℝ) :
    langGrowthIndicatrice L r = mvGrowthIndicatrice (mvCoeffReal L) r := rfl

@[simp]
theorem langGrowthIndicatrice_zero {α : Type*} [Fintype α] [DecidableEq α] (L : Language α) :
    langGrowthIndicatrice L 0 = 0 :=
  mvGrowthIndicatrice_zero _

/-- Directional multivariate growth exponent `φ_L(r) = exp (langGrowthIndicatrice L r)` of a
formal language `L : Language α`. -/
noncomputable def langGrowthExponent {α : Type*} [Fintype α] [DecidableEq α]
    (L : Language α) (r : α → ℝ) : ℝ≥0∞ :=
  mvGrowthExponent (mvCoeffReal L) r

theorem langGrowthExponent_def {α : Type*} [Fintype α] [DecidableEq α]
    (L : Language α) (r : α → ℝ) :
    langGrowthExponent L r = mvGrowthExponent (mvCoeffReal L) r := rfl

@[simp]
theorem langGrowthExponent_zero {α : Type*} [Fintype α] [DecidableEq α] (L : Language α) :
    langGrowthExponent L 0 = 1 :=
  mvGrowthExponent_zero _

/-- Strictly positive orthant `{r : ι → ℝ | ∀ i, 0 < r i}`. -/
def posOrthant (ι : Type*) : Set (ι → ℝ) :=
  {r : ι → ℝ | ∀ i, 0 < r i}

theorem posOrthant_def (ι : Type*) :
    posOrthant ι = {r : ι → ℝ | ∀ i, 0 < r i} := rfl

theorem mem_posOrthant_iff {ι : Type*} {r : ι → ℝ} :
    r ∈ posOrthant ι ↔ ∀ i, 0 < r i := Iff.rfl

/-- The strictly positive orthant `posOrthant ι` is open in the product topology for any finite
index type `ι`. -/
theorem isOpen_posOrthant {ι : Type*} [Finite ι] :
    IsOpen (posOrthant ι) := by
  cases nonempty_fintype ι
  have heq : posOrthant ι = ⋂ i : ι, {r : ι → ℝ | 0 < r i} := by
    ext r
    simp [mem_posOrthant_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- Open interior of the positive-orthant domain `{r ∈ posOrthant ι | 0 ≤ mvGrowthIndicatrice f r}`
where the directional growth indicatrice is nonnegative. -/
noncomputable def nonnegIndicatriceDomain {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) : Set (ι → ℝ) :=
  interior {r ∈ posOrthant ι | 0 ≤ mvGrowthIndicatrice f r}

theorem nonnegIndicatriceDomain_def {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) :
    nonnegIndicatriceDomain f = interior {r ∈ posOrthant ι | 0 ≤ mvGrowthIndicatrice f r} := rfl

theorem isOpen_nonnegIndicatriceDomain {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) :
    IsOpen (nonnegIndicatriceDomain f) :=
  isOpen_interior

theorem nonnegIndicatriceDomain_subset_posOrthant {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) :
    nonnegIndicatriceDomain f ⊆ posOrthant ι :=
  interior_subset.trans fun _ hr ↦ hr.1

theorem nonnegIndicatriceDomain_eq_posOrthant {ι : Type*} [Fintype ι] {f : (ι → ℕ) → ℝ}
    (hnonneg : ∀ r ∈ posOrthant ι, 0 ≤ mvGrowthIndicatrice f r) :
    nonnegIndicatriceDomain f = posOrthant ι := by
  have heq : {r ∈ posOrthant ι | 0 ≤ mvGrowthIndicatrice f r} = posOrthant ι := by
    ext r
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact hnonneg r
  rw [nonnegIndicatriceDomain_def, heq, isOpen_posOrthant.interior_eq]

end ConeGrowthIndicatrice

/-! ### 3. Analytic Directional Growth and Irrational-Direction Neighborhood Asymptotics -/

section AnalyticAndNeighborhood

/-- A multi-index coefficient family `f : (ι → ℕ) → ℝ` has a *real-analytic directional growth
exponent on `U ⊆ ι → ℝ`* if there exists `g : (ι → ℝ) → ℝ` real-analytic on neighborhoods of `U`
(`AnalyticOnNhd ℝ g U`) with `0 < g r` and `mvGrowthExponent f r = ENNReal.ofReal (g r)` for all
`r ∈ U`. -/
def HasAnalyticDirectionalGrowthOn {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (U : Set (ι → ℝ)) : Prop :=
  ∃ g : (ι → ℝ) → ℝ, AnalyticOnNhd ℝ g U ∧
    ∀ r ∈ U, 0 < g r ∧ mvGrowthExponent f r = ENNReal.ofReal (g r)

theorem hasAnalyticDirectionalGrowthOn_def {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (U : Set (ι → ℝ)) :
    HasAnalyticDirectionalGrowthOn f U =
      (∃ g : (ι → ℝ) → ℝ, AnalyticOnNhd ℝ g U ∧
        ∀ r ∈ U, 0 < g r ∧ mvGrowthExponent f r = ENNReal.ofReal (g r)) := rfl

@[simp]
theorem hasAnalyticDirectionalGrowthOn_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℕ) → ℝ} {U : Set (ι → ℝ)} :
    HasAnalyticDirectionalGrowthOn f U ↔
      ∃ g : (ι → ℝ) → ℝ, AnalyticOnNhd ℝ g U ∧
        ∀ r ∈ U, 0 < g r ∧ mvGrowthExponent f r = ENNReal.ofReal (g r) := Iff.rfl

/-- A multi-index coefficient family `f : (ι → ℕ) → ℝ` has a *real-analytic directional growth
exponent* if `HasAnalyticDirectionalGrowthOn f (nonnegIndicatriceDomain f)` holds on the open
interior of `{r ∈ posOrthant ι | 0 ≤ mvGrowthIndicatrice f r}`. -/
def HasAnalyticDirectionalGrowth {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) : Prop :=
  HasAnalyticDirectionalGrowthOn f (nonnegIndicatriceDomain f)

theorem hasAnalyticDirectionalGrowth_def {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) :
    HasAnalyticDirectionalGrowth f =
      HasAnalyticDirectionalGrowthOn f (nonnegIndicatriceDomain f) := rfl

@[simp]
theorem hasAnalyticDirectionalGrowth_iff {ι : Type*} [Fintype ι] {f : (ι → ℕ) → ℝ} :
    HasAnalyticDirectionalGrowth f ↔
      HasAnalyticDirectionalGrowthOn f (nonnegIndicatriceDomain f) := Iff.rfl

/-- A formal language `L : Language α` over a finite alphabet `α` has a *real-analytic
directional growth exponent* if its multivariate coefficient family `mvCoeffReal L` satisfies
`HasAnalyticDirectionalGrowth`. -/
def HasAnalyticGrowthExponent {α : Type*} [Fintype α] [DecidableEq α] (L : Language α) : Prop :=
  HasAnalyticDirectionalGrowth (mvCoeffReal L)

theorem hasAnalyticGrowthExponent_def {α : Type*} [Fintype α] [DecidableEq α] (L : Language α) :
    HasAnalyticGrowthExponent L = HasAnalyticDirectionalGrowth (mvCoeffReal L) := rfl

@[simp]
theorem hasAnalyticGrowthExponent_iff {α : Type*} [Fintype α] [DecidableEq α]
    {L : Language α} :
    L.HasAnalyticGrowthExponent ↔ HasAnalyticDirectionalGrowth (mvCoeffReal L) := Iff.rfl

theorem hasAnalyticDirectionalGrowth_iff_of_nonneg {ι : Type*} [Fintype ι]
    {f : (ι → ℕ) → ℝ} (hnonneg : ∀ r ∈ posOrthant ι, 0 ≤ mvGrowthIndicatrice f r) :
    HasAnalyticDirectionalGrowth f ↔ HasAnalyticDirectionalGrowthOn f (posOrthant ι) := by
  rw [hasAnalyticDirectionalGrowth_iff, nonnegIndicatriceDomain_eq_posOrthant hnonneg]

theorem hasAnalyticGrowthExponent_iff_on_posOrthant {α : Type*} [Fintype α] [DecidableEq α]
    {L : Language α} (hnonneg : ∀ r ∈ posOrthant α, 0 ≤ langGrowthIndicatrice L r) :
    L.HasAnalyticGrowthExponent ↔ HasAnalyticDirectionalGrowthOn (mvCoeffReal L) (posOrthant α) :=
  hasAnalyticDirectionalGrowth_iff_of_nonneg hnonneg

/-- Restriction of `HasAnalyticDirectionalGrowthOn` to any subset `V ⊆ U`. -/
theorem HasAnalyticDirectionalGrowthOn.mono {ι : Type*} [Fintype ι]
    {f : (ι → ℕ) → ℝ} {U V : Set (ι → ℝ)} (hVU : V ⊆ U)
    (hU : HasAnalyticDirectionalGrowthOn f U) :
    HasAnalyticDirectionalGrowthOn f V := by
  rcases hU with ⟨g, hg, hval⟩
  exact ⟨g, hg.mono hVU, fun r hr ↦ hval r (hVU hr)⟩

/-- Real-analyticity of the directional growth exponent `φ_f` on `U` implies real-analyticity of
the growth indicatrice `ψ_f = log φ_f` on `U`. -/
theorem HasAnalyticDirectionalGrowthOn.exists_analyticOnNhd_indicatrice {ι : Type*} [Fintype ι]
    {f : (ι → ℕ) → ℝ} {U : Set (ι → ℝ)} (hU : HasAnalyticDirectionalGrowthOn f U) :
    ∃ h : (ι → ℝ) → ℝ, AnalyticOnNhd ℝ h U ∧
      ∀ r ∈ U, mvGrowthIndicatrice f r = (h r : EReal) := by
  rcases hU with ⟨g, hg, hval⟩
  refine ⟨fun r ↦ Real.log (g r), fun r hr ↦ (analyticAt_log (hval r hr).1).comp (hg r hr),
    fun r hr ↦ ?_⟩
  rcases hval r hr with ⟨hg_pos, hexp⟩
  have hlog := congrArg ENNReal.log hexp
  rw [mvGrowthExponent_def, EReal.log_exp, ENNReal.log_ofReal_of_pos hg_pos] at hlog
  exact hlog

/-- Real-analyticity of the directional growth exponent on `U` implies `ContDiffOn ℝ n` smoothness
for every smoothness order `n : WithTop ℕ∞`. -/
theorem HasAnalyticDirectionalGrowthOn.exists_contDiffOn {ι : Type*} [Fintype ι]
    {f : (ι → ℕ) → ℝ} {U : Set (ι → ℝ)} (hU : HasAnalyticDirectionalGrowthOn f U)
    (n : WithTop ℕ∞) :
    ∃ g : (ι → ℝ) → ℝ, ContDiffOn ℝ n g U ∧
      ∀ r ∈ U, 0 < g r ∧ mvGrowthExponent f r = ENNReal.ofReal (g r) := by
  rcases hU with ⟨g, hg, hval⟩
  exact ⟨g, hg.contDiffOn_of_completeSpace, hval⟩

/-- Real-analyticity of `mvGrowthExponent f` on `U` implies continuity of
`r ↦ (mvGrowthExponent f r).toReal` on `U`. -/
theorem HasAnalyticDirectionalGrowthOn.continuousOn_toReal {ι : Type*} [Fintype ι]
    {f : (ι → ℕ) → ℝ} {U : Set (ι → ℝ)} (hU : HasAnalyticDirectionalGrowthOn f U) :
    ContinuousOn (fun r ↦ (mvGrowthExponent f r).toReal) U := by
  rcases hU with ⟨g, hg, hval⟩
  refine hg.continuousOn.congr fun r hr ↦ ?_
  rcases hval r hr with ⟨hg_pos, hexp⟩
  rw [hexp, ENNReal.toReal_ofReal hg_pos.le]

/-- Precomposing a real-analytic directional growth exponent on `U` with a real-analytic
parameterization `γ : E → (ι → ℝ)` mapping an open set `s` into `U` yields a real-analytic
function on `s`. -/
theorem HasAnalyticDirectionalGrowthOn.analyticOnNhd_comp {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℕ) → ℝ} {U : Set (ι → ℝ)} {s : Set E}
    {γ : E → (ι → ℝ)} (hs : IsOpen s) (hU : HasAnalyticDirectionalGrowthOn f U)
    (hγ : AnalyticOnNhd ℝ γ s) (hmaps : Set.MapsTo γ s U) :
    AnalyticOnNhd ℝ (fun t ↦ (mvGrowthExponent f (γ t)).toReal) s := by
  rcases hU with ⟨g, hg, hval⟩
  refine (hg.comp hγ hmaps).congr hs fun t ht ↦ ?_
  rcases hval (γ t) (hmaps ht) with ⟨hg_pos, hexp⟩
  simp only [Function.comp_apply, hexp, ENNReal.toReal_ofReal hg_pos.le]

/-- Precomposing a real-analytic directional growth exponent on `U` with a real-analytic
parameterization `γ : E → (ι → ℝ)` mapping `s` into `U` yields a `ContDiffOn ℝ n` function on `s`
for every `n : WithTop ℕ∞`. -/
theorem HasAnalyticDirectionalGrowthOn.contDiffOn_comp {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℕ) → ℝ} {U : Set (ι → ℝ)} {s : Set E}
    {γ : E → (ι → ℝ)} (hU : HasAnalyticDirectionalGrowthOn f U)
    (hγ : AnalyticOnNhd ℝ γ s) (hmaps : Set.MapsTo γ s U) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun t ↦ (mvGrowthExponent f (γ t)).toReal) s := by
  rcases hU with ⟨g, hg, hval⟩
  refine (hg.comp hγ hmaps).contDiffOn_of_completeSpace.congr fun t ht ↦ ?_
  rcases hval (γ t) (hmaps ht) with ⟨hg_pos, hexp⟩
  simp only [Function.comp_apply, hexp, ENNReal.toReal_ofReal hg_pos.le]

/-- A direction vector `r : ι → ℝ` is *rational* if some strictly positive scalar multiple `t • r`
has all rational coordinates. -/
def IsRationalDirection {ι : Type*} (r : ι → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i : ι, ∃ q : ℚ, t * r i = (q : ℝ)

theorem isRationalDirection_def {ι : Type*} (r : ι → ℝ) :
    IsRationalDirection r = (∃ t : ℝ, 0 < t ∧ ∀ i : ι, ∃ q : ℚ, t * r i = (q : ℝ)) := rfl

@[simp]
theorem isRationalDirection_iff {ι : Type*} {r : ι → ℝ} :
    IsRationalDirection r ↔ ∃ t : ℝ, 0 < t ∧ ∀ i : ι, ∃ q : ℚ, t * r i = (q : ℝ) := Iff.rfl

/-- Every strictly positive vector in dimension `1` (`Fin 1 → ℝ`) is a rational direction. -/
theorem isRationalDirection_fin1 {r : Fin 1 → ℝ} (hr : 0 < r 0) :
    IsRationalDirection r := by
  refine ⟨(r 0)⁻¹, inv_pos.mpr hr, fun i ↦ ?_⟩
  fin_cases i
  exact ⟨1, by simp [inv_mul_cancel₀ hr.ne']⟩

/-- The vector `![1, √2] : Fin 2 → ℝ` is not a rational direction. -/
theorem not_isRationalDirection_one_sqrt_two :
    ¬ IsRationalDirection (![1, √2] : Fin 2 → ℝ) := by
  rintro ⟨t, ht, hq⟩
  rcases hq 0 with ⟨q₀, hq₀⟩
  rcases hq 1 with ⟨q₁, hq₁⟩
  simp only [Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hq₀ hq₁
  have hq₀_ne : (q₀ : ℝ) ≠ 0 := by
    rw [← hq₀]
    exact ht.ne'
  have hq₀_q : q₀ ≠ 0 := Rat.cast_ne_zero.mp hq₀_ne
  let q : ℚ := q₁ / q₀
  have hq_real : (q : ℝ) = √2 := by
    rw [Rat.cast_div, ← hq₀, ← hq₁, mul_div_cancel_left₀ _ ht.ne']
  have hq_sq : q ^ 2 = 2 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hq_real, Real.sq_sqrt zero_le_two]
  have hsq_z : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℝ)
    have hq_nd : (q.num : ℝ) = √2 * (q.den : ℝ) := by
      have h1 : ((q.num : ℚ) : ℝ) / ((q.den : ℚ) : ℝ) = (q : ℝ) := by
        exact_mod_cast Rat.num_div_den q
      rw [hq_real] at h1
      exact (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp h1
    push_cast
    rw [hq_nd, mul_pow, Real.sq_sqrt zero_le_two]
  have hsq_n : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    zify
    simpa [sq_abs] using hsq_z
  have hdvd_num : 2 ∣ q.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hsq_n⟩
  rcases hdvd_num with ⟨k, hk⟩
  have hsq_den : q.den ^ 2 = 2 * k ^ 2 := by
    have : 2 * (2 * k ^ 2) = 2 * q.den ^ 2 := by
      calc
        2 * (2 * k ^ 2) = (2 * k) ^ 2 := by ring
        _ = q.num.natAbs ^ 2 := by rw [← hk]
        _ = 2 * q.den ^ 2 := hsq_n
    omega
  have hdvd_den : 2 ∣ q.den :=
    Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hsq_den⟩
  have hg : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  rw [q.reduced] at hg
  omega

/-- Finite set of multi-indices `m : ι → ℕ` within closed `ℓ₁`-distance `δ` of `n • r`. -/
noncomputable def neighborhoodFinset {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (n : ℕ) (δ : ℝ) : Finset (ι → ℕ) := by
  classical
  let B : ℕ := Nat.ceil ((n : ℝ) * vecL1Norm r + max δ 0) + 1
  exact (Fintype.piFinset fun _ : ι ↦ Finset.range B).filter fun m ↦
    vecL1Norm ((fun i ↦ (m i : ℝ)) - (n : ℝ) • r) ≤ δ

@[simp]
theorem mem_neighborhoodFinset_iff {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {n : ℕ} {δ : ℝ} {m : ι → ℕ} :
    m ∈ neighborhoodFinset r n δ ↔ vecL1Norm ((fun i ↦ (m i : ℝ)) - (n : ℝ) • r) ≤ δ := by
  classical
  dsimp only [neighborhoodFinset]
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hdist
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have habs : |(m i : ℝ) - (n : ℝ) * r i| ≤ vecL1Norm ((fun j ↦ (m j : ℝ)) - (n : ℝ) • r) := by
    rw [vecL1Norm_def]
    exact Finset.single_le_sum (f := fun j ↦ |(m j : ℝ) - (n : ℝ) * r j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hri : |r i| ≤ vecL1Norm r := by
    rw [vecL1Norm_def]
    exact Finset.single_le_sum (f := fun j ↦ |r j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hm_le : (m i : ℝ) ≤ (n : ℝ) * vecL1Norm r + max δ 0 := by
    have h1 := (le_abs_self ((m i : ℝ) - (n : ℝ) * r i)).trans (habs.trans hdist)
    have h2 : (n : ℝ) * r i ≤ (n : ℝ) * vecL1Norm r :=
      mul_le_mul_of_nonneg_left ((le_abs_self (r i)).trans hri) (Nat.cast_nonneg n)
    linarith [le_max_left δ 0]
  exact Nat.lt_succ_of_le (Nat.cast_le.mp (hm_le.trans (Nat.le_ceil _)))

theorem neighborhoodFinset_mono {ι : Type*} [Fintype ι] (r : ι → ℝ) (n : ℕ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) :
    neighborhoodFinset r n δ₁ ⊆ neighborhoodFinset r n δ₂ := fun _ hm ↦
  mem_neighborhoodFinset_iff.mpr ((mem_neighborhoodFinset_iff.mp hm).trans hδ)

/-- Uniform-in-`n` cardinality bound
`(neighborhoodFinset r n δ).card ≤ (2 * ⌈δ⌉₊ + 3) ^ Fintype.card ι`. -/
theorem card_neighborhoodFinset_le {ι : Type*} [Fintype ι] (r : ι → ℝ) (n : ℕ) (δ : ℝ) :
    (neighborhoodFinset r n δ).card ≤ (2 * Nat.ceil δ + 3) ^ Fintype.card ι := by
  classical
  let box : Finset (ι → ℕ) := Fintype.piFinset fun i : ι ↦
    Finset.Icc (Nat.floor ((n : ℝ) * r i - δ)) (Nat.ceil ((n : ℝ) * r i + δ))
  have hsub : neighborhoodFinset r n δ ⊆ box := by
    intro m hm
    rw [mem_neighborhoodFinset_iff] at hm
    rw [Fintype.mem_piFinset]
    intro i
    have habs : |(m i : ℝ) - (n : ℝ) * r i| ≤ δ := by
      have hsingle : |(m i : ℝ) - (n : ℝ) * r i| ≤
          vecL1Norm ((fun j ↦ (m j : ℝ)) - (n : ℝ) • r) := by
        rw [vecL1Norm_def]
        exact Finset.single_le_sum (f := fun j ↦ |(m j : ℝ) - (n : ℝ) * r j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact hsingle.trans hm
    rcases abs_sub_le_iff.mp habs with ⟨h1, h2⟩
    rw [Finset.mem_Icc]
    refine ⟨?_, Nat.cast_le.mp
      ((by linarith : (m i : ℝ) ≤ (n : ℝ) * r i + δ).trans (Nat.le_ceil _))⟩
    by_cases hneg : (n : ℝ) * r i - δ < 0
    · rw [Nat.floor_of_nonpos hneg.le]
      exact Nat.zero_le _
    · push Not at hneg
      exact Nat.cast_le.mp ((Nat.floor_le hneg).trans (by linarith))
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  have hcoord : ∀ i : ι,
      (Finset.Icc (Nat.floor ((n : ℝ) * r i - δ)) (Nat.ceil ((n : ℝ) * r i + δ))).card ≤
        2 * Nat.ceil δ + 3 := fun i ↦ by
    rw [Nat.card_Icc]
    set x : ℝ := (n : ℝ) * r i
    have hceil : (Nat.ceil (x + δ) : ℝ) ≤ max 0 (x + δ) + 1 := by
      by_cases h : x + δ ≤ 0
      · rw [Nat.ceil_eq_zero.mpr h, max_eq_left h]
        norm_num
      · push Not at h
        rw [max_eq_right h.le]
        exact (Nat.ceil_lt_add_one h.le).le
    have hfloor : max 0 (x - δ) - 1 ≤ (Nat.floor (x - δ) : ℝ) := by
      by_cases h : x - δ < 0
      · rw [Nat.floor_of_nonpos h.le, max_eq_left h.le]
        norm_num
      · push Not at h
        rw [max_eq_right h]
        exact (Nat.sub_one_lt_floor (x - δ)).le
    have hmax : max 0 (x + δ) - max 0 (x - δ) ≤ 2 * (Nat.ceil δ : ℝ) := by
      have h1 : max 0 (x + δ) ≤ max 0 (x - δ) + 2 * max δ 0 :=
        max_le (by positivity) (by linarith [le_max_right (0 : ℝ) (x - δ), le_max_left δ 0])
      have h2 : max δ 0 ≤ (Nat.ceil δ : ℝ) := max_le (Nat.le_ceil δ) (Nat.cast_nonneg _)
      linarith
    have hlt : (Nat.ceil (x + δ) : ℝ) <
        ((Nat.floor (x - δ) + (2 * Nat.ceil δ + 3) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : Nat.ceil (x + δ) < Nat.floor (x - δ) + (2 * Nat.ceil δ + 3) :=
      Nat.cast_lt.mp hlt
    omega
  exact (Finset.prod_le_prod fun i _ ↦ hcoord i).trans_eq (by simp)

/-- Sum of coefficients `f m` over all multi-indices `m : ι → ℕ` within `ℓ₁`-distance `δ` of
`n • r`. -/
noncomputable def neighborhoodCoeffSum {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (r : ι → ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ m ∈ neighborhoodFinset r n δ, f m

theorem neighborhoodCoeffSum_def {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (r : ι → ℝ) (n : ℕ) (δ : ℝ) :
    neighborhoodCoeffSum f r n δ = ∑ m ∈ neighborhoodFinset r n δ, f m := rfl

theorem neighborhoodCoeffSum_nonneg {ι : Type*} [Fintype ι] {f : (ι → ℕ) → ℝ}
    (hf : ∀ m, 0 ≤ f m) (r : ι → ℝ) (n : ℕ) (δ : ℝ) :
    0 ≤ neighborhoodCoeffSum f r n δ :=
  Finset.sum_nonneg fun m _ ↦ hf m

theorem neighborhoodCoeffSum_mono_radius {ι : Type*} [Fintype ι] {f : (ι → ℕ) → ℝ}
    (hf : ∀ m, 0 ≤ f m) (r : ι → ℝ) (n : ℕ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    neighborhoodCoeffSum f r n δ₁ ≤ neighborhoodCoeffSum f r n δ₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (neighborhoodFinset_mono r n hδ) fun m _ _ ↦ hf m

/-- A multi-index coefficient family `f : (ι → ℕ) → ℝ` satisfies the *irrational-direction
bounded-neighborhood asymptotic on `U ⊆ ι → ℝ`* if for every non-rational direction `r ∈ U`,
the growth indicatrice `mvGrowthIndicatrice f r` is finite (`(y : EReal)`) and for every
sufficiently large radius `δ ≥ δ₀`, the bounded-neighborhood sum `neighborhoodCoeffSum f r n δ`
has exact asymptotic order `exp (n * y) * n ^ ((1 - |ι|) / 2)`. -/
def HasIrrationalNeighborhoodAsymptoticOn {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (U : Set (ι → ℝ)) : Prop :=
  ∀ r ∈ U, ¬ IsRationalDirection r →
    ∃ y : ℝ, mvGrowthIndicatrice f r = (y : EReal) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ₀ ≤ δ →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            c₁ * Real.exp ((n : ℝ) * y) *
                (n : ℝ) ^ ((1 - (Fintype.card ι : ℝ)) / 2) ≤
              neighborhoodCoeffSum f r n δ ∧
            neighborhoodCoeffSum f r n δ ≤
              c₂ * Real.exp ((n : ℝ) * y) *
                (n : ℝ) ^ ((1 - (Fintype.card ι : ℝ)) / 2)

theorem hasIrrationalNeighborhoodAsymptoticOn_def {ι : Type*} [Fintype ι]
    (f : (ι → ℕ) → ℝ) (U : Set (ι → ℝ)) :
    HasIrrationalNeighborhoodAsymptoticOn f U =
      (∀ r ∈ U, ¬ IsRationalDirection r →
        ∃ y : ℝ, mvGrowthIndicatrice f r = (y : EReal) ∧
          ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ₀ ≤ δ →
            ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
              ∀ᶠ n : ℕ in Filter.atTop,
                c₁ * Real.exp ((n : ℝ) * y) *
                    (n : ℝ) ^ ((1 - (Fintype.card ι : ℝ)) / 2) ≤
                  neighborhoodCoeffSum f r n δ ∧
                neighborhoodCoeffSum f r n δ ≤
                  c₂ * Real.exp ((n : ℝ) * y) *
                    (n : ℝ) ^ ((1 - (Fintype.card ι : ℝ)) / 2)) := rfl

@[simp]
theorem hasIrrationalNeighborhoodAsymptoticOn_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℕ) → ℝ} {U : Set (ι → ℝ)} :
    HasIrrationalNeighborhoodAsymptoticOn f U ↔
      ∀ r ∈ U, ¬ IsRationalDirection r →
        ∃ y : ℝ, mvGrowthIndicatrice f r = (y : EReal) ∧
          ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ₀ ≤ δ →
            ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
              ∀ᶠ n : ℕ in Filter.atTop,
                c₁ * Real.exp ((n : ℝ) * y) *
                    (n : ℝ) ^ ((1 - (Fintype.card ι : ℝ)) / 2) ≤
                  neighborhoodCoeffSum f r n δ ∧
                neighborhoodCoeffSum f r n δ ≤
                  c₂ * Real.exp ((n : ℝ) * y) *
                    (n : ℝ) ^ ((1 - (Fintype.card ι : ℝ)) / 2) := Iff.rfl

/-- A multi-index coefficient family `f : (ι → ℕ) → ℝ` satisfies the *irrational-direction
bounded-neighborhood asymptotic* if `HasIrrationalNeighborhoodAsymptoticOn f` holds on
`nonnegIndicatriceDomain f`. -/
def HasDirectionalNeighborhoodAsymptotic {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) : Prop :=
  HasIrrationalNeighborhoodAsymptoticOn f (nonnegIndicatriceDomain f)

theorem hasDirectionalNeighborhoodAsymptotic_def {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ) :
    HasDirectionalNeighborhoodAsymptotic f =
      HasIrrationalNeighborhoodAsymptoticOn f (nonnegIndicatriceDomain f) := rfl

@[simp]
theorem hasDirectionalNeighborhoodAsymptotic_iff {ι : Type*} [Fintype ι] {f : (ι → ℕ) → ℝ} :
    HasDirectionalNeighborhoodAsymptotic f ↔
      HasIrrationalNeighborhoodAsymptoticOn f (nonnegIndicatriceDomain f) := Iff.rfl

/-- A formal language `L : Language α` satisfies the *irrational-direction bounded-neighborhood
asymptotic* if its multivariate coefficient family `mvCoeffReal L` satisfies
`HasDirectionalNeighborhoodAsymptotic`. -/
def HasIrrationalNeighborhoodAsymptotic {α : Type*} [Fintype α] [DecidableEq α]
    (L : Language α) : Prop :=
  HasDirectionalNeighborhoodAsymptotic (mvCoeffReal L)

theorem hasIrrationalNeighborhoodAsymptotic_def {α : Type*} [Fintype α] [DecidableEq α]
    (L : Language α) :
    HasIrrationalNeighborhoodAsymptotic L =
      HasDirectionalNeighborhoodAsymptotic (mvCoeffReal L) := rfl

@[simp]
theorem hasIrrationalNeighborhoodAsymptotic_iff {α : Type*} [Fintype α] [DecidableEq α]
    {L : Language α} :
    L.HasIrrationalNeighborhoodAsymptotic ↔
      HasDirectionalNeighborhoodAsymptotic (mvCoeffReal L) := Iff.rfl

end AnalyticAndNeighborhood

/-! ### 4. Singleton-Alphabet and Empty-Language Witnesses under Standard Lean Axioms -/

section SingletonAndEmptyWitnesses

private lemma limsup_le_coe_of_eventually_le_tendsto {u : ℝ → EReal} {g : ℝ → ℝ} {c : ℝ}
    (hgu : ∀ᶠ R in atTop, u R ≤ (g R : EReal)) (hg : Tendsto g atTop (𝓝 c)) :
    Filter.limsup u atTop ≤ (c : EReal) := by
  rw [Filter.limsup_le_iff]
  intro y hy
  induction y using EReal.rec with
  | bot => exact absurd hy not_lt_bot
  | top =>
    filter_upwards [hgu] with R hRu
    exact hRu.trans_lt (EReal.coe_lt_top (g R))
  | coe r =>
    have hcr : c < r := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [hgu, (tendsto_order.mp hg).2 r hcr] with R hRu hgr
    exact hRu.trans_lt (EReal.coe_lt_coe_iff.mpr hgr)

private lemma coe_le_limsup_of_eventually_le_tendsto {u : ℝ → EReal} {g : ℝ → ℝ} {c : ℝ}
    (hgu : ∀ᶠ R in atTop, (g R : EReal) ≤ u R) (hg : Tendsto g atTop (𝓝 c)) :
    (c : EReal) ≤ Filter.limsup u atTop := by
  rw [Filter.le_limsup_iff]
  intro y hy
  induction y using EReal.rec with
  | bot =>
    refine hgu.frequently.mono fun R hRu ↦ ?_
    exact (EReal.bot_lt_coe (g R)).trans_le hRu
  | top => exact absurd hy not_top_lt
  | coe r =>
    have hrc : r < c := EReal.coe_lt_coe_iff.mp hy
    refine ((tendsto_order.mp hg).1 r hrc).and hgu |>.frequently.mono ?_
    rintro R ⟨hgr, hRu⟩
    exact (EReal.coe_lt_coe_iff.mpr hgr).trans_le hRu

private lemma tendsto_inv_mul_log_natCast_add_const (c : ℝ) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * Real.log (R + c)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa [Real.rpow_neg_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hshift : Tendsto (fun R : ℝ ↦ R + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_id
  have hratio : Tendsto (fun R : ℝ ↦ (R + c) / R) atTop (𝓝 1) := by
    have hinv : Tendsto (fun R : ℝ ↦ c * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0))
    refine (by simpa using tendsto_const_nhds.add hinv :
      Tendsto (fun R : ℝ ↦ (1 : ℝ) + c * R⁻¹) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne']
  have hprod := (hlog.comp hshift).mul hratio
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRc_pos : 0 < R + c := by linarith [le_max_right (0 : ℝ) (-c)]
  simp only [Function.comp_apply]
  field_simp [hR_pos.ne', hRc_pos.ne']

/-- For the full language `⊤` over a singleton alphabet `[Unique α]`, the directional growth
indicatrice vanishes identically on `posOrthant α`. -/
theorem langGrowthIndicatrice_top_unique {α : Type*} [Unique α] [DecidableEq α]
    {r : α → ℝ} (hr : r ∈ posOrthant α) :
    langGrowthIndicatrice (⊤ : Language α) r = 0 := by
  classical
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    have := hr default
    simp [h0] at this
  rw [langGrowthIndicatrice_def, mvGrowthIndicatrice_of_ne_zero _ hr_ne]
  suffices hsInf :
      sInf {mvConeGrowthRate (mvCoeffReal (⊤ : Language α)) C |
        (C : Set (α → ℝ)) (_ : IsOpenCone C) (_ : r ∈ C)} = 0 by
    rw [hsInf, mul_zero]
  have hrate_cone : ∀ C : Set (α → ℝ), IsOpenCone C → r ∈ C →
      mvConeGrowthRate (mvCoeffReal (⊤ : Language α)) C = 0 := by
    intro C hC hrC
    have hupper : mvConeGrowthRate (mvCoeffReal (⊤ : Language α)) C ≤ 0 := by
      rw [mvConeGrowthRate_def]
      refine limsup_le_coe_of_eventually_le_tendsto ?_ (tendsto_inv_mul_log_natCast_add_const 3)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      have hmeas_le : mvSeriesMeasure (mvCoeffReal (⊤ : Language α)) (coneAnnulusSet C R) ≤
          ENNReal.ofReal (R + 3) := by
        rw [mvSeriesMeasure_apply _ (measurableSet_coneAnnulusSet hC.1 R)]
        let finS : Finset (α → ℕ) :=
          (Finset.range (Nat.ceil (R + 1) + 1)).image fun k : ℕ ↦ fun _ : α ↦ k
        have htsum : (∑' m : α → ℕ, if (fun i ↦ (m i : ℝ)) ∈ coneAnnulusSet C R then
            ENNReal.ofReal (mvCoeffReal (⊤ : Language α) m) else 0) =
            ∑ m ∈ finS, if (fun i ↦ (m i : ℝ)) ∈ coneAnnulusSet C R then
              ENNReal.ofReal (mvCoeffReal (⊤ : Language α) m) else 0 := by
          refine tsum_eq_sum fun m hm ↦ ?_
          split_ifs with hmem
          · exfalso
            apply hm
            rw [Finset.mem_image]
            refine ⟨m default, Finset.mem_range.mpr ?_, funext fun a ↦ by rw [Unique.eq_default a]⟩
            have hle := hmem.2.2
            rw [vecL1Norm_def, Fintype.sum_unique, abs_of_nonneg (Nat.cast_nonneg _)] at hle
            exact Nat.lt_succ_of_le (Nat.cast_le.mp (hle.trans (Nat.le_ceil _)))
          · rfl
        rw [htsum]
        have hterm_le : ∀ m ∈ finS,
            (if (fun i ↦ (m i : ℝ)) ∈ coneAnnulusSet C R then
              ENNReal.ofReal (mvCoeffReal (⊤ : Language α) m) else 0) ≤ 1 := by
          intro m _
          split_ifs
          · simp [mvCoeffReal_def, mvCoeff_top_unique]
          · exact zero_le_one
        refine (Finset.sum_le_card_nsmul finS _ 1 hterm_le).trans ?_
        rw [nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard : finS.card ≤ Nat.ceil (R + 1) + 1 :=
          Finset.card_image_le.trans_eq (Finset.card_range _)
        have hceil : (Nat.ceil (R + 1) : ℝ) < (R + 1) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        have hcast : (finS.card : ℝ) ≤ (Nat.ceil (R + 1) : ℝ) + 1 := by
          exact_mod_cast hcard
        linarith
      have h1 := ENNReal.log_monotone hmeas_le
      rw [ENNReal.log_ofReal_of_pos (by linarith)] at h1
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (inv_nonneg.mpr hR_pos.le))
    have hlower : 0 ≤ mvConeGrowthRate (mvCoeffReal (⊤ : Language α)) C := by
      rw [mvConeGrowthRate_def]
      refine coe_le_limsup_of_eventually_le_tendsto ?_ tendsto_const_nhds
      have hr0_pos : 0 < r default := hr default
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      let k : ℕ := Nat.ceil R
      have hk_pos : 0 < k := Nat.ceil_pos.mpr hR_pos
      let m : α → ℕ := fun _ ↦ k
      have hm_eq : (fun i : α ↦ (m i : ℝ)) = ((k : ℝ) / r default) • r := by
        ext a
        rw [Unique.eq_default a]
        simp [m, div_mul_cancel₀ _ hr0_pos.ne']
      have hm_cone : (fun i : α ↦ (m i : ℝ)) ∈ C := by
        rw [hm_eq]
        exact hC.2 r hrC ((k : ℝ) / r default) (div_pos (Nat.cast_pos.mpr hk_pos) hr0_pos)
      have hm_norm : vecL1Norm (fun i : α ↦ (m i : ℝ)) = (k : ℝ) := by
        rw [vecL1Norm_def, Fintype.sum_unique]
        simp [m]
      have hm_ann : (fun i : α ↦ (m i : ℝ)) ∈ coneAnnulusSet C R :=
        ⟨hm_cone, hm_norm ▸ Nat.le_ceil R, hm_norm ▸ (Nat.ceil_lt_add_one hR_pos.le).le⟩
      have hmeas_ge : (1 : ℝ≥0∞) ≤
          mvSeriesMeasure (mvCoeffReal (⊤ : Language α)) (coneAnnulusSet C R) := by
        rw [mvSeriesMeasure_apply _ (measurableSet_coneAnnulusSet hC.1 R)]
        refine le_trans ?_ (le_tsum (fun m' : α → ℕ ↦
          if (fun i ↦ (m' i : ℝ)) ∈ coneAnnulusSet C R then
            ENNReal.ofReal (mvCoeffReal (⊤ : Language α) m') else 0) m)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_ann h]
        simp [mvCoeffReal_def, mvCoeff_top_unique]
      have hlog := ENNReal.log_monotone hmeas_ge
      rw [ENNReal.log_one] at hlog
      exact mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr hR_pos.le)) hlog
    exact le_antisymm hupper hlower
  refine le_antisymm ?_ (le_sInf ?_)
  · refine sInf_le ⟨posOrthant α, ⟨isOpen_posOrthant, fun x hx t ht a ↦ mul_pos ht (hx a)⟩,
      hr, hrate_cone _ ⟨isOpen_posOrthant, fun x hx t ht a ↦ mul_pos ht (hx a)⟩ hr⟩
  · rintro _ ⟨C, hC, hrC, rfl⟩
    exact (hrate_cone C hC hrC).ge

/-- For the full language `⊤` over a singleton alphabet `[Unique α]`, the directional growth
exponent equals `1` on `posOrthant α`. -/
theorem langGrowthExponent_top_unique {α : Type*} [Unique α] [DecidableEq α]
    {r : α → ℝ} (hr : r ∈ posOrthant α) :
    langGrowthExponent (⊤ : Language α) r = 1 := by
  rw [langGrowthExponent_def, mvGrowthExponent_def, ← langGrowthIndicatrice_def,
    langGrowthIndicatrice_top_unique hr, EReal.exp_zero]

/-- Witness under standard Lean axioms: the full language `⊤` over any singleton alphabet
`[Unique α]` has a real-analytic directional growth exponent. -/
theorem hasAnalyticGrowthExponent_top_unique {α : Type*} [Unique α] [DecidableEq α] :
    (⊤ : Language α).HasAnalyticGrowthExponent := by
  rw [hasAnalyticGrowthExponent_iff_on_posOrthant
    fun r hr ↦ (langGrowthIndicatrice_top_unique hr).ge]
  refine ⟨fun _ ↦ 1, analyticOnNhd_const, fun r hr ↦ ⟨zero_lt_one, ?_⟩⟩
  rw [ENNReal.ofReal_one, ← langGrowthExponent_def, langGrowthExponent_top_unique hr]

/-- Witness under standard Lean axioms: the full language `⊤` over a singleton alphabet
`[Unique α]` satisfies the irrational-direction bounded-neighborhood asymptotic. -/
theorem hasIrrationalNeighborhoodAsymptotic_top_unique {α : Type*} [Unique α] [DecidableEq α] :
    (⊤ : Language α).HasIrrationalNeighborhoodAsymptotic := by
  intro r hr hnotrat
  exfalso
  apply hnotrat
  refine ⟨(r default)⁻¹, inv_pos.mpr (nonnegIndicatriceDomain_subset_posOrthant _ hr default),
    fun a ↦ ?_⟩
  rw [Unique.eq_default a]
  exact ⟨1, by simp [inv_mul_cancel₀ (nonnegIndicatriceDomain_subset_posOrthant _ hr default).ne']⟩

/-- Negative non-vacuity witness: the empty language `0 : Language (Fin 2)` fails
`HasIrrationalNeighborhoodAsymptoticOn` on `posOrthant (Fin 2)`. -/
theorem not_hasIrrationalNeighborhoodAsymptoticOn_zero_fin2 :
    ¬ HasIrrationalNeighborhoodAsymptoticOn (mvCoeffReal (0 : Language (Fin 2)))
      (posOrthant (Fin 2)) := by
  intro h
  have hr : (![1, √2] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> simp
  rcases h (![1, √2] : Fin 2 → ℝ) hr not_isRationalDirection_one_sqrt_two with
    ⟨y, _, δ₀, _, hrest⟩
  rcases hrest δ₀ le_rfl with ⟨c₁, _, hc₁, _, hev⟩
  rcases (Filter.eventually_atTop.mp hev) with ⟨N, hN⟩
  have h1 := (hN (max N 1) (le_max_left _ _)).1
  have hzero : neighborhoodCoeffSum (mvCoeffReal (0 : Language (Fin 2)))
      (![1, √2] : Fin 2 → ℝ) (max N 1) δ₀ = 0 := by
    rw [neighborhoodCoeffSum_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    change mvCoeffReal (⊥ : Language (Fin 2)) m = 0
    simp [mvCoeffReal_def]
  rw [hzero] at h1
  have hpos : 0 < c₁ * Real.exp (((max N 1 : ℕ) : ℝ) * y) *
      ((max N 1 : ℕ) : ℝ) ^ ((1 - (Fintype.card (Fin 2) : ℝ)) / 2) := by
    have hn : 0 < ((max N 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right N 1))
    exact mul_pos (mul_pos hc₁ (Real.exp_pos _)) (Real.rpow_pos_of_pos hn _)
  linarith

end SingletonAndEmptyWitnesses

end Language
