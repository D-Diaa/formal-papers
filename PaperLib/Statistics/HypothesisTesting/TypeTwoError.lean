module

public import PaperLib.Probability.Decision.NeymanPearson

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Optimal Type II Error for Level-$\alpha$ Hypothesis Tests

Optimal randomized and deterministic Type II error probabilities (`minTypeIIError`,
`minDetTypeIIError`) for testing the $n$-fold product null $P^{\otimes n}$ against the
$n$-fold product alternative $Q^{\otimes n}$ at significance level $\alpha$:
- `[0, 1]` bounds, level-monotonicity, exact $n = 0$ and $P = Q$ values, and deterministic
  domination (`minTypeIIError_le_minDetTypeIIError`).
- Neyman–Pearson attainment (`exists_isMostPowerfulTest_minTypeIIError`) and strict positivity under
  absolute continuity `P ≪ Q` for $\alpha \in [0, 1)$ (`minTypeIIError_pos_of_ac`).
- Concrete `Bool` witnesses illustrating both positive Type II error under `P ≪ Q` and
  finite-sample zeroing in the singular point-mass regime.

## Main declarations

- `ProbabilityTheory.minTypeIIError`, `ProbabilityTheory.minTypeIIError_def`,
  `ProbabilityTheory.minTypeIIError_nonneg`, `ProbabilityTheory.minTypeIIError_le_one`,
  `ProbabilityTheory.minTypeIIError_le_testPower`, `ProbabilityTheory.le_minTypeIIError`,
  `ProbabilityTheory.minTypeIIError_antitone_alpha`, `ProbabilityTheory.minTypeIIError_le_of_le`,
  `ProbabilityTheory.minTypeIIError_of_one_le`, `ProbabilityTheory.minTypeIIError_zero_n`,
  `ProbabilityTheory.minTypeIIError_self`,
  `ProbabilityTheory.testPower_one_sub_eq_minTypeIIError_of_isMostPowerfulTest`,
  `ProbabilityTheory.exists_isMostPowerfulTest_minTypeIIError`,
  `ProbabilityTheory.minTypeIIError_pos_of_ac`.
- `ProbabilityTheory.minDetTypeIIError`, `ProbabilityTheory.minDetTypeIIError_def`,
  `ProbabilityTheory.minDetTypeIIError_eq_sInf_measureReal`,
  `ProbabilityTheory.minDetTypeIIError_nonneg`, `ProbabilityTheory.minDetTypeIIError_le_one`,
  `ProbabilityTheory.minDetTypeIIError_le_measureReal`,
  `ProbabilityTheory.minDetTypeIIError_of_one_le`,
  `ProbabilityTheory.minTypeIIError_le_minDetTypeIIError`.
- `ProbabilityTheory.exists_minTypeIIError_pos_bool`,
  `ProbabilityTheory.minTypeIIError_dirac_bool_witness`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Private helpers for randomized and indicator tests -/

section Helpers

private lemma isRandomizedTest_one_sub {Ω : Type*} [MeasurableSpace Ω] {φ : Ω → ℝ}
    (hφ : IsRandomizedTest φ) : IsRandomizedTest (fun x ↦ 1 - φ x) :=
  (isRandomizedTest_iff).2 ⟨measurable_const.sub hφ.measurable,
    fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), sub_le_self 1 (hφ.nonneg x)⟩⟩

private lemma testPower_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ : IsRandomizedTest φ) :
    testPower (fun x ↦ 1 - φ x) μ = 1 - testPower φ μ := by
  rw [testPower_def, testPower_def, integral_sub (integrable_const 1) (hφ.integrable μ),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma one_sub_compl_indicator_one {Ω : Type*} (A : Set Ω) :
    (fun x ↦ 1 - Aᶜ.indicator (1 : Ω → ℝ) x) = A.indicator 1 := by
  ext x; by_cases hx : x ∈ A <;> simp [hx]

end Helpers

/-! ### Optimal Type II error for randomized and deterministic level-`α` tests -/

section MinTypeIIError

variable {X : Type*} [MeasurableSpace X]

/-- The infimal Type II error probability over all randomized tests of level `α` for testing the
$n$-fold product $P^{\otimes n}$ (null) against $Q^{\otimes n}$ (alternative). -/
noncomputable def minTypeIIError (P Q : Measure X) (α : ℝ) (n : ℕ) : ℝ :=
  sInf { testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) |
    (φ : (Fin n → X) → ℝ) (_ : IsRandomizedTest φ)
    (_ : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) }

/-- Definitional unfolding of `ProbabilityTheory.minTypeIIError`. -/
lemma minTypeIIError_def (P Q : Measure X) (α : ℝ) (n : ℕ) :
    minTypeIIError P Q α n =
      sInf { testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) |
        (φ : (Fin n → X) → ℝ) (_ : IsRandomizedTest φ)
        (_ : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) } := by rfl

private lemma minTypeIIError_eq_zero_of_lt_zero (P Q : Measure X) {α : ℝ} (hα : α < 0)
    (n : ℕ) : minTypeIIError P Q α n = 0 := by
  have hempty : { testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) |
      (φ : (Fin n → X) → ℝ) (_ : IsRandomizedTest φ)
      (_ : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) } = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨φ, hφ, hle, _⟩; linarith [hφ.testPower_nonneg (Measure.pi fun _ : Fin n ↦ P)]
  rw [minTypeIIError_def, hempty, Real.sInf_empty]

private lemma bddBelow_minTypeIIError (P Q : Measure X) (α : ℝ) (n : ℕ) :
    BddBelow { testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) |
      (φ : (Fin n → X) → ℝ) (_ : IsRandomizedTest φ)
      (_ : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) } :=
  ⟨0, fun _ ⟨_, hφ, _, h⟩ ↦ h ▸ (isRandomizedTest_one_sub hφ).testPower_nonneg _⟩

/-- The optimal Type II error is always nonnegative. -/
theorem minTypeIIError_nonneg (P Q : Measure X) (α : ℝ) (n : ℕ) :
    0 ≤ minTypeIIError P Q α n :=
  minTypeIIError_def P Q α n ▸
    Real.sInf_nonneg fun _ ⟨_, hφ, _, h⟩ ↦ h ▸ (isRandomizedTest_one_sub hφ).testPower_nonneg _

/-- Under a probability alternative `Q`, the optimal Type II error is at most `1`. -/
theorem minTypeIIError_le_one (P Q : Measure X) [IsProbabilityMeasure Q] (α : ℝ) (n : ℕ) :
    minTypeIIError P Q α n ≤ 1 := by
  by_cases hα : 0 ≤ α
  · exact (minTypeIIError_def P Q α n).symm ▸ csInf_le (bddBelow_minTypeIIError P Q α n)
      ⟨fun _ ↦ 0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
        by simp [testPower_const, hα], by simp [testPower_const, probReal_univ]⟩
  · rw [minTypeIIError_eq_zero_of_lt_zero P Q (not_le.1 hα) n]; exact zero_le_one

/-- Every level-`α` randomized test upper-bounds `minTypeIIError P Q α n` by its Type II error. -/
theorem minTypeIIError_le_testPower {P Q : Measure X} (α : ℝ) {n : ℕ}
    {φ : (Fin n → X) → ℝ} (hφ : IsRandomizedTest φ)
    (hsize : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) :
    minTypeIIError P Q α n ≤ testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) :=
  (minTypeIIError_def P Q α n).symm ▸ csInf_le (bddBelow_minTypeIIError P Q α n) ⟨φ, hφ, hsize, rfl⟩

/-- Uniform lower bound on the Type II error of all level-`α` tests (`0 ≤ α`) lower-bounds
`minTypeIIError P Q α n`. -/
theorem le_minTypeIIError {P Q : Measure X} {α : ℝ} (hα : 0 ≤ α) {n : ℕ} {c : ℝ}
    (hc : ∀ φ : (Fin n → X) → ℝ, IsRandomizedTest φ →
      testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α →
      c ≤ testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q)) :
    c ≤ minTypeIIError P Q α n :=
  (minTypeIIError_def P Q α n).symm ▸ le_csInf
    ⟨testPower (fun _ ↦ 1) (Measure.pi fun _ : Fin n ↦ Q),
      ⟨fun _ ↦ 0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
        by simp [testPower_const, hα], by simp⟩⟩ fun _ ⟨φ, hφ, hle, h⟩ ↦ h ▸ hc φ hφ hle

/-- Optimal Type II error is antitone in the significance level `α` on `[0, ∞)`. -/
theorem minTypeIIError_antitone_alpha (P Q : Measure X) (n : ℕ) :
    AntitoneOn (fun α ↦ minTypeIIError P Q α n) (Ici (0 : ℝ)) :=
  fun _ hα₁ α₂ _ hle ↦ le_minTypeIIError hα₁ fun _ hφ h1 ↦
    minTypeIIError_le_testPower α₂ hφ (h1.trans hle)

/-- Monotonicity of `minTypeIIError` in the significance level (`0 ≤ α₁ ≤ α₂`). -/
theorem minTypeIIError_le_of_le (P Q : Measure X) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁)
    (hα : α₁ ≤ α₂) (n : ℕ) : minTypeIIError P Q α₂ n ≤ minTypeIIError P Q α₁ n :=
  minTypeIIError_antitone_alpha P Q n hα₁ (hα₁.trans hα) hα

/-- When `1 ≤ α`, the constant-`1` test achieves zero Type II error under a probability null. -/
@[simp, grind =]
theorem minTypeIIError_of_one_le (P Q : Measure X) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 1 ≤ α) (n : ℕ) : minTypeIIError P Q α n = 0 :=
  le_antisymm ((minTypeIIError_le_testPower (Q := Q) α
    (isRandomizedTest_const ⟨zero_le_one, le_rfl⟩) (by simpa [testPower_const, probReal_univ] using
      hα)).trans_eq (by simp [testPower_const])) (minTypeIIError_nonneg P Q α n)

/-- On zero observations (`n = 0`), the optimal Type II error at level `α ∈ [0, 1]` is `1 - α`. -/
@[simp]
theorem minTypeIIError_zero_n (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : minTypeIIError P Q α 0 = 1 - α := by
  refine le_antisymm ?_ (le_minTypeIIError hα.1 fun φ _ hsize ↦ ?_)
  · simpa [testPower_const, probReal_univ] using minTypeIIError_le_testPower (Q := Q) α
      (isRandomizedTest_const (X := Fin 0 → X) hα) (by simp [testPower_const, probReal_univ])
  · have hconst_eq : φ = fun _ ↦ φ Fin.elim0 :=
      funext fun x ↦ congrArg φ (funext fun i ↦ Fin.elim0 i)
    rw [hconst_eq, testPower_const, probReal_univ, mul_one] at hsize
    rw [show (fun x : Fin 0 → X ↦ 1 - φ x) = fun _ ↦ 1 - φ Fin.elim0 from
      funext fun _ ↦ by rw [hconst_eq], testPower_const, probReal_univ, mul_one]; linarith

/-- Testing a probability measure against itself at level `α ∈ [0, 1]` yields `1 - α`. -/
@[simp]
theorem minTypeIIError_self (P : Measure X) [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (n : ℕ) : minTypeIIError P P α n = 1 - α := by
  refine le_antisymm ?_ (le_minTypeIIError hα.1 fun φ hφ hsize ↦ ?_)
  · simpa [testPower_const, probReal_univ] using minTypeIIError_le_testPower (Q := P) α
      (isRandomizedTest_const (X := Fin n → X) hα) (by simp [testPower_const, probReal_univ])
  · rw [testPower_one_sub _ hφ]; linarith

/-- Any most powerful level-`α` test (`0 ≤ α`) attains `minTypeIIError P Q α n`. -/
theorem testPower_one_sub_eq_minTypeIIError_of_isMostPowerfulTest {P Q : Measure X}
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 0 ≤ α) {n : ℕ} {φStar : (Fin n → X) → ℝ}
    (hmp : IsMostPowerfulTest (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin n ↦ Q) α φStar) :
    testPower (fun x ↦ 1 - φStar x) (Measure.pi fun _ : Fin n ↦ Q) =
      minTypeIIError P Q α n := by
  obtain ⟨hφStar, hle, hopt⟩ := (isMostPowerfulTest_iff).1 hmp
  refine le_antisymm (le_minTypeIIError hα fun φ hφ hsize ↦ ?_)
    (minTypeIIError_le_testPower α hφStar hle)
  rw [testPower_one_sub _ hφStar, testPower_one_sub _ hφ]; linarith [hopt φ hφ hsize]

/-- Existence and attainment of `minTypeIIError P Q α n` by an exact-size Neyman–Pearson most
powerful test for every `α ∈ [0, 1]`. -/
theorem exists_isMostPowerfulTest_minTypeIIError (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ φStar : (Fin n → X) → ℝ,
      IsMostPowerfulTest (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) α φStar ∧
        testPower φStar (Measure.pi fun _ : Fin n ↦ P) = α ∧
        testPower (fun x ↦ 1 - φStar x) (Measure.pi fun _ : Fin n ↦ Q) =
          minTypeIIError P Q α n := by
  obtain ⟨φStar, hmp, heq⟩ := exists_isMostPowerfulTest_and_testPower_eq
    (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) hα
  exact ⟨φStar, hmp, heq, testPower_one_sub_eq_minTypeIIError_of_isMostPowerfulTest hα.1 hmp⟩

/-- Under absolute continuity `P ≪ Q`, the optimal Type II error at any level `0 ≤ α < 1` is
strictly positive for every sample size `n`. -/
theorem minTypeIIError_pos_of_ac {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    0 < minTypeIIError P Q α n := by
  obtain ⟨φStar, hmp, hP, hQ⟩ := exists_isMostPowerfulTest_minTypeIIError P Q ⟨hα0, hα1.le⟩ n
  rw [← hQ]
  have hψ := isRandomizedTest_one_sub (isMostPowerfulTest_iff.1 hmp).1
  refine lt_of_le_of_ne (hψ.testPower_nonneg _) fun hzero ↦ ?_
  rw [testPower_def] at hzero
  have haeQ := (integral_eq_zero_iff_of_nonneg hψ.nonneg (hψ.integrable _)).1 hzero.symm
  have haeP := (Measure.AbsolutelyContinuous.pi (fun _ : Fin n ↦ hPQ)).ae_le haeQ
  have hpowP : testPower (fun x ↦ 1 - φStar x) (Measure.pi fun _ : Fin n ↦ P) = 0 := by
    rw [testPower_def, integral_congr_ae haeP]; simp only [Pi.zero_apply, integral_zero]
  rw [testPower_one_sub _ (isMostPowerfulTest_iff.1 hmp).1, hP] at hpowP; linarith

/-- The infimal Type II error probability over all deterministic (non-randomized indicator) tests
`φ = Aᶜ.indicator 1` of level `α` for testing $P^{\otimes n}$ against $Q^{\otimes n}$. -/
noncomputable def minDetTypeIIError (P Q : Measure X) (α : ℝ) (n : ℕ) : ℝ :=
  sInf { testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) |
    (φ : (Fin n → X) → ℝ)
    (_ : ∃ A : Set (Fin n → X), MeasurableSet A ∧ φ = Aᶜ.indicator 1)
    (_ : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) }

/-- Definitional unfolding of `ProbabilityTheory.minDetTypeIIError`. -/
lemma minDetTypeIIError_def (P Q : Measure X) (α : ℝ) (n : ℕ) :
    minDetTypeIIError P Q α n =
      sInf { testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) |
        (φ : (Fin n → X) → ℝ)
        (_ : ∃ A : Set (Fin n → X), MeasurableSet A ∧ φ = Aᶜ.indicator 1)
        (_ : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) } := by rfl

/-- Acceptance-region formulation of `ProbabilityTheory.minDetTypeIIError` via `Measure.real`. -/
theorem minDetTypeIIError_eq_sInf_measureReal (P Q : Measure X) (α : ℝ) (n : ℕ) :
    minDetTypeIIError P Q α n =
      sInf { (Measure.pi fun _ : Fin n ↦ Q).real A |
        (A : Set (Fin n → X)) (_ : MeasurableSet A)
        (_ : (Measure.pi fun _ : Fin n ↦ P).real Aᶜ ≤ α) } := by
  rw [minDetTypeIIError_def]; congr 1; ext y
  exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hle, h⟩ ↦ ⟨A, hA, by rwa [testPower_indicator_one hA.compl] at hle,
      by rw [← h, one_sub_compl_indicator_one, testPower_indicator_one hA]⟩,
    fun ⟨A, hA, hle, h⟩ ↦ ⟨Aᶜ.indicator 1, ⟨A, hA, rfl⟩, by rwa [testPower_indicator_one hA.compl],
      by rw [← h, one_sub_compl_indicator_one, testPower_indicator_one hA]⟩⟩

private lemma bddBelow_minDetTypeIIError (P Q : Measure X) (α : ℝ) (n : ℕ) :
    BddBelow { (Measure.pi fun _ : Fin n ↦ Q).real A |
      (A : Set (Fin n → X)) (_ : MeasurableSet A)
      (_ : (Measure.pi fun _ : Fin n ↦ P).real Aᶜ ≤ α) } :=
  ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ measureReal_nonneg⟩

/-- The deterministic optimal Type II error is always nonnegative. -/
theorem minDetTypeIIError_nonneg (P Q : Measure X) (α : ℝ) (n : ℕ) :
    0 ≤ minDetTypeIIError P Q α n :=
  minDetTypeIIError_eq_sInf_measureReal P Q α n ▸
    Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ ↦ h ▸ measureReal_nonneg

/-- Under a probability alternative `Q`, the deterministic optimal Type II error is at most `1`. -/
theorem minDetTypeIIError_le_one (P Q : Measure X) [IsProbabilityMeasure Q] (α : ℝ) (n : ℕ) :
    minDetTypeIIError P Q α n ≤ 1 := by
  rw [minDetTypeIIError_eq_sInf_measureReal]
  by_cases hα : 0 ≤ α
  · exact csInf_le (bddBelow_minDetTypeIIError P Q α n)
      ⟨Set.univ, MeasurableSet.univ, by simpa using hα, by simp [probReal_univ]⟩
  · have hempty : { (Measure.pi fun _ : Fin n ↦ Q).real A | (A : Set (Fin n → X))
        (_ : MeasurableSet A) (_ : (Measure.pi fun _ : Fin n ↦ P).real Aᶜ ≤ α) } = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨A, _, hle, _⟩
      linarith [measureReal_nonneg (μ := Measure.pi fun _ : Fin n ↦ P) (s := Aᶜ)]
    rw [hempty, Real.sInf_empty]; exact zero_le_one

/-- Every measurable acceptance region `A` with Type I error at most `α` upper-bounds
`minDetTypeIIError P Q α n` by `(Measure.pi fun _ ↦ Q).real A`. -/
theorem minDetTypeIIError_le_measureReal {P Q : Measure X} (α : ℝ) {n : ℕ}
    {A : Set (Fin n → X)} (hA : MeasurableSet A)
    (hsize : (Measure.pi fun _ : Fin n ↦ P).real Aᶜ ≤ α) :
    minDetTypeIIError P Q α n ≤ (Measure.pi fun _ : Fin n ↦ Q).real A :=
  (minDetTypeIIError_eq_sInf_measureReal P Q α n).symm ▸
    csInf_le (bddBelow_minDetTypeIIError P Q α n) ⟨A, hA, hsize, rfl⟩

/-- When `1 ≤ α`, the empty acceptance region achieves zero deterministic Type II error. -/
@[simp, grind =]
theorem minDetTypeIIError_of_one_le (P Q : Measure X) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 1 ≤ α) (n : ℕ) : minDetTypeIIError P Q α n = 0 :=
  le_antisymm (minDetTypeIIError_le_measureReal (Q := Q) α MeasurableSet.empty
    (by simpa [probReal_univ] using hα) |>.trans_eq (by simp))
    (minDetTypeIIError_nonneg P Q α n)

/-- Randomized testing has optimal Type II error no larger than deterministic testing. -/
theorem minTypeIIError_le_minDetTypeIIError (P Q : Measure X) (α : ℝ) (n : ℕ) :
    minTypeIIError P Q α n ≤ minDetTypeIIError P Q α n := by
  by_cases hα : 0 ≤ α
  · rw [minTypeIIError_def, minDetTypeIIError_def]
    refine csInf_le_csInf (bddBelow_minTypeIIError P Q α n)
      ⟨testPower (fun _ ↦ 1) (Measure.pi fun _ : Fin n ↦ Q),
        ⟨(∅ : Set (Fin n → X)).indicator 1, ⟨Set.univ, MeasurableSet.univ, by simp⟩,
          by simp [testPower_const, hα], by simp⟩⟩ ?_
    rintro _ ⟨_, ⟨A, hA, rfl⟩, hle, rfl⟩
    exact ⟨Aᶜ.indicator 1, isRandomizedTest_indicator_one hA.compl, hle, rfl⟩
  · rw [minTypeIIError_eq_zero_of_lt_zero P Q (not_le.1 hα) n]
    exact minDetTypeIIError_nonneg P Q α n

end MinTypeIIError

/-! ### Concrete `Bool` witnesses for optimal Type II error -/

section Witnesses

/-- Positive witness on `Bool`: testing `Measure.dirac true` against the symmetric coin
`(2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)` at level `α = 1 / 2` and `n = 1`
yields strictly positive `minTypeIIError` bounded above by `minDetTypeIIError ≤ 1 / 2`. -/
theorem exists_minTypeIIError_pos_bool :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧
      0 < minTypeIIError P Q (1 / 2) 1 ∧
      minTypeIIError P Q (1 / 2) 1 ≤ minDetTypeIIError P Q (1 / 2) 1 ∧
      minDetTypeIIError P Q (1 / 2) 1 ≤ 1 / 2 := by
  let P : Measure Bool := Measure.dirac true
  let Q : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hQprob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, smul_apply, add_apply, smul_eq_mul, measure_univ]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hPQ : P ≪ Q := Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ by
    have h0 : Measure.dirac true s + Measure.dirac false s = 0 := by
      simpa [Q] using hQs
    exact (add_eq_zero.1 h0).1
  let A : Set (Fin 1 → Bool) := {x | x 0 = true}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hP_A : (Measure.pi fun _ : Fin 1 ↦ P).real Aᶜ = 0 := by
    have heq : Aᶜ = Set.univ.pi (fun _ : Fin 1 ↦ ({false} : Set Bool)) := by
      ext x; simp [A, Fin.forall_fin_one]
    rw [measureReal_def, heq, Measure.pi_pi]
    simp [P]
  have hQ_A : (Measure.pi fun _ : Fin 1 ↦ Q).real A = 1 / 2 := by
    have heq : A = Set.univ.pi (fun _ : Fin 1 ↦ ({true} : Set Bool)) := by
      ext x; simp [A, Fin.forall_fin_one]
    rw [measureReal_def, heq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one]
    simp [Q, ENNReal.toReal_inv]
  refine ⟨P, Q, inferInstance, hQprob, hPQ,
    minTypeIIError_pos_of_ac hPQ (by norm_num) (by norm_num) 1,
    minTypeIIError_le_minDetTypeIIError P Q (1 / 2) 1, ?_⟩
  exact (minDetTypeIIError_le_measureReal (1 / 2) hA (by linarith [hP_A])).trans_eq hQ_A

/-- Singular point-mass witness on `Bool`: testing `Measure.dirac true` against
`Measure.dirac false` yields zero optimal Type II error for all `α ≥ 0` and `n ≥ 1`, while
returning `1 - α` at `n = 0` for `α ∈ [0, 1]`. -/
theorem minTypeIIError_dirac_bool_witness :
    ¬ (Measure.dirac true ≪ Measure.dirac false) ∧
      (∀ α : ℝ, 0 ≤ α → ∀ n : ℕ, 1 ≤ n →
        minDetTypeIIError (Measure.dirac true) (Measure.dirac false) α n = 0 ∧
        minTypeIIError (Measure.dirac true) (Measure.dirac false) α n = 0) ∧
      (∀ α ∈ Icc (0 : ℝ) 1,
        minTypeIIError (Measure.dirac true) (Measure.dirac false) α 0 = 1 - α) := by
  refine ⟨fun hac ↦ by
      have h0 : Measure.dirac true ({true} : Set Bool) = 0 := hac (by simp)
      simp at h0,
    fun α hα n hn ↦ ?_,
    fun α hα ↦ minTypeIIError_zero_n (Measure.dirac true) (Measure.dirac false) hα⟩
  let A : Set (Fin n → Bool) := {x | x ⟨0, hn⟩ = true}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hP_A : (Measure.pi fun _ : Fin n ↦ Measure.dirac true).real Aᶜ = 0 := by
    have hsub : Aᶜ ⊆ (fun x : Fin n → Bool ↦ x ⟨0, hn⟩) ⁻¹' {false} := by
      intro x hx; simp [A] at hx; simpa using hx
    rw [measureReal_def, measure_mono_null hsub, ENNReal.toReal_zero]
    rw [(measurePreserving_eval (fun _ : Fin n ↦ Measure.dirac true) ⟨0, hn⟩).measure_preimage
      (measurableSet_singleton false).nullMeasurableSet]
    simp
  have hQ_A : (Measure.pi fun _ : Fin n ↦ Measure.dirac false).real A = 0 := by
    rw [measureReal_def, show A = (fun x : Fin n → Bool ↦ x ⟨0, hn⟩) ⁻¹' {true} by ext x; simp [A],
      (measurePreserving_eval (fun _ : Fin n ↦ Measure.dirac false) ⟨0, hn⟩).measure_preimage
        (measurableSet_singleton true).nullMeasurableSet]
    simp
  have hdet : minDetTypeIIError (Measure.dirac true) (Measure.dirac false) α n = 0 :=
    le_antisymm ((minDetTypeIIError_le_measureReal α hA (hP_A ▸ hα)).trans_eq hQ_A)
      (minDetTypeIIError_nonneg _ _ _ _)
  exact ⟨hdet, le_antisymm ((minTypeIIError_le_minDetTypeIIError _ _ _ _).trans_eq hdet)
    (minTypeIIError_nonneg _ _ _ _)⟩

end Witnesses

end ProbabilityTheory
