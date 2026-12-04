module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proper Scoring Rules and Bayes Acts

General decision-theoretic foundations for negatively oriented scoring rules and Bayes acts in `ℝ`
and `EReal`, proving the equivalence between minimizing expected loss under a Bayes-optimal act
and properness of the induced scoring rule
(`ProbabilityTheory.isProperScoringRuleReal_of_isBayesAct`,
`ProbabilityTheory.isBayesAct_of_isProperScoringRuleReal`, and extended-real counterparts).

## Main declarations

- `ProbabilityTheory.IsBayesAct`, `ProbabilityTheory.integral_le_of_isBayesAct`: Bayes-act
  optimality for real-valued loss functions `ℓ : D → X → ℝ`.
- `ProbabilityTheory.expectedScoreReal`, `ProbabilityTheory.IsProperScoringRuleReal`,
  `ProbabilityTheory.IsStrictlyProperScoringRuleReal`,
  `ProbabilityTheory.isStrictlyProperScoringRuleReal_iff_lt`: expected score, propriety, and
  strict propriety for real scoring rules.
- `ProbabilityTheory.isProperScoringRuleReal_of_isBayesAct`,
  `ProbabilityTheory.isBayesAct_of_isProperScoringRuleReal`: Bayes-act / scoring-rule
  correspondence in `ℝ`.
- `ProbabilityTheory.expectedScoreEReal`, `ProbabilityTheory.expectedScoreEReal_of_nonneg`,
  `ProbabilityTheory.expectedScoreEReal_of_real_integrable`: extended-real expected score via
  positive- and negative-part Lebesgue integrals.
- `ProbabilityTheory.IsProperScoringRuleEReal`,
  `ProbabilityTheory.IsStrictlyProperScoringRuleEReal`,
  `ProbabilityTheory.expectedLossEReal`, `ProbabilityTheory.IsBayesActEReal`,
  `ProbabilityTheory.isProperScoringRuleEReal_of_isBayesAct`,
  `ProbabilityTheory.isBayesActEReal_of_isProperScoringRuleEReal`: extended-real propriety and
  Bayes-act correspondence.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Bayes Acts and Finite Real Scoring Rules -/

section RealScoring

variable {X D : Type*} [MeasurableSpace X]

/-- `d` is a *Bayes act* for loss `ℓ : D → X → ℝ` under `P` if it minimizes `∫ x, ℓ · x ∂P`. -/
def IsBayesAct (ℓ : D → X → ℝ) (P : Measure X) (d : D) : Prop :=
  ∀ d', ∫ x, ℓ d x ∂P ≤ ∫ x, ℓ d' x ∂P

/-- Unfolding formula for `ProbabilityTheory.IsBayesAct`. -/
lemma isBayesAct_def (ℓ : D → X → ℝ) (P : Measure X) (d : D) :
    IsBayesAct ℓ P d = ∀ d', ∫ x, ℓ d x ∂P ≤ ∫ x, ℓ d' x ∂P := rfl

/-- Characterization of `ProbabilityTheory.IsBayesAct`. -/
@[simp, grind =] lemma isBayesAct_iff (ℓ : D → X → ℝ) (P : Measure X) (d : D) :
    IsBayesAct ℓ P d ↔ ∀ d', ∫ x, ℓ d x ∂P ≤ ∫ x, ℓ d' x ∂P := Iff.rfl

/-- Bayes-act optimality bound: if `IsBayesAct ρ P dρ`, then `dρ` beats any `dℓ` under `ρ`. -/
theorem integral_le_of_isBayesAct {ρ : D → X → ℝ} {P : Measure X} {dρ : D}
    (hρ : IsBayesAct ρ P dρ) (dℓ : D) : ∫ x, ρ dρ x ∂P ≤ ∫ x, ρ dℓ x ∂P := hρ dℓ

/-- Expected real score `∫ x, S P x ∂Q` of forecast `P` against true measure `Q`. -/
noncomputable def expectedScoreReal (S : Measure X → X → ℝ) (P Q : Measure X) : ℝ :=
  ∫ x, S P x ∂Q

/-- Unfolding formula for `ProbabilityTheory.expectedScoreReal`. -/
lemma expectedScoreReal_def (S : Measure X → X → ℝ) (P Q : Measure X) :
    expectedScoreReal S P Q = ∫ x, S P x ∂Q := rfl

/-- Expected real score against the zero measure vanishes. -/
@[simp, grind =] lemma expectedScoreReal_zero_right (S : Measure X → X → ℝ) (P : Measure X) :
    expectedScoreReal S P 0 = 0 := by simp [expectedScoreReal_def]

/-- Expected real score of the zero scoring rule vanishes. -/
@[simp, grind =] lemma expectedScoreReal_zero_left (P Q : Measure X) :
    expectedScoreReal (fun _ _ ↦ 0) P Q = 0 := by simp [expectedScoreReal_def]

/-- A real scoring rule `S` is *proper* on `ℳ` if truth-telling minimizes expected score. -/
def IsProperScoringRuleReal (ℳ : Set (Measure X)) (S : Measure X → X → ℝ) : Prop :=
  ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreReal S Q Q ≤ expectedScoreReal S P Q

/-- Unfolding formula for `ProbabilityTheory.IsProperScoringRuleReal`. -/
lemma isProperScoringRuleReal_def (ℳ : Set (Measure X)) (S : Measure X → X → ℝ) :
    IsProperScoringRuleReal ℳ S =
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreReal S Q Q ≤ expectedScoreReal S P Q := rfl

/-- Characterization of `ProbabilityTheory.IsProperScoringRuleReal`. -/
@[simp, grind =] lemma isProperScoringRuleReal_iff (ℳ : Set (Measure X))
    (S : Measure X → X → ℝ) : IsProperScoringRuleReal ℳ S ↔
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreReal S Q Q ≤ expectedScoreReal S P Q := Iff.rfl

/-- `S` is *strictly proper* on `ℳ` if it is proper and `Q` is the unique minimizer in `ℳ`. -/
def IsStrictlyProperScoringRuleReal (ℳ : Set (Measure X)) (S : Measure X → X → ℝ) : Prop :=
  IsProperScoringRuleReal ℳ S ∧
    ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreReal S P Q = expectedScoreReal S Q Q → P = Q

/-- Unfolding formula for `ProbabilityTheory.IsStrictlyProperScoringRuleReal`. -/
lemma isStrictlyProperScoringRuleReal_def (ℳ : Set (Measure X)) (S : Measure X → X → ℝ) :
    IsStrictlyProperScoringRuleReal ℳ S = (IsProperScoringRuleReal ℳ S ∧
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreReal S P Q = expectedScoreReal S Q Q → P = Q) := rfl

/-- Characterization of `ProbabilityTheory.IsStrictlyProperScoringRuleReal`. -/
@[simp, grind =] lemma isStrictlyProperScoringRuleReal_iff (ℳ : Set (Measure X))
    (S : Measure X → X → ℝ) : IsStrictlyProperScoringRuleReal ℳ S ↔ IsProperScoringRuleReal ℳ S ∧
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreReal S P Q = expectedScoreReal S Q Q → P = Q := Iff.rfl

/-- Strict inequality under a strictly proper real scoring rule for distinct forecasts. -/
lemma IsStrictlyProperScoringRuleReal.lt_of_ne {ℳ : Set (Measure X)} {S : Measure X → X → ℝ}
    (hS : IsStrictlyProperScoringRuleReal ℳ S) {P Q : Measure X}
    (hP : P ∈ ℳ) (hQ : Q ∈ ℳ) (hne : P ≠ Q) :
    expectedScoreReal S Q Q < expectedScoreReal S P Q :=
  lt_of_le_of_ne (hS.1 P hP Q hQ) fun h ↦ hne (hS.2 P hP Q hQ h.symm)

/-- Strict properness characterization via strict inequality for distinct forecasts in `ℳ`. -/
theorem isStrictlyProperScoringRuleReal_iff_lt (ℳ : Set (Measure X)) (S : Measure X → X → ℝ) :
    IsStrictlyProperScoringRuleReal ℳ S ↔
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, P ≠ Q → expectedScoreReal S Q Q < expectedScoreReal S P Q := by
  refine ⟨fun hS _ hP _ hQ hne ↦ hS.lt_of_ne hP hQ hne, fun hlt ↦ ⟨fun P hP Q hQ ↦ ?_, ?_⟩⟩
  · by_cases hPQ : P = Q <;> [rw [hPQ]; exact (hlt P hP Q hQ hPQ).le]
  · intro P hP Q hQ heq; by_contra hPQ; exact (hlt P hP Q hQ hPQ).ne' heq

/-- Any Bayes-act selector `d : Measure X → D` for `ρ : D → X → ℝ` yields a proper rule on `ℳ`. -/
theorem isProperScoringRuleReal_of_isBayesAct {ℳ : Set (Measure X)} (ρ : D → X → ℝ)
    (d : Measure X → D) (hd : ∀ P ∈ ℳ, IsBayesAct ρ P (d P)) :
    IsProperScoringRuleReal ℳ (fun P x ↦ ρ (d P) x) := fun P _ Q hQ ↦ hd Q hQ (d P)

/-- Every proper real scoring rule `S` on `ℳ` makes `Q` a Bayes act on `{P // P ∈ ℳ}`. -/
theorem isBayesAct_of_isProperScoringRuleReal {ℳ : Set (Measure X)} {S : Measure X → X → ℝ}
    (hS : IsProperScoringRuleReal ℳ S) (Q : {P : Measure X // P ∈ ℳ}) :
    IsBayesAct (fun d : {P : Measure X // P ∈ ℳ} ↦ fun x ↦ S d.1 x) Q.1 Q :=
  fun P ↦ hS P.1 P.2 Q.1 Q.2

end RealScoring

/-! ### Extended-Real Scoring Rules -/

section ERealScoring

variable {X D : Type*} [MeasurableSpace X]

/-- Extended-real expected score of forecast `P` under true measure `Q`. -/
noncomputable def expectedScoreEReal (S : Measure X → X → EReal) (P Q : Measure X) : EReal :=
  ((∫⁻ x, (S P x).toENNReal ∂Q : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-S P x).toENNReal ∂Q : ℝ≥0∞) : EReal)

/-- Unfolding formula for `ProbabilityTheory.expectedScoreEReal`. -/
lemma expectedScoreEReal_def (S : Measure X → X → EReal) (P Q : Measure X) :
    expectedScoreEReal S P Q = ((∫⁻ x, (S P x).toENNReal ∂Q : ℝ≥0∞) : EReal) -
      ((∫⁻ x, (-S P x).toENNReal ∂Q : ℝ≥0∞) : EReal) := rfl

/-- Extended-real expected score against the zero measure vanishes. -/
@[simp, grind =] lemma expectedScoreEReal_zero_right (S : Measure X → X → EReal) (P : Measure X) :
    expectedScoreEReal S P 0 = 0 := by simp [expectedScoreEReal_def]

/-- Extended-real expected score of the zero scoring rule vanishes. -/
@[simp, grind =] lemma expectedScoreEReal_zero_left (P Q : Measure X) :
    expectedScoreEReal (fun _ _ ↦ 0) P Q = 0 := by simp [expectedScoreEReal_def]

/-- For a nonnegative scoring rule `0 ≤ S P x`, `expectedScoreEReal S P Q` is the single Lebesgue
integral `((∫⁻ x, (S P x).toENNReal ∂Q : ℝ≥0∞) : EReal)`. -/
theorem expectedScoreEReal_of_nonneg {S : Measure X → X → EReal} {P Q : Measure X}
    (hS : ∀ x, 0 ≤ S P x) :
    expectedScoreEReal S P Q = ((∫⁻ x, (S P x).toENNReal ∂Q : ℝ≥0∞) : EReal) := by
  have hneg : (fun x ↦ (-S P x).toENNReal) = fun _ ↦ 0 := by
    ext x; have hx := hS x; cases h : S P x <;> simp_all
  simp [expectedScoreEReal_def, hneg]

/-- When `S P` equals a `Q`-integrable `f : X → ℝ`, `expectedScoreEReal S P Q` equals
`((∫ x, f x ∂Q : ℝ) : EReal)`. -/
theorem expectedScoreEReal_of_real_integrable {S : Measure X → X → EReal} {P Q : Measure X}
    {f : X → ℝ} (hf_int : Integrable f Q) (hf : ∀ x, S P x = (f x : EReal)) :
    expectedScoreEReal S P Q = ((∫ x, f x ∂Q : ℝ) : EReal) := by
  have hpos_ne : (∫⁻ x, ENNReal.ofReal (f x) ∂Q) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm f).trans_lt hf_int.2).ne
  have hneg_ne : (∫⁻ x, ENNReal.ofReal (-f x) ∂Q) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (-f)).trans_lt hf_int.neg.2).ne
  rw [expectedScoreEReal_def,
    show (fun x ↦ (S P x).toENNReal) = fun x ↦ ENNReal.ofReal (f x) from funext fun x ↦ by
      simp [hf x],
    show (fun x ↦ (-S P x).toENNReal) = fun x ↦ ENNReal.ofReal (-f x) from funext fun x ↦ by
      simp [hf x, ← EReal.coe_neg],
    ← EReal.coe_ennreal_toReal hpos_ne, ← EReal.coe_ennreal_toReal hneg_ne, ← EReal.coe_sub,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int]

/-- An extended-real scoring rule `S` is *proper* on `ℳ` if truth-telling minimizes
`expectedScoreEReal` across `ℳ`. -/
def IsProperScoringRuleEReal (ℳ : Set (Measure X)) (S : Measure X → X → EReal) : Prop :=
  ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreEReal S Q Q ≤ expectedScoreEReal S P Q

/-- Unfolding formula for `ProbabilityTheory.IsProperScoringRuleEReal`. -/
lemma isProperScoringRuleEReal_def (ℳ : Set (Measure X)) (S : Measure X → X → EReal) :
    IsProperScoringRuleEReal ℳ S =
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreEReal S Q Q ≤ expectedScoreEReal S P Q := rfl

/-- Characterization of `ProbabilityTheory.IsProperScoringRuleEReal`. -/
@[simp, grind =] lemma isProperScoringRuleEReal_iff (ℳ : Set (Measure X))
    (S : Measure X → X → EReal) : IsProperScoringRuleEReal ℳ S ↔
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreEReal S Q Q ≤ expectedScoreEReal S P Q := Iff.rfl

/-- `S` is *strictly proper* on `ℳ` if it is proper and `Q` is the unique minimizer in `ℳ`. -/
def IsStrictlyProperScoringRuleEReal (ℳ : Set (Measure X)) (S : Measure X → X → EReal) : Prop :=
  IsProperScoringRuleEReal ℳ S ∧
    ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreEReal S P Q = expectedScoreEReal S Q Q → P = Q

/-- Unfolding formula for `ProbabilityTheory.IsStrictlyProperScoringRuleEReal`. -/
lemma isStrictlyProperScoringRuleEReal_def (ℳ : Set (Measure X)) (S : Measure X → X → EReal) :
    IsStrictlyProperScoringRuleEReal ℳ S = (IsProperScoringRuleEReal ℳ S ∧
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreEReal S P Q = expectedScoreEReal S Q Q → P = Q) := rfl

/-- Characterization of `ProbabilityTheory.IsStrictlyProperScoringRuleEReal`. -/
@[simp, grind =] lemma isStrictlyProperScoringRuleEReal_iff (ℳ : Set (Measure X))
    (S : Measure X → X → EReal) :
    IsStrictlyProperScoringRuleEReal ℳ S ↔ IsProperScoringRuleEReal ℳ S ∧
      ∀ P ∈ ℳ, ∀ Q ∈ ℳ, expectedScoreEReal S P Q = expectedScoreEReal S Q Q → P = Q := Iff.rfl

/-- Strict inequality under a strictly proper extended-real scoring rule for distinct forecasts. -/
lemma IsStrictlyProperScoringRuleEReal.lt_of_ne {ℳ : Set (Measure X)}
    {S : Measure X → X → EReal} (hS : IsStrictlyProperScoringRuleEReal ℳ S) {P Q : Measure X}
    (hP : P ∈ ℳ) (hQ : Q ∈ ℳ) (hne : P ≠ Q) :
    expectedScoreEReal S Q Q < expectedScoreEReal S P Q :=
  lt_of_le_of_ne (hS.1 P hP Q hQ) fun h ↦ hne (hS.2 P hP Q hQ h.symm)

/-- Expected extended-real loss of decision `d : D` under `ℓ : D → X → EReal` and `P`. -/
noncomputable def expectedLossEReal (ℓ : D → X → EReal) (d : D) (P : Measure X) : EReal :=
  expectedScoreEReal (fun _ x ↦ ℓ d x) P P

/-- Unfolding formula for `ProbabilityTheory.expectedLossEReal`. -/
lemma expectedLossEReal_def (ℓ : D → X → EReal) (d : D) (P : Measure X) :
    expectedLossEReal ℓ d P = expectedScoreEReal (fun _ x ↦ ℓ d x) P P := rfl

/-- `d : D` is an extended-real Bayes act for `ℓ : D → X → EReal` under `P` if it minimizes
`expectedLossEReal ℓ · P`. -/
def IsBayesActEReal (ℓ : D → X → EReal) (P : Measure X) (d : D) : Prop :=
  ∀ d', expectedLossEReal ℓ d P ≤ expectedLossEReal ℓ d' P

/-- Unfolding formula for `ProbabilityTheory.IsBayesActEReal`. -/
lemma isBayesActEReal_def (ℓ : D → X → EReal) (P : Measure X) (d : D) :
    IsBayesActEReal ℓ P d = ∀ d', expectedLossEReal ℓ d P ≤ expectedLossEReal ℓ d' P := rfl

/-- Characterization of `ProbabilityTheory.IsBayesActEReal`. -/
@[simp, grind =] lemma isBayesActEReal_iff (ℓ : D → X → EReal) (P : Measure X) (d : D) :
    IsBayesActEReal ℓ P d ↔ ∀ d', expectedLossEReal ℓ d P ≤ expectedLossEReal ℓ d' P := Iff.rfl

/-- Any extended-real Bayes-act selector `d : Measure X → D` yields a proper `EReal` rule. -/
theorem isProperScoringRuleEReal_of_isBayesAct {ℳ : Set (Measure X)} (ρ : D → X → EReal)
    (d : Measure X → D) (hd : ∀ P ∈ ℳ, IsBayesActEReal ρ P (d P)) :
    IsProperScoringRuleEReal ℳ (fun P x ↦ ρ (d P) x) := fun P _ Q hQ ↦ hd Q hQ (d P)

/-- Every proper `EReal` scoring rule `S` on `ℳ` makes `Q` a Bayes act on `{P // P ∈ ℳ}`. -/
theorem isBayesActEReal_of_isProperScoringRuleEReal {ℳ : Set (Measure X)}
    {S : Measure X → X → EReal} (hS : IsProperScoringRuleEReal ℳ S)
    (Q : {P : Measure X // P ∈ ℳ}) :
    IsBayesActEReal (fun d : {P : Measure X // P ∈ ℳ} ↦ fun x ↦ S d.1 x) Q.1 Q :=
  fun P ↦ hS P.1 P.2 Q.1 Q.2

end ERealScoring

end ProbabilityTheory
