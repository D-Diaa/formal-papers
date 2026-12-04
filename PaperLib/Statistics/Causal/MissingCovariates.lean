module

public import PaperLib.Statistics.SurveySampling.FinitePopulationMoments
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Missing-Covariate Patterns, Imputation, and Column-Space Hierarchy

Finite-population algebra for missing covariates on an arbitrary finite unit set `U` and finite
covariate index set `J` (possibly empty), developed under standard Lean axioms. We define binary
missingness indicators, complete-case and complete-covariate subsets, missingness-pattern counts
and proportions, five standard covariate representations (complete-covariate, constant-imputed,
zero-imputed, missingness-indicator method, pattern-available, and non-redundant pattern-aggregate),
invertible shift-reparametrization matrices for the missingness-indicator and pattern-aggregate
representations, the Boolean-lattice Möbius transformation relating pattern indicators to
monomial pattern factors, explicit matrix column-space inclusions across the representation
hierarchy, and concrete specializations to one and two covariates together with a four-unit
witness exhibiting all four missingness patterns.
-/

public section

open Finset Matrix

namespace ProbabilityTheory

/-! ### 1. Indicators, Missingness Patterns, and Subsets -/

section Indicators

/-- Real-valued `{0, 1}` indicator of a Boolean flag (`1` for `true`, `0` for `false`). -/
def boolInd (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional formula for `ProbabilityTheory.boolInd`. -/
theorem boolInd_def : boolInd = fun b ↦ if b then (1 : ℝ) else 0 := by rfl

/-- Evaluation formula for `ProbabilityTheory.boolInd`. -/
theorem boolInd_apply (b : Bool) : boolInd b = if b then 1 else 0 := by rfl

/-- `boolInd true` equals `1`. -/
@[simp] theorem boolInd_true : boolInd true = 1 := by
  simp [boolInd_apply]

/-- `boolInd false` equals `0`. -/
@[simp] theorem boolInd_false : boolInd false = 0 := by
  simp [boolInd_apply]

/-- Idempotency of `boolInd` under squaring. -/
@[simp] theorem boolInd_sq (b : Bool) : boolInd b ^ 2 = boolInd b := by
  cases b <;> simp

/-- Idempotency of `boolInd` under multiplication. -/
@[simp] theorem boolInd_mul_self (b : Bool) : boolInd b * boolInd b = boolInd b := by
  cases b <;> simp

/-- Complementarity `boolInd b * (1 - boolInd b) = 0`. -/
@[simp] theorem boolInd_mul_one_sub (b : Bool) : boolInd b * (1 - boolInd b) = 0 := by
  cases b <;> simp

/-- Nonnegativity of `boolInd`. -/
theorem boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by
  cases b <;> simp

/-- Upper bound `boolInd b ≤ 1`. -/
theorem boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by
  cases b <;> simp

/-- Observed missingness pattern `M₁ i` for `i ∈ S` and `M₀ i` for `i ∉ S`. -/
def obsMissingness {U J : Type*} [DecidableEq U] (S : Finset U) (M₀ M₁ : U → (J → Bool))
    (i : U) : J → Bool :=
  if i ∈ S then M₁ i else M₀ i

/-- Definitional formula for `ProbabilityTheory.obsMissingness`. -/
theorem obsMissingness_def {U J : Type*} [DecidableEq U] (S : Finset U)
    (M₀ M₁ : U → (J → Bool)) :
    obsMissingness S M₀ M₁ = fun i ↦ if i ∈ S then M₁ i else M₀ i := by rfl

/-- Evaluation formula for `ProbabilityTheory.obsMissingness`. -/
@[simp] theorem obsMissingness_apply {U J : Type*} [DecidableEq U] (S : Finset U)
    (M₀ M₁ : U → (J → Bool)) (i : U) :
    obsMissingness S M₀ M₁ i = if i ∈ S then M₁ i else M₀ i := by rfl

/-- Value of `obsMissingness` on a unit belonging to `S`. -/
theorem obsMissingness_of_mem {U J : Type*} [DecidableEq U] {S : Finset U}
    (M₀ M₁ : U → (J → Bool)) {i : U} (hi : i ∈ S) :
    obsMissingness S M₀ M₁ i = M₁ i := by
  simp [hi]

/-- Value of `obsMissingness` on a unit outside `S`. -/
theorem obsMissingness_of_notMem {U J : Type*} [DecidableEq U] {S : Finset U}
    (M₀ M₁ : U → (J → Bool)) {i : U} (hi : i ∉ S) :
    obsMissingness S M₀ M₁ i = M₀ i := by
  simp [hi]

/-- Indicator that unit `i` has no missing covariates under pattern matrix `M`. -/
def completeCaseInd {U J : Type*} [Fintype J] (M : U → (J → Bool)) (i : U) : ℝ :=
  if ∀ j, M i j = false then 1 else 0

/-- Definitional formula for `ProbabilityTheory.completeCaseInd`. -/
theorem completeCaseInd_def {U J : Type*} [Fintype J] (M : U → (J → Bool)) :
    completeCaseInd M = fun i ↦ if ∀ j, M i j = false then 1 else 0 := by rfl

/-- Evaluation formula for `ProbabilityTheory.completeCaseInd`. -/
@[simp] theorem completeCaseInd_apply {U J : Type*} [Fintype J] (M : U → (J → Bool)) (i : U) :
    completeCaseInd M i = if ∀ j, M i j = false then 1 else 0 := by rfl

/-- Availability indicator `1 - boolInd (M i j)` for unit `i` and covariate `j`. -/
def availInd {U J : Type*} (M : U → (J → Bool)) (i : U) (j : J) : ℝ :=
  1 - boolInd (M i j)

/-- Definitional formula for `ProbabilityTheory.availInd`. -/
theorem availInd_def {U J : Type*} (M : U → (J → Bool)) :
    availInd M = fun i j ↦ 1 - boolInd (M i j) := by rfl

/-- Evaluation formula for `ProbabilityTheory.availInd`. -/
@[simp] theorem availInd_apply {U J : Type*} (M : U → (J → Bool)) (i : U) (j : J) :
    availInd M i j = 1 - boolInd (M i j) := by rfl

/-- Nonnegativity of `availInd`. -/
theorem availInd_nonneg {U J : Type*} (M : U → (J → Bool)) (i : U) (j : J) :
    0 ≤ availInd M i j := by
  simp only [availInd_apply]
  linarith [boolInd_le_one (M i j)]

/-- Upper bound `availInd M i j ≤ 1`. -/
theorem availInd_le_one {U J : Type*} (M : U → (J → Bool)) (i : U) (j : J) :
    availInd M i j ≤ 1 := by
  simp only [availInd_apply]
  linarith [boolInd_nonneg (M i j)]

/-- Idempotency of `availInd` under squaring. -/
theorem availInd_sq {U J : Type*} (M : U → (J → Bool)) (i : U) (j : J) :
    availInd M i j ^ 2 = availInd M i j := by
  simp only [availInd_apply]
  cases M i j <;> simp

/-- Orthogonality between availability and missingness indicators. -/
theorem availInd_mul_boolInd {U J : Type*} (M : U → (J → Bool)) (i : U) (j : J) :
    availInd M i j * boolInd (M i j) = 0 := by
  simp only [availInd_apply]
  cases M i j <;> simp

/-- Set of complete cases: units with `M i j = false` for all covariates `j`. -/
def completeCaseSet {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) : Finset U :=
  Finset.univ.filter fun i ↦ ∀ j, M i j = false

/-- Definitional formula for `ProbabilityTheory.completeCaseSet`. -/
theorem completeCaseSet_def {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) :
    completeCaseSet M = Finset.univ.filter fun i ↦ ∀ j, M i j = false := by rfl

/-- Membership characterization for `ProbabilityTheory.completeCaseSet`. -/
@[simp] theorem mem_completeCaseSet {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    {i : U} : i ∈ completeCaseSet M ↔ ∀ j, M i j = false := by
  simp [completeCaseSet_def]

/-- Set of completely observed covariates: indices `j` with `M i j = false` for all units `i`. -/
def completeCovSet {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) : Finset J :=
  Finset.univ.filter fun j ↦ ∀ i, M i j = false

/-- Definitional formula for `ProbabilityTheory.completeCovSet`. -/
theorem completeCovSet_def {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) :
    completeCovSet M = Finset.univ.filter fun j ↦ ∀ i, M i j = false := by rfl

/-- Membership characterization for `ProbabilityTheory.completeCovSet`. -/
@[simp] theorem mem_completeCovSet {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    {j : J} : j ∈ completeCovSet M ↔ ∀ i, M i j = false := by
  simp [completeCovSet_def]

/-- Set of units exhibiting missingness pattern `m : J → Bool`. -/
def patternSet {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) (m : J → Bool) :
    Finset U :=
  Finset.univ.filter fun i ↦ M i = m

/-- Definitional formula for `ProbabilityTheory.patternSet`. -/
theorem patternSet_def {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) (m : J → Bool) :
    patternSet M m = Finset.univ.filter fun i ↦ M i = m := by rfl

/-- Membership characterization for `ProbabilityTheory.patternSet`. -/
@[simp] theorem mem_patternSet {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    {m : J → Bool} {i : U} : i ∈ patternSet M m ↔ M i = m := by
  simp [patternSet_def]

/-- Number of units exhibiting missingness pattern `m`. -/
def patternCount {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) (m : J → Bool) : ℕ :=
  (patternSet M m).card

/-- Definitional formula for `ProbabilityTheory.patternCount`. -/
theorem patternCount_def {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) :
    patternCount M = fun m ↦ (patternSet M m).card := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternCount`. -/
@[simp] theorem patternCount_apply {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    (m : J → Bool) : patternCount M m = (patternSet M m).card := by rfl

/-- Finset of missingness patterns occurring in at least one population unit. -/
def presentPatterns {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) : Finset (J → Bool) :=
  Finset.univ.filter fun m ↦ 0 < patternCount M m

/-- Definitional formula for `ProbabilityTheory.presentPatterns`. -/
theorem presentPatterns_def {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) :
    presentPatterns M = Finset.univ.filter fun m ↦ 0 < patternCount M m := by rfl

/-- Membership characterization for `ProbabilityTheory.presentPatterns`. -/
@[simp] theorem mem_presentPatterns {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) {m : J → Bool} : m ∈ presentPatterns M ↔ 0 < patternCount M m := by
  simp [presentPatterns_def]

/-- Population proportion of units with missingness pattern `m`. -/
noncomputable def patternProp {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    (m : J → Bool) : ℝ :=
  (patternCount M m : ℝ) / (Fintype.card U : ℝ)

/-- Definitional formula for `ProbabilityTheory.patternProp`. -/
theorem patternProp_def {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) :
    patternProp M = fun m ↦ (patternCount M m : ℝ) / (Fintype.card U : ℝ) := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternProp`. -/
@[simp] theorem patternProp_apply {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    (m : J → Bool) : patternProp M m = (patternCount M m : ℝ) / (Fintype.card U : ℝ) := by rfl

/-- Nonnegativity of `patternProp`. -/
theorem patternProp_nonneg {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    (m : J → Bool) : 0 ≤ patternProp M m := by
  simp only [patternProp_apply]
  positivity

/-- The complete-case indicator factors as the product of covariate availability indicators. -/
theorem completeCaseInd_eq_prod_availInd {U J : Type*} [Fintype J] (M : U → (J → Bool)) (i : U) :
    completeCaseInd M i = ∏ j : J, availInd M i j := by
  simp only [completeCaseInd_apply, availInd_apply]
  split_ifs with h
  · exact (Finset.prod_eq_one fun j _ ↦ by simp [h j]).symm
  · push Not at h
    rcases h with ⟨j, hj⟩
    have hj' : M i j = true := Bool.eq_true_of_not_eq_false hj
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])

/-- Idempotency of `completeCaseInd` under squaring. -/
theorem completeCaseInd_sq {U J : Type*} [Fintype J] (M : U → (J → Bool)) (i : U) :
    completeCaseInd M i ^ 2 = completeCaseInd M i := by
  simp only [completeCaseInd_apply]
  split_ifs <;> simp

/-- Cardinality of `completeCaseSet M` as the sum of complete-case indicators. -/
theorem completeCaseSet_card_eq_sum {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool)) :
    ((completeCaseSet M).card : ℝ) = ∑ i : U, completeCaseInd M i := by
  simp only [completeCaseSet_def, completeCaseInd_apply, Finset.sum_boole]

/-- Pattern counts sum to the population size `Fintype.card U`. -/
theorem sum_patternCount_eq_card {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) :
    ∑ m : J → Bool, patternCount M m = Fintype.card U := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := M) (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset (J → Bool)))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [patternCount_apply, patternSet_def] using h.symm

/-- Pattern counts summed over present patterns equal `Fintype.card U`. -/
theorem sum_presentPatterns_patternCount_eq_card {U J : Type*} [Fintype U] [Fintype J]
    [DecidableEq J] (M : U → (J → Bool)) :
    ∑ m ∈ presentPatterns M, patternCount M m = Fintype.card U := by
  rw [presentPatterns_def, Finset.sum_filter_of_ne]
  · exact sum_patternCount_eq_card M
  · intro m _ hm
    exact Nat.pos_of_ne_zero hm

/-- Pattern proportions over present patterns sum to `1` for any nonempty population `U`. -/
theorem sum_presentPatterns_patternProp_eq_one {U J : Type*} [Fintype U] [Nonempty U]
    [Fintype J] [DecidableEq J] (M : U → (J → Bool)) :
    ∑ m ∈ presentPatterns M, patternProp M m = 1 := by
  simp only [patternProp_apply, ← Finset.sum_div]
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_sum, sum_presentPatterns_patternCount_eq_card M, div_self hcard]

end Indicators

/-! ### 2. Five Covariate Constructions Under Missingness -/

section Representations

/-- Complete-covariate subvector restricting `x i` to covariates observed for every unit. -/
def completeCovVec {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    (x : U → (J → ℝ)) (i : U) (j : {j : J // j ∈ completeCovSet M}) : ℝ :=
  x i j.1

/-- Definitional formula for `ProbabilityTheory.completeCovVec`. -/
theorem completeCovVec_def {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    (x : U → (J → ℝ)) :
    completeCovVec M x = fun i j ↦ x i j.1 := by rfl

/-- Evaluation formula for `ProbabilityTheory.completeCovVec`. -/
@[simp] theorem completeCovVec_apply {U J : Type*} [Fintype U] [Fintype J] (M : U → (J → Bool))
    (x : U → (J → ℝ)) (i : U) (j : {j : J // j ∈ completeCovSet M}) :
    completeCovVec M x i j = x i j.1 := by rfl

/-- Single constant-imputation covariate replacing missing entry `(i, j)` by `c j`. -/
def imputedCov {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ)
    (i : U) (j : J) : ℝ :=
  availInd M i j * x i j + boolInd (M i j) * c j

/-- Definitional formula for `ProbabilityTheory.imputedCov`. -/
theorem imputedCov_def {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) :
    imputedCov M x c = fun i j ↦ availInd M i j * x i j + boolInd (M i j) * c j := by rfl

/-- Evaluation formula for `ProbabilityTheory.imputedCov`. -/
@[simp] theorem imputedCov_apply {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ))
    (c : J → ℝ) (i : U) (j : J) :
    imputedCov M x c i j = availInd M i j * x i j + boolInd (M i j) * c j := by rfl

/-- Zero-imputed covariate setting missing entries `(i, j)` to `0`. -/
def zeroImputedCov {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (i : U) (j : J) : ℝ :=
  availInd M i j * x i j

/-- Definitional formula for `ProbabilityTheory.zeroImputedCov`. -/
theorem zeroImputedCov_def {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) :
    zeroImputedCov M x = fun i j ↦ availInd M i j * x i j := by rfl

/-- Evaluation formula for `ProbabilityTheory.zeroImputedCov`. -/
@[simp] theorem zeroImputedCov_apply {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ))
    (i : U) (j : J) : zeroImputedCov M x i j = availInd M i j * x i j := by rfl

/-- Missingness-indicator method (MIM) covariate concatenating `imputedCov` and missingness
flags. -/
def mimCov {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) (i : U) :
    J ⊕ J → ℝ :=
  Sum.elim (imputedCov M x c i) (fun j ↦ boolInd (M i j))

/-- Definitional formula for `ProbabilityTheory.mimCov`. -/
theorem mimCov_def {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) :
    mimCov M x c = fun i ↦ Sum.elim (imputedCov M x c i) (fun j ↦ boolInd (M i j)) := by rfl

/-- Evaluation formula for `ProbabilityTheory.mimCov`. -/
theorem mimCov_apply {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ)
    (i : U) (k : J ⊕ J) :
    mimCov M x c i k = Sum.elim (imputedCov M x c i) (fun j ↦ boolInd (M i j)) k := by rfl

/-- Left block of `mimCov` equals `imputedCov`. -/
@[simp] theorem mimCov_inl {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ)
    (i : U) (j : J) : mimCov M x c i (Sum.inl j) = imputedCov M x c i j := by rfl

/-- Right block of `mimCov` equals the missingness indicator `boolInd (M i j)`. -/
@[simp] theorem mimCov_inr {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ)
    (i : U) (j : J) : mimCov M x c i (Sum.inr j) = boolInd (M i j) := by rfl

/-- Covariates available under a fixed missingness pattern `m : J → Bool`. -/
def patternAvailCov {U J : Type*} (m : J → Bool) (x : U → (J → ℝ)) (i : U)
    (j : {j : J // m j = false}) : ℝ :=
  x i j.1

/-- Definitional formula for `ProbabilityTheory.patternAvailCov`. -/
theorem patternAvailCov_def {U J : Type*} (m : J → Bool) (x : U → (J → ℝ)) :
    patternAvailCov m x = fun i j ↦ x i j.1 := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternAvailCov`. -/
@[simp] theorem patternAvailCov_apply {U J : Type*} (m : J → Bool) (x : U → (J → ℝ)) (i : U)
    (j : {j : J // m j = false}) : patternAvailCov m x i j = x i j.1 := by rfl

/-- Index type for non-redundant pattern-aggregate covariates: nonempty missingness subsets `A`
together with pairs `(j, A)` with `j ∉ A`. -/
abbrev PatternAggIdx (J : Type*) :=
  {A : Finset J // A.Nonempty} ⊕ {p : J × Finset J // p.1 ∉ p.2}

/-- Monomial missingness factor `∏ j ∈ A, boolInd (M i j)` for subset `A ⊆ J`. -/
def patternFactor {U J : Type*} (M : U → (J → Bool)) (i : U) (A : Finset J) : ℝ :=
  ∏ j ∈ A, boolInd (M i j)

/-- Definitional formula for `ProbabilityTheory.patternFactor`. -/
theorem patternFactor_def {U J : Type*} (M : U → (J → Bool)) :
    patternFactor M = fun i A ↦ ∏ j ∈ A, boolInd (M i j) := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternFactor`. -/
@[simp] theorem patternFactor_apply {U J : Type*} (M : U → (J → Bool)) (i : U) (A : Finset J) :
    patternFactor M i A = ∏ j ∈ A, boolInd (M i j) := by rfl

/-- Empty-subset monomial factor equals `1`. -/
theorem patternFactor_empty {U J : Type*} (M : U → (J → Bool)) (i : U) :
    patternFactor M i ∅ = 1 := by
  simp

/-- Singleton monomial factor equals `boolInd (M i j)`. -/
theorem patternFactor_singleton {U J : Type*} (M : U → (J → Bool)) (i : U) (j : J) :
    patternFactor M i {j} = boolInd (M i j) := by
  simp

/-- Insertion formula for `patternFactor` when `j ∉ A`. -/
theorem patternFactor_insert {U J : Type*} [DecidableEq J] (M : U → (J → Bool)) (i : U)
    {j : J} {A : Finset J} (hj : j ∉ A) :
    patternFactor M i (insert j A) = boolInd (M i j) * patternFactor M i A := by
  simp [Finset.prod_insert hj]

/-- Explicit `{0, 1}` characterization of `patternFactor`. -/
theorem patternFactor_eq_ite {U J : Type*} (M : U → (J → Bool)) (i : U) (A : Finset J) :
    patternFactor M i A = if ∀ j ∈ A, M i j = true then 1 else 0 := by
  simp only [patternFactor_apply]
  split_ifs with h
  · exact Finset.prod_eq_one fun j hj ↦ by simp [h j hj]
  · push Not at h
    rcases h with ⟨j, hjA, hj⟩
    have hj' : M i j = false := Bool.eq_false_iff.mpr hj
    exact Finset.prod_eq_zero hjA (by simp [hj'])

/-- Idempotency of `patternFactor` under squaring. -/
theorem patternFactor_sq {U J : Type*} (M : U → (J → Bool)) (i : U) (A : Finset J) :
    patternFactor M i A ^ 2 = patternFactor M i A := by
  rw [patternFactor_eq_ite]
  split_ifs <;> simp

/-- Indicator that unit `i` has exact missingness pattern `m`. -/
def patternIndicator {U J : Type*} [Fintype J] (M : U → (J → Bool)) (i : U) (m : J → Bool) : ℝ :=
  if M i = m then 1 else 0

/-- Definitional formula for `ProbabilityTheory.patternIndicator`. -/
theorem patternIndicator_def {U J : Type*} [Fintype J] (M : U → (J → Bool)) :
    patternIndicator M = fun i m ↦ if M i = m then 1 else 0 := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternIndicator`. -/
@[simp] theorem patternIndicator_apply {U J : Type*} [Fintype J] (M : U → (J → Bool))
    (i : U) (m : J → Bool) : patternIndicator M i m = if M i = m then 1 else 0 := by rfl

/-- Pattern indicators sum to `1` across all patterns `m : J → Bool`. -/
theorem sum_patternIndicator_eq_one {U J : Type*} [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) (i : U) :
    ∑ m : J → Bool, patternIndicator M i m = 1 := by
  simp [patternIndicator_apply]

/-- Pattern indicators summed over units equal the pattern count. -/
theorem sum_patternIndicator_eq_patternCount {U J : Type*} [Fintype U] [Fintype J]
    (M : U → (J → Bool)) (m : J → Bool) :
    ∑ i : U, patternIndicator M i m = (patternCount M m : ℝ) := by
  simp [patternIndicator_apply, patternCount_apply, patternSet_def]

/-- Non-redundant pattern-aggregate covariate vector combining nonempty monomial missingness factors
and interactions `imputedCov M x c i j * patternFactor M i A` for `j ∉ A`. -/
def patternAggCov {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) (i : U) :
    PatternAggIdx J → ℝ :=
  Sum.elim (fun A ↦ patternFactor M i A.1)
    (fun p ↦ imputedCov M x c i p.1.1 * patternFactor M i p.1.2)

/-- Definitional formula for `ProbabilityTheory.patternAggCov`. -/
theorem patternAggCov_def {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) :
    patternAggCov M x c = fun i ↦
      Sum.elim (fun A ↦ patternFactor M i A.1)
        (fun p ↦ imputedCov M x c i p.1.1 * patternFactor M i p.1.2) := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternAggCov`. -/
theorem patternAggCov_apply {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ)
    (i : U) (k : PatternAggIdx J) :
    patternAggCov M x c i k =
      Sum.elim (fun A ↦ patternFactor M i A.1)
        (fun p ↦ imputedCov M x c i p.1.1 * patternFactor M i p.1.2) k := by rfl

/-- Left block of `patternAggCov` equals the monomial factor `patternFactor M i A`. -/
@[simp] theorem patternAggCov_inl {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ))
    (c : J → ℝ) (i : U) (A : {A : Finset J // A.Nonempty}) :
    patternAggCov M x c i (Sum.inl A) = patternFactor M i A.1 := by rfl

/-- Right block of `patternAggCov` equals the interaction `imputedCov * patternFactor`. -/
@[simp] theorem patternAggCov_inr {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ))
    (c : J → ℝ) (i : U) (p : {p : J × Finset J // p.1 ∉ p.2}) :
    patternAggCov M x c i (Sum.inr p) =
      imputedCov M x c i p.1.1 * patternFactor M i p.1.2 := by rfl

/-- Observed mean of covariate `j` among units for which covariate `j` is available. -/
noncomputable def obsCovMean {U J : Type*} [Fintype U] (M : U → (J → Bool))
    (x : U → (J → ℝ)) (j : J) : ℝ :=
  (∑ i : U, availInd M i j * x i j) / (∑ i : U, availInd M i j)

/-- Definitional formula for `ProbabilityTheory.obsCovMean`. -/
theorem obsCovMean_def {U J : Type*} [Fintype U] (M : U → (J → Bool)) (x : U → (J → ℝ)) :
    obsCovMean M x = fun j ↦
      (∑ i : U, availInd M i j * x i j) / (∑ i : U, availInd M i j) := by rfl

/-- Evaluation formula for `ProbabilityTheory.obsCovMean`. -/
@[simp] theorem obsCovMean_apply {U J : Type*} [Fintype U] (M : U → (J → Bool))
    (x : U → (J → ℝ)) (j : J) :
    obsCovMean M x j = (∑ i : U, availInd M i j * x i j) / (∑ i : U, availInd M i j) := by rfl

end Representations

/-! ### 3. Algebraic Identities, Shift Reparametrizations, Möbius Transform, and Hierarchy -/

section Algebra

/-- Constant imputation with `c = 0` coincides with zero imputation. -/
theorem imputedCov_zero_eq_zeroImputedCov {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ)) :
    imputedCov M x 0 = zeroImputedCov M x := by
  ext i j
  simp [imputedCov_apply, zeroImputedCov_apply]

/-- Decomposition of constant imputation into zero imputation plus imputed missingness shift. -/
theorem imputedCov_eq_zeroImputedCov_add {U J : Type*} (M : U → (J → Bool)) (x : U → (J → ℝ))
    (c : J → ℝ) (i : U) (j : J) :
    imputedCov M x c i j = zeroImputedCov M x i j + boolInd (M i j) * c j := by
  simp [imputedCov_apply, zeroImputedCov_apply]

/-- On completely observed covariates, constant imputation leaves `x i j` unchanged. -/
theorem imputedCov_eq_of_mem_completeCovSet {U J : Type*} [Fintype U] [Fintype J]
    {M : U → (J → Bool)} (x : U → (J → ℝ)) (c : J → ℝ) (i : U) {j : J}
    (hj : j ∈ completeCovSet M) :
    imputedCov M x c i j = x i j := by
  have hM : M i j = false := (mem_completeCovSet M).mp hj i
  simp [imputedCov_apply, availInd_apply, hM]

/-- Invertible block lower-triangular shift matrix relating `mimCov M x 0` to `mimCov M x c`. -/
def mimShiftMatrix {J : Type*} [DecidableEq J] (c : J → ℝ) : Matrix (J ⊕ J) (J ⊕ J) ℝ :=
  Matrix.fromBlocks (1 : Matrix J J ℝ) 0 (Matrix.diagonal c) (1 : Matrix J J ℝ)

/-- Definitional formula for `ProbabilityTheory.mimShiftMatrix`. -/
theorem mimShiftMatrix_def {J : Type*} [DecidableEq J] (c : J → ℝ) :
    mimShiftMatrix c =
      Matrix.fromBlocks (1 : Matrix J J ℝ) 0 (Matrix.diagonal c) (1 : Matrix J J ℝ) := by rfl

/-- Evaluation formula for `ProbabilityTheory.mimShiftMatrix`. -/
theorem mimShiftMatrix_apply {J : Type*} [DecidableEq J] (c : J → ℝ) (l k : J ⊕ J) :
    mimShiftMatrix c l k =
      Matrix.fromBlocks (1 : Matrix J J ℝ) 0 (Matrix.diagonal c) (1 : Matrix J J ℝ) l k := by rfl

/-- Top-left block evaluation for `ProbabilityTheory.mimShiftMatrix`. -/
@[simp] theorem mimShiftMatrix_inl_inl {J : Type*} [DecidableEq J] (c : J → ℝ) (j k : J) :
    mimShiftMatrix c (Sum.inl j) (Sum.inl k) = if j = k then 1 else 0 := by
  simp [mimShiftMatrix_apply, Matrix.one_apply]

/-- Top-right block evaluation for `ProbabilityTheory.mimShiftMatrix`. -/
@[simp] theorem mimShiftMatrix_inl_inr {J : Type*} [DecidableEq J] (c : J → ℝ) (j k : J) :
    mimShiftMatrix c (Sum.inl j) (Sum.inr k) = 0 := by
  simp [mimShiftMatrix_apply]

/-- Bottom-left block evaluation for `ProbabilityTheory.mimShiftMatrix`. -/
@[simp] theorem mimShiftMatrix_inr_inl {J : Type*} [DecidableEq J] (c : J → ℝ) (j k : J) :
    mimShiftMatrix c (Sum.inr j) (Sum.inl k) = if j = k then c j else 0 := by
  simp [mimShiftMatrix_apply, Matrix.diagonal_apply]

/-- Bottom-right block evaluation for `ProbabilityTheory.mimShiftMatrix`. -/
@[simp] theorem mimShiftMatrix_inr_inr {J : Type*} [DecidableEq J] (c : J → ℝ) (j k : J) :
    mimShiftMatrix c (Sum.inr j) (Sum.inr k) = if j = k then 1 else 0 := by
  simp [mimShiftMatrix_apply, Matrix.one_apply]

/-- The determinant of `mimShiftMatrix c` equals `1`. -/
theorem det_mimShiftMatrix {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    (mimShiftMatrix c).det = 1 := by
  rw [mimShiftMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- `mimShiftMatrix c` has unit determinant. -/
theorem isUnit_det_mimShiftMatrix {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    IsUnit (mimShiftMatrix c).det := by
  rw [det_mimShiftMatrix]
  exact isUnit_one

/-- Explicit right inverse `mimShiftMatrix c * mimShiftMatrix (-c) = 1`. -/
theorem mimShiftMatrix_mul_neg {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    mimShiftMatrix c * mimShiftMatrix (-c) = 1 := by
  rw [mimShiftMatrix_def, mimShiftMatrix_def, Matrix.fromBlocks_multiply]
  have hdiag : Matrix.diagonal c + Matrix.diagonal (-c) = 0 := by
    ext j k
    by_cases h : j = k <;> simp [Matrix.diagonal, h]
  simp [Matrix.fromBlocks_one, hdiag]

/-- Matrix inverse identity `mimShiftMatrix c * (mimShiftMatrix c)⁻¹ = 1`. -/
theorem mimShiftMatrix_mul_inv {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    mimShiftMatrix c * (mimShiftMatrix c)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_mimShiftMatrix c)

/-- Left matrix inverse identity `(mimShiftMatrix c)⁻¹ * mimShiftMatrix c = 1`. -/
theorem mimShiftMatrix_inv_mul {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    (mimShiftMatrix c)⁻¹ * mimShiftMatrix c = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_mimShiftMatrix c)

/-- Changing the imputation constant `c` acts on `mimCov` by right-multiplication with
`mimShiftMatrix c`. -/
theorem mimCov_eq_mul_mimShiftMatrix {U J : Type*} [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) (i : U) (k : J ⊕ J) :
    mimCov M x c i k = ∑ l : J ⊕ J, mimCov M x 0 i l * mimShiftMatrix c l k := by
  cases k with
  | inl j =>
    rw [Fintype.sum_sum_type]
    simp [imputedCov_apply]
  | inr j =>
    rw [Fintype.sum_sum_type]
    simp

/-- Off-diagonal shift block for `patternAggShiftMatrix`. -/
private def patternAggShiftBlock {J : Type*} [DecidableEq J] (c : J → ℝ) :
    Matrix {A : Finset J // A.Nonempty} {p : J × Finset J // p.1 ∉ p.2} ℝ :=
  Matrix.of fun A p ↦ if A.1 = insert p.1.1 p.1.2 then c p.1.1 else 0

/-- Invertible block upper-triangular shift matrix relating `patternAggCov M x 0` to
`patternAggCov M x c`. -/
def patternAggShiftMatrix {J : Type*} [DecidableEq J] (c : J → ℝ) :
    Matrix (PatternAggIdx J) (PatternAggIdx J) ℝ :=
  Matrix.fromBlocks 1 (patternAggShiftBlock c) 0 1

/-- Definitional formula for `ProbabilityTheory.patternAggShiftMatrix`. -/
theorem patternAggShiftMatrix_def {J : Type*} [DecidableEq J] (c : J → ℝ) :
    patternAggShiftMatrix c =
      Matrix.fromBlocks (1 : Matrix {A : Finset J // A.Nonempty} {A : Finset J // A.Nonempty} ℝ)
        (Matrix.of fun A p ↦ if A.1 = insert p.1.1 p.1.2 then c p.1.1 else 0) 0
        (1 : Matrix {p : J × Finset J // p.1 ∉ p.2} {p : J × Finset J // p.1 ∉ p.2} ℝ) := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.patternAggShiftMatrix`. -/
theorem patternAggShiftMatrix_apply {J : Type*} [DecidableEq J] (c : J → ℝ)
    (l k : PatternAggIdx J) :
    patternAggShiftMatrix c l k =
      Matrix.fromBlocks (1 : Matrix {A : Finset J // A.Nonempty} {A : Finset J // A.Nonempty} ℝ)
        (Matrix.of fun A p ↦ if A.1 = insert p.1.1 p.1.2 then c p.1.1 else 0) 0
        (1 : Matrix {p : J × Finset J // p.1 ∉ p.2} {p : J × Finset J // p.1 ∉ p.2} ℝ) l k := by
  rfl

/-- Top-left block evaluation for `ProbabilityTheory.patternAggShiftMatrix`. -/
@[simp] theorem patternAggShiftMatrix_inl_inl {J : Type*} [DecidableEq J] (c : J → ℝ)
    (A B : {A : Finset J // A.Nonempty}) :
    patternAggShiftMatrix c (Sum.inl A) (Sum.inl B) = if A = B then 1 else 0 := by
  simp [patternAggShiftMatrix_apply, Matrix.one_apply]

/-- Top-right block evaluation for `ProbabilityTheory.patternAggShiftMatrix`. -/
@[simp] theorem patternAggShiftMatrix_inl_inr {J : Type*} [DecidableEq J] (c : J → ℝ)
    (A : {A : Finset J // A.Nonempty}) (p : {p : J × Finset J // p.1 ∉ p.2}) :
    patternAggShiftMatrix c (Sum.inl A) (Sum.inr p) =
      if A.1 = insert p.1.1 p.1.2 then c p.1.1 else 0 := by
  simp [patternAggShiftMatrix_apply]

/-- Bottom-left block evaluation for `ProbabilityTheory.patternAggShiftMatrix`. -/
@[simp] theorem patternAggShiftMatrix_inr_inl {J : Type*} [DecidableEq J] (c : J → ℝ)
    (p : {p : J × Finset J // p.1 ∉ p.2}) (A : {A : Finset J // A.Nonempty}) :
    patternAggShiftMatrix c (Sum.inr p) (Sum.inl A) = 0 := by
  simp [patternAggShiftMatrix_apply]

/-- Bottom-right block evaluation for `ProbabilityTheory.patternAggShiftMatrix`. -/
@[simp] theorem patternAggShiftMatrix_inr_inr {J : Type*} [DecidableEq J] (c : J → ℝ)
    (p q : {p : J × Finset J // p.1 ∉ p.2}) :
    patternAggShiftMatrix c (Sum.inr p) (Sum.inr q) = if p = q then 1 else 0 := by
  simp [patternAggShiftMatrix_apply, Matrix.one_apply]

/-- The determinant of `patternAggShiftMatrix c` equals `1`. -/
theorem det_patternAggShiftMatrix {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    (patternAggShiftMatrix c).det = 1 := by
  rw [patternAggShiftMatrix_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
    one_mul]

/-- `patternAggShiftMatrix c` has unit determinant. -/
theorem isUnit_det_patternAggShiftMatrix {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    IsUnit (patternAggShiftMatrix c).det := by
  rw [det_patternAggShiftMatrix]
  exact isUnit_one

/-- Explicit right inverse `patternAggShiftMatrix c * patternAggShiftMatrix (-c) = 1`. -/
theorem patternAggShiftMatrix_mul_neg {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    patternAggShiftMatrix c * patternAggShiftMatrix (-c) = 1 := by
  rw [patternAggShiftMatrix, patternAggShiftMatrix, Matrix.fromBlocks_multiply]
  have hblock : patternAggShiftBlock (-c) + patternAggShiftBlock c = 0 := by
    ext A p
    simp only [patternAggShiftBlock, Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply,
      Pi.neg_apply]
    split_ifs <;> ring
  simp [Matrix.fromBlocks_one, hblock]

/-- Matrix inverse identity `patternAggShiftMatrix c * (patternAggShiftMatrix c)⁻¹ = 1`. -/
theorem patternAggShiftMatrix_mul_inv {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    patternAggShiftMatrix c * (patternAggShiftMatrix c)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_patternAggShiftMatrix c)

/-- Left matrix inverse identity `(patternAggShiftMatrix c)⁻¹ * patternAggShiftMatrix c = 1`. -/
theorem patternAggShiftMatrix_inv_mul {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    (patternAggShiftMatrix c)⁻¹ * patternAggShiftMatrix c = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_patternAggShiftMatrix c)

/-- Changing the imputation constant `c` acts on `patternAggCov` by right-multiplication with
`patternAggShiftMatrix c`. -/
theorem patternAggCov_eq_mul_shiftMatrix {U J : Type*} [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) (i : U) (k : PatternAggIdx J) :
    patternAggCov M x c i k =
      ∑ l : PatternAggIdx J, patternAggCov M x 0 i l * patternAggShiftMatrix c l k := by
  cases k with
  | inl A =>
    rw [Fintype.sum_sum_type]
    simp
  | inr p =>
    rcases p with ⟨⟨j, A⟩, hjA⟩
    rw [Fintype.sum_sum_type]
    have hleft :
        ∑ B : {B : Finset J // B.Nonempty},
          (if B.1 = insert j A then patternFactor M i B.1 * c j else 0) =
          patternFactor M i (insert j A) * c j := by
      let B₀ : {B : Finset J // B.Nonempty} := ⟨insert j A, Finset.insert_nonempty j A⟩
      rw [Finset.sum_eq_single B₀]
      · simp [B₀]
      · intro B _ hB
        have hne : B.1 ≠ insert j A := fun h ↦ hB (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ B₀) h
    simp only [patternAggCov_inr, patternAggCov_inl, patternAggShiftMatrix_inl_inr,
      patternAggShiftMatrix_inr_inr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hleft, patternFactor_insert M i hjA]
    simp only [imputedCov_apply, Pi.zero_apply, mul_zero, add_zero]
    ring

/-- Canonical bijection identifying missingness patterns `m : J → Bool` with their missing-index
subsets `A ⊆ J`. -/
def patternToFinsetEquiv (J : Type*) [Fintype J] [DecidableEq J] : (J → Bool) ≃ Finset J where
  toFun m := Finset.univ.filter fun j ↦ m j = true
  invFun A j := decide (j ∈ A)
  left_inv m := by
    funext j
    cases hm : m j <;> simp [hm]
  right_inv A := by
    ext j
    simp

/-- Forward evaluation of `ProbabilityTheory.patternToFinsetEquiv`. -/
@[simp] theorem patternToFinsetEquiv_apply {J : Type*} [Fintype J] [DecidableEq J]
    (m : J → Bool) :
    patternToFinsetEquiv J m = Finset.univ.filter fun j ↦ m j = true := by rfl

/-- Inverse evaluation of `ProbabilityTheory.patternToFinsetEquiv`. -/
@[simp] theorem patternToFinsetEquiv_symm_apply {J : Type*} [Fintype J] [DecidableEq J]
    (A : Finset J) (j : J) :
    (patternToFinsetEquiv J).symm A j = decide (j ∈ A) := by rfl

/-- Boolean-lattice zeta (Möbius) matrix mapping pattern indicators to monomial pattern factors. -/
def patternMobiusMatrix (J : Type*) [Fintype J] [DecidableEq J] :
    Matrix (Finset J) (J → Bool) ℝ :=
  Matrix.of fun A m ↦ if ∀ j ∈ A, m j = true then 1 else 0

/-- Definitional formula for `ProbabilityTheory.patternMobiusMatrix`. -/
theorem patternMobiusMatrix_def (J : Type*) [Fintype J] [DecidableEq J] :
    patternMobiusMatrix J =
      Matrix.of fun A m ↦ if ∀ j ∈ A, m j = true then (1 : ℝ) else 0 := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternMobiusMatrix`. -/
@[simp] theorem patternMobiusMatrix_apply {J : Type*} [Fintype J] [DecidableEq J]
    (A : Finset J) (m : J → Bool) :
    patternMobiusMatrix J A m = if ∀ j ∈ A, m j = true then 1 else 0 := by rfl

/-- Explicit Möbius inverse matrix of `patternMobiusMatrix J`, with alternating signs
`(-1) ^ (B \ supp(m)).card`. -/
def patternMobiusInvMatrix (J : Type*) [Fintype J] [DecidableEq J] :
    Matrix (J → Bool) (Finset J) ℝ :=
  Matrix.of fun m B ↦
    if patternToFinsetEquiv J m ⊆ B then
      (-1 : ℝ) ^ (B \ patternToFinsetEquiv J m).card
    else 0

/-- Definitional formula for `ProbabilityTheory.patternMobiusInvMatrix`. -/
theorem patternMobiusInvMatrix_def (J : Type*) [Fintype J] [DecidableEq J] :
    patternMobiusInvMatrix J =
      Matrix.of fun m B ↦
        if patternToFinsetEquiv J m ⊆ B then
          (-1 : ℝ) ^ (B \ patternToFinsetEquiv J m).card
        else 0 := by rfl

/-- Evaluation formula for `ProbabilityTheory.patternMobiusInvMatrix`. -/
@[simp] theorem patternMobiusInvMatrix_apply {J : Type*} [Fintype J] [DecidableEq J]
    (m : J → Bool) (B : Finset J) :
    patternMobiusInvMatrix J m B =
      if patternToFinsetEquiv J m ⊆ B then
        (-1 : ℝ) ^ (B \ patternToFinsetEquiv J m).card
      else 0 := by rfl

/-- Alternating sum over the powerset of a finite set `s` vanishes unless `s = ∅`. -/
private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ R ∈ s.powerset, (-1 : ℝ) ^ R.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ R ∈ s.powerset.image (insert a), (-1 : ℝ) ^ R.card =
            -∑ R ∈ s.powerset, (-1 : ℝ) ^ R.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun R hR ↦ ?_
          have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
          rw [Finset.card_insert_of_notMem haR, pow_succ]
          ring
        · intro R₁ hR₁ R₂ hR₂ hEq
          have ha₁ : a ∉ R₁ := fun h ↦ ha (Finset.mem_powerset.mp hR₁ h)
          have ha₂ : a ∉ R₂ := fun h ↦ ha (Finset.mem_powerset.mp hR₂ h)
          have h := congrArg (fun t ↦ t.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
      rw [himg, add_neg_cancel,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.insert_ne_empty a s))]
    · rw [Finset.disjoint_left]
      intro R hR₁ hR₂
      rcases Finset.mem_image.mp hR₂ with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hR₁ (Finset.mem_insert_self a T))

/-- Every monomial pattern factor is a linear combination of exact pattern indicators via
`patternMobiusMatrix J`. -/
theorem patternFactor_eq_sum_patternIndicator {U J : Type*} [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) (i : U) (A : Finset J) :
    patternFactor M i A =
      ∑ m : J → Bool, patternMobiusMatrix J A m * patternIndicator M i m := by
  rw [patternFactor_eq_ite]
  simp [patternMobiusMatrix_apply, patternIndicator_apply]

/-- Right inverse identity `patternMobiusMatrix J * patternMobiusInvMatrix J = 1`. -/
theorem patternMobiusMatrix_mul_inv (J : Type*) [Fintype J] [DecidableEq J] :
    patternMobiusMatrix J * patternMobiusInvMatrix J = 1 := by
  ext A B
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ m : J → Bool, patternMobiusMatrix J A m * patternMobiusInvMatrix J m B =
        ∑ S : Finset J,
          if A ⊆ S ∧ S ⊆ B then (-1 : ℝ) ^ (B \ S).card else 0 := by
    rw [← (patternToFinsetEquiv J).symm.sum_comp]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hsub : (∀ j ∈ A, (patternToFinsetEquiv J).symm S j = true) ↔ A ⊆ S := by
      simp [Finset.subset_iff]
    simp only [patternMobiusMatrix_apply, patternMobiusInvMatrix_apply, Equiv.apply_symm_apply,
      hsub]
    by_cases hAS : A ⊆ S <;> by_cases hSB : S ⊆ B <;> simp [hAS, hSB]
  rw [hsum]
  by_cases hAB : A ⊆ B
  · rw [← Finset.sum_filter]
    have hbij :
        ∑ S ∈ Finset.univ.filter (fun S : Finset J ↦ A ⊆ S ∧ S ⊆ B),
          (-1 : ℝ) ^ (B \ S).card =
          ∑ R ∈ (B \ A).powerset, (-1 : ℝ) ^ R.card := by
      refine Finset.sum_bij (fun S _ ↦ B \ S) ?_ ?_ ?_ ?_
      · intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨hAS, _⟩
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl hAS)
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h1 : S₁ ⊆ B := (Finset.mem_filter.mp hS₁).2.2
        have h2 : S₂ ⊆ B := (Finset.mem_filter.mp hS₂).2.2
        have h := congrArg (fun t ↦ B \ t) hEq
        simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using h
      · intro R hR
        have hRBA : R ⊆ B \ A := Finset.mem_powerset.mp hR
        have hRB : R ⊆ B := hRBA.trans Finset.sdiff_subset
        refine ⟨B \ R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.sdiff_subset⟩,
          Finset.sdiff_sdiff_eq_self hRB⟩
        intro j hjA
        refine Finset.mem_sdiff.mpr ⟨hAB hjA, fun hjR ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hRBA hjR)).2 hjA
      · intro S _; rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : B \ A = ∅ ↔ A = B := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hBA ↦ Finset.Subset.antisymm hAB hBA, fun h ↦ h ▸ Subset.rfl⟩
    simp [hiff]
  · have hne : A ≠ B := fun h ↦ hAB (h ▸ Subset.rfl)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hnot : ¬(A ⊆ S ∧ S ⊆ B) := fun h ↦ hAB (h.1.trans h.2)
    simp [hnot]

/-- Left inverse identity `patternMobiusInvMatrix J * patternMobiusMatrix J = 1`. -/
theorem patternMobiusInvMatrix_mul (J : Type*) [Fintype J] [DecidableEq J] :
    patternMobiusInvMatrix J * patternMobiusMatrix J = 1 := by
  ext m₁ m₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  set S₁ : Finset J := patternToFinsetEquiv J m₁
  set S₂ : Finset J := patternToFinsetEquiv J m₂
  have hsum :
      ∑ B : Finset J, patternMobiusInvMatrix J m₁ B * patternMobiusMatrix J B m₂ =
        ∑ B : Finset J, if S₁ ⊆ B ∧ B ⊆ S₂ then (-1 : ℝ) ^ (B \ S₁).card else 0 := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hsub : (∀ j ∈ B, m₂ j = true) ↔ B ⊆ S₂ := by
      simp [S₂, Finset.subset_iff]
    simp only [patternMobiusInvMatrix_apply, patternMobiusMatrix_apply, hsub]
    change (if S₁ ⊆ B then (-1 : ℝ) ^ (B \ S₁).card else 0) * (if B ⊆ S₂ then 1 else 0) = _
    by_cases h1 : S₁ ⊆ B <;> by_cases h2 : B ⊆ S₂ <;> simp [h1, h2]
  rw [hsum]
  by_cases h12 : S₁ ⊆ S₂
  · rw [← Finset.sum_filter]
    have hbij :
        ∑ B ∈ Finset.univ.filter (fun B : Finset J ↦ S₁ ⊆ B ∧ B ⊆ S₂),
          (-1 : ℝ) ^ (B \ S₁).card =
          ∑ R ∈ (S₂ \ S₁).powerset, (-1 : ℝ) ^ R.card := by
      refine Finset.sum_bij (fun B _ ↦ B \ S₁) ?_ ?_ ?_ ?_
      · intro B hB
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hB).2.2 Subset.rfl)
      · intro B₁ hB₁ B₂ hB₂ hEq
        have h1 : S₁ ⊆ B₁ := (Finset.mem_filter.mp hB₁).2.1
        have h2 : S₁ ⊆ B₂ := (Finset.mem_filter.mp hB₂).2.1
        have h := congrArg (fun t ↦ t ∪ S₁) hEq
        simpa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using h
      · intro R hR
        have hR' : R ⊆ S₂ \ S₁ := Finset.mem_powerset.mp hR
        have hdisj : Disjoint R S₁ :=
          Disjoint.mono_left hR' Finset.sdiff_disjoint
        refine ⟨R ∪ S₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
          Finset.union_subset (hR'.trans Finset.sdiff_subset) h12⟩, ?_⟩
        exact Finset.union_sdiff_cancel_right hdisj
      · intro B _; rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : S₂ \ S₁ = ∅ ↔ m₁ = m₂ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro h21
        exact (patternToFinsetEquiv J).injective (Finset.Subset.antisymm h12 h21)
      · intro hEq
        subst hEq
        exact Subset.rfl
    simp [hiff]
  · have hne : m₁ ≠ m₂ := fun h ↦ h12 (by simp [S₁, S₂, h])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    have hnot : ¬(S₁ ⊆ B ∧ B ⊆ S₂) := fun h ↦ h12 (h.1.trans h.2)
    simp [hnot]

/-- Every exact pattern indicator is recovered from monomial pattern factors via
`patternMobiusInvMatrix J`. -/
theorem patternIndicator_eq_sum_patternFactor {U J : Type*} [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) (i : U) (m : J → Bool) :
    patternIndicator M i m =
      ∑ A : Finset J, patternMobiusInvMatrix J m A * patternFactor M i A := by
  have h :
      ∑ A : Finset J, patternMobiusInvMatrix J m A * patternFactor M i A =
        ∑ m' : J → Bool,
          (patternMobiusInvMatrix J * patternMobiusMatrix J) m m' * patternIndicator M i m' := by
    simp_rw [patternFactor_eq_sum_patternIndicator, Finset.mul_sum, Matrix.mul_apply,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [h, patternMobiusInvMatrix_mul]
  simp [Matrix.one_apply, eq_comm]

/-- Square Möbius matrix (columns reindexed by `patternToFinsetEquiv J`) has unit determinant. -/
theorem isUnit_det_patternMobiusMatrix (J : Type*) [Fintype J] [DecidableEq J] :
    IsUnit ((patternMobiusMatrix J).submatrix id (patternToFinsetEquiv J).symm).det := by
  let Z : Matrix (Finset J) (Finset J) ℝ :=
    (patternMobiusMatrix J).submatrix id (patternToFinsetEquiv J).symm
  let Zinv : Matrix (Finset J) (Finset J) ℝ :=
    (patternMobiusInvMatrix J).submatrix (patternToFinsetEquiv J).symm id
  have hmul : Z * Zinv = 1 := by
    ext A B
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun (patternMobiusMatrix_mul_inv J) A) B
    rw [Matrix.mul_apply, ← (patternToFinsetEquiv J).symm.sum_comp] at h
    simpa [Z, Zinv] using h
  have hdet : Z.det * Zinv.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨Zinv.det, hdet⟩

/-- Column-space inclusion: completely observed covariates lie in the column space of constant
imputation for every imputation vector `c`. -/
theorem completeCovVec_colSpace_le_imputedCov {U J : Type*} [Fintype U] [Fintype J]
    (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) :
    ∃ C : Matrix J {j : J // j ∈ completeCovSet M} ℝ,
      ∀ i j, completeCovVec M x i j = ∑ k : J, imputedCov M x c i k * C k j := by
  classical
  refine ⟨Matrix.of fun k j ↦ if k = j.1 then 1 else 0, fun i j ↦ ?_⟩
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, completeCovVec_apply]
  exact (imputedCov_eq_of_mem_completeCovSet x c i j.2).symm

/-- Column-space inclusion: constant-imputed covariates lie in the column space of `mimCov`. -/
theorem imputedCov_colSpace_le_mimCov {U J : Type*} [Fintype J]
    (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) :
    ∃ C : Matrix (J ⊕ J) J ℝ,
      ∀ i j, imputedCov M x c i j = ∑ k : J ⊕ J, mimCov M x c i k * C k j := by
  classical
  refine ⟨Matrix.of fun k j ↦ match k with
    | Sum.inl k' => if k' = j then 1 else 0
    | Sum.inr _ => 0, fun i j ↦ ?_⟩
  rw [Fintype.sum_sum_type]
  simp

/-- Column-space inclusion: missingness-indicator covariates `mimCov` lie in the column space of
non-redundant pattern-aggregate covariates `patternAggCov`. -/
theorem mimCov_colSpace_le_patternAggCov {U J : Type*} [Fintype J] [DecidableEq J]
    (M : U → (J → Bool)) (x : U → (J → ℝ)) (c : J → ℝ) :
    ∃ C : Matrix (PatternAggIdx J) (J ⊕ J) ℝ,
      ∀ i k, mimCov M x c i k = ∑ l : PatternAggIdx J, patternAggCov M x c i l * C l k := by
  let idxMap : J ⊕ J → PatternAggIdx J
    | Sum.inl j => Sum.inr ⟨⟨j, ∅⟩, Finset.notMem_empty j⟩
    | Sum.inr j => Sum.inl ⟨{j}, Finset.singleton_nonempty j⟩
  refine ⟨Matrix.of fun l k ↦ if l = idxMap k then 1 else 0, fun i k ↦ ?_⟩
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  cases k with
  | inl j => simp [idxMap]
  | inr j => simp [idxMap]

end Algebra

/-! ### 4. Specializations to One and Two Covariates -/

section LowDim

/-- For a single covariate `J = Fin 1`, the observed-pattern count equals `|U|` minus the
missing-pattern count. -/
theorem patternCount_fin1_false_eq {U : Type*} [Fintype U] (M : U → (Fin 1 → Bool)) :
    patternCount M (fun _ ↦ false) = Fintype.card U - patternCount M (fun _ ↦ true) := by
  have hsum := sum_patternCount_eq_card M
  have huniv :
      (Finset.univ : Finset (Fin 1 → Bool)) = {(fun _ ↦ false), (fun _ ↦ true)} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hm : m 0 with
    | false =>
      left
      funext j
      rw [Fin.eq_zero j, hm]
    | true =>
      right
      funext j
      rw [Fin.eq_zero j, hm]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0
    contradiction
  rw [huniv, Finset.sum_pair hne] at hsum
  omega

/-- For `J = Fin 1`, the missing-pattern count equals the sum of missingness indicators. -/
theorem patternCount_fin1_true_eq_sum {U : Type*} [Fintype U] (M : U → (Fin 1 → Bool)) :
    (patternCount M (fun _ ↦ true) : ℝ) = ∑ i : U, boolInd (M i 0) := by
  have hset : patternSet M (fun _ ↦ true) = Finset.univ.filter fun i : U ↦ M i 0 = true := by
    ext i
    simp only [mem_patternSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext j; rw [Fin.eq_zero j, h]
  rw [patternCount_apply, hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases M i 0 <;> simp

/-- For `J = Fin 1`, the pattern-aggregate index set is in canonical bijection with `Fin 1 ⊕ Fin 1`
(swapping imputed covariates and missingness indicators). -/
def patternAggIdxFin1Equiv : PatternAggIdx (Fin 1) ≃ Fin 1 ⊕ Fin 1 where
  toFun
    | Sum.inl _ => Sum.inr 0
    | Sum.inr p => Sum.inl p.1.1
  invFun
    | Sum.inl j => Sum.inr ⟨⟨j, ∅⟩, Finset.notMem_empty j⟩
    | Sum.inr j => Sum.inl ⟨{j}, Finset.singleton_nonempty j⟩
  left_inv k := by
    rcases k with ⟨A, hA⟩ | ⟨⟨j, A⟩, hjA⟩
    · dsimp only
      congr 1
      apply Subtype.ext
      rcases hA with ⟨a, ha⟩
      ext b
      simp only [Finset.mem_singleton]
      constructor
      · intro hb; subst hb; rwa [← Fin.eq_zero a]
      · intro _; exact Fin.eq_zero b
    · dsimp only
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · ext b
        simp only [Finset.notMem_empty, false_iff]
        intro hb
        have hbj : b = j := by rw [Fin.eq_zero b, Fin.eq_zero j]
        exact hjA (hbj ▸ hb)
  right_inv k := by
    cases k with
    | inl j => rfl
    | inr j => exact congrArg Sum.inr (Fin.eq_zero j).symm

/-- Evaluation formula for `ProbabilityTheory.patternAggIdxFin1Equiv`. -/
theorem patternAggIdxFin1Equiv_apply (k : PatternAggIdx (Fin 1)) :
    patternAggIdxFin1Equiv k = match k with
      | Sum.inl _ => Sum.inr 0
      | Sum.inr p => Sum.inl p.1.1 := by
  cases k <;> rfl

/-- Forward evaluation of `patternAggIdxFin1Equiv` on the left summand. -/
@[simp] theorem patternAggIdxFin1Equiv_inl (A : {A : Finset (Fin 1) // A.Nonempty}) :
    patternAggIdxFin1Equiv (Sum.inl A) = Sum.inr 0 := by rfl

/-- Forward evaluation of `patternAggIdxFin1Equiv` on the right summand. -/
@[simp] theorem patternAggIdxFin1Equiv_inr (p : {p : Fin 1 × Finset (Fin 1) // p.1 ∉ p.2}) :
    patternAggIdxFin1Equiv (Sum.inr p) = Sum.inl p.1.1 := by rfl

/-- Inverse evaluation of `patternAggIdxFin1Equiv` on the left summand. -/
@[simp] theorem patternAggIdxFin1Equiv_symm_inl (j : Fin 1) :
    patternAggIdxFin1Equiv.symm (Sum.inl j) = Sum.inr ⟨⟨j, ∅⟩, Finset.notMem_empty j⟩ := by rfl

/-- Inverse evaluation of `patternAggIdxFin1Equiv` on the right summand. -/
@[simp] theorem patternAggIdxFin1Equiv_symm_inr (j : Fin 1) :
    patternAggIdxFin1Equiv.symm (Sum.inr j) = Sum.inl ⟨{j}, Finset.singleton_nonempty j⟩ := by rfl

/-- For `J = Fin 1`, `patternAggCov` coincides with `mimCov` up to the index bijection
`patternAggIdxFin1Equiv`. -/
theorem patternAggCov_fin1_eq_mimCov {U : Type*} (M : U → (Fin 1 → Bool))
    (x : U → (Fin 1 → ℝ)) (c : Fin 1 → ℝ) (i : U) (k : Fin 1 ⊕ Fin 1) :
    patternAggCov M x c i (patternAggIdxFin1Equiv.symm k) = mimCov M x c i k := by
  cases k with
  | inl j => simp
  | inr j => simp

/-- For `J = Fin 2`, the four binary pattern counts partition the population size
`Fintype.card U`. -/
theorem patternCount_fin2_sum {U : Type*} [Fintype U] (M : U → (Fin 2 → Bool)) :
    patternCount M ![false, false] + patternCount M ![false, true] +
      patternCount M ![true, false] + patternCount M ![true, true] = Fintype.card U := by
  have hsum := sum_patternCount_eq_card M
  have huniv :
      (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : m 0 <;> cases h1 : m 1
    · left; ext j; fin_cases j <;> simp [h0, h1]
    · right; left; ext j; fin_cases j <;> simp [h0, h1]
    · right; right; left; ext j; fin_cases j <;> simp [h0, h1]
    · right; right; right; ext j; fin_cases j <;> simp [h0, h1]
  rw [huniv] at hsum
  have h1 : ![false, false] ∉ ({![false, true], ![true, false], ![true, true]} :
      Finset (Fin 2 → Bool)) := by decide
  have h2 : ![false, true] ∉ ({![true, false], ![true, true]} :
      Finset (Fin 2 → Bool)) := by decide
  have h3 : ![true, false] ≠ (![true, true] : Fin 2 → Bool) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3] at hsum
  omega

/-- For `J = Fin 2`, the complete-case indicator expands as the product of the two availability
indicators. -/
theorem completeCaseInd_fin2 {U : Type*} (M : U → (Fin 2 → Bool)) (i : U) :
    completeCaseInd M i = (1 - boolInd (M i 0)) * (1 - boolInd (M i 1)) := by
  rw [completeCaseInd_eq_prod_availInd, Fin.prod_univ_two]
  simp [availInd_apply]

/-- Non-vacuity witness on four units with two covariates exhibiting all four missingness patterns
and exactly one complete case. -/
theorem exists_missingCov_fin2_witness :
    ∃ M : Fin 4 → (Fin 2 → Bool),
      (∀ m : Fin 2 → Bool, patternCount M m = 1) ∧
      presentPatterns M = Finset.univ ∧
      (completeCaseSet M).card = 1 := by
  refine ⟨![ ![false, false], ![false, true], ![true, false], ![true, true] ], ?_, ?_, ?_⟩
  · intro m
    cases h0 : m 0 <;> cases h1 : m 1
    · have hm : m = ![false, false] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
    · have hm : m = ![false, true] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
    · have hm : m = ![true, false] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
    · have hm : m = ![true, true] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
  · ext m
    simp only [mem_presentPatterns, Finset.mem_univ, iff_true]
    cases h0 : m 0 <;> cases h1 : m 1
    · have hm : m = ![false, false] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
    · have hm : m = ![false, true] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
    · have hm : m = ![true, false] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
    · have hm : m = ![true, true] := by ext j; fin_cases j <;> simp [h0, h1]
      subst hm; decide
  · decide

end LowDim

end ProbabilityTheory
