module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sheng–Suzuki Splitting Order Barrier and Yoshida–Forest Negative-Weight Analysis

Multi-stage exponential operator splitting on `n × n` real matrices, exact `4 × 4` nilpotent test
witnesses and third-order Taylor expansions, the Sheng–Suzuki staircase inequality, the universal
Sheng–Suzuki splitting order-3 barrier for nonnegative splitting weights, and the Yoshida–Forest
fourth-order composition weights together with their dissipative/parabolic positivity obstruction.

## Main declarations

- `NumericalAnalysis.expSplitProduct`, `NumericalAnalysis.IsConsistentSplitWeights`,
  `NumericalAnalysis.cumLeft`, `NumericalAnalysis.cumPrev`: multi-stage exponential splitting
  product, first-order weight consistency, and cumulative partial sums.
- `NumericalAnalysis.nilpChainA`, `NumericalAnalysis.nilpStepB`,
  `NumericalAnalysis.nilpChainA_pow_three`, `NumericalAnalysis.nilpStepB_sq`,
  `NumericalAnalysis.nilpStepB_mul_nilpChainA`,
  `NumericalAnalysis.nilpChainA_sq_mul_nilpStepB_apply`,
  `NumericalAnalysis.exp_smul_nilpChainA_add_nilpStepB_apply`,
  `NumericalAnalysis.expSplitProduct_nilpChainA_nilpStepB_apply`,
  `NumericalAnalysis.expSplitProduct_nilpStepB_nilpChainA_apply`,
  `NumericalAnalysis.expSplitProduct_comm_of_commute`: exact `4 × 4` nilpotent test matrices and
  closed-form `(0, 3)` polynomial evaluations for exact and split propagators.
- `NumericalAnalysis.shengSuzuki_staircase_strict_gt`: Sheng–Suzuki staircase inequality
  `2 / 3 < ∑ j, b j * (cumLeft a j) ^ 2 + ∑ i, a i * (cumPrev b i) ^ 2` for nonnegative consistent
  splitting weights.
- `NumericalAnalysis.not_orderThree_entrywise_of_nonneg_splittingWeights`,
  `NumericalAnalysis.not_orderThree_of_nonneg_splittingWeights`: Sheng–Suzuki order-3 barrier for
  arbitrary nonnegative splitting weights in both entrywise and `L∞` matrix operator norms.
- `NumericalAnalysis.yoshidaForestW1`, `NumericalAnalysis.yoshidaForestW2`,
  `NumericalAnalysis.yoshidaForestA`, `NumericalAnalysis.yoshidaForestB`,
  `NumericalAnalysis.yoshidaForestW1_pos`, `NumericalAnalysis.yoshidaForestW2_neg`,
  `NumericalAnalysis.yoshidaForest_sum_eq_one`,
  `NumericalAnalysis.yoshidaForest_cube_sum_eq_zero`,
  `NumericalAnalysis.expSplitProduct_yoshidaForest_nilpChainA_nilpStepB_apply`,
  `NumericalAnalysis.expSplitProduct_yoshidaForest_nilpStepB_nilpChainA_apply`,
  `NumericalAnalysis.one_lt_exp_neg_mul_yoshidaForestW2`,
  `NumericalAnalysis.one_lt_norm_exp_yoshidaForestW2_dissipative`: Yoshida–Forest weights,
  cancellation of third-order defects on nilpotent witnesses, and backward-substep amplification
  in dissipative systems.
-/

@[expose] public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### 1. Multi-Stage Exponential Splitting Products and Cumulative Sums -/

section SplitProductDefs

/-- Multi-stage exponential operator splitting product
`∏_{j=0}^{m-1} exp((a j * t) • A) * exp((b j * t) • B)` for `n × n` real matrices `A, B`,
stage weights `a, b : Fin m → ℝ`, and step size `t : ℝ`. -/
noncomputable def expSplitProduct {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {m : ℕ}
    (a b : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((List.finRange m).map fun j ↦
    NormedSpace.exp ((a j * t) • A) * NormedSpace.exp ((b j * t) • B)).prod

/-- Definitional unfolding of `expSplitProduct`. -/
lemma expSplitProduct_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {m : ℕ}
    (a b : Fin m → ℝ) (t : ℝ) :
    expSplitProduct A B a b t =
      ((List.finRange m).map fun j ↦
        NormedSpace.exp ((a j * t) • A) * NormedSpace.exp ((b j * t) • B)).prod :=
  rfl

/-- An empty-stage splitting product reduces to the identity matrix `1`. -/
@[simp, grind =]
lemma expSplitProduct_zero_stages {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin 0 → ℝ) (t : ℝ) : expSplitProduct A B a b t = 1 := by
  simp [expSplitProduct]

/-- Evaluating a splitting product at `t = 0` yields the identity matrix `1`. -/
@[simp, grind =]
lemma expSplitProduct_zero_time {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {m : ℕ}
    (a b : Fin m → ℝ) : expSplitProduct A B a b 0 = 1 := by
  simp [expSplitProduct, List.prod_eq_one]

/-- Last-stage decomposition of `expSplitProduct` over `m + 1` stages. -/
lemma expSplitProduct_succ_last {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (t : ℝ) :
    expSplitProduct A B a b t =
      expSplitProduct A B (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc) t *
        (NormedSpace.exp ((a (Fin.last m) * t) • A) *
          NormedSpace.exp ((b (Fin.last m) * t) • B)) := by
  simp [expSplitProduct, List.finRange_succ_last, List.map_append, List.prod_append,
    List.map_map, Function.comp_def]

/-- Single-stage Lie–Trotter formula for `expSplitProduct`. -/
lemma expSplitProduct_one {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin 1 → ℝ) (t : ℝ) :
    expSplitProduct A B a b t =
      NormedSpace.exp ((a 0 * t) • A) * NormedSpace.exp ((b 0 * t) • B) := by
  simp [expSplitProduct, List.finRange_succ]

/-- When `B = 0`, `expSplitProduct` collapses to `NormedSpace.exp ((t * ∑ i, a i) • A)`. -/
lemma expSplitProduct_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {m : ℕ}
    (a b : Fin m → ℝ) (t : ℝ) :
    expSplitProduct A 0 a b t = NormedSpace.exp ((t * ∑ i, a i) • A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [expSplitProduct_succ_last, ih, smul_zero, NormedSpace.exp_zero, Matrix.mul_one]
    have hcomm : Commute ((t * ∑ i : Fin m, a i.castSucc) • A) ((a (Fin.last m) * t) • A) :=
      ((Commute.refl A).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, Fin.sum_univ_castSucc]
    congr 2; ring

/-- When `A = 0`, `expSplitProduct` collapses to `NormedSpace.exp ((t * ∑ j, b j) • B)`. -/
lemma expSplitProduct_zero_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {m : ℕ}
    (a b : Fin m → ℝ) (t : ℝ) :
    expSplitProduct 0 B a b t = NormedSpace.exp ((t * ∑ j, b j) • B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [expSplitProduct_succ_last, ih, smul_zero, NormedSpace.exp_zero, Matrix.one_mul]
    have hcomm : Commute ((t * ∑ j : Fin m, b j.castSucc) • B) ((b (Fin.last m) * t) • B) :=
      ((Commute.refl B).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, Fin.sum_univ_castSucc]
    congr 2; ring

/-- First-order consistency of splitting weights: `∑ i, a i = 1` and `∑ j, b j = 1`. -/
def IsConsistentSplitWeights {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  (∑ i, a i = 1) ∧ (∑ j, b j = 1)

/-- Definitional unfolding of `IsConsistentSplitWeights`. -/
lemma isConsistentSplitWeights_def {m : ℕ} (a b : Fin m → ℝ) :
    IsConsistentSplitWeights a b = ((∑ i, a i = 1) ∧ (∑ j, b j = 1)) :=
  rfl

/-- Equivalence characterizing `IsConsistentSplitWeights`. -/
@[simp, grind =]
lemma isConsistentSplitWeights_iff {m : ℕ} {a b : Fin m → ℝ} :
    IsConsistentSplitWeights a b ↔ (∑ i, a i = 1) ∧ (∑ j, b j = 1) :=
  Iff.rfl

/-- Zero-stage weight families cannot be consistent. -/
theorem not_isConsistentSplitWeights_zero (a b : Fin 0 → ℝ) :
    ¬ IsConsistentSplitWeights a b := by
  simp

private lemma expSplitProduct_of_commute {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : Commute A B) {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    expSplitProduct A B a b t =
      NormedSpace.exp ((t * ∑ i, a i) • A + (t * ∑ j, b j) • B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [expSplitProduct_succ_last, ih]
    have hcomm_stage : Commute ((a (Fin.last m) * t) • A) ((b (Fin.last m) * t) • B) :=
      (hcomm.smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm_stage]
    have hcomm_prod : Commute ((t * ∑ i : Fin m, a i.castSucc) • A +
          (t * ∑ j : Fin m, b j.castSucc) • B)
        ((a (Fin.last m) * t) • A + (b (Fin.last m) * t) • B) := by
      refine Commute.add_left ?_ ?_
      · exact ((Commute.refl A).smul_left _).smul_right _ |>.add_right
          ((hcomm.smul_left _).smul_right _)
      · exact (hcomm.symm.smul_left _).smul_right _ |>.add_right
          (((Commute.refl B).smul_left _).smul_right _)
    rw [← Matrix.exp_add_of_commute _ _ hcomm_prod]
    congr 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [mul_add, add_smul]
    rw [show (a (Fin.last m) * t) • A = (t * a (Fin.last m)) • A by rw [mul_comm]]
    rw [show (b (Fin.last m) * t) • B = (t * b (Fin.last m)) • B by rw [mul_comm]]
    abel

/-- For commuting matrices `A, B` and consistent weights `a, b`, the multi-stage splitting
product is exact for all step sizes `t : ℝ`. -/
theorem expSplitProduct_comm_of_commute {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : Commute A B) {m : ℕ} {a b : Fin m → ℝ}
    (hcons : IsConsistentSplitWeights a b) (t : ℝ) :
    expSplitProduct A B a b t = NormedSpace.exp (t • (A + B)) := by
  rw [expSplitProduct_of_commute hcomm, hcons.1, hcons.2, mul_one, smul_add]

/-- Inclusive cumulative sum `S_j = ∑ i ≤ j, a i` of splitting weights `a : Fin m → ℝ`. -/
def cumLeft {m : ℕ} (a : Fin m → ℝ) (j : Fin m) : ℝ := ∑ i ∈ Finset.Iic j, a i

/-- Definitional equality unfolding `cumLeft`. -/
lemma cumLeft_def {m : ℕ} (a : Fin m → ℝ) :
    cumLeft a = fun j ↦ ∑ i ∈ Finset.Iic j, a i :=
  rfl

/-- Evaluation formula for `cumLeft`. -/
@[simp, grind =]
lemma cumLeft_apply {m : ℕ} (a : Fin m → ℝ) (j : Fin m) :
    cumLeft a j = ∑ i ∈ Finset.Iic j, a i :=
  rfl

/-- Strictly-preceding cumulative sum `T_i = ∑ j < i, b j` of splitting weights `b : Fin m → ℝ`. -/
def cumPrev {m : ℕ} (b : Fin m → ℝ) (i : Fin m) : ℝ := ∑ j ∈ Finset.Iio i, b j

/-- Definitional equality unfolding `cumPrev`. -/
lemma cumPrev_def {m : ℕ} (b : Fin m → ℝ) :
    cumPrev b = fun i ↦ ∑ j ∈ Finset.Iio i, b j :=
  rfl

/-- Evaluation formula for `cumPrev`. -/
@[simp, grind =]
lemma cumPrev_apply {m : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    cumPrev b i = ∑ j ∈ Finset.Iio i, b j :=
  rfl

/-- The strictly-preceding cumulative sum `cumPrev b 0` at index `0` equals `0`. -/
lemma cumPrev_zero {m : ℕ} (b : Fin (m + 1) → ℝ) : cumPrev b 0 = 0 := by
  rw [cumPrev_apply, show Finset.Iio (0 : Fin (m + 1)) = ∅ by ext j; simp]
  simp

/-- The inclusive cumulative sum `cumLeft a 0` at index `0` equals `a 0`. -/
lemma cumLeft_zero {m : ℕ} (a : Fin (m + 1) → ℝ) : cumLeft a 0 = a 0 := by
  rw [cumLeft_apply, show (Finset.Iic (0 : Fin (m + 1))) = {0} by
    ext i; simp]
  simp

private lemma cumLeft_last {m : ℕ} (a : Fin (m + 1) → ℝ) :
    cumLeft a (Fin.last m) = ∑ i, a i := by
  rw [cumLeft_apply, show Finset.Iic (Fin.last m) = Finset.univ by
    ext i; simp [Fin.le_last]]

private lemma cumLeft_castSucc {m : ℕ} (a : Fin (m + 1) → ℝ) (j : Fin m) :
    cumLeft (fun i : Fin m ↦ a i.castSucc) j = cumLeft a j.castSucc := by
  simp only [cumLeft_apply]
  refine Finset.sum_bij (fun i _ ↦ i.castSucc)
    (fun i hi ↦ Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hi)))
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    (fun k hk ↦ ?_)
    (fun _ _ ↦ rfl)
  have hk' : k.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp hk)
  exact ⟨⟨k.1, Nat.lt_of_le_of_lt hk' j.2⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hk'), rfl⟩

private lemma cumPrev_castSucc {m : ℕ} (b : Fin (m + 1) → ℝ) (i : Fin m) :
    cumPrev (fun j : Fin m ↦ b j.castSucc) i = cumPrev b i.castSucc := by
  simp only [cumPrev_apply]
  refine Finset.sum_bij (fun j _ ↦ j.castSucc)
    (fun j hj ↦ Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hj)))
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    (fun k hk ↦ ?_)
    (fun _ _ ↦ rfl)
  have hk' : k.1 < i.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hk)
  exact ⟨⟨k.1, Nat.lt_trans hk' i.2⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr hk'), rfl⟩

private lemma cumPrev_last {m : ℕ} (b : Fin (m + 1) → ℝ) :
    cumPrev b (Fin.last m) = ∑ j : Fin m, b j.castSucc := by
  rw [cumPrev_apply]
  symm
  refine Finset.sum_bij (fun j _ ↦ j.castSucc)
    (fun j _ ↦ Finset.mem_Iio.mpr (Fin.castSucc_lt_last j))
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    (fun k hk ↦ ?_)
    (fun _ _ ↦ rfl)
  have hk' : k.1 < m := Fin.lt_def.mp (Finset.mem_Iio.mp hk)
  exact ⟨⟨k.1, hk'⟩, Finset.mem_univ _, rfl⟩

private lemma cumPrev_succ_eq_cumLeft_castSucc {m : ℕ} (a : Fin (m + 1) → ℝ) (j : Fin m) :
    cumPrev a j.succ = cumLeft a j.castSucc := by
  rw [cumPrev_apply, cumLeft_apply]
  congr 1

private lemma cumLeft_eq_cumPrev_add {m : ℕ} (a : Fin m → ℝ) (i : Fin m) :
    cumLeft a i = cumPrev a i + a i := by
  rw [cumLeft_apply, cumPrev_apply]
  have hsub : Finset.Iic i = insert i (Finset.Iio i) := by
    ext k; simp [le_iff_lt_or_eq, or_comm]
  rw [hsub, Finset.sum_insert (Finset.notMem_Iio_self), add_comm]

private lemma cumPrev_le_cumLeft {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (i : Fin m) :
    cumPrev a i ≤ cumLeft a i := by
  rw [cumLeft_eq_cumPrev_add]
  linarith [ha i]

end SplitProductDefs

/-! ### 2. Exact `4 × 4` Nilpotent Test Witnesses and Polynomial Evaluations -/

section NilpotentWitnesses

/-- `4 × 4` nilpotent chain test matrix `E_{0,1} + E_{1,2}` satisfying `nilpChainA ^ 3 = 0`. -/
def nilpChainA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then 1 else 0

/-- Definitional unfolding of `nilpChainA`. -/
lemma nilpChainA_def :
    nilpChainA = Matrix.of fun i j : Fin 4 ↦
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `nilpChainA`. -/
@[simp, grind =]
lemma nilpChainA_apply (i j : Fin 4) :
    nilpChainA i j = if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then (1 : ℝ) else 0 :=
  rfl

/-- `4 × 4` nilpotent step test matrix `E_{2,3}` satisfying `nilpStepB ^ 2 = 0` and
`nilpStepB * nilpChainA = 0`. -/
def nilpStepB : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 2 ∧ j.1 = 3 then 1 else 0

/-- Definitional unfolding of `nilpStepB`. -/
lemma nilpStepB_def :
    nilpStepB = Matrix.of fun i j : Fin 4 ↦ if i.1 = 2 ∧ j.1 = 3 then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `nilpStepB`. -/
@[simp, grind =]
lemma nilpStepB_apply (i j : Fin 4) :
    nilpStepB i j = if i.1 = 2 ∧ j.1 = 3 then (1 : ℝ) else 0 :=
  rfl

/-- `nilpChainA` is nilpotent of index at most `3`. -/
theorem nilpChainA_pow_three : nilpChainA ^ 3 = 0 := by
  ext i j
  rw [pow_succ, pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `nilpStepB` is square-zero. -/
theorem nilpStepB_sq : nilpStepB ^ 2 = 0 := by
  ext i j
  rw [pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `nilpStepB * nilpChainA = 0`. -/
theorem nilpStepB_mul_nilpChainA : nilpStepB * nilpChainA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The `(0, 3)` entry of `nilpChainA ^ 2 * nilpStepB` equals `1`. -/
theorem nilpChainA_sq_mul_nilpStepB_apply : (nilpChainA ^ 2 * nilpStepB) 0 3 = 1 := by
  rw [pow_two]
  simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma exp_eq_sum_of_pow_eq_zero {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hk : M ^ k = 0) :
    NormedSpace.exp M = ∑ i ∈ Finset.range k, ((i.factorial : ℝ)⁻¹) • M ^ i := by
  rw [NormedSpace.exp_eq_tsum_rat]
  refine (tsum_eq_sum fun i hi ↦ ?_).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  · have hi' : k ≤ i := by simpa [Finset.mem_range] using hi
    rw [pow_eq_zero_of_le hi' hk, smul_zero]
  · ext r c
    simp only [Matrix.smul_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, smul_eq_mul]

private lemma nilpChainA_add_nilpStepB_pow_four : (nilpChainA + nilpStepB) ^ 4 = 0 := by
  ext i j
  rw [show (nilpChainA + nilpStepB) ^ 4 =
      (nilpChainA + nilpStepB) ^ 2 * (nilpChainA + nilpStepB) ^ 2 by rw [← pow_add]]
  rw [pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact `(0, 3)` entry of `NormedSpace.exp (t • (nilpChainA + nilpStepB))`. -/
theorem exp_smul_nilpChainA_add_nilpStepB_apply (t : ℝ) :
    (NormedSpace.exp (t • (nilpChainA + nilpStepB))) 0 3 = t ^ 3 / 6 := by
  have hpow : (t • (nilpChainA + nilpStepB)) ^ 4 = 0 := by
    rw [smul_pow, nilpChainA_add_nilpStepB_pow_four, smul_zero]
  rw [exp_eq_sum_of_pow_eq_zero hpow]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pow_zero, pow_one,
    Nat.factorial_zero, Nat.cast_one, inv_one, Nat.factorial_one,
    Matrix.add_apply, nilpChainA_apply, nilpStepB_apply]
  have h2 : ((t • (nilpChainA + nilpStepB)) ^ 2) 0 3 = 0 := by
    rw [pow_two]
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h3 : ((t • (nilpChainA + nilpStepB)) ^ 3) 0 3 = t ^ 3 := by
    rw [pow_succ, pow_two]
    simp [Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [h2, h3]
  norm_num
  ring

private noncomputable def splitWitnessMat (x y z w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 3 => 1
    | 0, 1 => x
    | 1, 2 => x
    | 0, 2 => x ^ 2 / 2
    | 2, 3 => y
    | 1, 3 => z
    | 0, 3 => w
    | _, _ => 0

private lemma splitWitnessMat_zero : splitWitnessMat 0 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitWitnessMat]

private lemma splitWitnessMat_mul_left_expA (x y z w s : ℝ) :
    splitWitnessMat x y z w * splitWitnessMat s 0 0 0 =
      splitWitnessMat (x + s) y z w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, splitWitnessMat] <;> ring

private lemma splitWitnessMat_mul_expB (x y z w u : ℝ) :
    splitWitnessMat x y z w * splitWitnessMat 0 u 0 0 =
      splitWitnessMat x (y + u) (z + x * u) (w + (x ^ 2 / 2) * u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, splitWitnessMat] <;> ring

private lemma exp_smul_nilpChainA_eq (s : ℝ) :
    NormedSpace.exp (s • nilpChainA) = splitWitnessMat s 0 0 0 := by
  have hpow : (s • nilpChainA) ^ 3 = 0 := by
    rw [smul_pow, nilpChainA_pow_three, smul_zero]
  rw [exp_eq_sum_of_pow_eq_zero hpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ, pow_two, Matrix.mul_apply, Fin.sum_univ_four,
      splitWitnessMat]; ring

private lemma exp_smul_nilpStepB_eq (u : ℝ) :
    NormedSpace.exp (u • nilpStepB) = splitWitnessMat 0 u 0 0 := by
  have hpow : (u • nilpStepB) ^ 2 = 0 := by
    rw [smul_pow, nilpStepB_sq, smul_zero]
  rw [exp_eq_sum_of_pow_eq_zero hpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ, splitWitnessMat]

private lemma expSplitProduct_nilpChainA_nilpStepB_eq {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    ∃ z : ℝ, expSplitProduct nilpChainA nilpStepB a b t =
      splitWitnessMat (t * ∑ i, a i) (t * ∑ j, b j) z
        ((t ^ 3 / 2) * ∑ j : Fin m, b j * (cumLeft a j) ^ 2) := by
  induction m with
  | zero => exact ⟨0, by simp [splitWitnessMat_zero]⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)
    rw [expSplitProduct_succ_last, hz, exp_smul_nilpChainA_eq, exp_smul_nilpStepB_eq,
      ← Matrix.mul_assoc, splitWitnessMat_mul_left_expA, splitWitnessMat_mul_expB]
    refine ⟨z + (t * ∑ i : Fin m, a i.castSucc + a (Fin.last m) * t) * (b (Fin.last m) * t), ?_⟩
    have hx : t * ∑ i : Fin m, a i.castSucc + a (Fin.last m) * t = t * ∑ i : Fin (m + 1), a i := by
      rw [Fin.sum_univ_castSucc]; ring
    have hy : t * ∑ j : Fin m, b j.castSucc + b (Fin.last m) * t = t * ∑ j : Fin (m + 1), b j := by
      rw [Fin.sum_univ_castSucc]; ring
    rw [hx, hy]
    congr 1
    simp_rw [cumLeft_castSucc]
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) ↦ b j * (cumLeft a j) ^ 2),
      ← cumLeft_last a]
    ring

/-- Exact `(0, 3)` polynomial evaluation of `expSplitProduct nilpChainA nilpStepB a b t`. -/
theorem expSplitProduct_nilpChainA_nilpStepB_apply {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    (expSplitProduct nilpChainA nilpStepB a b t) 0 3 =
      (t ^ 3 / 2) * ∑ j : Fin m, b j * (cumLeft a j) ^ 2 := by
  obtain ⟨z, hz⟩ := expSplitProduct_nilpChainA_nilpStepB_eq a b t
  rw [hz]
  rfl

private lemma expSplitProduct_nilpStepB_nilpChainA_eq {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    ∃ z : ℝ, expSplitProduct nilpStepB nilpChainA a b t =
      splitWitnessMat (t * ∑ j, b j) (t * ∑ i, a i) z
        ((t ^ 3 / 2) * ∑ i : Fin m, a i * (cumPrev b i) ^ 2) := by
  induction m with
  | zero => exact ⟨0, by simp [splitWitnessMat_zero]⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih (fun i ↦ a i.castSucc) (fun j ↦ b j.castSucc)
    rw [expSplitProduct_succ_last, hz, exp_smul_nilpStepB_eq, exp_smul_nilpChainA_eq,
      ← Matrix.mul_assoc, splitWitnessMat_mul_expB, splitWitnessMat_mul_left_expA]
    refine ⟨z + (t * ∑ j : Fin m, b j.castSucc) * (a (Fin.last m) * t), ?_⟩
    have hx : t * ∑ j : Fin m, b j.castSucc + b (Fin.last m) * t = t * ∑ j : Fin (m + 1), b j := by
      rw [Fin.sum_univ_castSucc]; ring
    have hy : t * ∑ i : Fin m, a i.castSucc + a (Fin.last m) * t = t * ∑ i : Fin (m + 1), a i := by
      rw [Fin.sum_univ_castSucc]; ring
    have hw : (t ^ 3 / 2) * ∑ i : Fin m, a i.castSucc *
          (cumPrev (fun j : Fin m ↦ b j.castSucc) i) ^ 2 +
          ((t * ∑ j : Fin m, b j.castSucc) ^ 2 / 2) * (a (Fin.last m) * t) =
        (t ^ 3 / 2) * ∑ i : Fin (m + 1), a i * (cumPrev b i) ^ 2 := by
      simp_rw [cumPrev_castSucc]
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ a i * (cumPrev b i) ^ 2),
        ← cumPrev_last b]
      ring
    rw [hx, hy, hw]

/-- Exact `(0, 3)` polynomial evaluation of `expSplitProduct nilpStepB nilpChainA a b t`. -/
theorem expSplitProduct_nilpStepB_nilpChainA_apply {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :
    (expSplitProduct nilpStepB nilpChainA a b t) 0 3 =
      (t ^ 3 / 2) * ∑ i : Fin m, a i * (cumPrev b i) ^ 2 := by
  obtain ⟨z, hz⟩ := expSplitProduct_nilpStepB_nilpChainA_eq a b t
  rw [hz]
  rfl

end NilpotentWitnesses

/-! ### 3. The Sheng–Suzuki Staircase Inequality -/

section StaircaseInequality

private lemma integral_min_left_sq {q x : ℝ} (hx0 : 0 ≤ x) (hxq : x ≤ q) :
    ∫ y in (0 : ℝ)..q, min x y = q * x - x ^ 2 / 2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ ↦ min x y) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_const.min continuous_id).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x q)]
  have h1 : ∫ y in (0 : ℝ)..x, min x y = ∫ y in (0 : ℝ)..x, y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hx0] at hy
    exact min_eq_right hy.2
  have h2 : ∫ y in x..q, min x y = ∫ _ in x..q, x := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hxq] at hy
    exact min_eq_left hy.1
  rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma double_integral_min_box {q : ℝ} (hq : 0 ≤ q) :
    ∫ x in (0 : ℝ)..q, ∫ y in (0 : ℝ)..q, min x y = q ^ 3 / 3 := by
  have hcongr : ∫ x in (0 : ℝ)..q, (∫ y in (0 : ℝ)..q, min x y) =
      ∫ x in (0 : ℝ)..q, (q * x - x ^ 2 / 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hq] at hx
    exact integral_min_left_sq hx.1 hx.2
  rw [hcongr]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ q * x) MeasureTheory.volume 0 q :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 q
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 / 2) MeasureTheory.volume 0 q :=
    ((continuous_pow 2).div_const 2).intervalIntegrable 0 q
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_div, integral_pow]
  norm_num
  ring

private lemma abs_min_sub_min_le_abs (x₁ x₂ y : ℝ) : |min x₁ y - min x₂ y| ≤ |x₁ - x₂| := by
  rw [abs_le]
  constructor <;> cases min_cases x₁ y <;> cases min_cases x₂ y <;>
    linarith [le_abs_self (x₁ - x₂), neg_le_abs (x₁ - x₂)]

private lemma continuous_integral_min (c d : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ y in c..d, min x y) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  set L : ℝ := max |d - c| 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / L, div_pos hε hL, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hsub : (∫ y in c..d, min x y) - (∫ y in c..d, min x₀ y) =
      ∫ y in c..d, (min x y - min x₀ y) :=
    (intervalIntegral.integral_sub
      ((continuous_const.min continuous_id).intervalIntegrable c d)
      ((continuous_const.min continuous_id).intervalIntegrable c d)).symm
  have hbound : ‖∫ y in c..d, (min x y - min x₀ y)‖ ≤ |x - x₀| * |d - c| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y _ ↦
      abs_min_sub_min_le_abs x x₀ y
  rw [hsub]
  calc
    |∫ y in c..d, (min x y - min x₀ y)| ≤ |x - x₀| * |d - c| := hbound
    _ ≤ |x - x₀| * L := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
    _ < (ε / L) * L := mul_lt_mul_of_pos_right hx hL
    _ = ε := div_mul_cancel₀ ε hL.ne'

private lemma Iic_succ_eq_insert {k : ℕ} (j : Fin k) :
    Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def]
  have hv1 : j.succ.1 = j.1 + 1 := Fin.val_succ j
  have hv2 : j.castSucc.1 = j.1 := Fin.val_castSucc j
  omega

private lemma Iio_succ_eq_insert {k : ℕ} (i : Fin k) :
    Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
  ext j
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def]
  have hv1 : i.succ.1 = i.1 + 1 := Fin.val_succ i
  have hv2 : i.castSucc.1 = i.1 := Fin.val_castSucc i
  omega

private lemma sum_intervalIntegral_cum {k : ℕ} (a : Fin (k + 1) → ℝ)
    (ha_sum : ∑ i, a i = 1) {f : ℝ → ℝ} (hf : Continuous f) :
    ∑ i : Fin (k + 1), ∫ x in (cumPrev a i)..(cumLeft a i), f x = ∫ x in (0 : ℝ)..1, f x := by
  have hpart : ∀ j : Fin (k + 1),
      ∑ i ∈ Finset.Iic j, ∫ x in (cumPrev a i)..(cumLeft a i), f x =
        ∫ x in (0 : ℝ)..(cumLeft a j), f x := by
    refine Fin.induction ?_ ?_
    · rw [show Finset.Iic (0 : Fin (k + 1)) = {0} by ext i; simp,
        Finset.sum_singleton, cumPrev_zero]
    · intro j ih
      have hnot : j.succ ∉ Finset.Iic j.castSucc := by
        simp [Finset.mem_Iic, Fin.le_def]
      rw [Iic_succ_eq_insert, Finset.sum_insert hnot, ih, cumPrev_succ_eq_cumLeft_castSucc,
        add_comm, intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hlast := hpart (Fin.last k)
  rw [show Finset.Iic (Fin.last k) = Finset.univ by ext i; simp [Fin.le_last],
    cumLeft_last, ha_sum] at hlast
  exact hlast

private lemma sum_sq_diff_Iic {k : ℕ} (a : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    ∑ i ∈ Finset.Iic j, ((cumLeft a i) ^ 2 - (cumPrev a i) ^ 2) = (cumLeft a j) ^ 2 := by
  induction j using Fin.induction with
  | zero =>
    rw [show Finset.Iic (0 : Fin (k + 1)) = {0} by ext i; simp,
      Finset.sum_singleton, cumPrev_zero]
    ring
  | succ j ih =>
    have hnot : j.succ ∉ Finset.Iic j.castSucc := by
      simp [Finset.mem_Iic, Fin.le_def]
    rw [Iic_succ_eq_insert, Finset.sum_insert hnot, ih, cumPrev_succ_eq_cumLeft_castSucc]
    ring

private lemma sum_sq_diff_Iio {k : ℕ} (b : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    ∑ j ∈ Finset.Iio i, ((cumLeft b j) ^ 2 - (cumPrev b j) ^ 2) = (cumPrev b i) ^ 2 := by
  induction i using Fin.induction with
  | zero =>
    rw [show Finset.Iio (0 : Fin (k + 1)) = ∅ by ext j; simp,
      Finset.sum_empty, cumPrev_zero]
    ring
  | succ i ih =>
    have hnot : i.castSucc ∉ Finset.Iio i.castSucc := by
      simp [Finset.mem_Iio]
    rw [Iio_succ_eq_insert, Finset.sum_insert hnot, ih, cumPrev_succ_eq_cumLeft_castSucc]
    ring

private lemma cell_integral_le_left {u v c d : ℝ} (huv : u ≤ v) (hcd : c ≤ d) :
    ∫ x in u..v, ∫ y in c..d, min x y ≤ (d - c) * ((v ^ 2 - u ^ 2) / 2) := by
  have hint : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ ↦ min x y) MeasureTheory.volume c d :=
    fun x ↦ (continuous_const.min continuous_id).intervalIntegrable c d
  have hinner : ∀ x : ℝ, ∫ y in c..d, min x y ≤ (d - c) * x := fun x ↦ by
    calc
      ∫ y in c..d, min x y ≤ ∫ _ in c..d, x :=
        intervalIntegral.integral_mono_on hcd (hint x)
          (continuous_const.intervalIntegrable c d) fun y _ ↦ min_le_left x y
      _ = (d - c) * x := by rw [intervalIntegral.integral_const, smul_eq_mul]
  calc
    ∫ x in u..v, ∫ y in c..d, min x y
        ≤ ∫ x in u..v, (d - c) * x :=
      intervalIntegral.integral_mono_on huv
        ((continuous_integral_min c d).intervalIntegrable u v)
        ((continuous_const.mul continuous_id).intervalIntegrable u v) fun x _ ↦ hinner x
    _ = (d - c) * ((v ^ 2 - u ^ 2) / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]

private lemma cell_integral_le_right {u v c d : ℝ} (huv : u ≤ v) (hcd : c ≤ d) :
    ∫ x in u..v, ∫ y in c..d, min x y ≤ (v - u) * ((d ^ 2 - c ^ 2) / 2) := by
  have hint : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ ↦ min x y) MeasureTheory.volume c d :=
    fun x ↦ (continuous_const.min continuous_id).intervalIntegrable c d
  have hinner : ∀ x : ℝ, ∫ y in c..d, min x y ≤ (d ^ 2 - c ^ 2) / 2 := fun x ↦ by
    calc
      ∫ y in c..d, min x y ≤ ∫ y in c..d, y :=
        intervalIntegral.integral_mono_on hcd (hint x)
          (continuous_id.intervalIntegrable c d) fun y _ ↦ min_le_right x y
      _ = (d ^ 2 - c ^ 2) / 2 := integral_id
  calc
    ∫ x in u..v, ∫ y in c..d, min x y
        ≤ ∫ _ in u..v, (d ^ 2 - c ^ 2) / 2 :=
      intervalIntegral.integral_mono_on huv
        ((continuous_integral_min c d).intervalIntegrable u v)
        (continuous_const.intervalIntegrable u v) fun x _ ↦ hinner x
    _ = (v - u) * ((d ^ 2 - c ^ 2) / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma box_split_decomp {A B q : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ∫ x in (0 : ℝ)..A, ∫ y in (0 : ℝ)..B, f x y =
      (∫ x in (0 : ℝ)..q, ∫ y in (0 : ℝ)..q, f x y) +
        (∫ x in (0 : ℝ)..q, ∫ y in q..B, f x y) +
          (∫ x in q..A, ∫ y in (0 : ℝ)..B, f x y) := by
  have hf_y : ∀ x a b : ℝ, IntervalIntegrable (fun y ↦ f x y) MeasureTheory.volume a b :=
    fun x a b ↦ (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have h_cont_int : ∀ a b : ℝ, Continuous (fun x ↦ ∫ y in a..b, f x y) := fun a b ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b
  have houter : ∫ x in (0 : ℝ)..A, ∫ y in (0 : ℝ)..B, f x y =
      (∫ x in (0 : ℝ)..q, ∫ y in (0 : ℝ)..B, f x y) +
        (∫ x in q..A, ∫ y in (0 : ℝ)..B, f x y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((h_cont_int 0 B).intervalIntegrable 0 q)
      ((h_cont_int 0 B).intervalIntegrable q A)).symm
  have hinner : ∫ x in (0 : ℝ)..q, ∫ y in (0 : ℝ)..B, f x y =
      (∫ x in (0 : ℝ)..q, ∫ y in (0 : ℝ)..q, f x y) +
        (∫ x in (0 : ℝ)..q, ∫ y in q..B, f x y) := by
    rw [← intervalIntegral.integral_add
      ((h_cont_int 0 q).intervalIntegrable 0 q)
      ((h_cont_int q B).intervalIntegrable 0 q)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact (intervalIntegral.integral_add_adjacent_intervals (hf_y x 0 q) (hf_y x q B)).symm
  rw [houter, hinner]

private lemma corner_integral_le_left {A B q : ℝ} (hq : 0 ≤ q) (hqA : q ≤ A) (hqB : q ≤ B) :
    ∫ x in (0 : ℝ)..A, ∫ y in (0 : ℝ)..B, min x y ≤ B * (A ^ 2 / 2) - q ^ 3 / 6 := by
  have hmin_cont : Continuous (fun p : ℝ × ℝ ↦ min p.1 p.2) := continuous_fst.min continuous_snd
  rw [box_split_decomp (q := q) (fun x y ↦ min x y) hmin_cont]
  have h1 : ∫ x in (0 : ℝ)..q, ∫ y in (0 : ℝ)..q, min x y = q ^ 3 / 3 :=
    double_integral_min_box hq
  have h2 : ∫ x in (0 : ℝ)..q, ∫ y in q..B, min x y ≤ (B - q) * ((q ^ 2 - 0 ^ 2) / 2) :=
    cell_integral_le_left hq hqB
  have h3 : ∫ x in q..A, ∫ y in (0 : ℝ)..B, min x y ≤ (B - 0) * ((A ^ 2 - q ^ 2) / 2) :=
    cell_integral_le_left hqA (hq.trans hqB)
  linarith

private lemma corner_integral_le_right {A B q : ℝ} (hq : 0 ≤ q) (hqA : q ≤ A) (hqB : q ≤ B) :
    ∫ x in (0 : ℝ)..A, ∫ y in (0 : ℝ)..B, min x y ≤ A * (B ^ 2 / 2) - q ^ 3 / 6 := by
  have hmin_cont : Continuous (fun p : ℝ × ℝ ↦ min p.1 p.2) := continuous_fst.min continuous_snd
  rw [box_split_decomp (q := q) (fun x y ↦ min x y) hmin_cont]
  have h1 : ∫ x in (0 : ℝ)..q, ∫ y in (0 : ℝ)..q, min x y = q ^ 3 / 3 :=
    double_integral_min_box hq
  have h2 : ∫ x in (0 : ℝ)..q, ∫ y in q..B, min x y ≤ (q - 0) * ((B ^ 2 - q ^ 2) / 2) :=
    cell_integral_le_right hq hqB
  have h3 : ∫ x in q..A, ∫ y in (0 : ℝ)..B, min x y ≤ (A - q) * ((B ^ 2 - 0 ^ 2) / 2) :=
    cell_integral_le_right hqA (hq.trans hqB)
  linarith

private lemma sum_cells_eq_one_third {k : ℕ} (a b : Fin (k + 1) → ℝ)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) :
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      ∫ x in (cumPrev a i)..(cumLeft a i), ∫ y in (cumPrev b j)..(cumLeft b j), min x y =
        1 / 3 := by
  have hinner_sum : ∀ x : ℝ,
      ∑ j : Fin (k + 1), ∫ y in (cumPrev b j)..(cumLeft b j), min x y =
        ∫ y in (0 : ℝ)..1, min x y := fun x ↦
    sum_intervalIntegral_cum b hb_sum (continuous_const.min continuous_id)
  have hswap :
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          ∫ x in (cumPrev a i)..(cumLeft a i),
            ∫ y in (cumPrev b j)..(cumLeft b j), min x y =
        ∑ i : Fin (k + 1), ∫ x in (cumPrev a i)..(cumLeft a i),
          ∑ j : Fin (k + 1), ∫ y in (cumPrev b j)..(cumLeft b j), min x y := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← intervalIntegral.integral_finsetSum fun j _ ↦
      (continuous_integral_min (cumPrev b j) (cumLeft b j)).intervalIntegrable _ _]
  rw [hswap]
  simp_rw [hinner_sum]
  rw [sum_intervalIntegral_cum a ha_sum (continuous_integral_min 0 1)]
  simpa using double_integral_min_box zero_le_one

private lemma sum_upper_eq_half {k : ℕ} (a b : Fin (k + 1) → ℝ) :
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      (if i ≤ j then b j * ((cumLeft a i) ^ 2 - (cumPrev a i) ^ 2) / 2
        else a i * ((cumLeft b j) ^ 2 - (cumPrev b j) ^ 2) / 2) =
      ((∑ j : Fin (k + 1), b j * (cumLeft a j) ^ 2) +
        (∑ i : Fin (k + 1), a i * (cumPrev b i) ^ 2)) / 2 := by
  have hsplit : ∀ i j : Fin (k + 1),
      (if i ≤ j then b j * ((cumLeft a i) ^ 2 - (cumPrev a i) ^ 2) / 2
        else a i * ((cumLeft b j) ^ 2 - (cumPrev b j) ^ 2) / 2) =
      (if i ≤ j then b j * ((cumLeft a i) ^ 2 - (cumPrev a i) ^ 2) / 2 else 0) +
      (if j < i then a i * ((cumLeft b j) ^ 2 - (cumPrev b j) ^ 2) / 2 else 0) := fun i j ↦ by
    by_cases hij : i ≤ j
    · simp [hij, not_lt_of_ge hij]
    · simp [hij, lt_of_not_ge hij]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hleft_sum :
      (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if i ≤ j then b j * ((cumLeft a i) ^ 2 - (cumPrev a i) ^ 2) / 2 else 0) =
        (∑ j : Fin (k + 1), b j * (cumLeft a j) ^ 2) / 2 := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, show Finset.univ.filter (fun i : Fin (k + 1) ↦ i ≤ j) =
        Finset.Iic j by ext i; simp]
    simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, sum_sq_diff_Iic a j]
  have hright_sum :
      (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if j < i then a i * ((cumLeft b j) ^ 2 - (cumPrev b j) ^ 2) / 2 else 0) =
        (∑ i : Fin (k + 1), a i * (cumPrev b i) ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i) =
        Finset.Iio i by ext j; simp]
    simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, sum_sq_diff_Iio b i]
  rw [hleft_sum, hright_sum]
  ring

private lemma exists_first_pos_weight {k : ℕ} {w : Fin (k + 1) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ∃ i₀ : Fin (k + 1), 0 < w i₀ ∧ cumPrev w i₀ = 0 ∧ cumLeft w i₀ = w i₀ := by
  have hne : (Finset.univ.filter (fun i : Fin (k + 1) ↦ 0 < w i)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hw0 : ∀ i : Fin (k + 1), w i = 0 := fun i ↦ by
      have hi : ¬ 0 < w i := fun hpos ↦
        Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      exact le_antisymm (not_lt.mp hi) (hw i)
    simp [hw0] at hw_sum
  let i₀ : Fin (k + 1) := (Finset.univ.filter (fun i : Fin (k + 1) ↦ 0 < w i)).min' hne
  have hi₀_pos : 0 < w i₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hi₀_prev : cumPrev w i₀ = 0 := by
    rw [cumPrev_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : ¬ 0 < w i := fun hpos ↦ not_le_of_gt (Finset.mem_Iio.mp hi)
      (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
    exact le_antisymm (not_lt.mp hnot) (hw i)
  exact ⟨i₀, hi₀_pos, hi₀_prev, by rw [cumLeft_eq_cumPrev_add, hi₀_prev, zero_add]⟩

/-- **Sheng–Suzuki Staircase Inequality**: for any nonnegative consistent splitting weights
`a, b : Fin m → ℝ`,
`2 / 3 < (∑ j : Fin m, b j * (cumLeft a j) ^ 2) + (∑ i : Fin m, a i * (cumPrev b i) ^ 2)`. -/
theorem shengSuzuki_staircase_strict_gt {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) :
    (2 : ℝ) / 3 <
      (∑ j : Fin m, b j * (cumLeft a j) ^ 2) + (∑ i : Fin m, a i * (cumPrev b i) ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp at ha_sum
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i₀, hi₀_pos, hi₀_prev, hi₀_left⟩ := exists_first_pos_weight ha ha_sum
  obtain ⟨j₀, hj₀_pos, hj₀_prev, hj₀_left⟩ := exists_first_pos_weight hb hb_sum
  let q : ℝ := min (a i₀) (b j₀)
  have hq_pos : 0 < q := lt_min hi₀_pos hj₀_pos
  let cellI : Fin (k + 1) → Fin (k + 1) → ℝ :=
    fun i j ↦ ∫ x in (cumPrev a i)..(cumLeft a i), ∫ y in (cumPrev b j)..(cumLeft b j), min x y
  let upperU : Fin (k + 1) → Fin (k + 1) → ℝ := fun i j ↦
    if i ≤ j then b j * ((cumLeft a i) ^ 2 - (cumPrev a i) ^ 2) / 2
    else a i * ((cumLeft b j) ^ 2 - (cumPrev b j) ^ 2) / 2
  have hcell_le : ∀ i j : Fin (k + 1), cellI i j ≤ upperU i j := fun i j ↦ by
    dsimp only [cellI, upperU]
    split_ifs with hij
    · have h := cell_integral_le_left (cumPrev_le_cumLeft ha i) (cumPrev_le_cumLeft hb j)
      rw [show cumLeft b j - cumPrev b j = b j by rw [cumLeft_eq_cumPrev_add]; ring] at h
      linarith
    · have h := cell_integral_le_right (cumPrev_le_cumLeft ha i) (cumPrev_le_cumLeft hb j)
      rw [show cumLeft a i - cumPrev a i = a i by rw [cumLeft_eq_cumPrev_add]; ring] at h
      linarith
  have hcorner : cellI i₀ j₀ ≤ upperU i₀ j₀ - q ^ 3 / 6 := by
    dsimp only [cellI, upperU]
    rw [hi₀_prev, hi₀_left, hj₀_prev, hj₀_left]
    split_ifs with hij
    · have h := corner_integral_le_left hq_pos.le (min_le_left _ _) (min_le_right _ _)
      linarith
    · have h := corner_integral_le_right hq_pos.le (min_le_left _ _) (min_le_right _ _)
      linarith
  have hpair_le : ∑ p : Fin (k + 1) × Fin (k + 1), cellI p.1 p.2 ≤
      (∑ p : Fin (k + 1) × Fin (k + 1), upperU p.1 p.2) - q ^ 3 / 6 := by
    let p₀ : Fin (k + 1) × Fin (k + 1) := (i₀, j₀)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
      ← Finset.add_sum_erase _ (fun p : Fin (k + 1) × Fin (k + 1) ↦ upperU p.1 p.2)
        (Finset.mem_univ p₀)]
    have hrest : ∑ p ∈ Finset.univ.erase p₀, cellI p.1 p.2 ≤
        ∑ p ∈ Finset.univ.erase p₀, upperU p.1 p.2 :=
      Finset.sum_le_sum fun p _ ↦ hcell_le p.1 p.2
    linarith [hcorner]
  have hpair_I : ∑ p : Fin (k + 1) × Fin (k + 1), cellI p.1 p.2 = 1 / 3 := by
    rw [Fintype.sum_prod_type]
    exact sum_cells_eq_one_third a b ha_sum hb_sum
  have hpair_U : ∑ p : Fin (k + 1) × Fin (k + 1), upperU p.1 p.2 =
      ((∑ j : Fin (k + 1), b j * (cumLeft a j) ^ 2) +
        (∑ i : Fin (k + 1), a i * (cumPrev b i) ^ 2)) / 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_upper_eq_half a b
  rw [hpair_I, hpair_U] at hpair_le
  have hq3 : 0 < q ^ 3 / 6 := div_pos (pow_pos hq_pos 3) (by norm_num)
  linarith

end StaircaseInequality

/-! ### 4. Sheng–Suzuki Splitting Order Barrier -/

section OrderBarrier

private def nilpJumpE03 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 3 then 1 else 0

private lemma nilpJumpE03_sq : nilpJumpE03 ^ 2 = 0 := by
  ext i j
  rw [pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, nilpJumpE03]

private lemma exp_smul_nilpJumpE03_apply (c : ℝ) :
    (NormedSpace.exp (c • nilpJumpE03)) 0 3 = c := by
  have hpow : (c • nilpJumpE03) ^ 2 = 0 := by
    rw [smul_pow, nilpJumpE03_sq, smul_zero]
  rw [exp_eq_sum_of_pow_eq_zero hpow]
  simp [Finset.sum_range_succ, nilpJumpE03]

private lemma sum_eq_one_of_entry_orderThree {m : ℕ} (a b : Fin m → ℝ)
    {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ t ∈ Set.Icc 0 δ,
      |(expSplitProduct A B a b t - NormedSpace.exp (t • (A + B))) 0 3| ≤ C * t ^ 4) :
    IsConsistentSplitWeights a b := by
  have h_abs_zero : ∀ r : ℝ, (∀ t ∈ Set.Icc 0 δ, |t * r| ≤ C * t ^ 4) → r = 0 := by
    intro r hr
    by_contra hr_ne
    have hr_pos : 0 < |r| := abs_pos.mpr hr_ne
    set K : ℝ := max C 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set t : ℝ := min δ (min 1 (|r| / (2 * K)))
    have ht_pos : 0 < t :=
      lt_min hδ (lt_min zero_lt_one (div_pos hr_pos (mul_pos two_pos hK_pos)))
    have ht_mem : t ∈ Set.Icc 0 δ := ⟨ht_pos.le, min_le_left _ _⟩
    have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_le_bound : t ≤ |r| / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    have h_est := hr t ht_mem
    rw [abs_mul, abs_of_pos ht_pos] at h_est
    have h_pow : t ^ 4 ≤ t * t := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      calc
        t ^ 4 = t ^ 2 * t ^ 2 := by ring
        _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
        _ = t * t := by ring
    have hC_le : C * t ^ 4 ≤ K * (t * t) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg ht_pos.le 4)).trans
        (mul_le_mul_of_nonneg_left h_pow hK_pos.le)
    have hKt : K * t ≤ |r| / 2 := by
      calc
        K * t ≤ K * (|r| / (2 * K)) := mul_le_mul_of_nonneg_left ht_le_bound hK_pos.le
        _ = |r| / 2 := by field_simp [hK_pos.ne']
    have htr : t * |r| ≤ t * (|r| / 2) := by
      calc
        t * |r| ≤ K * (t * t) := h_est.trans hC_le
        _ = t * (K * t) := by ring
        _ ≤ t * (|r| / 2) := mul_le_mul_of_nonneg_left hKt ht_pos.le
    have hr_le : |r| ≤ |r| / 2 := le_of_mul_le_mul_left htr ht_pos
    linarith
  refine ⟨?_, ?_⟩
  · have hA := h_abs_zero (∑ i, a i - 1) fun t ht ↦ by
      have h0 := hbound nilpJumpE03 0 t ht
      rw [expSplitProduct_zero_right, add_zero, Matrix.sub_apply,
        exp_smul_nilpJumpE03_apply, exp_smul_nilpJumpE03_apply,
        show t * ∑ i, a i - t = t * (∑ i, a i - 1) by ring] at h0
      exact h0
    linarith
  · have hB := h_abs_zero (∑ j, b j - 1) fun t ht ↦ by
      have h0 := hbound 0 nilpJumpE03 t ht
      rw [expSplitProduct_zero_left, zero_add, Matrix.sub_apply,
        exp_smul_nilpJumpE03_apply, exp_smul_nilpJumpE03_apply,
        show t * ∑ j, b j - t = t * (∑ j, b j - 1) by ring] at h0
      exact h0
    linarith

/-- **Sheng–Suzuki Splitting Order Barrier (entrywise form)**: no multi-stage exponential
splitting scheme with nonnegative weights `a, b : Fin m → ℝ` can achieve third-order accuracy
`O(t⁴)` uniformly over `4 × 4` real matrices, even on the single `(0, 3)` entry. -/
theorem not_orderThree_entrywise_of_nonneg_splittingWeights {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ¬ ∃ C : ℝ, ∃ δ > 0, ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ t ∈ Set.Icc 0 δ,
      |(expSplitProduct A B a b t - NormedSpace.exp (t • (A + B))) 0 3| ≤ C * t ^ 4 := by
  rintro ⟨C, δ, hδ, hbound⟩
  obtain ⟨ha_sum, hb_sum⟩ := sum_eq_one_of_entry_orderThree a b hδ hbound
  have hgap : (0 : ℝ) <
      (∑ j : Fin m, b j * (cumLeft a j) ^ 2) + (∑ i : Fin m, a i * (cumPrev b i) ^ 2) - 2 / 3 :=
    sub_pos.mpr (shengSuzuki_staircase_strict_gt ha hb ha_sum hb_sum)
  set Δ : ℝ :=
    (∑ j : Fin m, b j * (cumLeft a j) ^ 2) + (∑ i : Fin m, a i * (cumPrev b i) ^ 2) - 2 / 3
  set K : ℝ := max C 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set t : ℝ := min δ (Δ / (8 * K))
  have ht_pos : 0 < t := lt_min hδ (div_pos hgap (mul_pos (by norm_num) hK_pos))
  have ht_mem : t ∈ Set.Icc 0 δ := ⟨ht_pos.le, min_le_left _ _⟩
  have h1 := hbound nilpChainA nilpStepB t ht_mem
  have h2 := hbound nilpStepB nilpChainA t ht_mem
  rw [Matrix.sub_apply, expSplitProduct_nilpChainA_nilpStepB_apply,
    exp_smul_nilpChainA_add_nilpStepB_apply] at h1
  rw [Matrix.sub_apply, add_comm nilpStepB nilpChainA,
    expSplitProduct_nilpStepB_nilpChainA_apply,
    exp_smul_nilpChainA_add_nilpStepB_apply] at h2
  have h1' : (t ^ 3 / 2) * ((∑ j : Fin m, b j * (cumLeft a j) ^ 2) - 1 / 3) ≤ C * t ^ 4 := by
    have hrew : (t ^ 3 / 2) * ∑ j : Fin m, b j * (cumLeft a j) ^ 2 - t ^ 3 / 6 =
        (t ^ 3 / 2) * ((∑ j : Fin m, b j * (cumLeft a j) ^ 2) - 1 / 3) := by ring
    rw [hrew] at h1
    exact (le_abs_self _).trans h1
  have h2' : (t ^ 3 / 2) * ((∑ i : Fin m, a i * (cumPrev b i) ^ 2) - 1 / 3) ≤ C * t ^ 4 := by
    have hrew : (t ^ 3 / 2) * ∑ i : Fin m, a i * (cumPrev b i) ^ 2 - t ^ 3 / 6 =
        (t ^ 3 / 2) * ((∑ i : Fin m, a i * (cumPrev b i) ^ 2) - 1 / 3) := by ring
    rw [hrew] at h2
    exact (le_abs_self _).trans h2
  have hsum_le : (t ^ 3 / 2) * Δ ≤ 2 * K * t ^ 4 := by
    have hC_le : C * t ^ 4 ≤ K * t ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg ht_pos.le 4)
    have hadd := add_le_add h1' h2'
    linarith [show (t ^ 3 / 2) * Δ =
      (t ^ 3 / 2) * ((∑ j : Fin m, b j * (cumLeft a j) ^ 2) - 1 / 3) +
        (t ^ 3 / 2) * ((∑ i : Fin m, a i * (cumPrev b i) ^ 2) - 1 / 3) by dsimp only [Δ]; ring]
  have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
  have hdiv : Δ / 2 ≤ 2 * K * t := by
    have hmul : t ^ 3 * (Δ / 2) ≤ t ^ 3 * (2 * K * t) := by
      calc
        t ^ 3 * (Δ / 2) = (t ^ 3 / 2) * Δ := by ring
        _ ≤ 2 * K * t ^ 4 := hsum_le
        _ = t ^ 3 * (2 * K * t) := by ring
    exact le_of_mul_le_mul_left hmul ht3_pos
  have hKt : 2 * K * t ≤ Δ / 4 := by
    calc
      2 * K * t ≤ 2 * K * (Δ / (8 * K)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos two_pos hK_pos).le
      _ = Δ / 4 := by field_simp [hK_pos.ne']; norm_num
  linarith

open scoped Matrix.Norms.Operator in
/-- **Sheng–Suzuki Splitting Order Barrier (operator norm form)**: no multi-stage exponential
splitting scheme with nonnegative weights `a, b : Fin m → ℝ` can achieve third-order accuracy
`O(t⁴)` in the `L∞` matrix operator norm uniformly over `4 × 4` real matrices. -/
theorem not_orderThree_of_nonneg_splittingWeights {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ¬ ∃ C : ℝ, ∃ δ > 0, ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ t ∈ Set.Icc 0 δ,
      ‖expSplitProduct A B a b t - NormedSpace.exp (t • (A + B))‖ ≤ C * t ^ 4 := by
  rintro ⟨C, δ, hδ, hbound⟩
  refine not_orderThree_entrywise_of_nonneg_splittingWeights ha hb ⟨C, δ, hδ, fun A B t ht ↦ ?_⟩
  exact (Matrix.norm_apply_le_linfty_opNorm
    (expSplitProduct A B a b t - NormedSpace.exp (t • (A + B))) 0 3).trans (hbound A B t ht)

/-- Concrete third-order defect witness for symmetric Strang splitting
(`a = ![1/2, 1/2]`, `b = ![1, 0]`): on `(nilpChainA, nilpStepB)` the `(0, 3)` error equals
`-t ^ 3 / 24`. -/
theorem strang_nilpChainA_nilpStepB_error (t : ℝ) :
    (expSplitProduct nilpChainA nilpStepB ![1 / 2, 1 / 2] ![1, 0] t -
      NormedSpace.exp (t • (nilpChainA + nilpStepB))) 0 3 = -(t ^ 3 / 24) := by
  rw [Matrix.sub_apply, expSplitProduct_nilpChainA_nilpStepB_apply,
    exp_smul_nilpChainA_add_nilpStepB_apply, Fin.sum_univ_two]
  have hc0 : cumLeft ![1 / 2, 1 / 2] 0 = 1 / 2 := by rw [cumLeft_zero]; rfl
  have hc1 : cumLeft ![1 / 2, 1 / 2] 1 = 1 := by
    rw [cumLeft_apply, show Finset.Iic (1 : Fin 2) = Finset.univ by
      ext i; fin_cases i <;> simp, Fin.sum_univ_two]
    norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1]
  ring

end OrderBarrier

/-! ### 5. Yoshida–Forest Fourth-Order Weights and Dissipative Obstruction -/

section YoshidaForest

/-- Outer positive step-size fraction `w₁ = 1 / (2 - 2^(1/3))` of the Yoshida–Forest
fourth-order splitting method. -/
noncomputable def yoshidaForestW1 : ℝ := 1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

/-- Definitional equality unfolding `yoshidaForestW1`. -/
lemma yoshidaForestW1_def : yoshidaForestW1 = 1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3)) := rfl

/-- Middle negative step-size fraction `w₂ = -2^(1/3) / (2 - 2^(1/3))` of the Yoshida–Forest
fourth-order splitting method. -/
noncomputable def yoshidaForestW2 : ℝ := -(2 : ℝ) ^ ((1 : ℝ) / 3) / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

/-- Definitional equality unfolding `yoshidaForestW2`. -/
lemma yoshidaForestW2_def :
    yoshidaForestW2 = -(2 : ℝ) ^ ((1 : ℝ) / 3) / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3)) :=
  rfl

private lemma cbrtTwo_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma cbrtTwo_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma cbrtTwo_lt_two : (2 : ℝ) ^ ((1 : ℝ) / 3) < 2 := by
  by_contra h
  have hle : (2 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := not_lt.mp h
  have hpow : (2 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ zero_le_two hle 3
  rw [cbrtTwo_cube] at hpow
  norm_num at hpow

/-- Positivity of the outer Yoshida–Forest weight `0 < yoshidaForestW1`. -/
theorem yoshidaForestW1_pos : 0 < yoshidaForestW1 :=
  div_pos zero_lt_one (sub_pos.mpr cbrtTwo_lt_two)

/-- Negativity of the middle Yoshida–Forest weight `yoshidaForestW2 < 0`. -/
theorem yoshidaForestW2_neg : yoshidaForestW2 < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos cbrtTwo_pos) (sub_pos.mpr cbrtTwo_lt_two)

/-- Total-time normalization `2 * yoshidaForestW1 + yoshidaForestW2 = 1`. -/
theorem yoshidaForest_sum_eq_one : 2 * yoshidaForestW1 + yoshidaForestW2 = 1 := by
  have hne : 2 - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (sub_pos.mpr cbrtTwo_lt_two).ne'
  rw [yoshidaForestW1_def, yoshidaForestW2_def]
  field_simp [hne]
  ring

/-- Third-power cancellation identity `2 * yoshidaForestW1 ^ 3 + yoshidaForestW2 ^ 3 = 0`. -/
theorem yoshidaForest_cube_sum_eq_zero : 2 * yoshidaForestW1 ^ 3 + yoshidaForestW2 ^ 3 = 0 := by
  have hne : 2 - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (sub_pos.mpr cbrtTwo_lt_two).ne'
  rw [yoshidaForestW1_def, yoshidaForestW2_def]
  field_simp [hne]
  rw [cbrtTwo_cube]
  norm_num

/-- Four-stage `A`-operator weight vector of the palindromic Yoshida–Forest composition
`S₂(w₁ t) S₂(w₂ t) S₂(w₁ t)`. -/
noncomputable def yoshidaForestA (i : Fin 4) : ℝ :=
  match i.1 with
  | 0 => yoshidaForestW1 / 2
  | 1 => (yoshidaForestW1 + yoshidaForestW2) / 2
  | 2 => (yoshidaForestW1 + yoshidaForestW2) / 2
  | _ => yoshidaForestW1 / 2

/-- Definitional equality unfolding `yoshidaForestA`. -/
lemma yoshidaForestA_def (i : Fin 4) :
    yoshidaForestA i =
      match i.1 with
      | 0 => yoshidaForestW1 / 2
      | 1 => (yoshidaForestW1 + yoshidaForestW2) / 2
      | 2 => (yoshidaForestW1 + yoshidaForestW2) / 2
      | _ => yoshidaForestW1 / 2 :=
  rfl

/-- Four-stage `B`-operator weight vector `![w₁, w₂, w₁, 0]` of the palindromic
Yoshida–Forest composition. -/
noncomputable def yoshidaForestB (j : Fin 4) : ℝ :=
  match j.1 with
  | 0 => yoshidaForestW1
  | 1 => yoshidaForestW2
  | 2 => yoshidaForestW1
  | _ => 0

/-- Definitional equality unfolding `yoshidaForestB`. -/
lemma yoshidaForestB_def (j : Fin 4) :
    yoshidaForestB j =
      match j.1 with
      | 0 => yoshidaForestW1
      | 1 => yoshidaForestW2
      | 2 => yoshidaForestW1
      | _ => 0 :=
  rfl

/-- First-order consistency of the four-stage Yoshida–Forest weights. -/
theorem isConsistentSplitWeights_yoshidaForest :
    IsConsistentSplitWeights yoshidaForestA yoshidaForestB := by
  rw [isConsistentSplitWeights_iff, Fin.sum_univ_four, Fin.sum_univ_four]
  have ha_eq : yoshidaForestA 0 + yoshidaForestA 1 + yoshidaForestA 2 + yoshidaForestA 3 =
      2 * yoshidaForestW1 + yoshidaForestW2 := by
    change yoshidaForestW1 / 2 + (yoshidaForestW1 + yoshidaForestW2) / 2 +
      (yoshidaForestW1 + yoshidaForestW2) / 2 + yoshidaForestW1 / 2 =
      2 * yoshidaForestW1 + yoshidaForestW2
    ring
  have hb_eq : yoshidaForestB 0 + yoshidaForestB 1 + yoshidaForestB 2 + yoshidaForestB 3 =
      2 * yoshidaForestW1 + yoshidaForestW2 := by
    change yoshidaForestW1 + yoshidaForestW2 + yoshidaForestW1 + 0 =
      2 * yoshidaForestW1 + yoshidaForestW2
    ring
  exact ⟨ha_eq.trans yoshidaForest_sum_eq_one, hb_eq.trans yoshidaForest_sum_eq_one⟩

private lemma yoshidaForest_w1_poly_eq :
    2 * yoshidaForestW1 ^ 3 - 4 * yoshidaForestW1 ^ 2 + 2 * yoshidaForestW1 = 1 / 3 := by
  have hw2 : yoshidaForestW2 = 1 - 2 * yoshidaForestW1 := by
    linarith [yoshidaForest_sum_eq_one]
  have hcub := yoshidaForest_cube_sum_eq_zero
  rw [hw2] at hcub
  linarith

/-- On `(nilpChainA, nilpStepB)`, the Yoshida–Forest weights match the exact third-order term
`t ^ 3 / 6` at entry `(0, 3)`. -/
theorem expSplitProduct_yoshidaForest_nilpChainA_nilpStepB_apply (t : ℝ) :
    (expSplitProduct nilpChainA nilpStepB yoshidaForestA yoshidaForestB t) 0 3 = t ^ 3 / 6 := by
  rw [expSplitProduct_nilpChainA_nilpStepB_apply, Fin.sum_univ_four]
  have hs0 : cumLeft yoshidaForestA 0 = yoshidaForestW1 / 2 := by
    rw [cumLeft_zero]
    rfl
  have hs1 : cumLeft yoshidaForestA 1 = 1 / 2 := by
    rw [cumLeft_apply, show Finset.Iic (1 : Fin 4) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    change yoshidaForestW1 / 2 + (yoshidaForestW1 + yoshidaForestW2) / 2 = 1 / 2
    linarith [yoshidaForest_sum_eq_one]
  have hs2 : cumLeft yoshidaForestA 2 = 1 - yoshidaForestW1 / 2 := by
    rw [cumLeft_apply, show Finset.Iic (2 : Fin 4) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    change yoshidaForestW1 / 2 + ((yoshidaForestW1 + yoshidaForestW2) / 2 +
      (yoshidaForestW1 + yoshidaForestW2) / 2) = 1 - yoshidaForestW1 / 2
    linarith [yoshidaForest_sum_eq_one]
  have hb0 : yoshidaForestB 0 = yoshidaForestW1 := rfl
  have hb1 : yoshidaForestB 1 = 1 - 2 * yoshidaForestW1 := by
    change yoshidaForestW2 = 1 - 2 * yoshidaForestW1
    linarith [yoshidaForest_sum_eq_one]
  have hb2 : yoshidaForestB 2 = yoshidaForestW1 := rfl
  have hb3 : yoshidaForestB 3 = 0 := rfl
  rw [hs0, hs1, hs2, hb0, hb1, hb2, hb3, zero_mul, add_zero]
  have hpoly := yoshidaForest_w1_poly_eq
  calc
    (t ^ 3 / 2) * (yoshidaForestW1 * (yoshidaForestW1 / 2) ^ 2 +
        (1 - 2 * yoshidaForestW1) * (1 / 2) ^ 2 +
        yoshidaForestW1 * (1 - yoshidaForestW1 / 2) ^ 2)
        = (t ^ 3 / 2) * ((2 * yoshidaForestW1 ^ 3 - 4 * yoshidaForestW1 ^ 2 +
            2 * yoshidaForestW1 + 1) / 4) := by ring
    _ = t ^ 3 / 6 := by rw [hpoly]; ring

/-- Symmetrically, on `(nilpStepB, nilpChainA)`, the Yoshida–Forest weights match `t ^ 3 / 6` at
entry `(0, 3)`. -/
theorem expSplitProduct_yoshidaForest_nilpStepB_nilpChainA_apply (t : ℝ) :
    (expSplitProduct nilpStepB nilpChainA yoshidaForestA yoshidaForestB t) 0 3 = t ^ 3 / 6 := by
  rw [expSplitProduct_nilpStepB_nilpChainA_apply, Fin.sum_univ_four]
  have ht0 : cumPrev yoshidaForestB 0 = 0 := cumPrev_zero _
  have ht1 : cumPrev yoshidaForestB 1 = yoshidaForestW1 := by
    rw [cumPrev_apply, show Finset.Iio (1 : Fin 4) = {0} by decide, Finset.sum_singleton]
    rfl
  have ht2 : cumPrev yoshidaForestB 2 = 1 - yoshidaForestW1 := by
    rw [cumPrev_apply, show Finset.Iio (2 : Fin 4) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    change yoshidaForestW1 + yoshidaForestW2 = 1 - yoshidaForestW1
    linarith [yoshidaForest_sum_eq_one]
  have ht3 : cumPrev yoshidaForestB 3 = 1 := by
    rw [cumPrev_apply, show Finset.Iio (3 : Fin 4) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    change yoshidaForestW1 + (yoshidaForestW2 + yoshidaForestW1) = 1
    linarith [yoshidaForest_sum_eq_one]
  have ha1 : yoshidaForestA 1 = (1 - yoshidaForestW1) / 2 := by
    change (yoshidaForestW1 + yoshidaForestW2) / 2 = (1 - yoshidaForestW1) / 2
    linarith [yoshidaForest_sum_eq_one]
  have ha2 : yoshidaForestA 2 = (1 - yoshidaForestW1) / 2 := ha1
  have ha3 : yoshidaForestA 3 = yoshidaForestW1 / 2 := rfl
  rw [ht0, ht1, ht2, ht3, ha1, ha2, ha3]
  have hpoly := yoshidaForest_w1_poly_eq
  calc
    (t ^ 3 / 2) * (yoshidaForestA 0 * 0 ^ 2 +
        (1 - yoshidaForestW1) / 2 * yoshidaForestW1 ^ 2 +
        (1 - yoshidaForestW1) / 2 * (1 - yoshidaForestW1) ^ 2 +
        yoshidaForestW1 / 2 * 1 ^ 2)
        = (t ^ 3 / 2) * ((1 - (2 * yoshidaForestW1 ^ 3 - 4 * yoshidaForestW1 ^ 2 +
            2 * yoshidaForestW1)) / 2) := by ring
    _ = t ^ 3 / 6 := by rw [hpoly]; ring

/-- Dissipative/parabolic obstruction for the negative Yoshida–Forest substep: for any decay rate
`μ > 0` and time step `dt > 0`, the backward substep factor `exp(-μ * w₂ * dt)` strictly exceeds
`1`. -/
theorem one_lt_exp_neg_mul_yoshidaForestW2 {μ dt : ℝ} (hμ : 0 < μ) (hdt : 0 < dt) :
    1 < Real.exp (-μ * yoshidaForestW2 * dt) := by
  rw [Real.one_lt_exp_iff]
  have hneg : 0 < -yoshidaForestW2 := neg_pos.mpr yoshidaForestW2_neg
  have hpos : 0 < μ * (-yoshidaForestW2) * dt := mul_pos (mul_pos hμ hneg) hdt
  linarith

open scoped Matrix.Norms.Operator in
/-- Matrix-norm form of the Yoshida–Forest dissipative obstruction: on the `1 × 1` dissipative
operator `D = (-μ)` with `μ > 0` and `dt > 0`, the backward substep `exp((w₂ * dt) • D)` has
`L∞` operator norm strictly greater than `1`. -/
theorem one_lt_norm_exp_yoshidaForestW2_dissipative {μ dt : ℝ} (hμ : 0 < μ) (hdt : 0 < dt) :
    1 < ‖NormedSpace.exp ((yoshidaForestW2 * dt) • ((-μ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))‖ := by
  have hmat : ((yoshidaForestW2 * dt) • ((-μ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      Matrix.diagonal (fun _ : Fin 1 ↦ -μ * yoshidaForestW2 * dt) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Matrix.diagonal_apply_eq]
    ring
  rw [hmat]
  have h_entry :
      (NormedSpace.exp (Matrix.diagonal (fun _ : Fin 1 ↦ -μ * yoshidaForestW2 * dt))) 0 0 =
        Real.exp (-μ * yoshidaForestW2 * dt) := by
    rw [Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  have h1 : 1 < Real.exp (-μ * yoshidaForestW2 * dt) :=
    one_lt_exp_neg_mul_yoshidaForestW2 hμ hdt
  have hle : Real.exp (-μ * yoshidaForestW2 * dt) ≤
      ‖NormedSpace.exp (Matrix.diagonal (fun _ : Fin 1 ↦ -μ * yoshidaForestW2 * dt))‖ := by
    rw [← h_entry]
    exact (le_abs_self _).trans (Matrix.norm_apply_le_linfty_opNorm
      (NormedSpace.exp (Matrix.diagonal (fun _ : Fin 1 ↦ -μ * yoshidaForestW2 * dt))) 0 0)
  exact h1.trans_le hle

end YoshidaForest

end NumericalAnalysis
