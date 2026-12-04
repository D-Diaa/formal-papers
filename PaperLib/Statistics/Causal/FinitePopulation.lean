module

public import PaperLib.Statistics.LinearModel.EickerHuberWhite
public import PaperLib.Statistics.SurveySampling.FinitePopulationMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Population Causal OLS Algebra and Asymptotic Variance Ordering

Finite-population potential-outcome quantities under a completely randomized experiment (CRE),
exact SRSWOR unbiasedness and Neyman variance of the difference-in-means estimator, exact
finite-sample algebraic identities for the Neyman, Fisher (additive covariate-adjusted), and Lin
(fully interacted covariate-adjusted) OLS treatment-effect estimators, residuals, and
Eicker–Huber–White (HC0) variance estimators, and finite-population asymptotic variance ordering
and covariate column-space monotonicity under standard Lean axioms.

All declarations are universe-polymorphic over arbitrary finite population index types `U` and
finite covariate index types `J` (allowing `J` to be empty).
-/

public section

open Finset MeasureTheory Matrix Real
open scoped Matrix ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Shared Private Helpers -/

section CausalOlsHelpers

private lemma finPopCov_add_right {U : Type*} [Fintype U] (u v w : U → ℝ) :
    finPopCov u (v + w) = finPopCov u v + finPopCov u w := by
  simp only [finPopCov_apply, finPopMean_add, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finPopCov_sub_right {U : Type*} [Fintype U] (u v w : U → ℝ) :
    finPopCov u (v - w) = finPopCov u v - finPopCov u w := by
  simp only [finPopCov_apply, finPopMean_sub, Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finPopCov_smul_right {U : Type*} [Fintype U] (c : ℝ) (u v : U → ℝ) :
    finPopCov u (c • v) = c * finPopCov u v := by
  simp only [finPopCov_apply, finPopMean_smul, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i : U, (u i - finPopMean u) * (c * v i - c * finPopMean v) =
      c * ∑ i : U, (u i - finPopMean u) * (v i - finPopMean v) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma finPopCov_sum_right {U ι : Type*} [Fintype U] (s : Finset ι)
    (u : U → ℝ) (f : ι → U → ℝ) :
    finPopCov u (fun i ↦ ∑ k ∈ s, f k i) = ∑ k ∈ s, finPopCov u (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finPopCov_apply, finPopMean_apply]
  | insert a t ha ih =>
    rw [show (fun i ↦ ∑ k ∈ insert a t, f k i) = f a + fun i ↦ ∑ k ∈ t, f k i from
      funext fun i ↦ Finset.sum_insert ha, finPopCov_add_right, ih, Finset.sum_insert ha]

private lemma finPopVar_linear_comb {U : Type*} [Fintype U] (a b : ℝ) (u v : U → ℝ) :
    finPopVar (a • u + b • v) =
      a ^ 2 * finPopVar u + 2 * (a * b) * finPopCov u v + b ^ 2 * finPopVar v := by
  have hL : ∀ (x y z : U → ℝ), finPopCov (x + y) z = finPopCov x z + finPopCov y z :=
    fun x y z ↦ by rw [finPopCov_symm, finPopCov_add_right, finPopCov_symm z x, finPopCov_symm z y]
  have hS : ∀ (c : ℝ) (x y : U → ℝ), finPopCov (c • x) y = c * finPopCov x y :=
    fun c x y ↦ by rw [finPopCov_symm, finPopCov_smul_right, finPopCov_symm]
  rw [finPopVar_apply, hL, finPopCov_add_right, finPopCov_add_right, hS, hS, hS, hS,
    finPopCov_smul_right, finPopCov_smul_right, finPopCov_smul_right, finPopCov_smul_right,
    finPopCov_symm v u, finPopCov_self, finPopCov_self]; ring

private lemma finPopVar_sub_eq {U : Type*} [Fintype U] (u v : U → ℝ) :
    finPopVar (u - v) = finPopVar u - 2 * finPopCov u v + finPopVar v := by
  have h : u - v = (1 : ℝ) • u + (-1 : ℝ) • v := by ext i; simp [sub_eq_add_neg]
  rw [h, finPopVar_linear_comb]; ring

private lemma finPopVar_sub_const {U : Type*} [Fintype U] (u : U → ℝ) (c : ℝ) :
    finPopVar (fun i ↦ u i - c) = finPopVar u := by
  by_cases hU : Nonempty U
  · have hm : finPopMean (fun i ↦ u i - c) = finPopMean u - c := by
      simpa using finPopMean_sub u (fun _ ↦ c)
    simp only [finPopVar_apply, finPopCov_apply, hm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have : IsEmpty U := not_nonempty_iff.mp hU; simp [finPopVar_apply, finPopCov_apply]

private lemma card_univ_ne_zero_of_nonempty {U : Type*} [Fintype U] {S : Finset U}
    (hS : S.Nonempty) : (Fintype.card U : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (lt_of_lt_of_le hS.card_pos S.card_le_univ).ne'
private lemma sum_centered_eq_zero {U : Type*} (T : Finset U) (hT : T.Nonempty) (u : U → ℝ) :
    ∑ i ∈ T, (u i - subMean T u) = 0 := by
  have hc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, subMean_apply]; field_simp [hc]; ring
private lemma sum_centered_mul_eq_card_mul_subCov {U : Type*} (T : Finset U) (hT : T.Nonempty)
    (u v : U → ℝ) : ∑ i ∈ T, (u i - subMean T u) * v i = (T.card : ℝ) * subCov T u v := by
  have hc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  have hz : ∑ i ∈ T, (u i - subMean T u) * subMean T v = 0 := by
    rw [← Finset.sum_mul, sum_centered_eq_zero T hT u, zero_mul]
  have hs : ∑ i ∈ T, (u i - subMean T u) * (v i - subMean T v) =
      (∑ i ∈ T, (u i - subMean T u) * v i) - ∑ i ∈ T, (u i - subMean T u) * subMean T v := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show ∑ i ∈ T, (u i - subMean T u) * v i =
      ∑ i ∈ T, (u i - subMean T u) * (v i - subMean T v) by linarith, subCov_apply]
  field_simp [hc]
private lemma sum_centered_mul_centered_eq_card_mul_subCov {U : Type*} (T : Finset U)
    (hT : T.Nonempty) (u v : U → ℝ) :
    ∑ i ∈ T, (u i - subMean T u) * (v i - subMean T v) = (T.card : ℝ) * subCov T u v := by
  have hc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  rw [subCov_apply]; field_simp [hc]
private lemma sum_arm_sq_linear {U : Type*} (T : Finset U) (hT : T.Nonempty)
    (e f : U → ℝ) (a b : ℝ) :
    ∑ i ∈ T, e i ^ 2 * (a + b * f i) ^ 2 =
      ((T.card : ℝ) * a ^ 2) * subMean T (fun i ↦ e i ^ 2) +
      (2 * (T.card : ℝ) * a * b) * subMean T (fun i ↦ e i ^ 2 * f i) +
      ((T.card : ℝ) * b ^ 2) * subMean T (fun i ↦ e i ^ 2 * f i ^ 2) := by
  have hc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  rw [Finset.sum_congr rfl fun _ _ ↦ show e _ ^ 2 * (a + b * f _) ^ 2 =
      a ^ 2 * e _ ^ 2 + (2 * a * b) * (e _ ^ 2 * f _) + b ^ 2 * (e _ ^ 2 * f _ ^ 2) by ring,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp only [subMean_apply]; field_simp [hc]

private lemma isUnit_det_smul_matrix {J : Type*} [Fintype J] [DecidableEq J]
    {c : ℝ} (hc : c ≠ 0) {M : Matrix J J ℝ} (hM : IsUnit M.det) : IsUnit (c • M).det := by
  rw [Matrix.det_smul]; exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul hM
private lemma inv_smul_matrix {J : Type*} [Fintype J] [DecidableEq J]
    {c : ℝ} (hc : c ≠ 0) {M : Matrix J J ℝ} (hM : IsUnit M.det) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ hM]
private lemma isUnit_det_fromBlocks_diag {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] {A : Matrix κ₁ κ₁ ℝ} {D : Matrix κ₂ κ₂ ℝ}
    (hA : IsUnit A.det) (hD : IsUnit D.det) : IsUnit (Matrix.fromBlocks A 0 0 D).det := by
  rw [Matrix.det_fromBlocks_zero₂₁]; exact hA.mul hD
private lemma inv_fromBlocks_diag {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] {A : Matrix κ₁ κ₁ ℝ} {D : Matrix κ₂ κ₂ ℝ}
    (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (Matrix.fromBlocks A 0 0 D)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hA, Matrix.mul_nonsing_inv _ hD]
  simp [Matrix.fromBlocks_one]
private lemma isUnit_det_diagTwo {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (Matrix.diagonal ![a, b]).det := by
  rw [Matrix.det_diagonal]; simp [Fin.prod_univ_two, ha, hb]
private lemma inv_diagTwo {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]
private lemma fromBlocks_diag_mulVec {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (A : Matrix κ₁ κ₁ ℝ) (D : Matrix κ₂ κ₂ ℝ) (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) :
    Matrix.fromBlocks A 0 0 D *ᵥ Sum.elim v₁ v₂ = Sum.elim (A *ᵥ v₁) (D *ᵥ v₂) := by
  ext (a | b) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
private lemma sumElim_cols_mulVec {ι κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) (v₁ : κ₁ → ℝ) (v₂ : κ₂ → ℝ) (i : ι) :
    ((Matrix.of fun r k ↦ Sum.elim (A r) (B r) k) *ᵥ Sum.elim v₁ v₂) i =
      (A *ᵥ v₁) i + (B *ᵥ v₂) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
private lemma gramMatrix_sumElim_of_orth {ι κ₁ κ₂ : Type*} [Fintype ι]
    (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) (horth : ∀ a b, ∑ i : ι, A i a * B i b = 0) :
    gramMatrix (Matrix.of fun i k ↦ Sum.elim (A i) (B i) k) =
      Matrix.fromBlocks (gramMatrix A) 0 0 (gramMatrix B) := by
  ext (a | b) (c | d)
  · simp [gramMatrix_apply]
  · simpa [gramMatrix_apply] using horth a d
  · simpa [gramMatrix_apply, mul_comm] using horth c b
  · simp [gramMatrix_apply]
private lemma transpose_sumElim_cols_mulVec {ι κ₁ κ₂ : Type*} [Fintype ι]
    (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) (y : ι → ℝ) :
    (Matrix.of fun i k ↦ Sum.elim (A i) (B i) k)ᵀ *ᵥ y = Sum.elim (Aᵀ *ᵥ y) (Bᵀ *ᵥ y) := by
  ext (a | b) <;> simp [Matrix.mulVec, dotProduct]
private lemma isUnit_det_gramMatrix_of_mul_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {X B : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ} (hXB : X * Γ = B)
    (hB : IsUnit (gramMatrix B).det) : IsUnit (gramMatrix X).det := by
  rw [← hXB, gramMatrix_mul_right, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hB
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hB)
private lemma ehwVar_eq_sum_sq_mul_right {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X B : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ} (hXB : X * Γ = B)
    (hΓ : IsUnit Γ.det) (hB : IsUnit (gramMatrix B).det) (y : ι → ℝ) (k : κ) :
    ehwVar X y k =
      ∑ i : ι, multipleOlsResidual X y i ^ 2 * (B *ᵥ ((gramMatrix B)⁻¹ *ᵥ Γ k)) i ^ 2 := by
  have hX := isUnit_det_gramMatrix_of_mul_right hXB hB
  have hcov : ehwCovMatrix X y = Γ * ehwCovMatrix B y * Γᵀ := by
    rw [← hXB]; exact ehwCovMatrix_eq_mul_mul_transpose_mul_right hΓ hX y
  have hdiag : (Γ * ehwCovMatrix B y * Γᵀ) k k = (Γ k) ⬝ᵥ (ehwCovMatrix B y *ᵥ Γ k) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  have hquad : (Γ k) ⬝ᵥ (((gramMatrix B)⁻¹ * ehwMeatMatrix B y * (gramMatrix B)⁻¹) *ᵥ Γ k) =
      ((gramMatrix B)⁻¹ *ᵥ Γ k) ⬝ᵥ (ehwMeatMatrix B y *ᵥ ((gramMatrix B)⁻¹ *ᵥ Γ k)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1; rw [← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  rw [ehwVar_apply, hcov, hdiag, ehwCovMatrix_def, hquad, dotProduct_ehwMeatMatrix_mulVec,
    show multipleOlsResidual B y = multipleOlsResidual X y from by
      rw [← hXB]; exact multipleOlsResidual_mul_right hΓ hX y]
private lemma subMean_compl_identity {U : Type*} [Fintype U] [DecidableEq U]
    {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (u : U → ℝ) :
    finPopMean u = ((S.card : ℝ) / (Fintype.card U : ℝ)) * subMean S u +
      ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subMean Sᶜ u := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  have hN_ne := card_univ_ne_zero_of_nonempty hS
  simp only [finPopMean_apply, subMean_apply]
  rw [← Finset.sum_add_sum_compl S u]; field_simp [hS_ne, hSc_ne, hN_ne]

end CausalOlsHelpers

/-! ### 2. Finite-Population Potential Outcomes and Difference-in-Means -/

section PotentialOutcomes

variable {U : Type*}

/-- Observed outcome under treatment arm `S` and potential outcomes `Y₀, Y₁`. -/
def observedOutcome [DecidableEq U] (S : Finset U) (Y₀ Y₁ : U → ℝ) (i : U) : ℝ :=
  if i ∈ S then Y₁ i else Y₀ i
theorem observedOutcome_def [DecidableEq U] (S : Finset U) (Y₀ Y₁ : U → ℝ) :
    observedOutcome S Y₀ Y₁ = fun i ↦ if i ∈ S then Y₁ i else Y₀ i := by rfl
@[simp] theorem observedOutcome_apply [DecidableEq U] (S : Finset U) (Y₀ Y₁ : U → ℝ) (i : U) :
    observedOutcome S Y₀ Y₁ i = if i ∈ S then Y₁ i else Y₀ i := by rfl
theorem observedOutcome_of_mem [DecidableEq U] {S : Finset U} (Y₀ Y₁ : U → ℝ)
    {i : U} (hi : i ∈ S) : observedOutcome S Y₀ Y₁ i = Y₁ i := by simp [hi]
theorem observedOutcome_of_notMem [DecidableEq U] {S : Finset U} (Y₀ Y₁ : U → ℝ)
    {i : U} (hi : i ∉ S) : observedOutcome S Y₀ Y₁ i = Y₀ i := by simp [hi]

/-- Real-valued treatment indicator `1` for `i ∈ S` and `0` for `i ∉ S`. -/
def treatmentInd [DecidableEq U] (S : Finset U) (i : U) : ℝ := if i ∈ S then 1 else 0
theorem treatmentInd_def [DecidableEq U] (S : Finset U) :
    treatmentInd S = fun i ↦ if i ∈ S then 1 else 0 := by rfl
@[simp] theorem treatmentInd_apply [DecidableEq U] (S : Finset U) (i : U) :
    treatmentInd S i = if i ∈ S then 1 else 0 := by rfl
theorem treatmentInd_of_mem [DecidableEq U] {S : Finset U} {i : U} (hi : i ∈ S) :
    treatmentInd S i = 1 := by simp [hi]
theorem treatmentInd_of_notMem [DecidableEq U] {S : Finset U} {i : U} (hi : i ∉ S) :
    treatmentInd S i = 0 := by simp [hi]

private lemma sum_arm_ind_mul [Fintype U] [DecidableEq U] (S : Finset U) (f : U → ℝ) :
    ∑ i : U, treatmentInd S i * f i = ∑ i ∈ S, f i := by
  rw [← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl fun i hi ↦ show treatmentInd S i * f i = f i by simp [hi],
    Finset.sum_eq_zero (s := Sᶜ) fun i hi ↦ by simp [Finset.mem_compl.mp hi], add_zero]
private lemma sum_compl_ind_mul [Fintype U] [DecidableEq U] (S : Finset U) (f : U → ℝ) :
    ∑ i : U, (1 - treatmentInd S i) * f i = ∑ i ∈ Sᶜ, f i := by
  rw [← Finset.sum_add_sum_compl S,
    Finset.sum_eq_zero (s := S) fun i hi ↦ by simp [hi], zero_add,
    Finset.sum_congr rfl fun i hi ↦ show (1 - treatmentInd S i) * f i = f i by
      simp [Finset.mem_compl.mp hi]]

/-- Unit-level treatment effect `τ_i = Y₁ i - Y₀ i`. -/
def indivTreatmentEffect (Y₀ Y₁ : U → ℝ) (i : U) : ℝ := Y₁ i - Y₀ i
theorem indivTreatmentEffect_def (Y₀ Y₁ : U → ℝ) :
    indivTreatmentEffect Y₀ Y₁ = fun i ↦ Y₁ i - Y₀ i := by rfl
@[simp] theorem indivTreatmentEffect_apply (Y₀ Y₁ : U → ℝ) (i : U) :
    indivTreatmentEffect Y₀ Y₁ i = Y₁ i - Y₀ i := by rfl

/-- Finite-population average treatment effect `τ = finPopMean Y₁ - finPopMean Y₀`. -/
noncomputable def finPopATE [Fintype U] (Y₀ Y₁ : U → ℝ) : ℝ := finPopMean Y₁ - finPopMean Y₀
theorem finPopATE_def [Fintype U] :
    (finPopATE (U := U)) = fun Y₀ Y₁ ↦ finPopMean Y₁ - finPopMean Y₀ := by rfl
@[simp] theorem finPopATE_apply [Fintype U] (Y₀ Y₁ : U → ℝ) :
    finPopATE Y₀ Y₁ = finPopMean Y₁ - finPopMean Y₀ := by rfl

/-- Observed difference-in-means `subMean S Y - subMean Sᶜ Y` for an observed response `Y`. -/
noncomputable def observedDiffInMeans [Fintype U] [DecidableEq U] (S : Finset U) (Y : U → ℝ) : ℝ :=
  subMean S Y - subMean Sᶜ Y
theorem observedDiffInMeans_def [Fintype U] [DecidableEq U] (S : Finset U) :
    observedDiffInMeans S = fun Y ↦ subMean S Y - subMean Sᶜ Y := by rfl
@[simp] theorem observedDiffInMeans_apply [Fintype U] [DecidableEq U] (S : Finset U) (Y : U → ℝ) :
    observedDiffInMeans S Y = subMean S Y - subMean Sᶜ Y := by rfl

/-- Potential-outcome difference-in-means `subMean S Y₁ - subMean Sᶜ Y₀`. -/
noncomputable def creDiffInMeans [Fintype U] [DecidableEq U] (S : Finset U) (Y₀ Y₁ : U → ℝ) :
    ℝ :=
  subMean S Y₁ - subMean Sᶜ Y₀
theorem creDiffInMeans_def [Fintype U] [DecidableEq U] (S : Finset U) :
    creDiffInMeans S = fun Y₀ Y₁ ↦ subMean S Y₁ - subMean Sᶜ Y₀ := by rfl
@[simp] theorem creDiffInMeans_apply [Fintype U] [DecidableEq U] (S : Finset U)
    (Y₀ Y₁ : U → ℝ) :
    creDiffInMeans S Y₀ Y₁ = subMean S Y₁ - subMean Sᶜ Y₀ := by rfl

/-- The finite-population ATE equals the finite-population mean of unit treatment effects. -/
theorem finPopATE_eq_finPopMean_indivTreatmentEffect [Fintype U] (Y₀ Y₁ : U → ℝ) :
    finPopATE Y₀ Y₁ = finPopMean (indivTreatmentEffect Y₀ Y₁) := by
  rw [finPopATE_apply, indivTreatmentEffect_def]; exact (finPopMean_sub Y₁ Y₀).symm

/-- Applying `observedDiffInMeans` to `observedOutcome S Y₀ Y₁` yields `creDiffInMeans S Y₀ Y₁`.
-/
theorem observedDiffInMeans_observedOutcome [Fintype U] [DecidableEq U]
    (S : Finset U) (Y₀ Y₁ : U → ℝ) :
    observedDiffInMeans S (observedOutcome S Y₀ Y₁) = creDiffInMeans S Y₀ Y₁ := by
  simp only [observedDiffInMeans_apply, creDiffInMeans_apply, subMean_apply]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i hi ↦ observedOutcome_of_mem Y₀ Y₁ hi
  · congr 1
    exact Finset.sum_congr rfl fun i hi ↦ observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)

/-- Exact unbiasedness of `creDiffInMeans` under SRSWOR `uniformSubsetMeasure U n`
(`1 ≤ n < |U|`). -/
theorem integral_diffInMeans_uniformSubsetMeasure [Fintype U] [DecidableEq U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) (Y₀ Y₁ : U → ℝ) :
    ∫ S, creDiffInMeans S Y₀ Y₁ ∂(uniformSubsetMeasure U n) = finPopATE Y₀ Y₁ := by
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN.le
  simp only [creDiffInMeans_apply]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_subMean_uniformSubsetMeasure hn1 hnN.le Y₁]
  have hcompl : ∫ S, subMean Sᶜ Y₀ ∂(uniformSubsetMeasure U n) = finPopMean Y₀ := by
    have hint := integral_map (μ := uniformSubsetMeasure U n) (φ := fun S : Finset U ↦ Sᶜ)
      (f := fun T : Finset U ↦ subMean T Y₀)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [map_compl_uniformSubsetMeasure hnN.le] at hint
    rw [← hint]; exact integral_subMean_uniformSubsetMeasure (by omega) (Nat.sub_le _ _) Y₀
  rw [hcompl, finPopATE_apply]

/-- Exact finite-population Neyman variance of `creDiffInMeans` under SRSWOR
`uniformSubsetMeasure U n` (`1 ≤ n < |U|`). -/
theorem variance_diffInMeans_uniformSubsetMeasure [Fintype U] [DecidableEq U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < Fintype.card U) (Y₀ Y₁ : U → ℝ) :
    Var[fun S ↦ creDiffInMeans S Y₀ Y₁; uniformSubsetMeasure U n] =
      ((Fintype.card U : ℝ) - (n : ℝ))⁻¹ * finPopVar Y₀ +
        (n : ℝ)⁻¹ * finPopVar Y₁ -
        (Fintype.card U : ℝ)⁻¹ * finPopVar (indivTreatmentEffect Y₀ Y₁) := by
  have _ : IsProbabilityMeasure (uniformSubsetMeasure U n) :=
    isProbabilityMeasure_uniformSubsetMeasure hnN.le
  have hU : 2 ≤ Fintype.card U := by omega
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn_ne : (Fintype.card U : ℝ) - (n : ℝ) ≠ 0 := by
    have : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  set c : ℝ := (n : ℝ) / ((Fintype.card U : ℝ) - (n : ℝ))
  have hcongr : (fun S ↦ creDiffInMeans S Y₀ Y₁) =ᵐ[uniformSubsetMeasure U n]
      fun S ↦ subMean S ((1 : ℝ) • Y₁ + c • Y₀) + (-((Fintype.card U : ℝ) /
        ((Fintype.card U : ℝ) - (n : ℝ))) * finPopMean Y₀) := by
    filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
    have hcomp := subMean_compl_sub_finPopMean hcard hn1 hnN Y₀
    rw [creDiffInMeans_apply, subMean_add, subMean_smul, subMean_smul, one_mul]
    have hsc : subMean Sᶜ Y₀ = finPopMean Y₀ - c * (subMean S Y₀ - finPopMean Y₀) := by
      dsimp only [c]; linarith
    rw [hsc]; dsimp only [c]; field_simp [hNn_ne]; ring
  rw [variance_congr hcongr, variance_add_const Measurable.of_discrete.aestronglyMeasurable,
    variance_subMean_uniformSubsetMeasure hU hn1 hnN.le, finPopVar_linear_comb,
    show indivTreatmentEffect Y₀ Y₁ = Y₁ - Y₀ from rfl, finPopVar_sub_eq]
  dsimp only [c]; field_simp [hN_ne, hn_ne, hNn_ne]; ring

end PotentialOutcomes

/-! ### 3. Neyman OLS (`Y ~ 1 + Z`) -/

section NeymanOLS

variable {U : Type*} [DecidableEq U]

/-- The Neyman two-column OLS design matrix `[1, Z]` with intercept and treatment indicator. -/
def neymanDesign (S : Finset U) : Matrix U (Fin 2) ℝ :=
  designMatrixTwo (fun _ ↦ 1) (treatmentInd S)
theorem neymanDesign_def (S : Finset U) :
    neymanDesign S = designMatrixTwo (fun _ ↦ 1) (treatmentInd S) := by rfl
@[simp] theorem neymanDesign_apply_zero (S : Finset U) (i : U) : neymanDesign S i 0 = 1 :=
  designMatrixTwo_apply_zero _ _ i
@[simp] theorem neymanDesign_apply_one (S : Finset U) (i : U) :
    neymanDesign S i 1 = treatmentInd S i := designMatrixTwo_apply_one _ _ i

private def neymanBasis (S : Finset U) : Matrix U (Fin 2) ℝ :=
  designMatrixTwo (fun i ↦ 1 - treatmentInd S i) (treatmentInd S)

private def neymanTransform : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]

private lemma neymanTransform_det : IsUnit neymanTransform.det := by
  rw [show neymanTransform.det = 1 by simp [neymanTransform, Matrix.det_fin_two]]; exact isUnit_one

private lemma neymanDesign_mul_transform (S : Finset U) :
    neymanDesign S * neymanTransform = neymanBasis S := by
  ext i j; fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, neymanTransform, neymanBasis,
      designMatrixTwo_apply_zero]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, neymanTransform, neymanBasis,
      designMatrixTwo_apply_one]

variable [Fintype U]

/-- The Neyman OLS treatment-effect estimator (slope on `Z` in `Y ~ 1 + Z`). -/
noncomputable def neymanEstimate (S : Finset U) (Y : U → ℝ) : ℝ :=
  multipleOlsEstimate (neymanDesign S) Y 1
theorem neymanEstimate_def (S : Finset U) :
    neymanEstimate S = fun Y ↦ multipleOlsEstimate (neymanDesign S) Y 1 := by rfl
@[simp] theorem neymanEstimate_apply (S : Finset U) (Y : U → ℝ) :
    neymanEstimate S Y = multipleOlsEstimate (neymanDesign S) Y 1 := by rfl

/-- The Eicker–Huber–White (HC0) variance estimate for the Neyman OLS treatment coefficient. -/
noncomputable def neymanEhwVar (S : Finset U) (Y : U → ℝ) : ℝ := ehwVar (neymanDesign S) Y 1
theorem neymanEhwVar_def (S : Finset U) : neymanEhwVar S = fun Y ↦ ehwVar (neymanDesign S) Y 1 := by
  rfl
@[simp] theorem neymanEhwVar_apply (S : Finset U) (Y : U → ℝ) :
    neymanEhwVar S Y = ehwVar (neymanDesign S) Y 1 := by rfl

/-- The Eicker–Huber–White (HC0) standard error for the Neyman OLS treatment coefficient. -/
noncomputable def neymanEhwStdError (S : Finset U) (Y : U → ℝ) : ℝ :=
  ehwStdError (neymanDesign S) Y 1
theorem neymanEhwStdError_def (S : Finset U) :
    neymanEhwStdError S = fun Y ↦ ehwStdError (neymanDesign S) Y 1 := by rfl
@[simp] theorem neymanEhwStdError_apply (S : Finset U) (Y : U → ℝ) :
    neymanEhwStdError S Y = ehwStdError (neymanDesign S) Y 1 := by rfl

private lemma gramMatrix_neymanBasis (S : Finset U) :
    gramMatrix (neymanBasis S) = Matrix.diagonal ![(Sᶜ.card : ℝ), (S.card : ℝ)] := by
  ext j k; rw [gramMatrix_apply]; fin_cases j <;> fin_cases k
  · simp only [Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, neymanBasis,
      designMatrixTwo_apply_zero]; rw [sum_compl_ind_mul]
    rw [Finset.sum_congr rfl fun i hi ↦ show (1 - treatmentInd S i) = 1 by
      simp [Finset.mem_compl.mp hi], Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      neymanBasis, designMatrixTwo_apply_zero, designMatrixTwo_apply_one, treatmentInd_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      neymanBasis, designMatrixTwo_apply_zero, designMatrixTwo_apply_one, treatmentInd_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> ring
  · simp only [Fin.mk_one, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero,
      neymanBasis, designMatrixTwo_apply_one]; rw [sum_arm_ind_mul]
    rw [Finset.sum_congr rfl fun i hi ↦ show treatmentInd S i = 1 by simp [hi],
      Finset.sum_const, nsmul_eq_mul, mul_one]
private lemma isUnit_det_gramMatrix_neymanBasis {S : Finset U} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) : IsUnit (gramMatrix (neymanBasis S)).det := by
  rw [gramMatrix_neymanBasis]
  exact isUnit_det_diagTwo (Nat.cast_ne_zero.mpr hSc.card_ne_zero)
    (Nat.cast_ne_zero.mpr hS.card_ne_zero)
private lemma transpose_neymanBasis_mulVec (S : Finset U) (Y : U → ℝ) :
    (neymanBasis S)ᵀ *ᵥ Y = ![∑ i ∈ Sᶜ, Y i, ∑ i ∈ S, Y i] := by
  ext j; fin_cases j
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Matrix.transpose_apply, neymanBasis,
      designMatrixTwo_apply_zero, Matrix.cons_val_zero]; exact sum_compl_ind_mul S Y
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Matrix.transpose_apply, neymanBasis,
      designMatrixTwo_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact sum_arm_ind_mul S Y
private lemma multipleOlsEstimate_neymanBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (Y : U → ℝ) : multipleOlsEstimate (neymanBasis S) Y = ![subMean Sᶜ Y, subMean S Y] := by
  ext j; rw [multipleOlsEstimate_apply, gramMatrix_neymanBasis,
    inv_diagTwo (Nat.cast_ne_zero.mpr hSc.card_ne_zero) (Nat.cast_ne_zero.mpr hS.card_ne_zero),
    transpose_neymanBasis_mulVec, Matrix.mulVec_diagonal]
  fin_cases j <;> simp [subMean_apply]

/-- Whenever both arms `S` and `Sᶜ` are nonempty, the Neyman OLS Gram matrix is invertible. -/
theorem isUnit_det_gramMatrix_neymanDesign {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    IsUnit (gramMatrix (neymanDesign S)).det :=
  isUnit_det_gramMatrix_of_mul_right (neymanDesign_mul_transform S)
    (isUnit_det_gramMatrix_neymanBasis hS hSc)

/-- The Neyman OLS treatment-effect estimator equals the observed difference in means. -/
theorem neymanEstimate_eq_observedDiffInMeans {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (Y : U → ℝ) : neymanEstimate S Y = observedDiffInMeans S Y := by
  have hEq := multipleOlsEstimate_eq_mulVec_mul_right neymanTransform_det
    (isUnit_det_gramMatrix_neymanDesign hS hSc) Y
  rw [neymanDesign_mul_transform, multipleOlsEstimate_neymanBasis hS hSc Y] at hEq
  rw [neymanEstimate_apply, hEq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, neymanTransform, observedDiffInMeans_apply]
  ring

/-- Exact residual formula for the Neyman OLS regression `Y ~ 1 + Z`. -/
theorem neymanResidual_eq {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (Y : U → ℝ)
    (i : U) :
    multipleOlsResidual (neymanDesign S) Y i =
      if i ∈ S then Y i - subMean S Y else Y i - subMean Sᶜ Y := by
  have hres := multipleOlsResidual_mul_right neymanTransform_det
    (isUnit_det_gramMatrix_neymanDesign hS hSc) Y
  rw [neymanDesign_mul_transform] at hres
  rw [← hres, multipleOlsResidual_apply, multipleOlsEstimate_neymanBasis hS hSc Y,
    neymanBasis, designMatrixTwo_mulVec, treatmentInd_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> ring

/-- Exact finite-sample Eicker–Huber–White (HC0) variance identity for Neyman OLS:
`neymanEhwVar S Y = |S|⁻¹ * subCov S Y Y + |Sᶜ|⁻¹ * subCov Sᶜ Y Y`. -/
theorem neymanEhwVar_eq {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (Y : U → ℝ) :
    neymanEhwVar S Y = (S.card : ℝ)⁻¹ * subCov S Y Y + (Sᶜ.card : ℝ)⁻¹ * subCov Sᶜ Y Y := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  rw [neymanEhwVar_apply, ehwVar_eq_sum_sq_mul_right (neymanDesign_mul_transform S)
    neymanTransform_det (isUnit_det_gramMatrix_neymanBasis hS hSc) Y 1]
  have hu : (gramMatrix (neymanBasis S))⁻¹ *ᵥ neymanTransform 1 =
      ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹] := by
    rw [gramMatrix_neymanBasis, inv_diagTwo hSc_ne hS_ne]
    ext j; fin_cases j <;> simp [Matrix.mulVec_diagonal, neymanTransform]
  rw [hu, ← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl fun i hi ↦ show multipleOlsResidual (neymanDesign S) Y i ^ 2 *
        (neymanBasis S *ᵥ ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹]) i ^ 2 =
        (S.card : ℝ)⁻¹ ^ 2 * ((Y i - subMean S Y) * (Y i - subMean S Y)) by
      rw [neymanResidual_eq hS hSc Y i, neymanBasis, designMatrixTwo_mulVec]; simp [hi]; ring,
    Finset.sum_congr rfl fun i hi ↦ show multipleOlsResidual (neymanDesign S) Y i ^ 2 *
        (neymanBasis S *ᵥ ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹]) i ^ 2 =
        (Sᶜ.card : ℝ)⁻¹ ^ 2 * ((Y i - subMean Sᶜ Y) * (Y i - subMean Sᶜ Y)) by
      rw [neymanResidual_eq hS hSc Y i, neymanBasis, designMatrixTwo_mulVec]
      simp [Finset.mem_compl.mp hi]; ring,
    ← Finset.mul_sum, ← Finset.mul_sum,
    sum_centered_mul_centered_eq_card_mul_subCov S hS Y Y,
    sum_centered_mul_centered_eq_card_mul_subCov Sᶜ hSc Y Y]
  field_simp [hS_ne, hSc_ne]

end NeymanOLS

/-! ### 4. Fisher Additive Covariate-Adjusted OLS (`Y ~ 1 + Z + x`) -/

section FisherOLS

variable {U J : Type*} [DecidableEq U]

/-- The Fisher additive OLS design matrix `[1, Z, x]` indexed by `Fin 2 ⊕ J`. -/
def fisherDesign (S : Finset U) (x : U → (J → ℝ)) : Matrix U (Fin 2 ⊕ J) ℝ :=
  Matrix.of fun i k ↦ Sum.elim (neymanDesign S i) (x i) k
theorem fisherDesign_def (S : Finset U) (x : U → (J → ℝ)) :
    fisherDesign S x = Matrix.of fun i k ↦ Sum.elim (neymanDesign S i) (x i) k := by rfl
@[simp] theorem fisherDesign_apply_inl (S : Finset U) (x : U → (J → ℝ)) (i : U) (k : Fin 2) :
    fisherDesign S x i (Sum.inl k) = neymanDesign S i k := by rfl
@[simp] theorem fisherDesign_apply_inr (S : Finset U) (x : U → (J → ℝ)) (i : U) (j : J) :
    fisherDesign S x i (Sum.inr j) = x i j := by rfl

variable [Fintype U]

/-- Sample pooled within-arm covariate covariance matrix
`(|Sᶜ| / N) • subVecCov Sᶜ x x + (|S| / N) • subVecCov S x x`. -/
noncomputable def pooledSubVecCov (S : Finset U) (x : U → (J → ℝ)) : Matrix J J ℝ :=
  ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) • subVecCov Sᶜ x x +
    ((S.card : ℝ) / (Fintype.card U : ℝ)) • subVecCov S x x
theorem pooledSubVecCov_def (S : Finset U) (x : U → (J → ℝ)) :
    pooledSubVecCov S x = ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) • subVecCov Sᶜ x x +
      ((S.card : ℝ) / (Fintype.card U : ℝ)) • subVecCov S x x := by rfl
@[simp] theorem pooledSubVecCov_apply (S : Finset U) (x : U → (J → ℝ)) (j k : J) :
    pooledSubVecCov S x j k =
      ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subCov Sᶜ (fun i ↦ x i j) (fun i ↦ x i k) +
        ((S.card : ℝ) / (Fintype.card U : ℝ)) * subCov S (fun i ↦ x i j) (fun i ↦ x i k) := by
  simp [pooledSubVecCov_def]

private noncomputable def fisherCenteredCov (S : Finset U) (x : U → (J → ℝ)) : Matrix U J ℝ :=
  Matrix.of fun i j ↦ if i ∈ S then x i j - subVecMean S x j else x i j - subVecMean Sᶜ x j

private noncomputable def fisherBasis (S : Finset U) (x : U → (J → ℝ)) :
    Matrix U (Fin 2 ⊕ J) ℝ :=
  Matrix.of fun i k ↦ Sum.elim (neymanBasis S i) (fisherCenteredCov S x i) k

private lemma gramMatrix_fisherBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (x : U → (J → ℝ)) :
    gramMatrix (fisherBasis S x) =
      Matrix.fromBlocks (Matrix.diagonal ![(Sᶜ.card : ℝ), (S.card : ℝ)]) 0 0
        ((Fintype.card U : ℝ) • pooledSubVecCov S x) := by
  have hN_ne := card_univ_ne_zero_of_nonempty hS
  rw [fisherBasis, gramMatrix_sumElim_of_orth, gramMatrix_neymanBasis]
  · congr 1; ext j k
    rw [gramMatrix_apply, Matrix.smul_apply, smul_eq_mul, pooledSubVecCov_apply,
      ← Finset.sum_add_sum_compl S,
      Finset.sum_congr rfl fun i hi ↦ show fisherCenteredCov S x i j * fisherCenteredCov S x i k =
        (x i j - subMean S (fun r ↦ x r j)) * (x i k - subMean S (fun r ↦ x r k)) by
          simp [fisherCenteredCov, hi],
      Finset.sum_congr rfl fun i hi ↦ show fisherCenteredCov S x i j * fisherCenteredCov S x i k =
        (x i j - subMean Sᶜ (fun r ↦ x r j)) * (x i k - subMean Sᶜ (fun r ↦ x r k)) by
          simp [fisherCenteredCov, Finset.mem_compl.mp hi],
      sum_centered_mul_centered_eq_card_mul_subCov S hS,
      sum_centered_mul_centered_eq_card_mul_subCov Sᶜ hSc]
    field_simp [hN_ne]; ring
  · intro a j; fin_cases a
    · simp only [Fin.zero_eta, neymanBasis, designMatrixTwo_apply_zero]; rw [sum_compl_ind_mul,
        Finset.sum_congr rfl fun i hi ↦ show fisherCenteredCov S x i j =
          x i j - subMean Sᶜ (fun r ↦ x r j) by simp [fisherCenteredCov, Finset.mem_compl.mp hi],
        sum_centered_eq_zero Sᶜ hSc]
    · simp only [Fin.mk_one, neymanBasis, designMatrixTwo_apply_one]; rw [sum_arm_ind_mul,
        Finset.sum_congr rfl fun i hi ↦ show fisherCenteredCov S x i j =
          x i j - subMean S (fun r ↦ x r j) by simp [fisherCenteredCov, hi],
        sum_centered_eq_zero S hS]

variable [Fintype J] [DecidableEq J]

/-- The Fisher OLS treatment-effect estimator (slope on `Z` in `Y ~ 1 + Z + x`). -/
noncomputable def fisherEstimate (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : ℝ :=
  multipleOlsEstimate (fisherDesign S x) Y (Sum.inl 1)
theorem fisherEstimate_def (S : Finset U) (x : U → (J → ℝ)) :
    fisherEstimate S x = fun Y ↦ multipleOlsEstimate (fisherDesign S x) Y (Sum.inl 1) := by rfl
@[simp] theorem fisherEstimate_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    fisherEstimate S x Y = multipleOlsEstimate (fisherDesign S x) Y (Sum.inl 1) := by rfl

/-- The covariate coefficient vector estimated by the Fisher OLS regression `Y ~ 1 + Z + x`. -/
noncomputable def fisherCoef (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : J → ℝ :=
  fun j ↦ multipleOlsEstimate (fisherDesign S x) Y (Sum.inr j)
theorem fisherCoef_def (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    fisherCoef S x Y = fun j ↦ multipleOlsEstimate (fisherDesign S x) Y (Sum.inr j) := by rfl
@[simp] theorem fisherCoef_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) (j : J) :
    fisherCoef S x Y j = multipleOlsEstimate (fisherDesign S x) Y (Sum.inr j) := by rfl

/-- The Eicker–Huber–White (HC0) variance estimate for the Fisher OLS treatment coefficient. -/
noncomputable def fisherEhwVar (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : ℝ :=
  ehwVar (fisherDesign S x) Y (Sum.inl 1)
theorem fisherEhwVar_def (S : Finset U) (x : U → (J → ℝ)) :
    fisherEhwVar S x = fun Y ↦ ehwVar (fisherDesign S x) Y (Sum.inl 1) := by rfl
@[simp] theorem fisherEhwVar_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    fisherEhwVar S x Y = ehwVar (fisherDesign S x) Y (Sum.inl 1) := by rfl

/-- The Eicker–Huber–White (HC0) standard error for the Fisher OLS treatment coefficient. -/
noncomputable def fisherEhwStdError (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : ℝ :=
  ehwStdError (fisherDesign S x) Y (Sum.inl 1)
theorem fisherEhwStdError_def (S : Finset U) (x : U → (J → ℝ)) :
    fisherEhwStdError S x = fun Y ↦ ehwStdError (fisherDesign S x) Y (Sum.inl 1) := by rfl
@[simp] theorem fisherEhwStdError_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    fisherEhwStdError S x Y = ehwStdError (fisherDesign S x) Y (Sum.inl 1) := by rfl

/-- Sample pooled within-arm OLS slope vector `(pooledSubVecCov S x)⁻¹ *ᵥ pooledSubCov(x, Y)`. -/
noncomputable def fisherSampleSlope (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : J → ℝ :=
  (pooledSubVecCov S x)⁻¹ *ᵥ fun j ↦
    ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subCov Sᶜ (fun i ↦ x i j) Y +
      ((S.card : ℝ) / (Fintype.card U : ℝ)) * subCov S (fun i ↦ x i j) Y
theorem fisherSampleSlope_def (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    fisherSampleSlope S x Y = (pooledSubVecCov S x)⁻¹ *ᵥ fun j ↦
      ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subCov Sᶜ (fun i ↦ x i j) Y +
        ((S.card : ℝ) / (Fintype.card U : ℝ)) * subCov S (fun i ↦ x i j) Y := by rfl
@[simp] theorem fisherSampleSlope_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) (j : J) :
    fisherSampleSlope S x Y j = ((pooledSubVecCov S x)⁻¹ *ᵥ fun k ↦
      ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subCov Sᶜ (fun i ↦ x i k) Y +
        ((S.card : ℝ) / (Fintype.card U : ℝ)) * subCov S (fun i ↦ x i k) Y) j := by rfl

private noncomputable def fisherTransform (S : Finset U) (x : U → (J → ℝ)) :
    Matrix (Fin 2 ⊕ J) (Fin 2 ⊕ J) ℝ :=
  Matrix.fromBlocks neymanTransform
    (Matrix.of fun a j ↦ ![-subVecMean Sᶜ x j, -(subVecMean S x j - subVecMean Sᶜ x j)] a) 0 1
private lemma fisherTransform_det (S : Finset U) (x : U → (J → ℝ)) :
    IsUnit (fisherTransform S x).det := by
  rw [fisherTransform, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  exact neymanTransform_det
private lemma fisherDesign_mul_transform (S : Finset U) (x : U → (J → ℝ)) :
    fisherDesign S x * fisherTransform S x = fisherBasis S x := by
  ext i (a | j)
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, fisherTransform,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, fisherDesign_apply_inl, fisherBasis, Matrix.of_apply,
      Sum.elim_inl]
    exact congr_fun (congr_fun (neymanDesign_mul_transform S) i) a
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, fisherTransform,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply,
      fisherDesign_apply_inl, fisherDesign_apply_inr, neymanDesign_apply_zero,
      neymanDesign_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, fisherBasis, fisherCenteredCov,
      Sum.elim_inr, treatmentInd_apply]
    split_ifs <;> ring
private lemma isUnit_det_gramMatrix_fisherBasis {S : Finset U} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) :
    IsUnit (gramMatrix (fisherBasis S x)).det := by
  rw [gramMatrix_fisherBasis hS hSc x]
  exact isUnit_det_fromBlocks_diag
    (isUnit_det_diagTwo (Nat.cast_ne_zero.mpr hSc.card_ne_zero)
      (Nat.cast_ne_zero.mpr hS.card_ne_zero))
    (isUnit_det_smul_matrix (card_univ_ne_zero_of_nonempty hS) hdet)
private lemma inv_gramMatrix_fisherBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) :
    (gramMatrix (fisherBasis S x))⁻¹ =
      Matrix.fromBlocks (Matrix.diagonal ![(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹]) 0 0
        ((Fintype.card U : ℝ)⁻¹ • (pooledSubVecCov S x)⁻¹) := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  have hN_ne := card_univ_ne_zero_of_nonempty hS
  rw [gramMatrix_fisherBasis hS hSc x,
    inv_fromBlocks_diag (isUnit_det_diagTwo hSc_ne hS_ne) (isUnit_det_smul_matrix hN_ne hdet),
    inv_diagTwo hSc_ne hS_ne, inv_smul_matrix hN_ne hdet]
private lemma multipleOlsEstimate_fisherBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) (Y : U → ℝ) :
    multipleOlsEstimate (fisherBasis S x) Y =
      Sum.elim ![subMean Sᶜ Y, subMean S Y] (fisherSampleSlope S x Y) := by
  have hN_ne := card_univ_ne_zero_of_nonempty hS
  rw [multipleOlsEstimate_def, inv_gramMatrix_fisherBasis hS hSc hdet, fisherBasis,
    transpose_sumElim_cols_mulVec, fromBlocks_diag_mulVec, transpose_neymanBasis_mulVec]
  congr 1
  · ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, subMean_apply]
  · have hvec : (fisherCenteredCov S x)ᵀ *ᵥ Y = (Fintype.card U : ℝ) • fun j ↦
        ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subCov Sᶜ (fun i ↦ x i j) Y +
          ((S.card : ℝ) / (Fintype.card U : ℝ)) * subCov S (fun i ↦ x i j) Y := by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
        smul_eq_mul]; rw [← Finset.sum_add_sum_compl S,
        Finset.sum_congr rfl fun i hi ↦ show fisherCenteredCov S x i j * Y i =
          (x i j - subMean S (fun r ↦ x r j)) * Y i by simp [fisherCenteredCov, hi],
        Finset.sum_congr rfl fun i hi ↦ show fisherCenteredCov S x i j * Y i =
          (x i j - subMean Sᶜ (fun r ↦ x r j)) * Y i by
            simp [fisherCenteredCov, Finset.mem_compl.mp hi],
        sum_centered_mul_eq_card_mul_subCov S hS, sum_centered_mul_eq_card_mul_subCov Sᶜ hSc]
      field_simp [hN_ne]; ring
    rw [hvec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
    rfl

/-- Whenever both arms are nonempty and `pooledSubVecCov S x` is invertible, the Fisher OLS Gram
matrix is invertible. -/
theorem isUnit_det_gramMatrix_fisherDesign {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) :
    IsUnit (gramMatrix (fisherDesign S x)).det :=
  isUnit_det_gramMatrix_of_mul_right (fisherDesign_mul_transform S x)
    (isUnit_det_gramMatrix_fisherBasis hS hSc hdet)

/-- The covariate coefficient vector in Fisher OLS equals `fisherSampleSlope S x Y`. -/
theorem fisherCoef_eq_fisherSampleSlope {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) (Y : U → ℝ) :
    fisherCoef S x Y = fisherSampleSlope S x Y := by
  have hEq := multipleOlsEstimate_eq_mulVec_mul_right (fisherTransform_det S x)
    (isUnit_det_gramMatrix_fisherDesign hS hSc hdet) Y
  rw [fisherDesign_mul_transform, multipleOlsEstimate_fisherBasis hS hSc hdet Y] at hEq
  ext j; rw [fisherCoef_apply, hEq]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fisherTransform, Matrix.one_apply]

/-- Exact finite-sample formula for the Fisher OLS treatment-effect estimator:
`fisherEstimate S x Y = observedDiffInMeans S Y - (subVecMean S x - subVecMean Sᶜ x) ⬝ᵥ γ̂_F`. -/
theorem fisherEstimate_eq_diffInMeans_sub {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) (Y : U → ℝ) :
    fisherEstimate S x Y =
      observedDiffInMeans S Y - (subVecMean S x - subVecMean Sᶜ x) ⬝ᵥ fisherSampleSlope S x Y := by
  have hEq := multipleOlsEstimate_eq_mulVec_mul_right (fisherTransform_det S x)
    (isUnit_det_gramMatrix_fisherDesign hS hSc hdet) Y
  rw [fisherDesign_mul_transform, multipleOlsEstimate_fisherBasis hS hSc hdet Y] at hEq
  rw [fisherEstimate_apply, hEq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [fisherTransform, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neymanTransform, Matrix.cons_val_zero,
    Matrix.cons_val_one, observedDiffInMeans_apply, dotProduct, Pi.sub_apply, neg_mul,
    Finset.sum_neg_distrib]; ring

/-- Exact finite-sample residual formula for the Fisher OLS regression `Y ~ 1 + Z + x`. -/
theorem fisherResidual_eq {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) (Y : U → ℝ) (i : U) :
    multipleOlsResidual (fisherDesign S x) Y i =
      if i ∈ S then (Y i - subMean S Y) - (x i - subVecMean S x) ⬝ᵥ fisherSampleSlope S x Y
      else (Y i - subMean Sᶜ Y) - (x i - subVecMean Sᶜ x) ⬝ᵥ fisherSampleSlope S x Y := by
  have hres := multipleOlsResidual_mul_right (fisherTransform_det S x)
    (isUnit_det_gramMatrix_fisherDesign hS hSc hdet) Y
  rw [fisherDesign_mul_transform] at hres
  rw [← hres, multipleOlsResidual_apply, multipleOlsEstimate_fisherBasis hS hSc hdet Y,
    fisherBasis, sumElim_cols_mulVec, neymanBasis, designMatrixTwo_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
    fisherCenteredCov, Matrix.of_apply, Pi.sub_apply]
  split_ifs with hi
  · rw [treatmentInd_of_mem hi]; ring
  · rw [treatmentInd_of_notMem hi]; ring

/-- Exact finite-sample Eicker–Huber–White (HC0) variance decomposition for Fisher OLS, separating
leading within-arm mean squared residual terms from cross and quadratic remainder terms
proportional to `v = (pooledSubVecCov S x)⁻¹ *ᵥ (subVecMean S x - subVecMean Sᶜ x)`. -/
theorem fisherEhwVar_eq {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdet : IsUnit (pooledSubVecCov S x).det) (Y : U → ℝ) :
    fisherEhwVar S x Y =
      (S.card : ℝ)⁻¹ * subMean S (fun i ↦ multipleOlsResidual (fisherDesign S x) Y i ^ 2) +
      (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦ multipleOlsResidual (fisherDesign S x) Y i ^ 2) -
      2 * (Fintype.card U : ℝ)⁻¹ * subMean S (fun i ↦
        multipleOlsResidual (fisherDesign S x) Y i ^ 2 * ((x i - subVecMean S x) ⬝ᵥ
          ((pooledSubVecCov S x)⁻¹ *ᵥ (subVecMean S x - subVecMean Sᶜ x)))) +
      2 * (Fintype.card U : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
        multipleOlsResidual (fisherDesign S x) Y i ^ 2 * ((x i - subVecMean Sᶜ x) ⬝ᵥ
          ((pooledSubVecCov S x)⁻¹ *ᵥ (subVecMean S x - subVecMean Sᶜ x)))) +
      ((S.card : ℝ) / (Fintype.card U : ℝ) ^ 2) * subMean S (fun i ↦
        multipleOlsResidual (fisherDesign S x) Y i ^ 2 * ((x i - subVecMean S x) ⬝ᵥ
          ((pooledSubVecCov S x)⁻¹ *ᵥ (subVecMean S x - subVecMean Sᶜ x))) ^ 2) +
      ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ) ^ 2) * subMean Sᶜ (fun i ↦
        multipleOlsResidual (fisherDesign S x) Y i ^ 2 * ((x i - subVecMean Sᶜ x) ⬝ᵥ
          ((pooledSubVecCov S x)⁻¹ *ᵥ (subVecMean S x - subVecMean Sᶜ x))) ^ 2) := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  set e := multipleOlsResidual (fisherDesign S x) Y
  set v := (pooledSubVecCov S x)⁻¹ *ᵥ (subVecMean S x - subVecMean Sᶜ x)
  rw [fisherEhwVar_apply, ehwVar_eq_sum_sq_mul_right (fisherDesign_mul_transform S x)
    (fisherTransform_det S x) (isUnit_det_gramMatrix_fisherBasis hS hSc hdet) Y (Sum.inl 1)]
  have hrow : fisherTransform S x (Sum.inl 1) =
      Sum.elim ![-1, 1] (-(subVecMean S x - subVecMean Sᶜ x)) := by
    ext (a | j)
    · fin_cases a <;> simp [fisherTransform, neymanTransform]
    · simp [fisherTransform]
  have hu : (gramMatrix (fisherBasis S x))⁻¹ *ᵥ fisherTransform S x (Sum.inl 1) =
      Sum.elim ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹] (-((Fintype.card U : ℝ)⁻¹ • v)) := by
    rw [inv_gramMatrix_fisherBasis hS hSc hdet, hrow, fromBlocks_diag_mulVec]
    congr 1
    · ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal]
    · rw [Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg]
  rw [hu, ← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl fun i hi ↦ show e i ^ 2 * (fisherBasis S x *ᵥ
        Sum.elim ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹] (-((Fintype.card U : ℝ)⁻¹ • v))) i ^ 2 =
        e i ^ 2 * ((S.card : ℝ)⁻¹ + (-(Fintype.card U : ℝ)⁻¹) * ((x i - subVecMean S x) ⬝ᵥ v)) ^ 2
        by congr 2; rw [fisherBasis, sumElim_cols_mulVec, neymanBasis, designMatrixTwo_mulVec,
            treatmentInd_of_mem hi, Matrix.mulVec_neg, Matrix.mulVec_smul]
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.mulVec, dotProduct, fisherCenteredCov, Matrix.of_apply,
            Pi.sub_apply, hi, ↓reduceIte]; ring,
    Finset.sum_congr rfl fun i hi ↦ show e i ^ 2 * (fisherBasis S x *ᵥ
        Sum.elim ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹] (-((Fintype.card U : ℝ)⁻¹ • v))) i ^ 2 =
        e i ^ 2 * (-(Sᶜ.card : ℝ)⁻¹ +
          (-(Fintype.card U : ℝ)⁻¹) * ((x i - subVecMean Sᶜ x) ⬝ᵥ v)) ^ 2 by
      have hnot : i ∉ S := Finset.mem_compl.mp hi
      congr 2; rw [fisherBasis, sumElim_cols_mulVec, neymanBasis, designMatrixTwo_mulVec,
        treatmentInd_of_notMem hnot, Matrix.mulVec_neg, Matrix.mulVec_smul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, fisherCenteredCov, Matrix.of_apply,
        Pi.sub_apply, hnot, ↓reduceIte]; ring,
    sum_arm_sq_linear S hS, sum_arm_sq_linear Sᶜ hSc]
  field_simp [hS_ne, hSc_ne]; ring

end FisherOLS

/-! ### 5. Lin Fully Interacted Covariate-Adjusted OLS (`Y ~ 1 + Z + (x - x̄) + Z(x - x̄)`) -/

section LinOLS

variable {U J : Type*}

/-- Within-subset empirical OLS slope vector `(subVecCov T x x)⁻¹ *ᵥ subCov(x, Y)` on `T`. -/
noncomputable def subOlsSlope [Fintype J] [DecidableEq J]
    (T : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : J → ℝ :=
  (subVecCov T x x)⁻¹ *ᵥ fun j ↦ subCov T (fun i ↦ x i j) Y
theorem subOlsSlope_def [Fintype J] [DecidableEq J]
    (T : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    subOlsSlope T x Y = (subVecCov T x x)⁻¹ *ᵥ fun j ↦ subCov T (fun i ↦ x i j) Y := by rfl
@[simp] theorem subOlsSlope_apply [Fintype J] [DecidableEq J]
    (T : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) (j : J) :
    subOlsSlope T x Y j = ((subVecCov T x x)⁻¹ *ᵥ fun k ↦ subCov T (fun i ↦ x i k) Y) j := by rfl

variable [Fintype U] [DecidableEq U]

/-- The Lin fully interacted OLS design matrix `[1, Z, x - x̄, Z(x - x̄)]`. -/
noncomputable def linDesign (S : Finset U) (x : U → (J → ℝ)) :
    Matrix U (Fin 2 ⊕ (J ⊕ J)) ℝ :=
  Matrix.of fun i k ↦ Sum.elim (neymanDesign S i)
    (Sum.elim (fun j ↦ x i j - finPopVecMean x j)
      (fun j ↦ treatmentInd S i * (x i j - finPopVecMean x j))) k
theorem linDesign_def (S : Finset U) (x : U → (J → ℝ)) :
    linDesign S x = Matrix.of fun i k ↦ Sum.elim (neymanDesign S i)
      (Sum.elim (fun j ↦ x i j - finPopVecMean x j)
        (fun j ↦ treatmentInd S i * (x i j - finPopVecMean x j))) k := by rfl
@[simp] theorem linDesign_apply_inl (S : Finset U) (x : U → (J → ℝ)) (i : U) (k : Fin 2) :
    linDesign S x i (Sum.inl k) = neymanDesign S i k := by rfl
@[simp] theorem linDesign_apply_inr_inl (S : Finset U) (x : U → (J → ℝ)) (i : U) (j : J) :
    linDesign S x i (Sum.inr (Sum.inl j)) = x i j - finPopVecMean x j := by rfl
@[simp] theorem linDesign_apply_inr_inr (S : Finset U) (x : U → (J → ℝ)) (i : U) (j : J) :
    linDesign S x i (Sum.inr (Sum.inr j)) =
      treatmentInd S i * (x i j - finPopVecMean x j) := by rfl

private noncomputable def linCtrlCov (S : Finset U) (x : U → (J → ℝ)) : Matrix U J ℝ :=
  Matrix.of fun i j ↦ (1 - treatmentInd S i) * (x i j - subVecMean Sᶜ x j)
private noncomputable def linTrtCov (S : Finset U) (x : U → (J → ℝ)) : Matrix U J ℝ :=
  Matrix.of fun i j ↦ treatmentInd S i * (x i j - subVecMean S x j)
private noncomputable def linCovBlock (S : Finset U) (x : U → (J → ℝ)) : Matrix U (J ⊕ J) ℝ :=
  Matrix.of fun i m ↦ Sum.elim (linCtrlCov S x i) (linTrtCov S x i) m
private noncomputable def linBasis (S : Finset U) (x : U → (J → ℝ)) :
    Matrix U (Fin 2 ⊕ (J ⊕ J)) ℝ :=
  Matrix.of fun i k ↦ Sum.elim (neymanBasis S i) (linCovBlock S x i) k
private lemma gramMatrix_linBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (x : U → (J → ℝ)) :
    gramMatrix (linBasis S x) =
      Matrix.fromBlocks (Matrix.diagonal ![(Sᶜ.card : ℝ), (S.card : ℝ)]) 0 0
        (Matrix.fromBlocks ((Sᶜ.card : ℝ) • subVecCov Sᶜ x x) 0 0
          ((S.card : ℝ) • subVecCov S x x)) := by
  rw [linBasis, gramMatrix_sumElim_of_orth, gramMatrix_neymanBasis]
  · congr 1; rw [linCovBlock, gramMatrix_sumElim_of_orth]
    · congr 1
      · ext j k; rw [gramMatrix_apply, Matrix.smul_apply, smul_eq_mul, subVecCov_apply,
          ← sum_centered_mul_centered_eq_card_mul_subCov Sᶜ hSc]
        simp only [linCtrlCov, Matrix.of_apply]
        rw [Finset.sum_congr rfl fun _ _ ↦ show (1 - treatmentInd S _) * _ *
            ((1 - treatmentInd S _) * _) = (1 - treatmentInd S _) * ((1 - treatmentInd S _) *
              (x _ j - subVecMean Sᶜ x j) * (x _ k - subVecMean Sᶜ x k)) by ring,
          sum_compl_ind_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
      · ext j k; rw [gramMatrix_apply, Matrix.smul_apply, smul_eq_mul, subVecCov_apply,
          ← sum_centered_mul_centered_eq_card_mul_subCov S hS]
        simp only [linTrtCov, Matrix.of_apply]
        rw [Finset.sum_congr rfl fun _ _ ↦ show treatmentInd S _ * _ * (treatmentInd S _ * _) =
            treatmentInd S _ * (treatmentInd S _ *
              (x _ j - subVecMean S x j) * (x _ k - subVecMean S x k)) by ring,
          sum_arm_ind_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · intro j k; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp only [linCtrlCov, linTrtCov, Matrix.of_apply, treatmentInd_apply]; split_ifs <;> ring
  · intro a m; cases m with
    | inl j =>
      fin_cases a
      · simp only [Fin.zero_eta, neymanBasis, designMatrixTwo_apply_zero, linCovBlock,
          Matrix.of_apply, Sum.elim_inl, linCtrlCov]; rw [sum_compl_ind_mul,
          Finset.sum_congr rfl fun i hi ↦ show (1 - treatmentInd S i) * (x i j - subVecMean Sᶜ x j)
            = x i j - subMean Sᶜ (fun r ↦ x r j) by simp [Finset.mem_compl.mp hi],
          sum_centered_eq_zero Sᶜ hSc]
      · exact Finset.sum_eq_zero fun _ _ ↦ by
          simp only [Fin.mk_one, neymanBasis, designMatrixTwo_apply_one, linCovBlock,
            Matrix.of_apply, Sum.elim_inl, linCtrlCov, treatmentInd_apply]; split_ifs <;> ring
    | inr j =>
      fin_cases a
      · exact Finset.sum_eq_zero fun _ _ ↦ by
          simp only [Fin.zero_eta, neymanBasis, designMatrixTwo_apply_zero, linCovBlock,
            Matrix.of_apply, Sum.elim_inr, linTrtCov, treatmentInd_apply]; split_ifs <;> ring
      · simp only [Fin.mk_one, neymanBasis, designMatrixTwo_apply_one, linCovBlock,
          Matrix.of_apply, Sum.elim_inr, linTrtCov]; rw [sum_arm_ind_mul,
          Finset.sum_congr rfl fun i hi ↦ show treatmentInd S i * (x i j - subVecMean S x j) =
            x i j - subMean S (fun r ↦ x r j) by simp [hi],
          sum_centered_eq_zero S hS]

variable [Fintype J] [DecidableEq J]

/-- The Lin OLS treatment-effect estimator (slope on `Z` in `Y ~ 1 + Z + (x - x̄) + Z(x - x̄)`). -/
noncomputable def linEstimate (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : ℝ :=
  multipleOlsEstimate (linDesign S x) Y (Sum.inl 1)
theorem linEstimate_def (S : Finset U) (x : U → (J → ℝ)) :
    linEstimate S x = fun Y ↦ multipleOlsEstimate (linDesign S x) Y (Sum.inl 1) := by rfl
@[simp] theorem linEstimate_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    linEstimate S x Y = multipleOlsEstimate (linDesign S x) Y (Sum.inl 1) := by rfl

/-- The Eicker–Huber–White (HC0) variance estimate for the Lin OLS treatment coefficient. -/
noncomputable def linEhwVar (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : ℝ :=
  ehwVar (linDesign S x) Y (Sum.inl 1)
theorem linEhwVar_def (S : Finset U) (x : U → (J → ℝ)) :
    linEhwVar S x = fun Y ↦ ehwVar (linDesign S x) Y (Sum.inl 1) := by rfl
@[simp] theorem linEhwVar_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    linEhwVar S x Y = ehwVar (linDesign S x) Y (Sum.inl 1) := by rfl

/-- The Eicker–Huber–White (HC0) standard error for the Lin OLS treatment coefficient. -/
noncomputable def linEhwStdError (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : ℝ :=
  ehwStdError (linDesign S x) Y (Sum.inl 1)
theorem linEhwStdError_def (S : Finset U) (x : U → (J → ℝ)) :
    linEhwStdError S x = fun Y ↦ ehwStdError (linDesign S x) Y (Sum.inl 1) := by rfl
@[simp] theorem linEhwStdError_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    linEhwStdError S x Y = ehwStdError (linDesign S x) Y (Sum.inl 1) := by rfl

/-- Cross-weighted Lin sample slope vector
`(|Sᶜ| / N) • subOlsSlope S x Y + (|S| / N) • subOlsSlope Sᶜ x Y`. -/
noncomputable def linSampleSlope (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) : J → ℝ :=
  ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) • subOlsSlope S x Y +
    ((S.card : ℝ) / (Fintype.card U : ℝ)) • subOlsSlope Sᶜ x Y
theorem linSampleSlope_def (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) :
    linSampleSlope S x Y = ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) • subOlsSlope S x Y +
      ((S.card : ℝ) / (Fintype.card U : ℝ)) • subOlsSlope Sᶜ x Y := by rfl
@[simp] theorem linSampleSlope_apply (S : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ) (j : J) :
    linSampleSlope S x Y j =
      ((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subOlsSlope S x Y j +
        ((S.card : ℝ) / (Fintype.card U : ℝ)) * subOlsSlope Sᶜ x Y j := by rfl

private noncomputable def linTransform (S : Finset U) (x : U → (J → ℝ)) :
    Matrix (Fin 2 ⊕ (J ⊕ J)) (Fin 2 ⊕ (J ⊕ J)) ℝ :=
  Matrix.fromBlocks neymanTransform
    (Matrix.of fun a k ↦
      ![Sum.elim (fun j ↦ -(subVecMean Sᶜ x j - finPopVecMean x j)) (fun _ ↦ 0) k,
        Sum.elim (fun j ↦ subVecMean Sᶜ x j - finPopVecMean x j)
          (fun j ↦ -(subVecMean S x j - finPopVecMean x j)) k] a)
    0 (Matrix.fromBlocks (1 : Matrix J J ℝ) 0 (-1 : Matrix J J ℝ) (1 : Matrix J J ℝ))
private lemma linTransform_det (S : Finset U) (x : U → (J → ℝ)) :
    IsUnit (linTransform S x).det := by
  rw [linTransform, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one, mul_one]; exact neymanTransform_det
private lemma linDesign_mul_transform (S : Finset U) (x : U → (J → ℝ)) :
    linDesign S x * linTransform S x = linBasis S x := by
  ext i (a | (j | j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, linTransform, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      linDesign_apply_inl, linBasis, Matrix.of_apply, Sum.elim_inl]
    exact congr_fun (congr_fun (neymanDesign_mul_transform S) i) a
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, linTransform,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.one_apply, Matrix.neg_apply,
      linDesign_apply_inl, linDesign_apply_inr_inl, linDesign_apply_inr_inr,
      neymanDesign_apply_zero, neymanDesign_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Sum.elim_inl, Sum.elim_inr, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, linBasis, linCovBlock, linCtrlCov,
      treatmentInd_apply]; split_ifs <;> ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, linTransform,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
      Matrix.one_apply, linDesign_apply_inl, linDesign_apply_inr_inl, linDesign_apply_inr_inr,
      neymanDesign_apply_zero, neymanDesign_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, linBasis, linCovBlock, linTrtCov,
      treatmentInd_apply]; split_ifs <;> ring
private lemma isUnit_det_gramMatrix_linBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdetS : IsUnit (subVecCov S x x).det)
    (hdetSc : IsUnit (subVecCov Sᶜ x x).det) : IsUnit (gramMatrix (linBasis S x)).det := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  rw [gramMatrix_linBasis hS hSc x]
  exact isUnit_det_fromBlocks_diag (isUnit_det_diagTwo hSc_ne hS_ne)
    (isUnit_det_fromBlocks_diag (isUnit_det_smul_matrix hSc_ne hdetSc)
      (isUnit_det_smul_matrix hS_ne hdetS))
private lemma inv_gramMatrix_linBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdetS : IsUnit (subVecCov S x x).det)
    (hdetSc : IsUnit (subVecCov Sᶜ x x).det) :
    (gramMatrix (linBasis S x))⁻¹ =
      Matrix.fromBlocks (Matrix.diagonal ![(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹]) 0 0
        (Matrix.fromBlocks ((Sᶜ.card : ℝ)⁻¹ • (subVecCov Sᶜ x x)⁻¹) 0 0
          ((S.card : ℝ)⁻¹ • (subVecCov S x x)⁻¹)) := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  rw [gramMatrix_linBasis hS hSc x,
    inv_fromBlocks_diag (isUnit_det_diagTwo hSc_ne hS_ne)
      (isUnit_det_fromBlocks_diag (isUnit_det_smul_matrix hSc_ne hdetSc)
        (isUnit_det_smul_matrix hS_ne hdetS)),
    inv_diagTwo hSc_ne hS_ne, inv_fromBlocks_diag (isUnit_det_smul_matrix hSc_ne hdetSc)
      (isUnit_det_smul_matrix hS_ne hdetS),
    inv_smul_matrix hSc_ne hdetSc, inv_smul_matrix hS_ne hdetS]
private lemma multipleOlsEstimate_linBasis {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdetS : IsUnit (subVecCov S x x).det)
    (hdetSc : IsUnit (subVecCov Sᶜ x x).det) (Y : U → ℝ) :
    multipleOlsEstimate (linBasis S x) Y =
      Sum.elim ![subMean Sᶜ Y, subMean S Y]
        (Sum.elim (subOlsSlope Sᶜ x Y) (subOlsSlope S x Y)) := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  rw [multipleOlsEstimate_def, inv_gramMatrix_linBasis hS hSc hdetS hdetSc, linBasis,
    transpose_sumElim_cols_mulVec, fromBlocks_diag_mulVec, transpose_neymanBasis_mulVec,
    linCovBlock, transpose_sumElim_cols_mulVec, fromBlocks_diag_mulVec]
  congr 1
  · ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, subMean_apply]
  · congr 1
    · rw [show (linCtrlCov S x)ᵀ *ᵥ Y = (Sᶜ.card : ℝ) • fun j ↦ subCov Sᶜ (fun i ↦ x i j) Y by
          ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, linCtrlCov,
            Matrix.of_apply, Pi.smul_apply, smul_eq_mul, subVecMean_apply]
          rw [Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _, sum_compl_ind_mul]
          exact sum_centered_mul_eq_card_mul_subCov Sᶜ hSc (fun i ↦ x i j) Y,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hSc_ne, one_smul]; rfl
    · rw [show (linTrtCov S x)ᵀ *ᵥ Y = (S.card : ℝ) • fun j ↦ subCov S (fun i ↦ x i j) Y by
          ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, linTrtCov,
            Matrix.of_apply, Pi.smul_apply, smul_eq_mul, subVecMean_apply]
          rw [Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _, sum_arm_ind_mul]
          exact sum_centered_mul_eq_card_mul_subCov S hS (fun i ↦ x i j) Y,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hS_ne, one_smul]; rfl

/-- Whenever both arms are nonempty and both within-arm covariate covariance matrices
`subVecCov S x x` and `subVecCov Sᶜ x x` are invertible, the Lin OLS Gram matrix is invertible. -/
theorem isUnit_det_gramMatrix_linDesign {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdetS : IsUnit (subVecCov S x x).det)
    (hdetSc : IsUnit (subVecCov Sᶜ x x).det) : IsUnit (gramMatrix (linDesign S x)).det :=
  isUnit_det_gramMatrix_of_mul_right (linDesign_mul_transform S x)
    (isUnit_det_gramMatrix_linBasis hS hSc hdetS hdetSc)

/-- Arm-difference representation of the Lin OLS treatment-effect estimator. -/
theorem linEstimate_eq_arm_diff {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdetS : IsUnit (subVecCov S x x).det)
    (hdetSc : IsUnit (subVecCov Sᶜ x x).det) (Y : U → ℝ) :
    linEstimate S x Y =
      (subMean S Y - (subVecMean S x - finPopVecMean x) ⬝ᵥ subOlsSlope S x Y) -
      (subMean Sᶜ Y - (subVecMean Sᶜ x - finPopVecMean x) ⬝ᵥ subOlsSlope Sᶜ x Y) := by
  have hEq := multipleOlsEstimate_eq_mulVec_mul_right (linTransform_det S x)
    (isUnit_det_gramMatrix_linDesign hS hSc hdetS hdetSc) Y
  rw [linDesign_mul_transform, multipleOlsEstimate_linBasis hS hSc hdetS hdetSc Y] at hEq
  rw [linEstimate_apply, hEq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_sum_type]
  simp only [linTransform, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neymanTransform, Matrix.cons_val_zero, Matrix.cons_val_one,
    dotProduct, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib]; ring

/-- Difference-in-means representation of the Lin OLS treatment-effect estimator:
`linEstimate S x Y = observedDiffInMeans S Y - (subVecMean S x - subVecMean Sᶜ x) ⬝ᵥ γ̂_L`. -/
theorem linEstimate_eq_diffInMeans_sub {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {x : U → (J → ℝ)} (hdetS : IsUnit (subVecCov S x x).det)
    (hdetSc : IsUnit (subVecCov Sᶜ x x).det) (Y : U → ℝ) :
    linEstimate S x Y =
      observedDiffInMeans S Y - (subVecMean S x - subVecMean Sᶜ x) ⬝ᵥ linSampleSlope S x Y := by
  have hN_ne := card_univ_ne_zero_of_nonempty hS
  have hcard : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card U : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl S
  have hsplit : (S.card : ℝ) / (Fintype.card U : ℝ) +
      (Sᶜ.card : ℝ) / (Fintype.card U : ℝ) = 1 := by rw [← add_div, hcard, div_self hN_ne]
  rw [linEstimate_eq_arm_diff hS hSc hdetS hdetSc Y, observedDiffInMeans_apply]
  simp only [dotProduct, Pi.sub_apply, linSampleSlope_apply]
  have hsum : (∑ j : J, (subVecMean S x j - finPopVecMean x j) * subOlsSlope S x Y j) -
      (∑ j : J, (subVecMean Sᶜ x j - finPopVecMean x j) * subOlsSlope Sᶜ x Y j) =
      ∑ j : J, (subVecMean S x j - subVecMean Sᶜ x j) *
        (((Sᶜ.card : ℝ) / (Fintype.card U : ℝ)) * subOlsSlope S x Y j +
          ((S.card : ℝ) / (Fintype.card U : ℝ)) * subOlsSlope Sᶜ x Y j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := subMean_compl_identity hS hSc (fun i ↦ x i j)
    simp only [subVecMean_apply, finPopVecMean_apply, hm]
    rw [show (S.card : ℝ) / (Fintype.card U : ℝ) = 1 - (Sᶜ.card : ℝ) / (Fintype.card U : ℝ) by
      linarith]; ring
  linarith

/-- Exact finite-sample residual formula for the Lin OLS regression
`Y ~ 1 + Z + (x - x̄) + Z(x - x̄)`. -/
theorem linResidual_eq {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : U → (J → ℝ)}
    (hdetS : IsUnit (subVecCov S x x).det) (hdetSc : IsUnit (subVecCov Sᶜ x x).det)
    (Y : U → ℝ) (i : U) :
    multipleOlsResidual (linDesign S x) Y i =
      if i ∈ S then (Y i - subMean S Y) - (x i - subVecMean S x) ⬝ᵥ subOlsSlope S x Y
      else (Y i - subMean Sᶜ Y) - (x i - subVecMean Sᶜ x) ⬝ᵥ subOlsSlope Sᶜ x Y := by
  have hres := multipleOlsResidual_mul_right (linTransform_det S x)
    (isUnit_det_gramMatrix_linDesign hS hSc hdetS hdetSc) Y
  rw [linDesign_mul_transform] at hres
  rw [← hres, multipleOlsResidual_apply, multipleOlsEstimate_linBasis hS hSc hdetS hdetSc Y,
    linBasis, sumElim_cols_mulVec, linCovBlock, sumElim_cols_mulVec, neymanBasis,
    designMatrixTwo_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
    linCtrlCov, linTrtCov, Matrix.of_apply, Pi.sub_apply]
  split_ifs with hi
  · simp only [treatmentInd_of_mem hi, sub_self, zero_mul, Finset.sum_const_zero, one_mul]; ring
  · simp only [treatmentInd_of_notMem hi, sub_zero, zero_mul, Finset.sum_const_zero, one_mul]; ring

/-- Exact finite-sample Eicker–Huber–White (HC0) variance decomposition for Lin OLS, decoupling
across arms into leading mean squared residual terms plus cross and quadratic remainder terms
proportional to `v₁ = (subVecCov S x x)⁻¹ *ᵥ (subVecMean S x - finPopVecMean x)` and
`v₀ = (subVecCov Sᶜ x x)⁻¹ *ᵥ (subVecMean Sᶜ x - finPopVecMean x)`. -/
theorem linEhwVar_eq {S : Finset U} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : U → (J → ℝ)}
    (hdetS : IsUnit (subVecCov S x x).det) (hdetSc : IsUnit (subVecCov Sᶜ x x).det)
    (Y : U → ℝ) :
    linEhwVar S x Y =
      (S.card : ℝ)⁻¹ * subMean S (fun i ↦ multipleOlsResidual (linDesign S x) Y i ^ 2) +
      (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦ multipleOlsResidual (linDesign S x) Y i ^ 2) -
      2 * (S.card : ℝ)⁻¹ * subMean S (fun i ↦
        multipleOlsResidual (linDesign S x) Y i ^ 2 * ((x i - subVecMean S x) ⬝ᵥ
          ((subVecCov S x x)⁻¹ *ᵥ (subVecMean S x - finPopVecMean x)))) -
      2 * (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
        multipleOlsResidual (linDesign S x) Y i ^ 2 * ((x i - subVecMean Sᶜ x) ⬝ᵥ
          ((subVecCov Sᶜ x x)⁻¹ *ᵥ (subVecMean Sᶜ x - finPopVecMean x)))) +
      (S.card : ℝ)⁻¹ * subMean S (fun i ↦
        multipleOlsResidual (linDesign S x) Y i ^ 2 * ((x i - subVecMean S x) ⬝ᵥ
          ((subVecCov S x x)⁻¹ *ᵥ (subVecMean S x - finPopVecMean x))) ^ 2) +
      (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
        multipleOlsResidual (linDesign S x) Y i ^ 2 * ((x i - subVecMean Sᶜ x) ⬝ᵥ
          ((subVecCov Sᶜ x x)⁻¹ *ᵥ (subVecMean Sᶜ x - finPopVecMean x))) ^ 2) := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hSc_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc.card_ne_zero
  set e := multipleOlsResidual (linDesign S x) Y
  set v₁ := (subVecCov S x x)⁻¹ *ᵥ (subVecMean S x - finPopVecMean x)
  set v₀ := (subVecCov Sᶜ x x)⁻¹ *ᵥ (subVecMean Sᶜ x - finPopVecMean x)
  rw [linEhwVar_apply, ehwVar_eq_sum_sq_mul_right (linDesign_mul_transform S x)
    (linTransform_det S x) (isUnit_det_gramMatrix_linBasis hS hSc hdetS hdetSc) Y (Sum.inl 1)]
  have hrow : linTransform S x (Sum.inl 1) =
      Sum.elim ![-1, 1]
        (Sum.elim (subVecMean Sᶜ x - finPopVecMean x) (-(subVecMean S x - finPopVecMean x))) := by
    ext (a | (j | j))
    · fin_cases a <;> simp [linTransform, neymanTransform]
    · simp [linTransform]
    · simp [linTransform]
  have hu : (gramMatrix (linBasis S x))⁻¹ *ᵥ linTransform S x (Sum.inl 1) =
      Sum.elim ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹]
        (Sum.elim ((Sᶜ.card : ℝ)⁻¹ • v₀) (-((S.card : ℝ)⁻¹ • v₁))) := by
    rw [inv_gramMatrix_linBasis hS hSc hdetS hdetSc, hrow, fromBlocks_diag_mulVec,
      fromBlocks_diag_mulVec]
    congr 1
    · ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal]
    · congr 1
      · rw [Matrix.smul_mulVec]
      · rw [Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg]
  rw [hu, ← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl fun i hi ↦ show e i ^ 2 * (linBasis S x *ᵥ
        Sum.elim ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹]
          (Sum.elim ((Sᶜ.card : ℝ)⁻¹ • v₀) (-((S.card : ℝ)⁻¹ • v₁)))) i ^ 2 =
        e i ^ 2 * ((S.card : ℝ)⁻¹ + (-(S.card : ℝ)⁻¹) * ((x i - subVecMean S x) ⬝ᵥ v₁)) ^ 2 by
      congr 2; rw [linBasis, sumElim_cols_mulVec, linCovBlock, sumElim_cols_mulVec, neymanBasis,
        designMatrixTwo_mulVec, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_smul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, linCtrlCov, linTrtCov, Matrix.of_apply,
        treatmentInd_of_mem hi, sub_self, zero_mul, Finset.sum_const_zero, one_mul, Pi.sub_apply]
      ring,
    Finset.sum_congr rfl fun i hi ↦ show e i ^ 2 * (linBasis S x *ᵥ
        Sum.elim ![-(Sᶜ.card : ℝ)⁻¹, (S.card : ℝ)⁻¹]
          (Sum.elim ((Sᶜ.card : ℝ)⁻¹ • v₀) (-((S.card : ℝ)⁻¹ • v₁)))) i ^ 2 =
        e i ^ 2 * (-(Sᶜ.card : ℝ)⁻¹ + (Sᶜ.card : ℝ)⁻¹ * ((x i - subVecMean Sᶜ x) ⬝ᵥ v₀)) ^ 2 by
      have hnot : i ∉ S := Finset.mem_compl.mp hi
      congr 2; rw [linBasis, sumElim_cols_mulVec, linCovBlock, sumElim_cols_mulVec, neymanBasis,
        designMatrixTwo_mulVec, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_smul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, linCtrlCov, linTrtCov, Matrix.of_apply,
        treatmentInd_of_notMem hnot, sub_zero, zero_mul, Finset.sum_const_zero, one_mul,
        Pi.sub_apply]; ring,
    sum_arm_sq_linear S hS, sum_arm_sq_linear Sᶜ hSc]
  field_simp [hS_ne, hSc_ne]; ring

end LinOLS

/-! ### 6. Population Adjustment Quantities, Variance Ordering, and Column-Space Monotonicity -/

section PopulationAdjustment

variable {U J : Type*}

/-- Covariate-adjusted outcome `i ↦ Y i - (x i ⬝ᵥ γ)`. -/
def adjustedOutcome [Fintype J] (x : U → (J → ℝ)) (Y : U → ℝ) (γ : J → ℝ) (i : U) : ℝ :=
  Y i - (x i ⬝ᵥ γ)
theorem adjustedOutcome_def [Fintype J] (x : U → (J → ℝ)) (Y : U → ℝ) (γ : J → ℝ) :
    adjustedOutcome x Y γ = fun i ↦ Y i - (x i ⬝ᵥ γ) := by rfl
@[simp] theorem adjustedOutcome_apply [Fintype J]
    (x : U → (J → ℝ)) (Y : U → ℝ) (γ : J → ℝ) (i : U) :
    adjustedOutcome x Y γ i = Y i - (x i ⬝ᵥ γ) := by rfl

/-- CRE asymptotic variance formula `e₀⁻¹ * S₀Sq + e₁⁻¹ * S₁Sq - SτSq`. -/
noncomputable def creAsyVar (e₀ e₁ S₀Sq S₁Sq SτSq : ℝ) : ℝ := e₀⁻¹ * S₀Sq + e₁⁻¹ * S₁Sq - SτSq
theorem creAsyVar_def :
    creAsyVar = fun e₀ e₁ S₀Sq S₁Sq SτSq ↦ e₀⁻¹ * S₀Sq + e₁⁻¹ * S₁Sq - SτSq := by rfl
@[simp] theorem creAsyVar_apply (e₀ e₁ S₀Sq S₁Sq SτSq : ℝ) :
    creAsyVar e₀ e₁ S₀Sq S₁Sq SτSq = e₀⁻¹ * S₀Sq + e₁⁻¹ * S₁Sq - SτSq := by rfl

variable [Fintype U]

/-- Finite-population Neyman CRE variance `e₀⁻¹ * S₀² + e₁⁻¹ * S₁² - S_τ²`. -/
noncomputable def finPopCreVar (e₀ e₁ : ℝ) (Y₀ Y₁ : U → ℝ) : ℝ :=
  creAsyVar e₀ e₁ (finPopVar Y₀) (finPopVar Y₁) (finPopVar (indivTreatmentEffect Y₀ Y₁))
theorem finPopCreVar_def (e₀ e₁ : ℝ) :
    finPopCreVar (U := U) e₀ e₁ = fun Y₀ Y₁ ↦ creAsyVar e₀ e₁ (finPopVar Y₀) (finPopVar Y₁)
      (finPopVar (indivTreatmentEffect Y₀ Y₁)) := by rfl
@[simp] theorem finPopCreVar_apply (e₀ e₁ : ℝ) (Y₀ Y₁ : U → ℝ) :
    finPopCreVar e₀ e₁ Y₀ Y₁ = creAsyVar e₀ e₁ (finPopVar Y₀) (finPopVar Y₁)
      (finPopVar (indivTreatmentEffect Y₀ Y₁)) := by rfl

/-- Weighted-outcome variational identity: for `e₀, e₁ > 0` with `e₀ + e₁ = 1`,
`finPopCreVar e₀ e₁ Y₀ Y₁ = finPopVar (fun i ↦ √(e₁ / e₀) * Y₀ i + √(e₀ / e₁) * Y₁ i)`. -/
theorem finPopCreVar_eq_finPopVar_weighted {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (hsum : e₀ + e₁ = 1) (Y₀ Y₁ : U → ℝ) :
    finPopCreVar e₀ e₁ Y₀ Y₁ =
      finPopVar (fun i ↦ Real.sqrt (e₁ / e₀) * Y₀ i + Real.sqrt (e₀ / e₁) * Y₁ i) := by
  set a := Real.sqrt (e₁ / e₀)
  set b := Real.sqrt (e₀ / e₁)
  have ha2 : a ^ 2 = e₁ / e₀ := Real.sq_sqrt (div_pos he₁ he₀).le
  have hb2 : b ^ 2 = e₀ / e₁ := Real.sq_sqrt (div_pos he₀ he₁).le
  have hab : a * b = 1 := by
    rw [← Real.sqrt_mul (div_pos he₁ he₀).le,
      show (e₁ / e₀) * (e₀ / e₁) = 1 by field_simp [he₀.ne', he₁.ne'], Real.sqrt_one]
  have h1 : e₀⁻¹ = e₁ / e₀ + 1 := by field_simp [he₀.ne']; linarith
  have h2 : e₁⁻¹ = e₀ / e₁ + 1 := by field_simp [he₁.ne']; linarith
  rw [show (fun i ↦ a * Y₀ i + b * Y₁ i) = a • Y₀ + b • Y₁ from rfl, finPopVar_linear_comb,
    ha2, hb2, hab, finPopCreVar_apply, creAsyVar_apply,
    show indivTreatmentEffect Y₀ Y₁ = Y₁ - Y₀ from rfl, finPopVar_sub_eq, finPopCov_symm Y₁ Y₀,
    h1, h2]; ring

variable [Fintype J] [DecidableEq J]

/-- Finite-population OLS slope vector `(finPopVecVar x)⁻¹ *ᵥ finPopCov(x, Y)`. -/
noncomputable def popOlsSlope (x : U → (J → ℝ)) (Y : U → ℝ) : J → ℝ :=
  (finPopVecVar x)⁻¹ *ᵥ fun j ↦ finPopCov (fun i ↦ x i j) Y
theorem popOlsSlope_def (x : U → (J → ℝ)) (Y : U → ℝ) :
    popOlsSlope x Y = (finPopVecVar x)⁻¹ *ᵥ fun j ↦ finPopCov (fun i ↦ x i j) Y := by rfl
@[simp] theorem popOlsSlope_apply (x : U → (J → ℝ)) (Y : U → ℝ) (j : J) :
    popOlsSlope x Y j = ((finPopVecVar x)⁻¹ *ᵥ fun k ↦ finPopCov (fun i ↦ x i k) Y) j := by rfl

/-- Finite-population Fisher adjustment slope `e₀ • popOlsSlope x Y₀ + e₁ • popOlsSlope x Y₁`. -/
noncomputable def popFisherSlope (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) : J → ℝ :=
  e₀ • popOlsSlope x Y₀ + e₁ • popOlsSlope x Y₁
theorem popFisherSlope_def (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    popFisherSlope e₀ e₁ x Y₀ Y₁ = e₀ • popOlsSlope x Y₀ + e₁ • popOlsSlope x Y₁ := by rfl
@[simp] theorem popFisherSlope_apply (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) (j : J) :
    popFisherSlope e₀ e₁ x Y₀ Y₁ j = e₀ * popOlsSlope x Y₀ j + e₁ * popOlsSlope x Y₁ j := by rfl

/-- Finite-population Fisher-adjusted CRE variance using the common slope
`γ_F = popFisherSlope e₀ e₁ x Y₀ Y₁`. -/
noncomputable def finPopCreVarFisher (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) : ℝ :=
  finPopCreVar e₀ e₁ (adjustedOutcome x Y₀ (popFisherSlope e₀ e₁ x Y₀ Y₁))
    (adjustedOutcome x Y₁ (popFisherSlope e₀ e₁ x Y₀ Y₁))
theorem finPopCreVarFisher_def (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarFisher e₀ e₁ x Y₀ Y₁ =
      finPopCreVar e₀ e₁ (adjustedOutcome x Y₀ (popFisherSlope e₀ e₁ x Y₀ Y₁))
        (adjustedOutcome x Y₁ (popFisherSlope e₀ e₁ x Y₀ Y₁)) := by rfl
@[simp] theorem finPopCreVarFisher_apply (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarFisher e₀ e₁ x Y₀ Y₁ =
      finPopCreVar e₀ e₁ (adjustedOutcome x Y₀ (popFisherSlope e₀ e₁ x Y₀ Y₁))
        (adjustedOutcome x Y₁ (popFisherSlope e₀ e₁ x Y₀ Y₁)) := by rfl

/-- Explicit `creAsyVar` expansion of `finPopCreVarFisher`, showing that the treatment-effect
variance term equals the unadjusted `finPopVar (indivTreatmentEffect Y₀ Y₁)`. -/
theorem finPopCreVarFisher_eq_creAsyVar (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarFisher e₀ e₁ x Y₀ Y₁ =
      creAsyVar e₀ e₁ (finPopVar (adjustedOutcome x Y₀ (popFisherSlope e₀ e₁ x Y₀ Y₁)))
        (finPopVar (adjustedOutcome x Y₁ (popFisherSlope e₀ e₁ x Y₀ Y₁)))
        (finPopVar (indivTreatmentEffect Y₀ Y₁)) := by
  rw [finPopCreVarFisher_apply, finPopCreVar_apply]
  congr 2; ext i; simp [indivTreatmentEffect_apply, adjustedOutcome_apply]

/-- Finite-population Lin-adjusted CRE variance using arm-specific population OLS slopes
`popOlsSlope x Y₀` and `popOlsSlope x Y₁`. -/
noncomputable def finPopCreVarLin (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) : ℝ :=
  finPopCreVar e₀ e₁ (adjustedOutcome x Y₀ (popOlsSlope x Y₀))
    (adjustedOutcome x Y₁ (popOlsSlope x Y₁))
theorem finPopCreVarLin_def (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarLin e₀ e₁ x Y₀ Y₁ =
      finPopCreVar e₀ e₁ (adjustedOutcome x Y₀ (popOlsSlope x Y₀))
        (adjustedOutcome x Y₁ (popOlsSlope x Y₁)) := by rfl
@[simp] theorem finPopCreVarLin_apply (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarLin e₀ e₁ x Y₀ Y₁ =
      finPopCreVar e₀ e₁ (adjustedOutcome x Y₀ (popOlsSlope x Y₀))
        (adjustedOutcome x Y₁ (popOlsSlope x Y₁)) := by rfl

/-- Explicit `creAsyVar` expansion of `finPopCreVarLin` with
`γ_τ = popOlsSlope x Y₁ - popOlsSlope x Y₀`. -/
theorem finPopCreVarLin_eq_creAsyVar (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarLin e₀ e₁ x Y₀ Y₁ =
      creAsyVar e₀ e₁ (finPopVar (adjustedOutcome x Y₀ (popOlsSlope x Y₀)))
        (finPopVar (adjustedOutcome x Y₁ (popOlsSlope x Y₁)))
        (finPopVar (adjustedOutcome x (indivTreatmentEffect Y₀ Y₁)
          (popOlsSlope x Y₁ - popOlsSlope x Y₀))) := by
  rw [finPopCreVarLin_apply, finPopCreVar_apply]
  congr 2; ext i
  simp only [indivTreatmentEffect_apply, adjustedOutcome_apply, dotProduct_sub]; ring

private lemma popOlsSlope_linear_comb (a b : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    popOlsSlope x (fun i ↦ a * Y₀ i + b * Y₁ i) = a • popOlsSlope x Y₀ + b • popOlsSlope x Y₁ := by
  have hcov : (fun j ↦ finPopCov (fun i ↦ x i j) (fun i ↦ a * Y₀ i + b * Y₁ i)) =
      a • (fun j ↦ finPopCov (fun i ↦ x i j) Y₀) + b • (fun j ↦ finPopCov (fun i ↦ x i j) Y₁) := by
    ext j; rw [show (fun i ↦ a * Y₀ i + b * Y₁ i) = a • Y₀ + b • Y₁ from rfl,
      finPopCov_add_right, finPopCov_smul_right, finPopCov_smul_right]; rfl
  rw [popOlsSlope_def, hcov, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl

/-- Pythagorean finite-population OLS optimality identity when `finPopVecVar x` is invertible. -/
theorem finPopVar_adjustedOutcome_eq_add {x : U → (J → ℝ)} (hdet : IsUnit (finPopVecVar x).det)
    (w : U → ℝ) (β : J → ℝ) :
    finPopVar (adjustedOutcome x w β) =
      finPopVar (adjustedOutcome x w (popOlsSlope x w)) +
        finPopVar (fun i ↦ x i ⬝ᵥ (β - popOlsSlope x w)) := by
  set γ := popOlsSlope x w
  set d := β - γ
  set r := adjustedOutcome x w γ
  have hdecomp : adjustedOutcome x w β = r - fun i ↦ x i ⬝ᵥ d := by
    ext i; simp only [adjustedOutcome_apply, r, d, Pi.sub_apply, dotProduct_sub]; ring
  have horth : finPopCov r (fun i ↦ x i ⬝ᵥ d) = 0 := by
    have hnorm : finPopVecVar x *ᵥ γ = fun j ↦ finPopCov (fun i ↦ x i j) w := by
      rw [show γ = (finPopVecVar x)⁻¹ *ᵥ fun j ↦ finPopCov (fun i ↦ x i j) w from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [show (fun i ↦ x i ⬝ᵥ d) = fun i ↦ ∑ j : J, d j * x i j from
        funext fun i ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, finPopCov_sum_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (fun i ↦ d j * x i j) = d j • fun i ↦ x i j from rfl, finPopCov_smul_right,
      finPopCov_symm,
      show r = w - fun i ↦ ∑ k : J, γ k * x i k from
        funext fun i ↦ by simp only [r, adjustedOutcome_apply, Pi.sub_apply, dotProduct]
                          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      finPopCov_sub_right, finPopCov_sum_right,
      show ∑ k : J, finPopCov (fun i ↦ x i j) (fun i ↦ γ k * x i k) = (finPopVecVar x *ᵥ γ) j by
        simp only [Matrix.mulVec, dotProduct, finPopVecVar_apply, finPopVecCov_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (fun i ↦ γ k * x i k) = γ k • fun i ↦ x i k from rfl, finPopCov_smul_right]; ring,
      hnorm]; ring
  rw [hdecomp, finPopVar_sub_eq, horth]; ring

/-- Population OLS optimality: when `finPopVecVar x` is invertible, `popOlsSlope x w` minimizes
`finPopVar (adjustedOutcome x w β)` over all `β : J → ℝ`. -/
theorem finPopVar_adjustedOutcome_popOlsSlope_le {x : U → (J → ℝ)}
    (hdet : IsUnit (finPopVecVar x).det) (w : U → ℝ) (β : J → ℝ) :
    finPopVar (adjustedOutcome x w (popOlsSlope x w)) ≤ finPopVar (adjustedOutcome x w β) := by
  rw [finPopVar_adjustedOutcome_eq_add hdet w β]
  linarith [finPopVar_nonneg (fun i ↦ x i ⬝ᵥ (β - popOlsSlope x w))]

/-- Master optimality bound: Lin's asymptotic CRE variance is bounded above by the CRE variance
of any pair of linear covariate adjustments `(β₀, β₁)`. -/
theorem finPopCreVarLin_le_adjusted {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (hsum : e₀ + e₁ = 1) {x : U → (J → ℝ)} (hdet : IsUnit (finPopVecVar x).det)
    (Y₀ Y₁ : U → ℝ) (β₀ β₁ : J → ℝ) :
    finPopCreVarLin e₀ e₁ x Y₀ Y₁ ≤
      finPopCreVar e₀ e₁ (adjustedOutcome x Y₀ β₀) (adjustedOutcome x Y₁ β₁) := by
  set a := Real.sqrt (e₁ / e₀)
  set b := Real.sqrt (e₀ / e₁)
  set w : U → ℝ := fun i ↦ a * Y₀ i + b * Y₁ i
  rw [finPopCreVarLin_apply, finPopCreVar_eq_finPopVar_weighted he₀ he₁ hsum,
    finPopCreVar_eq_finPopVar_weighted he₀ he₁ hsum,
    show (fun i ↦ a * adjustedOutcome x Y₀ (popOlsSlope x Y₀) i +
        b * adjustedOutcome x Y₁ (popOlsSlope x Y₁) i) = adjustedOutcome x w (popOlsSlope x w) by
      ext i; simp only [adjustedOutcome_apply, popOlsSlope_linear_comb a b x Y₀ Y₁,
        dotProduct_add, dotProduct_smul, w, smul_eq_mul]; ring,
    show (fun i ↦ a * adjustedOutcome x Y₀ β₀ i + b * adjustedOutcome x Y₁ β₁ i) =
        adjustedOutcome x w (a • β₀ + b • β₁) by
      ext i; simp only [adjustedOutcome_apply, dotProduct_add, dotProduct_smul, w, smul_eq_mul]
      ring]
  exact finPopVar_adjustedOutcome_popOlsSlope_le hdet w (a • β₀ + b • β₁)

/-- Lin's asymptotic CRE variance never exceeds the unadjusted Neyman CRE variance. -/
theorem finPopCreVarLin_le_neyman {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁) (hsum : e₀ + e₁ = 1)
    {x : U → (J → ℝ)} (hdet : IsUnit (finPopVecVar x).det) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarLin e₀ e₁ x Y₀ Y₁ ≤ finPopCreVar e₀ e₁ Y₀ Y₁ := by
  have h := finPopCreVarLin_le_adjusted he₀ he₁ hsum hdet Y₀ Y₁ 0 0
  rwa [show adjustedOutcome x Y₀ 0 = Y₀ from by ext i; simp [adjustedOutcome_apply],
    show adjustedOutcome x Y₁ 0 = Y₁ from by ext i; simp [adjustedOutcome_apply]] at h

/-- Lin's asymptotic CRE variance never exceeds the Fisher additive-adjustment CRE variance. -/
theorem finPopCreVarLin_le_fisher {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁) (hsum : e₀ + e₁ = 1)
    {x : U → (J → ℝ)} (hdet : IsUnit (finPopVecVar x).det) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarLin e₀ e₁ x Y₀ Y₁ ≤ finPopCreVarFisher e₀ e₁ x Y₀ Y₁ :=
  finPopCreVarLin_le_adjusted he₀ he₁ hsum hdet Y₀ Y₁
    (popFisherSlope e₀ e₁ x Y₀ Y₁) (popFisherSlope e₀ e₁ x Y₀ Y₁)

end PopulationAdjustment

section ColSpaceAndWitness

/-- Covariate column-space monotonicity of Lin's asymptotic CRE variance: if every column of `a`
lies in the affine column span of `b` and `finPopVecVar b` is invertible, then adjusting by `b`
achieves asymptotic variance no larger than adjusting by `a`. -/
theorem finPopCreVarLin_le_of_colSpace_le {U J₁ J₂ : Type*} [Fintype U]
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁) (hsum : e₀ + e₁ = 1)
    {a : U → (J₁ → ℝ)} {b : U → (J₂ → ℝ)} (hdet_b : IsUnit (finPopVecVar b).det)
    (hcol : ∃ (α : J₁ → ℝ) (C : Matrix J₂ J₁ ℝ), ∀ i j, a i j = α j + ∑ k : J₂, b i k * C k j)
    (Y₀ Y₁ : U → ℝ) :
    finPopCreVarLin e₀ e₁ b Y₀ Y₁ ≤ finPopCreVarLin e₀ e₁ a Y₀ Y₁ := by
  rcases hcol with ⟨α, C, hC⟩
  set γ₀ := popOlsSlope a Y₀
  set γ₁ := popOlsSlope a Y₁
  have hdot : ∀ (i : U) (γ : J₁ → ℝ), a i ⬝ᵥ γ = α ⬝ᵥ γ + b i ⬝ᵥ (C *ᵥ γ) := by
    intro i γ; simp only [dotProduct, Matrix.mulVec]
    calc ∑ j : J₁, a i j * γ j
        = ∑ j : J₁, (α j * γ j + ∑ k : J₂, (b i k * C k j) * γ j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hC i j, add_mul, Finset.sum_mul]
      _ = (∑ j : J₁, α j * γ j) + ∑ j : J₁, ∑ k : J₂, (b i k * C k j) * γ j :=
          Finset.sum_add_distrib
      _ = (∑ j : J₁, α j * γ j) + ∑ k : J₂, b i k * ∑ j : J₁, C k j * γ j := by
          congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hadjVar : ∀ (Y : U → ℝ) (γ : J₁ → ℝ),
      finPopVar (adjustedOutcome a Y γ) = finPopVar (adjustedOutcome b Y (C *ᵥ γ)) := fun Y γ ↦ by
    rw [show adjustedOutcome a Y γ = fun i ↦ adjustedOutcome b Y (C *ᵥ γ) i - (α ⬝ᵥ γ) from
      by ext i; simp only [adjustedOutcome_apply, hdot i γ]; ring, finPopVar_sub_const]
  have hTau : finPopVar (indivTreatmentEffect (adjustedOutcome a Y₀ γ₀)
        (adjustedOutcome a Y₁ γ₁)) =
      finPopVar (indivTreatmentEffect (adjustedOutcome b Y₀ (C *ᵥ γ₀))
        (adjustedOutcome b Y₁ (C *ᵥ γ₁))) := by
    rw [show indivTreatmentEffect (adjustedOutcome a Y₀ γ₀) (adjustedOutcome a Y₁ γ₁) =
        fun i ↦ indivTreatmentEffect (adjustedOutcome b Y₀ (C *ᵥ γ₀))
          (adjustedOutcome b Y₁ (C *ᵥ γ₁)) i - (α ⬝ᵥ γ₁ - α ⬝ᵥ γ₀) from by
      ext i; simp only [indivTreatmentEffect_apply, adjustedOutcome_apply, hdot i γ₀, hdot i γ₁]
      ring, finPopVar_sub_const]
  rw [show finPopCreVarLin e₀ e₁ a Y₀ Y₁ =
      finPopCreVar e₀ e₁ (adjustedOutcome b Y₀ (C *ᵥ γ₀)) (adjustedOutcome b Y₁ (C *ᵥ γ₁)) by
    rw [finPopCreVarLin_apply, finPopCreVar_apply, finPopCreVar_apply, creAsyVar_apply,
      creAsyVar_apply, hadjVar Y₀ γ₀, hadjVar Y₁ γ₁, hTau]]
  exact finPopCreVarLin_le_adjusted he₀ he₁ hsum hdet_b Y₀ Y₁ (C *ᵥ γ₀) (C *ᵥ γ₁)

/-- Concrete non-vacuity witness on `Fin 4` with `J = Fin 1`, `e₀ = 1/5`, `e₁ = 4/5`, showing
invertibility of `finPopVecVar x` and strict variance ordering
`0 < finPopCreVarLin < finPopCreVarFisher < finPopCreVar`. -/
theorem exists_finPopCreVarLin_strict_lt_witness :
    ∃ (e₀ e₁ : ℝ) (x : Fin 4 → (Fin 1 → ℝ)) (Y₀ Y₁ : Fin 4 → ℝ),
      0 < e₀ ∧ 0 < e₁ ∧ e₀ + e₁ = 1 ∧ IsUnit (finPopVecVar x).det ∧
      0 < finPopCreVarLin e₀ e₁ x Y₀ Y₁ ∧
      finPopCreVarLin e₀ e₁ x Y₀ Y₁ < finPopCreVarFisher e₀ e₁ x Y₀ Y₁ ∧
      finPopCreVarFisher e₀ e₁ x Y₀ Y₁ < finPopCreVar e₀ e₁ Y₀ Y₁ := by
  let x : Fin 4 → (Fin 1 → ℝ) := fun i _ ↦ (![-1, -1, 1, 1] : Fin 4 → ℝ) i
  let Y₀ : Fin 4 → ℝ := ![-2, 0, 0, 2]
  let Y₁ : Fin 4 → ℝ := ![-1, 1, -1, 1]
  have hV : finPopVecVar x = Matrix.of ![![4 / 3]] := by
    ext j k; fin_cases j; fin_cases k
    simp [x, finPopVecVar_apply, finPopVecCov_apply, finPopCov_apply, finPopMean_apply,
      Fin.sum_univ_four]; norm_num
  have hdet : IsUnit (finPopVecVar x).det := by
    rw [hV, Matrix.det_fin_one]; simp only [Matrix.of_apply, Matrix.cons_val_zero]; norm_num
  have hVinv : (finPopVecVar x)⁻¹ = Matrix.of ![![3 / 4]] := by
    rw [hV]; apply Matrix.inv_eq_right_inv
    ext j k; fin_cases j; fin_cases k; simp [Matrix.mul_apply]
  have hγ₀ : popOlsSlope x Y₀ = ![1] := by
    ext j; fin_cases j; simp [popOlsSlope_apply, hVinv, Matrix.mulVec, dotProduct, x, Y₀,
      finPopCov_apply, finPopMean_apply, Fin.sum_univ_four]; norm_num
  have hγ₁ : popOlsSlope x Y₁ = ![0] := by
    ext j; fin_cases j; simp [popOlsSlope_apply, hVinv, Matrix.mulVec, dotProduct, x, Y₁,
      finPopCov_apply, finPopMean_apply, Fin.sum_univ_four]
  have hγF : popFisherSlope (1 / 5) (4 / 5) x Y₀ Y₁ = ![1 / 5] := by
    ext j; fin_cases j; rw [popFisherSlope_apply, hγ₀, hγ₁]; norm_num
  have hLin : finPopCreVarLin (1 / 5) (4 / 5) x Y₀ Y₁ = 25 / 3 := by
    rw [finPopCreVarLin_apply, hγ₀, hγ₁]
    simp [finPopCreVar_apply, creAsyVar_apply, finPopVar_apply, finPopCov_apply, finPopMean_apply,
      indivTreatmentEffect_apply, adjustedOutcome_apply, dotProduct, x, Y₀, Y₁,
      Fin.sum_univ_four]; norm_num
  have hFish : finPopCreVarFisher (1 / 5) (4 / 5) x Y₀ Y₁ = 34 / 3 := by
    rw [finPopCreVarFisher_apply, hγF]
    simp [finPopCreVar_apply, creAsyVar_apply, finPopVar_apply, finPopCov_apply, finPopMean_apply,
      indivTreatmentEffect_apply, adjustedOutcome_apply, dotProduct, x, Y₀, Y₁,
      Fin.sum_univ_four]; norm_num
  have hNey : finPopCreVar (1 / 5) (4 / 5) Y₀ Y₁ = 41 / 3 := by
    simp [finPopCreVar_apply, creAsyVar_apply, finPopVar_apply, finPopCov_apply, finPopMean_apply,
      indivTreatmentEffect_apply, Y₀, Y₁, Fin.sum_univ_four]; norm_num
  exact ⟨1 / 5, 4 / 5, x, Y₀, Y₁, by norm_num, by norm_num, by norm_num, hdet,
    by linarith, by linarith, by linarith⟩
end ColSpaceAndWitness
end ProbabilityTheory
