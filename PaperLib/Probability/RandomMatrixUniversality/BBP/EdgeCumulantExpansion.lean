module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeResolventFlow
public import PaperLib.Probability.RandomMatrixUniversality.CumulantExpansion
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Edge Spectral Counting Sandwich, Smooth Cutoff, and Two-Scale Cumulant Expansions

This module builds the spectral counting sandwich, smooth cutoff bump, and two-scale local/global
Taylor and trigonometric cumulant-by-parts bounds used in the Green function comparison proof of
Tracy--Widom edge universality.

## Main declarations

* `Matrix.resolventEdgeIntegral_eq_sum_arctan`, `Matrix.resolventEdgeIntegral_ge_two_thirds`,
  `Matrix.resolventEdgeIntegral_le_of_eigenvalues_le`: exact `arctan` counting sandwich.
* `ProbabilityTheory.bbpECutoff`: `C^∞` cutoff equal to `1` on `(-∞, 1/3]` and `0` on `[2/3, ∞)`.
* `ProbabilityTheory.abs_sub_taylorWithinEval_twoScale_le`,
  `ProbabilityTheory.abs_integral_mul_sub_firstOrder_twoScale_le`,
  `ProbabilityTheory.abs_integral_trig_mul_sub_cumulant_twoScale_le`: two-scale local/global
  Taylor, first-order Stein, and trigonometric bivariate cumulant-by-parts bounds.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal

namespace Matrix

/-! ### Exact `arctan` spectral counting sandwich -/

section ArctanCountingSandwich

variable {p n : ℕ}

/-- Spectral trace identity for `sampleCovResolvent X w`:
`Tr((X Xᴴ - w I)⁻¹) = ∑ k : Fin p, (λ_k - w)⁻¹`. -/
theorem trace_sampleCovResolvent_eq_sum_eigenvalues (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) :
    (sampleCovResolvent X w).trace =
      ∑ k : Fin p, (((Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k : ℂ) - w)⁻¹ := by
  set hH := Matrix.isHermitian_mul_conjTranspose_self X
  set U : Matrix (Fin p) (Fin p) ℂ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ)
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : X * Xᴴ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hdiag_inv : (X * Xᴴ - w • 1) *
      (U * Matrix.diagonal (fun k : Fin p ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ) = 1 := by
    have hsub : X * Xᴴ - w • 1 =
        U * Matrix.diagonal (fun k : Fin p ↦ (hH.eigenvalues k : ℂ) - w) * Uᴴ := by
      conv_lhs => rw [hspec]
      have hw1 : w • (1 : Matrix (Fin p) (Fin p) ℂ) =
          U * Matrix.diagonal (fun _ : Fin p ↦ w) * Uᴴ := by
        rw [show Matrix.diagonal (fun _ : Fin p ↦ w) = w • (1 : Matrix (Fin p) (Fin p) ℂ) by
          ext i j; by_cases h : i = j <;> simp [h]]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
      rw [hw1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rfl
    rw [hsub]
    have hne : ∀ k : Fin p, (hH.eigenvalues k : ℂ) - w ≠ 0 := fun k h0 ↦ by
      have him := congr_arg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
      exact hw him
    calc (U * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) - w) * Uᴴ) *
          (U * Matrix.diagonal (fun k ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) - w) *
            ((Uᴴ * U) * Matrix.diagonal (fun k ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun _ : Fin p ↦ (1 : ℂ)) * Uᴴ := by
            rw [hU_mul', Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            have hdiag : (fun k : Fin p ↦
                ((hH.eigenvalues k : ℂ) - w) * ((hH.eigenvalues k : ℂ) - w)⁻¹) =
                fun _ : Fin p ↦ (1 : ℂ) := funext fun k ↦ mul_inv_cancel₀ (hne k)
            rw [hdiag]
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul]
  have hinv : sampleCovResolvent X w =
      U * Matrix.diagonal (fun k : Fin p ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    rw [sampleCovResolvent_def]
    exact Matrix.inv_eq_right_inv hdiag_inv
  rw [hinv, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]

private lemma im_inv_sub_eq (lam E η : ℝ) :
    (((lam : ℂ) - ((E : ℂ) + (η : ℂ) * I))⁻¹).im = η / ((E - lam) ^ 2 + η ^ 2) := by
  have hrew : (lam : ℂ) - ((E : ℂ) + (η : ℂ) * I) = ((lam - E : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hrew, Complex.inv_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, Complex.normSq_apply,
    Complex.add_re, Complex.mul_re, sub_zero]
  ring

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hprev := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hfi := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hfi.add hprev.1, by rw [intervalIntegral.integral_add hfi hprev.1, hprev.2]⟩

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x :=
  (intervalIntegral_finset_sum_aux s hf).2

/-- **Exact `arctan` identity for `resolventEdgeIntegral`**:
`Y(E₁, E₂, η) = (1 / π) ∑_k (arctan((E₂ - λ_k) / η) - arctan((E₁ - λ_k) / η))`. -/
theorem resolventEdgeIntegral_eq_sum_arctan (X : Matrix (Fin p) (Fin n) ℂ)
    {E₁ E₂ η : ℝ} (hη : 0 < η) :
    resolventEdgeIntegral X E₁ E₂ η =
      (1 / Real.pi) * ∑ k : Fin p,
        (Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η) -
          Real.arctan ((E₁ -
            (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η)) := by
  rw [resolventEdgeIntegral_def]
  congr 1
  have hfun : (fun E : ℝ ↦ ((sampleCovResolvent X ((E : ℂ) + (η : ℂ) * I)).trace).im) =
      fun E : ℝ ↦ ∑ k : Fin p,
        η / ((E - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) ^ 2 + η ^ 2) := by
    funext E
    have hw : ((E : ℂ) + (η : ℂ) * I).im ≠ 0 := by simp [hη.ne']
    rw [trace_sampleCovResolvent_eq_sum_eigenvalues X hw, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ im_inv_sub_eq _ E η
  rw [hfun, intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    set lam := (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k
    have hderiv : ∀ E ∈ Set.uIcc E₁ E₂,
        HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - lam) / η))
          (η / ((E - lam) ^ 2 + η ^ 2)) E := fun E _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x - lam) / η) (1 / η) E := by
        simpa using ((hasDerivAt_id E).sub_const lam).div_const η
      have hcomp := (Real.hasDerivAt_arctan ((E - lam) / η)).comp E hlin
      have heq : 1 / (1 + ((E - lam) / η) ^ 2) * (1 / η) = η / ((E - lam) ^ 2 + η ^ 2) := by
        field_simp [hη.ne']; ring
      simpa only [Function.comp_def, heq] using hcomp
    have hcont : Continuous fun E : ℝ ↦ η / ((E - lam) ^ 2 + η ^ 2) :=
      continuous_const.div (by fun_prop) (fun E ↦ by positivity)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable E₁ E₂)
  · intro k _
    have hcont : Continuous fun E : ℝ ↦
        η / ((E - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) ^ 2 + η ^ 2) :=
      continuous_const.div (by fun_prop) (fun E ↦ by positivity)
    exact hcont.intervalIntegrable E₁ E₂

/-- `resolventEdgeIntegral X E₁ E₂ η` is nonnegative whenever `E₁ ≤ E₂` and `0 < η`. -/
theorem resolventEdgeIntegral_nonneg (X : Matrix (Fin p) (Fin n) ℂ)
    {E₁ E₂ η : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η) :
    0 ≤ resolventEdgeIntegral X E₁ E₂ η := by
  rw [resolventEdgeIntegral_eq_sum_arctan X hη]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))

/-- **Counting sandwich (lower bound)**: if some eigenvalue lies in `[E₁ + ℓ, E₂ - ℓ]` and
`2 * η ≤ ℓ`, then `resolventEdgeIntegral X E₁ E₂ η ≥ 2 / 3`. -/
theorem resolventEdgeIntegral_ge_two_thirds (X : Matrix (Fin p) (Fin n) ℂ)
    {E₁ E₂ η ℓ : ℝ} (hη : 0 < η) (hℓ : 2 * η ≤ ℓ)
    (hk : ∃ k : Fin p,
      E₁ + ℓ ≤ (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k ∧
        (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k ≤ E₂ - ℓ) :
    (2 : ℝ) / 3 ≤ resolventEdgeIntegral X E₁ E₂ η := by
  obtain ⟨k₀, hlo, hhi⟩ := hk
  have hE : E₁ ≤ E₂ := by linarith
  rw [resolventEdgeIntegral_eq_sum_arctan X hη]
  have hsingle :
      Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k₀) / η) -
      Real.arctan ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k₀) / η) ≤
      ∑ k : Fin p,
        (Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η) -
          Real.arctan ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η)) :=
    Finset.single_le_sum
      (f := fun k : Fin p ↦
        Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η) -
        Real.arctan ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η))
      (fun k _ ↦ sub_nonneg.mpr (Real.arctan_mono
        (div_le_div_of_nonneg_right (by linarith) hη.le))) (Finset.mem_univ k₀)
  have hge2 : (2 : ℝ) ≤ (E₂ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k₀) / η :=
    (le_div_iff₀ hη).mpr (by linarith)
  have hle_neg2 : (E₁ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k₀) / η ≤ -2 :=
    (div_le_iff₀ hη).mpr (by linarith)
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have harctan_sqrt3 : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
    rw [← Real.tan_pi_div_three, Real.arctan_tan (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  have h1 : Real.pi / 3 ≤
      Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k₀) / η) := by
    rw [← harctan_sqrt3]; exact Real.arctan_mono (hsqrt3_le.trans hge2)
  have h2 : Real.arctan ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k₀) / η) ≤
      -(Real.pi / 3) := by
    have : -(Real.pi / 3) = Real.arctan (-Real.sqrt 3) := by
      rw [Real.arctan_neg, harctan_sqrt3]
    rw [this]; exact Real.arctan_mono (hle_neg2.trans (by linarith))
  have hdiff : 2 * (Real.pi / 3) ≤
      ∑ k : Fin p,
        (Real.arctan ((E₂ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η) -
          Real.arctan ((E₁ -
            (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) / η)) := by
    linarith
  calc (2 : ℝ) / 3 = (1 / Real.pi) * (2 * (Real.pi / 3)) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ (1 / Real.pi) * ∑ k : Fin p, _ :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)

/-- **Counting sandwich (upper bound)**: if all eigenvalues satisfy `λ_k ≤ E₁ - ℓ` (`0 < ℓ`,
`0 < η`, `E₁ ≤ E₂`), then `Y(E₁, E₂, η) ≤ (2 / π) (η / ℓ) (E₂ - E₁) Im Tr G₁(E₁ + iℓ)`. -/
theorem resolventEdgeIntegral_le_of_eigenvalues_le (X : Matrix (Fin p) (Fin n) ℂ)
    {E₁ E₂ η ℓ : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η) (hℓ : 0 < ℓ)
    (hle : ∀ k : Fin p, (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k ≤ E₁ - ℓ) :
    resolventEdgeIntegral X E₁ E₂ η ≤
      (2 / Real.pi) * (η / ℓ) * (E₂ - E₁) *
        ((sampleCovResolvent X ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im := by
  rw [resolventEdgeIntegral_def]
  have htr : ((sampleCovResolvent X ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im =
      ∑ k : Fin p,
        ℓ / ((E₁ - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) ^ 2 + ℓ ^ 2) := by
    have hw : ((E₁ : ℂ) + (ℓ : ℂ) * I).im ≠ 0 := by simp [hℓ.ne']
    rw [trace_sampleCovResolvent_eq_sum_eigenvalues X hw, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ im_inv_sub_eq _ E₁ ℓ
  have hpt : ∀ E ∈ Set.Icc E₁ E₂,
      ((sampleCovResolvent X ((E : ℂ) + (η : ℂ) * I)).trace).im ≤
        2 * (η / ℓ) * ((sampleCovResolvent X ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im := by
    intro E hEmem
    have hw : ((E : ℂ) + (η : ℂ) * I).im ≠ 0 := by simp [hη.ne']
    rw [trace_sampleCovResolvent_eq_sum_eigenvalues X hw, Complex.im_sum, htr, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [im_inv_sub_eq]
    set lam := (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k
    have hgap : ℓ ≤ E₁ - lam := by linarith [hle k]
    have hgapE : E₁ - lam ≤ E - lam := by linarith [hEmem.1]
    have hsq1 : (E₁ - lam) ^ 2 ≤ (E - lam) ^ 2 + η ^ 2 := by nlinarith
    have hsq2 : (E₁ - lam) ^ 2 + ℓ ^ 2 ≤ 2 * (E₁ - lam) ^ 2 := by nlinarith
    have hpos1 : 0 < (E₁ - lam) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hℓ hgap)
    calc η / ((E - lam) ^ 2 + η ^ 2)
        ≤ η / (E₁ - lam) ^ 2 := div_le_div_of_nonneg_left hη.le hpos1 hsq1
      _ ≤ 2 * η / ((E₁ - lam) ^ 2 + ℓ ^ 2) := by
            rw [div_le_div_iff₀ hpos1 (by positivity)]; nlinarith
      _ = 2 * (η / ℓ) * (ℓ / ((E₁ - lam) ^ 2 + ℓ ^ 2)) := by
            field_simp [hℓ.ne']
  have hcont : IntervalIntegrable (fun E : ℝ ↦
      ((sampleCovResolvent X ((E : ℂ) + (η : ℂ) * I)).trace).im) volume E₁ E₂ := by
    have hfun : (fun E : ℝ ↦ ((sampleCovResolvent X ((E : ℂ) + (η : ℂ) * I)).trace).im) =
        fun E : ℝ ↦ ∑ k : Fin p,
          η / ((E - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) ^ 2 + η ^ 2) := by
      funext E
      have hw : ((E : ℂ) + (η : ℂ) * I).im ≠ 0 := by simp [hη.ne']
      rw [trace_sampleCovResolvent_eq_sum_eigenvalues X hw, Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ ↦ im_inv_sub_eq _ E η
    rw [hfun]
    have hcont_k : ∀ k : Fin p, Continuous fun E : ℝ ↦
        η / ((E - (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k) ^ 2 + η ^ 2) :=
      fun k ↦ continuous_const.div (by fun_prop) (fun E ↦ by positivity)
    exact (intervalIntegral_finset_sum_aux Finset.univ fun k _ ↦
      (hcont_k k).intervalIntegrable E₁ E₂).1
  have hint_le : ∫ E in E₁..E₂, ((sampleCovResolvent X ((E : ℂ) + (η : ℂ) * I)).trace).im ≤
      ∫ _E in E₁..E₂,
        2 * (η / ℓ) * ((sampleCovResolvent X ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im := by
    refine intervalIntegral.integral_mono_on hE hcont intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  calc (1 / Real.pi) * ∫ E in E₁..E₂, _
      ≤ (1 / Real.pi) * ((E₂ - E₁) * (2 * (η / ℓ) *
          ((sampleCovResolvent X ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 / Real.pi) * (η / ℓ) * (E₂ - E₁) *
          ((sampleCovResolvent X ((E₁ : ℂ) + (ℓ : ℂ) * I)).trace).im := by ring

end ArctanCountingSandwich

end Matrix

namespace ProbabilityTheory

/-! ### Smooth edge cutoff function `bbpECutoff` -/

section SmoothCutoff

/-- Smooth `C^∞` antitone cutoff equal to `1` on `(-∞, 1/3]` and `0` on `[2/3, ∞)`. -/
def bbpECutoff (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (3 * x - 1)

/-- Definitional expansion of `ProbabilityTheory.bbpECutoff`. -/
theorem bbp_eCut_def (x : ℝ) : bbpECutoff x = 1 - Real.smoothTransition (3 * x - 1) := (rfl)

theorem bbp_eCut_one_of_le {x : ℝ} (hx : x ≤ 1 / 3) : bbpECutoff x = 1 := by
  rw [bbp_eCut_def, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem bbp_eCut_zero_of_ge {x : ℝ} (hx : 2 / 3 ≤ x) : bbpECutoff x = 0 := by
  rw [bbp_eCut_def, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem bbp_eCut_nonneg (x : ℝ) : 0 ≤ bbpECutoff x := by
  rw [bbp_eCut_def]; linarith [Real.smoothTransition.le_one (3 * x - 1)]

theorem bbp_eCut_le_one (x : ℝ) : bbpECutoff x ≤ 1 := by
  rw [bbp_eCut_def]; linarith [Real.smoothTransition.nonneg (3 * x - 1)]

theorem bbp_anti_eCut : Antitone bbpECutoff := fun x y hxy ↦ by
  rw [bbp_eCut_def, bbp_eCut_def]
  linarith [Real.smoothTransition.monotone (show 3 * x - 1 ≤ 3 * y - 1 by linarith)]

theorem bbp_cd_eCut {k : ℕ∞} : ContDiff ℝ k bbpECutoff := by
  have heq : bbpECutoff = fun x : ℝ ↦ 1 - Real.smoothTransition (3 * x - 1) :=
    funext bbp_eCut_def
  rw [heq]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Every derivative of `bbpECutoff` of order `k ≥ 1` vanishes outside `[1/3, 2/3]` and is hence
uniformly bounded on `ℝ`. -/
theorem bbp_exists_bd_itDeriv_eCut (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ C := by
  have hsingle : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ Ck := by
    intro k
    cases k with
    | zero =>
      refine ⟨1, zero_le_one, fun x ↦ ?_⟩
      rw [iteratedDeriv_zero, abs_of_nonneg (bbp_eCut_nonneg x)]
      exact bbp_eCut_le_one x
    | succ r =>
      have hcont : Continuous (iteratedDeriv (r + 1) bbpECutoff) :=
        (bbp_cd_eCut (k := (⊤ : ℕ∞))).continuous_iteratedDeriv (r + 1) (by simp)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨max 0 C, le_max_left _ _, fun x ↦ ?_⟩
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_right _ _)
      · have hconst0 : ∀ (c : ℝ) (k : ℕ) (y : ℝ),
            iteratedDeriv (k + 1) (fun _ : ℝ ↦ c) y = 0 := fun c k ↦ by
          induction k with
          | zero => intro y; simp [iteratedDeriv_one]
          | succ m ih =>
            intro y; rw [iteratedDeriv_succ, show iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) =
              fun _ ↦ 0 from funext ih]; simp
        have hzero : iteratedDeriv (r + 1) bbpECutoff x = 0 := by
          rcases lt_or_ge x 0 with hlt | hge
          · have hev : bbpECutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
              filter_upwards [Iio_mem_nhds (show x < 1 / 3 by linarith)] with y hy
              exact bbp_eCut_one_of_le hy.le
            rw [Filter.EventuallyEq.iteratedDeriv_eq (r + 1) hev, hconst0]
          · have hgt : 1 < x := by
              by_contra hle; exact hx ⟨hge, not_lt.mp hle⟩
            have hev : bbpECutoff =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
              filter_upwards [Ioi_mem_nhds (show 2 / 3 < x by linarith)] with y hy
              exact bbp_eCut_zero_of_ge hy.le
            rw [Filter.EventuallyEq.iteratedDeriv_eq (r + 1) hev, hconst0]
        rw [hzero, abs_zero]; exact le_max_left _ _
  choose Ck hCk_nn hCk using hsingle
  refine ⟨∑ k ∈ Finset.range (m + 1), Ck k,
    Finset.sum_nonneg fun k _ ↦ hCk_nn k, fun k hk x ↦ ?_⟩
  exact (hCk k x).trans (Finset.single_le_sum (fun j _ ↦ hCk_nn j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

end SmoothCutoff

/-! ### Two-scale Taylor, first-order Stein, and trigonometric cumulant-by-parts bounds -/

section TwoScaleCumulant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Two-scale pointwise Taylor remainder bound**: if `f ∈ C^{k+1}(ℝ)` satisfies a tight local
bound `|f⁽ᵏ⁺¹⁾(t)| ≤ Mloc` on `|t| ≤ τ` and a coarse global bound `|f⁽ᵏ⁺¹⁾(t)| ≤ Mglob` on all
of `ℝ`, then for every `q : ℕ` and `x : ℝ`,
`|f(x) - P_k(x)| ≤ (Mloc / (k+1)!) |x|^{k+1} + (Mglob / ((k+1)! τ^q)) |x|^{k+1+q}`. -/
theorem abs_sub_taylorWithinEval_twoScale_le {f : ℝ → ℝ} {k q : ℕ} {τ Mloc Mglob : ℝ}
    (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hf : ContDiff ℝ (k + 1) f)
    (hloc : ∀ t, |t| ≤ τ → |iteratedDeriv (k + 1) f t| ≤ Mloc)
    (hglob : ∀ t, |iteratedDeriv (k + 1) f t| ≤ Mglob) (x : ℝ) :
    |f x - taylorWithinEval f k Set.univ 0 x| ≤
      Mloc / ((k + 1).factorial : ℝ) * |x| ^ (k + 1) +
        Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * |x| ^ (k + 1 + q) := by
  by_cases hx : |x| ≤ τ
  · have h1 := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := k) (M := Mloc) (x₀ := 0) (x := x)
      (fun t _ ↦ hf.contDiffAt) (fun t ht ↦ hloc t (by
        rw [Set.uIoo] at ht
        rcases le_total 0 x with h0x | hx0
        · rw [min_eq_left h0x, max_eq_right h0x] at ht
          rw [abs_of_pos ht.1]
          exact ht.2.le.trans (by simpa [abs_of_nonneg h0x] using hx)
        · rw [min_eq_right hx0, max_eq_left hx0] at ht
          rw [abs_of_neg ht.2]
          exact (neg_le_neg ht.1.le).trans (by simpa [abs_of_nonpos hx0] using hx)))
    rw [sub_zero, mul_div_right_comm] at h1
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have hxgt : τ < |x| := not_le.mp hx
    have h1 := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := k) (M := Mglob) (x₀ := 0) (x := x)
      (fun t _ ↦ hf.contDiffAt) (fun t _ ↦ hglob t)
    rw [sub_zero, mul_div_right_comm] at h1
    have hratio : 1 ≤ (|x| / τ) ^ q := one_le_pow₀ ((one_le_div hτ).mpr hxgt.le)
    have h2 : Mglob / ((k + 1).factorial : ℝ) * |x| ^ (k + 1) ≤
        Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * |x| ^ (k + 1 + q) := by
      have heq : Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * |x| ^ (k + 1 + q) =
          (Mglob / ((k + 1).factorial : ℝ) * |x| ^ (k + 1)) * (|x| / τ) ^ q := by
        rw [pow_add, div_pow]; field_simp [hτ.ne']
      rw [heq]
      exact le_mul_of_one_le_right (by positivity) hratio
    exact (h1.trans h2).trans (le_add_of_nonneg_left (by positivity))

private lemma integrable_abs_pow_of_le' [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {r s : ℕ} (hrs : r ≤ s)
    (hint : Integrable (fun ω ↦ |X ω| ^ s) μ) :
    Integrable (fun ω ↦ |X ω| ^ r) μ := by
  refine Integrable.mono' (hint.add (integrable_const (1 : ℝ))) (hX.norm.pow r)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  change |X ω| ^ r ≤ |X ω| ^ s + 1
  by_cases h1 : |X ω| ≤ 1
  · have hr1 : |X ω| ^ r ≤ 1 := pow_le_one₀ (abs_nonneg (X ω)) h1
    have hs0 : 0 ≤ |X ω| ^ s := pow_nonneg (abs_nonneg (X ω)) s
    linarith
  · have hge : 1 ≤ |X ω| := le_of_not_ge h1
    have hrs' : |X ω| ^ r ≤ |X ω| ^ s := pow_le_pow_right₀ hge hrs
    linarith

private lemma integrable_pow_of_abs_pow' [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {r s : ℕ} (hrs : r ≤ s)
    (hint : Integrable (fun ω ↦ |X ω| ^ s) μ) :
    Integrable (fun ω ↦ X ω ^ r) μ := by
  have habs := integrable_abs_pow_of_le' hX hrs hint
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω ^ r) μ := hX.pow r
  refine (integrable_norm_iff hmeas).mp ?_
  have heq : (fun ω ↦ ‖X ω ^ r‖) = fun ω ↦ |X ω| ^ r :=
    funext fun ω ↦ by rw [Real.norm_eq_abs, abs_pow]
  rwa [heq]

/-- Two-scale Taylor integration bound for `∫ f(X) dμ` about `0`. -/
theorem abs_integral_comp_sub_taylor_twoScale_le [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {f : ℝ → ℝ} {k q : ℕ} {τ Mloc Mglob : ℝ}
    (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hf : ContDiff ℝ (k + 1) f)
    (hloc : ∀ t, |t| ≤ τ → |iteratedDeriv (k + 1) f t| ≤ Mloc)
    (hglob : ∀ t, |iteratedDeriv (k + 1) f t| ≤ Mglob)
    (hint : Integrable (fun ω ↦ |X ω| ^ (k + 1 + q)) μ) :
    Integrable (fun ω ↦ f (X ω)) μ ∧
      |∫ ω, f (X ω) ∂μ -
          ∑ j ∈ Finset.range (k + 1),
            ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * ∫ ω, X ω ^ j ∂μ| ≤
        Mloc / ((k + 1).factorial : ℝ) * ∫ ω, |X ω| ^ (k + 1) ∂μ +
          Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * ∫ ω, |X ω| ^ (k + 1 + q) ∂μ := by
  let P : ℝ → ℝ := fun x ↦ taylorWithinEval f k Set.univ 0 x
  have hPterm : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun ω ↦ ((j.factorial : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j f 0) μ :=
    fun j hj ↦ by
      have hjle : j ≤ k + 1 + q := by have := Finset.mem_range.mp hj; omega
      have heq : (fun ω ↦ ((j.factorial : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j f 0) =
          fun ω ↦ ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * X ω ^ j :=
        funext fun _ ↦ by simp only [smul_eq_mul, sub_zero]; ring
      rw [heq]; exact (integrable_pow_of_abs_pow' hX hjle hint).const_mul _
  have hPint : Integrable (fun ω ↦ P (X ω)) μ := by
    simp only [P, taylor_within_apply, iteratedDerivWithin_univ]
    exact integrable_finsetSum _ hPterm
  have hPval : (∫ ω, P (X ω) ∂μ) =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * ∫ ω, X ω ^ j ∂μ := by
    simp only [P, taylor_within_apply, iteratedDerivWithin_univ]
    rw [integral_finsetSum _ hPterm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun ω ↦ ((j.factorial : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j f 0) =
        fun ω ↦ ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * X ω ^ j :=
      funext fun _ ↦ by simp only [smul_eq_mul, sub_zero]; ring
    rw [heq, integral_const_mul]
  have hcontP : Continuous P := by
    simp only [P, taylor_within_apply, iteratedDerivWithin_univ]; fun_prop
  have hRmeas : AEStronglyMeasurable (fun ω ↦ f (X ω) - P (X ω)) μ :=
    (hf.continuous.sub hcontP).comp_aestronglyMeasurable hX
  have hint_lo : Integrable (fun ω ↦ |X ω| ^ (k + 1)) μ :=
    integrable_abs_pow_of_le' hX (Nat.le_add_right _ _) hint
  have hdom : Integrable (fun ω ↦
      Mloc / ((k + 1).factorial : ℝ) * |X ω| ^ (k + 1) +
        Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * |X ω| ^ (k + 1 + q)) μ :=
    (hint_lo.const_mul _).add (hint.const_mul _)
  have hRbound : ∀ ω, ‖f (X ω) - P (X ω)‖ ≤
      Mloc / ((k + 1).factorial : ℝ) * |X ω| ^ (k + 1) +
        Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * |X ω| ^ (k + 1 + q) := fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_sub_taylorWithinEval_twoScale_le hτ hMloc hMglob hf hloc hglob (X ω)
  have hfint : Integrable (fun ω ↦ f (X ω)) μ :=
    ((Integrable.mono' hdom hRmeas (Eventually.of_forall hRbound)).add hPint).congr
      (Eventually.of_forall fun _ ↦ by simp)
  refine ⟨hfint, ?_⟩
  rw [← hPval, ← integral_sub hfint hPint]
  have hb := norm_integral_le_of_norm_le hdom (Eventually.of_forall hRbound)
  rw [Real.norm_eq_abs, integral_add (hint_lo.const_mul _) (hint.const_mul _),
    integral_const_mul, integral_const_mul] at hb
  exact hb

/-- Two-scale Taylor integration bound for `∫ W * f(Z) dμ` about `0`. -/
theorem abs_integral_mul_comp_sub_taylor_twoScale_le [IsFiniteMeasure μ] {W Z : Ω → ℝ}
    (hW : AEStronglyMeasurable W μ) (hZ : AEStronglyMeasurable Z μ)
    {f : ℝ → ℝ} {k q : ℕ} {τ Mloc Mglob : ℝ}
    (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hf : ContDiff ℝ (k + 1) f)
    (hloc : ∀ t, |t| ≤ τ → |iteratedDeriv (k + 1) f t| ≤ Mloc)
    (hglob : ∀ t, |iteratedDeriv (k + 1) f t| ≤ Mglob)
    (hintW : Integrable (fun ω ↦ |W ω| ^ (k + 2 + q)) μ)
    (hintZ : Integrable (fun ω ↦ |Z ω| ^ (k + 2 + q)) μ) :
    Integrable (fun ω ↦ W ω * f (Z ω)) μ ∧
      |∫ ω, W ω * f (Z ω) ∂μ -
          ∑ j ∈ Finset.range (k + 1),
            ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * ∫ ω, W ω * Z ω ^ j ∂μ| ≤
        Mloc / ((k + 1).factorial : ℝ) * ∫ ω, |W ω| * |Z ω| ^ (k + 1) ∂μ +
          Mglob / (((k + 1).factorial : ℝ) * τ ^ q) *
            ∫ ω, |W ω| * |Z ω| ^ (k + 1 + q) ∂μ := by
  have hWZ_int : ∀ r : ℕ, r ≤ k + 1 + q → Integrable (fun ω ↦ |W ω| * |Z ω| ^ r) μ := by
    intro r hr
    have hdom : Integrable (fun ω ↦ |W ω| ^ (r + 1) + |Z ω| ^ (r + 1)) μ :=
      (integrable_abs_pow_of_le' hW (by omega) hintW).add
        (integrable_abs_pow_of_le' hZ (by omega) hintZ)
    refine Integrable.mono' hdom (hW.norm.mul (hZ.norm.pow r)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))]
    by_cases hle : |W ω| ≤ |Z ω|
    · calc |W ω| * |Z ω| ^ r ≤ |Z ω| * |Z ω| ^ r :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg _) _)
        _ = |Z ω| ^ (r + 1) := by rw [pow_succ']
        _ ≤ |W ω| ^ (r + 1) + |Z ω| ^ (r + 1) :=
            le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · have hlt : |Z ω| ≤ |W ω| := le_of_not_ge hle
      calc |W ω| * |Z ω| ^ r ≤ |W ω| * |W ω| ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlt r) (abs_nonneg _)
        _ = |W ω| ^ (r + 1) := by rw [pow_succ']
        _ ≤ |W ω| ^ (r + 1) + |Z ω| ^ (r + 1) :=
            le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  let P : ℝ → ℝ := fun x ↦ taylorWithinEval f k Set.univ 0 x
  have hPterm : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun ω ↦ W ω * (((j.factorial : ℝ)⁻¹ * (Z ω - 0) ^ j) •
        iteratedDeriv j f 0)) μ := fun j hj ↦ by
    have hjle : j ≤ k + 1 + q := by have := Finset.mem_range.mp hj; omega
    have hWZ : Integrable (fun ω ↦ W ω * Z ω ^ j) μ := by
      have hmeas : AEStronglyMeasurable (fun ω ↦ W ω * Z ω ^ j) μ := hW.mul (hZ.pow j)
      refine (integrable_norm_iff hmeas).mp ?_
      have heq : (fun ω ↦ ‖W ω * Z ω ^ j‖) = fun ω ↦ |W ω| * |Z ω| ^ j :=
        funext fun ω ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]
      rw [heq]; exact hWZ_int j hjle
    have heq : (fun ω ↦ W ω * (((j.factorial : ℝ)⁻¹ * (Z ω - 0) ^ j) • iteratedDeriv j f 0)) =
        fun ω ↦ ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * (W ω * Z ω ^ j) :=
      funext fun _ ↦ by simp only [smul_eq_mul, sub_zero]; ring
    rw [heq]; exact hWZ.const_mul _
  have hsumP : (fun ω ↦ W ω * P (Z ω)) = fun ω ↦ ∑ j ∈ Finset.range (k + 1),
      W ω * (((j.factorial : ℝ)⁻¹ * (Z ω - 0) ^ j) • iteratedDeriv j f 0) :=
    funext fun _ ↦ by simp only [P, taylor_within_apply, iteratedDerivWithin_univ, Finset.mul_sum]
  have hPint : Integrable (fun ω ↦ W ω * P (Z ω)) μ := by
    rw [hsumP]; exact integrable_finsetSum _ hPterm
  have hPval : (∫ ω, W ω * P (Z ω) ∂μ) =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * ∫ ω, W ω * Z ω ^ j ∂μ := by
    rw [hsumP, integral_finsetSum _ hPterm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun ω ↦ W ω * (((j.factorial : ℝ)⁻¹ * (Z ω - 0) ^ j) • iteratedDeriv j f 0)) =
        fun ω ↦ ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * (W ω * Z ω ^ j) :=
      funext fun _ ↦ by simp only [smul_eq_mul, sub_zero]; ring
    rw [heq, integral_const_mul]
  have hcontP : Continuous P := by
    simp only [P, taylor_within_apply, iteratedDerivWithin_univ]; fun_prop
  have hRmeas : AEStronglyMeasurable (fun ω ↦ W ω * f (Z ω) - W ω * P (Z ω)) μ :=
    (hW.mul (hf.continuous.comp_aestronglyMeasurable hZ)).sub
      (hW.mul (hcontP.comp_aestronglyMeasurable hZ))
  have hint_lo := hWZ_int (k + 1) (Nat.le_add_right _ _)
  have hint_hi := hWZ_int (k + 1 + q) le_rfl
  have hdom : Integrable (fun ω ↦
      Mloc / ((k + 1).factorial : ℝ) * (|W ω| * |Z ω| ^ (k + 1)) +
        Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * (|W ω| * |Z ω| ^ (k + 1 + q))) μ :=
    (hint_lo.const_mul _).add (hint_hi.const_mul _)
  have hRbound : ∀ ω, ‖W ω * f (Z ω) - W ω * P (Z ω)‖ ≤
      Mloc / ((k + 1).factorial : ℝ) * (|W ω| * |Z ω| ^ (k + 1)) +
        Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * (|W ω| * |Z ω| ^ (k + 1 + q)) := fun ω ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have hpt : |f (Z ω) - P (Z ω)| ≤
        Mloc / ((k + 1).factorial : ℝ) * |Z ω| ^ (k + 1) +
          Mglob / (((k + 1).factorial : ℝ) * τ ^ q) * |Z ω| ^ (k + 1 + q) :=
      abs_sub_taylorWithinEval_twoScale_le hτ hMloc hMglob hf hloc hglob (Z ω)
    have hmul := mul_le_mul_of_nonneg_left hpt (abs_nonneg (W ω))
    linarith
  have hfint : Integrable (fun ω ↦ W ω * f (Z ω)) μ :=
    ((Integrable.mono' hdom hRmeas (Eventually.of_forall hRbound)).add hPint).congr
      (Eventually.of_forall fun _ ↦ by simp)
  refine ⟨hfint, ?_⟩
  rw [← hPval, ← integral_sub hfint hPint]
  have hb := norm_integral_le_of_norm_le hdom (Eventually.of_forall hRbound)
  rw [Real.norm_eq_abs, integral_add (hint_lo.const_mul _) (hint_hi.const_mul _),
    integral_const_mul, integral_const_mul] at hb
  exact hb

/-- **Two-scale first-order Stein / cumulant-by-parts expansion**: for centered `X` with
`|X| ^ (3 + q) ∈ L¹(μ)` and `f ∈ C²(ℝ)` satisfying local/global `|f''|` bounds,
`|∫ X f(X) - κ₂ ∫ f'(X)| ≤ (Mloc/2) ∫ |X|³ + (Mglob/(2 τ^q)) ∫ |X|^{3+q} +
κ₂ (Mloc ∫ |X| + (Mglob/τ^q) ∫ |X|^{1+q})`. -/
theorem abs_integral_mul_sub_firstOrder_twoScale_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hX0 : ∫ ω, X ω ∂μ = 0)
    {f : ℝ → ℝ} {q : ℕ} {τ Mloc Mglob : ℝ}
    (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hf : ContDiff ℝ 2 f)
    (hloc : ∀ t, |t| ≤ τ → |iteratedDeriv 2 f t| ≤ Mloc)
    (hglob : ∀ t, |iteratedDeriv 2 f t| ≤ Mglob)
    (hint : Integrable (fun ω ↦ |X ω| ^ (3 + q)) μ) :
    |∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ| ≤
      Mloc / 2 * ∫ ω, |X ω| ^ 3 ∂μ + Mglob / (2 * τ ^ q) * ∫ ω, |X ω| ^ (3 + q) ∂μ +
        secondCumulant X μ *
          (Mloc * ∫ ω, |X ω| ∂μ + Mglob / τ ^ q * ∫ ω, |X ω| ^ (1 + q) ∂μ) := by
  have h1 := (abs_integral_mul_comp_sub_taylor_twoScale_le (k := 1) (q := q)
    hX hX hτ hMloc hMglob hf hloc hglob hint hint).2
  have hsum1 : (∑ j ∈ Finset.range 2,
      ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * ∫ ω, X ω * X ω ^ j ∂μ) =
      secondCumulant X μ * deriv f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      mul_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, hX0, mul_zero, ← sq,
      ← secondCumulant_of_integral_eq_zero hX0]
    ring
  rw [hsum1] at h1
  have hpow3 : (fun ω ↦ |X ω| * |X ω| ^ (1 + 1)) = fun ω ↦ |X ω| ^ 3 :=
    funext fun ω ↦ by ring
  have hpow3q : (fun ω ↦ |X ω| * |X ω| ^ (1 + 1 + q)) = fun ω ↦ |X ω| ^ (3 + q) :=
    funext fun ω ↦ by rw [show 3 + q = (1 + 1 + q) + 1 by omega, pow_succ']
  rw [hpow3, hpow3q] at h1
  have hfd1 : ContDiff ℝ 1 (deriv f) := by
    have h2' : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h2'] at hf; exact (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 := (abs_integral_comp_sub_taylor_twoScale_le (k := 0) (q := q)
    hX hτ hMloc hMglob hfd1
    (fun t ht ↦ by simpa only [← iteratedDeriv_succ'] using hloc t ht)
    (fun t ↦ by simpa only [← iteratedDeriv_succ'] using hglob t)
    (integrable_abs_pow_of_le' hX (by omega) hint)).2
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Nat.zero_add, Nat.factorial_one, div_one, pow_one, one_mul] at h2
  have hκ2 : 0 ≤ secondCumulant X μ := secondCumulant_nonneg_of_integral_eq_zero hX0
  have hdecomp : ∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ =
      (∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0) +
        secondCumulant X μ * (deriv f 0 - ∫ ω, deriv f (X ω) ∂μ) := by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hκ2, abs_sub_comm (deriv f 0)]
  have hfact2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfact2] at h1
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hκ2)

/-- **Two-scale trigonometric bivariate cumulant-by-parts expansion**: for independent centered
`U, V : Ω → ℝ` with matching variance `∫ U² = ∫ V² = σ²` and Gaussian-like third/fourth moments
`∫ V³ = 0`, `∫ V⁴ = 3 σ⁴`, setting `Z = c U + s V` and `W = -s U + c V` cancels BOTH the linear
`f'(0)` term and the Gaussian `3 σ⁴ f'''(0)` pairing identically, leaving only `κ₃(U)` and
`κ₄(U)` evaluated directly at `Z` up to two-scale local/global remainders. -/
theorem abs_integral_trig_mul_sub_cumulant_twoScale_le [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
    (hind : IndepFun U V μ)
    (hU0 : ∫ ω, U ω ∂μ = 0) (hV0 : ∫ ω, V ω ∂μ = 0)
    {σsq : ℝ} (hU2 : ∫ ω, U ω ^ 2 ∂μ = σsq) (hV2 : ∫ ω, V ω ^ 2 ∂μ = σsq)
    (hV3 : ∫ ω, V ω ^ 3 ∂μ = 0) (hV4 : ∫ ω, V ω ^ 4 ∂μ = 3 * σsq ^ 2)
    (c s : ℝ) {f : ℝ → ℝ} {q : ℕ} {τ Mloc Mglob : ℝ}
    (hτ : 0 < τ) (hMloc : 0 ≤ Mloc) (hMglob : 0 ≤ Mglob)
    (hf : ContDiff ℝ 4 f)
    (hloc : ∀ t, |t| ≤ τ → |iteratedDeriv 4 f t| ≤ Mloc)
    (hglob : ∀ t, |iteratedDeriv 4 f t| ≤ Mglob)
    (hintU : Integrable (fun ω ↦ |U ω| ^ (5 + q)) μ)
    (hintV : Integrable (fun ω ↦ |V ω| ^ (5 + q)) μ) :
    let Z : Ω → ℝ := fun ω ↦ c * U ω + s * V ω
    let W : Ω → ℝ := fun ω ↦ -s * U ω + c * V ω
    |∫ ω, W ω * f (Z ω) ∂μ +
        (s * c ^ 2 / 2) * thirdCumulant U μ * ∫ ω, iteratedDeriv 2 f (Z ω) ∂μ +
        (s * c ^ 3 / 6) * fourthCumulant U μ * ∫ ω, iteratedDeriv 3 f (Z ω) ∂μ| ≤
      Mloc / 24 * ∫ ω, |W ω| * |Z ω| ^ 4 ∂μ +
        Mglob / (24 * τ ^ q) * ∫ ω, |W ω| * |Z ω| ^ (4 + q) ∂μ +
      (|s * c ^ 2 / 2 * thirdCumulant U μ|) *
        (Mloc / 2 * ∫ ω, |Z ω| ^ 2 ∂μ + Mglob / (2 * τ ^ q) * ∫ ω, |Z ω| ^ (2 + q) ∂μ) +
      (|s * c ^ 3 / 6 * fourthCumulant U μ|) *
        (Mloc * ∫ ω, |Z ω| ∂μ + Mglob / τ ^ q * ∫ ω, |Z ω| ^ (1 + q) ∂μ) := by
  intro Z W
  have hZ_meas : AEStronglyMeasurable Z μ := (hU.const_mul c).add (hV.const_mul s)
  have hW_meas : AEStronglyMeasurable W μ := (hU.const_mul (-s)).add (hV.const_mul c)
  have hint_lin : ∀ a b : ℝ, Integrable (fun ω ↦ |a * U ω + b * V ω| ^ (5 + q)) μ := fun a b ↦ by
    have hdom : Integrable (fun ω ↦
        (2 * (|a| + |b|)) ^ (5 + q) * (|U ω| ^ (5 + q) + |V ω| ^ (5 + q))) μ :=
      (hintU.add hintV).const_mul _
    refine Integrable.mono' hdom (((hU.const_mul a).add (hV.const_mul b)).norm.pow _)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    have hab : |a * U ω + b * V ω| ≤ (|a| + |b|) * max |U ω| |V ω| := by
      calc |a * U ω + b * V ω| ≤ |a| * |U ω| + |b| * |V ω| := by
            simpa only [abs_mul] using abs_add_le (a * U ω) (b * V ω)
        _ ≤ |a| * max |U ω| |V ω| + |b| * max |U ω| |V ω| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
        _ = (|a| + |b|) * max |U ω| |V ω| := by ring
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hab (5 + q)
    have hmax : (max |U ω| |V ω|) ^ (5 + q) ≤ |U ω| ^ (5 + q) + |V ω| ^ (5 + q) := by
      rcases le_total |U ω| |V ω| with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    have h2 : (|a| + |b|) ^ (5 + q) ≤ (2 * (|a| + |b|)) ^ (5 + q) :=
      pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg a, abs_nonneg b]) _
    calc |a * U ω + b * V ω| ^ (5 + q)
        ≤ (|a| + |b|) ^ (5 + q) * (max |U ω| |V ω|) ^ (5 + q) := by rwa [mul_pow] at hpow
      _ ≤ (2 * (|a| + |b|)) ^ (5 + q) * (|U ω| ^ (5 + q) + |V ω| ^ (5 + q)) :=
          mul_le_mul h2 hmax (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
            (by positivity)
  have hintZ : Integrable (fun ω ↦ |Z ω| ^ (5 + q)) μ := hint_lin c s
  have hintW : Integrable (fun ω ↦ |W ω| ^ (5 + q)) μ := hint_lin (-s) c
  -- Exact cross-moment identities using `IndepFun U V μ`.
  have hUV : ∀ j k : ℕ, j ≤ 4 → k ≤ 4 →
      ∫ ω, U ω ^ j * V ω ^ k ∂μ = (∫ ω, U ω ^ j ∂μ) * (∫ ω, V ω ^ k ∂μ) := fun j k _ _ ↦
    (hind.comp (measurable_id.pow_const j)
      (measurable_id.pow_const k)).integral_fun_mul_eq_mul_integral
      (hU.pow j) (hV.pow k)
  have hUpow : ∀ j ≤ 4, Integrable (fun ω ↦ U ω ^ j) μ := fun j hj ↦
    integrable_pow_of_abs_pow' hU (by omega) hintU
  have hVpow : ∀ k ≤ 4, Integrable (fun ω ↦ V ω ^ k) μ := fun k hk ↦
    integrable_pow_of_abs_pow' hV (by omega) hintV
  have hUVint : ∀ j k : ℕ, j ≤ 4 → k ≤ 4 → Integrable (fun ω ↦ U ω ^ j * V ω ^ k) μ :=
    fun j k hj hk ↦
      (hind.comp (measurable_id.pow_const j) (measurable_id.pow_const k)).integrable_mul
      (hUpow j hj) (hVpow k hk)
  have hU1 : Integrable U μ := by simpa only [pow_one] using hUpow 1 (by omega)
  have hV1 : Integrable V μ := by simpa only [pow_one] using hVpow 1 (by omega)
  have hZ0 : ∫ ω, Z ω ∂μ = 0 := by
    change ∫ ω, (c * U ω + s * V ω) ∂μ = 0
    rw [integral_add (hU1.const_mul c) (hV1.const_mul s),
      integral_const_mul, integral_const_mul]
    simp [hU0, hV0]
  have hEW0 : ∫ ω, W ω * Z ω ^ 0 ∂μ = 0 := by
    simp only [pow_zero, mul_one]
    change ∫ ω, (-s * U ω + c * V ω) ∂μ = 0
    rw [integral_add (hU1.const_mul (-s)) (hV1.const_mul c),
      integral_const_mul, integral_const_mul]
    simp [hU0, hV0]
  have hEW1 : ∫ ω, W ω * Z ω ^ 1 ∂μ = 0 := by
    have heq : (fun ω ↦ W ω * Z ω ^ 1) = fun ω ↦
        ((-s * c) * U ω ^ 2 + (c ^ 2 - s ^ 2) * (U ω ^ 1 * V ω ^ 1)) + (c * s) * V ω ^ 2 :=
      funext fun ω ↦ by dsimp [W, Z]; ring
    have hi1 : Integrable (fun ω ↦ (-s * c) * U ω ^ 2) μ := (hUpow 2 (by omega)).const_mul _
    have hi2 : Integrable (fun ω ↦ (c ^ 2 - s ^ 2) * (U ω ^ 1 * V ω ^ 1)) μ :=
      (hUVint 1 1 (by omega) (by omega)).const_mul _
    have hi12 : Integrable (fun ω ↦ (-s * c) * U ω ^ 2 +
        (c ^ 2 - s ^ 2) * (U ω ^ 1 * V ω ^ 1)) μ := hi1.add hi2
    have hi3 : Integrable (fun ω ↦ (c * s) * V ω ^ 2) μ := (hVpow 2 (by omega)).const_mul _
    rw [heq, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hUV 1 1 (by omega) (by omega), hU2, hV2]
    simp [hU0, hV0]; ring
  have hEW2 : ∫ ω, W ω * Z ω ^ 2 ∂μ = -(s * c ^ 2) * thirdCumulant U μ := by
    have heq : (fun ω ↦ W ω * Z ω ^ 2) = fun ω ↦
        ((-s * c ^ 2) * U ω ^ 3 + (c ^ 3 - 2 * s ^ 2 * c) * (U ω ^ 2 * V ω ^ 1)) +
        ((2 * c ^ 2 * s - s ^ 3) * (U ω ^ 1 * V ω ^ 2) + (c * s ^ 2) * V ω ^ 3) :=
      funext fun ω ↦ by dsimp [W, Z]; ring
    have hi1 : Integrable (fun ω ↦ (-s * c ^ 2) * U ω ^ 3) μ := (hUpow 3 (by omega)).const_mul _
    have hi2 : Integrable (fun ω ↦ (c ^ 3 - 2 * s ^ 2 * c) * (U ω ^ 2 * V ω ^ 1)) μ :=
      (hUVint 2 1 (by omega) (by omega)).const_mul _
    have hi3 : Integrable (fun ω ↦ (2 * c ^ 2 * s - s ^ 3) * (U ω ^ 1 * V ω ^ 2)) μ :=
      (hUVint 1 2 (by omega) (by omega)).const_mul _
    have hi4 : Integrable (fun ω ↦ (c * s ^ 2) * V ω ^ 3) μ := (hVpow 3 (by omega)).const_mul _
    have hi12 : Integrable (fun ω ↦ (-s * c ^ 2) * U ω ^ 3 +
        (c ^ 3 - 2 * s ^ 2 * c) * (U ω ^ 2 * V ω ^ 1)) μ := hi1.add hi2
    have hi34 : Integrable (fun ω ↦ (2 * c ^ 2 * s - s ^ 3) * (U ω ^ 1 * V ω ^ 2) +
        (c * s ^ 2) * V ω ^ 3) μ := hi3.add hi4
    rw [heq, integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hUV 2 1 (by omega) (by omega), hUV 1 2 (by omega) (by omega), hV3,
      ← thirdCumulant_of_integral_eq_zero hU0]
    simp [hU0, hV0]
  have hEW3 : ∫ ω, W ω * Z ω ^ 3 ∂μ = -(s * c ^ 3) * fourthCumulant U μ := by
    have heq : (fun ω ↦ W ω * Z ω ^ 3) = fun ω ↦
        (((-s * c ^ 3) * U ω ^ 4 + (c ^ 4 - 3 * s ^ 2 * c ^ 2) * (U ω ^ 3 * V ω ^ 1)) +
          ((3 * c ^ 3 * s - 3 * s ^ 3 * c) * (U ω ^ 2 * V ω ^ 2) +
            (3 * c ^ 2 * s ^ 2 - s ^ 4) * (U ω ^ 1 * V ω ^ 3))) +
        (c * s ^ 3) * V ω ^ 4 :=
      funext fun ω ↦ by dsimp [W, Z]; ring
    have hU4 : ∫ ω, U ω ^ 4 ∂μ = fourthCumulant U μ + 3 * σsq ^ 2 := by
      rw [fourthCumulant_of_integral_eq_zero hU0, hU2]; ring
    have hi1 : Integrable (fun ω ↦ (-s * c ^ 3) * U ω ^ 4) μ := (hUpow 4 (by omega)).const_mul _
    have hi2 : Integrable (fun ω ↦ (c ^ 4 - 3 * s ^ 2 * c ^ 2) * (U ω ^ 3 * V ω ^ 1)) μ :=
      (hUVint 3 1 (by omega) (by omega)).const_mul _
    have hi3 : Integrable (fun ω ↦ (3 * c ^ 3 * s - 3 * s ^ 3 * c) * (U ω ^ 2 * V ω ^ 2)) μ :=
      (hUVint 2 2 (by omega) (by omega)).const_mul _
    have hi4 : Integrable (fun ω ↦ (3 * c ^ 2 * s ^ 2 - s ^ 4) * (U ω ^ 1 * V ω ^ 3)) μ :=
      (hUVint 1 3 (by omega) (by omega)).const_mul _
    have hi5 : Integrable (fun ω ↦ (c * s ^ 3) * V ω ^ 4) μ := (hVpow 4 (by omega)).const_mul _
    have hi12 : Integrable (fun ω ↦ (-s * c ^ 3) * U ω ^ 4 +
        (c ^ 4 - 3 * s ^ 2 * c ^ 2) * (U ω ^ 3 * V ω ^ 1)) μ := hi1.add hi2
    have hi34 : Integrable (fun ω ↦ (3 * c ^ 3 * s - 3 * s ^ 3 * c) * (U ω ^ 2 * V ω ^ 2) +
        (3 * c ^ 2 * s ^ 2 - s ^ 4) * (U ω ^ 1 * V ω ^ 3)) μ := hi3.add hi4
    have hi1234 : Integrable (fun ω ↦
        ((-s * c ^ 3) * U ω ^ 4 + (c ^ 4 - 3 * s ^ 2 * c ^ 2) * (U ω ^ 3 * V ω ^ 1)) +
        ((3 * c ^ 3 * s - 3 * s ^ 3 * c) * (U ω ^ 2 * V ω ^ 2) +
          (3 * c ^ 2 * s ^ 2 - s ^ 4) * (U ω ^ 1 * V ω ^ 3))) μ := hi12.add hi34
    rw [heq, integral_add hi1234 hi5,
      integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hUV 3 1 (by omega) (by omega), hUV 2 2 (by omega) (by omega),
      hUV 1 3 (by omega) (by omega), hU4, hU2, hV2, hV4]
    simp only [pow_one, hU0, hV0, hV3, mul_zero, add_zero]
    ring
  -- Main 3rd-order Taylor bound on `∫ W * f(Z)` about `0`:
  have hmain := (abs_integral_mul_comp_sub_taylor_twoScale_le (k := 3) (q := q)
    hW_meas hZ_meas hτ hMloc hMglob hf hloc hglob hintW hintZ).2
  have hsum_main : (∑ j ∈ Finset.range 4,
      ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * ∫ ω, W ω * Z ω ^ j ∂μ) =
      -((s * c ^ 2 / 2) * thirdCumulant U μ * iteratedDeriv 2 f 0 +
        (s * c ^ 3 / 6) * fourthCumulant U μ * iteratedDeriv 3 f 0) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hEW0, hEW1, hEW2, hEW3, mul_zero, add_zero]
    norm_num [Nat.factorial]; ring
  rw [hsum_main, sub_neg_eq_add] at hmain
  have hfact4 : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact4] at hmain
  -- Shift `iteratedDeriv 2 f 0` to `∫ iteratedDeriv 2 f (Z)` (linear term vanishes):
  have hfd1 : ContDiff ℝ 3 (deriv f) := by
    have h4 : (4 : WithTop ℕ∞) = 3 + 1 := by norm_num
    rw [h4] at hf; exact (contDiff_succ_iff_deriv.mp hf).2.2
  have hfd2 : ContDiff ℝ 2 (deriv (deriv f)) := by
    have h3 : (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
    rw [h3] at hfd1; exact (contDiff_succ_iff_deriv.mp hfd1).2.2
  have hf2 : ContDiff ℝ 2 (iteratedDeriv 2 f) := by
    have heq : iteratedDeriv 2 f = deriv (deriv f) :=
      funext fun t ↦ by simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rwa [heq]
  have hit22 : ∀ t, iteratedDeriv (1 + 1) (iteratedDeriv 2 f) t = iteratedDeriv 4 f t := fun t ↦ by
    simp only [show (1 + 1 : ℕ) = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
  have hsh2 := (abs_integral_comp_sub_taylor_twoScale_le (k := 1) (q := q)
    hZ_meas hτ hMloc hMglob hf2
    (fun t ht ↦ by rw [hit22]; exact hloc t ht)
    (fun t ↦ by rw [hit22]; exact hglob t)
    (integrable_abs_pow_of_le' hZ_meas (by omega) hintZ)).2
  have hsum2 : (∑ j ∈ Finset.range 2,
      ((j.factorial : ℝ)⁻¹ * iteratedDeriv j (iteratedDeriv 2 f) 0) * ∫ ω, Z ω ^ j ∂μ) =
      iteratedDeriv 2 f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero,
      integral_const, probReal_univ, smul_eq_mul, mul_one, hZ0, mul_zero, add_zero]
  rw [hsum2] at hsh2
  have hfact2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfact2] at hsh2
  -- Shift `iteratedDeriv 3 f 0` to `∫ iteratedDeriv 3 f (Z)`:
  have hf3 : ContDiff ℝ 1 (iteratedDeriv 3 f) := by
    have h2' : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h2'] at hfd2
    have hfd3 : ContDiff ℝ 1 (deriv (deriv (deriv f))) := (contDiff_succ_iff_deriv.mp hfd2).2.2
    have heq : iteratedDeriv 3 f = deriv (deriv (deriv f)) :=
      funext fun t ↦ by simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rwa [heq]
  have hit13 : ∀ t, iteratedDeriv (0 + 1) (iteratedDeriv 3 f) t = iteratedDeriv 4 f t := fun t ↦ by
    simp only [Nat.zero_add, iteratedDeriv_succ, iteratedDeriv_zero]
  have hsh3 := (abs_integral_comp_sub_taylor_twoScale_le (k := 0) (q := q)
    hZ_meas hτ hMloc hMglob hf3
    (fun t ht ↦ by rw [hit13]; exact hloc t ht)
    (fun t ↦ by rw [hit13]; exact hglob t)
    (integrable_abs_pow_of_le' hZ_meas (by omega) hintZ)).2
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Nat.zero_add, Nat.factorial_one, div_one, pow_one, one_mul] at hsh3
  -- Combine via triangle inequality:
  have hdecomp :
      ∫ ω, W ω * f (Z ω) ∂μ +
        (s * c ^ 2 / 2) * thirdCumulant U μ * ∫ ω, iteratedDeriv 2 f (Z ω) ∂μ +
        (s * c ^ 3 / 6) * fourthCumulant U μ * ∫ ω, iteratedDeriv 3 f (Z ω) ∂μ =
      (∫ ω, W ω * f (Z ω) ∂μ +
        ((s * c ^ 2 / 2) * thirdCumulant U μ * iteratedDeriv 2 f 0 +
          (s * c ^ 3 / 6) * fourthCumulant U μ * iteratedDeriv 3 f 0)) +
      ((s * c ^ 2 / 2 * thirdCumulant U μ) *
          (∫ ω, iteratedDeriv 2 f (Z ω) ∂μ - iteratedDeriv 2 f 0) +
        (s * c ^ 3 / 6 * fourthCumulant U μ) *
          (∫ ω, iteratedDeriv 3 f (Z ω) ∂μ - iteratedDeriv 3 f 0)) := by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  have h23 : |((s * c ^ 2 / 2 * thirdCumulant U μ) *
        (∫ ω, iteratedDeriv 2 f (Z ω) ∂μ - iteratedDeriv 2 f 0) +
      (s * c ^ 3 / 6 * fourthCumulant U μ) *
        (∫ ω, iteratedDeriv 3 f (Z ω) ∂μ - iteratedDeriv 3 f 0))| ≤
      |s * c ^ 2 / 2 * thirdCumulant U μ| *
        (Mloc / 2 * ∫ ω, |Z ω| ^ 2 ∂μ + Mglob / (2 * τ ^ q) * ∫ ω, |Z ω| ^ (2 + q) ∂μ) +
      |s * c ^ 3 / 6 * fourthCumulant U μ| *
        (Mloc * ∫ ω, |Z ω| ∂μ + Mglob / τ ^ q * ∫ ω, |Z ω| ^ (1 + q) ∂μ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (s * c ^ 2 / 2 * thirdCumulant U μ), abs_mul (s * c ^ 3 / 6 * fourthCumulant U μ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hsh2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hsh3 (abs_nonneg _))
  linarith

end TwoScaleCumulant

end ProbabilityTheory
