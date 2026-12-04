module

public import PaperLib.Probability.RandomMatrixUniversality.BulkLocalLaw
public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Deterministic Resolvent Perturbation, Local Stein Bounds, and Tail Closure

Provides the deterministic and probabilistic perturbation tools needed for short-time Green
function comparison in the bulk:

* **Deterministic resolvent monotonicity**: exact constant-`1` propagation of entrywise resolvent
  bounds downward in imaginary part (`0 < η ≤ η₀`) via the Ward identity and monotone ODE
  `d/ds (s * Im G(x + i s)_{ii}) ≥ 0`.
* **Rank-2 perturbation stability and local product-derivative bounds**: if `∑ a, ∑ b, ‖B a b‖ ≤ 2`
  (satisfied by `symmElementary` and `skewHermitianElementary`) and `|x| * Λ ≤ 1 / 4`, then
  `‖(A + x • B - z • 1)⁻¹ i j‖ ≤ 2 * Λ`, yielding local `O(Λ^m / (N * Im z))` bounds on all
  `m`-th derivatives of `Im m_{A + x • B}(z)` and their `k`-fold products.
* **Local-bound first-order Stein lemma**: Taylor/MVT Stein remainder splitting inside and outside
  `|α * X| ≤ R` with Cauchy–Schwarz indicator tail bounds.
* **Independence and subexponential tail closure**: product-space `iIndepFun` pairing,
  three-variable `IndepFun` reassociation, and `HasSubexpTail` closure under bounded linear
  combinations and product projections.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

/-! ### Section 1: Deterministic resolvent monotonicity via Ward identity -/

namespace Matrix.IsHermitian

section ResolventMonotonicity

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Local real normed algebra instance on complex matrices via Euclidean operator norm. -/
local instance instL2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- **Entrywise Ward bound for `G(z)^2`:**
`‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) i j‖ ≤ √(Im G(z)_{ii} * Im G(z)_{jj}) / Im z`. -/
theorem norm_sq_inv_sub_smul_one_apply_le (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i j : n) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) i j‖ ≤
      Real.sqrt (((A - z • 1)⁻¹ i i).im * ((A - z • 1)⁻¹ j j).im) / z.im := by
  set G := (A - z • 1)⁻¹
  have hrow : ∑ k : n, ‖G i k‖ ^ 2 = (G i i).im / z.im := by
    simpa [G] using hA.sum_norm_inv_sub_smul_one_apply_sq (by simpa using hz.ne') i
  have hcol : ∑ k : n, ‖G k j‖ ^ 2 = (G j j).im / z.im := by
    have hsym := hA.sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq hz.ne' (Pi.single j 1)
    have h1 : ∀ k : n, (G *ᵥ Pi.single j 1) k = G k j := fun k ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : ∀ k : n, (Gᴴ *ᵥ Pi.single j 1) k = star (G j k) := fun k ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]
    simp_rw [show (A - z • 1)⁻¹ = G from rfl, h1, h2, norm_star] at hsym
    rw [← hsym]
    simpa [G] using hA.sum_norm_inv_sub_smul_one_apply_sq (by simpa using hz.ne') j
  have him_i : 0 ≤ (G i i).im := (hA.im_inv_sub_smul_one_apply_self_pos hz i).le
  have him_j : 0 ≤ (G j j).im := (hA.im_inv_sub_smul_one_apply_self_pos hz j).le
  have htri : ‖(G * G) i j‖ ≤ ∑ k : n, ‖G i k‖ * ‖G k j‖ := by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : n ↦ ‖G i k‖) (fun k : n ↦ ‖G k j‖)
  rw [hrow, hcol] at hcs
  have hsq_le : ‖(G * G) i j‖ ^ 2 ≤ (Real.sqrt ((G i i).im * (G j j).im) / z.im) ^ 2 := by
    calc ‖(G * G) i j‖ ^ 2
        ≤ (∑ k : n, ‖G i k‖ * ‖G k j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ ((G i i).im / z.im) * ((G j j).im / z.im) := hcs
      _ = ((G i i).im * (G j j).im) / z.im ^ 2 := by ring
      _ = (Real.sqrt ((G i i).im * (G j j).im) / z.im) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (mul_nonneg him_i him_j)]
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- **Uniform entrywise Ward bound for `G(z)^2`:** if `∀ a b, ‖G(z) a b‖ ≤ M`, then
`‖(G(z)^2) i j‖ ≤ M / Im z`. -/
theorem norm_sq_inv_sub_smul_one_apply_le_of_entry_bound (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a b : n, ‖(A - z • 1)⁻¹ a b‖ ≤ M)
    (i j : n) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) i j‖ ≤ M / z.im := by
  have hi : ((A - z • 1)⁻¹ i i).im ≤ M :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hbound i i))
  have hj : ((A - z • 1)⁻¹ j j).im ≤ M :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hbound j j))
  have him_i : 0 ≤ ((A - z • 1)⁻¹ i i).im := (hA.im_inv_sub_smul_one_apply_self_pos hz i).le
  have him_j : 0 ≤ ((A - z • 1)⁻¹ j j).im := (hA.im_inv_sub_smul_one_apply_self_pos hz j).le
  refine (hA.norm_sq_inv_sub_smul_one_apply_le hz i j).trans ?_
  gcongr
  calc Real.sqrt (((A - z • 1)⁻¹ i i).im * ((A - z • 1)⁻¹ j j).im)
      ≤ Real.sqrt (M * M) := Real.sqrt_le_sqrt (mul_le_mul hi hj him_j hM)
    _ = M := Real.sqrt_mul_self hM

/-- Vertical derivative of the resolvent along `s ↦ x + i * s` for `s > 0`:
`d/ds (A - (x + i s) • 1)⁻¹ = i • (R(s) * R(s))`. -/
theorem hasDerivAt_inv_sub_smul_one_vert (hA : A.IsHermitian) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹)
      (Complex.I • ((A - ((x : ℂ) + (t : ℂ) * Complex.I) • 1)⁻¹ *
        (A - ((x : ℂ) + (t : ℂ) * Complex.I) • 1)⁻¹)) t := by
  have him : ((x : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by
    simp [ht.ne']
  obtain ⟨u, hu⟩ :=
    hA.isUnit_sub_smul_one_of_im_ne_zero (z := (x : ℂ) + (t : ℂ) * Complex.I) him
  have hd : HasDerivAt (fun s : ℝ ↦ A - ((x : ℂ) + (s : ℂ) * Complex.I) • (1 : Matrix n n ℂ))
      (-(Complex.I • (1 : Matrix n n ℂ))) t := by
    have hsm : HasDerivAt (fun s : ℝ ↦ s • (Complex.I • (1 : Matrix n n ℂ)))
        (Complex.I • (1 : Matrix n n ℂ)) t := by
      simpa only [one_smul] using! (hasDerivAt_id t).smul_const (Complex.I • (1 : Matrix n n ℂ))
    have hsub : HasDerivAt
        (fun s : ℝ ↦ (A - (x : ℂ) • (1 : Matrix n n ℂ)) - s • (Complex.I • (1 : Matrix n n ℂ)))
        (-(Complex.I • (1 : Matrix n n ℂ))) t :=
      hsm.const_sub (A - (x : ℂ) • (1 : Matrix n n ℂ))
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    ext a b
    simp [Matrix.one_apply, Complex.real_smul]
    split_ifs <;> ring
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hd hu
  simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply] using! hi

/-- Entrywise vertical derivative of the resolvent along `s ↦ x + i * s` for `s > 0`. -/
theorem hasDerivAt_inv_sub_smul_one_vert_apply (hA : A.IsHermitian) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (i j : n) :
    HasDerivAt (fun s : ℝ ↦ (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i j)
      (Complex.I * ((A - ((x : ℂ) + (t : ℂ) * Complex.I) • 1)⁻¹ *
        (A - ((x : ℂ) + (t : ℂ) * Complex.I) • 1)⁻¹) i j) t := by
  have h := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hA.hasDerivAt_inv_sub_smul_one_vert x ht)
  simpa [Function.comp_def] using h

/-- **Monotonicity of `s ↦ s * Im G(x + i s)_{ii}`:**
for `0 < η ≤ η₀`, `Im G(x + i η)_{ii} ≤ (η₀ / η) * Im G(x + i η₀)_{ii}`. -/
theorem im_inv_sub_smul_one_diag_mono (hA : A.IsHermitian) (x : ℝ) {η η₀ : ℝ}
    (hη : 0 < η) (hηle : η ≤ η₀) (i : n) :
    ((A - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ i i).im ≤
      (η₀ / η) * ((A - ((x : ℂ) + (η₀ : ℂ) * Complex.I) • 1)⁻¹ i i).im := by
  let f : ℝ → ℝ := fun s ↦ s * ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i i).im
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt f (((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i i).im +
        s * (((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ *
          (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹) i i).re) s := by
    intro s hs
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      (hA.hasDerivAt_inv_sub_smul_one_vert_apply x hs i i)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((A - ((x : ℂ) + (t : ℂ) * Complex.I) • 1)⁻¹ i i).im)
        (((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ *
          (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹) i i).re s := by
      simpa [Function.comp_def, Complex.mul_im] using h1
    simpa [f, one_mul] using (hasDerivAt_id s).fun_mul h2
  have hmono : MonotoneOn f (Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · exact fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_pos : 0 < s := interior_subset hs
      rw [(hderiv s hs_pos).deriv]
      have hz : 0 < ((x : ℂ) + (s : ℂ) * Complex.I).im := by simp [hs_pos]
      have hward := hA.norm_sq_inv_sub_smul_one_apply_le hz i i
      have him_pos : 0 < ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i i).im :=
        hA.im_inv_sub_smul_one_apply_self_pos hz i
      rw [Real.sqrt_mul_self him_pos.le] at hward
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero] at hward
      have hre : -(((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ *
          (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹) i i).re ≤
          ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i i).im / s := by
        exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hward)
      have hmul := mul_le_mul_of_nonneg_left hre hs_pos.le
      rw [mul_div_cancel₀ _ hs_pos.ne'] at hmul
      linarith
  have hle := hmono hη (lt_of_lt_of_le hη hηle) hηle
  dsimp only [f] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith

/-- **Exact constant-`1` downward resolvent propagation:**
if `∀ a b, ‖G(x + i η₀) a b‖ ≤ M` (`0 ≤ M`) and `0 < η ≤ η₀`, then
`‖G(x + i η) i j‖ ≤ (η₀ / η) * M`. -/
theorem norm_inv_sub_smul_one_le_of_upper (hA : A.IsHermitian) (x : ℝ) {η η₀ M : ℝ}
    (hη : 0 < η) (hηle : η ≤ η₀) (hM : 0 ≤ M)
    (hbound : ∀ a b : n, ‖(A - ((x : ℂ) + (η₀ : ℂ) * Complex.I) • 1)⁻¹ a b‖ ≤ M)
    (i j : n) :
    ‖(A - ((x : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ i j‖ ≤ (η₀ / η) * M := by
  let g : ℝ → ℂ := fun s ↦ (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i j
  let g' : ℝ → ℂ := fun s ↦ Complex.I * ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ *
    (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹) i j
  have hη₀ : 0 < η₀ := lt_of_lt_of_le hη hηle
  have hderiv : ∀ s ∈ uIcc η η₀, HasDerivAt g (g' s) s := by
    intro s hs
    rw [uIcc_of_le hηle] at hs
    exact hA.hasDerivAt_inv_sub_smul_one_vert_apply x (lt_of_lt_of_le hη hs.1) i j
  have hg'_cont : ContinuousOn g' (Icc η η₀) := by
    have hcontR : ContinuousOn
        (fun s : ℝ ↦ (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹) (Icc η η₀) := by
      intro s hs
      exact (hA.hasDerivAt_inv_sub_smul_one_vert x (lt_of_lt_of_le hη hs.1)).continuousAt
        |>.continuousWithinAt
    have hcontSq : ContinuousOn
        (fun s : ℝ ↦ ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ *
          (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹) i j) (Icc η η₀) :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous.comp_continuousOn
        (hcontR.mul hcontR)
    exact continuousOn_const.mul hcontSq
  have hg'_int : IntervalIntegrable g' volume η η₀ :=
    hg'_cont.intervalIntegrable_of_Icc hηle
  have hftc : ∫ s in η..η₀, g' s = g η₀ - g η :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg'_int
  have hnorm_g' : ∀ s ∈ Icc η η₀, ‖g' s‖ ≤ (η₀ * M) / s ^ 2 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hη hs.1
    have hz : 0 < ((x : ℂ) + (s : ℂ) * Complex.I).im := by simp [hs_pos]
    dsimp only [g']
    rw [norm_mul, Complex.norm_I, one_mul]
    have hward := hA.norm_sq_inv_sub_smul_one_apply_le hz i j
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero] at hward
    have him_bound (a : n) :
        ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ a a).im ≤ (η₀ / s) * M := by
      refine (hA.im_inv_sub_smul_one_diag_mono x hs_pos hs.2 a).trans ?_
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hbound a a))) (by positivity)
    have hsq_le : Real.sqrt (((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i i).im *
        ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ j j).im) ≤ (η₀ / s) * M := by
      have him_j : 0 ≤ ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ j j).im :=
        (hA.im_inv_sub_smul_one_apply_self_pos hz j).le
      calc Real.sqrt (((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i i).im *
              ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ j j).im)
          ≤ Real.sqrt (((η₀ / s) * M) * ((η₀ / s) * M)) :=
            Real.sqrt_le_sqrt (mul_le_mul (him_bound i) (him_bound j) him_j (by positivity))
        _ = (η₀ / s) * M := Real.sqrt_mul_self (by positivity)
    calc ‖((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ *
            (A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹) i j‖
        ≤ Real.sqrt (((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ i i).im *
            ((A - ((x : ℂ) + (s : ℂ) * Complex.I) • 1)⁻¹ j j).im) / s := hward
      _ ≤ ((η₀ / s) * M) / s := div_le_div_of_nonneg_right hsq_le hs_pos.le
      _ = (η₀ * M) / s ^ 2 := by ring
  have hanti : ∀ s ∈ uIcc η η₀, HasDerivAt (fun t : ℝ ↦ -(η₀ * M) / t) ((η₀ * M) / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hηle] at hs
    have hs_ne : s ≠ 0 := (lt_of_lt_of_le hη hs.1).ne'
    have h1 := (hasDerivAt_inv hs_ne).const_mul (-(η₀ * M))
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
    ring
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (η₀ * M) / s ^ 2) volume η η₀ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hηle ?_
    exact continuousOn_const.div (continuousOn_id.pow 2) fun s hs ↦
      pow_ne_zero 2 (lt_of_lt_of_le hη hs.1).ne'
  have hftc_rhs : ∫ s in η..η₀, (η₀ * M) / s ^ 2 = -(η₀ * M) / η₀ - -(η₀ * M) / η :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint_rhs
  have hdiff : ‖g η₀ - g η‖ ≤ (η₀ / η) * M - M := by
    calc ‖g η₀ - g η‖ = ‖∫ s in η..η₀, g' s‖ := by rw [hftc]
      _ ≤ ∫ s in η..η₀, ‖g' s‖ := intervalIntegral.norm_integral_le_integral_norm hηle
      _ ≤ ∫ s in η..η₀, (η₀ * M) / s ^ 2 :=
          intervalIntegral.integral_mono_on hηle hg'_int.norm hint_rhs hnorm_g'
      _ = -(η₀ * M) / η₀ - -(η₀ * M) / η := hftc_rhs
      _ = (η₀ / η) * M - M := by field_simp [hη.ne', hη₀.ne']; ring
  have htri : ‖g η‖ ≤ ‖g η₀‖ + ‖g η₀ - g η‖ := by
    have heq : g η = g η₀ - (g η₀ - g η) := by ring
    calc ‖g η‖ = ‖g η₀ - (g η₀ - g η)‖ := congrArg norm heq
      _ ≤ ‖g η₀‖ + ‖g η₀ - g η‖ := norm_sub_le _ _
  have h0 : ‖g η₀‖ ≤ M := hbound i j
  linarith

/-- Complex-parameter wrapper for `norm_inv_sub_smul_one_le_of_upper`. -/
theorem norm_inv_sub_smul_one_le_of_upper_complex (hA : A.IsHermitian) {z : ℂ} {η₀ M : ℝ}
    (hz : 0 < z.im) (hzle : z.im ≤ η₀) (hM : 0 ≤ M)
    (hbound : ∀ a b : n, ‖(A - (⟨z.re, η₀⟩ : ℂ) • 1)⁻¹ a b‖ ≤ M) (i j : n) :
    ‖(A - z • 1)⁻¹ i j‖ ≤ (η₀ / z.im) * M := by
  have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have hη₀_eq : (z.re : ℂ) + (η₀ : ℂ) * Complex.I = ⟨z.re, η₀⟩ := by
    apply Complex.ext <;> simp
  have h := hA.norm_inv_sub_smul_one_le_of_upper z.re hz hzle hM
    (fun a b ↦ by simpa only [hη₀_eq] using hbound a b) i j
  simpa only [hz_eq] using h

end ResolventMonotonicity

end Matrix.IsHermitian

/-! ### Section 2: Rank-2 perturbation stability and local derivative bounds -/

namespace Matrix

section RankTwoPerturbation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise `ℓ¹` norm bound for `symmElementary p q`: `∑ a, ∑ b, ‖symmElementary p q a b‖ ≤ 2`. -/
theorem sum_sum_norm_symmElementary_le_two (p q : n) :
    ∑ a : n, ∑ b : n, ‖symmElementary p q a b‖ ≤ 2 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [symmElementary_self]
    calc ∑ a : n, ∑ b : n, ‖Matrix.single p p (1 : ℂ) a b‖
        = ∑ a : n, if a = p then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single p]
          · by_cases hap : a = p <;> simp [hap, Ne.symm]
          · intro b _ hbp; simp [hbp.symm]
          · intro hp; exact absurd (Finset.mem_univ p) hp
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  · simp only [symmElementary_of_ne hpq, Matrix.add_apply]
    have htri : ∑ a : n, ∑ b : n, ‖Matrix.single p q (1 : ℂ) a b + Matrix.single q p (1 : ℂ) a b‖ ≤
        (∑ a : n, ∑ b : n, ‖Matrix.single p q (1 : ℂ) a b‖) +
        (∑ a : n, ∑ b : n, ‖Matrix.single q p (1 : ℂ) a b‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ ↦ norm_add_le _ _
    have hsingle (u v : n) : ∑ a : n, ∑ b : n, ‖Matrix.single u v (1 : ℂ) a b‖ = 1 := by
      have hrow (a : n) : ∑ b : n, ‖Matrix.single u v (1 : ℂ) a b‖ = if a = u then 1 else 0 := by
        rw [Finset.sum_eq_single v]
        · by_cases hau : a = u <;> simp [hau, Ne.symm]
        · intro b _ hbv; simp [hbv.symm]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      simp [hrow]
    linarith [htri, hsingle p q, hsingle q p]

/-- Entrywise `ℓ¹` norm bound for `skewHermitianElementary p q`:
`∑ a, ∑ b, ‖skewHermitianElementary p q a b‖ ≤ 2`. -/
theorem sum_sum_norm_skewHermitianElementary_le_two (p q : n) :
    ∑ a : n, ∑ b : n, ‖skewHermitianElementary p q a b‖ ≤ 2 := by
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [skewHermitianElementary_of_ne hpq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      norm_mul, Complex.norm_I, one_mul]
    have htri : ∑ a : n, ∑ b : n, ‖Matrix.single p q (1 : ℂ) a b - Matrix.single q p (1 : ℂ) a b‖ ≤
        (∑ a : n, ∑ b : n, ‖Matrix.single p q (1 : ℂ) a b‖) +
        (∑ a : n, ∑ b : n, ‖Matrix.single q p (1 : ℂ) a b‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ ↦ norm_sub_le _ _
    have hsingle (u v : n) : ∑ a : n, ∑ b : n, ‖Matrix.single u v (1 : ℂ) a b‖ = 1 := by
      have hrow (a : n) : ∑ b : n, ‖Matrix.single u v (1 : ℂ) a b‖ = if a = u then 1 else 0 := by
        rw [Finset.sum_eq_single v]
        · by_cases hau : a = u <;> simp [hau, Ne.symm]
        · intro b _ hbv; simp [hbv.symm]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      simp [hrow]
    linarith [htri, hsingle p q, hsingle q p]

omit [DecidableEq n] in
/-- Sandwich entry bound: if `∑ a, ∑ b, ‖B a b‖ ≤ 2`, `‖U‖_∞ ≤ M₁`, `‖V‖_∞ ≤ M₂`, then
`‖(U * B * V) i j‖ ≤ 2 * M₁ * M₂`. -/
theorem norm_mul_mul_apply_le_of_entry_sum_le_two {U B V : Matrix n n ℂ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hU : ∀ a b : n, ‖U a b‖ ≤ M₁) (hV : ∀ a b : n, ‖V a b‖ ≤ M₂)
    (hB : ∑ a : n, ∑ b : n, ‖B a b‖ ≤ 2) (i j : n) :
    ‖(U * B * V) i j‖ ≤ 2 * M₁ * M₂ := by
  have hexp : (U * B * V) i j = ∑ a : n, ∑ b : n, U i a * B a b * V b j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]
  calc ‖∑ a : n, ∑ b : n, U i a * B a b * V b j‖
      ≤ ∑ a : n, ‖∑ b : n, U i a * B a b * V b j‖ := norm_sum_le _ _
    _ ≤ ∑ a : n, ∑ b : n, ‖U i a * B a b * V b j‖ := Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
    _ ≤ ∑ a : n, ∑ b : n, M₁ * ‖B a b‖ * M₂ := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hU i a) (norm_nonneg _)) (hV b j)
          (norm_nonneg _) (mul_nonneg hM₁ (norm_nonneg _))
    _ = (∑ a : n, ∑ b : n, ‖B a b‖) * (M₁ * M₂) := by
        simp_rw [show ∀ a b : n, M₁ * ‖B a b‖ * M₂ = ‖B a b‖ * (M₁ * M₂) from fun _ _ ↦ by ring,
          ← Finset.sum_mul]
    _ ≤ 2 * (M₁ * M₂) := mul_le_mul_of_nonneg_right hB (mul_nonneg hM₁ hM₂)
    _ = 2 * M₁ * M₂ := by ring

omit [DecidableEq n] in
/-- Trace bound against an `ℓ¹ ≤ 2` matrix: `‖(B * W).trace‖ ≤ 2 * M`. -/
theorem norm_trace_mul_le_of_entry_sum_le_two {B W : Matrix n n ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ a b : n, ‖W a b‖ ≤ M) (hB : ∑ a : n, ∑ b : n, ‖B a b‖ ≤ 2) :
    ‖(B * W).trace‖ ≤ 2 * M := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  calc ‖∑ a : n, ∑ b : n, B a b * W b a‖
      ≤ ∑ a : n, ‖∑ b : n, B a b * W b a‖ := norm_sum_le _ _
    _ ≤ ∑ a : n, ∑ b : n, ‖B a b * W b a‖ := Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
    _ ≤ ∑ a : n, ∑ b : n, ‖B a b‖ * M := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hW b a) (norm_nonneg _)
    _ = (∑ a : n, ∑ b : n, ‖B a b‖) * M := by simp_rw [← Finset.sum_mul]
    _ ≤ 2 * M := mul_le_mul_of_nonneg_right hB hM

/-- **Four-line rank-2 resolvent stability:**
if `∑ a, ∑ b, ‖B a b‖ ≤ 2`, `∀ a b, ‖(A - z • 1)⁻¹ a b‖ ≤ Λ`, and `|x| * Λ ≤ 1 / 4`, then
`∀ i j, ‖perturbedResolvent A B z x i j‖ ≤ 2 * Λ`. -/
theorem norm_perturbedResolvent_apply_le_two_mul {A B : Matrix n n ℂ} {z : ℂ} {Λ x : ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    (hBl1 : ∑ a : n, ∑ b : n, ‖B a b‖ ≤ 2) (hΛ : 0 ≤ Λ)
    (h0 : ∀ a b : n, ‖(A - z • 1)⁻¹ a b‖ ≤ Λ) (hx : |x| * Λ ≤ 1 / 4) (i j : n) :
    ‖perturbedResolvent A B z x i j‖ ≤ 2 * Λ := by
  have hne : (Finset.univ : Finset (n × n)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  let S : ℝ := Finset.univ.sup' hne (fun p : n × n ↦ ‖perturbedResolvent A B z x p.1 p.2‖)
  have hS_ge (a b : n) : ‖perturbedResolvent A B z x a b‖ ≤ S :=
    Finset.le_sup' (fun p : n × n ↦ ‖perturbedResolvent A B z x p.1 p.2‖) (Finset.mem_univ (a, b))
  have hS_nn : 0 ≤ S := (norm_nonneg _).trans (hS_ge i j)
  have hAx : (A + x • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  have hu0 := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have hux := (Matrix.isUnit_iff_isUnit_det _).mp
    (hAx.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have hres_id : perturbedResolvent A B z x =
      (A - z • 1)⁻¹ - x • ((A - z • 1)⁻¹ * B * perturbedResolvent A B z x) := by
    rw [perturbedResolvent_def]
    have hdiff : (A + x • B - z • 1) - (A - z • 1) = x • B := by abel
    have hmul : (A - z • 1)⁻¹ * ((A + x • B - z • 1) - (A - z • 1)) * (A + x • B - z • 1)⁻¹ =
        (A - z • 1)⁻¹ - (A + x • B - z • 1)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hux, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hu0, Matrix.one_mul]
    rw [hdiff, Matrix.mul_smul, Matrix.smul_mul] at hmul
    exact eq_sub_of_add_eq (by rw [hmul]; abel)
  have hS_le : S ≤ Λ + (1 / 2) * S := by
    refine Finset.sup'_le hne _ fun p _ ↦ ?_
    rw [hres_id, Matrix.sub_apply, Matrix.smul_apply]
    have hsand := norm_mul_mul_apply_le_of_entry_sum_le_two hΛ hS_nn h0 hS_ge hBl1 p.1 p.2
    have hsm : ‖x • ((A - z • 1)⁻¹ * B * perturbedResolvent A B z x) p.1 p.2‖ ≤ (1 / 2) * S := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |x| * ‖((A - z • 1)⁻¹ * B * perturbedResolvent A B z x) p.1 p.2‖
          ≤ |x| * (2 * Λ * S) := mul_le_mul_of_nonneg_left hsand (abs_nonneg x)
        _ = 2 * (|x| * Λ) * S := by ring
        _ ≤ 2 * (1 / 4) * S := by gcongr
        _ = (1 / 2) * S := by ring
    exact (norm_sub_le _ _).trans (add_le_add (h0 p.1 p.2) hsm)
  exact (hS_ge i j).trans (by linarith)

/-- Local bound on `|(perturbedResolventTrace A B z x).im|` (`m = 0`). -/
theorem abs_perturbedResolventTrace_im_local_le {A B : Matrix n n ℂ} {z : ℂ} {Λ x : ℝ}
    (hn : 0 < Fintype.card n) (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    (hBl1 : ∑ a : n, ∑ b : n, ‖B a b‖ ≤ 2) (hΛ : 0 ≤ Λ)
    (h0 : ∀ a b : n, ‖(A - z • 1)⁻¹ a b‖ ≤ Λ) (hx : |x| * Λ ≤ 1 / 4) :
    |(perturbedResolventTrace A B z x).im| ≤ 2 * Λ := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [perturbedResolventTrace_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  have htr : ‖(perturbedResolvent A B z x).trace‖ ≤ (Fintype.card n : ℝ) * (2 * Λ) := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : n, ‖perturbedResolvent A B z x i i‖
        ≤ ∑ _i : n, (2 * Λ) := Finset.sum_le_sum fun i _ ↦
          norm_perturbedResolvent_apply_le_two_mul hA hB hz hBl1 hΛ h0 hx i i
      _ = (Fintype.card n : ℝ) * (2 * Λ) := by simp
  calc (Fintype.card n : ℝ)⁻¹ * ‖(perturbedResolvent A B z x).trace‖
      ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n : ℝ) * (2 * Λ)) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = 2 * Λ := inv_mul_cancel_left₀ hcard.ne' _

/-- **Local bound on all `m`-th derivatives (`m ≥ 1`) of `Im m_{A + x • B}(z)`:**
if `∑ a, ∑ b, ‖B a b‖ ≤ 2`, `‖G_0‖_∞ ≤ Λ`, and `|x| * Λ ≤ 1 / 4`, then
`|iteratedDeriv m (fun s ↦ (perturbedResolventTrace A B z s).im) x| ≤ m! * (4 * Λ)^m / (N * Im z)`.
-/
theorem abs_iteratedDeriv_perturbedResolventTrace_im_local_le {A B : Matrix n n ℂ} {z : ℂ}
    {Λ x : ℝ} (hn : 0 < Fintype.card n) (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    (hBl1 : ∑ a : n, ∑ b : n, ‖B a b‖ ≤ 2) (hΛ : 0 ≤ Λ)
    (h0 : ∀ a b : n, ‖(A - z • 1)⁻¹ a b‖ ≤ Λ) (hx : |x| * Λ ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m) :
    |iteratedDeriv m (fun s ↦ (perturbedResolventTrace A B z s).im) x| ≤
      (m.factorial : ℝ) * (4 * Λ) ^ m / ((Fintype.card n : ℝ) * z.im) := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  have him_eq : iteratedDeriv m (fun s ↦ (perturbedResolventTrace A B z s).im) x =
      (iteratedDeriv m (perturbedResolventTrace A B z) x).im := by
    have hc := Complex.imCLM.iteratedDeriv_comp_left
      ((contDiff_perturbedResolventTrace hA hB hz.ne').contDiffAt (x := x))
      (i := m) (by exact_mod_cast le_top)
    simpa [Function.comp_def] using hc
  rw [him_eq]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [iteratedDeriv_perturbedResolventTrace hA hB hz.ne' m x]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    norm_inv]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  set R := perturbedResolvent A B z x
  have hAx : (A + x • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  have hR_bound (a b : n) : ‖R a b‖ ≤ 2 * Λ :=
    norm_perturbedResolvent_apply_le_two_mul hA hB hz hBl1 hΛ h0 hx a b
  have htr_cyc : (R * (B * R) ^ (k + 1)).trace = (B * (R * (B * R) ^ k * R)).trace := by
    calc (R * (B * R) ^ (k + 1)).trace
        = ((B * R) ^ (k + 1) * R).trace := Matrix.trace_mul_comm _ _
      _ = ((B * R) * (B * R) ^ k * R).trace := by rw [pow_succ']
      _ = (B * (R * (B * R) ^ k * R)).trace := by simp only [Matrix.mul_assoc]
  have hW_bound : ∀ j : ℕ, ∀ a b : n,
      ‖(R * (B * R) ^ j * R) a b‖ ≤ (4 * Λ) ^ j * (2 * Λ / z.im) := by
    intro j
    induction j with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.mul_one, one_mul]
      simpa [R, perturbedResolvent_def] using
        hAx.norm_sq_inv_sub_smul_one_apply_le_of_entry_bound hz (by positivity)
          (fun a b ↦ by simpa only [R, perturbedResolvent_def] using hR_bound a b) a b
    | succ j ih =>
      intro a b
      have hsplit : R * (B * R) ^ (j + 1) * R = R * B * (R * (B * R) ^ j * R) := by
        rw [pow_succ']; simp only [Matrix.mul_assoc]
      rw [hsplit]
      refine (norm_mul_mul_apply_le_of_entry_sum_le_two (by positivity) (by positivity)
        hR_bound ih hBl1 a b).trans_eq ?_
      rw [pow_succ]; ring
  have htr_le : ‖(R * (B * R) ^ (k + 1)).trace‖ ≤ (4 * Λ) ^ (k + 1) / z.im := by
    rw [htr_cyc]
    refine (norm_trace_mul_le_of_entry_sum_le_two (by positivity) (hW_bound k) hBl1).trans_eq ?_
    rw [pow_succ]; ring
  calc (Nat.factorial (k + 1) : ℝ) * ((Fintype.card n : ℝ)⁻¹ * ‖(R * (B * R) ^ (k + 1)).trace‖)
      ≤ (Nat.factorial (k + 1) : ℝ) * ((Fintype.card n : ℝ)⁻¹ * ((4 * Λ) ^ (k + 1) / z.im)) := by
        gcongr
    _ = (Nat.factorial (k + 1) : ℝ) * (4 * Λ) ^ (k + 1) / ((Fintype.card n : ℝ) * z.im) := by
        field_simp [hcard.ne', hz.ne']

end RankTwoPerturbation

end Matrix

/-! ### Section 3: Product iterated-derivative bounds -/

namespace ProbabilityTheory

section ProductDerivatives

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {n : ℕ}
    (hf : ∀ r ∈ s, ContDiff ℝ n (f r)) : ContDiff ℝ n (fun t ↦ ∏ r ∈ s, f r t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s' ha ih =>
    have hfun : (fun t ↦ ∏ r ∈ insert a s', f r t) = fun t ↦ f a t * ∏ r ∈ s', f r t := by
      ext t; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s')).mul
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

/-- **Uniform Leibniz bound for finite products:** if every factor `f r` (`r ∈ s`) is `C^n` and
satisfies `|iteratedDeriv j (f r) x| ≤ M` for all `j ≤ n`, then
`|iteratedDeriv n (fun t ↦ ∏ r ∈ s, f r t) x| ≤ s.card ^ n * M ^ s.card`. -/
theorem abs_iteratedDeriv_finset_prod_le {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {x M : ℝ} (hM : 0 ≤ M) :
    ∀ (n : ℕ), (∀ r ∈ s, ContDiff ℝ n (f r)) →
      (∀ r ∈ s, ∀ j ≤ n, |iteratedDeriv j (f r) x| ≤ M) →
      |iteratedDeriv n (fun t ↦ ∏ r ∈ s, f r t) x| ≤ (s.card : ℝ) ^ n * M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n _ _
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, pow_zero, mul_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 from
        funext fun _ ↦ deriv_const _ _, iteratedDeriv_const_zero, abs_zero,
        zero_pow (Nat.succ_ne_zero n)]
  | @insert a s' ha ih =>
    intro n hcd hbd
    have hprod_eq : (fun t ↦ ∏ r ∈ insert a s', f r t) =
        (f a) * (fun t ↦ ∏ r ∈ s', f r t) := by
      ext t; simp [Finset.prod_insert ha]
    have hcd_a : ContDiffAt ℝ n (f a) x := (hcd a (Finset.mem_insert_self a s')).contDiffAt
    have hcd_s' : ContDiff ℝ n (fun t ↦ ∏ r ∈ s', f r t) :=
      contDiff_finset_prod s' fun r hr ↦ hcd r (Finset.mem_insert_of_mem hr)
    rw [hprod_eq, iteratedDeriv_mul hcd_a hcd_s'.contDiffAt, Finset.card_insert_of_notMem ha]
    have hsum_le :
        |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i (f a) x *
            iteratedDeriv (n - i) (fun t ↦ ∏ r ∈ s', f r t) x| ≤
          ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * M * ((s'.card : ℝ) ^ (n - i) * M ^ s'.card) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have hfa := hbd a (Finset.mem_insert_self a s') i hi_le
      have hfs' := ih (n - i)
        (fun r hr ↦ (hcd r (Finset.mem_insert_of_mem hr)).of_le (by exact_mod_cast Nat.sub_le n i))
        (fun r hr j hj ↦ hbd r (Finset.mem_insert_of_mem hr) j (hj.trans (Nat.sub_le n i)))
      have h1 : (n.choose i : ℝ) * |iteratedDeriv i (f a) x| ≤ (n.choose i : ℝ) * M :=
        mul_le_mul_of_nonneg_left hfa (Nat.cast_nonneg _)
      exact mul_le_mul h1 hfs' (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM)
    refine hsum_le.trans_eq ?_
    have hbinom := add_pow (1 : ℝ) (s'.card : ℝ) n
    have hrhs : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * M * ((s'.card : ℝ) ^ (n - i) * M ^ s'.card) =
        (∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i * (s'.card : ℝ) ^ (n - i) * (n.choose i : ℝ)) *
          M ^ (s'.card + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, one_mul, pow_succ]; ring
    rw [hrhs, ← hbinom, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]

/-- **Local product-derivative bound** for `∏ r : Fin k, Im m_{A + x • B}(z r)` for `m ≤ 3`. -/
theorem abs_iteratedDeriv_prod_perturbedResolventTrace_im_local_le
    {N k : ℕ} (hN : 0 < N) {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBl1 : ∑ a : Fin N, ∑ b : Fin N, ‖B a b‖ ≤ 2)
    {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im)
    {Λ c_η x : ℝ} (hΛ : 1 ≤ Λ) (hc_η : 0 < c_η)
    (hNη : ∀ r, c_η ≤ (N : ℝ) * (z r).im)
    (h0 : ∀ r a b, ‖(A - z r • 1)⁻¹ a b‖ ≤ Λ) (hx : |x| * Λ ≤ 1 / 4)
    {m : ℕ} (hm : m ≤ 3) :
    |iteratedDeriv m (fun s ↦ ∏ r : Fin k, (Matrix.perturbedResolventTrace A B (z r) s).im) x| ≤
      (k : ℝ) ^ m * (max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η)) ^ k := by
  have hΛ_nn : 0 ≤ Λ := zero_le_one.trans hΛ
  set M := max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η)
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hn : 0 < Fintype.card (Fin N) := by simpa using hN
  have hbound := abs_iteratedDeriv_finset_prod_le (s := (Finset.univ : Finset (Fin k)))
    (f := fun r s ↦ (Matrix.perturbedResolventTrace A B (z r) s).im) hM_nn m
    (fun r _ ↦ (Matrix.contDiff_perturbedResolventTrace_im hA hB (hz r).ne').of_le
      (WithTop.coe_le_coe.mpr le_top))
    (fun r _ j hj ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [iteratedDeriv_zero]
        exact (Matrix.abs_perturbedResolventTrace_im_local_le hn hA hB (hz r) hBl1 hΛ_nn
          (h0 r) hx).trans (le_max_left _ _)
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hj3 : j ≤ 3 := hj.trans hm
        have hloc := Matrix.abs_iteratedDeriv_perturbedResolventTrace_im_local_le hn hA hB (hz r)
          hBl1 hΛ_nn (h0 r) hx hj1
        simp only [Fintype.card_fin] at hloc
        refine hloc.trans (le_trans ?_ (le_max_right _ _))
        have hfac : (j.factorial : ℝ) ≤ 6 := by
          have : j.factorial ≤ Nat.factorial 3 := Nat.factorial_le hj3
          exact_mod_cast this
        have hpow : (4 * Λ) ^ j ≤ (4 * Λ) ^ 3 :=
          pow_le_pow_right₀ (by linarith) hj3
        have hnum : (j.factorial : ℝ) * (4 * Λ) ^ j ≤ 6 * (4 * Λ) ^ 3 :=
          mul_le_mul hfac hpow (by positivity) (by norm_num)
        exact div_le_div₀ (by positivity) hnum hc_η (hNη r))
  simpa using hbound

/-- **Global product-derivative bound** for `∏ r : Fin k, Im m_{A + x • B}(z r)` for all `x : ℝ`
and all `m ≤ 3` when `‖B‖ ≤ 1`. -/
theorem abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
    {N k : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBop : ‖B‖ ≤ 1)
    {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im)
    {C_inv : ℝ} (hC_inv : 1 ≤ C_inv) (hinv : ∀ r, ((z r).im)⁻¹ ≤ C_inv)
    {m : ℕ} (hm : m ≤ 3) (x : ℝ) :
    |iteratedDeriv m (fun s ↦ ∏ r : Fin k, (Matrix.perturbedResolventTrace A B (z r) s).im) x| ≤
      (k : ℝ) ^ m * (6 * C_inv ^ 4) ^ k := by
  have hC_nn : 0 ≤ C_inv := zero_le_one.trans hC_inv
  have hbound := abs_iteratedDeriv_finset_prod_le (s := (Finset.univ : Finset (Fin k)))
    (f := fun r s ↦ (Matrix.perturbedResolventTrace A B (z r) s).im) (M := 6 * C_inv ^ 4)
    (by positivity) m
    (fun r _ ↦ (Matrix.contDiff_perturbedResolventTrace_im hA hB (hz r).ne').of_le
      (WithTop.coe_le_coe.mpr le_top))
    (fun r _ j hj ↦ by
      have hj3 : j ≤ 3 := hj.trans hm
      have hglob := Matrix.abs_iteratedDeriv_perturbedResolventTrace_im_le hA hB (hz r).ne' j x
      rw [abs_of_pos (hz r)] at hglob
      refine hglob.trans ?_
      have hfac : (j.factorial : ℝ) ≤ 6 := by
        have : j.factorial ≤ Nat.factorial 3 := Nat.factorial_le hj3
        exact_mod_cast this
      have hzr : 0 < (z r).im := hz r
      have hBpow : ‖B‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hBop
      have hinvpow : ((z r).im)⁻¹ ^ (j + 1) ≤ C_inv ^ 4 :=
        (pow_le_pow_left₀ (by positivity) (hinv r) (j + 1)).trans
          (pow_le_pow_right₀ hC_inv (Nat.add_le_add_right hj3 1))
      calc (j.factorial : ℝ) * ‖B‖ ^ j * ((z r).im)⁻¹ ^ (j + 1)
          ≤ 6 * 1 * C_inv ^ 4 := by
            have h1 : (j.factorial : ℝ) * ‖B‖ ^ j ≤ 6 * 1 :=
              mul_le_mul hfac hBpow (by positivity) (by norm_num)
            exact mul_le_mul h1 hinvpow (by positivity) (by norm_num)
        _ = 6 * C_inv ^ 4 := by ring)
  simpa using hbound

end ProductDerivatives

/-! ### Section 4: Local-bound first-order Stein lemma and Cauchy–Schwarz tail bound -/

section LocalStein

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Cauchy–Schwarz indicator moment bound:**
`∫ ω, s.indicator (fun ω ↦ |X ω| ^ p) ω ∂P ≤ √(∫ ω, |X ω| ^ (2 * p) ∂P) * √(P.real s)`. -/
theorem integral_indicator_abs_pow_le_of_memLp [IsFiniteMeasure P]
    {X : Ω → ℝ} {p : ℕ} (hX : MemLp X (2 * p : ℕ) P) {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun ω ↦ |X ω| ^ p) ω ∂P ≤
      Real.sqrt (∫ ω, |X ω| ^ (2 * p) ∂P) * Real.sqrt (P.real s) := by
  have h1 : MemLp (fun ω ↦ |X ω| ^ p) (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    rw [memLp_two_iff_integrable_sq ((hX.aestronglyMeasurable.norm.pow p).congr
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))]
    have h2p : Integrable (fun ω ↦ ‖X ω‖ ^ (2 * p)) P := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · exact hX.integrable_norm_pow (by omega)
    refine h2p.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, ← pow_mul, mul_comm]
  have h2 : MemLp (s.indicator (fun _ : Ω ↦ (1 : ℝ))) (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hind_eq : (fun ω ↦ s.indicator (fun ω ↦ |X ω| ^ p) ω) =
      fun ω ↦ |X ω| ^ p * s.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [hind_eq]
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (ae_of_all P fun ω ↦ pow_nonneg (abs_nonneg _) p)
    (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    h1 h2
  have hsq1 : (∫ ω, (|X ω| ^ p) ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) =
      Real.sqrt (∫ ω, |X ω| ^ (2 * p) ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm]
  have hsq2 : (∫ ω, (s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) =
      Real.sqrt (P.real s) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    have hfun : (fun ω ↦ (s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) ^ (2 : ℝ)) =
        s.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [hfun]
    exact integral_indicator_one hs
  rw [hsq1, hsq2] at hcs
  exact hcs

/-- **Local-bound first-order Stein lemma:** for centered `X ∈ L³(P)` and `h ∈ C²(ℝ)` whose
second derivative is bounded by `L₂` on `[-R, R]` and globally by `G₂`,
`|E[X h(α X)] - α E[X²] E[h'(α X)]|` splits into a local `L₂` term plus a global `G₂` tail term
supported on `{R < |α X|}`. -/
theorem abs_integral_mul_sub_var_mul_integral_deriv_local_le [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX3 : MemLp X 3 P) (hX0 : ∫ ω, X ω ∂P = 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {R L₂ G₂ : ℝ} (hL₂ : 0 ≤ L₂) (hG₂ : 0 ≤ G₂)
    (hloc : ∀ t : ℝ, |t| ≤ R → |iteratedDeriv 2 h t| ≤ L₂)
    (hglob : ∀ t : ℝ, |iteratedDeriv 2 h t| ≤ G₂) (α : ℝ) :
    |∫ ω, X ω * h (α * X ω) ∂P - α * (∫ ω, X ω ^ 2 ∂P) * ∫ ω, deriv h (α * X ω) ∂P| ≤
      α ^ 2 * L₂ * ((1 / 2) * ∫ ω, |X ω| ^ 3 ∂P + (∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P) +
      α ^ 2 * G₂ *
        ((1 / 2) * ∫ ω, Set.indicator {ω | R < |α * X ω|} (fun ω ↦ |X ω| ^ 3) ω ∂P +
         (∫ ω, X ω ^ 2 ∂P) *
           ∫ ω, Set.indicator {ω | R < |α * X ω|} (fun ω ↦ |X ω|) ω ∂P) := by
  have hX1 : MemLp X 1 P := hX3.mono_exponent (by norm_num)
  have hX2 : MemLp X 2 P := hX3.mono_exponent (by norm_num)
  have hint_abs1 : Integrable (fun ω ↦ |X ω|) P :=
    (hX1.integrable le_rfl).norm
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) P := hX2.integrable_sq
  have hint_abs3 : Integrable (fun ω ↦ |X ω| ^ 3) P := by
    simpa [Real.norm_eq_abs] using hX3.integrable_norm_pow (by norm_num)
  have hS_meas : MeasurableSet {ω : Ω | R < |α * X ω|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_const.mul hX_meas))
  have hderiv1_bound (t : ℝ) : |deriv h t - deriv h 0| ≤
      (if |t| ≤ R then L₂ else G₂) * |t| := by
    have hrem (M : ℝ) (hM : ∀ s ∈ uIoo 0 t, |iteratedDeriv 2 h s| ≤ M) :
        |deriv h t - deriv h 0| ≤ M * |t| := by
      have hcd1 : ∀ s ∈ uIcc 0 t, ContDiffAt ℝ (0 + 1) (deriv h) s := fun s _ ↦
        ((contDiff_succ_iff_deriv (n := 1)).mp hh).2.2.contDiffAt
      have hM' : ∀ s ∈ uIoo 0 t, |iteratedDeriv (0 + 1) (deriv h) s| ≤ M := by
        intro s hs
        rw [zero_add, iteratedDeriv_one, show deriv (deriv h) s = iteratedDeriv 2 h s by
          simp [iteratedDeriv_succ, iteratedDeriv_zero]]
        exact hM s hs
      have ht := TauCeti.abs_sub_taylorWithinEval_le hcd1 hM'
      simpa [taylor_within_zero_eval] using ht
    split_ifs with htR
    · refine hrem L₂ fun s hs ↦ hloc s ?_
      have hmem := Set.Ioo_subset_Icc_self hs
      rcases le_total 0 t with ht0 | ht0
      · rw [min_eq_left ht0, max_eq_right ht0] at hmem
        rw [abs_of_nonneg hmem.1]
        exact hmem.2.trans (le_trans (le_abs_self t) htR)
      · rw [min_eq_right ht0, max_eq_left ht0] at hmem
        rw [abs_of_nonpos hmem.2]
        have : -t ≤ R := by linarith [neg_le_abs t]
        linarith [hmem.1]
    · exact hrem G₂ fun s _ ↦ hglob s
  have htaylor_bound (t : ℝ) : |h t - (h 0 + deriv h 0 * t)| ≤
      (if |t| ≤ R then L₂ else G₂) * t ^ 2 / 2 := by
    have hrem (M : ℝ) (hM : ∀ s ∈ uIoo 0 t, |iteratedDeriv 2 h s| ≤ M) :
        |h t - (h 0 + deriv h 0 * t)| ≤ M * t ^ 2 / 2 := by
      have hcd2 : ∀ s ∈ uIcc 0 t, ContDiffAt ℝ (1 + 1) h s := fun s _ ↦ hh.contDiffAt
      have ht := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hcd2 hM
      have hpoly : taylorWithinEval h 1 univ 0 t = h 0 + deriv h 0 * t := by
        simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
          iteratedDeriv_one, mul_comm]
      rw [hpoly, sub_zero, sq_abs] at ht
      simpa [Nat.factorial] using ht
    split_ifs with htR
    · refine hrem L₂ fun s hs ↦ hloc s ?_
      have hmem := Set.Ioo_subset_Icc_self hs
      rcases le_total 0 t with ht0 | ht0
      · rw [min_eq_left ht0, max_eq_right ht0] at hmem
        rw [abs_of_nonneg hmem.1]
        exact hmem.2.trans (le_trans (le_abs_self t) htR)
      · rw [min_eq_right ht0, max_eq_left ht0] at hmem
        rw [abs_of_nonpos hmem.2]
        have : -t ≤ R := by linarith [neg_le_abs t]
        linarith [hmem.1]
    · exact hrem G₂ fun s _ ↦ hglob s
  have hC_bound : ∀ t : ℝ, (if |t| ≤ R then L₂ else G₂) ≤ L₂ + G₂ := fun t ↦ by
    split_ifs <;> linarith
  have hint_rem1 : Integrable (fun ω ↦ X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω)))) P := by
    refine Integrable.mono'
      (hint_abs3.const_mul (((L₂ + G₂) * α ^ 2) / 2))
      ((hX_meas.mul (((hh.continuous.measurable.comp (measurable_const.mul hX_meas)).sub
        (measurable_const.add
          (measurable_const.mul (measurable_const.mul hX_meas)))))).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |X ω| * |h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))|
        ≤ |X ω| * ((if |α * X ω| ≤ R then L₂ else G₂) * (α * X ω) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (htaylor_bound (α * X ω)) (abs_nonneg _)
      _ ≤ |X ω| * ((L₂ + G₂) * (α * X ω) ^ 2 / 2) := by
          gcongr; exact hC_bound _
      _ = ((L₂ + G₂) * α ^ 2) / 2 * |X ω| ^ 3 := by
          rw [mul_pow, ← sq_abs (X ω)]; ring
  have hint_lin : Integrable (fun ω ↦ X ω * (h 0 + deriv h 0 * (α * X ω))) P := by
    have heq : (fun ω ↦ X ω * (h 0 + deriv h 0 * (α * X ω))) =
        fun ω ↦ h 0 * X ω + (deriv h 0 * α) * X ω ^ 2 := funext fun _ ↦ by ring
    rw [heq]
    exact ((hX1.integrable le_rfl).const_mul (h 0)).add (hint_sq.const_mul (deriv h 0 * α))
  have hint_rem2 : Integrable (fun ω ↦ deriv h (α * X ω) - deriv h 0) P := by
    refine Integrable.mono'
      (hint_abs1.const_mul ((L₂ + G₂) * |α|))
      ((((hh.continuous_deriv (by norm_num)).measurable.comp
        (measurable_const.mul hX_meas)).sub measurable_const).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |deriv h (α * X ω) - deriv h 0|
        ≤ (if |α * X ω| ≤ R then L₂ else G₂) * |α * X ω| := hderiv1_bound (α * X ω)
      _ ≤ (L₂ + G₂) * |α * X ω| := mul_le_mul_of_nonneg_right (hC_bound _) (abs_nonneg _)
      _ = (L₂ + G₂) * |α| * |X ω| := by rw [abs_mul, mul_assoc]
  have h1_split : ∫ ω, X ω * h (α * X ω) ∂P =
      α * (∫ ω, X ω ^ 2 ∂P) * deriv h 0 +
      ∫ ω, X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))) ∂P := by
    have hfun : (fun ω ↦ X ω * h (α * X ω)) =
        fun ω ↦ X ω * (h 0 + deriv h 0 * (α * X ω)) +
          X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))) := funext fun _ ↦ by ring
    rw [hfun, integral_add hint_lin hint_rem1]
    congr 1
    have hlin : (fun ω ↦ X ω * (h 0 + deriv h 0 * (α * X ω))) =
        fun ω ↦ h 0 * X ω + (α * deriv h 0) * X ω ^ 2 := funext fun _ ↦ by ring
    rw [hlin, integral_add ((hX1.integrable le_rfl).const_mul _) (hint_sq.const_mul _),
      integral_const_mul, hX0, mul_zero, zero_add, integral_const_mul]
    ring
  have h2_split : ∫ ω, deriv h (α * X ω) ∂P =
      deriv h 0 + ∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P := by
    have hfun : (fun ω ↦ deriv h (α * X ω)) =
        fun ω ↦ deriv h 0 + (deriv h (α * X ω) - deriv h 0) := funext fun _ ↦ by ring
    rw [hfun, integral_add (integrable_const _) hint_rem2, integral_const]
    simp
  have hdiff_eq :
      ∫ ω, X ω * h (α * X ω) ∂P - α * (∫ ω, X ω ^ 2 ∂P) * ∫ ω, deriv h (α * X ω) ∂P =
      (∫ ω, X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))) ∂P) -
      α * (∫ ω, X ω ^ 2 ∂P) * (∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P) := by
    rw [h1_split, h2_split]; ring
  rw [hdiff_eq]
  have hvar_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hterm1 : |∫ ω, X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))) ∂P| ≤
      α ^ 2 * L₂ * ((1 / 2) * ∫ ω, |X ω| ^ 3 ∂P) +
      α ^ 2 * G₂ * ((1 / 2) * ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω| ^ 3) ω ∂P) := by
    have hdom : Integrable (fun ω ↦ (α ^ 2 * L₂ / 2) * |X ω| ^ 3 +
        (α ^ 2 * G₂ / 2) * {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω| ^ 3) ω) P :=
      (hint_abs3.const_mul _).add ((hint_abs3.indicator hS_meas).const_mul _)
    calc |∫ ω, X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))) ∂P|
        ≤ ∫ ω, |X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω)))| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((α ^ 2 * L₂ / 2) * |X ω| ^ 3 +
            (α ^ 2 * G₂ / 2) * {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω| ^ 3) ω) ∂P := by
          refine integral_mono hint_rem1.abs hdom fun ω ↦ ?_
          rw [abs_mul]
          have htb := htaylor_bound (α * X ω)
          by_cases hle : |α * X ω| ≤ R
          · simp only [hle, ↓reduceIte] at htb
            have hnot : ω ∉ {ω | R < |α * X ω|} := not_lt.mpr hle
            rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
            calc |X ω| * |h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))|
                ≤ |X ω| * (L₂ * (α * X ω) ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_left htb (abs_nonneg _)
              _ = (α ^ 2 * L₂ / 2) * |X ω| ^ 3 := by
                  rw [mul_pow, ← sq_abs (X ω)]; ring
          · simp only [hle, ↓reduceIte] at htb
            have hmem : ω ∈ {ω | R < |α * X ω|} := lt_of_not_ge hle
            rw [Set.indicator_of_mem hmem]
            have hnn : 0 ≤ (α ^ 2 * L₂ / 2) * |X ω| ^ 3 := by positivity
            calc |X ω| * |h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))|
                ≤ |X ω| * (G₂ * (α * X ω) ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_left htb (abs_nonneg _)
              _ = (α ^ 2 * G₂ / 2) * |X ω| ^ 3 := by
                  rw [mul_pow, ← sq_abs (X ω)]; ring
              _ ≤ (α ^ 2 * L₂ / 2) * |X ω| ^ 3 + (α ^ 2 * G₂ / 2) * |X ω| ^ 3 := by linarith
      _ = α ^ 2 * L₂ * ((1 / 2) * ∫ ω, |X ω| ^ 3 ∂P) +
          α ^ 2 * G₂ * ((1 / 2) * ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω| ^ 3) ω ∂P) := by
          rw [integral_add (hint_abs3.const_mul _) ((hint_abs3.indicator hS_meas).const_mul _),
            integral_const_mul, integral_const_mul]; ring
  have hterm2 : |α * (∫ ω, X ω ^ 2 ∂P) * ∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P| ≤
      α ^ 2 * L₂ * ((∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P) +
      α ^ 2 * G₂ * ((∫ ω, X ω ^ 2 ∂P) *
        ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P) := by
    have hdom2 : Integrable (fun ω ↦ (|α| * L₂) * |X ω| +
        (|α| * G₂) * {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω) P :=
      (hint_abs1.const_mul _).add ((hint_abs1.indicator hS_meas).const_mul _)
    have hinner : |∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P| ≤
        (|α| * L₂) * ∫ ω, |X ω| ∂P +
        (|α| * G₂) * ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P := by
      calc |∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P|
          ≤ ∫ ω, |deriv h (α * X ω) - deriv h 0| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, ((|α| * L₂) * |X ω| +
              (|α| * G₂) * {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω) ∂P := by
            refine integral_mono hint_rem2.abs hdom2 fun ω ↦ ?_
            have hd := hderiv1_bound (α * X ω)
            by_cases hle : |α * X ω| ≤ R
            · simp only [hle, ↓reduceIte] at hd
              have hnot : ω ∉ {ω | R < |α * X ω|} := not_lt.mpr hle
              rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
              calc |deriv h (α * X ω) - deriv h 0|
                  ≤ L₂ * |α * X ω| := hd
                _ = (|α| * L₂) * |X ω| := by rw [abs_mul]; ring
            · simp only [hle, ↓reduceIte] at hd
              have hmem : ω ∈ {ω | R < |α * X ω|} := lt_of_not_ge hle
              rw [Set.indicator_of_mem hmem]
              have hnn : 0 ≤ (|α| * L₂) * |X ω| := by positivity
              calc |deriv h (α * X ω) - deriv h 0|
                  ≤ G₂ * |α * X ω| := hd
                _ = (|α| * G₂) * |X ω| := by rw [abs_mul]; ring
                _ ≤ (|α| * L₂) * |X ω| + (|α| * G₂) * |X ω| := by linarith
        _ = (|α| * L₂) * ∫ ω, |X ω| ∂P +
            (|α| * G₂) * ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P := by
            rw [integral_add (hint_abs1.const_mul _) ((hint_abs1.indicator hS_meas).const_mul _),
              integral_const_mul, integral_const_mul]
    rw [abs_mul, abs_mul, abs_of_nonneg hvar_nn]
    calc |α| * (∫ ω, X ω ^ 2 ∂P) * |∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P|
        ≤ |α| * (∫ ω, X ω ^ 2 ∂P) *
            ((|α| * L₂) * ∫ ω, |X ω| ∂P +
             (|α| * G₂) * ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P) :=
          mul_le_mul_of_nonneg_left hinner (mul_nonneg (abs_nonneg _) hvar_nn)
      _ = α ^ 2 * L₂ * ((∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P) +
          α ^ 2 * G₂ * ((∫ ω, X ω ^ 2 ∂P) *
            ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P) := by
          rw [← sq_abs α]; ring
  calc |(∫ ω, X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))) ∂P) -
          α * (∫ ω, X ω ^ 2 ∂P) * (∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P)|
      ≤ |∫ ω, X ω * (h (α * X ω) - (h 0 + deriv h 0 * (α * X ω))) ∂P| +
        |α * (∫ ω, X ω ^ 2 ∂P) * (∫ ω, (deriv h (α * X ω) - deriv h 0) ∂P)| := abs_sub _ _
    _ ≤ (α ^ 2 * L₂ * ((1 / 2) * ∫ ω, |X ω| ^ 3 ∂P) +
          α ^ 2 * G₂ * ((1 / 2) * ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω| ^ 3) ω ∂P)) +
        (α ^ 2 * L₂ * ((∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P) +
          α ^ 2 * G₂ * ((∫ ω, X ω ^ 2 ∂P) *
            ∫ ω, {ω | R < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P)) :=
        add_le_add hterm1 hterm2
    _ = _ := by ring

/-- **Global first-order Stein bound** (special case `L₂ = G₂`, with factor `2` absorbed by
dropping the indicator via `0 ≤ indicator ≤ f`). -/
theorem abs_integral_mul_sub_var_mul_integral_deriv_global_le [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX3 : MemLp X 3 P) (hX0 : ∫ ω, X ω ∂P = 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {G₂ : ℝ} (hG₂ : 0 ≤ G₂)
    (hglob : ∀ t : ℝ, |iteratedDeriv 2 h t| ≤ G₂) (α : ℝ) :
    |∫ ω, X ω * h (α * X ω) ∂P - α * (∫ ω, X ω ^ 2 ∂P) * ∫ ω, deriv h (α * X ω) ∂P| ≤
      2 * α ^ 2 * G₂ * ((1 / 2) * ∫ ω, |X ω| ^ 3 ∂P + (∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P) := by
  have hloc := abs_integral_mul_sub_var_mul_integral_deriv_local_le hX_meas hX3 hX0 hh
    (R := 1) hG₂ hG₂ (fun t _ ↦ hglob t) hglob α
  have hS_meas : MeasurableSet {ω : Ω | (1 : ℝ) < |α * X ω|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_const.mul hX_meas))
  have hint1 : Integrable (fun ω ↦ |X ω|) P :=
    ((hX3.mono_exponent (by norm_num)).integrable le_rfl).norm
  have hint3 : Integrable (fun ω ↦ |X ω| ^ 3) P := by
    simpa [Real.norm_eq_abs] using hX3.integrable_norm_pow (by norm_num)
  have hle1 : ∫ ω, {ω | (1 : ℝ) < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P ≤
      ∫ ω, |X ω| ∂P :=
    integral_mono (hint1.indicator hS_meas) hint1 fun ω ↦
      Set.indicator_le_self' (fun _ _ ↦ abs_nonneg _) ω
  have hle3 : ∫ ω, {ω | (1 : ℝ) < |α * X ω|}.indicator (fun ω ↦ |X ω| ^ 3) ω ∂P ≤
      ∫ ω, |X ω| ^ 3 ∂P :=
    integral_mono (hint3.indicator hS_meas) hint3 fun ω ↦
      Set.indicator_le_self' (fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) ω
  have hvar_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hαG : 0 ≤ α ^ 2 * G₂ := by positivity
  have hsum : (1 / 2) * ∫ ω, {ω | (1 : ℝ) < |α * X ω|}.indicator (fun ω ↦ |X ω| ^ 3) ω ∂P +
      (∫ ω, X ω ^ 2 ∂P) * ∫ ω, {ω | (1 : ℝ) < |α * X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P ≤
      (1 / 2) * ∫ ω, |X ω| ^ 3 ∂P + (∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P := by
    linarith [mul_le_mul_of_nonneg_left hle1 hvar_nn]
  refine hloc.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hsum hαG
  linarith

end LocalStein

/-! ### Section 5: Independence helpers and subexponential tail closure -/

section IndependenceAndTails

/-- **Three-variable independence reassociation:** if `(X, Y)` is independent of `Z` and `X` is
independent of `Y`, then `X` is independent of `(Y, Z)`. -/
theorem IndepFun.indepFun_prod_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXY_Z : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) (hXY : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  have hYZ : IndepFun Y Z P := by
    simpa [Function.comp_def] using hXY_Z.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable]
  have h1 : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
      ((P.map X).prod (P.map Y)).prod (P.map Z) := by
    rw [hXY_Z.map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  have h2 : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
    hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable
  have h3 : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) =
      (P.map (fun ω ↦ ((X ω, Y ω), Z ω))).map (MeasurableEquiv.prodAssoc) := by
    rw [Measure.map_map (MeasurableEquiv.prodAssoc).measurable ((hX.prodMk hY).prodMk hZ)]
    rfl
  rw [h3, h1, h2]
  exact Measure.prodAssoc_prod

/-- **Product-space pairing of independent families:** if `f` is `iIndepFun` under `μ` and `g` is
`iIndepFun` under `ν`, then `(f i ω.1, g i ω.2)` is `iIndepFun` under `μ.prod ν`. -/
theorem iIndepFun_prod_pair {ι Ω₁ Ω₂ : Type*} [Finite ι]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω₁ → α i} {g : ∀ i, Ω₂ → β i}
    (hf_ind : iIndepFun f μ) (hg_ind : iIndepFun g ν)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ (f i ω.1, g i ω.2)) (μ.prod ν) := by
  cases nonempty_fintype ι
  have hfg_meas : ∀ i, Measurable (fun ω : Ω₁ × Ω₂ ↦ (f i ω.1, g i ω.2)) := fun i ↦
    ((hf i).comp measurable_fst).prodMk ((hg i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hfg_meas i).aemeasurable)]
  let C : ∀ i : ι, Set (Set (α i × β i)) := fun i ↦
    Set.image2 (· ×ˢ ·) {A : Set (α i) | MeasurableSet A} {B : Set (β i) | MeasurableSet B}
  have hC_gen : ∀ i, MeasurableSpace.generateFrom (C i) = Prod.instMeasurableSpace := by
    intro i
    exact generateFrom_prod (α := α i) (β := β i)
  have hC_pi : ∀ i, IsPiSystem (C i) := fun i ↦
    IsPiSystem.prod (fun _ h1 _ h2 _ ↦ h1.inter h2) (fun _ h1 _ h2 _ ↦ h1.inter h2)
  have hC_span : ∀ i, ((μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ (f i ω.1, g i ω.2))).FiniteSpanningSetsIn
      (C i) := fun i ↦
    { set := fun _ ↦ Set.univ
      set_mem := fun _ ↦
        ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
      finite := fun _ ↦ measure_lt_top _ _
      spanning := Set.iUnion_const _ }
  symm
  refine Measure.pi_eq_generateFrom hC_gen hC_pi hC_span fun s hs ↦ ?_
  choose A hA B hB hs_eq using hs
  have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦ by
    rw [← hs_eq i]; exact (hA i).prod (hB i)
  rw [Measure.map_apply (measurable_pi_iff.mpr hfg_meas) (MeasurableSet.univ_pi hs_meas)]
  have hpre : (fun (ω : Ω₁ × Ω₂) i ↦ (f i ω.1, g i ω.2)) ⁻¹' Set.univ.pi s =
      (⋂ i : ι, f i ⁻¹' A i) ×ˢ (⋂ i : ι, g i ⁻¹' B i) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨fun i ↦ by have hi := h i; rw [← hs_eq i] at hi; exact hi.1,
             fun i ↦ by have hi := h i; rw [← hs_eq i] at hi; exact hi.2⟩
    · intro ⟨h1, h2⟩ i
      rw [← hs_eq i]; exact ⟨h1 i, h2 i⟩
  rw [hpre, Measure.prod_prod]
  have hf_prod : μ (⋂ i : ι, f i ⁻¹' A i) = ∏ i : ι, μ (f i ⁻¹' A i) := by
    have h := hf_ind.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun i _ ↦ hA i)
    simpa using h
  have hg_prod : ν (⋂ i : ι, g i ⁻¹' B i) = ∏ i : ι, ν (g i ⁻¹' B i) := by
    have h := hg_ind.measure_inter_preimage_eq_mul Finset.univ (sets := B) (fun i _ ↦ hB i)
    simpa using h
  rw [hf_prod, hg_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (hfg_meas i) (hs_meas i)]
  have hpre_i : (fun ω : Ω₁ × Ω₂ ↦ (f i ω.1, g i ω.2)) ⁻¹' s i =
      (f i ⁻¹' A i) ×ˢ (g i ⁻¹' B i) := by
    ext ⟨ω₁, ω₂⟩; simp [← hs_eq i]
  rw [hpre_i, Measure.prod_prod]

/-- Pullback of `HasSubexpTail` along `Prod.fst` to a product probability space. -/
theorem HasSubexpTail.comp_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure ν]
    {X : Ω₁ → ℂ} {ϑ B : ℝ} (h : HasSubexpTail X μ ϑ B) :
    HasSubexpTail (fun ω : Ω₁ × Ω₂ ↦ X ω.1) (μ.prod ν) ϑ B := by
  obtain ⟨hϑ, hB, htail⟩ := (hasSubexpTail_def X μ ϑ B).mp h
  rw [hasSubexpTail_def]
  refine ⟨hϑ, hB, fun t ht ↦ ?_⟩
  have hset : {ω : Ω₁ × Ω₂ | t ≤ ‖X ω.1‖} = {ω₁ : Ω₁ | t ≤ ‖X ω₁‖} ×ˢ Set.univ := by
    ext ⟨ω₁, ω₂⟩; simp
  rw [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  exact htail t ht

/-- Pullback of `HasSubexpTail` along `Prod.snd` to a product probability space. -/
theorem HasSubexpTail.comp_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [SFinite ν]
    {Y : Ω₂ → ℂ} {ϑ B : ℝ} (h : HasSubexpTail Y ν ϑ B) :
    HasSubexpTail (fun ω : Ω₁ × Ω₂ ↦ Y ω.2) (μ.prod ν) ϑ B := by
  obtain ⟨hϑ, hB, htail⟩ := (hasSubexpTail_def Y ν ϑ B).mp h
  rw [hasSubexpTail_def]
  refine ⟨hϑ, hB, fun t ht ↦ ?_⟩
  have hset : {ω : Ω₁ × Ω₂ | t ≤ ‖Y ω.2‖} = Set.univ ×ˢ {ω₂ : Ω₂ | t ≤ ‖Y ω₂‖} := by
    ext ⟨ω₁, ω₂⟩; simp
  rw [hset, measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
  exact htail t ht

/-- Scaling a subexponential random variable by a scalar `c` with `‖c‖ ≤ C` (`1 ≤ C`) preserves
`HasSubexpTail` with exponent `ϑ / 2` and prefactor `max B (exp (C ^ ϑ))`. -/
theorem HasSubexpTail.const_mul_of_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {ϑ B C : ℝ}
    (h : HasSubexpTail X P ϑ B) (hC : 1 ≤ C) {c : ℂ} (hc : ‖c‖ ≤ C) :
    HasSubexpTail (fun ω ↦ c * X ω) P (ϑ / 2) (max B (Real.exp (C ^ ϑ))) := by
  obtain ⟨hϑ, hB, htail⟩ := (hasSubexpTail_def X P ϑ B).mp h
  rw [hasSubexpTail_def]
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨by positivity, lt_of_lt_of_le hB (le_max_left _ _), fun t ht ↦ ?_⟩
  by_cases ht_small : t ≤ C ^ 2
  · have hrpow : t ^ (ϑ / 2) ≤ C ^ ϑ := by
      calc t ^ (ϑ / 2) ≤ (C ^ 2) ^ (ϑ / 2) :=
            Real.rpow_le_rpow ht ht_small (by positivity)
        _ = C ^ ϑ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]
            congr 1; push_cast; ring
    calc P.real {ω | t ≤ ‖c * X ω‖}
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = Real.exp (C ^ ϑ) * Real.exp (-(C ^ ϑ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; simp [measureReal_def]
      _ ≤ max B (Real.exp (C ^ ϑ)) * Real.exp (-(t ^ (ϑ / 2))) :=
          mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg hrpow))
            (Real.exp_pos _).le (le_trans hB.le (le_max_left _ _))
  · push Not at ht_small
    have hsub : {ω : Ω | t ≤ ‖c * X ω‖} ⊆ {ω : Ω | t / C ≤ ‖X ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, norm_mul] at hω ⊢
      rw [div_le_iff₀ hC_pos]
      exact hω.trans ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hexp : t ^ (ϑ / 2) ≤ (t / C) ^ ϑ := by
      have ht_pos : 0 < t := lt_trans (by positivity) ht_small
      have hge1 : 1 ≤ t / C ^ 2 := (one_le_div (by positivity)).mpr ht_small.le
      calc t ^ (ϑ / 2) = t ^ (ϑ / 2) * 1 := (mul_one _).symm
        _ ≤ t ^ (ϑ / 2) * (t / C ^ 2) ^ (ϑ / 2) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hge1 (by positivity)) (by positivity)
        _ = (t * (t / C ^ 2)) ^ (ϑ / 2) :=
            (Real.mul_rpow ht_pos.le (by positivity)).symm
        _ = ((t / C) ^ (2 : ℕ)) ^ (ϑ / 2) := by congr 1; ring
        _ = (t / C) ^ ϑ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
    calc P.real {ω | t ≤ ‖c * X ω‖}
        ≤ P.real {ω | t / C ≤ ‖X ω‖} := measureReal_mono hsub
      _ ≤ B * Real.exp (-((t / C) ^ ϑ)) := htail (t / C) (by positivity)
      _ ≤ max B (Real.exp (C ^ ϑ)) * Real.exp (-(t ^ (ϑ / 2))) :=
          mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg hexp))
            (Real.exp_pos _).le (le_trans hB.le (le_max_left _ _))

/-- Sum of two subexponential random variables weighted by unit-bounded scalars `‖a‖, ‖b‖ ≤ 1`
satisfies `HasSubexpTail` with exponent `min ϑ₁ ϑ₂ / 2` and prefactor
`max (B₁ + B₂) (exp (4 ^ (min ϑ₁ ϑ₂ / 2)))`. -/
theorem HasSubexpTail.add_smul_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ} {ϑ₁ B₁ ϑ₂ B₂ : ℝ}
    (hX : HasSubexpTail X P ϑ₁ B₁) (hY : HasSubexpTail Y P ϑ₂ B₂)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    HasSubexpTail (fun ω ↦ a * X ω + b * Y ω) P (min ϑ₁ ϑ₂ / 2)
      (max (B₁ + B₂) (Real.exp (4 ^ (min ϑ₁ ϑ₂ / 2)))) := by
  obtain ⟨hϑ₁, hB₁, htail₁⟩ := (hasSubexpTail_def X P ϑ₁ B₁).mp hX
  obtain ⟨hϑ₂, hB₂, htail₂⟩ := (hasSubexpTail_def Y P ϑ₂ B₂).mp hY
  rw [hasSubexpTail_def]
  set ϑ₀ := min ϑ₁ ϑ₂
  have hϑ₀ : 0 < ϑ₀ := lt_min hϑ₁ hϑ₂
  have hB12 : 0 < B₁ + B₂ := add_pos hB₁ hB₂
  refine ⟨by positivity, lt_of_lt_of_le hB12 (le_max_left _ _), fun t ht ↦ ?_⟩
  by_cases ht4 : t ≤ 4
  · have hrpow : t ^ (ϑ₀ / 2) ≤ 4 ^ (ϑ₀ / 2) :=
      Real.rpow_le_rpow ht ht4 (by positivity)
    calc P.real {ω | t ≤ ‖a * X ω + b * Y ω‖}
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = Real.exp (4 ^ (ϑ₀ / 2)) * Real.exp (-(4 ^ (ϑ₀ / 2))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; simp [measureReal_def]
      _ ≤ max (B₁ + B₂) (Real.exp (4 ^ (ϑ₀ / 2))) * Real.exp (-(t ^ (ϑ₀ / 2))) :=
          mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg hrpow))
            (Real.exp_pos _).le (le_trans hB12.le (le_max_left _ _))
  · push Not at ht4
    have hsub : {ω : Ω | t ≤ ‖a * X ω + b * Y ω‖} ⊆
        {ω : Ω | t / 2 ≤ ‖X ω‖} ∪ {ω : Ω | t / 2 ≤ ‖Y ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hnot
      push Not at hnot
      have h1 : ‖a * X ω‖ < t / 2 := by
        rw [norm_mul]
        calc ‖a‖ * ‖X ω‖ ≤ 1 * ‖X ω‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
          _ = ‖X ω‖ := one_mul _
          _ < t / 2 := hnot.1
      have h2 : ‖b * Y ω‖ < t / 2 := by
        rw [norm_mul]
        calc ‖b‖ * ‖Y ω‖ ≤ 1 * ‖Y ω‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ = ‖Y ω‖ := one_mul _
          _ < t / 2 := hnot.2
      linarith [norm_add_le (a * X ω) (b * Y ω)]
    have hhalf_ge1 : 1 ≤ t / 2 := by linarith
    have hexp₀ : t ^ (ϑ₀ / 2) ≤ (t / 2) ^ ϑ₀ := by
      have hge1 : 1 ≤ t / 4 := by linarith
      calc t ^ (ϑ₀ / 2) = t ^ (ϑ₀ / 2) * 1 := (mul_one _).symm
        _ ≤ t ^ (ϑ₀ / 2) * (t / 4) ^ (ϑ₀ / 2) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hge1 (by positivity)) (by positivity)
        _ = (t * (t / 4)) ^ (ϑ₀ / 2) := (Real.mul_rpow (by linarith) (by linarith)).symm
        _ = ((t / 2) ^ (2 : ℕ)) ^ (ϑ₀ / 2) := by congr 1; ring
        _ = (t / 2) ^ ϑ₀ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1; push_cast; ring
    have hexp1 : t ^ (ϑ₀ / 2) ≤ (t / 2) ^ ϑ₁ :=
      hexp₀.trans (Real.rpow_le_rpow_of_exponent_le hhalf_ge1 (min_le_left _ _))
    have hexp2 : t ^ (ϑ₀ / 2) ≤ (t / 2) ^ ϑ₂ :=
      hexp₀.trans (Real.rpow_le_rpow_of_exponent_le hhalf_ge1 (min_le_right _ _))
    calc P.real {ω | t ≤ ‖a * X ω + b * Y ω‖}
        ≤ P.real {ω | t / 2 ≤ ‖X ω‖} + P.real {ω | t / 2 ≤ ‖Y ω‖} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ B₁ * Real.exp (-((t / 2) ^ ϑ₁)) + B₂ * Real.exp (-((t / 2) ^ ϑ₂)) :=
          add_le_add (htail₁ (t / 2) (by linarith)) (htail₂ (t / 2) (by linarith))
      _ ≤ B₁ * Real.exp (-(t ^ (ϑ₀ / 2))) + B₂ * Real.exp (-(t ^ (ϑ₀ / 2))) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp1)) hB₁.le)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp2)) hB₂.le)
      _ = (B₁ + B₂) * Real.exp (-(t ^ (ϑ₀ / 2))) := by ring
      _ ≤ max (B₁ + B₂) (Real.exp (4 ^ (ϑ₀ / 2))) * Real.exp (-(t ^ (ϑ₀ / 2))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end IndependenceAndTails

end ProbabilityTheory

end
