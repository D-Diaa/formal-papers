module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeRowTail

/-!
# Sharp Deterministic Minor Bounds and Weak Local Semicircle Law

This module proves the deterministic minor resolvent bounds and weak local semicircle law on the
canonical 2D spectral grid `eGrid N × etaSeq N`, extending continuously to all spectral parameters
with `|z.re| ≤ N` and `N^{-4/5} ≤ z.im ≤ 10`:

1. **Sharp minor entry bounds** (`minorRes_bounds_of_isLdiGood`): given `IsLdiGood N x z (K + 1) t`
   and `‖m_A - m_sc‖ ≤ Λ`, every minor `|T| ≤ K` satisfies `(2/3) ‖m_sc‖ ≤ ‖G^{(T)}_{ii}‖`
   and the sharp off-diagonal bound without fourth-root loss.
2. **Deterministic vertical weak local law** (`weakLocalLaw_vertical_det`) and **canonical 2D
   spectral grid** (`eGrid`, `etaSeq`, `IsGridLdiGood`, `measureReal_not_isGridLdiGood_le`,
   `weakLocalLaw_on_grid`, `weak_local_semicircle_law_real_wigner`).

## Main declarations

* `ProbabilityTheory.norm_resolventTransform_semicircleReal_sq_mul_im_le`,
  `ProbabilityTheory.norm_minorRes_trace_sub_empty_le`,
  `ProbabilityTheory.minorRes_bounds_of_isLdiGood`: deterministic minor bounds on `IsLdiGood`.
* `ProbabilityTheory.weakLocalLaw_vertical_det`, `ProbabilityTheory.eGrid`,
  `ProbabilityTheory.etaSeq`, `ProbabilityTheory.IsGridLdiGood`,
  `ProbabilityTheory.measureReal_not_isGridLdiGood_le`,
  `ProbabilityTheory.weakLocalLaw_on_grid`,
  `ProbabilityTheory.weak_local_semicircle_law_real_wigner`: 2D-grid and continuous weak local law.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Deterministic Minor Bounds and Vertical Weak Local Law -/

section DeterministicWeakLaw

/-- For `0 < z.im ≤ 10`, `‖m_sc(z)‖^2 * z.im ≤ 125 * Im m_sc(z)`. -/
theorem norm_resolventTransform_semicircleReal_sq_mul_im_le {z : ℂ} (hz : 0 < z.im)
    (hη : z.im ≤ 10) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 * z.im ≤
      125 * (resolventTransform (semicircleReal 0 1) z).im := by
  by_cases hE : |z.re| ≤ 3
  · have him := div_le_im_resolventTransform_semicircleReal hE hz hη
    have hm1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
    have hsq : ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (resolventTransform (semicircleReal 0 1) z)]
    have h125 : ((3 : ℝ) + 2) ^ 2 + 10 ^ 2 = 125 := by norm_num
    rw [h125] at him
    nlinarith
  · push Not at hE
    have him := div_le_im_resolventTransform_semicircleReal (le_refl |z.re|) hz hη
    have hm_le := norm_resolventTransform_semicircleReal_le_inv_sub_one hz (by linarith)
    have hden_pos : 0 < (|z.re| + 2) ^ 2 + 10 ^ 2 := by positivity
    have hsub_pos : 0 < |z.re| - 1 := by linarith
    have hsq : ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 ≤ ((|z.re| - 1)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hm_le 2
    have hpoly : (|z.re| + 2) ^ 2 + 10 ^ 2 ≤ 125 * (|z.re| - 1) ^ 2 := by nlinarith
    have hmul : ((|z.re| - 1)⁻¹) ^ 2 * z.im ≤ 125 * (z.im / ((|z.re| + 2) ^ 2 + 10 ^ 2)) := by
      rw [inv_pow, div_eq_mul_inv, mul_comm ((|z.re| - 1) ^ 2)⁻¹ z.im]
      have h1 : ((|z.re| - 1) ^ 2)⁻¹ ≤ 125 * ((|z.re| + 2) ^ 2 + 10 ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hsub_pos) hden_pos]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hz.le]
    nlinarith [mul_le_mul_of_nonneg_right hsq hz.le]

/-- Subadditivity of `Real.sqrt` on nonnegative reals. -/
private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Telescoping trace-difference bound for minor resolvents:
`‖(A - z • 1)⁻¹.trace - ∑ j, jMinRes A S z j j‖ ≤ S.card / z.im`. -/
theorem norm_minorRes_trace_sub_empty_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (S : Finset n) :
    ‖(A - z • 1)⁻¹.trace - ∑ j : n, Matrix.jMinRes A S z j j‖ ≤ (S.card : ℝ) / z.im := by
  induction S using Finset.induction_on with
  | empty =>
    have htr : (A - z • 1)⁻¹.trace = ∑ j : n, Matrix.jMinRes A ∅ z j j := by
      simp [Matrix.trace, Matrix.jMinRes_empty]
    rw [htr, sub_self, norm_zero, Finset.card_empty, Nat.cast_zero, zero_div]
  | insert a S ha ih =>
    have hstep := hA.norm_minorRes_trace_sub_insert_le (T := S) hz ha
    have hsplit : (A - z • 1)⁻¹.trace - ∑ j : n, Matrix.jMinRes A (insert a S) z j j =
        ((A - z • 1)⁻¹.trace - ∑ j : n, Matrix.jMinRes A S z j j) +
          ((∑ j : n, Matrix.jMinRes A S z j j) -
            ∑ j : n, Matrix.jMinRes A (insert a S) z j j) := by ring
    rw [hsplit, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_div, one_div]
    exact (norm_add_le _ _).trans (add_le_add ih hstep)

/-- Helper: diagonal inverse error and diagonal resolvent bounds on `IsLdiGood`. -/
private lemma minorRes_diag_bounds_of_isLdiGood {N : ℕ} (hN : 1 ≤ N)
    {x : UpperTri N → ℝ} {z : ℂ} (hz : 0 < z.im) {K : ℕ} {t Λ : ℝ}
    (ht : 1 ≤ t) (hΛ_nn : 0 ≤ Λ) (hldi : IsLdiGood N x z K t)
    (hm_close : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤ Λ)
    (hsmall : Λ + t / Real.sqrt N +
        t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ) / ((N : ℝ) * z.im)) +
        2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im) ≤ 1 / 2)
    {T : Finset (Fin N)} (hT : T.card ≤ K) {i : Fin N} (hi : i ∉ T) :
    let m := resolventTransform (semicircleReal 0 1) z
    let G := Matrix.jMinRes (symmMatrixOfUpper N x) T z i i
    (2 / 3 : ℝ) * ‖m‖ ≤ ‖G‖ ∧ ‖G‖ ≤ 2 * ‖m‖ ∧
      ‖G - m‖ ≤ 2 * ‖m‖ ^ 2 * (Λ + t / Real.sqrt N +
        t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
        2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im)) := by
  intro m G
  rw [isLdiGood_def] at hldi
  have hA := isHermitian_symmMatrixOfUpper N x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
  have hm_inv_gt : 1 < ‖m⁻¹‖ := by
    rw [inv_resolventTransform_semicircleReal_zero_one hz, norm_neg]
    exact one_lt_norm_add_resolventTransform_semicircleReal hz
  have hG_ne : G ≠ 0 := hA.jMinRes_diag_ne_zero hz.ne' hi
  let mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
  let mTi : ℂ := ((N : ℂ)⁻¹) *
    ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a
  have hinv_diff : G⁻¹ - m⁻¹ =
      symmMatrixOfUpper N x i i - schurQuadFluct N x T z i + (m - mA) + (mA - mTi) := by
    have h1 := hA.inv_minorRes_diag_eq (T := T) hz.ne' hi
    have h2 := inv_resolventTransform_semicircleReal_zero_one hz
    rw [schurQuadFluct_def]
    dsimp only [G, m, mTi] at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hH_le : ‖symmMatrixOfUpper N x i i‖ ≤ t / Real.sqrt N := by
    rw [symmMatrixOfUpper_def, Complex.norm_real, Real.norm_eq_abs]
    exact hldi.1 i
  have htr_le : ‖mA - mTi‖ ≤ (K + 1 : ℝ) / ((N : ℝ) * z.im) := by
    have h1 := norm_minorRes_trace_sub_empty_le hA hz (insert i T)
    have hcard : ((insert i T).card : ℝ) ≤ (K + 1 : ℝ) := by
      rw [Finset.card_insert_of_notMem hi]; exact_mod_cast Nat.succ_le_succ hT
    have heq : mA - mTi = ((N : ℂ)⁻¹) *
        (((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a) := by
      dsimp only [mA, mTi]; ring
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_inv]
    calc (N : ℝ)⁻¹ * ‖((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
            ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a‖
        ≤ (N : ℝ)⁻¹ * (((insert i T).card : ℝ) / z.im) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ((K + 1 : ℝ) / z.im) := by gcongr
      _ = (K + 1 : ℝ) * ((N : ℝ)⁻¹ * z.im⁻¹) := by ring
  have him_Ti_le : mTi.im ≤ m.im + Λ + (K + 1 : ℝ) / ((N : ℝ) * z.im) := by
    have hdiff_im : mTi.im - m.im ≤ ‖mTi - m‖ :=
      (le_abs_self _).trans (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (mTi - m))
    have htri : ‖mTi - m‖ ≤ ‖mA - mTi‖ + ‖mA - m‖ := by
      have : mTi - m = (mA - m) - (mA - mTi) := by ring
      rw [this]; linarith [norm_sub_le (mA - m) (mA - mTi)]
    linarith
  have hmTi_im_eq : mTi.im = (N : ℝ)⁻¹ *
      ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im := by
    dsimp only [mTi]
    have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
  have hW_le : ‖schurQuadFluct N x T z i‖ ≤
      t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) + t * (K + 1 : ℝ) / ((N : ℝ) * z.im) := by
    have h0 := hldi.2.2 T hT i hi
    rw [← hmTi_im_eq] at h0
    have hden_pos : 0 < (N : ℝ) * z.im := by positivity
    have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
    have h1 : mTi.im / ((N : ℝ) * z.im) ≤
        (m.im + Λ) / ((N : ℝ) * z.im) + ((K + 1 : ℝ) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right him_Ti_le hden_pos.le
    have hsqrt : Real.sqrt (mTi.im / ((N : ℝ) * z.im)) ≤
        Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
          Real.sqrt ((K + 1 : ℝ) / ((N : ℝ) * z.im) ^ 2) := by
      have hsq : ((K + 1 : ℝ) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) =
          (K + 1 : ℝ) / ((N : ℝ) * z.im) ^ 2 := by ring
      rw [hsq] at h1
      exact (Real.sqrt_le_sqrt h1).trans (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
    have hK_le : Real.sqrt ((K + 1 : ℝ) / ((N : ℝ) * z.im) ^ 2) ≤
        (K + 1 : ℝ) / ((N : ℝ) * z.im) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hden_pos.le]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      have hK1 : (1 : ℝ) ≤ (K + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (K + 1 : ℝ)),
        Real.sqrt_nonneg (K + 1 : ℝ)]
    have h2 : t * Real.sqrt (mTi.im / ((N : ℝ) * z.im)) ≤
        t * (Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) + (K + 1 : ℝ) / ((N : ℝ) * z.im)) :=
      mul_le_mul_of_nonneg_left (hsqrt.trans (add_le_add_right hK_le _)) (by linarith)
    linarith [h0, h2, show t * (Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
        (K + 1 : ℝ) / ((N : ℝ) * z.im)) =
      t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) + t * (K + 1 : ℝ) / ((N : ℝ) * z.im) by ring]
  set E : ℝ := Λ + t / Real.sqrt N +
      t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im)
  have hinv_le : ‖G⁻¹ - m⁻¹‖ ≤ E := by
    rw [hinv_diff]
    have htri : ‖symmMatrixOfUpper N x i i - schurQuadFluct N x T z i + (m - mA) + (mA - mTi)‖ ≤
        ‖symmMatrixOfUpper N x i i‖ + ‖schurQuadFluct N x T z i‖ + ‖mA - m‖ + ‖mA - mTi‖ := by
      have h1 := norm_add_le (symmMatrixOfUpper N x i i - schurQuadFluct N x T z i + (m - mA))
        (mA - mTi)
      have h2 := norm_add_le (symmMatrixOfUpper N x i i - schurQuadFluct N x T z i) (m - mA)
      have h3 := norm_sub_le (symmMatrixOfUpper N x i i) (schurQuadFluct N x T z i)
      rw [norm_sub_rev m mA] at h2
      linarith
    have ht_K : (K + 1 : ℝ) / ((N : ℝ) * z.im) ≤ t * (K + 1 : ℝ) / ((N : ℝ) * z.im) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    dsimp only [E]
    linarith [show t * (K + 1 : ℝ) / ((N : ℝ) * z.im) + t * (K + 1 : ℝ) / ((N : ℝ) * z.im) =
      2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im) by ring]
  have hinv_low : ‖m⁻¹‖ / 2 ≤ ‖G⁻¹‖ := by
    have hrev := norm_sub_norm_le (m⁻¹) (G⁻¹)
    rw [norm_sub_rev] at hrev
    linarith
  have hinv_up : ‖G⁻¹‖ ≤ (3 / 2 : ℝ) * ‖m⁻¹‖ := by
    have htri : ‖G⁻¹‖ ≤ ‖m⁻¹‖ + ‖G⁻¹ - m⁻¹‖ :=
      calc ‖G⁻¹‖ = ‖m⁻¹ + (G⁻¹ - m⁻¹)‖ := by congr 1; ring
        _ ≤ ‖m⁻¹‖ + ‖G⁻¹ - m⁻¹‖ := norm_add_le _ _
    linarith
  have hG_up : ‖G‖ ≤ 2 * ‖m‖ := by
    have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG_ne
    rw [norm_inv, norm_inv] at hinv_low
    have h1 : (2 * ‖m‖)⁻¹ ≤ ‖G‖⁻¹ := by
      rw [mul_inv]; linarith
    exact (inv_le_inv₀ (by positivity) hG_pos).mp h1
  have hG_low : (2 / 3 : ℝ) * ‖m‖ ≤ ‖G‖ := by
    have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG_ne
    rw [norm_inv, norm_inv] at hinv_up
    have h1 : ‖G‖⁻¹ ≤ ((2 / 3 : ℝ) * ‖m‖)⁻¹ := by
      rw [mul_inv]
      have h32 : ((2 / 3 : ℝ))⁻¹ = 3 / 2 := by norm_num
      rw [h32]; linarith
    exact (inv_le_inv₀ hG_pos (by positivity)).mp h1
  have hdiff_G : ‖G - m‖ ≤ 2 * ‖m‖ ^ 2 * E := by
    have halg : G - m = -(G * m * (G⁻¹ - m⁻¹)) := by
      field_simp [hG_ne, hm_ne]; ring
    rw [halg, norm_neg, norm_mul, norm_mul]
    have h1 : ‖G‖ * ‖m‖ * ‖G⁻¹ - m⁻¹‖ ≤ (2 * ‖m‖) * ‖m‖ * E := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hG_up (norm_nonneg _)) hinv_le
        (norm_nonneg _) (by positivity)
    linarith [show (2 * ‖m‖) * ‖m‖ * E = 2 * ‖m‖ ^ 2 * E by ring]
  exact ⟨hG_low, hG_up, hdiff_G⟩

/-- **Sharp deterministic minor entry bounds on `IsLdiGood`**: assuming `IsLdiGood N x z (K + 1) t`,
`0 < z.im ≤ 10`, `‖m_A - m_sc‖ ≤ Λ`, and the smallness hypothesis, every minor `|T| ≤ K` satisfies:
1. `(2/3) ‖m_sc‖ ≤ ‖G^{(T)}_{ii}‖ ≤ 2 ‖m_sc‖` and sharp diagonal difference bound,
2. `‖G^{(T)}_{ik}‖ ≤ 46 t ‖m_sc‖ (√((Im m_sc + Λ)/(N η)) + (t + √(K + 2))/(N η))`. -/
theorem minorRes_bounds_of_isLdiGood {N : ℕ} (hN : 1 ≤ N)
    {x : UpperTri N → ℝ} {z : ℂ} (hz : 0 < z.im) (hη : z.im ≤ 10) {K : ℕ} {t Λ : ℝ}
    (ht : 1 ≤ t) (hΛ_nn : 0 ≤ Λ) (hldi : IsLdiGood N x z (K + 1) t)
    (hm_close : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤ Λ)
    (hsmall : Λ + t / Real.sqrt N +
        t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ) / ((N : ℝ) * z.im)) +
        2 * t * (K + 2 : ℝ) / ((N : ℝ) * z.im) ≤ 1 / 2)
    {T : Finset (Fin N)} (hT : T.card ≤ K) :
    let m := resolventTransform (semicircleReal 0 1) z
    (∀ i : Fin N, i ∉ T →
      (2 / 3 : ℝ) * ‖m‖ ≤ ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖ ∧
      ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖ ≤ 2 * ‖m‖ ∧
      ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i - m‖ ≤ 2 * ‖m‖ ^ 2 *
        (Λ + t / Real.sqrt N + t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
          2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im))) ∧
    (∀ i : Fin N, i ∉ T → ∀ k : Fin N, k ∉ insert i T →
      ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i k‖ ≤
        46 * t * ‖m‖ *
          (Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
            (t + Real.sqrt (K + 2 : ℝ)) / ((N : ℝ) * z.im))) := by
  intro m
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  have hA := isHermitian_symmMatrixOfUpper N x
  have hsmall_K1 : Λ + t / Real.sqrt N +
      t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      2 * t * (((K + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) * z.im) ≤ 1 / 2 := by
    have hK2 : ((K + 1 : ℕ) : ℝ) + 1 = (K + 2 : ℝ) := by push_cast; ring
    rw [hK2]; exact hsmall
  have hsmall_K : Λ + t / Real.sqrt N +
      t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im) ≤ 1 / 2 := by
    have hstep : 2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im) ≤
        2 * t * (K + 2 : ℝ) / ((N : ℝ) * z.im) := by
      refine div_le_div_of_nonneg_right ?_ hden_pos.le; linarith
    linarith
  have hldi_un := hldi
  rw [isLdiGood_def] at hldi_un
  have hldi_K : IsLdiGood N x z K t := by
    rw [isLdiGood_def]
    exact ⟨hldi_un.1, fun S hS ↦ hldi_un.2.1 S (by omega), fun S hS ↦ hldi_un.2.2 S (by omega)⟩
  have hdiag : ∀ i : Fin N, i ∉ T →
      (2 / 3 : ℝ) * ‖m‖ ≤ ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖ ∧
      ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖ ≤ 2 * ‖m‖ ∧
      ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i - m‖ ≤ 2 * ‖m‖ ^ 2 *
        (Λ + t / Real.sqrt N + t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
          2 * t * (K + 1 : ℝ) / ((N : ℝ) * z.im)) :=
    fun i hi ↦ minorRes_diag_bounds_of_isLdiGood hN hz ht hΛ_nn hldi_K hm_close hsmall_K hT hi
  refine ⟨hdiag, fun i hi k hk ↦ ?_⟩
  have hT1 : (insert i T).card ≤ K + 1 := by
    rw [Finset.card_insert_of_notMem hi]; omega
  have hGii_le : ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖ ≤ 2 * ‖m‖ := (hdiag i hi).2.1
  have hGkk_le : ‖Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k‖ ≤ 2 * ‖m‖ :=
    (minorRes_diag_bounds_of_isLdiGood hN hz ht hΛ_nn hldi hm_close hsmall_K1 hT1 hk).2.1
  set Gkk : ℂ := Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k
  have hGkk_ne : Gkk ≠ 0 := hA.jMinRes_diag_ne_zero hz.ne' hk
  have him_Gkk_eq : Gkk.im = ‖Gkk‖ ^ 2 * (-Gkk⁻¹).im := by
    have hnormSq : Complex.normSq Gkk = ‖Gkk‖ ^ 2 := Complex.normSq_eq_norm_sq Gkk
    have hne : ‖Gkk‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hGkk_ne) 2).ne'
    simp only [Complex.neg_im, Complex.inv_im, hnormSq]
    field_simp [hne]
  let mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
  let mTki : ℂ := ((N : ℂ)⁻¹) *
    ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert k (insert i T)) z a a
  have hneg_inv_im : (-Gkk⁻¹).im =
      z.im + mTki.im + (schurQuadFluct N x (insert i T) z k).im := by
    have hsch := hA.inv_minorRes_diag_eq (T := insert i T) hz.ne' hk
    have hHkk_im : (symmMatrixOfUpper N x k k).im = 0 := by
      rw [symmMatrixOfUpper_def]; exact Complex.ofReal_im _
    have h1 : -Gkk⁻¹ =
        -symmMatrixOfUpper N x k k + z + mTki + schurQuadFluct N x (insert i T) z k := by
      rw [schurQuadFluct_def]
      dsimp only [Gkk, mTki] at hsch ⊢
      rw [hsch]; ring
    rw [h1]
    simp [hHkk_im]
  have htr_le : ‖mA - mTki‖ ≤ (K + 2 : ℝ) / ((N : ℝ) * z.im) := by
    have h1 := norm_minorRes_trace_sub_empty_le hA hz (insert k (insert i T))
    have hcard : ((insert k (insert i T)).card : ℝ) ≤ (K + 2 : ℝ) := by
      rw [Finset.card_insert_of_notMem hk, Finset.card_insert_of_notMem hi]
      exact_mod_cast (show T.card + 2 ≤ K + 2 by omega)
    have heq : mA - mTki = ((N : ℂ)⁻¹) *
        (((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert k (insert i T)) z a a) := by
      dsimp only [mA, mTki]; ring
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_inv]
    calc (N : ℝ)⁻¹ * ‖((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
            ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert k (insert i T)) z a a‖
        ≤ (N : ℝ)⁻¹ * (((insert k (insert i T)).card : ℝ) / z.im) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ((K + 2 : ℝ) / z.im) := by gcongr
      _ = (K + 2 : ℝ) * ((N : ℝ)⁻¹ * z.im⁻¹) := by ring
  have hmTki_im_le : mTki.im ≤ m.im + Λ + (K + 2 : ℝ) / ((N : ℝ) * z.im) := by
    have hdiff_im : mTki.im - m.im ≤ ‖mTki - m‖ :=
      (le_abs_self _).trans (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (mTki - m))
    have htri : ‖mTki - m‖ ≤ ‖mA - mTki‖ + ‖mA - m‖ := by
      have : mTki - m = (mA - m) - (mA - mTki) := by ring
      rw [this]; linarith [norm_sub_le (mA - m) (mA - mTki)]
    linarith
  have hmTki_im_eq : mTki.im = (N : ℝ)⁻¹ *
      ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert k (insert i T)) z a a).im := by
    dsimp only [mTki]
    have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
  set X : ℝ := m.im + Λ + (K + 2 : ℝ) / ((N : ℝ) * z.im)
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hW_im_le : (schurQuadFluct N x (insert i T) z k).im ≤
      X / 2 + t ^ 2 / (2 * ((N : ℝ) * z.im)) := by
    have hW0 := (le_abs_self _).trans
      (Complex.abs_im_le_norm (schurQuadFluct N x (insert i T) z k))
    have hW1 := hldi_un.2.2 (insert i T) hT1 k hk
    rw [← hmTki_im_eq] at hW1
    have hW2 : t * Real.sqrt (mTki.im / ((N : ℝ) * z.im)) ≤
        t * Real.sqrt (X / ((N : ℝ) * z.im)) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmTki_im_le hden_pos.le)) (by linarith)
    have hamgm : t * Real.sqrt (X / ((N : ℝ) * z.im)) ≤
        X / 2 + t ^ 2 / (2 * ((N : ℝ) * z.im)) := by
      rw [Real.sqrt_div hX_nn]
      have hsq : 0 ≤ (Real.sqrt X - t / Real.sqrt ((N : ℝ) * z.im)) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt X - t / Real.sqrt ((N : ℝ) * z.im)) ^ 2 =
          X - 2 * (t * (Real.sqrt X / Real.sqrt ((N : ℝ) * z.im))) +
            t ^ 2 / ((N : ℝ) * z.im) := by
        rw [sub_sq, Real.sq_sqrt hX_nn, div_pow, Real.sq_sqrt hden_pos.le]
        ring
      linarith [show t ^ 2 / (2 * ((N : ℝ) * z.im)) = (t ^ 2 / ((N : ℝ) * z.im)) / 2 by ring]
    linarith
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hmsq_le1 : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
  have hGkk_sq_le : ‖Gkk‖ ^ 2 ≤ 4 * ‖m‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hGkk_le 2
    linarith [show (2 * ‖m‖) ^ 2 = 4 * ‖m‖ ^ 2 by ring]
  have hneg_inv_nn : 0 ≤ (-Gkk⁻¹).im := by
    have hpos : 0 < Gkk.im := hA.je_im_minorRes_diag_pos hz hk
    rw [him_Gkk_eq] at hpos
    exact (pos_of_mul_pos_right hpos (sq_nonneg _)).le
  have hIm_Gkk_le : Gkk.im ≤ 506 * (m.im + Λ) +
      (6 * (K + 2 : ℝ) + 2 * t ^ 2) / ((N : ℝ) * z.im) := by
    have hmsq_im := norm_resolventTransform_semicircleReal_sq_mul_im_le hz hη
    have hstep1 : Gkk.im ≤ 4 * ‖m‖ ^ 2 * (z.im + (3 / 2 : ℝ) * X +
        t ^ 2 / (2 * ((N : ℝ) * z.im))) := by
      rw [him_Gkk_eq]
      calc ‖Gkk‖ ^ 2 * (-Gkk⁻¹).im
          ≤ (4 * ‖m‖ ^ 2) * (-Gkk⁻¹).im := mul_le_mul_of_nonneg_right hGkk_sq_le hneg_inv_nn
        _ ≤ (4 * ‖m‖ ^ 2) * (z.im + (3 / 2 : ℝ) * X + t ^ 2 / (2 * ((N : ℝ) * z.im))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hneg_inv_im]; linarith
    have hstep2 : 4 * ‖m‖ ^ 2 * (z.im + (3 / 2 : ℝ) * X + t ^ 2 / (2 * ((N : ℝ) * z.im))) =
        4 * (‖m‖ ^ 2 * z.im) + 6 * ‖m‖ ^ 2 * X + 2 * ‖m‖ ^ 2 * (t ^ 2 / ((N : ℝ) * z.im)) := by
      ring
    have hX_part : 6 * ‖m‖ ^ 2 * X ≤ 6 * X := by nlinarith
    have ht_part : 2 * ‖m‖ ^ 2 * (t ^ 2 / ((N : ℝ) * z.im)) ≤ 2 * t ^ 2 / ((N : ℝ) * z.im) := by
      have hmul := mul_le_mul_of_nonneg_right hmsq_le1
        (by positivity : 0 ≤ t ^ 2 / ((N : ℝ) * z.im))
      linarith [show 2 * (t ^ 2 / ((N : ℝ) * z.im)) = 2 * t ^ 2 / ((N : ℝ) * z.im) by ring]
    have h500 : 4 * (‖m‖ ^ 2 * z.im) ≤ 500 * m.im := by linarith
    dsimp only [X] at hX_part ⊢
    linarith [show 6 * (m.im + Λ + (K + 2 : ℝ) / ((N : ℝ) * z.im)) +
        2 * t ^ 2 / ((N : ℝ) * z.im) =
      6 * (m.im + Λ) + (6 * (K + 2 : ℝ) + 2 * t ^ 2) / ((N : ℝ) * z.im) by ring]
  have hsqrt_Gkk : Real.sqrt (Gkk.im / ((N : ℝ) * z.im)) ≤
      23 * (Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
        (t + Real.sqrt (K + 2 : ℝ)) / ((N : ℝ) * z.im)) := by
    have hdiv : Gkk.im / ((N : ℝ) * z.im) ≤
        506 * ((m.im + Λ) / ((N : ℝ) * z.im)) +
          (6 * (K + 2 : ℝ) + 2 * t ^ 2) / ((N : ℝ) * z.im) ^ 2 := by
      have := div_le_div_of_nonneg_right hIm_Gkk_le hden_pos.le
      linarith [show (506 * (m.im + Λ) + (6 * (K + 2 : ℝ) + 2 * t ^ 2) / ((N : ℝ) * z.im)) /
            ((N : ℝ) * z.im) =
          506 * ((m.im + Λ) / ((N : ℝ) * z.im)) +
            (6 * (K + 2 : ℝ) + 2 * t ^ 2) / ((N : ℝ) * z.im) ^ 2 by ring]
    have h1 := (Real.sqrt_le_sqrt hdiv).trans
      (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
    have h2 : Real.sqrt (506 * ((m.im + Λ) / ((N : ℝ) * z.im))) ≤
        23 * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h506 : Real.sqrt 506 ≤ 23 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h506 (Real.sqrt_nonneg _)
    have h3 : Real.sqrt ((6 * (K + 2 : ℝ) + 2 * t ^ 2) / ((N : ℝ) * z.im) ^ 2) ≤
        23 * ((t + Real.sqrt (K + 2 : ℝ)) / ((N : ℝ) * z.im)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hden_pos.le, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      rw [Real.sqrt_le_left (by positivity)]
      have hKnn : (0 : ℝ) ≤ (K + 2 : ℝ) := by positivity
      nlinarith [Real.sq_sqrt hKnn, Real.sqrt_nonneg (K + 2 : ℝ)]
    linarith
  have hoff := minorRes_offDiag_eq_rowLinearSum x hz.ne' hi hk
  rw [hoff, norm_mul, norm_neg]
  have hlin := hldi_un.2.1 T (by omega) i hi k hk
  calc ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖ * ‖rowLinearSum N x T z i k‖
      ≤ (2 * ‖m‖) * (t * Real.sqrt (Gkk.im / ((N : ℝ) * z.im))) :=
        mul_le_mul hGii_le hlin (norm_nonneg _) (by positivity)
    _ ≤ (2 * ‖m‖) * (t * (23 * (Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
          (t + Real.sqrt (K + 2 : ℝ)) / ((N : ℝ) * z.im)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_Gkk (by linarith))
          (by positivity)
    _ = 46 * t * ‖m‖ * (Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
          (t + Real.sqrt (K + 2 : ℝ)) / ((N : ℝ) * z.im)) := by ring

/-- Helper: if `‖m_A - m_sc‖ ≤ 1/4` on `IsLdiGood N x z 0 t`, then the semicircle residual is
bounded by `14 * t / √(N * z.im)`. -/
private lemma norm_semicircleResidual_le_weak {N : ℕ} (hN : 1 ≤ N)
    {x : UpperTri N → ℝ} {z : ℂ} (hz : 0 < z.im) (hη : z.im ≤ 10) {t : ℝ}
    (ht : 1 ≤ t) (hNη : 4 ≤ (N : ℝ) * z.im)
    (hsmall : 7 * t / Real.sqrt ((N : ℝ) * z.im) ≤ 1 / 4)
    (hldi : IsLdiGood N x z 0 t)
    (hm_close : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 4) :
    ‖semicircleResidual 0 1 z (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace)‖ ≤
      14 * t / Real.sqrt ((N : ℝ) * z.im) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * z.im) := Real.sqrt_pos.mpr hden_pos
  have hA := isHermitian_symmMatrixOfUpper N x
  set m := resolventTransform (semicircleReal 0 1) z
  set mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm_im_le1 : m.im ≤ 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm m)).trans hm_le1
  have hinv_sqrt_le : (Real.sqrt ((N : ℝ) * z.im))⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.sqrt ((N : ℝ) * z.im) := by
      rw [Real.le_sqrt (by norm_num) hden_pos.le]; linarith
    rw [inv_le_comm₀ hsqrt_pos (by norm_num), one_div, inv_inv]
    exact h2
  have hrec_le : 1 / ((N : ℝ) * z.im) ≤ (1 / 2 : ℝ) / Real.sqrt ((N : ℝ) * z.im) :=
    calc 1 / ((N : ℝ) * z.im)
        = (Real.sqrt ((N : ℝ) * z.im))⁻¹ * (Real.sqrt ((N : ℝ) * z.im))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hden_pos.le, one_div]
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt ((N : ℝ) * z.im))⁻¹ :=
          mul_le_mul_of_nonneg_right hinv_sqrt_le (inv_pos.mpr hsqrt_pos).le
      _ = (1 / 2 : ℝ) / Real.sqrt ((N : ℝ) * z.im) := by ring
  have hsqrtN_le : 1 / Real.sqrt N ≤ 4 / Real.sqrt ((N : ℝ) * z.im) := by
    rw [Real.sqrt_mul hNpos.le, div_le_div_iff₀ (Real.sqrt_pos.mpr hNpos)
      (mul_pos (Real.sqrt_pos.mpr hNpos) (Real.sqrt_pos.mpr hz))]
    have hsqrt10 : Real.sqrt z.im ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    nlinarith [Real.sqrt_nonneg N]
  have hsmall_diag : (1 / 4 : ℝ) + t / Real.sqrt N +
      t * Real.sqrt ((m.im + 1 / 4) / ((N : ℝ) * z.im)) +
      2 * t * ((0 : ℕ) + 1 : ℝ) / ((N : ℝ) * z.im) ≤ 1 / 2 := by
    have h1 : t / Real.sqrt N ≤ 4 * t / Real.sqrt ((N : ℝ) * z.im) := by
      have := mul_le_mul_of_nonneg_left hsqrtN_le (by linarith : 0 ≤ t)
      linarith [show t * (1 / Real.sqrt N) = t / Real.sqrt N by ring,
        show t * (4 / Real.sqrt ((N : ℝ) * z.im)) = 4 * t / Real.sqrt ((N : ℝ) * z.im) by ring]
    have h2 : t * Real.sqrt ((m.im + 1 / 4) / ((N : ℝ) * z.im)) ≤
        2 * t / Real.sqrt ((N : ℝ) * z.im) := by
      have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
      rw [Real.sqrt_div (by linarith)]
      have hsq : Real.sqrt (m.im + 1 / 4) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsq hsqrt_pos.le) (by linarith : 0 ≤ t)
      linarith [show t * (2 / Real.sqrt ((N : ℝ) * z.im)) =
        2 * t / Real.sqrt ((N : ℝ) * z.im) by ring]
    have h3 : 2 * t * ((0 : ℕ) + 1 : ℝ) / ((N : ℝ) * z.im) ≤ t / Real.sqrt ((N : ℝ) * z.im) := by
      have := mul_le_mul_of_nonneg_left hrec_le (by linarith : 0 ≤ 2 * t)
      linarith [show 2 * t * (1 / ((N : ℝ) * z.im)) =
          2 * t * ((0 : ℕ) + 1 : ℝ) / ((N : ℝ) * z.im) by ring,
        show 2 * t * ((1 / 2 : ℝ) / Real.sqrt ((N : ℝ) * z.im)) =
          t / Real.sqrt ((N : ℝ) * z.im) by ring]
    linarith [show 4 * t / Real.sqrt ((N : ℝ) * z.im) + 2 * t / Real.sqrt ((N : ℝ) * z.im) +
        t / Real.sqrt ((N : ℝ) * z.im) = 7 * t / Real.sqrt ((N : ℝ) * z.im) by ring]
  have hG_le2 : ∀ i : Fin N, ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i‖ ≤ 2 := fun i ↦ by
    have hd := (minorRes_diag_bounds_of_isLdiGood hN hz ht (by norm_num) hldi hm_close
      hsmall_diag (T := ∅) (by simp) (Finset.notMem_empty i)).2.1
    simp only [Matrix.jMinRes_empty] at hd
    linarith
  have hldi_un := hldi
  rw [isLdiGood_def] at hldi_un
  have hfluct_le : ∀ i : Fin N,
      ‖(symmMatrixOfUpper N x).schurFluctuation 1 z i‖ ≤ 7 * t / Real.sqrt ((N : ℝ) * z.im) := by
    intro i
    rw [schurFluctuation_eq_rowFluct x hz.ne' i, jeRowFluct_def]
    have hH : ‖symmMatrixOfUpper N x i i‖ ≤ 4 * t / Real.sqrt ((N : ℝ) * z.im) := by
      rw [symmMatrixOfUpper_def, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hldi_un.1 i
      have h2 := mul_le_mul_of_nonneg_left hsqrtN_le (by linarith : 0 ≤ t)
      linarith [show t * (1 / Real.sqrt N) = t / Real.sqrt N by ring,
        show t * (4 / Real.sqrt ((N : ℝ) * z.im)) = 4 * t / Real.sqrt ((N : ℝ) * z.im) by ring]
    let mTi : ℂ := ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a
    have htr : ‖mA - mTi‖ ≤ 1 / ((N : ℝ) * z.im) := by
      have h1 := norm_minorRes_trace_sub_empty_le hA hz {i}
      have heq : mA - mTi = ((N : ℂ)⁻¹) * (((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a) := by
        dsimp only [mA, mTi]; ring
      rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
      simp only [Finset.card_singleton, Nat.cast_one] at h1
      calc (N : ℝ)⁻¹ * ‖((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
              ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖
          ≤ (N : ℝ)⁻¹ * (1 / z.im) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / ((N : ℝ) * z.im) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hmTi_im_le : mTi.im ≤ 2 := by
      have hdiff_im : mTi.im - m.im ≤ ‖mTi - m‖ :=
        (le_abs_self _).trans (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (mTi - m))
      have htri : ‖mTi - m‖ ≤ ‖mA - mTi‖ + ‖mA - m‖ := by
        have : mTi - m = (mA - m) - (mA - mTi) := by ring
        rw [this]; linarith [norm_sub_le (mA - m) (mA - mTi)]
      have h14 : 1 / ((N : ℝ) * z.im) ≤ 1 / 4 :=
        (div_le_iff₀ hden_pos).mpr (by linarith)
      linarith
    have hmTi_im_eq : mTi.im = (N : ℝ)⁻¹ *
        ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a).im := by
      dsimp only [mTi]
      have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
    have hW : ‖schurQuadFluct N x ∅ z i‖ ≤ 2 * t / Real.sqrt ((N : ℝ) * z.im) := by
      have h0 := hldi_un.2.2 ∅ (by simp) i (Finset.notMem_empty i)
      have hins : insert i (∅ : Finset (Fin N)) = {i} := rfl
      rw [hins, ← hmTi_im_eq] at h0
      have hsq : Real.sqrt (mTi.im / ((N : ℝ) * z.im)) ≤ 2 / Real.sqrt ((N : ℝ) * z.im) := by
        calc Real.sqrt (mTi.im / ((N : ℝ) * z.im))
            ≤ Real.sqrt (2 / ((N : ℝ) * z.im)) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmTi_im_le hden_pos.le)
          _ = Real.sqrt 2 / Real.sqrt ((N : ℝ) * z.im) := Real.sqrt_div (by norm_num) _
          _ ≤ 2 / Real.sqrt ((N : ℝ) * z.im) := by
              refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ t)
      linarith [show t * (2 / Real.sqrt ((N : ℝ) * z.im)) =
        2 * t / Real.sqrt ((N : ℝ) * z.im) by ring]
    have htr2 : ‖mA - mTi‖ ≤ t / Real.sqrt ((N : ℝ) * z.im) := by
      have : (1 / 2 : ℝ) / Real.sqrt ((N : ℝ) * z.im) ≤ t / Real.sqrt ((N : ℝ) * z.im) :=
        div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
      linarith
    have htri1 := norm_add_le (symmMatrixOfUpper N x i i - schurQuadFluct N x ∅ z i) (mA - mTi)
    have htri2 := norm_sub_le (symmMatrixOfUpper N x i i) (schurQuadFluct N x ∅ z i)
    dsimp only [mA, mTi] at htri1 htr2
    linarith [show 4 * t / Real.sqrt ((N : ℝ) * z.im) + 2 * t / Real.sqrt ((N : ℝ) * z.im) +
        t / Real.sqrt ((N : ℝ) * z.im) = 7 * t / Real.sqrt ((N : ℝ) * z.im) by ring]
  have hres := @Matrix.IsHermitian.semicircleResidual_normalized_trace_eq (Fin N) _ _ _
    ⟨⟨0, hN⟩⟩ hA 1 z hz.ne'
  have hcard : (Fintype.card (Fin N) : ℂ) = (N : ℂ) := by simp
  rw [hcard] at hres
  have hres_eq : semicircleResidual 0 1 z mA =
      ((N : ℂ)⁻¹) * ∑ i : Fin N,
        (symmMatrixOfUpper N x).schurFluctuation 1 z i * (symmMatrixOfUpper N x - z • 1)⁻¹ i i := by
    simpa [mA] using hres
  rw [hres_eq, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
          (symmMatrixOfUpper N x).schurFluctuation 1 z i * (symmMatrixOfUpper N x - z • 1)⁻¹ i i‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖(symmMatrixOfUpper N x).schurFluctuation 1 z i‖ *
            ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
        exact Finset.sum_le_sum fun i _ ↦ by rw [norm_mul]
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ((7 * t / Real.sqrt ((N : ℝ) * z.im)) * 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        exact mul_le_mul (hfluct_le i) (hG_le2 i) (norm_nonneg _) (by positivity)
    _ = 14 * t / Real.sqrt ((N : ℝ) * z.im) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']
        ring

/-- **Deterministic vertical weak local semicircle law**: along any decreasing sequence
`10 = η_0 ≥ η_1 ≥ ... ≥ η_M > 0` satisfying `IsLdiGood N x (E + i η_k) 0 t` at every level,
`‖m_A(E + i η_k) - m_sc(E + i η_k)‖ ≤ 7 √(14 t / √(N η_k))` (and `≤ 2 B_k / ‖D_k‖` when
`6 √B_k < ‖D_k‖`). -/
theorem weakLocalLaw_vertical_det {N : ℕ} (hN : 1 ≤ N) {x : UpperTri N → ℝ}
    {E : ℝ} {M : ℕ} (η : Fin (M + 1) → ℝ)
    (hη_top : η ⟨0, Nat.zero_lt_succ M⟩ = 10)
    (hη_pos : ∀ k, 0 < η k)
    (hη_anti : ∀ (k : ℕ) (hk : k + 1 ≤ M), η ⟨k + 1, by omega⟩ ≤ η ⟨k, by omega⟩)
    {t : ℝ} (ht : 1 ≤ t)
    (hNη_min : 4 ≤ (N : ℝ) * η ⟨M, Nat.lt_succ_self M⟩)
    (hB_small : 7 * Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * η ⟨M, Nat.lt_succ_self M⟩)) ≤ 1 / 8)
    (hstep : ∀ (k : ℕ) (hk : k + 1 ≤ M),
      2 * (η ⟨k, by omega⟩ - η ⟨k + 1, by omega⟩) /
          (η ⟨k, by omega⟩ * η ⟨k + 1, by omega⟩) ≤
        Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * η ⟨k + 1, by omega⟩)))
    (hldi : ∀ k : Fin (M + 1), IsLdiGood N x ((E : ℂ) + (η k : ℂ) * I) 0 t) :
    ∀ k : Fin (M + 1),
      let z := (E : ℂ) + (η k : ℂ) * I
      let mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
      let B : ℝ := 14 * t / Real.sqrt ((N : ℝ) * η k)
      (6 * Real.sqrt B < ‖semicircleStabilityDenom 0 1 z‖ →
        ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * B / ‖semicircleStabilityDenom 0 1 z‖) ∧
      ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤ 7 * Real.sqrt B := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA := isHermitian_symmMatrixOfUpper N x
  have hη_ge_min : ∀ (k : ℕ) (hk : k ≤ M),
      η ⟨M, Nat.lt_succ_self M⟩ ≤ η ⟨k, by omega⟩ := by
    intro k hk
    have haux : ∀ (d : ℕ) (hd : k + d ≤ M), η ⟨k + d, by omega⟩ ≤ η ⟨k, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih =>
        intro hd
        exact (hη_anti (k + d) (by omega)).trans (ih (by omega))
    have := haux (M - k) (by omega)
    have hidx : (⟨k + (M - k), by omega⟩ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩ := by
      ext; dsimp; omega
    rwa [hidx] at this
  have hη_le_top : ∀ (k : ℕ) (hk : k ≤ M), η ⟨k, by omega⟩ ≤ 10 := by
    intro k hk
    induction k with
    | zero => rw [hη_top]
    | succ k ih => exact (hη_anti k hk).trans (ih (by omega))
  let z : Fin (M + 1) → ℂ := fun k ↦ (E : ℂ) + (η k : ℂ) * I
  let mA : Fin (M + 1) → ℂ := fun k ↦ ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z k • 1)⁻¹).trace
  let B : Fin (M + 1) → ℝ := fun k ↦ 14 * t / Real.sqrt ((N : ℝ) * η k)
  have hz_im : ∀ k, (z k).im = η k := fun k ↦ by simp [z]
  have hB_pos : ∀ k, 0 < B k := fun k ↦
    div_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos hNpos (hη_pos k)))
  have hB_le_max : ∀ k : Fin (M + 1), B k ≤ B ⟨M, Nat.lt_succ_self M⟩ := fun k ↦
    div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (mul_pos hNpos (hη_pos _)))
      (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (hη_ge_min k.val (Nat.lt_succ_iff.mp k.isLt)) hNpos.le))
  have h7B_le : ∀ k : Fin (M + 1), 7 * Real.sqrt (B k) ≤ 1 / 8 := fun k ↦
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB_le_max k)) (by norm_num)).trans hB_small
  have hhalfB : ∀ k : Fin (M + 1), 7 * t / Real.sqrt ((N : ℝ) * η k) ≤ 1 / 4 := fun k ↦ by
    have h1 := h7B_le k
    have hsq : B k ≤ (1 / 56 : ℝ) ^ 2 := by
      have : Real.sqrt (B k) ≤ 1 / 56 := by linarith
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
      rwa [Real.sq_sqrt (hB_pos k).le] at this
    dsimp only [B] at hsq
    linarith [show 7 * t / Real.sqrt ((N : ℝ) * η k) =
      (14 * t / Real.sqrt ((N : ℝ) * η k)) / 2 by ring]
  have hstep_mA : ∀ (k : ℕ) (hk : k + 1 ≤ M),
      ‖mA ⟨k + 1, by omega⟩ - mA ⟨k, by omega⟩‖ +
        ‖resolventTransform (semicircleReal 0 1) (z ⟨k + 1, by omega⟩) -
          resolventTransform (semicircleReal 0 1) (z ⟨k, by omega⟩)‖ ≤
        Real.sqrt (B ⟨k + 1, by omega⟩) := fun k hk ↦ by
    let k0 : Fin (M + 1) := ⟨k, by omega⟩
    let k1 : Fin (M + 1) := ⟨k + 1, by omega⟩
    have hdz : ‖z k1 - z k0‖ = η k0 - η k1 := by
      have hdiff : z k1 - z k0 = ((η k1 - η k0 : ℝ) : ℂ) * I := by
        dsimp only [z]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hη_anti k hk])]
      ring
    have hm_lip : ‖resolventTransform (semicircleReal 0 1) (z k1) -
        resolventTransform (semicircleReal 0 1) (z k0)‖ ≤
        (η k0 - η k1) / (η k0 * η k1) := by
      have h := je_norm_resTrans_semi_sub_le
        (z := z k1) (w := z k0) (by rw [hz_im]; exact hη_pos k1) (by rw [hz_im]; exact hη_pos k0)
      rw [hz_im, hz_im, hdz, mul_comm (η k1) (η k0)] at h
      exact h
    have hmA_lip : ‖mA k1 - mA k0‖ ≤ (η k0 - η k1) / (η k0 * η k1) := by
      have hdiff : mA k1 - mA k0 = ((N : ℂ)⁻¹) * ∑ i : Fin N,
          ((symmMatrixOfUpper N x - z k1 • 1)⁻¹ i i -
            (symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i) := by
        dsimp only [mA]
        rw [← mul_sub, Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
        rfl
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
              ((symmMatrixOfUpper N x - z k1 • 1)⁻¹ i i - (symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
              ‖(symmMatrixOfUpper N x - z k1 • 1)⁻¹ i i -
                (symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (η k0 - η k1) / (η k0 * η k1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            have hlip := hA.norm_minorRes_sub_parameter_le (T := ∅)
              (by rw [hz_im]; exact (hη_pos k1).ne') (by rw [hz_im]; exact (hη_pos k0).ne') i i
            simp only [Matrix.jMinRes_empty, hz_im, abs_of_pos (hη_pos k1),
              abs_of_pos (hη_pos k0), hdz] at hlip
            exact hlip.trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)
        _ = (η k0 - η k1) / (η k0 * η k1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
    have hst := hstep k hk
    dsimp only [B, k0, k1] at hm_lip hmA_lip hst ⊢
    linarith [show (η k0 - η k1) / (η k0 * η k1) + (η k0 - η k1) / (η k0 * η k1) =
        2 * (η k0 - η k1) / (η k0 * η k1) by ring]
  have hmain : ∀ (k : ℕ) (hk : k ≤ M),
      let idx : Fin (M + 1) := ⟨k, by omega⟩
      (6 * Real.sqrt (B idx) < ‖semicircleStabilityDenom 0 1 (z idx)‖ →
        ‖mA idx - resolventTransform (semicircleReal 0 1) (z idx)‖ ≤
          2 * B idx / ‖semicircleStabilityDenom 0 1 (z idx)‖) ∧
      ‖mA idx - resolventTransform (semicircleReal 0 1) (z idx)‖ ≤ 7 * Real.sqrt (B idx) := by
    intro k
    induction k with
    | zero =>
      intro _
      let k0 : Fin (M + 1) := ⟨0, Nat.zero_lt_succ M⟩
      have hmA0 : ‖mA k0‖ ≤ 1 / 10 := by
        dsimp only [mA]
        rw [norm_mul, norm_inv, Complex.norm_natCast, Matrix.trace]
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i‖
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 / 10 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              have hη0 : η k0 = 10 := hη_top
              have hle := hA.norm_minorRes_apply_le (T := ∅) (z := z k0)
                (by rw [hz_im, hη0]; norm_num) i i
              simpa [Matrix.jMinRes_empty, hz_im, hη0, one_div] using hle
          _ = 1 / 10 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos.ne']
      have hm0 : ‖resolventTransform (semicircleReal 0 1) (z k0)‖ ≤ 1 / 10 := by
        have h := MeasureTheory.norm_resolventTransform_le (μ := semicircleReal 0 1)
          (z := z k0) (by rw [hz_im, hη_top]; norm_num)
        have hη0 : η k0 = 10 := hη_top
        simpa [hz_im, hη0, probReal_univ, one_div] using h
      have hclose0 : ‖mA k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ ≤ 1 / 4 := by
        have := norm_sub_le (mA k0) (resolventTransform (semicircleReal 0 1) (z k0))
        linarith
      have hres0 : ‖semicircleResidual 0 1 (z k0) (mA k0)‖ ≤ B k0 := by
        have hNη0 : 4 ≤ (N : ℝ) * (z k0).im := by
          rw [hz_im]
          exact hNη_min.trans (mul_le_mul_of_nonneg_left (hη_ge_min 0 (Nat.zero_le M)) hNpos.le)
        have h := norm_semicircleResidual_le_weak hN (by rw [hz_im]; exact hη_pos k0)
          (by rw [hz_im, hη_top]) ht hNη0
          (by rw [hz_im]; exact hhalfB k0) (hldi k0) hclose0
        simpa [B, hz_im] using h
      have hD0_ge : 3 ≤ ‖semicircleStabilityDenom 0 1 (z k0)‖ := by
        have h1 := je_sqrt_abs_sub_two_le_semiStab
          (z := z k0) (by rw [hz_im]; exact hη_pos k0)
        have h2 : (3 : ℝ) ≤ Real.sqrt (abs (|(z k0).re| - 2) + (z k0).im) := by
          rw [Real.le_sqrt (by norm_num) (by rw [hz_im, hη_top]; positivity)]
          rw [hz_im, hη_top]; linarith [abs_nonneg (|(z k0).re| - 2)]
        linarith
      have hinit0 : ‖mA k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ ≤
          ‖semicircleStabilityDenom 0 1 (z k0)‖ / 2 := by linarith
      have hstab0 := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
        (by rw [hz_im]; exact hη_pos k0) (by simpa using hinit0)
      have hlarge0 : ‖mA k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ ≤
          2 * B k0 / ‖semicircleStabilityDenom 0 1 (z k0)‖ :=
        hstab0.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hres0 (by norm_num))
          (norm_nonneg _))
      refine ⟨fun _ ↦ hlarge0, ?_⟩
      by_cases hD : 6 * Real.sqrt (B k0) < ‖semicircleStabilityDenom 0 1 (z k0)‖
      · have hsqrt_pos : 0 < Real.sqrt (B k0) := Real.sqrt_pos.mpr (hB_pos k0)
        have h1 : 2 * B k0 / ‖semicircleStabilityDenom 0 1 (z k0)‖ ≤
            2 * B k0 / (6 * Real.sqrt (B k0)) :=
          div_le_div_of_nonneg_left (by linarith [hB_pos k0]) (by positivity) hD.le
        have h2 : 2 * B k0 / (6 * Real.sqrt (B k0)) = Real.sqrt (B k0) / 3 := by
          field_simp [hsqrt_pos.ne']; nlinarith [Real.sq_sqrt (hB_pos k0).le]
        linarith
      · push Not at hD
        exact semicircle_stability_small_denom (by rw [hz_im]; exact hη_pos k0) hres0 hD
    | succ k ih =>
      intro hk
      let k0 : Fin (M + 1) := ⟨k, by omega⟩
      let k1 : Fin (M + 1) := ⟨k + 1, by omega⟩
      have hih := ih (by omega)
      have htri : ‖mA k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤
          ‖mA k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ +
            ‖mA k1 - mA k0‖ +
            ‖resolventTransform (semicircleReal 0 1) (z k1) -
              resolventTransform (semicircleReal 0 1) (z k0)‖ := by
        have hdecomp : mA k1 - resolventTransform (semicircleReal 0 1) (z k1) =
            (mA k0 - resolventTransform (semicircleReal 0 1) (z k0)) + (mA k1 - mA k0) -
              (resolventTransform (semicircleReal 0 1) (z k1) -
                resolventTransform (semicircleReal 0 1) (z k0)) := by ring
        rw [hdecomp]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hst := hstep_mA k hk
      have hclose1 : ‖mA k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤ 1 / 4 := by
        have h0_le : ‖mA k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ ≤ 1 / 8 :=
          hih.2.trans (h7B_le k0)
        have hsq1 : Real.sqrt (B k1) ≤ 1 / 8 := by linarith [h7B_le k1, Real.sqrt_nonneg (B k1)]
        linarith
      have hres1 : ‖semicircleResidual 0 1 (z k1) (mA k1)‖ ≤ B k1 := by
        have hNη1 : 4 ≤ (N : ℝ) * (z k1).im := by
          rw [hz_im]
          exact hNη_min.trans (mul_le_mul_of_nonneg_left (hη_ge_min (k + 1) hk) hNpos.le)
        have h := norm_semicircleResidual_le_weak hN (by rw [hz_im]; exact hη_pos k1)
          (by rw [hz_im]; exact hη_le_top (k + 1) hk) ht hNη1
          (by rw [hz_im]; exact hhalfB k1) (hldi k1) hclose1
        simpa [B, hz_im] using h
      have hlarge1 : 6 * Real.sqrt (B k1) < ‖semicircleStabilityDenom 0 1 (z k1)‖ →
          ‖mA k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤
            2 * B k1 / ‖semicircleStabilityDenom 0 1 (z k1)‖ := fun hD1 ↦ by
        have hD_mono : ‖semicircleStabilityDenom 0 1 (z k1)‖ ≤
            ‖semicircleStabilityDenom 0 1 (z k0)‖ :=
          je_norm_semiStabDenom_mono_im (hη_pos k1) (hη_anti k hk)
        have hB_mono : B k0 ≤ B k1 :=
          div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (mul_pos hNpos (hη_pos k1)))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hη_anti k hk) hNpos.le))
        have hsqrt_mono : Real.sqrt (B k0) ≤ Real.sqrt (B k1) := Real.sqrt_le_sqrt hB_mono
        have hD0 : 6 * Real.sqrt (B k0) < ‖semicircleStabilityDenom 0 1 (z k0)‖ := by linarith
        have hprev := hih.1 hD0
        have hsqrt0_pos : 0 < Real.sqrt (B k0) := Real.sqrt_pos.mpr (hB_pos k0)
        have hprev_le : ‖mA k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ ≤
            Real.sqrt (B k1) / 3 := by
          have h1 : 2 * B k0 / ‖semicircleStabilityDenom 0 1 (z k0)‖ ≤
              2 * B k0 / (6 * Real.sqrt (B k0)) :=
            div_le_div_of_nonneg_left (by linarith [hB_pos k0]) (by positivity) hD0.le
          have h2 : 2 * B k0 / (6 * Real.sqrt (B k0)) = Real.sqrt (B k0) / 3 := by
            field_simp [hsqrt0_pos.ne']; nlinarith [Real.sq_sqrt (hB_pos k0).le]
          linarith
        have hbasin : ‖mA k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤
            ‖semicircleStabilityDenom 0 1 (z k1)‖ / 2 := by linarith
        have hstab := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
          (by rw [hz_im]; exact hη_pos k1) (by simpa using hbasin)
        exact hstab.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hres1 (by norm_num)) (norm_nonneg _))
      refine ⟨hlarge1, ?_⟩
      by_cases hD : 6 * Real.sqrt (B k1) < ‖semicircleStabilityDenom 0 1 (z k1)‖
      · have h2 := hlarge1 hD
        have hsqrt1_pos : 0 < Real.sqrt (B k1) := Real.sqrt_pos.mpr (hB_pos k1)
        have h3 : 2 * B k1 / ‖semicircleStabilityDenom 0 1 (z k1)‖ ≤
            2 * B k1 / (6 * Real.sqrt (B k1)) :=
          div_le_div_of_nonneg_left (by linarith [hB_pos k1]) (by positivity) hD.le
        have h4 : 2 * B k1 / (6 * Real.sqrt (B k1)) = Real.sqrt (B k1) / 3 := by
          field_simp [hsqrt1_pos.ne']; nlinarith [Real.sq_sqrt (hB_pos k1).le]
        linarith
      · push Not at hD
        exact semicircle_stability_small_denom (by rw [hz_im]; exact hη_pos k1) hres1 hD
  intro k
  exact hmain k.val (Nat.lt_succ_iff.mp k.isLt)

end DeterministicWeakLaw

/-! ### Section 4: Canonical 2D Spectral Grid and Continuous-Domain Weak Local Law -/

section SpectralGridWeakLaw

/-- Canonical horizontal spectral grid on `[-N, N]` with spacing `N⁻⁴`. -/
def eGrid (N : ℕ) : Finset ℝ :=
  (Finset.Icc (-(N : ℤ) * (N : ℤ) ^ 4) ((N : ℤ) * (N : ℤ) ^ 4)).image
    (fun m : ℤ ↦ (m : ℝ) / (N : ℝ) ^ 4)

/-- Definitional expansion of `eGrid`. -/
theorem eGrid_def (N : ℕ) :
    eGrid N = (Finset.Icc (-(N : ℤ) * (N : ℤ) ^ 4) ((N : ℤ) * (N : ℤ) ^ 4)).image
      (fun m : ℤ ↦ (m : ℝ) / (N : ℝ) ^ 4) := by rfl

/-- For `N = 0`, `eGrid 0 = {0}`. -/
@[simp]
theorem eGrid_zero : eGrid 0 = {0} := by
  rw [eGrid_def]; simp

/-- Canonical decreasing vertical sequence from `10` down to `N^{-4/5}` with step `≤ N⁻⁴`. -/
def etaSeq (N : ℕ) (j : Fin (10 * N ^ 4 + 1)) : ℝ :=
  max ((N : ℝ) ^ (-(4 : ℝ) / 5)) (10 - (j.val : ℝ) / (N : ℝ) ^ 4)

/-- Definitional expansion of `etaSeq`. -/
theorem etaSeq_def (N : ℕ) (j : Fin (10 * N ^ 4 + 1)) :
    etaSeq N j = max ((N : ℝ) ^ (-(4 : ℝ) / 5)) (10 - (j.val : ℝ) / (N : ℝ) ^ 4) := by rfl

/-- Top value `etaSeq N 0 = 10` for `N ≥ 1`. -/
theorem etaSeq_zero {N : ℕ} (hN : 1 ≤ N) :
    etaSeq N ⟨0, Nat.zero_lt_succ _⟩ = 10 := by
  rw [etaSeq_def]
  have h1 : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  simp only [Nat.cast_zero, zero_div, sub_zero]
  exact max_eq_right (by linarith)

/-- Bottom value `etaSeq N (10 * N^4) = N^{-4/5}` for `N ≥ 1`. -/
theorem etaSeq_last {N : ℕ} (hN : 1 ≤ N) :
    etaSeq N ⟨10 * N ^ 4, Nat.lt_succ_self _⟩ = (N : ℝ) ^ (-(4 : ℝ) / 5) := by
  rw [etaSeq_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h0 : 10 - ((10 * N ^ 4 : ℕ) : ℝ) / (N : ℝ) ^ 4 = 0 := by
    push_cast; field_simp [hNpos.ne']; ring
  rw [h0]
  exact max_eq_left (Real.rpow_pos_of_pos hNpos _).le

/-- Monotonicity and step-size bound `0 ≤ etaSeq N k - etaSeq N (k+1) ≤ N⁻⁴`. -/
theorem etaSeq_anti_and_step {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (hk : k + 1 ≤ 10 * N ^ 4) :
    etaSeq N ⟨k + 1, by omega⟩ ≤ etaSeq N ⟨k, by omega⟩ ∧
      etaSeq N ⟨k, by omega⟩ - etaSeq N ⟨k + 1, by omega⟩ ≤ ((N : ℝ) ^ 4)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : (10 - (k : ℝ) / (N : ℝ) ^ 4) - (10 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 4) =
      ((N : ℝ) ^ 4)⁻¹ := by
    push_cast; field_simp [hNpos.ne']; ring
  rw [etaSeq_def, etaSeq_def]
  have hle : 10 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 4 ≤ 10 - (k : ℝ) / (N : ℝ) ^ 4 := by
    have : 0 < ((N : ℝ) ^ 4)⁻¹ := by positivity
    linarith
  refine ⟨max_le_max_left _ hle, ?_⟩
  rcases max_cases ((N : ℝ) ^ (-(4 : ℝ) / 5)) (10 - (k : ℝ) / (N : ℝ) ^ 4) with
    ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · rw [h1]
    have h2 : max ((N : ℝ) ^ (-(4 : ℝ) / 5)) (10 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 4) =
        (N : ℝ) ^ (-(4 : ℝ) / 5) := max_eq_left (by linarith)
    rw [h2, sub_self]; positivity
  · rw [h1]
    have h2 : 10 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 4 ≤
        max ((N : ℝ) ^ (-(4 : ℝ) / 5)) (10 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 4) := le_max_right _ _
    linarith

/-- Lower and upper range of `etaSeq N j`. -/
theorem etaSeq_bounds {N : ℕ} (hN : 1 ≤ N) (j : Fin (10 * N ^ 4 + 1)) :
    (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ etaSeq N j ∧ etaSeq N j ≤ 10 := by
  rw [etaSeq_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
  have : 0 ≤ (j.val : ℝ) / (N : ℝ) ^ 4 := by positivity
  linarith

/-- Every `E ∈ [-N, N]` is within `N⁻⁴` of a point in `eGrid N`. -/
theorem exists_eGrid_near {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : |E| ≤ (N : ℝ)) :
    ∃ E₀ ∈ eGrid N, |E - E₀| ≤ ((N : ℝ) ^ 4)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
  let m : ℤ := ⌊E * (N : ℝ) ^ 4⌋
  have hm_lo : -(N : ℤ) * (N : ℤ) ^ 4 ≤ m := by
    refine Int.le_floor.mpr ?_
    have h1 : -(N : ℝ) ≤ E := (abs_le.mp hE).1
    push_cast
    nlinarith
  have hm_hi : m ≤ (N : ℤ) * (N : ℤ) ^ 4 := by
    have hle : (m : ℝ) ≤ E * (N : ℝ) ^ 4 := Int.floor_le _
    have h2 : E ≤ (N : ℝ) := (abs_le.mp hE).2
    have hreal : (m : ℝ) ≤ (((N : ℤ) * (N : ℤ) ^ 4 : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hreal
  refine ⟨(m : ℝ) / (N : ℝ) ^ 4, ?_, ?_⟩
  · rw [eGrid_def]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, rfl⟩
  · have hfl1 : (m : ℝ) ≤ E * (N : ℝ) ^ 4 := Int.floor_le _
    have hfl2 : E * (N : ℝ) ^ 4 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have : 0 ≤ E - (m : ℝ) / (N : ℝ) ^ 4 := by
        rw [sub_nonneg, div_le_iff₀ hN4_pos]; exact hfl1
      linarith [show (0 : ℝ) ≤ ((N : ℝ) ^ 4)⁻¹ by positivity]
    · rw [sub_le_iff_le_add, ← one_div, ← add_div]
      exact (le_div_iff₀ hN4_pos).mpr (by linarith)

/-- Every `η ∈ [N^{-4/5}, 10]` is within `N⁻⁴` of some `etaSeq N j`. -/
theorem exists_etaSeq_near {N : ℕ} (hN : 1 ≤ N) {η : ℝ}
    (hη_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ η) (hη_hi : η ≤ 10) :
    ∃ j : Fin (10 * N ^ 4 + 1), |η - etaSeq N j| ≤ ((N : ℝ) ^ 4)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
  let k : ℕ := ⌊(10 - η) * (N : ℝ) ^ 4⌋₊
  have hk_le : k ≤ 10 * N ^ 4 := by
    refine Nat.floor_le_of_le ?_
    have hη_pos : 0 ≤ η := (Real.rpow_pos_of_pos hNpos _).le.trans hη_lo
    push_cast
    nlinarith
  refine ⟨⟨k, by omega⟩, ?_⟩
  rw [etaSeq_def]
  have hfl1 : (k : ℝ) ≤ (10 - η) * (N : ℝ) ^ 4 := Nat.floor_le (by nlinarith)
  have hfl2 : (10 - η) * (N : ℝ) ^ 4 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hval_ge : η ≤ 10 - (k : ℝ) / (N : ℝ) ^ 4 := by
    have : (k : ℝ) / (N : ℝ) ^ 4 ≤ 10 - η := (div_le_iff₀ hN4_pos).mpr hfl1
    linarith
  have hval_le : 10 - (k : ℝ) / (N : ℝ) ^ 4 ≤ η + ((N : ℝ) ^ 4)⁻¹ := by
    have : 10 - η < ((k : ℝ) + 1) / (N : ℝ) ^ 4 := (lt_div_iff₀ hN4_pos).mpr hfl2
    rw [add_div, one_div] at this
    linarith
  have hmax : max ((N : ℝ) ^ (-(4 : ℝ) / 5)) (10 - (k : ℝ) / (N : ℝ) ^ 4) =
      10 - (k : ℝ) / (N : ℝ) ^ 4 := max_eq_right (hη_lo.trans hval_ge)
  rw [hmax, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ ((N : ℝ) ^ 4)⁻¹ by positivity]

/-- Global 2D-grid LDI event `IsGridLdiGood N x K t`: `IsLdiGood` holds at every point
`E + i (etaSeq N j)` for `E ∈ eGrid N` and `j : Fin (10 * N^4 + 1)`. -/
def IsGridLdiGood (N : ℕ) (x : UpperTri N → ℝ) (K : ℕ) (t : ℝ) : Prop :=
  ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1), IsLdiGood N x ((E : ℂ) + (etaSeq N j : ℂ) * I) K t

/-- Definitional expansion of `IsGridLdiGood`. -/
theorem isGridLdiGood_def (N : ℕ) (x : UpperTri N → ℝ) (K : ℕ) (t : ℝ) :
    IsGridLdiGood N x K t ↔
      ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
        IsLdiGood N x ((E : ℂ) + (etaSeq N j : ℂ) * I) K t := by rfl

/-- Union bound for `IsGridLdiGood N x K t` across the entire 2D spectral net:
`P(¬ IsGridLdiGood N x K t) ≤ 33 * ldiUnionConst K q μ * N^{K + 11} / t^{2q}`. -/
theorem measureReal_not_isGridLdiGood_le {N : ℕ} {ν : UpperTri N → Measure ℝ}
    {c₂ : ℝ} {μ : ℕ → ℝ} (hW : IsStandardRealWignerFamily N ν c₂ μ)
    {K : ℕ} (hKN : K + 2 ≤ N) {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    (Measure.pi ν).real {x : UpperTri N → ℝ | ¬ IsGridLdiGood N x K t} ≤
      33 * ldiUnionConst K q μ * (N : ℝ) ^ (K + 11) / t ^ (2 * q) := by
  have hprob : ∀ p, IsProbabilityMeasure (ν p) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hN : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Gset : Finset (ℝ × Fin (10 * N ^ 4 + 1)) := eGrid N ×ˢ Finset.univ
  have hsub : {x : UpperTri N → ℝ | ¬ IsGridLdiGood N x K t} ⊆
      ⋃ p ∈ Gset, {x | ¬ IsLdiGood N x ((p.1 : ℂ) + (etaSeq N p.2 : ℂ) * I) K t} := by
    intro x hx
    rw [Set.mem_ofPred_eq, isGridLdiGood_def] at hx
    push Not at hx
    obtain ⟨E, hE, j, hfail⟩ := hx
    exact Set.mem_biUnion (x := (E, j)) (Finset.mem_product.mpr ⟨hE, Finset.mem_univ j⟩) hfail
  have hCnn : 0 ≤ ldiUnionConst K q μ * (N : ℝ) ^ (K + 2) / t ^ (2 * q) := by
    rw [ldiUnionConst_def, schurLDIConst_def, diagQuadLDIConst_def]
    have hB1 := lt_of_lt_of_le zero_lt_one (one_le_wignerMomentBound μ q)
    have hB2 := lt_of_lt_of_le zero_lt_one (one_le_wignerMomentBound μ (2 * q))
    have h1 := (linearComplexLDIConst_pos q hB1).le
    have h2 := (linearComplexLDIConst_pos q
      (by positivity : 0 < 2 ^ (2 * q + 1) * wignerMomentBound μ (2 * q) ^ (2 * q))).le
    have h3 := (offDiagQuadLDIConst_pos q hB2).le
    positivity
  have heGrid_card : (eGrid N).card ≤ 2 * N ^ 5 + 1 := by
    rw [eGrid_def]
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    have h1 : ((N : ℤ) * (N : ℤ) ^ 4 + 1 - -(N : ℤ) * (N : ℤ) ^ 4) =
        ((2 * N ^ 5 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hGcard : (Gset.card : ℝ) ≤ 33 * (N : ℝ) ^ 9 := by
    have h1 : Gset.card = (eGrid N).card * (10 * N ^ 4 + 1) := by
      simp [Gset, Finset.card_product]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
    have hN5 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hN1
    have hcard_r : ((eGrid N).card : ℝ) ≤ 2 * (N : ℝ) ^ 5 + 1 := by exact_mod_cast heGrid_card
    rw [h1, Nat.cast_mul]
    push_cast
    calc ((eGrid N).card : ℝ) * (10 * (N : ℝ) ^ 4 + 1)
        ≤ (3 * (N : ℝ) ^ 5) * (11 * (N : ℝ) ^ 4) := by nlinarith
      _ = 33 * (N : ℝ) ^ 9 := by ring
  have hne_top : (Measure.pi ν) (⋃ p ∈ Gset,
      {x | ¬ IsLdiGood N x ((p.1 : ℂ) + (etaSeq N p.2 : ℂ) * I) K t}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    refine (measure_mono (Set.subset_univ _)).trans_eq ?_
    rw [Measure.pi_univ]
    exact Finset.prod_eq_one fun p _ ↦ (hprob p).measure_univ
  calc (Measure.pi ν).real {x : UpperTri N → ℝ | ¬ IsGridLdiGood N x K t}
      ≤ (Measure.pi ν).real (⋃ p ∈ Gset,
          {x | ¬ IsLdiGood N x ((p.1 : ℂ) + (etaSeq N p.2 : ℂ) * I) K t}) :=
        measureReal_mono hsub hne_top
    _ ≤ ∑ p ∈ Gset, (Measure.pi ν).real
          {x | ¬ IsLdiGood N x ((p.1 : ℂ) + (etaSeq N p.2 : ℂ) * I) K t} :=
        measureReal_biUnion_le_sum _ _ _
    _ ≤ ∑ _p ∈ Gset, (ldiUnionConst K q μ * (N : ℝ) ^ (K + 2) / t ^ (2 * q)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hpos : 0 < ((p.1 : ℂ) + (etaSeq N p.2 : ℂ) * I).im := by
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          exact lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (etaSeq_bounds hN p.2).1
        exact measureReal_not_isLdiGood_le hW hKN hpos hq ht
    _ = (Gset.card : ℝ) * (ldiUnionConst K q μ * (N : ℝ) ^ (K + 2) / t ^ (2 * q)) := by simp
    _ ≤ (33 * (N : ℝ) ^ 9) * (ldiUnionConst K q μ * (N : ℝ) ^ (K + 2) / t ^ (2 * q)) :=
        mul_le_mul_of_nonneg_right hGcard hCnn
    _ = 33 * ldiUnionConst K q μ * (N : ℝ) ^ (K + 11) / t ^ (2 * q) := by
        rw [show K + 11 = 9 + (K + 2) by omega, pow_add]; ring

/-- Helper: `2 * (N : ℝ) ^ (-12/5) ≤ (N : ℝ) ^ (-1/4)` for `N ≥ 2`. -/
private lemma two_mul_rpow_neg_twelve_fifths_le {N : ℕ} (hN : 2 ≤ N) :
    2 * ((N : ℝ) ^ (-(12 : ℝ) / 5)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (2 : ℝ) ≤ (N : ℝ) ^ ((43 : ℝ) / 20) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((43 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (N : ℝ) ^ ((43 : ℝ) / 20) := Real.rpow_le_rpow (by norm_num) hN2 (by norm_num)
  calc 2 * (N : ℝ) ^ (-(12 : ℝ) / 5)
      ≤ (N : ℝ) ^ ((43 : ℝ) / 20) * (N : ℝ) ^ (-(12 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hNpos _).le
    _ = (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [← Real.rpow_add hNpos]; congr 1; norm_num

/-- **Weak local semicircle law on the entire grid `eGrid N × etaSeq N`** (deterministic given
`IsGridLdiGood N x K t`). -/
theorem weakLocalLaw_on_grid {N : ℕ} (hN : 1024 ≤ N) {x : UpperTri N → ℝ} {K : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (ht_small : 7 * Real.sqrt (14 * t / (N : ℝ) ^ ((1 : ℝ) / 10)) ≤ 1 / 8)
    (hgrid : IsGridLdiGood N x K t) :
    ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
      let z := (E : ℂ) + (etaSeq N j : ℂ) * I
      let mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
      let B : ℝ := 14 * t / Real.sqrt ((N : ℝ) * etaSeq N j)
      (6 * Real.sqrt B < ‖semicircleStabilityDenom 0 1 z‖ →
        ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * B / ‖semicircleStabilityDenom 0 1 z‖) ∧
      ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤ 7 * Real.sqrt B := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNeta_last : (N : ℝ) * etaSeq N ⟨10 * N ^ 4, Nat.lt_succ_self _⟩ =
      (N : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [etaSeq_last hN1]
    calc (N : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + -(4 : ℝ) / 5) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) ^ ((1 : ℝ) / 5) := by congr 1; norm_num
  have hsqrt_last : Real.sqrt ((N : ℝ) * etaSeq N ⟨10 * N ^ 4, Nat.lt_succ_self _⟩) =
      (N : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [hNeta_last, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    congr 1; norm_num
  have hN4 : 4 ≤ (N : ℝ) * etaSeq N ⟨10 * N ^ 4, Nat.lt_succ_self _⟩ := by
    rw [hNeta_last]
    have h1024 : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (4 : ℝ) = ((1024 : ℝ) ^ ((1 : ℝ) / 5)) := by
          rw [show (1024 : ℝ) = (4 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by norm_num) h1024 (by norm_num)
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ 10 * N ^ 4),
      2 * (etaSeq N ⟨k, by omega⟩ - etaSeq N ⟨k + 1, by omega⟩) /
          (etaSeq N ⟨k, by omega⟩ * etaSeq N ⟨k + 1, by omega⟩) ≤
        Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * etaSeq N ⟨k + 1, by omega⟩)) := fun k hk ↦ by
    let k0 : Fin (10 * N ^ 4 + 1) := ⟨k, by omega⟩
    let k1 : Fin (10 * N ^ 4 + 1) := ⟨k + 1, by omega⟩
    have hdiff := (etaSeq_anti_and_step hN1 k hk).2
    have hlo0 := (etaSeq_bounds hN1 k0).1
    have hlo1 := (etaSeq_bounds hN1 k1).1
    have hhi1 := (etaSeq_bounds hN1 k1).2
    have hpos_r : 0 < (N : ℝ) ^ (-(4 : ℝ) / 5) := Real.rpow_pos_of_pos hNpos _
    have hprod_ge : ((N : ℝ) ^ (-(4 : ℝ) / 5)) ^ 2 ≤ etaSeq N k0 * etaSeq N k1 := by
      rw [sq]; exact mul_le_mul hlo0 hlo1 hpos_r.le (hpos_r.le.trans hlo0)
    have hprod_eq : ((N : ℝ) ^ (-(4 : ℝ) / 5)) ^ 2 = (N : ℝ) ^ (-(8 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
    have hN4_inv : ((N : ℝ) ^ 4)⁻¹ = (N : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg hNpos.le]; norm_cast
    have hlhs : 2 * (etaSeq N k0 - etaSeq N k1) / (etaSeq N k0 * etaSeq N k1) ≤
        2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by
      have h1 : 2 * (etaSeq N k0 - etaSeq N k1) / (etaSeq N k0 * etaSeq N k1) ≤
          2 * ((N : ℝ) ^ 4)⁻¹ / (N : ℝ) ^ (-(8 : ℝ) / 5) := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff (by norm_num))
          (Real.rpow_pos_of_pos hNpos _) (hprod_eq ▸ hprod_ge)
      refine h1.trans (le_of_eq ?_)
      rw [mul_div_assoc, hN4_inv, ← Real.rpow_sub hNpos]
      congr 2; norm_num
    have hrhs : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤
        Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * etaSeq N k1)) := by
      have hden_le : Real.sqrt ((N : ℝ) * etaSeq N k1) ≤ Real.sqrt (10 * (N : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hsqrt10 : Real.sqrt (10 * (N : ℝ)) = Real.sqrt 10 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
      have hfrac_ge : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 14 * t / Real.sqrt ((N : ℝ) * etaSeq N k1) := by
        have h14 : Real.sqrt 10 ≤ 14 * t := by
          have : Real.sqrt 10 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith
        calc (N : ℝ) ^ (-(1 : ℝ) / 2)
            = 1 / (N : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hNpos.le, ← one_div]
          _ = Real.sqrt 10 / (Real.sqrt 10 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
              field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
          _ ≤ 14 * t / Real.sqrt (10 * (N : ℝ)) := by
              rw [hsqrt10]
              exact div_le_div_of_nonneg_right h14 (by positivity)
          _ ≤ 14 * t / Real.sqrt ((N : ℝ) * etaSeq N k1) :=
              div_le_div_of_nonneg_left (by linarith)
                (Real.sqrt_pos.mpr (mul_pos hNpos (hpos_r.trans_le hlo1))) hden_le
      calc (N : ℝ) ^ (-(1 : ℝ) / 4)
          = Real.sqrt ((N : ℝ) ^ (-(1 : ℝ) / 2)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
        _ ≤ Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * etaSeq N k1)) :=
            Real.sqrt_le_sqrt hfrac_ge
    exact hlhs.trans ((two_mul_rpow_neg_twelve_fifths_le (by omega)).trans hrhs)
  intro E hE
  refine weakLocalLaw_vertical_det hN1 (etaSeq N) (etaSeq_zero hN1)
    (fun j ↦ (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 j).1)
    (fun k hk ↦ (etaSeq_anti_and_step hN1 k hk).1) ht hN4
    (by rwa [hsqrt_last]) hstep fun j ↦ ?_
  have h0 := (isGridLdiGood_def N x K t).mp hgrid E hE j
  rw [isLdiGood_def] at h0 ⊢
  exact ⟨h0.1, fun T hT ↦ h0.2.1 T (by omega), fun T hT ↦ h0.2.2 T (by omega)⟩

/-- **Continuous-domain Weak Local Semicircle Law** on `|z.re| ≤ N, N^{-4/5} ≤ z.im ≤ 10`:
deterministic consequence of `IsGridLdiGood N x K t`, extending from `eGrid N × etaSeq N` by
`O(N^{-12/5})` resolvent Lipschitz stability. -/
theorem weak_local_semicircle_law_real_wigner {N : ℕ} (hN : 1024 ≤ N)
    {x : UpperTri N → ℝ} {K : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (ht_small : 7 * Real.sqrt (14 * t / (N : ℝ) ^ ((1 : ℝ) / 10)) ≤ 1 / 8)
    (hgrid : IsGridLdiGood N x K t)
    {z : ℂ} (hE : |z.re| ≤ (N : ℝ))
    (hη_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z.im) (hη_hi : z.im ≤ 10) :
    ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤
      10 * Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * z.im)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hA := isHermitian_symmMatrixOfUpper N x
  obtain ⟨E₀, hE₀, hE_near⟩ := exists_eGrid_near hN1 hE
  obtain ⟨j, hj_near⟩ := exists_etaSeq_near hN1 hη_lo hη_hi
  let z₀ : ℂ := (E₀ : ℂ) + (etaSeq N j : ℂ) * I
  have hz_pos : 0 < z.im := (Real.rpow_pos_of_pos hNpos _).trans_le hη_lo
  have hz₀_im : z₀.im = etaSeq N j := by simp [z₀]
  have hz₀_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z₀.im := by rw [hz₀_im]; exact (etaSeq_bounds hN1 j).1
  have hz₀_pos : 0 < z₀.im := (Real.rpow_pos_of_pos hNpos _).trans_le hz₀_lo
  have hgrid_bd := (weakLocalLaw_on_grid hN ht ht_small hgrid E₀ hE₀ j).2
  have hdz : ‖z - z₀‖ ≤ 2 * ((N : ℝ) ^ 4)⁻¹ := by
    have hre : (z - z₀).re = z.re - E₀ := by simp [z₀]
    have him : (z - z₀).im = z.im - etaSeq N j := by simp [z₀]
    have htri : ‖z - z₀‖ ≤ |(z - z₀).re| + |(z - z₀).im| := by
      have h1 : z - z₀ = (((z - z₀).re : ℝ) : ℂ) + (((z - z₀).im : ℝ) : ℂ) * I :=
        (Complex.re_add_im _).symm
      calc ‖z - z₀‖ = ‖(((z - z₀).re : ℝ) : ℂ) + (((z - z₀).im : ℝ) : ℂ) * I‖ := by rw [← h1]
        _ ≤ ‖(((z - z₀).re : ℝ) : ℂ)‖ + ‖(((z - z₀).im : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |(z - z₀).re| + |(z - z₀).im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hre, him] at htri
    linarith
  have hprod_ge : (N : ℝ) ^ (-(8 : ℝ) / 5) ≤ z.im * z₀.im := by
    have hpos_r : 0 < (N : ℝ) ^ (-(4 : ℝ) / 5) := Real.rpow_pos_of_pos hNpos _
    calc (N : ℝ) ^ (-(8 : ℝ) / 5)
        = ((N : ℝ) ^ (-(4 : ℝ) / 5)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
      _ ≤ z.im * z₀.im := by rw [sq]; exact mul_le_mul hη_lo hz₀_lo hpos_r.le hz_pos.le
  have hN4_inv : ((N : ℝ) ^ 4)⁻¹ = (N : ℝ) ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg hNpos.le]; norm_cast
  have hlip_val : ‖z - z₀‖ / (z.im * z₀.im) ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by
    have h1 : ‖z - z₀‖ / (z.im * z₀.im) ≤ (2 * ((N : ℝ) ^ 4)⁻¹) / (N : ℝ) ^ (-(8 : ℝ) / 5) :=
      div_le_div₀ (by positivity) hdz (Real.rpow_pos_of_pos hNpos _) hprod_ge
    refine h1.trans (le_of_eq ?_)
    rw [mul_div_assoc, hN4_inv, ← Real.rpow_sub hNpos]
    congr 2; norm_num
  have hm_lip : ‖resolventTransform (semicircleReal 0 1) z -
      resolventTransform (semicircleReal 0 1) z₀‖ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) :=
    (je_norm_resTrans_semi_sub_le hz_pos hz₀_pos).trans hlip_val
  let mA : ℂ → ℂ := fun w ↦ ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - w • 1)⁻¹).trace
  have hmA_lip : ‖mA z - mA z₀‖ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by
    have hdiff : mA z - mA z₀ = ((N : ℂ)⁻¹) * ∑ i : Fin N,
        ((symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i) := by
      dsimp only [mA]; rw [← mul_sub, Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]; rfl
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
            ((symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ‖z - z₀‖ / (z.im * z₀.im) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have h := hA.norm_minorRes_sub_parameter_le (T := ∅) hz_pos.ne' hz₀_pos.ne' i i
          simp only [Matrix.jMinRes_empty, abs_of_pos hz_pos, abs_of_pos hz₀_pos] at h
          exact h.trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)
      _ = ‖z - z₀‖ / (z.im * z₀.im) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']
      _ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := hlip_val
  have heta_ratio : z.im ≤ 2 * etaSeq N j := by
    have h1 : ((N : ℝ) ^ 4)⁻¹ ≤ (N : ℝ) ^ (-(4 : ℝ) / 5) := by
      rw [hN4_inv]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
    have h2 : z.im - etaSeq N j ≤ ((N : ℝ) ^ 4)⁻¹ := (abs_le.mp hj_near).2
    linarith [(etaSeq_bounds hN1 j).1]
  have hB_cmp : Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * etaSeq N j)) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * z.im)) := by
    have h1 : Real.sqrt ((N : ℝ) * z.im) ≤ Real.sqrt 2 * Real.sqrt ((N : ℝ) * etaSeq N j) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : 14 * t / Real.sqrt ((N : ℝ) * etaSeq N j) ≤
        Real.sqrt 2 * (14 * t / Real.sqrt ((N : ℝ) * z.im)) := by
      rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hNpos hz_pos)),
        div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hNpos (hz₀_im ▸ hz₀_pos)))]
      nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul (Real.sqrt_nonneg 2)] at h3
    have hsq2 : Real.sqrt (Real.sqrt 2) = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow (Real.sqrt 2), Real.sqrt_eq_rpow 2, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    rwa [hsq2] at h3
  have h24_le : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 6 / 5 := by
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (6 / 5 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow
  have hlip_small : 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) ≤
      Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * z.im)) := by
    have h1 : 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) ^ ((43 : ℝ) / 20) := by
        have hN4_ge : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
          _ ≤ (4 : ℝ) ^ ((43 : ℝ) / 20) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (N : ℝ) ^ ((43 : ℝ) / 20) := Real.rpow_le_rpow (by norm_num) hN4_ge (by norm_num)
      calc 4 * (N : ℝ) ^ (-(12 : ℝ) / 5)
          ≤ (N : ℝ) ^ ((43 : ℝ) / 20) * (N : ℝ) ^ (-(12 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hNpos _).le
        _ = (N : ℝ) ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have h2 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * z.im)) := by
      have hden_le : Real.sqrt ((N : ℝ) * z.im) ≤ Real.sqrt (10 * (N : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hsqrt10 : Real.sqrt (10 * (N : ℝ)) = Real.sqrt 10 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
      have h14 : Real.sqrt 10 ≤ 14 * t := by
        have : Real.sqrt 10 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hfrac : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 14 * t / Real.sqrt ((N : ℝ) * z.im) :=
        calc (N : ℝ) ^ (-(1 : ℝ) / 2)
            = 1 / (N : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hNpos.le, ← one_div]
          _ = Real.sqrt 10 / (Real.sqrt 10 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
              field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
          _ ≤ 14 * t / Real.sqrt (10 * (N : ℝ)) := by
              rw [hsqrt10]; exact div_le_div_of_nonneg_right h14 (by positivity)
          _ ≤ 14 * t / Real.sqrt ((N : ℝ) * z.im) :=
              div_le_div_of_nonneg_left (by linarith)
                (Real.sqrt_pos.mpr (mul_pos hNpos hz_pos)) hden_le
      calc (N : ℝ) ^ (-(1 : ℝ) / 4)
          = Real.sqrt ((N : ℝ) ^ (-(1 : ℝ) / 2)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
        _ ≤ Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * z.im)) := Real.sqrt_le_sqrt hfrac
    exact h1.trans h2
  have htri : ‖mA z - resolventTransform (semicircleReal 0 1) z‖ ≤
      ‖mA z - mA z₀‖ + ‖mA z₀ - resolventTransform (semicircleReal 0 1) z₀‖ +
        ‖resolventTransform (semicircleReal 0 1) z -
          resolventTransform (semicircleReal 0 1) z₀‖ := by
    have hdecomp : mA z - resolventTransform (semicircleReal 0 1) z =
        (mA z - mA z₀) + (mA z₀ - resolventTransform (semicircleReal 0 1) z₀) -
          (resolventTransform (semicircleReal 0 1) z -
            resolventTransform (semicircleReal 0 1) z₀) := by
      ring
    rw [hdecomp]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hB_nn : 0 ≤ Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * z.im)) := Real.sqrt_nonneg _
  dsimp only [mA] at htri
  have hgrid_bd' : ‖mA z₀ - resolventTransform (semicircleReal 0 1) z₀‖ ≤
      7 * Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * etaSeq N j)) := hgrid_bd
  dsimp only [mA] at hgrid_bd'
  nlinarith [mul_le_mul_of_nonneg_right h24_le hB_nn]

end SpectralGridWeakLaw

end ProbabilityTheory

end
