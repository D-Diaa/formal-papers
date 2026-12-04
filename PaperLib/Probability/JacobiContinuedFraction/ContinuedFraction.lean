module

public import PaperLib.Probability.JacobiContinuedFraction.Basic
public import PaperLib.Probability.JacobiContinuedFraction.Orthogonal
public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import TauCeti.Analysis.Complex.Conformal.NormalFamilies

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Vitali
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Jacobi Continued Fractions, Associated Polynomials, and Convergence

This module develops finite Jacobi continued fractions for real sequences `(α, ω)` with `ω_m ≥ 0`
and Borel probability measures `μ` on `ℝ`:

1. **Bottom-up finite Jacobi continued fractions** (`ProbabilityTheory.jacobiFinite`):
   `J_k^{(0)}(z) = 0`, `J_k^{(n+1)}(z) = (z - α_k - ω_k J_{k+1}^{(n)}(z))⁻¹`, half-plane mapping,
   `‖J_k^{(n)}(z)‖ ≤ |Im z|⁻¹`, holomorphy on `ℂ \ ℝ`, `(i y) J_k^{(n+1)}(i y) → 1`, and Nevanlinna
   realization as the Cauchy transform of a unique probability measure on `ℝ`.
2. **Associated polynomials of the second kind and exact remainders**
   (`ProbabilityTheory.measureAssocPoly`, `ProbabilityTheory.jacobiFinite_zero_eq_div`):
   integral representation `Q_m(z) = ∫ (P_m(z) - P_m(t)) / (z - t) dμ(t)`, non-vanishing of
   `P_n(z)` on `ℂ \ ℝ`, convergent formula `J_0^{(n)}(z) = Q_n(z) / P_n(z)`, exact remainder
   `G_μ(z) - J_0^{(n)}(z) = (∫ P_n(t) / (z - t) dμ(t)) / P_n(z)`, and exactness at `n ≥ #supp(μ)`
   for finitely supported measures.
3. **Jacobi continued fraction convergence**
   (`ProbabilityTheory.tendsto_jacobiFinite_cauchyTransform`): geometric convergence for `‖ξ‖ ≥ 6 R`
   extended to `ℂ \ ℝ` via Vitali's convergence theorem and conjugation.
4. **Shifted continued-fraction tails** (`ProbabilityTheory.exists_tendsto_jacobiFinite_tail`,
   `ProbabilityTheory.exists_tendsto_jacobiFinite_tail_of_im_pos`): convergence of `J_k^{(n)}(ξ)`
   for every `k : ℕ`, recurrence `w_k = (ξ - α_k - ω_k w_{k+1})⁻¹`, and uniform gap `Im w_k ≤ -δ`.

## Main declarations

* `ProbabilityTheory.jacobiFinite`, `ProbabilityTheory.jacobiFinite_def`,
  `ProbabilityTheory.jacobiFinite_zero`, `ProbabilityTheory.jacobiFinite_succ`,
  `ProbabilityTheory.jacobiFinite_conj`
* `ProbabilityTheory.im_jacobiFinite_nonpos_of_im_pos`,
  `ProbabilityTheory.im_jacobiFinite_succ_neg_of_im_pos`,
  `ProbabilityTheory.norm_jacobiFinite_le_of_im_pos`,
  `ProbabilityTheory.im_jacobiFinite_nonneg_of_im_lt_zero`,
  `ProbabilityTheory.im_jacobiFinite_succ_pos_of_im_lt_zero`,
  `ProbabilityTheory.norm_jacobiFinite_le_of_im_lt_zero`,
  `ProbabilityTheory.norm_jacobiFinite_le_of_im_ne_zero`,
  `ProbabilityTheory.jacobiFinite_succ_ne_zero_of_im_ne_zero`
* `ProbabilityTheory.differentiableOn_jacobiFinite`,
  `ProbabilityTheory.isLocallyBoundedOn_jacobiFinite_upperHalfPlane`,
  `ProbabilityTheory.tendsto_mul_I_mul_jacobiFinite`,
  `ProbabilityTheory.existsUnique_measure_cauchyTransform_eq_jacobiFinite`
* `ProbabilityTheory.measureAssocPoly`, `ProbabilityTheory.measureAssocPoly_def`,
  `ProbabilityTheory.measureAssocPoly_zero`, `ProbabilityTheory.measureAssocPoly_one`,
  `ProbabilityTheory.measureAssocPoly_add_two`,
  `ProbabilityTheory.eval_measureAssocPoly_eq_integral`
* `ProbabilityTheory.aeval_measureOrthogPoly_ne_zero`, `ProbabilityTheory.jacobiFinite_zero_eq_div`,
  `ProbabilityTheory.cauchyTransform_sub_jacobiFinite_zero`,
  `ProbabilityTheory.jacobiFinite_zero_eq_cauchyTransform_of_finite_support`
* `ProbabilityTheory.tendsto_jacobiFinite_cauchyTransform`,
  `ProbabilityTheory.exists_tendsto_jacobiFinite_tail`,
  `ProbabilityTheory.jacobiFinite_tail_limit_recurrence`,
  `ProbabilityTheory.im_jacobiFinite_tail_limit_le_neg`,
  `ProbabilityTheory.exists_tendsto_jacobiFinite_tail_of_im_pos`
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set Polynomial PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal

namespace ProbabilityTheory

/-! ### Finite Jacobi continued fractions: half-plane mapping, holomorphy, and Nevanlinna law -/

/-- Bottom-up finite Jacobi continued fraction `J_k^{(n)}(z)` of depth `n` starting at level `k`
for real sequences `(α, ω)`: `J_k^{(0)}(z) = 0` and
`J_k^{(n+1)}(z) = (z - α_k - ω_k J_{k+1}^{(n)}(z))⁻¹`. -/
def jacobiFinite (α ω : ℕ → ℝ) (k : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, z => (z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.jacobiFinite`. -/
theorem jacobiFinite_def (α ω : ℕ → ℝ) (k n : ℕ) (z : ℂ) :
    jacobiFinite α ω k n z = match n with
      | 0 => 0
      | m + 1 => (z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) m z)⁻¹ := by
  cases n <;> simp [jacobiFinite]

/-- Base case `jacobiFinite α ω k 0 z = 0`. -/
@[simp, grind =]
theorem jacobiFinite_zero (α ω : ℕ → ℝ) (k : ℕ) (z : ℂ) : jacobiFinite α ω k 0 z = 0 := by
  rw [jacobiFinite]

/-- Recursive step `jacobiFinite α ω k (n + 1) z`. -/
@[simp, grind =]
theorem jacobiFinite_succ (α ω : ℕ → ℝ) (k n : ℕ) (z : ℂ) :
    jacobiFinite α ω k (n + 1) z =
      (z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z)⁻¹ := by
  rw [jacobiFinite]

/-- Schwarz conjugation symmetry `J_k^{(n)}(\bar{z}) = \overline{J_k^{(n)}(z)}`. -/
theorem jacobiFinite_conj (α ω : ℕ → ℝ) (k n : ℕ) (z : ℂ) :
    jacobiFinite α ω k n (conj z) = conj (jacobiFinite α ω k n z) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      simp only [jacobiFinite_succ, ih (k + 1), map_inv₀, map_sub, map_mul, Complex.conj_ofReal]

private lemma jacobiFinite_upperHalfPlane_props {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m) :
    ∀ (n k : ℕ) {z : ℂ}, 0 < z.im →
      (jacobiFinite α ω k n z).im ≤ 0 ∧
        (0 < n → (jacobiFinite α ω k n z).im < 0) ∧
        ‖jacobiFinite α ω k n z‖ ≤ z.im⁻¹
  | 0, k, z, hz => by simp [jacobiFinite_zero, hz.le]
  | n + 1, k, z, hz => by
      obtain ⟨him_ih, _, _⟩ := jacobiFinite_upperHalfPlane_props hω n (k + 1) hz
      set d := z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z
      have hd_im : z.im ≤ d.im := by
        dsimp only [d]; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
          Complex.ofReal_re, zero_mul, add_zero]
        linarith only [mul_nonpos_of_nonneg_of_nonpos (hω k) him_ih]
      have hd_pos : 0 < d.im := lt_of_lt_of_le hz hd_im
      have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd_pos; exact lt_irrefl 0 hd_pos
      have hsucc_im : (jacobiFinite α ω k (n + 1) z).im < 0 := by
        rw [jacobiFinite_succ]; change (d⁻¹).im < 0; rw [Complex.inv_im, neg_div, neg_lt_zero]
        exact div_pos hd_pos (Complex.normSq_pos.mpr hd_ne)
      have hnorm_d : z.im ≤ ‖d‖ := hd_im.trans ((abs_of_pos hd_pos) ▸ Complex.abs_im_le_norm d)
      refine ⟨hsucc_im.le, fun _ ↦ hsucc_im, ?_⟩
      rw [jacobiFinite_succ]; change ‖d⁻¹‖ ≤ z.im⁻¹; rw [norm_inv]; exact inv_anti₀ hz hnorm_d

/-- On `ℂ⁺`, `jacobiFinite α ω k n z` has nonpositive imaginary part when `∀ m, 0 ≤ ω m`. -/
theorem im_jacobiFinite_nonpos_of_im_pos {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : 0 < z.im) : (jacobiFinite α ω k n z).im ≤ 0 :=
  (jacobiFinite_upperHalfPlane_props hω n k hz).1

/-- On `ℂ⁺`, `jacobiFinite α ω k (n + 1) z` has strictly negative imaginary part when
`∀ m, 0 ≤ ω m`. -/
theorem im_jacobiFinite_succ_neg_of_im_pos {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : 0 < z.im) : (jacobiFinite α ω k (n + 1) z).im < 0 :=
  (jacobiFinite_upperHalfPlane_props hω (n + 1) k hz).2.1 (Nat.succ_pos n)

/-- On `ℂ⁺`, `‖jacobiFinite α ω k n z‖ ≤ (Im z)⁻¹` when `∀ m, 0 ≤ ω m`. -/
theorem norm_jacobiFinite_le_of_im_pos {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : 0 < z.im) : ‖jacobiFinite α ω k n z‖ ≤ z.im⁻¹ :=
  (jacobiFinite_upperHalfPlane_props hω n k hz).2.2

/-- On `ℂ⁻`, `jacobiFinite α ω k n z` has nonnegative imaginary part when `∀ m, 0 ≤ ω m`. -/
theorem im_jacobiFinite_nonneg_of_im_lt_zero {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : z.im < 0) : 0 ≤ (jacobiFinite α ω k n z).im := by
  have hconj : 0 < (conj z).im := by simpa using neg_pos.mpr hz
  have h1 := im_jacobiFinite_nonpos_of_im_pos (α := α) hω k n hconj
  rw [jacobiFinite_conj, Complex.conj_im] at h1; linarith

/-- On `ℂ⁻`, `jacobiFinite α ω k (n + 1) z` has strictly positive imaginary part when
`∀ m, 0 ≤ ω m`. -/
theorem im_jacobiFinite_succ_pos_of_im_lt_zero {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : z.im < 0) : 0 < (jacobiFinite α ω k (n + 1) z).im := by
  have hconj : 0 < (conj z).im := by simpa using neg_pos.mpr hz
  have h1 := im_jacobiFinite_succ_neg_of_im_pos (α := α) hω k n hconj
  rw [jacobiFinite_conj, Complex.conj_im] at h1; linarith

/-- On `ℂ⁻`, `‖jacobiFinite α ω k n z‖ ≤ (-Im z)⁻¹` when `∀ m, 0 ≤ ω m`. -/
theorem norm_jacobiFinite_le_of_im_lt_zero {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : z.im < 0) : ‖jacobiFinite α ω k n z‖ ≤ (-z.im)⁻¹ := by
  have hconj : 0 < (conj z).im := by simpa using neg_pos.mpr hz
  simpa [jacobiFinite_conj] using norm_jacobiFinite_le_of_im_pos (α := α) hω k n hconj

/-- On `ℂ \ ℝ`, `‖jacobiFinite α ω k n z‖ ≤ |Im z|⁻¹` when `∀ m, 0 ≤ ω m`. -/
theorem norm_jacobiFinite_le_of_im_ne_zero {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : z.im ≠ 0) : ‖jacobiFinite α ω k n z‖ ≤ |z.im|⁻¹ := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · rw [abs_of_neg hneg]; exact norm_jacobiFinite_le_of_im_lt_zero hω k n hneg
  · rw [abs_of_pos hpos]; exact norm_jacobiFinite_le_of_im_pos hω k n hpos

/-- For `n ≥ 1` and `z.im ≠ 0`, `jacobiFinite α ω k (n + 1) z ≠ 0` when `∀ m, 0 ≤ ω m`. -/
theorem jacobiFinite_succ_ne_zero_of_im_ne_zero {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : z.im ≠ 0) : jacobiFinite α ω k (n + 1) z ≠ 0 := by
  intro h0; rcases lt_or_gt_of_ne hz with hneg | hpos
  · have := im_jacobiFinite_succ_pos_of_im_lt_zero (α := α) hω k n hneg
    rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this
  · have := im_jacobiFinite_succ_neg_of_im_pos (α := α) hω k n hpos
    rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this

/-- When `∀ m, 0 ≤ ω m`, `jacobiFinite α ω k n` is complex-differentiable on
`{z : ℂ | z.im ≠ 0}`. -/
theorem differentiableOn_jacobiFinite {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m) (k n : ℕ) :
    DifferentiableOn ℂ (jacobiFinite α ω k n) {z : ℂ | z.im ≠ 0} := by
  induction n generalizing k with
  | zero => simp [jacobiFinite]
  | succ n ih =>
      have hnum : DifferentiableOn ℂ
          (fun z : ℂ ↦ z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z)
          {z : ℂ | z.im ≠ 0} :=
        (differentiableOn_id.sub (differentiableOn_const _)).sub
          ((differentiableOn_const _).mul (ih (k + 1)))
      have hne : ∀ z ∈ ({z : ℂ | z.im ≠ 0} : Set ℂ),
          z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z ≠ 0 := fun z hz h0 ↦ by
        have hsucc := jacobiFinite_succ_ne_zero_of_im_ne_zero (α := α) hω k n hz
        rw [jacobiFinite_succ, h0, inv_zero] at hsucc; exact hsucc rfl
      exact hnum.inv hne

/-- The sequence `n ↦ jacobiFinite α ω k n` is locally bounded on the upper half-plane when
`∀ m, 0 ≤ ω m`. -/
theorem isLocallyBoundedOn_jacobiFinite_upperHalfPlane {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k : ℕ) :
    TauCeti.IsLocallyBoundedOn (fun n : ℕ ↦ jacobiFinite α ω k n)
      UpperHalfPlane.upperHalfPlaneSet := by
  refine TauCeti.isLocallyBoundedOn_def.mpr fun K hKsub hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, by simp⟩
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
    exact ⟨z₀.im⁻¹, fun n z hzK ↦
      (norm_jacobiFinite_le_of_im_pos hω k n (hKsub hzK)).trans
        (inv_anti₀ (hKsub hz₀K) (hz₀_min hzK))⟩

/-- Asymptotic at infinity along the imaginary axis:
`(i y) * jacobiFinite α ω k (n + 1) (i y) → 1` as `y → +∞` when `∀ m, 0 ≤ ω m`. -/
theorem tendsto_mul_I_mul_jacobiFinite {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m) (k n : ℕ) :
    Tendsto
      (fun y : ℝ ↦ ((y : ℂ) * Complex.I) * jacobiFinite α ω k (n + 1) ((y : ℂ) * Complex.I))
      atTop (𝓝 (1 : ℂ)) := by
  have hinv_y : Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; simp [abs_of_pos hy]
  have hw_zero : Tendsto (fun y : ℝ ↦ jacobiFinite α ω (k + 1) n ((y : ℂ) * Complex.I))
      atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have him : 0 < ((y : ℂ) * Complex.I).im := by simpa using hy
    simpa using norm_jacobiFinite_le_of_im_pos hω (k + 1) n him
  have hden : Tendsto (fun y : ℝ ↦ (1 : ℂ) - (α k : ℂ) * ((y : ℂ) * Complex.I)⁻¹ -
      (ω k : ℂ) * (jacobiFinite α ω (k + 1) n ((y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)⁻¹))
      atTop (𝓝 ((1 : ℂ) - (α k : ℂ) * 0 - (ω k : ℂ) * (0 * 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_y)).sub
      (tendsto_const_nhds.mul (hw_zero.mul hinv_y))
  simp only [mul_zero, sub_zero] at hden
  have hinv := hden.inv₀ one_ne_zero; rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hyI : (y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  rw [jacobiFinite_succ]; set z := (y : ℂ) * Complex.I
  have h1 : (1 : ℂ) - (α k : ℂ) * z⁻¹ - (ω k : ℂ) * (jacobiFinite α ω (k + 1) n z * z⁻¹) =
      (z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z) * z⁻¹ := by field_simp [hyI]
  rw [h1, mul_inv, inv_inv, mul_comm]

/-- **Nevanlinna realization of finite Jacobi continued fractions**: when `∀ m, 0 ≤ ω m`, there
exists a unique Borel probability measure `ν` on `ℝ` whose Cauchy transform agrees on `ℂ⁺` with
`jacobiFinite α ω k (n + 1)`. -/
theorem existsUnique_measure_cauchyTransform_eq_jacobiFinite {α ω : ℕ → ℝ}
    (hω : ∀ m : ℕ, 0 ≤ ω m) (k n : ℕ) :
    ∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ z : ℂ, 0 < z.im → cauchyTransform ν z = jacobiFinite α ω k (n + 1) z :=
  existsUnique_isProbabilityMeasure_cauchyTransform_eq
    ((differentiableOn_jacobiFinite hω k (n + 1)).mono fun _ hz ↦ ne_of_gt hz)
    (fun _ hz ↦ (im_jacobiFinite_succ_neg_of_im_pos hω k n hz).le)
    (tendsto_mul_I_mul_jacobiFinite hω k n)

/-! ### Associated polynomials of the second kind and convergent rationals -/

/-- Associated polynomials of the second kind `Q_m` attached to a Borel measure `μ` on `ℝ`:
`Q_0 = 0`, `Q_1 = 1`, and `Q_{m+2} = (X - α_{m+1}) Q_{m+1} - ω_m Q_m`. -/
def measureAssocPoly (μ : Measure ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    (X - C (jacobiAlpha μ (m + 1))) * measureAssocPoly μ (m + 1) -
      C (jacobiOmega μ m) * measureAssocPoly μ m

/-- Definitional unfolding of `ProbabilityTheory.measureAssocPoly`. -/
theorem measureAssocPoly_def (μ : Measure ℝ) (m : ℕ) :
    measureAssocPoly μ m = match m with
      | 0 => 0
      | 1 => 1
      | k + 2 =>
        (X - C (jacobiAlpha μ (k + 1))) * measureAssocPoly μ (k + 1) -
          C (jacobiOmega μ k) * measureAssocPoly μ k := by
  rcases m with _ | _ | k <;> simp [measureAssocPoly]

/-- `measureAssocPoly μ 0 = 0`. -/
@[simp, grind =]
theorem measureAssocPoly_zero (μ : Measure ℝ) : measureAssocPoly μ 0 = 0 := by rw [measureAssocPoly]

/-- `measureAssocPoly μ 1 = 1`. -/
@[simp, grind =]
theorem measureAssocPoly_one (μ : Measure ℝ) : measureAssocPoly μ 1 = 1 := by rw [measureAssocPoly]

/-- Three-term recurrence `Q_{m+2} = (X - α_{m+1}) Q_{m+1} - ω_m Q_m` for `measureAssocPoly`. -/
theorem measureAssocPoly_add_two (μ : Measure ℝ) (m : ℕ) :
    measureAssocPoly μ (m + 2) =
      (X - C (jacobiAlpha μ (m + 1))) * measureAssocPoly μ (m + 1) -
        C (jacobiOmega μ m) * measureAssocPoly μ m := by rw [measureAssocPoly]

private def jacobiDenom (α ω : ℕ → ℝ) (k : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (α k)
  | m + 2 =>
    (X - C (α (k + m + 1))) * jacobiDenom α ω k (m + 1) -
      C (ω (k + m)) * jacobiDenom α ω k m

private def jacobiNumer (α ω : ℕ → ℝ) (k : ℕ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    (X - C (α (k + m + 1))) * jacobiNumer α ω k (m + 1) -
      C (ω (k + m)) * jacobiNumer α ω k m

private lemma jacobiDenom_and_numer_shift (α ω : ℕ → ℝ) (k n : ℕ) :
    jacobiDenom α ω k (n + 1) =
      (X - C (α k)) * jacobiDenom α ω (k + 1) n - C (ω k) * jacobiNumer α ω (k + 1) n ∧
    jacobiNumer α ω k (n + 1) = jacobiDenom α ω (k + 1) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | m
      · simp [jacobiDenom, jacobiNumer]
      · simp only [jacobiDenom, jacobiNumer, add_zero]; exact ⟨by ring, by ring⟩
      · obtain ⟨ih0_B, ih0_A⟩ := ih m (by omega)
        obtain ⟨ih1_B, ih1_A⟩ := ih (m + 1) (by omega)
        refine ⟨?_, ?_⟩
        · change (X - C (α (k + (m + 1) + 1))) * jacobiDenom α ω k (m + 2) -
              C (ω (k + (m + 1))) * jacobiDenom α ω k (m + 1) =
            (X - C (α k)) * ((X - C (α (k + 1 + m + 1))) * jacobiDenom α ω (k + 1) (m + 1) -
              C (ω (k + 1 + m)) * jacobiDenom α ω (k + 1) m) -
            C (ω k) * ((X - C (α (k + 1 + m + 1))) * jacobiNumer α ω (k + 1) (m + 1) -
              C (ω (k + 1 + m)) * jacobiNumer α ω (k + 1) m)
          rw [ih1_B, ih0_B, show k + (m + 1) + 1 = k + 1 + m + 1 by omega,
            show k + (m + 1) = k + 1 + m by omega]; ring
        · change (X - C (α (k + (m + 1) + 1))) * jacobiNumer α ω k (m + 2) -
              C (ω (k + (m + 1))) * jacobiNumer α ω k (m + 1) =
            (X - C (α (k + 1 + m + 1))) * jacobiDenom α ω (k + 1) (m + 1) -
              C (ω (k + 1 + m)) * jacobiDenom α ω (k + 1) m
          rw [ih1_A, ih0_A, show k + (m + 1) + 1 = k + 1 + m + 1 by omega,
            show k + (m + 1) = k + 1 + m by omega]

private lemma jacobiFinite_eq_aeval_div {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    Polynomial.aeval z (jacobiDenom α ω k n) ≠ 0 ∧
      jacobiFinite α ω k n z =
        Polynomial.aeval z (jacobiNumer α ω k n) / Polynomial.aeval z (jacobiDenom α ω k n) := by
  induction n generalizing k with
  | zero => simp [jacobiDenom, jacobiNumer]
  | succ n ih =>
      obtain ⟨hB1, hJ1⟩ := ih (k + 1)
      obtain ⟨hshift_B, hshift_A⟩ := jacobiDenom_and_numer_shift α ω k n
      have hstep : z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z =
          Polynomial.aeval z (jacobiDenom α ω k (n + 1)) /
            Polynomial.aeval z (jacobiDenom α ω (k + 1) n) := by
        rw [hJ1, hshift_B]; simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
        field_simp [hB1]
      have hne_step : z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) n z ≠ 0 := fun h0 ↦ by
        have hsucc := jacobiFinite_succ_ne_zero_of_im_ne_zero (α := α) hω k n hz
        rw [jacobiFinite_succ, h0, inv_zero] at hsucc; exact hsucc rfl
      rw [hstep] at hne_step
      refine ⟨left_ne_zero_of_mul hne_step, ?_⟩
      rw [jacobiFinite_succ, hstep, inv_div, hshift_A]

private lemma jacobiDenom_zero_eq_measureOrthogPoly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : jacobiDenom (jacobiAlpha μ) (jacobiOmega μ) 0 n = measureOrthogPoly μ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | m
      · simp [jacobiDenom]
      · simp [jacobiDenom, measureOrthogPoly_one, jacobiAlpha_zero]
      · dsimp only [jacobiDenom]; simp only [zero_add]
        rw [ih (m + 1) (by omega), ih m (by omega), measureOrthogPoly_add_two]

private lemma jacobiNumer_zero_eq_measureAssocPoly (μ : Measure ℝ) (n : ℕ) :
    jacobiNumer (jacobiAlpha μ) (jacobiOmega μ) 0 n = measureAssocPoly μ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | m
      · simp [jacobiNumer]
      · simp [jacobiNumer]
      · dsimp only [jacobiNumer]; simp only [zero_add]
        rw [ih (m + 1) (by omega), ih m (by omega), measureAssocPoly_add_two]

/-- Every monic orthogonal polynomial `measureOrthogPoly μ n` is nonvanishing on `ℂ \ ℝ`. -/
theorem aeval_measureOrthogPoly_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) : Polynomial.aeval z (measureOrthogPoly μ n) ≠ 0 := by
  rw [← jacobiDenom_zero_eq_measureOrthogPoly]
  exact (jacobiFinite_eq_aeval_div (jacobiOmega_nonneg μ) 0 n hz).1

/-- **Numerator-denominator convergent identity**: for `z ∈ ℂ \ ℝ`,
`jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n z = Q_n(z) / P_n(z)`. -/
theorem jacobiFinite_zero_eq_div (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n z =
      Polynomial.aeval z (measureAssocPoly μ n) / Polynomial.aeval z (measureOrthogPoly μ n) := by
  rw [← jacobiNumer_zero_eq_measureAssocPoly, ← jacobiDenom_zero_eq_measureOrthogPoly]
  exact (jacobiFinite_eq_aeval_div (jacobiOmega_nonneg μ) 0 n hz).2

private lemma aeval_ofReal_eq (P : ℝ[X]) (t : ℝ) :
    Polynomial.aeval (t : ℂ) P = ((P.eval t : ℝ) : ℂ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.coe_algebraMap]

private lemma sub_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : z - (t : ℂ) ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
  exact hz this

private lemma integrable_eval_real {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P : ℝ[X]) :
    Integrable (fun t : ℝ ↦ P.eval t) μ := by
  rw [show (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i from
    funext P.eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ ↦ (hmom i).const_mul _

private lemma integrable_aeval_div_sub {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P : ℝ[X]) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ Polynomial.aeval (t : ℂ) P / (z - (t : ℂ))) μ := by
  have heval_cont : Continuous (fun t : ℝ ↦ P.eval t) := by
    rw [show (fun t : ℝ ↦ P.eval t) =
        fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i from
      funext P.eval_eq_sum_range]; fun_prop
  have hcont : Continuous (fun t : ℝ ↦ Polynomial.aeval (t : ℂ) P / (z - (t : ℂ))) := by
    simp_rw [aeval_ofReal_eq]
    exact (Complex.continuous_ofReal.comp heval_cont).div
      (continuous_const.sub Complex.continuous_ofReal) (sub_ofReal_ne_zero hz)
  refine ((integrable_eval_real hmom P).norm.const_mul |z.im|⁻¹).mono' hcont.aestronglyMeasurable
    (ae_of_all μ fun t ↦ ?_)
  rw [norm_div, aeval_ofReal_eq, Complex.norm_real, div_eq_inv_mul]
  have hden : |z.im| ≤ ‖z - (t : ℂ)‖ := by simpa using Complex.abs_im_le_norm (z - (t : ℂ))
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr hz) hden) (norm_nonneg _)

private lemma integrable_inv_sub_of_im_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z.im ≠ 0) : Integrable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) μ :=
  (integrable_resolvent_of_im_ne_zero (μ := μ) hz).neg.congr (ae_of_all μ fun t ↦ by
    simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub])

/-- **Integral representation of associated polynomials**: for a moment-finite probability
measure `μ` and `z ∈ ℂ \ ℝ`, `Q_m(z) = ∫ (P_m(z) - P_m(t)) / (z - t) dμ(t)`. -/
theorem eval_measureAssocPoly_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (m : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    Polynomial.aeval z (measureAssocPoly μ m) =
      ∫ t : ℝ,
        (Polynomial.aeval z (measureOrthogPoly μ m) -
          Polynomial.aeval (t : ℂ) (measureOrthogPoly μ m)) / (z - (t : ℂ)) ∂μ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | _ | k
      · simp
      · rw [measureAssocPoly_one, map_one, measureOrthogPoly_one]
        simp only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
        set c := ((∫ x : ℝ, x ∂μ : ℝ) : ℂ)
        have hfn : (fun t : ℝ ↦ (z - c - ((t : ℂ) - c)) / (z - (t : ℂ))) = fun _ ↦ (1 : ℂ) := by
          ext t; rw [show z - c - ((t : ℂ) - c) = z - (t : ℂ) by ring,
            div_self (sub_ofReal_ne_zero hz t)]
        rw [hfn, integral_const, probReal_univ, one_smul]
      · rw [measureAssocPoly_add_two]
        simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
        rw [ih (k + 1) (by omega), ih k (by omega)]
        set α := (jacobiAlpha μ (k + 1) : ℂ); set ω := (jacobiOmega μ k : ℂ)
        have hint_diff (j : ℕ) : Integrable (fun t : ℝ ↦
            (Polynomial.aeval z (measureOrthogPoly μ j) -
              Polynomial.aeval (t : ℂ) (measureOrthogPoly μ j)) / (z - (t : ℂ))) μ := by
          simp_rw [sub_div, div_eq_mul_inv (Polynomial.aeval z _) _]
          exact ((integrable_inv_sub_of_im_ne_zero hz).const_mul _).sub
            (integrable_aeval_div_sub hmom _ hz)
        have hint_P1 : Integrable
            (fun t : ℝ ↦ Polynomial.aeval (t : ℂ) (measureOrthogPoly μ (k + 1))) μ := by
          simp_rw [aeval_ofReal_eq]; exact (integrable_eval_real hmom _).ofReal (𝕜 := ℂ)
        have h_orth : ∫ t : ℝ, Polynomial.aeval (t : ℂ) (measureOrthogPoly μ (k + 1)) ∂μ = 0 := by
          simp_rw [aeval_ofReal_eq, integral_complex_ofReal]
          have h0 := integral_eval_mul_measureOrthogPoly_of_natDegree_lt hmom
            (Nat.succ_pos k) (R := 1) (by simp)
          simp only [eval_one, one_mul] at h0; rw [h0, Complex.ofReal_zero]
        have hsplit : (fun t : ℝ ↦
            (Polynomial.aeval z (measureOrthogPoly μ (k + 2)) -
              Polynomial.aeval (t : ℂ) (measureOrthogPoly μ (k + 2))) / (z - (t : ℂ))) =
            fun t : ℝ ↦
              ((z - α) * ((Polynomial.aeval z (measureOrthogPoly μ (k + 1)) -
                Polynomial.aeval (t : ℂ) (measureOrthogPoly μ (k + 1))) / (z - (t : ℂ))) -
              ω * ((Polynomial.aeval z (measureOrthogPoly μ k) -
                Polynomial.aeval (t : ℂ) (measureOrthogPoly μ k)) / (z - (t : ℂ)))) +
              Polynomial.aeval (t : ℂ) (measureOrthogPoly μ (k + 1)) := by
          ext t; have hne := sub_ofReal_ne_zero hz t; rw [measureOrthogPoly_add_two]
          simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap, α, ω]
          field_simp [hne]; ring
        have hint12 : Integrable (fun t : ℝ ↦
            (z - α) * ((Polynomial.aeval z (measureOrthogPoly μ (k + 1)) -
              Polynomial.aeval (t : ℂ) (measureOrthogPoly μ (k + 1))) / (z - (t : ℂ))) -
            ω * ((Polynomial.aeval z (measureOrthogPoly μ k) -
              Polynomial.aeval (t : ℂ) (measureOrthogPoly μ k)) / (z - (t : ℂ)))) μ :=
          ((hint_diff (k + 1)).const_mul (z - α)).sub ((hint_diff k).const_mul ω)
        rw [hsplit, integral_add hint12 hint_P1,
          integral_sub ((hint_diff (k + 1)).const_mul (z - α)) ((hint_diff k).const_mul ω),
          integral_const_mul, integral_const_mul, h_orth, add_zero]

/-- **Exact continued-fraction remainder identity**: for a moment-finite probability measure
`μ` and `z ∈ ℂ \ ℝ`,
`G_μ(z) - J_0^{(n)}(z) = (∫ P_n(t) / (z - t) dμ(t)) / P_n(z)`. -/
theorem cauchyTransform_sub_jacobiFinite_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransform μ z - jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n z =
      (∫ t : ℝ, Polynomial.aeval (t : ℂ) (measureOrthogPoly μ n) / (z - (t : ℂ)) ∂μ) /
        Polynomial.aeval z (measureOrthogPoly μ n) := by
  have hQ := eval_measureAssocPoly_eq_integral hmom n hz
  simp_rw [sub_div, div_eq_mul_inv (Polynomial.aeval z _) _] at hQ
  rw [integral_sub ((integrable_inv_sub_of_im_ne_zero hz).const_mul _)
    (integrable_aeval_div_sub hmom _ hz), integral_const_mul, ← cauchyTransform_eq_integral] at hQ
  rw [jacobiFinite_zero_eq_div μ n hz, hQ, sub_div,
    mul_div_cancel_left₀ _ (aeval_measureOrthogPoly_ne_zero μ n hz)]
  ring

/-- **Finite-support exactness**: if `μ.support` is finite with `μ.support.ncard ≤ n`, then
`jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n z = cauchyTransform μ z` for all `z ∈ ℂ \ ℝ`. -/
theorem jacobiFinite_zero_eq_cauchyTransform_of_finite_support {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hfin : μ.support.Finite) {n : ℕ}
    (hn : μ.support.ncard ≤ n) {z : ℂ} (hz : z.im ≠ 0) :
    jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n z = cauchyTransform μ z := by
  have hmom := integrable_pow_of_isCompact_measureSupport hfin.isCompact
  have hvan := eval_measureOrthogPoly_eq_zero_of_ncard_support_le hmom hfin hn
  have hint_zero :
      ∫ t : ℝ, Polynomial.aeval (t : ℂ) (measureOrthogPoly μ n) / (z - (t : ℂ)) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with t ht
    rw [Pi.zero_apply, aeval_ofReal_eq, hvan t ht, Complex.ofReal_zero, zero_div]
  have hrem := cauchyTransform_sub_jacobiFinite_zero hmom n hz
  rw [hint_zero, zero_div] at hrem
  exact (sub_eq_zero.mp hrem).symm

/-! ### Convergence of Jacobi continued fractions and shifted tails -/

private lemma exists_radius_subset_Icc {μ : Measure ℝ} (hsupp : IsCompact μ.support) :
    ∃ R : ℝ, 1 ≤ R ∧ μ (Set.Icc (-R) R)ᶜ = 0 := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.exists_norm_le
  refine ⟨max R₀ 1, le_max_right _ _, measure_mono_null (fun x hx ↦ ?_)
    Measure.measure_compl_support⟩
  intro hxs; apply hx; rw [Set.mem_Icc, ← abs_le]; exact (hR₀ x hxs).trans (le_max_left _ _)

private lemma norm_sub_sub_mul_le (ξ w : ℂ) (α : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    ‖ξ - (α : ℂ) - (ω : ℂ) * w‖ ≤ ‖ξ‖ + |α| + ω * ‖w‖ := by
  calc ‖ξ - (α : ℂ) - (ω : ℂ) * w‖ ≤ ‖ξ - (α : ℂ)‖ + ‖(ω : ℂ) * w‖ := norm_sub_le _ _
    _ ≤ (‖ξ‖ + |α|) + ω * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hω]
        exact add_le_add
          (by simpa [Complex.norm_real, Real.norm_eq_abs] using norm_sub_le ξ (α : ℂ)) le_rfl

private lemma norm_aeval_measureOrthogPoly_le_on_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 1 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (-R) R) (n : ℕ) :
    ‖Polynomial.aeval (t : ℂ) (measureOrthogPoly μ n)‖ ≤ (3 * R) ^ n := by
  have ht_abs : |t| ≤ R := abs_le.mpr ht
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · rw [measureOrthogPoly_one, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap,
          ← jacobiAlpha_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, pow_one]
        have hα := abs_jacobiAlpha_le (zero_le_one.trans hR) hsupp 0
        exact (abs_sub _ _).trans (by linarith)
      · rw [measureOrthogPoly_add_two]
        simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
        have hα := abs_jacobiAlpha_le (zero_le_one.trans hR) hsupp (k + 1)
        have hω := jacobiOmega_le_sq (zero_le_one.trans hR) hsupp k
        have hta : ‖(t : ℂ) - (jacobiAlpha μ (k + 1) : ℂ)‖ ≤ 2 * R := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith)
        calc ‖((t : ℂ) - (jacobiAlpha μ (k + 1) : ℂ)) *
              Polynomial.aeval (t : ℂ) (measureOrthogPoly μ (k + 1)) -
              (jacobiOmega μ k : ℂ) * Polynomial.aeval (t : ℂ) (measureOrthogPoly μ k)‖
            ≤ (2 * R) * (3 * R) ^ (k + 1) + R ^ 2 * (3 * R) ^ k := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (jacobiOmega_nonneg μ k)]
              exact add_le_add (mul_le_mul hta (ih (k + 1) (by omega)) (norm_nonneg _)
                (by positivity)) (mul_le_mul hω (ih k (by omega)) (norm_nonneg _) (by positivity))
          _ ≤ (3 * R) ^ (k + 2) := by
              have hpos : 0 ≤ R ^ 2 * (3 * R) ^ k := by positivity
              linarith [show (2 * R) * (3 * R) ^ (k + 1) + R ^ 2 * (3 * R) ^ k =
                7 * R ^ 2 * (3 * R) ^ k by ring,
                show (3 * R) ^ (k + 2) = 9 * R ^ 2 * (3 * R) ^ k by ring]

private lemma norm_aeval_measureOrthogPoly_ge_outer {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 1 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {z : ℂ}
    (hz : 6 * R ≤ ‖z‖) (n : ℕ) :
    (4 * R) ^ n ≤ ‖Polynomial.aeval z (measureOrthogPoly μ n)‖ ∧
      (4 * R) * ‖Polynomial.aeval z (measureOrthogPoly μ n)‖ ≤
        ‖Polynomial.aeval z (measureOrthogPoly μ (n + 1))‖ := by
  induction n with
  | zero =>
      have hα0 := abs_jacobiAlpha_le (zero_le_one.trans hR) hsupp 0
      have htri := norm_sub_norm_le z (jacobiAlpha μ 0 : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      exact ⟨by simp, by simpa [measureOrthogPoly_one, jacobiAlpha_zero] using
        (show 4 * R ≤ ‖z - (jacobiAlpha μ 0 : ℂ)‖ by linarith)⟩
  | succ k ih =>
      obtain ⟨hk_pow, hk_step⟩ := ih
      have hfirst : (4 * R) ^ (k + 1) ≤ ‖Polynomial.aeval z (measureOrthogPoly μ (k + 1))‖ :=
        (show (4 * R) ^ (k + 1) = (4 * R) * (4 * R) ^ k by ring) ▸
          (mul_le_mul_of_nonneg_left hk_pow (by positivity)).trans hk_step
      have hα := abs_jacobiAlpha_le (zero_le_one.trans hR) hsupp (k + 1)
      have hω := jacobiOmega_le_sq (zero_le_one.trans hR) hsupp k
      have hza : 5 * R ≤ ‖z - (jacobiAlpha μ (k + 1) : ℂ)‖ := by
        have htri := norm_sub_norm_le z (jacobiAlpha μ (k + 1) : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith
      have hPk_le : R * ‖Polynomial.aeval z (measureOrthogPoly μ k)‖ ≤
          ‖Polynomial.aeval z (measureOrthogPoly μ (k + 1))‖ :=
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hk_step
      refine ⟨hfirst, ?_⟩
      rw [measureOrthogPoly_add_two]
      simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
      have htri := norm_sub_norm_le
        ((z - (jacobiAlpha μ (k + 1) : ℂ)) * Polynomial.aeval z (measureOrthogPoly μ (k + 1)))
        ((jacobiOmega μ k : ℂ) * Polynomial.aeval z (measureOrthogPoly μ k))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (jacobiOmega_nonneg μ k)] at htri
      have h1 := mul_le_mul_of_nonneg_right hza
        (norm_nonneg (Polynomial.aeval z (measureOrthogPoly μ (k + 1))))
      have h2 : jacobiOmega μ k * ‖Polynomial.aeval z (measureOrthogPoly μ k)‖ ≤
          R * ‖Polynomial.aeval z (measureOrthogPoly μ (k + 1))‖ :=
        (mul_le_mul_of_nonneg_right hω (norm_nonneg _)).trans
          ((show R ^ 2 * ‖Polynomial.aeval z (measureOrthogPoly μ k)‖ =
            R * (R * ‖Polynomial.aeval z (measureOrthogPoly μ k)‖) by ring) ▸
            mul_le_mul_of_nonneg_left hPk_le (by positivity))
      linarith

private lemma tendsto_jacobiFinite_cauchyTransform_outer {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 1 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {z : ℂ}
    (hz : z.im ≠ 0) (houter : 6 * R ≤ ‖z‖) :
    Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n z)
      atTop (𝓝 (cauchyTransform μ z)) := by
  have hmom := integrable_pow_of_isCompact_support isCompact_Icc hsupp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1))
  rw [norm_sub_rev, cauchyTransform_sub_jacobiFinite_zero hmom n hz, norm_div]
  have hae_mem : ∀ᵐ t ∂μ, t ∈ Set.Icc (-R) R := ae_iff.mpr (by simpa [Set.compl_def] using hsupp)
  have hnum_le :
      ‖∫ t : ℝ, Polynomial.aeval (t : ℂ) (measureOrthogPoly μ n) / (z - (t : ℂ)) ∂μ‖ ≤
        (3 * R) ^ n := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hae := hae_mem.mono fun t ht ↦ (by
      have ht_abs : |t| ≤ R := abs_le.mpr ht
      have hden : 1 ≤ ‖z - (t : ℂ)‖ := by
        have htri := norm_sub_norm_le z (t : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith only [ht_abs, hR, houter, htri]
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) hden).trans
        (norm_aeval_measureOrthogPoly_le_on_Icc hR hsupp ht n) :
      ‖Polynomial.aeval (t : ℂ) (measureOrthogPoly μ n) / (z - (t : ℂ))‖ ≤ (3 * R) ^ n)
    exact (integral_mono_ae (integrable_aeval_div_sub hmom _ hz).norm
      (integrable_const _) hae).trans (by simp)
  have hR_pos : 0 < R := by linarith
  calc ‖∫ t : ℝ, Polynomial.aeval (t : ℂ) (measureOrthogPoly μ n) / (z - (t : ℂ)) ∂μ‖ /
        ‖Polynomial.aeval z (measureOrthogPoly μ n)‖
      ≤ (3 * R) ^ n / (4 * R) ^ n := div_le_div₀ (by positivity) hnum_le (by positivity)
        (norm_aeval_measureOrthogPoly_ge_outer hR hsupp houter n).1
    _ = (3 / 4 : ℝ) ^ n := by rw [← div_pow, mul_div_mul_right _ _ hR_pos.ne']

private lemma isPreconnected_upperHalfPlaneSet :
    IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
  refine Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ ?_
  change 0 < (a • z + b • w).im; have hz' : 0 < z.im := hz; have hw' : 0 < w.im := hw
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; simp [hab, hw']
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp only [add_zero] at hab; simp [hab, hz']
    · nlinarith

private lemma tendsto_jacobiFinite_cauchyTransform_of_im_pos {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) {ξ : ℂ} (hξ : 0 < ξ.im) :
    Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n ξ)
      atTop (𝓝 (cauchyTransform μ ξ)) := by
  obtain ⟨R, hR, hIcc⟩ := exists_radius_subset_Icc hsupp
  let Ω : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
  let A : Set ℂ := {z : ℂ | 0 < z.im ∧ 6 * R < ‖z‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const continuous_norm)
  have hAΩ : A ⊆ Ω := fun _ hz ↦ hz.1
  let z₀ : ℂ := ((6 * R + 1 : ℝ) : ℂ) * Complex.I
  have hz₀_mem_A : z₀ ∈ A := ⟨by
    simp only [z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]; linarith, by
    simp only [z₀, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos (by linarith : (0 : ℝ) < 6 * R + 1)]; linarith⟩
  have hA_nhds : A ∈ 𝓝[≠] z₀ := nhdsWithin_le_nhds (hA_open.mem_nhds hz₀_mem_A)
  obtain ⟨q, hq_diff, _, hconv⟩ :=
    TauCeti.vitali_of_tendsto hΩ_open isPreconnected_upperHalfPlaneSet
      (fun n ↦ (differentiableOn_jacobiFinite (jacobiOmega_nonneg μ) 0 n).mono fun _ hz ↦
        ne_of_gt hz)
      (isLocallyBoundedOn_jacobiFinite_upperHalfPlane (jacobiOmega_nonneg μ) 0)
      hAΩ (hAΩ hz₀_mem_A) (accPt_iff_frequently_nhdsNE.mpr (Filter.Eventually.frequently hA_nhds))
      (fun z hz ↦ tendsto_jacobiFinite_cauchyTransform_outer hR hIcc (ne_of_gt hz.1) hz.2.le)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, q z = cauchyTransform μ z :=
    (Filter.Eventually.frequently hA_nhds).mono fun z hz ↦ tendsto_nhds_unique
      (hconv.tendsto_at (hAΩ hz))
      (tendsto_jacobiFinite_cauchyTransform_outer hR hIcc (ne_of_gt hz.1) hz.2.le)
  have heq_Ω : Ω.EqOn q (cauchyTransform μ) :=
    (hq_diff.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_frequently_eq
      (differentiableOn_cauchyTransform.analyticOnNhd hΩ_open) isPreconnected_upperHalfPlaneSet
      (hAΩ hz₀_mem_A) hfreq
  rw [← heq_Ω hξ]; exact hconv.tendsto_at hξ

/-- **Jacobi continued fraction convergence**: for every compactly supported Borel probability
measure `μ` on `ℝ` and every `ξ ∈ ℂ \ ℝ`, `jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n ξ`
converges to `cauchyTransform μ ξ` as `n → ∞`. -/
theorem tendsto_jacobiFinite_cauchyTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n ξ)
      atTop (𝓝 (cauchyTransform μ ξ)) := by
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hconj : 0 < (conj ξ).im := by simpa using neg_pos.mpr hneg
    have hlim := (Complex.continuous_conj.tendsto _).comp
      (tendsto_jacobiFinite_cauchyTransform_of_im_pos hsupp hconj)
    simpa [Function.comp_def, jacobiFinite_conj, cauchyTransform_conj] using hlim
  · exact tendsto_jacobiFinite_cauchyTransform_of_im_pos hsupp hpos

private lemma tendsto_jacobiFinite_succ_of_ne_zero {α ω : ℕ → ℝ}
    {k : ℕ} (hωk : ω k ≠ 0) {ξ w : ℂ} (hw : w ≠ 0)
    (ht : Tendsto (fun n : ℕ ↦ jacobiFinite α ω k n ξ) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ jacobiFinite α ω (k + 1) n ξ) atTop
      (𝓝 ((ω k : ℂ)⁻¹ * (ξ - (α k : ℂ) - w⁻¹))) := by
  have hshift := ht.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto
      (fun n : ℕ ↦ (ω k : ℂ)⁻¹ * (ξ - (α k : ℂ) - (jacobiFinite α ω k (n + 1) ξ)⁻¹))
      atTop (𝓝 ((ω k : ℂ)⁻¹ * (ξ - (α k : ℂ) - w⁻¹))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (hshift.inv₀ hw))
  have hωk_c : (ω k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωk
  refine hlim.congr fun n ↦ ?_
  rw [jacobiFinite_succ, inv_inv]; field_simp [hωk_c]; ring

private lemma jacobiFinite_eventually_const_of_tail_zero {α ω : ℕ → ℝ} {m₀ : ℕ}
    (hα : ∀ j ≥ m₀, α j = 0) (hω : ∀ j ≥ m₀, ω j = 0) (ξ : ℂ) :
    ∀ (d k : ℕ), m₀ ≤ k + d → ∀ n : ℕ,
      jacobiFinite α ω k (d + 1 + n) ξ = jacobiFinite α ω k (d + 1) ξ
  | 0, k, hk, n => by
      have hk' : m₀ ≤ k := by omega
      rw [show 0 + 1 + n = n + 1 by omega]; simp [jacobiFinite_succ, hα k hk', hω k hk']
  | d + 1, k, hk, n => by
      have ih := jacobiFinite_eventually_const_of_tail_zero hα hω ξ d (k + 1) (by omega) n
      rw [show d + 1 + 1 + n = (d + 1 + n) + 1 by omega,
        show d + 1 + 1 = (d + 1) + 1 by omega, jacobiFinite_succ, jacobiFinite_succ, ih]

/-- **Tail recurrence**: any family `w : ℕ → ℂ` of limits of shifted finite Jacobi continued
fractions at `ξ ∈ ℂ \ ℝ` satisfies `w_k = (ξ - α_k - ω_k w_{k+1})⁻¹` for all `k : ℕ`. -/
theorem jacobiFinite_tail_limit_recurrence {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) {w : ℕ → ℂ}
    (hw : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ jacobiFinite α ω k n ξ) atTop (𝓝 (w k))) (k : ℕ) :
    w k = (ξ - (α k : ℂ) - (ω k : ℂ) * w (k + 1))⁻¹ := by
  have hd_ne : ξ - (α k : ℂ) - (ω k : ℂ) * w (k + 1) ≠ 0 := fun h0 ↦ by
    have him0 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.zero_im] at him0
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · have hw1 : 0 ≤ (w (k + 1)).im :=
        ge_of_tendsto' (Complex.continuous_im.continuousAt.tendsto.comp (hw (k + 1))) fun n ↦
          im_jacobiFinite_nonneg_of_im_lt_zero hω (k + 1) n hneg
      nlinarith [hω k]
    · have hw1 : (w (k + 1)).im ≤ 0 :=
        le_of_tendsto' (Complex.continuous_im.continuousAt.tendsto.comp (hw (k + 1))) fun n ↦
          im_jacobiFinite_nonpos_of_im_pos hω (k + 1) n hpos
      nlinarith [hω k]
  exact tendsto_nhds_unique ((hw k).comp (tendsto_add_atTop_nat 1))
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hw (k + 1)))).inv₀ hd_ne)

/-- **Uniform imaginary-part gap for shifted tail limits**: for `IsCompact μ.support` and
`0 < ξ.im`, there exists `δ > 0` such that `(w k).im ≤ -δ < 0` for all `k : ℕ`. -/
theorem im_jacobiFinite_tail_limit_le_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) {ξ : ℂ} (hξ : 0 < ξ.im) {w : ℕ → ℂ}
    (hw : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) k n ξ)
      atTop (𝓝 (w k))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, (w k).im ≤ -δ := by
  obtain ⟨R, hR, hIcc⟩ := exists_radius_subset_Icc hsupp
  set M : ℝ := ‖ξ‖ + R + R ^ 2 * ξ.im⁻¹; have hM_pos : 0 < M := by positivity
  refine ⟨ξ.im / M ^ 2, div_pos hξ (sq_pos_of_pos hM_pos), fun k ↦ ?_⟩
  have hrec := jacobiFinite_tail_limit_recurrence (jacobiOmega_nonneg μ) (ne_of_gt hξ) hw k
  have hw1_im : (w (k + 1)).im ≤ 0 :=
    le_of_tendsto' (Complex.continuous_im.continuousAt.tendsto.comp (hw (k + 1))) fun n ↦
      im_jacobiFinite_nonpos_of_im_pos (jacobiOmega_nonneg μ) (k + 1) n hξ
  have hw1_norm : ‖w (k + 1)‖ ≤ ξ.im⁻¹ :=
    le_of_tendsto' (tendsto_norm.comp (hw (k + 1))) fun n ↦
      norm_jacobiFinite_le_of_im_pos (jacobiOmega_nonneg μ) (k + 1) n hξ
  set d := ξ - (jacobiAlpha μ k : ℂ) - (jacobiOmega μ k : ℂ) * w (k + 1)
  have hd_im : ξ.im ≤ d.im := by
    dsimp only [d]; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero]
    nlinarith [jacobiOmega_nonneg μ k]
  have hα := abs_jacobiAlpha_le (zero_le_one.trans hR) hIcc k
  have hω := jacobiOmega_le_sq (zero_le_one.trans hR) hIcc k
  have hd_norm : ‖d‖ ≤ M :=
    (norm_sub_sub_mul_le ξ (w (k + 1)) (jacobiAlpha μ k) (jacobiOmega_nonneg μ k)).trans
      (add_le_add (add_le_add_right hα ‖ξ‖)
        (mul_le_mul hω hw1_norm (norm_nonneg _) (by positivity)))
  have hd_pos : 0 < d.im := lt_of_lt_of_le hξ hd_im
  have hd_norm_pos : 0 < ‖d‖ := lt_of_lt_of_le hd_pos
    ((abs_of_pos hd_pos) ▸ Complex.abs_im_le_norm d)
  rw [hrec, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div, neg_le_neg_iff]
  exact (div_le_div_of_nonneg_right hd_im (sq_nonneg M)).trans
    (div_le_div_of_nonneg_left hd_pos.le (sq_pos_of_pos hd_norm_pos)
      (pow_le_pow_left₀ hd_norm_pos.le hd_norm 2))

/-- **Combined convergence and characterization of shifted continued-fraction tails on `ℂ⁺`**:
for `IsCompact μ.support` and `0 < ξ.im`, there exist `w : ℕ → ℂ` and `δ > 0` such that `w_0 =
G_μ(ξ)`, `jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) k n ξ → w_k` for every `k : ℕ`, `w_k =
(ξ - α_k - ω_k w_{k+1})⁻¹`, and `(w_k).im ≤ -δ < 0` uniformly in `k`. -/
theorem exists_tendsto_jacobiFinite_tail_of_im_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ∃ (w : ℕ → ℂ) (δ : ℝ), 0 < δ ∧
      w 0 = cauchyTransform μ ξ ∧
      (∀ k : ℕ, Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) k n ξ)
        atTop (𝓝 (w k))) ∧
      (∀ k : ℕ, w k = (ξ - (jacobiAlpha μ k : ℂ) - (jacobiOmega μ k : ℂ) * w (k + 1))⁻¹) ∧
      (∀ k : ℕ, (w k).im ≤ -δ) := by
  have hmom := integrable_pow_of_isCompact_measureSupport hsupp
  have hex : ∀ k : ℕ, ∃ w : ℂ,
      Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) k n ξ) atTop (𝓝 w) := by
    rcases Set.finite_or_infinite μ.support with hfin | hinf
    · set m₀ := μ.support.ncard
      refine fun k ↦ ⟨jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) k (m₀ + 1) ξ, ?_⟩
      rw [← tendsto_add_atTop_iff_nat (m₀ + 1)]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [show n + (m₀ + 1) = m₀ + 1 + n by omega]
      exact (jacobiFinite_eventually_const_of_tail_zero
        (fun j hj ↦ jacobiAlpha_eq_zero_of_ncard_support_le hmom hfin hj)
        (fun j hj ↦ jacobiOmega_eq_zero_of_ncard_support_sub_one_le hmom hfin (by omega))
        ξ m₀ k (by omega) n).symm
    · suffices h : ∀ m : ℕ, ∃ w : ℂ, w ≠ 0 ∧
          Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) m n ξ) atTop (𝓝 w) from
        fun k ↦ let ⟨w, _, hw⟩ := h k; ⟨w, hw⟩
      intro m
      induction m with
      | zero =>
          exact ⟨cauchyTransform μ ξ, cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero μ) hξ,
            tendsto_jacobiFinite_cauchyTransform hsupp (ne_of_gt hξ)⟩
      | succ m ih =>
          obtain ⟨w, hw_ne, hw_lim⟩ := ih
          have hlim' := tendsto_jacobiFinite_succ_of_ne_zero
            (jacobiOmega_pos_of_infinite_support hmom hinf m).ne' hw_ne hw_lim
          refine ⟨_, fun h0 ↦ ?_, hlim'⟩
          rw [h0] at hlim'
          set C : ℝ := ‖ξ‖ + |jacobiAlpha μ (m + 1)| + jacobiOmega μ (m + 1) * ξ.im⁻¹
          have hmul_zero : Tendsto
              (fun n : ℕ ↦ C * ‖jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) (m + 1) (n + 1) ξ‖)
              atTop (𝓝 (0 : ℝ)) := by
            simpa [mul_zero] using
              (tendsto_norm.comp (hlim'.comp (tendsto_add_atTop_nat 1))).const_mul C
          have hprod_zero : Tendsto (fun n : ℕ ↦
              (ξ - (jacobiAlpha μ (m + 1) : ℂ) - (jacobiOmega μ (m + 1) : ℂ) *
                jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) (m + 2) n ξ) *
              jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) (m + 1) (n + 1) ξ)
              atTop (𝓝 (0 : ℂ)) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul_zero
            rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hJ2 := norm_jacobiFinite_le_of_im_pos (α := jacobiAlpha μ)
              (jacobiOmega_nonneg μ) (m + 2) n hξ
            exact (norm_sub_sub_mul_le ξ _ (jacobiAlpha μ (m + 1))
              (jacobiOmega_nonneg μ (m + 1))).trans
              (add_le_add_right (mul_le_mul_of_nonneg_left hJ2 (jacobiOmega_nonneg μ (m + 1)))
                (‖ξ‖ + |jacobiAlpha μ (m + 1)|))
          have hprod_one : ∀ n : ℕ,
              (ξ - (jacobiAlpha μ (m + 1) : ℂ) - (jacobiOmega μ (m + 1) : ℂ) *
                jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) (m + 2) n ξ) *
              jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) (m + 1) (n + 1) ξ = 1 := fun n ↦ by
            have hne := jacobiFinite_succ_ne_zero_of_im_ne_zero (α := jacobiAlpha μ)
              (jacobiOmega_nonneg μ) (m + 1) n (ne_of_gt hξ)
            rw [jacobiFinite_succ] at hne ⊢
            exact mul_inv_cancel₀ fun h0' ↦ hne (by rw [h0', inv_zero])
          exact one_ne_zero
            (tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hprod_one n).symm) hprod_zero)
  choose w hw using hex
  obtain ⟨δ, hδ, him⟩ := im_jacobiFinite_tail_limit_le_neg hsupp hξ hw
  exact ⟨w, δ, hδ,
    tendsto_nhds_unique (hw 0) (tendsto_jacobiFinite_cauchyTransform hsupp (ne_of_gt hξ)),
    hw, jacobiFinite_tail_limit_recurrence (jacobiOmega_nonneg μ) (ne_of_gt hξ) hw, him⟩

/-- **Existence of shifted tail limits**: for every compactly supported Borel probability
measure `μ` on `ℝ`, every level `k : ℕ`, and every `ξ ∈ ℂ \ ℝ`, `n ↦ jacobiFinite (jacobiAlpha μ)
(jacobiOmega μ) k n ξ` converges as `n → ∞`. -/
theorem exists_tendsto_jacobiFinite_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) (k : ℕ) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    ∃ w : ℂ, Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) k n ξ)
      atTop (𝓝 w) := by
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hconj : 0 < (conj ξ).im := by simpa using neg_pos.mpr hneg
    obtain ⟨w, _, _, _, hw, _, _⟩ := exists_tendsto_jacobiFinite_tail_of_im_pos hsupp hconj
    refine ⟨conj (w k), ?_⟩
    have hlim := (Complex.continuous_conj.tendsto (w k)).comp (hw k)
    simpa [Function.comp_def, jacobiFinite_conj] using hlim
  · obtain ⟨w, _, _, _, hw, _, _⟩ := exists_tendsto_jacobiFinite_tail_of_im_pos hsupp hpos
    exact ⟨w k, hw k⟩

/-! ### Concrete witnesses: Dirac mass and symmetric Bernoulli law -/

/-- For a Dirac point mass `δ_a`, the depth-`1` finite Jacobi continued fraction equals
`(z - a)⁻¹ = cauchyTransform (Measure.dirac a) z`. -/
@[grind =]
theorem jacobiFinite_dirac_one (a : ℝ) (z : ℂ) :
    jacobiFinite (jacobiAlpha (Measure.dirac a)) (jacobiOmega (Measure.dirac a)) 0 1 z =
      (z - (a : ℂ))⁻¹ := by simp [jacobiFinite]

/-- For `symBernoulli`, `measureAssocPoly symBernoulli 2 = X`. -/
@[simp, grind =]
theorem measureAssocPoly_symBernoulli_two : measureAssocPoly symBernoulli 2 = X := by
  rw [measureAssocPoly_add_two, jacobiAlpha_symBernoulli, jacobiOmega_symBernoulli_zero,
    measureAssocPoly_one, measureAssocPoly_zero, map_zero, map_one]; ring

/-- For `symBernoulli` and `z ∈ ℂ \ ℝ`, the depth-`2` finite Jacobi continued fraction equals
`z / (z ^ 2 - 1) = cauchyTransform symBernoulli z`. -/
theorem jacobiFinite_symBernoulli_two {z : ℂ} (hz : z.im ≠ 0) :
    jacobiFinite (jacobiAlpha symBernoulli) (jacobiOmega symBernoulli) 0 2 z =
      z / (z ^ 2 - 1) := by
  rw [jacobiFinite_zero_eq_div symBernoulli 2 hz, measureAssocPoly_symBernoulli_two,
    measureOrthogPoly_symBernoulli_two]; simp

end ProbabilityTheory

end
