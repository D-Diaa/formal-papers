/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.SpectralConcentration
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import PaperLib.Probability.RandomMatrix.QuadraticForm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.LeaveOneOut

/-!
# Herglotz Quadratic Stability and Pastur's Wigner Stieltjes Convergence Rate

Global Herglotz stability for the semicircle quadratic self-consistent equation on the upper
half-plane, principal-minor resolvent trace perturbation for Hermitian matrices, and Pastur's
non-asymptotic $O((n + 1)^{-1/2})$ expected and root-mean-square Stieltjes-transform convergence
rates for normalized Wigner random matrices.

## Main declarations

* `PaperLib.Probability.im_le_im_sub_add_mul_resolventTransform_semicircleReal`,
  `PaperLib.Probability.im_lt_im_sub_add_mul_resolventTransform_semicircleReal`,
  `PaperLib.Probability.norm_sub_resolventTransform_semicircleReal_le`,
  `PaperLib.Probability.sub_add_mul_ne_zero_of_im_pos`,
  `PaperLib.Probability.norm_inv_sub_add_mul_le_of_im_pos`,
  `PaperLib.Probability.norm_sub_resolventTransform_semicircleReal_le_fixedPoint`.
* `PaperLib.Matrix.IsHermitian.norm_trace_inv_sub_smul_one_sub_principalMinor_le`.
* `PaperLib.Probability`:
  `norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le`,
  `sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le`,
  `integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal Topology

namespace PaperLib.Probability

/-! ### Global Herglotz stability of the semicircle quadratic equation -/

section HerglotzStability

variable {a : ℝ} {v : ℝ≥0} {z w : ℂ}

/-- For `0 < z.im` and `0 ≤ w.im`, `z - a + v * (w + resolventTransform (semicircleReal a v) z)`
has imaginary part at least `z.im`. -/
theorem im_le_im_sub_add_mul_resolventTransform_semicircleReal (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    z.im ≤ (z - a + (v : ℂ) * (w + resolventTransform (semicircleReal a v) z)).im := by
  have hm := im_resolventTransform_pos (μ := semicircleReal a v) (IsProbabilityMeasure.ne_zero _) hz
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
  nlinarith [v.coe_nonneg]

/-- For `0 < v`, `0 < z.im`, and `0 ≤ w.im`, the imaginary part of
`z - a + v * (w + resolventTransform (semicircleReal a v) z)` strictly exceeds `z.im`. -/
theorem im_lt_im_sub_add_mul_resolventTransform_semicircleReal (hz : 0 < z.im) (hw : 0 ≤ w.im)
    (hv : 0 < v) :
    z.im < (z - a + (v : ℂ) * (w + resolventTransform (semicircleReal a v) z)).im := by
  have hm := im_resolventTransform_pos (μ := semicircleReal a v) (IsProbabilityMeasure.ne_zero _) hz
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
  nlinarith [NNReal.coe_pos.2 hv]

/-- **Global Herglotz quadratic residual bound.** For `0 < z.im` and `0 ≤ w.im`,
`‖w - resolventTransform (semicircleReal a v) z‖ ≤ ‖v * w ^ 2 + (z - a) * w + 1‖ / z.im`. -/
theorem norm_sub_resolventTransform_semicircleReal_le (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    ‖w - resolventTransform (semicircleReal a v) z‖ ≤
      ‖(v : ℂ) * w ^ 2 + (z - a) * w + 1‖ / z.im := by
  set m := resolventTransform (semicircleReal a v) z
  have hfac : (v : ℂ) * w ^ 2 + (z - a) * w + 1 = (w - m) * (z - a + (v : ℂ) * (w + m)) := by
    linear_combination ((eq_resolventTransform_semicircleReal_iff hz).1 rfl).2
  have him : z.im ≤ ‖z - a + (v : ℂ) * (w + m)‖ :=
    (im_le_im_sub_add_mul_resolventTransform_semicircleReal hz hw).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [le_div_iff₀ hz, hfac, norm_mul]; exact mul_le_mul_of_nonneg_left him (norm_nonneg _)

/-- For `0 < z.im` and `0 ≤ w.im`, the Pastur denominator `z - a + v * w` is nonzero. -/
theorem sub_add_mul_ne_zero_of_im_pos (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    z - a + (v : ℂ) * w ≠ 0 := fun h0 ↦ by
  have him : 0 < (z - a + (v : ℂ) * w).im := by
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
    nlinarith [v.coe_nonneg]
  simp [h0] at him

/-- For `0 < z.im` and `0 ≤ w.im`, `‖(z - a + v * w)⁻¹‖ ≤ z.im⁻¹`. -/
theorem norm_inv_sub_add_mul_le_of_im_pos (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    ‖(z - a + (v : ℂ) * w)⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]; refine inv_anti₀ hz ?_
  have him : z.im ≤ (z - a + (v : ℂ) * w).im := by
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
    nlinarith [v.coe_nonneg]
  exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- **Pastur fixed-point residual bound.** For `0 < z.im`, `0 ≤ w.im`, and `‖w‖ ≤ z.im⁻¹`,
`‖w - resolventTransform (semicircleReal a v) z‖` is at most
`(‖z - a‖ + v / z.im) / z.im * ‖w + (z - a + v * w)⁻¹‖`. -/
theorem norm_sub_resolventTransform_semicircleReal_le_fixedPoint (hz : 0 < z.im) (hw : 0 ≤ w.im)
    (hw_norm : ‖w‖ ≤ z.im⁻¹) :
    ‖w - resolventTransform (semicircleReal a v) z‖ ≤
      (‖z - a‖ + (v : ℝ) / z.im) / z.im * ‖w + (z - a + (v : ℂ) * w)⁻¹‖ := by
  have hfac : (v : ℂ) * w ^ 2 + (z - a) * w + 1 =
      (z - a + (v : ℂ) * w) * (w + (z - a + (v : ℂ) * w)⁻¹) := by
    linear_combination -(mul_inv_cancel₀ (sub_add_mul_ne_zero_of_im_pos (a := a) (v := v) hz hw))
  have hnorm_le : ‖z - a + (v : ℂ) * w‖ ≤ ‖z - a‖ + (v : ℝ) / z.im :=
    (norm_add_le _ _).trans (add_le_add_right (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v.coe_nonneg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hw_norm v.coe_nonneg) _)
  refine (norm_sub_resolventTransform_semicircleReal_le hz hw).trans ?_
  rw [hfac, norm_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm_le hz.le) (norm_nonneg _)

end HerglotzStability

end PaperLib.Probability

/-! ### Principal-minor resolvent trace perturbation bound -/

namespace PaperLib.Matrix.IsHermitian

/-- **Principal-minor resolvent trace perturbation bound.** Deleting row `i` and column `i` from a
Hermitian matrix `A : Matrix ι ι ℂ` changes `(A - z • 1)⁻¹.trace` (`z.im ≠ 0`) by `≤ 3 / |z.im|`. -/
theorem norm_trace_inv_sub_smul_one_sub_principalMinor_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (i : ι) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(A - z • 1)⁻¹.trace -
      ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace‖ ≤
      3 / |z.im| := by
  let B : Matrix ι ι ℂ := Matrix.of fun a b ↦ if a = i ∨ b = i then 0 else A a b
  have hB : B.IsHermitian := by
    ext a b; by_cases ha : a = i; · simp [B, ha]
    by_cases hb : b = i <;> simp [B, ha, hb, ← hA.apply a b]
  have hrank : (A - B).rank ≤ 2 :=
    Matrix.rank_le_two_of_eq_zero_of_ne (A - B) i fun a b hai hbi ↦ by simp [B, hai, hbi]
  have hAB : ‖(A - z • 1)⁻¹.trace - (B - z • 1)⁻¹.trace‖ ≤ 2 / |z.im| :=
    (hA.norm_trace_inv_sub_smul_one_sub_le_rank hB hz).trans (by gcongr; exact_mod_cast hrank)
  let e : {a // a = i} ⊕ {a // a ≠ i} ≃ ι := Equiv.sumCompl (· = i)
  set A_minor : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix (↑) (↑)
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hblk : (B - z • 1).submatrix e e =
      Matrix.fromBlocks (-z • (1 : Matrix {a // a = i} {a // a = i} ℂ)) 0 0 (A_minor - z • 1) := by
    ext (⟨a, rfl⟩ | ⟨a, ha⟩) (⟨b, rfl⟩ | ⟨b, hb⟩)
    · simp [e, B]
    · simp [e, B, hb.symm]
    · simp [e, B, ha]
    · simp [e, B, A_minor, Matrix.one_apply, Subtype.ext_iff, ha, hb]
  have hu1 : IsUnit (-z • (1 : Matrix {a // a = i} {a // a = i} ℂ)) := by
    rw [isUnit_iff_isUnit_det, det_unique]; simp [hz0]
  have hu2 : IsUnit (A_minor - z • 1) := (hA.submatrix _).isUnit_sub_smul_one_of_im_ne_zero hz
  have hinv_u1 : (-z • (1 : Matrix {a // a = i} {a // a = i} ℂ))⁻¹ = (-z⁻¹) • 1 := inv_eq_right_inv
    (by rw [smul_mul_smul_comm, mul_one, neg_mul_neg, mul_inv_cancel₀ hz0, one_smul])
  have hinv_blk : ((B - z • 1).submatrix e e)⁻¹ =
      Matrix.fromBlocks ((-z⁻¹) • 1) 0 0 (A_minor - z • 1)⁻¹ := by
    rw [hblk, Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true hu1 hu2), hinv_u1]; simp
  have htr_B : (B - z • 1)⁻¹.trace = -z⁻¹ + (A_minor - z • 1)⁻¹.trace := by
    rw [show (B - z • 1)⁻¹.trace = (((B - z • 1)⁻¹).submatrix e e).trace from
      (e.sum_comp fun x ↦ (B - z • 1)⁻¹ x x).symm, ← inv_submatrix_equiv, hinv_blk]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₂₂]
    congr 1; have : Unique {a // a = i} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩; simp
  have hB_minor : ‖(B - z • 1)⁻¹.trace - (A_minor - z • 1)⁻¹.trace‖ ≤ 1 / |z.im| := by
    rw [htr_B, add_sub_cancel_right, norm_neg, norm_inv, one_div]
    exact inv_anti₀ (abs_pos.2 hz) (Complex.abs_im_le_norm z)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((B - z • 1)⁻¹.trace) _).trans
    ((add_le_add hAB hB_minor).trans_eq (by ring))

-- Concrete `Fin 2` non-vacuity check: all-ones Hermitian matrix at `z = Complex.I`.
example :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) (z : ℂ), A.IsHermitian ∧ A 0 1 ≠ 0 ∧ z.im ≠ 0 ∧
      (A - z • 1)⁻¹.trace ≠
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace ∧
      ‖(A - z • 1)⁻¹.trace -
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace‖ ≤
        3 / |z.im| := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  have hA : A.IsHermitian := by ext a b; simp [A]
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun a b ↦ if a = b then (1 + 3 * Complex.I) / 5 else (1 - 2 * Complex.I) / 5
  have hinv_A : (A - Complex.I • 1)⁻¹ = R := inv_eq_right_inv (by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [A, R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring)
  set A_minor : Matrix {a : Fin 2 // a ≠ 0} {a : Fin 2 // a ≠ 0} ℂ := A.submatrix (↑) (↑)
  let e1 : {a : Fin 2 // a ≠ 0} := ⟨1, by decide⟩
  let _ : Unique {a : Fin 2 // a ≠ 0} := ⟨⟨e1⟩, fun ⟨x, hx⟩ ↦ by
    fin_cases x <;> [exact (hx rfl).elim; rfl]⟩
  have hinv_m : (A_minor - Complex.I • 1)⁻¹ = ((1 + Complex.I) / 2 : ℂ) • 1 := inv_eq_right_inv (by
    ext a b; rw [Subsingleton.elim a default, Subsingleton.elim b default]
    simp only [Matrix.mul_smul, mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      A_minor, submatrix_apply, A, of_apply, smul_eq_mul]; ring_nf; simp [Complex.I_sq]; ring)
  have htr_ne : (A - Complex.I • 1)⁻¹.trace ≠ (A_minor - Complex.I • 1)⁻¹.trace := fun h ↦ by
    rw [hinv_A, hinv_m, Matrix.trace, Fin.sum_univ_two, Matrix.trace, Fintype.sum_unique] at h
    have him := congrArg Complex.im h; simp [R, Matrix.diag_apply] at him; norm_num at him
  exact ⟨A, 0, Complex.I, hA, by simp [A], by simp, htr_ne,
    norm_trace_inv_sub_smul_one_sub_principalMinor_le hA 0 (by simp)⟩

end PaperLib.Matrix.IsHermitian

/-! ### Non-asymptotic Pastur–semicircle Stieltjes convergence rate -/

namespace PaperLib.Probability

section PasturRateHelpers

private lemma integral_norm_le_sqrt_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E}
    (hf : MemLp f 2 P) : ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hvar := variance_nonneg (fun ω ↦ ‖f ω‖) P; rw [variance_eq_sub hf.norm] at hvar
  exact Real.le_sqrt_of_sq_le (by simpa only [Pi.pow_apply, sub_nonneg] using hvar)

private lemma sqrt_integral_norm_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) (c : ℂ) :
    Real.sqrt (∫ ω, ‖f ω + c‖ ^ 2 ∂P) ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) + ‖c‖ := by
  set s := Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : Integrable (fun ω ↦ ‖f ω‖) P := (hf.integrable one_le_two).norm
  have h2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hsum_int : Integrable (fun ω ↦ ‖f ω + c‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hf.add (memLp_const c)).aestronglyMeasurable).1
      (hf.add (memLp_const c))
  have h12 : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + 2 * ‖c‖ * ‖f ω‖) P := h2.add (h1.const_mul (2 * ‖c‖))
  have hmaj : Integrable (fun ω ↦ (‖f ω‖ ^ 2 + 2 * ‖c‖ * ‖f ω‖) + ‖c‖ ^ 2) P :=
    h12.add (integrable_const (‖c‖ ^ 2))
  refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_mono hsum_int hmaj fun ω ↦ ?_).trans ?_⟩
  · dsimp only; linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) c) 2]
  · rw [integral_add (f := fun ω ↦ ‖f ω‖ ^ 2 + 2 * ‖c‖ * ‖f ω‖) h12 (integrable_const (‖c‖ ^ 2)),
      integral_add (f := fun ω ↦ ‖f ω‖ ^ 2) h2 (h1.const_mul (2 * ‖c‖)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hcs := integral_norm_le_sqrt_integral_norm_sq hf
    have hs_sq : s ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg c]

private def wignerMinorFinset (n : ℕ) (i : Fin (n + 1)) : Finset (StrictUpper ⊕ ℕ) :=
  (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).subtype fun ij ↦ ij.1 < ij.2).filter
    fun ij ↦ ij.1.1 ≠ i.val ∧ ij.1.2 ≠ i.val).disjSum ((Finset.range (n + 1)).erase i.val)

private lemma inl_mem_wignerMinorFinset_iff {n : ℕ} {i : Fin (n + 1)} {ij : StrictUpper} :
    Sum.inl ij ∈ wignerMinorFinset n i ↔ ij.1.2 < n + 1 ∧ ij.1.1 ≠ i.val ∧ ij.1.2 ≠ i.val := by
  simp only [wignerMinorFinset, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_subtype,
    Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨⟨_, h2⟩, hne⟩ ↦ ⟨h2, hne⟩, fun ⟨h2, hne⟩ ↦ ⟨⟨ij.2.trans h2, h2⟩, hne⟩⟩

private lemma inr_mem_wignerMinorFinset_iff {n : ℕ} {i : Fin (n + 1)} {a : ℕ} :
    Sum.inr a ∈ wignerMinorFinset n i ↔ a ≠ i.val ∧ a < n + 1 := by simp [wignerMinorFinset]

private def wignerOffDiagIndex {n : ℕ} (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i}) :
    StrictUpper :=
  if h : k.1.val < i.val then ⟨(k.1.val, i.val), h⟩
  else ⟨(i.val, k.1.val), lt_of_le_of_ne (not_lt.1 h) (Fin.val_ne_of_ne k.2).symm⟩

private lemma wignerOffDiagIndex_incident {n : ℕ} (i : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ i}) :
    (wignerOffDiagIndex i k).1 = (k.1.val, i.val) ∨
      (wignerOffDiagIndex i k).1 = (i.val, k.1.val) := by
  dsimp only [wignerOffDiagIndex]; split_ifs <;> [exact .inl rfl; exact .inr rfl]

private lemma wignerOffDiagIndex_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (wignerOffDiagIndex i) := by
  intro k₁ k₂ heq; apply Subtype.ext; apply Fin.ext; have hval := congrArg Subtype.val heq
  rcases wignerOffDiagIndex_incident i k₁ with h1 | h1 <;>
    rcases wignerOffDiagIndex_incident i k₂ with h2 | h2 <;> rw [h1, h2, Prod.mk.injEq] at hval
  · exact hval.1
  · exact absurd hval.1 (Fin.val_ne_of_ne k₁.2)
  · exact absurd hval.2 (Fin.val_ne_of_ne k₁.2)
  · exact hval.2

private def wignerLeaveOutBlock (n : ℕ) (i : Fin (n + 1)) :
    Unit ⊕ {k : Fin (n + 1) // k ≠ i} → Finset (StrictUpper ⊕ ℕ)
  | .inl _ => wignerMinorFinset n i | .inr k => {Sum.inl (wignerOffDiagIndex i k)}

private lemma pairwise_disjoint_wignerLeaveOutBlock (n : ℕ) (i : Fin (n + 1)) :
    Pairwise (Disjoint on wignerLeaveOutBlock n i) := by
  rintro (u₁ | k₁) (u₂ | k₂) hne
  · exact absurd (congrArg Sum.inl (Subsingleton.elim u₁ u₂)) hne
  · rw [Function.onFun, wignerLeaveOutBlock, wignerLeaveOutBlock, Finset.disjoint_singleton_right,
      inl_mem_wignerMinorFinset_iff]
    rcases wignerOffDiagIndex_incident i k₂ with h | h <;> rw [h] <;> simp
  · rw [Function.onFun, wignerLeaveOutBlock, wignerLeaveOutBlock, Finset.disjoint_singleton_left,
      inl_mem_wignerMinorFinset_iff]
    rcases wignerOffDiagIndex_incident i k₁ with h | h <;> rw [h] <;> simp
  · rw [Function.onFun, wignerLeaveOutBlock, wignerLeaveOutBlock, Finset.disjoint_singleton]
    exact fun h ↦ hne (congrArg Sum.inr (wignerOffDiagIndex_injective i (Sum.inl.inj h)))

private def minorOfBlock {n : ℕ} (i : Fin (n + 1)) (u : wignerMinorFinset n i → ℂ) :
    Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ :=
  Matrix.of fun a b ↦ (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ *
    if h : a.1.val < b.1.val then
      u ⟨Sum.inl ⟨(a.1.val, b.1.val), h⟩,
        inl_mem_wignerMinorFinset_iff.2 ⟨b.1.2, Fin.val_ne_of_ne a.2, Fin.val_ne_of_ne b.2⟩⟩
    else if h' : b.1.val < a.1.val then
      star (u ⟨Sum.inl ⟨(b.1.val, a.1.val), h'⟩,
        inl_mem_wignerMinorFinset_iff.2 ⟨a.1.2, Fin.val_ne_of_ne b.2, Fin.val_ne_of_ne a.2⟩⟩)
    else ((u ⟨Sum.inr a.1.val,
        inr_mem_wignerMinorFinset_iff.2 ⟨Fin.val_ne_of_ne a.2, a.1.2⟩⟩).re : ℂ)

private lemma measurable_minorOfBlock {n : ℕ} (i : Fin (n + 1)) : Measurable (minorOfBlock i) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_; dsimp only [minorOfBlock, of_apply]
  rcases lt_trichotomy a.1.val b.1.val with h | h | h
  · simp only [dite_eq_left h]; exact measurable_const.mul (measurable_pi_apply _)
  · simp only [h, lt_irrefl, ↓reduceDIte]; exact measurable_const.mul <|
      Complex.measurable_ofReal.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply _))
  · simp only [dite_eq_right h.not_gt, dite_eq_left h]
    exact measurable_const.mul (continuous_star.measurable.comp (measurable_pi_apply _))

private lemma minorOfBlock_eq_submatrix {Ω : Type*} (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ)
    (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    minorOfBlock i (fun u ↦ Sum.elim ξ (fun m ω' ↦ (η m ω' : ℂ)) u.1 ω) =
      ((wignerMatrix ξ η (n + 1) ω).submatrix (↑) (↑) :
        Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ) := by
  ext a b; rw [minorOfBlock, of_apply, submatrix_apply]
  rcases lt_trichotomy a.1.val b.1.val with h | h | h
  · simp [dite_eq_left h, wignerMatrix_apply_of_lt _ _ _ h]
  · simp [Fin.ext h, wignerMatrix_apply_self]
  · simp [dite_eq_right h.not_gt, dite_eq_left h, wignerMatrix_apply_of_gt _ _ _ h]

private def colEntryOfSingleton {n : ℕ} (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i})
    (u : ({Sum.inl (wignerOffDiagIndex i k)} : Finset (StrictUpper ⊕ ℕ)) → ℂ) : ℂ :=
  (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ *
    if k.1.val < i.val then u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩
    else star (u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩)

private lemma colEntryOfSingleton_def {n : ℕ} (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i}) :
    colEntryOfSingleton i k = fun u ↦ (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ *
      if k.1.val < i.val then u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩
      else star (u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩) := rfl

private lemma measurable_colEntryOfSingleton {n : ℕ} (i : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ i}) : Measurable (colEntryOfSingleton i k) := by
  rw [colEntryOfSingleton_def]; by_cases h : k.1.val < i.val
  · simp only [ite_eq_left h]; exact measurable_const.mul (measurable_pi_apply _)
  · simp only [ite_eq_right h]
    exact measurable_const.mul (continuous_star.measurable.comp (measurable_pi_apply _))

private lemma colEntryOfSingleton_eq_wignerMatrix {Ω : Type*} (ξ : StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i}) (ω : Ω) :
    colEntryOfSingleton i k (fun u ↦ Sum.elim ξ (fun m ω' ↦ (η m ω' : ℂ)) u.1 ω) =
      wignerMatrix ξ η (n + 1) ω k.1 i := by
  dsimp only [colEntryOfSingleton]; by_cases h : k.1.val < i.val
  · rw [ite_eq_left h, wignerMatrix_apply_of_lt _ _ _ h]; simp [wignerOffDiagIndex, h]
  · have hgt : i.val < k.1.val := lt_of_le_of_ne (not_lt.1 h) (Fin.val_ne_of_ne k.2).symm
    rw [ite_eq_right h, wignerMatrix_apply_of_gt _ _ _ hgt]; simp [wignerOffDiagIndex, h]

private lemma indep_minor_and_col_wignerMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ m, AEMeasurable (η m) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun m ω ↦ (η m ω : ℂ)) k) P)
    (n : ℕ) (i : Fin (n + 1)) :
    IndepFun (fun ω ↦ ((wignerMatrix ξ η (n + 1) ω).submatrix (↑) (↑) :
        Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ))
      (fun ω (k : {k : Fin (n + 1) // k ≠ i}) ↦ wignerMatrix ξ η (n + 1) ω k.1 i) P ∧
    iIndepFun (fun (k : {k : Fin (n + 1) // k ≠ i}) ω ↦ wignerMatrix ξ η (n + 1) ω k.1 i) P := by
  classical
  have hZ := aemeasurable_sumElim_ofReal hξ hη
  have hblk := hindep.finsets_comp hZ (wignerLeaveOutBlock n i)
    (pairwise_disjoint_wignerLeaveOutBlock n i)
  refine ⟨?_, ((hblk.precomp Sum.inr_injective).comp (fun k ↦ colEntryOfSingleton i k)
    (fun k ↦ measurable_colEntryOfSingleton i k)).congr fun k ↦
      .of_forall (colEntryOfSingleton_eq_wignerMatrix ξ η n i k)⟩
  have htwo := hblk.indepFun_finset₀ {Sum.inl ()} (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
    (by simp) (fun _ ↦ iIndepFun.aemeasurable_finset_comp hZ _)
  let φ₁ : ((j : ({Sum.inl ()} : Finset (Unit ⊕ {k : Fin (n + 1) // k ≠ i}))) →
      wignerLeaveOutBlock n i j.1 → ℂ) →
      Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ :=
    fun g ↦ minorOfBlock i (g ⟨Sum.inl (), Finset.mem_singleton_self _⟩)
  let φ₂ : ((j : (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ :
      Finset (Unit ⊕ {k : Fin (n + 1) // k ≠ i}))) → wignerLeaveOutBlock n i j.1 → ℂ) →
      ({k : Fin (n + 1) // k ≠ i} → ℂ) :=
    fun g k ↦ colEntryOfSingleton i k (g ⟨Sum.inr k, Finset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩⟩)
  exact (htwo.comp (φ := φ₁) (ψ := φ₂) ((measurable_minorOfBlock i).comp (measurable_pi_apply _))
    (measurable_pi_iff.2 fun k ↦
      (measurable_colEntryOfSingleton i k).comp (measurable_pi_apply _))).congr
    (.of_forall fun ω : Ω ↦ minorOfBlock_eq_submatrix ξ η n i ω)
    (.of_forall fun ω : Ω ↦ funext fun k ↦ colEntryOfSingleton_eq_wignerMatrix ξ η n i k ω)

private lemma wigner_col_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ≥0} {M4 : ℝ}
    {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ} (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v)
    (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4) (n : ℕ) (i : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ i}) :
    MemLp (fun ω ↦ wignerMatrix ξ η (n + 1) ω k.1 i) 4 P ∧
      (∫ ω, wignerMatrix ξ η (n + 1) ω k.1 i ∂P = 0) ∧
      (∫ ω, ‖wignerMatrix ξ η (n + 1) ω k.1 i‖ ^ 2 ∂P = (v : ℝ) / (n + 1 : ℝ)) ∧
      (∫ ω, ‖wignerMatrix ξ η (n + 1) ω k.1 i‖ ^ 4 ∂P ≤ M4 / (n + 1 : ℝ) ^ 2) := by
  have hn_sq : ‖(Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹‖ ^ 2 = (n + 1 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
  have hn_pow4 : ‖(Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹‖ ^ 4 = ((n + 1 : ℝ) ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hn_sq, inv_pow]
  by_cases h : k.1.val < i.val
  · simp only [wignerMatrix_apply_of_lt _ _ _ h]
    refine ⟨(hξ_mem _).const_mul _, by rw [integral_const_mul, hξ_mean, mul_zero],
      by simp_rw [norm_mul, mul_pow, hn_sq, integral_const_mul, hξ_var, div_eq_inv_mul], ?_⟩
    simp_rw [norm_mul, mul_pow, hn_pow4, integral_const_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hξ_m4 _) (by positivity)
  · have hgt : i.val < k.1.val := lt_of_le_of_ne (not_lt.1 h) (Fin.val_ne_of_ne k.2).symm
    simp only [wignerMatrix_apply_of_gt _ _ _ hgt]
    refine ⟨(hξ_mem _).star.const_mul _,
      by simp_rw [RCLike.star_def, integral_const_mul, integral_conj, hξ_mean, map_zero, mul_zero],
      by simp_rw [norm_mul, norm_star, mul_pow, hn_sq, integral_const_mul, hξ_var, div_eq_inv_mul],
      ?_⟩
    simp_rw [norm_mul, norm_star, mul_pow, hn_pow4, integral_const_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hξ_m4 _) (by positivity)

private lemma norm_diag_resolvent_wigner_add_inv_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (i : ι) {z mbar : ℂ} {v : ℝ≥0} {N : ℝ} (hz : 0 < z.im) (hN_pos : 0 < N)
    (hw_ne : z + (v : ℂ) * mbar ≠ 0) (hw_inv_le : ‖(z + (v : ℂ) * mbar)⁻¹‖ ≤ z.im⁻¹) :
    let A_minor : Matrix {k : ι // k ≠ i} {k : ι // k ≠ i} ℂ := A.submatrix (↑) (↑)
    let a_col : {k : ι // k ≠ i} → ℂ := fun k ↦ A k.1 i
    let m : ℂ := (N : ℂ)⁻¹ * (A - z • 1)⁻¹.trace
    let Q_diff : ℂ := star a_col ⬝ᵥ ((A_minor - z • 1)⁻¹ *ᵥ a_col) -
      (((v : ℝ) / N : ℝ) : ℂ) * (A_minor - z • 1)⁻¹.trace
    ‖(A - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹‖ ≤
      (z.im ^ 2)⁻¹ * (‖A i i‖ + ‖Q_diff‖ + 3 * (v : ℝ) / (z.im * N) + (v : ℝ) * ‖m - mbar‖) := by
  intro A_minor a_col m Q_diff
  have hdiag_norm : ‖(A - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    have hb := (Matrix.norm_apply_le_l2_opNorm (A - z • 1)⁻¹ i i).trans
      (hA.l2_opNorm_inv_sub_smul_one_le (by simpa using hz.ne'))
    rwa [RCLike.im_to_complex, abs_of_pos hz] at hb
  set q := star a_col ⬝ᵥ ((A_minor - z • 1)⁻¹ *ᵥ a_col)
  set u := A i i - z - q
  have hloo : (A - z • 1)⁻¹ i i = u⁻¹ := hA.inv_sub_smul_one_apply_self_eq (by simpa using hz.ne') i
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have him_pos := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
    rw [hloo, hu0, _root_.inv_zero] at him_pos; simp at him_pos
  have halg : u⁻¹ + (z + (v : ℂ) * mbar)⁻¹ =
      u⁻¹ * (A i i - (q - (v : ℂ) * mbar)) * (z + (v : ℂ) * mbar)⁻¹ := by
    calc u⁻¹ + (z + (v : ℂ) * mbar)⁻¹
        = u⁻¹ * ((z + (v : ℂ) * mbar) * (z + (v : ℂ) * mbar)⁻¹) +
            (u⁻¹ * u) * (z + (v : ℂ) * mbar)⁻¹ := by
            rw [mul_inv_cancel₀ hw_ne, inv_mul_cancel₀ hu_ne, mul_one, one_mul]
      _ = u⁻¹ * (A i i - (q - (v : ℂ) * mbar)) * (z + (v : ℂ) * mbar)⁻¹ := by dsimp only [u]; ring
  rw [hloo, halg, norm_mul, norm_mul, ← hloo, mul_right_comm]
  have hprod_inv : ‖(A - z • 1)⁻¹ i i‖ * ‖(z + (v : ℂ) * mbar)⁻¹‖ ≤ (z.im ^ 2)⁻¹ := by
    rw [sq, mul_inv]; exact mul_le_mul hdiag_norm hw_inv_le (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hprod_inv (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsplit : A i i - (q - (v : ℂ) * mbar) =
      A i i - Q_diff - (v : ℂ) * ((N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m) -
        (v : ℂ) * (m - mbar) := by dsimp only [Q_diff]; push_cast; ring
  have hv_norm (x : ℂ) : ‖(v : ℂ) * x‖ = (v : ℝ) * ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v.coe_nonneg]
  have hE3 : (v : ℝ) * ‖(N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m‖ ≤ 3 * (v : ℝ) / (z.im * N) := by
    dsimp only [m]
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos,
      norm_sub_rev]
    have htr := PaperLib.Matrix.IsHermitian.norm_trace_inv_sub_smul_one_sub_principalMinor_le
      hA i hz.ne'
    rw [abs_of_pos hz] at htr
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htr (by positivity)) v.coe_nonneg).trans_eq (by ring)
  have htri1 := norm_sub_le
    (A i i - Q_diff - (v : ℂ) * ((N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m)) ((v : ℂ) * (m - mbar))
  have htri2 := norm_sub_le (A i i - Q_diff) ((v : ℂ) * ((N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m))
  have htri3 := norm_sub_le (A i i) Q_diff
  rw [hsplit]; rw [hv_norm] at htri1 htri2; linarith

private lemma measurable_submatrix_ne {ι : Type*} (i : ι) :
    Measurable (fun M : Matrix ι ι ℂ ↦
      (M.submatrix (↑) (↑) : Matrix {k : ι // k ≠ i} {k : ι // k ≠ i} ℂ)) :=
  Measurable.of_eval_matrix _ fun a b ↦ Matrix.measurable_apply (i := a.1) (j := b.1)

private lemma measurable_inv_sub_smul_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) (i j : ι) : Measurable (fun B : Matrix ι ι ℂ ↦ (B - z • 1)⁻¹ i j) :=
  Matrix.measurable_apply.comp <| TauCeti.measurable_matrix_inv.comp <|
    Measurable.of_eval_matrix (fun B : Matrix ι ι ℂ ↦ B - z • 1) fun _ _ ↦ by
      simp only [Matrix.sub_apply]; exact Matrix.measurable_apply.sub measurable_const

private lemma norm_fixedPoint_residual_wignerMatrix_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ≥0} {M2 M4 : ℝ} (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun m ω ↦ (η m ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ m, MemLp (η m) 2 P) (hη_m2 : ∀ m, ∫ ω, η m ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
      (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    0 ≤ mbar.im ∧ ‖mbar‖ ≤ z.im⁻¹ ∧ ‖mbar + (z + (v : ℂ) * mbar)⁻¹‖ ≤
      (z.im ^ 2 * Real.sqrt (n + 1 : ℝ))⁻¹ *
        (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im) := by
  intro m mbar
  have hξ_aem : ∀ ij, AEMeasurable (ξ ij) P :=
    fun ij ↦ (hξ_mem ij).aestronglyMeasurable.aemeasurable
  have hη_aem : ∀ j, AEMeasurable (η j) P := fun j ↦ (hη_mem j).aestronglyMeasurable.aemeasurable
  have hm_int : Integrable m P :=
    integrable_resolventTransform_spectralMeasure_wignerMatrix hξ_aem hη_aem n hz.ne'
  have hm_lp2 : MemLp m 2 P :=
    memLp_resolventTransform_spectralMeasure_wignerMatrix hξ_aem hη_aem n hz.ne' 2
  have hmbar_im : 0 ≤ mbar.im := by
    have him_eq : mbar.im = ∫ ω, (m ω).im ∂P := (Complex.imCLM.integral_comp_comm hm_int).symm
    exact him_eq ▸ integral_nonneg fun _ ↦
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have hmbar_norm : ‖mbar‖ ≤ z.im⁻¹ :=
    (norm_integral_le_of_norm_le_const (C := z.im⁻¹) (ae_of_all _ fun ω ↦ by
      simpa [abs_of_pos hz] using norm_resolventTransform_le (μ :=
        ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ)) hz.ne')).trans_eq (by simp)
  refine ⟨hmbar_im, hmbar_norm, ?_⟩
  let N : ℝ := n + 1; have hN_cast : ((n + 1 : ℕ) : ℝ) = N := by simp [N]
  have hN_pos : 0 < N := by positivity
  have hsqrtN_le_N : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨hN_pos.le, by dsimp only [N]; nlinarith⟩
  have hw_ne : z + (v : ℂ) * mbar ≠ 0 := by
    simpa using sub_add_mul_ne_zero_of_im_pos (a := 0) (v := v) hz hmbar_im
  have hw_inv_le : ‖(z + (v : ℂ) * mbar)⁻¹‖ ≤ z.im⁻¹ := by
    simpa using norm_inv_sub_add_mul_le_of_im_pos (a := 0) (v := v) hz hmbar_im
  let C_err : ℝ := (z.im ^ 2 * Real.sqrt N)⁻¹ *
    (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im)
  have hrow (i : Fin (n + 1)) :
      Integrable (fun ω ↦ (wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹) P ∧
      ∫ ω, ‖(wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹‖ ∂P ≤ C_err := by
    let H (ω : Ω) := wignerMatrix ξ η (n + 1) ω
    let H_minor (ω : Ω) : Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ :=
      (H ω).submatrix (↑) (↑)
    let a_col (k : {k : Fin (n + 1) // k ≠ i}) (ω : Ω) : ℂ := H ω k.1 i
    have hH_meas : AEMeasurable H P :=
      aemeasurable_wignerMatrix (fun ij _ ↦ hξ_aem ij) (fun j _ ↦ hη_aem j)
    have hminor_meas : AEMeasurable H_minor P :=
      (measurable_submatrix_ne i).comp_aemeasurable hH_meas
    have hdiag_res_meas : AEMeasurable (fun ω ↦ (H ω - z • 1)⁻¹ i i) P :=
      (measurable_inv_sub_smul_one_apply z i i).comp_aemeasurable hH_meas
    have hdiag_res_norm (ω : Ω) : ‖(H ω - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
      open scoped Matrix.Norms.L2Operator in
      simpa [abs_of_pos hz] using (Matrix.norm_apply_le_l2_opNorm _ i i).trans
        ((wignerMatrix_isHermitian ξ η ω (n + 1)).l2_opNorm_inv_sub_smul_one_le hz.ne')
    have hrow_int : Integrable (fun ω ↦ (H ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹) P :=
      (MemLp.of_bound hdiag_res_meas.aestronglyMeasurable z.im⁻¹
        (ae_of_all _ hdiag_res_norm) (p := 1)).integrable le_rfl |>.add (integrable_const _)
    refine ⟨hrow_int, ?_⟩
    let E1 (ω : Ω) : ℝ := ‖H ω i i‖
    let Q_diff (ω : Ω) : ℂ :=
      star (fun k ↦ a_col k ω) ⬝ᵥ ((H_minor ω - z • 1)⁻¹ *ᵥ fun k ↦ a_col k ω) -
        (((v : ℝ) / N : ℝ) : ℂ) * (H_minor ω - z • 1)⁻¹.trace
    let E2 (ω : Ω) : ℝ := ‖Q_diff ω‖
    let c3 : ℝ := 3 * (v : ℝ) / (z.im * Real.sqrt N); let E4 (ω : Ω) : ℝ := (v : ℝ) * ‖m ω - mbar‖
    have hpoint' (ω : Ω) : ‖(H ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹‖ ≤
        (z.im ^ 2)⁻¹ * (E1 ω + E2 ω + c3 + E4 ω) := by
      have hH_herm := wignerMatrix_isHermitian ξ η ω (n + 1)
      have hm_eq : m ω = (N : ℂ)⁻¹ * (H ω - z • 1)⁻¹.trace := by
        dsimp only [m]
        rw [resolventTransform_spectralMeasure (H ω) hH_herm
          (hH_herm.notMem_spectrum_of_im_ne_zero hz.ne'), Fintype.card_fin]; simp [N]
      have hpt := norm_diag_resolvent_wigner_add_inv_le hH_herm i hz hN_pos hw_ne hw_inv_le
      rw [← hm_eq] at hpt; have : 3 * (v : ℝ) / (z.im * N) ≤ c3 := by dsimp only [c3]; gcongr
      exact hpt.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hE1_lp2 : MemLp (fun ω ↦ H ω i i) 2 P :=
      memLp_wignerMatrix_apply
        (fun ij _ ↦ (hξ_mem ij).mono_exponent (by norm_num)) (fun j _ ↦ hη_mem j) i i
    have hE1_int : Integrable E1 P := (hE1_lp2.integrable one_le_two).norm
    have hE1_bound : ∫ ω, E1 ω ∂P ≤ Real.sqrt M2 / Real.sqrt N := by
      refine (integral_norm_le_sqrt_integral_norm_sq hE1_lp2).trans ?_
      have hn_sq : ‖(Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹‖ ^ 2 = N⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, hN_cast, Real.sq_sqrt hN_pos.le]
      have hsq : ∫ ω, ‖H ω i i‖ ^ 2 ∂P ≤ M2 / N := by
        simp_rw [H, wignerMatrix_apply_self, norm_mul, mul_pow, hn_sq,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hη_m2 i.val) (by positivity)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_div hM2 N)
    obtain ⟨hind_minor_col, hind_col⟩ := indep_minor_and_col_wignerMatrix hξ_aem hη_aem hindep n i
    have hcol_mom := wigner_col_moments (η := η) hξ_mem hξ_mean hξ_var hξ_m4 n i
    have hQ_lp2 : MemLp Q_diff 2 P := memLp_two_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace
      hminor_meas (fun ω ↦ (wignerMatrix_isHermitian ξ η ω (n + 1)).submatrix _)
      hind_minor_col hz.ne' hind_col (fun k ↦ (hcol_mom k).1) (fun k ↦ (hcol_mom k).2.1)
      (fun k ↦ (hcol_mom k).2.2.1) (fun k ↦ (hcol_mom k).2.2.2) (by positivity)
    have hE2_int : Integrable E2 P := (hQ_lp2.integrable one_le_two).norm
    have hE2_bound : ∫ ω, E2 ω ∂P ≤ Real.sqrt (2 * M4) / (z.im * Real.sqrt N) := by
      refine (integral_norm_le_sqrt_integral_norm_sq hQ_lp2).trans ?_
      have hQ_sq := integral_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace_sq_le
        hminor_meas (fun ω ↦ (wignerMatrix_isHermitian ξ η ω (n + 1)).submatrix _)
        hind_minor_col hz.ne' hind_col (fun k ↦ (hcol_mom k).1) (fun k ↦ (hcol_mom k).2.1)
        (fun k ↦ (hcol_mom k).2.2.1) (fun k ↦ (hcol_mom k).2.2.2) (by positivity)
      have hcard_le : (Fintype.card {k : Fin (n + 1) // k ≠ i} : ℝ) ≤ N := by
        have hle := Fintype.card_subtype_le (fun k : Fin (n + 1) ↦ k ≠ i)
        rw [Fintype.card_fin] at hle; rw [← hN_cast]; exact_mod_cast hle
      have hQ_sq' : ∫ ω, ‖Q_diff ω‖ ^ 2 ∂P ≤ 2 * M4 / (z.im ^ 2 * N) :=
        hQ_sq.trans ((by dsimp only [N]; gcongr : _ ≤ 2 * (M4 / N ^ 2) * N / z.im ^ 2).trans_eq
          (by field_simp))
      refine (Real.sqrt_le_sqrt hQ_sq').trans_eq ?_
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg z.im), Real.sqrt_sq hz.le]
    have hE4_int : Integrable E4 P :=
      ((hm_lp2.sub (memLp_const mbar)).integrable one_le_two).norm.const_mul (v : ℝ)
    have hE4_bound : ∫ ω, E4 ω ∂P ≤ Real.sqrt 2 * (v : ℝ) / (z.im * Real.sqrt N) := by
      dsimp only [E4]; rw [integral_const_mul]
      have hconc := integral_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_sq_le
        hξ_aem hη_aem hindep n hz.ne'
      have hcs := integral_norm_le_sqrt_integral_norm_sq (hm_lp2.sub (memLp_const mbar))
      have hsqrt_conc : Real.sqrt (∫ ω, ‖m ω - mbar‖ ^ 2 ∂P) ≤
          Real.sqrt 2 / (z.im * Real.sqrt N) := by
        refine (Real.sqrt_le_sqrt hconc).trans_eq ?_
        rw [show (n + 1 : ℝ) * z.im ^ 2 = z.im ^ 2 * N by dsimp only [N]; ring,
          Real.sqrt_div zero_le_two, Real.sqrt_mul (sq_nonneg z.im), Real.sqrt_sq hz.le]
      exact (mul_le_mul_of_nonneg_left (hcs.trans hsqrt_conc) v.coe_nonneg).trans_eq (by ring)
    have hmaj_int : Integrable (fun ω ↦ (z.im ^ 2)⁻¹ * (E1 ω + E2 ω + c3 + E4 ω)) P :=
      (((hE1_int.add hE2_int).add (integrable_const c3)).add hE4_int).const_mul _
    refine (integral_mono hrow_int.norm hmaj_int hpoint').trans ?_
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ E1 ω + E2 ω + c3)
        ((hE1_int.add hE2_int).add (integrable_const c3)) hE4_int,
      integral_add (f := fun ω ↦ E1 ω + E2 ω) (hE1_int.add hE2_int) (integrable_const c3),
      integral_add hE1_int hE2_int, integral_const, probReal_univ, one_smul]
    have hsum_le : (∫ ω, E1 ω ∂P) + (∫ ω, E2 ω ∂P) + c3 + (∫ ω, E4 ω ∂P) ≤
        (Real.sqrt N)⁻¹ * (Real.sqrt M2 +
          (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im) := by
      refine (show _ ≤ Real.sqrt M2 / Real.sqrt N + Real.sqrt (2 * M4) / (z.im * Real.sqrt N) +
        c3 + Real.sqrt 2 * (v : ℝ) / (z.im * Real.sqrt N) by
          linarith [hE1_bound, hE2_bound, hE4_bound]).trans_eq ?_
      dsimp only [c3]; field_simp; ring
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by dsimp only [C_err]; field_simp)
  have havg_eq : mbar + (z + (v : ℂ) * mbar)⁻¹ =
      (N : ℂ)⁻¹ * ∑ i : Fin (n + 1),
        ∫ ω, ((wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹) ∂P := by
    have hsum_eq := (integral_finsetSum Finset.univ fun i _ ↦ (hrow i).1).symm
    have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN_pos.ne'
    have hcast_c : ((n + 1 : ℕ) : ℂ) = (N : ℂ) := by simp [N]
    have hpt (ω : Ω) : (∑ i : Fin (n + 1),
        ((wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹)) =
        (N : ℂ) * (m ω + (z + (v : ℂ) * mbar)⁻¹) := by
      have hH_herm := wignerMatrix_isHermitian ξ η ω (n + 1)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, hcast_c]; congr 1; dsimp only [m]
      rw [resolventTransform_spectralMeasure _ hH_herm
        (hH_herm.notMem_spectrum_of_im_ne_zero hz.ne'), Fintype.card_fin, hcast_c,
        mul_inv_cancel_left₀ hNc, Matrix.trace]; rfl
    rw [hsum_eq, integral_congr_ae (.of_forall hpt), integral_const_mul,
      inv_mul_cancel_left₀ hNc, integral_add hm_int (integrable_const _),
      integral_const, Complex.real_smul, probReal_univ, Complex.ofReal_one, one_mul]
  rw [havg_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (norm_integral_le_integral_norm _).trans (hrow i).2))
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hN_cast, inv_mul_cancel_left₀ hN_pos.ne']

end PasturRateHelpers

section PasturStieltjesRate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v : ℝ≥0} {M2 M4 : ℝ} {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}

/-- **Expected Stieltjes-transform convergence rate for Wigner matrices.** Under independent
centered `L⁴(P)` off-diagonal entries of variance `v` and fourth moment `≤ M4`, and independent
`L²(P)` diagonal entries of second moment `≤ M2` (without requiring centered diagonals), for every
`n : ℕ` and `0 < z.im`, the expected empirical Stieltjes transform of `wignerMatrix ξ η (n + 1)`
lies within `O((n + 1)^{-1/2})` of `resolventTransform (semicircleReal 0 v) z`. -/
theorem norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    ‖(∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P) -
        resolventTransform (semicircleReal 0 v) z‖ ≤
      (‖z‖ + (v : ℝ) / z.im) / (z.im ^ 3 * Real.sqrt (n + 1 : ℝ)) *
        (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im) := by
  obtain ⟨hmbar_im, hmbar_norm, hres⟩ := norm_fixedPoint_residual_wignerMatrix_le
    hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hz
  have hstab := norm_sub_resolventTransform_semicircleReal_le_fixedPoint
    (a := 0) (v := v) hz hmbar_im hmbar_norm
  simp only [Complex.ofReal_zero, sub_zero] at hstab
  exact hstab.trans ((mul_le_mul_of_nonneg_left hres (by positivity)).trans_eq (by field_simp))

/-- **Root-mean-square Stieltjes-transform convergence rate for Wigner matrices.** Under the
hypotheses of `norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le`, for every
`n : ℕ` and `0 < z.im`, the `L²(P)` root-mean-square error of the empirical Stieltjes transform
around `resolventTransform (semicircleReal 0 v) z` decays at rate `O((n + 1)^{-1/2})`. -/
theorem sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (∫ ω, ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 v) z‖ ^ 2 ∂P) ≤
      (Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt 2 / z.im +
        (‖z‖ + (v : ℝ) / z.im) / z.im ^ 3 *
          (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im)) := by
  let m : Ω → ℂ := fun ω ↦ resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
    (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z
  let mbar : ℂ := ∫ ω, m ω ∂P; let msc : ℂ := resolventTransform (semicircleReal 0 v) z
  have hm_lp2 : MemLp m 2 P := memLp_resolventTransform_spectralMeasure_wignerMatrix
    (fun ij ↦ (hξ_mem ij).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hη_mem i).aestronglyMeasurable.aemeasurable) n hz.ne' 2
  have htri : Real.sqrt (∫ ω, ‖m ω - msc‖ ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, ‖m ω - mbar‖ ^ 2 ∂P) + ‖mbar - msc‖ := by
    rw [show (fun ω ↦ ‖m ω - msc‖ ^ 2) = fun ω ↦ ‖(m ω - mbar) + (mbar - msc)‖ ^ 2 from
      funext fun ω ↦ by rw [sub_add_sub_cancel]]
    exact sqrt_integral_norm_add_sq_le (hm_lp2.sub (memLp_const mbar)) (mbar - msc)
  have hfluc : Real.sqrt (∫ ω, ‖m ω - mbar‖ ^ 2 ∂P) ≤
      (Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt 2 / z.im) := by
    refine (Real.sqrt_le_sqrt
      (integral_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_sq_le
        (fun ij ↦ (hξ_mem ij).aestronglyMeasurable.aemeasurable)
        (fun i ↦ (hη_mem i).aestronglyMeasurable.aemeasurable) hindep n hz.ne')).trans_eq ?_
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul (by positivity), Real.sqrt_sq hz.le]; field_simp
  exact htri.trans ((add_le_add hfluc
    (norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le
      hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hz)).trans_eq (by field_simp))

/-- **Mean-square Stieltjes-transform convergence rate for Wigner matrices.** Squared `L²(P)` form
of `sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le`. -/
theorem integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 v) z‖ ^ 2 ∂P ≤
      (n + 1 : ℝ)⁻¹ * (Real.sqrt 2 / z.im + (‖z‖ + (v : ℝ) / z.im) / z.im ^ 3 *
        (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) +
          Real.sqrt 2 * (v : ℝ)) / z.im)) ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
      hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hz) 2
  rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)] at hsq

end PasturStieltjesRate

-- Unconditional Rademacher non-vacuity check for Pastur's Wigner Stieltjes convergence rate.
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ),
      iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P ∧
      (∀ ij, MemLp (ξ ij) 4 P) ∧ (∀ ij, ∫ ω, ξ ij ω ∂P = 0) ∧
      (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = ((1 : ℝ≥0) : ℝ)) ∧ (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ 1) ∧
      (∀ i, MemLp (η i) 2 P) ∧ (∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ 1) ∧
      ∀ (n : ℕ) {z : ℂ}, 0 < z.im →
        ‖(∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
              (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P) -
            resolventTransform (semicircleReal 0 1) z‖ ≤
          (‖z‖ + 1 / z.im) / (z.im ^ 3 * Real.sqrt (n + 1 : ℝ)) *
            (1 + (Real.sqrt 2 + 3 + Real.sqrt 2) / z.im) := by
  let ν : Measure Bool := (2 : ℝ≥0)⁻¹ • Measure.dirac true + (2 : ℝ≥0)⁻¹ • Measure.dirac false
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.coe_inv, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure ((StrictUpper ⊕ ℕ) → Bool) := Measure.infinitePi fun _ ↦ ν
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ξ : StrictUpper → ((StrictUpper ⊕ ℕ) → Bool) → ℂ := fun ij ω ↦ (rad (ω (Sum.inl ij)) : ℂ)
  let η : ℕ → ((StrictUpper ⊕ ℕ) → Bool) → ℝ := fun i ω ↦ rad (ω (Sum.inr i))
  have hrad_c : Measurable fun b : Bool ↦ (rad b : ℂ) := measurable_of_finite _
  have hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P :=
    (iIndepFun_infinitePi (P := fun _ : StrictUpper ⊕ ℕ ↦ ν)
      (X := fun _ (b : Bool) ↦ (rad b : ℂ)) fun _ ↦ hrad_c).congr
      fun k ↦ .of_forall fun _ ↦ by cases k <;> rfl
  have hξ_norm (ij) (ω) : ‖ξ ij ω‖ = 1 := by dsimp only [ξ, rad]; cases ω (Sum.inl ij) <;> simp
  have hη_sq (i) (ω) : η i ω ^ 2 = 1 := by dsimp only [η, rad]; cases ω (Sum.inr i) <;> norm_num
  have hξ_mem (ij : StrictUpper) : MemLp (ξ ij) 4 P := MemLp.of_bound
    (hrad_c.comp (measurable_pi_apply (Sum.inl ij))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ (hξ_norm ij ω).le)
  have hη_mem (i : ℕ) : MemLp (η i) 2 P := MemLp.of_bound
    ((measurable_of_finite rad).comp (measurable_pi_apply (Sum.inr i))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by dsimp only [η, rad]; cases ω (Sum.inr i) <;> norm_num)
  have hξ_mean (ij : StrictUpper) : ∫ ω, ξ ij ω ∂P = 0 := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : StrictUpper ⊕ ℕ ↦ ν) (Sum.inl ij)
    have hmap := integral_map (μ := P) hmp.measurable.aemeasurable hrad_c.aestronglyMeasurable
    rw [hmp.map_eq, integral_add_measure Integrable.of_finite Integrable.of_finite] at hmap
    simpa [ξ, ν, rad] using hmap.symm
  let _ : Nonempty (StrictUpper ⊕ ℕ) := ⟨Sum.inr 0⟩
  have hξ_var (ij : StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = ((1 : ℝ≥0) : ℝ) := by simp [hξ_norm]
  refine ⟨(StrictUpper ⊕ ℕ) → Bool, inferInstance, inferInstance, P, inferInstance, ξ, η, hindep,
    hξ_mem, hξ_mean, hξ_var, fun ij ↦ by simp [hξ_norm], hη_mem, fun i ↦ by simp [hη_sq],
    fun n z hz ↦ ?_⟩
  simpa using norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le (v := 1)
    zero_le_one zero_le_one hindep hξ_mem hξ_mean hξ_var (fun ij ↦ by simp [hξ_norm]) hη_mem
    (fun i ↦ by simp [hη_sq]) n hz

end PaperLib.Probability

end
