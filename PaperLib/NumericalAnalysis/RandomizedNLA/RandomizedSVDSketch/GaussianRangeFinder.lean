/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Analysis.Matrix.PinvPerturbation
import PaperLib.NumericalAnalysis.RandomizedNLA.RandomizedSVDSketch.RandomizedRangeFinder
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Gaussian Range-Finder Expected Frobenius Error Bounds

This module establishes expected squared Frobenius norm bounds for Moore–Penrose pseudoinverses of
standard Gaussian rectangular matrices and the resulting expected Frobenius error bounds for
randomized Gaussian range finders, proved unconditionally under standard Lean axioms:

1. **Gaussian Bilinear Second Moment**: for `G ~ N(0, 1)^{r × l}` and deterministic `S, T`,
   `𝔼[‖S * G * T‖_F²] = ‖S‖_F² * ‖T‖_F²`.
2. **Gaussian Pseudoinverse Second Moment**: for `G ~ N(0, 1)^{k × (k + p)}` with `p ≥ 2`,
   `𝔼[‖G⁺‖_F²] = k / (p - 1)`.
3. **Gaussian Range-Finder Expected Squared Frobenius Error**: for `A ∈ ℝ^{m × n}`, target rank `k`,
   oversampling `p ≥ 2`, and `Ω ~ N(0, 1)^{n × (k + p)}`,
   `𝔼[‖(1 - (A * Ω) * (A * Ω).pinv) * A‖_F²] ≤ (1 + k / (p - 1)) * ∑_{j ≥ k} σ_j(A)²`.
4. **Gaussian Range-Finder Expected Frobenius Error**: by Jensen's inequality,
   `𝔼[‖(1 - (A * Ω) * (A * Ω).pinv) * A‖_F] ≤ √(1 + k / (p - 1)) * (∑_{j ≥ k} σ_j(A)²)^{1/2}`.

## Main results

- `PaperLib.NumericalAnalysis.RandomizedNLA.integral_frobenius_norm_sq_mul_stdGaussianMatrix_mul`:
  integrability and exact expectation `‖S‖ ^ 2 * ‖T‖ ^ 2` of `‖S * G * T‖ ^ 2` under
  `stdGaussianMatrix r l` (HMT Proposition 10.1).
- `PaperLib.NumericalAnalysis.RandomizedNLA.ae_isUnit_mul_transpose_stdGaussianMatrix`:
  almost-sure invertibility of the Gram matrix `G * Gᵀ` for `G ~ N(0, 1)^{k × l}` with `k ≤ l`.
- `PaperLib.NumericalAnalysis.RandomizedNLA.integral_frobenius_norm_sq_pinv_stdGaussianMatrix`:
  integrability and exact expectation `k / (p - 1)` of `‖G.pinv‖ ^ 2` under
  `stdGaussianMatrix k (k + p)` for `2 ≤ p`.
- `PaperLib.NumericalAnalysis.RandomizedNLA.gaussianRangeFinder_expectedFrobenius_sq_bound`:
  expected squared Frobenius error bound for the Gaussian range finder `Y = A * Ω`.
- `PaperLib.NumericalAnalysis.RandomizedNLA.gaussianRangeFinder_expectedFrobenius_bound`:
  expected Frobenius error bound for the Gaussian range finder `Y = A * Ω`.

## References

* N. Halko, P.-G. Martinsson, and J. A. Tropp, *Finding structure with randomness: probabilistic
  algorithms for constructing approximate matrix decompositions* (2011), SIAM Review 53(2), 217-288,
  Propositions 10.1–10.2 and Theorem 10.5, doi:10.1137/090771806.
-/

public section

namespace PaperLib.NumericalAnalysis.RandomizedNLA

open Matrix Matrix.OrderedSVD MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open NumericalAnalysis.SchwarzFilterSketch (frobenius_norm_sq_one_sub_rangeProj_mul_le
  frobenius_norm_one_sub_rangeProj_mul_le hmtDeterministic_rangeFinder_projector_bound)
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.Frobenius

section GaussianExpectation

/-! ### Algebraic, SVD-Tail, and Measurability Helpers -/

private lemma one_sub_idempotent {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP]
  abel

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

private lemma frobenius_norm_sq_mul_left_of_orthonormal {m k n : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) (W : Matrix (Fin k) (Fin n) ℝ) :
    ‖Q * W‖ ^ 2 = ‖W‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q W, hQ, Matrix.one_mul]

private lemma frobenius_norm_sq_mul_right_of_orthonormal {m k n : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) {R : Matrix (Fin n) (Fin k) ℝ} (hR : Rᵀ * R = 1) :
    ‖W * Rᵀ‖ ^ 2 = ‖W‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose, frobenius_norm_sq_eq_trace_mul_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Rᵀ R Wᵀ, hR, Matrix.one_mul]

private lemma unitary_transpose_mul {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.1

private lemma unitary_mul_transpose {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.2

private lemma unitary_split_ortho {n k : ℕ} (hkn : k ≤ n) (V : Matrix.unitaryGroup (Fin n) ℝ) :
    let V₁ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 := by
  intro V₁ V₂
  have hVl := unitary_transpose_mul V
  have hVr := unitary_mul_transpose V
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simpa [V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hVl ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩)
        ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
  · ext i j
    simpa [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hVl ⟨k + i.1, by have := i.isLt; omega⟩)
        ⟨k + j.1, by have := j.isLt; omega⟩
  · ext i j
    have hne : (⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ : Fin n) ≠
        ⟨k + j.1, by have := j.isLt; omega⟩ := fun h ↦ by have := Fin.mk.inj h; omega
    simpa [V₁, V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne] using
      congr_fun (congr_fun hVl ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩)
        ⟨k + j.1, by have := j.isLt; omega⟩
  · ext i j
    have h1 := congr_fun (congr_fun hVr i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      V₁, V₂, Matrix.of_apply] at h1 ⊢
    rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ a.1 < k)]
    congr 1
    · exact Finset.sum_bij (fun a _ ↦ ⟨a.1, lt_of_lt_of_le a.isLt hkn⟩)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · exact Finset.sum_bij (fun a _ ↦ ⟨k + a.1, by have := a.isLt; omega⟩)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
        (fun b hb ↦ ⟨⟨b.1 - k, by have := (Finset.mem_filter.mp hb).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.mp hb).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)

private lemma frobenius_norm_sq_svd_tail {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (hSVD : A = (U : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ) :
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    ‖A * V₂‖ ^ 2 =
      ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 := by
  intro V₂
  let Um : Matrix (Fin m) (Fin m) ℝ := U
  let Vm : Matrix (Fin n) (Fin n) ℝ := V
  have hA_eq : A = Um * Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * Vmᵀ := by
    simpa [Um, Vm, Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
  conv_lhs => rw [hA_eq, Matrix.mul_assoc Um, Matrix.mul_assoc Um, Matrix.mul_assoc]
  rw [frobenius_norm_sq_mul_left_of_orthonormal (unitary_transpose_mul U),
    frobenius_norm_sq_eq_sum_sq]
  have hVmV₂ : Vmᵀ * V₂ = Matrix.of fun (a : Fin n) (c : Fin (n - k)) ↦
      if (a : ℕ) = k + (c : ℕ) then (1 : ℝ) else 0 := by
    ext a c
    simpa [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun (unitary_transpose_mul V) a) ⟨k + c.1, by have := c.isLt; omega⟩
  have hrow (i : Fin m) :
      ∑ b : Fin (n - k), (Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
        (Vmᵀ * V₂)) i b ^ 2 =
        if h : k ≤ i.1 ∧ i.1 < min m n then Matrix.OrderedSVD.singVal A ⟨i.1, h.2⟩ ^ 2 else 0 := by
    have hentry (b : Fin (n - k)) :
        (Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * (Vmᵀ * V₂)) i b =
          if h : (i : ℕ) = k + (b : ℕ) then Matrix.OrderedSVD.singVal A
            ⟨i.1, Nat.lt_min.mpr ⟨i.isLt, h ▸ (by have := b.isLt; omega)⟩⟩ else 0 := by
      rw [hVmV₂]
      simp only [Matrix.mul_apply, Matrix.OrderedSVD.rectDiag_apply, Matrix.of_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨k + b.1, by have := b.isLt; omega⟩]
      · by_cases hib : (i : ℕ) = k + (b : ℕ) <;> simp [hib]
      · intro a _ ha
        simp [show (a : ℕ) ≠ k + (b : ℕ) from fun h ↦ ha (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hentry]
    by_cases h : k ≤ i.1 ∧ i.1 < min m n
    · simp only [h, and_self, ↓reduceDIte]
      have hbk : i.1 - k < n - k := by have := Nat.lt_min.mp h.2; omega
      rw [Finset.sum_eq_single ⟨i.1 - k, hbk⟩]
      · simp [Nat.add_sub_of_le h.1]
      · intro b _ hb
        simp [show (i : ℕ) ≠ k + (b : ℕ) from fun heq ↦ hb (Fin.ext (by dsimp; omega))]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [show (i : ℕ) ≠ k + (b : ℕ) from fun heq ↦
        h ⟨by omega, Nat.lt_min.mpr ⟨i.isLt, by have := b.isLt; omega⟩⟩]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      if h : k ≤ i ∧ i < min m n then Matrix.OrderedSVD.singVal A ⟨i, h.2⟩ ^ 2 else 0)]
  have hsplit := Finset.sum_range_add (fun i ↦ if h : k ≤ i ∧ i < min m n then
    Matrix.OrderedSVD.singVal A ⟨i, h.2⟩ ^ 2 else 0) (min m n) (m - min m n)
  rw [Nat.add_sub_of_le (Nat.min_le_left m n)] at hsplit
  have htail0 : ∑ i ∈ Finset.range (m - min m n),
      (if h : k ≤ min m n + i ∧ min m n + i < min m n then
        Matrix.OrderedSVD.singVal A ⟨min m n + i, h.2⟩ ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> [omega; rfl]
  rw [hsplit, htail0, add_zero]
  symm
  rw [show (∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) =
      ∑ j : Fin (min m n), if h : j.1 < min m n then
        (if k ≤ j.1 then Matrix.OrderedSVD.singVal A ⟨j.1, h⟩ ^ 2 else 0) else 0 from
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt],
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if h : j < min m n then
      (if k ≤ j then Matrix.OrderedSVD.singVal A ⟨j, h⟩ ^ 2 else 0) else 0)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hkj : k ≤ j <;> simp [Finset.mem_range.mp hj, hkj]

private lemma measurable_frobenius_norm_sq {m n : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A‖ ^ 2) := by
  rw [show (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A‖ ^ 2) =
      fun A ↦ ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 from funext frobenius_norm_sq_eq_sum_sq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).pow_const 2

private lemma measurable_one_sub_rangeProj {m l : ℕ} :
    Measurable (fun Y : Matrix (Fin m) (Fin l) ℝ ↦ 1 - Y * Y.pinv) :=
  (continuous_const.sub continuous_id).measurable.comp
    (TauCeti.measurable_matrix_mul.comp
      (measurable_id.prodMk (Matrix.measurable_pinv_rclike (𝕜 := ℝ))))

private lemma measurable_frobenius_norm_sq_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2) :=
  measurable_frobenius_norm_sq.comp (TauCeti.measurable_matrix_mul.comp
    ((measurable_one_sub_rangeProj.comp
      (TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_id))).prodMk
      measurable_const))

/-! ### Chi-Squared Inverse Moment and Gaussian Matrix Bilinear Expectations -/

private lemma integral_inv_chiSquaredMeasure (p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun x : ℝ ↦ x⁻¹) (TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1)) ∧
      ∫ x : ℝ, x⁻¹ ∂TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1) = 1 / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hq : -(((p : ℝ) + 1) / 2) < (-1 : ℝ) := by linarith
  rw [show (fun x : ℝ ↦ x⁻¹) =
    fun x : ℝ ↦ x ^ (-1 : ℝ) from funext fun x ↦ (Real.rpow_neg_one x).symm]
  refine ⟨(TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hp1 (-1)).mpr hq, ?_⟩
  rw [TauCeti.Probability.integral_rpow_chiSquaredMeasure hp1 hq]
  have hpos : (0 : ℝ) < ((p : ℝ) - 1) / 2 := by linarith
  have hG : Real.Gamma (((p : ℝ) + 1) / 2) =
      (((p : ℝ) - 1) / 2) * Real.Gamma (((p : ℝ) - 1) / 2) := by
    rw [show ((p : ℝ) + 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by ring, Real.Gamma_add_one hpos.ne']
  have hGne : Real.Gamma (((p : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [show ((p : ℝ) + 1) / 2 + -1 = ((p : ℝ) - 1) / 2 by ring, hG, Real.rpow_neg_one]
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hGne, hpm]

private lemma stdGaussianMatrix_entries_iid (r l : ℕ) :
    (∀ p : Fin r × Fin l, HasLaw (fun G : Matrix (Fin r) (Fin l) ℝ ↦ G p.1 p.2)
      (gaussianReal 0 1) (TauCeti.Probability.stdGaussianMatrix r l)) ∧
    iIndepFun (fun (p : Fin r × Fin l) (G : Matrix (Fin r) (Fin l) ℝ) ↦ G p.1 p.2)
      (TauCeti.Probability.stdGaussianMatrix r l) := by
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix r l
  have hlaw (p : Fin r × Fin l) :
      HasLaw (fun G : Matrix (Fin r) (Fin l) ℝ ↦ G p.1 p.2) (gaussianReal 0 1)
        (TauCeti.Probability.stdGaussianMatrix r l) := by
    refine ⟨((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).aemeasurable, ?_⟩
    rw [show (TauCeti.Probability.stdGaussianMatrix r l).map (fun G ↦ G p.1 p.2) =
        (Measure.pi fun _ : Fin r × Fin l ↦ gaussianReal 0 1).map (fun x ↦ x p) by
      rw [← hmp.map_eq, Measure.map_map (measurable_pi_apply p) hmp.measurable]
      rfl,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin r × Fin l ↦ gaussianReal 0 1) p).map_eq]
  refine ⟨hlaw, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hlaw p).aemeasurable,
    show (TauCeti.Probability.stdGaussianMatrix r l).map (fun G (p : Fin r × Fin l) ↦ G p.1 p.2) =
      Measure.pi fun _ : Fin r × Fin l ↦ gaussianReal 0 1 from hmp.map_eq]
  congr 1
  funext p
  exact (hlaw p).map_eq.symm

/-- **Bilinear Gaussian matrix second moment (HMT Proposition 10.1)**:
for deterministic `S : Matrix (Fin m) (Fin r) ℝ`, `T : Matrix (Fin l) (Fin k) ℝ`, and
`G ~ N(0, 1)^{r × l}`, `𝔼[‖S * G * T‖_F²] = ‖S‖_F² * ‖T‖_F²`. -/
theorem integral_frobenius_norm_sq_mul_stdGaussianMatrix_mul {m r l k : ℕ}
    (S : Matrix (Fin m) (Fin r) ℝ) (T : Matrix (Fin l) (Fin k) ℝ) :
    Integrable (fun G : Matrix (Fin r) (Fin l) ℝ ↦ ‖S * G * T‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix r l) ∧
    ∫ G : Matrix (Fin r) (Fin l) ℝ, ‖S * G * T‖ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix r l = ‖S‖ ^ 2 * ‖T‖ ^ 2 := by
  let μ := TauCeti.Probability.stdGaussianMatrix r l
  change Integrable (fun G : Matrix (Fin r) (Fin l) ℝ ↦ ‖S * G * T‖ ^ 2) μ ∧
    ∫ G : Matrix (Fin r) (Fin l) ℝ, ‖S * G * T‖ ^ 2 ∂μ = ‖S‖ ^ 2 * ‖T‖ ^ 2
  -- Step 1: Extract i.i.d. moments and pairwise covariances of the entries of `G`.
  obtain ⟨hlaw, hindep⟩ := stdGaussianMatrix_entries_iid r l
  have hmem (p : Fin r × Fin l) : MemLp (fun G : Matrix (Fin r) (Fin l) ℝ ↦ G p.1 p.2) 4 μ := by
    have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 4
    rw [← (hlaw p).map_eq] at h4
    exact (memLp_map_measure_iff h4.aestronglyMeasurable (hlaw p).aemeasurable).mp h4
  have hpi (p q : Fin r × Fin l) : Integrable (fun G : Matrix (Fin r) (Fin l) ℝ ↦
      G p.1 p.2 * G q.1 q.2) μ :=
    ((hmem p).mono_exponent (p := 2) (by norm_num)).integrable_mul
      ((hmem q).mono_exponent (p := 2) (by norm_num))
  have hpv (p q : Fin r × Fin l) :
      ∫ G : Matrix (Fin r) (Fin l) ℝ, G p.1 p.2 * G q.1 q.2 ∂μ = if p = q then 1 else 0 := by
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, ← sq]
      rw [show ∫ G, G p.1 p.2 ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 by
        rw [← (hlaw p).map_eq, integral_map (hlaw p).aemeasurable (by fun_prop)]]
      have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      have hm0 : ∫ x : ℝ, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
      rw [variance_eq_integral aemeasurable_id, hm0] at hv
      simpa using hv
    · simp only [hpq, ↓reduceIte]
      rw [(hindep.indepFun hpq).integral_fun_mul_eq_mul_integral (hmem p).aestronglyMeasurable
        (hmem q).aestronglyMeasurable, (hlaw p).integral_eq, integral_id_gaussianReal, zero_mul]
  -- Step 2: Expand `‖S * G * T‖ ^ 2` bilinearly in the matrix entries of `G`.
  let c (p q : Fin r × Fin l) : ℝ :=
    (∑ i : Fin m, S i p.1 * S i q.1) * (∑ j : Fin k, T p.2 j * T q.2 j)
  have hexp (G : Matrix (Fin r) (Fin l) ℝ) :
      ‖S * G * T‖ ^ 2 = ∑ p : Fin r × Fin l, ∑ q : Fin r × Fin l,
        c p q * (G p.1 p.2 * G q.1 q.2) := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have hmul (i : Fin m) (j : Fin k) : ((S * G * T) i j) ^ 2 =
        ∑ p : Fin r × Fin l, ∑ q : Fin r × Fin l,
          ((S i p.1 * S i q.1) * (T p.2 j * T q.2 j)) * (G p.1 p.2 * G q.1 q.2) := by
      have hent : (S * G * T) i j = ∑ p : Fin r × Fin l, (S i p.1 * T p.2 j) * G p.1 p.2 := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hent, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hmul]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  -- Step 3: Integrate termwise to recover `‖S‖ ^ 2 * ‖T‖ ^ 2`.
  refine ⟨by simp_rw [hexp]; exact integrable_finsetSum Finset.univ fun _ _ ↦
    integrable_finsetSum Finset.univ fun _ _ ↦ (hpi _ _).const_mul _, ?_⟩
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
    (hpi _ _).const_mul _]
  have hp (p : Fin r × Fin l) :
      ∫ G, (∑ q : Fin r × Fin l, c p q * (G p.1 p.2 * G q.1 q.2)) ∂μ = c p p := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ (hpi _ _).const_mul _,
      Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, hpv],
      Finset.sum_eq_single p]
    · simp only [↓reduceIte, mul_one]
    · intro q _ hq; simp [Ne.symm hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun p _ ↦ hp p, Fintype.sum_prod_type]
  simp only [c, ← sq, frobenius_norm_sq_eq_sum_sq, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a i ↦ S i a ^ 2), Finset.sum_comm (f := fun b j ↦ T b j ^ 2)]

/-! ### Full-Row-Rank Almost-Sure Invertibility and Diagonal Gram Reciprocal -/

private lemma real_isHermitian_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal hH.eigenvalues * Uᵀ := by
  refine ⟨unitary_transpose_mul _, unitary_mul_transpose _, ?_⟩
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

private lemma pinv_eq_of_isUnit_mul_transpose {k l : ℕ} {G : Matrix (Fin k) (Fin l) ℝ}
    (hG : IsUnit (G * Gᵀ)) : G.pinv = Gᵀ * (G * Gᵀ)⁻¹ := by
  rw [Matrix.pinv_eq_transpose_mul_pinv_mul_transpose, hG.pinv_eq_inv]

private lemma mul_pinv_eq_one_of_isUnit_mul_transpose {k l : ℕ} {G : Matrix (Fin k) (Fin l) ℝ}
    (hG : IsUnit (G * Gᵀ)) : G * G.pinv = 1 := by
  rw [pinv_eq_of_isUnit_mul_transpose hG, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)]

private lemma measurePreserving_splitFirstCol_stdGaussianMatrix (d m : ℕ) :
    MeasurePreserving
      (fun M : Matrix (Fin d) (Fin (1 + m)) ℝ ↦
        (WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd m 0)), M.submatrix id (Fin.natAdd 1)))
      (TauCeti.Probability.stdGaussianMatrix d (1 + m))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (TauCeti.Probability.stdGaussianMatrix d m)) := by
  have hT1 : MeasurePreserving
      (Matrix.transpose : Matrix (Fin d) (Fin (1 + m)) ℝ → Matrix (Fin (1 + m)) (Fin d) ℝ)
      (TauCeti.Probability.stdGaussianMatrix d (1 + m))
      (TauCeti.Probability.stdGaussianMatrix (1 + m) d) :=
    ⟨by fun_prop, TauCeti.Probability.map_transpose_stdGaussianMatrix d (1 + m)⟩
  have hrow1 : MeasurePreserving
      (fun A : Matrix (Fin 1) (Fin d) ℝ ↦ WithLp.toLp 2 (fun i : Fin d ↦ A 0 i))
      (TauCeti.Probability.stdGaussianMatrix 1 d) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hpi : MeasurePreserving (fun A : Matrix (Fin 1) (Fin d) ℝ ↦ fun i : Fin d ↦ A 0 i)
        (TauCeti.Probability.stdGaussianMatrix 1 d) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
      ((measurePreserving_piCongrLeft (fun _ : Fin d ↦ gaussianReal 0 1)
          (Equiv.uniqueProd (Fin d) (Fin 1))).comp
        (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 d)).congr
          (by fun_prop) (ae_of_all _ fun A ↦ by
            funext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply])
    exact (MeasurePreserving.mk (by fun_prop) ProbabilityTheory.map_pi_eq_stdGaussian).comp hpi
  have hT2 : MeasurePreserving
      (Matrix.transpose : Matrix (Fin m) (Fin d) ℝ → Matrix (Fin d) (Fin m) ℝ)
      (TauCeti.Probability.stdGaussianMatrix m d) (TauCeti.Probability.stdGaussianMatrix d m) :=
    ⟨by fun_prop, TauCeti.Probability.map_transpose_stdGaussianMatrix m d⟩
  refine ((hrow1.prod hT2).comp
    ((TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 m d).comp hT1)).congr
      (by fun_prop) (ae_of_all _ fun _ ↦ Prod.ext (by ext; rfl) (by ext; rfl))

private lemma measure_submodule_stdGaussian_eq_zero {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W < d) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) (W : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have horth : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = d := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal W
  have hpos : (0 : ℝ) < (Module.finrank ℝ Wᗮ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖Wᗮ.starProjection x‖ ^ 2) ⁻¹' {0} := by
    intro x hx
    have hmem := Submodule.starProjection_apply_mem Wᗮ x
    have h1 : inner ℝ (x - Wᗮ.starProjection x) (Wᗮ.starProjection x) = 0 :=
      (Submodule.mem_orthogonal' Wᗮ _).mp (Submodule.sub_starProjection_mem_orthogonal x) _ hmem
    have h2 : inner ℝ x (Wᗮ.starProjection x) = 0 :=
      real_inner_comm (Wᗮ.starProjection x) x ▸ (Submodule.mem_orthogonal' W _).mp hmem x hx
    rw [inner_sub_left, h2, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq] at h1
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using h1
  refine le_antisymm ?_ bot_le
  calc stdGaussian (EuclideanSpace ℝ (Fin d)) (W : Set (EuclideanSpace ℝ (Fin d)))
      ≤ stdGaussian (EuclideanSpace ℝ (Fin d))
          ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖Wᗮ.starProjection x‖ ^ 2) ⁻¹' {0}) :=
        measure_mono hsub
    _ = TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ Wᗮ) {0} := by
        rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
          Wᗮ.map_norm_sq_starProjection_stdGaussian]
    _ = 0 := TauCeti.Probability.chiSquaredMeasure_singleton hpos 0

private lemma det_transpose_mul_eq_zero_iff_not_injective {d q : ℕ} (A : Matrix (Fin d) (Fin q) ℝ) :
    (Aᵀ * A).det = 0 ↔ ¬ Function.Injective A.mulVec := by
  have h1 : IsUnit (Aᵀ * A) ↔ Function.Injective A.mulVec := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A
  rw [← h1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

private lemma measure_not_injective_mulVec_stdGaussianMatrix_one_add {d m : ℕ} (hmd : 1 + m ≤ d)
    (ihm : TauCeti.Probability.stdGaussianMatrix d m
      {A : Matrix (Fin d) (Fin m) ℝ | ¬ Function.Injective A.mulVec} = 0) :
    TauCeti.Probability.stdGaussianMatrix d (1 + m)
      {A : Matrix (Fin d) (Fin (1 + m)) ℝ | ¬ Function.Injective A.mulVec} = 0 := by
  let recombine : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ →
      Matrix (Fin d) (Fin (1 + m)) ℝ :=
    fun p ↦ Matrix.of fun i j ↦ Fin.addCases (fun _ : Fin 1 ↦ p.1 i) (fun k ↦ p.2 i k) j
  let S_pair : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ) :=
    {p | ((recombine p)ᵀ * recombine p).det = 0}
  have hS_meas : MeasurableSet S_pair := by
    have hcont_entry : ∀ (i : Fin d) (j : Fin (1 + m)),
        Continuous (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ ↦
          recombine p i j) := fun i j ↦
      Fin.addCases (fun _ ↦ by
          simp only [recombine, Matrix.of_apply, Fin.addCases_left]; fun_prop)
        (fun k ↦ by simp only [recombine, Matrix.of_apply, Fin.addCases_right]; fun_prop) j
    exact (isClosed_eq (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop).matrix_det
      continuous_const).measurableSet
  let φ : Matrix (Fin d) (Fin (1 + m)) ℝ →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ :=
    fun M ↦ (WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd m 0)), M.submatrix id (Fin.natAdd 1))
  have hφ_mp : MeasurePreserving φ (TauCeti.Probability.stdGaussianMatrix d (1 + m))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (TauCeti.Probability.stdGaussianMatrix d m)) :=
    measurePreserving_splitFirstCol_stdGaussianMatrix d m
  have hrecomb_φ : ∀ A : Matrix (Fin d) (Fin (1 + m)) ℝ, recombine (φ A) = A := fun A ↦ by
    ext i j
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · fin_cases k; simp [recombine, φ]
    · simp [recombine, φ]
  have hsub : {A : Matrix (Fin d) (Fin (1 + m)) ℝ | ¬ Function.Injective A.mulVec} ⊆
      φ ⁻¹' S_pair := by
    intro A hA
    change ((recombine (φ A))ᵀ * recombine (φ A)).det = 0
    rw [hrecomb_φ, det_transpose_mul_eq_zero_iff_not_injective]
    exact hA
  have hslice_ae : ∀ᵐ B ∂TauCeti.Probability.stdGaussianMatrix d m,
      stdGaussian (EuclideanSpace ℝ (Fin d)) {a₀ | (a₀, B) ∈ S_pair} = 0 := by
    filter_upwards [show ∀ᵐ B ∂TauCeti.Probability.stdGaussianMatrix d m,
        Function.Injective B.mulVec from by rw [ae_iff]; exact ihm] with B hB
    have hslice_sub : {a₀ : EuclideanSpace ℝ (Fin d) | (a₀, B) ∈ S_pair} ⊆
        (LinearMap.range B.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) := by
      intro a₀ ha₀
      have hnot := (det_transpose_mul_eq_zero_iff_not_injective _).mp ha₀
      by_contra hnot_mem
      apply hnot
      intro u v huv
      have hdiff : (recombine (a₀, B)) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      let c : ℝ := (u - v) (Fin.castAdd m 0)
      let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ (u - v) (Fin.natAdd 1 k))
      have hlin : c • a₀ + B.toEuclideanLin w = 0 := by
        ext i
        have hi := congrFun hdiff i
        simp only [Matrix.mulVec, dotProduct, recombine, Matrix.of_apply, Pi.zero_apply] at hi
        rw [Fin.sum_univ_add, Fin.sum_univ_one] at hi
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, c, w,
          Fin.addCases_left, Fin.addCases_right, mul_comm] using hi
      have hc : c = 0 := by
        by_contra hc0
        apply hnot_mem
        refine ⟨(-c⁻¹) • w, ?_⟩
        have hBa : B.toEuclideanLin w = -(c • a₀) := eq_neg_of_add_eq_zero_right hlin
        rw [map_smul, hBa, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hc, zero_smul, zero_add] at hlin
      have hw : w = 0 := WithLp.ofLp_injective 2 (hB (by
        change B *ᵥ w.ofLp = B *ᵥ 0
        rw [Matrix.mulVec_zero]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hlin))
      ext j
      refine sub_eq_zero.mp (Fin.addCases (fun k ↦ by fin_cases k; exact hc)
        (fun k ↦ congrFun (congrArg WithLp.ofLp hw) k) j)
    exact measure_mono_null hslice_sub (measure_submodule_stdGaussian_eq_zero _ (by
      have hle := (LinearMap.finrank_range_le B.toEuclideanLin).trans_eq
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
      omega))
  refine le_antisymm ?_ bot_le
  calc TauCeti.Probability.stdGaussianMatrix d (1 + m)
          {A : Matrix (Fin d) (Fin (1 + m)) ℝ | ¬ Function.Injective A.mulVec}
      ≤ ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (TauCeti.Probability.stdGaussianMatrix d m)) S_pair :=
        (measure_mono hsub).trans_eq (hφ_mp.measure_preimage hS_meas.nullMeasurableSet)
    _ = 0 := by
        rw [Measure.prod_apply_symm hS_meas]
        exact (lintegral_congr_ae hslice_ae).trans lintegral_zero

private lemma measure_not_injective_mulVec_stdGaussianMatrix_eq_zero {d q : ℕ} (hqd : q ≤ d) :
    TauCeti.Probability.stdGaussianMatrix d q
      {A : Matrix (Fin d) (Fin q) ℝ | ¬ Function.Injective A.mulVec} = 0 := by
  induction q with
  | zero =>
    have hempty : {A : Matrix (Fin d) (Fin 0) ℝ | ¬ Function.Injective A.mulVec} = ∅ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact fun u v _ ↦ Subsingleton.elim u v
    rw [hempty, measure_empty]
  | succ m ihm =>
    rw [show m + 1 = 1 + m by omega]
    exact measure_not_injective_mulVec_stdGaussianMatrix_one_add (by omega) (ihm (by omega))

/-- **Almost-sure full row rank of a wide standard Gaussian matrix**:
for `k ≤ l`, the Gram matrix `G * Gᵀ` is almost surely invertible under
`stdGaussianMatrix k l`. -/
theorem ae_isUnit_mul_transpose_stdGaussianMatrix {k l : ℕ} (hkl : k ≤ l) :
    ∀ᵐ G : Matrix (Fin k) (Fin l) ℝ ∂TauCeti.Probability.stdGaussianMatrix k l,
      IsUnit (G * Gᵀ) := by
  let S : Set (Matrix (Fin l) (Fin k) ℝ) := {M | ¬ Function.Injective M.mulVec}
  have hS_eq : S = {M : Matrix (Fin l) (Fin k) ℝ | (Mᵀ * M).det = 0} := by
    ext M; exact (det_transpose_mul_eq_zero_iff_not_injective M).symm
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact (isClosed_eq (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop).matrix_det
      continuous_const).measurableSet
  have htr_meas : Measurable (Matrix.transpose : Matrix (Fin k) (Fin l) ℝ →
      Matrix (Fin l) (Fin k) ℝ) := continuous_id.matrix_transpose.measurable
  have hpre : TauCeti.Probability.stdGaussianMatrix k l (Matrix.transpose ⁻¹' S) = 0 := by
    rw [← Measure.map_apply htr_meas hS_meas,
      TauCeti.Probability.map_transpose_stdGaussianMatrix,
      measure_not_injective_mulVec_stdGaussianMatrix_eq_zero hkl]
  rw [ae_iff, show {G : Matrix (Fin k) (Fin l) ℝ | ¬ IsUnit (G * Gᵀ)} = Matrix.transpose ⁻¹' S by
    ext G
    change ¬ IsUnit (G * Gᵀ) ↔ Gᵀ ∈ S
    rw [hS_eq]
    change ¬ IsUnit (G * Gᵀ) ↔ (Gᵀᵀ * Gᵀ).det = 0
    rw [Matrix.transpose_transpose, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]]
  exact hpre

private lemma inv_gram_zero_zero_eq_inv_proj_sq {k' l : ℕ}
    (G : Matrix (Fin (1 + k')) (Fin l) ℝ) (hG : IsUnit (G * Gᵀ)) :
    ((G * Gᵀ)⁻¹) 0 0 =
      (‖G.submatrix (Fin.castAdd k') id *
        (1 - (G.submatrix (Fin.natAdd 1) id).pinv * G.submatrix (Fin.natAdd 1) id)‖ ^ 2)⁻¹ := by
  let g₀ : Matrix (Fin 1) (Fin l) ℝ := G.submatrix (Fin.castAdd k') id
  let G₁ : Matrix (Fin k') (Fin l) ℝ := G.submatrix (Fin.natAdd 1) id
  let P₁ : Matrix (Fin l) (Fin l) ℝ := G₁.pinv * G₁
  have hP₁s : P₁ᵀ = P₁ := by
    simpa [P₁, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_pinv_mul G₁
  have h1Ps : (1 - P₁)ᵀ = 1 - P₁ := by simp [hP₁s]
  have h1Pi : (1 - P₁) * (1 - P₁) = 1 - P₁ := one_sub_idempotent (by
    simp only [P₁, Matrix.mul_assoc]; rw [← Matrix.mul_assoc G₁, Matrix.mul_pinv_mul_self])
  have h1PG₁T : (1 - P₁) * G₁ᵀ = 0 := by
    have h0 : G₁ * (1 - P₁) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, show G₁ * P₁ = G₁ * G₁.pinv * G₁ by
        simp only [P₁, Matrix.mul_assoc], Matrix.mul_pinv_mul_self, sub_self]
    simpa [Matrix.transpose_mul, h1Ps] using congr_arg Matrix.transpose h0
  let v : Fin (1 + k') → ℝ := fun i ↦ ((G * Gᵀ)⁻¹) i 0
  let x : Fin l → ℝ := Gᵀ *ᵥ v
  have hGx : G *ᵥ x = Pi.single 0 (1 : ℝ) := by
    have hmul := Matrix.mul_nonsing_inv (G * Gᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hG)
    rw [show G *ᵥ x = (G * Gᵀ) *ᵥ v by simp [x, Matrix.mulVec_mulVec]]
    ext i
    simpa [Matrix.mulVec, dotProduct, v, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using
      congr_fun (congr_fun hmul i) 0
  have hx0 : G 0 ⬝ᵥ x = 1 := by simpa [Matrix.mulVec] using congr_fun hGx 0
  have hG₁x : G₁ *ᵥ x = 0 := by
    ext j
    have hne : Fin.natAdd 1 j ≠ (0 : Fin (1 + k')) := fun h ↦ by
      have := congr_arg Fin.val h; simp at this
    simpa [G₁, Matrix.mulVec, hne] using congr_fun hGx (Fin.natAdd 1 j)
  have hcast0 : Fin.castAdd k' (0 : Fin 1) = (0 : Fin (1 + k')) := Fin.ext rfl
  have hx_eq : x = v 0 • ((1 - P₁) *ᵥ G 0) := by
    have h1Px : (1 - P₁) *ᵥ x = x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, show P₁ *ᵥ x = G₁.pinv *ᵥ (G₁ *ᵥ x) by
        simp [P₁, Matrix.mulVec_mulVec], hG₁x, Matrix.mulVec_zero, sub_zero]
    have hdec : x = v 0 • G 0 + G₁ᵀ *ᵥ (fun j : Fin k' ↦ v (Fin.natAdd 1 j)) := by
      ext a
      simp only [x, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, G₁, Matrix.submatrix_apply, id_eq]
      have hsplit := Fin.sum_univ_add (f := fun i : Fin (1 + k') ↦ G i a * v i)
      rw [Fin.sum_univ_one, hcast0] at hsplit
      rw [hsplit]
      ring
    rw [← h1Px, hdec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1PG₁T,
      Matrix.zero_mulVec, add_zero]
  have hprod : v 0 * (G 0 ⬝ᵥ ((1 - P₁) *ᵥ G 0)) = 1 := by
    rw [← hx0, hx_eq, dotProduct_smul, smul_eq_mul]
  have hfrob : G 0 ⬝ᵥ ((1 - P₁) *ᵥ G 0) = ‖g₀ * (1 - P₁)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose, Matrix.trace, Fin.sum_univ_one]
    symm
    rw [Matrix.transpose_mul, h1Ps, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 - P₁) (1 - P₁) g₀ᵀ, h1Pi]
    simp [g₀, hcast0, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, Finset.mul_sum]
  exact eq_inv_of_mul_eq_one_left (hfrob ▸ hprod)

private lemma hasLaw_frobenius_norm_sq_proj_gaussian {k' p : ℕ}
    {G₁ : Matrix (Fin k') (Fin (1 + k' + p)) ℝ} (hG₁ : IsUnit (G₁ * G₁ᵀ)) :
    HasLaw (fun g₀ : Matrix (Fin 1) (Fin (1 + k' + p)) ℝ ↦ ‖g₀ * (1 - G₁.pinv * G₁)‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1))
      (TauCeti.Probability.stdGaussianMatrix 1 (1 + k' + p)) := by
  let l := 1 + k' + p
  let P₁ : Matrix (Fin l) (Fin l) ℝ := G₁.pinv * G₁
  let Q₁ := 1 - P₁
  -- Step 1: Verify `Q₁` is symmetric and idempotent, then spectrally diagonalize `Q₁`.
  have hP₁s : P₁ᵀ = P₁ := by
    simpa [P₁, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_pinv_mul G₁
  have hQ₁H : Q₁.IsHermitian := by
    change Q₁ᴴ = Q₁; simp [Q₁, Matrix.conjTranspose_eq_transpose_of_trivial, hP₁s]
  have hQ₁i : Q₁ * Q₁ = Q₁ := one_sub_idempotent (by
    simp only [P₁, Matrix.mul_assoc]; rw [← Matrix.mul_assoc G₁, Matrix.mul_pinv_mul_self])
  obtain ⟨hUl, hUr, hspec⟩ := real_isHermitian_spectral hQ₁H
  let U : Matrix (Fin l) (Fin l) ℝ := hQ₁H.eigenvectorUnitary
  let e : Fin l → ℝ := hQ₁H.eigenvalues
  have he01 (i : Fin l) : e i = 0 ∨ e i = 1 := by
    have hdiag : Uᵀ * Q₁ * U = Matrix.diagonal e := by
      rw [hspec]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUl, Matrix.one_mul, Matrix.mul_one]
    have hsq : Matrix.diagonal (fun a ↦ e a * e a) = Matrix.diagonal e := by
      calc Matrix.diagonal (fun a ↦ e a * e a) = (Uᵀ * Q₁ * U) * (Uᵀ * Q₁ * U) := by
              rw [hdiag, Matrix.diagonal_mul_diagonal]
        _ = Uᵀ * (Q₁ * ((U * Uᵀ) * Q₁)) * U := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal e := by rw [hUr, Matrix.one_mul, hQ₁i, hdiag]
    have hi : e i * e i = e i := by
      simpa [Matrix.diagonal_apply_eq] using congr_fun (congr_fun hsq i) i
    exact (mul_eq_zero.mp (show e i * (e i - 1) = 0 by linarith)).imp_right sub_eq_zero.mp
  -- Step 2: Count the unit eigenvalues of `Q₁` via `Q₁.trace = p + 1`.
  have htrQ : Q₁.trace = (p : ℝ) + 1 := by
    have htrP : P₁.trace = (k' : ℝ) := by
      rw [show P₁ = G₁ᵀ * (G₁ * G₁ᵀ)⁻¹ * G₁ by simp [P₁, pinv_eq_of_isUnit_mul_transpose hG₁],
        Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG₁),
        Matrix.trace_one, Fintype.card_fin]
    rw [show Q₁ = 1 - P₁ by rfl, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htrP]
    simp only [l, Nat.cast_add, Nat.cast_one]
    ring
  let S : Finset (Fin l) := Finset.univ.filter fun i : Fin l ↦ e i = 1
  have hScard : (S.card : ℝ) = (p : ℝ) + 1 := by
    have hsum : ∑ i : Fin l, e i = (S.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ show e i = if e i = 1 then 1 else 0 from
        (he01 i).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]), Finset.sum_boole]
    rw [← hsum, ← Matrix.trace_diagonal, ← htrQ, hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hUl, Matrix.one_mul]
  -- Step 3: Transport `g₀ ↦ g₀ * U` by orthogonal invariance to match `chiSquaredMeasure (p + 1)`.
  have hfn (g₀ : Matrix (Fin 1) (Fin l) ℝ) : ‖g₀ * Q₁‖ ^ 2 = ∑ i : S, (g₀ * U) 0 i.1 ^ 2 := by
    rw [hspec, ← Matrix.mul_assoc,
      frobenius_norm_sq_mul_right_of_orthonormal _ (by simpa using hUl),
      ← Matrix.mul_assoc, frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]
    have hterm (i : Fin l) :
        ((g₀ * U * Matrix.diagonal e) 0 i) ^ 2 = if e i = 1 then (g₀ * U) 0 i ^ 2 else 0 := by
      rw [Matrix.mul_diagonal]; rcases he01 i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter]
    exact (Finset.sum_coe_sort S fun i ↦ (g₀ * U) 0 i ^ 2).symm
  have hmpU := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := 1) hUl
  obtain ⟨hlaw_all, hind_all⟩ := stdGaussianMatrix_entries_iid 1 l
  have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
    (hind_all.precomp (g := fun i : S ↦ (0, i.1)) fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2)
    (fun i ↦ hlaw_all (0, i.1))
  rw [show (Fintype.card S : ℝ) = (S.card : ℝ) by exact_mod_cast Fintype.card_coe S,
    hScard] at hchi
  refine ⟨(measurable_frobenius_norm_sq.comp
    (TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_const))).aemeasurable, ?_⟩
  change (TauCeti.Probability.stdGaussianMatrix 1 l).map (fun g₀ ↦ ‖g₀ * Q₁‖ ^ 2) = _
  rw [show (fun g₀ : Matrix (Fin 1) (Fin l) ℝ ↦ ‖g₀ * Q₁‖ ^ 2) =
      (fun H : Matrix (Fin 1) (Fin l) ℝ ↦ ∑ i : S, H 0 i.1 ^ 2) ∘ (fun g₀ ↦ g₀ * U) from
      funext hfn, ← Measure.map_map (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i.1).comp (measurable_pi_apply 0)).pow_const 2) hmpU.measurable,
    hmpU.map_eq, hchi.map_eq]

private lemma integral_inv_gram_zero_zero_stdGaussianMatrix (k' p : ℕ) (hp : 2 ≤ p) :
    let l := 1 + k' + p
    let μ := TauCeti.Probability.stdGaussianMatrix (1 + k') l
    Integrable (fun G : Matrix (Fin (1 + k')) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0) μ ∧
    ∫ G : Matrix (Fin (1 + k')) (Fin l) ℝ, ((G * Gᵀ)⁻¹) 0 0 ∂μ = 1 / ((p : ℝ) - 1) := by
  intro l μ
  have hpm_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
  have hae_unit := ae_isUnit_mul_transpose_stdGaussianMatrix (k := 1 + k') (l := l) (by omega)
  have hmp_split := TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 k' l
  let μ₁ := TauCeti.Probability.stdGaussianMatrix 1 l
  let μ₂ := TauCeti.Probability.stdGaussianMatrix k' l
  let Φ : Matrix (Fin 1) (Fin l) ℝ × Matrix (Fin k') (Fin l) ℝ → ℝ :=
    fun z ↦ (‖z.1 * (1 - z.2.pinv * z.2)‖ ^ 2)⁻¹
  have hΦ_meas : Measurable Φ :=
    (measurable_frobenius_norm_sq.comp (TauCeti.measurable_matrix_mul.comp
      (measurable_fst.prodMk ((continuous_const.sub continuous_id).measurable.comp
        (TauCeti.measurable_matrix_mul.comp
          (((Matrix.measurable_pinv_rclike (𝕜 := ℝ)).comp measurable_snd).prodMk
            measurable_snd)))))).inv
  have hchi_int := integral_inv_chiSquaredMeasure p hp
  -- Step 1: Integrate `Φ (g₀, G₁)` conditional on `G₁` via the inverse chi-squared moment.
  have hlint_Φ : ∫⁻ z, ENNReal.ofReal (Φ z) ∂(μ₁.prod μ₂) =
      ENNReal.ofReal (1 / ((p : ℝ) - 1)) := by
    rw [lintegral_prod_symm _ hΦ_meas.ennreal_ofReal.aemeasurable]
    have hinner : (fun G₁ ↦ ∫⁻ g₀, ENNReal.ofReal (Φ (g₀, G₁)) ∂μ₁) =ᵐ[μ₂]
        fun _ ↦ ENNReal.ofReal (1 / ((p : ℝ) - 1)) := by
      filter_upwards [ae_isUnit_mul_transpose_stdGaussianMatrix (k := k') (l := l) (by omega)]
        with G₁ hG₁
      have hlaw' := hasLaw_frobenius_norm_sq_proj_gaussian hG₁
      rw [show ∫⁻ g₀, ENNReal.ofReal (Φ (g₀, G₁)) ∂μ₁ =
          ∫⁻ x : ℝ, ENNReal.ofReal x⁻¹ ∂TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1) by
        simp_rw [Φ]; rw [← hlaw'.map_eq,
          lintegral_map' measurable_inv.ennreal_ofReal.aemeasurable hlaw'.aemeasurable],
        ← ofReal_integral_eq_lintegral_ofReal hchi_int.1
          ((TauCeti.Probability.ae_nonneg_chiSquaredMeasure _).mono fun _ hx ↦ inv_nonneg.mpr hx),
        hchi_int.2]
    rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]
  -- Step 2: Match `((G * Gᵀ)⁻¹) 0 0` almost surely to `Φ` along row splitting.
  have hdiag_meas : Measurable (fun G : Matrix (Fin (1 + k')) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0) :=
    ((measurable_pi_apply 0).comp (measurable_pi_apply 0)).comp
      (TauCeti.measurable_matrix_inv.comp
        (TauCeti.measurable_matrix_mul.comp
          (measurable_id.prodMk continuous_id.matrix_transpose.measurable)))
  have hae_00 : (fun G : Matrix (Fin (1 + k')) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0) =ᵐ[μ]
      fun G ↦ Φ (G.submatrix (Fin.castAdd k') id, G.submatrix (Fin.natAdd 1) id) :=
    hae_unit.mono fun G hG ↦ inv_gram_zero_zero_eq_inv_proj_sq G hG
  have h00_nonneg : 0 ≤ᵐ[μ] fun G : Matrix (Fin (1 + k')) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0 :=
    hae_00.mono fun _ hG ↦ hG ▸ inv_nonneg.mpr (sq_nonneg _)
  have hlint_00 : ∫⁻ G, ENNReal.ofReal (((G * Gᵀ)⁻¹) 0 0) ∂μ =
      ENNReal.ofReal (1 / ((p : ℝ) - 1)) :=
    (lintegral_congr_ae (hae_00.mono fun _ h ↦ congr_arg ENNReal.ofReal h)).trans
      ((hmp_split.lintegral_comp hΦ_meas.ennreal_ofReal).trans hlint_Φ)
  refine ⟨⟨hdiag_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h00_nonneg).mpr (hlint_00 ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h00_nonneg hdiag_meas.aestronglyMeasurable,
    hlint_00, ENNReal.toReal_ofReal (by positivity)]

private lemma integral_frobenius_norm_sq_pinv_stdGaussianMatrix_one_add (k' p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix (Fin (1 + k')) (Fin (1 + k' + p)) ℝ ↦ ‖G.pinv‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix (1 + k') (1 + k' + p)) ∧
    ∫ G : Matrix (Fin (1 + k')) (Fin (1 + k' + p)) ℝ, ‖G.pinv‖ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix (1 + k') (1 + k' + p) =
      ((1 + k' : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  let k := 1 + k'
  let l := k + p
  let μ := TauCeti.Probability.stdGaussianMatrix k l
  have hae_unit := ae_isUnit_mul_transpose_stdGaussianMatrix (k := k) (l := l) (by omega)
  -- Step 1: Identify `‖G.pinv‖ ^ 2 = ((G * Gᵀ)⁻¹).trace` almost surely.
  have hae_eq : (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ‖G.pinv‖ ^ 2) =ᵐ[μ]
      fun G ↦ ((G * Gᵀ)⁻¹).trace := hae_unit.mono fun G hG ↦ by
    dsimp only
    have hinv_symm : ((G * Gᵀ)⁻¹)ᵀ = (G * Gᵀ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [frobenius_norm_sq_eq_trace_transpose_mul, pinv_eq_of_isUnit_mul_transpose hG,
      Matrix.transpose_mul, hinv_symm, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc G Gᵀ,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]
  -- Step 2: Evaluate the `(0, 0)` diagonal entry and propagate to all `i` by row permutation.
  obtain ⟨hint_00, hval_00⟩ := integral_inv_gram_zero_zero_stdGaussianMatrix k' p hp
  have hdiag_meas_0 : Measurable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0) :=
    ((measurable_pi_apply 0).comp (measurable_pi_apply 0)).comp
      (TauCeti.measurable_matrix_inv.comp
        (TauCeti.measurable_matrix_mul.comp
          (measurable_id.prodMk continuous_id.matrix_transpose.measurable)))
  have hdiag_all (i : Fin k) :
      Integrable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) i i) μ ∧
      ∫ G : Matrix (Fin k) (Fin l) ℝ, ((G * Gᵀ)⁻¹) i i ∂μ = 1 / ((p : ℝ) - 1) := by
    let σ : Equiv.Perm (Fin k) := Equiv.swap (0 : Fin k) i
    let Q : Matrix (Fin k) (Fin k) ℝ := σ.permMatrix ℝ
    have hQ_ortho : Qᵀ * Q = 1 := by
      rw [show Q = σ.permMatrix ℝ by rfl, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
        mul_inv_cancel, Matrix.permMatrix_one]
    have hmpQ := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := l) hQ_ortho
    have hswap (G : Matrix (Fin k) (Fin l) ℝ) :
        ((G * Gᵀ)⁻¹) i i = (((Q * G) * (Q * G)ᵀ)⁻¹) 0 0 := by
      have hQG : (Q * G) * (Q * G)ᵀ = (G * Gᵀ).submatrix σ σ := by
        calc (Q * G) * (Q * G)ᵀ = Q * (G * Gᵀ) * Qᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = ((G * Gᵀ).submatrix σ id) * (σ⁻¹).permMatrix ℝ := by
                rw [PEquiv.toMatrix_toPEquiv_mul, Matrix.transpose_permMatrix]
          _ = (G * Gᵀ).submatrix σ σ := by
                rw [PEquiv.mul_toMatrix_toPEquiv]
                simp [σ]
      rw [hQG, Matrix.inv_submatrix_equiv]
      simp [Matrix.submatrix_apply, σ]
    have h1 : Integrable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0)
        (μ.map (fun G ↦ Q * G)) := by
      rw [hmpQ.map_eq]; exact hint_00
    have hmap := integral_map (μ := μ) (φ := fun G ↦ Q * G)
      (f := fun G ↦ ((G * Gᵀ)⁻¹) 0 0) hmpQ.measurable.aemeasurable
      hdiag_meas_0.aestronglyMeasurable
    rw [hmpQ.map_eq] at hmap
    have hcomp := (integrable_map_measure h1.aestronglyMeasurable
      hmpQ.measurable.aemeasurable).mp h1
    simp_rw [hswap]
    exact ⟨hcomp, hmap.symm.trans hval_00⟩
  -- Step 3: Sum the `k` diagonal expectations to obtain `k / (p - 1)`.
  have htr_int : Integrable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹).trace) μ := by
    simpa [Matrix.trace, Matrix.diag] using
      integrable_finsetSum Finset.univ fun i _ ↦ (hdiag_all i).1
  have htr_val : ∫ G : Matrix (Fin k) (Fin l) ℝ, ((G * Gᵀ)⁻¹).trace ∂μ =
      (k : ℝ) / ((p : ℝ) - 1) := by
    simp only [Matrix.trace, Matrix.diag]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hdiag_all i).1]
    simp_rw [(hdiag_all _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨htr_int.congr hae_eq.symm, (integral_congr_ae hae_eq).trans htr_val⟩

/-! ### Main Theorems (HMT Proposition 10.2 and Theorem 10.5) -/

/-- **Expected squared Frobenius norm of a standard Gaussian pseudoinverse (HMT Proposition 10.2)**:
for `2 ≤ p`, `𝔼[‖G⁺‖_F²] = k / (p - 1)` where `G ~ N(0, 1)^{k × (k + p)}`. -/
theorem integral_frobenius_norm_sq_pinv_stdGaussianMatrix (k p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ‖G.pinv‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix k (k + p)) ∧
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ, ‖G.pinv‖ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix k (k + p) = (k : ℝ) / ((p : ℝ) - 1) := by
  cases k with
  | zero =>
    rw [show (fun G : Matrix (Fin 0) (Fin (0 + p)) ℝ ↦ ‖G.pinv‖ ^ 2) = 0 from
      funext fun G ↦ by rw [frobenius_norm_sq_eq_sum_sq]; simp]
    simp
  | succ k' =>
    rw [show k' + 1 = 1 + k' by omega]
    exact integral_frobenius_norm_sq_pinv_stdGaussianMatrix_one_add k' p hp

/-- **Halko–Martinsson–Tropp expected squared Frobenius error (Theorem 10.5, squared form)**:
for any `A : Matrix (Fin m) (Fin n) ℝ`, target rank `k`, and oversampling `p ≥ 2`,
`𝔼[‖(1 - (A * Ω) * (A * Ω).pinv) * A‖_F²] ≤ (1 + k / (p - 1)) ∑_{j ≥ k} σ_j(A)²`. -/
theorem gaussianRangeFinder_expectedFrobenius_sq_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k p : ℕ) (hp : 2 ≤ p) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
      ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix n (k + p) ≤
      (1 + (k : ℝ) / ((p : ℝ) - 1)) *
        ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 := by
  let μ := TauCeti.Probability.stdGaussianMatrix n (k + p)
  have hpm_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
  have htail_nonneg : 0 ≤ ∑ j : Fin (min m n),
      if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hfac_nonneg : 0 ≤ 1 + (k : ℝ) / ((p : ℝ) - 1) := by positivity
  by_cases hkn : k ≤ n
  · -- Step 1: Split right singular vectors `V = [V₁, V₂]` and rotate `Ω` into `(V₁ᵀ * Ω, V₂ᵀ * Ω)`.
    obtain ⟨U, V, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization A
    let V₁ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    obtain ⟨hV₁, hV₂, hV₁₂, hVsum⟩ := unitary_split_ortho hkn V
    have hA₂_frob := frobenius_norm_sq_svd_tail (k := k) A U V hSVD
    have hmp_split : MeasurePreserving
        (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦ (V₁ᵀ * Ω, V₂ᵀ * Ω)) μ
        ((TauCeti.Probability.stdGaussianMatrix k (k + p)).prod
          (TauCeti.Probability.stdGaussianMatrix (n - k) (k + p))) := by
      let eN : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_of_le hkn)
      let W : Matrix (Fin n) (Fin (k + (n - k))) ℝ :=
        Matrix.of fun i j ↦ (V : Matrix (Fin n) (Fin n) ℝ) i (eN j)
      have hW_ortho : Wᵀ * W = 1 := by
        ext a b
        simpa [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          eN.injective.eq_iff] using congr_fun (congr_fun (unitary_transpose_mul V) (eN a)) (eN b)
      have hcomp := (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix k (n - k)
        (k + p)).comp (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix
          (n := k + p) hW_ortho)
      have heq : (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦ (V₁ᵀ * Ω, V₂ᵀ * Ω)) =
          (fun M ↦ (M.submatrix (Fin.castAdd (n - k)) id, M.submatrix (Fin.natAdd k) id)) ∘
            (fun Ω ↦ Wᵀ * Ω) := by
        funext Ω
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_) <;>
          [simp only [V₁, W, eN, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.submatrix_apply, id_eq, Function.comp_apply];
           simp only [V₂, W, eN, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.submatrix_apply, id_eq, Function.comp_apply]] <;>
          exact Finset.sum_congr rfl fun _ _ ↦ by congr 2
      rwa [heq]
    -- Step 2: Establish almost-sure full row rank of `V₁ᵀ * Ω` and integrability of the residual.
    let μ₁ := TauCeti.Probability.stdGaussianMatrix k (k + p)
    let μ₂ := TauCeti.Probability.stdGaussianMatrix (n - k) (k + p)
    have hae_V1 : ∀ᵐ Ω ∂μ, IsUnit ((V₁ᵀ * Ω) * (V₁ᵀ * Ω)ᵀ) :=
      (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k + p)
        hV₁).quasiMeasurePreserving.ae (ae_isUnit_mul_transpose_stdGaussianMatrix (by omega))
    have hlhs_int : Integrable (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2) μ :=
      Integrable.of_bound (measurable_frobenius_norm_sq_residual A).aestronglyMeasurable
        (‖A‖ ^ 2) (Filter.Eventually.of_forall fun Ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact frobenius_norm_sq_one_sub_rangeProj_mul_le (A * Ω) A)
    -- Step 3: Evaluate the perturbation integral `𝔼[‖A * V₂ * G₂ * G₁⁺‖_F²]` via Tonelli.
    let Ψ_clean : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin (n - k)) (Fin (k + p)) ℝ → ℝ :=
      fun z ↦ ‖A * V₂ * z.2 * (z.1ᵀ * (z.1 * z.1ᵀ)⁻¹)‖ ^ 2
    have hΨc_meas : Measurable Ψ_clean :=
      measurable_frobenius_norm_sq.comp (TauCeti.measurable_matrix_mul.comp
        ((TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_snd)).prodMk
          ((TauCeti.measurable_matrix_mul.comp
            (continuous_id.matrix_transpose.measurable.prodMk
              (TauCeti.measurable_matrix_inv.comp (TauCeti.measurable_matrix_mul.comp
                (measurable_id.prodMk continuous_id.matrix_transpose.measurable))))).comp
            measurable_fst)))
    have hpinv_mom := integral_frobenius_norm_sq_pinv_stdGaussianMatrix k p hp
    have hlint_Ψc : ∫⁻ z, ENNReal.ofReal (Ψ_clean z) ∂(μ₁.prod μ₂) =
        ENNReal.ofReal (‖A * V₂‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1))) := by
      rw [lintegral_prod _ hΨc_meas.ennreal_ofReal.aemeasurable]
      have hinner (G₁ : Matrix (Fin k) (Fin (k + p)) ℝ) :
          ∫⁻ G₂, ENNReal.ofReal (Ψ_clean (G₁, G₂)) ∂μ₂ =
            ENNReal.ofReal (‖A * V₂‖ ^ 2 * ‖G₁ᵀ * (G₁ * G₁ᵀ)⁻¹‖ ^ 2) := by
        have hm :=
          integral_frobenius_norm_sq_mul_stdGaussianMatrix_mul (A * V₂) (G₁ᵀ * (G₁ * G₁ᵀ)⁻¹)
        rw [← ofReal_integral_eq_lintegral_ofReal hm.1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hm.2]
      simp_rw [hinner]
      have hae_G1 : (fun G₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦
          ENNReal.ofReal (‖A * V₂‖ ^ 2 * ‖G₁ᵀ * (G₁ * G₁ᵀ)⁻¹‖ ^ 2)) =ᵐ[μ₁]
          fun G₁ ↦ ENNReal.ofReal (‖A * V₂‖ ^ 2 * ‖G₁.pinv‖ ^ 2) :=
        (ae_isUnit_mul_transpose_stdGaussianMatrix (k := k) (l := k + p) (by omega)).mono
          fun _ hG₁ ↦ by dsimp only; rw [pinv_eq_of_isUnit_mul_transpose hG₁]
      rw [lintegral_congr_ae hae_G1, ← ofReal_integral_eq_lintegral_ofReal
        (hpinv_mom.1.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        integral_const_mul, hpinv_mom.2]
    have hΨc_int : Integrable Ψ_clean (μ₁.prod μ₂) :=
      ⟨hΨc_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
        (hlint_Ψc ▸ ENNReal.ofReal_lt_top)⟩
    have hΨc_val : ∫ z, Ψ_clean z ∂(μ₁.prod μ₂) =
        ‖A * V₂‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hΨc_meas.aestronglyMeasurable,
        hlint_Ψc, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (by positivity))]
    have h1 : Integrable Ψ_clean (μ.map (fun Ω ↦ (V₁ᵀ * Ω, V₂ᵀ * Ω))) := by
      rw [hmp_split.map_eq]; exact hΨc_int
    have hcomp_int : Integrable (fun Ω ↦ Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω)) μ :=
      (integrable_map_measure h1.aestronglyMeasurable hmp_split.measurable.aemeasurable).mp h1
    have hcomp_val : ∫ Ω, Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω) ∂μ =
        ‖A * V₂‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
      rw [← hΨc_val, ← hmp_split.map_eq, integral_map hmp_split.measurable.aemeasurable
        hΨc_meas.aestronglyMeasurable]
    -- Step 4: Apply the deterministic HMT projector bound pointwise a.e. and integrate.
    have hae_le : (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2) ≤ᵐ[μ]
        fun Ω ↦ ‖A * V₂‖ ^ 2 + Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω) := hae_V1.mono fun Ω hΩu ↦ by
      simpa [Ψ_clean, pinv_eq_of_isUnit_mul_transpose hΩu] using
        (hmtDeterministic_rangeFinder_projector_bound A Ω V₁ V₂ hV₁ hV₂ hV₁₂ hVsum
          (mul_pinv_eq_one_of_isUnit_mul_transpose hΩu)).1
    calc ∫ Ω, ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2 ∂μ
        ≤ ∫ Ω, (‖A * V₂‖ ^ 2 + Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω)) ∂μ :=
          integral_mono_ae hlhs_int ((integrable_const _).add hcomp_int) hae_le
      _ = (1 + (k : ℝ) / ((p : ℝ) - 1)) *
            ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 := by
          rw [integral_add (integrable_const _) hcomp_int, integral_const, probReal_univ, one_smul,
            hcomp_val, ← hA₂_frob]
          ring
  · -- When `n < k`, `Ω` has a.s. full row rank `Ω * Ω.pinv = 1`, so the residual vanishes a.s.
    have hae_zero : (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (ae_isUnit_mul_transpose_stdGaussianMatrix (k := n) (l := k + p) (by omega)).mono
        fun Ω hΩ ↦ by
        have h0 : (1 - (A * Ω) * (A * Ω).pinv) * A = 0 := by
          calc (1 - (A * Ω) * (A * Ω).pinv) * A
              = (1 - (A * Ω) * (A * Ω).pinv) * (A * (Ω * Ω.pinv)) := by
                  rw [mul_pinv_eq_one_of_isUnit_mul_transpose hΩ, Matrix.mul_one]
            _ = ((1 - (A * Ω) * (A * Ω).pinv) * (A * Ω)) * Ω.pinv := by simp only [Matrix.mul_assoc]
            _ = 0 := by
                  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self,
                    Matrix.zero_mul]
        simp [h0]
    rw [integral_congr_ae hae_zero, integral_zero]
    exact mul_nonneg hfac_nonneg htail_nonneg

/-- **Halko–Martinsson–Tropp expected Frobenius error bound (Theorem 10.5)**:
for `A : Matrix (Fin m) (Fin n) ℝ`, target rank `k`, and oversampling `p ≥ 2`,
`𝔼[‖(1 - (A * Ω) * (A * Ω).pinv) * A‖_F] ≤ √(1 + k / (p - 1)) * (∑_{j ≥ k} σ_j(A)²)^{1/2}`. -/
theorem gaussianRangeFinder_expectedFrobenius_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k p : ℕ) (hp : 2 ≤ p) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
      ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖
      ∂TauCeti.Probability.stdGaussianMatrix n (k + p) ≤
      √(1 + (k : ℝ) / ((p : ℝ) - 1)) *
        √(∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) := by
  let μ := TauCeti.Probability.stdGaussianMatrix n (k + p)
  let f : Matrix (Fin n) (Fin (k + p)) ℝ → ℝ :=
    fun Ω ↦ ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖
  -- Step 1: Verify integrability of `f` and `f ^ 2` via the contraction bound `f Ω ≤ ‖A‖`.
  have hf_int : Integrable f μ :=
    Integrable.of_bound ((show f = fun Ω ↦
        √(‖((1 : Matrix (Fin m) (Fin m) ℝ) - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2) from
        funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm) ▸
      (measurable_frobenius_norm_sq_residual A).sqrt.aestronglyMeasurable) ‖A‖
      (Filter.Eventually.of_forall fun Ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact frobenius_norm_one_sub_rangeProj_mul_le (A * Ω) A)
  have hf2_int : Integrable (fun Ω ↦ f Ω ^ 2) μ :=
    Integrable.of_bound (measurable_frobenius_norm_sq_residual A).aestronglyMeasurable (‖A‖ ^ 2)
      (Filter.Eventually.of_forall fun Ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact frobenius_norm_sq_one_sub_rangeProj_mul_le (A * Ω) A)
  -- Step 2: Apply Jensen's inequality `𝔼[f] ^ 2 ≤ 𝔼[f ^ 2]` and take square roots.
  have hjensen : (∫ Ω, f Ω ∂μ) ^ 2 ≤ ∫ Ω, f Ω ^ 2 ∂μ := by
    let c := ∫ Ω, f Ω ∂μ
    have h0 : 0 ≤ ∫ Ω, (f Ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : Integrable (fun Ω ↦ f Ω ^ 2 - (2 * c) * f Ω) μ :=
      hf2_int.sub (hf_int.const_mul (2 * c))
    rw [show (fun Ω ↦ (f Ω - c) ^ 2) = fun Ω ↦ (f Ω ^ 2 - (2 * c) * f Ω) + c ^ 2 from
        funext fun _ ↦ by ring,
      integral_add hsub (integrable_const _), integral_sub hf2_int (hf_int.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    dsimp only [c] at h0
    linarith
  have hfac_nonneg : 0 ≤ 1 + (k : ℝ) / ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
    positivity
  calc ∫ Ω, f Ω ∂μ = √((∫ Ω, f Ω ∂μ) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm
    _ ≤ √((1 + (k : ℝ) / ((p : ℝ) - 1)) *
          ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) :=
        Real.sqrt_le_sqrt (hjensen.trans (gaussianRangeFinder_expectedFrobenius_sq_bound A k p hp))
    _ = √(1 + (k : ℝ) / ((p : ℝ) - 1)) *
          √(∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) :=
        Real.sqrt_mul hfac_nonneg _

end GaussianExpectation

end PaperLib.NumericalAnalysis.RandomizedNLA
