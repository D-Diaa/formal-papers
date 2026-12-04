module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex Ginibre Entry, Submatrix, and Moment API

Entry-flattening, injective submatrix invariance, column marginals, entry/column/row product
distributions, and entry squared-modulus exponential laws and moments for the standard complex
Gaussian (complex Ginibre) matrix ensemble `ProbabilityTheory.stdComplexGaussianMatrix` from
`PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix`.

## Main declarations

* `ProbabilityTheory.map_flatten_stdComplexGaussianMatrix`: coordinate flattening of
  `stdComplexGaussianMatrix m n` to `properComplexGaussianMeasure 0 1`.
* `ProbabilityTheory.map_submatrix_stdComplexGaussianMatrix`,
  `ProbabilityTheory.map_submatrix_castLE_stdComplexGaussianMatrix`: injective submatrix and
  top-left corner invariance.
* `ProbabilityTheory.map_col_stdComplexGaussianMatrix`,
  `ProbabilityTheory.iIndepFun_entries_stdComplexGaussianMatrix`,
  `ProbabilityTheory.iIndepFun_cols_stdComplexGaussianMatrix`,
  `ProbabilityTheory.map_cols_pi_stdComplexGaussianMatrix`,
  `ProbabilityTheory.map_rows_pi_stdComplexGaussianMatrix`: column marginals, joint product laws,
  and mutual entry/column independence.
* `ProbabilityTheory.map_norm_sq_entry_stdComplexGaussianMatrix`,
  `ProbabilityTheory.integrable_norm_sq_pow_entry_stdComplexGaussianMatrix`,
  `ProbabilityTheory.integral_norm_sq_pow_entry_stdComplexGaussianMatrix`,
  `ProbabilityTheory.integral_norm_sq_sq_stdComplexGaussianMatrix_one`: `Exp(1)` laws and `p!`
  moments for entry squared moduli.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

private lemma map_injective_of_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) :
    Function.Injective (Measure.map e) := by
  intro μ ν h
  rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν)]
  have hid : e.symm ∘ e = id := funext e.left_inv
  rw [← hid, ← Measure.map_map e.symm.measurable e.measurable,
    ← Measure.map_map e.symm.measurable e.measurable, h]

private lemma map_star_properComplexGaussianMeasure_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map
        (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) := by
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ (-1 : ℝ))
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal d
  have hDmap (z : ι → ℂ) :
      complexToRealEuclidean ι (star z) = D.toEuclideanLin (complexToRealEuclidean ι z) := by
    ext k; rcases k with i | i <;> simp [D, d, Matrix.mulVec_diagonal]
  have hDcov :
      D * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * D.transpose =
        complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    ext a b
    rw [show D.transpose = Matrix.diagonal d from Matrix.diagonal_transpose d,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;> by_cases h : i = j <;>
      simp [d, h, complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr]
  have hmap := map_affine_multivariateGaussian (complexToRealEuclidean ι 0)
    ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2
      Matrix.PosDef.one.posSemidef) D 0
  simp only [map_zero, add_zero, hDcov] at hmap
  apply map_injective_of_measurableEquiv
    (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
  have hstar_meas : Measurable (fun z : ι → ℂ ↦ star z) :=
    measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  have hcomp :
      (complexToRealEuclidean ι ∘ fun z : ι → ℂ ↦ star z) =
        D.toEuclideanLin ∘ complexToRealEuclidean ι := funext hDmap
  rw [Measure.map_map (by fun_prop) hstar_meas, hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure]
  simpa only [map_zero] using hmap

/-- Pushing `stdComplexGaussianMatrix m n` forward under entrywise flattening gives the standard
proper complex Gaussian law `CN(0, I_{m × n})` on `Fin m × Fin n → ℂ`. -/
theorem map_flatten_stdComplexGaussianMatrix (m n : ℕ) :
    (stdComplexGaussianMatrix m n).map (fun A p ↦ A p.1 p.2) =
      properComplexGaussianMeasure (0 : Fin m × Fin n → ℂ)
        (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := by
  have hvec_meas : Measurable (fun X : Matrix (Fin m) (Fin n) ℂ ↦ (Xᴴ).vec) :=
    measurable_pi_iff.mpr fun _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hstar_meas : Measurable (fun z : Fin m × Fin n → ℂ ↦ star z) :=
    measurable_pi_iff.mpr fun p ↦ continuous_star.measurable.comp (measurable_pi_apply p)
  have hcomp :
      (fun (A : Matrix (Fin m) (Fin n) ℂ) (p : Fin m × Fin n) ↦ A p.1 p.2) =
        (fun z : Fin m × Fin n → ℂ ↦ star z) ∘ (fun X ↦ (Xᴴ).vec) := by
    ext A ⟨r, c⟩
    simp
  rw [hcomp, ← Measure.map_map hstar_meas hvec_meas,
    map_vec_conjTranspose_stdComplexGaussianMatrix m n,
    map_star_properComplexGaussianMeasure_one]

/-- Injective submatrices of a standard complex Gaussian (Ginibre) matrix preserve the
`stdComplexGaussianMatrix` law. -/
theorem map_submatrix_stdComplexGaussianMatrix {m₀ m₁ n₀ n₁ : ℕ}
    (r : Fin m₀ ↪ Fin m₁) (c : Fin n₀ ↪ Fin n₁) :
    (stdComplexGaussianMatrix m₁ n₁).map (fun A ↦ A.submatrix r c) =
      stdComplexGaussianMatrix m₀ n₀ := by
  let U : Matrix (Fin m₀) (Fin m₁) ℂ := Matrix.of fun i a ↦ if r i = a then 1 else 0
  let R : Matrix (Fin n₁) (Fin n₀) ℂ := Matrix.of fun b j ↦ if c j = b then 1 else 0
  have hU : U * Uᴴ = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (r i₁)]
      · simp
      · intro a _ ha
        simp [ha.symm]
      · simp
    · have hne : r i₁ ≠ r i₂ := fun h ↦ hi (r.injective h)
      simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases h1 : r i₁ = a
      · have h2 : r i₂ ≠ a := fun h ↦ hne (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hR : Rᴴ * (1 : Matrix (Fin n₁) (Fin n₁) ℂ) * R = 1 := by
    rw [Matrix.mul_one]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (c j₁)]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · simp
    · have hne : c j₁ ≠ c j₂ := fun h ↦ hj (c.injective h)
      simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : c j₁ = b
      · have h2 : c j₂ ≠ b := fun h ↦ hne (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hsub :
      (fun A : Matrix (Fin m₁) (Fin n₁) ℂ ↦ A.submatrix r c) = fun A ↦ U * A * R := by
    ext A i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, U, R, Matrix.of_apply]
    rw [Finset.sum_eq_single (c j)]
    · rw [Finset.sum_eq_single (r i)]
      · simp
      · intro a _ ha
        simp [ha.symm]
      · simp
    · intro b _ hb
      simp [hb.symm]
    · simp
  rw [hsub, stdComplexGaussianMatrix_def, stdComplexGaussianMatrix_def]
  have hm := map_mul_mul_complexGaussianMatrix m₀ m₁ n₁ n₀ 0 Matrix.PosDef.one.posSemidef hU R
  simpa only [Matrix.mul_zero, Matrix.zero_mul, hR] using hm

/-- Extracting the top-left `m₀ × n₀` corner of a standard complex Gaussian matrix preserves the
`stdComplexGaussianMatrix` law. -/
theorem map_submatrix_castLE_stdComplexGaussianMatrix {m₀ m₁ n₀ n₁ : ℕ}
    (hm : m₀ ≤ m₁) (hn : n₀ ≤ n₁) :
    (stdComplexGaussianMatrix m₁ n₁).map
        (fun A ↦ A.submatrix (Fin.castLE hm) (Fin.castLE hn)) =
      stdComplexGaussianMatrix m₀ n₀ :=
  map_submatrix_stdComplexGaussianMatrix
    ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ ⟨Fin.castLE hn, Fin.castLE_injective hn⟩

/-- Column `j` of a standard complex Gaussian matrix has the `m`-dimensional standard proper
complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem map_col_stdComplexGaussianMatrix {m n : ℕ} (j : Fin n) :
    (stdComplexGaussianMatrix m n).map (fun A i ↦ A i j) =
      properComplexGaussianMeasure (0 : Fin m → ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have hcol : Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun i ↦ A i j) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hflat : Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun p : Fin m × Fin n ↦ A p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hcomp :
      (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun i ↦ A i j) =
        (fun f : Fin m × Fin n → ℂ ↦ f ∘ fun i ↦ (i, j)) ∘ fun A p ↦ A p.1 p.2 := rfl
  have hproj : Measurable (fun f : Fin m × Fin n → ℂ ↦ f ∘ fun i : Fin m ↦ (i, j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j)
  rw [hcomp, ← Measure.map_map hproj hflat, map_flatten_stdComplexGaussianMatrix m n]
  have hmap := map_comp_properComplexGaussianMeasure (0 : Fin m × Fin n → ℂ)
    (Matrix.PosSemidef.one (n := Fin m × Fin n) (R := ℂ)) (fun i : Fin m ↦ (i, j))
  have hsub : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ).submatrix
      (fun i : Fin m ↦ (i, j)) (fun i : Fin m ↦ (i, j)) = 1 := by
    ext i₁ i₂
    simp [Matrix.one_apply]
  have hzero : ((0 : Fin m × Fin n → ℂ) ∘ fun i : Fin m ↦ (i, j)) = 0 := rfl
  rw [hsub, hzero] at hmap
  exact hmap

/-- The squared modulus of any entry of a standard complex Gaussian matrix has the rate-one
exponential distribution `TauCeti.Probability.expMeasure 1`. -/
theorem map_norm_sq_entry_stdComplexGaussianMatrix {m n : ℕ} (i : Fin m) (j : Fin n) :
    (stdComplexGaussianMatrix m n).map (fun A ↦ ‖A i j‖ ^ 2) = expMeasure 1 := by
  have hcomp : (fun A : Matrix (Fin m) (Fin n) ℂ ↦ ‖A i j‖ ^ 2) =
      (fun v : Fin m → ℂ ↦ ‖v i‖ ^ 2) ∘ (fun A ↦ fun r ↦ A r j) := rfl
  have hmeas1 : Measurable (fun v : Fin m → ℂ ↦ ‖v i‖ ^ 2) :=
    (measurable_pi_apply i).norm.pow_const 2
  have hmeas2 : Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun r ↦ A r j) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  rw [hcomp, ← Measure.map_map hmeas1 hmeas2, map_col_stdComplexGaussianMatrix j]
  have h := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin m → ℂ)
    (Matrix.PosSemidef.one (n := Fin m) (R := ℂ)) i
  simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul,
    Measure.map_id'] using h

/-- Every polynomial power `(‖A i j‖ ^ 2) ^ p` of an entry squared modulus is integrable under
`stdComplexGaussianMatrix m n`. -/
theorem integrable_norm_sq_pow_entry_stdComplexGaussianMatrix {m n : ℕ} (i : Fin m) (j : Fin n)
    (p : ℕ) :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ (‖A i j‖ ^ 2) ^ p)
      (stdComplexGaussianMatrix m n) := by
  have hmeas : Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ ‖A i j‖ ^ 2) :=
    Matrix.measurable_apply.norm.pow_const 2
  have hint : Integrable (fun x : ℝ ↦ x ^ p)
      ((stdComplexGaussianMatrix m n).map fun A ↦ ‖A i j‖ ^ 2) := by
    rw [map_norm_sq_entry_stdComplexGaussianMatrix]
    exact integrable_pow_expMeasure one_pos p
  exact (integrable_map_measure (measurable_id.pow_const p).aestronglyMeasurable
    hmeas.aemeasurable).mp hint

/-- The `p`-th moment of the squared modulus of any entry of a standard complex Gaussian matrix
equals `p!`. -/
@[simp]
theorem integral_norm_sq_pow_entry_stdComplexGaussianMatrix {m n : ℕ} (i : Fin m) (j : Fin n)
    (p : ℕ) :
    ∫ A : Matrix (Fin m) (Fin n) ℂ, (‖A i j‖ ^ 2) ^ p ∂stdComplexGaussianMatrix m n =
      (Nat.factorial p : ℝ) := by
  have hmeas : Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ ‖A i j‖ ^ 2) :=
    Matrix.measurable_apply.norm.pow_const 2
  have hint : ∫ y : ℝ, y ^ p ∂((stdComplexGaussianMatrix m n).map fun A ↦ ‖A i j‖ ^ 2) =
      ∫ A : Matrix (Fin m) (Fin n) ℂ, (‖A i j‖ ^ 2) ^ p ∂stdComplexGaussianMatrix m n :=
    integral_map hmeas.aemeasurable (continuous_pow p).aestronglyMeasurable
  rw [← hint, map_norm_sq_entry_stdComplexGaussianMatrix]
  simp [integral_pow_expMeasure one_pos p]

private lemma cov_complexToRealEuclidean_properComplexGaussianMeasure {ι : Type*}
    [Fintype ι] [DecidableEq ι] (k₁ k₂ : ι ⊕ ι) :
    cov[fun z : ι → ℂ ↦ complexToRealEuclidean ι z k₁,
      fun z : ι → ℂ ↦ complexToRealEuclidean ι z k₂;
      properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)] =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) k₁ k₂ := by
  have hmap : (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map
      (complexToRealEuclidean ι) =
      multivariateGaussian (complexToRealEuclidean ι 0)
        (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) :=
    map_complexToRealEuclidean_properComplexGaussianMeasure 0 1
  have hS : (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).mpr
      (Matrix.PosSemidef.one (n := ι) (R := ℂ))
  have heval := covariance_eval_multivariateGaussian
    (μ := complexToRealEuclidean ι 0) hS k₁ k₂
  rw [← hmap, covariance_map_fun] at heval
  · exact heval
  · exact ((EuclideanSpace.proj k₁).continuous.measurable).aestronglyMeasurable
  · exact ((EuclideanSpace.proj k₂).continuous.measurable).aestronglyMeasurable
  · exact (complexToRealEuclidean ι).continuous.measurable.aemeasurable

private lemma iIndepFun_fst_properComplexGaussianMeasure_one {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    iIndepFun (fun (a : α) (z : α × β → ℂ) (b : β) ↦ z (a, b))
      (properComplexGaussianMeasure (0 : α × β → ℂ) (1 : Matrix (α × β) (α × β) ℂ)) := by
  let P := properComplexGaussianMeasure (0 : α × β → ℂ) (1 : Matrix (α × β) (α × β) ℂ)
  let X : α → (β × Fin 2) → (α × β → ℂ) → ℝ := fun a s z ↦
    if s.2 = 0 then (z (a, s.1)).re else (z (a, s.1)).im
  let L : (α × β → ℂ) →L[ℝ] (α → (β × Fin 2) → ℝ) :=
    { toFun := fun z a s ↦ X a s z
      map_add' := by
        intro z w
        ext a ⟨b, k⟩
        fin_cases k <;> simp [X]
      map_smul' := by
        intro c z
        ext a ⟨b, k⟩
        fin_cases k <;> simp [X]
      cont := by
        refine continuous_pi fun a ↦ continuous_pi fun ⟨b, k⟩ ↦ ?_
        fin_cases k
        · exact Complex.continuous_re.comp (continuous_apply (a, b))
        · exact Complex.continuous_im.comp (continuous_apply (a, b)) }
  have hgauss : HasGaussianLaw (fun z a s ↦ X a s z) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  have hcov : ∀ a₁ a₂ : α, a₁ ≠ a₂ → ∀ s₁ s₂ : β × Fin 2,
      cov[X a₁ s₁, X a₂ s₂; P] = 0 := by
    intro a₁ a₂ hne ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
    have hidx : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (congrArg Prod.fst h)
    have hx₁ : X a₁ (b₁, k₁) = fun z : α × β → ℂ ↦
        complexToRealEuclidean (α × β) z
          (if k₁ = 0 then Sum.inl (a₁, b₁) else Sum.inr (a₁, b₁)) := by
      ext z
      fin_cases k₁ <;> simp [X, complexToRealEuclidean_apply]
    have hx₂ : X a₂ (b₂, k₂) = fun z : α × β → ℂ ↦
        complexToRealEuclidean (α × β) z
          (if k₂ = 0 then Sum.inl (a₂, b₂) else Sum.inr (a₂, b₂)) := by
      ext z
      fin_cases k₂ <;> simp [X, complexToRealEuclidean_apply]
    rw [hx₁, hx₂, cov_complexToRealEuclidean_properComplexGaussianMeasure]
    fin_cases k₁ <;> fin_cases k₂ <;>
      simp [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
        Matrix.one_apply_ne hidx]
  have hindX := HasGaussianLaw.iIndepFun_of_covariance_eval hgauss hcov
  let reconstruct : α → (β × Fin 2 → ℝ) → (β → ℂ) :=
    fun _ v b ↦ ⟨v (b, 0), v (b, 1)⟩
  have hmeas_rec : ∀ a : α, Measurable (reconstruct a) := fun a ↦ by
    refine (continuous_pi fun b ↦ ?_).measurable
    have hcont : Continuous (fun v : β × Fin 2 → ℝ ↦
        (v (b, 0) : ℂ) + (v (b, 1) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_apply (b, 0))).add
        ((Complex.continuous_ofReal.comp (continuous_apply (b, 1))).mul continuous_const)
    convert hcont using 1
    ext v
    exact Complex.ext (by simp [reconstruct]) (by simp [reconstruct])
  have hind := hindX.comp reconstruct hmeas_rec
  have hcongr : (fun a ↦ reconstruct a ∘ fun z s ↦ X a s z) =
      (fun (a : α) (z : α × β → ℂ) (b : β) ↦ z (a, b)) := by
    ext a z b
    exact Complex.ext (by simp [reconstruct, X]) (by simp [reconstruct, X])
  simpa only [hcongr] using hind

private lemma iIndepFun_eval_properComplexGaussianMeasure_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] :
    iIndepFun (fun (i : ι) (z : ι → ℂ) ↦ z i)
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  let P := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  let X : ι → Fin 2 → (ι → ℂ) → ℝ := fun i k z ↦
    if k = 0 then (z i).re else (z i).im
  let L : (ι → ℂ) →L[ℝ] (ι → Fin 2 → ℝ) :=
    { toFun := fun z i k ↦ X i k z
      map_add' := by
        intro z w
        ext i k
        fin_cases k <;> simp [X]
      map_smul' := by
        intro c z
        ext i k
        fin_cases k <;> simp [X]
      cont := by
        refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
        fin_cases k
        · exact Complex.continuous_re.comp (continuous_apply i)
        · exact Complex.continuous_im.comp (continuous_apply i) }
  have hgauss : HasGaussianLaw (fun z i k ↦ X i k z) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  have hcov : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∀ k₁ k₂ : Fin 2, cov[X i₁ k₁, X i₂ k₂; P] = 0 := by
    intro i₁ i₂ hne k₁ k₂
    have hx₁ : X i₁ k₁ = fun z : ι → ℂ ↦
        complexToRealEuclidean ι z (if k₁ = 0 then Sum.inl i₁ else Sum.inr i₁) := by
      ext z
      fin_cases k₁ <;> simp [X, complexToRealEuclidean_apply]
    have hx₂ : X i₂ k₂ = fun z : ι → ℂ ↦
        complexToRealEuclidean ι z (if k₂ = 0 then Sum.inl i₂ else Sum.inr i₂) := by
      ext z
      fin_cases k₂ <;> simp [X, complexToRealEuclidean_apply]
    rw [hx₁, hx₂, cov_complexToRealEuclidean_properComplexGaussianMeasure]
    fin_cases k₁ <;> fin_cases k₂ <;>
      simp [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
        Matrix.one_apply_ne hne]
  have hindX := HasGaussianLaw.iIndepFun_of_covariance_eval hgauss hcov
  let reconstruct : ι → (Fin 2 → ℝ) → ℂ := fun _ v ↦ ⟨v 0, v 1⟩
  have hmeas_rec : ∀ i : ι, Measurable (reconstruct i) := fun _ ↦ by
    have hcont : Continuous (fun v : Fin 2 → ℝ ↦ (v 0 : ℂ) + (v 1 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_apply 0)).add
        ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
    convert hcont.measurable using 1
    ext v
    exact Complex.ext (by simp [reconstruct]) (by simp [reconstruct])
  have hind := hindX.comp reconstruct hmeas_rec
  have hcongr : (fun i ↦ reconstruct i ∘ fun z k ↦ X i k z) =
      (fun (i : ι) (z : ι → ℂ) ↦ z i) := by
    ext i z
    exact Complex.ext (by simp [reconstruct, X]) (by simp [reconstruct, X])
  simpa only [hcongr] using hind

/-- The entries of a standard complex Gaussian (Ginibre) matrix are mutually independent. -/
theorem iIndepFun_entries_stdComplexGaussianMatrix (m n : ℕ) :
    iIndepFun (fun (p : Fin m × Fin n) (A : Matrix (Fin m) (Fin n) ℂ) ↦ A p.1 p.2)
      (stdComplexGaussianMatrix m n) := by
  have hflat := iIndepFun_eval_properComplexGaussianMeasure_one (ι := Fin m × Fin n)
  have hpi := hflat.map_fun_eq_pi_map (fun p ↦ (measurable_pi_apply p).aemeasurable)
  have hfun_id : (fun (z : Fin m × Fin n → ℂ) p ↦ z p) = id := rfl
  rw [hfun_id, Measure.map_id] at hpi
  have hm_flat : Measurable
      (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun p : Fin m × Fin n ↦ A p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ Matrix.measurable_apply.aemeasurable)]
  change (stdComplexGaussianMatrix m n).map (fun A (p : Fin m × Fin n) ↦ A p.1 p.2) = _
  rw [map_flatten_stdComplexGaussianMatrix m n]
  nth_rw 1 [hpi]
  congr 1
  ext p : 1
  have hcomp : (fun A : Matrix (Fin m) (Fin n) ℂ ↦ A p.1 p.2) =
      Function.eval p ∘ fun (A : Matrix (Fin m) (Fin n) ℂ) q ↦ A q.1 q.2 := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply p) hm_flat,
    map_flatten_stdComplexGaussianMatrix m n]

/-- The columns of a standard complex Gaussian (Ginibre) matrix are mutually independent. -/
theorem iIndepFun_cols_stdComplexGaussianMatrix (m n : ℕ) :
    iIndepFun (fun (j : Fin n) (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) ↦ A i j)
      (stdComplexGaussianMatrix m n) := by
  have hrow := iIndepFun_fst_properComplexGaussianMeasure_one (α := Fin n) (β := Fin m)
  have hm_swap : Measurable (fun z : Fin n × Fin m → ℂ ↦ fun p : Fin m × Fin n ↦ z (p.2, p.1)) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Prod.swap p)
  have hswap : (properComplexGaussianMeasure (0 : Fin n × Fin m → ℂ) 1).map
      (fun z p ↦ z (p.2, p.1)) =
      properComplexGaussianMeasure (0 : Fin m × Fin n → ℂ) 1 := by
    have h := map_comp_properComplexGaussianMeasure (0 : Fin n × Fin m → ℂ)
      (Matrix.PosSemidef.one (n := Fin n × Fin m) (R := ℂ))
      (Prod.swap : Fin m × Fin n → Fin n × Fin m)
    have hsub : (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ).submatrix
        Prod.swap Prod.swap = 1 := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [Matrix.one_apply, and_comm]
    rw [hsub] at h
    exact h
  have hmeas_col : ∀ j : Fin n,
      Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun i : Fin m ↦ A i j) :=
    fun j ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hm_flat : Measurable
      (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun p : Fin m × Fin n ↦ A p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hm_cols : Measurable
      (fun z : Fin m × Fin n → ℂ ↦ fun (j : Fin n) (i : Fin m) ↦ z (i, j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmeas_col j).aemeasurable)]
  have hL : (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun j i ↦ A i j) =
      (fun z : Fin m × Fin n → ℂ ↦ fun j i ↦ z (i, j)) ∘ fun A p ↦ A p.1 p.2 := rfl
  rw [hL, ← Measure.map_map hm_cols hm_flat, map_flatten_stdComplexGaussianMatrix m n, ← hswap,
    Measure.map_map hm_cols hm_swap]
  have hcomp : ((fun z : Fin m × Fin n → ℂ ↦ fun (j : Fin n) (i : Fin m) ↦ z (i, j)) ∘
      (fun z : Fin n × Fin m → ℂ ↦ fun p : Fin m × Fin n ↦ z (p.2, p.1))) =
        (fun (z : Fin n × Fin m → ℂ) (j : Fin n) (i : Fin m) ↦ z (j, i)) := rfl
  have hm_row : ∀ j : Fin n, Measurable (fun z : Fin n × Fin m → ℂ ↦ fun i : Fin m ↦ z (j, i)) :=
    fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j, i)
  rw [hcomp, hrow.map_fun_eq_pi_map (fun j ↦ (hm_row j).aemeasurable)]
  congr 1
  ext j : 1
  have hj_comp : (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun i : Fin m ↦ A i j) =
      (fun z : Fin m × Fin n → ℂ ↦ fun i ↦ z (i, j)) ∘ fun A p ↦ A p.1 p.2 := rfl
  have hm_j : Measurable (fun z : Fin m × Fin n → ℂ ↦ fun i : Fin m ↦ z (i, j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j)
  rw [hj_comp, ← Measure.map_map hm_j hm_flat, map_flatten_stdComplexGaussianMatrix m n, ← hswap,
    Measure.map_map hm_j hm_swap]
  rfl

/-- The joint law of the columns of a standard complex Gaussian matrix is the product of standard
proper complex Gaussian column laws. -/
theorem map_cols_pi_stdComplexGaussianMatrix (m n : ℕ) :
    (stdComplexGaussianMatrix m n).map (fun A j i ↦ A i j) =
      Measure.pi (fun _ : Fin n ↦
        properComplexGaussianMeasure (0 : Fin m → ℂ) (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hmeas_col : ∀ j : Fin n,
      Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun i : Fin m ↦ A i j) :=
    fun j ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  rw [(iIndepFun_cols_stdComplexGaussianMatrix m n).map_fun_eq_pi_map
    (fun j ↦ (hmeas_col j).aemeasurable)]
  congr 1
  ext j : 1
  exact map_col_stdComplexGaussianMatrix j

/-- The joint law of the rows of a standard complex Gaussian matrix is the product of standard
proper complex Gaussian row laws. -/
theorem map_rows_pi_stdComplexGaussianMatrix (m n : ℕ) :
    (stdComplexGaussianMatrix m n).map (fun A i j ↦ A i j) =
      Measure.pi (fun _ : Fin m ↦
        properComplexGaussianMeasure (0 : Fin n → ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hmeas_row : ∀ i : Fin m,
      Measurable (fun A : Matrix (Fin m) (Fin n) ℂ ↦ fun j : Fin n ↦ A i j) :=
    fun i ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hind : iIndepFun (fun (i : Fin m) (A : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) ↦ A i j)
      (stdComplexGaussianMatrix m n) := by
    rw [stdComplexGaussianMatrix_def]
    exact iIndepFun_row_complexGaussianMatrix m n 0 1
  rw [hind.map_fun_eq_pi_map (fun i ↦ (hmeas_row i).aemeasurable)]
  congr 1
  ext i : 1
  exact map_row_stdComplexGaussianMatrix m n i

/-- For `1 × 1` standard complex Gaussian matrices, the second moment of `‖A 0 0‖ ^ 2` equals
`2`. -/
theorem integral_norm_sq_sq_stdComplexGaussianMatrix_one :
    ∫ A : Matrix (Fin 1) (Fin 1) ℂ, (‖A 0 0‖ ^ 2) ^ 2 ∂stdComplexGaussianMatrix 1 1 = 2 := by
  simp

end ProbabilityTheory
