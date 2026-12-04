module

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Hutchinson Stochastic Trace Estimation and Hutch++ Variance Reduction

This module establishes foundational results on stochastic trace estimation under standard Lean
axioms, using Mathlib's canonical Frobenius matrix norm (`Matrix.Norms.Frobenius`) and
`Matrix.symmPart`:

1. **Frobenius Norm Identities**: trace characterizations, orthogonal invariance, SVD tail
   identities, and the symmetric-part off-diagonal decomposition for `‖A‖ ^ 2`.
2. **Hutchinson's Stochastic Trace Estimator**: unbiasedness for arbitrary isotropic probes,
   exact fourth-moment variance formula, Rademacher variance optimality, and exact mean-variance
   formulas (`hutchinson_rademacher_mean_variance`, `hutchinson_gaussian_mean_variance`).
3. **Hutch++ Variance Reduction**: PSD low-rank Frobenius tail inequality, unbiasedness of
   `hutchPlusPlusEst`, and `O(1 / (m₂ * k))` variance reduction for PSD matrices.
-/

public section

namespace NumericalAnalysis.RandomizedNLA

open Matrix Matrix.OrderedSVD MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix.Norms.Frobenius

private lemma unitary_transpose_mul {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.1

private lemma unitary_mul_transpose {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.2

private lemma real_isHermitian_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal hH.eigenvalues * Uᵀ := by
  refine ⟨unitary_transpose_mul _, unitary_mul_transpose _, ?_⟩
  have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

/-! ## Section 1: Canonical Frobenius Norm Identities -/

/-- Entrywise sum-of-squares formula `‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2` for the canonical Frobenius
norm on real matrices. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Trace characterization `‖A‖_F² = tr(Aᵀ A)` for the canonical Frobenius norm. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.diag, Matrix.mul_apply, sq]

/-- Trace characterization `‖A‖_F² = tr(A Aᵀ)` for the canonical Frobenius norm. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← Matrix.frobenius_norm_transpose, frobenius_norm_sq_eq_trace_transpose_mul,
    transpose_transpose]

/-- Left multiplication by a matrix with orthonormal columns preserves the squared Frobenius
norm. -/
theorem frobenius_norm_sq_mul_left_of_orthonormal {m k n : Type*} [Fintype m] [Fintype k]
    [Fintype n] [DecidableEq k] {U : Matrix m k ℝ} (hU : Uᵀ * U = 1) (A : Matrix k n ℝ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U A, hU, Matrix.one_mul, ← frobenius_norm_sq_eq_trace_transpose_mul]

/-- Right multiplication by a matrix with orthonormal rows preserves the squared Frobenius
norm. -/
theorem frobenius_norm_sq_mul_right_of_orthonormal {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] (A : Matrix m n ℝ) {V : Matrix n k ℝ} (hV : V * Vᵀ = 1) :
    ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← Matrix.frobenius_norm_transpose (A * V), transpose_mul,
    frobenius_norm_sq_mul_left_of_orthonormal (by simpa using hV), Matrix.frobenius_norm_transpose]

/-- The squared Frobenius norm of the trailing `n - k` right singular-vector columns of `A` equals
the tail sum `∑_{j ≥ k} σ_j(A)²` of squared singular values. -/
theorem frobenius_norm_sq_svd_tail {m n k : ℕ} (hkn : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (U : unitaryGroup (Fin m) ℝ) (V : unitaryGroup (Fin n) ℝ)
    (hSVD : A = (U : Matrix (Fin m) (Fin m) ℝ) * rectDiag m n (singVal A) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ) :
    ‖A * of fun (i : Fin n) (j : Fin (n - k)) ↦
        (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩‖ ^ 2 =
      ∑ j : Fin (min m n), if k ≤ j.1 then singVal A j ^ 2 else 0 := by
  let Vm : Matrix (Fin n) (Fin n) ℝ := V
  let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := of fun i j ↦ Vm i ⟨k + j.1, by have := j.isLt; omega⟩
  have hVmV₂ : Vmᵀ * V₂ = of fun (a : Fin n) (b : Fin (n - k)) ↦
      if (a : ℕ) = k + b.1 then (1 : ℝ) else 0 := by
    ext a b; simpa [V₂, Vm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.ext_iff] using
      congr_fun (congr_fun (unitary_transpose_mul V) a) ⟨k + b.1, by have := b.isLt; omega⟩
  have hA_eq : A = (U : Matrix (Fin m) (Fin m) ℝ) * rectDiag m n (singVal A) * Vmᵀ := by
    simpa [Vm, conjTranspose_eq_transpose_of_trivial] using hSVD
  have hlhs : ‖A * V₂‖ ^ 2 = ‖rectDiag m n (singVal A) * (Vmᵀ * V₂)‖ ^ 2 := by
    conv_lhs => rw [hA_eq, Matrix.mul_assoc, Matrix.mul_assoc]
    exact frobenius_norm_sq_mul_left_of_orthonormal (unitary_transpose_mul U) _
  rw [hlhs, hVmV₂, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  have hcol (j : Fin (n - k)) :
      (∑ i : Fin m, (rectDiag m n (singVal A) *
        of fun (a : Fin n) (b : Fin (n - k)) ↦ if (a : ℕ) = k + b.1 then (1 : ℝ) else 0) i j ^ 2) =
      if h : k + j.1 < m then singVal A ⟨k + j.1, Nat.lt_min.mpr ⟨h, by have := j.isLt; omega⟩⟩ ^ 2
      else 0 := by
    have hent (i : Fin m) : (rectDiag m n (singVal A) * of fun (a : Fin n) (b : Fin (n - k)) ↦
          if (a : ℕ) = k + b.1 then (1 : ℝ) else 0) i j =
        if h : (i : ℕ) = k + j.1 then
          singVal A ⟨i.1, Nat.lt_min.mpr ⟨i.isLt, by have := j.isLt; omega⟩⟩ else 0 := by
      rw [Matrix.mul_apply]
      simp only [rectDiag_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨k + j.1, by have := j.isLt; omega⟩]
      · simp
      · intro a _ ha; simp [show (a : ℕ) ≠ k + j.1 from fun h ↦ ha (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hent]; by_cases h : k + j.1 < m
    · simp only [h, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k + j.1, h⟩]
      · simp
      · intro i _ hi; simp [show (i : ℕ) ≠ k + j.1 from fun heq ↦ hi (Fin.ext heq)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show (i : ℕ) ≠ k + j.1 from fun heq ↦ h (heq ▸ i.isLt)]
  let g (j : Fin (n - k)) : ℝ :=
    if h : k + j.1 < m then singVal A ⟨k + j.1, Nat.lt_min.mpr ⟨h, by have := j.isLt; omega⟩⟩ ^ 2
    else 0
  have hflt : (∑ j : Fin (n - k), g j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n - k) ↦ k + j.1 < m), g j := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hcol j, hflt,
    ← Finset.sum_filter (p := fun j : Fin (min m n) ↦ k ≤ j.1)]
  symm; refine Finset.sum_bij
    (fun j hj ↦ ⟨j.1 - k, by
      have := (Nat.lt_min.mp j.isLt).2; have := (Finset.mem_filter.mp hj).2; omega⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hj).2; have := (Nat.lt_min.mp j.isLt).1; dsimp; omega⟩)
    (fun a ha b hb h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      have := Fin.mk.inj h; omega))
    (fun b hb ↦ ⟨⟨k + b.1, Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hb).2, by have := b.isLt; omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by dsimp; omega)⟩)
    fun j hj ↦ ?_
  have hge := (Finset.mem_filter.mp hj).2
  have hlt : k + (j.1 - k) < m := by have := (Nat.lt_min.mp j.isLt).1; omega
  dsimp only [g]; simp only [hlt, ↓reduceDIte]; congr 2; ext; dsimp; omega

/-- Algebraic identity connecting `‖Matrix.symmPart A‖ ^ 2` and the Rademacher variance sum. -/
theorem two_mul_frobenius_norm_sq_symmPart_sub_diag {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    2 * (‖Matrix.symmPart A‖ ^ 2 - ∑ i : n, A i i ^ 2) =
      ∑ i : n, ∑ j : n, A.offDiagPart i j * (A.offDiagPart i j + A.offDiagPart j i) := by
  have hswap : (∑ i : n, ∑ j : n, if i = j then (0 : ℝ) else A j i ^ 2) =
      ∑ i : n, ∑ j : n, if i = j then 0 else A i j ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hdiag : ∑ i : n, A i i ^ 2 = ∑ i : n, ∑ j : n, if i = j then A i j ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite_eq]; simp
  calc 2 * (‖Matrix.symmPart A‖ ^ 2 - ∑ i : n, A i i ^ 2)
      = (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, if i = j then 0 else A i j ^ 2) +
        (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, if i = j then 0 else A j i ^ 2) +
        (∑ i : n, ∑ j : n, if i = j then 0 else A i j * A j i) := by
          rw [frobenius_norm_sq_eq_sum_sq, hdiag]
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; simp [Matrix.symmPart_apply]; ring
          · simp only [hij, ↓reduceIte, Matrix.symmPart_apply]; ring
    _ = ∑ i : n, ∑ j : n, A.offDiagPart i j * (A.offDiagPart i j + A.offDiagPart j i) := by
          rw [hswap]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ↓reduceIte, offDiagPart_apply_of_ne A hij,
              offDiagPart_apply_of_ne A (Ne.symm hij)]; ring

/-! ## Section 2: Hutchinson's Stochastic Trace Estimator -/

/-- Unbiasedness of Hutchinson's trace estimator for any isotropic random probe vector. -/
theorem hutchinson_unbiased_of_isotropic {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {P : Measure Ω} (A : Matrix n n ℝ) {z : n → Ω → ℝ}
    (hint : ∀ i j : n, Integrable (fun ω ↦ z i ω * z j ω) P)
    (hiso : ∀ i j : n, ∫ ω, z i ω * z j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, hutchinsonEst A z ω ∂P = A.trace := by
  simp_rw [hutchinsonEst_def, quadForm_def, mul_assoc]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (A i j), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (A i j)]
  simp_rw [integral_const_mul, hiso]; simp [Matrix.diag]

/-- Unbiasedness of the `m`-sample Hutchinson trace estimator for isotropic probe vectors. -/
theorem hutchinsonSampleEst_unbiased_of_isotropic {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {P : Measure Ω} (A : Matrix n n ℝ) {m : ℕ} (hm : 1 ≤ m)
    {z : Fin m → n → Ω → ℝ}
    (hint : ∀ q i j, Integrable (fun ω ↦ z q i ω * z q j ω) P)
    (hiso : ∀ q i j, ∫ ω, z q i ω * z q j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, hutchinsonSampleEst A m z ω ∂P = A.trace := by
  have hint_q (q : Fin m) : Integrable (hutchinsonEst A (z q)) P := by
    rw [show hutchinsonEst A (z q) = fun ω ↦ ∑ i : n, ∑ j : n, A i j * (z q i ω * z q j ω) from
      funext fun ω ↦ by simp [hutchinsonEst_def, quadForm_def, mul_assoc]]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint q i j).const_mul (A i j)
  simp_rw [hutchinsonSampleEst_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hint_q q]
  simp_rw [hutchinson_unbiased_of_isotropic A (hint _) (hiso _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]

private lemma memLp_mul_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 4 P) (hY : MemLp Y 4 P) : MemLp (fun ω ↦ X ω * Y ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  exact hX.fun_mul hY

private lemma integrable_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 4 P) (hY : MemLp Y 4 P) :
    Integrable (fun ω ↦ X ω * Y ω) P :=
  (hX.mono_exponent (p := 2) (by norm_num)).integrable_mul (hY.mono_exponent (p := 2) (by norm_num))

private lemma memLp_hutchinsonEst_two {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {P : Measure Ω} (A : Matrix n n ℝ) {z : n → Ω → ℝ} (hmem : ∀ i, MemLp (z i) 4 P) :
    MemLp (hutchinsonEst A z) 2 P := by
  rw [show hutchinsonEst A z = fun ω ↦ ∑ i : n, ∑ j : n, A i j * (z i ω * z j ω) by
    funext ω; simp [hutchinsonEst_def, quadForm_def, mul_assoc]]
  exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
    (memLp_mul_two_of_memLp_four (hmem i) (hmem j)).const_mul (A i j)

private lemma integral_four_factor_of_unique_index {Ω n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : n → Ω → ℝ} (hindep : iIndepFun z P)
    (hmem : ∀ i, MemLp (z i) 4 P) (hmean : ∀ i, ∫ ω, z i ω ∂P = 0) {a b c d : n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, z a ω * (z b ω * z c ω * z d ω) ∂P = 0 := by
  classical
  let S : Finset n := {a}; let T : Finset n := {b, c, d}
  have hcomp : IndepFun (z a) (fun ω ↦ z b ω * z c ω * z d ω) P :=
    (hindep.indepFun_finset₀ S T (by simp [S, T, hab, hac, had])
      fun k ↦ (hmem k).aestronglyMeasurable.aemeasurable).comp
      (φ := fun f : S → ℝ ↦ f ⟨a, by simp [S]⟩)
      (ψ := fun f : T → ℝ ↦ f ⟨b, by simp [T]⟩ * f ⟨c, by simp [T]⟩ * f ⟨d, by simp [T]⟩)
      (by fun_prop) (by fun_prop)
  rw [hcomp.integral_fun_mul_eq_mul_integral (hmem a).aestronglyMeasurable
    (((hmem b).aestronglyMeasurable.mul (hmem c).aestronglyMeasurable).mul
      (hmem d).aestronglyMeasurable), hmean a, zero_mul]

private lemma integral_centered_pair_mul_pair {Ω n : Type*} [MeasurableSpace Ω] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P] {z : n → Ω → ℝ} (hindep : iIndepFun z P)
    (hmem : ∀ i, MemLp (z i) 4 P) (hmean : ∀ i, ∫ ω, z i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, z i ω ^ 2 ∂P = 1) (i j i' j' : n) :
    ∫ ω, (z i ω * z j ω - if i = j then 1 else 0) *
        (z i' ω * z j' ω - if i' = j' then 1 else 0) ∂P =
      if i = j then (if i' = j' ∧ i = i' then (∫ ω, z i ω ^ 4 ∂P) - 1 else 0)
      else if (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') then 1 else 0 := by
  have hint2 (a b : n) := integrable_mul_of_memLp_four (hmem a) (hmem b)
  have hint4 (a b c d : n) : Integrable (fun ω ↦ (z a ω * z b ω) * (z c ω * z d ω)) P :=
    (memLp_mul_two_of_memLp_four (hmem a) (hmem b)).integrable_mul
      (memLp_mul_two_of_memLp_four (hmem c) (hmem d))
  have hpair (a b : n) : ∫ ω, z a ω * z b ω ∂P = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab; simp [← sq, hvar]
    · simp only [hab, ↓reduceIte]; rw [(hindep.indepFun hab).integral_fun_mul_eq_mul_integral
        (hmem a).aestronglyMeasurable (hmem b).aestronglyMeasurable, hmean a, zero_mul]
  have hdo (a b c : n) (hbc : b ≠ c) : ∫ ω, (z a ω * z a ω - 1) * (z b ω * z c ω) ∂P = 0 := by
    rw [show (fun ω ↦ (z a ω * z a ω - 1) * (z b ω * z c ω)) =
        fun ω ↦ (z a ω * z a ω) * (z b ω * z c ω) - z b ω * z c ω by funext ω; ring,
      integral_sub (hint4 a a b c) (hint2 b c), hpair b c]; simp only [hbc, ↓reduceIte, sub_zero]
    by_cases hba : b = a
    · subst hba; rw [show (fun ω ↦ (z b ω * z b ω) * (z b ω * z c ω)) =
        fun ω ↦ z c ω * (z b ω * z b ω * z b ω) by funext ω; ring]
      exact integral_four_factor_of_unique_index hindep hmem hmean
        (Ne.symm hbc) (Ne.symm hbc) (Ne.symm hbc)
    · rw [show (fun ω ↦ (z a ω * z a ω) * (z b ω * z c ω)) =
        fun ω ↦ z b ω * (z a ω * z a ω * z c ω) by funext ω; ring]
      exact integral_four_factor_of_unique_index hindep hmem hmean hba hba hbc
  by_cases hij : i = j
  · subst hij; by_cases hij' : i' = j'
    · subst hij'; by_cases hii' : i = i'
      · subst hii'; simp only [↓reduceIte, true_and]
        have h4 : Integrable (fun ω ↦ z i ω ^ 4) P :=
          (hint4 i i i i).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
        have h2 : Integrable (fun ω ↦ z i ω ^ 2) P := by simpa [sq] using hint2 i i
        have hsub : Integrable (fun ω ↦ z i ω ^ 4 - 2 * z i ω ^ 2) P := h4.sub (h2.const_mul 2)
        rw [show (fun ω ↦ (z i ω * z i ω - 1) * (z i ω * z i ω - 1)) =
            fun ω ↦ (z i ω ^ 4 - 2 * z i ω ^ 2) + 1 by funext ω; ring,
          integral_add hsub (integrable_const 1), integral_sub h4 (h2.const_mul 2),
          integral_const_mul, hvar i, integral_const, probReal_univ, one_smul]; ring
      · simp only [↓reduceIte, hii', and_false]
        have hsm (a : n) : AEStronglyMeasurable (fun ω ↦ z a ω * z a ω - 1) P :=
          ((hmem a).aestronglyMeasurable.mul (hmem a).aestronglyMeasurable).sub
            aestronglyMeasurable_const
        have hmul := ((hindep.indepFun hii').comp (φ := fun x : ℝ ↦ x * x - 1)
          (ψ := fun x : ℝ ↦ x * x - 1) (by fun_prop) (by fun_prop)).integral_fun_mul_eq_mul_integral
            (hsm i) (hsm i')
        dsimp only [Function.comp_def] at hmul
        rw [hmul, integral_sub (hint2 i i) (integrable_const 1), hpair,
          integral_const, probReal_univ, one_smul]; simp
    · simp only [↓reduceIte, hij', false_and, sub_zero]; exact hdo i i' j' hij'
  · by_cases hij' : i' = j'
    · subst hij'
      have hne : ¬((i = i' ∧ j = i') ∨ (i = i' ∧ j = i')) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hij rfl
      simp only [hij, ↓reduceIte, hne, sub_zero]
      rw [show (fun ω ↦ z i ω * z j ω * (z i' ω * z i' ω - 1)) =
        fun ω ↦ (z i' ω * z i' ω - 1) * (z i ω * z j ω) by funext ω; ring]; exact hdo i' i j hij
    · simp only [hij, hij', ↓reduceIte, sub_zero]
      by_cases hm : (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')
      · simp only [hm, ↓reduceIte]
        rw [show (fun ω ↦ z i ω * z j ω * (z i' ω * z j' ω)) = fun ω ↦ z i ω ^ 2 * z j ω ^ 2 by
          funext ω; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring]
        have hmul := ((hindep.indepFun hij).comp (φ := fun x : ℝ ↦ x ^ 2)
          (ψ := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)).integral_fun_mul_eq_mul_integral
            ((continuous_pow 2).comp_aestronglyMeasurable (hmem i).aestronglyMeasurable)
            ((continuous_pow 2).comp_aestronglyMeasurable (hmem j).aestronglyMeasurable)
        dsimp only [Function.comp_def] at hmul; rw [hmul, hvar i, hvar j, mul_one]
      · simp only [hm, ↓reduceIte]; by_cases hi1 : i ≠ i' ∧ i ≠ j'
        · rw [show (fun ω ↦ z i ω * z j ω * (z i' ω * z j' ω)) =
            fun ω ↦ z i ω * (z j ω * z i' ω * z j' ω) by funext ω; ring]
          exact integral_four_factor_of_unique_index hindep hmem hmean hij hi1.1 hi1.2
        · push Not at hi1
          have hj_u : j ≠ i ∧ j ≠ i' ∧ j ≠ j' := ⟨Ne.symm hij,
            fun h ↦ if h' : i = i' then hij (h'.trans h.symm) else hm (Or.inr ⟨hi1 h', h⟩),
            fun h ↦ if h' : i = i' then hm (Or.inl ⟨h', h⟩) else hij ((hi1 h').trans h.symm)⟩
          rw [show (fun ω ↦ z i ω * z j ω * (z i' ω * z j' ω)) =
            fun ω ↦ z j ω * (z i ω * z i' ω * z j' ω) by funext ω; ring]
          exact integral_four_factor_of_unique_index hindep hmem hmean hj_u.1 hj_u.2.1 hj_u.2.2

/-- **General exact variance formula for Hutchinson's estimator** with independent centered
unit-variance coordinates having finite fourth moments. -/
theorem variance_hutchinsonEst_of_indep_fourth_moment {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix n n ℝ)
    {z : n → Ω → ℝ} (hindep : iIndepFun z P) (hmem : ∀ i, MemLp (z i) 4 P)
    (hmean : ∀ i, ∫ ω, z i ω ∂P = 0) (hvar : ∀ i, ∫ ω, z i ω ^ 2 ∂P = 1) :
    variance (hutchinsonEst A z) P =
      (∑ i : n, A i i ^ 2 * ((∫ ω, z i ω ^ 4 ∂P) - 1)) +
        2 * (‖Matrix.symmPart A‖ ^ 2 - ∑ i : n, A i i ^ 2) := by
  classical
  have hint1 (i : n) := memLp_one_iff_integrable.mp ((hmem i).mono_exponent (by norm_num))
  have hint2 (i : n) : Integrable (fun ω ↦ z i ω ^ 2) P := by
    simpa [sq] using integrable_mul_of_memLp_four (hmem i) (hmem i)
  rw [variance_eq_integral (memLp_hutchinsonEst_two A hmem).aestronglyMeasurable.aemeasurable,
    integral_hutchinsonEst_eq_trace A hindep hint1 hint2 hmean hvar]
  let W : n × n → Ω → ℝ := fun p ω ↦ z p.1 ω * z p.2 ω - if p.1 = p.2 then 1 else 0
  have hsub (ω : Ω) : (hutchinsonEst A z ω - A.trace) ^ 2 =
      ∑ p : n × n, ∑ q : n × n, (A p.1 p.2 * A q.1 q.2) * (W p ω * W q ω) := by
    have hdiff : hutchinsonEst A z ω - A.trace = ∑ p : n × n, A p.1 p.2 * W p ω := by
      rw [hutchinsonEst_def, quadForm_def, Matrix.trace,
        show ∑ i : n, Matrix.diag A i = ∑ i : n, ∑ j : n, A i j * (if i = j then 1 else 0) from
          Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag],
        ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [W]; ring
    rw [hdiff, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hintW (p q : n × n) : Integrable (fun ω ↦ (A p.1 p.2 * A q.1 q.2) * (W p ω * W q ω)) P :=
    (((memLp_mul_two_of_memLp_four (hmem p.1) (hmem p.2)).sub (memLp_const _)).integrable_mul
      ((memLp_mul_two_of_memLp_four (hmem q.1) (hmem q.2)).sub (memLp_const _))).const_mul _
  simp_rw [hsub]
  rw [integral_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦ hintW p q]
  simp_rw [integral_finsetSum Finset.univ fun q _ ↦ hintW _ q, integral_const_mul]
  have hterm (p : n × n) : (∑ q : n × n, A p.1 p.2 * A q.1 q.2 * ∫ ω, W p ω * W q ω ∂P) =
      if p.1 = p.2 then A p.1 p.1 ^ 2 * ((∫ ω, z p.1 ω ^ 4 ∂P) - 1)
      else A.offDiagPart p.1 p.2 * (A.offDiagPart p.1 p.2 + A.offDiagPart p.2 p.1) := by
    rcases p with ⟨i, j⟩; simp_rw [W, integral_centered_pair_mul_pair hindep hmem hmean hvar i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single (i, i)]
      · simp only [true_and, ↓reduceIte]; ring
      · intro ⟨i', j'⟩ _ hne; simp [show ¬(i' = j' ∧ i = i') by rintro ⟨rfl, rfl⟩; exact hne rfl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_add (i, j) (j, i) (fun h ↦ hij (Prod.mk.inj h).1)
        (fun ⟨q1, q2⟩ _ ⟨hq1, hq2⟩ ↦ by simp [show ¬((i = q1 ∧ j = q2) ∨ (i = q2 ∧ j = q1)) by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hq1 rfl, hq2 rfl]])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [true_and, true_or, or_true, ↓reduceIte, mul_one,
        offDiagPart_apply_of_ne A hij, offDiagPart_apply_of_ne A (Ne.symm hij)]; ring
  simp_rw [hterm, Fintype.sum_prod_type]; rw [two_mul_frobenius_norm_sq_symmPart_sub_diag]
  rw [show (∑ i : n, ∑ j : n, if i = j then A i i ^ 2 * ((∫ ω, z i ω ^ 4 ∂P) - 1)
        else A.offDiagPart i j * (A.offDiagPart i j + A.offDiagPart j i)) =
      (∑ i : n, ∑ j : n, if i = j then A i i ^ 2 * ((∫ ω, z i ω ^ 4 ∂P) - 1) else 0) +
      (∑ i : n, ∑ j : n, if i = j then 0
        else A.offDiagPart i j * (A.offDiagPart i j + A.offDiagPart j i)) from by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]

/-- **Rademacher variance optimality**: among independent centered unit-variance probes with finite
fourth moments, Rademacher probes minimize `variance (hutchinsonEst A z) P`. -/
theorem variance_hutchinsonEst_ge_rademacher {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix n n ℝ)
    {z : n → Ω → ℝ} (hindep : iIndepFun z P) (hmem : ∀ i, MemLp (z i) 4 P)
    (hmean : ∀ i, ∫ ω, z i ω ∂P = 0) (hvar : ∀ i, ∫ ω, z i ω ^ 2 ∂P = 1) :
    2 * (‖Matrix.symmPart A‖ ^ 2 - ∑ i : n, A i i ^ 2) ≤ variance (hutchinsonEst A z) P := by
  rw [variance_hutchinsonEst_of_indep_fourth_moment A hindep hmem hmean hvar]
  have hnonneg : 0 ≤ ∑ i : n, A i i ^ 2 * ((∫ ω, z i ω ^ 4 ∂P) - 1) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) ?_
    have h4 : Integrable (fun ω ↦ z i ω ^ 4) P :=
      ((memLp_mul_two_of_memLp_four (hmem i) (hmem i)).integrable_mul
        (memLp_mul_two_of_memLp_four (hmem i) (hmem i))).congr
          (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
    have h2 : Integrable (fun ω ↦ z i ω ^ 2) P := by
      simpa [sq] using integrable_mul_of_memLp_four (hmem i) (hmem i)
    have hsub : Integrable (fun ω ↦ z i ω ^ 4 - 2 * z i ω ^ 2) P := h4.sub (h2.const_mul 2)
    have hsq : 0 ≤ ∫ ω, (z i ω ^ 2 - 1) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun ω ↦ (z i ω ^ 2 - 1) ^ 2) = fun ω ↦ (z i ω ^ 4 - 2 * z i ω ^ 2) + 1 by
        funext ω; ring, integral_add hsub (integrable_const 1), integral_sub h4 (h2.const_mul 2),
      integral_const_mul, hvar i, integral_const, probReal_univ, one_smul] at hsq
    linarith
  linarith

private lemma hutchinsonSampleEst_mean_var_of_indep {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix n n ℝ) {m : ℕ} (hm : 1 ≤ m)
    {X : Fin m → n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × n ↦ X p.1 p.2) P)
    (hmem : ∀ q i, MemLp (X q i) 4 P) {v : ℝ}
    (hmean : ∀ q, ∫ ω, hutchinsonEst A (X q) ω ∂P = A.trace)
    (hvar : ∀ q, variance (hutchinsonEst A (X q)) P = v) :
    (∫ ω, hutchinsonSampleEst A m X ω ∂P = A.trace) ∧
      variance (hutchinsonSampleEst A m X) P = (m : ℝ)⁻¹ * v := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_⟩
  · simp_rw [hutchinsonSampleEst_def]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦
      (memLp_hutchinsonEst_two A (hmem q)).integrable (by norm_num)]
    simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  · have hpair {q₁ q₂ : Fin m} (hne : q₁ ≠ q₂) :
        IndepFun (hutchinsonEst A (X q₁)) (hutchinsonEst A (X q₂)) P := by
      let S₁ : Finset (Fin m × n) := Finset.univ.image (fun i : n ↦ (q₁, i))
      let S₂ : Finset (Fin m × n) := Finset.univ.image (fun i : n ↦ (q₂, i))
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm
      have hcomp := (hindep.indepFun_finset₀ S₁ S₂ hdisj fun p ↦
        (hmem p.1 p.2).aestronglyMeasurable.aemeasurable).comp
        (φ := fun f : S₁ → ℝ ↦ ∑ i : n, ∑ j : n, A i j *
          f ⟨(q₁, i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ *
          f ⟨(q₁, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        (ψ := fun f : S₂ → ℝ ↦ ∑ i : n, ∑ j : n, A i j *
          f ⟨(q₂, i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ *
          f ⟨(q₂, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        (by fun_prop) (by fun_prop)
      have heq (q : Fin m) : (fun ω ↦ ∑ i : n, ∑ j : n, A i j * X q i ω * X q j ω) =
          hutchinsonEst A (X q) := funext fun ω ↦ by simp [hutchinsonEst_def, quadForm_def]
      simpa [Function.comp_def, heq] using hcomp
    rw [show hutchinsonSampleEst A m X = fun ω ↦ (m : ℝ)⁻¹ * (∑ q : Fin m, hutchinsonEst A (X q)) ω
        from funext fun ω ↦ by simp [hutchinsonSampleEst_def],
      variance_const_mul, IndepFun.variance_sum (s := Finset.univ)
        (fun q _ ↦ memLp_hutchinsonEst_two A (hmem q)) (fun _ _ _ _ hne ↦ hpair hne)]
    simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]

private lemma memLp_four_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} (hε : HasLaw ε rademacherMeasure P) : MemLp ε 4 P := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  refine MemLp.of_bound hε.aemeasurable.aestronglyMeasurable 1 ?_
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hε.map_eq] with _ hω
  rcases hω with h | h <;> simp [h]

private lemma memLp_four_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : MemLp Z 4 P := by
  have hgauss : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 4
  rw [← hZ.map_eq] at hgauss
  exact (memLp_map_measure_iff hgauss.aestronglyMeasurable hZ.aemeasurable).mp hgauss

private lemma integral_sq_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : ∫ ω, Z ω ^ 2 ∂P = 1 := by
  rw [show ∫ ω, Z ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]]
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hm0 : ∫ x : ℝ, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id, hm0] at hv; simpa using hv

private lemma integral_pow_four_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : ∫ ω, Z ω ^ 4 ∂P = 3 := by
  have hmap_sq : P.map (fun ω ↦ Z ω ^ 2) = chiSquaredMeasure 1 := by
    rw [← gaussianReal_map_sq, ← hZ.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]; rfl
  have h1 : ∫ ω, Z ω ^ 4 ∂P = ∫ x : ℝ, x ^ (2 : ℝ) ∂chiSquaredMeasure 1 := by
    rw [← hmap_sq, integral_map (hZ.aemeasurable.pow_const 2) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change Z ω ^ 4 = (Z ω ^ 2) ^ (2 : ℝ)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h1, integral_rpow_chiSquaredMeasure (by norm_num) (by norm_num)]
  have hG1 : Real.Gamma (1 / 2 + 2) = (3 / 2) * ((1 / 2) * Real.Gamma (1 / 2)) := by
    rw [show (1 / 2 : ℝ) + 2 = (1 / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num)]; ring
  have hGpos : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [hG1, show (2 : ℝ) ^ (2 : ℝ) = 4 by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
  field_simp [hGpos]; ring

/-- **Exact mean and variance of the `m`-sample Rademacher Hutchinson trace estimator**. -/
theorem hutchinson_rademacher_mean_variance {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {P : Measure Ω} (A : Matrix n n ℝ) {m : ℕ} (hm : 1 ≤ m)
    {ε : Fin m → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × n ↦ ε p.1 p.2) P)
    (hε : ∀ q i, HasLaw (ε q i) rademacherMeasure P) :
    (∫ ω, hutchinsonSampleEst A m ε ω ∂P = A.trace) ∧
      variance (hutchinsonSampleEst A m ε) P =
        (2 / (m : ℝ)) * (‖Matrix.symmPart A‖ ^ 2 - ∑ i : n, A i i ^ 2) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hind_row (q : Fin m) : iIndepFun (ε q) P :=
    hindep.precomp (g := fun i : n ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have h := hutchinsonSampleEst_mean_var_of_indep A hm hindep
    (fun q i ↦ memLp_four_rademacher (hε q i))
    (fun q ↦ integral_hutchinsonEst_eq_trace_rademacher A (hind_row q) (hε q))
    (v := 2 * (‖Matrix.symmPart A‖ ^ 2 - ∑ i : n, A i i ^ 2)) fun q ↦ by
      rw [variance_hutchinsonEst_rademacher_general A (hind_row q) (hε q),
        ← two_mul_frobenius_norm_sq_symmPart_sub_diag]
  exact ⟨h.1, by rw [h.2]; ring⟩

/-- **Exact mean and variance of the `m`-sample standard Gaussian Hutchinson trace estimator**. -/
theorem hutchinson_gaussian_mean_variance {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {P : Measure Ω} (A : Matrix n n ℝ) {m : ℕ} (hm : 1 ≤ m)
    {Z : Fin m → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × n ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, HasLaw (Z q i) (gaussianReal 0 1) P) :
    (∫ ω, hutchinsonSampleEst A m Z ω ∂P = A.trace) ∧
      variance (hutchinsonSampleEst A m Z) P = (2 / (m : ℝ)) * ‖Matrix.symmPart A‖ ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hind_row (q : Fin m) : iIndepFun (Z q) P :=
    hindep.precomp (g := fun i : n ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have h := hutchinsonSampleEst_mean_var_of_indep A hm hindep
    (fun q i ↦ memLp_four_gaussian (hZ q i))
    (fun q ↦ integral_hutchinsonEst_eq_trace_gaussian A (hind_row q) (hZ q))
    (v := 2 * ‖Matrix.symmPart A‖ ^ 2) fun q ↦ by
      rw [variance_hutchinsonEst_of_indep_fourth_moment A (hind_row q)
        (fun i ↦ memLp_four_gaussian (hZ q i))
        (fun i ↦ by rw [(hZ q i).integral_eq, integral_id_gaussianReal])
        (fun i ↦ integral_sq_gaussian (hZ q i))]
      simp_rw [integral_pow_four_gaussian (hZ q _)]
      rw [show ∑ i : n, A i i ^ 2 * ((3 : ℝ) - 1) = 2 * ∑ i : n, A i i ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  exact ⟨h.1, by rw [h.2]; ring⟩

/-! ## Section 3: Hutch++ PSD Low-Rank-Deflated Variance Reduction -/

/-- **PSD low-rank Frobenius tail inequality**: for PSD `A` and `1 ≤ k ≤ n`, an orthonormal top-`k`
eigenbasis `Q` satisfies `(I - Q Qᵀ) A (I - Q Qᵀ) = A - Q (Qᵀ A Q) Qᵀ` with Frobenius norm
`≤ tr(A) / √k`. -/
theorem exists_psd_lowRank_tail_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∃ Q : Matrix (Fin n) (Fin k) ℝ, Qᵀ * Q = 1 ∧
      (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ) = A - Q * (Qᵀ * A * Q) * Qᵀ ∧
      ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ≤ A.trace / √(k : ℝ) := by
  let hH := hA.isHermitian; let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  obtain ⟨hUl, hUr, hspec⟩ := real_isHermitian_spectral hH
  change Uᵀ * U = 1 at hUl; change U * Uᵀ = 1 at hUr
  change A = U * diagonal hH.eigenvalues * Uᵀ at hspec
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun i ↦ OrderDual.toDual (hH.eigenvalues i)
  let d : Fin n → ℝ := fun i ↦ hH.eigenvalues (σ i)
  let W : Matrix (Fin n) (Fin n) ℝ := U.submatrix id σ
  have hWl : Wᵀ * W = 1 := by
    ext i j
    simpa [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      σ.injective.eq_iff] using congr_fun (congr_fun hUl (σ i)) (σ j)
  have hWr : W * Wᵀ = 1 := by
    ext i j
    simpa [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      (Equiv.sum_comp σ fun a ↦ U i a * U j a).trans (congr_fun (congr_fun hUr i) j)
  have hA_W : A = W * diagonal d * Wᵀ := by
    rw [hspec]; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [W, d, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact (Equiv.sum_comp σ fun a ↦ U i a * hH.eigenvalues a * U j a).symm
  let Q : Matrix (Fin n) (Fin k) ℝ := of fun i j ↦ W i ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
  have hQ_ortho : Qᵀ * Q = 1 := by
    ext i j
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.ext_iff] using
      congr_fun (congr_fun hWl ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩)
        ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
  let Dk : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ if i.1 < k then (1 : ℝ) else 0
  have hQQT : Q * Qᵀ = W * Dk * Wᵀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Q, Dk, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ite_mul, zero_mul, mul_one]
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun a _ ↦ ⟨a.1, lt_of_lt_of_le a.isLt hkn⟩)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  have hconj (f : Fin n → ℝ) : (W * diagonal f * Wᵀ) * A * (W * diagonal f * Wᵀ) =
      W * diagonal (fun i ↦ f i * d i * f i) * Wᵀ := by
    rw [hA_W]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᵀ W, hWl, Matrix.one_mul, ← Matrix.mul_assoc Wᵀ W, hWl, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal f), ← Matrix.mul_assoc (diagonal f * _),
      diagonal_mul_diagonal, diagonal_mul_diagonal]
  have h1Dk : 1 - Q * Qᵀ =
      W * diagonal (fun i : Fin n ↦ if k ≤ i.1 then (1 : ℝ) else 0) * Wᵀ := by
    rw [show 1 - Q * Qᵀ = W * (1 - Dk) * Wᵀ by
      rw [hQQT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWr]]
    congr 2; ext i j; simp only [Dk, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.1 < k <;> simp [hi, show (k ≤ i.1 ↔ ¬ i.1 < k) by omega]
    · simp [hij]
  have hres_eq : (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ) =
      W * diagonal (fun i : Fin n ↦ if k ≤ i.1 then d i else 0) * Wᵀ := by
    rw [h1Dk, hconj]; congr 3; funext i; split_ifs <;> ring
  have hQ_res : (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ) = A - Q * (Qᵀ * A * Q) * Qᵀ := by
    have hQAQ : Q * (Qᵀ * A * Q) * Qᵀ =
        W * diagonal (fun i : Fin n ↦ if i.1 < k then d i else 0) * Wᵀ := by
      rw [show Q * (Qᵀ * A * Q) * Qᵀ = (Q * Qᵀ) * A * (Q * Qᵀ) by simp only [Matrix.mul_assoc],
        hQQT, hconj]; congr 3; funext i; split_ifs <;> ring
    rw [hres_eq, hQAQ, hA_W, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.1 < k <;> simp [hi, show (k ≤ i.1 ↔ ¬ i.1 < k) by omega]
    · simp [hij]
  refine ⟨Q, hQ_ortho, hQ_res, ?_⟩
  have htr : A.trace = ∑ i : Fin n, d i := by
    rw [hA_W, trace_mul_cycle, hWl, Matrix.one_mul, trace_diagonal]
  have hfrob : ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ^ 2 =
      ∑ i : Fin n, if k ≤ i.1 then d i ^ 2 else 0 := by
    rw [hres_eq, frobenius_norm_sq_mul_right_of_orthonormal _ (by simpa using hWl),
      frobenius_norm_sq_mul_left_of_orthonormal hWl, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
    · simp only [diagonal_apply_eq]; split_ifs <;> simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd (i : Fin n) : 0 ≤ d i := hA.eigenvalues_nonneg (σ i)
  have hanti : Antitone d := fun _ _ hij ↦
    Tuple.monotone_sort (fun a : Fin n ↦ OrderDual.toDual (hH.eigenvalues a)) hij
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hcard : S.card = k := by
    simpa using Finset.card_bij (t := (Finset.univ : Finset (Fin k)))
      (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.isLt hkn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  have htail_sq : (∑ j : Fin n, if k ≤ j.1 then d j ^ 2 else 0) ≤
      (∑ i : Fin n, d i) ^ 2 / (k : ℝ) := by
    have hbd (j : Fin n) (hj : k ≤ j.1) : d j ≤ (∑ i : Fin n, d i) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos, mul_comm, show (k : ℝ) * d j = ∑ _i ∈ S, d j by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]]
      exact (Finset.sum_le_sum fun i hi ↦ hanti (Fin.mk_le_mk.mpr
        (le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hj)))).trans
        (Finset.sum_le_univ_sum_of_nonneg hd)
    calc ∑ j : Fin n, (if k ≤ j.1 then d j ^ 2 else 0)
        ≤ ((∑ i : Fin n, d i) / (k : ℝ)) * ∑ j : Fin n, (if k ≤ j.1 then d j else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : k ≤ j.1
          · simp only [hj, ↓reduceIte, sq]; exact mul_le_mul_of_nonneg_right (hbd j hj) (hd j)
          · simp [hj]
      _ ≤ ((∑ i : Fin n, d i) / (k : ℝ)) * (∑ i : Fin n, d i) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hd j])
          (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd i) hkpos.le)
      _ = (∑ i : Fin n, d i) ^ 2 / (k : ℝ) := by ring
  calc ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖
      = √(‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = √(∑ i : Fin n, if k ≤ i.1 then d i ^ 2 else 0) := by rw [hfrob]
    _ ≤ √((∑ i : Fin n, d i) ^ 2 / (k : ℝ)) := Real.sqrt_le_sqrt htail_sq
    _ = A.trace / √(k : ℝ) := by
        rw [← htr, Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (htr ▸ Finset.sum_nonneg fun i _ ↦ hd i)]

/-- The **Hutch++ trace estimator** of Meyer–Musco–Musco–Woodruff. -/
noncomputable def hutchPlusPlusEst {Ω : Type*} {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (m₂ : ℕ) (G : Fin m₂ → Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (Qᵀ * A * Q).trace + hutchinsonSampleEst ((1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)) m₂ G ω

/-- Definitional expansion of `hutchPlusPlusEst`. -/
theorem hutchPlusPlusEst_def {Ω : Type*} {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (m₂ : ℕ) (G : Fin m₂ → Fin n → Ω → ℝ) (ω : Ω) :
    hutchPlusPlusEst A Q m₂ G ω =
      (Qᵀ * A * Q).trace + hutchinsonSampleEst ((1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)) m₂ G ω := by rfl

/-- Exact trace decomposition `tr(Qᵀ A Q) + tr((I - Q Qᵀ) A (I - Q Qᵀ)) = tr(A)` when `Qᵀ Q = I`. -/
theorem trace_deflation_decomp {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * A * Q).trace + ((1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)).trace = A.trace := by
  have hproj : (1 - Q * Qᵀ) * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc Q Qᵀ (Q * Qᵀ), ← Matrix.mul_assoc Qᵀ Q Qᵀ, hQ, Matrix.one_mul, sub_self,
      sub_zero]
  have h1 : ((1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)).trace = A.trace - (A * (Q * Qᵀ)).trace := by
    rw [trace_mul_cycle, hproj, trace_mul_comm, Matrix.mul_sub, Matrix.mul_one, trace_sub]
  have h2 : (A * (Q * Qᵀ)).trace = (Qᵀ * A * Q).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  linarith

/-- Unbiasedness of `hutchPlusPlusEst` for any orthonormal `Q` and isotropic probe family `G`. -/
theorem hutchPlusPlusEst_unbiased_of_isotropic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n r m₂ : ℕ} (hm₂ : 1 ≤ m₂) (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) {G : Fin m₂ → Fin n → Ω → ℝ}
    (hint : ∀ q i j, Integrable (fun ω ↦ G q i ω * G q j ω) P)
    (hiso : ∀ q i j, ∫ ω, G q i ω * G q j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, hutchPlusPlusEst A Q m₂ G ω ∂P = A.trace := by
  simp_rw [hutchPlusPlusEst_def]; let B := (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)
  have hint_est : Integrable (hutchinsonSampleEst B m₂ G) P := by
    rw [show hutchinsonSampleEst B m₂ G = fun ω ↦ (m₂ : ℝ)⁻¹ * ∑ q : Fin m₂, ∑ i : Fin n,
        ∑ j : Fin n, B i j * (G q i ω * G q j ω) from funext fun ω ↦ by
      simp [hutchinsonSampleEst_def, hutchinsonEst_def, quadForm_def, mul_assoc]]
    exact (integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint q i j).const_mul (B i j)).const_mul _
  rw [integral_add (integrable_const _) hint_est, integral_const, probReal_univ, one_smul,
    hutchinsonSampleEst_unbiased_of_isotropic B hm₂ hint hiso, trace_deflation_decomp A hQ]

private lemma hutchPlusPlus_var_bound_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n r k m₂ : ℕ} (hk : 1 ≤ k) (hm₂ : 1 ≤ m₂)
    {A : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin r) ℝ} {C : ℝ}
    (hres : ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ≤ C * (A.trace / √(k : ℝ)))
    {G : Fin m₂ → Fin n → Ω → ℝ} (hmem : ∀ q i, MemLp (G q i) 4 P)
    (hle : variance (hutchinsonSampleEst ((1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)) m₂ G) P ≤
      (2 / (m₂ : ℝ)) * ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ^ 2) :
    variance (hutchPlusPlusEst A Q m₂ G) P ≤ (2 * C ^ 2 / ((m₂ : ℝ) * (k : ℝ))) * A.trace ^ 2 := by
  let B := (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)
  have hmeas : AEStronglyMeasurable (hutchinsonSampleEst B m₂ G) P := by
    rw [show hutchinsonSampleEst B m₂ G = fun ω ↦ (m₂ : ℝ)⁻¹ * ∑ q : Fin m₂, hutchinsonEst B (G q) ω
      from funext fun ω ↦ hutchinsonSampleEst_def B m₂ G ω]
    exact ((memLp_finsetSum Finset.univ fun q _ ↦
      memLp_hutchinsonEst_two B (hmem q)).const_mul _).aestronglyMeasurable
  rw [show hutchPlusPlusEst A Q m₂ G = fun ω ↦ (Qᵀ * A * Q).trace + hutchinsonSampleEst B m₂ G ω
    by rfl, variance_const_add hmeas]
  have hm₂pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ‖B‖ ^ 2 ≤ C ^ 2 * A.trace ^ 2 / (k : ℝ) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg B) hres 2
    rw [mul_pow, div_pow, Real.sq_sqrt hkpos.le] at h1; simpa [mul_div_assoc] using h1
  calc variance (hutchinsonSampleEst B m₂ G) P ≤ (2 / (m₂ : ℝ)) * ‖B‖ ^ 2 := hle
    _ ≤ (2 / (m₂ : ℝ)) * (C ^ 2 * A.trace ^ 2 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2 * C ^ 2 / ((m₂ : ℝ) * (k : ℝ))) * A.trace ^ 2 := by ring

private lemma isSymm_deflated_of_posSemidef {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (Q : Matrix (Fin n) (Fin r) ℝ) :
    ((1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)).IsSymm := by
  have hAs : Aᵀ = A := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  change ((1 - Q * Qᵀ) * A * (1 - Q * Qᵀ))ᵀ = (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_transpose, hAs,
    Matrix.mul_assoc]

/-- **Hutch++ `O(1 / (m₂ * k))` variance reduction for Rademacher probes**. -/
theorem variance_hutchPlusPlusEst_rademacher_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r k m₂ : ℕ} (hk : 1 ≤ k) (hm₂ : 1 ≤ m₂) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {Q : Matrix (Fin n) (Fin r) ℝ} {C : ℝ}
    (hres : ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ≤ C * (A.trace / √(k : ℝ)))
    {ε : Fin m₂ → Fin n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m₂ × Fin n ↦ ε p.1 p.2) P)
    (hε : ∀ q i, HasLaw (ε q i) rademacherMeasure P) :
    variance (hutchPlusPlusEst A Q m₂ ε) P ≤ (2 * C ^ 2 / ((m₂ : ℝ) * (k : ℝ))) * A.trace ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let B := (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)
  refine hutchPlusPlus_var_bound_of_le hk hm₂ hres (fun q i ↦ memLp_four_rademacher (hε q i)) ?_
  rw [(hutchinson_rademacher_mean_variance B hm₂ hindep hε).2,
    Matrix.symmPart_eq_self_of_isSymm (isSymm_deflated_of_posSemidef hA Q)]
  have hdiag : 0 ≤ ∑ i : Fin n, B i i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Hutch++ `O(1 / (m₂ * k))` variance reduction for standard Gaussian probes**. -/
theorem variance_hutchPlusPlusEst_gaussian_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r k m₂ : ℕ} (hk : 1 ≤ k) (hm₂ : 1 ≤ m₂) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {Q : Matrix (Fin n) (Fin r) ℝ} {C : ℝ}
    (hres : ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ≤ C * (A.trace / √(k : ℝ)))
    {Z : Fin m₂ → Fin n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m₂ × Fin n ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, HasLaw (Z q i) (gaussianReal 0 1) P) :
    variance (hutchPlusPlusEst A Q m₂ Z) P ≤ (2 * C ^ 2 / ((m₂ : ℝ) * (k : ℝ))) * A.trace ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let B := (1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)
  refine hutchPlusPlus_var_bound_of_le hk hm₂ hres (fun q i ↦ memLp_four_gaussian (hZ q i)) ?_
  rw [(hutchinson_gaussian_mean_variance B hm₂ hindep hZ).2,
    Matrix.symmPart_eq_self_of_isSymm (isSymm_deflated_of_posSemidef hA Q)]

/-! ## Section 4: Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness for Hutchinson trace estimation and PSD low-rank deflation on an explicit
non-diagonal `2 × 2` symmetric positive definite matrix. -/
theorem exists_nontrivial_hutchinson_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosSemidef ∧ A.trace = 4 ∧ ‖A‖ ^ 2 = 10 ∧
      Qᵀ * Q = 1 ∧
      ‖(1 - Q * Qᵀ) * A * (1 - Q * Qᵀ)‖ ≤ A.trace / √(1 : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hA_psd : A.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A], fun x ↦ by
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  obtain ⟨Q, hQo, _, hbound⟩ :=
    exists_psd_lowRank_tail_bound (n := 2) (k := 1) le_rfl (by omega) hA_psd
  refine ⟨A, Q, hA_psd, ?_, ?_, hQo, by simpa using hbound⟩
  · simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [frobenius_norm_sq_eq_sum_sq]; simp [A, Fin.sum_univ_two]; norm_num

end NumericalAnalysis.RandomizedNLA
