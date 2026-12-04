module

public import PaperLib.Analysis.Toeplitz.Circulant
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.Analysis.Toeplitz.TorusFourier
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Multilevel Block-Toeplitz and Block-Circulant Matrices

This module extends multivariate Fourier analysis on `MeasureTheory.symmPiBox k` and the theory of
multilevel Toeplitz and circulant matrices to matrix-valued symbols
`f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ`. All proofs use standard Lean axioms.

## Main declarations

* **Matrix-valued Fourier coefficients and trigonometric polynomials (`MeasureTheory`)**:
  `MeasureTheory.torusMatrixFourierCoeff`, `MeasureTheory.IsMatrixTrigPolyDeg`, and their
  algebraic, conjugate-transpose, continuity, integrability, and Fourier-expansion API.
* **Multilevel and 1D block-Toeplitz matrices (`Matrix`)**: `Matrix.multilevelBlockToeplitz`,
  `Matrix.blockToeplitz1D`, `Matrix.multilevelBlockToeplitz_fin_one`, the Kronecker-sum formula
  `Matrix.multilevelBlockToeplitz_eq_sum_kronecker`, linearity, and conjugate-transpose identity.
* **Quadratic forms, positivity, Loewner monotonicity, and localization (`Matrix`)**:
  `Matrix.blockTrigPolyVec`, `Matrix.dotProduct_star_multilevelBlockToeplitz_mulVec`,
  `Matrix.isHermitian_multilevelBlockToeplitz`, `Matrix.posSemidef_multilevelBlockToeplitz`,
  `Matrix.loewner_le_multilevelBlockToeplitz`, and Serra-Capizzano eigenvalue convex-hull
  localization (`Matrix.eigenvalues_mem_Icc_multilevelBlockToeplitz` and
  `Matrix.eigenvalues_mem_Icc_submatrix_multilevelBlockToeplitz`).
* **Multilevel block-circulant matrices and DFT block diagonalization (`Matrix`)**:
  `Matrix.finBlockDiagonal`, `Matrix.multilevelBlockCirculant`, `Matrix.blockKronUnitaryDFT`,
  `Matrix.blockKronUnitaryDFT_mem_unitaryGroup`,
  `Matrix.conjTranspose_blockKronUnitaryDFT_mul_multilevelBlockCirculant_mul_blockKronUnitaryDFT`,
  `Matrix.isHermitian_multilevelBlockCirculant`, and the sharp rank-difference bound
  `Matrix.rank_multilevelBlockToeplitz_sub_multilevelBlockCirculant_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix

/-! ### 1. Matrix-Valued Fourier Coefficients and Trigonometric Polynomials -/

namespace MeasureTheory

section MatrixFourier

/-- Entrywise multivariate Fourier coefficient of a matrix-valued symbol
`f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ` at frequency `j : Fin k → ℤ` over
`MeasureTheory.symmPiBox k`. -/
def torusMatrixFourierCoeff {k r : ℕ} (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (j : Fin k → ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b ↦ torusFourierCoeff (fun θ ↦ f θ a b) j

theorem torusMatrixFourierCoeff_def {k r : ℕ} (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (j : Fin k → ℤ) :
    torusMatrixFourierCoeff f j =
      Matrix.of fun a b ↦ torusFourierCoeff (fun θ ↦ f θ a b) j := by rfl

@[simp, grind =]
theorem torusMatrixFourierCoeff_apply {k r : ℕ} (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (j : Fin k → ℤ) (a b : Fin r) :
    torusMatrixFourierCoeff f j a b = torusFourierCoeff (fun θ ↦ f θ a b) j := by rfl

@[simp]
theorem torusMatrixFourierCoeff_zero {k r : ℕ} (j : Fin k → ℤ) :
    torusMatrixFourierCoeff (0 : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) j = 0 := by
  ext a b
  rw [torusMatrixFourierCoeff_apply, Matrix.zero_apply]
  exact torusFourierCoeff_zero j

theorem torusMatrixFourierCoeff_add {k r : ℕ}
    {f g : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (symmPiBox k) volume)
    (hg : ∀ a b, IntegrableOn (fun θ ↦ g θ a b) (symmPiBox k) volume) (j : Fin k → ℤ) :
    torusMatrixFourierCoeff (f + g) j =
      torusMatrixFourierCoeff f j + torusMatrixFourierCoeff g j := by
  ext a b
  rw [torusMatrixFourierCoeff_apply, Matrix.add_apply, torusMatrixFourierCoeff_apply,
    torusMatrixFourierCoeff_apply]
  exact torusFourierCoeff_add (hf a b) (hg a b) j

@[simp]
theorem torusMatrixFourierCoeff_neg {k r : ℕ}
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) (j : Fin k → ℤ) :
    torusMatrixFourierCoeff (-f) j = -torusMatrixFourierCoeff f j := by
  ext a b
  rw [torusMatrixFourierCoeff_apply, Matrix.neg_apply, torusMatrixFourierCoeff_apply]
  exact torusFourierCoeff_neg (fun θ ↦ f θ a b) j

theorem torusMatrixFourierCoeff_sub {k r : ℕ}
    {f g : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (symmPiBox k) volume)
    (hg : ∀ a b, IntegrableOn (fun θ ↦ g θ a b) (symmPiBox k) volume) (j : Fin k → ℤ) :
    torusMatrixFourierCoeff (f - g) j =
      torusMatrixFourierCoeff f j - torusMatrixFourierCoeff g j := by
  ext a b
  rw [torusMatrixFourierCoeff_apply, Matrix.sub_apply, torusMatrixFourierCoeff_apply,
    torusMatrixFourierCoeff_apply]
  exact torusFourierCoeff_sub (hf a b) (hg a b) j

theorem torusMatrixFourierCoeff_smul {k r : ℕ} (c : ℂ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) (j : Fin k → ℤ) :
    torusMatrixFourierCoeff (c • f) j = c • torusMatrixFourierCoeff f j := by
  ext a b
  rw [torusMatrixFourierCoeff_apply, Matrix.smul_apply, smul_eq_mul, torusMatrixFourierCoeff_apply]
  exact torusFourierCoeff_smul c (fun θ ↦ f θ a b) j

theorem torusMatrixFourierCoeff_congr_ae {k r : ℕ}
    {f g : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (h : f =ᵐ[volume.restrict (symmPiBox k)] g) (j : Fin k → ℤ) :
    torusMatrixFourierCoeff f j = torusMatrixFourierCoeff g j := by
  ext a b
  exact torusFourierCoeff_congr_ae (h.mono fun θ hθ ↦ congrFun (congrFun hθ a) b) j

private lemma torusFourierCoeff_const {k : ℕ} (c : ℂ) (j : Fin k → ℤ) :
    torusFourierCoeff (fun _ : Fin k → ℝ ↦ c) j = if j = 0 then c else 0 := by
  have hpoly : IsTrigPolyDeg (fun _ : Fin k ↦ 0) (fun _ : Fin k → ℝ ↦ c) := by
    rw [isTrigPolyDeg_def]
    refine ⟨fun _ ↦ c, fun θ ↦ ?_⟩
    have hbox : boxFreqSet (fun _ : Fin k ↦ 0) = {0} := by
      ext m
      simp only [mem_boxFreqSet_iff, Nat.cast_zero, neg_zero, Finset.mem_singleton]
      constructor
      · intro hm; ext i; have hi := hm i; simp only [Pi.zero_apply]; linarith
      · rintro rfl i; simp
    rw [hbox, Finset.sum_singleton]; simp
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, torusFourierCoeff_def, Pi.zero_apply, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, mul_zero, Complex.exp_zero, mul_one, setIntegral_const,
      volume_real_symmPiBox, Complex.real_smul]
    have hpow : ((2 * Real.pi) ^ k : ℂ) ≠ 0 := by positivity
    rw [← mul_assoc]
    have hcast : (((2 * Real.pi) ^ k : ℝ) : ℂ) = ((2 * Real.pi) ^ k : ℂ) := by push_cast; rfl
    rw [hcast, inv_mul_cancel₀ hpow, one_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine hpoly.torusFourierCoeff_eq_zero ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
    have hne : j i ≠ 0 := hi
    exact ⟨i, by simp only [Nat.cast_zero, abs_pos]; exact hne⟩

theorem torusMatrixFourierCoeff_const {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (j : Fin k → ℤ) :
    torusMatrixFourierCoeff (fun _ : Fin k → ℝ ↦ A) j = if j = 0 then A else 0 := by
  ext a b
  rw [torusMatrixFourierCoeff_apply, torusFourierCoeff_const]
  split_ifs <;> simp

/-- Fourier coefficients of the pointwise conjugate transpose satisfy
`torusMatrixFourierCoeff (fun θ ↦ (f θ)ᴴ) j = (torusMatrixFourierCoeff f (-j))ᴴ`. -/
theorem torusMatrixFourierCoeff_conjTranspose {k r : ℕ}
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) (j : Fin k → ℤ) :
    torusMatrixFourierCoeff (fun θ ↦ (f θ)ᴴ) j = (torusMatrixFourierCoeff f (-j))ᴴ := by
  ext a b
  rw [torusMatrixFourierCoeff_apply, Matrix.conjTranspose_apply, torusMatrixFourierCoeff_apply,
    torusFourierCoeff_def, torusFourierCoeff_def, Complex.star_def, map_mul,
    show starRingEnd ℂ (((2 * Real.pi) ^ k : ℂ)⁻¹) = ((2 * Real.pi) ^ k : ℂ)⁻¹ by
      simp [Complex.conj_ofReal, map_ofNat], ← integral_conj]
  congr 1
  refine setIntegral_congr_fun (measurableSet_symmPiBox k) fun θ _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, map_mul]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, neg_neg, map_sum, Pi.neg_apply, Int.cast_neg,
    map_intCast, Complex.conj_ofReal, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- A matrix-valued symbol `f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ` is a trigonometric
polynomial of degree at most `deg : Fin k → ℕ` if every entry is. -/
def IsMatrixTrigPolyDeg {k r : ℕ} (deg : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ a b : Fin r, IsTrigPolyDeg deg (fun θ ↦ f θ a b)

theorem isMatrixTrigPolyDeg_def {k r : ℕ} (deg : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    IsMatrixTrigPolyDeg deg f ↔ ∀ a b : Fin r, IsTrigPolyDeg deg (fun θ ↦ f θ a b) := by rfl

theorem IsMatrixTrigPolyDeg.continuous {k r : ℕ} {deg : Fin k → ℕ}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : IsMatrixTrigPolyDeg deg f) :
    Continuous f :=
  continuous_pi fun a ↦ continuous_pi fun b ↦ (hf a b).continuous

theorem IsMatrixTrigPolyDeg.integrableOn_symmPiBox {k r : ℕ} {deg : Fin k → ℕ}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : IsMatrixTrigPolyDeg deg f) :
    ∀ a b : Fin r, IntegrableOn (fun θ ↦ f θ a b) (symmPiBox k) volume :=
  fun a b ↦ (hf a b).integrableOn_symmPiBox

theorem IsMatrixTrigPolyDeg.torusMatrixFourierCoeff_eq_zero {k r : ℕ} {deg : Fin k → ℕ}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : IsMatrixTrigPolyDeg deg f)
    {j : Fin k → ℤ} (hj : ∃ i : Fin k, (deg i : ℤ) < |j i|) :
    torusMatrixFourierCoeff f j = 0 := by
  ext a b
  simpa only [torusMatrixFourierCoeff_apply, Matrix.zero_apply] using
    (hf a b).torusFourierCoeff_eq_zero hj

theorem IsMatrixTrigPolyDeg.eq_sum_torusMatrixFourierCoeff {k r : ℕ} {deg : Fin k → ℕ}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : IsMatrixTrigPolyDeg deg f)
    (θ : Fin k → ℝ) :
    f θ = ∑ j ∈ boxFreqSet deg,
      Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) • torusMatrixFourierCoeff f j := by
  ext a b
  rw [Matrix.sum_apply, (hf a b).eq_sum_torusFourierCoeff θ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, torusMatrixFourierCoeff_apply, mul_comm]

theorem IsMatrixTrigPolyDeg.isPeriodPi2 {k r : ℕ} {deg : Fin k → ℕ}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : IsMatrixTrigPolyDeg deg f)
    (θ : Fin k → ℝ) (m : Fin k → ℤ) :
    f (fun i ↦ θ i + 2 * Real.pi * m i) = f θ := by
  ext a b
  exact (hf a b).isPeriodPi2 θ m

end MatrixFourier

end MeasureTheory

/-! ### 2. Multilevel and 1D Block-Toeplitz Matrices -/

namespace Matrix

section BlockToeplitz

private lemma ext_block_idx {k r : ℕ} (n : Fin k → ℕ)
    {A B : Matrix (Fin ((∏ i, n i) * r)) (Fin ((∏ i, n i) * r)) ℂ}
    (h : ∀ (a b : ∀ i : Fin k, Fin (n i)) (α β : Fin r),
      A (finProdFinEquiv (multiIdxEquivFin n a, α)) (finProdFinEquiv (multiIdxEquivFin n b, β)) =
      B (finProdFinEquiv (multiIdxEquivFin n a, α))
        (finProdFinEquiv (multiIdxEquivFin n b, β))) : A = B := by
  ext x y
  obtain ⟨⟨u, α⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨v, β⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective u
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective v
  exact h a b α β

/-- Multilevel block-Toeplitz matrix `T_n(f)` of dimension `((∏ i, n i) * r)` generated by a
matrix-valued symbol `f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ`. -/
def multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin ((∏ i, n i) * r)) (Fin ((∏ i, n i) * r)) ℂ :=
  (Matrix.of fun (p q : (∀ i : Fin k, Fin (n i)) × Fin r) ↦
      MeasureTheory.torusMatrixFourierCoeff f
        (fun i ↦ ((p.1 i).val : ℤ) - ((q.1 i).val : ℤ)) p.2 q.2).reindex
    (((multiIdxEquivFin n).prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv)
    (((multiIdxEquivFin n).prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv)

theorem multilevelBlockToeplitz_def {k r : ℕ} (n : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    multilevelBlockToeplitz n f =
      (Matrix.of fun (p q : (∀ i : Fin k, Fin (n i)) × Fin r) ↦
          MeasureTheory.torusMatrixFourierCoeff f
            (fun i ↦ ((p.1 i).val : ℤ) - ((q.1 i).val : ℤ)) p.2 q.2).reindex
        (((multiIdxEquivFin n).prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv)
        (((multiIdxEquivFin n).prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv) := by rfl

@[simp]
theorem multilevelBlockToeplitz_apply_equiv {k r : ℕ} (n : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (a b : ∀ i : Fin k, Fin (n i)) (α β : Fin r) :
    multilevelBlockToeplitz n f
      (finProdFinEquiv (multiIdxEquivFin n a, α))
      (finProdFinEquiv (multiIdxEquivFin n b, β)) =
      MeasureTheory.torusMatrixFourierCoeff f
        (fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) α β := by
  have he (c : ∀ i : Fin k, Fin (n i)) (γ : Fin r) :
      (((multiIdxEquivFin n).prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv) (c, γ) =
        finProdFinEquiv (multiIdxEquivFin n c, γ) := rfl
  rw [multilevelBlockToeplitz_def, ← he a α, ← he b β, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.of_apply]

/-- One-dimensional block-Toeplitz matrix of dimension `(m * r)` generated by
`f : ℝ → Matrix (Fin r) (Fin r) ℂ`. -/
def blockToeplitz1D {r : ℕ} (m : ℕ) (f : ℝ → Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin (m * r)) (Fin (m * r)) ℂ :=
  (Matrix.of fun (p q : Fin m × Fin r) ↦
      MeasureTheory.fourierCoeff1D (fun t ↦ f t p.2 q.2)
        ((p.1.val : ℤ) - (q.1.val : ℤ))).reindex finProdFinEquiv finProdFinEquiv

theorem blockToeplitz1D_def {r : ℕ} (m : ℕ) (f : ℝ → Matrix (Fin r) (Fin r) ℂ) :
    blockToeplitz1D m f =
      (Matrix.of fun (p q : Fin m × Fin r) ↦
          MeasureTheory.fourierCoeff1D (fun t ↦ f t p.2 q.2)
            ((p.1.val : ℤ) - (q.1.val : ℤ))).reindex finProdFinEquiv finProdFinEquiv := by rfl

@[simp]
theorem blockToeplitz1D_apply_finProdFinEquiv {r : ℕ} (m : ℕ)
    (f : ℝ → Matrix (Fin r) (Fin r) ℂ) (h l : Fin m) (α β : Fin r) :
    blockToeplitz1D m f (finProdFinEquiv (h, α)) (finProdFinEquiv (l, β)) =
      MeasureTheory.fourierCoeff1D (fun t ↦ f t α β) ((h.val : ℤ) - (l.val : ℤ)) := by
  simp [blockToeplitz1D_def]

private lemma multiIdxEquivFin_fin_one (n : Fin 1 → ℕ) (a : ∀ i : Fin 1, Fin (n i)) :
    (multiIdxEquivFin n a).val = (a 0).val := by
  let A : ∀ i : Fin 1, Matrix (Fin (n i)) (Fin (n i)) ℂ :=
    fun _ ↦ Matrix.of fun u _ ↦ (u.val : ℂ)
  have hk := congrFun (congrFun (kronProd_fin_one A)
    (finCongr (Fin.prod_univ_one n) (multiIdxEquivFin n a)))
    (finCongr (Fin.prod_univ_one n) (multiIdxEquivFin n a))
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    kronProd_apply_multiIdxEquivFin, Fin.prod_univ_one, A, Matrix.of_apply] at hk
  exact_mod_cast hk.symm

/-- Compatibility between `k = 1` `Matrix.multilevelBlockToeplitz` and `Matrix.blockToeplitz1D`. -/
theorem multilevelBlockToeplitz_fin_one {r : ℕ} (n : Fin 1 → ℕ)
    (f : ℝ → Matrix (Fin r) (Fin r) ℂ) :
    (multilevelBlockToeplitz n (fun θ ↦ f (θ 0))).reindex
      (finCongr (congrArg (· * r) (Fin.prod_univ_one n)))
      (finCongr (congrArg (· * r) (Fin.prod_univ_one n))) =
      blockToeplitz1D (n 0) f := by
  ext x y
  obtain ⟨⟨h, α⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨l, β⟩, rfl⟩ := finProdFinEquiv.surjective y
  let a : ∀ i : Fin 1, Fin (n i) := fun i ↦ Fin.cast (by rw [Fin.eq_zero i]) h
  let b : ∀ i : Fin 1, Fin (n i) := fun i ↦ Fin.cast (by rw [Fin.eq_zero i]) l
  have ha : (finCongr (congrArg (· * r) (Fin.prod_univ_one n))).symm (finProdFinEquiv (h, α)) =
      finProdFinEquiv (multiIdxEquivFin n a, α) := by
    apply Fin.ext
    simp [finProdFinEquiv, multiIdxEquivFin_fin_one, a]
  have hb : (finCongr (congrArg (· * r) (Fin.prod_univ_one n))).symm (finProdFinEquiv (l, β)) =
      finProdFinEquiv (multiIdxEquivFin n b, β) := by
    apply Fin.ext
    simp [finProdFinEquiv, multiIdxEquivFin_fin_one, b]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, ha, hb, multilevelBlockToeplitz_apply_equiv,
    blockToeplitz1D_apply_finProdFinEquiv, MeasureTheory.torusMatrixFourierCoeff_apply]
  have hfun : (fun θ : Fin 1 → ℝ ↦ f (θ 0) α β) =
      MeasureTheory.tensorProdFun (fun _ : Fin 1 ↦ fun t ↦ f t α β) := by
    ext θ; simp
  rw [hfun, MeasureTheory.torusFourierCoeff_tensorProdFun, Fin.prod_univ_one]
  simp [a, b]

/-- Kronecker-sum representation of `Matrix.multilevelBlockToeplitz n f` over
`MeasureTheory.boxFreqSet n`. -/
theorem multilevelBlockToeplitz_eq_sum_kronecker {k r : ℕ} (n : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    multilevelBlockToeplitz n f =
      ∑ j ∈ MeasureTheory.boxFreqSet n,
        ((kronProd fun i ↦ shiftMatrix (n i) (j i)) ⊗ₖ
          MeasureTheory.torusMatrixFourierCoeff f j).reindex finProdFinEquiv finProdFinEquiv := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [multilevelBlockToeplitz_apply_equiv, Matrix.sum_apply]
  let j₀ : Fin k → ℤ := fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)
  have hj₀ : j₀ ∈ MeasureTheory.boxFreqSet n := by
    rw [MeasureTheory.mem_boxFreqSet_iff]
    intro i; have ha := (a i).isLt; have hb := (b i).isLt; dsimp only [j₀]; omega
  rw [Finset.sum_eq_single j₀]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, kronProd_apply_multiIdxEquivFin, shiftMatrix_apply, j₀]
    simp
  · intro j _ hj
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, kronProd_apply_multiIdxEquivFin, shiftMatrix_apply]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hj)
    have hprod : ∏ l : Fin k,
        (if ((a l).val : ℤ) - ((b l).val : ℤ) = j l then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [j₀, hi])
    rw [hprod, zero_mul]
  · intro hmem; exact absurd hj₀ hmem

@[simp]
theorem multilevelBlockToeplitz_zero {k r : ℕ} (n : Fin k → ℕ) :
    multilevelBlockToeplitz n (0 : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) = 0 := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [multilevelBlockToeplitz_apply_equiv, MeasureTheory.torusMatrixFourierCoeff_zero,
    Matrix.zero_apply, Matrix.zero_apply]

theorem multilevelBlockToeplitz_add {k r : ℕ} (n : Fin k → ℕ)
    {f g : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (MeasureTheory.symmPiBox k) volume)
    (hg : ∀ a b, IntegrableOn (fun θ ↦ g θ a b) (MeasureTheory.symmPiBox k) volume) :
    multilevelBlockToeplitz n (f + g) =
      multilevelBlockToeplitz n f + multilevelBlockToeplitz n g := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [Matrix.add_apply, multilevelBlockToeplitz_apply_equiv, multilevelBlockToeplitz_apply_equiv,
    multilevelBlockToeplitz_apply_equiv, MeasureTheory.torusMatrixFourierCoeff_add hf hg,
    Matrix.add_apply]

@[simp]
theorem multilevelBlockToeplitz_neg {k r : ℕ} (n : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    multilevelBlockToeplitz n (-f) = -multilevelBlockToeplitz n f := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [Matrix.neg_apply, multilevelBlockToeplitz_apply_equiv, multilevelBlockToeplitz_apply_equiv,
    MeasureTheory.torusMatrixFourierCoeff_neg, Matrix.neg_apply]

theorem multilevelBlockToeplitz_sub {k r : ℕ} (n : Fin k → ℕ)
    {f g : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (MeasureTheory.symmPiBox k) volume)
    (hg : ∀ a b, IntegrableOn (fun θ ↦ g θ a b) (MeasureTheory.symmPiBox k) volume) :
    multilevelBlockToeplitz n (f - g) =
      multilevelBlockToeplitz n f - multilevelBlockToeplitz n g := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [Matrix.sub_apply, multilevelBlockToeplitz_apply_equiv, multilevelBlockToeplitz_apply_equiv,
    multilevelBlockToeplitz_apply_equiv, MeasureTheory.torusMatrixFourierCoeff_sub hf hg,
    Matrix.sub_apply]

theorem multilevelBlockToeplitz_smul {k r : ℕ} (n : Fin k → ℕ) (c : ℂ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    multilevelBlockToeplitz n (c • f) = c • multilevelBlockToeplitz n f := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [Matrix.smul_apply, multilevelBlockToeplitz_apply_equiv, multilevelBlockToeplitz_apply_equiv,
    MeasureTheory.torusMatrixFourierCoeff_smul, Matrix.smul_apply]

theorem multilevelBlockToeplitz_const {k r : ℕ} (n : Fin k → ℕ)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    multilevelBlockToeplitz n (fun _ : Fin k → ℝ ↦ A) =
      ((1 : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ) ⊗ₖ A).reindex
        finProdFinEquiv finProdFinEquiv := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [multilevelBlockToeplitz_apply_equiv, MeasureTheory.torusMatrixFourierCoeff_const,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have heq : (fun i : Fin k ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) = 0 ↔
      multiIdxEquivFin n a = multiIdxEquivFin n b := by
    rw [(multiIdxEquivFin n).injective.eq_iff]
    constructor
    · intro h; ext i; have hi := congrFun h i; dsimp only [Pi.zero_apply] at hi; omega
    · rintro rfl; ext i; simp
  by_cases h : multiIdxEquivFin n a = multiIdxEquivFin n b
  · rw [heq.mpr h]; simp [h]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (heq.mp h') h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    simp

theorem multilevelBlockToeplitz_one {k r : ℕ} (n : Fin k → ℕ) :
    multilevelBlockToeplitz n (fun _ : Fin k → ℝ ↦ (1 : Matrix (Fin r) (Fin r) ℂ)) = 1 := by
  rw [multilevelBlockToeplitz_const, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

theorem multilevelBlockToeplitz_congr_ae {k r : ℕ} (n : Fin k → ℕ)
    {f g : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (h : f =ᵐ[volume.restrict (MeasureTheory.symmPiBox k)] g) :
    multilevelBlockToeplitz n f = multilevelBlockToeplitz n g := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [multilevelBlockToeplitz_apply_equiv, multilevelBlockToeplitz_apply_equiv,
    MeasureTheory.torusMatrixFourierCoeff_congr_ae h]

/-- Conjugate transpose of `Matrix.multilevelBlockToeplitz n f`. -/
theorem conjTranspose_multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    (multilevelBlockToeplitz n f)ᴴ = multilevelBlockToeplitz n (fun θ ↦ (f θ)ᴴ) := by
  refine ext_block_idx n fun a b α β ↦ ?_
  rw [Matrix.conjTranspose_apply, multilevelBlockToeplitz_apply_equiv,
    multilevelBlockToeplitz_apply_equiv, MeasureTheory.torusMatrixFourierCoeff_conjTranspose,
    Matrix.conjTranspose_apply]
  congr 2; ext i; simp

end BlockToeplitz

/-! ### 3. Quadratic Form, Hermiticity, Positivity, Loewner Monotonicity, and Localization -/

section PositivityAndLocalization

/-- Vector-valued trigonometric polynomial associated with a coefficient vector
`x : Fin ((∏ i, n i) * r) → ℂ`:
`θ ↦ fun α ↦ ∑ m, x (finProdFinEquiv (multiIdxEquivFin n m, α)) * exp (i ⟨m, θ⟩)`. -/
def blockTrigPolyVec {k r : ℕ} (n : Fin k → ℕ) (x : Fin ((∏ i, n i) * r) → ℂ)
    (θ : Fin k → ℝ) : Fin r → ℂ :=
  fun α ↦ ∑ m : ∀ i : Fin k, Fin (n i),
    x (finProdFinEquiv (multiIdxEquivFin n m, α)) *
      Complex.exp (Complex.I * ∑ i : Fin k, ((m i).val : ℂ) * θ i)

theorem blockTrigPolyVec_def {k r : ℕ} (n : Fin k → ℕ) (x : Fin ((∏ i, n i) * r) → ℂ) :
    blockTrigPolyVec n x = fun θ α ↦ ∑ m : ∀ i : Fin k, Fin (n i),
      x (finProdFinEquiv (multiIdxEquivFin n m, α)) *
        Complex.exp (Complex.I * ∑ i : Fin k, ((m i).val : ℂ) * θ i) := by rfl

@[simp, grind =]
theorem blockTrigPolyVec_apply {k r : ℕ} (n : Fin k → ℕ) (x : Fin ((∏ i, n i) * r) → ℂ)
    (θ : Fin k → ℝ) (α : Fin r) :
    blockTrigPolyVec n x θ α = ∑ m : ∀ i : Fin k, Fin (n i),
      x (finProdFinEquiv (multiIdxEquivFin n m, α)) *
        Complex.exp (Complex.I * ∑ i : Fin k, ((m i).val : ℂ) * θ i) := by rfl

/-- Quadratic form identity for `Matrix.multilevelBlockToeplitz n f`. -/
theorem dotProduct_star_multilevelBlockToeplitz_mulVec {k r : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (MeasureTheory.symmPiBox k) volume)
    (x : Fin ((∏ i, n i) * r) → ℂ) :
    dotProduct (star x) (multilevelBlockToeplitz n f *ᵥ x) =
      ((2 * Real.pi) ^ k : ℂ)⁻¹ *
        ∫ θ in MeasureTheory.symmPiBox k,
          dotProduct (star (blockTrigPolyVec n x θ)) (f θ *ᵥ blockTrigPolyVec n x θ) := by
  let e : ((∀ i : Fin k, Fin (n i)) × Fin r) ≃ Fin ((∏ i, n i) * r) :=
    ((multiIdxEquivFin n).prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv
  let c : ((∀ i : Fin k, Fin (n i)) × Fin r) → ℂ := fun p ↦ x (e p)
  have heq_double :
      dotProduct (star x) (multilevelBlockToeplitz n f *ᵥ x) =
        ∑ p : ((∀ i : Fin k, Fin (n i)) × Fin r) × ((∀ i : Fin k, Fin (n i)) × Fin r),
          ((2 * Real.pi) ^ k : ℂ)⁻¹ *
            ∫ θ in MeasureTheory.symmPiBox k,
              f θ p.1.2 p.2.2 * (star (c p.1) * c p.2 *
                Complex.exp (-Complex.I * ∑ i : Fin k,
                  (((p.1.1 i).val : ℤ) - ((p.2.1 i).val : ℤ) : ℂ) * θ i)) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hep : e p = finProdFinEquiv (multiIdxEquivFin n p.1, p.2) := rfl
    have heq' : e q = finProdFinEquiv (multiIdxEquivFin n q.1, q.2) := rfl
    rw [hep, heq', multilevelBlockToeplitz_apply_equiv, MeasureTheory.torusMatrixFourierCoeff_apply,
      MeasureTheory.torusFourierCoeff_def]
    set Ipq := ∫ θ in MeasureTheory.symmPiBox k, f θ p.2 q.2 *
      Complex.exp (-Complex.I * ∑ i : Fin k,
        ((((p.1 i).val : ℤ) - ((q.1 i).val : ℤ) : ℤ) : ℂ) * θ i)
    have hpull : star (x (finProdFinEquiv (multiIdxEquivFin n p.1, p.2))) *
        ((((2 * Real.pi) ^ k : ℂ)⁻¹ * Ipq) *
          x (finProdFinEquiv (multiIdxEquivFin n q.1, q.2))) =
        ((2 * Real.pi) ^ k : ℂ)⁻¹ * ((star (c p) * c q) * Ipq) := by
      dsimp only [c]; rw [hep, heq']; ring
    rw [hpull, ← integral_const_mul (star (c p) * c q)]
    congr 1
    refine setIntegral_congr_fun (MeasureTheory.measurableSet_symmPiBox k) fun θ _ ↦ ?_
    rw [mul_left_comm (star (c p) * c q) (f θ p.2 q.2)]
    congr 3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have hint_pair (p : ((∀ i : Fin k, Fin (n i)) × Fin r) × ((∀ i : Fin k, Fin (n i)) × Fin r)) :
      IntegrableOn (fun θ ↦ f θ p.1.2 p.2.2 * (star (c p.1) * c p.2 *
        Complex.exp (-Complex.I * ∑ i : Fin k,
          (((p.1.1 i).val : ℤ) - ((p.2.1 i).val : ℤ) : ℂ) * θ i)))
        (MeasureTheory.symmPiBox k) volume := by
    refine ((hf p.1.2 p.2.2).norm.const_mul ‖star (c p.1) * c p.2‖).mono' ?_
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    · refine (hf p.1.2 p.2.2).aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      exact continuous_const.mul (Complex.continuous_exp.comp <| continuous_const.mul <|
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul (Complex.continuous_ofReal.comp (@continuous_apply (Fin k) _ _ i)))
    · have harg : -Complex.I * ∑ i : Fin k,
          (((p.1.1 i).val : ℤ) - ((p.2.1 i).val : ℤ) : ℂ) * θ i =
          ((-(∑ i : Fin k, ((((p.1.1 i).val : ℤ) - ((p.2.1 i).val : ℤ) : ℤ) : ℝ) *
            θ i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  rw [heq_double, ← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum Finset.univ fun p _ ↦ hint_pair p]
  refine setIntegral_congr_fun (MeasureTheory.measurableSet_symmPiBox k) fun θ _ ↦ ?_
  let ea : (∀ i : Fin k, Fin (n i)) → ℂ := fun m ↦
    Complex.exp (Complex.I * ∑ i : Fin k, ((m i).val : ℂ) * θ i)
  have hstar_ea (m : ∀ i : Fin k, Fin (n i)) :
      star (ea m) = Complex.exp (-Complex.I * ∑ i : Fin k, ((m i).val : ℂ) * θ i) := by
    dsimp only [ea]
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, map_sum, map_natCast, Complex.conj_ofReal]
  have hexp_mul (a b : ∀ i : Fin k, Fin (n i)) :
      star (ea a) * ea b =
        Complex.exp (-Complex.I * ∑ i : Fin k, (((a i).val : ℤ) - ((b i).val : ℤ) : ℂ) * θ i) := by
    rw [hstar_ea]
    dsimp only [ea]
    rw [← Complex.exp_add]; congr 1
    push_cast; simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs :
      dotProduct (star (blockTrigPolyVec n x θ)) (f θ *ᵥ blockTrigPolyVec n x θ) =
        ∑ α : Fin r, ∑ a : ∀ i : Fin k, Fin (n i), ∑ β : Fin r, ∑ b : ∀ i : Fin k, Fin (n i),
          star (c (a, α)) * star (ea a) * (f θ α β * (c (b, β) * ea b)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, blockTrigPolyVec_apply, star_sum,
      star_mul']
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [ea, Finset.mul_sum]; rfl
  rw [hrhs, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← hexp_mul]; ring

/-- If `f θ` is Hermitian almost everywhere on `MeasureTheory.symmPiBox k`, then
`Matrix.multilevelBlockToeplitz n f` is Hermitian. -/
theorem isHermitian_multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)), (f θ).IsHermitian) :
    (multilevelBlockToeplitz n f).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_multilevelBlockToeplitz]
  exact multilevelBlockToeplitz_congr_ae n (hf.mono fun θ hθ ↦ hθ.eq)

/-- If `f` is entrywise integrable and `f θ` is positive semidefinite almost everywhere on
`MeasureTheory.symmPiBox k`, then `Matrix.multilevelBlockToeplitz n f` is positive semidefinite. -/
theorem posSemidef_multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf_int : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (MeasureTheory.symmPiBox k) volume)
    (hf_psd : ∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)), (f θ).PosSemidef) :
    (multilevelBlockToeplitz n f).PosSemidef := by
  have hHerm : (multilevelBlockToeplitz n f).IsHermitian :=
    isHermitian_multilevelBlockToeplitz n (hf_psd.mono fun _ h ↦ h.isHermitian)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x ↦ ?_⟩
  rw [dotProduct_star_multilevelBlockToeplitz_mulVec n hf_int x]
  have hquad_nonneg : ∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)),
      0 ≤ dotProduct (star (blockTrigPolyVec n x θ)) (f θ *ᵥ blockTrigPolyVec n x θ) :=
    hf_psd.mono fun θ hθ ↦ hθ.dotProduct_mulVec_nonneg (blockTrigPolyVec n x θ)
  have hquad_ae_real :
      (fun θ ↦ dotProduct (star (blockTrigPolyVec n x θ)) (f θ *ᵥ blockTrigPolyVec n x θ)) =ᵐ[
          volume.restrict (MeasureTheory.symmPiBox k)]
        fun θ ↦ ((dotProduct (star (blockTrigPolyVec n x θ))
          (f θ *ᵥ blockTrigPolyVec n x θ)).re : ℂ) := by
    filter_upwards [hquad_nonneg] with θ hθ
    exact Complex.ext (by simp) (by simp [(Complex.nonneg_iff.mp hθ).2])
  have hre_nonneg : 0 ≤ᵐ[volume.restrict (MeasureTheory.symmPiBox k)]
      fun θ ↦ (dotProduct (star (blockTrigPolyVec n x θ)) (f θ *ᵥ blockTrigPolyVec n x θ)).re :=
    hquad_nonneg.mono fun _ hθ ↦ (Complex.nonneg_iff.mp hθ).1
  rw [integral_congr_ae hquad_ae_real, integral_complex_ofReal]
  have hcast : ((2 * Real.pi) ^ k : ℂ)⁻¹ *
      ((∫ θ in MeasureTheory.symmPiBox k,
        (dotProduct (star (blockTrigPolyVec n x θ)) (f θ *ᵥ blockTrigPolyVec n x θ)).re : ℝ) :
        ℂ) =
      ((((2 * Real.pi) ^ k : ℝ)⁻¹ *
        ∫ θ in MeasureTheory.symmPiBox k,
          (dotProduct (star (blockTrigPolyVec n x θ)) (f θ *ᵥ blockTrigPolyVec n x θ)).re : ℝ) :
        ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.zero_le_real]
  exact mul_nonneg (by positivity) (integral_nonneg_of_ae hre_nonneg)

/-- Loewner monotonicity of `Matrix.multilevelBlockToeplitz`: if `f₁ - f₂` is positive semidefinite
almost everywhere on `MeasureTheory.symmPiBox k`, then `T_n(f₁) - T_n(f₂)` is positive
semidefinite. -/
theorem loewner_le_multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    {f₁ f₂ : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf₁ : ∀ a b, IntegrableOn (fun θ ↦ f₁ θ a b) (MeasureTheory.symmPiBox k) volume)
    (hf₂ : ∀ a b, IntegrableOn (fun θ ↦ f₂ θ a b) (MeasureTheory.symmPiBox k) volume)
    (hle : ∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)), (f₁ θ - f₂ θ).PosSemidef) :
    (multilevelBlockToeplitz n f₁ - multilevelBlockToeplitz n f₂).PosSemidef := by
  rw [← multilevelBlockToeplitz_sub n hf₁ hf₂]
  exact posSemidef_multilevelBlockToeplitz n (fun a b ↦ (hf₁ a b).sub (hf₂ a b)) hle

private lemma eigenvalues_mem_Icc_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {m M : ℝ}
    (hlow : (A - (m : ℂ) • 1).PosSemidef) (hhigh : ((M : ℂ) • 1 - A).PosSemidef)
    (i : ι) : hA.eigenvalues i ∈ Set.Icc m M := by
  let v : ι → ℂ := ⇑(hA.eigenvectorBasis i)
  have hnorm : dotProduct (star v) v = 1 := by
    have hinner := hA.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at hinner
    have hsq : ∑ j : ι, ‖v j‖ ^ 2 = 1 := by
      have hnonneg : 0 ≤ ∑ j : ι, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 := congrArg (· ^ 2) hinner
      rw [Real.sq_sqrt hnonneg, one_pow] at h2
      exact h2
    have hdot : dotProduct (star v) v = ((∑ j : ι, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Complex.mul_conj']
    rw [hdot, hsq, Complex.ofReal_one]
  have heig : hA.eigenvalues i = (dotProduct (star v) (A *ᵥ v)).re := by
    simpa [v] using hA.eigenvalues_eq i
  constructor
  · have hre : 0 ≤ (dotProduct (star v) ((A - (m : ℂ) • 1) *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hlow.dotProduct_mulVec_nonneg v)).1
    have hexpand : dotProduct (star v) ((A - (m : ℂ) • 1) *ᵥ v) =
        dotProduct (star v) (A *ᵥ v) - (m : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    rw [hexpand, Complex.sub_re, Complex.ofReal_re, ← heig] at hre
    linarith
  · have hre : 0 ≤ (dotProduct (star v) (((M : ℂ) • 1 - A) *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hhigh.dotProduct_mulVec_nonneg v)).1
    have hexpand : dotProduct (star v) (((M : ℂ) • 1 - A) *ᵥ v) =
        (M : ℂ) - dotProduct (star v) (A *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    rw [hexpand, Complex.sub_re, Complex.ofReal_re, ← heig] at hre
    linarith

private lemma loewner_bounds_multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} {m M : ℝ}
    (hf_int : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (MeasureTheory.symmPiBox k) volume)
    (hbound : ∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)),
      (f θ).IsHermitian ∧ (f θ - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - f θ).PosSemidef) :
    (multilevelBlockToeplitz n f - (m : ℂ) • 1).PosSemidef ∧
      ((M : ℂ) • 1 - multilevelBlockToeplitz n f).PosSemidef := by
  have hint_const (c : ℂ) :
      ∀ a b : Fin r, IntegrableOn (fun _ : Fin k → ℝ ↦ ((c • (1 : Matrix (Fin r) (Fin r) ℂ)) a b))
        (MeasureTheory.symmPiBox k) volume :=
    fun _ _ ↦ integrableOn_const (hs := (MeasureTheory.symmPiBox_pos_ne_top k).2)
  have hconst (c : ℂ) :
      multilevelBlockToeplitz n (fun _ ↦ ((c • (1 : Matrix (Fin r) (Fin r) ℂ)))) = c • 1 := by
    have : (fun _ : Fin k → ℝ ↦ c • (1 : Matrix (Fin r) (Fin r) ℂ)) =
        c • (fun _ : Fin k → ℝ ↦ (1 : Matrix (Fin r) (Fin r) ℂ)) := rfl
    rw [this, multilevelBlockToeplitz_smul, multilevelBlockToeplitz_one]
  refine ⟨?_, ?_⟩
  · rw [← hconst (m : ℂ)]
    exact loewner_le_multilevelBlockToeplitz n hf_int (hint_const (m : ℂ))
      (hbound.mono fun _ h ↦ h.2.1)
  · rw [← hconst (M : ℂ)]
    exact loewner_le_multilevelBlockToeplitz n (hint_const (M : ℂ)) hf_int
      (hbound.mono fun _ h ↦ h.2.2)

/-- **Eigenvalue convex-hull localization (Serra-Capizzano)**: if `f` is entrywise integrable and
`m • 1 ≤ f(θ) ≤ M • 1` in the Loewner order almost everywhere on `MeasureTheory.symmPiBox k`,
then every eigenvalue of `Matrix.multilevelBlockToeplitz n f` lies in `[m, M]`. -/
theorem eigenvalues_mem_Icc_multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} {m M : ℝ}
    (hf_int : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (MeasureTheory.symmPiBox k) volume)
    (hbound : ∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)),
      (f θ).IsHermitian ∧ (f θ - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - f θ).PosSemidef)
    (i : Fin ((∏ i, n i) * r)) :
    (isHermitian_multilevelBlockToeplitz n (hbound.mono fun _ h ↦ h.1)).eigenvalues i ∈
      Set.Icc m M := by
  obtain ⟨hlow, hhigh⟩ := loewner_bounds_multilevelBlockToeplitz n hf_int hbound
  exact eigenvalues_mem_Icc_of_posSemidef _ hlow hhigh i

/-- **Principal submatrix eigenvalue localization**: under the same Loewner bounds
`m • 1 ≤ f(θ) ≤ M • 1` a.e. on `MeasureTheory.symmPiBox k`, every eigenvalue of every principal
submatrix `(Matrix.multilevelBlockToeplitz n f).submatrix e e` (for injective `e`) lies in
`[m, M]`. -/
theorem eigenvalues_mem_Icc_submatrix_multilevelBlockToeplitz {k r : ℕ} (n : Fin k → ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Fin ((∏ i, n i) * r)) (he : Function.Injective e)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} {m M : ℝ}
    (hf_int : ∀ a b, IntegrableOn (fun θ ↦ f θ a b) (MeasureTheory.symmPiBox k) volume)
    (hbound : ∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)),
      (f θ).IsHermitian ∧ (f θ - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - f θ).PosSemidef)
    (i : ι) :
    ((isHermitian_multilevelBlockToeplitz n (hbound.mono fun _ h ↦ h.1)).submatrix e).eigenvalues
      i ∈ Set.Icc m M := by
  obtain ⟨hlow, hhigh⟩ := loewner_bounds_multilevelBlockToeplitz n hf_int hbound
  have hlow_sub : ((multilevelBlockToeplitz n f).submatrix e e - (m : ℂ) • 1).PosSemidef := by
    have heq : (multilevelBlockToeplitz n f - (m : ℂ) • 1).submatrix e e =
        (multilevelBlockToeplitz n f).submatrix e e - (m : ℂ) • 1 := by
      ext a b; simp [Matrix.one_apply, he.eq_iff]
    rw [← heq]
    exact hlow.submatrix e
  have hhigh_sub : ((M : ℂ) • 1 - (multilevelBlockToeplitz n f).submatrix e e).PosSemidef := by
    have heq : ((M : ℂ) • 1 - multilevelBlockToeplitz n f).submatrix e e =
        (M : ℂ) • 1 - (multilevelBlockToeplitz n f).submatrix e e := by
      ext a b; simp [Matrix.one_apply, he.eq_iff]
    rw [← heq]
    exact hhigh.submatrix e
  exact eigenvalues_mem_Icc_of_posSemidef _ hlow_sub hhigh_sub i

end PositivityAndLocalization

/-! ### 4. Multilevel Block-Circulant Matrices, Block-DFT Diagonalization, and Rank Bound -/

section BlockCirculant

/-- Uniform `d`-block diagonal matrix of size `(d * r) × (d * r)` with `r × r` diagonal blocks
`B 0, …, B (d - 1)`, indexed via `finProdFinEquiv : Fin d × Fin r ≃ Fin (d * r)`. -/
def finBlockDiagonal {R : Type*} [Zero R] {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) R) : Matrix (Fin (d * r)) (Fin (d * r)) R :=
  (Matrix.of fun (p q : Fin d × Fin r) ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0).reindex
    finProdFinEquiv finProdFinEquiv

theorem finBlockDiagonal_def {R : Type*} [Zero R] {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) R) :
    finBlockDiagonal B =
      (Matrix.of fun (p q : Fin d × Fin r) ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0).reindex
        finProdFinEquiv finProdFinEquiv := by rfl

@[simp]
theorem finBlockDiagonal_apply_finProdFinEquiv {R : Type*} [Zero R] {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) R) (x y : Fin d) (α β : Fin r) :
    finBlockDiagonal B (finProdFinEquiv (x, α)) (finProdFinEquiv (y, β)) =
      if x = y then B x α β else 0 := by
  simp [finBlockDiagonal_def]

theorem finBlockDiagonal_eq_blockDiagonal {R : Type*} [Zero R] {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) R) :
    finBlockDiagonal B =
      (Matrix.blockDiagonal B).reindex
        ((Equiv.prodComm (Fin r) (Fin d)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin r) (Fin d)).trans finProdFinEquiv) := by
  ext p q
  obtain ⟨⟨x, α⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective q
  have he (z : Fin d) (γ : Fin r) :
      ((Equiv.prodComm (Fin r) (Fin d)).trans finProdFinEquiv) (γ, z) =
        finProdFinEquiv (z, γ) := rfl
  rw [finBlockDiagonal_apply_finProdFinEquiv, ← he x α, ← he y β, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply]

theorem conjTranspose_finBlockDiagonal {R : Type*} [AddMonoid R] [StarAddMonoid R] {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) R) :
    (finBlockDiagonal B)ᴴ = finBlockDiagonal (fun x ↦ (B x)ᴴ) := by
  ext p q
  obtain ⟨⟨x, α⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.conjTranspose_apply, finBlockDiagonal_apply_finProdFinEquiv,
    finBlockDiagonal_apply_finProdFinEquiv]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

theorem isHermitian_finBlockDiagonal_iff {R : Type*} [AddMonoid R] [StarAddMonoid R] {d r : ℕ}
    (B : Fin d → Matrix (Fin r) (Fin r) R) :
    (finBlockDiagonal B).IsHermitian ↔ ∀ x : Fin d, (B x).IsHermitian := by
  constructor
  · intro h x
    ext α β
    have hent := congrFun (congrFun h.eq (finProdFinEquiv (x, α))) (finProdFinEquiv (x, β))
    simpa [conjTranspose_finBlockDiagonal] using hent
  · intro h
    rw [Matrix.IsHermitian, conjTranspose_finBlockDiagonal]
    congr 1
    exact funext fun x ↦ (h x).eq

/-- Multilevel block-circulant matrix of degree `deg` associated with matrix-valued symbol `f`. -/
def multilevelBlockCirculant {k r : ℕ} (n deg : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin ((∏ i, n i) * r)) (Fin ((∏ i, n i) * r)) ℂ :=
  ∑ j ∈ MeasureTheory.boxFreqSet deg,
    ((kronProd fun i ↦ cyclicShift1D (n i) (j i)) ⊗ₖ
      MeasureTheory.torusMatrixFourierCoeff f j).reindex finProdFinEquiv finProdFinEquiv

theorem multilevelBlockCirculant_def {k r : ℕ} (n deg : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ) :
    multilevelBlockCirculant n deg f =
      ∑ j ∈ MeasureTheory.boxFreqSet deg,
        ((kronProd fun i ↦ cyclicShift1D (n i) (j i)) ⊗ₖ
          MeasureTheory.torusMatrixFourierCoeff f j).reindex
            finProdFinEquiv finProdFinEquiv := by rfl

theorem multilevelBlockCirculant_apply_finProdFinEquiv {k r : ℕ} (n deg : Fin k → ℕ)
    (f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (x y : Fin (∏ i, n i)) (α β : Fin r) :
    multilevelBlockCirculant n deg f (finProdFinEquiv (x, α)) (finProdFinEquiv (y, β)) =
      multilevelCirculant n deg (fun θ ↦ f θ α β) x y := by
  rw [multilevelBlockCirculant_def, multilevelCirculant_def, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, MeasureTheory.torusMatrixFourierCoeff_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-- Block multilevel unitary discrete Fourier transform `F_n ⊗ I_r` reindexed onto
`Fin ((∏ i, n i) * r)`. -/
def blockKronUnitaryDFT {k : ℕ} (n : Fin k → ℕ) (r : ℕ) :
    Matrix (Fin ((∏ i, n i) * r)) (Fin ((∏ i, n i) * r)) ℂ :=
  (kronUnitaryDFT n ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)).reindex finProdFinEquiv finProdFinEquiv

theorem blockKronUnitaryDFT_def {k : ℕ} (n : Fin k → ℕ) (r : ℕ) :
    blockKronUnitaryDFT n r =
      (kronUnitaryDFT n ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)).reindex
        finProdFinEquiv finProdFinEquiv := by rfl

/-- When every dimension `n i` is positive, `Matrix.blockKronUnitaryDFT n r` is unitary. -/
theorem blockKronUnitaryDFT_mem_unitaryGroup {k : ℕ} {n : Fin k → ℕ} (r : ℕ)
    (hn : ∀ i, 0 < n i) :
    blockKronUnitaryDFT n r ∈ Matrix.unitaryGroup (Fin ((∏ i, n i) * r)) ℂ := by
  have hU : kronUnitaryDFT n * (kronUnitaryDFT n)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem (kronUnitaryDFT_mem_unitaryGroup hn)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockKronUnitaryDFT_def]
  have hconj :
      ((kronUnitaryDFT n ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)).reindex
          finProdFinEquiv finProdFinEquiv)ᴴ =
        ((kronUnitaryDFT n)ᴴ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)).reindex
          finProdFinEquiv finProdFinEquiv := by
    ext p q
    obtain ⟨⟨x, α⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.one_apply, star_mul']
    by_cases hαβ : α = β
    · subst hαβ; simp
    · simp [hαβ, Ne.symm hαβ]
  rw [hconj, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
    ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- **Block-circulant diagonalization theorem**: for positive dimensions `n` and a matrix
trigonometric polynomial `f` of degree at most `deg`, conjugating
`Matrix.multilevelBlockCirculant n deg f` by `Matrix.blockKronUnitaryDFT n r` produces the block
diagonal matrix of symbol evaluations `f (torusGridPt n a)` on the uniform grid. -/
theorem conjTranspose_blockKronUnitaryDFT_mul_multilevelBlockCirculant_mul_blockKronUnitaryDFT
    {k r : ℕ} {n deg : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : MeasureTheory.IsMatrixTrigPolyDeg deg f) :
    (blockKronUnitaryDFT n r)ᴴ * multilevelBlockCirculant n deg f * blockKronUnitaryDFT n r =
      finBlockDiagonal (fun x : Fin (∏ i, n i) ↦
        f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x))) := by
  ext p q
  obtain ⟨⟨x, α⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [finBlockDiagonal_apply_finProdFinEquiv]
  have hdiag :=
    conjTranspose_kronUnitaryDFT_mul_multilevelCirculant_mul_kronUnitaryDFT hn (hf α β)
  have hent := congrFun (congrFun hdiag x) y
  rw [Matrix.diagonal_apply] at hent
  rw [← hent]
  have hleft :
      ((blockKronUnitaryDFT n r)ᴴ * multilevelBlockCirculant n deg f * blockKronUnitaryDFT n r)
        (finProdFinEquiv (x, α)) (finProdFinEquiv (y, β)) =
      ∑ z : Fin (∏ i, n i), ∑ w : Fin (∏ i, n i),
        (kronUnitaryDFT n)ᴴ x z *
          multilevelCirculant n deg (fun θ ↦ f θ α β) z w * kronUnitaryDFT n w y := by
    simp only [Matrix.mul_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hinner (w : Fin (∏ i, n i)) (γ : Fin r) :
        blockKronUnitaryDFT n r (finProdFinEquiv (w, γ)) (finProdFinEquiv (y, β)) =
          if γ = β then kronUnitaryDFT n w y else 0 := by
      simp [blockKronUnitaryDFT_def, Matrix.one_apply]
    simp_rw [hinner]
    have hcollapse :
        ∀ w : Fin (∏ i, n i),
          (∑ γ : Fin r,
            (∑ s : Fin ((∏ i, n i) * r),
              (blockKronUnitaryDFT n r)ᴴ (finProdFinEquiv (x, α)) s *
                multilevelBlockCirculant n deg f s (finProdFinEquiv (w, γ))) *
              if γ = β then kronUnitaryDFT n w y else 0) =
          (∑ s : Fin ((∏ i, n i) * r),
            (blockKronUnitaryDFT n r)ᴴ (finProdFinEquiv (x, α)) s *
              multilevelBlockCirculant n deg f s (finProdFinEquiv (w, β))) *
            kronUnitaryDFT n w y := by
      intro w
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ; simp [hγ]
      · intro hmem; exact absurd (Finset.mem_univ β) hmem
    simp_rw [hcollapse]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hstar (δ : Fin r) :
        (blockKronUnitaryDFT n r)ᴴ (finProdFinEquiv (x, α)) (finProdFinEquiv (z, δ)) =
          if α = δ then (kronUnitaryDFT n)ᴴ x z else 0 := by
      rw [Matrix.conjTranspose_apply, blockKronUnitaryDFT_def, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
      by_cases hαδ : α = δ
      · subst hαδ; simp [Matrix.conjTranspose_apply]
      · simp [hαδ, Ne.symm hαδ]
    simp_rw [hstar]
    rw [Finset.sum_eq_single α]
    · simp [multilevelBlockCirculant_apply_finProdFinEquiv]
    · intro δ _ hδ; simp [Ne.symm hδ]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  rw [hleft]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A Hermitian-valued trigonometric polynomial of degree `deg` generates a Hermitian
`Matrix.multilevelBlockCirculant`. -/
theorem isHermitian_multilevelBlockCirculant {k r : ℕ} {n deg : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : MeasureTheory.IsMatrixTrigPolyDeg deg f)
    (hf_herm : ∀ θ : Fin k → ℝ, (f θ).IsHermitian) :
    (multilevelBlockCirculant n deg f).IsHermitian := by
  let U := blockKronUnitaryDFT n r
  have hU := blockKronUnitaryDFT_mem_unitaryGroup r hn
  let D := finBlockDiagonal (fun x : Fin (∏ i, n i) ↦
    f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x)))
  have hD : D.IsHermitian := (isHermitian_finBlockDiagonal_iff _).mpr fun x ↦ hf_herm _
  have hC : multilevelBlockCirculant n deg f = U * D * Uᴴ := by
    have hconj :=
      conjTranspose_blockKronUnitaryDFT_mul_multilevelBlockCirculant_mul_blockKronUnitaryDFT
        hn hf
    have h1 : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
    calc multilevelBlockCirculant n deg f
        = (U * Uᴴ) * multilevelBlockCirculant n deg f * (U * Uᴴ) := by
          rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * multilevelBlockCirculant n deg f * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hconj]
  rw [hC, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]

private lemma cyclicShift1D_eq_shiftMatrix_of_interior {m d : ℕ} {j : ℤ}
    (hj : |j| ≤ (d : ℤ)) {a b : Fin m} (ha1 : d ≤ a.val) (ha2 : a.val + d < m) :
    cyclicShift1D m j a b = shiftMatrix m j a b := by
  rw [cyclicShift1D_apply, shiftMatrix_apply]
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hj_lo : -(d : ℤ) ≤ j := (abs_le.mp hj).1
  have hj_hi : j ≤ (d : ℤ) := (abs_le.mp hj).2
  have hiff : ((a.val : ℤ) - (b.val : ℤ)) % (m : ℤ) = j % (m : ℤ) ↔
      (a.val : ℤ) - (b.val : ℤ) = j := by
    constructor
    · intro hmod
      obtain ⟨q, hq⟩ : (m : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) - j := Int.ModEq.dvd hmod.symm
      have hlo : -(m : ℤ) < (a.val : ℤ) - (b.val : ℤ) - j := by omega
      have hhi : (a.val : ℤ) - (b.val : ℤ) - j < (m : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    · intro heq; rw [heq]
  by_cases h : (a.val : ℤ) - (b.val : ℤ) = j
  · simp [h]
  · simp [h, mt hiff.mp h]

private lemma card_filter_bad_coord_block {m d : ℕ} :
    (Finset.univ.filter fun u : Fin m ↦ u.val < d ∨ m ≤ u.val + d).card ≤ 2 * d := by
  have hunion : (Finset.univ.filter fun u : Fin m ↦ u.val < d ∨ m ≤ u.val + d) ⊆
      (Finset.univ.filter fun u : Fin m ↦ u.val < d) ∪
        (Finset.univ.filter fun u : Fin m ↦ m ≤ u.val + d) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hcard1 : (Finset.univ.filter fun u : Fin m ↦ u.val < d).card ≤ d := by
    have hinj : ∀ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < d),
        u.val ∈ Finset.range d :=
      fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    calc (Finset.univ.filter fun u : Fin m ↦ u.val < d).card
        ≤ (Finset.range d).card :=
          Finset.card_le_card_of_injOn Fin.val hinj (fun _ _ _ _ h ↦ Fin.ext h)
      _ = d := Finset.card_range d
  have hcard2 : (Finset.univ.filter fun u : Fin m ↦ m ≤ u.val + d).card ≤ d := by
    have hinj : ∀ u ∈ Finset.univ.filter (fun u : Fin m ↦ m ≤ u.val + d),
        m - 1 - u.val ∈ Finset.range d := by
      intro u hu
      have hmem := (Finset.mem_filter.mp hu).2
      have hu_lt := u.isLt
      exact Finset.mem_range.mpr (by omega)
    calc (Finset.univ.filter fun u : Fin m ↦ m ≤ u.val + d).card
        ≤ (Finset.range d).card :=
          Finset.card_le_card_of_injOn (fun u ↦ m - 1 - u.val) hinj
            (fun u₁ _ u₂ _ h ↦ by
              dsimp only at h
              have h1 := u₁.isLt; have h2 := u₂.isLt
              exact Fin.ext (by omega))
      _ = d := Finset.card_range d
  exact (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Rank difference bound**: for positive dimensions `n` and a matrix trigonometric polynomial
`f` of degree at most `deg`,
`rank (multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f)` is bounded by
`r * (∑ i, 2 * deg i / n i) * (∏ i, n i)`. -/
theorem rank_multilevelBlockToeplitz_sub_multilevelBlockCirculant_le {k r : ℕ}
    {n deg : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : MeasureTheory.IsMatrixTrigPolyDeg deg f) :
    ((multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f).rank : ℝ) ≤
      (r : ℝ) * (∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ) := by
  have htoe_eq : multilevelBlockToeplitz n f = ∑ j ∈ MeasureTheory.boxFreqSet deg,
      ((kronProd fun i ↦ shiftMatrix (n i) (j i)) ⊗ₖ
        MeasureTheory.torusMatrixFourierCoeff f j).reindex finProdFinEquiv finProdFinEquiv := by
    refine ext_block_idx n fun a b α β ↦ ?_
    rw [multilevelBlockToeplitz_apply_equiv, Matrix.sum_apply]
    let j₀ : Fin k → ℤ := fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)
    by_cases hj₀ : j₀ ∈ MeasureTheory.boxFreqSet deg
    · rw [Finset.sum_eq_single j₀]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply, kronProd_apply_multiIdxEquivFin, shiftMatrix_apply, j₀]
        simp
      · intro j _ hj
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply, kronProd_apply_multiIdxEquivFin, shiftMatrix_apply]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hj)
        have hprod : ∏ l : Fin k,
            (if ((a l).val : ℤ) - ((b l).val : ℤ) = j l then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [j₀, hi])
        rw [hprod, zero_mul]
      · intro hmem; exact absurd hj₀ hmem
    · have hnot : ∃ i : Fin k, (deg i : ℤ) < |j₀ i| := by
        by_contra hforall
        push Not at hforall
        exact hj₀ (MeasureTheory.mem_boxFreqSet_iff.mpr fun i ↦ abs_le.mp (hforall i))
      rw [hf.torusMatrixFourierCoeff_eq_zero hnot, Matrix.zero_apply]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, kronProd_apply_multiIdxEquivFin, shiftMatrix_apply]
      have hj_ne : j ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hj)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hj_ne)
      have hprod : ∏ l : Fin k,
          (if ((a l).val : ℤ) - ((b l).val : ℤ) = j l then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [j₀, hi])
      rw [hprod, zero_mul]
  let badBlocks : Finset (Fin (∏ i, n i)) := Finset.univ.filter fun x ↦
    ∃ i : Fin k, ((multiIdxEquivFin n).symm x i).val < deg i ∨
      n i ≤ ((multiIdxEquivFin n).symm x i).val + deg i
  let badRows : Finset (Fin ((∏ i, n i) * r)) :=
    (badBlocks ×ˢ (Finset.univ : Finset (Fin r))).map finProdFinEquiv.toEmbedding
  have hsupp : Function.support
      (multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f).row ⊆ badRows := by
    intro p hp
    obtain ⟨⟨x, α⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨(x, α), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩,
      Finset.mem_univ α⟩, rfl⟩
    by_contra hgood
    push Not at hgood
    apply hp
    ext q
    obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective q
    obtain ⟨a, ha_eq⟩ := (multiIdxEquivFin n).surjective x
    obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
    subst ha_eq
    have hgood' : ∀ i : Fin k, deg i ≤ (a i).val ∧ (a i).val + deg i < n i := by
      simpa using hgood
    rw [Matrix.row_apply, Matrix.sub_apply, htoe_eq, multilevelBlockCirculant_def,
      Matrix.sum_apply, Matrix.sum_apply, Pi.zero_apply, sub_eq_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, kronProd_apply_multiIdxEquivFin]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hij := abs_le.mpr ((MeasureTheory.mem_boxFreqSet_iff.mp hj) i)
    exact (cyclicShift1D_eq_shiftMatrix_of_interior hij (hgood' i).1 (hgood' i).2).symm
  have hrank_le :
      (multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f).rank ≤ badRows.card :=
    Matrix.rank_le_card_of_support_subset _ badRows hsupp
  have hbadRows_card : badRows.card = badBlocks.card * r := by
    simp [badRows, Finset.card_map, Finset.card_product]
  have hblocks_le : (badBlocks.card : ℝ) ≤
      (∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ) := by
    rcases k with _ | k'
    · have hempty : badBlocks = ∅ := by ext x; simp [badBlocks]
      simp [hempty]
    · let slice (i : Fin (k' + 1)) : Finset (Fin (∏ l, n l)) :=
        Finset.univ.filter fun x ↦
          ((multiIdxEquivFin n).symm x i).val < deg i ∨
            n i ≤ ((multiIdxEquivFin n).symm x i).val + deg i
      have hbad_sub : badBlocks ⊆ Finset.univ.biUnion slice := by
        intro x hx
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, hi⟩⟩
      have hslice_card (i : Fin (k' + 1)) :
          ((slice i).card : ℝ) ≤ (2 * (deg i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) := by
        let e1 : (∀ l : Fin (k' + 1), Fin (n l)) ≃
            Fin (n i) × (∀ j : Fin k', Fin (n (i.succAbove j))) :=
          { toFun := fun g ↦ (g i, i.removeNth g)
            invFun := fun p ↦ i.insertNth (α := fun l ↦ Fin (n l)) p.1 p.2
            left_inv := fun g ↦ Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
            right_inv := fun _ ↦ Prod.ext (by simp) (by simp) }
        let e : Fin (∏ l, n l) ≃ Fin (n i) × (∀ j : Fin k', Fin (n (i.succAbove j))) :=
          (multiIdxEquivFin n).symm.trans e1
        let U : Finset (Fin (n i)) :=
          Finset.univ.filter fun u : Fin (n i) ↦ u.val < deg i ∨ n i ≤ u.val + deg i
        let V : Finset (∀ j : Fin k', Fin (n (i.succAbove j))) := Finset.univ
        have he_map : slice i = (U ×ˢ V).map e.symm.toEmbedding := by
          ext x; constructor
          · intro hx
            have hmem := (Finset.mem_filter.mp hx).2
            refine Finset.mem_map.mpr ⟨e x, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, by
              simp⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e, e1] using hmem⟩
          · intro hx
            obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_map.mp hx
            have hu := (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e, e1] using hu⟩
        have hV_card : V.card * n i = ∏ l, n l := by
          have := Fintype.card_congr e
          rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, mul_comm] at this
          simpa [V] using this.symm
        have hU_card : U.card ≤ 2 * deg i := card_filter_bad_coord_block
        have hprod_nat : (slice i).card ≤ 2 * deg i * V.card := by
          rw [he_map, Finset.card_map, Finset.card_product]
          exact Nat.mul_le_mul_right V.card hU_card
        have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
        have hV_real : (V.card : ℝ) * (n i : ℝ) = (∏ l, n l : ℝ) := by exact_mod_cast hV_card
        calc ((slice i).card : ℝ)
            ≤ (2 * (deg i : ℝ)) * (V.card : ℝ) := by exact_mod_cast hprod_nat
          _ = (2 * (deg i : ℝ) / (n i : ℝ)) * ((V.card : ℝ) * (n i : ℝ)) := by
              field_simp [hni_pos.ne']
          _ = (2 * (deg i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) := by rw [hV_real]
      calc (badBlocks.card : ℝ)
          ≤ ((Finset.univ.biUnion slice).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hbad_sub)
        _ ≤ ∑ i : Fin (k' + 1), ((slice i).card : ℝ) := by
            exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := slice))
        _ ≤ ∑ i : Fin (k' + 1), (2 * (deg i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hslice_card i
        _ = (∑ i : Fin (k' + 1), 2 * (deg i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) := by
            rw [← Finset.sum_mul]
  calc ((multilevelBlockToeplitz n f - multilevelBlockCirculant n deg f).rank : ℝ)
      ≤ (badRows.card : ℝ) := Nat.cast_le.mpr hrank_le
    _ = (r : ℝ) * (badBlocks.card : ℝ) := by rw [hbadRows_card]; push_cast; ring
    _ ≤ (r : ℝ) * ((∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ)) :=
        mul_le_mul_of_nonneg_left hblocks_le (Nat.cast_nonneg r)
    _ = (r : ℝ) * (∑ i : Fin k, 2 * (deg i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ) := by ring

end BlockCirculant

end Matrix
