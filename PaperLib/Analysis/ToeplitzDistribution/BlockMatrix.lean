module

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Toeplitz and Hankel Matrices of Matrix-Valued Symbols

This module develops finite block matrix infrastructure for rectangular and square matrix-valued
integrable symbols `f : ℝ → Matrix (Fin s) (Fin t) ℂ` on `[-π, π]`:

1. **Matrix-valued Fourier coefficients and symbol reversal (`Matrix.fourierCoeffMat`,
   `Matrix.symbolReverse`)**: entrywise `fourierCoeffOn` matrix coefficients, Bochner integral
   representation, linearity, conjugate-transpose sign reversal, `a.e.` invariance, norm bounds,
   trigonometric monomial evaluations, and period reversal `θ ↦ f (-θ)` with `L¹` invariance on
   `(-π, π]` and `[-π, π]`.
2. **Rectangular and square block Toeplitz matrices (`Matrix.blockToeplitzSymbol`)**: block
   matrices `T_{m,n}(f)` of size `(m s) × (n t)`, `IsBlockToeplitz` invariance, `1 × 1` symbol
   correspondence with `Matrix.toeplitzSymbol`, linearity, conjugate-transpose duality, and
   Hermitian criteria for `a.e.` and pointwise Hermitian symbols.
3. **Hankel basis and block Hankel matrices (`Matrix.hankelBasis`, `Matrix.blockHankelSymbol`)**:
   anti-diagonal basis matrices `K_n^{(k)}`, block Hankel matrices `H_{m,n}(f)`, Kronecker
   expansion `H_n(f) = ∑_{k=1}^{2n-1} K_n^{(k)} ⊗ₖ f̂_k`, linearity, single-mode rank identity via
   `Matrix.rank_kronecker`, and uniform finite-rank bounds for trigonometric polynomials.
4. **Anti-identity flip matrices and rectangular Toeplitz–Hankel splitting (`Matrix.flipMatrix`)**:
   unitary Hermitian involution `W_n`, rectangular splitting of `T_{m,n}(f)` (`m ≥ n` and `n ≥ m`)
   with flipped residuals equal to block Hankel matrices of `f` and `symbolReverse f`, and the
   general `q × q` subblock decomposition of `T_{m₁ q, m₂ q}(f)` into diagonal `T_q(f)` blocks and
   flipped Hankel submatrices.
5. **Strided permutation matrices (`Matrix.blockStridedPerm`)**: unitary permutation matrix
   `Π_{p,ν,μ}` permuting `(Fin p × (Fin ν × Fin μ))` to `(Fin ν × (Fin p × Fin μ))`, exact
   Kronecker characterization `[I_ν ⊗ e_1^T; ...; I_ν ⊗ e_p^T] ⊗ I_μ`, and the block-Toeplitz
   rearrangement identity `Π_{p,ν,s} A Π_{p,ν,t}^T = T_p(F)`.
6. **Concrete non-vacuity and sharpness witnesses**: explicit low-dimensional matrix witnesses
   verifying rectangular splitting, Hankel rank bounds, and strided block rearrangement.

## Main declarations

- `Matrix.fourierCoeffMat`, `Matrix.fourierCoeffMat_eq_integral`, `Matrix.fourierCoeffMat_zero`,
  `Matrix.fourierCoeffMat_add`, `Matrix.fourierCoeffMat_sub`, `Matrix.fourierCoeffMat_smul`,
  `Matrix.fourierCoeffMat_neg`, `Matrix.fourierCoeffMat_conjTranspose`,
  `Matrix.fourierCoeffMat_congr_ae`, `Matrix.norm_fourierCoeffMat_le`.
- `Matrix.symbolReverse`, `Matrix.symbolReverse_involutive`, `Matrix.fourierCoeffMat_symbolReverse`,
  `Matrix.integrableOn_symbolReverse_iff`, `Matrix.integrableOn_symbolReverse_Icc_iff`.
- `Matrix.blockToeplitzSymbol`, `Matrix.isBlockToeplitz_blockToeplitzSymbol`,
  `Matrix.blockToeplitzSymbol_eq_toeplitzSymbol`, `Matrix.conjTranspose_blockToeplitzSymbol`,
  `Matrix.isHermitian_blockToeplitzSymbol`.
- `Matrix.hankelBasis`, `Matrix.blockHankelSymbol`,
  `Matrix.blockHankelSymbol_eq_sum_hankelBasis_kronecker`, `Matrix.rank_blockHankelSymbol_trig_le`.
- `Matrix.flipMatrix`, `Matrix.flipMatrix_hermitian`, `Matrix.flipMatrix_mul_self`,
  `Matrix.flipMatrix_mem_unitaryGroup`, `Matrix.blockToeplitzSymbol_fromRows_eq`,
  `Matrix.lowerBlockToeplitzResidual_mul_flipMatrix`, `Matrix.blockToeplitzSymbol_fromCols_eq`,
  `Matrix.flipMatrix_mul_rightBlockToeplitzResidual`, `Matrix.blockToeplitzSymbol_subblock_diag`,
  `Matrix.blockToeplitzSymbol_subblock_lower_mul_flip`,
  `Matrix.flip_mul_blockToeplitzSymbol_subblock_upper`.
- `Matrix.stridedPermEquiv`, `Matrix.blockStridedPerm`, `Matrix.blockStridedPerm_mul_transpose`,
  `Matrix.blockStridedPerm_transpose_mul`, `Matrix.blockStridedPerm_mem_unitaryGroup`,
  `Matrix.blockStridedPerm_eq_kronecker`, `Matrix.blockStridedPerm_mul_blockMatrix_mul_transpose`.
- `Matrix.blockToeplitz_hankel_fin_two_three_witness`, `Matrix.blockStridedPerm_fin_two_witness`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped Kronecker Matrix Real

namespace Matrix

/-! ### 1. Matrix-Valued Fourier Coefficients and Symbol Reversal -/

section FourierCoeffMat

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := neg_lt_self Real.pi_pos

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := neg_pi_lt_pi.le

private lemma two_pi_ne_zero_C : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)

section L2OpEntryBridges

open scoped Matrix.Norms.L2Operator

private def entryL2OpCLM (s t : ℕ) (a : Fin s) (b : Fin t) :
    Matrix (Fin s) (Fin t) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c A ↦ by simp }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A a b

private lemma entryL2OpCLM_apply {s t : ℕ} (a : Fin s) (b : Fin t)
    (A : Matrix (Fin s) (Fin t) ℂ) : entryL2OpCLM s t a b A = A a b := rfl

private def singleEntryL2OpCLM (s t : ℕ) (a : Fin s) (b : Fin t) :
    ℂ →L[ℝ] Matrix (Fin s) (Fin t) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ Matrix.single a b z
      map_add' := fun z w ↦ by
        ext i j; simp only [Matrix.single_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r z ↦ by
        ext i j
        simp only [Matrix.single_apply, Matrix.smul_apply, RingHom.id_apply, Complex.real_smul]
        split_ifs <;> simp }
    1 fun z ↦ by
      rw [one_mul, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun x ↦ ?_
      have hval : ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin s) (n := Fin t)).trans
            LinearMap.toContinuousLinearMap (Matrix.single a b z)) x =
          WithLp.toLp 2 (Matrix.single a b z *ᵥ x.ofLp) := rfl
      change ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin s) (n := Fin t)).trans
            LinearMap.toContinuousLinearMap (Matrix.single a b z)) x‖ ≤ ‖z‖ * ‖x‖
      rw [hval]
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg z) (norm_nonneg x))).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin s, ‖(Matrix.single a b z *ᵥ x.ofLp) i‖ ^ 2 =
          ‖z‖ ^ 2 * ‖x.ofLp b‖ ^ 2 := by
        rw [Finset.sum_eq_single a]
        · simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single b]
          · simp [mul_pow]
          · intro k _ hkb; simp [hkb.symm]
          · intro hmem; exact (hmem (Finset.mem_univ b)).elim
        · intro i _ hia
          have h0 : (∑ k : Fin t, Matrix.single a b z i k * x.ofLp k) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [hia.symm]
          simp [Matrix.mulVec, dotProduct, h0]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      rw [hsum, mul_pow]
      gcongr
      exact PiLp.norm_apply_le x b

private lemma singleEntryL2OpCLM_apply {s t : ℕ} (a : Fin s) (b : Fin t) (z : ℂ) :
    singleEntryL2OpCLM s t a b z = Matrix.single a b z := rfl

/-- Under `Matrix.Norms.L2Operator`, `IntegrableOn` on a matrix-valued function is equivalent to
entrywise `IntegrableOn`. -/
theorem integrableOn_matrix_iff_entry {s t : ℕ} {f : ℝ → Matrix (Fin s) (Fin t) ℂ}
    {S : Set ℝ} {μ : Measure ℝ} :
    IntegrableOn f S μ ↔ ∀ a b, IntegrableOn (fun θ ↦ f θ a b) S μ := by
  refine ⟨fun hf a b ↦ (entryL2OpCLM s t a b).integrable_comp hf, fun hf ↦ ?_⟩
  have hsum : f = ∑ a : Fin s, ∑ b : Fin t, fun θ ↦ singleEntryL2OpCLM s t a b (f θ a b) := by
    ext θ i j
    simp only [Finset.sum_apply, Matrix.sum_apply, singleEntryL2OpCLM_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    · intro a _ hai; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [hai]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  rw [hsum]
  exact integrable_finsetSum' Finset.univ fun a _ ↦
    integrable_finsetSum' Finset.univ fun b _ ↦
      (singleEntryL2OpCLM s t a b).integrable_comp (hf a b)

/-- Under `Matrix.Norms.L2Operator`, `IntervalIntegrable` on a matrix-valued function is
equivalent to entrywise `IntervalIntegrable`. -/
theorem intervalIntegrable_matrix_iff_entry {s t : ℕ} {f : ℝ → Matrix (Fin s) (Fin t) ℂ}
    {a b : ℝ} {μ : Measure ℝ} :
    IntervalIntegrable f μ a b ↔ ∀ i j, IntervalIntegrable (fun θ ↦ f θ i j) μ a b :=
  ⟨fun ⟨h1, h2⟩ i j ↦ ⟨(integrableOn_matrix_iff_entry.mp h1) i j,
      (integrableOn_matrix_iff_entry.mp h2) i j⟩,
    fun h ↦ ⟨integrableOn_matrix_iff_entry.mpr fun i j ↦ (h i j).1,
      integrableOn_matrix_iff_entry.mpr fun i j ↦ (h i j).2⟩⟩

end L2OpEntryBridges

/-- The `k`-th `s × t` matrix-valued Fourier coefficient of `f : ℝ → Matrix (Fin s) (Fin t) ℂ`
on `[-π, π]`, defined entrywise by `fourierCoeffOn`. -/
def fourierCoeffMat {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    Matrix (Fin s) (Fin t) ℂ :=
  Matrix.of fun a b ↦ fourierCoeffOn (neg_lt_self Real.pi_pos) (fun θ ↦ f θ a b) k

/-- Definitional expansion of `Matrix.fourierCoeffMat`. -/
theorem fourierCoeffMat_def {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    fourierCoeffMat f k =
      Matrix.of fun a b ↦ fourierCoeffOn (neg_lt_self Real.pi_pos) (fun θ ↦ f θ a b) k := rfl

/-- Entry formula for `Matrix.fourierCoeffMat`. -/
@[simp, grind =]
theorem fourierCoeffMat_apply {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ)
    (a : Fin s) (b : Fin t) :
    fourierCoeffMat f k a b = fourierCoeffOn (neg_lt_self Real.pi_pos) (fun θ ↦ f θ a b) k := rfl

/-- Entrywise integral formula for `Matrix.fourierCoeffMat`. -/
theorem fourierCoeffMat_apply_eq_integral {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ)
    (a : Fin s) (b : Fin t) :
    fourierCoeffMat f k a b =
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ θ in -Real.pi..Real.pi, Complex.exp (-(k : ℂ) * Complex.I * θ) * f θ a b := by
  rw [fourierCoeffMat_apply, fourierCoeffOn_eq_integral, Complex.real_smul]
  have hpi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hpi, one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]
  have h2pi := two_pi_ne_zero_C
  have hpow : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * θ /
      ((2 * Real.pi : ℝ) : ℂ) = -(k : ℂ) * Complex.I * θ := by push_cast; field_simp
  rw [hpow]

open scoped Matrix.Norms.L2Operator in
/-- Matrix-valued Bochner integral formula for `Matrix.fourierCoeffMat` under
`Matrix.Norms.L2Operator`. -/
theorem fourierCoeffMat_eq_integral {s t : ℕ} {f : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) (k : ℤ) :
    fourierCoeffMat f k =
      ((2 * Real.pi)⁻¹ : ℂ) •
        ∫ θ in -Real.pi..Real.pi, Complex.exp (-(k : ℂ) * Complex.I * θ) • f θ := by
  have hint : IntervalIntegrable
      (fun θ ↦ Complex.exp (-(k : ℂ) * Complex.I * θ) • f θ) volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_matrix_iff_entry] at hf ⊢
    intro a b
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * θ) := by fun_prop
    exact (hf a b).continuousOn_smul hcont.continuousOn
  ext a b
  rw [fourierCoeffMat_apply_eq_integral, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (entryL2OpCLM s t a b) hint
  simp only [entryL2OpCLM_apply, Matrix.smul_apply, smul_eq_mul] at hcomm
  rw [← hcomm]

/-- The matrix Fourier coefficients of the zero symbol vanish. -/
@[simp]
theorem fourierCoeffMat_zero {s t : ℕ} (k : ℤ) :
    fourierCoeffMat (0 : ℝ → Matrix (Fin s) (Fin t) ℂ) k = 0 := by
  ext a b; rw [fourierCoeffMat_apply_eq_integral]; simp

/-- Additivity of `Matrix.fourierCoeffMat` under entrywise interval integrability. -/
theorem fourierCoeffMat_add_of_entry {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : ∀ a b, IntervalIntegrable (fun θ ↦ f θ a b) volume (-Real.pi) Real.pi)
    (hg : ∀ a b, IntervalIntegrable (fun θ ↦ g θ a b) volume (-Real.pi) Real.pi) (k : ℤ) :
    fourierCoeffMat (f + g) k = fourierCoeffMat f k + fourierCoeffMat g k := by
  ext a b
  simpa only [fourierCoeffMat_apply, Matrix.add_apply, Pi.add_apply] using
    TauCeti.fourierCoeffOn_add neg_pi_lt_pi (hf a b) (hg a b) k

open scoped Matrix.Norms.L2Operator in
/-- Additivity of `Matrix.fourierCoeffMat` under matrix interval integrability. -/
theorem fourierCoeffMat_add {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) (k : ℤ) :
    fourierCoeffMat (f + g) k = fourierCoeffMat f k + fourierCoeffMat g k :=
  fourierCoeffMat_add_of_entry (intervalIntegrable_matrix_iff_entry.mp hf)
    (intervalIntegrable_matrix_iff_entry.mp hg) k

/-- Subtractivity of `Matrix.fourierCoeffMat` under entrywise interval integrability. -/
theorem fourierCoeffMat_sub_of_entry {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : ∀ a b, IntervalIntegrable (fun θ ↦ f θ a b) volume (-Real.pi) Real.pi)
    (hg : ∀ a b, IntervalIntegrable (fun θ ↦ g θ a b) volume (-Real.pi) Real.pi) (k : ℤ) :
    fourierCoeffMat (f - g) k = fourierCoeffMat f k - fourierCoeffMat g k := by
  ext a b
  simpa only [fourierCoeffMat_apply, Matrix.sub_apply, Pi.sub_apply] using
    TauCeti.fourierCoeffOn_sub neg_pi_lt_pi (hf a b) (hg a b) k

open scoped Matrix.Norms.L2Operator in
/-- Subtractivity of `Matrix.fourierCoeffMat` under matrix interval integrability. -/
theorem fourierCoeffMat_sub {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) (k : ℤ) :
    fourierCoeffMat (f - g) k = fourierCoeffMat f k - fourierCoeffMat g k :=
  fourierCoeffMat_sub_of_entry (intervalIntegrable_matrix_iff_entry.mp hf)
    (intervalIntegrable_matrix_iff_entry.mp hg) k

/-- Complex scalar multiplication commutes with `Matrix.fourierCoeffMat`. -/
theorem fourierCoeffMat_smul {s t : ℕ} (c : ℂ) (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    fourierCoeffMat (c • f) k = c • fourierCoeffMat f k := by
  ext a b; simpa [fourierCoeffMat_apply] using
    fourierCoeffOn.const_mul (fun θ ↦ f θ a b) c k neg_pi_lt_pi

/-- Negation commutes with `Matrix.fourierCoeffMat`. -/
theorem fourierCoeffMat_neg {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    fourierCoeffMat (-f) k = -fourierCoeffMat f k := by
  have hneg : (-f) = (-1 : ℂ) • f := by ext θ a b; simp
  rw [hneg, fourierCoeffMat_smul, neg_one_smul]

/-- Conjugate transposition negates the frequency index of `Matrix.fourierCoeffMat`. -/
theorem fourierCoeffMat_conjTranspose {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    (fourierCoeffMat f k)ᴴ = fourierCoeffMat (fun θ ↦ (f θ)ᴴ) (-k) := by
  ext b a
  simp only [Matrix.conjTranspose_apply, fourierCoeffMat_apply_eq_integral, RCLike.star_def,
    map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal]
  congr 1
  rw [intervalIntegral.integral_of_le neg_pi_le_pi, intervalIntegral.integral_of_le neg_pi_le_pi,
    ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj]; congr 1; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg, map_intCast, Int.cast_neg]
  ring

/-- Matrix Fourier coefficients depend only on the `(-π, π]`-almost-everywhere class of `f`. -/
theorem fourierCoeffMat_congr_ae {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (h : f =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] g) (k : ℤ) :
    fourierCoeffMat f k = fourierCoeffMat g k := by
  ext a b
  have hab : (fun θ ↦ f θ a b) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
      (fun θ ↦ g θ a b) := h.mono fun θ hθ ↦ congr_fun (congr_fun hθ a) b
  exact congrFun (fourierCoeffOn_congr_ae neg_pi_lt_pi hab) k

/-- Entrywise supremum bound for `Matrix.fourierCoeffMat`. -/
theorem norm_fourierCoeffMat_apply_le {s t : ℕ} {f : ℝ → Matrix (Fin s) (Fin t) ℂ} {M : ℝ}
    (hM : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, ∀ a b, ‖f θ a b‖ ≤ M) (k : ℤ)
    (a : Fin s) (b : Fin t) : ‖fourierCoeffMat f k a b‖ ≤ M :=
  TauCeti.norm_fourierCoeffOn_le neg_pi_lt_pi (fun θ hθ ↦ hM θ hθ a b) k

open scoped Matrix.Norms.Elementwise in
/-- Supremum norm bound for `Matrix.fourierCoeffMat` under `Matrix.Norms.Elementwise`. -/
theorem norm_fourierCoeffMat_elementwise_le {s t : ℕ} {f : ℝ → Matrix (Fin s) (Fin t) ℂ} {M : ℝ}
    (hM : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, ‖f θ‖ ≤ M) (k : ℤ) :
    ‖fourierCoeffMat f k‖ ≤ M := by
  have h0 : (0 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 h0)
  rw [Matrix.norm_le_iff hM0]; intro a b
  exact norm_fourierCoeffMat_apply_le (fun θ hθ _ _ ↦ (Matrix.norm_apply_le_norm (f θ)).trans
    (hM θ hθ)) k a b

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm bound for `Matrix.fourierCoeffMat` under `Matrix.Norms.L2Operator`. -/
theorem norm_fourierCoeffMat_le {s t : ℕ} {f : ℝ → Matrix (Fin s) (Fin t) ℂ} {M : ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hM : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, ‖f θ‖ ≤ M) (k : ℤ) :
    ‖fourierCoeffMat f k‖ ≤ M := by
  rw [fourierCoeffMat_eq_integral hf k, norm_smul, norm_inv, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hbd : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖Complex.exp (-(k : ℂ) * Complex.I * θ) • f θ‖ ≤ M := by
    intro θ hθ; rw [Set.uIoc_of_le neg_pi_le_pi] at hθ
    have hexp : ‖Complex.exp (-(k : ℂ) * Complex.I * θ)‖ = 1 := by
      have heq : -(k : ℂ) * Complex.I * θ = (((-(k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [norm_smul, hexp, one_mul]; exact hM θ hθ
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hpi : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  rw [hpi] at hint_norm
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  calc (2 * Real.pi)⁻¹ *
      ‖∫ θ in -Real.pi..Real.pi, Complex.exp (-(k : ℂ) * Complex.I * θ) • f θ‖
        ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr h2pi_pos.le)
    _ = M := by field_simp [h2pi_pos.ne']

private lemma fourier_coe_two_pi (m : ℤ) (θ : ℝ) :
    fourier m (θ : AddCircle (Real.pi - -Real.pi)) = Complex.exp ((m : ℂ) * Complex.I * θ) := by
  rw [fourier_coe_apply]
  have hpi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hpi, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2pi := two_pi_ne_zero_C; congr 1; field_simp

/-- The `k`-th Fourier coefficient of a single harmonic `θ ↦ exp (i m θ) • A` is `A` when
`k = m` and `0` otherwise. -/
theorem fourierCoeffMat_exp_smul {s t : ℕ} (m : ℤ) (A : Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    fourierCoeffMat (fun θ ↦ Complex.exp ((m : ℂ) * Complex.I * θ) • A) k =
      if k = m then A else 0 := by
  ext a b
  have heq : (fun θ : ℝ ↦ (Complex.exp ((m : ℂ) * Complex.I * θ) • A) a b) =
      fun θ : ℝ ↦ A a b * fourier m (θ : AddCircle (Real.pi - -Real.pi)) := by
    ext θ; rw [Matrix.smul_apply, smul_eq_mul, fourier_coe_two_pi, mul_comm]
  rw [fourierCoeffMat_apply, heq, fourierCoeffOn.const_mul _ _ _ neg_pi_lt_pi,
    TauCeti.fourierCoeffOn_fourier neg_pi_lt_pi m k, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The `k`-th Fourier coefficient of a constant matrix symbol `θ ↦ A` is `A` at `k = 0` and `0`
otherwise. -/
theorem fourierCoeffMat_const {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    fourierCoeffMat (fun _ ↦ A) k = if k = 0 then A else 0 := by
  simpa using fourierCoeffMat_exp_smul 0 A k

/-- Reversal of a matrix-valued symbol, `symbolReverse f θ = f (-θ)`. -/
def symbolReverse {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ) :
    Matrix (Fin s) (Fin t) ℂ :=
  f (-θ)

/-- Definitional expansion of `Matrix.symbolReverse`. -/
theorem symbolReverse_def {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    symbolReverse f = fun θ ↦ f (-θ) := rfl

/-- Evaluation formula for `Matrix.symbolReverse`. -/
@[simp, grind =]
theorem symbolReverse_apply {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ) :
    symbolReverse f θ = f (-θ) := rfl

/-- `Matrix.symbolReverse` is an involution on matrix-valued symbols. -/
theorem symbolReverse_involutive {s t : ℕ} :
    Function.Involutive (symbolReverse : (ℝ → Matrix (Fin s) (Fin t) ℂ) → _) := by
  intro f; ext θ a b; simp

/-- Double application of `Matrix.symbolReverse` recovers the original symbol. -/
@[simp]
theorem symbolReverse_symbolReverse {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    symbolReverse (symbolReverse f) = f := symbolReverse_involutive f

/-- Reversing the frequency variable negates the Fourier coefficient index. -/
theorem fourierCoeffMat_symbolReverse {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    fourierCoeffMat (symbolReverse f) k = fourierCoeffMat f (-k) := by
  ext a b
  simp only [fourierCoeffMat_apply_eq_integral, symbolReverse_apply]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (f := fun θ ↦ Complex.exp (-((-k : ℤ) : ℂ) * Complex.I * θ) * f θ a b)
  rw [neg_neg] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  push_cast; simp only [neg_neg]; ring_nf

open scoped Matrix.Norms.L2Operator in
/-- Interval integrability on `[-π, π]` is invariant under `Matrix.symbolReverse`. -/
theorem intervalIntegrable_symbolReverse_iff {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    IntervalIntegrable (symbolReverse f) volume (-Real.pi) Real.pi ↔
      IntervalIntegrable f volume (-Real.pi) Real.pi := by
  have hiff := (IntervalIntegrable.iff_comp_neg (f := f) (a := -Real.pi) (b := Real.pi)).symm
  simp only [neg_neg] at hiff
  exact ⟨fun h ↦ hiff.mp h.symm, fun h ↦ (hiff.mpr h).symm⟩

open scoped Matrix.Norms.L2Operator in
/-- Integrability on `(-π, π]` is invariant under `Matrix.symbolReverse`. -/
theorem integrableOn_symbolReverse_iff {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    IntegrableOn (symbolReverse f) (Set.Ioc (-Real.pi) Real.pi) volume ↔
      IntegrableOn f (Set.Ioc (-Real.pi) Real.pi) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi,
    intervalIntegrable_symbolReverse_iff]

open scoped Matrix.Norms.L2Operator in
/-- Integrability on `[-π, π]` is invariant under `Matrix.symbolReverse`. -/
theorem integrableOn_symbolReverse_Icc_iff {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    IntegrableOn (symbolReverse f) (Set.Icc (-Real.pi) Real.pi) volume ↔
      IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi,
    ← intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi,
    intervalIntegrable_symbolReverse_iff]

end FourierCoeffMat

/-! ### 2. Rectangular and Square Block Toeplitz Matrices -/

section BlockToeplitzSymbol

/-- The `(m s) × (n t)` rectangular block Toeplitz matrix `T_{m,n}(f)` generated by
`f : ℝ → Matrix (Fin s) (Fin t) ℂ`, with `(i, a), (j, b)` entry `(fourierCoeffMat f (i - j)) a b`.
-/
def blockToeplitzSymbol (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    Matrix (Fin m × Fin s) (Fin n × Fin t) ℂ :=
  Matrix.of fun p q ↦ fourierCoeffMat f ((p.1 : ℤ) - (q.1 : ℤ)) p.2 q.2

/-- Definitional expansion of `Matrix.blockToeplitzSymbol`. -/
theorem blockToeplitzSymbol_def (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockToeplitzSymbol m n f =
      Matrix.of fun p q ↦ fourierCoeffMat f ((p.1 : ℤ) - (q.1 : ℤ)) p.2 q.2 := rfl

/-- Entry formula for `Matrix.blockToeplitzSymbol`. -/
@[simp, grind =]
theorem blockToeplitzSymbol_apply (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ)
    (p : Fin m × Fin s) (q : Fin n × Fin t) :
    blockToeplitzSymbol m n f p q = fourierCoeffMat f ((p.1 : ℤ) - (q.1 : ℤ)) p.2 q.2 := rfl

/-- Every square `Matrix.blockToeplitzSymbol n n f` is block Toeplitz in the sense of
`Matrix.IsBlockToeplitz`. -/
theorem isBlockToeplitz_blockToeplitzSymbol (n : ℕ) {s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    IsBlockToeplitz (blockToeplitzSymbol n n f) := by
  intro i₁ j₁ i₂ j₂ a b h
  simp only [blockToeplitzSymbol_apply]
  rw [show ((i₁ : ℤ) - (j₁ : ℤ)) = (i₂ : ℤ) - (j₂ : ℤ) by omega]

/-- For `1 × 1` matrix-valued symbols (`s = 1`, `t = 1`), `Matrix.blockToeplitzSymbol n n f`
equals `Matrix.toeplitzSymbol n (fun θ ↦ f θ 0 0)` pulled back along `Prod.fst`. -/
theorem blockToeplitzSymbol_eq_toeplitzSymbol (n : ℕ) (f : ℝ → Matrix (Fin 1) (Fin 1) ℂ) :
    blockToeplitzSymbol n n f =
      (toeplitzSymbol n (fun θ ↦ f θ 0 0)).submatrix Prod.fst Prod.fst := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a; fin_cases b
  simp only [blockToeplitzSymbol_apply, Matrix.submatrix_apply, fourierCoeffMat_apply,
    Matrix.toeplitzSymbol_eq_fourierCoeffOn]
  rfl

/-- Reindexing `Matrix.blockToeplitzSymbol n n f` for `s = 1, t = 1` along `Fin n × Fin 1 ≃ Fin n`
recovers `Matrix.toeplitzSymbol n (fun θ ↦ f θ 0 0)`. -/
theorem reindex_blockToeplitzSymbol_eq_toeplitzSymbol (n : ℕ)
    (f : ℝ → Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.reindex (Equiv.prodUnique (Fin n) (Fin 1)) (Equiv.prodUnique (Fin n) (Fin 1))
        (blockToeplitzSymbol n n f) =
      toeplitzSymbol n (fun θ ↦ f θ 0 0) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodUnique_symm_apply,
    blockToeplitzSymbol_apply, fourierCoeffMat_apply, Matrix.toeplitzSymbol_eq_fourierCoeffOn,
    Fin.default_eq_zero]

/-- The block Toeplitz matrix of the zero symbol is zero. -/
@[simp]
theorem blockToeplitzSymbol_zero (m n : ℕ) {s t : ℕ} :
    blockToeplitzSymbol m n (0 : ℝ → Matrix (Fin s) (Fin t) ℂ) = 0 := by
  ext p q; rw [blockToeplitzSymbol_apply, fourierCoeffMat_zero]; rfl

/-- Additivity of `Matrix.blockToeplitzSymbol` under entrywise interval integrability. -/
theorem blockToeplitzSymbol_add_of_entry (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : ∀ a b, IntervalIntegrable (fun θ ↦ f θ a b) volume (-Real.pi) Real.pi)
    (hg : ∀ a b, IntervalIntegrable (fun θ ↦ g θ a b) volume (-Real.pi) Real.pi) :
    blockToeplitzSymbol m n (f + g) = blockToeplitzSymbol m n f + blockToeplitzSymbol m n g := by
  ext p q; rw [blockToeplitzSymbol_apply, fourierCoeffMat_add_of_entry hf hg]; rfl

open scoped Matrix.Norms.L2Operator in
/-- Additivity of `Matrix.blockToeplitzSymbol` under matrix interval integrability. -/
theorem blockToeplitzSymbol_add (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) :
    blockToeplitzSymbol m n (f + g) = blockToeplitzSymbol m n f + blockToeplitzSymbol m n g :=
  blockToeplitzSymbol_add_of_entry m n (intervalIntegrable_matrix_iff_entry.mp hf)
    (intervalIntegrable_matrix_iff_entry.mp hg)

/-- Subtractivity of `Matrix.blockToeplitzSymbol` under entrywise interval integrability. -/
theorem blockToeplitzSymbol_sub_of_entry (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : ∀ a b, IntervalIntegrable (fun θ ↦ f θ a b) volume (-Real.pi) Real.pi)
    (hg : ∀ a b, IntervalIntegrable (fun θ ↦ g θ a b) volume (-Real.pi) Real.pi) :
    blockToeplitzSymbol m n (f - g) = blockToeplitzSymbol m n f - blockToeplitzSymbol m n g := by
  ext p q; rw [blockToeplitzSymbol_apply, fourierCoeffMat_sub_of_entry hf hg]; rfl

open scoped Matrix.Norms.L2Operator in
/-- Subtractivity of `Matrix.blockToeplitzSymbol` under matrix interval integrability. -/
theorem blockToeplitzSymbol_sub (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) :
    blockToeplitzSymbol m n (f - g) = blockToeplitzSymbol m n f - blockToeplitzSymbol m n g :=
  blockToeplitzSymbol_sub_of_entry m n (intervalIntegrable_matrix_iff_entry.mp hf)
    (intervalIntegrable_matrix_iff_entry.mp hg)

/-- Complex scalar multiplication commutes with `Matrix.blockToeplitzSymbol`. -/
theorem blockToeplitzSymbol_smul (m n : ℕ) {s t : ℕ} (c : ℂ)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockToeplitzSymbol m n (c • f) = c • blockToeplitzSymbol m n f := by
  ext p q; rw [blockToeplitzSymbol_apply, fourierCoeffMat_smul]; rfl

/-- Negation commutes with `Matrix.blockToeplitzSymbol`. -/
theorem blockToeplitzSymbol_neg (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockToeplitzSymbol m n (-f) = -blockToeplitzSymbol m n f := by
  ext p q; rw [blockToeplitzSymbol_apply, fourierCoeffMat_neg]; rfl

/-- `Matrix.blockToeplitzSymbol` depends only on the `(-π, π]`-almost-everywhere class of `f`. -/
theorem blockToeplitzSymbol_congr_ae (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (h : f =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] g) :
    blockToeplitzSymbol m n f = blockToeplitzSymbol m n g := by
  ext p q; simp only [blockToeplitzSymbol_apply]; rw [fourierCoeffMat_congr_ae h]

/-- The conjugate transpose of `T_{m,n}(f)` is `T_{n,m}(fᴴ)`. -/
theorem conjTranspose_blockToeplitzSymbol (m n : ℕ) {s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    (blockToeplitzSymbol m n f)ᴴ = blockToeplitzSymbol n m (fun θ ↦ (f θ)ᴴ) := by
  ext q p
  simp only [Matrix.conjTranspose_apply, blockToeplitzSymbol_apply, RCLike.star_def]
  have h := congr_fun (congr_fun (fourierCoeffMat_conjTranspose f ((p.1 : ℤ) - (q.1 : ℤ))) q.2) p.2
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
  rw [h, neg_sub]

/-- If `f θ` is Hermitian for `a.e.` `θ ∈ (-π, π]`, then `blockToeplitzSymbol n n f` is
Hermitian. -/
theorem isHermitian_blockToeplitzSymbol (n : ℕ) {s : ℕ} {f : ℝ → Matrix (Fin s) (Fin s) ℂ}
    (hf : ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (f θ).IsHermitian) :
    (blockToeplitzSymbol n n f).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_blockToeplitzSymbol]
  exact blockToeplitzSymbol_congr_ae n n hf

/-- If `f θ` is Hermitian for all `θ ∈ [-π, π]`, then `blockToeplitzSymbol n n f` is Hermitian.
-/
theorem isHermitian_blockToeplitzSymbol_on_Icc (n : ℕ) {s : ℕ}
    {f : ℝ → Matrix (Fin s) (Fin s) ℂ}
    (hf : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, (f θ).IsHermitian) :
    (blockToeplitzSymbol n n f).IsHermitian := by
  refine isHermitian_blockToeplitzSymbol n ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hf θ (Set.Ioc_subset_Icc_self hθ)

/-- If `f θ` is Hermitian for every `θ : ℝ`, then `blockToeplitzSymbol n n f` is Hermitian. -/
theorem isHermitian_blockToeplitzSymbol_of_forall (n : ℕ) {s : ℕ}
    {f : ℝ → Matrix (Fin s) (Fin s) ℂ} (hf : ∀ θ, (f θ).IsHermitian) :
    (blockToeplitzSymbol n n f).IsHermitian :=
  isHermitian_blockToeplitzSymbol_on_Icc n fun θ _ ↦ hf θ

end BlockToeplitzSymbol

/-! ### 3. Hankel Basis and Block Hankel Matrices -/

section BlockHankelSymbol

/-- The `n × n` Hankel basis matrix `K_n^{(k)}` with `(i, j)` entry `1` if `i + j + 1 = k`
and `0` otherwise. -/
def hankelBasis (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = k then 1 else 0

/-- Definitional expansion of `Matrix.hankelBasis`. -/
theorem hankelBasis_def (n k : ℕ) :
    hankelBasis n k = Matrix.of fun i j ↦ if i.1 + j.1 + 1 = k then (1 : ℂ) else 0 := rfl

/-- Entry formula for `Matrix.hankelBasis`. -/
@[simp, grind =]
theorem hankelBasis_apply (n k : ℕ) (i j : Fin n) :
    hankelBasis n k i j = if i.1 + j.1 + 1 = k then 1 else 0 := rfl

/-- `Matrix.hankelBasis n 0` is the zero matrix. -/
@[simp]
theorem hankelBasis_zero (n : ℕ) : hankelBasis n 0 = 0 := by ext i j; simp [hankelBasis_apply]

/-- `Matrix.hankelBasis n k` vanishes whenever `2 * n ≤ k`. -/
theorem hankelBasis_eq_zero_of_le {n k : ℕ} (hk : 2 * n ≤ k) : hankelBasis n k = 0 := by
  ext i j; simp only [hankelBasis_apply, Matrix.zero_apply]; rw [ite_eq_right_iff]; intro h; omega

/-- Every `Matrix.hankelBasis n k` is symmetric. -/
theorem isSymm_hankelBasis (n k : ℕ) : (hankelBasis n k).IsSymm := by
  ext i j; simp [hankelBasis_apply, Nat.add_comm i.1 j.1]

/-- The `(m s) × (n t)` block Hankel matrix `H_{m,n}(f)` generated by
`f : ℝ → Matrix (Fin s) (Fin t) ℂ`, with `(i, a), (j, b)` entry
`(fourierCoeffMat f (i + j + 1)) a b`. -/
def blockHankelSymbol (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    Matrix (Fin m × Fin s) (Fin n × Fin t) ℂ :=
  Matrix.of fun p q ↦ fourierCoeffMat f ((p.1 : ℤ) + (q.1 : ℤ) + 1) p.2 q.2

/-- Definitional expansion of `Matrix.blockHankelSymbol`. -/
theorem blockHankelSymbol_def (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockHankelSymbol m n f =
      Matrix.of fun p q ↦ fourierCoeffMat f ((p.1 : ℤ) + (q.1 : ℤ) + 1) p.2 q.2 := rfl

/-- Entry formula for `Matrix.blockHankelSymbol`. -/
@[simp, grind =]
theorem blockHankelSymbol_apply (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ)
    (p : Fin m × Fin s) (q : Fin n × Fin t) :
    blockHankelSymbol m n f p q = fourierCoeffMat f ((p.1 : ℤ) + (q.1 : ℤ) + 1) p.2 q.2 := rfl

/-- Kronecker basis expansion of the square block Hankel matrix `H_n(f)`. -/
theorem blockHankelSymbol_eq_sum_hankelBasis_kronecker (n : ℕ) {s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockHankelSymbol n n f =
      ∑ k ∈ Finset.Icc 1 (2 * n - 1), hankelBasis n k ⊗ₖ fourierCoeffMat f k := by
  cases n with
  | zero => ext p; exact p.1.elim0
  | succ m =>
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [blockHankelSymbol_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      hankelBasis_apply, ite_mul, one_mul, zero_mul]
    have hmem : i.1 + j.1 + 1 ∈ Finset.Icc 1 (2 * (m + 1) - 1) := by rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (i.1 + j.1 + 1)]
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
    · intro k _ hkne; rw [ite_eq_right_iff]; intro h; exact (hkne h.symm).elim
    · intro hnot; exact (hnot hmem).elim

/-- The block Hankel matrix of the zero symbol is zero. -/
@[simp]
theorem blockHankelSymbol_zero (m n : ℕ) {s t : ℕ} :
    blockHankelSymbol m n (0 : ℝ → Matrix (Fin s) (Fin t) ℂ) = 0 := by
  ext p q; rw [blockHankelSymbol_apply, fourierCoeffMat_zero]; rfl

/-- Additivity of `Matrix.blockHankelSymbol` under entrywise interval integrability. -/
theorem blockHankelSymbol_add_of_entry (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : ∀ a b, IntervalIntegrable (fun θ ↦ f θ a b) volume (-Real.pi) Real.pi)
    (hg : ∀ a b, IntervalIntegrable (fun θ ↦ g θ a b) volume (-Real.pi) Real.pi) :
    blockHankelSymbol m n (f + g) = blockHankelSymbol m n f + blockHankelSymbol m n g := by
  ext p q; rw [blockHankelSymbol_apply, fourierCoeffMat_add_of_entry hf hg]; rfl

open scoped Matrix.Norms.L2Operator in
/-- Additivity of `Matrix.blockHankelSymbol` under matrix interval integrability. -/
theorem blockHankelSymbol_add (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) :
    blockHankelSymbol m n (f + g) = blockHankelSymbol m n f + blockHankelSymbol m n g :=
  blockHankelSymbol_add_of_entry m n (intervalIntegrable_matrix_iff_entry.mp hf)
    (intervalIntegrable_matrix_iff_entry.mp hg)

/-- Subtractivity of `Matrix.blockHankelSymbol` under entrywise interval integrability. -/
theorem blockHankelSymbol_sub_of_entry (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : ∀ a b, IntervalIntegrable (fun θ ↦ f θ a b) volume (-Real.pi) Real.pi)
    (hg : ∀ a b, IntervalIntegrable (fun θ ↦ g θ a b) volume (-Real.pi) Real.pi) :
    blockHankelSymbol m n (f - g) = blockHankelSymbol m n f - blockHankelSymbol m n g := by
  ext p q; rw [blockHankelSymbol_apply, fourierCoeffMat_sub_of_entry hf hg]; rfl

open scoped Matrix.Norms.L2Operator in
/-- Subtractivity of `Matrix.blockHankelSymbol` under matrix interval integrability. -/
theorem blockHankelSymbol_sub (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) :
    blockHankelSymbol m n (f - g) = blockHankelSymbol m n f - blockHankelSymbol m n g :=
  blockHankelSymbol_sub_of_entry m n (intervalIntegrable_matrix_iff_entry.mp hf)
    (intervalIntegrable_matrix_iff_entry.mp hg)

/-- Complex scalar multiplication commutes with `Matrix.blockHankelSymbol`. -/
theorem blockHankelSymbol_smul (m n : ℕ) {s t : ℕ} (c : ℂ)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockHankelSymbol m n (c • f) = c • blockHankelSymbol m n f := by
  ext p q; rw [blockHankelSymbol_apply, fourierCoeffMat_smul]; rfl

/-- Negation commutes with `Matrix.blockHankelSymbol`. -/
theorem blockHankelSymbol_neg (m n : ℕ) {s t : ℕ} (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockHankelSymbol m n (-f) = -blockHankelSymbol m n f := by
  ext p q; rw [blockHankelSymbol_apply, fourierCoeffMat_neg]; rfl

/-- `Matrix.blockHankelSymbol` depends only on the `(-π, π]`-almost-everywhere class of `f`. -/
theorem blockHankelSymbol_congr_ae (m n : ℕ) {s t : ℕ} {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (h : f =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] g) :
    blockHankelSymbol m n f = blockHankelSymbol m n g := by
  ext p q; simp only [blockHankelSymbol_apply]; rw [fourierCoeffMat_congr_ae h]

/-- Transposing `H_{m,n}(f)` yields `H_{n,m}(fᵀ)`. -/
theorem transpose_blockHankelSymbol (m n : ℕ) {s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    (blockHankelSymbol m n f)ᵀ = blockHankelSymbol n m (fun θ ↦ (f θ)ᵀ) := by
  ext ⟨j, b⟩ ⟨i, a⟩
  simp only [Matrix.transpose_apply, blockHankelSymbol_apply, fourierCoeffMat_apply_eq_integral]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [add_comm (j : ℤ) (i : ℤ)]

/-- The block Hankel matrix of a single positive harmonic `θ ↦ exp (i k θ) • A` equals the
Kronecker product `hankelBasis n k ⊗ₖ A`. -/
theorem blockHankelSymbol_exp_smul (n k : ℕ) {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℂ) :
    blockHankelSymbol n n (fun θ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) • A) =
      hankelBasis n k ⊗ₖ A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hfc := fourierCoeffMat_exp_smul (k : ℤ) A ((i : ℤ) + (j : ℤ) + 1)
  simp only [Int.cast_natCast] at hfc
  rw [blockHankelSymbol_apply, hfc, Matrix.kroneckerMap_apply, hankelBasis_apply]
  by_cases h : i.1 + j.1 + 1 = k
  · have hz : (i : ℤ) + (j : ℤ) + 1 = (k : ℤ) := by omega
    simp [h, hz]
  · have hnz : (i : ℤ) + (j : ℤ) + 1 ≠ (k : ℤ) := by omega
    simp [h, hnz]

/-- Rank of the block Hankel matrix of a single harmonic `θ ↦ exp (i k θ) • A` computed via
`Matrix.rank_kronecker`. -/
theorem rank_blockHankelSymbol_exp_smul (n k : ℕ) {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℂ) :
    (blockHankelSymbol n n (fun θ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) • A)).rank =
      (hankelBasis n k).rank * A.rank := by
  rw [blockHankelSymbol_exp_smul, Matrix.rank_kronecker]

private lemma rank_blockHankelSymbol_le_row (m n K : ℕ) {s t : ℕ}
    {f : ℝ → Matrix (Fin s) (Fin t) ℂ} (hK : ∀ k : ℕ, K < k → fourierCoeffMat f k = 0) :
    (blockHankelSymbol m n f).rank ≤ min m K * s := by
  let L : Matrix (Fin m × Fin s) (Fin (min m K) × Fin s) ℂ :=
    Matrix.of fun p r ↦ if p.1.1 = r.1.1 ∧ p.2 = r.2 then 1 else 0
  let R : Matrix (Fin (min m K) × Fin s) (Fin n × Fin t) ℂ :=
    Matrix.of fun r q ↦ blockHankelSymbol m n f (Fin.castLE (min_le_left _ _) r.1, r.2) q
  have hfac : blockHankelSymbol m n f = L * R := by
    ext ⟨i, a⟩ ⟨j, b⟩; rw [Matrix.mul_apply]
    by_cases hi : (i : ℕ) < min m K
    · let r₀ : Fin (min m K) × Fin s := (⟨i.1, hi⟩, a)
      rw [Finset.sum_eq_single r₀]
      · simp [L, R, r₀]
      · intro r _ hr
        have hne : ¬ (i.1 = r.1.1 ∧ a = r.2) := fun ⟨h1, h2⟩ ↦
          hr (Prod.ext (Fin.ext h1.symm) h2.symm)
        simp [L, hne]
      · intro hmem; exact (hmem (Finset.mem_univ r₀)).elim
    · have hk : K < i.1 + j.1 + 1 := by omega
      have hcast : ((i : ℤ) + (j : ℤ) + 1) = ((i.1 + j.1 + 1 : ℕ) : ℤ) := by push_cast; ring
      have h0 : blockHankelSymbol m n f (i, a) (j, b) = 0 := by
        rw [blockHankelSymbol_apply, hcast, hK (i.1 + j.1 + 1) hk, Matrix.zero_apply]
      rw [h0]; symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [L, show i.1 ≠ r.1.1 by omega]
  rw [hfac]; refine (Matrix.rank_mul_le_left L R).trans ?_
  simpa [Fintype.card_prod, Fintype.card_fin] using L.rank_le_card_width

/-- If all positive Fourier coefficients `fourierCoeffMat f k` vanish for `K < k`, then
`blockHankelSymbol m n f` has rank at most `min (min m K * s) (min n K * t)`. -/
theorem rank_blockHankelSymbol_le_of_coeff_eq_zero (m n K : ℕ) {s t : ℕ}
    {f : ℝ → Matrix (Fin s) (Fin t) ℂ} (hK : ∀ k : ℕ, K < k → fourierCoeffMat f k = 0) :
    (blockHankelSymbol m n f).rank ≤ min (min m K * s) (min n K * t) := by
  refine le_min (rank_blockHankelSymbol_le_row m n K hK) ?_
  rw [← Matrix.rank_transpose, transpose_blockHankelSymbol]
  refine rank_blockHankelSymbol_le_row n m K fun k hk ↦ ?_
  ext b a; simpa [fourierCoeffMat_apply_eq_integral] using congr_fun (congr_fun (hK k hk) a) b

private lemma fourierCoeffMat_finset_sum_exp_smul {s t : ℕ} (S : Finset ℤ)
    (C : ℤ → Matrix (Fin s) (Fin t) ℂ) (k : ℤ) :
    fourierCoeffMat (fun θ ↦ ∑ j ∈ S, Complex.exp ((j : ℂ) * Complex.I * θ) • C j) k =
      if k ∈ S then C k else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, ↓reduceIte]
    exact fourierCoeffMat_zero k
  | insert j S hj ih =>
    have hfun : (fun θ : ℝ ↦ ∑ r ∈ insert j S, Complex.exp ((r : ℂ) * Complex.I * θ) • C r) =
        (fun θ : ℝ ↦ Complex.exp ((j : ℂ) * Complex.I * θ) • C j) +
          (fun θ : ℝ ↦ ∑ r ∈ S, Complex.exp ((r : ℂ) * Complex.I * θ) • C r) := by
      ext θ a b; simp [Finset.sum_insert hj]
    have hcont1 : ∀ a b, IntervalIntegrable
        (fun θ : ℝ ↦ (Complex.exp ((j : ℂ) * Complex.I * θ) • C j) a b)
        volume (-Real.pi) Real.pi := fun a b ↦ Continuous.intervalIntegrable (by fun_prop) _ _
    have hcont2 : ∀ a b, IntervalIntegrable
        (fun θ : ℝ ↦ (∑ r ∈ S, Complex.exp ((r : ℂ) * Complex.I * θ) • C r) a b)
        volume (-Real.pi) Real.pi := fun a b ↦ Continuous.intervalIntegrable (by fun_prop) _ _
    change fourierCoeffMat (fun θ : ℝ ↦ ∑ r ∈ insert j S,
      Complex.exp ((r : ℂ) * Complex.I * θ) • C r) k = _
    rw [hfun, fourierCoeffMat_add_of_entry hcont1 hcont2, fourierCoeffMat_exp_smul, ih]
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · by_cases hkS : k ∈ S <;> simp [hkj, hkS]

private lemma min_mul_le_mul_min (m n K s t : ℕ) :
    min (min m K * s) (min n K * t) ≤ K * min s t := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst]
    exact (min_le_left _ _).trans (Nat.mul_le_mul_right s (min_le_right m K))
  · rw [min_eq_right hts]
    exact (min_le_right _ _).trans (Nat.mul_le_mul_right t (min_le_right n K))

/-- Uniform rank bound for the block Hankel matrix of a matrix-valued trigonometric polynomial
`θ ↦ ∑ j ∈ Finset.Icc (-K : ℤ) K, exp (i j θ) • C j`. -/
theorem rank_blockHankelSymbol_trig_le (m n K : ℕ) {s t : ℕ}
    (C : ℤ → Matrix (Fin s) (Fin t) ℂ) :
    (blockHankelSymbol m n
      (fun θ ↦ ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp ((j : ℂ) * Complex.I * θ) • C j)).rank ≤ K * min s t := by
  have hK : ∀ k : ℕ, K < k →
      fourierCoeffMat (fun θ ↦ ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp ((j : ℂ) * Complex.I * θ) • C j) k = 0 := by
    intro k hk; rw [fourierCoeffMat_finset_sum_exp_smul, ite_eq_right_iff]
    intro hmem; rw [Finset.mem_Icc] at hmem; omega
  exact (rank_blockHankelSymbol_le_of_coeff_eq_zero m n K hK).trans (min_mul_le_mul_min m n K s t)

/-- Uniform rank bound for the block Hankel matrix of any finite matrix-valued trigonometric sum
over `S : Finset ℤ`. -/
theorem rank_blockHankelSymbol_finset_trig_le (m n : ℕ) {s t : ℕ} (S : Finset ℤ)
    (C : ℤ → Matrix (Fin s) (Fin t) ℂ) :
    (blockHankelSymbol m n
      (fun θ ↦ ∑ j ∈ S, Complex.exp ((j : ℂ) * Complex.I * θ) • C j)).rank ≤
        (S.sup fun j ↦ j.natAbs) * min s t := by
  let K : ℕ := S.sup fun j ↦ j.natAbs
  have hK : ∀ k : ℕ, K < k →
      fourierCoeffMat (fun θ ↦ ∑ j ∈ S, Complex.exp ((j : ℂ) * Complex.I * θ) • C j) k = 0 := by
    intro k hk; rw [fourierCoeffMat_finset_sum_exp_smul, ite_eq_right_iff]
    intro hmem
    have hsup : (k : ℤ).natAbs ≤ K := Finset.le_sup (f := fun j : ℤ ↦ j.natAbs) hmem
    simp only [Int.natAbs_natCast] at hsup; omega
  exact (rank_blockHankelSymbol_le_of_coeff_eq_zero m n K hK).trans (min_mul_le_mul_min m n K s t)

end BlockHankelSymbol

/-! ### 4. Anti-Identity Flip Matrices -/

section FlipMatrix

/-- The `n × n` anti-identity (flip) permutation matrix `W_n` with `1` at `(i, Fin.rev i)` and
`0` elsewhere. -/
def flipMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = Fin.rev j then 1 else 0

/-- Definitional expansion of `Matrix.flipMatrix`. -/
theorem flipMatrix_def (n : ℕ) :
    flipMatrix n = Matrix.of fun i j ↦ if i = Fin.rev j then (1 : ℂ) else 0 := rfl

/-- Entry formula for `Matrix.flipMatrix`. -/
@[simp, grind =]
theorem flipMatrix_apply (n : ℕ) (i j : Fin n) :
    flipMatrix n i j = if i = Fin.rev j then 1 else 0 := rfl

/-- `Matrix.flipMatrix n` is symmetric. -/
@[simp]
theorem flipMatrix_transpose (n : ℕ) : (flipMatrix n)ᵀ = flipMatrix n := by
  ext i j; simp only [Matrix.transpose_apply, flipMatrix_apply]
  have hiff : j = Fin.rev i ↔ i = Fin.rev j := by rw [eq_comm, Fin.rev_eq_iff, eq_comm]
  simp [hiff]

/-- `Matrix.flipMatrix n` is Hermitian. -/
theorem flipMatrix_hermitian (n : ℕ) : (flipMatrix n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, flipMatrix_apply]
  have hiff : j = Fin.rev i ↔ i = Fin.rev j := by rw [eq_comm, Fin.rev_eq_iff, eq_comm]
  by_cases h : i = Fin.rev j
  · have h' : j = Fin.rev i := hiff.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), star_one]
  · have h' : j ≠ Fin.rev i := fun h0 ↦ h (hiff.mp h0)
    rw [ite_eq_right_iff.mpr (fun h0 ↦ (h' h0).elim),
      ite_eq_right_iff.mpr (fun h0 ↦ (h h0).elim), star_zero]

/-- `Matrix.flipMatrix n` is an involution under matrix multiplication. -/
@[simp]
theorem flipMatrix_mul_self (n : ℕ) : flipMatrix n * flipMatrix n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, flipMatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i.rev]
  · simp [Fin.rev_eq_iff]
  · intro k _ hk; simp [show i ≠ Fin.rev k from fun h ↦ hk (by rw [h, Fin.rev_rev])]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- `Matrix.flipMatrix n` belongs to the unitary group `U(n)`. -/
theorem flipMatrix_mem_unitaryGroup (n : ℕ) : flipMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose, (flipMatrix_hermitian n).eq, flipMatrix_mul_self])

/-- Left multiplication by `Matrix.flipMatrix m` reverses the row index via `Fin.rev`. -/
theorem flipMatrix_mul_apply {m : ℕ} {κ : Type*} (A : Matrix (Fin m) κ ℂ) (i : Fin m) (j : κ) :
    (flipMatrix m * A) i j = A (Fin.rev i) j := by
  simp only [Matrix.mul_apply, flipMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk; simp [show i ≠ Fin.rev k from fun h ↦ hk (by rw [h, Fin.rev_rev])]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Right multiplication by `Matrix.flipMatrix n` reverses the column index via `Fin.rev`. -/
theorem mul_flipMatrix_apply {n : ℕ} {ι : Type*} (A : Matrix ι (Fin n) ℂ) (i : ι) (j : Fin n) :
    (A * flipMatrix n) i j = A i (Fin.rev j) := by
  simp only [Matrix.mul_apply, flipMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro k _ hk; simp [hk]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The block flip matrix `flipMatrix n ⊗ₖ 1_s` is unitary. -/
theorem flipMatrix_kronecker_one_mem_unitaryGroup (n s : ℕ) :
    flipMatrix n ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ) ∈ Matrix.unitaryGroup (Fin n × Fin s) ℂ :=
  Matrix.kronecker_mem_unitary (flipMatrix_mem_unitaryGroup n) (one_mem _)

/-- Left multiplication by `flipMatrix m ⊗ₖ 1_s` reverses the block row index via `Fin.rev`. -/
theorem flipMatrix_kronecker_one_mul_apply {m s : ℕ} {κ : Type*}
    (A : Matrix (Fin m × Fin s) κ ℂ) (i : Fin m) (a : Fin s) (q : κ) :
    ((flipMatrix m ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) * A) (i, a) q = A (Fin.rev i, a) q := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, flipMatrix_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.rev]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro k _ hk
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : i ≠ Fin.rev k := fun h ↦ hk (by rw [h, Fin.rev_rev]); simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Right multiplication by `flipMatrix n ⊗ₖ 1_t` reverses the block column index via `Fin.rev`.
-/
theorem mul_flipMatrix_kronecker_one_apply {n t : ℕ} {ι : Type*}
    (A : Matrix ι (Fin n × Fin t) ℂ) (p : ι) (j : Fin n) (b : Fin t) :
    (A * (flipMatrix n ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ))) p (j, b) = A p (Fin.rev j, b) := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, flipMatrix_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j.rev]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro k _ hk; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hk]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end FlipMatrix

/-! ### 5. Rectangular Toeplitz–Hankel Splitting and Multi-Block Decomposition -/

section RectangularSplitting

private lemma val_finProdFinEquiv {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p : ℕ) = p.2.1 + n * p.1.1 := rfl

/-- Canonical row-splitting equivalence `(Fin n × Fin s) ⊕ (Fin (m - n) × Fin s) ≃ Fin m × Fin s`
when `n ≤ m`. -/
def rowSplitEquiv (m n s : ℕ) (h : n ≤ m) :
    (Fin n × Fin s) ⊕ (Fin (m - n) × Fin s) ≃ Fin m × Fin s :=
  (Equiv.sumProdDistrib (Fin n) (Fin (m - n)) (Fin s)).symm.trans
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))).prodCongr (Equiv.refl (Fin s)))

/-- Canonical column-splitting equivalence
`(Fin m × Fin t) ⊕ (Fin (n - m) × Fin t) ≃ Fin n × Fin t` when `m ≤ n`. -/
def colSplitEquiv (m n t : ℕ) (h : m ≤ n) :
    (Fin m × Fin t) ⊕ (Fin (n - m) × Fin t) ≃ Fin n × Fin t :=
  (Equiv.sumProdDistrib (Fin m) (Fin (n - m)) (Fin t)).symm.trans
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))).prodCongr (Equiv.refl (Fin t)))

/-- When `n ≤ m`, reindexing the rows of `T_{m,n}(f)` along `Fin n ⊕ Fin (m - n) ≃ Fin m`
splits `T_{m,n}(f)` into the upper square block `T_n(f)` and the lower residual block `X`. -/
theorem blockToeplitzSymbol_fromRows_eq {m n s t : ℕ} (h : n ≤ m)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    (blockToeplitzSymbol m n f).submatrix (rowSplitEquiv m n s h) id =
      Matrix.fromRows (blockToeplitzSymbol n n f)
        ((blockToeplitzSymbol m n f).submatrix
          (fun p : Fin (m - n) × Fin s ↦ (⟨n + p.1.1, by omega⟩, p.2)) id) := by
  ext (⟨i, a⟩ | ⟨i, a⟩) ⟨j, b⟩ <;> simp [blockToeplitzSymbol_apply, rowSplitEquiv]

/-- When `n ≤ m`, right-multiplying the lower residual `X` of `T_{m,n}(f)` by `W_n ⊗ I_t` yields
the rectangular block Hankel matrix `H_{m-n, n}(f)`. -/
theorem lowerBlockToeplitzResidual_mul_flipMatrix {m n s t : ℕ} (h : n ≤ m)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    ((blockToeplitzSymbol m n f).submatrix
        (fun p : Fin (m - n) × Fin s ↦ (⟨n + p.1.1, by omega⟩, p.2)) id) *
        (flipMatrix n ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ)) =
      blockHankelSymbol (m - n) n f := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [mul_flipMatrix_kronecker_one_apply, Matrix.submatrix_apply, id_eq,
    blockToeplitzSymbol_apply, blockHankelSymbol_apply]
  dsimp only [Fin.val_mk]
  congr 2; rw [Fin.val_rev]; have hj : (j : ℕ) + 1 ≤ n := j.isLt; omega

/-- Any rectangular block Hankel matrix `H_{p,q}(f)` is an upper-left submatrix of the square
block Hankel matrix `H_{max p q}(f)`. -/
theorem blockHankelSymbol_eq_submatrix_max (p q : ℕ) {s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    blockHankelSymbol p q f =
      (blockHankelSymbol (max p q) (max p q) f).submatrix
        (Prod.map (Fin.castLE (le_max_left p q)) id)
        (Prod.map (Fin.castLE (le_max_right p q)) id) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [blockHankelSymbol_apply]

/-- Combined rectangular residual identity for `n ≤ m`: `X * (W_n ⊗ I_t)` equals the upper-left
`((m - n) s) × (n t)` submatrix of `H_{max (m - n) n}(f)`. -/
theorem lowerBlockToeplitzResidual_mul_flipMatrix_eq_submatrix_max {m n s t : ℕ} (h : n ≤ m)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    ((blockToeplitzSymbol m n f).submatrix
        (fun p : Fin (m - n) × Fin s ↦ (⟨n + p.1.1, by omega⟩, p.2)) id) *
        (flipMatrix n ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ)) =
      (blockHankelSymbol (max (m - n) n) (max (m - n) n) f).submatrix
        (Prod.map (Fin.castLE (le_max_left _ _)) id)
        (Prod.map (Fin.castLE (le_max_right _ _)) id) := by
  rw [lowerBlockToeplitzResidual_mul_flipMatrix h f, blockHankelSymbol_eq_submatrix_max]

/-- When `m ≤ n`, reindexing the columns of `T_{m,n}(f)` along `Fin m ⊕ Fin (n - m) ≃ Fin n`
splits `T_{m,n}(f)` into the left square block `T_m(f)` and the right residual block `Y`. -/
theorem blockToeplitzSymbol_fromCols_eq {m n s t : ℕ} (h : m ≤ n)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    (blockToeplitzSymbol m n f).submatrix id (colSplitEquiv m n t h) =
      Matrix.fromCols (blockToeplitzSymbol m m f)
        ((blockToeplitzSymbol m n f).submatrix id
          (fun q : Fin (n - m) × Fin t ↦ (⟨m + q.1.1, by omega⟩, q.2))) := by
  ext ⟨i, a⟩ (⟨j, b⟩ | ⟨j, b⟩) <;> simp [blockToeplitzSymbol_apply, colSplitEquiv]

/-- When `m ≤ n`, left-multiplying the right residual `Y` of `T_{m,n}(f)` by `W_m ⊗ I_s` yields
the rectangular block Hankel matrix `H_{m, n-m}(symbolReverse f)`. -/
theorem flipMatrix_mul_rightBlockToeplitzResidual {m n s t : ℕ} (h : m ≤ n)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    (flipMatrix m ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *
        ((blockToeplitzSymbol m n f).submatrix id
          (fun q : Fin (n - m) × Fin t ↦ (⟨m + q.1.1, by omega⟩, q.2))) =
      blockHankelSymbol m (n - m) (symbolReverse f) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [flipMatrix_kronecker_one_mul_apply, Matrix.submatrix_apply, id_eq,
    blockToeplitzSymbol_apply, blockHankelSymbol_apply, fourierCoeffMat_symbolReverse]
  dsimp only [Fin.val_mk]
  congr 2; rw [Fin.val_rev]; have hi : (i : ℕ) + 1 ≤ m := i.isLt; omega

/-- Combined rectangular residual identity for `m ≤ n`: `(W_m ⊗ I_s) * Y` equals the upper-left
`(m s) × ((n - m) t)` submatrix of `H_{max m (n - m)}(symbolReverse f)`. -/
theorem flipMatrix_mul_rightBlockToeplitzResidual_eq_submatrix_max {m n s t : ℕ} (h : m ≤ n)
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    (flipMatrix m ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *
        ((blockToeplitzSymbol m n f).submatrix id
          (fun q : Fin (n - m) × Fin t ↦ (⟨m + q.1.1, by omega⟩, q.2))) =
      (blockHankelSymbol (max m (n - m)) (max m (n - m)) (symbolReverse f)).submatrix
        (Prod.map (Fin.castLE (le_max_left _ _)) id)
        (Prod.map (Fin.castLE (le_max_right _ _)) id) := by
  rw [flipMatrix_mul_rightBlockToeplitzResidual h f, blockHankelSymbol_eq_submatrix_max]

/-- Diagonal `q × q` subblocks (`α.1 = β.1`) of `T_{m₁ q, m₂ q}(f)` equal `T_q(f)`. -/
theorem blockToeplitzSymbol_subblock_diag {m₁ m₂ q s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) {α : Fin m₁} {β : Fin m₂}
    (hαβ : (α : ℕ) = (β : ℕ)) :
    (blockToeplitzSymbol (m₁ * q) (m₂ * q) f).submatrix
        (fun p : Fin q × Fin s ↦ (finProdFinEquiv (α, p.1), p.2))
        (fun r : Fin q × Fin t ↦ (finProdFinEquiv (β, r.1), r.2)) =
      blockToeplitzSymbol q q f := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.submatrix_apply, blockToeplitzSymbol_apply, val_finProdFinEquiv]
  congr 1; rw [hαβ]; push_cast; ring

/-- Strictly lower `q × q` subblocks (`β.1 < α.1`) of `T_{m₁ q, m₂ q}(f)`, right-flipped by
`W_q ⊗ I_t`, equal a `q × q` block submatrix of `H_{m₁ q}(f)`. -/
theorem blockToeplitzSymbol_subblock_lower_mul_flip {m₁ m₂ q s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) {α : Fin m₁} {β : Fin m₂}
    (hβα : (β : ℕ) < (α : ℕ)) :
    ((blockToeplitzSymbol (m₁ * q) (m₂ * q) f).submatrix
        (fun p : Fin q × Fin s ↦ (finProdFinEquiv (α, p.1), p.2))
        (fun r : Fin q × Fin t ↦ (finProdFinEquiv (β, r.1), r.2))) *
        (flipMatrix q ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ)) =
      (blockHankelSymbol (m₁ * q) (m₁ * q) f).submatrix
        (fun p : Fin q × Fin s ↦
          (finProdFinEquiv (⟨(α : ℕ) - (β : ℕ) - 1, by omega⟩, p.1), p.2))
        (fun r : Fin q × Fin t ↦
          (finProdFinEquiv (⟨0, by omega⟩, r.1), r.2)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [mul_flipMatrix_kronecker_one_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    blockToeplitzSymbol_apply, blockHankelSymbol_apply, val_finProdFinEquiv, val_finProdFinEquiv,
    val_finProdFinEquiv, val_finProdFinEquiv, Fin.val_rev]
  dsimp only [Fin.val_mk]
  congr 2
  have hβle : (β : ℕ) + 1 ≤ (α : ℕ) := hβα
  have hj : (j : ℕ) + 1 ≤ q := j.isLt
  have hmul : (((α : ℕ) - (β : ℕ) - 1 : ℕ) : ℤ) = (α : ℤ) - (β : ℤ) - 1 := by omega
  have hrev : ((q - (j.1 + 1) : ℕ) : ℤ) = (q : ℤ) - (j.1 : ℤ) - 1 := by omega
  push_cast; rw [hmul, hrev]; ring

/-- Strictly upper `q × q` subblocks (`α.1 < β.1`) of `T_{m₁ q, m₂ q}(f)`, left-flipped by
`W_q ⊗ I_s`, equal a `q × q` block submatrix of `H_{m₂ q}(symbolReverse f)`. -/
theorem flip_mul_blockToeplitzSymbol_subblock_upper {m₁ m₂ q s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) {α : Fin m₁} {β : Fin m₂}
    (hαβ : (α : ℕ) < (β : ℕ)) :
    (flipMatrix q ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *
      ((blockToeplitzSymbol (m₁ * q) (m₂ * q) f).submatrix
        (fun p : Fin q × Fin s ↦ (finProdFinEquiv (α, p.1), p.2))
        (fun r : Fin q × Fin t ↦ (finProdFinEquiv (β, r.1), r.2))) =
      (blockHankelSymbol (m₂ * q) (m₂ * q) (symbolReverse f)).submatrix
        (fun p : Fin q × Fin s ↦ (finProdFinEquiv (⟨0, by omega⟩, p.1), p.2))
        (fun r : Fin q × Fin t ↦
          (finProdFinEquiv (⟨(β : ℕ) - (α : ℕ) - 1, by omega⟩, r.1), r.2)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [flipMatrix_kronecker_one_mul_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    blockToeplitzSymbol_apply, blockHankelSymbol_apply, fourierCoeffMat_symbolReverse,
    val_finProdFinEquiv, val_finProdFinEquiv, val_finProdFinEquiv, val_finProdFinEquiv,
    Fin.val_rev]
  dsimp only [Fin.val_mk]
  congr 2
  have hαle : (α : ℕ) + 1 ≤ (β : ℕ) := hαβ
  have hi : (i : ℕ) + 1 ≤ q := i.isLt
  have hmul : (((β : ℕ) - (α : ℕ) - 1 : ℕ) : ℤ) = (β : ℤ) - (α : ℤ) - 1 := by omega
  have hrev : ((q - (i.1 + 1) : ℕ) : ℤ) = (q : ℤ) - (i.1 : ℤ) - 1 := by omega
  push_cast; rw [hmul, hrev]; ring

/-- Canonical block-index equivalence `Fin m × (Fin q × Fin s) ≃ Fin (m * q) × Fin s`. -/
def mulBlockEquiv (m q s : ℕ) : Fin m × (Fin q × Fin s) ≃ Fin (m * q) × Fin s :=
  (Equiv.prodAssoc (Fin m) (Fin q) (Fin s)).symm.trans
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin s)))

/-- Reindexing `T_{m q}(f)` into `m × m` blocks of size `(q s) × (q t)` splits off the diagonal
tensor `I_m ⊗ₖ T_q(f)` and leaves a sum of off-diagonal flipped block Hankel pieces. -/
theorem blockToeplitzSymbol_mul_sub_one_kronecker_eq_sum (m q : ℕ) {s t : ℕ}
    (f : ℝ → Matrix (Fin s) (Fin t) ℂ) :
    ((blockToeplitzSymbol (m * q) (m * q) f).submatrix
        (mulBlockEquiv m q s) (mulBlockEquiv m q t)) -
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ blockToeplitzSymbol q q f) =
      ∑ α : Fin m, ∑ β ∈ Finset.univ.filter (fun β : Fin m ↦ β ≠ α),
        Matrix.of fun (r : Fin m × (Fin q × Fin s)) (c : Fin m × (Fin q × Fin t)) ↦
          if r.1 = α ∧ c.1 = β then
            (blockToeplitzSymbol (m * q) (m * q) f)
              (finProdFinEquiv (α, r.2.1), r.2.2)
              (finProdFinEquiv (β, c.2.1), c.2.2)
          else 0 := by
  ext ⟨α₀, p⟩ ⟨β₀, r⟩
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.of_apply]
  have hmbe_s (x : Fin m) (y : Fin q × Fin s) :
      mulBlockEquiv m q s (x, y) = (finProdFinEquiv (x, y.1), y.2) := rfl
  have hmbe_t (x : Fin m) (y : Fin q × Fin t) :
      mulBlockEquiv m q t (x, y) = (finProdFinEquiv (x, y.1), y.2) := rfl
  rw [hmbe_s, hmbe_t, Finset.sum_eq_single α₀]
  · by_cases hEq : α₀ = β₀
    · subst hEq; simp only [↓reduceIte, one_mul]
      have hdiag := congr_fun (congr_fun
        (blockToeplitzSymbol_subblock_diag f (m₁ := m) (m₂ := m) (q := q)
          (α := α₀) (β := α₀) rfl) p) r
      simp only [Matrix.submatrix_apply] at hdiag
      rw [hdiag, sub_self]; symm; refine Finset.sum_eq_zero fun β hβ ↦ ?_
      rw [Finset.mem_filter] at hβ; simp [Ne.symm hβ.2]
    · simp only [hEq, ↓reduceIte, zero_mul, sub_zero]; symm; rw [Finset.sum_eq_single β₀]
      · simp
      · intro β _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hEq⟩)).elim
  · intro α _ hne; refine Finset.sum_eq_zero fun β _ ↦ ?_; simp [Ne.symm hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end RectangularSplitting

/-! ### 6. Strided Permutation Matrices -/

section BlockStridedPerm

/-- Canonical index equivalence permuting `(Fin p × (Fin ν × Fin μ))` to
`(Fin ν × (Fin p × Fin μ))` via `(i, (α, a)) ↦ (α, (i, a))`. -/
def stridedPermEquiv (p ν μ : ℕ) :
    Fin p × (Fin ν × Fin μ) ≃ Fin ν × (Fin p × Fin μ) :=
  ⟨fun x ↦ (x.2.1, (x.1, x.2.2)), fun y ↦ (y.2.1, (y.1, y.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation formula for `Matrix.stridedPermEquiv`. -/
@[simp]
theorem stridedPermEquiv_apply (p ν μ : ℕ) (i : Fin p) (α : Fin ν) (a : Fin μ) :
    stridedPermEquiv p ν μ (i, (α, a)) = (α, (i, a)) := rfl

/-- Inverse evaluation formula for `Matrix.stridedPermEquiv`. -/
@[simp]
theorem stridedPermEquiv_symm_apply (p ν μ : ℕ) (α : Fin ν) (i : Fin p) (a : Fin μ) :
    (stridedPermEquiv p ν μ).symm (α, (i, a)) = (i, (α, a)) := rfl

/-- The strided block permutation matrix `Π_{p,ν,μ}` permuting `(Fin p × (Fin ν × Fin μ))` to
`(Fin ν × (Fin p × Fin μ))`. -/
def blockStridedPerm (p ν μ : ℕ) :
    Matrix (Fin p × (Fin ν × Fin μ)) (Fin ν × (Fin p × Fin μ)) ℂ :=
  Matrix.of fun r c ↦ if stridedPermEquiv p ν μ r = c then 1 else 0

/-- Definitional expansion of `Matrix.blockStridedPerm`. -/
theorem blockStridedPerm_def (p ν μ : ℕ) :
    blockStridedPerm p ν μ =
      Matrix.of fun r c ↦ if stridedPermEquiv p ν μ r = c then (1 : ℂ) else 0 := rfl

/-- Entry formula for `Matrix.blockStridedPerm`. -/
@[simp, grind =]
theorem blockStridedPerm_apply (p ν μ : ℕ)
    (r : Fin p × (Fin ν × Fin μ)) (c : Fin ν × (Fin p × Fin μ)) :
    blockStridedPerm p ν μ r c = if stridedPermEquiv p ν μ r = c then 1 else 0 := rfl

/-- Componentwise entry formula for `Matrix.blockStridedPerm`. -/
theorem blockStridedPerm_apply_prod (p ν μ : ℕ)
    (i j : Fin p) (α β : Fin ν) (a b : Fin μ) :
    blockStridedPerm p ν μ (i, (α, a)) (β, (j, b)) =
      if α = β ∧ i = j ∧ a = b then 1 else 0 := by
  simp [blockStridedPerm_apply, Prod.ext_iff]

/-- Since `Matrix.blockStridedPerm` has entries in `{0, 1}`, its conjugate transpose equals its
transpose. -/
@[simp]
theorem conjTranspose_blockStridedPerm_eq_transpose (p ν μ : ℕ) :
    (blockStridedPerm p ν μ)ᴴ = (blockStridedPerm p ν μ)ᵀ := by
  ext c r
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, blockStridedPerm_apply,
    RCLike.star_def]
  split_ifs <;> simp

/-- `Π_{p,ν,μ} * Π_{p,ν,μ}ᵀ = 1`. -/
@[simp]
theorem blockStridedPerm_mul_transpose (p ν μ : ℕ) :
    blockStridedPerm p ν μ * (blockStridedPerm p ν μ)ᵀ = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockStridedPerm_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (stridedPermEquiv p ν μ r₁)]
  · simp [eq_comm]
  · intro c _ hc; simp [Ne.symm hc]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- `Π_{p,ν,μ}ᵀ * Π_{p,ν,μ} = 1`. -/
@[simp]
theorem blockStridedPerm_transpose_mul (p ν μ : ℕ) :
    (blockStridedPerm p ν μ)ᵀ * blockStridedPerm p ν μ = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockStridedPerm_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((stridedPermEquiv p ν μ).symm c₁)]
  · simp
  · intro r _ hr
    have hne : stridedPermEquiv p ν μ r ≠ c₁ := fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Reindexing `Matrix.blockStridedPerm p ν μ` to any common index type `ι` yields a unitary
matrix. -/
theorem reindex_blockStridedPerm_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p ν μ : ℕ) (e₁ : Fin p × (Fin ν × Fin μ) ≃ ι) (e₂ : Fin ν × (Fin p × Fin μ) ≃ ι) :
    Matrix.reindex e₁ e₂ (blockStridedPerm p ν μ) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.reindex_apply,
    Matrix.conjTranspose_submatrix, conjTranspose_blockStridedPerm_eq_transpose,
    Matrix.submatrix_mul_equiv, blockStridedPerm_mul_transpose, Matrix.submatrix_one_equiv]

/-- Canonical square embedding of `Matrix.blockStridedPerm p ν μ` into
`Matrix (Fin (p * (ν * μ))) (Fin (p * (ν * μ))) ℂ` is unitary. -/
theorem blockStridedPerm_mem_unitaryGroup (p ν μ : ℕ) :
    Matrix.reindex
        (((Equiv.refl (Fin p)).prodCongr finProdFinEquiv).trans finProdFinEquiv)
        ((((Equiv.refl (Fin ν)).prodCongr finProdFinEquiv).trans finProdFinEquiv).trans
          (finCongr (mul_left_comm ν p μ)))
        (blockStridedPerm p ν μ) ∈ Matrix.unitaryGroup (Fin (p * (ν * μ))) ℂ :=
  reindex_blockStridedPerm_mem_unitaryGroup p ν μ _ _

/-- `Matrix.blockStridedPerm` equals `Matrix.kroneckerComm ℂ (Fin p) (Fin ν) ⊗ₖ 1_μ` up to
associativity of product indices. -/
theorem blockStridedPerm_eq_kroneckerComm (p ν μ : ℕ) :
    blockStridedPerm p ν μ =
      Matrix.reindex (Equiv.prodAssoc (Fin p) (Fin ν) (Fin μ))
        (Equiv.prodAssoc (Fin ν) (Fin p) (Fin μ))
        (Matrix.kroneckerComm ℂ (Fin p) (Fin ν) ⊗ₖ (1 : Matrix (Fin μ) (Fin μ) ℂ)) := by
  ext ⟨i, ⟨α, a⟩⟩ ⟨β, ⟨j, b⟩⟩
  simp only [blockStridedPerm_apply_prod, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerComm_apply,
    Matrix.one_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases hi : i = j <;> by_cases hα : α = β <;> by_cases ha : a = b <;>
    simp [hi, hα, ha]

/-- Stacked Kronecker characterization of `Matrix.blockStridedPerm`:
`Π_{p,ν,μ} = [I_ν ⊗ e_1^T; ...; I_ν ⊗ e_p^T] ⊗ I_μ`. -/
theorem blockStridedPerm_eq_kronecker (p ν μ : ℕ) :
    blockStridedPerm p ν μ =
      Matrix.reindex (Equiv.prodAssoc (Fin p) (Fin ν) (Fin μ))
        (Equiv.prodAssoc (Fin ν) (Fin p) (Fin μ))
        ((Matrix.of fun (r : Fin p × Fin ν) (c : Fin ν × Fin p) ↦
          ((1 : Matrix (Fin ν) (Fin ν) ℂ) ⊗ₖ
            Matrix.of fun (_ : Fin 1) j ↦ if r.1 = j then (1 : ℂ) else 0)
            (r.2, 0) c) ⊗ₖ (1 : Matrix (Fin μ) (Fin μ) ℂ)) := by
  rw [blockStridedPerm_eq_kroneckerComm]
  congr 1; congr 1
  ext ⟨i, α⟩ ⟨β, j⟩
  simp only [Matrix.kroneckerComm_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases hi : i = j <;> by_cases hα : α = β <;> simp [hi, hα]

/-- Left multiplication by `Matrix.blockStridedPerm p ν μ` pulls `(i, (α, a))` to `(α, (i, a))`.
-/
theorem blockStridedPerm_mul_apply {p ν μ : ℕ} {κ : Type*}
    (B : Matrix (Fin ν × (Fin p × Fin μ)) κ ℂ) (i : Fin p) (α : Fin ν) (a : Fin μ) (q : κ) :
    (blockStridedPerm p ν μ * B) (i, (α, a)) q = B (α, (i, a)) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (α, (i, a))]
  · simp
  · intro c _ hc; simp [blockStridedPerm_apply, hc.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Right multiplication by `(Matrix.blockStridedPerm p ν μ)ᵀ` pulls `(j, (β, b))` to
`(β, (j, b))`. -/
theorem mul_transpose_blockStridedPerm_apply {p ν μ : ℕ} {ι : Type*}
    (C : Matrix ι (Fin ν × (Fin p × Fin μ)) ℂ) (r : ι) (j : Fin p) (β : Fin ν) (b : Fin μ) :
    (C * (blockStridedPerm p ν μ)ᵀ) r (j, (β, b)) = C r (β, (j, b)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (β, (j, b))]
  · simp
  · intro c _ hc; simp [Matrix.transpose_apply, blockStridedPerm_apply, hc.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Entrywise block-Toeplitz rearrangement under `Matrix.blockStridedPerm`: conjugating a `ν × ν`
block matrix `A` with blocks `T_p(F α β)` yields the Fourier-coefficient entries of the assembled
`(ν s) × (ν t)` symbol `F`. -/
theorem blockStridedPerm_mul_blockMatrix_mul_transpose_apply {p ν s t : ℕ}
    (F : Fin ν → Fin ν → ℝ → Matrix (Fin s) (Fin t) ℂ)
    (A : Matrix (Fin ν × (Fin p × Fin s)) (Fin ν × (Fin p × Fin t)) ℂ)
    (hA : ∀ α β i a j b, A (α, (i, a)) (β, (j, b)) =
      blockToeplitzSymbol p p (F α β) (i, a) (j, b))
    (i j : Fin p) (α β : Fin ν) (a : Fin s) (b : Fin t) :
    (blockStridedPerm p ν s * A * (blockStridedPerm p ν t)ᵀ) (i, (α, a)) (j, (β, b)) =
      fourierCoeffMat (F α β) ((i : ℤ) - (j : ℤ)) a b := by
  rw [mul_transpose_blockStridedPerm_apply, blockStridedPerm_mul_apply, hA,
    blockToeplitzSymbol_apply]

/-- Strided block-Toeplitz rearrangement identity: for `A` whose `(α, β)` block is
`T_p(F α β)`, `Π_{p,ν,s} A Π_{p,ν,t}^T` (reindexed along `Fin ν × Fin s ≃ Fin (ν * s)` and
`Fin ν × Fin t ≃ Fin (ν * t)`) equals `T_p(F)`. -/
theorem blockStridedPerm_mul_blockMatrix_mul_transpose {p ν s t : ℕ}
    (F : Fin ν → Fin ν → ℝ → Matrix (Fin s) (Fin t) ℂ)
    (A : Matrix (Fin ν × (Fin p × Fin s)) (Fin ν × (Fin p × Fin t)) ℂ)
    (hA : ∀ α β i a j b, A (α, (i, a)) (β, (j, b)) =
      blockToeplitzSymbol p p (F α β) (i, a) (j, b)) :
    (blockStridedPerm p ν s * A * (blockStridedPerm p ν t)ᵀ).reindex
        ((Equiv.refl (Fin p)).prodCongr finProdFinEquiv)
        ((Equiv.refl (Fin p)).prodCongr finProdFinEquiv) =
      blockToeplitzSymbol p p fun θ ↦
        (Matrix.of fun (p₁ : Fin ν × Fin s) (p₂ : Fin ν × Fin t) ↦
          F p₁.1 p₂.1 θ p₁.2 p₂.2).reindex finProdFinEquiv finProdFinEquiv := by
  ext ⟨i, u⟩ ⟨j, v⟩
  obtain ⟨⟨α, a⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨β, b⟩, rfl⟩ := finProdFinEquiv.surjective v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply, blockToeplitzSymbol_apply]
  rw [blockStridedPerm_mul_blockMatrix_mul_transpose_apply F A hA, fourierCoeffMat_apply,
    fourierCoeffMat_apply]
  congr 1; ext θ; simp

end BlockStridedPerm

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `1 × 2` trigonometric matrix symbol used for rectangular Toeplitz–Hankel splitting
and rank non-vacuity checks. -/
def witnessRectSymbol (θ : ℝ) : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ b ↦
    if b = 0 then (1 : ℂ) + Complex.exp (Complex.I * θ)
    else (3 : ℂ) + (2 : ℂ) * Complex.exp (-(1 : ℂ) * Complex.I * θ)

private def witnessRectCoeff (j : ℤ) : Matrix (Fin 1) (Fin 2) ℂ :=
  if j = 0 then !![1, 3] else if j = 1 then !![1, 0] else !![0, 2]

private lemma witnessRectSymbol_eq_sum :
    witnessRectSymbol =
      fun θ : ℝ ↦ ∑ j ∈ Finset.Icc (-1 : ℤ) 1,
        Complex.exp ((j : ℂ) * Complex.I * (θ : ℂ)) • witnessRectCoeff j := by
  ext θ i b
  fin_cases i
  have hIcc : Finset.Icc (-1 : ℤ) 1 = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, witnessRectSymbol, witnessRectCoeff,
    Matrix.of_apply]
  fin_cases b
  · norm_num
  · norm_num; ring

/-- Concrete rectangular witness (`m = 3, n = 2, s = 1, t = 2`): verifies explicit nonzero entries
of `blockToeplitzSymbol`, `blockHankelSymbol`, the flipped residual identity
`X * (flipMatrix 2 ⊗ₖ 1) = blockHankelSymbol 1 2 f`, and the sharp Hankel rank `1 ≤ 1 * min 1 2`.
-/
theorem blockToeplitz_hankel_fin_two_three_witness :
    blockToeplitzSymbol 2 2 witnessRectSymbol (0, 0) (0, 0) = 1 ∧
      blockToeplitzSymbol 2 2 witnessRectSymbol (1, 0) (0, 0) = 1 ∧
      blockToeplitzSymbol 3 2 witnessRectSymbol (2, 0) (1, 0) = 1 ∧
      ((blockToeplitzSymbol 3 2 witnessRectSymbol).submatrix
          (fun p : Fin (3 - 2) × Fin 1 ↦ (⟨2 + p.1.1, by omega⟩, p.2)) id) *
          (flipMatrix 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        blockHankelSymbol 1 2 witnessRectSymbol ∧
      blockHankelSymbol 2 2 witnessRectSymbol (0, 0) (0, 0) = 1 ∧
      (blockHankelSymbol 2 2 witnessRectSymbol).rank = 1 := by
  have hfc (k : ℤ) : fourierCoeffMat witnessRectSymbol k =
      if k ∈ Finset.Icc (-1 : ℤ) 1 then witnessRectCoeff k else 0 := by
    rw [witnessRectSymbol_eq_sum]
    exact fourierCoeffMat_finset_sum_exp_smul (Finset.Icc (-1 : ℤ) 1) witnessRectCoeff k
  have h0 : fourierCoeffMat witnessRectSymbol 0 0 0 = 1 := by rw [hfc]; simp [witnessRectCoeff]
  have h1 : fourierCoeffMat witnessRectSymbol 1 0 0 = 1 := by rw [hfc]; simp [witnessRectCoeff]
  have hrank : (blockHankelSymbol 2 2 witnessRectSymbol).rank = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := rank_blockHankelSymbol_trig_le 2 2 1 witnessRectCoeff
      have hsum : (fun θ : ℝ ↦ ∑ j ∈ Finset.Icc (-(1 : ℕ) : ℤ) ((1 : ℕ) : ℤ),
          Complex.exp ((j : ℂ) * Complex.I * θ) • witnessRectCoeff j) = witnessRectSymbol := by
        simpa using witnessRectSymbol_eq_sum.symm
      rw [hsum] at hle; simpa using hle
    · rw [Nat.one_le_iff_ne_zero, ne_eq, Matrix.rank, Submodule.finrank_eq_zero,
        LinearMap.range_eq_bot]
      intro hbot
      have hv := congr_fun (LinearMap.congr_fun hbot (Pi.single (0, 0) 1)) (0, 0)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        LinearMap.zero_apply, Pi.zero_apply] at hv
      rw [Finset.sum_eq_single (0 : Fin 2), Finset.sum_eq_single (0 : Fin 2)] at hv
      · simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Pi.single_eq_same, mul_one,
          blockHankelSymbol_apply] at hv
        rw [h1] at hv; exact one_ne_zero hv
      · intro b _ hb; simp [Prod.ext_iff, hb]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · intro j _ hj; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [Prod.ext_iff, hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  exact ⟨by simpa [blockToeplitzSymbol_apply] using h0,
    by simpa [blockToeplitzSymbol_apply] using h1, by simpa [blockToeplitzSymbol_apply] using h1,
    lowerBlockToeplitzResidual_mul_flipMatrix (by omega) witnessRectSymbol,
    by simpa [blockHankelSymbol_apply] using h1, hrank⟩

/-- Concrete `2 × 2` block family of `1 × 2` matrix symbols for verifying strided block
rearrangement. -/
def witnessStridedF (α β : Fin 2) (θ : ℝ) : Matrix (Fin 1) (Fin 2) ℂ :=
  if α = 0 ∧ β = 0 then !![2, 1]
  else if α = 0 ∧ β = 1 then !![Complex.exp (Complex.I * θ), 0]
  else if α = 1 ∧ β = 0 then !![Complex.exp (-(1 : ℂ) * Complex.I * θ), 1]
  else !![3, Complex.exp (Complex.I * θ)]

/-- Concrete strided-permutation witness (`ν = 2, p = 2, s = 1, t = 2`): verifies unitarity of
`blockStridedPerm`, exact block-Toeplitz rearrangement `Π_{2,2,1} A Π_{2,2,2}^T = T_2(F)`, and
nonzero off-diagonal Fourier entries. -/
theorem blockStridedPerm_fin_two_witness :
    let A : Matrix (Fin 2 × (Fin 2 × Fin 1)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
      Matrix.of fun p q ↦ blockToeplitzSymbol 2 2 (witnessStridedF p.1 q.1) p.2 q.2
    (Matrix.reindex
        (((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv)
        ((((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv).trans
          (finCongr (mul_left_comm 2 2 1)))
        (blockStridedPerm 2 2 1) ∈ Matrix.unitaryGroup (Fin (2 * (2 * 1))) ℂ) ∧
      ((blockStridedPerm 2 2 1 * A * (blockStridedPerm 2 2 2)ᵀ).reindex
          ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv)
          ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv) =
        blockToeplitzSymbol 2 2 fun θ ↦
          (Matrix.of fun (p₁ : Fin 2 × Fin 1) (p₂ : Fin 2 × Fin 2) ↦
            witnessStridedF p₁.1 p₂.1 θ p₁.2 p₂.2).reindex finProdFinEquiv finProdFinEquiv) ∧
      (blockStridedPerm 2 2 1 * A * (blockStridedPerm 2 2 2)ᵀ) (1, (0, 0)) (0, (1, 0)) = 1 := by
  dsimp only
  let A : Matrix (Fin 2 × (Fin 2 × Fin 1)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    Matrix.of fun p q ↦ blockToeplitzSymbol 2 2 (witnessStridedF p.1 q.1) p.2 q.2
  have hA : ∀ α β i a j b, A (α, (i, a)) (β, (j, b)) =
      blockToeplitzSymbol 2 2 (witnessStridedF α β) (i, a) (j, b) := fun _ _ _ _ _ _ ↦ rfl
  have h01 : (blockStridedPerm 2 2 1 * A * (blockStridedPerm 2 2 2)ᵀ)
      (1, (0, 0)) (0, (1, 0)) = 1 := by
    rw [blockStridedPerm_mul_blockMatrix_mul_transpose_apply witnessStridedF A hA]
    have heq : witnessStridedF 0 1 =
        fun θ : ℝ ↦ Complex.exp (((1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) •
          (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) := by
      ext θ i b; fin_cases i; fin_cases b <;> simp [witnessStridedF]
    rw [heq, fourierCoeffMat_exp_smul]; simp
  exact ⟨blockStridedPerm_mem_unitaryGroup 2 2 1,
    blockStridedPerm_mul_blockMatrix_mul_transpose witnessStridedF A hA, h01⟩

end Witnesses

end Matrix
