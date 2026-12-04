module

public import PaperLib.NumberTheory.UnitaryShimura.SiegelFourier.BruhatCellRank
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Hermitian Trace Pairing, Additive Characters, and Dual-Lattice Fourier Periodicity

Harmonic analysis on the Hermitian translation radical $N_n \simeq \mathrm{Herm}_n(\mathbb{C})$ and
holomorphic Fourier modes on the Hermitian upper half-space $\mathcal{H}_n$:

1. The Hermitian trace pairing `hermitianTracePairing T X = Tr(T X)`, its reality on pairs of
   Hermitian matrices (`im_hermitianTracePairing_eq_zero`), Hilbert--Schmidt positivity
   `Re Tr(T^2) = ∑_{i, j} ‖T_{i, j}‖^2 ≥ 0`, and strict cone positivity `Re Tr(T Y) > 0` for
   nonzero positive-semidefinite `T` against positive-definite `Y`.
2. The additive character `hermitianAddChar T X = exp(2 π i Tr(T X))` and holomorphic Fourier mode
   `hermitianFourierMode T Z = exp(2 π i Tr(T Z))`, character homomorphism laws, unit modulus on
   Hermitian arguments, Levi congruence equivariance `ψ_T(A X Aᴴ) = ψ_{Aᴴ T A}(X)`, tube-domain
   amplitude-phase factorization, and strict exponential decay `‖q_T(Z)‖ < 1` on `ℋ_n`.
3. Dual-integral Hermitian lattices `IsDualIntegralHermitian`, the Gaussian-integer Hermitian
   lattice `gaussianIntHermitianLattice`, Fourier periodicity under lattice translations, discrete
   `ZMod N` character orthogonality extracting diagonal Fourier modes, and sharpness counterexamples
   for half-integral frequencies.

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HermitianSiegelFourier.hermitianTracePairing`
- `UnitaryShimura.HermitianSiegelFourier.im_hermitianTracePairing_eq_zero`
- `UnitaryShimura.HermitianSiegelFourier.re_hermitianTracePairing_self_eq_zero_iff`
- `UnitaryShimura.HermitianSiegelFourier.re_hermitianTracePairing_pos_of_posSemidef_posDef`
- `UnitaryShimura.HermitianSiegelFourier.hermitianAddChar`
- `UnitaryShimura.HermitianSiegelFourier.hermitianFourierMode`
- `UnitaryShimura.HermitianSiegelFourier.hermitianAddChar_levi_congr`
- `UnitaryShimura.HermitianSiegelFourier.hermitianFourierMode_eq_addChar_mul_decay`
- `UnitaryShimura.HermitianSiegelFourier.norm_hermitianFourierMode_lt_one`
- `UnitaryShimura.HermitianSiegelFourier.IsDualIntegralHermitian`
- `UnitaryShimura.HermitianSiegelFourier.gaussianIntHermitianLattice`
- `UnitaryShimura.HermitianSiegelFourier.hermitianFourierMode_periodic`
- `UnitaryShimura.HermitianSiegelFourier.sum_diagonalZMod_hermitianAddChar_eq_ite`
- `UnitaryShimura.HermitianSiegelFourier.halfIdentity_not_periodic_on_one`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Section 18.2-18.5 (`\label{sec:hsf-lattice-fourier-period}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 1.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HermitianSiegelFourier

open Complex Matrix Unitary
open scoped ComplexOrder Real

/-! ### 1. Reality and Positivity of the Hermitian Trace Pairing -/

/-- Hermitian trace pairing `⟨T, X⟩_H = Tr(T * X)` on `n × n` complex matrices. -/
def hermitianTracePairing {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (T * X)

theorem hermitianTracePairing_def {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianTracePairing T X = Matrix.trace (T * X) :=
  rfl

@[scoped simp]
theorem hermitianTracePairing_zero_left {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianTracePairing 0 X = 0 := by
  simp [hermitianTracePairing]

@[scoped simp]
theorem hermitianTracePairing_zero_right {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    hermitianTracePairing T 0 = 0 := by
  simp [hermitianTracePairing]

theorem hermitianTracePairing_add_left {n : ℕ} (T₁ T₂ X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianTracePairing (T₁ + T₂) X =
      hermitianTracePairing T₁ X + hermitianTracePairing T₂ X := by
  simp [hermitianTracePairing, Matrix.add_mul]

theorem hermitianTracePairing_add_right {n : ℕ} (T X₁ X₂ : Matrix (Fin n) (Fin n) ℂ) :
    hermitianTracePairing T (X₁ + X₂) =
      hermitianTracePairing T X₁ + hermitianTracePairing T X₂ := by
  simp [hermitianTracePairing, Matrix.mul_add]

theorem hermitianTracePairing_comm {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianTracePairing T X = hermitianTracePairing X T := by
  rw [hermitianTracePairing_def, hermitianTracePairing_def, Matrix.trace_mul_comm]

@[scoped simp]
theorem hermitianTracePairing_one_left {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianTracePairing 1 X = Matrix.trace X := by
  simp [hermitianTracePairing]

/-- Evaluation of `hermitianTracePairing` on `(I_n, I_n)` equals `n`. -/
theorem hermitianTracePairing_one_one (n : ℕ) :
    hermitianTracePairing (1 : Matrix (Fin n) (Fin n) ℂ) 1 = (n : ℂ) := by
  simp [hermitianTracePairing]

/-- On pairs of Hermitian matrices, `Tr(T X)` equals its complex conjugate. -/
theorem star_hermitianTracePairing_eq {n : ℕ} {T X : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (hX : X.IsHermitian) :
    star (hermitianTracePairing T X) = hermitianTracePairing T X := by
  rw [hermitianTracePairing_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    hX.eq, hT.eq, Matrix.trace_mul_comm]

/-- For Hermitian matrices `T` and `X`, the imaginary part of `Tr(T X)` vanishes. -/
theorem im_hermitianTracePairing_eq_zero {n : ℕ} {T X : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (hX : X.IsHermitian) :
    (hermitianTracePairing T X).im = 0 := by
  have hst := star_hermitianTracePairing_eq hT hX
  have him := congrArg Complex.im hst
  simp only [star_def, Complex.conj_im] at him
  linarith

/-- For Hermitian matrices `T` and `X`, `Tr(T X)` equals the cast of its real part. -/
theorem hermitianTracePairing_eq_re {n : ℕ} {T X : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (hX : X.IsHermitian) :
    hermitianTracePairing T X = ((hermitianTracePairing T X).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [im_hermitianTracePairing_eq_zero hT hX]

/-- Hilbert--Schmidt formula `Re Tr(T^2) = ∑ i, ∑ j, ‖T i j‖^2` for Hermitian `T`. -/
theorem re_hermitianTracePairing_self_eq_sum_norm_sq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) :
    (hermitianTracePairing T T).re = ∑ i : Fin n, ∑ j : Fin n, ‖T i j‖ ^ 2 := by
  have hmul : T * T = T * Tᴴ := by rw [hT.eq]
  rw [hermitianTracePairing_def, hmul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- For Hermitian `T`, `Re Tr(T^2) ≥ 0`. -/
theorem re_hermitianTracePairing_self_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) :
    0 ≤ (hermitianTracePairing T T).re := by
  rw [re_hermitianTracePairing_self_eq_sum_norm_sq hT]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Positive definiteness of the Hilbert--Schmidt pairing: `Re Tr(T^2) = 0 ↔ T = 0`. -/
theorem re_hermitianTracePairing_self_eq_zero_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) :
    (hermitianTracePairing T T).re = 0 ↔ T = 0 := by
  rw [re_hermitianTracePairing_self_eq_sum_norm_sq hT]
  constructor
  · intro h0
    have hall1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg ‖T i j‖))).mp h0
    ext i j
    have hall2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => sq_nonneg ‖T i k‖)).mp (hall1 i (Finset.mem_univ i))
    have hsq := hall2 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    simp

/-- Strict cone positivity: for nonzero positive-semidefinite `T` and positive-definite `Y`,
`Re Tr(T Y) > 0`. -/
theorem re_hermitianTracePairing_pos_of_posSemidef_posDef {n : ℕ}
    {T Y : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.PosSemidef) (hT_ne : T ≠ 0) (hY : Y.PosDef) :
    0 < (hermitianTracePairing T Y).re := by
  classical
  let U := hT.1.eigenvectorUnitary
  let Umat : Matrix (Fin n) (Fin n) ℂ := U
  let d : Fin n → ℝ := hT.1.eigenvalues
  have hspec : T = Umat * Matrix.diagonal (fun i => (d i : ℂ)) * Umatᴴ := by
    simpa [U, Umat, d, conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hT.1.spectral_theorem
  have hU_unit : IsUnit Umat := Unitary.isUnit_coe
  let Y' : Matrix (Fin n) (Fin n) ℂ := Umatᴴ * Y * Umat
  have hY' : Y'.PosDef := (hU_unit.posDef_star_left_conjugate_iff).mpr hY
  have htr : hermitianTracePairing T Y =
      ∑ i : Fin n, (d i : ℂ) * Y' i i := by
    rw [hermitianTracePairing_def, hspec]
    calc
      Matrix.trace (Umat * Matrix.diagonal (fun i => (d i : ℂ)) * Umatᴴ * Y)
          = Matrix.trace ((Matrix.diagonal (fun i => (d i : ℂ)) * Umatᴴ * Y) * Umat) := by
            simp only [Matrix.mul_assoc]
            rw [Matrix.trace_mul_comm Umat]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.diagonal (fun i => (d i : ℂ)) * Y') := by
            simp only [Y', Matrix.mul_assoc]
      _ = ∑ i : Fin n, (d i : ℂ) * Y' i i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have hre : (hermitianTracePairing T Y).re = ∑ i : Fin n, d i * (Y' i i).re := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Complex.mul_re]
  rw [hre]
  have hd_nonneg : ∀ i : Fin n, 0 ≤ d i := hT.eigenvalues_nonneg
  have hY'_pos : ∀ i : Fin n, 0 < (Y' i i).re := by
    intro i
    have hv_ne : (Pi.single i (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
      intro h
      have h1 := congrFun h i
      simp at h1
    have hdot := hY'.re_dotProduct_pos hv_ne
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Y' *ᵥ Pi.single i 1) = Y' i i := by
      simp [dotProduct, Pi.single_apply]
    simpa [hval] using hdot
  have hex : ∃ i₀ : Fin n, 0 < d i₀ := by
    by_contra hall
    push Not at hall
    have hd_zero : d = 0 := by
      ext i
      exact le_antisymm (hall i) (hd_nonneg i)
    have hT0 : T = 0 := by
      rw [hspec, hd_zero]
      simp
    exact hT_ne hT0
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (hd_nonneg i) (le_of_lt (hY'_pos i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hY'_pos i₀)⟩

/-! ### 2. Additive Characters and Holomorphic Modes on the Tube Domain -/

/-- Hermitian additive character `ψ_T(X) = exp(2 π i Tr(T X))`. -/
def hermitianAddChar {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * hermitianTracePairing T X)

theorem hermitianAddChar_def {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianAddChar T X = Complex.exp (2 * Real.pi * I * hermitianTracePairing T X) :=
  rfl

/-- Holomorphic Fourier mode `q_T(Z) = exp(2 π i Tr(T Z))` on `M_n(ℂ)`. -/
def hermitianFourierMode {n : ℕ} (T Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * hermitianTracePairing T Z)

theorem hermitianFourierMode_def {n : ℕ} (T Z : Matrix (Fin n) (Fin n) ℂ) :
    hermitianFourierMode T Z = Complex.exp (2 * Real.pi * I * hermitianTracePairing T Z) :=
  rfl

@[scoped simp]
theorem hermitianAddChar_zero_left {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianAddChar 0 X = 1 := by
  simp [hermitianAddChar]

@[scoped simp]
theorem hermitianAddChar_zero_right {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    hermitianAddChar T 0 = 1 := by
  simp [hermitianAddChar]

@[scoped simp]
theorem hermitianFourierMode_zero_left {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    hermitianFourierMode 0 Z = 1 := by
  simp [hermitianFourierMode]

@[scoped simp]
theorem hermitianFourierMode_zero_right {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    hermitianFourierMode T 0 = 1 := by
  simp [hermitianFourierMode]

/-- Additive homomorphism in the translation variable: `ψ_T(X + Y) = ψ_T(X) ψ_T(Y)`. -/
theorem hermitianAddChar_add_right {n : ℕ} (T X Y : Matrix (Fin n) (Fin n) ℂ) :
    hermitianAddChar T (X + Y) = hermitianAddChar T X * hermitianAddChar T Y := by
  rw [hermitianAddChar_def, hermitianTracePairing_add_right, mul_add, Complex.exp_add]
  rfl

/-- Additive homomorphism in the dual frequency: `ψ_{T₁ + T₂}(X) = ψ_{T₁}(X) ψ_{T₂}(X)`. -/
theorem hermitianAddChar_add_left {n : ℕ} (T₁ T₂ X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianAddChar (T₁ + T₂) X = hermitianAddChar T₁ X * hermitianAddChar T₂ X := by
  rw [hermitianAddChar_def, hermitianTracePairing_add_left, mul_add, Complex.exp_add]
  rfl

/-- Holomorphic Fourier mode shift law: `q_T(Z + X) = q_T(Z) ψ_T(X)`. -/
theorem hermitianFourierMode_add_right {n : ℕ} (T Z X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianFourierMode T (Z + X) = hermitianFourierMode T Z * hermitianAddChar T X := by
  rw [hermitianFourierMode_def, hermitianTracePairing_add_right, mul_add, Complex.exp_add]
  rfl

/-- Levi congruence equivariance: `ψ_T(A X Aᴴ) = ψ_{Aᴴ T A}(X)`. -/
theorem hermitianAddChar_levi_congr {n : ℕ} (T X A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianAddChar T (A * X * Aᴴ) = hermitianAddChar (Aᴴ * T * A) X := by
  rw [hermitianAddChar_def, hermitianAddChar_def, hermitianTracePairing_def,
    hermitianTracePairing_def]
  congr 2
  calc
    Matrix.trace (T * (A * X * Aᴴ)) = Matrix.trace ((T * A * X) * Aᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Aᴴ * (T * A * X)) := Matrix.trace_mul_comm _ Aᴴ
    _ = Matrix.trace (Aᴴ * T * A * X) := by simp only [Matrix.mul_assoc]

/-- Unit modulus `‖ψ_T(X)‖ = 1` whenever `T` and `X` are Hermitian. -/
theorem norm_hermitianAddChar_eq_one {n : ℕ} {T X : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (hX : X.IsHermitian) :
    ‖hermitianAddChar T X‖ = 1 := by
  rw [hermitianAddChar_def, Complex.norm_exp]
  have him : (hermitianTracePairing T X).im = 0 := im_hermitianTracePairing_eq_zero hT hX
  have hre : (2 * (Real.pi : ℂ) * I * hermitianTracePairing T X).re = 0 := by
    rw [hermitianTracePairing_eq_re hT hX]
    have hform : 2 * (Real.pi : ℂ) * I * ((hermitianTracePairing T X).re : ℂ) =
        ((2 * Real.pi * (hermitianTracePairing T X).re : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hform, Complex.mul_I_re]
    simp
  rw [hre, Real.exp_zero]

/-- Complex conjugate of `ψ_T(X)` equals `ψ_{-T}(X)` for Hermitian `T, X`. -/
theorem star_hermitianAddChar_eq_neg {n : ℕ} {T X : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (hX : X.IsHermitian) :
    star (hermitianAddChar T X) = hermitianAddChar (-T) X := by
  rw [hermitianAddChar_def, hermitianAddChar_def, star_def, ← Complex.exp_conj]
  congr 1
  have htr : (starRingEnd ℂ) (hermitianTracePairing T X) = hermitianTracePairing T X :=
    star_hermitianTracePairing_eq hT hX
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [htr, hermitianTracePairing_def, hermitianTracePairing_def, Matrix.neg_mul, Matrix.trace_neg]
  ring

/-- Tube-domain phase-amplitude factorization `q_T(Z) = ψ_T(Re_H Z) exp(-2 π Tr(T Im_H Z))`. -/
theorem hermitianFourierMode_eq_addChar_mul_decay {n : ℕ}
    (T Z : Matrix (Fin n) (Fin n) ℂ) :
    hermitianFourierMode T Z =
      hermitianAddChar T (hermitianRealPart Z) *
        Complex.exp (-2 * (Real.pi : ℂ) * hermitianTracePairing T (hermitianImagPart Z)) := by
  conv_lhs => rw [← eq_realPart_add_I_smul_imagPart Z]
  rw [hermitianFourierMode_add_right, mul_comm (hermitianFourierMode _ _)]
  rw [hermitianFourierMode_def, hermitianAddChar_def, mul_comm]
  congr 1
  rw [hermitianTracePairing_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← hermitianTracePairing_def]
  congr 1
  calc
    2 * (Real.pi : ℂ) * I * (I * hermitianTracePairing T (hermitianImagPart Z))
        = 2 * (Real.pi : ℂ) * (I * I) * hermitianTracePairing T (hermitianImagPart Z) := by
          ring
    _ = -2 * (Real.pi : ℂ) * hermitianTracePairing T (hermitianImagPart Z) := by
          simp

/-- Exact modulus formula `‖q_T(Z)‖ = exp(-2 π Re Tr(T Im_H(Z)))` for Hermitian `T`. -/
theorem norm_hermitianFourierMode {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (Z : Matrix (Fin n) (Fin n) ℂ) :
    ‖hermitianFourierMode T Z‖ =
      Real.exp (-2 * Real.pi * (hermitianTracePairing T (hermitianImagPart Z)).re) := by
  rw [hermitianFourierMode_eq_addChar_mul_decay, norm_mul,
    norm_hermitianAddChar_eq_one hT (isHermitian_hermitianRealPart Z), one_mul,
    Complex.norm_exp]
  congr 1
  have him_herm := isHermitian_hermitianImagPart Z
  rw [hermitianTracePairing_eq_re hT him_herm]
  simp [Complex.ofReal_re]

/-- Strict contractive decay `‖q_T(Z)‖ < 1` on `ℋ_n` for nonzero positive-semidefinite `T`. -/
theorem norm_hermitianFourierMode_lt_one {n : ℕ} {T Z : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.PosSemidef) (hT_ne : T ≠ 0) (hZ : InHermitianHalfSpace n Z) :
    ‖hermitianFourierMode T Z‖ < 1 := by
  rw [norm_hermitianFourierMode hT.isHermitian Z, Real.exp_lt_one_iff]
  have hpos := re_hermitianTracePairing_pos_of_posSemidef_posDef hT hT_ne
    ((inHermitianHalfSpace_iff n Z).mp hZ)
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

/-! ### 3. Dual-Integral Hermitian Lattices, Periodicity, and Character Orthogonality -/

/-- A matrix `T` is dual-integral Hermitian relative to `Λ` if `Tᴴ = T` and `Tr(T L) ∈ ℤ` for
every `L ∈ Λ`. -/
def IsDualIntegralHermitian {n : ℕ} (Λ : Set (Matrix (Fin n) (Fin n) ℂ))
    (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  T.IsHermitian ∧ ∀ L ∈ Λ, ∃ m : ℤ, hermitianTracePairing T L = (m : ℂ)

theorem isDualIntegralHermitian_iff {n : ℕ} (Λ : Set (Matrix (Fin n) (Fin n) ℂ))
    (T : Matrix (Fin n) (Fin n) ℂ) :
    IsDualIntegralHermitian Λ T ↔
      T.IsHermitian ∧ ∀ L ∈ Λ, ∃ m : ℤ, hermitianTracePairing T L = (m : ℂ) :=
  Iff.rfl

/-- Standard Gaussian-integer Hermitian lattice `Herm_n(ℤ[i])`. -/
def gaussianIntHermitianLattice (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {L | L.IsHermitian ∧ ∀ i j : Fin n,
    (∃ a : ℤ, (L i j).re = (a : ℝ)) ∧ (∃ b : ℤ, (L i j).im = (b : ℝ))}

theorem mem_gaussianIntHermitianLattice_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) :
    L ∈ gaussianIntHermitianLattice n ↔
      L.IsHermitian ∧ ∀ i j : Fin n,
        (∃ a : ℤ, (L i j).re = (a : ℝ)) ∧ (∃ b : ℤ, (L i j).im = (b : ℝ)) :=
  Iff.rfl

/-- Zero matrix lies in `gaussianIntHermitianLattice n`. -/
theorem zero_mem_gaussianIntHermitianLattice (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℂ) ∈ gaussianIntHermitianLattice n := by
  refine ⟨Matrix.isHermitian_zero, fun _ _ => ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩

/-- Identity matrix lies in `gaussianIntHermitianLattice n` (second producer). -/
theorem one_mem_gaussianIntHermitianLattice (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ gaussianIntHermitianLattice n := by
  refine ⟨Matrix.isHermitian_one, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  · exact ⟨⟨0, by simp [hij]⟩, ⟨0, by simp [hij]⟩⟩

/-- Every coordinate projector `E_{n, r}` lies in `gaussianIntHermitianLattice n`
(third producer). -/
theorem rankProjector_mem_gaussianIntHermitianLattice (n r : ℕ) :
    rankProjector n r ∈ gaussianIntHermitianLattice n := by
  refine ⟨isHermitian_rankProjector n r, fun i j => ?_⟩
  rw [rankProjector_def]
  by_cases hij : i = j
  · subst hij
    by_cases hr : (i : ℕ) < r
    · exact ⟨⟨1, by simp [hr]⟩, ⟨0, by simp [hr]⟩⟩
    · exact ⟨⟨0, by simp [hr]⟩, ⟨0, by simp [hr]⟩⟩
  · exact ⟨⟨0, by simp [hij]⟩, ⟨0, by simp [hij]⟩⟩

/-- Zero matrix is dual-integral relative to any `Λ`. -/
theorem isDualIntegralHermitian_zero {n : ℕ} (Λ : Set (Matrix (Fin n) (Fin n) ℂ)) :
    IsDualIntegralHermitian Λ 0 :=
  ⟨Matrix.isHermitian_zero, fun _ _ => ⟨0, by simp⟩⟩

/-- Every diagonal entry of `L ∈ gaussianIntHermitianLattice n` is a cast integer. -/
theorem diag_int_of_mem_gaussianIntHermitianLattice {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℂ} (hL : L ∈ gaussianIntHermitianLattice n) (i : Fin n) :
    ∃ a : ℤ, L i i = (a : ℂ) := by
  rcases hL with ⟨hLherm, hLint⟩
  obtain ⟨⟨a, ha⟩, _⟩ := hLint i i
  have him0 : (L i i).im = 0 := by
    have hdiag := congrFun (congrFun hLherm.eq i) i
    have him := congrArg Complex.im hdiag
    simp only [Matrix.conjTranspose_apply, star_def, Complex.conj_im] at him
    linarith
  refine ⟨a, ?_⟩
  apply Complex.ext
  · simpa using ha
  · simp [him0]

/-- Identity matrix `I_n` is dual-integral relative to `gaussianIntHermitianLattice n`
(second producer). -/
theorem isDualIntegralHermitian_one_gaussianInt (n : ℕ) :
    IsDualIntegralHermitian (gaussianIntHermitianLattice n) 1 := by
  refine ⟨Matrix.isHermitian_one, fun L hL => ?_⟩
  choose f hf using diag_int_of_mem_gaussianIntHermitianLattice hL
  refine ⟨∑ i : Fin n, f i, ?_⟩
  rw [hermitianTracePairing_one_left, Matrix.trace]
  simp [Matrix.diag_apply, hf]

/-- Rank projector `E_{n, r}` is dual-integral relative to `gaussianIntHermitianLattice n`
(third producer). -/
theorem isDualIntegralHermitian_rankProjector_gaussianInt (n r : ℕ) :
    IsDualIntegralHermitian (gaussianIntHermitianLattice n) (rankProjector n r) := by
  refine ⟨isHermitian_rankProjector n r, fun L hL => ?_⟩
  choose f hf using diag_int_of_mem_gaussianIntHermitianLattice hL
  refine ⟨∑ i : Fin n, if (i : ℕ) < r then f i else 0, ?_⟩
  rw [hermitianTracePairing_def, rankProjector_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Int.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : (i : ℕ) < r
  · simp [hi, hf i]
  · simp [hi]

/-- Integer exponential periodicity `exp(2 π i m) = 1` for `m : ℤ`. -/
private lemma exp_two_pi_I_mul_intCast (m : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * I * (m : ℂ)) = 1 := by
  have heq : 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Dual-lattice periodicity: for `T ∈ Λ^∨` and `L ∈ Λ`, `ψ_T(L) = 1` and `q_T(Z + L) = q_T(Z)`. -/
theorem hermitianFourierMode_periodic {n : ℕ} {Λ : Set (Matrix (Fin n) (Fin n) ℂ)}
    {T L : Matrix (Fin n) (Fin n) ℂ} (hT : IsDualIntegralHermitian Λ T) (hL : L ∈ Λ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    hermitianAddChar T L = 1 ∧ hermitianFourierMode T (Z + L) = hermitianFourierMode T Z := by
  obtain ⟨m, hm⟩ := hT.2 L hL
  have hchar : hermitianAddChar T L = 1 := by
    rw [hermitianAddChar_def, hm, exp_two_pi_I_mul_intCast]
  refine ⟨hchar, ?_⟩
  rw [hermitianFourierMode_add_right, hchar, mul_one]

/-- Discrete character orthogonality on diagonal `ZMod N` translations (`N ≥ 1`). -/
theorem sum_diagonalZMod_hermitianAddChar_eq_ite {n N : ℕ} [NeZero N]
    (m : Fin n → ZMod N) :
    (∑ x : Fin n → ZMod N,
        ∏ j : Fin n, ZMod.stdAddChar (m j * x j)) =
      if m = 0 then (N : ℂ) ^ n else 0 := by
  classical
  rw [← Fintype.prod_sum (fun j y => ZMod.stdAddChar (m j * y))]
  have hfactor : ∀ j : Fin n,
      (∑ y : ZMod N, ZMod.stdAddChar (m j * y)) =
        if m j = 0 then (N : ℂ) else 0 := by
    intro j
    let ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar.mulShift (m j)
    have hsum : (∑ y : ZMod N, ZMod.stdAddChar (m j * y)) = ∑ y : ZMod N, ψ y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [ψ, AddChar.mulShift_apply]
    rw [hsum, AddChar.sum_eq_ite]
    have htriv : ψ = 0 ↔ m j = 0 := by
      constructor
      · intro h0
        have h1 : ψ 1 = 1 := by
          rw [h0]
          simp
        simp only [ψ, AddChar.mulShift_apply, mul_one] at h1
        rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h1
        exact ZMod.injective_stdAddChar h1
      · intro h0
        ext y
        simp [ψ, h0]
    by_cases hmj : m j = 0
    · have hψ0 : ψ = 0 := htriv.mpr hmj
      simp [hψ0, hmj, ZMod.card]
    · have hψ0 : ψ ≠ 0 := mt htriv.mp hmj
      simp [hψ0, hmj]
  simp_rw [hfactor]
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hex : ∃ j₀ : Fin n, m j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm0 (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod0 : (∏ j : Fin n, if m j = 0 then (N : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp [hm0, hprod0]

/-- **Sharpness counterexample**: For `n + 1 ≥ 1`, the half-integral matrix `T₀ = (1/2) E_{n+1, 1}`
is Hermitian but not dual-integral on `gaussianIntHermitianLattice (n + 1)`, and fails periodicity
along `L₀ = E_{n+1, 1}` at the base point `Z = i I_{n+1}` (`q_{T₀}(Z + L₀) ≠ q_{T₀}(Z)`). -/
theorem halfIdentity_not_periodic_on_one (n : ℕ) :
    let T₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ((2 : ℂ)⁻¹) • rankProjector (n + 1) 1
    let L₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := rankProjector (n + 1) 1
    let Z₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      I • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    T₀.IsHermitian ∧
      L₀ ∈ gaussianIntHermitianLattice (n + 1) ∧
      ¬ IsDualIntegralHermitian (gaussianIntHermitianLattice (n + 1)) T₀ ∧
      hermitianAddChar T₀ L₀ = -1 ∧
      hermitianFourierMode T₀ (Z₀ + L₀) ≠ hermitianFourierMode T₀ Z₀ := by
  intro T₀ L₀ Z₀
  have hT₀_herm : T₀.IsHermitian := by
    change T₀ᴴ = T₀
    simp [T₀]
  have hL₀_mem : L₀ ∈ gaussianIntHermitianLattice (n + 1) :=
    rankProjector_mem_gaussianIntHermitianLattice (n + 1) 1
  have htr_L₀ : Matrix.trace L₀ = 1 := by
    simp only [L₀, rankProjector_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply]
    rw [Fintype.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro j hj
      have hge : ¬ (j : ℕ) < 1 := by
        intro hlt
        exact hj (Fin.ext (Nat.lt_one_iff.mp hlt))
      simp [hge]
  have hpair : hermitianTracePairing T₀ L₀ = (2 : ℂ)⁻¹ := by
    simp only [T₀, L₀, hermitianTracePairing_def, Matrix.smul_mul,
      rankProjector_mul_self, Matrix.trace_smul, htr_L₀, smul_eq_mul, mul_one]
  have hnot_dual : ¬ IsDualIntegralHermitian (gaussianIntHermitianLattice (n + 1)) T₀ := by
    rintro ⟨_, hdual⟩
    obtain ⟨m, hm⟩ := hdual L₀ hL₀_mem
    rw [hpair] at hm
    have hre := congrArg Complex.re hm
    have hre_lhs : ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ := by norm_num
    rw [hre_lhs, Complex.intCast_re] at hre
    have hm2 : (2 : ℝ) * (m : ℝ) = 1 := by linarith
    have hm2_int : (2 * m : ℤ) = 1 := by exact_mod_cast hm2
    omega
  have hchar : hermitianAddChar T₀ L₀ = -1 := by
    rw [hermitianAddChar_def, hpair]
    have hexp : 2 * (Real.pi : ℂ) * I * (2 : ℂ)⁻¹ = (Real.pi : ℂ) * I := by ring
    rw [hexp, Complex.exp_pi_mul_I]
  have hne_per : hermitianFourierMode T₀ (Z₀ + L₀) ≠ hermitianFourierMode T₀ Z₀ := by
    rw [hermitianFourierMode_add_right, hchar, mul_neg_one]
    intro heq
    have hzero : hermitianFourierMode T₀ Z₀ = 0 := by
      have h2 : (2 : ℂ) * hermitianFourierMode T₀ Z₀ = 0 := by
        calc
          (2 : ℂ) * hermitianFourierMode T₀ Z₀
              = hermitianFourierMode T₀ Z₀ - (-hermitianFourierMode T₀ Z₀) := by ring
          _ = 0 := by rw [heq, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact Complex.exp_ne_zero _ hzero
  exact ⟨hT₀_herm, hL₀_mem, hnot_dual, hchar, hne_per⟩

end UnitaryShimura.HermitianSiegelFourier
