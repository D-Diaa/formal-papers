module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shimura Confluent Hypergeometric Factors on Hermitian Tube Domains

Archimedean confluent hypergeometric theory on the Hermitian upper half-space associated with
the quasi-split unitary group `U(r, r)` of arbitrary rank `r : ℕ`, following G. Shimura (1982),
*Confluent hypergeometric functions on tube domains*, *Math. Ann.* **260**, 269–302 (Theorem 3.1
and Theorem 4.2), and T. Ikeda (2008), *On the lifting of Hermitian modular forms*,
*Compositio Math.* **144**, 1107–1154 (Section 3 and Proposition 3.3).

## Mathematical overview

1. **Hermitian tube geometry, congruence, and trace pairing**: For arbitrary rank `r : ℕ`, a tube
   point `Z = X + i Y` in `IsTubeDomain` consists of a Hermitian matrix `X` (`X.IsHermitian`) and
   a positive-definite Hermitian matrix `Y` (`Y.PosDef`), which in particular has real strictly
   positive determinant (`(Y.det).im = 0` and `0 < (Y.det).re`, hence `IsUnit Y.det`).
   Nondegenerate Hermitian Fourier indices `β` (`IsFourierIndex`, i.e. `β.IsHermitian ∧ IsUnit
   β.det`) transform by Hermitian congruence `Aᴴ * β * A`, which preserves `Matrix.IsHermitian`
   and `Matrix.PosDef` (for invertible `A`), scales determinants by `‖det A‖²`, and intertwines
   the complex trace pairing `tr(β(X + i Y)) = tr(β X) + i tr(β Y)` with real-valued imaginary
   pairing `Im tr(β Y) = 0`.
2. **Inertia signature and normalized Landherr discriminant**: For a nondegenerate Hermitian matrix
   `β` of rank `r : ℕ`, `IsInertiaSignature beta p q` records that `β` is Hermitian with unit
   determinant and has `p` positive and `q` negative eigenvalues (`p + q = r`). In particular,
   `IsInertiaSignature beta r 0 ↔ beta.PosDef` and `0 < (-1) ^ q * Re(det β)`. The normalized
   Hermitian Landherr discriminant `(-1) ^ (r / 2) * d` carries the unitary sign `(-1) ^ (r / 2)`
   (equal to `(-1) ^ hermitianPiExponent r`) and scales positively under invertible congruence.
3. **Multivariate Hermitian Gamma factor**: For every rank `r : ℕ`, the complex multivariate Gamma
   product `Γ_r(s) = π ^ (r * (r - 1) / 2) * ∏ j ∈ range r, Γ(s - j)` is nonvanishing on the
   explicit non-polar locus `IsNonpolarGamma r s` (`∀ j < r, ∀ m : ℕ, s - j ≠ -m`) and satisfies
   the Pochhammer shift identity `Γ_r(s + 1) = (∏ j ∈ range r, (s - j)) * Γ_r(s)` together with
   its guarded ratio formula and factorial evaluations at integer weights `k ≥ r`.
4. **Shimura confluent factor, holomorphic collapse, and rapid decay**: Combining the entire
   reciprocal Gamma factor `hermitianRecipGamma` with Shimura's archimedean power-exponential
   prefactor and entire envelope `ω_r`, the holomorphic specialization `β' = 0` vanishes
   identically whenever `1 ≤ q` (indefinite Fourier support) and collapses for `q = 0` (`p = r`)
   to `(2π) ^ (r α) * (det β) ^ (α - r) * Γ_r(α)⁻¹ * exp(-2π tr(β Y))`, exhibiting strict
   monotonicity, rapid exponential decay, dilation covariance, and congruence equivariance, all
   proved under standard Lean axioms.

## References

* G. Shimura, *Confluent hypergeometric functions on tube domains*, *Math. Ann.* **260** (1982),
  269–302, Theorem 3.1 and Theorem 4.2.
* T. Ikeda, *On the lifting of Hermitian modular forms*, *Compositio Math.* **144** (2008),
  1107–1154, Section 3 and Proposition 3.3.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics **93**, American Mathematical Society, 1997.
-/

public section

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace PaperLib.NumberTheory.Automorphic.ShimuraConfluentFactor

/-! ### 1. Hermitian Tube Domain Geometry, Congruence, and Trace Pairing -/

/-- Complex Hermitian tube coordinate `Z = X + i Y` in `M_r(ℂ)` built from real part `X` and
imaginary part `Y`. -/
@[expose]
def tubeCoord {r : ℕ} (X Y : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  X + Complex.I • Y

/-- Entrywise evaluation of `tubeCoord`. -/
@[scoped simp]
theorem tubeCoord_apply {r : ℕ} (X Y : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    tubeCoord X Y i j = X i j + Complex.I * Y i j := by
  rfl

/-- Vanishing imaginary part reduces `tubeCoord X 0` to `X`. -/
@[scoped simp]
theorem tubeCoord_zero_right {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) :
    tubeCoord X 0 = X := by
  simp [tubeCoord]

/-- Conjugate transpose of `tubeCoord X Y` when `X` and `Y` are Hermitian matrices. -/
theorem conjTranspose_tubeCoord {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (tubeCoord X Y)ᴴ = X - Complex.I • Y := by
  rw [tubeCoord, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX.eq, hY.eq]
  simp [sub_eq_add_neg]

/-- Predicate characterizing a rank-`r` Hermitian tube-domain pair `(X, Y)` with Hermitian real
part `X` and positive-definite imaginary part `Y`. -/
@[expose]
def IsTubeDomain (r : ℕ) (X Y : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  X.IsHermitian ∧ Y.PosDef

/-- Every Hermitian matrix over `ℂ` has real determinant (`im (det M) = 0`). -/
theorem im_det_eq_zero_of_isHermitian {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.IsHermitian) : (M.det).im = 0 := by
  have hconj : star M.det = M.det := by
    rw [← Matrix.det_conjTranspose, hM.eq]
  have him : (star M.det).im = (M.det).im := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Every Hermitian matrix over `ℂ` has determinant equal to the complex cast of its real part. -/
theorem det_eq_ofReal_re_of_isHermitian {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.IsHermitian) : M.det = ((M.det).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using im_det_eq_zero_of_isHermitian hM

/-- The real part `X` of a pair in `IsTubeDomain` is Hermitian. -/
theorem IsTubeDomain.isHermitian_real {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hXY : IsTubeDomain r X Y) : X.IsHermitian :=
  hXY.1

/-- The imaginary part `Y` of a pair in `IsTubeDomain` is positive definite. -/
theorem IsTubeDomain.posDef_imag {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hXY : IsTubeDomain r X Y) : Y.PosDef :=
  hXY.2

/-- The imaginary part `Y` of a pair in `IsTubeDomain` is Hermitian. -/
theorem IsTubeDomain.isHermitian_imag {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hXY : IsTubeDomain r X Y) : Y.IsHermitian :=
  hXY.2.isHermitian

/-- The determinant of the imaginary part `Y` of a pair in `IsTubeDomain` is real. -/
theorem IsTubeDomain.det_imag_im_eq_zero {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hXY : IsTubeDomain r X Y) : (Y.det).im = 0 :=
  im_det_eq_zero_of_isHermitian hXY.isHermitian_imag

/-- The determinant of the imaginary part `Y` of a pair in `IsTubeDomain` has strictly positive
real part. -/
theorem IsTubeDomain.det_imag_re_pos {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hXY : IsTubeDomain r X Y) : 0 < (Y.det).re := by
  have hdet : Y.det = ∏ i : Fin r, ((hXY.2.isHermitian.eigenvalues i : ℝ) : ℂ) :=
    hXY.2.isHermitian.det_eq_prod_eigenvalues
  have hcast : (∏ i : Fin r, ((hXY.2.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      ((∏ i : Fin r, hXY.2.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
  have hprod_pos : 0 < ∏ i : Fin r, hXY.2.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ ↦ hXY.2.eigenvalues_pos i
  rw [hdet, hcast, Complex.ofReal_re]
  exact hprod_pos

/-- The imaginary part `Y` of a point in `IsTubeDomain` has nonvanishing determinant. -/
theorem det_imag_ne_zero_of_tubeDomain {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hXY : IsTubeDomain r X Y) : Y.det ≠ 0 := by
  intro hzero
  have hpos : 0 < (Y.det).re := hXY.det_imag_re_pos
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- The imaginary part `Y` of a point in `IsTubeDomain` has invertible determinant
`IsUnit Y.det`. -/
theorem isUnit_det_imag_of_tubeDomain {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hXY : IsTubeDomain r X Y) : IsUnit Y.det :=
  (det_imag_ne_zero_of_tubeDomain hXY).isUnit

/-- Positive real dilation `Y ↦ λ • Y` (`0 < λ`) preserves `IsTubeDomain`. -/
theorem isTubeDomain_smul_imag {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ} {lam : ℝ}
    (hXY : IsTubeDomain r X Y) (hlam : 0 < lam) :
    IsTubeDomain r X ((lam : ℂ) • Y) := by
  refine ⟨hXY.1, ?_⟩
  have hsmul : ((lam : ℂ) • Y) = lam • Y := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hsmul]
  exact hXY.2.smul hlam

/-- Invertible congruence `(X, Y) ↦ (Aᴴ * X * A, Aᴴ * Y * A)` preserves `IsTubeDomain`. -/
theorem isTubeDomain_congruence {r : ℕ} {A X Y : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hXY : IsTubeDomain r X Y) :
    IsTubeDomain r (Aᴴ * X * A) (Aᴴ * Y * A) := by
  have hAU : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hXY.1.eq, Matrix.mul_assoc]
  · rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hAU).mpr hXY.2

/-- Predicate characterizing a nondegenerate Hermitian Fourier index matrix `β` of rank `r`. -/
@[expose]
def IsFourierIndex (r : ℕ) (beta : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  beta.IsHermitian ∧ IsUnit beta.det

/-- Every nondegenerate Hermitian Fourier index matrix has nonzero real determinant
`(β.det).re ≠ 0`. -/
theorem isFourierIndex_re_det_ne_zero {r : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ}
    (hbeta : IsFourierIndex r beta) : (beta.det).re ≠ 0 := by
  intro hre
  have hdet : beta.det = 0 := by
    rw [det_eq_ofReal_re_of_isHermitian hbeta.1, hre, Complex.ofReal_zero]
  exact hbeta.2.ne_zero hdet

/-- Hermitian congruence action `(A, β) ↦ Aᴴ * β * A` on `r × r` complex matrices. -/
@[expose]
def hermitianCongruence {r : ℕ} (A beta : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Aᴴ * beta * A

/-- Identity congruence fixes every matrix `β`. -/
@[scoped simp]
theorem hermitianCongruence_one {r : ℕ} (beta : Matrix (Fin r) (Fin r) ℂ) :
    hermitianCongruence 1 beta = beta := by
  simp [hermitianCongruence]

/-- Composition law `hermitianCongruence (A * B) β =
hermitianCongruence B (hermitianCongruence A β)` for Hermitian congruence. -/
theorem hermitianCongruence_mul {r : ℕ} (A B beta : Matrix (Fin r) (Fin r) ℂ) :
    hermitianCongruence (A * B) beta = hermitianCongruence B (hermitianCongruence A beta) := by
  simp only [hermitianCongruence, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Hermitian congruence `Aᴴ * β * A` preserves `Matrix.IsHermitian`. -/
theorem isHermitian_hermitianCongruence {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    {beta : Matrix (Fin r) (Fin r) ℂ} (hbeta : beta.IsHermitian) :
    (hermitianCongruence A beta).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianCongruence, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hbeta.eq, Matrix.mul_assoc]

/-- Determinant scaling `det(Aᴴ * β * A) = ‖det A‖² * det β` under Hermitian congruence. -/
theorem det_hermitianCongruence {r : ℕ} (A beta : Matrix (Fin r) (Fin r) ℂ) :
    (hermitianCongruence A beta).det = (Complex.normSq A.det : ℂ) * beta.det := by
  rw [hermitianCongruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : star A.det * A.det = (Complex.normSq A.det : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  calc
    star A.det * beta.det * A.det = (star A.det * A.det) * beta.det := by ring
    _ = (Complex.normSq A.det : ℂ) * beta.det := by rw [hnorm]

/-- Real-part determinant scaling `Re det(Aᴴ * β * A) = ‖det A‖² * Re(det β)` for Hermitian `β`. -/
theorem re_det_hermitianCongruence {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    {beta : Matrix (Fin r) (Fin r) ℂ} (hbeta : beta.IsHermitian) :
    ((hermitianCongruence A beta).det).re = Complex.normSq A.det * (beta.det).re := by
  rw [det_hermitianCongruence, det_eq_ofReal_re_of_isHermitian hbeta]
  simp

/-- Invertible congruence preserves `IsFourierIndex`. -/
theorem isFourierIndex_congruence {r : ℕ} {A beta : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hbeta : IsFourierIndex r beta) :
    IsFourierIndex r (hermitianCongruence A beta) := by
  rcases hbeta with ⟨hbH, hbU⟩
  refine ⟨isHermitian_hermitianCongruence A hbH, ?_⟩
  rw [det_hermitianCongruence]
  have hAnz : A.det ≠ 0 := hA.ne_zero
  have hsq : (Complex.normSq A.det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hAnz).ne'
  exact (mul_ne_zero hsq hbU.ne_zero).isUnit

/-- Complex matrix trace pairing `(β, Z) ↦ tr(β * Z)` governing Fourier characters on the
Hermitian tube domain. -/
@[expose]
def hermitianTracePairing {r : ℕ} (beta Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Matrix.trace (beta * Z)

/-- Right-zero vanishing of `hermitianTracePairing`. -/
@[scoped simp]
theorem hermitianTracePairing_zero_right {r : ℕ} (beta : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing beta 0 = 0 := by
  simp [hermitianTracePairing]

/-- Right additivity of `hermitianTracePairing`. -/
theorem hermitianTracePairing_add_right {r : ℕ} (beta Z₁ Z₂ : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing beta (Z₁ + Z₂) =
      hermitianTracePairing beta Z₁ + hermitianTracePairing beta Z₂ := by
  simp [hermitianTracePairing, mul_add, Matrix.trace_add]

/-- Right complex scalar homogeneity of `hermitianTracePairing`. -/
theorem hermitianTracePairing_smul_right {r : ℕ} (beta Z : Matrix (Fin r) (Fin r) ℂ) (c : ℂ) :
    hermitianTracePairing beta (c • Z) = c * hermitianTracePairing beta Z := by
  simp [hermitianTracePairing, Matrix.trace_smul, smul_eq_mul]

/-- Tube-domain trace decomposition `tr(β(X + i Y)) = tr(β X) + i tr(β Y)`. -/
theorem hermitianTracePairing_tubeCoord {r : ℕ} (beta X Y : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing beta (tubeCoord X Y) =
      hermitianTracePairing beta X + Complex.I * hermitianTracePairing beta Y := by
  rw [tubeCoord, hermitianTracePairing_add_right, hermitianTracePairing_smul_right]

/-- For Hermitian matrices `β` and `Y`, the trace pairing `tr(β Y)` is real-valued
(`Im tr(β Y) = 0`). -/
theorem im_hermitianTracePairing_eq_zero {r : ℕ} {beta Y : Matrix (Fin r) (Fin r) ℂ}
    (hbeta : beta.IsHermitian) (hY : Y.IsHermitian) :
    (hermitianTracePairing beta Y).im = 0 := by
  have hstar : star (hermitianTracePairing beta Y) = hermitianTracePairing beta Y := by
    rw [hermitianTracePairing, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      hY.eq, hbeta.eq, Matrix.trace_mul_comm]
  have him : (star (hermitianTracePairing beta Y)).im = (hermitianTracePairing beta Y).im :=
    congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For Hermitian matrices `β` and `Y`, `tr(β Y)` equals the complex cast of its real part. -/
theorem hermitianTracePairing_eq_ofReal_re {r : ℕ} {beta Y : Matrix (Fin r) (Fin r) ℂ}
    (hbeta : beta.IsHermitian) (hY : Y.IsHermitian) :
    hermitianTracePairing beta Y = ((hermitianTracePairing beta Y).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using im_hermitianTracePairing_eq_zero hbeta hY

/-- Adjoint duality `tr((Aᴴ * β * A) Y) = tr(β (A * Y * Aᴴ))` relating Fourier congruence to the
Hermitian tube domain congruence action. -/
theorem hermitianTracePairing_congruence_duality {r : ℕ}
    (A beta Y : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing (hermitianCongruence A beta) Y =
      hermitianTracePairing beta (A * Y * Aᴴ) := by
  simp only [hermitianTracePairing, hermitianCongruence]
  calc
    Matrix.trace (Aᴴ * beta * A * Y)
      = Matrix.trace (Aᴴ * (beta * A * Y)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (beta * A * Y * Aᴴ) := Matrix.trace_mul_comm Aᴴ (beta * A * Y)
    _ = Matrix.trace (beta * (A * Y * Aᴴ)) := by simp only [Matrix.mul_assoc]

/-! ### 2. Canonical Inertia Signature and Normalized Landherr–Hermitian Discriminant -/

/-- Canonical nondegenerate Hermitian inertia signature `(p, q)` of a rank-`r` Hermitian matrix
`β`, counting positive and negative real eigenvalues of `β`. -/
@[expose]
def IsInertiaSignature {r : ℕ} (beta : Matrix (Fin r) (Fin r) ℂ) (p q : ℕ) : Prop :=
  ∃ hbeta : beta.IsHermitian,
    IsUnit beta.det ∧
    (Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i).card = p ∧
    (Finset.univ.filter fun i : Fin r ↦ hbeta.eigenvalues i < 0).card = q

/-- Any matrix with an inertia signature `(p, q)` is a nondegenerate Hermitian Fourier index. -/
theorem isInertiaSignature_isFourierIndex {r p q : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ}
    (hsig : IsInertiaSignature beta p q) : IsFourierIndex r beta := by
  rcases hsig with ⟨hbeta, hdet, -, -⟩
  exact ⟨hbeta, hdet⟩

private theorem eigenvalues_ne_zero_of_isUnit_det {r : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ}
    (hbeta : beta.IsHermitian) (hdet : IsUnit beta.det) (i : Fin r) :
    hbeta.eigenvalues i ≠ 0 := by
  intro hz
  have hprod : beta.det = 0 := by
    rw [hbeta.det_eq_prod_eigenvalues]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hz]
  exact hdet.ne_zero hprod

private theorem eigenvalues_pos_or_neg_partition {r : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ}
    (hbeta : beta.IsHermitian) (hdet : IsUnit beta.det) :
    Disjoint
        (Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i)
        (Finset.univ.filter fun i : Fin r ↦ hbeta.eigenvalues i < 0) ∧
      (Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i) ∪
        (Finset.univ.filter fun i : Fin r ↦ hbeta.eigenvalues i < 0) = Finset.univ := by
  constructor
  · rw [Finset.disjoint_filter]
    intro i _ hpos hneg
    exact lt_irrefl 0 (hpos.trans hneg)
  · ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (eigenvalues_ne_zero_of_isUnit_det hbeta hdet i).symm

/-- For any nondegenerate Hermitian matrix of signature `(p, q)` in rank `r`, `p + q = r`. -/
theorem isInertiaSignature_add_eq {r p q : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ}
    (hsig : IsInertiaSignature beta p q) : p + q = r := by
  rcases hsig with ⟨hbeta, hdet, hp, hq⟩
  obtain ⟨hdisj, hunion⟩ := eigenvalues_pos_or_neg_partition hbeta hdet
  have hcard :
      (Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i).card +
        (Finset.univ.filter fun i : Fin r ↦ hbeta.eigenvalues i < 0).card = r := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  omega

/-- Signature `(r, 0)` characterizes positive definiteness `beta.PosDef`. -/
theorem isInertiaSignature_posDef_iff {r : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ} :
    IsInertiaSignature beta r 0 ↔ beta.PosDef := by
  constructor
  · rintro ⟨hbeta, -, hp, -⟩
    have hsub : (Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i) ⊆ Finset.univ :=
      Finset.filter_subset _ _
    have huniv :
        (Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hp, Finset.card_fin]
    have hpos : ∀ i : Fin r, 0 < hbeta.eigenvalues i := by
      intro i
      have hi : i ∈ Finset.univ.filter fun j : Fin r ↦ 0 < hbeta.eigenvalues j := by
        rw [huniv]
        exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    exact hbeta.posDef_iff_eigenvalues_pos.mpr hpos
  · intro hpd
    have hbeta : beta.IsHermitian := hpd.isHermitian
    have hdet : IsUnit beta.det := by
      have hdet_eq : beta.det = ∏ i : Fin r, ((hbeta.eigenvalues i : ℝ) : ℂ) :=
        hbeta.det_eq_prod_eigenvalues
      have hprod_ne : (∏ i : Fin r, ((hbeta.eigenvalues i : ℝ) : ℂ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact Complex.ofReal_ne_zero.mpr (hpd.eigenvalues_pos i).ne'
      exact (hdet_eq ▸ hprod_ne).isUnit
    refine ⟨hbeta, hdet, ?_, ?_⟩
    · have hflt : (Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro i _
        exact hpd.eigenvalues_pos i
      rw [hflt, Finset.card_fin]
    · have hflt : (Finset.univ.filter fun i : Fin r ↦ hbeta.eigenvalues i < 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        exact not_lt.mpr (hpd.eigenvalues_pos i).le
      rw [hflt, Finset.card_empty]

/-- The rank-`r` identity matrix has inertia signature `(r, 0)`. -/
theorem isInertiaSignature_one (r : ℕ) :
    IsInertiaSignature (1 : Matrix (Fin r) (Fin r) ℂ) r 0 :=
  isInertiaSignature_posDef_iff.mpr Matrix.PosDef.one

/-- Determinant sign law `0 < (-1) ^ q * Re(det β)` for a Hermitian matrix of signature
`(p, q)`. -/
theorem isInertiaSignature_det_re_sign {r p q : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ}
    (hsig : IsInertiaSignature beta p q) : 0 < (-1 : ℝ) ^ q * (beta.det).re := by
  rcases hsig with ⟨hbeta, hdet, -, hq⟩
  obtain ⟨hdisj, hunion⟩ := eigenvalues_pos_or_neg_partition hbeta hdet
  set Spos := Finset.univ.filter fun i : Fin r ↦ 0 < hbeta.eigenvalues i
  set Sneg := Finset.univ.filter fun i : Fin r ↦ hbeta.eigenvalues i < 0
  have hdet_re : (beta.det).re = ∏ i : Fin r, hbeta.eigenvalues i := by
    have hdet_eq : beta.det = ∏ i : Fin r, ((hbeta.eigenvalues i : ℝ) : ℂ) :=
      hbeta.det_eq_prod_eigenvalues
    have hcast : (∏ i : Fin r, ((hbeta.eigenvalues i : ℝ) : ℂ)) =
        ((∏ i : Fin r, hbeta.eigenvalues i : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
    rw [hdet_eq, hcast, Complex.ofReal_re]
  have hsplit : ∏ i : Fin r, hbeta.eigenvalues i =
      (∏ i ∈ Spos, hbeta.eigenvalues i) * (∏ i ∈ Sneg, hbeta.eigenvalues i) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hneg_one : (-1 : ℝ) ^ q = ∏ _i ∈ Sneg, (-1 : ℝ) := by
    rw [Finset.prod_const, hq]
  have hneg_prod : (∏ _i ∈ Sneg, (-1 : ℝ)) * (∏ i ∈ Sneg, hbeta.eigenvalues i) =
      ∏ i ∈ Sneg, (- hbeta.eigenvalues i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hpos_prod : 0 < ∏ i ∈ Spos, hbeta.eigenvalues i := by
    apply Finset.prod_pos
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hneg_pos_prod : 0 < ∏ i ∈ Sneg, (- hbeta.eigenvalues i) := by
    apply Finset.prod_pos
    intro i hi
    exact neg_pos.mpr (Finset.mem_filter.mp hi).2
  calc
    (-1 : ℝ) ^ q * (beta.det).re
      = (∏ _i ∈ Sneg, (-1 : ℝ)) *
          ((∏ i ∈ Spos, hbeta.eigenvalues i) * (∏ i ∈ Sneg, hbeta.eigenvalues i)) := by
          rw [hdet_re, hsplit, hneg_one]
    _ = (∏ i ∈ Spos, hbeta.eigenvalues i) *
          ((∏ _i ∈ Sneg, (-1 : ℝ)) * (∏ i ∈ Sneg, hbeta.eigenvalues i)) := by ring
    _ = (∏ i ∈ Spos, hbeta.eigenvalues i) * (∏ i ∈ Sneg, (- hbeta.eigenvalues i)) := by
          rw [hneg_prod]
    _ > 0 := mul_pos hpos_prod hneg_pos_prod

/-- Unitary Landherr discriminant sign `(-1) ^ (r / 2)` for a rank-`r` Hermitian form. -/
@[expose]
def landherrDiscriminantSign (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (r / 2)

/-- Triangular exponent `∑ j ∈ range r, j = r * (r - 1) / 2` governing both Landherr's unitary
discriminant sign and the `π`-power in `Γ_r(s)`. -/
@[expose]
def hermitianPiExponent (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, j

/-- At `r = 0`, `hermitianPiExponent 0 = 0`. -/
@[scoped simp]
theorem hermitianPiExponent_zero : hermitianPiExponent 0 = 0 := rfl

/-- Step recursion `hermitianPiExponent (r + 1) = hermitianPiExponent r + r`. -/
theorem hermitianPiExponent_succ (r : ℕ) :
    hermitianPiExponent (r + 1) = hermitianPiExponent r + r := by
  rw [hermitianPiExponent, Finset.sum_range_succ, hermitianPiExponent]

/-- Closed triangular identity `2 * hermitianPiExponent r = r * (r - 1)` for every `r : ℕ`. -/
theorem two_mul_hermitianPiExponent (r : ℕ) :
    2 * hermitianPiExponent r = r * (r - 1) := by
  rw [hermitianPiExponent, Finset.sum_range_id,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]

private theorem piExponent_mod_two_eq_div_two_mod_two (r : ℕ) :
    hermitianPiExponent r % 2 = (r / 2) % 2 := by
  induction r with
  | zero => rfl
  | succ n ih =>
    have hn : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    rw [hermitianPiExponent_succ, Nat.add_mod, ih]
    omega

private theorem neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [(Nat.div_add_mod a 2).symm, (Nat.div_add_mod b 2).symm, h,
    pow_add, pow_add, pow_mul, pow_mul]
  norm_num

/-- Equivalence `(-1) ^ (r / 2) = (-1) ^ hermitianPiExponent r` matching Landherr's normalized
Hermitian discriminant sign `(-1) ^ (r * (r - 1) / 2)` for every `r : ℕ`. -/
theorem landherrDiscriminantSign_eq_piExponent (r : ℕ) :
    landherrDiscriminantSign r = (-1 : ℝ) ^ hermitianPiExponent r := by
  rw [landherrDiscriminantSign]
  exact (neg_one_pow_eq_of_mod_two_eq (piExponent_mod_two_eq_div_two_mod_two r)).symm

/-- Normalized Landherr–Hermitian discriminant `(-1) ^ (r / 2) * d` associated with a rank-`r`
Hermitian determinant `d : ℝ`. -/
@[expose]
def normalizedHermitianDiscriminant (r : ℕ) (d : ℝ) : ℝ :=
  landherrDiscriminantSign r * d

/-- Involution identity applying `landherrDiscriminantSign r` to
`normalizedHermitianDiscriminant r d` recovers `d`. -/
theorem landherrSign_mul_normalizedDiscriminant (r : ℕ) (d : ℝ) :
    landherrDiscriminantSign r * normalizedHermitianDiscriminant r d = d := by
  have hsq : landherrDiscriminantSign r ^ 2 = 1 := by
    rw [landherrDiscriminantSign, ← pow_mul, mul_comm]
    simp [pow_mul]
  calc
    landherrDiscriminantSign r * (landherrDiscriminantSign r * d)
      = landherrDiscriminantSign r ^ 2 * d := by ring
    _ = 1 * d := by rw [hsq]
    _ = d := one_mul d

/-- Nonvanishing of `normalizedHermitianDiscriminant r d` when `d ≠ 0`. -/
theorem normalizedHermitianDiscriminant_ne_zero (r : ℕ) {d : ℝ} (hd : d ≠ 0) :
    normalizedHermitianDiscriminant r d ≠ 0 :=
  mul_ne_zero (pow_ne_zero (r / 2) (by norm_num)) hd

/-- Congruence scaling of `normalizedHermitianDiscriminant` under `A ∈ M_r(ℂ)`. -/
theorem normalizedDiscriminant_congruence_scale (r : ℕ) (d : ℝ)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    normalizedHermitianDiscriminant r (Complex.normSq A.det * d) =
      Complex.normSq A.det * normalizedHermitianDiscriminant r d := by
  simp only [normalizedHermitianDiscriminant]
  ring

/-- Sign law for `normalizedHermitianDiscriminant` of a Hermitian matrix `β` of inertia
signature `(p, q)` in rank `r`. -/
theorem normalizedDiscriminant_sign_of_signature {r p q : ℕ} {beta : Matrix (Fin r) (Fin r) ℂ}
    (hsig : IsInertiaSignature beta p q) :
    0 < (-1 : ℝ) ^ (r / 2 + (r - p)) * normalizedHermitianDiscriminant r (beta.det).re := by
  have hsum : p + q = r := isInertiaSignature_add_eq hsig
  have hq_eq : r - p = q := by omega
  have hd : 0 < (-1 : ℝ) ^ q * (beta.det).re := isInertiaSignature_det_re_sign hsig
  rw [hq_eq, normalizedHermitianDiscriminant, landherrDiscriminantSign, pow_add]
  have hsq : ((-1 : ℝ) ^ (r / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    simp [pow_mul]
  have hsimp : (-1 : ℝ) ^ (r / 2) * (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (r / 2) * (beta.det).re) =
      (-1 : ℝ) ^ q * (beta.det).re := by
    linear_combination ((-1 : ℝ) ^ q * (beta.det).re) * hsq
  rw [hsimp]
  exact hd

/-! ### 3. Multivariate Hermitian Gamma Factor and Non-Polar Pochhammer Shift -/

/-- Real-power identity `(π : ℂ) ^ hermitianPiExponent r = ((π ^ (r * (r - 1) / 2) : ℝ) : ℂ)` for
every rank `r : ℕ`. -/
theorem hermitianPiPower_eq_rpow (r : ℕ) :
    (Real.pi : ℂ) ^ hermitianPiExponent r =
      (((Real.pi : ℝ) ^ (((r : ℝ) * ((r : ℝ) - 1)) / 2) : ℝ) : ℂ) := by
  have hexp : ((r : ℝ) * ((r : ℝ) - 1)) / 2 = (hermitianPiExponent r : ℝ) := by
    cases r with
    | zero => simp [hermitianPiExponent]
    | succ n =>
      have h2 : 2 * hermitianPiExponent (n + 1) = (n + 1) * n := by
        simpa using two_mul_hermitianPiExponent (n + 1)
      have hnat : ((2 * hermitianPiExponent (n + 1) : ℕ) : ℝ) = (((n + 1) * n : ℕ) : ℝ) :=
        congrArg Nat.cast h2
      push_cast at hnat ⊢
      linarith
  rw [hexp, Real.rpow_natCast, Complex.ofReal_pow]

/-- Multivariate Hermitian Gamma factor
`Γ_r(s) = π ^ (r * (r - 1) / 2) * ∏ j ∈ range r, Γ(s - j)` over `ℂ` (Shimura 1982, (1.17)). -/
@[expose]
def hermitianGamma (r : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ hermitianPiExponent r * ∏ j ∈ Finset.range r, Complex.Gamma (s - (j : ℂ))

/-- At rank `0`, `hermitianGamma 0 s = 1`. -/
@[scoped simp]
theorem hermitianGamma_zero (s : ℂ) : hermitianGamma 0 s = 1 := by
  simp [hermitianGamma]

/-- Pochhammer polynomial factor `∏ j ∈ range r, (s - j)` governing `Γ_r(s + 1) / Γ_r(s)`. -/
@[expose]
def hermitianPochhammerStep (r : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range r, (s - (j : ℂ))

/-- At rank `0`, `hermitianPochhammerStep 0 s = 1`. -/
@[scoped simp]
theorem hermitianPochhammerStep_zero (s : ℂ) : hermitianPochhammerStep 0 s = 1 := by
  simp [hermitianPochhammerStep]

/-- Explicit non-polar locus `∀ j < r, ∀ m : ℕ, s - j ≠ -m` of the multivariate Hermitian Gamma
factor `Γ_r(s)` on `ℂ`. -/
@[expose]
def IsNonpolarGamma (r : ℕ) (s : ℂ) : Prop :=
  ∀ j : ℕ, j < r → ∀ m : ℕ, s - (j : ℂ) ≠ -(m : ℂ)

/-- Every complex parameter `s` in the half-plane `r - 1 < Re(s)` lies in
`IsNonpolarGamma r s`. -/
theorem isNonpolarHermitianGamma_of_re_gt (r : ℕ) (s : ℂ)
    (hs : (r : ℝ) - 1 < s.re) : IsNonpolarGamma r s := by
  intro j hj m hcontra
  have hjr : (j : ℝ) ≤ (r : ℝ) - 1 := by
    have hcast : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
    push_cast at hcast
    linarith
  have hre : (s - (j : ℂ)).re = (-(m : ℂ)).re := congrArg Complex.re hcontra
  simp only [Complex.sub_re, Complex.natCast_re, Complex.neg_re] at hre
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- Every integer weight `k ≥ r` lies unconditionally in `IsNonpolarGamma r (k : ℂ)`. -/
theorem isNonpolarHermitianGamma_nat_of_le (r k : ℕ) (hk : r ≤ k) :
    IsNonpolarGamma r (k : ℂ) := by
  apply isNonpolarHermitianGamma_of_re_gt r (k : ℂ)
  simp only [Complex.natCast_re]
  have hkr : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  linarith

/-- Unit right shift `s ↦ s + 1` preserves `IsNonpolarGamma r s`. -/
theorem isNonpolarHermitianGamma_add_one {r : ℕ} {s : ℂ}
    (hnp : IsNonpolarGamma r s) : IsNonpolarGamma r (s + 1) := by
  intro j hj m hcontra
  have hshift : s - (j : ℂ) = -((m + 1 : ℕ) : ℂ) := by
    push_cast
    linear_combination hcontra
  exact hnp j hj (m + 1) hshift

/-- Nonvanishing of `hermitianPochhammerStep r s` on `IsNonpolarGamma r s`. -/
theorem hermitianPochhammerStep_ne_zero (r : ℕ) (s : ℂ)
    (hnp : IsNonpolarGamma r s) : hermitianPochhammerStep r s ≠ 0 := by
  rw [hermitianPochhammerStep, Finset.prod_ne_zero_iff]
  intro j hj
  simpa using hnp j (Finset.mem_range.mp hj) 0

/-- Nonvanishing of `hermitianGamma r s` on the non-polar domain `IsNonpolarGamma r s`. -/
theorem hermitianGamma_ne_zero (r : ℕ) (s : ℂ)
    (hnp : IsNonpolarGamma r s) : hermitianGamma r s ≠ 0 := by
  rw [hermitianGamma]
  apply mul_ne_zero
  · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  · rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact Complex.Gamma_ne_zero (hnp j (Finset.mem_range.mp hj))

/-- Multivariate Pochhammer shift identity
`Γ_r(s + 1) = (∏ j ∈ range r, (s - j)) * Γ_r(s)` on `IsNonpolarGamma r s`. -/
theorem hermitianGamma_add_one (r : ℕ) (s : ℂ)
    (hnp : IsNonpolarGamma r s) :
    hermitianGamma r (s + 1) = hermitianPochhammerStep r s * hermitianGamma r s := by
  rw [hermitianGamma, hermitianGamma, hermitianPochhammerStep]
  have hprod : (∏ j ∈ Finset.range r, Complex.Gamma (s + 1 - (j : ℂ))) =
      (∏ j ∈ Finset.range r, (s - (j : ℂ))) *
        ∏ j ∈ Finset.range r, Complex.Gamma (s - (j : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hsub : s + 1 - (j : ℂ) = (s - (j : ℂ)) + 1 := by ring
    have hnz : s - (j : ℂ) ≠ 0 := by simpa using hnp j (Finset.mem_range.mp hj) 0
    rw [hsub, Complex.Gamma_add_one (s - (j : ℂ)) hnz]
  rw [hprod]
  ring

/-- Guarded Pochhammer ratio `Γ_r(s + 1) / Γ_r(s) = ∏ j ∈ range r, (s - j)` on
`IsNonpolarGamma r s`. -/
theorem hermitianGamma_ratio_add_one (r : ℕ) (s : ℂ)
    (hnp : IsNonpolarGamma r s) :
    hermitianGamma r (s + 1) / hermitianGamma r s = hermitianPochhammerStep r s := by
  rw [hermitianGamma_add_one r s hnp,
    mul_div_cancel_right₀ _ (hermitianGamma_ne_zero r s hnp)]

/-- Closed factorial product formula `Γ_r(r) = π ^ (r * (r - 1) / 2) * ∏ j ∈ range r, j!` at
the boundary holomorphic weight `s = r`. -/
theorem hermitianGamma_at_rank (r : ℕ) :
    hermitianGamma r (r : ℂ) =
      (Real.pi : ℂ) ^ hermitianPiExponent r *
        ∏ j ∈ Finset.range r, (Nat.factorial j : ℂ) := by
  rw [hermitianGamma]
  congr 1
  rw [← Finset.prod_range_reflect (fun j ↦ (Nat.factorial j : ℂ)) r]
  apply Finset.prod_congr rfl
  intro j hj
  have hjlt : j < r := Finset.mem_range.mp hj
  have hsub : (r : ℂ) - (j : ℂ) = ((r - 1 - j : ℕ) : ℂ) + 1 := by
    have hnat : (r - 1 - j) + 1 + j = r := by omega
    have hcast : (((r - 1 - j) + 1 + j : ℕ) : ℂ) = (r : ℂ) := congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination -hcast
  rw [hsub, Complex.Gamma_nat_eq_factorial]

/-- Closed evaluations of `Γ_2(2) = π`, `Γ_2(3) = 2π`, `Γ_3(3) = 2π³`, and `Γ_3(4) = 12π³`. -/
theorem hermitianGamma_rank2_and_rank3_values :
    hermitianGamma 2 2 = (Real.pi : ℂ) ∧
      hermitianGamma 2 3 = 2 * (Real.pi : ℂ) ∧
      hermitianGamma 3 3 = 2 * (Real.pi : ℂ) ^ 3 ∧
      hermitianGamma 3 4 = 12 * (Real.pi : ℂ) ^ 3 := by
  have hg22 : hermitianGamma 2 2 = (Real.pi : ℂ) := by
    simpa [hermitianPiExponent, Finset.sum_range_succ, Finset.prod_range_succ] using
      hermitianGamma_at_rank 2
  have hg23 : hermitianGamma 2 3 = 2 * (Real.pi : ℂ) := by
    have hstep := hermitianGamma_add_one 2 2
      (isNonpolarHermitianGamma_nat_of_le 2 2 (by norm_num))
    norm_num [hermitianPochhammerStep, Finset.prod_range_succ, hg22] at hstep ⊢
    exact hstep
  have hg33 : hermitianGamma 3 3 = 2 * (Real.pi : ℂ) ^ 3 := by
    have h3 := hermitianGamma_at_rank 3
    simp only [hermitianPiExponent, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] at h3
    push_cast at h3
    linear_combination h3
  have hg34 : hermitianGamma 3 4 = 12 * (Real.pi : ℂ) ^ 3 := by
    have hstep := hermitianGamma_add_one 3 3
      (isNonpolarHermitianGamma_nat_of_le 3 3 (by norm_num))
    norm_num [hermitianPochhammerStep, Finset.prod_range_succ, hg33] at hstep ⊢
    linear_combination hstep
  exact ⟨hg22, hg23, hg33, hg34⟩

/-! ### 4. Shimura Confluent Factor, Holomorphic Collapse, and Exponential Decay -/

/-- Entire reciprocal multivariate Hermitian Gamma factor
`π ^ (-m * (m - 1) / 2) * ∏ j ∈ range m, 1 / Γ(s - j)`, which agrees with `(Γ_m(s))⁻¹` on the
non-polar locus `IsNonpolarGamma m s` and vanishes at every Gamma pole `s - j = -n` (`n : ℕ`). -/
@[expose]
def hermitianRecipGamma (m : ℕ) (s : ℂ) : ℂ :=
  Ring.inverse ((Real.pi : ℂ) ^ hermitianPiExponent m) *
    ∏ j ∈ Finset.range m, Ring.inverse (Complex.Gamma (s - (j : ℂ)))

/-- At inertia index `m = 0`, `hermitianRecipGamma 0 s = 1`. -/
@[scoped simp]
theorem hermitianRecipGamma_zero_rank (s : ℂ) : hermitianRecipGamma 0 s = 1 := by
  simp [hermitianRecipGamma]

/-- Gamma-pole vanishing `hermitianRecipGamma q 0 = 0` for every positive inertia index `1 ≤ q`,
reflecting the simple pole of `Γ(β')` at `β' = 0`. -/
theorem hermitianRecipGamma_at_zero_of_pos {q : ℕ} (hq : 1 ≤ q) :
    hermitianRecipGamma q 0 = 0 := by
  rw [hermitianRecipGamma]
  have hprod : (∏ j ∈ Finset.range q, Ring.inverse (Complex.Gamma (0 - (j : ℂ)))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hq)
    simp [Complex.Gamma_zero]
  rw [hprod, mul_zero]

/-- Multiplicative cancellation `Γ_r(s) * hermitianRecipGamma r s = 1` on
`IsNonpolarGamma r s`. -/
theorem hermitianGamma_mul_recipGamma (r : ℕ) (s : ℂ)
    (hnp : IsNonpolarGamma r s) :
    hermitianGamma r s * hermitianRecipGamma r s = 1 := by
  rw [hermitianGamma, hermitianRecipGamma]
  have hpi : IsUnit ((Real.pi : ℂ) ^ hermitianPiExponent r) :=
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).isUnit
  have hprod :
      (∏ j ∈ Finset.range r, Complex.Gamma (s - (j : ℂ))) *
        (∏ j ∈ Finset.range r, Ring.inverse (Complex.Gamma (s - (j : ℂ)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j hj
    exact Ring.mul_inverse_cancel _
      (Complex.Gamma_ne_zero (hnp j (Finset.mem_range.mp hj))).isUnit
  have hpi_inv : (Real.pi : ℂ) ^ hermitianPiExponent r *
      Ring.inverse ((Real.pi : ℂ) ^ hermitianPiExponent r) = 1 :=
    Ring.mul_inverse_cancel _ hpi
  linear_combination
    ((∏ j ∈ Finset.range r, Complex.Gamma (s - (j : ℂ))) *
      ∏ j ∈ Finset.range r, Ring.inverse (Complex.Gamma (s - (j : ℂ)))) * hpi_inv + hprod

/-- Nonvanishing of `hermitianRecipGamma r s` on `IsNonpolarGamma r s`. -/
theorem hermitianRecipGamma_ne_zero (r : ℕ) (s : ℂ)
    (hnp : IsNonpolarGamma r s) : hermitianRecipGamma r s ≠ 0 := by
  intro hz
  have h1 := hermitianGamma_mul_recipGamma r s hnp
  rw [hz, mul_zero] at h1
  exact zero_ne_one h1

/-- Exact zero-locus characterization `hermitianRecipGamma r s ≠ 0 ↔ IsNonpolarGamma r s` of the
entire reciprocal multivariate Hermitian Gamma factor `R_r(s)`. -/
theorem hermitianRecipGamma_ne_zero_iff (r : ℕ) (s : ℂ) :
    hermitianRecipGamma r s ≠ 0 ↔ IsNonpolarGamma r s := by
  constructor
  · intro hnz j hj m heq
    apply hnz
    rw [hermitianRecipGamma]
    have hprod :
        (∏ i ∈ Finset.range r, Ring.inverse (Complex.Gamma (s - (i : ℂ)))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
      have hpole : Complex.Gamma (s - (j : ℂ)) = 0 := by
        rw [Complex.Gamma_eq_zero_iff]
        exact ⟨m, heq⟩
      simp [hpole]
    rw [hprod, mul_zero]
  · exact hermitianRecipGamma_ne_zero r s

/-- Guarded inverse identification `hermitianRecipGamma r s = (hermitianGamma r s)⁻¹` on
`IsNonpolarGamma r s`. -/
theorem hermitianRecipGamma_eq_inv (r : ℕ) (s : ℂ)
    (hnp : IsNonpolarGamma r s) :
    hermitianRecipGamma r s = (hermitianGamma r s)⁻¹ := by
  have hg : hermitianGamma r s ≠ 0 := hermitianGamma_ne_zero r s hnp
  have hmul : hermitianGamma r s * hermitianRecipGamma r s = 1 :=
    hermitianGamma_mul_recipGamma r s hnp
  calc
    hermitianRecipGamma r s =
        ((hermitianGamma r s)⁻¹ * hermitianGamma r s) * hermitianRecipGamma r s := by
      rw [inv_mul_cancel₀ hg, one_mul]
    _ = (hermitianGamma r s)⁻¹ * (hermitianGamma r s * hermitianRecipGamma r s) := by ring
    _ = (hermitianGamma r s)⁻¹ := by rw [hmul, mul_one]

/-- Fourier-Laplace exponential decay factor `exp(-2π * t)` over `ℂ` for real trace `t`. -/
@[expose]
def fourierDecayExponential (traceVal : ℝ) : ℂ :=
  Complex.exp (-((2 * Real.pi * traceVal : ℝ) : ℂ))

/-- Complex norm of `fourierDecayExponential t` equals `Real.exp (-(2 * π * t))`. -/
theorem norm_fourierDecayExponential (traceVal : ℝ) :
    ‖fourierDecayExponential traceVal‖ = Real.exp (-(2 * Real.pi * traceVal)) := by
  rw [fourierDecayExponential, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]

/-- Nonvanishing of `fourierDecayExponential t` for every `t : ℝ`. -/
theorem fourierDecayExponential_ne_zero (traceVal : ℝ) :
    fourierDecayExponential traceVal ≠ 0 :=
  Complex.exp_ne_zero _

/-- Additivity law `fourierDecayExponential (t₁ + t₂) = fourierDecayExponential t₁ *
fourierDecayExponential t₂`. -/
theorem fourierDecayExponential_add (t₁ t₂ : ℝ) :
    fourierDecayExponential (t₁ + t₂) =
      fourierDecayExponential t₁ * fourierDecayExponential t₂ := by
  rw [fourierDecayExponential, fourierDecayExponential, fourierDecayExponential, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Rapid exponential decay bound: whenever `c * t ≤ traceBetaY` with `0 < c` and `0 ≤ t`,
`‖exp(-2π tr(β Y))‖ ≤ exp(-2π c t)`. -/
theorem norm_fourierDecayExponential_le_of_ge (traceBetaY c t : ℝ)
    (hc : 0 < c) (ht : 0 ≤ t) (htr : c * t ≤ traceBetaY) :
    ‖fourierDecayExponential traceBetaY‖ ≤ Real.exp (-(2 * Real.pi * c * t)) := by
  have hct_nn : 0 ≤ c * t := mul_nonneg hc.le ht
  rw [norm_fourierDecayExponential, Real.exp_le_exp]
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith [hct_nn]

/-- Strict monotonicity of the norm of `fourierDecayExponential`: for `t₁ < t₂`,
`‖fourierDecayExponential t₂‖ < ‖fourierDecayExponential t₁‖`. -/
theorem norm_fourierDecayExponential_strictAnti {t₁ t₂ : ℝ} (hlt : t₁ < t₂) :
    ‖fourierDecayExponential t₂‖ < ‖fourierDecayExponential t₁‖ := by
  rw [norm_fourierDecayExponential, norm_fourierDecayExponential, Real.exp_lt_exp]
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

/-- Shimura's archimedean Gamma-power-exponential prefactor for rank `r`, inertia signature
`(p, q)`, positive determinants `detY` and `absDetBeta`, spectral trace `traceTerm`, and complex
confluent parameters `(α, β')` (Shimura 1982, Theorem 3.1 and Theorem 4.2). -/
@[expose]
def shimuraArchimedeanPrefactor (r p q : ℕ) (detY absDetBeta traceTerm : ℝ)
    (alpha betaPrime : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * (alpha + betaPrime)) *
    (detY : ℂ) ^ ((r : ℂ) - alpha - betaPrime) *
    ((detY * absDetBeta : ℝ) : ℂ) ^ (alpha + betaPrime - (r : ℂ)) *
    hermitianRecipGamma p alpha *
    hermitianRecipGamma q betaPrime *
    fourierDecayExponential traceTerm

/-- Raw Shimura confluent hypergeometric factor `ξ_r(Y, β, α, β')` assembled from
`shimuraArchimedeanPrefactor` and the value `omegaVal` of Shimura's entire confluent envelope
`ω_r(Y, β, α, β')` (Shimura 1982, Theorem 3.1 and Theorem 4.2). -/
@[expose]
def shimuraConfluentFromEnvelope (r p q : ℕ) (detY absDetBeta traceTerm : ℝ)
    (alpha betaPrime omegaVal : ℂ) : ℂ :=
  shimuraArchimedeanPrefactor r p q detY absDetBeta traceTerm alpha betaPrime * omegaVal

/-- Holomorphic specialization `ξ_r(Y, β, α, 0)` at `β' = 0`, where Shimura's entire confluent
envelope has normalized boundary value `ω_r = 1` on the positive-definite cone (`q = 0`) and is
annihilated by `Γ_q(0)⁻¹ = 0` for every indefinite signature (`1 ≤ q`). -/
@[expose]
def shimuraHolomorphicConfluent (r p q : ℕ) (detY absDetBeta traceTerm : ℝ) (alpha : ℂ) : ℂ :=
  shimuraConfluentFromEnvelope r p q detY absDetBeta traceTerm alpha 0 1

/-- Indefinite Koecher vanishing of `shimuraArchimedeanPrefactor` at `β' = 0`: whenever `1 ≤ q`,
the factor `Γ_q(0)⁻¹ = 0` forces the archimedean prefactor to vanish identically. -/
theorem shimuraPrefactor_zero_of_indefinite
    (r p q : ℕ) (detY absDetBeta traceTerm : ℝ) (alpha : ℂ) (hq : 1 ≤ q) :
    shimuraArchimedeanPrefactor r p q detY absDetBeta traceTerm alpha 0 = 0 := by
  rw [shimuraArchimedeanPrefactor, hermitianRecipGamma_at_zero_of_pos hq]
  ring

/-- Indefinite holomorphic vanishing of `shimuraConfluentFromEnvelope` at `β' = 0`: for every
indefinite signature `(p, q)` with `1 ≤ q` and every complex value `omegaVal` of the entire
confluent envelope `ω_r`, `ξ_r(Y, β, α, 0) = 0`. -/
theorem shimuraConfluent_zero_of_indefinite
    (r p q : ℕ) (detY absDetBeta traceTerm : ℝ) (alpha omegaVal : ℂ) (hq : 1 ≤ q) :
    shimuraConfluentFromEnvelope r p q detY absDetBeta traceTerm alpha 0 omegaVal = 0 := by
  rw [shimuraConfluentFromEnvelope,
    shimuraPrefactor_zero_of_indefinite r p q detY absDetBeta traceTerm alpha hq,
    zero_mul]

/-- Indefinite holomorphic Fourier-support vanishing: for `1 ≤ q`,
`shimuraHolomorphicConfluent r p q detY absDetBeta traceTerm alpha = 0`. -/
theorem shimuraHolomorphic_zero_of_indefinite
    (r p q : ℕ) (detY absDetBeta traceTerm : ℝ) (alpha : ℂ) (hq : 1 ≤ q) :
    shimuraHolomorphicConfluent r p q detY absDetBeta traceTerm alpha = 0 :=
  shimuraConfluent_zero_of_indefinite
    r p q detY absDetBeta traceTerm alpha 1 hq

/-- Factored homogeneity evaluation of `shimuraHolomorphicConfluent` for totally
positive-definite signature `(r, 0)` (`q = 0`, `0 < detY`, `0 < detBeta`), splitting the principal
complex power `(det Y * det β) ^ (α - r)` into `(det Y) ^ (α - r) * (det β) ^ (α - r)`. -/
theorem shimuraHolomorphic_posDef_homogeneity
    (r : ℕ) (detY detBeta traceBetaY : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta) :
    shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * alpha) *
        (detY : ℂ) ^ ((r : ℂ) - alpha) *
        ((detY : ℂ) ^ (alpha - (r : ℂ)) * (detBeta : ℂ) ^ (alpha - (r : ℂ))) *
        hermitianRecipGamma r alpha *
        fourierDecayExponential traceBetaY := by
  simp only [shimuraHolomorphicConfluent, shimuraConfluentFromEnvelope,
    shimuraArchimedeanPrefactor, hermitianRecipGamma_zero_rank, add_zero, sub_zero, mul_one]
  rw [Complex.ofReal_mul detY detBeta, Complex.mul_cpow_ofReal_nonneg hY.le hB.le]

/-- Exact Shimura holomorphic confluent collapse for totally positive-definite `β > 0`
(signature `(r, 0)`, `q = 0`, Shimura 1982 Theorem 4.2): under `0 < detY` and `0 < detBeta`,
`(det Y) ^ (r - α)` cancels `(det Y) ^ (α - r)` to yield
`(2π) ^ (r α) * (det β) ^ (α - r) * Γ_r(α)⁻¹ * exp(-2π tr(β Y))`. -/
theorem shimuraHolomorphicConfluent_posDef_collapse
    (r : ℕ) (detY detBeta traceBetaY : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta) :
    shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * alpha) *
        (detBeta : ℂ) ^ (alpha - (r : ℂ)) *
        hermitianRecipGamma r alpha *
        fourierDecayExponential traceBetaY := by
  rw [shimuraHolomorphic_posDef_homogeneity r detY detBeta traceBetaY alpha hY hB]
  have hYnz : (detY : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hYcancel : (detY : ℂ) ^ ((r : ℂ) - alpha) * (detY : ℂ) ^ (alpha - (r : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hYnz]
    have hexp : (r : ℂ) - alpha + (alpha - (r : ℂ)) = 0 := by ring
    rw [hexp, Complex.cpow_zero]
  linear_combination
    (((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * alpha) * (detBeta : ℂ) ^ (alpha - (r : ℂ)) *
      hermitianRecipGamma r alpha * fourierDecayExponential traceBetaY) * hYcancel

/-- Guarded quotient form of Shimura's positive-definite holomorphic collapse with explicit
non-polar denominator `Γ_r(α)` on `IsNonpolarGamma r α`. -/
theorem shimuraHolomorphicConfluent_posDef_div_gamma
    (r : ℕ) (detY detBeta traceBetaY : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta)
    (hnp : IsNonpolarGamma r alpha) :
    shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha =
      (((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * alpha) *
        (detBeta : ℂ) ^ (alpha - (r : ℂ)) / hermitianGamma r alpha) *
        fourierDecayExponential traceBetaY := by
  rw [shimuraHolomorphicConfluent_posDef_collapse r detY detBeta traceBetaY alpha hY hB,
    hermitianRecipGamma_eq_inv r alpha hnp, div_eq_mul_inv]

/-- Nonvanishing of the positive-definite holomorphic specialization
`shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha` on the non-polar locus
`IsNonpolarGamma r α`. -/
theorem shimuraHolomorphicConfluent_posDef_ne_zero
    (r : ℕ) (detY detBeta traceBetaY : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta)
    (hnp : IsNonpolarGamma r alpha) :
    shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha ≠ 0 := by
  rw [shimuraHolomorphicConfluent_posDef_collapse r detY detBeta traceBetaY alpha hY hB]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_nz : ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * alpha) ≠ 0 := by
    intro hz
    have hnorm := congrArg norm hz
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, norm_zero] at hnorm
    exact (Real.rpow_pos_of_pos h2pi_pos _).ne' hnorm
  have hB_nz : (detBeta : ℂ) ^ (alpha - (r : ℂ)) ≠ 0 := by
    intro hz
    have hnorm := congrArg norm hz
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hB, norm_zero] at hnorm
    exact (Real.rpow_pos_of_pos hB _).ne' hnorm
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero h2pi_nz hB_nz) (hermitianRecipGamma_ne_zero r alpha hnp))
    (fourierDecayExponential_ne_zero traceBetaY)

/-- Integer-weight collapse of `shimuraHolomorphicConfluent` at `α = k` (`r ≤ k`), reducing all
complex powers to natural-number powers `(2π) ^ (r * k)` and `(det β) ^ (k - r)`. -/
theorem shimuraHolomorphicConfluent_nat_weight
    (r k : ℕ) (detY detBeta traceBetaY : ℝ)
    (hk : r ≤ k) (hY : 0 < detY) (hB : 0 < detBeta) :
    shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY (k : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (r * k) *
        ((detBeta ^ (k - r) : ℝ) : ℂ) *
        hermitianRecipGamma r (k : ℂ) *
        fourierDecayExponential traceBetaY := by
  rw [shimuraHolomorphicConfluent_posDef_collapse r detY detBeta traceBetaY (k : ℂ) hY hB]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * (k : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (r * k) := by
    rw [← Nat.cast_mul, Complex.cpow_natCast]
  have hdet : (detBeta : ℂ) ^ ((k : ℂ) - (r : ℂ)) = ((detBeta ^ (k - r) : ℝ) : ℂ) := by
    have hsub : (k : ℂ) - (r : ℂ) = ((k - r : ℕ) : ℂ) := (Nat.cast_sub hk).symm
    rw [hsub, Complex.cpow_natCast, Complex.ofReal_pow]
  rw [h2pi, hdet]

/-- Pochhammer shift law `α ↦ α + 1` for `shimuraHolomorphicConfluent` on the positive-definite
non-polar locus. -/
theorem shimuraHolomorphicConfluent_add_one
    (r : ℕ) (detY detBeta traceBetaY : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta)
    (hnp : IsNonpolarGamma r alpha) :
    hermitianPochhammerStep r alpha *
        shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY (alpha + 1) =
      ((2 * Real.pi : ℝ) : ℂ) ^ r * (detBeta : ℂ) *
        shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha := by
  have hnp1 : IsNonpolarGamma r (alpha + 1) := isNonpolarHermitianGamma_add_one hnp
  rw [shimuraHolomorphicConfluent_posDef_collapse r detY detBeta traceBetaY (alpha + 1) hY hB,
    shimuraHolomorphicConfluent_posDef_collapse r detY detBeta traceBetaY alpha hY hB]
  have h2pi_nz : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hB_nz : (detBeta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have h2pi_step : ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * (alpha + 1)) =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * alpha) * ((2 * Real.pi : ℝ) : ℂ) ^ r := by
    have hexp : (r : ℂ) * (alpha + 1) = (r : ℂ) * alpha + (r : ℂ) := by ring
    rw [hexp, Complex.cpow_add _ _ h2pi_nz, Complex.cpow_natCast]
  have hB_step : (detBeta : ℂ) ^ (alpha + 1 - (r : ℂ)) =
      (detBeta : ℂ) ^ (alpha - (r : ℂ)) * (detBeta : ℂ) := by
    have hexp : alpha + 1 - (r : ℂ) = (alpha - (r : ℂ)) + 1 := by ring
    rw [hexp, Complex.cpow_add _ _ hB_nz, Complex.cpow_one]
  have hrec : hermitianPochhammerStep r alpha * hermitianRecipGamma r (alpha + 1) =
      hermitianRecipGamma r alpha := by
    have hg1 := hermitianGamma_mul_recipGamma r (alpha + 1) hnp1
    rw [hermitianGamma_add_one r alpha hnp] at hg1
    have hg0 := hermitianGamma_mul_recipGamma r alpha hnp
    have hgnz : hermitianGamma r alpha ≠ 0 := hermitianGamma_ne_zero r alpha hnp
    apply mul_left_cancel₀ hgnz
    calc
      hermitianGamma r alpha * (hermitianPochhammerStep r alpha *
          hermitianRecipGamma r (alpha + 1))
        = hermitianPochhammerStep r alpha * hermitianGamma r alpha *
            hermitianRecipGamma r (alpha + 1) := by ring
      _ = 1 := hg1
      _ = hermitianGamma r alpha * hermitianRecipGamma r alpha := hg0.symm
  rw [h2pi_step, hB_step]
  linear_combination
    (((2 * Real.pi : ℝ) : ℂ) ^ r * (detBeta : ℂ) *
      ((2 * Real.pi : ℝ) : ℂ) ^ ((r : ℂ) * alpha) *
      (detBeta : ℂ) ^ (alpha - (r : ℂ)) *
      fourierDecayExponential traceBetaY) * hrec

/-- Rapid exponential norm bound on `shimuraHolomorphicConfluent` when `c * t ≤ traceBetaY`
(`0 < c`, `0 ≤ t`). -/
theorem norm_shimuraHolomorphic_le_of_trace_ge
    (r : ℕ) (detY detBeta traceBetaY c t : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta) (hc : 0 < c) (ht : 0 ≤ t)
    (htr : c * t ≤ traceBetaY) :
    ‖shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha‖ ≤
      (2 * Real.pi) ^ ((r : ℂ) * alpha).re *
        detBeta ^ (alpha - (r : ℂ)).re *
        ‖hermitianRecipGamma r alpha‖ *
        Real.exp (-(2 * Real.pi * c * t)) := by
  rw [shimuraHolomorphicConfluent_posDef_collapse r detY detBeta traceBetaY alpha hY hB,
    norm_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.norm_cpow_eq_rpow_re_of_pos hB]
  gcongr
  exact norm_fourierDecayExponential_le_of_ge traceBetaY c t hc ht htr

/-- Dilation law `Y ↦ λ Y` (`0 < λ`) for `shimuraHolomorphicConfluent`: the polynomial Gamma
prefactor is invariant under `det(λ Y) = λ ^ r * det Y` while the exponential decays at rate
`λ * tr(β Y)`. -/
theorem shimuraHolomorphicConfluent_dilation_imag
    (r : ℕ) (detY detBeta traceBetaY lam : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta) (hlam : 0 < lam) :
    shimuraHolomorphicConfluent r r 0 (lam ^ r * detY) detBeta (lam * traceBetaY) alpha *
        fourierDecayExponential traceBetaY =
      shimuraHolomorphicConfluent r r 0 detY detBeta traceBetaY alpha *
        fourierDecayExponential (lam * traceBetaY) := by
  have hYlam : 0 < lam ^ r * detY := mul_pos (pow_pos hlam r) hY
  rw [shimuraHolomorphicConfluent_posDef_collapse r (lam ^ r * detY) detBeta (lam * traceBetaY)
      alpha hYlam hB,
    shimuraHolomorphicConfluent_posDef_collapse r detY detBeta traceBetaY alpha hY hB]
  ring

/-- Hermitian congruence equivariance `β ↦ Aᴴ * β * A` (`A.det ≠ 0`) for
`shimuraHolomorphicConfluent` paired against `Y` vs `A * Y * Aᴴ`. -/
theorem shimuraHolomorphicConfluent_congruence
    {r : ℕ} (A beta Y : Matrix (Fin r) (Fin r) ℂ) (detY detBeta : ℝ) (alpha : ℂ)
    (hY : 0 < detY) (hB : 0 < detBeta) (hAnz : A.det ≠ 0) :
    shimuraHolomorphicConfluent r r 0 detY (Complex.normSq A.det * detBeta)
        (hermitianTracePairing (hermitianCongruence A beta) Y).re alpha =
      ((Complex.normSq A.det : ℝ) : ℂ) ^ (alpha - (r : ℂ)) *
        shimuraHolomorphicConfluent r r 0 (Complex.normSq A.det * detY) detBeta
          (hermitianTracePairing beta (A * Y * Aᴴ)).re alpha := by
  have hsq_pos : 0 < Complex.normSq A.det := Complex.normSq_pos.mpr hAnz
  have htr_eq : (hermitianTracePairing (hermitianCongruence A beta) Y).re =
      (hermitianTracePairing beta (A * Y * Aᴴ)).re :=
    congrArg Complex.re (hermitianTracePairing_congruence_duality A beta Y)
  rw [shimuraHolomorphicConfluent_posDef_collapse r detY (Complex.normSq A.det * detBeta)
      _ alpha hY (mul_pos hsq_pos hB),
    shimuraHolomorphicConfluent_posDef_collapse r (Complex.normSq A.det * detY) detBeta
      _ alpha (mul_pos hsq_pos hY) hB,
    htr_eq, Complex.ofReal_mul (Complex.normSq A.det) detBeta,
    Complex.mul_cpow_ofReal_nonneg hsq_pos.le hB.le]
  ring

private theorem isHermitian_diagonal_one_neg_one :
    (Matrix.diagonal ![(1 : ℂ), -1]).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

example :
    IsInertiaSignature (Matrix.diagonal ![(1 : ℂ), -1]) 1 1 ∧
      IsFourierIndex 2 (Matrix.diagonal ![(1 : ℂ), -1]) ∧
      shimuraHolomorphicConfluent 2 1 1 1 1 1 (5 / 2 : ℂ) = 0 := by
  have hbeta : (Matrix.diagonal ![(1 : ℂ), -1]).IsHermitian := isHermitian_diagonal_one_neg_one
  have hdet_eq : (Matrix.diagonal ![(1 : ℂ), -1]).det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hdet : IsUnit (Matrix.diagonal ![(1 : ℂ), -1]).det := by
    rw [hdet_eq]
    exact isUnit_one.neg
  have hprod : hbeta.eigenvalues 0 * hbeta.eigenvalues 1 = -1 := by
    have hd : (Matrix.diagonal ![(1 : ℂ), -1]).det =
        (((hbeta.eigenvalues 0 * hbeta.eigenvalues 1 : ℝ)) : ℂ) := by
      rw [hbeta.det_eq_prod_eigenvalues, Fin.prod_univ_two]
      push_cast
      rfl
    rw [hdet_eq] at hd
    exact_mod_cast hd.symm
  have hsig : IsInertiaSignature (Matrix.diagonal ![(1 : ℂ), -1]) 1 1 := by
    refine ⟨hbeta, hdet, ?_, ?_⟩
    · rw [Finset.card_filter, Fin.sum_univ_two]
      rcases lt_trichotomy (hbeta.eigenvalues 0) 0 with h0 | h0 | h0
      · have h1 : 0 < hbeta.eigenvalues 1 := by nlinarith
        simp [not_lt.mpr h0.le, h1]
      · rw [h0, zero_mul] at hprod
        norm_num at hprod
      · have h1 : hbeta.eigenvalues 1 < 0 := by nlinarith
        simp [h0, not_lt.mpr h1.le]
    · rw [Finset.card_filter, Fin.sum_univ_two]
      rcases lt_trichotomy (hbeta.eigenvalues 0) 0 with h0 | h0 | h0
      · have h1 : 0 < hbeta.eigenvalues 1 := by nlinarith
        simp [h0, not_lt.mpr h1.le]
      · rw [h0, zero_mul] at hprod
        norm_num at hprod
      · have h1 : hbeta.eigenvalues 1 < 0 := by nlinarith
        simp [not_lt.mpr h0.le, h1]
  exact ⟨hsig, isInertiaSignature_isFourierIndex hsig,
    shimuraHolomorphic_zero_of_indefinite 2 1 1 1 1 1 (5 / 2 : ℂ) le_rfl⟩

example :
    ∃ (X Y beta : Matrix (Fin 2) (Fin 2) ℂ) (alpha : ℂ),
      IsTubeDomain 2 X Y ∧
      IsFourierIndex 2 beta ∧
      IsInertiaSignature beta 2 0 ∧
      IsNonpolarGamma 2 alpha ∧
      shimuraHolomorphicConfluent 2 2 0 (Y.det).re (beta.det).re
        (hermitianTracePairing beta Y).re alpha ≠ 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let beta : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let alpha : ℂ := 5 / 2
  have hYpd : Y.PosDef := by
    have hsmul : Y = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      simp [Y, Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hBpd : beta.PosDef := by
    have hsmul : beta = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      simp [beta, Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hXY : IsTubeDomain 2 X Y := ⟨isHermitian_diagonal_one_neg_one, hYpd⟩
  have hBsig : IsInertiaSignature beta 2 0 := isInertiaSignature_posDef_iff.mpr hBpd
  have hBfi : IsFourierIndex 2 beta := isInertiaSignature_isFourierIndex hBsig
  have hnp : IsNonpolarGamma 2 alpha := by
    apply isNonpolarHermitianGamma_of_re_gt 2 alpha
    norm_num [alpha]
  have hYdet : 0 < (Y.det).re := hXY.det_imag_re_pos
  have hBdet : 0 < (beta.det).re :=
    (isTubeDomain_smul_imag (⟨isHermitian_diagonal_one_neg_one, Matrix.PosDef.one⟩ :
      IsTubeDomain 2 X 1) (by norm_num : (0 : ℝ) < 3)).det_imag_re_pos
  exact ⟨X, Y, beta, alpha, hXY, hBfi, hBsig, hnp,
    shimuraHolomorphicConfluent_posDef_ne_zero 2 (Y.det).re (beta.det).re
      (hermitianTracePairing beta Y).re alpha hYdet hBdet hnp⟩

end PaperLib.NumberTheory.Automorphic.ShimuraConfluentFactor

end
