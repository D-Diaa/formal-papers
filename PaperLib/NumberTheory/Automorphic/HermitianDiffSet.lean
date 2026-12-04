module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incoherent Hermitian Collections, Obstruction Sets, and Central Derivative Isolation

Algebraic, arithmetic, and complex-analytic formalization of incoherent collections of rank-`n`
Hermitian spaces over imaginary quadratic extensions, their finite prime obstruction sets
`diffSet`, central vanishing of incoherent Eisenstein series, and Leibniz product-derivative
isolation of single-prime obstructions, following J. H. Bruinier, B. Howard, S. S. Kudla,
M. Rapoport, and T. Yang (*Astérisque* 421, 2020, Ch. 3, Sec. 3.2–3.4 and Prop. 4.3.1) and
S. S. Kudla (*Ann. of Math.* (2) 146, 1997, Thm. 1.1 and Sec. 5–7):

1. **Archimedean and non-archimedean Hermitian local invariants**: Hermitian signature pairs
   `SignaturePair`, the unitary Landherr-Kottwitz archimedean sign `archSign` equal to `(-1)^q`
   in `ℤˣ`, complex Hermitian matrix congruence `hermCongr`, `ℂ`-linear endomorphism glue
   `hermEndo`, real determinant sign invariance `realDetSign_hermCongr`, canonical signature Gram
   matrices `sigMatrix`, and `MulChar` norm-character invariants `charDetSign`.
2. **Adelic Hermitian sign families and the obstruction set**: `HermitianSignFamily`, global
   invariant product `globalSign`, `IsPlaceFamily`, `IsIncoherent`, `IsCoherent`, and the finite
   prime obstruction set `diffSet`, proving split-prime exclusion, exact `(-1)^#Diff` product
   parity, odd cardinality and nonemptiness for positive-definite coherent indices against an
   incoherent collection, and even finite cardinality when an indefinite index has odd `q`.
3. **Central vanishing and functional equation skew-symmetry**: `EulerWhittakerMode`,
   `evalEulerMode`, `VanishesOnDiff`, `fourierSum`, central vanishing of each mode and of finite
   Fourier expansions at `s = 0`, multiplicative local-to-global skew-symmetry, and `2`-torsion-free
   central vanishing over any domain `[CommRing R] [NoZeroDivisors R] [CharZero R]`.
4. **Leibniz derivative isolation of `#Diff = 1`**: genuine `HasDerivAt` product differentiation
   of `evalEulerMode` at `s = 0`, identical vanishing of the central derivative whenever
   `#Diff ≠ 1` (`3 ≤ #Diff`), uniqueness of the obstructing inert or ramified prime when the
   central derivative is nonzero, and exact single-prime factorization when `Diff = {p₀}`.
5. **Ground realizations and sharpness theorems**: closed ground families over Gaussian and
   Eisenstein quadratic fields, triple-obstructed `{3, 7, 11}` indices, coherent central
   nonvanishing, and unitary versus orthogonal archimedean sign separation.
-/

@[expose] public section

open Complex Matrix

namespace NumberTheory.Automorphic.HermitianDiffSet

/-! ### 1. Archimedean and Non-Archimedean Hermitian Invariants -/

/-- Pair `(p, q)` of positive and negative inertia indices of a nondegenerate Hermitian form of
rank `p + q` over `ℂ / ℝ`. -/
structure SignaturePair where
  /-- Number `p` of positive eigenvalues in an orthogonal diagonalization. -/
  posCount : ℕ
  /-- Number `q` of negative eigenvalues in an orthogonal diagonalization. -/
  negCount : ℕ

/-- Extensionality for `SignaturePair`. -/
@[scoped ext] theorem signaturePair_ext {s₁ s₂ : SignaturePair}
    (hp : s₁.posCount = s₂.posCount) (hq : s₁.negCount = s₂.negCount) : s₁ = s₂ := by
  cases s₁
  cases s₂
  cases hp
  cases hq
  rfl

/-- Total Hermitian rank `p + q` of `sig : SignaturePair`. -/
def sigRank (sig : SignaturePair) : ℕ := sig.posCount + sig.negCount

/-- Rank of `⟨p, q⟩` is `p + q`. -/
@[scoped simp] theorem sigRank_mk (p q : ℕ) : sigRank ⟨p, q⟩ = p + q := rfl

/-- Unitary/Hermitian Landherr-Kottwitz archimedean local invariant `χ_∞((-1)^q) = (-1)^q ∈ ℤˣ`
of a Hermitian space of signature `(p, q)`. -/
def archSign (sig : SignaturePair) : ℤˣ := (-1 : ℤˣ) ^ sig.negCount

/-- Archimedean Landherr-Kottwitz sign of `⟨p, q⟩` equals `(-1)^q`. -/
@[scoped simp] theorem archSign_mk (p q : ℕ) : archSign ⟨p, q⟩ = (-1 : ℤˣ) ^ q := rfl

/-- Positive-definite Hermitian signature `(n, 0)` of rank `n`. -/
def posDefSig (n : ℕ) : SignaturePair := ⟨n, 0⟩

/-- Unitary Shimura indefinite Hermitian signature `(m, 1)` of rank `m + 1`. -/
def shimuraSig (m : ℕ) : SignaturePair := ⟨m, 1⟩

/-- Every positive-definite signature `(n, 0)` has archimedean Hermitian invariant `+1`. -/
@[scoped simp] theorem archSign_posDefSig (n : ℕ) : archSign (posDefSig n) = 1 := rfl

/-- Every unitary Shimura signature `(m, 1)` has archimedean Hermitian invariant `-1`. -/
@[scoped simp] theorem archSign_shimuraSig (m : ℕ) : archSign (shimuraSig m) = -1 :=
  pow_one (-1 : ℤˣ)

/-- When `m + 1 = n`, the signature `(m, 1)` has rank `n` and archimedean invariant `-1`. -/
theorem archSign_lorentz_of_add_one {n m : ℕ} (hm : m + 1 = n) :
    sigRank (shimuraSig m) = n ∧ archSign (shimuraSig m) = -1 :=
  ⟨hm, archSign_shimuraSig m⟩

private theorem neg_one_unit_pow_even {q : ℕ} (hq : Even q) : (-1 : ℤˣ) ^ q = 1 := by
  obtain ⟨k, rfl⟩ := hq
  rw [← two_mul, pow_mul]
  have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
  rw [hsq, one_pow]

private theorem neg_one_unit_pow_odd {q : ℕ} (hq : Odd q) : (-1 : ℤˣ) ^ q = -1 := by
  obtain ⟨k, rfl⟩ := hq
  rw [pow_add, pow_one, pow_mul]
  have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
  rw [hsq, one_pow, one_mul]

/-- The archimedean Hermitian sign `archSign sig` equals `1` iff `sig.negCount` is even. -/
theorem archSign_eq_one_iff_even (sig : SignaturePair) :
    archSign sig = 1 ↔ Even sig.negCount := by
  constructor
  · intro h
    rcases Nat.even_or_odd sig.negCount with he | ho
    · exact he
    · exfalso
      have hneg : archSign sig = -1 := neg_one_unit_pow_odd ho
      rw [h] at hneg
      exact absurd (congrArg Units.val hneg) (by decide)
  · exact neg_one_unit_pow_even

/-- The archimedean Hermitian sign `archSign sig` equals `-1` iff `sig.negCount` is odd. -/
theorem archSign_eq_neg_one_iff_odd (sig : SignaturePair) :
    archSign sig = -1 ↔ Odd sig.negCount := by
  constructor
  · intro h
    rcases Nat.even_or_odd sig.negCount with he | ho
    · exfalso
      have hone : archSign sig = 1 := neg_one_unit_pow_even he
      rw [h] at hone
      exact absurd (congrArg Units.val hone) (by decide)
    · exact ho
  · exact neg_one_unit_pow_odd

/-- Conjugate-transpose congruence transformation `Pᴴ * H * P` of a complex `n × n` matrix `H` by
`P ∈ GL(n, ℂ)`. -/
def hermCongr {n : ℕ} (P : GL (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (P : Matrix (Fin n) (Fin n) ℂ)ᴴ * H * (P : Matrix (Fin n) (Fin n) ℂ)

/-- Standard `ℂ`-linear endomorphism `(Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)` attached to `H`. -/
noncomputable def hermEndo {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.toLin' H

/-- Sign in `ℤˣ` of the real part of `det H`, representing the archimedean norm-character sign on
nonsingular complex Hermitian matrices. -/
noncomputable def realDetSign {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : ℤˣ :=
  if 0 ≤ H.det.re then 1 else -1

/-- Canonical diagonal Hermitian Gram matrix of signature `sig = (p, q)` on `Fin (sigRank sig)`,
with `+1` on the first `p` coordinates and `-1` on the remaining `q` coordinates. -/
def sigMatrix (sig : SignaturePair) : Matrix (Fin (sigRank sig)) (Fin (sigRank sig)) ℂ :=
  Matrix.diagonal fun i : Fin (sigRank sig) ↦
    if (i : ℕ) < sig.posCount then (1 : ℂ) else (-1 : ℂ)

private theorem gl_isUnit_det {n : ℕ} {R₀ : Type*} [CommRing R₀] (P : GL (Fin n) R₀) :
    IsUnit (P : Matrix (Fin n) (Fin n) R₀).det := by
  have hmul : (P : Matrix (Fin n) (Fin n) R₀).det *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) R₀).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hmul2 : (↑P⁻¹ : Matrix (Fin n) (Fin n) R₀).det *
      (P : Matrix (Fin n) (Fin n) R₀).det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  exact ⟨⟨(P : Matrix (Fin n) (Fin n) R₀).det, (↑P⁻¹ : Matrix (Fin n) (Fin n) R₀).det,
    hmul, hmul2⟩, rfl⟩

/-- Every complex Hermitian matrix `H` has real determinant (`star H.det = H.det` and
`H.det.im = 0`), coinciding with the determinant of `hermEndo H`. -/
theorem det_im_zero_and_endo_det {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    star H.det = H.det ∧ H.det.im = 0 ∧ LinearMap.det (hermEndo H) = H.det := by
  have hstar : star H.det = H.det := by
    rw [← Matrix.det_conjTranspose, hH.eq]
  have him : H.det.im = 0 := by
    have h1 : (star H.det).im = H.det.im := congrArg Complex.im hstar
    rw [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact ⟨hstar, him, LinearMap.det_toLin' H⟩

/-- Congruence `hermCongr P H` preserves `Matrix.IsHermitian` and scales `(det H).re` by the
positive norm `Complex.normSq (det P)`. -/
theorem isHermitian_and_det_re_hermCongr {n : ℕ} (P : GL (Fin n) ℂ)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    (hermCongr P H).IsHermitian ∧
      (hermCongr P H).det.re =
        Complex.normSq (P : Matrix (Fin n) (Fin n) ℂ).det * H.det.re := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul (P : Matrix (Fin n) (Fin n) ℂ) hH, ?_⟩
  have hdet : (hermCongr P H).det =
      ((Complex.normSq (P : Matrix (Fin n) (Fin n) ℂ).det : ℝ) : ℂ) * H.det := by
    dsimp only [hermCongr]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
      Complex.normSq_eq_conj_mul_self]
    ring
  rw [hdet, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Nonsingularity and `GL(n, ℂ)`-congruence invariance of `realDetSign` on nonsingular complex
Hermitian matrices. -/
theorem realDetSign_hermCongr {n : ℕ} (P : GL (Fin n) ℂ) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hdet : IsUnit H.det) :
    IsUnit (hermCongr P H).det ∧ realDetSign (hermCongr P H) = realDetSign H := by
  have hPunit : IsUnit (P : Matrix (Fin n) (Fin n) ℂ).det := gl_isUnit_det P
  have hPconj : IsUnit (P : Matrix (Fin n) (Fin n) ℂ)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hPunit.star
  have hCunit : IsUnit (hermCongr P H).det := by
    dsimp only [hermCongr]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hPconj.mul hdet).mul hPunit
  refine ⟨hCunit, ?_⟩
  have hre := (isHermitian_and_det_re_hermCongr P hH).2
  have hpos : 0 < Complex.normSq (P : Matrix (Fin n) (Fin n) ℂ).det :=
    Complex.normSq_pos.mpr hPunit.ne_zero
  have him0 : H.det.im = 0 := (det_im_zero_and_endo_det hH).2.1
  have hHre_ne : H.det.re ≠ 0 := fun h0 ↦
    hdet.ne_zero (Complex.ext h0 him0)
  dsimp only [realDetSign]
  rw [hre]
  by_cases hnonneg : 0 ≤ H.det.re
  · have hmul : 0 ≤ Complex.normSq (P : Matrix (Fin n) (Fin n) ℂ).det * H.det.re :=
      mul_nonneg hpos.le hnonneg
    simp only [hnonneg, hmul, ↓reduceIte]
  · have hmul_neg : Complex.normSq (P : Matrix (Fin n) (Fin n) ℂ).det * H.det.re < 0 :=
      mul_neg_of_pos_of_neg hpos (lt_of_not_ge hnonneg)
    have hnot_mul : ¬ 0 ≤ Complex.normSq (P : Matrix (Fin n) (Fin n) ℂ).det * H.det.re :=
      not_le_of_gt hmul_neg
    simp only [hnonneg, hnot_mul, ↓reduceIte]

private theorem card_neg_indices (p q : ℕ) :
    (Finset.univ.filter fun i : Fin (p + q) ↦ ¬ (i : ℕ) < p).card = q := by
  let f : Fin q → Fin (p + q) := fun j ↦ ⟨p + j.1, by omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv : p + j₁.1 = p + j₂.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hsub : Finset.image f Finset.univ =
      Finset.univ.filter (fun i : Fin (p + q) ↦ ¬ (i : ℕ) < p) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      change ¬ p + j.1 < p
      omega
    · intro hi
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      refine ⟨⟨k, by omega⟩, Fin.ext hk.symm⟩
  rw [← hsub, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- The canonical signature matrix `sigMatrix sig` is Hermitian, involutive, and nonsingular with
exact determinant `(-1)^q`. -/
theorem sigMatrix_hermitian_and_det (sig : SignaturePair) :
    (sigMatrix sig).IsHermitian ∧
      sigMatrix sig * sigMatrix sig = 1 ∧
      (sigMatrix sig).det = (-1 : ℂ) ^ sig.negCount ∧
      IsUnit (sigMatrix sig).det := by
  have hHerm : (sigMatrix sig).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext i
    simp only [Pi.star_apply]
    by_cases h : (i : ℕ) < sig.posCount
    · simp [h]
    · simp [h]
  have hMul : sigMatrix sig * sigMatrix sig = 1 := by
    dsimp only [sigMatrix]
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    by_cases h : (i : ℕ) < sig.posCount
    · simp [h]
    · simp [h]
  have hDet : (sigMatrix sig).det = (-1 : ℂ) ^ sig.negCount := by
    dsimp only [sigMatrix]
    rw [Matrix.det_diagonal, Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
    exact congrArg ((-1 : ℂ) ^ ·) (card_neg_indices sig.posCount sig.negCount)
  have hUnit : IsUnit (sigMatrix sig).det := by
    rw [hDet]
    exact IsUnit.pow sig.negCount isUnit_one.neg
  exact ⟨hHerm, hMul, hDet, hUnit⟩

/-- Every matrix congruent under `GL(Fin (sigRank sig), ℂ)` to `sigMatrix sig` has `realDetSign`
equal to the Landherr-Kottwitz invariant `archSign sig = (-1)^q`. -/
theorem realDetSign_hermCongr_sigMatrix (sig : SignaturePair)
    (P : GL (Fin (sigRank sig)) ℂ) :
    realDetSign (sigMatrix sig) = archSign sig ∧
      realDetSign (hermCongr P (sigMatrix sig)) = archSign sig := by
  obtain ⟨hHerm, _, hDet, hUnit⟩ := sigMatrix_hermitian_and_det sig
  have hbase : realDetSign (sigMatrix sig) = archSign sig := by
    dsimp only [realDetSign]
    rw [hDet]
    rcases Nat.even_or_odd sig.negCount with he | ho
    · obtain ⟨k, hk⟩ := he
      have hpow : (-1 : ℂ) ^ sig.negCount = 1 := by
        rw [hk, ← two_mul, pow_mul]
        norm_num
      rw [hpow, Complex.one_re]
      simp only [zero_le_one, ↓reduceIte]
      exact (neg_one_unit_pow_even ⟨k, hk⟩).symm
    · obtain ⟨k, hk⟩ := ho
      have hpow : (-1 : ℂ) ^ sig.negCount = -1 := by
        rw [hk, pow_add, pow_one, pow_mul]
        norm_num
      rw [hpow, Complex.neg_re, Complex.one_re]
      have hnot : ¬ (0 : ℝ) ≤ -1 := by norm_num
      simp only [hnot, ↓reduceIte]
      exact (neg_one_unit_pow_odd ⟨k, hk⟩).symm
  refine ⟨hbase, ?_⟩
  rw [(realDetSign_hermCongr P hHerm hUnit).2, hbase]

/-- Non-archimedean norm-character local invariant `χ.toUnitHom (det H) ∈ ℤˣ` attached to a
multiplicative character `χ : MulChar R₀ ℤ` and a nonsingular matrix `H` over `R₀`. -/
noncomputable def charDetSign {n : ℕ} {R₀ : Type*} [CommRing R₀] (χ : MulChar R₀ ℤ)
    (H : Matrix (Fin n) (Fin n) R₀) (hdet : IsUnit H.det) : ℤˣ :=
  χ.toUnitHom hdet.unit

private theorem int_unit_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · decide

/-- Triviality of `charDetSign` for the split-place character `1 : MulChar R₀ ℤ`, and symmetric
congruence invariance `Pᵀ * H * P` over `R₀` for any `χ : MulChar R₀ ℤ`. -/
theorem charDetSign_one_and_congr {n : ℕ} {R₀ : Type*} [CommRing R₀] (χ : MulChar R₀ ℤ)
    (H : Matrix (Fin n) (Fin n) R₀) (hdet : IsUnit H.det) (P : GL (Fin n) R₀)
    (hcongr : IsUnit ((P : Matrix (Fin n) (Fin n) R₀)ᵀ * H *
      (P : Matrix (Fin n) (Fin n) R₀)).det) :
    charDetSign (1 : MulChar R₀ ℤ) H hdet = 1 ∧
      charDetSign χ ((P : Matrix (Fin n) (Fin n) R₀)ᵀ * H *
        (P : Matrix (Fin n) (Fin n) R₀)) hcongr = charDetSign χ H hdet := by
  have hone : charDetSign (1 : MulChar R₀ ℤ) H hdet = 1 :=
    Units.ext (MulChar.one_apply_coe hdet.unit)
  refine ⟨hone, ?_⟩
  have hPunit : IsUnit (P : Matrix (Fin n) (Fin n) R₀).det := gl_isUnit_det P
  have hu_eq : hcongr.unit = hPunit.unit * hdet.unit * hPunit.unit := by
    apply Units.ext
    change ((P : Matrix (Fin n) (Fin n) R₀)ᵀ * H * (P : Matrix (Fin n) (Fin n) R₀)).det =
      (P : Matrix (Fin n) (Fin n) R₀).det * H.det * (P : Matrix (Fin n) (Fin n) R₀).det
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  dsimp only [charDetSign]
  rw [hu_eq, map_mul, map_mul, mul_right_comm, int_unit_mul_self (χ.toUnitHom hPunit.unit),
    one_mul]

/-! ### 2. Adelic Hermitian Sign Families and the Obstruction Set `Diff(T, C)` -/

/-- Finite-support adelic family of rank-`n` Hermitian local invariants over an imaginary quadratic
extension `K / ℚ`, recording the finite active prime set, split primes, archimedean signature, and
non-archimedean local Landherr signs in `ℤˣ`. -/
structure HermitianSignFamily where
  /-- Finite set `S` of rational primes carrying ramification or non-unimodular local data. -/
  activePlaces : Finset ℕ
  /-- Subset of active primes that split in `K / ℚ`. -/
  splitPlaces : Finset ℕ
  /-- Archimedean Hermitian signature `(p, q)` of rank `p + q`. -/
  archSignature : SignaturePair
  /-- Non-archimedean local Hermitian invariant `inv_p ∈ {±1} = ℤˣ` at each rational prime `p`. -/
  finInv : ℕ → ℤˣ

/-- Extensionality for `HermitianSignFamily`. -/
@[scoped ext] theorem hermitianSignFamily_ext {C₁ C₂ : HermitianSignFamily}
    (ha : C₁.activePlaces = C₂.activePlaces) (hs : C₁.splitPlaces = C₂.splitPlaces)
    (harch : C₁.archSignature = C₂.archSignature) (hf : C₁.finInv = C₂.finInv) : C₁ = C₂ := by
  cases C₁
  cases C₂
  simp only [HermitianSignFamily.mk.injEq]
  exact ⟨ha, hs, harch, hf⟩

/-- Global product `inv_∞(C) * ∏_{p ∈ S} inv_p(C) ∈ ℤˣ` of all local Hermitian invariants. -/
def globalSign (C : HermitianSignFamily) : ℤˣ :=
  archSign C.archSignature * ∏ p ∈ C.activePlaces, C.finInv p

/-- Structural conditions for an adelic family of positive-rank Hermitian invariants: positive rank,
prime active places containing `splitPlaces`, trivial invariants `+1` at split primes (by local norm
surjectivity), and trivial invariants `+1` outside `activePlaces`. -/
def IsPlaceFamily (C : HermitianSignFamily) : Prop :=
  1 ≤ sigRank C.archSignature ∧
    C.splitPlaces ⊆ C.activePlaces ∧
    (∀ p ∈ C.activePlaces, Nat.Prime p) ∧
    (∀ p ∈ C.splitPlaces, C.finInv p = 1) ∧
    (∀ p : ℕ, p ∉ C.activePlaces → C.finInv p = 1)

/-- Bruinier-Howard-Kudla-Rapoport-Yang incoherence condition: `C` is a positive-definite
(`q = 0`) adelic place family whose global invariant product equals `-1`. -/
def IsIncoherent (C : HermitianSignFamily) : Prop :=
  IsPlaceFamily C ∧ C.archSignature.negCount = 0 ∧ globalSign C = -1

/-- Landherr-Hasse global coherence condition: `T` is an adelic place family whose global invariant
product equals `+1`. -/
def IsCoherent (T : HermitianSignFamily) : Prop :=
  IsPlaceFamily T ∧ globalSign T = 1

/-- Finite prime obstruction set `Diff(T, C) = {p ∈ S : inv_p(C) ≠ inv_p(T)}` measuring failure of
local Hermitian isometry between `C` and a global Hermitian Fourier index `T`. -/
def diffSet (T C : HermitianSignFamily) : Finset ℕ :=
  C.activePlaces.filter fun p ↦ C.finInv p ≠ T.finInv p

/-- Membership in `diffSet T C` holds iff `p ∈ C.activePlaces` and `C.finInv p ≠ T.finInv p`. -/
@[scoped simp] theorem mem_diffSet {T C : HermitianSignFamily} {p : ℕ} :
    p ∈ diffSet T C ↔ p ∈ C.activePlaces ∧ C.finInv p ≠ T.finInv p :=
  Finset.mem_filter

/-- Split primes of `K / ℚ` never belong to `diffSet T C` because every nonzero local determinant at
a split prime is a local norm (`inv_p(C) = 1 = inv_p(T)`). -/
theorem notMem_diffSet_of_split {T C : HermitianSignFamily}
    (hC : IsPlaceFamily C) (hT : IsPlaceFamily T) (hsplit : T.splitPlaces = C.splitPlaces)
    {p : ℕ} (hp : p ∈ C.splitPlaces) : p ∉ diffSet T C := by
  rw [mem_diffSet]
  rintro ⟨_, hne⟩
  have hCp : C.finInv p = 1 := hC.2.2.2.1 p hp
  have hpT : p ∈ T.splitPlaces := hsplit.symm ▸ hp
  rw [hCp, hT.2.2.2.1 p hpT] at hne
  exact hne rfl

/-- Every prime in `diffSet T C` is a rational prime in `C.activePlaces \ C.splitPlaces` (hence
inert or ramified in `K / ℚ`). -/
theorem diffSet_prime_inert_or_ramified {T C : HermitianSignFamily}
    (hC : IsPlaceFamily C) (hT : IsPlaceFamily T) (hsplit : T.splitPlaces = C.splitPlaces)
    {p : ℕ} (hp : p ∈ diffSet T C) :
    Nat.Prime p ∧ p ∈ C.activePlaces \ C.splitPlaces := by
  have hp_act : p ∈ C.activePlaces := (mem_diffSet.mp hp).1
  refine ⟨hC.2.2.1 p hp_act, Finset.mem_sdiff.mpr ⟨hp_act, fun hp_sp ↦ ?_⟩⟩
  exact notMem_diffSet_of_split hC hT hsplit hp_sp hp

private theorem int_unit_mul_eq_ite (u v : ℤˣ) :
    u * v = if u ≠ v then (-1 : ℤˣ) else 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rcases Int.units_eq_one_or v with rfl | rfl
    · decide
    · decide
  · rcases Int.units_eq_one_or v with rfl | rfl
    · decide
    · decide

/-- Exact finite-place sign product identity `∏_{p ∈ S} (inv_p(C) * inv_p(T)) = (-1)^|Diff(T, C)|`.
-/
theorem prod_finInv_mul_eq_pow_diffSet (T C : HermitianSignFamily) :
    (∏ p ∈ C.activePlaces, C.finInv p * T.finInv p) = (-1 : ℤˣ) ^ (diffSet T C).card := by
  have hcongr : (∏ p ∈ C.activePlaces, C.finInv p * T.finInv p) =
      ∏ p ∈ C.activePlaces, (if C.finInv p ≠ T.finInv p then (-1 : ℤˣ) else 1) :=
    Finset.prod_congr rfl fun p _ ↦ int_unit_mul_eq_ite (C.finInv p) (T.finInv p)
  rw [hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- Global sign multiplication formula relating `globalSign C * globalSign T` to the archimedean
signs and `(-1)^|Diff(T, C)|` when `T` and `C` share `activePlaces`. -/
theorem globalSign_mul_eq_arch_mul_pow_diffSet {T C : HermitianSignFamily}
    (hact : T.activePlaces = C.activePlaces) :
    globalSign C * globalSign T =
      archSign C.archSignature * archSign T.archSignature * (-1 : ℤˣ) ^ (diffSet T C).card := by
  dsimp only [globalSign]
  rw [hact]
  calc
    (archSign C.archSignature * ∏ p ∈ C.activePlaces, C.finInv p) *
        (archSign T.archSignature * ∏ p ∈ C.activePlaces, T.finInv p) =
      archSign C.archSignature * archSign T.archSignature *
        ((∏ p ∈ C.activePlaces, C.finInv p) * ∏ p ∈ C.activePlaces, T.finInv p) := by
      ac_rfl
    _ = archSign C.archSignature * archSign T.archSignature *
        ∏ p ∈ C.activePlaces, (C.finInv p * T.finInv p) := by
      rw [← Finset.prod_mul_distrib]
    _ = archSign C.archSignature * archSign T.archSignature *
        (-1 : ℤˣ) ^ (diffSet T C).card := by
      rw [prod_finInv_mul_eq_pow_diffSet]

/-- **Odd-cardinality theorem for `Diff(T, C)`** (Bruinier-Howard-Kudla-Rapoport-Yang Prop. 3.2.2):
for an incoherent collection `C` and a positive-definite Hasse-coherent Fourier index `T`, the
finite obstruction set `diffSet T C` has odd cardinality and is nonempty (`1 ≤ #Diff(T, C)`). -/
theorem odd_card_diffSet_of_incoherent {T C : HermitianSignFamily}
    (hC : IsIncoherent C) (hT : IsCoherent T) (hact : T.activePlaces = C.activePlaces)
    (hpos : T.archSignature.negCount = 0) :
    (-1 : ℤˣ) ^ (diffSet T C).card = -1 ∧
      Odd (diffSet T C).card ∧
      (diffSet T C).Nonempty ∧
      1 ≤ (diffSet T C).card := by
  have harchC : archSign C.archSignature = 1 := by
    dsimp only [archSign]
    rw [hC.2.1, pow_zero]
  have harchT : archSign T.archSignature = 1 := by
    dsimp only [archSign]
    rw [hpos, pow_zero]
  have hglob := globalSign_mul_eq_arch_mul_pow_diffSet hact
  rw [hC.2.2, hT.2, harchC, harchT, one_mul, one_mul] at hglob
  have hpow : (-1 : ℤˣ) ^ (diffSet T C).card = -1 := by simpa using hglob.symm
  have hodd : Odd (diffSet T C).card := by
    rcases Nat.even_or_odd (diffSet T C).card with he | ho
    · exfalso
      have h1 : (-1 : ℤˣ) ^ (diffSet T C).card = 1 := neg_one_unit_pow_even he
      rw [hpow] at h1
      exact absurd (congrArg Units.val h1) (by decide)
    · exact ho
  have hpos_card : 1 ≤ (diffSet T C).card := by
    obtain ⟨k, hk⟩ := hodd
    omega
  exact ⟨hpow, hodd, Finset.card_pos.mp (by omega), hpos_card⟩

/-- **Indefinite parity shift**: if `T` is Hasse-coherent with `Odd T.archSignature.negCount`, then
`∞` already obstructs matching `(n, 0)`, leaving `Even (diffSet T C).card` finite prime
obstructions so the combined archimedean-plus-finite count `(diffSet T C).card + 1` remains odd. -/
theorem even_card_diffSet_of_indefinite_odd {T C : HermitianSignFamily}
    (hC : IsIncoherent C) (hT : IsCoherent T) (hact : T.activePlaces = C.activePlaces)
    (hq : Odd T.archSignature.negCount) :
    archSign T.archSignature ≠ archSign C.archSignature ∧
      (-1 : ℤˣ) ^ (diffSet T C).card = 1 ∧
      Even (diffSet T C).card ∧
      Odd ((diffSet T C).card + 1) := by
  have harchC : archSign C.archSignature = 1 := by
    dsimp only [archSign]
    rw [hC.2.1, pow_zero]
  have harchT : archSign T.archSignature = -1 :=
    (archSign_eq_neg_one_iff_odd T.archSignature).mpr hq
  have hne_arch : archSign T.archSignature ≠ archSign C.archSignature := by
    rw [harchT, harchC]
    exact fun h ↦ absurd (congrArg Units.val h) (by decide)
  have hglob := globalSign_mul_eq_arch_mul_pow_diffSet hact
  rw [hC.2.2, hT.2, harchC, harchT, one_mul, mul_one] at hglob
  have hpow : (-1 : ℤˣ) ^ (diffSet T C).card = 1 := by
    have hmul := congrArg (fun u : ℤˣ ↦ (-1 : ℤˣ) * u) hglob.symm
    simpa [← mul_assoc] using hmul
  have heven : Even (diffSet T C).card := by
    rcases Nat.even_or_odd (diffSet T C).card with he | ho
    · exact he
    · exfalso
      have hm1 : (-1 : ℤˣ) ^ (diffSet T C).card = -1 := neg_one_unit_pow_odd ho
      rw [hpow] at hm1
      exact absurd (congrArg Units.val hm1) (by decide)
  obtain ⟨k, hk⟩ := heven
  exact ⟨hne_arch, hpow, ⟨k, hk⟩, ⟨k, by omega⟩⟩

/-! ### 3. Central Vanishing and Incoherent Functional Equation Skew-Symmetry -/

/-- Factorized Eulerian Whittaker / Siegel-Weil Fourier mode attached to an index `T` and a space
collection `C`, carrying the archimedean factor `W_{T,∞}(z, s)` and local non-archimedean factors
`W_{T,p}(s)` for `z, s ∈ ℂ`. -/
structure EulerWhittakerMode where
  /-- Global Hermitian sign family of the Fourier index `T`. -/
  indexFamily : HermitianSignFamily
  /-- Ambient adelic Hermitian sign family `C = (V_v)_v`. -/
  spaceFamily : HermitianSignFamily
  /-- Archimedean Whittaker factor `(z, s) ↦ W_{T,∞}(z, s)`. -/
  archFactor : ℂ → ℂ → ℂ
  /-- Non-archimedean local Whittaker / representation-density factor `p ↦ (s ↦ W_{T,p}(s))`. -/
  locFactor : ℕ → ℂ → ℂ

/-- Extensionality for `EulerWhittakerMode`. -/
@[scoped ext] theorem eulerWhittakerMode_ext {M₁ M₂ : EulerWhittakerMode}
    (hi : M₁.indexFamily = M₂.indexFamily) (hs : M₁.spaceFamily = M₂.spaceFamily)
    (ha : M₁.archFactor = M₂.archFactor) (hl : M₁.locFactor = M₂.locFactor) : M₁ = M₂ := by
  cases M₁
  cases M₂
  simp only [EulerWhittakerMode.mk.injEq]
  exact ⟨hi, hs, ha, hl⟩

/-- Eulerian Fourier mode `E_T(z, s, Φ_C) = W_{T,∞}(z, s) * ∏_{p ∈ S} W_{T,p}(s)` at `(z, s) ∈ ℂ²`.
-/
def evalEulerMode (M : EulerWhittakerMode) (z s : ℂ) : ℂ :=
  M.archFactor z s * ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p s

/-- Simp unfolding of `evalEulerMode` on an explicit constructor `⟨T, C, wA, wL⟩`. -/
@[scoped simp] theorem evalEulerMode_mk (T C : HermitianSignFamily) (wA : ℂ → ℂ → ℂ)
    (wL : ℕ → ℂ → ℂ) (z s : ℂ) :
    evalEulerMode ⟨T, C, wA, wL⟩ z s = wA z s * ∏ p ∈ C.activePlaces, wL p s := rfl

/-- Local Siegel-Weil central vanishing condition: at every obstructed prime
`p ∈ diffSet M.indexFamily M.spaceFamily`, `W_{T,p}(0) = 0` because `V_p` cannot represent `T`. -/
def VanishesOnDiff (M : EulerWhittakerMode) : Prop :=
  ∀ p ∈ diffSet M.indexFamily M.spaceFamily, M.locFactor p 0 = 0

/-- Finite-support Eisenstein Fourier sum `∑_{i ∈ J} E_{T_i}(z, s, Φ_C)`. -/
def fourierSum {ι : Type*} (J : Finset ι) (modes : ι → EulerWhittakerMode) (z s : ℂ) : ℂ :=
  ∑ i ∈ J, evalEulerMode (modes i) z s

/-- **Central vanishing of positive-definite incoherent Fourier modes**: for an incoherent `C` and
positive-definite Hasse-coherent `T`, both the finite Euler product at `s = 0` and
`evalEulerMode M z 0` vanish identically. -/
theorem evalEulerMode_zero_eq_zero {M : EulerWhittakerMode}
    (hC : IsIncoherent M.spaceFamily) (hT : IsCoherent M.indexFamily)
    (hact : M.indexFamily.activePlaces = M.spaceFamily.activePlaces)
    (hpos : M.indexFamily.archSignature.negCount = 0)
    (hvan : VanishesOnDiff M) (z : ℂ) :
    (∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p 0) = 0 ∧ evalEulerMode M z 0 = 0 := by
  obtain ⟨_, _, ⟨p₀, hp₀⟩, _⟩ := odd_card_diffSet_of_incoherent hC hT hact hpos
  have hprod : (∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p 0) = 0 :=
    Finset.prod_eq_zero (mem_diffSet.mp hp₀).1 (hvan p₀ hp₀)
  refine ⟨hprod, ?_⟩
  dsimp only [evalEulerMode]
  rw [hprod, mul_zero]

/-- **Central vanishing of the finite-support incoherent Fourier expansion** `E(z, 0, Φ_C) = 0`. -/
theorem fourierSum_zero_eq_zero {ι : Type*} (J : Finset ι) (modes : ι → EulerWhittakerMode)
    (hC : ∀ i ∈ J, IsIncoherent (modes i).spaceFamily)
    (hT : ∀ i ∈ J, IsCoherent (modes i).indexFamily)
    (hact : ∀ i ∈ J, (modes i).indexFamily.activePlaces = (modes i).spaceFamily.activePlaces)
    (hpos : ∀ i ∈ J, (modes i).indexFamily.archSignature.negCount = 0)
    (hvan : ∀ i ∈ J, VanishesOnDiff (modes i)) (z : ℂ) :
    fourierSum J modes z 0 = 0 :=
  Finset.sum_eq_zero fun i hi ↦
    (evalEulerMode_zero_eq_zero (hC i hi) (hT i hi) (hact i hi) (hpos i hi) (hvan i hi) z).2

private theorem unit_to_complex_mul (u v : ℤˣ) :
    (((u * v : ℤˣ) : ℤ) : ℂ) = ((u : ℤ) : ℂ) * ((v : ℤ) : ℂ) := by
  rw [Units.val_mul, Int.cast_mul]

private theorem finset_prod_unit_to_complex {α : Type*} (S : Finset α) (f : α → ℤˣ) :
    ((((∏ a ∈ S, f a : ℤˣ) : ℤ) : ℂ)) = ∏ a ∈ S, (((f a : ℤˣ) : ℤ) : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, unit_to_complex_mul, ih]

/-- **Local-to-global incoherent functional equation**: local functional equations with root-number
signs `inv_v(C) * inv_v(T)` multiply to global skew-symmetry `E_T(z, -s) = -E_T(z, s)` whenever `C`
is incoherent and `T` is Hasse-coherent. -/
theorem evalEulerMode_neg_of_local_fe {M : EulerWhittakerMode}
    (hC : IsIncoherent M.spaceFamily) (hT : IsCoherent M.indexFamily)
    (hact : M.indexFamily.activePlaces = M.spaceFamily.activePlaces) (z s : ℂ)
    (harch : M.archFactor z (-s) =
      (((archSign M.spaceFamily.archSignature *
        archSign M.indexFamily.archSignature : ℤˣ) : ℤ) : ℂ) * M.archFactor z s)
    (hloc : ∀ p ∈ M.spaceFamily.activePlaces, M.locFactor p (-s) =
      (((M.spaceFamily.finInv p * M.indexFamily.finInv p : ℤˣ) : ℤ) : ℂ) * M.locFactor p s) :
    evalEulerMode M z (-s) = -evalEulerMode M z s := by
  have hprod_loc : (∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p (-s)) =
      (∏ p ∈ M.spaceFamily.activePlaces,
        (((M.spaceFamily.finInv p * M.indexFamily.finInv p : ℤˣ) : ℤ) : ℂ)) *
        ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p s := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ hloc p hp
  have hsign_unit :
      (archSign M.spaceFamily.archSignature * archSign M.indexFamily.archSignature) *
        (∏ p ∈ M.spaceFamily.activePlaces,
          M.spaceFamily.finInv p * M.indexFamily.finInv p) = -1 := by
    rw [prod_finInv_mul_eq_pow_diffSet, ← globalSign_mul_eq_arch_mul_pow_diffSet hact,
      hC.2.2, hT.2]
    decide
  have hsign_complex :
      (((archSign M.spaceFamily.archSignature *
          archSign M.indexFamily.archSignature : ℤˣ) : ℤ) : ℂ) *
        (∏ p ∈ M.spaceFamily.activePlaces,
          (((M.spaceFamily.finInv p * M.indexFamily.finInv p : ℤˣ) : ℤ) : ℂ)) = -1 := by
    rw [← finset_prod_unit_to_complex, ← unit_to_complex_mul, hsign_unit]
    norm_num
  dsimp only [evalEulerMode]
  rw [harch, hprod_loc]
  calc
    ((((archSign M.spaceFamily.archSignature *
          archSign M.indexFamily.archSignature : ℤˣ) : ℤ) : ℂ) * M.archFactor z s) *
        ((∏ p ∈ M.spaceFamily.activePlaces,
            (((M.spaceFamily.finInv p * M.indexFamily.finInv p : ℤˣ) : ℤ) : ℂ)) *
          ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p s) =
      ((((archSign M.spaceFamily.archSignature *
            archSign M.indexFamily.archSignature : ℤˣ) : ℤ) : ℂ) *
          ∏ p ∈ M.spaceFamily.activePlaces,
            (((M.spaceFamily.finInv p * M.indexFamily.finInv p : ℤˣ) : ℤ) : ℂ)) *
        (M.archFactor z s * ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p s) := by
      ring
    _ = -(M.archFactor z s * ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p s) := by
      rw [hsign_complex, neg_one_mul]

/-- **Global skew-symmetry central vanishing**: over any characteristic-zero ring without zero
divisors `[CommRing R] [NoZeroDivisors R] [CharZero R]`, `E(z, -s) = -E(z, s)` forces
`2 • E(z, 0) = 0` and hence `E(z, 0) = 0`. -/
theorem central_zero_of_skew_symm {Z S R : Type*} [AddGroup S] [CommRing R] [NoZeroDivisors R]
    [CharZero R] (E : Z → S → R) (hskew : ∀ (z : Z) (s : S), E z (-s) = -E z s) (z : Z) :
    (2 : ℕ) • E z 0 = 0 ∧ E z 0 = 0 := by
  have h0 : E z 0 = -E z 0 := by
    have h := hskew z 0
    rw [neg_zero] at h
    exact h
  have htwo : (2 : ℕ) • E z 0 = 0 := by
    rw [two_nsmul]
    nth_rw 2 [h0]
    exact add_neg_cancel (E z 0)
  refine ⟨htwo, ?_⟩
  have hmul : ((2 : ℕ) : R) * E z 0 = 0 := by
    rw [← nsmul_eq_mul]
    exact htwo
  have h2ne : ((2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rcases mul_eq_zero.mp hmul with h2 | hx
  · exact absurd h2 h2ne
  · exact hx

/-! ### 4. Leibniz Product Derivative Isolation of `#Diff(T, C) = 1` -/

/-- **Exact central `HasDerivAt` formula** for an incoherent positive-definite Fourier mode at
`s = 0`: the `W'_{T,∞}(z, 0) * ∏_q W_{T,q}(0)` term vanishes identically because `Diff(T, C)` is
nonempty, leaving the Leibniz sum over `p ∈ S`. -/
theorem hasDerivAt_evalEulerMode_zero {M : EulerWhittakerMode}
    (hC : IsIncoherent M.spaceFamily) (hT : IsCoherent M.indexFamily)
    (hact : M.indexFamily.activePlaces = M.spaceFamily.activePlaces)
    (hpos : M.indexFamily.archSignature.negCount = 0) (hvan : VanishesOnDiff M)
    {z wArch' : ℂ} {wLoc' : ℕ → ℂ}
    (hA : HasDerivAt (M.archFactor z) wArch' 0)
    (hL : ∀ p ∈ M.spaceFamily.activePlaces, HasDerivAt (M.locFactor p) (wLoc' p) 0) :
    HasDerivAt (evalEulerMode M z)
      (M.archFactor z 0 * ∑ p ∈ M.spaceFamily.activePlaces,
        wLoc' p * ∏ q ∈ M.spaceFamily.activePlaces.erase p, M.locFactor q 0) 0 := by
  have hprod0 : (∏ q ∈ M.spaceFamily.activePlaces, M.locFactor q 0) = 0 :=
    (evalEulerMode_zero_eq_zero hC hT hact hpos hvan z).1
  have hP : HasDerivAt (fun s : ℂ ↦ ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p s)
      (∑ p ∈ M.spaceFamily.activePlaces,
        wLoc' p * ∏ q ∈ M.spaceFamily.activePlaces.erase p, M.locFactor q 0) 0 := by
    convert HasDerivAt.fun_finsetProd (x := (0 : ℂ)) hL using 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hM := hA.mul hP
  have heq : (fun y : ℂ ↦ M.archFactor z y * ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p y) =
      evalEulerMode M z := rfl
  change HasDerivAt (fun y : ℂ ↦
      M.archFactor z y * ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p y) _ 0 at hM
  rw [heq, hprod0, mul_zero, zero_add] at hM
  exact hM

/-- **Central `deriv` formula** at `s = 0` for a differentiable incoherent positive-definite
Fourier mode. -/
theorem deriv_evalEulerMode_zero {M : EulerWhittakerMode}
    (hC : IsIncoherent M.spaceFamily) (hT : IsCoherent M.indexFamily)
    (hact : M.indexFamily.activePlaces = M.spaceFamily.activePlaces)
    (hpos : M.indexFamily.archSignature.negCount = 0) (hvan : VanishesOnDiff M) (z : ℂ)
    (hA : DifferentiableAt ℂ (M.archFactor z) 0)
    (hL : ∀ p ∈ M.spaceFamily.activePlaces, DifferentiableAt ℂ (M.locFactor p) 0) :
    deriv (evalEulerMode M z) 0 =
      M.archFactor z 0 * ∑ p ∈ M.spaceFamily.activePlaces,
        deriv (M.locFactor p) 0 *
          ∏ q ∈ M.spaceFamily.activePlaces.erase p, M.locFactor q 0 :=
  (hasDerivAt_evalEulerMode_zero hC hT hact hpos hvan hA.hasDerivAt
    (fun p hp ↦ (hL p hp).hasDerivAt)).deriv

/-- Parity amplification on `diffSet T C`: because `Odd (diffSet T C).card`, having
`(diffSet T C).card ≠ 1` is equivalent to `2 ≤ (diffSet T C).card` and to
`3 ≤ (diffSet T C).card`. -/
theorem diffSet_card_ne_one_iff_three_le {T C : HermitianSignFamily}
    (hC : IsIncoherent C) (hT : IsCoherent T) (hact : T.activePlaces = C.activePlaces)
    (hpos : T.archSignature.negCount = 0) :
    (diffSet T C).card ≠ 1 ↔ 2 ≤ (diffSet T C).card ∧ 3 ≤ (diffSet T C).card := by
  obtain ⟨_, ⟨k, hk⟩, _, _⟩ := odd_card_diffSet_of_incoherent hC hT hact hpos
  omega

private theorem exists_mem_ne_of_two_le_card {s : Finset ℕ} (hs : 2 ≤ s.card) (p : ℕ) :
    ∃ q ∈ s, q ≠ p := by
  by_contra hall
  have hsub : s ⊆ {p} := fun q hq ↦ by
    by_contra hmem
    exact hall ⟨q, hq, Finset.mem_singleton.not.mp hmem⟩
  have hle : s.card ≤ ({p} : Finset ℕ).card := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hle
  omega

/-- **Vanishing of central Fourier derivatives when `#Diff(T, C) ≠ 1`**
(Bruinier-Howard-Kudla-Rapoport-Yang Thm. 3.4.1(1)): if `(diffSet T C).card ≠ 1`, then for every
`p ∈ S` some distinct obstructed prime `q ∈ Diff(T, C) \ {p}` annihilates the remaining product,
forcing `E'_T(z, 0, Φ_C) = 0` identically. -/
theorem hasDerivAt_and_deriv_zero_of_card_ne_one {M : EulerWhittakerMode}
    (hC : IsIncoherent M.spaceFamily) (hT : IsCoherent M.indexFamily)
    (hact : M.indexFamily.activePlaces = M.spaceFamily.activePlaces)
    (hpos : M.indexFamily.archSignature.negCount = 0) (hvan : VanishesOnDiff M)
    (hcard : (diffSet M.indexFamily M.spaceFamily).card ≠ 1)
    {z wArch' : ℂ} {wLoc' : ℕ → ℂ}
    (hA : HasDerivAt (M.archFactor z) wArch' 0)
    (hL : ∀ p ∈ M.spaceFamily.activePlaces, HasDerivAt (M.locFactor p) (wLoc' p) 0) :
    HasDerivAt (evalEulerMode M z) 0 0 ∧ deriv (evalEulerMode M z) 0 = 0 := by
  have h2 : 2 ≤ (diffSet M.indexFamily M.spaceFamily).card :=
    ((diffSet_card_ne_one_iff_three_le hC hT hact hpos).mp hcard).1
  have hbase := hasDerivAt_evalEulerMode_zero hC hT hact hpos hvan hA hL
  have hsum_zero : (∑ p ∈ M.spaceFamily.activePlaces,
      wLoc' p * ∏ q ∈ M.spaceFamily.activePlaces.erase p, M.locFactor q 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    obtain ⟨q, hq_diff, hqp⟩ := exists_mem_ne_of_two_le_card h2 p
    have hq_erase : q ∈ M.spaceFamily.activePlaces.erase p :=
      Finset.mem_erase.mpr ⟨hqp, (mem_diffSet.mp hq_diff).1⟩
    rw [Finset.prod_eq_zero hq_erase (hvan q hq_diff), mul_zero]
  rw [hsum_zero, mul_zero] at hbase
  exact ⟨hbase, hbase.deriv⟩

/-- **Isolation of a unique inert or ramified prime when `E'_T(z, 0, Φ_C) ≠ 0`**: nonvanishing of
the central derivative forces `#Diff(T, C) = 1`, yielding a unique prime `p₀ ∈ Diff(T, C)` which is
inert or ramified in `K / ℚ`. -/
theorem card_diffSet_eq_one_of_deriv_ne_zero {M : EulerWhittakerMode}
    (hC : IsIncoherent M.spaceFamily) (hT : IsCoherent M.indexFamily)
    (hact : M.indexFamily.activePlaces = M.spaceFamily.activePlaces)
    (hsplit : M.indexFamily.splitPlaces = M.spaceFamily.splitPlaces)
    (hpos : M.indexFamily.archSignature.negCount = 0) (hvan : VanishesOnDiff M) {z : ℂ}
    (hA : DifferentiableAt ℂ (M.archFactor z) 0)
    (hL : ∀ p ∈ M.spaceFamily.activePlaces, DifferentiableAt ℂ (M.locFactor p) 0)
    (hne : deriv (evalEulerMode M z) 0 ≠ 0) :
    (diffSet M.indexFamily M.spaceFamily).card = 1 ∧
      ∃! p₀ : ℕ, p₀ ∈ diffSet M.indexFamily M.spaceFamily ∧
        Nat.Prime p₀ ∧ p₀ ∈ M.spaceFamily.activePlaces \ M.spaceFamily.splitPlaces := by
  have hcard1 : (diffSet M.indexFamily M.spaceFamily).card = 1 := by
    by_contra hne1
    exact hne (hasDerivAt_and_deriv_zero_of_card_ne_one hC hT hact hpos hvan hne1
      hA.hasDerivAt (fun p hp ↦ (hL p hp).hasDerivAt)).2
  refine ⟨hcard1, ?_⟩
  obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have hp₀_mem : p₀ ∈ diffSet M.indexFamily M.spaceFamily :=
    hp₀_eq ▸ Finset.mem_singleton_self p₀
  obtain ⟨hprime, hsdiff⟩ := diffSet_prime_inert_or_ramified hC.1 hT.1 hsplit hp₀_mem
  refine ⟨p₀, ⟨hp₀_mem, hprime, hsdiff⟩, fun q hq ↦ ?_⟩
  have hq_mem := hq.1
  rw [hp₀_eq] at hq_mem
  exact Finset.mem_singleton.mp hq_mem

/-- **Single-prime central derivative factorization** (Bruinier-Howard-Kudla-Rapoport-Yang
Thm. 3.4.1(2) & Prop. 4.3.1): when `diffSet T C = {p₀}`, the central derivative collapses to the
single term `W_{T,∞}(z, 0) * W'_{T,p₀}(0) * ∏_{q ∈ S \ {p₀}} W_{T,q}(0)`. -/
theorem hasDerivAt_and_deriv_of_diffSet_singleton {M : EulerWhittakerMode}
    (hvan : VanishesOnDiff M) {p₀ : ℕ}
    (hdiff : diffSet M.indexFamily M.spaceFamily = {p₀}) {z wArch' : ℂ} {wLoc' : ℕ → ℂ}
    (hA : HasDerivAt (M.archFactor z) wArch' 0)
    (hL : ∀ p ∈ M.spaceFamily.activePlaces, HasDerivAt (M.locFactor p) (wLoc' p) 0) :
    HasDerivAt (evalEulerMode M z)
      (M.archFactor z 0 * wLoc' p₀ *
        ∏ q ∈ M.spaceFamily.activePlaces.erase p₀, M.locFactor q 0) 0 ∧
      deriv (evalEulerMode M z) 0 =
        M.archFactor z 0 * deriv (M.locFactor p₀) 0 *
          ∏ q ∈ M.spaceFamily.activePlaces.erase p₀, M.locFactor q 0 := by
  have hp₀_diff : p₀ ∈ diffSet M.indexFamily M.spaceFamily :=
    hdiff ▸ Finset.mem_singleton_self p₀
  have hp₀_act : p₀ ∈ M.spaceFamily.activePlaces := (mem_diffSet.mp hp₀_diff).1
  have hp₀_zero : M.locFactor p₀ 0 = 0 := hvan p₀ hp₀_diff
  have hprod0 : (∏ q ∈ M.spaceFamily.activePlaces, M.locFactor q 0) = 0 :=
    Finset.prod_eq_zero hp₀_act hp₀_zero
  have hP : HasDerivAt (fun s : ℂ ↦ ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p s)
      (∑ p ∈ M.spaceFamily.activePlaces,
        wLoc' p * ∏ q ∈ M.spaceFamily.activePlaces.erase p, M.locFactor q 0) 0 := by
    convert HasDerivAt.fun_finsetProd (x := (0 : ℂ)) hL using 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hsum_eq : (∑ p ∈ M.spaceFamily.activePlaces,
      wLoc' p * ∏ q ∈ M.spaceFamily.activePlaces.erase p, M.locFactor q 0) =
      wLoc' p₀ * ∏ q ∈ M.spaceFamily.activePlaces.erase p₀, M.locFactor q 0 := by
    refine Finset.sum_eq_single p₀ (fun p _ hne ↦ ?_) (fun hnot ↦ absurd hp₀_act hnot)
    have hp₀_er : p₀ ∈ M.spaceFamily.activePlaces.erase p :=
      Finset.mem_erase.mpr ⟨hne.symm, hp₀_act⟩
    rw [Finset.prod_eq_zero hp₀_er hp₀_zero, mul_zero]
  have hM := hA.mul hP
  have heq : (fun y : ℂ ↦ M.archFactor z y * ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p y) =
      evalEulerMode M z := rfl
  change HasDerivAt (fun y : ℂ ↦
      M.archFactor z y * ∏ p ∈ M.spaceFamily.activePlaces, M.locFactor p y) _ 0 at hM
  rw [heq, hprod0, mul_zero, zero_add, hsum_eq, ← mul_assoc] at hM
  refine ⟨hM, ?_⟩
  rw [hM.deriv, (hL p₀ hp₀_act).deriv.symm]

/-! ### 5. Closed Ground Realizations and Sharpness Counterexamples -/

/-- Closed ground positive-definite rank-`2` signature `(2, 0)`. -/
def posSigTwo : SignaturePair := posDefSig 2

/-- Closed ground positive-definite rank-`3` signature `(3, 0)`. -/
def posSigThree : SignaturePair := posDefSig 3

/-- Closed ground indefinite unitary Shimura signature `(1, 1)` of rank `2`. -/
def indefSigTwo : SignaturePair := shimuraSig 1

/-- Closed ground Picard unitary Shimura signature `(2, 1)` of rank `3`. -/
def indefSigThree : SignaturePair := shimuraSig 2

/-- Gaussian `ℚ(i)` rank-`2` incoherent Hermitian sign family on `{2, 3, 5}` (split at `5`,
ramified at `2`, obstructed with `-1` at inert prime `3`). -/
def gaussFamily : HermitianSignFamily where
  activePlaces := {2, 3, 5}
  splitPlaces := {5}
  archSignature := posSigTwo
  finInv p := if p = 3 then -1 else 1

/-- Gaussian `ℚ(i)` rank-`2` positive-definite Hasse-coherent standard index `T = I₂` on
`{2, 3, 5}`. -/
def gaussStd : HermitianSignFamily where
  activePlaces := {2, 3, 5}
  splitPlaces := {5}
  archSignature := posSigTwo
  finInv _ := 1

/-- Five-place Gaussian `ℚ(i)` rank-`2` incoherent family on `{2, 3, 5, 7, 11}` obstructed at `3`.
-/
def gaussWide : HermitianSignFamily where
  activePlaces := {2, 3, 5, 7, 11}
  splitPlaces := {5}
  archSignature := posSigTwo
  finInv p := if p = 3 then -1 else 1

/-- Five-place Gaussian `ℚ(i)` positive-definite Hasse-coherent index `T = diag(1, 77)` carrying
local invariant `-1` at the two inert primes `7` and `11`, giving `Diff = {3, 7, 11}`. -/
def gaussTriple : HermitianSignFamily where
  activePlaces := {2, 3, 5, 7, 11}
  splitPlaces := {5}
  archSignature := posSigTwo
  finInv p := if p = 7 ∨ p = 11 then -1 else 1

/-- Gaussian `ℚ(i)` indefinite signature-`(1, 1)` Hasse-coherent index `T = diag(1, -3)` on
`{2, 3, 5}` with local invariant `-1` at `3` and `-1` at `∞`. -/
def gaussIndef : HermitianSignFamily where
  activePlaces := {2, 3, 5}
  splitPlaces := {5}
  archSignature := indefSigTwo
  finInv p := if p = 3 then -1 else 1

/-- Eisenstein `ℚ(√-3)` rank-`3` incoherent Hermitian sign family on `{2, 3, 7}` (split at `7`,
ramified at `3`, obstructed with `-1` at inert prime `2`). -/
def eisenFamily : HermitianSignFamily where
  activePlaces := {2, 3, 7}
  splitPlaces := {7}
  archSignature := posSigThree
  finInv p := if p = 2 then -1 else 1

/-- Eisenstein `ℚ(√-3)` rank-`3` positive-definite Hasse-coherent standard index `T = I₃` on
`{2, 3, 7}`. -/
def eisenStd : HermitianSignFamily where
  activePlaces := {2, 3, 7}
  splitPlaces := {7}
  archSignature := posSigThree
  finInv _ := 1

/-- Closed Gaussian Eulerian Whittaker mode obstructed uniquely at inert prime `p₀ = 3`. -/
def gaussMode : EulerWhittakerMode where
  indexFamily := gaussStd
  spaceFamily := gaussFamily
  archFactor z s := (z + 1) * (1 + s ^ 2)
  locFactor p s := if p = 3 then (3 : ℂ) * s else (p : ℂ) + s ^ 2

/-- Closed Eisenstein Eulerian Whittaker mode obstructed uniquely at inert prime `p₀ = 2`. -/
def eisenMode : EulerWhittakerMode where
  indexFamily := eisenStd
  spaceFamily := eisenFamily
  archFactor z s := (z + 2) * (1 + s ^ 2)
  locFactor p s := if p = 2 then (2 : ℂ) * s else (p : ℂ) + s ^ 2

/-- Closed Gaussian Eulerian Whittaker mode with triple obstruction set `{3, 7, 11}`. -/
def gaussTripleMode : EulerWhittakerMode where
  indexFamily := gaussTriple
  spaceFamily := gaussWide
  archFactor z s := (z + 1) * (1 + s ^ 2)
  locFactor p s := if p = 3 ∨ p = 7 ∨ p = 11 then (p : ℂ) * s else (p : ℂ) + s ^ 2

/-- Closed Hasse-coherent Eulerian Whittaker mode (`spaceFamily = gaussStd`) exhibiting central
nonvanishing at `s = 0`. -/
def coherentMode : EulerWhittakerMode where
  indexFamily := gaussStd
  spaceFamily := gaussStd
  archFactor z s := (z + 1) * (1 + s ^ 2)
  locFactor p s := (p : ℂ) + s ^ 2

/-- Ground verification of `posSigTwo`, `posSigThree`, `posDefSig`, `sigMatrix`, and `hermEndo`. -/
theorem ground_posSig_fields :
    SignaturePair.posCount posSigTwo = 2 ∧
      SignaturePair.negCount posSigThree = 0 ∧
      archSign (posDefSig 4) = 1 ∧
      LinearMap.det (hermEndo (sigMatrix posSigTwo)) = 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp only [hermEndo]
  rw [LinearMap.det_toLin', (sigMatrix_hermitian_and_det posSigTwo).2.2.1]
  rfl

/-- Ground verification of `indefSigTwo`, `indefSigThree`, `shimuraSig`, and `sigMatrix`. -/
theorem ground_shimuraSig_fields :
    SignaturePair.negCount indefSigTwo = 1 ∧
      sigRank indefSigThree = 3 ∧
      archSign (shimuraSig 3) = -1 ∧
      (sigMatrix indefSigThree).det = -1 := by
  refine ⟨rfl, rfl, archSign_shimuraSig 3, ?_⟩
  rw [(sigMatrix_hermitian_and_det indefSigThree).2.2.1]
  exact pow_one (-1 : ℂ)

private theorem prime_of_mem_gauss {p : ℕ} (hp : p ∈ ({2, 3, 5} : Finset ℕ)) : Nat.Prime p := by
  fin_cases hp
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five

private theorem prime_of_mem_wide {p : ℕ} (hp : p ∈ ({2, 3, 5, 7, 11} : Finset ℕ)) :
    Nat.Prime p := by
  fin_cases hp
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five
  · decide
  · decide

private theorem prime_of_mem_eisen {p : ℕ} (hp : p ∈ ({2, 3, 7} : Finset ℕ)) : Nat.Prime p := by
  fin_cases hp
  · exact Nat.prime_two
  · exact Nat.prime_three
  · decide

private theorem ite_neg_one_eq_one_of_notMem {S : Finset ℕ} {q p : ℕ}
    (hq : q ∈ S) (hp : p ∉ S) : (if p = q then (-1 : ℤˣ) else 1) = 1 := by
  have hne : p ≠ q := fun heq ↦ hp (heq ▸ hq)
  simp only [hne, ↓reduceIte]

/-- Ground verification that `gaussFamily` satisfies `IsPlaceFamily`. -/
theorem isPlaceFamily_gaussFamily : IsPlaceFamily gaussFamily := by
  refine ⟨by decide, by decide, fun _ hp ↦ prime_of_mem_gauss hp, fun p hp ↦ ?_,
    fun p hp ↦ ite_neg_one_eq_one_of_notMem (by decide) hp⟩
  fin_cases hp
  decide

/-- Ground verification that `eisenFamily` satisfies `IsPlaceFamily`. -/
theorem isPlaceFamily_eisenFamily : IsPlaceFamily eisenFamily := by
  refine ⟨by decide, by decide, fun _ hp ↦ prime_of_mem_eisen hp, fun p hp ↦ ?_,
    fun p hp ↦ ite_neg_one_eq_one_of_notMem (by decide) hp⟩
  fin_cases hp
  decide

/-- Ground verification that `gaussFamily` is incoherent (`IsIncoherent gaussFamily`). -/
theorem isIncoherent_gaussFamily : IsIncoherent gaussFamily := by
  refine ⟨isPlaceFamily_gaussFamily, rfl, ?_⟩
  dsimp only [globalSign, gaussFamily, posSigTwo, posDefSig, archSign]
  decide

/-- Ground verification that `eisenFamily` is incoherent (`IsIncoherent eisenFamily`). -/
theorem isIncoherent_eisenFamily : IsIncoherent eisenFamily := by
  refine ⟨isPlaceFamily_eisenFamily, rfl, ?_⟩
  dsimp only [globalSign, eisenFamily, posSigThree, posDefSig, archSign]
  decide

/-- Ground verification that `gaussWide` is incoherent (`IsIncoherent gaussWide`). -/
theorem isIncoherent_gaussWide : IsIncoherent gaussWide := by
  refine ⟨⟨by decide, by decide, fun _ hp ↦ prime_of_mem_wide hp, fun p hp ↦ ?_,
    fun p hp ↦ ite_neg_one_eq_one_of_notMem (by decide) hp⟩, rfl, ?_⟩
  · fin_cases hp
    decide
  · dsimp only [globalSign, gaussWide, posSigTwo, posDefSig, archSign]
    decide

/-- Ground verification that `gaussStd` is Hasse-coherent (`IsCoherent gaussStd`). -/
theorem isCoherent_gaussStd : IsCoherent gaussStd := by
  refine ⟨⟨by decide, by decide, fun _ hp ↦ prime_of_mem_gauss hp, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩, ?_⟩
  dsimp only [globalSign, gaussStd, posSigTwo, posDefSig, archSign]
  decide

/-- Ground verification that `eisenStd` is Hasse-coherent (`IsCoherent eisenStd`). -/
theorem isCoherent_eisenStd : IsCoherent eisenStd := by
  refine ⟨⟨by decide, by decide, fun _ hp ↦ prime_of_mem_eisen hp, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩, ?_⟩
  dsimp only [globalSign, eisenStd, posSigThree, posDefSig, archSign]
  decide

/-- Ground verification that `gaussTriple` (`T = diag(1, 77)`) is Hasse-coherent. -/
theorem isCoherent_gaussTriple : IsCoherent gaussTriple := by
  refine ⟨⟨by decide, by decide, fun _ hp ↦ prime_of_mem_wide hp, fun p hp ↦ ?_,
    fun p hp ↦ ?_⟩, ?_⟩
  · fin_cases hp
    decide
  · have hnot : ¬ (p = 7 ∨ p = 11) := by
      rintro (rfl | rfl)
      · exact hp (by decide)
      · exact hp (by decide)
    change (if p = 7 ∨ p = 11 then (-1 : ℤˣ) else 1) = 1
    simp only [hnot, ↓reduceIte]
  · dsimp only [globalSign, gaussTriple, posSigTwo, posDefSig, archSign]
    decide

/-- Ground verification that the indefinite `(1, 1)` index `gaussIndef` is Hasse-coherent. -/
theorem isCoherent_gaussIndef : IsCoherent gaussIndef := by
  refine ⟨⟨by decide, by decide, fun _ hp ↦ prime_of_mem_gauss hp, fun p hp ↦ ?_,
    fun p hp ↦ ite_neg_one_eq_one_of_notMem (by decide) hp⟩, ?_⟩
  · fin_cases hp
    decide
  · dsimp only [globalSign, gaussIndef, indefSigTwo, shimuraSig, archSign]
    decide

/-- Ground evaluation of all fields of `gaussFamily` and `gaussStd`, confirming
`diffSet gaussStd gaussFamily = {3}`. -/
theorem ground_gauss_diffSet_eval :
    gaussFamily.activePlaces = {2, 3, 5} ∧
      gaussFamily.splitPlaces = {5} ∧
      globalSign gaussFamily = -1 ∧
      diffSet gaussStd gaussFamily = {3} := by
  refine ⟨rfl, rfl, isIncoherent_gaussFamily.2.2, ?_⟩
  dsimp only [diffSet, gaussFamily, gaussStd]
  decide

/-- Ground evaluation of all fields of `eisenFamily` and `eisenStd`, confirming
`diffSet eisenStd eisenFamily = {2}`. -/
theorem ground_eisen_diffSet_eval :
    eisenFamily.activePlaces = {2, 3, 7} ∧
      eisenFamily.archSignature = posSigThree ∧
      globalSign eisenStd = 1 ∧
      diffSet eisenStd eisenFamily = {2} := by
  refine ⟨rfl, rfl, isCoherent_eisenStd.2, ?_⟩
  dsimp only [diffSet, eisenFamily, eisenStd]
  decide

/-- Ground verification of `VanishesOnDiff gaussMode`. -/
theorem vanishesOnDiff_gaussMode : VanishesOnDiff gaussMode := by
  intro p hp
  change p ∈ diffSet gaussStd gaussFamily at hp
  rw [ground_gauss_diffSet_eval.2.2.2, Finset.mem_singleton] at hp
  subst hp
  dsimp only [gaussMode]
  norm_num

/-- Ground verification of `VanishesOnDiff eisenMode`. -/
theorem vanishesOnDiff_eisenMode : VanishesOnDiff eisenMode := by
  intro p hp
  change p ∈ diffSet eisenStd eisenFamily at hp
  rw [ground_eisen_diffSet_eval.2.2.2, Finset.mem_singleton] at hp
  subst hp
  dsimp only [eisenMode]
  norm_num

/-- Ground verification of `VanishesOnDiff gaussTripleMode`. -/
theorem vanishesOnDiff_gaussTripleMode : VanishesOnDiff gaussTripleMode := by
  intro p hp
  have hdiff : diffSet gaussTriple gaussWide = {3, 7, 11} := by
    dsimp only [diffSet, gaussTriple, gaussWide]
    decide
  change p ∈ diffSet gaussTriple gaussWide at hp
  rw [hdiff] at hp
  dsimp only [gaussTripleMode]
  fin_cases hp
  · norm_num
  · norm_num
  · norm_num

/-- Ground verification of `VanishesOnDiff coherentMode`. -/
theorem vanishesOnDiff_coherentMode : VanishesOnDiff coherentMode := by
  intro p hp
  have hempty : diffSet gaussStd gaussStd = ∅ := by
    dsimp only [diffSet, gaussStd]
    decide
  change p ∈ diffSet gaussStd gaussStd at hp
  rw [hempty] at hp
  exact absurd hp (Finset.notMem_empty p)

private theorem hasDerivAt_quad_const (c : ℂ) :
    HasDerivAt (fun s : ℂ ↦ c + s ^ 2) 0 0 := by
  have hpow : HasDerivAt (fun s : ℂ ↦ s ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℂ))
  simpa using hpow.const_add c

private theorem hasDerivAt_lin_mul (c : ℂ) :
    HasDerivAt (fun s : ℂ ↦ c * s) c 0 := by
  simpa using (hasDerivAt_id (0 : ℂ)).const_mul c

/-- Ground evaluation of `gaussMode`, `eisenMode`, and `fourierSum`: global skew-symmetry, central
vanishing, and exact nonzero single-prime central derivatives `30` (at `p₀ = 3`) and `84` (at
`p₀ = 2`). -/
theorem ground_singleMode_deriv_eval :
    (∀ z s : ℂ, evalEulerMode gaussMode z (-s) = -evalEulerMode gaussMode z s) ∧
      fourierSum ({0, 1} : Finset ℕ) (fun i ↦ if i = 0 then gaussMode else eisenMode) 0 0 = 0 ∧
      deriv (evalEulerMode gaussMode 0) 0 = 30 ∧
      deriv (evalEulerMode eisenMode 0) 0 = 84 := by
  have hskew : ∀ z s : ℂ, evalEulerMode gaussMode z (-s) = -evalEulerMode gaussMode z s := by
    intro z s
    refine evalEulerMode_neg_of_local_fe isIncoherent_gaussFamily isCoherent_gaussStd rfl z s
      ?_ ?_
    · have hs : archSign gaussMode.spaceFamily.archSignature *
          archSign gaussMode.indexFamily.archSignature = 1 := rfl
      rw [hs]
      dsimp only [gaussMode]
      norm_num
    · intro p hp
      change p ∈ ({2, 3, 5} : Finset ℕ) at hp
      dsimp only [gaussMode, gaussFamily, gaussStd]
      fin_cases hp
      · norm_num
      · norm_num
      · norm_num
  have hfour :
      fourierSum ({0, 1} : Finset ℕ) (fun i ↦ if i = 0 then gaussMode else eisenMode) 0 0 = 0 := by
    refine fourierSum_zero_eq_zero _ _ (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      (fun i hi ↦ ?_) (fun i hi ↦ ?_) 0
    · fin_cases hi
      · exact isIncoherent_gaussFamily
      · exact isIncoherent_eisenFamily
    · fin_cases hi
      · exact isCoherent_gaussStd
      · exact isCoherent_eisenStd
    · fin_cases hi
      · rfl
      · rfl
    · fin_cases hi
      · rfl
      · rfl
    · fin_cases hi
      · exact vanishesOnDiff_gaussMode
      · exact vanishesOnDiff_eisenMode
  have hA_gauss : HasDerivAt (gaussMode.archFactor 0) 0 0 := by
    simpa [gaussMode] using (hasDerivAt_quad_const 1).const_mul ((0 : ℂ) + 1)
  have hL_gauss : ∀ p ∈ gaussMode.spaceFamily.activePlaces,
      HasDerivAt (gaussMode.locFactor p) (if p = 3 then (3 : ℂ) else 0) 0 := by
    intro p _
    dsimp only [gaussMode]
    by_cases hp3 : p = 3
    · simp only [hp3, ↓reduceIte]
      exact hasDerivAt_lin_mul 3
    · simp only [hp3, ↓reduceIte]
      exact hasDerivAt_quad_const (p : ℂ)
  have hder_gauss : deriv (evalEulerMode gaussMode 0) 0 = 30 := by
    have hsing := (hasDerivAt_and_deriv_of_diffSet_singleton vanishesOnDiff_gaussMode
      ground_gauss_diffSet_eval.2.2.2 hA_gauss hL_gauss).1
    rw [hsing.deriv]
    have her : gaussMode.spaceFamily.activePlaces.erase 3 = ({2, 5} : Finset ℕ) := by decide
    rw [her]
    dsimp only [gaussMode]
    norm_num
  have hA_eisen : HasDerivAt (eisenMode.archFactor 0) 0 0 := by
    simpa [eisenMode] using (hasDerivAt_quad_const 1).const_mul ((0 : ℂ) + 2)
  have hL_eisen : ∀ p ∈ eisenMode.spaceFamily.activePlaces,
      HasDerivAt (eisenMode.locFactor p) (if p = 2 then (2 : ℂ) else 0) 0 := by
    intro p _
    dsimp only [eisenMode]
    by_cases hp2 : p = 2
    · simp only [hp2, ↓reduceIte]
      exact hasDerivAt_lin_mul 2
    · simp only [hp2, ↓reduceIte]
      exact hasDerivAt_quad_const (p : ℂ)
  have hder_eisen : deriv (evalEulerMode eisenMode 0) 0 = 84 := by
    have hsing := (hasDerivAt_and_deriv_of_diffSet_singleton vanishesOnDiff_eisenMode
      ground_eisen_diffSet_eval.2.2.2 hA_eisen hL_eisen).1
    rw [hsing.deriv]
    have her : eisenMode.spaceFamily.activePlaces.erase 2 = ({3, 7} : Finset ℕ) := by decide
    rw [her]
    dsimp only [eisenMode]
    norm_num
  exact ⟨hskew, hfour, hder_gauss, hder_eisen⟩

/-- **Sharpness 1 (coherent central nonvanishing)**: when `spaceFamily` is Hasse-coherent
(`globalSign = +1`) rather than incoherent (`-1`), `VanishesOnDiff` and positive-definiteness all
hold, yet `evalEulerMode coherentMode 0 0 = 30 ≠ 0`. -/
theorem sharpness_coherent_central_nonvanishing :
    IsCoherent coherentMode.spaceFamily ∧
      VanishesOnDiff coherentMode ∧
      evalEulerMode coherentMode 0 0 = 30 ∧
      evalEulerMode coherentMode 0 0 ≠ 0 := by
  have heval : evalEulerMode coherentMode 0 0 = 30 := by
    have hact : coherentMode.spaceFamily.activePlaces = ({2, 3, 5} : Finset ℕ) := rfl
    dsimp only [evalEulerMode]
    rw [hact]
    dsimp only [coherentMode]
    norm_num
  refine ⟨isCoherent_gaussStd, vanishesOnDiff_coherentMode, heval, ?_⟩
  rw [heval]
  norm_num

/-- **Sharpness 2 (triple-obstruction derivative annihilation)**: for `gaussTripleMode`,
`diffSet = {3, 7, 11}` has cardinality `3`, every local derivative at `p ∈ {3, 7, 11}` is nonzero,
yet `deriv (evalEulerMode gaussTripleMode z) 0 = 0` identically for all `z ∈ ℂ`. -/
theorem sharpness_triple_diff_deriv_vanishes :
    diffSet gaussTriple gaussWide = {3, 7, 11} ∧
      (diffSet gaussTriple gaussWide).card = 3 ∧
      (∀ p ∈ ({3, 7, 11} : Finset ℕ), deriv (gaussTripleMode.locFactor p) 0 ≠ 0) ∧
      (∀ z : ℂ, deriv (evalEulerMode gaussTripleMode z) 0 = 0) := by
  have hdiff : diffSet gaussTriple gaussWide = {3, 7, 11} := by
    dsimp only [diffSet, gaussTriple, gaussWide]
    decide
  have hcard : (diffSet gaussTriple gaussWide).card = 3 := by
    rw [hdiff]
    decide
  have hloc_ne : ∀ p ∈ ({3, 7, 11} : Finset ℕ), deriv (gaussTripleMode.locFactor p) 0 ≠ 0 := by
    intro p hp
    fin_cases hp
    · have hd : HasDerivAt (gaussTripleMode.locFactor 3) 3 0 := by
        simpa [gaussTripleMode] using hasDerivAt_lin_mul 3
      rw [hd.deriv]
      norm_num
    · have hd : HasDerivAt (gaussTripleMode.locFactor 7) 7 0 := by
        simpa [gaussTripleMode] using hasDerivAt_lin_mul 7
      rw [hd.deriv]
      norm_num
    · have hd : HasDerivAt (gaussTripleMode.locFactor 11) 11 0 := by
        simpa [gaussTripleMode] using hasDerivAt_lin_mul 11
      rw [hd.deriv]
      norm_num
  refine ⟨hdiff, hcard, hloc_ne, fun z ↦ ?_⟩
  have hcard_ne : (diffSet gaussTripleMode.indexFamily gaussTripleMode.spaceFamily).card ≠ 1 := by
    change (diffSet gaussTriple gaussWide).card ≠ 1
    rw [hcard]
    decide
  have hA : HasDerivAt (gaussTripleMode.archFactor z) 0 0 := by
    simpa [gaussTripleMode] using (hasDerivAt_quad_const 1).const_mul (z + 1)
  have hL : ∀ p ∈ gaussTripleMode.spaceFamily.activePlaces,
      HasDerivAt (gaussTripleMode.locFactor p)
        (if p = 3 ∨ p = 7 ∨ p = 11 then (p : ℂ) else 0) 0 := by
    intro p _
    dsimp only [gaussTripleMode]
    by_cases hp : p = 3 ∨ p = 7 ∨ p = 11
    · simp only [hp, ↓reduceIte]
      exact hasDerivAt_lin_mul (p : ℂ)
    · simp only [hp, ↓reduceIte]
      exact hasDerivAt_quad_const (p : ℂ)
  exact (hasDerivAt_and_deriv_zero_of_card_ne_one isIncoherent_gaussWide isCoherent_gaussTriple rfl
    rfl vanishesOnDiff_gaussTripleMode hcard_ne hA hL).2

/-- **Sharpness 3 (split-prime exclusion vs inert quadratic nonresidue)**: split primes `5` and `7`
are excluded from `diffSet`, and `charDetSign` on `diag(1, 2)` equals `+1` under the split trivial
character mod `5` versus `-1` under `quadraticChar (ZMod 3)` at the inert prime `3`. -/
theorem sharpness_split_prime_excluded_from_diff :
    5 ∉ diffSet gaussStd gaussFamily ∧
      7 ∉ diffSet eisenStd eisenFamily ∧
      (∃ h5 : IsUnit (Matrix.diagonal ![(1 : ZMod 5), 2]).det,
        charDetSign (1 : MulChar (ZMod 5) ℤ) (Matrix.diagonal ![1, 2]) h5 = 1) ∧
      (∃ h3 : IsUnit (Matrix.diagonal ![(1 : ZMod 3), 2]).det,
        charDetSign (quadraticChar (ZMod 3)) (Matrix.diagonal ![1, 2]) h3 = -1) := by
  have h5 : 5 ∉ diffSet gaussStd gaussFamily :=
    notMem_diffSet_of_split isPlaceFamily_gaussFamily isCoherent_gaussStd.1 rfl (by decide)
  have h7 : 7 ∉ diffSet eisenStd eisenFamily :=
    notMem_diffSet_of_split isPlaceFamily_eisenFamily isCoherent_eisenStd.1 rfl (by decide)
  have hu5 : IsUnit (Matrix.diagonal ![(1 : ZMod 5), 2]).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    decide
  have hc5 : charDetSign (1 : MulChar (ZMod 5) ℤ) (Matrix.diagonal ![1, 2]) hu5 = 1 :=
    Units.ext (MulChar.one_apply_coe hu5.unit)
  have hu3 : IsUnit (Matrix.diagonal ![(1 : ZMod 3), 2]).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    decide
  have hc3 : charDetSign (quadraticChar (ZMod 3)) (Matrix.diagonal ![1, 2]) hu3 = -1 := by
    apply Units.ext
    change quadraticChar (ZMod 3) ((Matrix.diagonal ![(1 : ZMod 3), 2]).det) = -1
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    decide
  exact ⟨h5, h7, ⟨hu5, hc5⟩, ⟨hu3, hc3⟩⟩

/-- **Sharpness 4 (unitary vs orthogonal archimedean sign and indefinite parity)**: at `q = 1`
(`indefSigThree = (2, 1)`), the unitary sign `archSign indefSigThree = -1` differs from the
orthogonal Hasse sign `(-1)^(1 * 0 / 2) = 1`, and for `gaussIndef` of signature `(1, 1)` the finite
`diffSet` is empty (even cardinality `0`). -/
theorem sharpness_unitary_vs_orthogonal_arch_sign :
    archSign indefSigThree = -1 ∧
      archSign indefSigThree ≠ (-1 : ℤˣ) ^ 0 ∧
      diffSet gaussIndef gaussFamily = ∅ ∧
      Even (diffSet gaussIndef gaussFamily).card := by
  have hempty : diffSet gaussIndef gaussFamily = ∅ := by
    dsimp only [diffSet, gaussIndef, gaussFamily]
    decide
  refine ⟨archSign_shimuraSig 2, by decide, hempty, ?_⟩
  rw [hempty, Finset.card_empty]
  exact Even.zero

end NumberTheory.Automorphic.HermitianDiffSet
