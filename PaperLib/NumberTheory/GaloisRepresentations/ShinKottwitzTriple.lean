/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Semisimple

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Unitary Similitudes, Twisted Norms, and Finite-Sum Kottwitz Trace Stabilization

Algebraic matrix framework for unitary similitudes, twisted Frobenius norms, Kottwitz triples
with obstruction characters, and finite-sum Fourier stabilization over `(ZMod 2)^n`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Unitary similitudes (`conjTransposeBy`, `HasUnitarySimilitude` for general `J`, `signatureForm`,
   `SplitUnitaryPel`), modular and characteristic-zero invertibility.
2. Semisimplicity (`IsSemisimpleMatrix`), `twistedNorm`, `twistedConj`, `KottwitzTriple`,
   `IsNormMatched`, `KottwitzObstructionHom`, `kottwitzInvariant`, and conjugation invariance.
3. Filtered orbital traces (`SheafWeight`, `coeffTrace`, `lefschetzTrace`, `lefschetzHeckeMap`).
4. Endoscopic pairs, `(ZMod 2)^n` orthogonality, `fourier_inversion_kottwitz_sum`, and
   `shin_stabilized_lefschetz_trace` under `IsOrbitalTransferMatched`.
5. Rank-`2, 3` rational realizations and sharpness theorems.

Scope: finite-dimensional matrix algebra, obstruction homomorphisms, and finite-sum Fourier
combinatorics (no Shimura varieties, `ℓ`-adic cohomology, or orbital transfer).

References: Kottwitz (1992), §19 & (1990); Shin, Ann. of Math. (2) **173** (2011), §§3–4.
-/

public section

namespace PaperLib.NumberTheory.GaloisRepresentations.ShinKottwitzTriple

/-! ### 1. Matrix Unitary Similitudes, Signature `(1, n - 1)`, and Prime-Power Parameters -/
/-- Involution-twisted conjugate transpose `(A.map τ)ᵀ` with respect to `τ : R →+* R`. -/
@[expose] def conjTransposeBy {R : Type*} [Semiring R] {n : ℕ} (τ : R →+* R)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := (A.map τ).transpose
/-- Involution-twisted conjugate transpose fixes the identity matrix. -/
@[scoped simp] theorem conjTransposeBy_one {R : Type*} [Semiring R] {n : ℕ} (τ : R →+* R) :
    conjTransposeBy τ (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simp [conjTransposeBy]
/-- Involution-twisted conjugate transpose reverses multiplication over commutative semirings. -/
theorem conjTransposeBy_mul {R : Type*} [CommSemiring R] {n : ℕ} (τ : R →+* R)
    (A B : Matrix (Fin n) (Fin n) R) :
    conjTransposeBy τ (A * B) = conjTransposeBy τ B * conjTransposeBy τ A := by
  unfold conjTransposeBy
  rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  exact Matrix.transpose_mul (A.map τ) (B.map τ)
private theorem conjTransposeBy_smul {R : Type*} [CommSemiring R] {n : ℕ} (τ : R →+* R)
    (μ : R) (A : Matrix (Fin n) (Fin n) R) :
    conjTransposeBy τ (μ • A) = τ μ • conjTransposeBy τ A := by
  ext i j; simp [conjTransposeBy, map_mul]
/-- Determinant of the `τ`-conjugate transpose equals `τ` applied to the determinant. -/
theorem det_conjTransposeBy {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    (A : Matrix (Fin n) (Fin n) R) : (conjTransposeBy τ A).det = τ A.det := by
  unfold conjTransposeBy; rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, RingHom.map_det]
/-- Unitary similitude predicate `g^{*,τ} J g = μ • J` with respect to a matrix form `J`. -/
@[expose] def HasUnitarySimilitude {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    (J g : Matrix (Fin n) (Fin n) R) (μ : R) : Prop := conjTransposeBy τ g * J * g = μ • J
/-- The identity matrix has unitary similitude factor `1` for every form `J`. -/
theorem hasUnitarySimilitude_one {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) : HasUnitarySimilitude τ J (1 : Matrix (Fin n) (Fin n) R) 1 := by
  unfold HasUnitarySimilitude; rw [conjTransposeBy_one, one_mul, mul_one, one_smul]
/-- Multiplicativity of the similitude character `c(g₁ * g₂) = c(g₁) * c(g₂)` on `GU(J)`. -/
theorem hasUnitarySimilitude_mul {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) {g₁ g₂ : Matrix (Fin n) (Fin n) R} {μ₁ μ₂ : R}
    (h₁ : HasUnitarySimilitude τ J g₁ μ₁) (h₂ : HasUnitarySimilitude τ J g₂ μ₂) :
    HasUnitarySimilitude τ J (g₁ * g₂) (μ₁ * μ₂) := by
  unfold HasUnitarySimilitude at h₁ h₂ ⊢
  calc conjTransposeBy τ (g₁ * g₂) * J * (g₁ * g₂)
        = conjTransposeBy τ g₂ * ((conjTransposeBy τ g₁ * J * g₁) * g₂) := by
          rw [conjTransposeBy_mul]; simp only [Matrix.mul_assoc]
    _ = (μ₁ * μ₂) • J := by
          rw [h₁, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, h₂, smul_smul]
/-- Uniqueness of the similitude factor `μ` over a field whenever `J ≠ 0`. -/
theorem similitude_unique {E : Type*} [Field E] {n : ℕ} (τ : E →+* E)
    {J : Matrix (Fin n) (Fin n) E} (hJ : J ≠ 0) {g : Matrix (Fin n) (Fin n) E} {μ₁ μ₂ : E}
    (h₁ : HasUnitarySimilitude τ J g μ₁) (h₂ : HasUnitarySimilitude τ J g μ₂) : μ₁ = μ₂ := by
  have hex : ∃ i₀ j₀ : Fin n, J i₀ j₀ ≠ 0 := by
    by_contra hzero; exact hJ (Matrix.ext fun i j => by_contra fun hij => hzero ⟨i, j, hij⟩)
  rcases hex with ⟨i₀, j₀, hJij⟩
  have hcell := congrFun (congrFun (h₁.symm.trans h₂) i₀) j₀
  simp only [Matrix.smul_apply, smul_eq_mul] at hcell; exact mul_right_cancel₀ hJij hcell
/-- For an involution `τ` and nonzero `τ`-Hermitian `J`, every similitude obeys `τ μ = μ`. -/
theorem similitude_fixed_by_involution {E : Type*} [Field E] {n : ℕ} {τ : E →+* E}
    (hτ : ∀ x : E, τ (τ x) = x) {J : Matrix (Fin n) (Fin n) E} (hJ_ne : J ≠ 0)
    (hJ_herm : conjTransposeBy τ J = J) {g : Matrix (Fin n) (Fin n) E} {μ : E}
    (hg : HasUnitarySimilitude τ J g μ) : τ μ = μ := by
  have hdouble : conjTransposeBy τ (conjTransposeBy τ g) = g := by
    ext i j; simp [conjTransposeBy, hτ]
  have hτg : HasUnitarySimilitude τ J g (τ μ) := by
    unfold HasUnitarySimilitude at hg ⊢
    have hleft : conjTransposeBy τ (conjTransposeBy τ g * J * g) = conjTransposeBy τ g * J * g := by
      rw [conjTransposeBy_mul, conjTransposeBy_mul, hdouble, hJ_herm]; simp only [Matrix.mul_assoc]
    rw [← hleft, hg, conjTransposeBy_smul, hJ_herm]
  exact similitude_unique τ hJ_ne hτg hg
/-- Determinant-similitude identity `τ(det g) * det g = μ^n` whenever `IsUnit J.det`. -/
theorem norm_det_eq_similitude_pow {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    {J g : Matrix (Fin n) (Fin n) R} {μ : R} (hJ : IsUnit J.det)
    (hg : HasUnitarySimilitude τ J g μ) : τ g.det * g.det = μ ^ n := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, det_conjTransposeBy,
    Matrix.det_smul, Fintype.card_fin] at hdet
  exact hJ.mul_right_cancel (by rw [mul_right_comm, hdet])
/-- Inversion of a general linear unitary similitude reverses the similitude factor to `μ⁻¹`. -/
theorem hasUnitarySimilitude_inv_gl {E : Type*} [Field E] {n : ℕ} (τ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) (g : Matrix.GeneralLinearGroup (Fin n) E) {μ : E} (hμ : μ ≠ 0)
    (hg : HasUnitarySimilitude τ J g.1 μ) : HasUnitarySimilitude τ J g⁻¹.1 μ⁻¹ := by
  unfold HasUnitarySimilitude at hg ⊢
  have hct_inv : conjTransposeBy τ g⁻¹.1 * conjTransposeBy τ g.1 = 1 := by
    rw [← conjTransposeBy_mul, g.mul_inv, conjTransposeBy_one]
  have hstep : conjTransposeBy τ g⁻¹.1 * (conjTransposeBy τ g.1 * J * g.1) * g⁻¹.1 = J := by
    calc conjTransposeBy τ g⁻¹.1 * (conjTransposeBy τ g.1 * J * g.1) * g⁻¹.1
          = (conjTransposeBy τ g⁻¹.1 * conjTransposeBy τ g.1) * J * (g.1 * g⁻¹.1) := by
            simp only [Matrix.mul_assoc]
      _ = J := by rw [hct_inv, g.mul_inv, one_mul, mul_one]
  rw [hg, Matrix.mul_smul, Matrix.smul_mul] at hstep
  rw [← inv_smul_smul₀ hμ (conjTransposeBy τ g⁻¹.1 * J * g⁻¹.1), hstep]
/-- Inversion in `U(τ, J)` preserves `HasUnitarySimilitude τ J · 1` over commutative rings. -/
theorem hasUnitarySimilitude_unit_inv {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) (u : Matrix.GeneralLinearGroup (Fin n) R)
    (hu : HasUnitarySimilitude τ J u.1 1) : HasUnitarySimilitude τ J u⁻¹.1 1 := by
  have hct_inv : conjTransposeBy τ u⁻¹.1 * conjTransposeBy τ u.1 = 1 := by
    rw [← conjTransposeBy_mul, u.mul_inv, conjTransposeBy_one]
  rw [HasUnitarySimilitude, one_smul] at hu ⊢
  calc conjTransposeBy τ u⁻¹.1 * J * u⁻¹.1
        = conjTransposeBy τ u⁻¹.1 * (conjTransposeBy τ u.1 * J * u.1) * u⁻¹.1 := by rw [hu]
    _ = (conjTransposeBy τ u⁻¹.1 * conjTransposeBy τ u.1) * J * (u.1 * u⁻¹.1) := by
          simp only [Matrix.mul_assoc]
    _ = J := by rw [hct_inv, u.mul_inv, one_mul, mul_one]
/-- Unitary conjugation `u⁻¹ * g * u` preserves `HasUnitarySimilitude τ J · μ`. -/
theorem hasUnitarySimilitude_unitaryConj {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) (u : Matrix.GeneralLinearGroup (Fin n) R)
    {g : Matrix (Fin n) (Fin n) R} {μ : R} (hu : HasUnitarySimilitude τ J u.1 1)
    (hg : HasUnitarySimilitude τ J g μ) : HasUnitarySimilitude τ J (u⁻¹.1 * g * u.1) μ := by
  have hinv := hasUnitarySimilitude_unit_inv τ J u hu
  simpa only [one_mul, mul_one] using
    hasUnitarySimilitude_mul τ J (hasUnitarySimilitude_mul τ J hinv hg) hu
/-- Similarity invariance of `Matrix.charpoly` under `Matrix.GeneralLinearGroup` conjugation. -/
theorem charpoly_glConj {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    (g⁻¹.1 * M * g.1).charpoly = M.charpoly := by
  rw [show g⁻¹.1 * M * g.1 = (g⁻¹.1 * M) * g.1 from rfl, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, g.mul_inv, one_mul]
/-- Conjugate-reciprocal `charpoly(g.map τ) = charpoly(μ • g⁻¹)` for `J ∈ GL_n(R)`. -/
theorem charpoly_map_eq_inv_scaled {R : Type*} [CommRing R] {n : ℕ} (τ : R →+* R)
    (J g : Matrix.GeneralLinearGroup (Fin n) R) {μ : R}
    (hg : HasUnitarySimilitude τ J.1 g.1 μ) : (g.1.map τ).charpoly = (μ • g⁻¹.1).charpoly := by
  have hrel : J⁻¹.1 * conjTransposeBy τ g.1 * J.1 = μ • g⁻¹.1 := by
    calc J⁻¹.1 * conjTransposeBy τ g.1 * J.1
          = J⁻¹.1 * (conjTransposeBy τ g.1 * J.1 * g.1) * g⁻¹.1 := by
            simp only [Matrix.mul_assoc, g.mul_inv, mul_one]
      _ = μ • g⁻¹.1 := by rw [hg, Matrix.mul_smul, Matrix.smul_mul, J.inv_mul, one_mul]
  rw [← hrel, charpoly_glConj]; exact (Matrix.charpoly_transpose (g.1.map τ)).symm
/-- Diagonal entries `(1, -1, ..., -1)` defining the signature `(1, n - 1)` Hermitian matrix. -/
@[expose] def signatureDiag (R : Type*) [Ring R] (n : ℕ) (i : Fin n) : R :=
  if i.1 = 0 then 1 else -1
/-- The signature `(1, n - 1)` diagonal matrix `J_{1, n-1} = diag(1, -1, ..., -1)`. -/
@[expose] def signatureForm (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (signatureDiag R n)
private theorem signatureDiag_mul_self (R : Type*) [Ring R] (n : ℕ) (i : Fin n) :
    signatureDiag R n i * signatureDiag R n i = 1 := by unfold signatureDiag; split_ifs <;> simp
/-- The signature `(1, n - 1)` matrix is an involution: `J_{1, n-1} * J_{1, n-1} = 1`. -/
@[scoped simp] theorem signatureForm_mul_self (R : Type*) [Ring R] (n : ℕ) :
    signatureForm R n * signatureForm R n = 1 := by
  unfold signatureForm; rw [Matrix.diagonal_mul_diagonal]
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, signatureDiag_mul_self]
/-- The determinant of `signatureForm R n` squares to `1`. -/
theorem det_signatureForm_sq (R : Type*) [CommRing R] (n : ℕ) :
    (signatureForm R n).det * (signatureForm R n).det = 1 := by
  rw [← Matrix.det_mul, signatureForm_mul_self, Matrix.det_one]
/-- Determinant of the `signatureForm R n` is a unit in any commutative ring `R`. -/
theorem isUnit_signatureForm_det (R : Type*) [CommRing R] (n : ℕ) :
    IsUnit (signatureForm R n).det :=
  isUnit_iff_exists_inv.mpr ⟨(signatureForm R n).det, det_signatureForm_sq R n⟩
/-- For `1 ≤ n` and a nontrivial ring `R`, `signatureForm R n ≠ 0`. -/
theorem signatureForm_ne_zero (R : Type*) [Ring R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    signatureForm R n ≠ 0 := fun hzero => by
  have h1 : signatureForm R n ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    simp [signatureForm, signatureDiag]
  rw [hzero] at h1; exact zero_ne_one h1
/-- `signatureForm R n` as an element of `Matrix.GeneralLinearGroup (Fin n) R`. -/
@[expose] def signatureUnit (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨signatureForm R n, signatureForm R n, signatureForm_mul_self R n, signatureForm_mul_self R n⟩
/-- Involution-twisted conjugate transpose fixes `signatureForm R n`. -/
@[scoped simp] theorem conjTransposeBy_signatureForm {R : Type*} [Ring R] {n : ℕ} (τ : R →+* R) :
    conjTransposeBy τ (signatureForm R n) = signatureForm R n := by
  ext i j; rcases eq_or_ne i j with rfl | hij
  · unfold conjTransposeBy signatureForm signatureDiag
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp [map_one]
  · simp [conjTransposeBy, signatureForm, Matrix.diagonal_apply_ne _ hij.symm,
      Matrix.diagonal_apply_ne _ hij]
/-- Parameter tuple `(n, p, f, j, ℓ)` for rank, split prime, residue degree, step, and prime. -/
@[ext] structure SplitUnitaryPel where
  /-- Rank `n ≥ 2`. -/ rank : ℕ
  /-- Prime `p`. -/ splitPrime : ℕ
  /-- Residue degree exponent `f ≥ 1`. -/ residueDegree : ℕ
  /-- Iteration exponent `j ≥ 1`. -/ frobeniusStep : ℕ
  /-- Auxiliary prime `ℓ ≠ p`. -/ adicPrime : ℕ
/-- Canonical `Inhabited` basepoint for `SplitUnitaryPel` (`n = 2, p = 5, f = 1, j = 2, ℓ = 3`). -/
scoped instance instInhabitedSplitUnitaryPel : Inhabited SplitUnitaryPel := ⟨⟨2, 5, 1, 2, 3⟩⟩
/-- Distinct prime condition `Prime p`, `Prime ℓ`, and `ℓ ≠ p`. -/
@[expose] def IsSplitPrimePair (P : SplitUnitaryPel) : Prop :=
  Nat.Prime P.splitPrime ∧ Nat.Prime P.adicPrime ∧ P.adicPrime ≠ P.splitPrime
/-- Admissibility condition `n ≥ 2`, `f ≥ 1`, `j ≥ 1`, and coprime primes `(p, ℓ)`. -/
@[expose] def IsGoodSplitPel (P : SplitUnitaryPel) : Prop :=
  2 ≤ P.rank ∧ 1 ≤ P.residueDegree ∧ 1 ≤ P.frobeniusStep ∧ IsSplitPrimePair P
/-- Residue cardinality `q_w = p^f`. -/
@[expose] def residueCard (P : SplitUnitaryPel) : ℕ := P.splitPrime ^ P.residueDegree
/-- Iterated Frobenius power cardinality `q_w^j = p^{f j}`. -/
@[expose] def frobeniusPowerCard (P : SplitUnitaryPel) : ℕ := residueCard P ^ P.frobeniusStep
/-- Every good split parameter datum satisfies `2 ≤ q_w` and `2 ≤ q_w^j`. -/
theorem two_le_residueCard {P : SplitUnitaryPel} (hP : IsGoodSplitPel P) :
    2 ≤ residueCard P ∧ 2 ≤ frobeniusPowerCard P := by
  rcases hP with ⟨_, hf, hj, hp, _, _⟩
  have hq : 2 ≤ residueCard P :=
    le_trans (by simpa using hp.two_le) (Nat.pow_le_pow_right hp.pos hf)
  exact ⟨hq, le_trans (by simpa using hq) (Nat.pow_le_pow_right (by omega) hj)⟩
/-- At `ℓ ≠ p`, `p` and `q_w = p^f` are nonzero units in `ZMod ℓ`. -/
theorem splitPrime_zmod_ne_zero (P : SplitUnitaryPel) [Fact P.adicPrime.Prime]
    (hp : Nat.Prime P.splitPrime) (hne : P.adicPrime ≠ P.splitPrime) :
    (P.splitPrime : ZMod P.adicPrime) ≠ 0 ∧ IsUnit (residueCard P : ZMod P.adicPrime) := by
  have hp_ne : (P.splitPrime : ZMod P.adicPrime) ≠ 0 := fun hzero => by
    rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero) with hl1 | hlp
    · exact (Fact.out : Nat.Prime P.adicPrime).ne_one hl1
    · exact hne hlp
  unfold residueCard; rw [Nat.cast_pow]; exact ⟨hp_ne, IsUnit.pow P.residueDegree (Ne.isUnit hp_ne)⟩
/-- Explicit `NeZero (p : ZMod ℓ)` and modular inverse `(q_w : ZMod ℓ) * (q_w : ZMod ℓ)⁻¹ = 1`. -/
theorem residueCard_zmod_mul_inv (P : SplitUnitaryPel) [Fact P.adicPrime.Prime]
    (hp : Nat.Prime P.splitPrime) (hne : P.adicPrime ≠ P.splitPrime) :
    Nonempty (NeZero (P.splitPrime : ZMod P.adicPrime)) ∧
      (residueCard P : ZMod P.adicPrime) * (residueCard P : ZMod P.adicPrime)⁻¹ = 1 := by
  rcases splitPrime_zmod_ne_zero P hp hne with ⟨hp_ne, hunit⟩
  exact ⟨⟨⟨hp_ne⟩⟩, ZMod.mul_inv_of_unit _ hunit⟩
/-- Over `[CharZero E]`, `q_w^j ≠ 0` and `g⁻¹` has similitude `(q_w^j : E)⁻¹` w.r.t. `J`. -/
theorem splitPel_charZero_inv_similitude {E : Type*} [Field E] [CharZero E] {n : ℕ}
    (P : SplitUnitaryPel) (hP : IsGoodSplitPel P) (τ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
    (g : Matrix.GeneralLinearGroup (Fin n) E)
    (hg : HasUnitarySimilitude τ J g.1 (frobeniusPowerCard P : E)) :
    (frobeniusPowerCard P : E) ≠ 0 ∧
      HasUnitarySimilitude τ J g⁻¹.1 ((frobeniusPowerCard P : E)⁻¹) := by
  have h2 := (two_le_residueCard hP).2
  have hne_E : (frobeniusPowerCard P : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨hne_E, hasUnitarySimilitude_inv_gl τ J g hne_E hg⟩
/-- Complex invertibility `(p : ℂ) ≠ 0` and `(q_w^j : ℂ) * (q_w^j : ℂ)⁻¹ = 1` for good `P`. -/
theorem splitPel_complex_invertible {P : SplitUnitaryPel} (hP : IsGoodSplitPel P) :
    (P.splitPrime : ℂ) ≠ 0 ∧ (frobeniusPowerCard P : ℂ) * ((frobeniusPowerCard P : ℂ))⁻¹ = 1 := by
  have h2 := (two_le_residueCard hP).2; rcases hP with ⟨_, _, _, hp, _, _⟩
  exact ⟨Nat.cast_ne_zero.mpr hp.ne_zero,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : frobeniusPowerCard P ≠ 0))⟩

/-! ### 2. Matrix Semisimplicity, Twisted Norms, and Kottwitz Matrix Triples -/
/-- A square matrix `M : Matrix (Fin n) (Fin n) R` is semisimple when `Matrix.toLin' M` is
semisimple in `Module.End R (Fin n → R)`. -/
@[expose] def IsSemisimpleMatrix {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Prop := Module.End.IsSemisimple (Matrix.toLin' M)
private lemma matrix_toLin'_pow {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (k : ℕ) : (Matrix.toLin' M) ^ k = Matrix.toLin' (M ^ k) := by
  induction k with
  | zero => exact Matrix.toLin'_one.symm
  | succ k ih => rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Matrix.toLin'_mul]
private lemma matrix_aeval_toLin' {E : Type*} [Field E] {n : ℕ} (M : Matrix (Fin n) (Fin n) E)
    (P : Polynomial E) :
    Polynomial.aeval (Matrix.toLin' M) P = Matrix.toLin' (Polynomial.aeval M P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_smul,
      matrix_toLin'_pow]
/-- Conjugation by `g : GL (Fin n) R` preserves `IsSemisimpleMatrix`. -/
theorem isSemisimpleMatrix_glConj {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    IsSemisimpleMatrix (g⁻¹.1 * M * g.1) ↔ IsSemisimpleMatrix M := by
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { toLinearMap := Matrix.toLin' g.1, invFun := Matrix.toLin' g⁻¹.1
      left_inv := fun v => by change Matrix.toLin' g⁻¹.1 (Matrix.toLin' g.1 v) = v
                              rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, g.inv_mul]; simp
      right_inv := fun v => by change Matrix.toLin' g.1 (Matrix.toLin' g⁻¹.1 v) = v
                               rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, g.mul_inv]; simp }
  have he : (e : (Fin n → R) →ₗ[R] (Fin n → R)) ∘ₗ Matrix.toLin' (g⁻¹.1 * M * g.1) =
      Matrix.toLin' M ∘ₗ (e : (Fin n → R) →ₗ[R] (Fin n → R)) := by
    change Matrix.toLin' g.1 ∘ₗ Matrix.toLin' (g⁻¹.1 * M * g.1) =
      Matrix.toLin' M ∘ₗ Matrix.toLin' g.1
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      g.mul_inv, Matrix.one_mul]
  exact LinearEquiv.isSemisimple_iff (Matrix.toLin' (g⁻¹.1 * M * g.1)) (Matrix.toLin' M) e he
/-- Any matrix over a field `E` annihilated by a squarefree polynomial is semisimple. -/
theorem isSemisimpleMatrix_of_squarefree_aeval_zero {E : Type*} [Field E] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) E} {P : Polynomial E} (hsq : Squarefree P)
    (hkill : Polynomial.aeval M P = 0) : IsSemisimpleMatrix M :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq
    (by rw [matrix_aeval_toLin', hkill, map_zero])
/-- Diagonal matrices over any field `E` are semisimple. -/
theorem isSemisimpleMatrix_diagonal {E : Type*} [Field E] {n : ℕ} (d : Fin n → E) :
    IsSemisimpleMatrix (Matrix.diagonal d) := by
  classical
  let S : Finset E := Finset.univ.image d
  let P_sep : Polynomial E := ∏ μ : S, (Polynomial.X - Polynomial.C μ.1)
  have hsep := Polynomial.separable_prod_X_sub_C_iff.mpr (Subtype.val_injective (p := (· ∈ S)))
  let diagHom : (Fin n → E) →ₐ[E] Matrix (Fin n) (Fin n) E :=
    { toFun := Matrix.diagonal, map_one' := Matrix.diagonal_one
      map_mul' := fun a b => (Matrix.diagonal_mul_diagonal a b).symm
      map_zero' := Matrix.diagonal_zero, map_add' := fun a b => (Matrix.diagonal_add a b).symm
      commutes' := fun c => by ext i j; simp [Matrix.algebraMap_eq_diagonal] }
  refine isSemisimpleMatrix_of_squarefree_aeval_zero hsep.squarefree ?_
  change Polynomial.aeval (diagHom d) P_sep = 0; rw [Polynomial.aeval_algHom_apply]
  suffices hpi : Polynomial.aeval d P_sep = 0 by rw [hpi, map_zero]
  funext i; rw [show (Polynomial.aeval d P_sep) i = P_sep.eval (d i) by simp]
  rcases Finset.dvd_prod_of_mem (fun μ : S => Polynomial.X - Polynomial.C μ.1)
    (Finset.mem_univ (⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩ : S)) with ⟨Q, hQ⟩
  change (∏ μ : S, (Polynomial.X - Polynomial.C μ.1)).eval (d i) = 0
  rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul]
/-- Powers of a semisimple matrix remain semisimple. -/
theorem isSemisimpleMatrix_pow {E : Type*} [Field E] {n : ℕ} {M : Matrix (Fin n) (Fin n) E}
    (hM : IsSemisimpleMatrix M) (k : ℕ) : IsSemisimpleMatrix (M ^ k) := by
  unfold IsSemisimpleMatrix at hM ⊢; rw [← matrix_toLin'_pow]; exact hM.pow k
/-- `k`-fold entrywise application `σ^k(M)` of a ring endomorphism `σ` to a matrix `M`. -/
@[expose] def iterFrobMatrix {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R) :
    ℕ → Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R
  | 0, M => M
  | k + 1, M => (iterFrobMatrix σ k M).map σ
/-- Iterated Frobenius fixes the identity matrix. -/
@[scoped simp] theorem iterFrobMatrix_one {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R)
    (k : ℕ) : iterFrobMatrix σ k (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  induction k with
  | zero => rfl
  | succ m ihm => unfold iterFrobMatrix; rw [ihm, Matrix.map_one σ (map_zero σ) (map_one σ)]
/-- Iterated Frobenius distributes over matrix multiplication. -/
theorem iterFrobMatrix_mul {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R) (k : ℕ)
    (A B : Matrix (Fin n) (Fin n) R) :
    iterFrobMatrix σ k (A * B) = iterFrobMatrix σ k A * iterFrobMatrix σ k B := by
  induction k with | zero => rfl | succ m ihm =>
    unfold iterFrobMatrix
    rw [ihm, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
private theorem iterFrobMatrix_map_comm {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R) (m : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : iterFrobMatrix σ m (M.map σ) = iterFrobMatrix σ (m + 1) M := by
  induction m with
  | zero => rfl
  | succ r ihr => change (iterFrobMatrix σ r (M.map σ)).map σ = _; rw [ihr]; rfl
private theorem iterFrobMatrix_add {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R) (a b : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    iterFrobMatrix σ (a + b) M = iterFrobMatrix σ b (iterFrobMatrix σ a M) := by
  induction b with
  | zero => rfl
  | succ r ihr => rw [Nat.add_succ]; change (iterFrobMatrix σ (a + r) M).map σ = _; rw [ihr]; rfl
/-- `j`-fold `σ`-twisted Frobenius norm `Nm_j^σ(δ) = δ * σ(δ) * ... * σ^{j-1}(δ)`. -/
@[expose] def twistedNorm {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R) :
    ℕ → Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R
  | 0, _ => 1
  | m + 1, δ => twistedNorm σ m δ * iterFrobMatrix σ m δ
/-- Zero-step twisted norm equals the identity matrix. -/
@[scoped simp] theorem twistedNorm_zero {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R)
    (δ : Matrix (Fin n) (Fin n) R) : twistedNorm σ 0 δ = 1 := rfl
/-- One-step twisted norm equals `δ`. -/
@[scoped simp] theorem twistedNorm_one {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R)
    (δ : Matrix (Fin n) (Fin n) R) : twistedNorm σ 1 δ = δ := one_mul δ
/-- Two-step twisted norm equals `δ * δ.map σ`. -/
theorem twistedNorm_two {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R)
    (δ : Matrix (Fin n) (Fin n) R) : twistedNorm σ 2 δ = δ * δ.map σ := by
  rw [show twistedNorm σ 2 δ = twistedNorm σ 1 δ * δ.map σ from rfl, twistedNorm_one]
/-- Multiplicative cocycle law `Nm_{a + b}^σ(δ) = Nm_a^σ(δ) * σ^a(Nm_b^σ(δ))`. -/
theorem twistedNorm_add {R : Type*} [Semiring R] {n : ℕ} (σ : R →+* R) (a b : ℕ)
    (δ : Matrix (Fin n) (Fin n) R) :
    twistedNorm σ (a + b) δ = twistedNorm σ a δ * iterFrobMatrix σ a (twistedNorm σ b δ) := by
  induction b with
  | zero => rw [Nat.add_zero, twistedNorm_zero, iterFrobMatrix_one, mul_one]
  | succ r ihr =>
    rw [Nat.add_succ]
    change twistedNorm σ (a + r) δ * iterFrobMatrix σ (a + r) δ =
      twistedNorm σ a δ * iterFrobMatrix σ a (twistedNorm σ r δ * iterFrobMatrix σ r δ)
    rw [ihr, iterFrobMatrix_mul, ← iterFrobMatrix_add, Matrix.mul_assoc, Nat.add_comm r a]
/-- Scalar `m`-fold `σ`-twisted norm `ν * σ(ν) * ... * σ^{m-1}(ν)` in a semiring `R`. -/
@[expose] def twistedScalarNorm {R : Type*} [Semiring R] (σ : R →+* R) : ℕ → R → R
  | 0, _ => 1
  | m + 1, ν => twistedScalarNorm σ m ν * (σ^[m]) ν
/-- Zero-step scalar twisted norm equals `1`. -/
@[scoped simp] theorem twistedScalarNorm_zero {R : Type*} [Semiring R] (σ : R →+* R) (ν : R) :
    twistedScalarNorm σ 0 ν = 1 := rfl
/-- One-step scalar twisted norm equals `ν`. -/
@[scoped simp] theorem twistedScalarNorm_one {R : Type*} [Semiring R] (σ : R →+* R) (ν : R) :
    twistedScalarNorm σ 1 ν = ν := one_mul ν
/-- Two-step scalar twisted norm equals `ν * σ ν`. -/
theorem twistedScalarNorm_two {R : Type*} [Semiring R] (σ : R →+* R) (ν : R) :
    twistedScalarNorm σ 2 ν = ν * σ ν := by change (1 * ν) * σ ν = ν * σ ν; rw [one_mul]
/-- Entrywise `σ` preserves `HasUnitarySimilitude` if `J.map σ = J` and `τ ∘ σ = σ ∘ τ`. -/
theorem hasUnitarySimilitude_iterFrobMatrix {R : Type*} [CommRing R] {n : ℕ}
    {τ σ : R →+* R} (hτσ : ∀ x : R, τ (σ x) = σ (τ x)) {J : Matrix (Fin n) (Fin n) R}
    (hJσ : J.map σ = J) {g : Matrix (Fin n) (Fin n) R} {μ : R}
    (hg : HasUnitarySimilitude τ J g μ) (k : ℕ) :
    HasUnitarySimilitude τ J (iterFrobMatrix σ k g) ((σ^[k]) μ) := by
  induction k with | zero => exact hg | succ m ihm =>
    unfold HasUnitarySimilitude at ihm ⊢
    have hct : conjTransposeBy τ ((iterFrobMatrix σ m g).map σ) =
        (conjTransposeBy τ (iterFrobMatrix σ m g)).map σ := by ext i j; simp [conjTransposeBy, hτσ]
    rw [Function.iterate_succ_apply']
    change conjTransposeBy τ ((iterFrobMatrix σ m g).map σ) * J * (iterFrobMatrix σ m g).map σ =
      σ ((σ^[m]) μ) • J
    rw [hct]; conv_lhs => rw [← hJσ, ← Matrix.map_mul, ← Matrix.map_mul, ihm]
    ext i j; have hJij : σ (J i j) = J i j := by simpa using congrFun (congrFun hJσ i) j
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hJij]
/-- `twistedNorm σ j δ` has similitude factor `twistedScalarNorm σ j ν`. -/
theorem hasUnitarySimilitude_twistedNorm {R : Type*} [CommRing R] {n : ℕ}
    {τ σ : R →+* R} (hτσ : ∀ x : R, τ (σ x) = σ (τ x)) {J : Matrix (Fin n) (Fin n) R}
    (hJσ : J.map σ = J) {δ : Matrix (Fin n) (Fin n) R} {ν : R}
    (hδ : HasUnitarySimilitude τ J δ ν) (j : ℕ) :
    HasUnitarySimilitude τ J (twistedNorm σ j δ) (twistedScalarNorm σ j ν) := by
  induction j with
  | zero => exact hasUnitarySimilitude_one τ J
  | succ m ihm =>
    exact hasUnitarySimilitude_mul τ J ihm (hasUnitarySimilitude_iterFrobMatrix hτσ hJσ hδ m)
/-- `σ`-twisted conjugation `h⁻¹ * δ * σ(h)` of a matrix `δ` by `h ∈ GL_n(R)`. -/
@[expose] def twistedConj {R : Type*} [CommRing R] {n : ℕ} (σ : R →+* R)
    (h : Matrix.GeneralLinearGroup (Fin n) R) (δ : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := h⁻¹.1 * δ * h.1.map σ
/-- Telescoping law `Nm_m^σ(h⁻¹ * δ * σ(h)) = h⁻¹ * Nm_m^σ(δ) * σ^m(h)`. -/
theorem twistedNorm_twistedConj {R : Type*} [CommRing R] {n : ℕ} (σ : R →+* R) (m : ℕ)
    (h : Matrix.GeneralLinearGroup (Fin n) R) (δ : Matrix (Fin n) (Fin n) R) :
    twistedNorm σ m (twistedConj σ h δ) = h⁻¹.1 * twistedNorm σ m δ * iterFrobMatrix σ m h.1 := by
  induction m with | zero => change 1 = h⁻¹.1 * 1 * h.1; rw [mul_one, h.inv_mul] | succ k ihk =>
    change twistedNorm σ k (twistedConj σ h δ) * iterFrobMatrix σ k (twistedConj σ h δ) =
      h⁻¹.1 * (twistedNorm σ k δ * iterFrobMatrix σ k δ) * iterFrobMatrix σ (k + 1) h.1
    have hcancel : iterFrobMatrix σ k h.1 * iterFrobMatrix σ k h⁻¹.1 = 1 := by
      rw [← iterFrobMatrix_mul, h.mul_inv, iterFrobMatrix_one]
    unfold twistedConj at *
    rw [ihk, iterFrobMatrix_mul, iterFrobMatrix_mul, iterFrobMatrix_map_comm]
    calc (h⁻¹.1 * twistedNorm σ k δ * iterFrobMatrix σ k h.1) *
            (iterFrobMatrix σ k h⁻¹.1 * iterFrobMatrix σ k δ * iterFrobMatrix σ (k + 1) h.1)
          = h⁻¹.1 * twistedNorm σ k δ *
              ((iterFrobMatrix σ k h.1 * iterFrobMatrix σ k h⁻¹.1) * iterFrobMatrix σ k δ) *
              iterFrobMatrix σ (k + 1) h.1 := by simp only [Matrix.mul_assoc]
      _ = h⁻¹.1 * (twistedNorm σ k δ * iterFrobMatrix σ k δ) * iterFrobMatrix σ (k + 1) h.1 := by
            rw [hcancel, one_mul]; simp only [Matrix.mul_assoc]
/-- Periodicity specialization `Nm_j^σ(h⁻¹ * δ * σ(h)) = h⁻¹ * Nm_j^σ(δ) * h` when `σ^j(h) = h`. -/
theorem twistedNorm_twistedConj_periodic {R : Type*} [CommRing R] {n : ℕ} (σ : R →+* R) (j : ℕ)
    (h : Matrix.GeneralLinearGroup (Fin n) R) (hper : iterFrobMatrix σ j h.1 = h.1)
    (δ : Matrix (Fin n) (Fin n) R) :
    twistedNorm σ j (twistedConj σ h δ) = h⁻¹.1 * twistedNorm σ j δ * h.1 := by
  rw [twistedNorm_twistedConj, hper]
/-- `charpoly` invariance of `Nm_j^σ(δ)` under `j`-periodic `σ`-twisted `GL_n(R)` conjugation. -/
theorem charpoly_twistedNorm_twistedConj {R : Type*} [CommRing R] {n : ℕ} (σ : R →+* R) (j : ℕ)
    (h : Matrix.GeneralLinearGroup (Fin n) R) (hper : iterFrobMatrix σ j h.1 = h.1)
    (δ : Matrix (Fin n) (Fin n) R) :
    (twistedNorm σ j (twistedConj σ h δ)).charpoly = (twistedNorm σ j δ).charpoly := by
  rw [twistedNorm_twistedConj_periodic σ j h hper δ, charpoly_glConj]
/-- `σ`-twisted conjugation by `h ∈ U(τ, J)` preserves `HasUnitarySimilitude τ J · ν`. -/
theorem hasUnitarySimilitude_twistedConj {R : Type*} [CommRing R] {n : ℕ} {τ σ : R →+* R}
    (hτσ : ∀ x : R, τ (σ x) = σ (τ x)) {J : Matrix (Fin n) (Fin n) R} (hJσ : J.map σ = J)
    (h : Matrix.GeneralLinearGroup (Fin n) R) (hh : HasUnitarySimilitude τ J h.1 1)
    {δ : Matrix (Fin n) (Fin n) R} {ν : R} (hδ : HasUnitarySimilitude τ J δ ν) :
    HasUnitarySimilitude τ J (twistedConj σ h δ) ν := by
  have hinv := hasUnitarySimilitude_unit_inv τ J h hh
  have hσh : HasUnitarySimilitude τ J (h.1.map σ) 1 := by
    simpa [iterFrobMatrix, map_one] using hasUnitarySimilitude_iterFrobMatrix hτσ hJσ hh 1
  simpa only [twistedConj, one_mul, mul_one] using
    hasUnitarySimilitude_mul τ J (hasUnitarySimilitude_mul τ J hinv hδ) hσh
/-- A matrix Kottwitz triple `(γ₀, γ, δ, j)` of rank `n` with components in `GL_n(E)`. -/
@[ext] structure KottwitzTriple (E : Type*) [CommRing E] (n : ℕ) where
  /-- Rational element `γ₀ ∈ GL_n(E)`. -/ gamma0 : Matrix.GeneralLinearGroup (Fin n) E
  /-- Away element `γ ∈ GL_n(E)`. -/ awayElem : Matrix.GeneralLinearGroup (Fin n) E
  /-- Split Frobenius element `δ ∈ GL_n(E)`. -/ frobElem : Matrix.GeneralLinearGroup (Fin n) E
  /-- Frobenius norm iteration exponent `j`. -/ frobeniusStep : ℕ
/-- Canonical `Inhabited` basepoint for `KottwitzTriple E n` using `signatureUnit E n`. -/
scoped instance instInhabitedKottwitzTriple {E : Type*} [CommRing E] {n : ℕ} :
    Inhabited (KottwitzTriple E n) := ⟨⟨signatureUnit E n, signatureUnit E n, signatureUnit E n, 1⟩⟩
/-- Local `σ`-twisted norm matrix `Nm_j^σ(δ)` attached to a Kottwitz triple `T`. -/
@[expose] def normElement {E : Type*} [CommRing E] {n : ℕ} (σ : E →+* E)
    (T : KottwitzTriple E n) : Matrix (Fin n) (Fin n) E :=
  twistedNorm σ T.frobeniusStep T.frobElem.1
/-- Norm-matching: semisimplicity, `HasUnitarySimilitude`, and `charpoly` match. -/
@[expose] def IsNormMatched {E : Type*} [CommRing E] {n : ℕ} (τ σ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) (μ : E) (T : KottwitzTriple E n) : Prop :=
  IsSemisimpleMatrix T.gamma0.1 ∧ IsSemisimpleMatrix T.awayElem.1 ∧
    IsSemisimpleMatrix (normElement σ T) ∧ HasUnitarySimilitude τ J T.gamma0.1 μ ∧
    HasUnitarySimilitude τ J T.awayElem.1 μ ∧
    (∃ ν : E, HasUnitarySimilitude τ J T.frobElem.1 ν ∧
      twistedScalarNorm σ T.frobeniusStep ν = μ) ∧
    T.awayElem.1.charpoly = T.gamma0.1.charpoly ∧ (normElement σ T).charpoly = T.gamma0.1.charpoly
/-- Norm-matched Kottwitz triples have matching traces whenever `1 ≤ n`. -/
theorem trace_eq_of_isNormMatched {E : Type*} [CommRing E] {n : ℕ} (hn : 1 ≤ n)
    {τ σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {μ : E} {T : KottwitzTriple E n}
    (hT : IsNormMatched τ σ J μ T) :
    T.awayElem.1.trace = T.gamma0.1.trace ∧ (normElement σ T).trace = T.gamma0.1.trace := by
  rcases n with _ | m; · omega
  · exact ⟨by rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
        hT.2.2.2.2.2.2.1],
      by rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
        hT.2.2.2.2.2.2.2]⟩
/-- Norm-matched Kottwitz triples have matching determinants. -/
theorem det_eq_of_isNormMatched {E : Type*} [CommRing E] {n : ℕ}
    {τ σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {μ : E} {T : KottwitzTriple E n}
    (hT : IsNormMatched τ σ J μ T) :
    T.awayElem.1.det = T.gamma0.1.det ∧ (normElement σ T).det = T.gamma0.1.det :=
  ⟨by rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hT.2.2.2.2.2.2.1],
   by rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hT.2.2.2.2.2.2.2]⟩
/-- Norm-matched `normElement σ T` has unitary similitude factor `μ`. -/
theorem hasUnitarySimilitude_normElement_of_isNormMatched {E : Type*} [CommRing E] {n : ℕ}
    {τ σ : E →+* E} (hτσ : ∀ x : E, τ (σ x) = σ (τ x)) {J : Matrix (Fin n) (Fin n) E}
    (hJσ : J.map σ = J) {μ : E} {T : KottwitzTriple E n} (hT : IsNormMatched τ σ J μ T) :
    HasUnitarySimilitude τ J (normElement σ T) μ := by
  rcases hT.2.2.2.2.2.1 with ⟨ν, hν, hnorm⟩
  rw [← hnorm]; exact hasUnitarySimilitude_twistedNorm hτσ hJσ hν T.frobeniusStep
/-- Local-global obstruction homomorphisms `GL_n(E) →* Multiplicative (Fin n → ZMod 2)`. -/
structure KottwitzObstructionHom (E : Type*) [CommRing E] (σ : E →+* E) (n : ℕ) where
  /-- Away-from-`p` character. -/
  charAway : Matrix.GeneralLinearGroup (Fin n) E →* Multiplicative (Fin n → ZMod 2)
  /-- Global away reference character. -/
  refAway : Matrix.GeneralLinearGroup (Fin n) E →* Multiplicative (Fin n → ZMod 2)
  /-- Split-place character. -/
  charAtP : Matrix.GeneralLinearGroup (Fin n) E →* Multiplicative (Fin n → ZMod 2)
  /-- Frobenius invariance under `GL_n(σ)`. -/
  charAtP_sigma : ∀ h : Matrix.GeneralLinearGroup (Fin n) E,
    charAtP (Matrix.GeneralLinearGroup.map σ h) = charAtP h
  /-- Global at-`p` reference character. -/
  refAtP : Matrix.GeneralLinearGroup (Fin n) E →* Multiplicative (Fin n → ZMod 2)
  /-- Archimedean character. -/
  charInfty : Matrix.GeneralLinearGroup (Fin n) E →* Multiplicative (Fin n → ZMod 2)
  /-- Archimedean cocharacter shift in `(ZMod 2)^n`. -/ shiftInfty : Fin n → ZMod 2
/-- Kottwitz obstruction invariant `α(γ₀, γ, δ) ∈ (ZMod 2)^n`. -/
@[expose] def kottwitzInvariant {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    (obs : KottwitzObstructionHom E σ n) (T : KottwitzTriple E n) : Fin n → ZMod 2 :=
  (Multiplicative.toAdd (obs.charAway T.awayElem) -
      Multiplicative.toAdd (obs.refAway T.gamma0)) +
    (Multiplicative.toAdd (obs.charAtP T.frobElem) -
      Multiplicative.toAdd (obs.refAtP T.gamma0)) +
    (Multiplicative.toAdd (obs.charInfty T.gamma0) + obs.shiftInfty)
/-- Vanishing predicate `α(γ₀, γ, δ) = 0` for a Kottwitz triple relative to `obs`. -/
@[expose] def IsKottwitzVanishing {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    (obs : KottwitzObstructionHom E σ n) (T : KottwitzTriple E n) : Prop :=
  ∀ i : Fin n, kottwitzInvariant obs T i = 0
/-- Simultaneous `GL_n(E)` conjugation of `γ` by `g` and `σ`-twisted conjugation of `δ` by `h`. -/
@[expose] def conjugateKottwitzTriple {E : Type*} [CommRing E] {n : ℕ} (σ : E →+* E)
    (g h : Matrix.GeneralLinearGroup (Fin n) E) (T : KottwitzTriple E n) : KottwitzTriple E n where
  gamma0 := T.gamma0; awayElem := g⁻¹ * T.awayElem * g
  frobElem := h⁻¹ * T.frobElem * Matrix.GeneralLinearGroup.map σ h
  frobeniusStep := T.frobeniusStep
/-- Coercion of `(conjugateKottwitzTriple σ g h T).frobElem` is `twistedConj σ h T.frobElem.1`. -/
theorem coe_frobElem_conjugateKottwitzTriple {E : Type*} [CommRing E] {n : ℕ} (σ : E →+* E)
    (g h : Matrix.GeneralLinearGroup (Fin n) E) (T : KottwitzTriple E n) :
    (conjugateKottwitzTriple σ g h T).frobElem.1 = twistedConj σ h T.frobElem.1 := rfl
/-- Conjugation and `σ`-twisted conjugation preserve `kottwitzInvariant obs T`. -/
theorem kottwitzInvariant_conjugateTriple {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    (obs : KottwitzObstructionHom E σ n) (g h : Matrix.GeneralLinearGroup (Fin n) E)
    (T : KottwitzTriple E n) :
    kottwitzInvariant obs (conjugateKottwitzTriple σ g h T) = kottwitzInvariant obs T := by
  have haw : obs.charAway (g⁻¹ * T.awayElem * g) = obs.charAway T.awayElem := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have hfr : obs.charAtP (h⁻¹ * T.frobElem * Matrix.GeneralLinearGroup.map σ h) =
      obs.charAtP T.frobElem := by
    rw [map_mul, map_mul, map_inv, obs.charAtP_sigma h, mul_right_comm, inv_mul_cancel, one_mul]
  unfold kottwitzInvariant conjugateKottwitzTriple; dsimp only; rw [haw, hfr]
/-- Unitary conjugation and `j`-periodic `σ`-twisted conjugation preserve `IsNormMatched`. -/
theorem isNormMatched_conjugateTriple {E : Type*} [CommRing E] {n : ℕ} {τ σ : E →+* E}
    (hτσ : ∀ x : E, τ (σ x) = σ (τ x)) {J : Matrix (Fin n) (Fin n) E} (hJσ : J.map σ = J)
    {μ : E} (g h : Matrix.GeneralLinearGroup (Fin n) E)
    (hg : HasUnitarySimilitude τ J g.1 1) (hh : HasUnitarySimilitude τ J h.1 1)
    {T : KottwitzTriple E n} (hper : iterFrobMatrix σ T.frobeniusStep h.1 = h.1)
    (hT : IsNormMatched τ σ J μ T) :
    IsNormMatched τ σ J μ (conjugateKottwitzTriple σ g h T) := by
  rcases hT with ⟨hss0, hssAw, hssNm, hsim0, hsimAw, ⟨ν, hsimFr, hsc⟩, hcpAw, hcpNm⟩
  have hnm_eq : normElement σ (conjugateKottwitzTriple σ g h T) =
      h⁻¹.1 * normElement σ T * h.1 := by
    unfold normElement; rw [coe_frobElem_conjugateKottwitzTriple]
    exact twistedNorm_twistedConj_periodic σ T.frobeniusStep h hper T.frobElem.1
  refine ⟨hss0, (isSemisimpleMatrix_glConj g T.awayElem.1).mpr hssAw,
    by rw [hnm_eq]; exact (isSemisimpleMatrix_glConj h (normElement σ T)).mpr hssNm, hsim0,
    hasUnitarySimilitude_unitaryConj τ J g hg hsimAw,
    ⟨ν, by rw [coe_frobElem_conjugateKottwitzTriple]
           exact hasUnitarySimilitude_twistedConj hτσ hJσ h hh hsimFr, hsc⟩,
    by dsimp [conjugateKottwitzTriple]; rw [charpoly_glConj, hcpAw],
    by rw [hnm_eq, charpoly_glConj, hcpNm]; rfl⟩
/-- Full admissibility of a Kottwitz triple `(γ₀, γ, δ, j)` relative to `(τ, σ, J, μ, obs)`. -/
@[expose] def IsAdmissibleTriple {E : Type*} [CommRing E] {n : ℕ} (τ σ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) (μ : E) (obs : KottwitzObstructionHom E σ n)
    (T : KottwitzTriple E n) : Prop := IsNormMatched τ σ J μ T ∧ IsKottwitzVanishing obs T

/-! ### 3. Filtered Orbital Trace Sums and Similitude Twists -/
/-- Monomial character weight exponents `(r, k, m)` for `μ^r * (Tr γ₀)^k * (det γ₀)^m`. -/
@[ext] structure SheafWeight where
  /-- Exponent `r` of the central similitude scalar `μ^r`. -/ similitudeExp : ℕ
  /-- Exponent `k` of the matrix trace `(Tr γ₀)^k`. -/ traceExp : ℕ
  /-- Exponent `m` of the determinant `(det γ₀)^m`. -/ detExp : ℕ
/-- Canonical `Inhabited` basepoint for `SheafWeight`. -/
scoped instance instInhabitedSheafWeight : Inhabited SheafWeight := ⟨⟨1, 1, 0⟩⟩
/-- Twist of a `SheafWeight` by `s` powers of the similitude scalar. -/
@[expose] def twistSheafWeight (s : ℕ) (W : SheafWeight) : SheafWeight :=
  ⟨W.similitudeExp + s, W.traceExp, W.detExp⟩
/-- Complex character monomial `ιE(μ)^r * ιE(Tr γ₀)^k * ιE(det γ₀)^m`. -/
@[expose] def coeffTrace {E : Type*} [CommRing E] {n : ℕ} (ιE : E →+* ℂ) (W : SheafWeight)
    (μ : E) (γ₀ : Matrix (Fin n) (Fin n) E) : ℂ :=
  (ιE μ) ^ W.similitudeExp * (ιE γ₀.trace) ^ W.traceExp * (ιE γ₀.det) ^ W.detExp
/-- `coeffTrace` is invariant under `GL_n(E)` conjugation of `γ₀`. -/
theorem coeffTrace_glConj {E : Type*} [CommRing E] {n : ℕ} (ιE : E →+* ℂ) (W : SheafWeight)
    (μ : E) (g : Matrix.GeneralLinearGroup (Fin n) E) (γ₀ : Matrix (Fin n) (Fin n) E) :
    coeffTrace ιE W μ (g⁻¹.1 * γ₀ * g.1) = coeffTrace ιE W μ γ₀ := by
  have htr : (g⁻¹.1 * γ₀ * g.1).trace = γ₀.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.mul_inv, one_mul]
  have hdet : (g⁻¹.1 * γ₀ * g.1).det = γ₀.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (g⁻¹.1).det γ₀.det, mul_assoc, ← Matrix.det_mul,
      g.inv_mul, Matrix.det_one, mul_one]
  unfold coeffTrace; rw [htr, hdet]
/-- Similitude twist `twistSheafWeight s W` multiplies `coeffTrace` by `ιE(μ)^s`. -/
theorem coeffTrace_twistSheafWeight {E : Type*} [CommRing E] {n : ℕ} (ιE : E →+* ℂ)
    (s : ℕ) (W : SheafWeight) (μ : E) (γ₀ : Matrix (Fin n) (Fin n) E) :
    coeffTrace ιE (twistSheafWeight s W) μ γ₀ = (ιE μ) ^ s * coeffTrace ιE W μ γ₀ := by
  unfold coeffTrace twistSheafWeight; rw [pow_add]; ring
/-- Orbital trace entry pairing a `KottwitzTriple E n` with scalar factors `c`, `O`, and `TO`. -/
@[ext] structure KottwitzOrbitalEntry (E : Type*) [CommRing E] (n : ℕ) where
  /-- Underlying Kottwitz triple `(γ₀, γ, δ, j)`. -/ triple : KottwitzTriple E n
  /-- Volume weight factor `c ∈ ℂ`. -/ volumeFactor : ℂ
  /-- Away-from-`p` orbital weight `O ∈ ℂ`. -/ awayOrbital : ℂ
  /-- Twisted orbital weight `TO ∈ ℂ`. -/ twistedOrbital : ℂ
/-- Canonical `Inhabited` basepoint for `KottwitzOrbitalEntry E n`. -/
scoped instance instInhabitedKottwitzOrbitalEntry {E : Type*} [CommRing E] {n : ℕ} :
    Inhabited (KottwitzOrbitalEntry E n) := ⟨⟨default, 1, 1, 1⟩⟩
/-- Unfiltered orbital product `c * O * TO * coeffTrace ιE W μ γ₀.1`. -/
@[expose] def rawOrbitalTerm {E : Type*} [CommRing E] {n : ℕ} (ιE : E →+* ℂ) (W : SheafWeight)
    (μ : E) (e : KottwitzOrbitalEntry E n) : ℂ :=
  e.volumeFactor * e.awayOrbital * e.twistedOrbital * coeffTrace ιE W μ e.triple.gamma0.1
/-- Filtered summand keeping `rawOrbitalTerm` iff `kottwitzInvariant obs e.triple = 0`. -/
@[expose] def kottwitzSummand {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight) (μ : E)
    (e : KottwitzOrbitalEntry E n) : ℂ :=
  if ∀ i : Fin n, kottwitzInvariant obs e.triple i = 0 then rawOrbitalTerm ιE W μ e else 0
/-- Evaluation of `kottwitzSummand` when `IsKottwitzVanishing obs e.triple`. -/
@[scoped simp] theorem kottwitzSummand_of_vanishing {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight) (μ : E)
    (e : KottwitzOrbitalEntry E n) (hvan : IsKottwitzVanishing obs e.triple) :
    kottwitzSummand obs ιE W μ e = rawOrbitalTerm ιE W μ e := by
  unfold kottwitzSummand; split_ifs <;> [rfl; contradiction]
/-- Vanishing of `kottwitzSummand` when `¬ IsKottwitzVanishing obs e.triple`. -/
@[scoped simp] theorem kottwitzSummand_of_not_vanishing {E : Type*} [CommRing E] {σ : E →+* E}
    {n : ℕ} (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight) (μ : E)
    (e : KottwitzOrbitalEntry E n) (hnot : ¬ IsKottwitzVanishing obs e.triple) :
    kottwitzSummand obs ιE W μ e = 0 := by
  unfold kottwitzSummand; split_ifs <;> [contradiction; rfl]
/-- Filtered orbital trace sum over an indexed finite family `S`. -/
@[expose] def lefschetzTrace {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ} {ι : Type*}
    (S : Finset ι) (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight)
    (μ : E) (triples : ι → KottwitzTriple E n) (vol tw heckeOrb : ι → ℂ) : ℂ :=
  ∑ x ∈ S, kottwitzSummand obs ιE W μ ⟨triples x, vol x, heckeOrb x, tw x⟩
/-- Linearity of `lefschetzTrace` in the away-from-`p` orbital weight function. -/
theorem lefschetzTrace_hecke_linear {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ} {ι : Type*}
    (S : Finset ι) (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight)
    (μ : E) (triples : ι → KottwitzTriple E n) (vol tw f₁ f₂ : ι → ℂ) (a b : ℂ) :
    lefschetzTrace S obs ιE W μ triples vol tw (fun x => a * f₁ x + b * f₂ x) =
      a * lefschetzTrace S obs ιE W μ triples vol tw f₁ +
        b * lefschetzTrace S obs ιE W μ triples vol tw f₂ := by
  unfold lefschetzTrace; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold kottwitzSummand rawOrbitalTerm; split_ifs <;> ring
/-- The `ℂ`-linear map taking an orbital weight function `f : ι → ℂ` to `lefschetzTrace`. -/
@[expose] def lefschetzHeckeMap {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ} {ι : Type*}
    (S : Finset ι) (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight)
    (μ : E) (triples : ι → KottwitzTriple E n) (vol tw : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun f := lefschetzTrace S obs ιE W μ triples vol tw f
  map_add' f₁ f₂ := by
    change lefschetzTrace S obs ιE W μ triples vol tw (fun x => f₁ x + f₂ x) =
      lefschetzTrace S obs ιE W μ triples vol tw f₁ +
        lefschetzTrace S obs ιE W μ triples vol tw f₂
    simpa only [one_mul] using lefschetzTrace_hecke_linear S obs ιE W μ triples vol tw f₁ f₂ 1 1
  map_smul' a f := by
    change lefschetzTrace S obs ιE W μ triples vol tw (fun x => a * f x) =
      a * lefschetzTrace S obs ιE W μ triples vol tw f
    simpa only [zero_mul, add_zero] using
      lefschetzTrace_hecke_linear S obs ιE W μ triples vol tw f f a 0
/-- Central similitude twist scaling of `lefschetzTrace` by `q_w^{j s}` when `μ = q_w^j`. -/
theorem lefschetzTrace_twist_scaling {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ} {ι : Type*}
    (S : Finset ι) (P : SplitUnitaryPel) (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ)
    (s : ℕ) (W : SheafWeight) (triples : ι → KottwitzTriple E n) (vol tw heckeOrb : ι → ℂ) :
    lefschetzTrace S obs ιE (twistSheafWeight s W) (frobeniusPowerCard P : E) triples vol tw
        heckeOrb =
      (residueCard P : ℂ) ^ (P.frobeniusStep * s) *
        lefschetzTrace S obs ιE W (frobeniusPowerCard P : E) triples vol tw heckeOrb := by
  unfold lefschetzTrace; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; unfold kottwitzSummand rawOrbitalTerm; split_ifs
  · rw [coeffTrace_twistSheafWeight]; unfold frobeniusPowerCard
    rw [map_natCast, Nat.cast_pow, ← pow_mul]; ring
  · ring
/-- Guarded division of `s`-twisted `lefschetzTrace` by `q_w^{j s}` for good split `P`. -/
theorem lefschetzTrace_twist_div_recover {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    {ι : Type*} (S : Finset ι) {P : SplitUnitaryPel} (hP : IsGoodSplitPel P)
    (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (s : ℕ) (W : SheafWeight)
    (triples : ι → KottwitzTriple E n) (vol tw heckeOrb : ι → ℂ) :
    lefschetzTrace S obs ιE (twistSheafWeight s W) (frobeniusPowerCard P : E) triples vol tw
          heckeOrb / ((residueCard P : ℂ) ^ (P.frobeniusStep * s)) =
      lefschetzTrace S obs ιE W (frobeniusPowerCard P : E) triples vol tw heckeOrb := by
  have hq2 := (two_le_residueCard hP).1
  rw [lefschetzTrace_twist_scaling,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))]

/-! ### 4. Endoscopic Rank Pairs, Character Orthogonality, and Fourier Stabilization -/
/-- Elliptic endoscopic unitary rank pair `(n₁, n₂)` representing `U(n₁) × U(n₂)`. -/
@[ext] structure EndoscopicPair where
  /-- First factor rank `n₁`. -/ leftRank : ℕ
  /-- Second factor rank `n₂`. -/ rightRank : ℕ
/-- Canonical `Inhabited` basepoint for `EndoscopicPair` (`(2, 0)`). -/
scoped instance instInhabitedEndoscopicPair : Inhabited EndoscopicPair := ⟨⟨2, 0⟩⟩
/-- Total rank `n₁ + n₂` of an endoscopic pair `(n₁, n₂)`. -/
@[expose] def totalEndoscopicRank (H : EndoscopicPair) : ℕ := H.leftRank + H.rightRank
/-- Elliptic endoscopic condition for rank `n`: principal `(n, 0)` or proper `1 ≤ n₁, n₂`. -/
@[expose] def IsEllipticEndoscopic (n : ℕ) (H : EndoscopicPair) : Prop :=
  2 ≤ n ∧ totalEndoscopicRank H = n ∧
    ((H.leftRank = n ∧ H.rightRank = 0) ∨ (1 ≤ H.leftRank ∧ 1 ≤ H.rightRank))
/-- Rational Kottwitz endoscopic constant `ι(G, H) ∈ {1, 1/2, 1/4}` for elliptic `(n₁, n₂)`. -/
@[expose] def endoscopicConstant (H : EndoscopicPair) : ℚ :=
  if H.leftRank = 0 then 0 else if H.rightRank = 0 then 1
  else if H.leftRank = H.rightRank then 1 / 4 else 1 / 2
/-- Elliptic endoscopic pairs satisfy `0 < ι(G, H) ≤ 1` and `ι(G, H) ≠ 0` in `ℂ`. -/
theorem endoscopicConstant_pos_of_elliptic {n : ℕ} {H : EndoscopicPair}
    (hH : IsEllipticEndoscopic n H) :
    0 < endoscopicConstant H ∧ (endoscopicConstant H : ℝ) ≤ 1 ∧
      (endoscopicConstant H : ℂ) ≠ 0 := by
  have hpos_le : 0 < endoscopicConstant H ∧ endoscopicConstant H ≤ 1 := by
    rcases hH with ⟨_, _, ⟨hl, hr⟩ | ⟨hl1, hr1⟩⟩ <;> unfold endoscopicConstant
    · simp only [show H.leftRank ≠ 0 by omega, hr, ↓reduceIte]; norm_num
    · simp only [show H.leftRank ≠ 0 by omega, show H.rightRank ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> norm_num
  exact ⟨hpos_le.1, by exact_mod_cast hpos_le.2, by exact_mod_cast hpos_le.1.ne'⟩
/-- Rank-normalized endoscopic weight `ι(G, H) / (n₁ + n₂) ∈ ℚ`. -/
@[expose] def rankNormalizedIota (H : EndoscopicPair) : ℚ :=
  endoscopicConstant H / (totalEndoscopicRank H : ℚ)
/-- Guarded cancellation `rankNormalizedIota H * n = ι(G, H)` and `(n : ℂ) ≠ 0` for `n ≥ 2`. -/
theorem rankNormalizedIota_mul_rank {n : ℕ} {H : EndoscopicPair} (hH : IsEllipticEndoscopic n H) :
    (n : ℚ) ≠ 0 ∧ (n : ℂ) ≠ 0 ∧ rankNormalizedIota H * (n : ℚ) = endoscopicConstant H := by
  rcases hH with ⟨hn2, htot, _⟩; have hq_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rankNormalizedIota; rw [htot]
  exact ⟨hq_ne, Nat.cast_ne_zero.mpr (by omega), div_mul_cancel₀ _ hq_ne⟩
/-- Partition sign character `κ_H : Fin n → ZMod 2` for `(n₁, n₂)`. -/
@[expose] def partitionKappa (n : ℕ) (H : EndoscopicPair) (i : Fin n) : ZMod 2 :=
  if i.1 < H.leftRank then 0 else 1
/-- Multiplicative sign character `z ↦ (-1)^{z.val} ∈ {±1} ⊂ ℂ` on `ZMod 2`. -/
@[expose] def zmodTwoSign (z : ZMod 2) : ℂ := (-1 : ℂ) ^ z.val
/-- Group homomorphism law `zmodTwoSign (x + y) = zmodTwoSign x * zmodTwoSign y`. -/
theorem zmodTwoSign_add (x y : ZMod 2) : zmodTwoSign (x + y) = zmodTwoSign x * zmodTwoSign y := by
  simp only [zmodTwoSign, ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]
/-- Involutive property `zmodTwoSign z * zmodTwoSign z = 1`. -/
@[scoped simp] theorem zmodTwoSign_mul_self (z : ZMod 2) : zmodTwoSign z * zmodTwoSign z = 1 := by
  rw [← zmodTwoSign_add, CharTwo.add_self_eq_zero z]; simp [zmodTwoSign]
/-- Archimedean unit-circle norm `‖zmodTwoSign z‖ = 1` in `ℝ`. -/
theorem norm_zmodTwoSign (z : ZMod 2) : ‖zmodTwoSign z‖ = (1 : ℝ) := by
  unfold zmodTwoSign; rw [norm_pow, norm_neg, norm_one, one_pow]
/-- Bilinear `ZMod 2` dot pairing `∑ i, κ i * α i` on `(ZMod 2)^n`. -/
@[expose] def kappaDot {n : ℕ} (κ α : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, κ i * α i
/-- Endoscopic Kottwitz character pairing `⟨κ, α⟩ = (-1)^{∑ κ_i α_i} ∈ {±1} ⊂ ℂ`. -/
@[expose] def kottwitzPairing {n : ℕ} (κ α : Fin n → ZMod 2) : ℂ := zmodTwoSign (kappaDot κ α)
/-- Pairing with the trivial Kottwitz invariant `α = 0` evaluates to `1`. -/
@[scoped simp] theorem kottwitzPairing_zero_right {n : ℕ} (κ : Fin n → ZMod 2) :
    kottwitzPairing κ 0 = 1 := by simp [kottwitzPairing, kappaDot, zmodTwoSign]
/-- Pairing with the principal endoscopic character `κ = 0` evaluates to `1`. -/
@[scoped simp] theorem kottwitzPairing_zero_left {n : ℕ} (α : Fin n → ZMod 2) :
    kottwitzPairing 0 α = 1 := by simp [kottwitzPairing, kappaDot, zmodTwoSign]
/-- Symmetry of the Kottwitz pairing: `⟨κ, α⟩ = ⟨α, κ⟩`. -/
theorem kottwitzPairing_comm {n : ℕ} (κ α : Fin n → ZMod 2) :
    kottwitzPairing κ α = kottwitzPairing α κ := by
  unfold kottwitzPairing kappaDot
  exact congrArg zmodTwoSign (Finset.sum_congr rfl fun i _ => mul_comm (κ i) (α i))
/-- Additivity in `κ` becomes multiplication in `ℂ`: `⟨κ₁ + κ₂, α⟩ = ⟨κ₁, α⟩ * ⟨κ₂, α⟩`. -/
theorem kottwitzPairing_add_left {n : ℕ} (κ₁ κ₂ α : Fin n → ZMod 2) :
    kottwitzPairing (κ₁ + κ₂) α = kottwitzPairing κ₁ α * kottwitzPairing κ₂ α := by
  unfold kottwitzPairing kappaDot; rw [← zmodTwoSign_add, ← Finset.sum_add_distrib]
  exact congrArg zmodTwoSign (Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, add_mul])
/-- Every endoscopic Kottwitz pairing value has complex norm `1` in `ℝ`. -/
theorem norm_kottwitzPairing {n : ℕ} (κ α : Fin n → ZMod 2) : ‖kottwitzPairing κ α‖ = (1 : ℝ) :=
  norm_zmodTwoSign (kappaDot κ α)
private theorem zmod_two_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z <;> [exact absurd rfl hz; rfl]
/-- Summing `⟨κ, α⟩` over all `κ ∈ (ZMod 2)^n` when `α = 0` yields `2^n`. -/
theorem sum_kottwitzPairing_of_zero {n : ℕ} {α : Fin n → ZMod 2} (hα : ∀ i : Fin n, α i = 0) :
    (∑ κ : Fin n → ZMod 2, kottwitzPairing κ α) = (2 : ℂ) ^ n := by
  have hzero : α = 0 := funext hα; have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    simp [ZMod.card]
  rw [hzero]; simp [hcard]
/-- Character orthogonality on `(ZMod 2)^n`: whenever `α ≠ 0`, `∑_κ ⟨κ, α⟩ = 0`. -/
theorem sum_kottwitzPairing_of_ne_zero {n : ℕ} {α : Fin n → ZMod 2}
    (hα : ∃ i : Fin n, α i ≠ 0) : (∑ κ : Fin n → ZMod 2, kottwitzPairing κ α) = 0 := by
  rcases hα with ⟨i₀, hi₀⟩; let e₀ : Fin n → ZMod 2 := fun j => if j = i₀ then 1 else 0
  have he₀ : kottwitzPairing e₀ α = -1 := by
    unfold kottwitzPairing kappaDot
    have hsingle : (∑ i : Fin n, e₀ i * α i) = α i₀ := by simp [e₀]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hsingle, zmod_two_eq_one_of_ne_zero hi₀]; simp [zmodTwoSign, hv1]
  have hneg : (∑ κ : Fin n → ZMod 2, kottwitzPairing κ α) =
      -(∑ κ : Fin n → ZMod 2, kottwitzPairing κ α) := by
    nth_rw 1 [(Equiv.sum_comp (Equiv.addRight e₀) (fun κ => kottwitzPairing κ α)).symm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun κ _ => ?_
    change kottwitzPairing (κ + e₀) α = -kottwitzPairing κ α
    rw [kottwitzPairing_add_left, he₀]; ring
  linear_combination hneg / 2
/-- The `κ`-orbital sum `∑_{x ∈ S} ⟨κ, α(obs, T_x)⟩ c_x O_x TO_x`. -/
@[expose] def kappaOrbitalSum {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ} {ι : Type*}
    (S : Finset ι) (obs : KottwitzObstructionHom E σ n)
    (entries : ι → KottwitzOrbitalEntry E n) (κ : Fin n → ZMod 2) : ℂ :=
  ∑ x ∈ S, kottwitzPairing κ (kottwitzInvariant obs (entries x).triple) *
    (entries x).volumeFactor * (entries x).awayOrbital * (entries x).twistedOrbital
/-- Uniform archimedean triangle-inequality bound on `kappaOrbitalSum` in `ℝ`. -/
theorem norm_kappaOrbitalSum_le {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ} {ι : Type*}
    (S : Finset ι) (obs : KottwitzObstructionHom E σ n)
    (entries : ι → KottwitzOrbitalEntry E n) (κ : Fin n → ZMod 2) :
    ‖kappaOrbitalSum S obs entries κ‖ ≤
      ∑ x ∈ S, ‖(entries x).volumeFactor * (entries x).awayOrbital *
        (entries x).twistedOrbital‖ := by
  refine (norm_sum_le S _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [mul_assoc, mul_assoc, norm_mul, norm_kottwitzPairing, one_mul, ← mul_assoc]
/-- Kottwitz Fourier inversion over `κ ∈ (ZMod 2)^n` isolating the `α = 0` summands. -/
theorem fourier_inversion_kottwitz_sum {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    {ι : Type*} (S : Finset ι) (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ)
    (W : SheafWeight) (μ : E) (γ₀ : Matrix (Fin n) (Fin n) E)
    (entries : ι → KottwitzOrbitalEntry E n)
    (hγ₀ : ∀ x ∈ S, (entries x).triple.gamma0.1 = γ₀) :
    ((2 : ℂ) ^ n)⁻¹ *
        (∑ κ : Fin n → ZMod 2, kappaOrbitalSum S obs entries κ * coeffTrace ιE W μ γ₀) =
      ∑ x ∈ S, kottwitzSummand obs ιE W μ (entries x) := by
  have hcomm :
      (∑ κ : Fin n → ZMod 2, kappaOrbitalSum S obs entries κ * coeffTrace ιE W μ γ₀) =
        ∑ x ∈ S, (∑ κ : Fin n → ZMod 2,
            kottwitzPairing κ (kottwitzInvariant obs (entries x).triple)) *
          rawOrbitalTerm ιE W μ (entries x) := by
    calc (∑ κ : Fin n → ZMod 2, kappaOrbitalSum S obs entries κ * coeffTrace ιE W μ γ₀)
          = ∑ κ : Fin n → ZMod 2, ∑ x ∈ S,
              kottwitzPairing κ (kottwitzInvariant obs (entries x).triple) *
                rawOrbitalTerm ιE W μ (entries x) :=
            Finset.sum_congr rfl fun κ _ => by
              rw [kappaOrbitalSum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x hx => by unfold rawOrbitalTerm; rw [hγ₀ x hx]; ring
      _ = ∑ x ∈ S, (∑ κ : Fin n → ZMod 2,
              kottwitzPairing κ (kottwitzInvariant obs (entries x).triple)) *
            rawOrbitalTerm ιE W μ (entries x) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  rw [hcomm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold kottwitzSummand; split_ifs with hvan
  · rw [sum_kottwitzPairing_of_zero hvan, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]
  · rw [sum_kottwitzPairing_of_ne_zero (not_forall.mp hvan), zero_mul, mul_zero]
/-- Stabilized trace term carrying `pair`, `kappa`, `Δ`, and `SO`. -/
@[ext] structure StabilizedTraceTerm (n : ℕ) where
  /-- Elliptic endoscopic unitary rank pair `(n₁, n₂)`. -/ pair : EndoscopicPair
  /-- Endoscopic character `κ ∈ (ZMod 2)^n`. -/ kappa : Fin n → ZMod 2
  /-- Scalar transfer factor `Δ ∈ ℂ`. -/ transferFactor : ℂ
  /-- Scalar stable orbital weight `SO ∈ ℂ`. -/ stableOrbital : ℂ
/-- Canonical `Inhabited` basepoint for `StabilizedTraceTerm n`. -/
scoped instance instInhabitedStabilizedTraceTerm {n : ℕ} : Inhabited (StabilizedTraceTerm n) :=
  ⟨⟨⟨2, 0⟩, fun i : Fin n => (i.1 : ZMod 2), 1, 1⟩⟩
/-- Transferred endoscopic product `Δ * SO`. -/
@[expose] def endoscopicStableProduct {n : ℕ} (T : StabilizedTraceTerm n) : ℂ :=
  T.transferFactor * T.stableOrbital
/-- Kottwitz-constant weighted stable term `ι(G, H) * SO`. -/
@[expose] def weightedStableTerm {n : ℕ} (T : StabilizedTraceTerm n) : ℂ :=
  (endoscopicConstant T.pair : ℂ) * T.stableOrbital
/-- Transfer matching equating `kappaOrbitalSum` with `Δ * SO` for all `κ`. -/
@[expose] def IsOrbitalTransferMatched {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    {ι : Type*} (S : Finset ι) (obs : KottwitzObstructionHom E σ n)
    (entries : ι → KottwitzOrbitalEntry E n)
    (transferMap : (Fin n → ZMod 2) → StabilizedTraceTerm n) : Prop :=
  ∀ κ : Fin n → ZMod 2,
    kappaOrbitalSum S obs entries κ = endoscopicStableProduct (transferMap κ)
/-- Single-class finite-sum stabilization under an explicit transfer matching hypothesis. -/
theorem stabilized_trace_single_orbit {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ} {ι : Type*}
    (S : Finset ι) (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight)
    (μ : E) (γ₀ : Matrix (Fin n) (Fin n) E) (entries : ι → KottwitzOrbitalEntry E n)
    (transferMap : (Fin n → ZMod 2) → StabilizedTraceTerm n)
    (hγ₀ : ∀ x ∈ S, (entries x).triple.gamma0.1 = γ₀)
    (htransfer : IsOrbitalTransferMatched S obs entries transferMap) :
    (∑ x ∈ S, kottwitzSummand obs ιE W μ (entries x)) =
      ((2 : ℂ) ^ n)⁻¹ * ∑ κ : Fin n → ZMod 2,
        endoscopicStableProduct (transferMap κ) * coeffTrace ιE W μ γ₀ := by
  rw [← fourier_inversion_kottwitz_sum S obs ιE W μ γ₀ entries hγ₀]
  exact congrArg (((2 : ℂ) ^ n)⁻¹ * ·) (Finset.sum_congr rfl fun κ _ => by rw [htransfer κ])
/-- Endoscopic trace distribution `ST_κ` normalized by `(2^n ι(G, H_κ))⁻¹`. -/
@[expose] noncomputable def endoscopicStableTrace {E : Type*} [CommRing E] {n : ℕ} {ω : Type*}
    (O_set : Finset ω) (ιE : E →+* ℂ) (W : SheafWeight) (μ : E)
    (gammaRep : ω → Matrix (Fin n) (Fin n) E) (endoPair : (Fin n → ZMod 2) → EndoscopicPair)
    (transferFam : ω → (Fin n → ZMod 2) → StabilizedTraceTerm n) (κ : Fin n → ZMod 2) : ℂ :=
  ((2 : ℂ) ^ n * (endoscopicConstant (endoPair κ) : ℂ))⁻¹ *
    ∑ o ∈ O_set, endoscopicStableProduct (transferFam o κ) * coeffTrace ιE W μ (gammaRep o)
/-- Stabilized endoscopic trace sum `∑_κ ι(G, H_κ) * ST_κ`. -/
@[expose] noncomputable def shinStabilizedTrace {E : Type*} [CommRing E] {n : ℕ} {ω : Type*}
    (O_set : Finset ω) (ιE : E →+* ℂ) (W : SheafWeight) (μ : E)
    (gammaRep : ω → Matrix (Fin n) (Fin n) E) (endoPair : (Fin n → ZMod 2) → EndoscopicPair)
    (transferFam : ω → (Fin n → ZMod 2) → StabilizedTraceTerm n) : ℂ :=
  ∑ κ : Fin n → ZMod 2, (endoscopicConstant (endoPair κ) : ℂ) *
    endoscopicStableTrace O_set ιE W μ gammaRep endoPair transferFam κ
/-- **Finite-Sum Stabilization Identity** (Shin 2011, §3.3): under elliptic `H_κ` and orbital
transfer matching, the filtered orbital trace sum equals `∑_κ ι(G, H_κ) * ST_κ`. -/
theorem shin_stabilized_lefschetz_trace {E : Type*} [CommRing E] {σ : E →+* E} {n : ℕ}
    {ω ι : Type*} (O_set : Finset ω) (S : ω → Finset ι)
    (obs : KottwitzObstructionHom E σ n) (ιE : E →+* ℂ) (W : SheafWeight) (μ : E)
    (gammaRep : ω → Matrix (Fin n) (Fin n) E) (entries : ω → ι → KottwitzOrbitalEntry E n)
    (endoPair : (Fin n → ZMod 2) → EndoscopicPair)
    (transferFam : ω → (Fin n → ZMod 2) → StabilizedTraceTerm n)
    (hEll : ∀ κ : Fin n → ZMod 2, IsEllipticEndoscopic n (endoPair κ))
    (hγ₀ : ∀ o ∈ O_set, ∀ x ∈ S o, (entries o x).triple.gamma0.1 = gammaRep o)
    (htransfer : ∀ o ∈ O_set, IsOrbitalTransferMatched (S o) obs (entries o) (transferFam o)) :
    (∑ o ∈ O_set, ∑ x ∈ S o, kottwitzSummand obs ιE W μ (entries o x)) =
      shinStabilizedTrace O_set ιE W μ gammaRep endoPair transferFam := by
  have hlhs : (∑ o ∈ O_set, ∑ x ∈ S o, kottwitzSummand obs ιE W μ (entries o x)) =
      ∑ o ∈ O_set, ((2 : ℂ) ^ n)⁻¹ * ∑ κ : Fin n → ZMod 2,
        endoscopicStableProduct (transferFam o κ) * coeffTrace ιE W μ (gammaRep o) :=
    Finset.sum_congr rfl fun o ho => stabilized_trace_single_orbit (S o) obs ιE W μ (gammaRep o)
      (entries o) (transferFam o) (hγ₀ o ho) (htransfer o ho)
  rw [hlhs, ← Finset.mul_sum, Finset.sum_comm]
  unfold shinStabilizedTrace endoscopicStableTrace; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hiota_ne := (endoscopicConstant_pos_of_elliptic (hEll κ)).2.2
  rw [mul_inv]; field_simp [hiota_ne]

/-! ### 5. Concrete Rank `n = 2, 3` Rational Realizations and Sharpness Theorems -/
private theorem fin2_mat_eq {A B : Matrix (Fin 2) (Fin 2) ℚ}
    (h : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]
private theorem fin3_mat_eq {A B : Matrix (Fin 3) (Fin 3) ℚ}
    (h : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧
         A 1 2 = B 1 2 ∧ A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]
private def mkSym2GL (a b d : ℚ) (hd : a ^ 2 - b ^ 2 = d) (hd0 : d ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  have hmul : Matrix.of ![![a, b], ![b, a]] * Matrix.of ![![a / d, -b / d], ![-b / d, a / d]] = 1 :=
    fin2_mat_eq (by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      subst hd; exact ⟨by field_simp; ring, by field_simp; ring,
        by field_simp; ring, by field_simp; ring⟩)
  ⟨Matrix.of ![![a, b], ![b, a]], Matrix.of ![![a / d, -b / d], ![-b / d, a / d]], hmul,
    by rw [← hmul]
       exact fin2_mat_eq (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; tauto)⟩
/-- Ground parameter datum at rank `n = 2`, split prime `p = 5`, `f = 1`, `j = 2`, `ℓ = 3`. -/
def pelRankTwoFive : SplitUnitaryPel := ⟨2, 5, 1, 2, 3⟩
/-- Ground parameter datum at rank `n = 3`, split prime `p = 13`, `f = 2`, `j = 1`, `ℓ = 7`. -/
def pelRankThreeThirteen : SplitUnitaryPel := ⟨3, 13, 2, 1, 7⟩
/-- Bad-prime parameter datum at rank `n = 2` where `ℓ = p = 5` violates `ℓ ≠ p`. -/
def badPrimePelFive : SplitUnitaryPel := ⟨2, 5, 1, 2, 5⟩
/-- Ground rank-`2` hyperbolic similitude element `[[13, 12], [12, 13]] ∈ GL₂(ℚ)` (`μ = 25`). -/
def gammaZeroRankTwoGL : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  mkSym2GL 13 12 25 (by norm_num) (by norm_num)
/-- Ground rank-`2` hyperbolic similitude matrix `[[13, 12], [12, 13]]`. -/
def gammaZeroRankTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![13, 12], ![12, 13]]
/-- Ground rank-`2` away representative `[[13, -12], [-12, 13]] ∈ GU(1, 1)(ℚ)` (`μ = 25`). -/
def awayRankTwoGL : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  (signatureUnit ℚ 2)⁻¹ * gammaZeroRankTwoGL * signatureUnit ℚ 2
/-- Ground rank-`2` positive-det Frobenius root `[[3, 2], [2, 3]] ∈ GU(1, 1)(ℚ)` (`ν = 5`). -/
def frobRankTwoMainGL : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  mkSym2GL 3 2 5 (by norm_num) (by norm_num)
/-- Ground rank-`2` negative-det Frobenius root `[[2, 3], [3, 2]] ∈ GU(1, 1)(ℚ)` (`ν = -5`). -/
def frobRankTwoTwinGL : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  mkSym2GL 2 3 (-5) (by norm_num) (by norm_num)
/-- Ground rank-`2` mismatched matrix `[[2, 1], [1, 2]] ∈ GL₂(ℚ)` (`det = 3`). -/
def frobRankTwoMismatchGL : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  mkSym2GL 2 1 3 (by norm_num) (by norm_num)
/-- Ground rank-`3` block-hyperbolic similitude element in `GU(1, 2)(ℚ)` (`μ = 169`). -/
def gammaZeroRankThreeGL : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  ⟨Matrix.of ![![85, 84, 0], ![84, 85, 0], ![0, 0, -13]],
    Matrix.of ![![85 / 169, -84 / 169, 0], ![-84 / 169, 85 / 169, 0], ![0, 0, -1 / 13]],
    fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three]),
    fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])⟩
/-- Ground rank-`3` block-hyperbolic similitude matrix. -/
def gammaZeroRankThree : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![85, 84, 0], ![84, 85, 0], ![0, 0, -13]]
private def swapLastTwoGL3 : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]], Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]],
    fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three]),
    fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])⟩
private theorem swapLastTwoGL3_unitary :
    HasUnitarySimilitude (RingHom.id ℚ) (signatureForm ℚ 3) swapLastTwoGL3.1 1 := by
  unfold HasUnitarySimilitude conjTransposeBy swapLastTwoGL3 signatureForm signatureDiag
  exact fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply])
/-- Ground rank-`3` away element conjugate to `gammaZeroRankThreeGL` by `swapLastTwoGL3`. -/
def awayRankThreeGL : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  swapLastTwoGL3⁻¹ * gammaZeroRankThreeGL * swapLastTwoGL3
/-- Ground rank-`3` Frobenius element conjugate to `gammaZeroRankThreeGL` by `signatureUnit ℚ 3`. -/
def frobRankThreeGL : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  (signatureUnit ℚ 3)⁻¹ * gammaZeroRankThreeGL * signatureUnit ℚ 3
/-- Determinant-sign homomorphism `GL_n(ℚ) →* Multiplicative (Fin n → ZMod 2)` with weight `k`. -/
def detNegSignHom (n : ℕ) (k : Fin n → ZMod 2) :
    Matrix.GeneralLinearGroup (Fin n) ℚ →* Multiplicative (Fin n → ZMod 2) where
  toFun g := Multiplicative.ofAdd (if g.1.det < 0 then k else 0)
  map_one' := by simp
  map_mul' a b := by
    change Multiplicative.ofAdd (if (a.1 * b.1).det < 0 then k else 0) =
      Multiplicative.ofAdd (if a.1.det < 0 then k else 0) *
        Multiplicative.ofAdd (if b.1.det < 0 then k else 0)
    rw [← ofAdd_add, Matrix.det_mul]
    have ha0 := ((Matrix.isUnit_iff_isUnit_det a.1).mp a.isUnit).ne_zero
    have hb0 := ((Matrix.isUnit_iff_isUnit_det b.1).mp b.isUnit).ne_zero
    rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
    · simp only [ha, hb, ↓reduceIte, not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le]
      rw [show k + k = 0 from funext fun i => CharTwo.add_self_eq_zero (k i)]
    · simp [ha, mul_neg_of_neg_of_pos ha hb, not_lt.mpr hb.le]
    · simp [hb, mul_neg_of_pos_of_neg ha hb, not_lt.mpr ha.le]
    · simp [not_lt.mpr ha.le, not_lt.mpr hb.le, not_lt.mpr (mul_pos ha hb).le]
/-- Determinant-sign obstruction datum over `ℚ` detecting `det(δ) < 0` with weight `k`. -/
def detSignObstructionDatum (n : ℕ) (k : Fin n → ZMod 2) :
    KottwitzObstructionHom ℚ (RingHom.id ℚ) n :=
  ⟨1, 1, detNegSignHom n k, fun _ => rfl, 1, 1, 0⟩
/-- Matched determinant-sign obstruction datum comparing `det(δ) < 0` against `det(γ₀) < 0`. -/
def matchedDetSignObstructionDatum (n : ℕ) (k : Fin n → ZMod 2) :
    KottwitzObstructionHom ℚ (RingHom.id ℚ) n :=
  ⟨1, 1, detNegSignHom n k, fun _ => rfl, detNegSignHom n k, 1, 0⟩
/-- Ground rank-`2` admissible Kottwitz triple at `p = 5`, `j = 2`, `μ = 25`. -/
def tripleRankTwoFive : KottwitzTriple ℚ 2 :=
  ⟨gammaZeroRankTwoGL, awayRankTwoGL, frobRankTwoMainGL, 2⟩
/-- Ground rank-`3` admissible Kottwitz triple at `p = 13`, `j = 1`, `μ = 169`. -/
def tripleRankThreeThirteen : KottwitzTriple ℚ 3 :=
  ⟨gammaZeroRankThreeGL, awayRankThreeGL, frobRankThreeGL, 1⟩
/-- Norm-matched rank-`2` twin triple with `det(δ) = -5 < 0`. -/
def twinTripleRankTwo : KottwitzTriple ℚ 2 :=
  ⟨gammaZeroRankTwoGL, awayRankTwoGL, frobRankTwoTwinGL, 2⟩
/-- Rank-`2` triple whose Frobenius norm has mismatching `charpoly`. -/
def mismatchedTripleRankTwo : KottwitzTriple ℚ 2 :=
  ⟨gammaZeroRankTwoGL, awayRankTwoGL, frobRankTwoMismatchGL, 2⟩
/-- Standard-twist coefficient weight `r = 1, k = 1, m = 0`. -/
def weightStandardTwist : SheafWeight := ⟨1, 1, 0⟩
/-- Quadratic-similitude determinant coefficient weight `r = 2, k = 1, m = 1`. -/
def weightDetQuadratic : SheafWeight := ⟨2, 1, 1⟩
/-- Ground admissible Kottwitz orbital entry at rank `n = 2`. -/
def orbitalEntryRankTwoMain : KottwitzOrbitalEntry ℚ 2 := ⟨tripleRankTwoFive, 2, 3, 5⟩
/-- Ground admissible Kottwitz orbital entry at rank `n = 3`. -/
def orbitalEntryRankThreeMain : KottwitzOrbitalEntry ℚ 3 := ⟨tripleRankThreeThirteen, 4, 7, 2⟩
/-- Companion Kottwitz orbital entry at rank `n = 2` carrying `twinTripleRankTwo`. -/
def orbitalEntryRankTwoTwin : KottwitzOrbitalEntry ℚ 2 := ⟨twinTripleRankTwo, 2, 3, 5⟩
/-- Two-element packet at rank `2` pairing `orbitalEntryRankTwoMain` and `twin`. -/
def unstablePacketRankTwo (i : Fin 2) : KottwitzOrbitalEntry ℚ 2 :=
  if i.1 = 0 then orbitalEntryRankTwoMain else orbitalEntryRankTwoTwin
/-- Proper split elliptic endoscopic pair `U(1) × U(1)` of rank `n = 2`. -/
def endoscopicRankTwoSplit : EndoscopicPair := ⟨1, 1⟩
/-- Proper asymmetric elliptic endoscopic pair `U(2) × U(1)` of rank `n = 3`. -/
def endoscopicRankThreeMixed : EndoscopicPair := ⟨2, 1⟩
/-- Principal elliptic endoscopic pair `U(3) × U(0)` of rank `n = 3`. -/
def endoscopicRankThreePrincipal : EndoscopicPair := ⟨3, 0⟩
/-- Ground stabilized trace term on `U(1) × U(1)` (`n = 2`). -/
def stabilizedTermRankTwoSplit : StabilizedTraceTerm 2 := ⟨endoscopicRankTwoSplit, ![0, 1], -2, 15⟩
/-- Ground stabilized trace term on `U(2) × U(1)` (`n = 3`). -/
def stabilizedTermRankThreeMixed : StabilizedTraceTerm 3 :=
  ⟨endoscopicRankThreeMixed, ![0, 0, 1], 2, 28⟩
/-- Endoscopic family `κ ↦ H_κ` at rank `2` mapping `0` to `(2, 0)` and `κ ≠ 0` to `(1, 1)`. -/
def endoFamilyRankTwo (κ : Fin 2 → ZMod 2) : EndoscopicPair :=
  if κ = 0 then ⟨2, 0⟩ else endoscopicRankTwoSplit
/-- Exact transfer family for `unstablePacketRankTwo` at rank `2`. -/
def transferFamilyRankTwo (κ : Fin 2 → ZMod 2) : StabilizedTraceTerm 2 :=
  ⟨endoFamilyRankTwo κ, κ, 1, if κ 1 = 0 then 60 else 0⟩
/-- Single-orbit transfer family at rank `2` used in ground stabilization checks. -/
def rankTwoOrbitTransferFam (o : Fin 2) (κ : Fin 2 → ZMod 2) : StabilizedTraceTerm 2 :=
  if o.1 = 0 then transferFamilyRankTwo κ else ⟨endoFamilyRankTwo κ, κ, 1, 30⟩
private theorem frobRankTwoMain_val :
    frobRankTwoMainGL.1 = Matrix.of ![![(3 : ℚ), 2], ![2, 3]] := rfl
private theorem frobRankTwoTwin_val :
    frobRankTwoTwinGL.1 = Matrix.of ![![(2 : ℚ), 3], ![3, 2]] := rfl
private theorem frobRankTwoMismatch_val :
    frobRankTwoMismatchGL.1 = Matrix.of ![![(2 : ℚ), 1], ![1, 2]] := rfl
/-- Ground evaluation of `signatureDiag`, `signatureForm`, `signatureUnit`, `conjTransposeBy`. -/
theorem signature_ground_values :
    signatureDiag ℚ 2 0 = 1 ∧ signatureDiag ℚ 2 1 = -1 ∧ (signatureForm ℚ 3).trace = -1 ∧
      (signatureUnit ℚ 2).1.det *
        (conjTransposeBy (RingHom.id ℚ) gammaZeroRankTwo).trace = -26 := by
  have hdet : (signatureUnit ℚ 2).1.det = -1 := by
    change (signatureForm ℚ 2).det = -1; norm_num [signatureForm, signatureDiag, Matrix.det_fin_two]
  have htr : (conjTransposeBy (RingHom.id ℚ) gammaZeroRankTwo).trace = 26 := by
    norm_num [conjTransposeBy, gammaZeroRankTwo, Matrix.trace, Fin.sum_univ_two]
  exact ⟨rfl, rfl, by norm_num [signatureForm, signatureDiag, Matrix.trace, Fin.sum_univ_three],
    by rw [hdet, htr]; norm_num⟩
/-- Ground `IsSplitPrimePair` verification for `pelRankTwoFive` and `pelRankThreeThirteen`. -/
theorem isSplitPrimePair_ground_both :
    IsSplitPrimePair pelRankTwoFive ∧ IsSplitPrimePair pelRankThreeThirteen := by
  unfold IsSplitPrimePair pelRankTwoFive pelRankThreeThirteen; decide
/-- Closed evaluation of `pelRankTwoFive`, `pelRankThreeThirteen`, and `badPrimePelFive`. -/
theorem splitPel_ground_values :
    residueCard pelRankTwoFive + residueCard pelRankThreeThirteen +
        residueCard badPrimePelFive = 179 ∧
      frobeniusPowerCard pelRankTwoFive + frobeniusPowerCard pelRankThreeThirteen = 194 ∧
      IsGoodSplitPel pelRankTwoFive ∧ IsGoodSplitPel pelRankThreeThirteen :=
  ⟨rfl, rfl, by unfold IsGoodSplitPel IsSplitPrimePair pelRankTwoFive; decide,
    by unfold IsGoodSplitPel IsSplitPrimePair pelRankThreeThirteen; decide⟩
/-- Ground verification of `HasUnitarySimilitude` at ranks `2` (`μ = 25`) and `3` (`μ = 169`). -/
theorem hasUnitarySimilitude_ground_both :
    HasUnitarySimilitude (RingHom.id ℚ) (signatureForm ℚ 2) gammaZeroRankTwo 25 ∧
      HasUnitarySimilitude (RingHom.id ℚ) (signatureForm ℚ 3) gammaZeroRankThree 169 :=
  ⟨by unfold HasUnitarySimilitude conjTransposeBy gammaZeroRankTwo signatureForm signatureDiag
      exact fin2_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]),
   by unfold HasUnitarySimilitude conjTransposeBy gammaZeroRankThree signatureForm signatureDiag
      exact fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply])⟩
/-- Ground evaluation of `iterFrobMatrix`, `twistedNorm`, and `twistedConj` at rank `2`. -/
theorem twistedOperators_rankTwo_values :
    (iterFrobMatrix (RingHom.id ℚ) 2 tripleRankTwoFive.frobElem.1).trace = 6 ∧
      twistedNorm (RingHom.id ℚ) 2 tripleRankTwoFive.frobElem.1 = gammaZeroRankTwo ∧
      (twistedConj (RingHom.id ℚ) (signatureUnit ℚ 2) tripleRankTwoFive.frobElem.1).trace = 6 := by
  change (iterFrobMatrix (RingHom.id ℚ) 2 frobRankTwoMainGL.1).trace = 6 ∧
    twistedNorm (RingHom.id ℚ) 2 frobRankTwoMainGL.1 = gammaZeroRankTwo ∧
    (twistedConj (RingHom.id ℚ) (signatureUnit ℚ 2) frobRankTwoMainGL.1).trace = 6
  rw [frobRankTwoMain_val]
  refine ⟨by norm_num [iterFrobMatrix, Matrix.trace, Fin.sum_univ_two], ?_, ?_⟩
  · rw [twistedNorm_two]
    exact fin2_mat_eq (by norm_num [gammaZeroRankTwo, Matrix.mul_apply, Fin.sum_univ_two])
  · unfold twistedConj signatureUnit
    change (signatureForm ℚ 2 * Matrix.of ![![3, 2], ![2, 3]] *
      (signatureForm ℚ 2).map (RingHom.id ℚ)).trace = 6
    norm_num [signatureForm, signatureDiag, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
private theorem gammaZeroRankTwo_isSemisimple : IsSemisimpleMatrix gammaZeroRankTwo := by
  let D : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    ⟨Matrix.of ![![1, 1], ![1, -1]], Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]],
      fin2_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]),
      fin2_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])⟩
  have hdiag : D⁻¹.1 * gammaZeroRankTwo * D.1 = Matrix.diagonal ![25, 1] :=
    fin2_mat_eq (by norm_num [D, gammaZeroRankTwo, Matrix.mul_apply, Fin.sum_univ_two])
  rw [← isSemisimpleMatrix_glConj D gammaZeroRankTwo, hdiag]; exact isSemisimpleMatrix_diagonal _
private theorem gammaZeroRankThree_isSemisimple : IsSemisimpleMatrix gammaZeroRankThree := by
  let D : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
    ⟨Matrix.of ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]],
      Matrix.of ![![1 / 2, 1 / 2, 0], ![1 / 2, -1 / 2, 0], ![0, 0, 1]],
      fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three]),
      fin3_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])⟩
  have hdiag : D⁻¹.1 * gammaZeroRankThree * D.1 = Matrix.diagonal ![169, 1, -13] :=
    fin3_mat_eq (by norm_num [D, gammaZeroRankThree, Matrix.mul_apply, Fin.sum_univ_three])
  rw [← isSemisimpleMatrix_glConj D gammaZeroRankThree, hdiag]; exact isSemisimpleMatrix_diagonal _
private theorem signatureUnit_unitary (n : ℕ) :
    HasUnitarySimilitude (RingHom.id ℚ) (signatureForm ℚ n) (signatureUnit ℚ n).1 1 := by
  change conjTransposeBy (RingHom.id ℚ) (signatureForm ℚ n) * signatureForm ℚ n *
      signatureForm ℚ n = 1 • signatureForm ℚ n
  rw [conjTransposeBy_signatureForm, signatureForm_mul_self, one_mul, one_smul]
private theorem gammaTwo_tr : gammaZeroRankTwo.trace = 26 := by
  norm_num [gammaZeroRankTwo, Matrix.trace, Fin.sum_univ_two]
private theorem gammaTwo_det : gammaZeroRankTwo.det = 25 := by
  norm_num [gammaZeroRankTwo, Matrix.det_fin_two]
private theorem gammaThree_tr : gammaZeroRankThree.trace = 157 := by
  norm_num [gammaZeroRankThree, Matrix.trace, Fin.sum_univ_three]
private theorem gammaThree_det : gammaZeroRankThree.det = -2197 := by
  norm_num [gammaZeroRankThree, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
private theorem coeffTrace_rankTwo_std :
    coeffTrace (Rat.castHom ℂ) weightStandardTwist 25 gammaZeroRankTwo = 650 := by
  unfold coeffTrace weightStandardTwist; rw [gammaTwo_tr, gammaTwo_det]; norm_num
/-- Ground norm-matching `IsNormMatched` verification at ranks `2` (main & twin) and `3`. -/
theorem isNormMatched_ground_both :
    IsNormMatched (RingHom.id ℚ) (RingHom.id ℚ) (signatureForm ℚ 2) 25 tripleRankTwoFive ∧
      IsNormMatched (RingHom.id ℚ) (RingHom.id ℚ) (signatureForm ℚ 2) 25 twinTripleRankTwo ∧
      IsNormMatched (RingHom.id ℚ) (RingHom.id ℚ) (signatureForm ℚ 3) 169
        tripleRankThreeThirteen := by
  have hss_aw2 := (isSemisimpleMatrix_glConj (signatureUnit ℚ 2) gammaZeroRankTwo).mpr
    gammaZeroRankTwo_isSemisimple
  have hsim_aw2 := hasUnitarySimilitude_unitaryConj (RingHom.id ℚ) (signatureForm ℚ 2)
    (signatureUnit ℚ 2) (signatureUnit_unitary 2) hasUnitarySimilitude_ground_both.1
  have hcp_aw2 := charpoly_glConj (signatureUnit ℚ 2) gammaZeroRankTwo
  have hnm2 : normElement (RingHom.id ℚ) tripleRankTwoFive = gammaZeroRankTwo :=
    twistedOperators_rankTwo_values.2.1
  have hsim_fr2 :
      HasUnitarySimilitude (RingHom.id ℚ) (signatureForm ℚ 2) frobRankTwoMainGL.1 5 := by
    unfold HasUnitarySimilitude conjTransposeBy signatureForm signatureDiag
    rw [frobRankTwoMain_val]
    exact fin2_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply])
  have hnm2_tw : normElement (RingHom.id ℚ) twinTripleRankTwo = gammaZeroRankTwo := by
    unfold normElement twinTripleRankTwo; rw [twistedNorm_two, frobRankTwoTwin_val]
    exact fin2_mat_eq (by norm_num [gammaZeroRankTwo, Matrix.mul_apply, Fin.sum_univ_two])
  have hsim_fr2_tw :
      HasUnitarySimilitude (RingHom.id ℚ) (signatureForm ℚ 2) frobRankTwoTwinGL.1 (-5) := by
    unfold HasUnitarySimilitude conjTransposeBy signatureForm signatureDiag
    rw [frobRankTwoTwin_val]
    exact fin2_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply])
  have hss_aw3 := (isSemisimpleMatrix_glConj swapLastTwoGL3 gammaZeroRankThree).mpr
    gammaZeroRankThree_isSemisimple
  have hsim_aw3 := hasUnitarySimilitude_unitaryConj (RingHom.id ℚ) (signatureForm ℚ 3)
    swapLastTwoGL3 swapLastTwoGL3_unitary hasUnitarySimilitude_ground_both.2
  have hcp_aw3 := charpoly_glConj swapLastTwoGL3 gammaZeroRankThree
  have hnm3 : normElement (RingHom.id ℚ) tripleRankThreeThirteen = frobRankThreeGL.1 :=
    twistedNorm_one _ _
  have hss_fr3 := (isSemisimpleMatrix_glConj (signatureUnit ℚ 3) gammaZeroRankThree).mpr
    gammaZeroRankThree_isSemisimple
  have hsim_fr3 := hasUnitarySimilitude_unitaryConj (RingHom.id ℚ) (signatureForm ℚ 3)
    (signatureUnit ℚ 3) (signatureUnit_unitary 3) hasUnitarySimilitude_ground_both.2
  have hcp_fr3 : frobRankThreeGL.1.charpoly = gammaZeroRankThree.charpoly :=
    charpoly_glConj (signatureUnit ℚ 3) gammaZeroRankThree
  refine ⟨⟨gammaZeroRankTwo_isSemisimple, hss_aw2,
      by rw [hnm2]; exact gammaZeroRankTwo_isSemisimple, hasUnitarySimilitude_ground_both.1,
      hsim_aw2, ⟨5, hsim_fr2, by norm_num [twistedScalarNorm, tripleRankTwoFive]⟩, hcp_aw2,
      by rw [hnm2]; rfl⟩,
    ⟨gammaZeroRankTwo_isSemisimple, hss_aw2, by rw [hnm2_tw]; exact gammaZeroRankTwo_isSemisimple,
      hasUnitarySimilitude_ground_both.1, hsim_aw2,
      ⟨-5, hsim_fr2_tw, by norm_num [twistedScalarNorm, twinTripleRankTwo]⟩, hcp_aw2,
      by rw [hnm2_tw]; rfl⟩,
    ⟨gammaZeroRankThree_isSemisimple, hss_aw3, by rw [hnm3]; exact hss_fr3,
      hasUnitarySimilitude_ground_both.2, hsim_aw3,
      ⟨169, hsim_fr3, by norm_num [twistedScalarNorm, tripleRankThreeThirteen]⟩, hcp_aw3,
      by rw [hnm3, hcp_fr3]; rfl⟩⟩
private theorem kottwitzInvariant_rankTwo_main :
    kottwitzInvariant (detSignObstructionDatum 2 ![0, 1]) tripleRankTwoFive = 0 := by
  have hd : frobRankTwoMainGL.1.det = 5 := by
    rw [frobRankTwoMain_val]; norm_num [Matrix.det_fin_two]
  ext i; unfold kottwitzInvariant detSignObstructionDatum detNegSignHom tripleRankTwoFive
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, toAdd_one, toAdd_ofAdd,
    sub_self, zero_add, add_zero, hd, Pi.zero_apply]
  split_ifs with hlt <;> [norm_num at hlt; rfl]
private theorem kottwitzInvariant_rankTwo_twin :
    kottwitzInvariant (detSignObstructionDatum 2 ![0, 1]) twinTripleRankTwo = ![0, 1] := by
  have hd : frobRankTwoTwinGL.1.det = -5 := by
    rw [frobRankTwoTwin_val]; norm_num [Matrix.det_fin_two]
  ext i; unfold kottwitzInvariant detSignObstructionDatum detNegSignHom twinTripleRankTwo
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, toAdd_one, toAdd_ofAdd,
    sub_self, zero_add, add_zero, hd]
  split_ifs with hlt <;> [simp; norm_num at hlt]
private theorem not_van_twin :
    ¬ IsKottwitzVanishing (detSignObstructionDatum 2 ![0, 1]) twinTripleRankTwo := fun h =>
  (by decide : (1 : ZMod 2) ≠ 0)
    (by have h1 := h 1; rw [kottwitzInvariant_rankTwo_twin] at h1; exact h1)
private theorem kottwitzInvariant_rankThree_main :
    kottwitzInvariant (matchedDetSignObstructionDatum 3 ![0, 0, 1])
      tripleRankThreeThirteen = 0 := by
  have hd0 : gammaZeroRankThreeGL.1.det = -2197 := by
    change gammaZeroRankThree.det = -2197; exact gammaThree_det
  have hdf : frobRankThreeGL.1.det = -2197 := by
    change ((signatureUnit ℚ 3)⁻¹.1 * gammaZeroRankThreeGL.1 * (signatureUnit ℚ 3).1).det = -2197
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      (signatureUnit ℚ 3).inv_mul, Matrix.det_one, one_mul, hd0]
  ext i; unfold kottwitzInvariant matchedDetSignObstructionDatum detNegSignHom
    tripleRankThreeThirteen; simp [hd0, hdf]
/-- Full admissibility for `tripleRankTwoFive` and `tripleRankThreeThirteen`. -/
theorem admissibleTriples_ground_values :
    IsKottwitzVanishing (detSignObstructionDatum 2 ![0, 1]) tripleRankTwoFive ∧
      IsKottwitzVanishing (matchedDetSignObstructionDatum 3 ![0, 0, 1])
        tripleRankThreeThirteen ∧
      IsAdmissibleTriple (RingHom.id ℚ) (RingHom.id ℚ) (signatureForm ℚ 2) 25
        (detSignObstructionDatum 2 ![0, 1]) tripleRankTwoFive ∧
      IsAdmissibleTriple (RingHom.id ℚ) (RingHom.id ℚ) (signatureForm ℚ 3) 169
        (matchedDetSignObstructionDatum 3 ![0, 0, 1]) tripleRankThreeThirteen :=
  let h2 : IsKottwitzVanishing (detSignObstructionDatum 2 ![0, 1]) tripleRankTwoFive :=
    fun i => by rw [kottwitzInvariant_rankTwo_main]; rfl
  let h3 : IsKottwitzVanishing (matchedDetSignObstructionDatum 3 ![0, 0, 1])
      tripleRankThreeThirteen := fun i => by rw [kottwitzInvariant_rankThree_main]; rfl
  ⟨h2, h3, ⟨isNormMatched_ground_both.1, h2⟩, ⟨isNormMatched_ground_both.2.2, h3⟩⟩
private theorem raw_main_eq :
    rawOrbitalTerm (Rat.castHom ℂ) weightStandardTwist 25 orbitalEntryRankTwoMain = 19500 := by
  change (2 : ℂ) * 3 * 5 *
    coeffTrace (Rat.castHom ℂ) weightStandardTwist 25 gammaZeroRankTwo = 19500
  rw [coeffTrace_rankTwo_std]; norm_num
private theorem ks2_eq : kottwitzSummand (detSignObstructionDatum 2 ![0, 1]) (Rat.castHom ℂ)
    weightStandardTwist 25 orbitalEntryRankTwoMain = 19500 := by
  rw [kottwitzSummand_of_vanishing (e := orbitalEntryRankTwoMain)
    (hvan := admissibleTriples_ground_values.1), raw_main_eq]
/-- Closed polynomial, trace, conjugation, and Kottwitz-invariant evaluation at ranks `2, 3`. -/
theorem charpoly_and_invariant_ground_values :
    tripleRankTwoFive.gamma0.1.charpoly.eval 2 +
        (normElement (RingHom.id ℚ) tripleRankTwoFive).trace = 3 ∧
      (conjugateKottwitzTriple (RingHom.id ℚ) (signatureUnit ℚ 3) (signatureUnit ℚ 3)
        tripleRankThreeThirteen).gamma0.1.charpoly.eval 0 +
        (ZMod.val (kottwitzInvariant (matchedDetSignObstructionDatum 3 ![0, 0, 1])
          tripleRankThreeThirteen 0) : ℚ) = 2197 := by
  refine ⟨?_, ?_⟩
  · change gammaZeroRankTwo.charpoly.eval 2 +
      (normElement (RingHom.id ℚ) tripleRankTwoFive).trace = 3
    rw [show normElement (RingHom.id ℚ) tripleRankTwoFive = gammaZeroRankTwo from
      twistedOperators_rankTwo_values.2.1, Matrix.eval_charpoly]
    norm_num [gammaZeroRankTwo, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  · have hev : (conjugateKottwitzTriple (RingHom.id ℚ) (signatureUnit ℚ 3) (signatureUnit ℚ 3)
        tripleRankThreeThirteen).gamma0.1.charpoly.eval 0 = 2197 := by
      change gammaZeroRankThree.charpoly.eval 0 = 2197
      rw [Matrix.eval_charpoly, show Matrix.scalar (Fin 3) (0 : ℚ) - gammaZeroRankThree =
        -gammaZeroRankThree by simp, Matrix.det_neg, Fintype.card_fin, gammaThree_det]
      norm_num
    rw [hev, show kottwitzInvariant (matchedDetSignObstructionDatum 3 ![0, 0, 1])
      tripleRankThreeThirteen 0 = 0 from by rw [kottwitzInvariant_rankThree_main]; rfl]; norm_num
/-- Closed evaluation of `coeffTrace`, `kottwitzSummand`, `lefschetzTrace`, `lefschetzHeckeMap`. -/
theorem orbitalTrace_ground_values :
    coeffTrace (Rat.castHom ℂ) (twistSheafWeight 1 weightStandardTwist) 25 gammaZeroRankTwo =
        16250 ∧
      coeffTrace (Rat.castHom ℂ) weightDetQuadratic 25 gammaZeroRankTwo = 406250 ∧
      rawOrbitalTerm (Rat.castHom ℂ) weightStandardTwist 25 orbitalEntryRankTwoMain +
        rawOrbitalTerm (Rat.castHom ℂ) weightStandardTwist 25 orbitalEntryRankTwoTwin = 39000 ∧
      kottwitzSummand (detSignObstructionDatum 2 ![0, 1]) (Rat.castHom ℂ) weightStandardTwist 25
          orbitalEntryRankTwoMain +
        kottwitzSummand (matchedDetSignObstructionDatum 3 ![0, 0, 1]) (Rat.castHom ℂ)
          weightStandardTwist 169 orbitalEntryRankThreeMain +
        (lefschetzHeckeMap ({0} : Finset (Fin 2)) (detSignObstructionDatum 2 ![0, 1])
          (Rat.castHom ℂ) weightStandardTwist 25
          (fun i => if i.1 = 0 then tripleRankTwoFive else twinTripleRankTwo)
          (fun i => (i.1 : ℂ) + 2) (fun i => (i.1 : ℂ) + 5)) (fun i => (i.1 : ℂ) + 3) =
        1524848 := by
  have hks3 : kottwitzSummand (matchedDetSignObstructionDatum 3 ![0, 0, 1]) (Rat.castHom ℂ)
      weightStandardTwist 169 orbitalEntryRankThreeMain = 1485848 := by
    rw [kottwitzSummand_of_vanishing (e := orbitalEntryRankThreeMain)
      (hvan := admissibleTriples_ground_values.2.1)]
    change (4 : ℂ) * 7 * 2 * ((Rat.castHom ℂ 169) ^ 1 *
      (Rat.castHom ℂ gammaZeroRankThree.trace) ^ 1 * (Rat.castHom ℂ gammaZeroRankThree.det) ^ 0) =
      1485848
    rw [gammaThree_tr, gammaThree_det]; norm_num
  have hlt : (lefschetzHeckeMap ({0} : Finset (Fin 2)) (detSignObstructionDatum 2 ![0, 1])
      (Rat.castHom ℂ) weightStandardTwist 25
      (fun i => if i.1 = 0 then tripleRankTwoFive else twinTripleRankTwo)
      (fun i => (i.1 : ℂ) + 2) (fun i => (i.1 : ℂ) + 5)) (fun i => (i.1 : ℂ) + 3) = 19500 := by
    change lefschetzTrace ({0} : Finset (Fin 2)) (detSignObstructionDatum 2 ![0, 1]) (Rat.castHom ℂ)
      weightStandardTwist 25 (fun i => if i.1 = 0 then tripleRankTwoFive else twinTripleRankTwo)
      (fun i => (i.1 : ℂ) + 2) (fun i => (i.1 : ℂ) + 5) (fun i => (i.1 : ℂ) + 3) = 19500
    unfold lefschetzTrace; rw [Finset.sum_singleton]
    have hent : (⟨if (0 : Fin 2).1 = 0 then tripleRankTwoFive else twinTripleRankTwo,
          ((0 : Fin 2).1 : ℂ) + 2, ((0 : Fin 2).1 : ℂ) + 3,
          ((0 : Fin 2).1 : ℂ) + 5⟩ : KottwitzOrbitalEntry ℚ 2) = orbitalEntryRankTwoMain := by
      ext <;> simp [orbitalEntryRankTwoMain]
    rw [hent, ks2_eq]
  refine ⟨by rw [coeffTrace_twistSheafWeight, coeffTrace_rankTwo_std]; norm_num,
    by unfold coeffTrace weightDetQuadratic; rw [gammaTwo_tr, gammaTwo_det]; norm_num,
    by rw [show rawOrbitalTerm (Rat.castHom ℂ) weightStandardTwist 25 orbitalEntryRankTwoTwin =
      19500 from raw_main_eq, raw_main_eq]; norm_num,
    by rw [ks2_eq, hks3, hlt]; norm_num⟩
/-- Ground verification of `IsEllipticEndoscopic` at ranks `2` and `3`. -/
theorem isEllipticEndoscopic_ground_both : IsEllipticEndoscopic 2 endoscopicRankTwoSplit ∧
      IsEllipticEndoscopic 3 endoscopicRankThreeMixed := by
  unfold IsEllipticEndoscopic totalEndoscopicRank endoscopicRankTwoSplit endoscopicRankThreeMixed
  decide
/-- Closed evaluation of `totalEndoscopicRank`, `endoscopicConstant`, `kottwitzPairing`, etc. -/
theorem endoscopic_ground_values : totalEndoscopicRank endoscopicRankThreeMixed = 3 ∧
      endoscopicConstant endoscopicRankTwoSplit + endoscopicConstant endoscopicRankThreeMixed +
        endoscopicConstant endoscopicRankThreePrincipal +
        rankNormalizedIota endoscopicRankThreeMixed = 23 / 12 ∧
      kottwitzPairing (partitionKappa 2 endoscopicRankTwoSplit) ![1, 1] *
        zmodTwoSign (kappaDot ![1, 1] ![0, 1]) +
        endoscopicStableProduct stabilizedTermRankTwoSplit +
        weightedStableTerm stabilizedTermRankThreeMixed = -15 := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold rankNormalizedIota endoscopicConstant totalEndoscopicRank
      endoscopicRankTwoSplit endoscopicRankThreeMixed endoscopicRankThreePrincipal; norm_num
  · have hpk : partitionKappa 2 endoscopicRankTwoSplit = ![0, 1] := funext (by decide)
    have hkd : kappaDot (![0, 1] : Fin 2 → ZMod 2) ![1, 1] = 1 := by decide
    have hkd2 : kappaDot (![1, 1] : Fin 2 → ZMod 2) ![0, 1] = 1 := by decide
    have hs1 : zmodTwoSign 1 = -1 := by
      have hv : (1 : ZMod 2).val = 1 := rfl; simp [zmodTwoSign, hv]
    unfold kottwitzPairing endoscopicStableProduct weightedStableTerm
      stabilizedTermRankTwoSplit stabilizedTermRankThreeMixed endoscopicConstant
      endoscopicRankThreeMixed
    rw [hpk, hkd, hkd2]
    change zmodTwoSign 1 * zmodTwoSign 1 + (-2 : ℂ) * 15 +
      ((if (2 : ℕ) = 0 then (0 : ℚ) else if (1 : ℕ) = 0 then 1 else if (2 : ℕ) = 1 then 1 / 4
        else 1 / 2 : ℚ) : ℂ) * 28 = -15
    rw [hs1]; norm_num
/-- Ground orbital transfer matches at rank `2`. -/
theorem isOrbitalTransferMatched_ground_both :
    IsOrbitalTransferMatched Finset.univ (detSignObstructionDatum 2 ![0, 1])
        unstablePacketRankTwo transferFamilyRankTwo ∧
      IsOrbitalTransferMatched ({0} : Finset (Fin 2)) (detSignObstructionDatum 2 ![0, 1])
        (fun i => if i.1 = 0 then orbitalEntryRankTwoMain else orbitalEntryRankTwoTwin)
        (rankTwoOrbitTransferFam 1) := by
  have hk0 : kottwitzInvariant (detSignObstructionDatum 2 ![0, 1])
      orbitalEntryRankTwoMain.triple = 0 := kottwitzInvariant_rankTwo_main
  have hk1 : kottwitzInvariant (detSignObstructionDatum 2 ![0, 1])
      orbitalEntryRankTwoTwin.triple = ![0, 1] := kottwitzInvariant_rankTwo_twin
  constructor
  · intro κ; unfold kappaOrbitalSum unstablePacketRankTwo endoscopicStableProduct
      transferFamilyRankTwo kottwitzPairing kappaDot
    rw [Fin.sum_univ_two]
    change zmodTwoSign (∑ i : Fin 2, κ i * kottwitzInvariant (detSignObstructionDatum 2 ![0, 1])
          orbitalEntryRankTwoMain.triple i) * orbitalEntryRankTwoMain.volumeFactor *
        orbitalEntryRankTwoMain.awayOrbital * orbitalEntryRankTwoMain.twistedOrbital +
      zmodTwoSign (∑ i : Fin 2, κ i * kottwitzInvariant (detSignObstructionDatum 2 ![0, 1])
          orbitalEntryRankTwoTwin.triple i) * orbitalEntryRankTwoTwin.volumeFactor *
        orbitalEntryRankTwoTwin.awayOrbital * orbitalEntryRankTwoTwin.twistedOrbital =
      1 * if κ 1 = 0 then 60 else 0
    rw [hk0, hk1, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Pi.zero_apply, mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, zero_add]
    unfold orbitalEntryRankTwoMain orbitalEntryRankTwoTwin
    rcases eq_or_ne (κ 1) 0 with hz0 | hz1
    · rw [hz0]; simp [zmodTwoSign]; norm_num
    · rw [zmod_two_eq_one_of_ne_zero hz1]; have h10 : (1 : ZMod 2) ≠ 0 := by decide
      unfold zmodTwoSign; rw [show ((0 : ZMod 2).val = 0) from rfl,
        show ((1 : ZMod 2).val = 1) from rfl]; simp [h10]
  · intro κ; unfold kappaOrbitalSum endoscopicStableProduct rankTwoOrbitTransferFam
    rw [Finset.sum_singleton]; simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, hk0,
      kottwitzPairing_zero_right]
    unfold orbitalEntryRankTwoMain; norm_num
/-- Closed evaluation of `endoscopicStableTrace` and `shinStabilizedTrace` at rank `2`. -/
theorem shinStabilization_rankTwo_ground :
    endoscopicStableTrace ({0} : Finset (Fin 2)) (Rat.castHom ℂ) weightStandardTwist 25
        (fun i => if i.1 = 0 then gammaZeroRankTwo else 1)
        endoFamilyRankTwo rankTwoOrbitTransferFam 0 = 9750 ∧
      shinStabilizedTrace ({0} : Finset (Fin 2)) (Rat.castHom ℂ) weightStandardTwist 25
        (fun i => if i.1 = 0 then gammaZeroRankTwo else 1)
        endoFamilyRankTwo rankTwoOrbitTransferFam = 19500 := by
  refine ⟨?_, ?_⟩
  · unfold endoscopicStableTrace endoFamilyRankTwo endoscopicConstant endoscopicStableProduct
      rankTwoOrbitTransferFam transferFamilyRankTwo
    rw [Finset.sum_singleton]
    simp only [Fin.val_zero, ↓reduceIte, Pi.zero_apply, OfNat.ofNat_ne_zero, coeffTrace_rankTwo_std]
    norm_num
  · have hell : ∀ κ : Fin 2 → ZMod 2, IsEllipticEndoscopic 2 (endoFamilyRankTwo κ) := fun κ => by
      unfold endoFamilyRankTwo; split_ifs
      · unfold IsEllipticEndoscopic totalEndoscopicRank; decide
      · exact isEllipticEndoscopic_ground_both.1
    have hshin := shin_stabilized_lefschetz_trace ({0} : Finset (Fin 2))
        (fun o => if o.1 = 0 then Finset.univ else ∅) (detSignObstructionDatum 2 ![0, 1])
        (Rat.castHom ℂ) weightStandardTwist 25 (fun i => if i.1 = 0 then gammaZeroRankTwo else 1)
        (fun o i => if o.1 = 0 then unstablePacketRankTwo i else orbitalEntryRankTwoMain)
        endoFamilyRankTwo rankTwoOrbitTransferFam hell
        (fun o ho x _ => by rcases Finset.mem_singleton.mp ho with rfl
                            simp only [Fin.val_zero, ↓reduceIte, unstablePacketRankTwo]
                            split_ifs <;> rfl)
        (fun o ho => by rcases Finset.mem_singleton.mp ho with rfl
                        exact isOrbitalTransferMatched_ground_both.1)
    rw [← hshin, Finset.sum_singleton]; simp only [Fin.val_zero, ↓reduceIte]; rw [Fin.sum_univ_two]
    rw [show unstablePacketRankTwo 0 = orbitalEntryRankTwoMain from rfl, ks2_eq,
      kottwitzSummand_of_not_vanishing (e := unstablePacketRankTwo 1) (hnot := not_van_twin),
      add_zero]
/-- **Sharpness 1 (Non-vanishing Kottwitz Obstruction)**: `twinTripleRankTwo` is norm-matched,
yet `α = (0, 1) ≠ 0` kills both `kottwitzSummand` and `∑_κ ⟨κ, α⟩ = 0`. -/
theorem sharpness_obstructed_kottwitz_sum :
    IsNormMatched (RingHom.id ℚ) (RingHom.id ℚ) (signatureForm ℚ 2) 25 twinTripleRankTwo ∧
      ¬ IsKottwitzVanishing (detSignObstructionDatum 2 ![0, 1]) twinTripleRankTwo ∧
      (∑ κ : Fin 2 → ZMod 2,
          kottwitzPairing κ (kottwitzInvariant (detSignObstructionDatum 2 ![0, 1])
            twinTripleRankTwo)) = 0 ∧
      rawOrbitalTerm (Rat.castHom ℂ) weightStandardTwist 25 orbitalEntryRankTwoTwin -
        kottwitzSummand (detSignObstructionDatum 2 ![0, 1]) (Rat.castHom ℂ) weightStandardTwist 25
          orbitalEntryRankTwoTwin = 19500 := by
  refine ⟨isNormMatched_ground_both.2.1, not_van_twin,
    sum_kottwitzPairing_of_ne_zero ⟨1, by rw [kottwitzInvariant_rankTwo_twin]; decide⟩, ?_⟩
  rw [show rawOrbitalTerm (Rat.castHom ℂ) weightStandardTwist 25 orbitalEntryRankTwoTwin = 19500
      from raw_main_eq,
    kottwitzSummand_of_not_vanishing (e := orbitalEntryRankTwoTwin) (hnot := not_van_twin),
    sub_zero]
/-- **Sharpness 2 (Bad Prime `ℓ = p`)**: at `ℓ = p = 5`, `q_w = 5` is non-invertible mod `5`. -/
theorem sharpness_bad_prime_nonunit :
    (badPrimePelFive.splitPrime : ZMod 5) = 0 ∧ (residueCard badPrimePelFive : ZMod 5) = 0 ∧
      ¬ IsGoodSplitPel badPrimePelFive ∧
      ¬ ∃ u : ZMod 5, (residueCard badPrimePelFive : ZMod 5) * u = 1 := by
  have hp0 : (badPrimePelFive.splitPrime : ZMod 5) = 0 := ZMod.natCast_self 5
  have hq0 : (residueCard badPrimePelFive : ZMod 5) = 0 := ZMod.natCast_self 5
  refine ⟨hp0, hq0, by unfold IsGoodSplitPel IsSplitPrimePair badPrimePelFive; decide,
    fun ⟨u, hu⟩ => by rw [hq0, zero_mul] at hu; exact (by decide : (0 : ZMod 5) ≠ 1) hu⟩
/-- **Sharpness 3 (Unstable `κ = -1` Cancellation)**: `κ = 0` gives `60`, `κ = (0, 1)` cancels. -/
theorem sharpness_unstable_kappa_cancel :
    (unstablePacketRankTwo 0).volumeFactor * (unstablePacketRankTwo 0).awayOrbital *
        (unstablePacketRankTwo 0).twistedOrbital = 30 ∧
      (unstablePacketRankTwo 1).volumeFactor * (unstablePacketRankTwo 1).awayOrbital *
        (unstablePacketRankTwo 1).twistedOrbital = 30 ∧
      kappaOrbitalSum Finset.univ (detSignObstructionDatum 2 ![0, 1]) unstablePacketRankTwo 0 =
        60 ∧
      kappaOrbitalSum Finset.univ (detSignObstructionDatum 2 ![0, 1]) unstablePacketRankTwo
        ![0, 1] = 0 := by
  have hmatch := isOrbitalTransferMatched_ground_both.1
  exact ⟨by norm_num [unstablePacketRankTwo, orbitalEntryRankTwoMain],
    by norm_num [unstablePacketRankTwo, orbitalEntryRankTwoTwin],
    by rw [hmatch 0]; simp [endoscopicStableProduct, transferFamilyRankTwo],
    by rw [hmatch ![0, 1]]; simp [endoscopicStableProduct, transferFamilyRankTwo]⟩
/-- **Sharpness 4 (Mismatching `charpoly`)**: `det(X I₂ - γ₀) ≠ det(X I₂ - Nm₂(δ))`. -/
theorem sharpness_mismatched_charpoly :
    IsKottwitzVanishing (detSignObstructionDatum 2 ![0, 1]) mismatchedTripleRankTwo ∧
      mismatchedTripleRankTwo.gamma0.1.charpoly ≠
        (normElement (RingHom.id ℚ) mismatchedTripleRankTwo).charpoly ∧
      ¬ (∃ g : Matrix.GeneralLinearGroup (Fin 2) ℚ,
          g⁻¹.1 * normElement (RingHom.id ℚ) mismatchedTripleRankTwo * g.1 =
            mismatchedTripleRankTwo.gamma0.1) ∧
      ¬ IsAdmissibleTriple (RingHom.id ℚ) (RingHom.id ℚ) (signatureForm ℚ 2) 25
        (detSignObstructionDatum 2 ![0, 1]) mismatchedTripleRankTwo := by
  have hvan : IsKottwitzVanishing (detSignObstructionDatum 2 ![0, 1])
      mismatchedTripleRankTwo := fun i => by
    have hd : frobRankTwoMismatchGL.1.det = 3 := by
      rw [frobRankTwoMismatch_val]; norm_num [Matrix.det_fin_two]
    unfold kottwitzInvariant detSignObstructionDatum detNegSignHom mismatchedTripleRankTwo
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, toAdd_one, toAdd_ofAdd,
      sub_self, zero_add, add_zero, hd]
    split_ifs with hlt <;> [norm_num at hlt; rfl]
  have hcp_ne : mismatchedTripleRankTwo.gamma0.1.charpoly ≠
      (normElement (RingHom.id ℚ) mismatchedTripleRankTwo).charpoly := by
    intro heq; have hev := congrArg (Polynomial.eval 0) heq
    have hlhs : mismatchedTripleRankTwo.gamma0.1.charpoly.eval 0 = 25 := by
      change gammaZeroRankTwo.charpoly.eval 0 = 25
      rw [Matrix.eval_charpoly]; norm_num [gammaZeroRankTwo, Matrix.det_fin_two]
    have hnm_mat :
        normElement (RingHom.id ℚ) mismatchedTripleRankTwo = Matrix.of ![![5, 4], ![4, 5]] := by
      rw [show normElement (RingHom.id ℚ) mismatchedTripleRankTwo =
          twistedNorm (RingHom.id ℚ) 2 mismatchedTripleRankTwo.frobElem.1 from rfl, twistedNorm_two]
      change frobRankTwoMismatchGL.1 * frobRankTwoMismatchGL.1.map (RingHom.id ℚ) = _
      rw [frobRankTwoMismatch_val]
      exact fin2_mat_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    have hrhs : (normElement (RingHom.id ℚ) mismatchedTripleRankTwo).charpoly.eval 0 = 9 := by
      rw [hnm_mat, Matrix.eval_charpoly]; norm_num [Matrix.det_fin_two]
    rw [hlhs, hrhs] at hev; norm_num at hev
  exact ⟨hvan, hcp_ne, fun ⟨g, hg⟩ => hcp_ne (hg ▸ charpoly_glConj g _),
    fun ⟨hnm, _⟩ => hcp_ne hnm.2.2.2.2.2.2.2.symm⟩

end PaperLib.NumberTheory.GaloisRepresentations.ShinKottwitzTriple
