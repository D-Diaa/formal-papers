module

public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.SimplePELDatum
public import PaperLib.NumberTheory.Automorphic.PicardBall
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz PEL Moduli Foundations for Signature `(p, q)` and Picard `(2, 1)` Shimura Varieties

This module formalizes the foundational algebraic, spectral, archimedean, and split-prime
structures underlying Kottwitz's moduli problem for unitary PEL Shimura varieties of arbitrary
signature `(p, q)` and specifically Picard modular surfaces of signature `(2, 1)`, building
directly on `UnitarySimilitude`, `PicardBall`, and `UnitaryPELShimura`.

1. **Signature-`(p, q)` Kottwitz characteristic polynomial and determinant condition**:
   `kottwitzCharPoly`, its monicity, degree, evaluation, constant and subleading coefficients,
   base-change functoriality, signature symmetry, additivity, explicit Picard `(2, 1)` expansion,
   and reflex-field asymmetry for `p ≠ q`; together with `SatisfiesKottwitzDet`, `sigDiagMatrix`,
   conjugation and base-change invariance, and exact trace and determinant recovery.
2. **Quadratic CM-order actions and spectral idempotent splitting**:
   `QuadraticEndAction`, base change and conjugation functoriality, `HasKottwitzSignature`, and
   the unramified spectral idempotents `ePlus` and `eMinus` with orthogonality, completeness,
   spectral decomposition, and trace identities `trace ePlus = p`, `trace eMinus = q`.
3. **Unitary Cayley equivalence, Picard Deligne cocharacter, and split-prime decomposition**:
   the explicit unitary Cayley matrix `picardCayleyMat` conjugating `PicardBall.H` to
   `UnitaryPELShimura.hermitianSigMatrix 2 1`, the resulting similitude-preserving group
   isomorphisms `guPicardBallEquivSig21` and `uPicardBallEquivSig21`, the Picard Deligne
   homomorphism `picardDeligneHom` realizing the signature-`(2, 1)` Kottwitz determinant
   condition and stabilizing the basepoint `(0, -1) ∈ PicardBall.ball`, and the split-prime
   isomorphisms `picardSplitGUEquiv` and `picardSplitUEquiv` over an arbitrary commutative ring.

## Main definitions

* `PaperLib.PicardPelShimura.kottwitzCharPoly`: the signature-`(p, q)` Kottwitz polynomial
  `(X - C a) ^ p * (X - C b) ^ q`.
* `PaperLib.PicardPelShimura.SatisfiesKottwitzDet`: Kottwitz's determinant condition
  `M.charpoly = kottwitzCharPoly p q a b`.
* `PaperLib.PicardPelShimura.sigDiagMatrix`: the model diagonal matrix `diag(a, ..., a, b, ..., b)`
  of signature `(p, q)`.
* `PaperLib.PicardPelShimura.QuadraticEndAction`: an `n × n` matrix satisfying a quadratic
  Cayley–Hamilton equation `T ^ 2 - tr • T + nm • 1 = 0`.
* `PaperLib.PicardPelShimura.HasKottwitzSignature`: compatibility of a quadratic endomorphism
  action with Kottwitz's signature-`(p, q)` determinant condition.
* `PaperLib.PicardPelShimura.QuadraticEndAction.ePlus`,
  `PaperLib.PicardPelShimura.QuadraticEndAction.eMinus`: spectral idempotents when the
  discriminant `α - β` is a unit.
* `PaperLib.PicardPelShimura.picardCayleyMat`, `PaperLib.PicardPelShimura.picardCayleyGL`,
  `PaperLib.PicardPelShimura.guPicardBallEquivSig21`,
  `PaperLib.PicardPelShimura.uPicardBallEquivSig21`: unitary Cayley equivalence between
  `PicardBall.H` and `UnitaryPELShimura.hermitianSigMatrix 2 1`.
* `PaperLib.PicardPelShimura.picardDeligneHom`: Deligne torus homomorphism
  `ℂˣ →* GU(J_{2,1})` sending `z ↦ diag(z, z, star z)`.
* `PaperLib.PicardPelShimura.picardWittForm`, `PaperLib.PicardPelShimura.picardWittGL`,
  `PaperLib.PicardPelShimura.picardSplitGUEquiv`,
  `PaperLib.PicardPelShimura.picardSplitUEquiv`: split-prime `GL_3 × GL_1` and `GL_3`
  identifications over any commutative ring.

## Main results

* `PaperLib.PicardPelShimura.coeff_pred_kottwitzCharPoly`,
  `PaperLib.PicardPelShimura.kottwitzCharPoly_picard`,
  `PaperLib.PicardPelShimura.kottwitzCharPoly_ne_swap_of_ne`: subleading coefficient, explicit
  Picard `(2, 1)` polynomial, and reflex-field asymmetry.
* `PaperLib.PicardPelShimura.satisfiesKottwitzDet_conj`,
  `PaperLib.PicardPelShimura.satisfiesKottwitzDet_map`,
  `PaperLib.PicardPelShimura.satisfiesKottwitzDet_sigDiagMatrix`,
  `PaperLib.PicardPelShimura.det_of_satisfiesKottwitzDet`,
  `PaperLib.PicardPelShimura.trace_of_satisfiesKottwitzDet`: invariance and invariant recovery
  for Kottwitz's determinant condition.
* `PaperLib.PicardPelShimura.QuadraticEndAction.ePlus_add_eMinus`,
  `PaperLib.PicardPelShimura.QuadraticEndAction.ePlus_mul_ePlus`,
  `PaperLib.PicardPelShimura.QuadraticEndAction.eMinus_mul_eMinus`,
  `PaperLib.PicardPelShimura.QuadraticEndAction.ePlus_mul_eMinus`,
  `PaperLib.PicardPelShimura.QuadraticEndAction.eMinus_mul_ePlus`,
  `PaperLib.PicardPelShimura.QuadraticEndAction.op_eq_smul_ePlus_add_smul_eMinus`,
  `PaperLib.PicardPelShimura.HasKottwitzSignature.trace_ePlus`,
  `PaperLib.PicardPelShimura.HasKottwitzSignature.trace_eMinus`: unramified spectral
  idempotent splitting and trace identities.
* `PaperLib.PicardPelShimura.picardCayleyMat_conjTranspose_mul_H_mul`,
  `PaperLib.PicardPelShimura.similitude_guPicardBallEquivSig21`,
  `PaperLib.PicardPelShimura.similitude_picardDeligneHom`,
  `PaperLib.PicardPelShimura.charpoly_picardDeligneHom`,
  `PaperLib.PicardPelShimura.guPicardBallEquivSig21_symm_deligne_fixes_origin`: archimedean
  Cayley equivalence, Deligne cocharacter determinant condition, and basepoint stabilization.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*,
  J. Amer. Math. Soc. **5** (1992), no. 2, 373--444,
  doi:10.1090/S0894-0347-1992-1124982-1.
* B. B. Gordon, *Canonical models of Picard modular surfaces*, in:
  *The Zeta Functions of Picard Modular Surfaces* (R. P. Langlands and D. Ramakrishnan, eds.),
  Univ. Montréal, Centre de Recherches Mathématiques (CRM), Montreal, 1992, pp. 1--29,
  ISBN 2-921120-08-9.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics **93**, American Mathematical Society, Providence, RI, 1997,
  ISBN 0-8218-0574-6, doi:10.1090/cbms/093.

## Tags

Kottwitz determinant condition, PEL Shimura variety, Picard modular surface, unitary similitude
group, Deligne cocharacter, spectral idempotents, split prime
-/

public section

open Matrix Polynomial

universe u v w

namespace PaperLib.PicardPelShimura

/-! ### 1. Signature-`(p, q)` Kottwitz Characteristic Polynomial and Determinant Condition -/

section KottwitzCharPoly

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The signature-`(p, q)` Kottwitz characteristic polynomial `(X - C a) ^ p * (X - C b) ^ q`
over a commutative ring `R`. -/
@[expose]
noncomputable def kottwitzCharPoly (p q : ℕ) (a b : R) : R[X] :=
  (X - C a) ^ p * (X - C b) ^ q

/-- `kottwitzCharPoly p q a b` is monic. -/
theorem kottwitzCharPoly_monic (p q : ℕ) (a b : R) : (kottwitzCharPoly p q a b).Monic :=
  ((monic_X_sub_C a).pow p).mul ((monic_X_sub_C b).pow q)

/-- Over a nontrivial ring, `kottwitzCharPoly p q a b` has degree `p + q`. -/
@[simp]
theorem natDegree_kottwitzCharPoly [Nontrivial R] (p q : ℕ) (a b : R) :
    (kottwitzCharPoly p q a b).natDegree = p + q := by
  rw [kottwitzCharPoly, ((monic_X_sub_C a).pow p).natDegree_mul ((monic_X_sub_C b).pow q),
    (monic_X_sub_C a).natDegree_pow, (monic_X_sub_C b).natDegree_pow,
    natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]

/-- Evaluation of `kottwitzCharPoly p q a b` at `x : R`. -/
@[simp]
theorem eval_kottwitzCharPoly (p q : ℕ) (a b x : R) :
    (kottwitzCharPoly p q a b).eval x = (x - a) ^ p * (x - b) ^ q := by
  simp [kottwitzCharPoly]

/-- Constant term of `kottwitzCharPoly p q a b`. -/
@[simp]
theorem coeff_zero_kottwitzCharPoly (p q : ℕ) (a b : R) :
    (kottwitzCharPoly p q a b).coeff 0 = (-a) ^ p * (-b) ^ q := by
  rw [coeff_zero_eq_eval_zero, eval_kottwitzCharPoly]
  simp

/-- Base-change functoriality of `kottwitzCharPoly` along any ring homomorphism `f : R →+* S`. -/
@[simp]
theorem kottwitzCharPoly_map (f : R →+* S) (p q : ℕ) (a b : R) :
    (kottwitzCharPoly p q a b).map f = kottwitzCharPoly p q (f a) (f b) := by
  simp [kottwitzCharPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]

/-- Swapping `(p, a)` and `(q, b)` leaves `kottwitzCharPoly` unchanged. -/
theorem kottwitzCharPoly_swap (p q : ℕ) (a b : R) :
    kottwitzCharPoly q p b a = kottwitzCharPoly p q a b := by
  simpa [kottwitzCharPoly] using mul_comm ((X - C b) ^ q) ((X - C a) ^ p)

/-- Additivity of `kottwitzCharPoly` in the signature `(p, q)`. -/
theorem kottwitzCharPoly_add (p₁ p₂ q₁ q₂ : ℕ) (a b : R) :
    kottwitzCharPoly (p₁ + p₂) (q₁ + q₂) a b =
      kottwitzCharPoly p₁ q₁ a b * kottwitzCharPoly p₂ q₂ a b := by
  simp only [kottwitzCharPoly, pow_add]
  ring

private theorem coeff_top_kottwitzCharPoly (p q : ℕ) (a b : R) :
    (kottwitzCharPoly p q a b).coeff (p + q) = 1 := by
  nontriviality R
  rw [← natDegree_kottwitzCharPoly p q a b]
  exact (kottwitzCharPoly_monic p q a b).leadingCoeff

private theorem coeff_pred_mul_X_sub_C {P : R[X]} {n : ℕ} {c r : R}
    (h1 : P.coeff n = 1) (h2 : 1 ≤ n → P.coeff (n - 1) = c) :
    (P * (X - C r)).coeff n = (if n = 0 then 0 else c) - r := by
  cases n with
  | zero =>
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C, ← coeff_zero_eq_eval_zero,
      h1]
    simp
  | succ m =>
    have hm := h2 (Nat.succ_le_succ (Nat.zero_le m))
    rw [Nat.add_sub_cancel] at hm
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, h1, one_mul, hm]
    simp

/-- Subleading coefficient of `kottwitzCharPoly p q a b` for `1 ≤ p + q`. -/
theorem coeff_pred_kottwitzCharPoly {p q : ℕ} (h : 1 ≤ p + q) (a b : R) :
    (kottwitzCharPoly p q a b).coeff (p + q - 1) = -((p : R) * a + (q : R) * b) := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      clear h
      induction q' with
      | zero =>
        simp [kottwitzCharPoly]
      | succ q'' ih =>
        have hstep : kottwitzCharPoly 0 (q'' + 2) a b =
            kottwitzCharPoly 0 (q'' + 1) a b * (X - C b) := by
          simp [kottwitzCharPoly, pow_succ]
        rw [hstep]
        have htop : (kottwitzCharPoly 0 (q'' + 1) a b).coeff (0 + (q'' + 1)) = 1 :=
          coeff_top_kottwitzCharPoly 0 (q'' + 1) a b
        have hsub : (0 + (q'' + 2)) - 1 = 0 + (q'' + 1) := by omega
        rw [hsub]
        have hmul := coeff_pred_mul_X_sub_C (P := kottwitzCharPoly 0 (q'' + 1) a b)
          (n := 0 + (q'' + 1)) (c := -((0 : R) * a + ((q'' + 1 : ℕ) : R) * b)) (r := b)
          htop (fun _ ↦ by simpa using ih)
        rw [hmul]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.cast_add, Nat.cast_one, zero_mul, zero_add]
        ring
  | succ p' ih =>
    have hstep : kottwitzCharPoly (p' + 1) q a b = kottwitzCharPoly p' q a b * (X - C a) := by
      simp only [kottwitzCharPoly, pow_succ]
      ring
    rw [hstep]
    have hsub : (p' + 1 + q) - 1 = p' + q := by omega
    rw [hsub]
    have htop := coeff_top_kottwitzCharPoly p' q a b
    have hmul := coeff_pred_mul_X_sub_C (P := kottwitzCharPoly p' q a b)
      (n := p' + q) (c := -((p' : R) * a + (q : R) * b)) (r := a)
      htop (fun hpos ↦ ih hpos)
    rw [hmul]
    by_cases hpq : p' + q = 0
    · have hp' : p' = 0 := by omega
      have hq : q = 0 := by omega
      subst hp'; subst hq
      simp
    · simp only [hpq, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring

/-- Explicit expansion of the Picard `(2, 1)` Kottwitz characteristic polynomial. -/
theorem kottwitzCharPoly_picard (a b : R) :
    kottwitzCharPoly 2 1 a b =
      X ^ 3 - C (2 * a + b) * X ^ 2 + C (a ^ 2 + 2 * a * b) * X - C (a ^ 2 * b) := by
  simp only [kottwitzCharPoly, pow_one, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Algebraic reflex-field asymmetry: whenever `(p - q) * (a - b) ≠ 0`, swapping `a` and `b`
produces a distinct Kottwitz characteristic polynomial. -/
theorem kottwitzCharPoly_ne_swap_of_ne {p q : ℕ} {a b : R}
    (h : ((p : R) - (q : R)) * (a - b) ≠ 0) :
    kottwitzCharPoly p q a b ≠ kottwitzCharPoly p q b a := by
  intro heq
  have hpq : 1 ≤ p + q := by
    by_contra hlt
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    simp at h
  have hcoeff := congrArg (fun P : R[X] ↦ P.coeff (p + q - 1)) heq
  rw [coeff_pred_kottwitzCharPoly hpq a b, coeff_pred_kottwitzCharPoly hpq b a] at hcoeff
  apply h
  linear_combination -hcoeff

end KottwitzCharPoly

section KottwitzDet

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Kottwitz's signature-`(p, q)` determinant condition for an endomorphism matrix `M` over `R`:
its characteristic polynomial equals `(X - C a) ^ p * (X - C b) ^ q`. -/
@[expose]
def SatisfiesKottwitzDet (p q : ℕ) (a b : R) (M : Matrix (Fin (p + q)) (Fin (p + q)) R) : Prop :=
  M.charpoly = kottwitzCharPoly p q a b

/-- The standard diagonal matrix of signature `(p, q)` with `p` entries equal to `a` and `q`
entries equal to `b`. -/
@[expose]
def sigDiagMatrix (p q : ℕ) (a b : R) : Matrix (Fin (p + q)) (Fin (p + q)) R :=
  Matrix.diagonal (Fin.addCases (fun _ : Fin p ↦ a) (fun _ : Fin q ↦ b))

/-- Entrywise evaluation of `sigDiagMatrix` on the first `p` diagonal indices. -/
@[simp]
theorem sigDiagMatrix_castAdd (p q : ℕ) (a b : R) (i : Fin p) :
    sigDiagMatrix p q a b (Fin.castAdd q i) (Fin.castAdd q i) = a := by
  simp [sigDiagMatrix]

/-- Entrywise evaluation of `sigDiagMatrix` on the last `q` diagonal indices. -/
@[simp]
theorem sigDiagMatrix_natAdd (p q : ℕ) (a b : R) (j : Fin q) :
    sigDiagMatrix p q a b (Fin.natAdd p j) (Fin.natAdd p j) = b := by
  simp [sigDiagMatrix]

/-- Base change of `sigDiagMatrix` along a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem sigDiagMatrix_map (f : R →+* S) (p q : ℕ) (a b : R) :
    (sigDiagMatrix p q a b).map f = sigDiagMatrix p q (f a) (f b) := by
  ext i j
  simp only [Matrix.map_apply, sigDiagMatrix, Matrix.diagonal_apply]
  split_ifs with hij
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i <;> simp
  · simp

/-- Kottwitz's determinant condition is invariant under conjugation by `GL (Fin (p + q)) R`. -/
theorem satisfiesKottwitzDet_conj {p q : ℕ} {a b : R} {M : Matrix (Fin (p + q)) (Fin (p + q)) R}
    (hM : SatisfiesKottwitzDet p q a b M) (g : GL (Fin (p + q)) R) :
    SatisfiesKottwitzDet p q a b
      ((g : Matrix (Fin (p + q)) (Fin (p + q)) R) * M * (g⁻¹ : GL _ R)) := by
  unfold SatisfiesKottwitzDet at hM ⊢
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, hM]

/-- Kottwitz's determinant condition is preserved by entrywise base change along `f : R →+* S`. -/
theorem satisfiesKottwitzDet_map (f : R →+* S) {p q : ℕ} {a b : R}
    {M : Matrix (Fin (p + q)) (Fin (p + q)) R} (hM : SatisfiesKottwitzDet p q a b M) :
    SatisfiesKottwitzDet p q (f a) (f b) (M.map f) := by
  unfold SatisfiesKottwitzDet at hM ⊢
  have hcp : (M.map f).charpoly = M.charpoly.map f := by
    rw [Matrix.charpoly, Matrix.charpoly]
    have hdet := (RingHom.map_det (Polynomial.mapRingHom f) M.charmatrix).symm
    refine Eq.trans ?_ hdet
    congr 1
    ext i j
    by_cases hij : i = j <;>
      simp [hij, Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.scalar_apply]
  rw [hcp, hM, kottwitzCharPoly_map]

/-- The model diagonal matrix `sigDiagMatrix p q a b` satisfies Kottwitz's determinant condition. -/
theorem satisfiesKottwitzDet_sigDiagMatrix (p q : ℕ) (a b : R) :
    SatisfiesKottwitzDet p q a b (sigDiagMatrix p q a b) := by
  unfold SatisfiesKottwitzDet
  rw [sigDiagMatrix, Matrix.charpoly_diagonal, Fin.prod_univ_add]
  simp [kottwitzCharPoly]

/-- Any matrix satisfying Kottwitz's signature-`(p, q)` determinant condition has determinant
`a ^ p * b ^ q`. -/
theorem det_of_satisfiesKottwitzDet {p q : ℕ} {a b : R}
    {M : Matrix (Fin (p + q)) (Fin (p + q)) R} (hM : SatisfiesKottwitzDet p q a b M) :
    M.det = a ^ p * b ^ q := by
  have hdet : M.det = (-1 : R) ^ (p + q) * M.charpoly.coeff 0 := by
    simpa [Fintype.card_fin] using Matrix.det_eq_sign_charpoly_coeff M
  rw [hdet, hM, coeff_zero_kottwitzCharPoly]
  calc
    (-1 : R) ^ (p + q) * ((-a) ^ p * (-b) ^ q)
        = ((-1 : R) ^ p * (-a) ^ p) * ((-1 : R) ^ q * (-b) ^ q) := by
            rw [pow_add]; ring
    _ = ((-1 : R) * (-a)) ^ p * ((-1 : R) * (-b)) ^ q := by
            rw [← mul_pow, ← mul_pow]
    _ = a ^ p * b ^ q := by simp

/-- Any matrix satisfying Kottwitz's signature-`(p, q)` determinant condition has trace
`p * a + q * b`. -/
theorem trace_of_satisfiesKottwitzDet {p q : ℕ} {a b : R}
    {M : Matrix (Fin (p + q)) (Fin (p + q)) R} (hM : SatisfiesKottwitzDet p q a b M) :
    M.trace = (p : R) * a + (q : R) * b := by
  by_cases hpq : p + q = 0
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    simp [Matrix.trace]
  · have hpos : 1 ≤ p + q := Nat.one_le_iff_ne_zero.mpr hpq
    have : Nonempty (Fin (p + q)) := ⟨⟨0, hpos⟩⟩
    have htr : M.trace = -M.charpoly.coeff (p + q - 1) := by
      simpa [Fintype.card_fin] using Matrix.trace_eq_neg_charpoly_coeff M
    rw [htr, hM, coeff_pred_kottwitzCharPoly hpos a b, neg_neg]

end KottwitzDet

/-! ### 2. Quadratic CM-Order Actions and Spectral Idempotent Splitting -/

section QuadraticEndAction

/-- A quadratic endomorphism action on `R ^ n`, consisting of an `n × n` matrix `op` together
with trace and norm scalars `tr, nm : R` satisfying `op ^ 2 - tr • op + nm • 1 = 0`. -/
@[ext]
structure QuadraticEndAction (R : Type u) [CommRing R] (n : ℕ) where
  /-- The representing `n × n` matrix of the quadratic generator. -/
  op : Matrix (Fin n) (Fin n) R
  /-- The quadratic trace scalar. -/
  tr : R
  /-- The quadratic norm scalar. -/
  nm : R
  /-- The quadratic Cayley–Hamilton identity `op * op - tr • op + nm • 1 = 0`. -/
  cayley_eq : op * op - tr • op + nm • (1 : Matrix (Fin n) (Fin n) R) = 0

namespace QuadraticEndAction

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}

/-- Base change of a `QuadraticEndAction` along a ring homomorphism `f : R →+* S`. -/
@[expose, simps]
def map (f : R →+* S) (act : QuadraticEndAction R n) : QuadraticEndAction S n where
  op := act.op.map f
  tr := f act.tr
  nm := f act.nm
  cayley_eq := by
    ext i j
    have h := congrArg f (congrFun (congrFun act.cayley_eq i) j)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_add, map_sub, map_sum, map_mul, map_zero,
      apply_ite f, map_one] at h
    simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Functoriality of `QuadraticEndAction.map` on the identity ring homomorphism. -/
@[simp]
theorem map_id (act : QuadraticEndAction R n) : act.map (RingHom.id R) = act := by
  ext i j <;> simp

/-- Functoriality of `QuadraticEndAction.map` on compositions of ring homomorphisms. -/
@[simp]
theorem map_comp (g : S →+* T) (f : R →+* S) (act : QuadraticEndAction R n) :
    (act.map f).map g = act.map (g.comp f) := by
  ext i j <;> simp

/-- Conjugation of a `QuadraticEndAction` by an invertible matrix `g : GL (Fin n) R`. -/
@[expose, simps]
def conj (g : GL (Fin n) R) (act : QuadraticEndAction R n) : QuadraticEndAction R n where
  op := (g : Matrix (Fin n) (Fin n) R) * act.op * (g⁻¹ : GL (Fin n) R)
  tr := act.tr
  nm := act.nm
  cayley_eq := by
    have h1 :
        ((g : Matrix (Fin n) (Fin n) R) * act.op * (g⁻¹ : GL (Fin n) R)) *
          ((g : Matrix (Fin n) (Fin n) R) * act.op * (g⁻¹ : GL (Fin n) R)) =
        (g : Matrix (Fin n) (Fin n) R) * (act.op * act.op) * (g⁻¹ : GL (Fin n) R) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g⁻¹ : GL (Fin n) R).val (g : GL (Fin n) R).val,
        Units.inv_mul, Matrix.one_mul]
    have h2 :
        (g : Matrix (Fin n) (Fin n) R) * (act.op * act.op - act.tr • act.op + act.nm • 1) *
          (g⁻¹ : GL (Fin n) R) = 0 := by
      rw [act.cayley_eq, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Units.mul_inv] at h2
    rwa [h1]

/-- Conjugation by `1 : GL (Fin n) R` fixes every `QuadraticEndAction`. -/
@[simp]
theorem conj_one (act : QuadraticEndAction R n) : act.conj 1 = act := by
  ext i j <;> simp

/-- Conjugation defines a left group action of `GL (Fin n) R` on `QuadraticEndAction R n`. -/
@[simp]
theorem conj_mul (g h : GL (Fin n) R) (act : QuadraticEndAction R n) :
    act.conj (g * h) = (act.conj h).conj g := by
  ext i j <;> simp [Matrix.mul_assoc]

/-- The positive spectral idempotent `u⁻¹ • (op - β • 1)` for a quadratic action with invertible
discriminant `u = α - β`. -/
@[expose]
def ePlus (act : QuadraticEndAction R n) (β : R) (u : Rˣ) : Matrix (Fin n) (Fin n) R :=
  ((u⁻¹ : Rˣ) : R) • (act.op - β • (1 : Matrix (Fin n) (Fin n) R))

/-- The negative spectral idempotent `-u⁻¹ • (op - α • 1)` for a quadratic action with invertible
discriminant `u = α - β`. -/
@[expose]
def eMinus (act : QuadraticEndAction R n) (α : R) (u : Rˣ) : Matrix (Fin n) (Fin n) R :=
  (-((u⁻¹ : Rˣ) : R)) • (act.op - α • (1 : Matrix (Fin n) (Fin n) R))

private theorem op_sub_mul_op_sub (act : QuadraticEndAction R n) {α β : R}
    (htr : act.tr = α + β) (hnm : act.nm = α * β) :
    (act.op - α • (1 : Matrix (Fin n) (Fin n) R)) *
      (act.op - β • (1 : Matrix (Fin n) (Fin n) R)) = 0 := by
  have hc := act.cayley_eq
  rw [htr, hnm] at hc
  ext i j
  have hcij := congrFun (congrFun hc i) j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.zero_apply] at hcij ⊢
  calc
    ∑ x : Fin n,
        (act.op i x - α * if i = x then 1 else 0) *
          (act.op x j - β * if x = j then 1 else 0)
        = (∑ x : Fin n, act.op i x * act.op x j) - (α + β) * act.op i j +
            α * β * (if i = j then 1 else 0) := by
          simp only [sub_mul, mul_sub, Finset.sum_sub_distrib,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            mul_ite, ite_mul, mul_zero, zero_mul, mul_one]
          split_ifs with hij <;> ring
    _ = 0 := hcij

/-- Completeness of the spectral idempotents: `ePlus + eMinus = 1`. -/
theorem ePlus_add_eMinus (act : QuadraticEndAction R n) {α β : R} {u : Rˣ}
    (hu : (u : R) = α - β) :
    act.ePlus β u + act.eMinus α u = 1 := by
  have huv : ((u⁻¹ : Rˣ) : R) * (α - β) = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  ext i j
  simp only [ePlus, eMinus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs with hij <;> simp only [mul_one, mul_zero, sub_zero]
  · linear_combination huv
  · ring

/-- Orthogonality of the spectral idempotents: `ePlus * eMinus = 0`. -/
theorem ePlus_mul_eMinus (act : QuadraticEndAction R n) {α β : R} {u : Rˣ}
    (htr : act.tr = α + β) (hnm : act.nm = α * β) :
    act.ePlus β u * act.eMinus α u = 0 := by
  simp only [ePlus, eMinus, Matrix.smul_mul, Matrix.mul_smul]
  rw [op_sub_mul_op_sub act (by rw [htr, add_comm]) (by rw [hnm, mul_comm]), smul_zero, smul_zero]

/-- Orthogonality of the spectral idempotents: `eMinus * ePlus = 0`. -/
theorem eMinus_mul_ePlus (act : QuadraticEndAction R n) {α β : R} {u : Rˣ}
    (htr : act.tr = α + β) (hnm : act.nm = α * β) :
    act.eMinus α u * act.ePlus β u = 0 := by
  simp only [ePlus, eMinus, Matrix.smul_mul, Matrix.mul_smul]
  rw [op_sub_mul_op_sub act htr hnm, smul_zero, smul_zero]

/-- Idempotence of `ePlus`: `ePlus * ePlus = ePlus`. -/
theorem ePlus_mul_ePlus (act : QuadraticEndAction R n) {α β : R} {u : Rˣ}
    (htr : act.tr = α + β) (hnm : act.nm = α * β) (hu : (u : R) = α - β) :
    act.ePlus β u * act.ePlus β u = act.ePlus β u := by
  have hsum := congrArg (act.ePlus β u * ·) (act.ePlus_add_eMinus hu)
  rw [Matrix.mul_add, Matrix.mul_one, act.ePlus_mul_eMinus htr hnm, add_zero] at hsum
  exact hsum

/-- Idempotence of `eMinus`: `eMinus * eMinus = eMinus`. -/
theorem eMinus_mul_eMinus (act : QuadraticEndAction R n) {α β : R} {u : Rˣ}
    (htr : act.tr = α + β) (hnm : act.nm = α * β) (hu : (u : R) = α - β) :
    act.eMinus α u * act.eMinus α u = act.eMinus α u := by
  have hsum := congrArg (act.eMinus α u * ·) (act.ePlus_add_eMinus hu)
  rw [Matrix.mul_add, Matrix.mul_one, act.eMinus_mul_ePlus htr hnm, zero_add] at hsum
  exact hsum

/-- Spectral decomposition of the quadratic operator: `op = α • ePlus + β • eMinus`. -/
theorem op_eq_smul_ePlus_add_smul_eMinus (act : QuadraticEndAction R n) {α β : R} {u : Rˣ}
    (hu : (u : R) = α - β) :
    act.op = α • act.ePlus β u + β • act.eMinus α u := by
  have huv : ((u⁻¹ : Rˣ) : R) * (α - β) = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  ext i j
  simp only [ePlus, eMinus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  linear_combination -act.op i j * huv

end QuadraticEndAction

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Predicate asserting that a quadratic endomorphism action `act` on `R ^ (p + q)` has roots
`α, β` and satisfies Kottwitz's signature-`(p, q)` determinant condition. -/
@[expose]
def HasKottwitzSignature (p q : ℕ) (α β : R) (act : QuadraticEndAction R (p + q)) : Prop :=
  act.tr = α + β ∧ act.nm = α * β ∧ SatisfiesKottwitzDet p q α β act.op

namespace HasKottwitzSignature

/-- Base change preserves `HasKottwitzSignature`. -/
theorem map {p q : ℕ} {α β : R} {act : QuadraticEndAction R (p + q)}
    (h : HasKottwitzSignature p q α β act) (f : R →+* S) :
    HasKottwitzSignature p q (f α) (f β) (act.map f) :=
  ⟨by simp [h.1], by simp [h.2.1], satisfiesKottwitzDet_map f h.2.2⟩

/-- Conjugation by `GL (Fin (p + q)) R` preserves `HasKottwitzSignature`. -/
theorem conj {p q : ℕ} {α β : R} {act : QuadraticEndAction R (p + q)}
    (h : HasKottwitzSignature p q α β act) (g : GL (Fin (p + q)) R) :
    HasKottwitzSignature p q α β (act.conj g) :=
  ⟨h.1, h.2.1, satisfiesKottwitzDet_conj h.2.2 g⟩

/-- Under `HasKottwitzSignature p q α β` and invertible discriminant `u = α - β`, the positive
spectral idempotent `ePlus` has trace `p`. -/
theorem trace_ePlus {p q : ℕ} {α β : R} {act : QuadraticEndAction R (p + q)}
    (h : HasKottwitzSignature p q α β act) {u : Rˣ} (hu : (u : R) = α - β) :
    (act.ePlus β u).trace = (p : R) := by
  have htr : act.op.trace = (p : R) * α + (q : R) * β := trace_of_satisfiesKottwitzDet h.2.2
  have hone : (1 : Matrix (Fin (p + q)) (Fin (p + q)) R).trace = (p : R) + (q : R) := by
    simp [Matrix.trace]
  rw [QuadraticEndAction.ePlus, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, htr, hone]
  have hdiff : ((p : R) * α + (q : R) * β) - β • ((p : R) + (q : R)) = (p : R) * (u : R) := by
    rw [smul_eq_mul, hu]; ring
  rw [smul_eq_mul, hdiff, ← mul_assoc, mul_comm ((u⁻¹ : Rˣ) : R) (p : R), mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Under `HasKottwitzSignature p q α β` and invertible discriminant `u = α - β`, the negative
spectral idempotent `eMinus` has trace `q`. -/
theorem trace_eMinus {p q : ℕ} {α β : R} {act : QuadraticEndAction R (p + q)}
    (h : HasKottwitzSignature p q α β act) {u : Rˣ} (hu : (u : R) = α - β) :
    (act.eMinus α u).trace = (q : R) := by
  have htr : act.op.trace = (p : R) * α + (q : R) * β := trace_of_satisfiesKottwitzDet h.2.2
  have hone : (1 : Matrix (Fin (p + q)) (Fin (p + q)) R).trace = (p : R) + (q : R) := by
    simp [Matrix.trace]
  rw [QuadraticEndAction.eMinus, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, htr, hone]
  have hdiff : ((p : R) * α + (q : R) * β) - α • ((p : R) + (q : R)) = -((q : R) * (u : R)) := by
    rw [smul_eq_mul, hu]; ring
  rw [smul_eq_mul, hdiff, mul_neg, neg_mul, neg_neg, ← mul_assoc,
    mul_comm ((u⁻¹ : Rˣ) : R) (q : R), mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    mul_one]

end HasKottwitzSignature

end QuadraticEndAction

/-! ### 3. Unitary Cayley Equivalence, Deligne Cocharacter, and Split-Prime Decomposition -/

section ArchimedeanCayleyAndDeligne

private noncomputable def invSqrtTwoC : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem conj_invSqrtTwoC : (starRingEnd ℂ) invSqrtTwoC = invSqrtTwoC := by
  simp [invSqrtTwoC]

private theorem invSqrtTwoC_sq : invSqrtTwoC * invSqrtTwoC = (2 : ℂ)⁻¹ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc
    invSqrtTwoC * invSqrtTwoC = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ := by
      simp only [invSqrtTwoC]
      ring
    _ = (2 : ℂ)⁻¹ := by rw [hsq]

/-- Explicit unitary Cayley matrix conjugating `PicardBall.H` to
`UnitaryPELShimura.hermitianSigMatrix 2 1`. -/
@[expose]
noncomputable def picardCayleyMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
     ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
     0, 1, 0]

private theorem picardCayleyMat_apply (i j : Fin 3) :
    picardCayleyMat i j =
      if i = 0 ∧ j = 0 then invSqrtTwoC
      else if i = 0 ∧ j = 2 then invSqrtTwoC
      else if i = 1 ∧ j = 0 then invSqrtTwoC
      else if i = 1 ∧ j = 2 then -invSqrtTwoC
      else if i = 2 ∧ j = 1 then 1
      else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Left unitarity of `picardCayleyMat`: `Cᴴ * C = 1`. -/
@[simp]
theorem picardCayleyMat_conjTranspose_mul : picardCayleyMatᴴ * picardCayleyMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      picardCayleyMat_apply, conj_invSqrtTwoC, invSqrtTwoC_sq] <;>
    norm_num

/-- Right unitarity of `picardCayleyMat`: `C * Cᴴ = 1`. -/
@[simp]
theorem picardCayleyMat_mul_conjTranspose : picardCayleyMat * picardCayleyMatᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      picardCayleyMat_apply, conj_invSqrtTwoC, invSqrtTwoC_sq] <;>
    norm_num

/-- The Cayley matrix conjugates `PicardBall.H` to the diagonal signature-`(2, 1)` Hermitian
matrix `UnitaryPELShimura.hermitianSigMatrix 2 1`. -/
theorem picardCayleyMat_conjTranspose_mul_H_mul :
    picardCayleyMatᴴ * PicardBall.H * picardCayleyMat =
      UnitaryPELShimura.hermitianSigMatrix 2 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      picardCayleyMat_apply, conj_invSqrtTwoC, invSqrtTwoC_sq,
      UnitaryPELShimura.hermitianSigMatrix_apply] <;>
    norm_num

/-- Inverse conjugation: `C * hermitianSigMatrix 2 1 * Cᴴ = PicardBall.H`. -/
theorem picardCayleyMat_mul_sig21_mul_conjTranspose :
    picardCayleyMat * UnitaryPELShimura.hermitianSigMatrix 2 1 * picardCayleyMatᴴ =
      PicardBall.H := by
  rw [← picardCayleyMat_conjTranspose_mul_H_mul]
  calc
    picardCayleyMat * (picardCayleyMatᴴ * PicardBall.H * picardCayleyMat) * picardCayleyMatᴴ
        = (picardCayleyMat * picardCayleyMatᴴ) * PicardBall.H *
            (picardCayleyMat * picardCayleyMatᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = PicardBall.H := by
          rw [picardCayleyMat_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]

/-- The unitary Cayley matrix bundled as an element of `GL (Fin 3) ℂ`. -/
@[expose]
noncomputable def picardCayleyGL : GL (Fin 3) ℂ :=
  ⟨picardCayleyMat, picardCayleyMatᴴ, picardCayleyMat_mul_conjTranspose,
    picardCayleyMat_conjTranspose_mul⟩

/-- Underlying matrix of `picardCayleyGL`. -/
@[simp]
theorem coe_picardCayleyGL : (picardCayleyGL : Matrix (Fin 3) (Fin 3) ℂ) = picardCayleyMat := rfl

/-- Underlying matrix of `picardCayleyGL⁻¹`. -/
theorem coe_picardCayleyGL_inv :
    ((picardCayleyGL⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = picardCayleyMatᴴ := rfl

private theorem cayley_conj_similitude {g : GL (Fin 3) ℂ} {μ : ℂ}
    (hg : (g : Matrix (Fin 3) (Fin 3) ℂ) * PicardBall.H * (g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
      μ • PicardBall.H) :
    ((picardCayleyGL⁻¹ * g * picardCayleyGL : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *
        UnitaryPELShimura.hermitianSigMatrix 2 1 *
        ((picardCayleyGL⁻¹ * g * picardCayleyGL : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
      μ • UnitaryPELShimura.hermitianSigMatrix 2 1 := by
  have h1 :
      ((picardCayleyGL⁻¹ * g * picardCayleyGL : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
        picardCayleyMatᴴ * (g : Matrix (Fin 3) (Fin 3) ℂ) * picardCayleyMat := by
    simp only [Units.val_mul, coe_picardCayleyGL, coe_picardCayleyGL_inv]
  rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    picardCayleyMatᴴ * g.1 * picardCayleyMat * UnitaryPELShimura.hermitianSigMatrix 2 1 *
        (picardCayleyMatᴴ * (g.1ᴴ * picardCayleyMat))
        = picardCayleyMatᴴ * g.1 *
            (picardCayleyMat * UnitaryPELShimura.hermitianSigMatrix 2 1 * picardCayleyMatᴴ) *
            g.1ᴴ * picardCayleyMat := by
          simp only [Matrix.mul_assoc]
    _ = picardCayleyMatᴴ * (g.1 * PicardBall.H * g.1ᴴ) * picardCayleyMat := by
          rw [picardCayleyMat_mul_sig21_mul_conjTranspose]
          simp only [Matrix.mul_assoc]
    _ = μ • (picardCayleyMatᴴ * PicardBall.H * picardCayleyMat) := by
          rw [hg, Matrix.mul_smul, Matrix.smul_mul]
    _ = μ • UnitaryPELShimura.hermitianSigMatrix 2 1 := by
          rw [picardCayleyMat_conjTranspose_mul_H_mul]

private theorem cayley_symm_conj_similitude {h : GL (Fin 3) ℂ} {μ : ℂ}
    (hh : (h : Matrix (Fin 3) (Fin 3) ℂ) * UnitaryPELShimura.hermitianSigMatrix 2 1 *
        (h : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = μ • UnitaryPELShimura.hermitianSigMatrix 2 1) :
    ((picardCayleyGL * h * picardCayleyGL⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *
        PicardBall.H *
        ((picardCayleyGL * h * picardCayleyGL⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
      μ • PicardBall.H := by
  have h1 :
      ((picardCayleyGL * h * picardCayleyGL⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
        picardCayleyMat * (h : Matrix (Fin 3) (Fin 3) ℂ) * picardCayleyMatᴴ := by
    simp only [Units.val_mul, coe_picardCayleyGL, coe_picardCayleyGL_inv]
  rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    picardCayleyMat * h.1 * picardCayleyMatᴴ * PicardBall.H *
        (picardCayleyMat * (h.1ᴴ * picardCayleyMatᴴ))
        = picardCayleyMat * h.1 *
            (picardCayleyMatᴴ * PicardBall.H * picardCayleyMat) * h.1ᴴ * picardCayleyMatᴴ := by
          simp only [Matrix.mul_assoc]
    _ = picardCayleyMat * (h.1 * UnitaryPELShimura.hermitianSigMatrix 2 1 * h.1ᴴ) *
          picardCayleyMatᴴ := by
          rw [picardCayleyMat_conjTranspose_mul_H_mul]
          simp only [Matrix.mul_assoc]
    _ = μ • (picardCayleyMat * UnitaryPELShimura.hermitianSigMatrix 2 1 * picardCayleyMatᴴ) := by
          rw [hh, Matrix.mul_smul, Matrix.smul_mul]
    _ = μ • PicardBall.H := by
          rw [picardCayleyMat_mul_sig21_mul_conjTranspose]

/-- Explicit group isomorphism `GU(PicardBall.H) ≃* GU(hermitianSigMatrix 2 1)` induced by
unitary Cayley conjugation `g ↦ C⁻¹ * g * C`. -/
@[expose]
noncomputable def guPicardBallEquivSig21 :
    UnitarySimilitude.GU PicardBall.H ≃*
      UnitarySimilitude.GU (UnitaryPELShimura.hermitianSigMatrix 2 1) where
  toFun g := ⟨picardCayleyGL⁻¹ * g.1 * picardCayleyGL, by
    rcases UnitarySimilitude.mem_GU_iff.mp g.2 with ⟨μ, hμs, hμ⟩
    exact UnitarySimilitude.mem_GU_iff.mpr ⟨μ, hμs, cayley_conj_similitude hμ⟩⟩
  invFun h := ⟨picardCayleyGL * h.1 * picardCayleyGL⁻¹, by
    rcases UnitarySimilitude.mem_GU_iff.mp h.2 with ⟨μ, hμs, hμ⟩
    exact UnitarySimilitude.mem_GU_iff.mpr ⟨μ, hμs, cayley_symm_conj_similitude hμ⟩⟩
  left_inv g := Subtype.ext <| by group
  right_inv h := Subtype.ext <| by group
  map_mul' a b := Subtype.ext <| by simp [mul_assoc]

/-- Underlying matrix of `guPicardBallEquivSig21 g`. -/
@[simp]
theorem coe_guPicardBallEquivSig21 (g : UnitarySimilitude.GU PicardBall.H) :
    ((guPicardBallEquivSig21 g).1 : Matrix (Fin 3) (Fin 3) ℂ) =
      picardCayleyMatᴴ * (g.1 : Matrix (Fin 3) (Fin 3) ℂ) * picardCayleyMat := by
  change ((picardCayleyGL⁻¹ * g.1 * picardCayleyGL : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = _
  simp only [Units.val_mul, coe_picardCayleyGL, coe_picardCayleyGL_inv]

/-- Underlying matrix of `guPicardBallEquivSig21.symm h`. -/
@[simp]
theorem coe_guPicardBallEquivSig21_symm
    (h : UnitarySimilitude.GU (UnitaryPELShimura.hermitianSigMatrix 2 1)) :
    ((guPicardBallEquivSig21.symm h).1 : Matrix (Fin 3) (Fin 3) ℂ) =
      picardCayleyMat * (h.1 : Matrix (Fin 3) (Fin 3) ℂ) * picardCayleyMatᴴ := by
  change ((picardCayleyGL * h.1 * picardCayleyGL⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = _
  simp only [Units.val_mul, coe_picardCayleyGL, coe_picardCayleyGL_inv]

/-- The Cayley equivalence preserves the similitude multiplier identically. -/
@[simp]
theorem similitude_guPicardBallEquivSig21 (g : UnitarySimilitude.GU PicardBall.H) :
    UnitarySimilitude.similitude (UnitaryPELShimura.hermitianSigMatrix 2 1)
        (guPicardBallEquivSig21 g) =
      UnitarySimilitude.similitude PicardBall.H g := by
  rw [UnitarySimilitude.similitude_eq_iff]
  exact cayley_conj_similitude (UnitarySimilitude.mul_form_mul_conjTranspose g)

/-- Explicit group isomorphism `U(PicardBall.H) ≃* U(hermitianSigMatrix 2 1)` induced by
unitary Cayley conjugation `g ↦ C⁻¹ * g * C`. -/
@[expose]
noncomputable def uPicardBallEquivSig21 :
    UnitarySimilitude.U PicardBall.H ≃*
      UnitarySimilitude.U (UnitaryPELShimura.hermitianSigMatrix 2 1) where
  toFun g := ⟨picardCayleyGL⁻¹ * g.1 * picardCayleyGL, by
    have hg : (g.1 : Matrix (Fin 3) (Fin 3) ℂ) * PicardBall.H * (g.1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
        (1 : ℂ) • PicardBall.H := by
      simpa using UnitarySimilitude.mem_U_iff.mp g.2
    simpa [UnitarySimilitude.mem_U_iff] using cayley_conj_similitude hg⟩
  invFun h := ⟨picardCayleyGL * h.1 * picardCayleyGL⁻¹, by
    have hh : (h.1 : Matrix (Fin 3) (Fin 3) ℂ) * UnitaryPELShimura.hermitianSigMatrix 2 1 *
        (h.1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = (1 : ℂ) • UnitaryPELShimura.hermitianSigMatrix 2 1 := by
      simpa using UnitarySimilitude.mem_U_iff.mp h.2
    simpa [UnitarySimilitude.mem_U_iff] using cayley_symm_conj_similitude hh⟩
  left_inv g := Subtype.ext <| by group
  right_inv h := Subtype.ext <| by group
  map_mul' a b := Subtype.ext <| by simp [mul_assoc]

/-- Underlying matrix of `uPicardBallEquivSig21 g`. -/
@[simp]
theorem coe_uPicardBallEquivSig21 (g : UnitarySimilitude.U PicardBall.H) :
    ((uPicardBallEquivSig21 g).1 : Matrix (Fin 3) (Fin 3) ℂ) =
      picardCayleyMatᴴ * (g.1 : Matrix (Fin 3) (Fin 3) ℂ) * picardCayleyMat := by
  change ((picardCayleyGL⁻¹ * g.1 * picardCayleyGL : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = _
  simp only [Units.val_mul, coe_picardCayleyGL, coe_picardCayleyGL_inv]

/-- Underlying matrix of `uPicardBallEquivSig21.symm h`. -/
@[simp]
theorem coe_uPicardBallEquivSig21_symm
    (h : UnitarySimilitude.U (UnitaryPELShimura.hermitianSigMatrix 2 1)) :
    ((uPicardBallEquivSig21.symm h).1 : Matrix (Fin 3) (Fin 3) ℂ) =
      picardCayleyMat * (h.1 : Matrix (Fin 3) (Fin 3) ℂ) * picardCayleyMatᴴ := by
  change ((picardCayleyGL * h.1 * picardCayleyGL⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = _
  simp only [Units.val_mul, coe_picardCayleyGL, coe_picardCayleyGL_inv]

private theorem sigDiagMatrix_two_one_apply {R : Type u} [CommRing R] (a b : R) (i j : Fin 3) :
    sigDiagMatrix 2 1 a b i j = if i = j then (if i = 2 then b else a) else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private def picardDeligneGL (z : ℂˣ) : GL (Fin 3) ℂ where
  val := sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ))
  inv := sigDiagMatrix 2 1 ((z⁻¹ : ℂˣ) : ℂ) (star ((z⁻¹ : ℂˣ) : ℂ))
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigDiagMatrix_two_one_apply, Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigDiagMatrix_two_one_apply, Matrix.mul_apply]

private theorem picardDeligneGL_mul_sig21_mul_conjTranspose (z : ℂˣ) :
    (picardDeligneGL z : Matrix (Fin 3) (Fin 3) ℂ) * UnitaryPELShimura.hermitianSigMatrix 2 1 *
        (picardDeligneGL z : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
      (Complex.normSq (z : ℂ) : ℂ) • UnitaryPELShimura.hermitianSigMatrix 2 1 := by
  change sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ)) * UnitaryPELShimura.hermitianSigMatrix 2 1 *
      (sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ)))ᴴ =
    (Complex.normSq (z : ℂ) : ℂ) • UnitaryPELShimura.hermitianSigMatrix 2 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, sigDiagMatrix_two_one_apply,
      Matrix.conjTranspose_apply, UnitaryPELShimura.hermitianSigMatrix_apply,
      Complex.mul_conj, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]

/-- The Picard Deligne homomorphism `ℂˣ →* GU(hermitianSigMatrix 2 1)` sending
`z ↦ diag(z, z, star z)`. -/
def picardDeligneHom :
    ℂˣ →* UnitarySimilitude.GU (UnitaryPELShimura.hermitianSigMatrix 2 1) where
  toFun z := ⟨picardDeligneGL z, by
    refine UnitarySimilitude.mem_GU_iff.mpr
      ⟨Units.mk0 (Complex.normSq (z : ℂ) : ℂ)
        (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr z.ne_zero).ne'),
       by simp, ?_⟩
    simpa using picardDeligneGL_mul_sig21_mul_conjTranspose z⟩
  map_one' := Subtype.ext <| Units.ext <| by
    change sigDiagMatrix 2 1 (1 : ℂ) (star (1 : ℂ)) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigDiagMatrix_two_one_apply]
  map_mul' z w := Subtype.ext <| Units.ext <| by
    change sigDiagMatrix 2 1 ((z * w : ℂˣ) : ℂ) (star ((z * w : ℂˣ) : ℂ)) =
      sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ)) * sigDiagMatrix 2 1 (w : ℂ) (star (w : ℂ))
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigDiagMatrix_two_one_apply, Matrix.mul_apply, mul_comm]

/-- Underlying matrix of `picardDeligneHom z` is `sigDiagMatrix 2 1 z (star z)`. -/
@[simp]
theorem coe_picardDeligneHom (z : ℂˣ) :
    ((picardDeligneHom z).1 : Matrix (Fin 3) (Fin 3) ℂ) =
      sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ)) := by
  change (picardDeligneGL z : Matrix (Fin 3) (Fin 3) ℂ) = _
  rfl

/-- The similitude multiplier of `picardDeligneHom z` is `Complex.normSq z`. -/
@[simp]
theorem similitude_picardDeligneHom (z : ℂˣ) :
    (UnitarySimilitude.similitude (UnitaryPELShimura.hermitianSigMatrix 2 1)
        (picardDeligneHom z) : ℂ) =
      (Complex.normSq (z : ℂ) : ℂ) := by
  let μ : ℂˣ := Units.mk0 (Complex.normSq (z : ℂ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr z.ne_zero).ne')
  have hsim : UnitarySimilitude.similitude (UnitaryPELShimura.hermitianSigMatrix 2 1)
      (picardDeligneHom z) = μ :=
    (UnitarySimilitude.similitude_eq_iff _ μ).mpr (picardDeligneGL_mul_sig21_mul_conjTranspose z)
  rw [hsim]
  rfl

/-- The characteristic polynomial of `picardDeligneHom z` is the signature-`(2, 1)` Kottwitz
characteristic polynomial `kottwitzCharPoly 2 1 z (star z)`. -/
theorem charpoly_picardDeligneHom (z : ℂˣ) :
    ((picardDeligneHom z).1 : Matrix (Fin 3) (Fin 3) ℂ).charpoly =
      kottwitzCharPoly 2 1 (z : ℂ) (star (z : ℂ)) := by
  rw [coe_picardDeligneHom]
  exact satisfiesKottwitzDet_sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ))

/-- Pulling back `picardDeligneHom z` to `GU(PicardBall.H)` lands in the positive-similitude
subgroup `PicardBall.GUPlus`. -/
theorem guPicardBallEquivSig21_symm_deligne_mem_GUPlus (z : ℂˣ) :
    (guPicardBallEquivSig21.symm (picardDeligneHom z)).1 ∈ PicardBall.GUPlus := by
  refine ⟨(guPicardBallEquivSig21.symm (picardDeligneHom z)).2, ?_, ?_⟩
  · have hsim :
        UnitarySimilitude.similitude PicardBall.H
            (guPicardBallEquivSig21.symm (picardDeligneHom z)) =
          UnitarySimilitude.similitude (UnitaryPELShimura.hermitianSigMatrix 2 1)
            (picardDeligneHom z) := by
      simpa using (similitude_guPicardBallEquivSig21
        (guPicardBallEquivSig21.symm (picardDeligneHom z))).symm
    change (UnitarySimilitude.similitude PicardBall.H
      (guPicardBallEquivSig21.symm (picardDeligneHom z)) : ℂ).im = 0
    rw [hsim, similitude_picardDeligneHom]
    simp
  · have hsim :
        UnitarySimilitude.similitude PicardBall.H
            (guPicardBallEquivSig21.symm (picardDeligneHom z)) =
          UnitarySimilitude.similitude (UnitaryPELShimura.hermitianSigMatrix 2 1)
            (picardDeligneHom z) := by
      simpa using (similitude_guPicardBallEquivSig21
        (guPicardBallEquivSig21.symm (picardDeligneHom z))).symm
    change 0 < (UnitarySimilitude.similitude PicardBall.H
      (guPicardBallEquivSig21.symm (picardDeligneHom z)) : ℂ).re
    rw [hsim, similitude_picardDeligneHom, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr z.ne_zero

/-- The pulled-back Deligne torus element in `GU(PicardBall.H)` fixes the basepoint
`(0, -1) ∈ PicardBall.ball` under `PicardBall.rawAct`. -/
theorem guPicardBallEquivSig21_symm_deligne_fixes_origin (z : ℂˣ) :
    PicardBall.rawAct
        ((guPicardBallEquivSig21.symm (picardDeligneHom z)).1 : Matrix (Fin 3) (Fin 3) ℂ)
        ((0 : ℂ), (-1 : ℂ)) =
      ((0 : ℂ), (-1 : ℂ)) := by
  set g : Matrix (Fin 3) (Fin 3) ℂ :=
    ((guPicardBallEquivSig21.symm (picardDeligneHom z)).1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hg : g = picardCayleyMat * sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ)) * picardCayleyMatᴴ := by
    simp [g]
  have htwo : invSqrtTwoC * (invSqrtTwoC + invSqrtTwoC) = 1 := by
    calc
      invSqrtTwoC * (invSqrtTwoC + invSqrtTwoC)
          = invSqrtTwoC * invSqrtTwoC + invSqrtTwoC * invSqrtTwoC := by ring
      _ = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [invSqrtTwoC_sq]
      _ = 1 := by norm_num
  have h1 : picardCayleyMatᴴ *ᵥ PicardBall.projLift ((0 : ℂ), (-1 : ℂ)) =
      ![0, 0, -invSqrtTwoC + -invSqrtTwoC] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.conjTranspose_apply,
        picardCayleyMat_apply, conj_invSqrtTwoC]
  have h2 : sigDiagMatrix 2 1 (z : ℂ) (star (z : ℂ)) *ᵥ ![0, 0, -invSqrtTwoC + -invSqrtTwoC] =
      ![0, 0, -((invSqrtTwoC + invSqrtTwoC) * star (z : ℂ))] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, sigDiagMatrix_two_one_apply]
    ring
  have h3 : picardCayleyMat *ᵥ ![0, 0, -((invSqrtTwoC + invSqrtTwoC) * star (z : ℂ))] =
      star (z : ℂ) • PicardBall.projLift ((0 : ℂ), (-1 : ℂ)) := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, picardCayleyMat_apply,
        ← mul_assoc, htwo]
  have hvec : g *ᵥ PicardBall.projLift ((0 : ℂ), (-1 : ℂ)) =
      star (z : ℂ) • PicardBall.projLift ((0 : ℂ), (-1 : ℂ)) := by
    rw [hg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2, h3]
  have hden : PicardBall.denom g ((0 : ℂ), (-1 : ℂ)) = star (z : ℂ) := by
    rw [← PicardBall.mulVec_projLift_one, hvec]
    simp
  have hstar_ne : star (z : ℂ) ≠ 0 := by simp
  apply PicardBall.projLift_injective
  rw [PicardBall.projLift_rawAct (by rw [hden]; exact hstar_ne), hvec, hden, smul_smul,
    inv_mul_cancel₀ hstar_ne, one_smul]

end ArchimedeanCayleyAndDeligne

section SplitPrimeDecomposition

variable (R : Type u) [CommRing R]

/-- The Witt-basis signature-`(2, 1)` symmetric form `!![0, 1, 0; 1, 0, 0; 0, 0, 1]` over an
arbitrary commutative ring `R`. -/
@[expose]
def picardWittForm : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- Entrywise evaluation of `picardWittForm R`. -/
@[simp]
theorem picardWittForm_apply (i j : Fin 3) :
    picardWittForm R i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `picardWittForm R` is symmetric. -/
@[simp]
theorem picardWittForm_transpose : (picardWittForm R)ᵀ = picardWittForm R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `picardWittForm R` is involutive: `picardWittForm R * picardWittForm R = 1`. -/
@[simp]
theorem picardWittForm_mul_self : picardWittForm R * picardWittForm R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Over `ℂ`, `picardWittForm ℂ` coincides with `PicardBall.H`. -/
@[simp]
theorem picardWittForm_complex : picardWittForm ℂ = PicardBall.H := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `picardWittForm R` bundled as an involutive element of `GL (Fin 3) R`. -/
@[expose]
def picardWittGL : GL (Fin 3) R :=
  ⟨picardWittForm R, picardWittForm R, picardWittForm_mul_self R, picardWittForm_mul_self R⟩

/-- `picardWittGL R` is involutive in `GL (Fin 3) R`. -/
@[simp]
theorem picardWittGL_mul_self : picardWittGL R * picardWittGL R = 1 :=
  Units.ext (picardWittForm_mul_self R)

/-- Split-prime similitude unitary isomorphism
`GU(SwapProd.skewForm (picardWittForm R)) ≃* GL (Fin 3) R × Rˣ` over any commutative ring `R`. -/
@[expose]
noncomputable def picardSplitGUEquiv :
    UnitarySimilitude.GU (UnitarySimilitude.SwapProd.skewForm (picardWittForm R)) ≃*
      GL (Fin 3) R × Rˣ :=
  UnitarySimilitude.guSwapProdMulEquiv (picardWittGL R)

/-- Split-prime unitary isomorphism
`U(SwapProd.skewForm (picardWittForm R)) ≃* GL (Fin 3) R` over any commutative ring `R`. -/
@[expose]
def picardSplitUEquiv :
    UnitarySimilitude.U (UnitarySimilitude.SwapProd.skewForm (picardWittForm R)) ≃*
      GL (Fin 3) R :=
  UnitarySimilitude.uSwapProdMulEquiv (picardWittGL R)

/-- First projection of `picardSplitGUEquiv R` is base change along the first coordinate
projection `SwapProd.fstRingHom`. -/
@[simp]
theorem picardSplitGUEquiv_apply_fst
    (g : UnitarySimilitude.GU (UnitarySimilitude.SwapProd.skewForm (picardWittForm R))) :
    (picardSplitGUEquiv R g).1 =
      GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) g.1 :=
  UnitarySimilitude.guSwapProdMulEquiv_apply_fst (picardWittGL R) g

/-- Second projection of `picardSplitGUEquiv R` is the first-coordinate projection of the
similitude multiplier. -/
@[simp]
theorem picardSplitGUEquiv_apply_snd
    (g : UnitarySimilitude.GU (UnitarySimilitude.SwapProd.skewForm (picardWittForm R))) :
    (picardSplitGUEquiv R g).2 =
      Units.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)).toMonoidHom
        (UnitarySimilitude.similitude
          (UnitarySimilitude.SwapProd.skewForm (picardWittGL R : Matrix (Fin 3) (Fin 3) R)) g) :=
  UnitarySimilitude.guSwapProdMulEquiv_apply_snd (picardWittGL R) g

/-- Underlying `GL (Fin 3) (SwapProd R)` element of `(picardSplitGUEquiv R).symm p`. -/
@[simp]
theorem picardSplitGUEquiv_symm_coe (p : GL (Fin 3) R × Rˣ) :
    ((picardSplitGUEquiv R).symm p).1 =
      UnitarySimilitude.SwapProd.pairGL p.1
        (UnitarySimilitude.splitCompanionGL (picardWittGL R) p.1 p.2) :=
  UnitarySimilitude.guSwapProdMulEquiv_symm_coe (picardWittGL R) p

/-- Evaluation of `picardSplitUEquiv R` is base change along `SwapProd.fstRingHom`. -/
@[simp]
theorem picardSplitUEquiv_apply
    (g : UnitarySimilitude.U (UnitarySimilitude.SwapProd.skewForm (picardWittForm R))) :
    picardSplitUEquiv R g =
      GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) g.1 :=
  UnitarySimilitude.uSwapProdMulEquiv_apply (picardWittGL R) g

/-- Underlying `GL (Fin 3) (SwapProd R)` element of `(picardSplitUEquiv R).symm g₁`. -/
@[simp]
theorem picardSplitUEquiv_symm_coe (g₁ : GL (Fin 3) R) :
    ((picardSplitUEquiv R).symm g₁).1 =
      UnitarySimilitude.SwapProd.pairGL g₁
        (UnitarySimilitude.splitCompanionGL (picardWittGL R) g₁ 1) :=
  UnitarySimilitude.uSwapProdMulEquiv_symm_coe (picardWittGL R) g₁

end SplitPrimeDecomposition

/-! ### 4. Private Non-Degenerate and Sharpness Witnesses -/

section Witnesses

private example :
    let act : QuadraticEndAction ℂ (2 + 1) :=
      { op := sigDiagMatrix 2 1 Complex.I (-Complex.I)
        tr := 0
        nm := 1
        cayley_eq := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [sigDiagMatrix_two_one_apply, Matrix.mul_apply] }
    HasKottwitzSignature 2 1 Complex.I (-Complex.I) act ∧
      act.op.trace = Complex.I ∧ act.op.det = Complex.I := by
  intro act
  have hsig : HasKottwitzSignature 2 1 Complex.I (-Complex.I) act :=
    ⟨by simp [act], by simp [act], satisfiesKottwitzDet_sigDiagMatrix 2 1 Complex.I (-Complex.I)⟩
  refine ⟨hsig, ?_, ?_⟩
  · have htr := trace_of_satisfiesKottwitzDet hsig.2.2
    rw [htr]; norm_num; ring
  · have hdet := det_of_satisfiesKottwitzDet hsig.2.2
    rw [hdet]; simp

private example :
    let act : QuadraticEndAction (ZMod 5) (2 + 1) :=
      { op := sigDiagMatrix 2 1 (2 : ZMod 5) 3
        tr := 0
        nm := 1
        cayley_eq := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            decide +kernel }
    let u : (ZMod 5)ˣ := ⟨4, 4, by decide, by decide⟩
    HasKottwitzSignature 2 1 (2 : ZMod 5) 3 act ∧
      act.ePlus 3 u + act.eMinus 2 u = 1 ∧
      act.ePlus 3 u * act.ePlus 3 u = act.ePlus 3 u ∧
      (act.ePlus 3 u).trace = (2 : ZMod 5) ∧
      (act.eMinus 2 u).trace = (1 : ZMod 5) := by
  intro act u
  have hsig : HasKottwitzSignature 2 1 (2 : ZMod 5) 3 act :=
    ⟨by decide, by decide, satisfiesKottwitzDet_sigDiagMatrix 2 1 (2 : ZMod 5) 3⟩
  have hu : (u : ZMod 5) = 2 - 3 := by decide
  exact ⟨hsig, act.ePlus_add_eMinus hu, act.ePlus_mul_ePlus hsig.1 hsig.2.1 hu,
    hsig.trace_ePlus hu, hsig.trace_eMinus hu⟩

private example :
    ¬ SatisfiesKottwitzDet 2 1 (2 : ZMod 5) 3 (sigDiagMatrix 1 2 (2 : ZMod 5) 3) := by
  intro h
  have h1 : (sigDiagMatrix 1 2 (2 : ZMod 5) 3).charpoly = kottwitzCharPoly 1 2 (2 : ZMod 5) 3 :=
    satisfiesKottwitzDet_sigDiagMatrix 1 2 (2 : ZMod 5) 3
  have heq : kottwitzCharPoly 2 1 (2 : ZMod 5) 3 = kottwitzCharPoly 2 1 3 2 := by
    calc
      kottwitzCharPoly 2 1 (2 : ZMod 5) 3 = (sigDiagMatrix 1 2 (2 : ZMod 5) 3).charpoly := h.symm
      _ = kottwitzCharPoly 1 2 (2 : ZMod 5) 3 := h1
      _ = kottwitzCharPoly 2 1 3 2 := kottwitzCharPoly_swap 2 1 3 2
  exact kottwitzCharPoly_ne_swap_of_ne (p := 2) (q := 1) (a := (2 : ZMod 5)) (b := 3)
    (by decide) heq

end Witnesses

end PaperLib.PicardPelShimura
