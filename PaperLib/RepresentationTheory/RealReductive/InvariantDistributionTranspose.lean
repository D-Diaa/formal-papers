module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermitian Transposition and Invariant Functionals for Unitary Pairs

Concrete matrix and linear-functional formalization of the Gelfand-Kazhdan anti-involution
criterion of Aizenbud, Gourevitch, Rallis, and Schiffmann (2010) and Sun and Zhu (2012) for
codimension-one unitary pairs $U(V_0) \subset U(V_1)$.

For an involutive real-symmetric Hermitian Gram matrix $J$ defining $U(J)$ and $\mathfrak{u}(J)$,
the map $\tau_J(M) = J M^T J$ is an associative anti-involution agreeing on $U(J)$ with
$g \mapsto \overline{g}^{-1}$, preserving $U(J)$, $\mathfrak{u}(J)$, $J$-Hermitian matrices,
polynomial traces $\mathrm{tr}(X^k)$, and nilpotent cones, and commuting with codimension-one
bordered embeddings. Bordered block decomposition aligns $J$-Hermitian and skew-Hermitian matrices
(and Cayley transforms) to $\tau_J(X)$ via $U(J_0)$-conjugation, including unconditional diagonal
phase alignment over $\mathbb{C}$, yielding $\tau_J$-invariance of $\mathrm{Ad}(U(J_0))$-invariant
functionals, characteristic-zero skew vanishing, and ground realizations and sharpness witnesses.
-/

open Matrix

@[expose] public section

namespace RepresentationTheory.RealReductive.InvariantDistributionTranspose

/-! ### 1. Signature Gram Matrices and Pseudo-Unitary Preservation -/

section SignatureAndUnitary

/-- Diagonal sign entry $+1$ on the first `p` indices and $-1$ on the last `q` indices. -/
def signatureSign {R : Type*} [Ring R] (p q : ℕ) (i : Fin (p + q)) : R :=
  if i.val < p then 1 else -1

/-- Every diagonal sign entry of `signatureSign` squares to `1`. -/
@[scoped simp]
theorem signatureSign_sq {R : Type*} [Ring R] (p q : ℕ) (i : Fin (p + q)) :
    signatureSign (R := R) p q i * signatureSign p q i = 1 := by
  unfold signatureSign
  split_ifs with h
  · exact mul_one 1
  · rw [neg_mul_neg, mul_one]

private theorem signatureSign_star {R : Type*} [Ring R] [StarRing R] (p q : ℕ)
    (i : Fin (p + q)) : star (signatureSign (R := R) p q i) = signatureSign p q i := by
  unfold signatureSign
  split_ifs with h
  · exact star_one R
  · rw [star_neg, star_one]

/-- Concrete diagonal signature Gram matrix $I_{p, q}$ on `Fin (p + q)`. -/
def signatureGram (R : Type*) [Ring R] (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) R :=
  Matrix.diagonal (signatureSign p q)

private theorem signatureGram_transpose {R : Type*} [Ring R] (p q : ℕ) :
    (signatureGram R p q).transpose = signatureGram R p q :=
  Matrix.diagonal_transpose (signatureSign p q)

/-- The signature Gram matrix $I_{p, q}$ is Hermitian under conjugate transposition. -/
@[scoped simp]
theorem signatureGram_conj {R : Type*} [Ring R] [StarRing R] (p q : ℕ) :
    (signatureGram R p q).conjTranspose = signatureGram R p q := by
  rw [signatureGram, Matrix.diagonal_conjTranspose]
  exact congrArg Matrix.diagonal (funext (signatureSign_star p q))

/-- The signature Gram matrix $I_{p, q}$ is involutive under matrix multiplication. -/
@[scoped simp]
theorem signatureGram_mul_self {R : Type*} [Ring R] (p q : ℕ) :
    signatureGram R p q * signatureGram R p q = 1 := by
  rw [signatureGram, Matrix.diagonal_mul_diagonal]
  have hsq : (fun i => signatureSign (R := R) p q i * signatureSign p q i) = fun _ => 1 :=
    funext (signatureSign_sq p q)
  rw [hsq, Matrix.diagonal_one]

/-- The determinant of $I_{p, q}$ equals $(-1)^q$ and is a unit in every commutative ring. -/
theorem signatureGram_det {R : Type*} [CommRing R] (p q : ℕ) :
    (signatureGram R p q).det = (-1 : R) ^ q ∧ IsUnit (signatureGram R p q).det := by
  have hdet : (signatureGram R p q).det = (-1 : R) ^ q := by
    rw [signatureGram, Matrix.det_diagonal, Fin.prod_univ_add]
    have hp : (∏ i : Fin p, signatureSign (R := R) p q (Fin.castAdd q i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [signatureSign, Fin.val_castAdd, i.isLt]
    have hconst : ∀ j : Fin q, signatureSign (R := R) p q (Fin.natAdd p j) = -1 := fun j => by
      simp [signatureSign, Fin.val_natAdd]
    rw [hp, one_mul]
    simp [hconst]
  exact ⟨hdet, hdet ▸ IsUnit.pow q isUnit_one.neg⟩

/-- Predicate that `J` is a Hermitian, symmetric, involutive Gram matrix. -/
def IsInvolutiveGram {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (J : Matrix (Fin m) (Fin m) R) : Prop :=
  J.conjTranspose = J ∧ J.transpose = J ∧ J * J = 1

/-- Every signature Gram matrix `signatureGram R p q` is an involutive Gram matrix. -/
theorem isInvolutiveGram_sig {R : Type*} [Ring R] [StarRing R] (p q : ℕ) :
    IsInvolutiveGram (signatureGram R p q) :=
  ⟨signatureGram_conj p q, signatureGram_transpose p q, signatureGram_mul_self p q⟩

/-- Predicate that a matrix `g` preserves the Hermitian form `J` ($g^* J g = J$). -/
def IsGramUnitary {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (J g : Matrix (Fin m) (Fin m) R) : Prop :=
  g.conjTranspose * J * g = J

/-- The identity matrix preserves every Gram matrix `J`. -/
theorem isGramUnitary_one {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (J : Matrix (Fin m) (Fin m) R) : IsGramUnitary J 1 := by
  simp [IsGramUnitary]

/-- `IsGramUnitary J` is closed under matrix multiplication. -/
theorem isGramUnitary_mul {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J g h : Matrix (Fin m) (Fin m) R} (hg : IsGramUnitary J g) (hh : IsGramUnitary J h) :
    IsGramUnitary J (g * h) := by
  unfold IsGramUnitary at hg hh ⊢
  calc
    (g * h).conjTranspose * J * (g * h) = h.conjTranspose * (g.conjTranspose * J * g) * h := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = J := by rw [hg, hh]

private theorem eq_unit_inv_of_mul {M : Type*} [Monoid M] {a : M} {u : Mˣ} (h : a * u.val = 1) :
    a = (u⁻¹).val := by
  calc
    a = (a * u.val) * (u⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (u⁻¹).val := by rw [h, one_mul]

/-- For an invertible matrix unit `u` preserving `J`, its inverse equals $J u^* J$. -/
theorem unitary_inv_eq {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val) :
    (u⁻¹).val = J * u.val.conjTranspose * J := by
  symm
  apply eq_unit_inv_of_mul
  calc
    (J * u.val.conjTranspose * J) * u.val = J * (u.val.conjTranspose * J * u.val) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu, hJ.2.2]

private theorem unitary_inv_conj_mul {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val) :
    (u⁻¹).val.conjTranspose * J = J * u.val := by
  rw [unitary_inv_eq hJ hu, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hJ.1]
  simp only [Matrix.mul_assoc, hJ.2.2, Matrix.mul_one]

private theorem unitary_conj_mul {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val) :
    u.val.conjTranspose * J = J * (u⁻¹).val := by
  calc
    u.val.conjTranspose * J = (J * J) * u.val.conjTranspose * J := by rw [hJ.2.2, Matrix.one_mul]
    _ = J * (u⁻¹).val := by
      rw [unitary_inv_eq hJ hu]
      simp only [Matrix.mul_assoc]

/-- `IsGramUnitary J` is closed under inversion of matrix units. -/
theorem isGramUnitary_inv {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val) :
    IsGramUnitary J (u⁻¹).val := by
  have hmul : u.val * (J * u.val.conjTranspose * J) = 1 := by
    rw [← unitary_inv_eq hJ hu, Units.mul_inv]
  have hdual : u.val * J * u.val.conjTranspose = J := by
    calc
      u.val * J * u.val.conjTranspose = (u.val * (J * u.val.conjTranspose * J)) * J := by
        simp only [Matrix.mul_assoc, hJ.2.2, Matrix.mul_one]
      _ = J := by rw [hmul, Matrix.one_mul]
  unfold IsGramUnitary
  rw [unitary_inv_conj_mul hJ hu, unitary_inv_eq hJ hu]
  calc
    (J * u.val) * (J * u.val.conjTranspose * J)
      = J * (u.val * J * u.val.conjTranspose) * J := by simp only [Matrix.mul_assoc]
    _ = J := by rw [hdual, hJ.2.2, Matrix.one_mul]

/-- Skew-Hermitian Lie algebra predicate $X^* J + J X = 0$ defining $\mathfrak{u}(J)$. -/
def IsGramSkew {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (J X : Matrix (Fin m) (Fin m) R) : Prop :=
  X.conjTranspose * J + J * X = 0

/-- $J$-Hermitian ($J$-self-adjoint) matrix predicate $X^* J = J X$. -/
def IsGramHermitian {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (J X : Matrix (Fin m) (Fin m) R) : Prop :=
  X.conjTranspose * J = J * X

/-- Associative commutator Lie bracket $[X, Y] = X Y - Y X$. -/
def lieBracket {R : Type*} [Ring R] {m : ℕ} (X Y : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  X * Y - Y * X

/-- Matrix adjoint action $\mathrm{Ad}(u)(X) = u X u^{-1}$ of a matrix unit `u`. -/
def adjointAct {R : Type*} [Ring R] {m : ℕ}
    (u : (Matrix (Fin m) (Fin m) R)ˣ) (X : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  u.val * X * (u⁻¹).val

/-- $\mathfrak{u}(J)$ is closed under matrix addition. -/
theorem isGramSkew_add {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J X Y : Matrix (Fin m) (Fin m) R} (hX : IsGramSkew J X) (hY : IsGramSkew J Y) :
    IsGramSkew J (X + Y) := by
  unfold IsGramSkew at hX hY ⊢
  calc
    (X + Y).conjTranspose * J + J * (X + Y)
      = (X.conjTranspose * J + J * X) + (Y.conjTranspose * J + J * Y) := by
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
        abel
    _ = 0 := by rw [hX, hY, add_zero]

private theorem isGramSkew_neg {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J X : Matrix (Fin m) (Fin m) R} (hX : IsGramSkew J X) : IsGramSkew J (-X) := by
  unfold IsGramSkew at hX ⊢
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hX, neg_zero]

/-- $\mathfrak{u}(J)$ is closed under `lieBracket`. -/
theorem isGramSkew_lieBracket {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J X Y : Matrix (Fin m) (Fin m) R} (hX : IsGramSkew J X) (hY : IsGramSkew J Y) :
    IsGramSkew J (lieBracket X Y) := by
  have hXJ : X.conjTranspose * J = -(J * X) := eq_neg_of_add_eq_zero_left hX
  have hYJ : Y.conjTranspose * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
  have hYX : Y.conjTranspose * (X.conjTranspose * J) = J * (Y * X) := by
    rw [hXJ, Matrix.mul_neg, ← Matrix.mul_assoc, hYJ, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hXY : X.conjTranspose * (Y.conjTranspose * J) = J * (X * Y) := by
    rw [hYJ, Matrix.mul_neg, ← Matrix.mul_assoc, hXJ, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  unfold IsGramSkew lieBracket
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc, hYX, hXY]
  abel

/-- $\mathfrak{u}(J)$ is preserved by `adjointAct u` for every unitary matrix unit `u`. -/
theorem isGramSkew_adjointAct {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J X : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val) (hX : IsGramSkew J X) :
    IsGramSkew J (adjointAct u X) := by
  unfold IsGramSkew adjointAct
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    (u⁻¹).val.conjTranspose * (X.conjTranspose * u.val.conjTranspose) * J +
        J * (u.val * X * (u⁻¹).val)
      = (u⁻¹).val.conjTranspose * X.conjTranspose * (u.val.conjTranspose * J) +
          (J * u.val) * X * (u⁻¹).val := by simp only [Matrix.mul_assoc]
    _ = (u⁻¹).val.conjTranspose * (X.conjTranspose * J + J * X) * (u⁻¹).val := by
        rw [unitary_conj_mul hJ hu, ← unitary_inv_conj_mul hJ hu]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

/-- The $J$-Hermitian space is preserved by `adjointAct u` for every unitary matrix unit `u`. -/
theorem isGramHermitian_adjoint {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J X : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val)
    (hX : IsGramHermitian J X) : IsGramHermitian J (adjointAct u X) := by
  unfold IsGramHermitian at hX ⊢
  unfold adjointAct
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    (u⁻¹).val.conjTranspose * (X.conjTranspose * u.val.conjTranspose) * J
      = (u⁻¹).val.conjTranspose * X.conjTranspose * (u.val.conjTranspose * J) := by
        simp only [Matrix.mul_assoc]
    _ = ((u⁻¹).val.conjTranspose * J) * X * (u⁻¹).val := by
        rw [unitary_conj_mul hJ hu]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (u⁻¹).val.conjTranspose, hX, ← Matrix.mul_assoc]
    _ = J * (u.val * X * (u⁻¹).val) := by
        rw [unitary_inv_conj_mul hJ hu]
        simp only [Matrix.mul_assoc]

private theorem isGramHermitian_diag {R : Type*} [CommRing R] [StarRing R] (p q : ℕ)
    {d : Fin (p + q) → R} (hd : ∀ i, star (d i) = d i) :
    IsGramHermitian (signatureGram R p q) (Matrix.diagonal d) := by
  unfold IsGramHermitian signatureGram
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => by rw [Pi.star_apply, hd i, mul_comm])

/-- Cayley transform $(1 + X)(1 - X)^{-1}$ associated to `X` and a unit `u` for $1 - X$. -/
def cayleyOfSkew {R : Type*} [Ring R] {m : ℕ}
    (X : Matrix (Fin m) (Fin m) R) (u : (Matrix (Fin m) (Fin m) R)ˣ) :
    Matrix (Fin m) (Fin m) R :=
  (1 + X) * (u⁻¹).val

/-- The Cayley transform of any $X \in \mathfrak{u}(J)$ with invertible $1 - X$ preserves $J$. -/
theorem isGramUnitary_cayley {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J X : Matrix (Fin m) (Fin m) R} (hX : IsGramSkew J X)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : u.val = 1 - X) :
    IsGramUnitary J (cayleyOfSkew X u) := by
  have hXJ : X.conjTranspose * J = -(J * X) := eq_neg_of_add_eq_zero_left hX
  have hplus : (1 + X).conjTranspose * J = J * u.val := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.one_mul,
      hXJ, hu, Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]
  have hminus : u.val.conjTranspose * J = J * (1 + X) := by
    rw [hu, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
      hXJ, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one]
  have hcomm : u.val * (1 + X) = (1 + X) * u.val := by
    rw [hu]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have hcore : (1 + X).conjTranspose * J * (1 + X) = u.val.conjTranspose * J * u.val := by
    rw [hplus, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hminus]
  have hl : (u⁻¹).val.conjTranspose * u.val.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  unfold IsGramUnitary cayleyOfSkew
  rw [Matrix.conjTranspose_mul]
  calc
    (u⁻¹).val.conjTranspose * (1 + X).conjTranspose * J * ((1 + X) * (u⁻¹).val)
      = (u⁻¹).val.conjTranspose * ((1 + X).conjTranspose * J * (1 + X)) * (u⁻¹).val := by
        simp only [Matrix.mul_assoc]
    _ = ((u⁻¹).val.conjTranspose * u.val.conjTranspose) * J * (u.val * (u⁻¹).val) := by
        rw [hcore]
        simp only [Matrix.mul_assoc]
    _ = J := by rw [hl, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

end SignatureAndUnitary

/-! ### 2. Entrywise Star Automorphism and Gelfand-Kazhdan Anti-Involution -/

section AntiInvolution

/-- Entrywise `star` map $\sigma(M)_{i, j} = \star(M_{i, j})$ on square matrices. -/
def entryStar {R : Type*} [Star R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  M.conjTranspose.transpose

private theorem entryStar_apply {R : Type*} [Star R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) : entryStar M i j = star (M i j) := rfl

/-- `entryStar` is an involution on square matrices. -/
@[scoped simp]
theorem entryStar_involutive {R : Type*} [InvolutiveStar R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : entryStar (entryStar M) = M :=
  Matrix.ext fun i j => star_star (M i j)

private theorem entryStar_conjTranspose {R : Type*} [InvolutiveStar R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : (entryStar M).conjTranspose = M.transpose :=
  Matrix.ext fun i j => star_star (M j i)

/-- Over a commutative `StarRing`, `entryStar` is multiplicative. -/
theorem entryStar_mul {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) R) : entryStar (M * N) = entryStar M * entryStar N := by
  rw [entryStar, Matrix.conjTranspose_mul, Matrix.transpose_mul]
  rfl

private theorem entryStar_gram {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) : entryStar J = J := by
  rw [entryStar, hJ.1, hJ.2.1]

/-- Over a commutative `StarRing`, `entryStar` preserves `IsGramUnitary J`. -/
theorem isGramUnitary_entryStar {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J g : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) (hg : IsGramUnitary J g) :
    IsGramUnitary J (entryStar g) := by
  unfold IsGramUnitary
  rw [entryStar_conjTranspose]
  calc
    g.transpose * J * entryStar g = (g.conjTranspose * J * g).transpose := by
      rw [entryStar, Matrix.transpose_mul, Matrix.transpose_mul, hJ.2.1, Matrix.mul_assoc]
    _ = J := by rw [hg, hJ.2.1]

/-- Over a commutative `StarRing`, `entryStar` preserves the Lie algebra `IsGramSkew J`. -/
theorem isGramSkew_entryStar {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J X : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) (hX : IsGramSkew J X) :
    IsGramSkew J (entryStar X) := by
  unfold IsGramSkew
  rw [entryStar_conjTranspose]
  calc
    X.transpose * J + J * entryStar X = (J * X + X.conjTranspose * J).transpose := by
      rw [entryStar, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hJ.2.1]
    _ = 0 := by rw [add_comm, hX, Matrix.transpose_zero]

/-- Concrete Gelfand-Kazhdan anti-involution $\tau_J(M) = J M^T J$. -/
def tauMap {R : Type*} [Ring R] {m : ℕ}
    (J M : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  J * M.transpose * J

/-- `tauMap J` is an involution whenever `J` is an involutive Gram matrix. -/
@[scoped simp]
theorem tauMap_involutive {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) (M : Matrix (Fin m) (Fin m) R) :
    tauMap J (tauMap J M) = M := by
  unfold tauMap
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJ.2.1]
  calc
    J * (J * (M * J)) * J = (J * J) * M * (J * J) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hJ.2.2, Matrix.one_mul, Matrix.mul_one]

private theorem tauMap_one {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) : tauMap J 1 = 1 := by
  rw [tauMap, Matrix.transpose_one, Matrix.mul_one, hJ.2.2]

private theorem tauMap_add {R : Type*} [Ring R] {m : ℕ}
    (J M N : Matrix (Fin m) (Fin m) R) : tauMap J (M + N) = tauMap J M + tauMap J N := by
  rw [tauMap, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  rfl

/-- Over a commutative ring, `tauMap J` reverses products: $\tau_J(M N) = \tau_J(N)\tau_J(M)$. -/
theorem tauMap_mul {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    (M N : Matrix (Fin m) (Fin m) R) : tauMap J (M * N) = tauMap J N * tauMap J M := by
  unfold tauMap
  rw [Matrix.transpose_mul]
  calc
    J * (N.transpose * M.transpose) * J = J * N.transpose * (J * J) * M.transpose * J := by
      rw [hJ.2.2, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = (J * N.transpose * J) * (J * M.transpose * J) := by simp only [Matrix.mul_assoc]

/-- `tauMap J` commutes with matrix powers: $\tau_J(M^k) = \tau_J(M)^k$. -/
theorem tauMap_pow {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    (M : Matrix (Fin m) (Fin m) R) (k : ℕ) : tauMap J (M ^ k) = (tauMap J M) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, tauMap_one hJ]
  | succ k ih => rw [pow_succ', tauMap_mul hJ, ih, pow_succ]

/-- `tauMap J` negates the commutator bracket: $\tau_J([X, Y]) = -[\tau_J(X), \tau_J(Y)]$. -/
theorem tauMap_lieBracket {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    (X Y : Matrix (Fin m) (Fin m) R) :
    tauMap J (lieBracket X Y) = -lieBracket (tauMap J X) (tauMap J Y) := by
  have hsub : tauMap J (X * Y - Y * X) = tauMap J (X * Y) - tauMap J (Y * X) := by
    simp only [tauMap, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [lieBracket, hsub, tauMap_mul hJ, tauMap_mul hJ, lieBracket, neg_sub]

/-- For $g \in U(J)$, $\tau_J(g)\,\overline{g} = 1$, and for units $u \in U(J)$,
$\tau_J(u) = \overline{u}^{-1}$. -/
theorem tauMap_eq_entryStar_inv {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val) :
    tauMap J u.val * entryStar u.val = 1 ∧ tauMap J u.val = entryStar (u⁻¹).val := by
  refine ⟨?_, ?_⟩
  · unfold tauMap entryStar
    calc
      (J * u.val.transpose * J) * u.val.conjTranspose.transpose
        = J * (u.val.conjTranspose * J * u.val).transpose := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ.2.1]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, hJ.2.1, hJ.2.2]
  · rw [unitary_inv_eq hJ hu, entryStar_mul, entryStar_mul, entryStar_gram hJ]
    unfold tauMap entryStar
    rw [Matrix.conjTranspose_conjTranspose]

/-- `tauMap J` preserves `IsGramUnitary J` on invertible units. -/
theorem isGramUnitary_tauMap {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    {u : (Matrix (Fin m) (Fin m) R)ˣ} (hu : IsGramUnitary J u.val) :
    IsGramUnitary J (tauMap J u.val) := by
  rw [(tauMap_eq_entryStar_inv hJ hu).2]
  exact isGramUnitary_entryStar hJ (isGramUnitary_inv hJ hu)

/-- `tauMap J` preserves the skew-Hermitian Lie algebra `IsGramSkew J`. -/
theorem isGramSkew_tauMap {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J X : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) (hX : IsGramSkew J X) :
    IsGramSkew J (tauMap J X) := by
  have htr : J * entryStar X + X.transpose * J = 0 := by
    have h0 := congrArg Matrix.transpose hX
    rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hJ.2.1,
      Matrix.transpose_zero] at h0
  have hXJ : X.transpose * J = -(J * entryStar X) := eq_neg_of_add_eq_zero_right htr
  have hneg : tauMap J X = -entryStar X := by
    rw [tauMap, Matrix.mul_assoc, hXJ, Matrix.mul_neg, ← Matrix.mul_assoc, hJ.2.2, Matrix.one_mul]
  rw [hneg]
  exact isGramSkew_neg (isGramSkew_entryStar hJ hX)

/-- `tauMap J` preserves the $J$-Hermitian space `IsGramHermitian J`. -/
theorem isGramHermitian_tauMap {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J X : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) (hX : IsGramHermitian J X) :
    IsGramHermitian J (tauMap J X) := by
  have htr : J * entryStar X = X.transpose * J := by
    have h0 := congrArg Matrix.transpose hX
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hJ.2.1] at h0
  have hconj : X.transpose.conjTranspose = entryStar X := rfl
  unfold IsGramHermitian tauMap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJ.1, hconj]
  calc
    J * (entryStar X * J) * J = (J * entryStar X) * (J * J) := by simp only [Matrix.mul_assoc]
    _ = X.transpose * J := by rw [hJ.2.2, Matrix.mul_one, htr]
    _ = J * (J * X.transpose * J) := by
      rw [← Matrix.one_mul (X.transpose * J), ← hJ.2.2]
      simp only [Matrix.mul_assoc]

end AntiInvolution

/-! ### 3. Codimension-One Bordered Decomposition, Orbit Matching, and Spectral Invariants -/

section BorderedOrbitMatching

/-- Codimension-one bordered $(n + 1) \times (n + 1)$ matrix from `(c, r, v, A)`. -/
def borderMat {R : Type*} {n : ℕ}
    (c : R) (r v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases c r j) (fun i' => Fin.cases (v i') (fun j' => A i' j') j) i

/-- Head `(0, 0)` scalar entry of a bordered matrix on `Fin (n + 1)`. -/
def headEntry {R : Type*} {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R := M 0 0

/-- Top border row `j ↦ M 0 j.succ` of a bordered matrix on `Fin (n + 1)`. -/
def topBorder {R : Type*} {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun j => M 0 j.succ

/-- Left border column `i ↦ M i.succ 0` of a bordered matrix on `Fin (n + 1)`. -/
def leftBorder {R : Type*} {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun i => M i.succ 0

/-- Lower-right $n \times n$ tail block `i j ↦ M i.succ j.succ` of a bordered matrix. -/
def tailBlock {R : Type*} {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => M i.succ j.succ

private theorem mat_ext_succ {R : Type*} {n : ℕ} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h00 : M 0 0 = N 0 0) (h0s : ∀ j : Fin n, M 0 j.succ = N 0 j.succ)
    (hs0 : ∀ i : Fin n, M i.succ 0 = N i.succ 0)
    (hss : ∀ i j : Fin n, M i.succ j.succ = N i.succ j.succ) : M = N :=
  Matrix.ext fun i j => Fin.cases (Fin.cases h00 h0s j) (fun i' => Fin.cases (hs0 i') (hss i') j) i

/-- Every $(n + 1) \times (n + 1)$ matrix decomposes into `(headEntry, topBorder, leftBorder,
tailBlock)`. -/
@[scoped simp]
theorem borderMat_eta {R : Type*} {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    borderMat (headEntry M) (topBorder M) (leftBorder M) (tailBlock M) = M :=
  mat_ext_succ rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- Block multiplication law for two codimension-one bordered matrices. -/
theorem borderMat_mul {R : Type*} [Semiring R] {n : ℕ}
    (c₁ : R) (r₁ v₁ : Fin n → R) (A₁ : Matrix (Fin n) (Fin n) R)
    (c₂ : R) (r₂ v₂ : Fin n → R) (A₂ : Matrix (Fin n) (Fin n) R) :
    borderMat c₁ r₁ v₁ A₁ * borderMat c₂ r₂ v₂ A₂ =
      borderMat (c₁ * c₂ + dotProduct r₁ v₂) (fun j => c₁ * r₂ j + vecMul r₁ A₂ j)
        (fun i => v₁ i * c₂ + mulVec A₁ v₂ i) (Matrix.vecMulVec v₁ r₂ + A₁ * A₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  exact Fin.cases (Fin.cases rfl (fun _ => rfl) j) (fun _ => Fin.cases rfl (fun _ => rfl) j) i

private theorem borderMat_transpose {R : Type*} {n : ℕ}
    (c : R) (r v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    (borderMat c r v A).transpose = borderMat c v r A.transpose :=
  mat_ext_succ rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

private theorem borderMat_conjTranspose {R : Type*} [Star R] {n : ℕ}
    (c : R) (r v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    (borderMat c r v A).conjTranspose = borderMat (star c) (star v) (star r) A.conjTranspose :=
  mat_ext_succ rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- Codimension-one orthogonal-sum Gram matrix $\mathrm{diag}(\varepsilon, J_0)$. -/
def borderGram {R : Type*} [Zero R] {n : ℕ}
    (ε : R) (J₀ : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  borderMat ε 0 0 J₀

/-- Codimension-one block embedding $h \mapsto \mathrm{diag}(1, h)$ fixing `0 : Fin (n + 1)`. -/
def embedBlock {R : Type*} [Zero R] [One R] {n : ℕ}
    (h : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  borderMat 1 0 0 h

/-- `borderGram ε J₀` is an involutive Gram matrix when `star ε = ε`, `ε * ε = 1`, and `J₀` is
an involutive Gram matrix. -/
theorem isInvolutiveGram_border {R : Type*} [Ring R] [StarRing R] {n : ℕ}
    {ε : R} (hεs : star ε = ε) (hε2 : ε * ε = 1)
    {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀) :
    IsInvolutiveGram (borderGram ε J₀) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [borderGram, borderMat_conjTranspose, hεs, star_zero, hJ₀.1]
  · rw [borderGram, borderMat_transpose, hJ₀.2.1]
  · rw [borderGram, borderMat_mul, dotProduct_zero, add_zero, hε2, hJ₀.2.2]
    refine mat_ext_succ rfl (fun j => ?_) (fun i => ?_) (fun _ _ => ?_)
    · simp [borderMat, vecMul, dotProduct, Matrix.one_apply, (Fin.succ_ne_zero j).symm]
    · simp [borderMat, mulVec, dotProduct, Matrix.one_apply, Fin.succ_ne_zero]
    · simp [borderMat, vecMulVec, Matrix.one_apply]

/-- `borderGram 1 (signatureGram R p q)` agrees with `signatureGram R (p + 1) q` along the
equivalence `(p + q) + 1 = (p + 1) + q`. -/
theorem borderGram_sig_reindex {R : Type*} [Ring R] (p q : ℕ) :
    borderGram 1 (signatureGram R p q) =
      Matrix.reindex (finCongr (by omega : (p + 1) + q = (p + q) + 1))
        (finCongr (by omega : (p + 1) + q = (p + q) + 1)) (signatureGram R (p + 1) q) := by
  let e := finCongr (by omega : (p + q) + 1 = (p + 1) + q)
  refine mat_ext_succ ?_ (fun j => ?_) (fun i => ?_) (fun i j => ?_)
  · change (1 : R) = signatureGram R (p + 1) q 0 0
    simp [signatureGram, signatureSign]
  · change (0 : R) = signatureGram R (p + 1) q (e 0) (e j.succ)
    exact (Matrix.diagonal_apply_ne _ fun h => (Fin.succ_ne_zero j).symm (e.injective h)).symm
  · change (0 : R) = signatureGram R (p + 1) q (e i.succ) (e 0)
    exact (Matrix.diagonal_apply_ne _ fun h => Fin.succ_ne_zero i (e.injective h)).symm
  · change signatureGram R p q i j = signatureGram R (p + 1) q (e i.succ) (e j.succ)
    unfold signatureGram
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, signatureSign]
      have hval : (e i.succ).val = i.val + 1 := rfl
      rw [hval]
      by_cases hp : i.val < p
      · simp [hp, show i.val + 1 < p + 1 by omega]
      · simp [hp, show ¬ i.val + 1 < p + 1 by omega]
    · have hne : e i.succ ≠ e j.succ := fun h => hij (Fin.succ_injective _ (e.injective h))
      rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hne]

private theorem embedBlock_one {R : Type*} [Semiring R] {n : ℕ} :
    embedBlock (1 : Matrix (Fin n) (Fin n) R) = 1 :=
  mat_ext_succ rfl (fun j => by simp [embedBlock, borderMat, Matrix.one_apply,
      (Fin.succ_ne_zero j).symm])
    (fun _ => by simp [embedBlock, borderMat, Matrix.one_apply, Fin.succ_ne_zero])
    (fun _ _ => by simp [embedBlock, borderMat, Matrix.one_apply])

/-- `embedBlock` is multiplicative. -/
theorem embedBlock_mul {R : Type*} [Semiring R] {n : ℕ} (g h : Matrix (Fin n) (Fin n) R) :
    embedBlock g * embedBlock h = embedBlock (g * h) := by
  unfold embedBlock
  rw [borderMat_mul, mul_one, dotProduct_zero, add_zero]
  exact mat_ext_succ rfl (fun _ => by simp [borderMat, vecMul, dotProduct])
    (fun _ => by simp [borderMat, mulVec, dotProduct])
    (fun _ _ => by simp [borderMat, vecMulVec])

/-- Group-unit lifting of `embedBlock` from `Fin n` units to `Fin (n + 1)` units. -/
def embedUnit {R : Type*} [Semiring R] {n : ℕ}
    (u : (Matrix (Fin n) (Fin n) R)ˣ) : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ where
  val := embedBlock u.val
  inv := embedBlock (u⁻¹).val
  val_inv := by rw [embedBlock_mul, Units.mul_inv, embedBlock_one]
  inv_val := by rw [embedBlock_mul, Units.inv_mul, embedBlock_one]

/-- `embedBlock` maps `U(J₀)` into `U(borderGram ε J₀)`. -/
theorem isGramUnitary_embed {R : Type*} [Ring R] [StarRing R] {n : ℕ}
    (ε : R) {J₀ h : Matrix (Fin n) (Fin n) R} (hh : IsGramUnitary J₀ h) :
    IsGramUnitary (borderGram ε J₀) (embedBlock h) := by
  unfold IsGramUnitary borderGram embedBlock
  rw [borderMat_conjTranspose, star_one, star_zero, borderMat_mul, zero_vecMulVec, zero_add,
    borderMat_mul, vecMulVec_zero, zero_add]
  exact mat_ext_succ (by simp [borderMat, vecMul, dotProduct])
    (fun _ => by simp [borderMat, vecMul, dotProduct])
    (fun _ => by simp [borderMat, mulVec, vecMul, dotProduct])
    (fun i j => congrArg (fun M => M i j) hh)

/-- `tauMap (borderGram ε J₀)` commutes with `embedBlock` when `ε * ε = 1`. -/
theorem tauMap_embedBlock {R : Type*} [CommRing R] {n : ℕ}
    {ε : R} (hε2 : ε * ε = 1) (J₀ h : Matrix (Fin n) (Fin n) R) :
    tauMap (borderGram ε J₀) (embedBlock h) = embedBlock (tauMap J₀ h) := by
  unfold tauMap borderGram embedBlock
  rw [borderMat_transpose, borderMat_mul, zero_vecMulVec, zero_add, borderMat_mul,
    vecMulVec_zero, zero_add]
  exact mat_ext_succ (by simp [borderMat, vecMul, dotProduct, hε2])
    (fun _ => by simp [borderMat, vecMul, dotProduct])
    (fun _ => by simp [borderMat, mulVec, vecMul, dotProduct]) (fun _ _ => rfl)

/-- Explicit block action of `tauMap (borderGram ε J₀)` on any bordered matrix. -/
theorem tauMap_borderMat {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {ε : R} (hε2 : ε * ε = 1) {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀)
    (c : R) (r v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    tauMap (borderGram ε J₀) (borderMat c r v A) =
      borderMat c (ε • mulVec J₀ v) (ε • mulVec J₀ r) (tauMap J₀ A) := by
  unfold tauMap borderGram
  rw [borderMat_transpose, borderMat_mul, zero_vecMulVec, zero_add, borderMat_mul]
  refine mat_ext_succ ?_ (fun j => ?_) (fun i => ?_) (fun _ _ => ?_)
  · simp [borderMat, vecMul, dotProduct]
    linear_combination c * hε2
  · change (ε * c + dotProduct 0 r) * (0 : Fin n → R) j +
        vecMul (fun k => ε * v k + vecMul (0 : Fin n → R) A.transpose k) J₀ j =
      (ε • mulVec J₀ v) j
    have hv : vecMul v J₀ j = mulVec J₀ v j := by rw [← Matrix.mulVec_transpose, hJ₀.2.1]
    simp only [Pi.zero_apply, mul_zero, zero_add, zero_vecMul, add_zero, Pi.smul_apply,
      smul_eq_mul, ← hv]
    simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  · change (0 * c + mulVec J₀ r i) * ε + mulVec (J₀ * A.transpose) 0 i = (ε • mulVec J₀ r) i
    simp only [zero_mul, zero_add, mulVec_zero, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [borderMat, vecMulVec, mulVec, vecMul, dotProduct]

/-- Explicit block action of `adjointAct (embedUnit u)` on any bordered matrix. -/
theorem adjointAct_embedUnit {R : Type*} [Ring R] {n : ℕ} (u : (Matrix (Fin n) (Fin n) R)ˣ)
    (c : R) (r v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    adjointAct (embedUnit u) (borderMat c r v A) =
      borderMat c (vecMul r (u⁻¹).val) (mulVec u.val v) (adjointAct u A) := by
  unfold adjointAct
  change borderMat 1 0 0 u.val * borderMat c r v A * borderMat 1 0 0 (u⁻¹).val = _
  rw [borderMat_mul, zero_vecMulVec, zero_add, borderMat_mul]
  exact mat_ext_succ (by simp [borderMat, vecMul, dotProduct])
    (fun _ => by simp [borderMat, vecMulVec, vecMul, dotProduct])
    (fun _ => by simp [borderMat, vecMulVec, mulVec, vecMul, dotProduct])
    (fun _ _ => by simp [borderMat, vecMulVec, mulVec, vecMul, dotProduct])

private theorem isGramHermitian_borderMat {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {ε c : R} (hεs : star ε = ε) (hε2 : ε * ε = 1) (hc : star c = c)
    {J₀ A : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀) (hA : IsGramHermitian J₀ A)
    (v : Fin n → R) :
    IsGramHermitian (borderGram ε J₀) (borderMat c (ε • mulVec J₀ (star v)) v A) := by
  unfold IsGramHermitian borderGram
  rw [borderMat_conjTranspose, hc, borderMat_mul, borderMat_mul, vecMulVec_zero, zero_vecMulVec,
    zero_add, zero_add, hA]
  refine mat_ext_succ ?_ (fun j => ?_) (fun i => ?_) (fun _ _ => rfl)
  · simp only [borderMat, of_apply, Fin.cases_zero, dotProduct_zero, zero_dotProduct, add_zero]
    exact mul_comm c ε
  · change c * 0 + vecMul (star v) J₀ j = ε * (ε • mulVec J₀ (star v)) j + vecMul 0 A j
    have hv : vecMul (star v) J₀ j = mulVec J₀ (star v) j := by
      rw [← Matrix.mulVec_transpose, hJ₀.2.1]
    simp only [mul_zero, zero_add, zero_vecMul, Pi.zero_apply, add_zero, Pi.smul_apply,
      smul_eq_mul, hv]
    linear_combination -mulVec J₀ (star v) j * hε2
  · change star ((ε • mulVec J₀ (star v)) i) * ε + mulVec A.conjTranspose 0 i =
      0 * c + mulVec J₀ v i
    have hi : star (mulVec J₀ (star v) i) = mulVec J₀ v i := by
      simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hJil : star (J₀ i l) = J₀ i l :=
        (congrArg (fun M => M l i) hJ₀.1).trans (congrArg (fun M => M l i) hJ₀.2.1).symm
      rw [hJil, mul_comm]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, hεs, mulVec_zero, Pi.zero_apply, add_zero,
      zero_mul, zero_add, hi]
    linear_combination mulVec J₀ v i * hε2

private theorem vecMul_mulVec_unitary_inv {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀)
    {u : (Matrix (Fin n) (Fin n) R)ˣ} (hu : IsGramUnitary J₀ u.val) (w : Fin n → R) :
    vecMul (mulVec J₀ w) (u⁻¹).val = mulVec J₀ (mulVec (entryStar u.val) w) := by
  rw [unitary_inv_eq hJ₀ hu, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, hJ₀.2.1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hassoc : J₀ * (u.val.conjTranspose.transpose * J₀) * J₀ = J₀ * entryStar u.val := by
    unfold entryStar
    simp only [Matrix.mul_assoc, hJ₀.2.2, Matrix.mul_one]
  rw [hassoc, ← Matrix.mulVec_mulVec]

private theorem mulVec_entryStar_star {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    mulVec (entryStar M) (star v) = star (mulVec M v) := by
  funext i
  simp only [mulVec, dotProduct, entryStar_apply, Pi.star_apply, star_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [star_mul, mul_comm]

/-- Predicate that a bordered matrix `X` lies in the same $\mathrm{Ad}(U(J_0))$-orbit as
$\tau_J(X)$. -/
def IsTailMatched {R : Type*} [Ring R] [StarRing R] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) R) (J X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  ∃ u : (Matrix (Fin n) (Fin n) R)ˣ,
    IsGramUnitary J₀ u.val ∧ adjointAct (embedUnit u) X = tauMap J X

private theorem topBorder_of_hermitian {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {ε : R} (hε2 : ε * ε = 1) {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀)
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hX : IsGramHermitian (borderGram ε J₀) X) :
    topBorder X = ε • mulVec J₀ (star (leftBorder X)) := by
  have hblk : (borderMat (headEntry X) (topBorder X) (leftBorder X) (tailBlock X)).conjTranspose *
      borderGram ε J₀ =
    borderGram ε J₀ * borderMat (headEntry X) (topBorder X) (leftBorder X) (tailBlock X) := by
    rwa [borderMat_eta]
  unfold borderGram at hblk
  rw [borderMat_conjTranspose, borderMat_mul, borderMat_mul] at hblk
  funext j
  have hj := congrArg (fun M => M 0 j.succ) hblk
  change star (headEntry X) * (0 : Fin n → R) j + vecMul (star (leftBorder X)) J₀ j =
    ε * topBorder X j + vecMul (0 : Fin n → R) (tailBlock X) j at hj
  have hv : vecMul (star (leftBorder X)) J₀ j = mulVec J₀ (star (leftBorder X)) j := by
    rw [← Matrix.mulVec_transpose, hJ₀.2.1]
  simp only [Pi.zero_apply, mul_zero, zero_add, zero_vecMul, add_zero, hv] at hj
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination -ε * hj - topBorder X j * hε2

private theorem topBorder_of_skew {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {ε : R} (hε2 : ε * ε = 1) {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀)
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hX : IsGramSkew (borderGram ε J₀) X) :
    topBorder X = -(ε • mulVec J₀ (star (leftBorder X))) := by
  have hblk : (borderMat (headEntry X) (topBorder X) (leftBorder X) (tailBlock X)).conjTranspose *
      borderGram ε J₀ +
    borderGram ε J₀ * borderMat (headEntry X) (topBorder X) (leftBorder X) (tailBlock X) = 0 := by
    rwa [borderMat_eta]
  unfold borderGram at hblk
  rw [borderMat_conjTranspose, borderMat_mul, borderMat_mul] at hblk
  funext j
  have hj := congrArg (fun M => M 0 j.succ) hblk
  change (star (headEntry X) * (0 : Fin n → R) j + vecMul (star (leftBorder X)) J₀ j) +
    (ε * topBorder X j + vecMul (0 : Fin n → R) (tailBlock X) j) = 0 at hj
  have hv : vecMul (star (leftBorder X)) J₀ j = mulVec J₀ (star (leftBorder X)) j := by
    rw [← Matrix.mulVec_transpose, hJ₀.2.1]
  simp only [Pi.zero_apply, mul_zero, zero_add, zero_vecMul, add_zero, hv] at hj
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ε * hj - topBorder X j * hε2

/-- Codimension-one $U(J_0)$-orbit matching for bordered $J$-Hermitian matrices. -/
theorem embedConj_of_hermitian {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {ε : R} (hε2 : ε * ε = 1) {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀)
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hX : IsGramHermitian (borderGram ε J₀) X)
    {u : (Matrix (Fin n) (Fin n) R)ˣ} (hu : IsGramUnitary J₀ u.val)
    (htail : adjointAct u (tailBlock X) = tauMap J₀ (tailBlock X))
    (hvec : mulVec u.val (leftBorder X) = star (leftBorder X)) :
    adjointAct (embedUnit u) X = tauMap (borderGram ε J₀) X := by
  have hr := topBorder_of_hermitian hε2 hJ₀ hX
  conv_lhs => rw [← borderMat_eta X]
  conv_rhs => rw [← borderMat_eta X]
  rw [adjointAct_embedUnit, tauMap_borderMat hε2 hJ₀, htail, hvec, hr, Matrix.smul_vecMul,
    vecMul_mulVec_unitary_inv hJ₀ hu, mulVec_entryStar_star, hvec]
  simp only [star_star, Matrix.mulVec_smul, smul_smul, hε2, one_smul, Matrix.mulVec_mulVec,
    hJ₀.2.2, Matrix.one_mulVec]

/-- Codimension-one $U(J_0)$-orbit matching for bordered skew-$J$-Hermitian matrices. -/
theorem embedConj_of_skew {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {ε : R} (hε2 : ε * ε = 1) {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀)
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hX : IsGramSkew (borderGram ε J₀) X)
    {u : (Matrix (Fin n) (Fin n) R)ˣ} (hu : IsGramUnitary J₀ u.val)
    (htail : adjointAct u (tailBlock X) = tauMap J₀ (tailBlock X))
    (hvec : mulVec u.val (leftBorder X) = -star (leftBorder X)) :
    adjointAct (embedUnit u) X = tauMap (borderGram ε J₀) X := by
  have hr := topBorder_of_skew hε2 hJ₀ hX
  conv_lhs => rw [← borderMat_eta X]
  conv_rhs => rw [← borderMat_eta X]
  rw [adjointAct_embedUnit, tauMap_borderMat hε2 hJ₀, htail, hvec, hr, Matrix.neg_vecMul,
    Matrix.smul_vecMul, vecMul_mulVec_unitary_inv hJ₀ hu, mulVec_entryStar_star, hvec]
  simp only [star_neg, star_star, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg, neg_neg,
    smul_smul, hε2, one_smul, Matrix.mulVec_mulVec, hJ₀.2.2, Matrix.one_mulVec]

private theorem adjointAct_mul {R : Type*} [Ring R] {m : ℕ}
    (u : (Matrix (Fin m) (Fin m) R)ˣ) (A B : Matrix (Fin m) (Fin m) R) :
    adjointAct u (A * B) = adjointAct u A * adjointAct u B := by
  unfold adjointAct
  calc
    u.val * (A * B) * (u⁻¹).val = u.val * A * ((u⁻¹).val * u.val) * B * (u⁻¹).val := by
      rw [Units.inv_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = (u.val * A * (u⁻¹).val) * (u.val * B * (u⁻¹).val) := by simp only [Matrix.mul_assoc]

/-- Cayley lifting of codimension-one orbit matching from $\mathfrak{u}(J)$ to $U(J)$. -/
theorem isTailMatched_cayley {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) R} {J X : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hJ : IsInvolutiveGram J) (hm : IsTailMatched J₀ J X)
    {v w : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ}
    (hv : v.val = 1 - X) (hw : w.val = 1 - tauMap J X) :
    IsTailMatched J₀ J (cayleyOfSkew X v) := by
  rcases hm with ⟨u, hu, hconj⟩
  refine ⟨u, hu, ?_⟩
  have htau1 : tauMap J (1 - X) = 1 - tauMap J X := by
    simp only [tauMap, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    exact congrArg (· - _) (tauMap_one hJ)
  have htau_inv : tauMap J (v⁻¹).val = (w⁻¹).val := by
    apply eq_unit_inv_of_mul
    rw [hw, ← htau1, ← hv, ← tauMap_mul hJ, Units.mul_inv, tauMap_one hJ]
  have hadj_sub : adjointAct (embedUnit u) v.val = w.val := by
    unfold adjointAct at hconj ⊢
    rw [hv, hw, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv, hconj]
  have hadj_inv : adjointAct (embedUnit u) (v⁻¹).val = (w⁻¹).val := by
    apply eq_unit_inv_of_mul
    rw [← hadj_sub, ← adjointAct_mul, Units.inv_mul, adjointAct, Matrix.mul_one, Units.mul_inv]
  have hc : w.val * (1 + tauMap J X) = (1 + tauMap J X) * w.val := by
    rw [hw]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have hcomm_tau : (1 + tauMap J X) * (w⁻¹).val = (w⁻¹).val * (1 + tauMap J X) := by
    calc
      (1 + tauMap J X) * (w⁻¹).val = (w⁻¹).val * (w.val * (1 + tauMap J X)) * (w⁻¹).val := by
        simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = (w⁻¹).val * (1 + tauMap J X) := by
        rw [hc]
        simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hadj_plus : adjointAct (embedUnit u) (1 + X) = 1 + tauMap J X := by
    unfold adjointAct at hconj ⊢
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv, hconj]
  rw [cayleyOfSkew, adjointAct_mul, hadj_plus, hadj_inv, tauMap_mul hJ, tauMap_add, tauMap_one hJ,
    htau_inv, hcomm_tau]

/-- Complex unit-circle phase factor sending $z \ne 0$ to $\overline{z} / z$ and $0$ to $1$. -/
noncomputable def phaseFactor (z : ℂ) : ℂ := if z = 0 then 1 else star z / z

private theorem phaseFactor_unit (z : ℂ) : star (phaseFactor z) * phaseFactor z = 1 := by
  unfold phaseFactor
  split_ifs with hz
  · simp
  · rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.mpr hz), div_self hz]

private theorem phaseFactor_align (z : ℂ) : phaseFactor z * z = star z := by
  unfold phaseFactor
  split_ifs with hz
  · simp [hz]
  · exact div_mul_cancel₀ (star z) hz

/-- Diagonal unitary matrix unit on `Fin n` over $\mathbb{C}$ with entries `phaseFactor (v i)`. -/
noncomputable def phaseDiagUnit {n : ℕ} (v : Fin n → ℂ) : (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := Matrix.diagonal (fun i => phaseFactor (v i))
  inv := Matrix.diagonal (fun i => star (phaseFactor (v i)))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => phaseFactor (v i) * star (phaseFactor (v i))) = fun _ => 1 :=
      funext fun i => (mul_comm _ _).trans (phaseFactor_unit (v i))
    rw [h1, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => star (phaseFactor (v i)) * phaseFactor (v i)) = fun _ => 1 :=
      funext fun i => phaseFactor_unit (v i)
    rw [h1, Matrix.diagonal_one]

/-- `phaseDiagUnit v` preserves `signatureGram ℂ p q` for every signature $(p, q)$. -/
theorem isGramUnitary_phaseUnit (p q : ℕ) (v : Fin (p + q) → ℂ) :
    IsGramUnitary (signatureGram ℂ p q) (phaseDiagUnit v).val := by
  unfold IsGramUnitary phaseDiagUnit signatureGram
  dsimp only
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => by
    linear_combination signatureSign (R := ℂ) p q i * phaseFactor_unit (v i))

/-- Every complex phase factor satisfies `star (phaseFactor z) * phaseFactor z = 1`. -/
theorem phaseFactor_norm_sq (z : ℂ) : star (phaseFactor z) * phaseFactor z = 1 :=
  phaseFactor_unit z

private theorem diag_tail_conj_eq_tau (p q : ℕ) (v d : Fin (p + q) → ℂ) :
    Matrix.diagonal (fun i => phaseFactor (v i)) * Matrix.diagonal d *
        Matrix.diagonal (fun i => star (phaseFactor (v i))) =
      tauMap (signatureGram ℂ p q) (Matrix.diagonal d) := by
  unfold tauMap signatureGram
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => by
    linear_combination d i * phaseFactor_unit (v i) - d i * signatureSign_sq (R := ℂ) p q i)

/-- Semisimple fiber alignment for bordered $J$-Hermitian matrices with diagonal tail. -/
theorem isTailMatched_diag_herm (p q : ℕ) {ε : ℂ} (hε2 : ε * ε = 1)
    (d : Fin (p + q) → ℂ) {X : Matrix (Fin ((p + q) + 1)) (Fin ((p + q) + 1)) ℂ}
    (hX : IsGramHermitian (borderGram ε (signatureGram ℂ p q)) X)
    (hdiag : tailBlock X = Matrix.diagonal d) :
    IsTailMatched (signatureGram ℂ p q) (borderGram ε (signatureGram ℂ p q)) X := by
  refine ⟨phaseDiagUnit (leftBorder X), isGramUnitary_phaseUnit p q (leftBorder X),
    embedConj_of_hermitian hε2 (isInvolutiveGram_sig p q) hX
      (isGramUnitary_phaseUnit p q (leftBorder X)) (hdiag ▸ diag_tail_conj_eq_tau p q _ d) ?_⟩
  funext i
  change mulVec (Matrix.diagonal (fun k => phaseFactor (leftBorder X k))) (leftBorder X) i =
    star (leftBorder X i)
  rw [Matrix.mulVec_diagonal]
  exact phaseFactor_align (leftBorder X i)

/-- Lie-algebra semisimple fiber alignment for bordered $\mathfrak{u}(J)$ elements with
diagonal tail. -/
theorem isTailMatched_diag_skew (p q : ℕ) {ε : ℂ} (hε2 : ε * ε = 1)
    (d : Fin (p + q) → ℂ) {X : Matrix (Fin ((p + q) + 1)) (Fin ((p + q) + 1)) ℂ}
    (hX : IsGramSkew (borderGram ε (signatureGram ℂ p q)) X)
    (hdiag : tailBlock X = Matrix.diagonal d) :
    IsTailMatched (signatureGram ℂ p q) (borderGram ε (signatureGram ℂ p q)) X := by
  let u0 := phaseDiagUnit (leftBorder X)
  let uneg : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ :=
    { val := -u0.val, inv := -(u0⁻¹).val
      val_inv := by rw [neg_mul_neg, Units.mul_inv]
      inv_val := by rw [neg_mul_neg, Units.inv_mul] }
  have huneg : IsGramUnitary (signatureGram ℂ p q) uneg.val := by
    change (-u0.val).conjTranspose * signatureGram ℂ p q * (-u0.val) = _
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, neg_mul_neg]
    exact isGramUnitary_phaseUnit p q (leftBorder X)
  refine ⟨uneg, huneg, embedConj_of_skew hε2 (isInvolutiveGram_sig p q) hX huneg ?_ ?_⟩
  · rw [hdiag]
    change (-u0.val) * Matrix.diagonal d * (-(u0⁻¹).val) = _
    rw [Matrix.neg_mul, neg_mul_neg]
    exact diag_tail_conj_eq_tau p q (leftBorder X) d
  · funext i
    change mulVec (-u0.val) (leftBorder X) i = -star (leftBorder X i)
    rw [Matrix.neg_mulVec, Pi.neg_apply]
    exact congrArg Neg.neg ((Matrix.mulVec_diagonal _ _ _).trans (phaseFactor_align _))

private theorem trace_tauMap {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J) (X : Matrix (Fin m) (Fin m) R) :
    Matrix.trace (tauMap J X) = Matrix.trace X := by
  rw [tauMap, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ.2.2, Matrix.one_mul,
    Matrix.trace_transpose]

/-- All polynomial trace invariants $\mathrm{tr}(X^k)$ are preserved by `tauMap J`. -/
theorem trace_pow_tauMap {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    (X : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    Matrix.trace ((tauMap J X) ^ k) = Matrix.trace (X ^ k) := by
  rw [← tauMap_pow hJ, trace_tauMap hJ]

private theorem adjointAct_pow {R : Type*} [Ring R] {m : ℕ}
    (u : (Matrix (Fin m) (Fin m) R)ˣ) (X : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    (adjointAct u X) ^ k = adjointAct u (X ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, adjointAct, Matrix.mul_one, Units.mul_inv]
  | succ k ih => rw [pow_succ, ih, ← adjointAct_mul, ← pow_succ]

/-- All polynomial trace invariants $\mathrm{tr}(X^k)$ are invariant under `adjointAct u`. -/
theorem trace_pow_adjointAct {R : Type*} [CommRing R] {m : ℕ}
    (u : (Matrix (Fin m) (Fin m) R)ˣ) (X : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    Matrix.trace ((adjointAct u X) ^ k) = Matrix.trace (X ^ k) := by
  rw [adjointAct_pow, adjointAct, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul]

/-- Nilpotent matrix cones $\{N : N^k = 0\}$ are preserved by `tauMap J`. -/
theorem tauMap_pow_eq_zero_iff {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) R} (hJ : IsInvolutiveGram J)
    (N : Matrix (Fin m) (Fin m) R) (k : ℕ) : (tauMap J N) ^ k = 0 ↔ N ^ k = 0 := by
  rw [← tauMap_pow hJ]
  refine ⟨fun h0 => ?_, fun h0 => by simp [h0, tauMap]⟩
  have hinv := congrArg (tauMap J) h0
  rw [tauMap_involutive hJ] at hinv
  simpa [tauMap] using hinv

end BorderedOrbitMatching

/-! ### 4. Automatic $\tau$-Invariance of Invariant Functionals and Skew-Vanishing -/

section InvariantFunctionals

/-- $R$-linear endomorphism upgrading `tauMap J` on `Matrix (Fin m) (Fin m) R`. -/
def tauLin {R : Type*} [CommRing R] {m : ℕ} (J : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R →ₗ[R] Matrix (Fin m) (Fin m) R where
  toFun := tauMap J
  map_add' M N := by exact tauMap_add J M N
  map_smul' c M := by
    simp only [tauMap, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Predicate that a linear functional `T` on bordered matrices is invariant under
`adjointAct (embedUnit u)` for every $u \in U(J_0)$. -/
def IsTailInvariant {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] R) : Prop :=
  ∀ u : (Matrix (Fin n) (Fin n) R)ˣ,
    IsGramUnitary J₀ u.val → ∀ X, T (adjointAct (embedUnit u) X) = T X

/-- Predicate that a linear functional `T` is invariant under `tauMap J`. -/
def IsTauInvariant {R : Type*} [CommRing R] {m : ℕ}
    (J : Matrix (Fin m) (Fin m) R) (T : Matrix (Fin m) (Fin m) R →ₗ[R] R) : Prop :=
  ∀ X, T (tauMap J X) = T X

/-- Predicate that a linear functional `T` is anti-invariant (skew) under `tauMap J`. -/
def IsTauSkew {R : Type*} [CommRing R] {m : ℕ}
    (J : Matrix (Fin m) (Fin m) R) (T : Matrix (Fin m) (Fin m) R →ₗ[R] R) : Prop :=
  ∀ X, T (tauMap J X) = -T X

/-- Submodule spanned by all bordered matrices `X` satisfying `IsTailMatched J₀ J X`. -/
def matchedSpan {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) R) (J : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Submodule R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
  Submodule.span R {X | IsTailMatched J₀ J X}

/-- Automatic $\tau_J$-invariance on orbit-matched elements. -/
theorem tauInvariant_of_matched {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) R} {J X : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] R}
    (hT : IsTailInvariant J₀ T) (hX : IsTailMatched J₀ J X) : T (tauMap J X) = T X := by
  rcases hX with ⟨u, hu, hconj⟩
  rw [← hconj, hT u hu X]

/-- Automatic $\tau_J$-invariance extends linearly to the entire span `matchedSpan J₀ J`. -/
theorem tauInvariant_on_span {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) R} {J X : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] R}
    (hT : IsTailInvariant J₀ T) (hX : X ∈ matchedSpan J₀ J) : T (tauMap J X) = T X := by
  have hle : matchedSpan J₀ J ≤ LinearMap.eqLocus (T.comp (tauLin J)) T :=
    Submodule.span_le.mpr fun _ hY => tauInvariant_of_matched hT hY
  exact hle hX

/-- Unconditional $\tau_J$-invariance over $\mathbb{C}$ on bordered $J$-Hermitian matrices with
diagonal tail block. -/
theorem tauInv_diag_herm_complex (p q : ℕ) {ε : ℂ} (hε2 : ε * ε = 1) (d : Fin (p + q) → ℂ)
    {X : Matrix (Fin ((p + q) + 1)) (Fin ((p + q) + 1)) ℂ}
    (hX : IsGramHermitian (borderGram ε (signatureGram ℂ p q)) X)
    (hdiag : tailBlock X = Matrix.diagonal d)
    {T : Matrix (Fin ((p + q) + 1)) (Fin ((p + q) + 1)) ℂ →ₗ[ℂ] ℂ}
    (hT : IsTailInvariant (signatureGram ℂ p q) T) :
    T (tauMap (borderGram ε (signatureGram ℂ p q)) X) = T X :=
  tauInvariant_of_matched hT (isTailMatched_diag_herm p q hε2 d hX hdiag)

/-- Unconditional $\tau_J$-invariance over $\mathbb{C}$ on bordered $\mathfrak{u}(J)$ elements with
diagonal tail block. -/
theorem tauInv_diag_skew_complex (p q : ℕ) {ε : ℂ} (hε2 : ε * ε = 1) (d : Fin (p + q) → ℂ)
    {X : Matrix (Fin ((p + q) + 1)) (Fin ((p + q) + 1)) ℂ}
    (hX : IsGramSkew (borderGram ε (signatureGram ℂ p q)) X)
    (hdiag : tailBlock X = Matrix.diagonal d)
    {T : Matrix (Fin ((p + q) + 1)) (Fin ((p + q) + 1)) ℂ →ₗ[ℂ] ℂ}
    (hT : IsTailInvariant (signatureGram ℂ p q) T) :
    T (tauMap (borderGram ε (signatureGram ℂ p q)) X) = T X :=
  tauInvariant_of_matched hT (isTailMatched_diag_skew p q hε2 d hX hdiag)

/-- Characteristic-zero skew-functional vanishing theorem on `matchedSpan J₀ J`. -/
theorem skew_eq_zero_on_span {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    [StarRing R] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) R} {J X : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] R}
    (hT : IsTailInvariant J₀ T) (hskew : IsTauSkew J T) (hX : X ∈ matchedSpan J₀ J) :
    T X = 0 := by
  have htwo : (2 : R) * T X = 0 := by linear_combination hskew X - tauInvariant_on_span hT hX
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Even $\tau_J$-symmetrization $(T + T \circ \tau_J) / 2$ over a field. -/
noncomputable def tauEvenPart {K : Type*} [Field K] {m : ℕ}
    (J : Matrix (Fin m) (Fin m) K) (T : Matrix (Fin m) (Fin m) K →ₗ[K] K) :
    Matrix (Fin m) (Fin m) K →ₗ[K] K :=
  (2 : K)⁻¹ • (T + T.comp (tauLin J))

/-- Odd $\tau_J$-skew-symmetrization $(T - T \circ \tau_J) / 2$ over a field. -/
noncomputable def tauOddPart {K : Type*} [Field K] {m : ℕ}
    (J : Matrix (Fin m) (Fin m) K) (T : Matrix (Fin m) (Fin m) K →ₗ[K] K) :
    Matrix (Fin m) (Fin m) K →ₗ[K] K :=
  (2 : K)⁻¹ • (T - T.comp (tauLin J))

/-- `tauEvenPart J T` is $\tau_J$-invariant and `tauOddPart J T` is $\tau_J$-skew. -/
theorem tauParity_invariance {K : Type*} [Field K] [StarRing K] {m : ℕ}
    {J : Matrix (Fin m) (Fin m) K} (hJ : IsInvolutiveGram J)
    (T : Matrix (Fin m) (Fin m) K →ₗ[K] K) :
    IsTauInvariant J (tauEvenPart J T) ∧ IsTauSkew J (tauOddPart J T) := by
  refine ⟨fun X => ?_, fun X => ?_⟩
  · simp only [tauEvenPart, tauLin, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, tauMap_involutive hJ, smul_eq_mul]
    ring
  · simp only [tauOddPart, tauLin, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, tauMap_involutive hJ, smul_eq_mul]
    ring

/-- Over a characteristic-zero field, `tauEvenPart J T + tauOddPart J T = T`, and every
$\mathrm{Ad}(U(J_0))$-invariant functional coincides with `tauEvenPart J T` on `matchedSpan`. -/
theorem eq_tauEvenPart_on_span {K : Type*} [Field K] [CharZero K] [StarRing K] {n : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) K} {J X : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) K →ₗ[K] K}
    (hT : IsTailInvariant J₀ T) (hX : X ∈ matchedSpan J₀ J) :
    tauEvenPart J T + tauOddPart J T = T ∧ T X = tauEvenPart J T X := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨LinearMap.ext fun Y => ?_, ?_⟩
  · simp only [tauEvenPart, tauOddPart, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul]
    calc
      (2 : K)⁻¹ * (T Y + (T.comp (tauLin J)) Y) + (2 : K)⁻¹ * (T Y - (T.comp (tauLin J)) Y)
        = ((2 : K)⁻¹ * 2) * T Y := by ring
      _ = T Y := by rw [inv_mul_cancel₀ h2, one_mul]
  · simp only [tauEvenPart, tauLin, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, tauInvariant_on_span hT hX, smul_eq_mul]
    calc
      T X = ((2 : K)⁻¹ * 2) * T X := by rw [inv_mul_cancel₀ h2, one_mul]
      _ = (2 : K)⁻¹ * (T X + T X) := by ring

/-- Matrix trace functional $\mathrm{tr} : \mathrm{Mat}_m(R) \to_R R$. -/
def traceLin (R : Type*) [CommRing R] (m : ℕ) : Matrix (Fin m) (Fin m) R →ₗ[R] R :=
  Matrix.traceLinearMap (Fin m) R R

/-- `traceLin R (n + 1)` is both $\mathrm{Ad}(U(J_0))$-invariant and $\tau_J$-invariant. -/
theorem isInvariant_traceLin {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) R) {J : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hJ : IsInvolutiveGram J) :
    IsTailInvariant J₀ (traceLin R (n + 1)) ∧ IsTauInvariant J (traceLin R (n + 1)) :=
  ⟨fun u _ X => by simpa [traceLin, pow_one] using trace_pow_adjointAct (embedUnit u) X 1,
    fun X => trace_tauMap hJ X⟩

/-- Border head-coordinate linear functional $M \mapsto M_{0, 0}$ on `Fin (n + 1)` matrices. -/
def headFunctional (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] R where
  toFun := headEntry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `headFunctional R n` is both $\mathrm{Ad}(U(J_0))$-invariant and $\tau_J$-invariant. -/
theorem isInvariant_head {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {ε : R} (hε2 : ε * ε = 1) {J₀ : Matrix (Fin n) (Fin n) R} (hJ₀ : IsInvolutiveGram J₀) :
    IsTailInvariant J₀ (headFunctional R n) ∧
      IsTauInvariant (borderGram ε J₀) (headFunctional R n) := by
  refine ⟨fun u _ X => ?_, fun X => ?_⟩
  · conv_lhs => rw [← borderMat_eta X]
    rw [adjointAct_embedUnit]
    rfl
  · conv_lhs => rw [← borderMat_eta X]
    rw [tauMap_borderMat hε2 hJ₀]
    rfl

end InvariantFunctionals

/-! ### 5. Concrete Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Indefinite signature `(1, 1)` Gram matrix on `Fin 2` over $\mathbb{C}$. -/
def gramU11 : Matrix (Fin 2) (Fin 2) ℂ := signatureGram ℂ 1 1

/-- Indefinite signature `(2, 1)` bordered Gram matrix on `Fin 3` extending `gramU11`. -/
def gramU21 : Matrix (Fin 3) (Fin 3) ℂ := borderGram 1 gramU11

/-- Ground verification that `gramU11` and `gramU21` are involutive Gram matrices. -/
theorem isInvolutiveGram_u21Pair : IsInvolutiveGram gramU11 ∧ IsInvolutiveGram gramU21 :=
  ⟨isInvolutiveGram_sig 1 1,
    isInvolutiveGram_border (star_one ℂ) (mul_one 1) (isInvolutiveGram_sig 1 1)⟩

/-- Concrete off-diagonal `gramU21`-Hermitian $3 \times 3$ matrix over $\mathbb{C}$. -/
def hermitianEx3 : Matrix (Fin 3) (Fin 3) ℂ :=
  let v : Fin 2 → ℂ := ![Complex.I, 1 + Complex.I]
  borderMat 2 ((1 : ℂ) • mulVec gramU11 (star v)) v (Matrix.diagonal ![3, -5])

/-- Concrete diagonal unitary phase reflection in $U(1, 1)$. -/
def reflUnitU11 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := Matrix.diagonal ![-1, -Complex.I]
  inv := Matrix.diagonal ![-1, Complex.I]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    fin_cases i
    · norm_num
    · simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    fin_cases i
    · norm_num
    · simp

private theorem isGramUnitary_reflU11 : IsGramUnitary gramU11 reflUnitU11.val := by
  unfold IsGramUnitary gramU11 reflUnitU11 signatureGram
  dsimp only
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  fin_cases i
  · simp [signatureSign]
  · simp [signatureSign]

private theorem isGramHermitian_ex3 : IsGramHermitian gramU21 hermitianEx3 := by
  have hd : IsGramHermitian gramU11 (Matrix.diagonal ![3, -5]) := by
    refine isGramHermitian_diag 1 1 fun i => ?_
    fin_cases i
    · simp
    · simp
  exact isGramHermitian_borderMat (star_one ℂ) (mul_one 1) (by simp) isInvolutiveGram_u21Pair.1 hd _

private theorem reflUnitU11_conj_ex3 :
    adjointAct (embedUnit reflUnitU11) hermitianEx3 = tauMap gramU21 hermitianEx3 := by
  refine embedConj_of_hermitian (mul_one 1) isInvolutiveGram_u21Pair.1 isGramHermitian_ex3
    isGramUnitary_reflU11 ?_ ?_
  · change Matrix.diagonal ![-1, -Complex.I] * Matrix.diagonal ![3, -5] *
        Matrix.diagonal ![-1, Complex.I] =
      Matrix.diagonal (signatureSign 1 1) * (Matrix.diagonal ![3, -5]).transpose *
        Matrix.diagonal (signatureSign 1 1)
    simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    fin_cases i
    · simp [signatureSign]
    · change (-Complex.I) * (-5) * Complex.I = signatureSign 1 1 1 * (-5) * signatureSign 1 1 1
      simp only [signatureSign, Fin.val_one, lt_self_iff_false, ↓reduceIte]
      linear_combination (5 : ℂ) * Complex.I_mul_I
  · funext i
    change mulVec (Matrix.diagonal ![-1, -Complex.I]) ![Complex.I, 1 + Complex.I] i =
      star (![Complex.I, 1 + Complex.I] i)
    rw [Matrix.mulVec_diagonal]
    fin_cases i
    · simp
    · change (-Complex.I) * (1 + Complex.I) = star (1 + Complex.I)
      rw [star_add, star_one, Complex.star_def, Complex.conj_I]
      linear_combination -Complex.I_sq

/-- Ground realization on `Fin 3` in signature `(2, 1)`: `reflUnitU11` lies in $U(1, 1)$ and
conjugates the non-fixed `gramU21`-Hermitian matrix `hermitianEx3` to its $\tau$-image. -/
theorem isTailMatched_ex3 :
    IsGramUnitary gramU11 reflUnitU11.val ∧ IsGramHermitian gramU21 hermitianEx3 ∧
      IsTailMatched gramU11 gramU21 hermitianEx3 ∧ tauMap gramU21 hermitianEx3 ≠ hermitianEx3 := by
  refine ⟨isGramUnitary_reflU11, isGramHermitian_ex3,
    ⟨reflUnitU11, isGramUnitary_reflU11, reflUnitU11_conj_ex3⟩, ?_⟩
  intro heq
  have h10 := congrArg (fun M => M (0 : Fin 2).succ 0) (reflUnitU11_conj_ex3.trans heq)
  rw [hermitianEx3, adjointAct_embedUnit] at h10
  change (mulVec (Matrix.diagonal ![-1, -Complex.I]) ![Complex.I, 1 + Complex.I]) 0 =
    (![Complex.I, 1 + Complex.I] : Fin 2 → ℂ) 0 at h10
  rw [Matrix.mulVec_diagonal] at h10
  have him := congrArg Complex.im h10
  simp at him
  norm_num at him

/-- Concrete skew-Hermitian element $i \cdot \mathrm{hermitianEx3} \in \mathfrak{u}(2, 1)$. -/
def skewLieEx3 : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • hermitianEx3

/-- `skewLieEx3` belongs to `IsGramSkew gramU21` and satisfies `IsTailMatched`. -/
theorem isGramSkew_skewLieEx3 :
    IsGramSkew gramU21 skewLieEx3 ∧ IsTailMatched gramU11 gramU21 skewLieEx3 := by
  refine ⟨?_, ⟨reflUnitU11, isGramUnitary_reflU11, ?_⟩⟩
  · unfold IsGramSkew skewLieEx3
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
      Matrix.mul_smul, isGramHermitian_ex3, neg_smul, neg_add_cancel]
  · unfold skewLieEx3 adjointAct tauMap
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (Complex.I • ·) reflUnitU11_conj_ex3

/-- Concrete $\mathrm{Ad}(U(1, 1))$-invariant functional combining head and trace on `Fin 3`. -/
def borderTraceEx3 : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ :=
  headFunctional ℂ 2 + traceLin ℂ 3

/-- `borderTraceEx3` is `IsTailInvariant`, `IsTauInvariant`, and nonzero on `hermitianEx3`. -/
theorem isTailInvariant_ex3 :
    IsTailInvariant gramU11 borderTraceEx3 ∧
      IsTauInvariant gramU21 borderTraceEx3 ∧ borderTraceEx3 hermitianEx3 ≠ 0 := by
  have hhd := isInvariant_head (mul_one 1) isInvolutiveGram_u21Pair.1
  have htr_inv := isInvariant_traceLin gramU11 isInvolutiveGram_u21Pair.2
  refine ⟨fun u hu X => by simp [borderTraceEx3, hhd.1 u hu X, htr_inv.1 u hu X],
    fun X => ?_, ?_⟩
  · rw [borderTraceEx3, LinearMap.add_apply, LinearMap.add_apply, htr_inv.2 X, gramU21, hhd.2 X]
  · have htr : Matrix.trace hermitianEx3 = 0 := by
      rw [Matrix.trace, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Finset.univ_eq_empty, Finset.sum_empty]
      change (2 : ℂ) + (3 + (-5 + 0)) = 0
      ring
    change headFunctional ℂ 2 hermitianEx3 + Matrix.trace hermitianEx3 ≠ 0
    rw [show headFunctional ℂ 2 hermitianEx3 = 2 from rfl, htr, add_zero]
    exact two_ne_zero

/-- Indefinite signature `(2, 2)` bordered Gram matrix on `Fin 4` extending
`signatureGram ℂ 2 1`. -/
def gramU22 : Matrix (Fin 4) (Fin 4) ℂ := borderGram (-1) (signatureGram ℂ 2 1)

/-- Concrete off-diagonal `gramU22`-Hermitian $4 \times 4$ matrix over $\mathbb{C}$. -/
def hermitianEx4 : Matrix (Fin 4) (Fin 4) ℂ :=
  let v : Fin 3 → ℂ := ![Complex.I, 1, 1 + Complex.I]
  borderMat 1 ((-1 : ℂ) • mulVec (signatureGram ℂ 2 1) (star v)) v (Matrix.diagonal ![2, -3, 4])

/-- Ground signature `(2, 2)` realization on `Fin 4`: `gramU22` is involutive, `hermitianEx4` is
`gramU22`-Hermitian, orbit-matched under $U(2, 1)$, and non-fixed by `tauMap gramU22`. -/
theorem isTailMatched_ex4 :
    IsInvolutiveGram gramU22 ∧ IsGramHermitian gramU22 hermitianEx4 ∧
      IsTailMatched (signatureGram ℂ 2 1) gramU22 hermitianEx4 ∧
      tauMap gramU22 hermitianEx4 ≠ hermitianEx4 := by
  have hεs : star (-1 : ℂ) = -1 := by simp
  have hε2 : (-1 : ℂ) * (-1) = 1 := by norm_num
  have hd : IsGramHermitian (signatureGram ℂ 2 1) (Matrix.diagonal ![2, -3, 4]) := by
    refine isGramHermitian_diag 2 1 fun i => ?_
    fin_cases i
    · simp
    · simp
    · simp
  have hherm : IsGramHermitian gramU22 hermitianEx4 :=
    isGramHermitian_borderMat hεs hε2 (star_one ℂ) (isInvolutiveGram_sig 2 1) hd _
  refine ⟨isInvolutiveGram_border hεs hε2 (isInvolutiveGram_sig 2 1), hherm,
    isTailMatched_diag_herm 2 1 hε2 ![2, -3, 4] hherm rfl, ?_⟩
  intro heq
  rw [gramU22, hermitianEx4, tauMap_borderMat hε2 (isInvolutiveGram_sig 2 1)] at heq
  have h10 := congrArg (fun M => M (0 : Fin 3).succ 0) heq
  change ((-1 : ℂ) • mulVec (signatureGram ℂ 2 1) ((-1 : ℂ) • mulVec (signatureGram ℂ 2 1)
    (star (![Complex.I, 1, 1 + Complex.I] : Fin 3 → ℂ)))) 0 = Complex.I at h10
  rw [Matrix.mulVec_smul, smul_smul, hε2, one_smul, Matrix.mulVec_mulVec,
    (isInvolutiveGram_sig (R := ℂ) 2 1).2.2, Matrix.one_mulVec] at h10
  have him := congrArg Complex.im h10
  simp at him
  norm_num at him

/-- Codimension-two block embedding `Fin 2 → Fin 4` fixing coordinates `0` and `1`. -/
def embedCodimTwo (u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : (Matrix (Fin 4) (Fin 4) ℚ)ˣ :=
  embedUnit (embedUnit u)

/-- Skew-symmetric $4 \times 4$ matrix supported in the top-left $2 \times 2$ block. -/
def codimTwoMat : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Linear functional $M \mapsto M_{0, 1} - M_{1, 0}$ witnessing codimension-two non-vanishing. -/
def codimTwoSkew : Matrix (Fin 4) (Fin 4) ℚ →ₗ[ℚ] ℚ where
  toFun M := M 0 1 - M 1 0
  map_add' A B := by
    simp only [Matrix.add_apply]
    ring
  map_smul' c A := by simp [Matrix.smul_apply, smul_eq_mul, mul_sub]

/-- Codimension-two sharpness: `codimTwoSkew` is invariant under the codimension-two subgroup
`embedCodimTwo u` and is `IsTauSkew 1`, yet does not vanish on `codimTwoMat ∈ IsGramSkew 1`. -/
theorem codimTwoSkew_sharp :
    (∀ u X, codimTwoSkew (adjointAct (embedCodimTwo u) X) = codimTwoSkew X) ∧
      IsGramSkew (1 : Matrix (Fin 4) (Fin 4) ℚ) codimTwoMat ∧
      IsTauSkew (1 : Matrix (Fin 4) (Fin 4) ℚ) codimTwoSkew ∧ codimTwoSkew codimTwoMat ≠ 0 := by
  refine ⟨fun u X => ?_, ?_, fun X => ?_, by norm_num [codimTwoSkew, codimTwoMat]⟩
  · unfold embedCodimTwo
    conv_lhs => rw [← borderMat_eta X]
    rw [adjointAct_embedUnit]
    have h01 : vecMul (topBorder X) ((embedUnit u)⁻¹).val 0 = X 0 1 := by
      change dotProduct (topBorder X) (fun k => borderMat (1 : ℚ) 0 0 (u⁻¹).val k 0) = X 0 1
      rw [dotProduct, Fin.sum_univ_succ]
      simp [topBorder, borderMat]
    have h10 : mulVec (embedUnit u).val (leftBorder X) 0 = X 1 0 := by
      change dotProduct (fun k => borderMat (1 : ℚ) 0 0 u.val 0 k) (leftBorder X) = X 1 0
      rw [dotProduct, Fin.sum_univ_succ]
      simp [leftBorder, borderMat]
    change vecMul (topBorder X) ((embedUnit u)⁻¹).val 0 -
      mulVec (embedUnit u).val (leftBorder X) 0 = X 0 1 - X 1 0
    rw [h01, h10]
  · unfold IsGramSkew codimTwoMat
    rw [Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      Matrix.zero_apply]
    by_cases h01 : j = 0 ∧ i = 1
    · rcases h01 with ⟨rfl, rfl⟩
      norm_num
    · by_cases h10 : j = 1 ∧ i = 0
      · rcases h10 with ⟨rfl, rfl⟩
        norm_num
      · simp [h01, h10, show ¬ (i = 0 ∧ j = 1) from fun h => h10 ⟨h.2, h.1⟩,
          show ¬ (i = 1 ∧ j = 0) from fun h => h01 ⟨h.2, h.1⟩]
  · simp only [codimTwoSkew, tauMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul,
      Matrix.mul_one, Matrix.transpose_apply]
    ring

/-- Non-$\mathrm{Ad}(U(1, 1))$-invariant border-coordinate functional $M \mapsto M_{1, 0}$. -/
def borderCoordLin : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun M := M 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dropping subgroup invariance breaks $\tau$-invariance on the matched matrix `hermitianEx3`. -/
theorem borderCoordLin_sharp :
    borderCoordLin (tauMap gramU21 hermitianEx3) ≠ borderCoordLin hermitianEx3 ∧
      ¬ IsTailInvariant gramU11 borderCoordLin := by
  have hne : borderCoordLin (tauMap gramU21 hermitianEx3) ≠ borderCoordLin hermitianEx3 := by
    intro heq
    rw [← reflUnitU11_conj_ex3] at heq
    change (adjointAct (embedUnit reflUnitU11) hermitianEx3) (0 : Fin 2).succ 0 =
      hermitianEx3 (0 : Fin 2).succ 0 at heq
    rw [hermitianEx3, adjointAct_embedUnit] at heq
    change (mulVec (Matrix.diagonal ![-1, -Complex.I]) ![Complex.I, 1 + Complex.I]) 0 =
      (![Complex.I, 1 + Complex.I] : Fin 2 → ℂ) 0 at heq
    rw [Matrix.mulVec_diagonal] at heq
    have him := congrArg Complex.im heq
    simp at him
    norm_num at him
  exact ⟨hne, fun hinv => hne (tauInvariant_of_matched hinv isTailMatched_ex3.2.2.1)⟩

/-- Characteristic-two trace functional on `Fin 3` over `ZMod 2`. -/
def charTwoTrace : Matrix (Fin 3) (Fin 3) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  traceLin (ZMod 2) 3

/-- Characteristic-two sharpness: `charTwoTrace` is subgroup-invariant and `IsTauSkew 1`, yet does
not vanish on `1` even though `1` is matched under `embedUnit 1` and `tauMap 1`. -/
theorem charTwoTrace_sharp :
    (∀ u X, charTwoTrace (adjointAct (embedUnit u) X) = charTwoTrace X) ∧
      IsTauSkew (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) charTwoTrace ∧
      adjointAct (embedUnit (1 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)) 1 = tauMap 1 1 ∧
      charTwoTrace 1 ≠ 0 := by
  refine ⟨fun u X => by simpa [charTwoTrace, traceLin, pow_one] using
    trace_pow_adjointAct (embedUnit u) X 1, fun X => ?_, ?_, ?_⟩
  · simp only [charTwoTrace, traceLin, tauMap, Matrix.one_mul, Matrix.mul_one,
      Matrix.traceLinearMap_apply, Matrix.trace_transpose]
    exact (CharTwo.neg_eq _).symm
  · simp [adjointAct, tauMap]
  · simp only [charTwoTrace, traceLin, Matrix.traceLinearMap_apply, Matrix.trace_one,
      Fintype.card_fin]
    decide

/-- Explicit $U(1, 1)$ conjugation, span membership, and border non-invariance on `Fin 3`. -/
theorem u21_matched_span_conj :
    Function.Involutive (tauLin gramU21) ∧
      adjointAct (embedUnit reflUnitU11) hermitianEx3 = tauMap gramU21 hermitianEx3 ∧
      hermitianEx3 ∈ matchedSpan gramU11 gramU21 ∧
      borderCoordLin hermitianEx3 ≠ borderCoordLin (tauMap gramU21 hermitianEx3) :=
  ⟨fun X => tauMap_involutive isInvolutiveGram_u21Pair.2 X, reflUnitU11_conj_ex3,
    Submodule.subset_span isTailMatched_ex3.2.2.1, borderCoordLin_sharp.1.symm⟩

end GroundRealizationsAndSharpness

end RepresentationTheory.RealReductive.InvariantDistributionTranspose
