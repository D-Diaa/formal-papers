module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Local Jacquet-Rallis Orbital-Integral Matching and Relative Fundamental Lemma

Algebraic and orbital-integral theory of the local Jacquet-Rallis transfer between general linear
configurations and pure-inner Hermitian configurations over arbitrary rank `n`. For `(A, v, w)`
(`RallisTriple n K`), `krylovRow A w * krylovCol A v` forms the symmetric Rallis Hankel-Gram matrix
`rallisGram X` with `(i, j)`-entry `jrMoment (i + j) X`. Under `jrConj g`, `A.charpoly`, moments,
and `rallisGram X` are invariant, and Cayley-Hamilton yields single-orbit rigidity on regular
triples (`IsRegularTriple`). For a quadratic character `η : Kˣ →* ℤˣ`, `jrTransferFactor η X hreg`
makes `normalizedOrbital η orb` orbit-invariant and partitions regular orbits by Hasse sign across
Gram-adjoint Hermitian configurations (`UnitaryConfig`). Smooth matching (`IsOrbitalMatch`) is
linear, admits bidirectional transfers, commutes with partial Fourier duality (`jrDualSwap`,
`WeilPhase`) up to Hasse sign reversal, and satisfies the unramified relative fundamental identity
(`fundamentalLemma_unramified_match`), complemented by rank-`2`/`3` ground configurations and three
sharpness counterexamples.

## Source correspondence

- H. Jacquet and S. Rallis (2011), *Compos. Math.* 147, 1347-1390, Section 2.
- W. Zhang (2014), *Ann. of Math.* (2) 180, 971-1049, Section 2 and Section 4.
- Z. Yun (2011), *Duke Math. J.* 156, 167-227, Theorem 1.1.
- R. Beuzart-Plessis, P.-H. Chaudouard, and M. Zydor (2022), *Publ. Math. IHES* 135, 183-336.
-/

@[expose] public section

namespace NumberTheory.Automorphic.JacquetRallisMatch

/-! ### Krylov cyclic matrices, power moments, and the Rallis Hankel-Gram matrix -/

/-- Infinitesimal Jacquet-Rallis configuration `(endo, colVec, rowVec)` of rank `n` over `K`. -/
structure RallisTriple (n : ℕ) (K : Type*) where
  /-- Top-left `n × n` matrix endomorphism component. -/
  endo : Matrix (Fin n) (Fin n) K
  /-- Cyclic column vector in `K^n`. -/
  colVec : Fin n → K
  /-- Cyclic row covector in `(K^n)^*`. -/
  rowVec : Fin n → K
/-- Extensionality for `RallisTriple` across endomorphism, column vector, and row covector. -/
@[scoped ext] theorem rallisTriple_ext {n : ℕ} {K : Type*} {X Y : RallisTriple n K}
    (hendo : X.endo = Y.endo) (hcol : X.colVec = Y.colVec) (hrow : X.rowVec = Y.rowVec) :
    X = Y := by
  rcases X with ⟨_, _, _⟩
  rcases Y with ⟨_, _, _⟩
  dsimp at hendo hcol hrow
  rw [hendo, hcol, hrow]
/-- Zero-initialized inhabited instance on `RallisTriple n K`. -/
scoped instance instInhabitedRallisTriple {n : ℕ} {K : Type*} [Zero K] :
    Inhabited (RallisTriple n K) := ⟨⟨0, 0, 0⟩⟩

section CommRingInvariants
variable {n : ℕ} {K : Type*} [CommRing K]
/-- Krylov column matrix `K_col(A, v)` whose `j`-th column is `(A ^ j).mulVec v`. -/
def krylovCol (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ ((A ^ (j : ℕ)).mulVec v) i
/-- Matrix entry evaluation for `krylovCol`. -/
@[scoped simp] theorem krylovCol_apply (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (i j : Fin n) : krylovCol A v i j = ((A ^ (j : ℕ)).mulVec v) i := rfl
/-- Dual Krylov row matrix `K_row(A, w)` whose `i`-th row is `Matrix.vecMul w (A ^ i)`. -/
def krylovRow (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (Matrix.vecMul w (A ^ (i : ℕ))) j
/-- Matrix entry evaluation for `krylovRow`. -/
@[scoped simp] theorem krylovRow_apply (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K)
    (i j : Fin n) : krylovRow A w i j = (Matrix.vecMul w (A ^ (i : ℕ))) j := rfl
private theorem vecMul_eq_transpose_mulVec (M : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    Matrix.vecMul w M = M.transpose.mulVec w :=
  funext fun _ ↦ by simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
private theorem transpose_pow_eq (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (M ^ k).transpose = M.transpose ^ k := by
  induction k with
  | zero => exact Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply, eq_comm]
  | succ m ih => rw [pow_succ, Matrix.transpose_mul, ih, pow_succ']
/-- Transposing `krylovRow A w` yields `krylovCol A.transpose w`. -/
theorem krylovRow_transpose (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    (krylovRow A w).transpose = krylovCol A.transpose w := by
  refine Matrix.ext fun i j ↦ ?_
  change (Matrix.vecMul w (A ^ (j : ℕ))) i = ((A.transpose ^ (j : ℕ)).mulVec w) i
  rw [vecMul_eq_transpose_mulVec, transpose_pow_eq]
private theorem krylovCol_transpose_priv (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    (krylovCol A v).transpose = krylovRow A.transpose v := by
  have h := krylovRow_transpose A.transpose v
  rw [Matrix.transpose_transpose] at h
  exact Matrix.transpose_inj.mp (by rw [Matrix.transpose_transpose, h])
/-- Degree-`k` Jacquet-Rallis power-pairing moment `w ⬝ᵥ ((A ^ k).mulVec v)`. -/
def jrMoment (k : ℕ) (X : RallisTriple n K) : K :=
  dotProduct X.rowVec ((X.endo ^ k).mulVec X.colVec)
/-- Associative power-shift identity `(w A^i) ⬝ᵥ (A^j v) = jrMoment (i + j) X`. -/
theorem vecMul_pow_dotProduct_mulVec_pow (X : RallisTriple n K) (i j : ℕ) :
    dotProduct (Matrix.vecMul X.rowVec (X.endo ^ i)) ((X.endo ^ j).mulVec X.colVec) =
      jrMoment (i + j) X := by
  unfold jrMoment
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← pow_add]
/-- Rallis Hankel-Gram matrix `H(X) = krylovRow X.endo X.rowVec * krylovCol X.endo X.colVec`. -/
def rallisGram (X : RallisTriple n K) : Matrix (Fin n) (Fin n) K :=
  krylovRow X.endo X.rowVec * krylovCol X.endo X.colVec
/-- Hankel entry formula: the `(i, j)`-entry of `rallisGram X` is `jrMoment (i + j) X`. -/
@[scoped simp] theorem rallisGram_apply (X : RallisTriple n K) (i j : Fin n) :
    rallisGram X i j = jrMoment ((i : ℕ) + (j : ℕ)) X := by
  rw [rallisGram, Matrix.mul_apply]
  exact vecMul_pow_dotProduct_mulVec_pow X (i : ℕ) (j : ℕ)
/-- Symmetry of the Rallis Hankel-Gram matrix under transposition. -/
@[scoped simp] theorem rallisGram_transpose (X : RallisTriple n K) :
    (rallisGram X).transpose = rallisGram X :=
  Matrix.ext fun i j ↦ by rw [Matrix.transpose_apply, rallisGram_apply, rallisGram_apply, add_comm]
/-- Determinant factorization `det H(X) = det K_row(A, w) * det K_col(A, v)`. -/
theorem rallisGram_det (X : RallisTriple n K) :
    (rallisGram X).det = (krylovRow X.endo X.rowVec).det * (krylovCol X.endo X.colVec).det :=
  Matrix.det_mul (krylovRow X.endo X.rowVec) (krylovCol X.endo X.colVec)

/-! ### General linear conjugation action, categorical invariants, and single-orbit rigidity -/

/-- Natural left action of `g ∈ (Matrix (Fin n) (Fin n) K)ˣ` on `RallisTriple n K`. -/
def jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) : RallisTriple n K :=
  ⟨g.val * X.endo * g.inv, g.val.mulVec X.colVec, Matrix.vecMul X.rowVec g.inv⟩
/-- Identity element acts trivially under `jrConj`. -/
@[scoped simp] theorem jrConj_one (X : RallisTriple n K) : jrConj 1 X = X := by
  refine rallisTriple_ext ?_ (Matrix.one_mulVec X.colVec) (Matrix.vecMul_one X.rowVec)
  change 1 * X.endo * 1 = X.endo
  rw [one_mul, mul_one]
/-- Associative group action law `jrConj (g * h) X = jrConj g (jrConj h X)`. -/
theorem jrConj_mul (g h : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) :
    jrConj (g * h) X = jrConj g (jrConj h X) := by
  refine rallisTriple_ext ?_ (Matrix.mulVec_mulVec X.colVec g.val h.val).symm
    (Matrix.vecMul_vecMul X.rowVec h.inv g.inv).symm
  change (g.val * h.val) * X.endo * (h.inv * g.inv) = g.val * (h.val * X.endo * h.inv) * g.inv
  simp only [mul_assoc]
/-- Left inverse cancellation `jrConj g⁻¹ (jrConj g X) = X`. -/
@[scoped simp] theorem jrConj_inv_left (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) :
    jrConj g⁻¹ (jrConj g X) = X := by rw [← jrConj_mul, inv_mul_cancel, jrConj_one]
private theorem conj_pow_eq (g : (Matrix (Fin n) (Fin n) K)ˣ) (A : Matrix (Fin n) (Fin n) K)
    (k : ℕ) : (g.val * A * g.inv) ^ k = g.val * A ^ k * g.inv := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, g.val_inv]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (g.val * A ^ m * g.inv) * (g.val * A * g.inv)
          = g.val * A ^ m * (g.inv * g.val) * A * g.inv := by simp only [mul_assoc]
      _ = g.val * (A ^ m * A) * g.inv := by
        rw [g.inv_val, mul_one]
        simp only [mul_assoc]
/-- Characteristic polynomial invariance under `jrConj`. -/
@[scoped simp] theorem charpoly_jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) :
    (jrConj g X).endo.charpoly = X.endo.charpoly := by
  change ((g.val * X.endo) * g.inv).charpoly = X.endo.charpoly
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, g.inv_val, one_mul]
/-- Left-equivariance of `krylovCol` under `jrConj`: `K_col(g · X) = g * K_col(X)`. -/
theorem krylovCol_jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) :
    krylovCol (jrConj g X).endo (jrConj g X).colVec = g.val * krylovCol X.endo X.colVec := by
  refine Matrix.ext fun i j ↦ ?_
  change (((g.val * X.endo * g.inv) ^ (j : ℕ)).mulVec (g.val.mulVec X.colVec)) i = _
  rw [conj_pow_eq, Matrix.mulVec_mulVec]
  have hmid : (g.val * X.endo ^ (j : ℕ) * g.inv) * g.val = g.val * X.endo ^ (j : ℕ) := by
    rw [mul_assoc, g.inv_val, mul_one]
  rw [hmid, ← Matrix.mulVec_mulVec]
  rfl
/-- Right-equivariance of `krylovRow` under `jrConj`: `K_row(g · X) = K_row(X) * g⁻¹`. -/
theorem krylovRow_jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) :
    krylovRow (jrConj g X).endo (jrConj g X).rowVec = krylovRow X.endo X.rowVec * g.inv := by
  refine Matrix.ext fun i j ↦ ?_
  change (Matrix.vecMul (Matrix.vecMul X.rowVec g.inv) ((g.val * X.endo * g.inv) ^ (i : ℕ))) j = _
  rw [conj_pow_eq, Matrix.vecMul_vecMul]
  have hmid : g.inv * (g.val * X.endo ^ (i : ℕ) * g.inv) = X.endo ^ (i : ℕ) * g.inv := by
    rw [← mul_assoc, ← mul_assoc, g.inv_val, one_mul]
  rw [hmid, ← Matrix.vecMul_vecMul]
  rfl
/-- Exact `GL_n(K)`-invariance of the Rallis Hankel-Gram matrix under `jrConj`. -/
@[scoped simp] theorem rallisGram_jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) :
    rallisGram (jrConj g X) = rallisGram X := by
  rw [rallisGram, krylovRow_jrConj, krylovCol_jrConj]
  calc
    (krylovRow X.endo X.rowVec * g.inv) * (g.val * krylovCol X.endo X.colVec)
        = krylovRow X.endo X.rowVec * (g.inv * g.val) * krylovCol X.endo X.colVec := by
          simp only [mul_assoc]
    _ = rallisGram X := by rw [g.inv_val, mul_one, rallisGram]
/-- Exact `GL_n(K)`-invariance of every power-pairing moment `jrMoment k` under `jrConj`. -/
@[scoped simp] theorem jrMoment_jrConj (k : ℕ) (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : RallisTriple n K) : jrMoment k (jrConj g X) = jrMoment k X := by
  change dotProduct (Matrix.vecMul X.rowVec g.inv)
      (((g.val * X.endo * g.inv) ^ k).mulVec (g.val.mulVec X.colVec)) = jrMoment k X
  rw [jrMoment, conj_pow_eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hcancel : g.inv * (g.val * X.endo ^ k * g.inv) * g.val = X.endo ^ k := by
    calc
      g.inv * (g.val * X.endo ^ k * g.inv) * g.val
          = (g.inv * g.val) * X.endo ^ k * (g.inv * g.val) := by simp only [mul_assoc]
      _ = X.endo ^ k := by rw [g.inv_val, one_mul, mul_one]
  rw [hcancel]
/-- Categorical invariant equivalence: agreement of characteristic polynomials and all moments. -/
def HasSameInvariants (X Y : RallisTriple n K) : Prop :=
  X.endo.charpoly = Y.endo.charpoly ∧ ∀ k : ℕ, jrMoment k X = jrMoment k Y
/-- Any conjugate `jrConj g X` shares all categorical invariants with `X`. -/
theorem hasSameInvariants_jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K) :
    HasSameInvariants (jrConj g X) X :=
  ⟨charpoly_jrConj g X, fun k ↦ jrMoment_jrConj k g X⟩
/-- Regular semisimple Jacquet-Rallis predicate: invertible Gram determinant and separable
characteristic polynomial. -/
def IsRegularTriple (X : RallisTriple n K) : Prop :=
  IsUnit (rallisGram X).det ∧ X.endo.charpoly.Separable
/-- Regularity forces `det K_col(A, v)` to be a unit in `K`. -/
theorem isUnit_krylovCol_det_of_isRegularTriple {X : RallisTriple n K}
    (hreg : IsRegularTriple X) : IsUnit (krylovCol X.endo X.colVec).det :=
  isUnit_of_mul_isUnit_right (rallisGram_det X ▸ hreg.1)
/-- Regularity forces `det K_row(A, w)` to be a unit in `K`. -/
theorem isUnit_krylovRow_det_of_isRegularTriple {X : RallisTriple n K}
    (hreg : IsRegularTriple X) : IsUnit (krylovRow X.endo X.rowVec).det :=
  isUnit_of_mul_isUnit_left (rallisGram_det X ▸ hreg.1)
/-- Stability of `IsRegularTriple` under `jrConj g`. -/
theorem isRegularTriple_jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) {X : RallisTriple n K}
    (hreg : IsRegularTriple X) : IsRegularTriple (jrConj g X) :=
  ⟨(rallisGram_jrConj g X).symm ▸ hreg.1, (charpoly_jrConj g X).symm ▸ hreg.2⟩
/-- Orbit-invariance equivalence `IsRegularTriple (jrConj g X) ↔ IsRegularTriple X`. -/
@[scoped simp] theorem isRegularTriple_jrConj_iff (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : RallisTriple n K) : IsRegularTriple (jrConj g X) ↔ IsRegularTriple X :=
  ⟨fun h ↦ by simpa using isRegularTriple_jrConj g⁻¹ h, isRegularTriple_jrConj g⟩
private theorem krylovCol_stab_priv {X : RallisTriple n K}
    (hK : IsUnit (krylovCol X.endo X.colVec).det) {g : (Matrix (Fin n) (Fin n) K)ˣ}
    (hg : g.val * krylovCol X.endo X.colVec = krylovCol X.endo X.colVec) : g = 1 := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (krylovCol X.endo X.colVec)).mpr hK
  refine Units.ext ?_
  calc
    g.val = (g.val * krylovCol X.endo X.colVec) * u.inv := by
      rw [← hu, mul_assoc, u.val_inv, mul_one]
    _ = 1 := by rw [hg, ← hu, u.val_inv]
/-- Trivial stabilizer theorem: on regular configurations, `jrConj g X = X` implies `g = 1`. -/
theorem jrConj_stabilizer_eq_one {X : RallisTriple n K} (hreg : IsRegularTriple X)
    {g : (Matrix (Fin n) (Fin n) K)ˣ} (hg : jrConj g X = X) : g = 1 := by
  refine krylovCol_stab_priv (isUnit_krylovCol_det_of_isRegularTriple hreg) ?_
  rw [← krylovCol_jrConj, hg]
private theorem pow_dim_eq_neg_sum_charpoly [Nontrivial K] (A : Matrix (Fin n) (Fin n) K) :
    A ^ n = -∑ k : Fin n, A.charpoly.coeff (k : ℕ) • A ^ (k : ℕ) := by
  have hch : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range] at hch
  have hdeg : A.charpoly.natDegree = n :=
    (Matrix.charpoly_natDegree_eq_dim A).trans (Fintype.card_fin n)
  have hlead : A.charpoly.coeff A.charpoly.natDegree = 1 := Matrix.charpoly_monic A
  rw [hdeg] at hlead
  rw [hdeg, Finset.sum_range_succ, hlead, one_smul, ← Fin.sum_univ_eq_sum_range] at hch
  exact eq_neg_of_add_eq_zero_right hch
private theorem mulVec_sum_smul (M : Matrix (Fin n) (Fin n) K) (s : Finset (Fin n))
    (c : Fin n → K) (f : Fin n → Fin n → K) :
    M.mulVec (∑ k ∈ s, c k • f k) = ∑ k ∈ s, c k • M.mulVec (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact funext fun _ ↦ by simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm]
private theorem sum_smul_pow_mulVec_finset (s : Finset (Fin n)) (c : Fin n → K)
    (B : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    (∑ k ∈ s, c k • B ^ (k : ℕ)).mulVec v = ∑ k ∈ s, c k • ((B ^ (k : ℕ)).mulVec v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact funext fun _ ↦ by simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
private theorem mulVec_neg_vec (M : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    M.mulVec (-u) = -M.mulVec u := funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]
private theorem neg_mat_mulVec (M : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    (-M).mulVec u = -M.mulVec u := funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]
private theorem exists_jrConj_priv (hn : 1 ≤ n) {X Y : RallisTriple n K}
    (hKX : IsUnit (krylovCol X.endo X.colVec).det)
    (hKY : IsUnit (krylovCol Y.endo Y.colVec).det) (hinv : HasSameInvariants X Y) :
    ∃ g : (Matrix (Fin n) (Fin n) K)ˣ, jrConj g X = Y := by
  by_cases hnt : Nontrivial K
  · obtain ⟨uX, huX⟩ := (Matrix.isUnit_iff_isUnit_det (krylovCol X.endo X.colVec)).mpr hKX
    obtain ⟨uY, huY⟩ := (Matrix.isUnit_iff_isUnit_det (krylovCol Y.endo Y.colVec)).mpr hKY
    let g : (Matrix (Fin n) (Fin n) K)ˣ := uY * uX⁻¹
    have hgval : g.val = uY.val * uX.inv := rfl
    have hgcol_mat : g.val * uX.val = uY.val := by rw [hgval, mul_assoc, uX.inv_val, mul_one]
    have hpow_col : ∀ k : Fin n, g.val.mulVec ((X.endo ^ (k : ℕ)).mulVec X.colVec) =
        (Y.endo ^ (k : ℕ)).mulVec Y.colVec := fun k ↦ funext fun i ↦ by
      have hentry := congrArg (fun M ↦ M i k) hgcol_mat
      rw [huX, huY] at hentry
      exact hentry
    have hendo_uX : (g.val * X.endo) * uX.val = Y.endo * uY.val := Matrix.ext fun i j ↦ by
      have hvL : (g.val * X.endo).mulVec ((X.endo ^ (j : ℕ)).mulVec X.colVec) =
          g.val.mulVec ((X.endo ^ ((j : ℕ) + 1)).mulVec X.colVec) := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec X.colVec X.endo (X.endo ^ (j : ℕ)),
          ← pow_succ']
      have hvR : Y.endo.mulVec ((Y.endo ^ (j : ℕ)).mulVec Y.colVec) =
          (Y.endo ^ ((j : ℕ) + 1)).mulVec Y.colVec := by
        rw [Matrix.mulVec_mulVec Y.colVec Y.endo (Y.endo ^ (j : ℕ)), ← pow_succ']
      rw [huX, huY]
      change ((g.val * X.endo).mulVec ((X.endo ^ (j : ℕ)).mulVec X.colVec)) i =
        (Y.endo.mulVec ((Y.endo ^ (j : ℕ)).mulVec Y.colVec)) i
      rw [congrFun hvL i, congrFun hvR i]
      by_cases hj : (j : ℕ) + 1 < n
      · exact congrFun (hpow_col ⟨(j : ℕ) + 1, hj⟩) i
      · have hjn : (j : ℕ) + 1 = n := Nat.le_antisymm j.isLt (Nat.not_lt.mp hj)
        rw [hjn, @pow_dim_eq_neg_sum_charpoly n K _ hnt X.endo,
          @pow_dim_eq_neg_sum_charpoly n K _ hnt Y.endo, hinv.1,
          neg_mat_mulVec, neg_mat_mulVec, mulVec_neg_vec, sum_smul_pow_mulVec_finset,
          sum_smul_pow_mulVec_finset, mulVec_sum_smul]
        have hsum_eq : (∑ k : Fin n, Y.endo.charpoly.coeff (k : ℕ) •
            g.val.mulVec ((X.endo ^ (k : ℕ)).mulVec X.colVec)) =
          ∑ k : Fin n, Y.endo.charpoly.coeff (k : ℕ) • ((Y.endo ^ (k : ℕ)).mulVec Y.colVec) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hpow_col k]
        rw [hsum_eq]
    have hendo : g.val * X.endo * g.inv = Y.endo := by
      have h1 : g.val * X.endo = Y.endo * g.val := by
        calc
          g.val * X.endo = ((g.val * X.endo) * uX.val) * uX.inv := by
            rw [mul_assoc, uX.val_inv, mul_one]
          _ = Y.endo * g.val := by rw [hendo_uX, mul_assoc, ← hgval]
      rw [h1, mul_assoc, g.val_inv, mul_one]
    let i0 : Fin n := ⟨0, hn⟩
    have hrow_mat : krylovRow X.endo X.rowVec = krylovRow Y.endo Y.rowVec * g.val := by
      have hgram : rallisGram X = rallisGram Y := Matrix.ext fun r s ↦ by
        rw [rallisGram_apply, rallisGram_apply]
        exact hinv.2 ((r : ℕ) + (s : ℕ))
      rw [rallisGram, rallisGram, ← huX, ← huY] at hgram
      calc
        krylovRow X.endo X.rowVec = (krylovRow X.endo X.rowVec * uX.val) * uX.inv := by
          rw [mul_assoc, uX.val_inv, mul_one]
        _ = krylovRow Y.endo Y.rowVec * g.val := by rw [hgram, mul_assoc, ← hgval]
    have hrow0 : X.rowVec = Matrix.vecMul Y.rowVec g.val := funext fun j ↦ by
      have hent := congrArg (fun M ↦ M i0 j) hrow_mat
      have hL0 : krylovRow X.endo X.rowVec i0 j = X.rowVec j := by
        change (Matrix.vecMul X.rowVec (X.endo ^ (0 : ℕ))) j = X.rowVec j
        rw [pow_zero, Matrix.vecMul_one]
      have hR0 : (krylovRow Y.endo Y.rowVec * g.val) i0 j = (Matrix.vecMul Y.rowVec g.val) j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hY0 : krylovRow Y.endo Y.rowVec i0 k = Y.rowVec k := by
          change (Matrix.vecMul Y.rowVec (Y.endo ^ (0 : ℕ))) k = Y.rowVec k
          rw [pow_zero, Matrix.vecMul_one]
        rw [hY0]
      exact hL0.symm.trans (hent.trans hR0)
    have hcol : (jrConj g X).colVec = Y.colVec := by
      change g.val.mulVec X.colVec = Y.colVec
      simpa [i0] using hpow_col i0
    have hrow : (jrConj g X).rowVec = Y.rowVec := by
      change Matrix.vecMul X.rowVec g.inv = Y.rowVec
      rw [hrow0, Matrix.vecMul_vecMul, g.val_inv, Matrix.vecMul_one]
    exact ⟨g, rallisTriple_ext hendo hcol hrow⟩
  · have hsub : Subsingleton K := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨1, rallisTriple_ext (Matrix.ext fun _ _ ↦ @Subsingleton.elim K hsub _ _)
      (funext fun _ ↦ @Subsingleton.elim K hsub _ _)
      (funext fun _ ↦ @Subsingleton.elim K hsub _ _)⟩
/-- Unique orbit conjugation theorem on regular configurations (`1 ≤ n`). -/
theorem existsUnique_jrConj_of_hasSameInvariants (hn : 1 ≤ n) {X Y : RallisTriple n K}
    (hX : IsRegularTriple X) (hY : IsRegularTriple Y) (hinv : HasSameInvariants X Y) :
    ∃! g : (Matrix (Fin n) (Fin n) K)ˣ, jrConj g X = Y := by
  obtain ⟨g, hg⟩ := exists_jrConj_priv hn (isUnit_krylovCol_det_of_isRegularTriple hX)
    (isUnit_krylovCol_det_of_isRegularTriple hY) hinv
  refine ⟨g, hg, fun h hh ↦ ?_⟩
  dsimp only at hh
  refine (inv_mul_eq_one.mp (jrConj_stabilizer_eq_one hX ?_)).symm
  rw [jrConj_mul, hh, ← hg, jrConj_inv_left]
/-- Categorical invariant characterization of `GL_n(K)`-orbits on regular triples (`1 ≤ n`). -/
theorem jrConj_orbit_iff_hasSameInvariants (hn : 1 ≤ n) {X Y : RallisTriple n K}
    (hX : IsRegularTriple X) (hY : IsRegularTriple Y) :
    (∃ g : (Matrix (Fin n) (Fin n) K)ˣ, jrConj g X = Y) ↔ HasSameInvariants X Y := by
  refine ⟨?_, exists_jrConj_priv hn
    (isUnit_krylovCol_det_of_isRegularTriple hX) (isUnit_krylovCol_det_of_isRegularTriple hY)⟩
  rintro ⟨g, rfl⟩
  exact ⟨(charpoly_jrConj g X).symm, fun k ↦ (jrMoment_jrConj k g X).symm⟩
end CommRingInvariants

/-! ### Quadratic characters, Jacquet-Rallis transfer factors, and pure-inner Hasse dichotomy -/

private theorem neg_one_ne_one_zunits : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
  have hv : (-1 : ℤ) = 1 := congrArg Units.val h
  norm_num at hv
/-- Nontriviality predicate for a quadratic sign character `η : Kˣ →* ℤˣ`. -/
def IsNontrivialQuad {K : Type*} [CommRing K] (η : Kˣ →* ℤˣ) : Prop := ∃ u : Kˣ, η u = -1
/-- Every nontrivial quadratic character `η : Kˣ →* ℤˣ` is surjective onto `{1, -1}`. -/
theorem surjective_of_isNontrivialQuad {K : Type*} [CommRing K]
    {η : Kˣ →* ℤˣ} (hη : IsNontrivialQuad η) : Function.Surjective η := by
  obtain ⟨u, hu⟩ := hη
  intro ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one η⟩
  · exact ⟨u, hu⟩
/-- Order-two quadratic law `η x * η x = 1` for every `η : Kˣ →* ℤˣ`. -/
@[scoped simp] theorem quadChar_mul_self {K : Type*} [CommRing K] (η : Kˣ →* ℤˣ) (x : Kˣ) :
    η x * η x = 1 := Int.units_mul_self (η x)
/-- Self-duality `η x⁻¹ = η x` of any `ℤˣ`-valued multiplicative character. -/
@[scoped simp] theorem quadChar_inv_eq {K : Type*} [CommRing K] (η : Kˣ →* ℤˣ) (x : Kˣ) :
    η x⁻¹ = η x := by
  have h1 : η x⁻¹ * η x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact mul_right_cancel (h1.trans (Int.units_mul_self (η x)).symm)
/-- Archimedean sign quadratic character `x ↦ ±1` on the unit group of a strictly ordered field. -/
def archQuadChar (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Kˣ →* ℤˣ where
  toFun x := if 0 < (x : K) then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    change (if 0 < (x : K) * (y : K) then (1 : ℤˣ) else -1) =
      (if 0 < (x : K) then 1 else -1) * (if 0 < (y : K) then 1 else -1)
    rcases lt_trichotomy 0 (x : K) with hx | hzero | hx
    · rcases lt_trichotomy 0 (y : K) with hy | hyzero | hy
      · simp [hx, hy, mul_pos hx hy]
      · exact absurd hyzero.symm y.ne_zero
      · simp [hx, not_lt.mpr (le_of_lt hy), not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hx hy))]
    · exact absurd hzero.symm x.ne_zero
    · rcases lt_trichotomy 0 (y : K) with hy | hyzero | hy
      · simp [not_lt.mpr (le_of_lt hx), hy, not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hx hy))]
      · exact absurd hyzero.symm y.ne_zero
      · simp [not_lt.mpr (le_of_lt hx), not_lt.mpr (le_of_lt hy), mul_pos_of_neg_of_neg hx hy]
private theorem archQuadChar_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : Kˣ} (hx : 0 < (x : K)) : archQuadChar K x = 1 := by simp [archQuadChar, hx]
private theorem archQuadChar_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : Kˣ} (hx : (x : K) < 0) : archQuadChar K x = -1 := by
  simp [archQuadChar, not_lt.mpr (le_of_lt hx)]
/-- The Archimedean sign character `archQuadChar K` is nontrivial on every ordered field. -/
theorem isNontrivialQuad_archQuadChar (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : IsNontrivialQuad (archQuadChar K) :=
  ⟨-1, archQuadChar_neg (by simp)⟩

section TransferAndHasse
variable {n : ℕ} {K : Type*} [CommRing K]
/-- Guarded determinant unit `det g ∈ Kˣ` of an invertible matrix `g`. -/
def detUnit (g : (Matrix (Fin n) (Fin n) K)ˣ) : Kˣ := Units.map Matrix.detMonoidHom g
/-- Coercion of `detUnit g` to `K` recovers `g.val.det`. -/
@[scoped simp] theorem val_detUnit (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    (detUnit g : K) = g.val.det := rfl
/-- Guarded Krylov column determinant unit `det K_col(X) ∈ Kˣ` of a regular configuration. -/
noncomputable def krylovDetUnit (X : RallisTriple n K) (hreg : IsRegularTriple X) : Kˣ :=
  (isUnit_krylovCol_det_of_isRegularTriple hreg).unit
/-- Coercion of `krylovDetUnit X hreg` to `K`. -/
@[scoped simp] theorem val_krylovDetUnit (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    (krylovDetUnit X hreg : K) = (krylovCol X.endo X.colVec).det :=
  IsUnit.unit_spec (isUnit_krylovCol_det_of_isRegularTriple hreg)
/-- Equivariance `krylovDetUnit (g · X) = detUnit g * krylovDetUnit X`. -/
theorem krylovDetUnit_jrConj (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K)
    (hreg : IsRegularTriple X) : krylovDetUnit (jrConj g X) (isRegularTriple_jrConj g hreg) =
      detUnit g * krylovDetUnit X hreg := Units.ext (by
  rw [val_krylovDetUnit, Units.val_mul, val_detUnit, val_krylovDetUnit, krylovCol_jrConj,
    Matrix.det_mul])
/-- Guarded Rallis Hankel-Gram determinant unit `det H(X) ∈ Kˣ` of a regular configuration. -/
noncomputable def gramDetUnit (X : RallisTriple n K) (hreg : IsRegularTriple X) : Kˣ := hreg.1.unit
/-- Coercion of `gramDetUnit X hreg` to `K`. -/
@[scoped simp] theorem val_gramDetUnit (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    (gramDetUnit X hreg : K) = (rallisGram X).det := IsUnit.unit_spec hreg.1
private theorem gramDetUnit_jrConj_priv (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K)
    (hreg : IsRegularTriple X) :
    gramDetUnit (jrConj g X) (isRegularTriple_jrConj g hreg) = gramDetUnit X hreg :=
  Units.ext (by rw [val_gramDetUnit, val_gramDetUnit, rallisGram_jrConj])
/-- Jacquet-Rallis quadratic transfer factor `Ω_η(X) = η(det K_col(X)) ∈ ℤˣ`. -/
noncomputable def jrTransferFactor (η : Kˣ →* ℤˣ) (X : RallisTriple n K)
    (hreg : IsRegularTriple X) : ℤˣ := η (krylovDetUnit X hreg)
/-- Exact `GL_n(K)`-equivariance `Ω_η(g · X) = η(det g) * Ω_η(X)`. -/
theorem jrTransferFactor_jrConj (η : Kˣ →* ℤˣ) (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    jrTransferFactor η (jrConj g X) (isRegularTriple_jrConj g hreg) =
      η (detUnit g) * jrTransferFactor η X hreg := by
  rw [jrTransferFactor, jrTransferFactor, krylovDetUnit_jrConj, map_mul]
/-- Order-two involution `Ω_η(X) * Ω_η(X) = 1`. -/
@[scoped simp] theorem jrTransferFactor_mul_self (η : Kˣ →* ℤˣ) (X : RallisTriple n K)
    (hreg : IsRegularTriple X) : jrTransferFactor η X hreg * jrTransferFactor η X hreg = 1 :=
  Int.units_mul_self (jrTransferFactor η X hreg)
/-- Quasisplit (`+1`) orbit-matching branch predicate `η(det H(X)) = 1`. -/
def MatchesQuasisplit (η : Kˣ →* ℤˣ) (X : RallisTriple n K) (hreg : IsRegularTriple X) : Prop :=
  η (gramDetUnit X hreg) = 1
/-- Non-quasisplit pure-inner (`-1`) orbit-matching branch predicate `η(det H(X)) = -1`. -/
def MatchesPureInner (η : Kˣ →* ℤˣ) (X : RallisTriple n K) (hreg : IsRegularTriple X) : Prop :=
  η (gramDetUnit X hreg) = -1
/-- Exhaustiveness of the pure-inner Hasse dichotomy on regular configurations. -/
theorem matchesQuasisplit_or_matchesPureInner (η : Kˣ →* ℤˣ) (X : RallisTriple n K)
    (hreg : IsRegularTriple X) : MatchesQuasisplit η X hreg ∨ MatchesPureInner η X hreg :=
  Int.units_eq_one_or (η (gramDetUnit X hreg))
/-- Mutual exclusivity of the `+1` quasisplit and `-1` pure-inner orbit branches. -/
theorem not_matchesQuasisplit_and_matchesPureInner (η : Kˣ →* ℤˣ) (X : RallisTriple n K)
    (hreg : IsRegularTriple X) : ¬ (MatchesQuasisplit η X hreg ∧ MatchesPureInner η X hreg) :=
  fun ⟨hpos, hneg⟩ ↦ neg_one_ne_one_zunits (hneg.symm.trans hpos)
end TransferAndHasse
/-- Nondegenerate Hermitian/symmetric form configuration `(gramUnit, endo, vec)` of rank `n`. -/
structure UnitaryConfig (n : ℕ) (K : Type*) [CommRing K] where
  /-- Invertible `n × n` Gram matrix `J ∈ (Matrix (Fin n) (Fin n) K)ˣ`. -/
  gramUnit : (Matrix (Fin n) (Fin n) K)ˣ
  /-- Endomorphism `B ∈ Matrix (Fin n) (Fin n) K` acting on the space. -/
  endo : Matrix (Fin n) (Fin n) K
  /-- Cyclic vector `u ∈ K^n`. -/
  vec : Fin n → K
/-- Extensionality for `UnitaryConfig`. -/
@[scoped ext] theorem unitaryConfig_ext {n : ℕ} {K : Type*} [CommRing K] {S T : UnitaryConfig n K}
    (hgram : S.gramUnit = T.gramUnit) (hendo : S.endo = T.endo) (hvec : S.vec = T.vec) :
    S = T := by
  rcases S with ⟨_, _, _⟩
  rcases T with ⟨_, _, _⟩
  dsimp at hgram hendo hvec
  rw [hgram, hendo, hvec]
section UnitaryEmbedding
variable {n : ℕ} {K : Type*} [CommRing K]
/-- Canonical embedding of `UnitaryConfig n K` into `RallisTriple n K` via `w = vecMul u J`. -/
def toRallisTriple (S : UnitaryConfig n K) : RallisTriple n K :=
  ⟨S.endo, S.vec, Matrix.vecMul S.vec S.gramUnit.val⟩
/-- Gram-adjoint compatibility `J * B = B^T * J` and symmetry `J^T = J` on `UnitaryConfig`. -/
def IsGramAdjoint (S : UnitaryConfig n K) : Prop :=
  S.gramUnit.val * S.endo = S.endo.transpose * S.gramUnit.val ∧
    S.gramUnit.val.transpose = S.gramUnit.val
/-- Hasse invariant `η(det J) ∈ ℤˣ` of a nondegenerate `UnitaryConfig`. -/
def hasseSign (η : Kˣ →* ℤˣ) (S : UnitaryConfig n K) : ℤˣ := η (detUnit S.gramUnit)
private theorem gram_mul_pow_eq {S : UnitaryConfig n K} (hadj : IsGramAdjoint S) (k : ℕ) :
    S.gramUnit.val * S.endo ^ k = (S.endo ^ k).transpose * S.gramUnit.val := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc
      S.gramUnit.val * S.endo ^ (m + 1)
          = (S.gramUnit.val * S.endo ^ m) * S.endo := by rw [pow_succ, mul_assoc]
      _ = (S.endo ^ m).transpose * (S.gramUnit.val * S.endo) := by rw [ih, mul_assoc]
      _ = (S.endo ^ (m + 1)).transpose * S.gramUnit.val := by
        rw [hadj.1, ← mul_assoc, ← Matrix.transpose_mul, ← pow_succ']
/-- Congruent Gram factorization `H(toRallisTriple S) = K_col(B, u)^T * J * K_col(B, u)`. -/
theorem rallisGram_toRallisTriple {S : UnitaryConfig n K} (hadj : IsGramAdjoint S) :
    rallisGram (toRallisTriple S) =
      (krylovCol S.endo S.vec).transpose * S.gramUnit.val * krylovCol S.endo S.vec := by
  have hrow : krylovRow (toRallisTriple S).endo (toRallisTriple S).rowVec =
      (krylovCol S.endo S.vec).transpose * S.gramUnit.val := Matrix.ext fun i j ↦ by
    change (Matrix.vecMul (Matrix.vecMul S.vec S.gramUnit.val) (S.endo ^ (i : ℕ))) j =
      ((krylovCol S.endo S.vec).transpose * S.gramUnit.val) i j
    rw [Matrix.vecMul_vecMul, gram_mul_pow_eq hadj (i : ℕ), ← Matrix.vecMul_vecMul,
      vecMul_eq_transpose_mulVec (S.endo ^ (i : ℕ)).transpose, Matrix.transpose_transpose]
    rfl
  rw [rallisGram, hrow]
  rfl
/-- Every regular Gram-adjoint configuration has Gram Hasse sign equal to `hasseSign η S`. -/
theorem gramDet_quadChar_eq_hasseSign (η : Kˣ →* ℤˣ) {S : UnitaryConfig n K}
    (hadj : IsGramAdjoint S) (hreg : IsRegularTriple (toRallisTriple S)) :
    η (gramDetUnit (toRallisTriple S) hreg) = hasseSign η S := by
  have hunit : gramDetUnit (toRallisTriple S) hreg =
      krylovDetUnit (toRallisTriple S) hreg * detUnit S.gramUnit *
        krylovDetUnit (toRallisTriple S) hreg := Units.ext (by
    rw [val_gramDetUnit, Units.val_mul, Units.val_mul, val_krylovDetUnit, val_detUnit,
      rallisGram_toRallisTriple hadj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rfl)
  rw [hunit, map_mul, map_mul, mul_comm (η (krylovDetUnit (toRallisTriple S) hreg)),
    mul_assoc, quadChar_mul_self, mul_one]
  rfl
end UnitaryEmbedding

/-- Diagonal signature-`(p, n - p)` Hermitian matrix with `+1` on `< p` and `-1` on `≥ p`. -/
def hermitianSigMat (n p : ℕ) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < p then (1 : K) else -1
/-- Exact unitary Landherr determinant sign `det J_{p, n - p} = (-1) ^ (n - p)` for `p ≤ n`. -/
theorem det_hermitianSigMat {n p : ℕ} (hp : p ≤ n) (K : Type*) [CommRing K] :
    (hermitianSigMat n p K).det = (-1 : K) ^ (n - p) := by
  unfold hermitianSigMat
  rw [Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ if k < p then (1 : K) else -1) n]
  conv_lhs => rw [(Nat.add_sub_of_le hp).symm]
  rw [Finset.prod_range_add]
  have hpos : (∏ k ∈ Finset.range p, (if k < p then (1 : K) else -1)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [Finset.mem_range.mp hk]
  have hcongr : (∏ m ∈ Finset.range (n - p), (if p + m < p then (1 : K) else -1)) =
      ∏ _m ∈ Finset.range (n - p), (-1 : K) :=
    Finset.prod_congr rfl fun m _ ↦ by simp [Nat.not_lt.mpr (Nat.le_add_right p m)]
  rw [hpos, hcongr, Finset.prod_const, Finset.card_range, one_mul]

/-! ### Smooth local orbital matching, partial Fourier duality, and relative fundamental lemma -/

/-- Ring coercion `ℤˣ → C` sending `±1` to `±(1 : C)`. -/
def signCast {C : Type*} [Ring C] (ε : ℤˣ) : C := ((ε : ℤ) : C)
private theorem signCast_mul_priv {C : Type*} [Ring C] (ε₁ ε₂ : ℤˣ) :
    signCast (ε₁ * ε₂) = (signCast ε₁ : C) * signCast ε₂ := by
  rw [signCast, signCast, signCast, Units.val_mul, Int.cast_mul]
/-- Square involution `signCast ε * signCast ε = 1`. -/
@[scoped simp] theorem signCast_mul_self {C : Type*} [Ring C] (ε : ℤˣ) :
    (signCast ε : C) * signCast ε = 1 := by
  rw [← signCast_mul_priv, Int.units_mul_self]
  simp [signCast]
/-- Pure-inner unitary orbital-integral pair `(posOrb, negOrb)` across the `±1` Hermitian forms. -/
structure OrbitalPair (n : ℕ) (K C : Type*) where
  /-- Orbital integral functional on the `+1` quasisplit Hermitian space. -/
  posOrb : RallisTriple n K → C
  /-- Orbital integral functional on the `-1` non-quasisplit pure-inner Hermitian space. -/
  negOrb : RallisTriple n K → C
/-- Extensionality for `OrbitalPair`. -/
@[scoped ext] theorem orbitalPair_ext {n : ℕ} {K C : Type*} {P Q : OrbitalPair n K C}
    (hpos : P.posOrb = Q.posOrb) (hneg : P.negOrb = Q.negOrb) : P = Q :=
  congrArg₂ OrbitalPair.mk hpos hneg
/-- Pointwise zero instance on `OrbitalPair n K C`. -/
scoped instance instZeroOrbitalPair {n : ℕ} {K C : Type*} [Zero C] :
    Zero (OrbitalPair n K C) := ⟨⟨fun _ ↦ 0, fun _ ↦ 0⟩⟩
/-- Pointwise addition instance on `OrbitalPair n K C`. -/
scoped instance instAddOrbitalPair {n : ℕ} {K C : Type*} [Add C] :
    Add (OrbitalPair n K C) :=
  ⟨fun P Q ↦ ⟨fun X ↦ P.posOrb X + Q.posOrb X, fun X ↦ P.negOrb X + Q.negOrb X⟩⟩
/-- Pointwise scalar multiplication of an `OrbitalPair` by `c ∈ C`. -/
def orbitalScale {n : ℕ} {K C : Type*} [Mul C] (c : C) (P : OrbitalPair n K C) :
    OrbitalPair n K C := ⟨fun X ↦ c * P.posOrb X, fun X ↦ c * P.negOrb X⟩

section OrbitalTransfer
variable {n : ℕ} {K C : Type*} [CommRing K] [CommRing C]
/-- Strict `GL_n(K)`-conjugation invariance on regular configurations. -/
def IsConjInvariant (f : RallisTriple n K → C) : Prop :=
  ∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K),
    IsRegularTriple X → f (jrConj g X) = f X
/-- Componentwise conjugation invariance of an `OrbitalPair`. -/
def IsInvariantPair (P : OrbitalPair n K C) : Prop :=
  IsConjInvariant P.posOrb ∧ IsConjInvariant P.negOrb
/-- `η`-twisted `GL_n(K)`-orbital equivariance `orb(g · X) = η(det g) * orb(X)`. -/
def IsEtaOrbital (η : Kˣ →* ℤˣ) (orb : RallisTriple n K → C) : Prop :=
  ∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K),
    IsRegularTriple X → orb (jrConj g X) = signCast (η (detUnit g)) * orb X
/-- Transfer-factor normalized `GL_n`-orbital integral `Ω_η(X) * orb(X)`. -/
noncomputable def normalizedOrbital (η : Kˣ →* ℤˣ) (orb : RallisTriple n K → C)
    (X : RallisTriple n K) (hreg : IsRegularTriple X) : C :=
  signCast (jrTransferFactor η X hreg) * orb X
/-- Strict `GL_n(K)`-orbit invariance of `normalizedOrbital η orb` for any `η`-orbital `orb`. -/
theorem normalizedOrbital_jrConj {η : Kˣ →* ℤˣ} {orb : RallisTriple n K → C}
    (horb : IsEtaOrbital η orb) (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    normalizedOrbital η orb (jrConj g X) (isRegularTriple_jrConj g hreg) =
      normalizedOrbital η orb X hreg := by
  unfold normalizedOrbital
  rw [jrTransferFactor_jrConj η g X hreg, horb g X hreg, signCast_mul_priv]
  calc
    ((signCast (η (detUnit g)) : C) * signCast (jrTransferFactor η X hreg)) *
        (signCast (η (detUnit g)) * orb X)
        = (signCast (η (detUnit g)) * signCast (η (detUnit g))) *
            (signCast (jrTransferFactor η X hreg) * orb X) := by ring
    _ = signCast (jrTransferFactor η X hreg) * orb X := by rw [signCast_mul_self, one_mul]
omit [CommRing C] in
/-- Pure-inner Hasse-branch orbital selector choosing `P.posOrb X` vs `P.negOrb X`. -/
noncomputable def evalOrbitalPair (η : Kˣ →* ℤˣ) (P : OrbitalPair n K C)
    (X : RallisTriple n K) (hreg : IsRegularTriple X) : C :=
  if η (gramDetUnit X hreg) = 1 then P.posOrb X else P.negOrb X
omit [CommRing C] in
private theorem evalOrbitalPair_jrConj_priv (η : Kˣ →* ℤˣ) {P : OrbitalPair n K C}
    (hP : IsInvariantPair P) (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    evalOrbitalPair η P (jrConj g X) (isRegularTriple_jrConj g hreg) =
      evalOrbitalPair η P X hreg := by
  unfold evalOrbitalPair
  rw [gramDetUnit_jrConj_priv g X hreg, hP.1 g X hreg, hP.2 g X hreg]
/-- Smooth local orbital-integral matching predicate across regular configurations. -/
def IsOrbitalMatch (η : Kˣ →* ℤˣ) (orb : RallisTriple n K → C) (P : OrbitalPair n K C) : Prop :=
  IsEtaOrbital η orb ∧ IsInvariantPair P ∧
    ∀ (X : RallisTriple n K) (hreg : IsRegularTriple X),
      normalizedOrbital η orb X hreg = evalOrbitalPair η P X hreg
/-- Additivity of `IsOrbitalMatch`. -/
theorem isOrbitalMatch_add {η : Kˣ →* ℤˣ} {orb₁ orb₂ : RallisTriple n K → C}
    {P₁ P₂ : OrbitalPair n K C} (h₁ : IsOrbitalMatch η orb₁ P₁) (h₂ : IsOrbitalMatch η orb₂ P₂) :
    IsOrbitalMatch η (fun X ↦ orb₁ X + orb₂ X) (P₁ + P₂) := by
  refine ⟨fun g X hreg ↦ ?_, ⟨fun g X hreg ↦ ?_, fun g X hreg ↦ ?_⟩, fun X hreg ↦ ?_⟩
  · change orb₁ (jrConj g X) + orb₂ (jrConj g X) = signCast (η (detUnit g)) * (orb₁ X + orb₂ X)
    rw [h₁.1 g X hreg, h₂.1 g X hreg, mul_add]
  · change P₁.posOrb (jrConj g X) + P₂.posOrb (jrConj g X) = P₁.posOrb X + P₂.posOrb X
    rw [h₁.2.1.1 g X hreg, h₂.2.1.1 g X hreg]
  · change P₁.negOrb (jrConj g X) + P₂.negOrb (jrConj g X) = P₁.negOrb X + P₂.negOrb X
    rw [h₁.2.1.2 g X hreg, h₂.2.1.2 g X hreg]
  · have hlin : normalizedOrbital η (fun Y ↦ orb₁ Y + orb₂ Y) X hreg =
        normalizedOrbital η orb₁ X hreg + normalizedOrbital η orb₂ X hreg :=
      mul_add (signCast (jrTransferFactor η X hreg)) (orb₁ X) (orb₂ X)
    rw [hlin, h₁.2.2 X hreg, h₂.2.2 X hreg]
    unfold evalOrbitalPair
    by_cases hsign : η (gramDetUnit X hreg) = 1
    · simp [hsign, HAdd.hAdd, Add.add]
    · simp [hsign, HAdd.hAdd, Add.add]
/-- Scalar linearity of `IsOrbitalMatch`. -/
theorem isOrbitalMatch_scale {η : Kˣ →* ℤˣ} {orb : RallisTriple n K → C}
    {P : OrbitalPair n K C} (c : C) (hm : IsOrbitalMatch η orb P) :
    IsOrbitalMatch η (fun X ↦ c * orb X) (orbitalScale c P) := by
  refine ⟨fun g X hreg ↦ ?_, ⟨fun g X hreg ↦ ?_, fun g X hreg ↦ ?_⟩, fun X hreg ↦ ?_⟩
  · change c * orb (jrConj g X) = signCast (η (detUnit g)) * (c * orb X)
    rw [hm.1 g X hreg]
    ring
  · simp [orbitalScale, hm.2.1.1 g X hreg]
  · simp [orbitalScale, hm.2.1.2 g X hreg]
  · have hmul : normalizedOrbital η (fun Y ↦ c * orb Y) X hreg =
        c * normalizedOrbital η orb X hreg := by
      unfold normalizedOrbital
      ring
    rw [hmul, hm.2.2 X hreg]
    unfold evalOrbitalPair
    by_cases hsign : η (gramDetUnit X hreg) = 1
    · simp [hsign, orbitalScale]
    · simp [hsign, orbitalScale]
/-- Forward local transfer constructing an `η`-equivariant `GL_n`-orbital functional. -/
noncomputable def glTransferOrb (η : Kˣ →* ℤˣ) (P : OrbitalPair n K C)
    (X : RallisTriple n K) : C := by
  classical
  exact if hreg : IsRegularTriple X then
    signCast (jrTransferFactor η X hreg) * evalOrbitalPair η P X hreg
  else 0
/-- Bidirectional smooth orbital matching for `glTransferOrb η P`. -/
theorem isOrbitalMatch_glTransferOrb (η : Kˣ →* ℤˣ) {P : OrbitalPair n K C}
    (hP : IsInvariantPair P) : IsOrbitalMatch η (glTransferOrb η P) P := by
  refine ⟨fun g X hreg ↦ ?_, hP, fun X hreg ↦ ?_⟩
  · have hreg' : IsRegularTriple (jrConj g X) := isRegularTriple_jrConj g hreg
    unfold glTransferOrb
    simp only [hreg', hreg, ↓reduceDIte]
    rw [jrTransferFactor_jrConj η g X hreg, evalOrbitalPair_jrConj_priv η hP g X hreg,
      signCast_mul_priv, mul_assoc]
  · unfold normalizedOrbital glTransferOrb
    simp only [hreg, ↓reduceDIte]
    rw [← mul_assoc, signCast_mul_self, one_mul]
/-- Every forward-transferred functional `glTransferOrb η P` of an invariant pair is `η`-orbital. -/
theorem isEtaOrbital_glTransferOrb (η : Kˣ →* ℤˣ) {P : OrbitalPair n K C}
    (hP : IsInvariantPair P) : IsEtaOrbital η (glTransferOrb η P) :=
  (isOrbitalMatch_glTransferOrb η hP).1
/-- Reverse local transfer splitting an `η`-equivariant `GL_n`-orbital across `±1` branches. -/
noncomputable def unitaryTransfer (η : Kˣ →* ℤˣ) (orb : RallisTriple n K → C) :
    OrbitalPair n K C where
  posOrb X := by
    classical
    exact if hreg : IsRegularTriple X then
      if η (gramDetUnit X hreg) = 1 then normalizedOrbital η orb X hreg else 0
    else 0
  negOrb X := by
    classical
    exact if hreg : IsRegularTriple X then
      if η (gramDetUnit X hreg) = -1 then normalizedOrbital η orb X hreg else 0
    else 0
/-- Every `η`-equivariant `GL_n`-orbital functional matches `unitaryTransfer η orb`. -/
theorem isOrbitalMatch_unitaryTransfer {η : Kˣ →* ℤˣ} {orb : RallisTriple n K → C}
    (horb : IsEtaOrbital η orb) : IsOrbitalMatch η orb (unitaryTransfer η orb) := by
  have hinv : IsInvariantPair (unitaryTransfer η orb) := by
    refine ⟨fun g X hreg ↦ ?_, fun g X hreg ↦ ?_⟩
    · have hreg' : IsRegularTriple (jrConj g X) := isRegularTriple_jrConj g hreg
      simp only [unitaryTransfer, hreg', hreg, ↓reduceDIte]
      rw [gramDetUnit_jrConj_priv g X hreg, normalizedOrbital_jrConj horb g X hreg]
    · have hreg' : IsRegularTriple (jrConj g X) := isRegularTriple_jrConj g hreg
      simp only [unitaryTransfer, hreg', hreg, ↓reduceDIte]
      rw [gramDetUnit_jrConj_priv g X hreg, normalizedOrbital_jrConj horb g X hreg]
  refine ⟨horb, hinv, fun X hreg ↦ ?_⟩
  unfold evalOrbitalPair unitaryTransfer
  rcases Int.units_eq_one_or (η (gramDetUnit X hreg)) with hpos | hneg
  · simp [hreg, hpos]
  · simp [hreg, hneg]
end OrbitalTransfer

/-- Characteristic-zero idempotent decomposition of `evalOrbitalPair` via `(1 ± η(det H)) / 2`. -/
theorem evalOrbitalPair_eq_half_sum {n : ℕ} {K F : Type*} [CommRing K] [Field F] [CharZero F]
    (η : Kˣ →* ℤˣ) (P : OrbitalPair n K F) (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    evalOrbitalPair η P X hreg =
      (2 : F)⁻¹ * ((1 + signCast (η (gramDetUnit X hreg))) * P.posOrb X +
        (1 - signCast (η (gramDetUnit X hreg))) * P.negOrb X) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  unfold evalOrbitalPair
  rcases Int.units_eq_one_or (η (gramDetUnit X hreg)) with hpos | hneg
  · simp only [hpos, ↓reduceIte, show signCast (1 : ℤˣ) = (1 : F) by simp [signCast]]
    calc
      P.posOrb X = (2 : F)⁻¹ * (2 * P.posOrb X) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      _ = (2 : F)⁻¹ * ((1 + 1) * P.posOrb X + (1 - 1) * P.negOrb X) := by ring
  · simp only [hneg, neg_one_ne_one_zunits, ↓reduceIte,
      show signCast (-1 : ℤˣ) = (-1 : F) by simp [signCast]]
    calc
      P.negOrb X = (2 : F)⁻¹ * (2 * P.negOrb X) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      _ = (2 : F)⁻¹ * ((1 + -1) * P.posOrb X + (1 - -1) * P.negOrb X) := by ring

/-- Fourth-root Weil phase `(weilUnit, sqSign)` satisfying `weilUnit ^ 2 = ±1`. -/
structure WeilPhase (C : Type*) [CommRing C] where
  /-- Invertible Weil index `γ_ψ ∈ Cˣ`. -/
  weilUnit : Cˣ
  /-- Quadratic square sign `ε_ψ ∈ ℤˣ`. -/
  sqSign : ℤˣ
/-- Extensionality for `WeilPhase`. -/
@[scoped ext] theorem weilPhase_ext {C : Type*} [CommRing C] {W₁ W₂ : WeilPhase C}
    (hunit : W₁.weilUnit = W₂.weilUnit) (hsign : W₁.sqSign = W₂.sqSign) : W₁ = W₂ :=
  congrArg₂ WeilPhase.mk hunit hsign
/-- Fourth-root validity predicate `(W.weilUnit : C) * W.weilUnit = signCast W.sqSign`. -/
def IsWeilPhase {C : Type*} [CommRing C] (W : WeilPhase C) : Prop :=
  (W.weilUnit : C) * (W.weilUnit : C) = signCast W.sqSign
/-- Partial Fourier transpose-swap involution `(A, v, w) ↦ (A^T, w, v)` on `RallisTriple n K`. -/
def jrDualSwap {n : ℕ} {K : Type*} (X : RallisTriple n K) : RallisTriple n K :=
  ⟨X.endo.transpose, X.rowVec, X.colVec⟩
/-- Involutivity `jrDualSwap (jrDualSwap X) = X`. -/
@[scoped simp] theorem jrDualSwap_involutive {n : ℕ} {K : Type*} (X : RallisTriple n K) :
    jrDualSwap (jrDualSwap X) = X := rallisTriple_ext (Matrix.transpose_transpose X.endo) rfl rfl
/-- Weil-weighted partial Fourier transform on the `GL_n` orbital side. -/
def glFourierOrb {n : ℕ} {K C : Type*} [CommRing C] (W : WeilPhase C)
    (orb : RallisTriple n K → C) (X : RallisTriple n K) : C :=
  (W.weilUnit : C) * orb (jrDualSwap X)
/-- Weil-weighted partial Fourier transform on `OrbitalPair`, with `+γ_ψ` on `posOrb` and `-γ_ψ`
(Hasse sign reversal) on `negOrb`. -/
def unitaryFourier {n : ℕ} {K C : Type*} [CommRing C] (W : WeilPhase C)
    (P : OrbitalPair n K C) : OrbitalPair n K C :=
  ⟨fun X ↦ (W.weilUnit : C) * P.posOrb (jrDualSwap X),
   fun X ↦ -(W.weilUnit : C) * P.negOrb (jrDualSwap X)⟩
/-- Iterating `unitaryFourier W` twice scales both components of `P` by `signCast W.sqSign`. -/
theorem unitaryFourier_twice {n : ℕ} {K C : Type*} [CommRing C] {W : WeilPhase C}
    (hW : IsWeilPhase W) (P : OrbitalPair n K C) :
    unitaryFourier W (unitaryFourier W P) = orbitalScale (signCast W.sqSign) P := by
  refine orbitalPair_ext (funext fun X ↦ ?_) (funext fun X ↦ ?_)
  · simp only [unitaryFourier, orbitalScale, jrDualSwap_involutive]
    rw [← mul_assoc, hW]
  · simp only [unitaryFourier, orbitalScale, jrDualSwap_involutive]
    rw [← mul_assoc, (neg_mul_neg (W.weilUnit : C) (W.weilUnit : C)).trans hW]

section FourierAndFundamentalLemma
variable {n : ℕ} {K C : Type*} [CommRing K] [CommRing C]
/-- Exact Rallis Hankel-Gram invariance under `jrDualSwap`. -/
@[scoped simp] theorem rallisGram_jrDualSwap (X : RallisTriple n K) :
    rallisGram (jrDualSwap X) = rallisGram X := by
  change krylovRow X.endo.transpose X.colVec * krylovCol X.endo.transpose X.rowVec = rallisGram X
  rw [← krylovCol_transpose_priv, ← krylovRow_transpose, ← Matrix.transpose_mul, ← rallisGram,
    rallisGram_transpose]
/-- Preservation of `IsRegularTriple` under `jrDualSwap`. -/
theorem isRegularTriple_jrDualSwap {X : RallisTriple n K} (hreg : IsRegularTriple X) :
    IsRegularTriple (jrDualSwap X) :=
  ⟨(rallisGram_jrDualSwap X).symm ▸ hreg.1, (Matrix.charpoly_transpose X.endo).symm ▸ hreg.2⟩
private theorem gramDetUnit_dual_priv (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    gramDetUnit (jrDualSwap X) (isRegularTriple_jrDualSwap hreg) = gramDetUnit X hreg :=
  Units.ext (by rw [val_gramDetUnit, val_gramDetUnit, rallisGram_jrDualSwap])
private theorem gram_eq_row_mul_col_unit (X : RallisTriple n K) (hreg : IsRegularTriple X) :
    gramDetUnit X hreg =
      (isUnit_krylovRow_det_of_isRegularTriple hreg).unit * krylovDetUnit X hreg :=
  Units.ext (by
    rw [val_gramDetUnit, Units.val_mul, IsUnit.unit_spec, val_krylovDetUnit, rallisGram_det])
/-- Wei Zhang's transfer-factor duality identity `Ω_η(X^∨) = η(det H(X)) * Ω_η(X)`. -/
theorem jrTransferFactor_jrDualSwap (η : Kˣ →* ℤˣ) (X : RallisTriple n K)
    (hreg : IsRegularTriple X) :
    jrTransferFactor η (jrDualSwap X) (isRegularTriple_jrDualSwap hreg) =
      η (gramDetUnit X hreg) * jrTransferFactor η X hreg := by
  have hcol_eq_row : krylovDetUnit (jrDualSwap X) (isRegularTriple_jrDualSwap hreg) =
      (isUnit_krylovRow_det_of_isRegularTriple hreg).unit := Units.ext (by
    rw [val_krylovDetUnit, IsUnit.unit_spec]
    change (krylovCol X.endo.transpose X.rowVec).det = (krylovRow X.endo X.rowVec).det
    rw [← krylovRow_transpose, Matrix.det_transpose])
  rw [jrTransferFactor, jrTransferFactor, hcol_eq_row, gram_eq_row_mul_col_unit, map_mul,
    mul_assoc, quadChar_mul_self, mul_one]
/-- Local Fourier compatibility theorem: smooth orbital matching commutes with partial Fourier
involution up to the Hasse sign flip `-γ_ψ` on the pure-inner unitary form. -/
theorem isOrbitalMatch_fourier {η : Kˣ →* ℤˣ} {orb : RallisTriple n K → C}
    {P : OrbitalPair n K C} (W : WeilPhase C) (hm : IsOrbitalMatch η orb P) :
    IsOrbitalMatch η (glFourierOrb W orb) (unitaryFourier W P) := by
  let contra : (Matrix (Fin n) (Fin n) K)ˣ → (Matrix (Fin n) (Fin n) K)ˣ := fun g ↦
    ⟨g.inv.transpose, g.val.transpose,
      by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]⟩
  have hswap_conj : ∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : RallisTriple n K),
      jrDualSwap (jrConj g X) = jrConj (contra g) (jrDualSwap X) := fun g X ↦ by
    refine rallisTriple_ext ?_ (vecMul_eq_transpose_mulVec g.inv X.rowVec) ?_
    · change (g.val * X.endo * g.inv).transpose =
        g.inv.transpose * X.endo.transpose * g.val.transpose
      rw [Matrix.transpose_mul, Matrix.transpose_mul, mul_assoc]
    · change g.val.mulVec X.colVec = Matrix.vecMul X.colVec g.val.transpose
      rw [vecMul_eq_transpose_mulVec, Matrix.transpose_transpose]
  have hdet_contra : ∀ g : (Matrix (Fin n) (Fin n) K)ˣ,
      η (detUnit (contra g)) = η (detUnit g) := fun g ↦ by
    have hmul_one : detUnit (contra g) * detUnit g = 1 := Units.ext (by
      rw [Units.val_mul, val_detUnit, val_detUnit]
      change g.inv.transpose.det * g.val.det = 1
      rw [Matrix.det_transpose, ← Matrix.det_mul, g.inv_val, Matrix.det_one])
    rw [mul_eq_one_iff_eq_inv.mp hmul_one, quadChar_inv_eq]
  refine ⟨fun g X hreg ↦ ?_, ⟨fun g X hreg ↦ ?_, fun g X hreg ↦ ?_⟩, fun X hreg ↦ ?_⟩
  · rw [glFourierOrb, glFourierOrb, hswap_conj,
      hm.1 (contra g) (jrDualSwap X) (isRegularTriple_jrDualSwap hreg), hdet_contra]
    ring
  · simp only [unitaryFourier, hswap_conj,
      hm.2.1.1 (contra g) (jrDualSwap X) (isRegularTriple_jrDualSwap hreg)]
  · simp only [unitaryFourier, hswap_conj,
      hm.2.1.2 (contra g) (jrDualSwap X) (isRegularTriple_jrDualSwap hreg)]
  · have hdual_match := hm.2.2 (jrDualSwap X) (isRegularTriple_jrDualSwap hreg)
    have htf_inv : jrTransferFactor η X hreg = η (gramDetUnit X hreg) *
        jrTransferFactor η (jrDualSwap X) (isRegularTriple_jrDualSwap hreg) := by
      rw [jrTransferFactor_jrDualSwap η X hreg, ← mul_assoc, quadChar_mul_self, one_mul]
    rw [normalizedOrbital, glFourierOrb, htf_inv, signCast_mul_priv]
    have hrew : (signCast (η (gramDetUnit X hreg)) *
          signCast (jrTransferFactor η (jrDualSwap X) (isRegularTriple_jrDualSwap hreg))) *
        ((W.weilUnit : C) * orb (jrDualSwap X)) = (W.weilUnit : C) *
          signCast (η (gramDetUnit X hreg)) *
          normalizedOrbital η orb (jrDualSwap X) (isRegularTriple_jrDualSwap hreg) := by
      rw [normalizedOrbital]
      ring
    rw [hrew, hdual_match]
    unfold evalOrbitalPair unitaryFourier
    rw [gramDetUnit_dual_priv X hreg]
    rcases Int.units_eq_one_or (η (gramDetUnit X hreg)) with hpos | hneg
    · simp [hpos, signCast]
    · simp [hneg, signCast]
/-- Integral Jacquet-Rallis configuration over `O : Subring K`. -/
def IsIntegralTriple (O : Subring K) (X : RallisTriple n K) : Prop :=
  (∀ i j : Fin n, X.endo i j ∈ O) ∧ (∀ i : Fin n, X.colVec i ∈ O) ∧ ∀ i : Fin n, X.rowVec i ∈ O
/-- Membership of a ring unit `u ∈ Kˣ` in the unit group `Oˣ` of `O : Subring K`. -/
def MemSubringUnits (O : Subring K) (u : Kˣ) : Prop := u.val ∈ O ∧ u.inv ∈ O
/-- Unramified quadratic character predicate: triviality on all integral units `Oˣ`. -/
def IsUnramifiedQuad (O : Subring K) (η : Kˣ →* ℤˣ) : Prop :=
  ∀ u : Kˣ, MemSubringUnits O u → η u = 1
private theorem pow_mem_subring {O : Subring K} {A : Matrix (Fin n) (Fin n) K}
    (hA : ∀ i j : Fin n, A i j ∈ O) (k : ℕ) : ∀ i j : Fin n, (A ^ k) i j ∈ O := by
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact O.sum_mem fun r _ ↦ O.mul_mem (ih i r) (hA r j)
private theorem det_mem_subring {O : Subring K} {M : Matrix (Fin n) (Fin n) K}
    (hM : ∀ i j : Fin n, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine O.sum_mem fun σ _ ↦ ?_
  have hprod : (∏ i : Fin n, M (σ i) i) ∈ O := O.prod_mem fun i _ ↦ hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hprod
  · simpa [hs] using O.neg_mem hprod
private theorem krylov_unit_of_unimod_priv {O : Subring K} {X : RallisTriple n K}
    (hreg : IsRegularTriple X) (hInt : IsIntegralTriple O X)
    (hGram : MemSubringUnits O (gramDetUnit X hreg)) :
    MemSubringUnits O (krylovDetUnit X hreg) := by
  have hcol_mem : (krylovCol X.endo X.colVec).det ∈ O := det_mem_subring fun i j ↦ by
    rw [krylovCol_apply, Matrix.mulVec, dotProduct]
    exact O.sum_mem fun k _ ↦ O.mul_mem (pow_mem_subring hInt.1 (j : ℕ) i k) (hInt.2.1 k)
  have hrow_mem : (krylovRow X.endo X.rowVec).det ∈ O := det_mem_subring fun i j ↦ by
    rw [krylovRow_apply, Matrix.vecMul, dotProduct]
    exact O.sum_mem fun k _ ↦ O.mul_mem (hInt.2.2 k) (pow_mem_subring hInt.1 (i : ℕ) k j)
  refine ⟨val_krylovDetUnit X hreg ▸ hcol_mem, ?_⟩
  let uRow : Kˣ := (isUnit_krylovRow_det_of_isRegularTriple hreg).unit
  have huinv : (krylovDetUnit X hreg)⁻¹ = (gramDetUnit X hreg)⁻¹ * uRow := by
    rw [gram_eq_row_mul_col_unit, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hval_eq : (krylovDetUnit X hreg).inv =
      (gramDetUnit X hreg).inv * (krylovRow X.endo X.rowVec).det := by
    simpa [uRow, Units.val_mul, IsUnit.unit_spec] using congrArg Units.val huinv
  rw [hval_eq]
  exact O.mul_mem hGram.2 hrow_mem
/-- Predicate stating that `X` lies in the `GL_n(K)`-orbit of a regular unimodular `O`-integral
configuration. -/
def InUnimodOrbit (O : Subring K) (X : RallisTriple n K) : Prop :=
  ∃ (g : (Matrix (Fin n) (Fin n) K)ˣ) (Y : RallisTriple n K) (hY : IsRegularTriple Y),
    IsIntegralTriple O Y ∧ MemSubringUnits O (gramDetUnit Y hY) ∧ X = jrConj g Y
/-- Orbit invariance of `InUnimodOrbit O` under `jrConj g`. -/
@[scoped simp] theorem inUnimodOrbit_jrConj_iff (O : Subring K) (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : RallisTriple n K) : InUnimodOrbit O (jrConj g X) ↔ InUnimodOrbit O X :=
  ⟨fun ⟨h, Y, hY, hInt, hGram, heq⟩ ↦
      ⟨g⁻¹ * h, Y, hY, hInt, hGram, by rw [jrConj_mul, ← heq, jrConj_inv_left]⟩,
   fun ⟨h, Y, hY, hInt, hGram, heq⟩ ↦
      ⟨g * h, Y, hY, hInt, hGram, by rw [heq, ← jrConj_mul]⟩⟩
/-- Hyperspecial spherical `GL_n`-orbital functional on the unimodular `O`-saturation. -/
noncomputable def sphericalGlOrb (O : Subring K) (η : Kˣ →* ℤˣ) (X : RallisTriple n K) : C := by
  classical
  exact if hreg : IsRegularTriple X then
    if InUnimodOrbit O X then signCast (jrTransferFactor η X hreg) else 0
  else 0
/-- Hyperspecial spherical pure-inner `OrbitalPair` `(1_{unimod}, 0)` with vanishing ramified
inner-form component. -/
noncomputable def sphericalPair (O : Subring K) : OrbitalPair n K C where
  posOrb X := by
    classical
    exact if IsRegularTriple X ∧ InUnimodOrbit O X then 1 else 0
  negOrb _ := 0
/-- Normalization at unimodular `O`-integral points: `sphericalGlOrb O η Y = 1`. -/
theorem sphericalGlOrb_apply_unimodular {O : Subring K} {η : Kˣ →* ℤˣ}
    (hη : IsUnramifiedQuad O η) {Y : RallisTriple n K} (hY : IsRegularTriple Y)
    (hInt : IsIntegralTriple O Y) (hGram : MemSubringUnits O (gramDetUnit Y hY)) :
    (sphericalGlOrb O η Y : C) = 1 := by
  have horb : InUnimodOrbit O Y := ⟨1, Y, hY, hInt, hGram, (jrConj_one Y).symm⟩
  have htf : jrTransferFactor η Y hY = 1 :=
    hη (krylovDetUnit Y hY) (krylov_unit_of_unimod_priv hY hInt hGram)
  simp [sphericalGlOrb, hY, horb, htf, signCast]
/-- Unramified Relative Fundamental Identity: for any unramified quadratic character `η`, the
hyperspecial spherical `GL_n`-orbital functional `sphericalGlOrb O η` smoothly matches the
pure-inner spherical pair `sphericalPair O = (1_{unimod}, 0)` with vanishing second component. -/
theorem fundamentalLemma_unramified_match {O : Subring K} {η : Kˣ →* ℤˣ}
    (hη : IsUnramifiedQuad O η) :
    IsOrbitalMatch η (sphericalGlOrb O η : RallisTriple n K → C) (sphericalPair O) := by
  refine ⟨fun g X hreg ↦ ?_, ⟨fun g X hreg ↦ ?_, fun _ _ _ ↦ rfl⟩, fun X hreg ↦ ?_⟩
  · have hreg' : IsRegularTriple (jrConj g X) := isRegularTriple_jrConj g hreg
    simp only [sphericalGlOrb, hreg', hreg, ↓reduceDIte, inUnimodOrbit_jrConj_iff]
    rw [jrTransferFactor_jrConj η g X hreg, signCast_mul_priv]
    by_cases hu : InUnimodOrbit O X
    · simp [hu]
    · simp [hu]
  · classical
    have hreg' : IsRegularTriple (jrConj g X) := isRegularTriple_jrConj g hreg
    simp only [sphericalPair, inUnimodOrbit_jrConj_iff, hreg, hreg', true_and]
  · classical
    simp only [normalizedOrbital, sphericalGlOrb, evalOrbitalPair, sphericalPair, hreg, ↓reduceDIte]
    by_cases hu : InUnimodOrbit O X
    · obtain ⟨g, Y, hY, hInt, hGram, rfl⟩ := hu
      have hqs : η (gramDetUnit (jrConj g Y) hreg) = 1 :=
        gramDetUnit_jrConj_priv g Y hY ▸ hη (gramDetUnit Y hY) hGram
      have hu' : InUnimodOrbit O (jrConj g Y) := ⟨g, Y, hY, hInt, hGram, rfl⟩
      simp [hu', hqs]
    · rcases Int.units_eq_one_or (η (gramDetUnit X hreg)) with hpos | hneg
      · simp [hu, hpos]
      · simp [hu, hneg]
end FourierAndFundamentalLemma

/-! ### Closed ground configurations in ranks `2` and `3` and sharpness counterexamples -/

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
private theorem fin_ne_of_val {m : ℕ} {i j : Fin m} (h : (i : ℕ) ≠ (j : ℕ)) : i ≠ j :=
  fun e ↦ h (congrArg Fin.val e)
/-- Closed unimodular rank-`2` configuration over `ℚ` matching the `+1` quasisplit branch. -/
def tripleTwoPos : RallisTriple 2 ℚ := ⟨Matrix.of ![![0, 1], ![1, 2]], ![1, 2], ![5, 12]⟩
/-- Closed rank-`2` configuration over `ℚ` matching the `-1` non-quasisplit pure-inner branch. -/
def tripleTwoNeg : RallisTriple 2 ℚ := ⟨Matrix.of ![![1, 2], ![0, 3]], ![2, 1], ![1, -2]⟩
/-- Closed rank-`3` regular configuration over `ℚ` with distinct eigenvalues `1, 2, 3`. -/
def tripleThreeReg : RallisTriple 3 ℚ :=
  ⟨Matrix.of ![![1, 1, 0], ![0, 2, 1], ![0, 0, 3]], ![1, 2, 3], ![2, -1, 1]⟩
/-- Closed rank-`2` configuration over `ℚ` with eigenvector `colVec = ![1, 2]` (`det H = 0`). -/
def tripleNonCyclic : RallisTriple 2 ℚ := ⟨Matrix.of ![![1, 1], ![0, 3]], ![1, 2], ![3, -1]⟩
/-- Closed rank-`2` split Gram-adjoint configuration over `ℚ` with `J = diag(1, -1)`. -/
def unitaryTwoSplit : UnitaryConfig 2 ℚ :=
  ⟨⟨Matrix.diagonal ![1, -1], Matrix.diagonal ![1, -1], by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      · norm_num
      · norm_num, by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      · norm_num
      · norm_num⟩, Matrix.of ![![1, 2], ![-2, 3]], ![1, 2]⟩
/-- Closed rank-`3` definite Gram-adjoint configuration over `ℚ` with `J = diag(1, 2, 3)`. -/
def unitaryThreeDef : UnitaryConfig 3 ℚ :=
  ⟨⟨Matrix.diagonal ![1, 2, 3], Matrix.diagonal ![1, (2 : ℚ)⁻¹, (3 : ℚ)⁻¹], by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      · norm_num
      · norm_num
      · norm_num, by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      · norm_num
      · norm_num
      · norm_num⟩, Matrix.of ![![1, 2, 0], ![1, 2, 3], ![0, 2, 0]], ![1, -1, 2]⟩
/-- Closed rank-`2` invariant orbital-integral pair from moments and Gram determinants. -/
def pairMomentTwo : OrbitalPair 2 ℚ ℚ :=
  ⟨fun X ↦ jrMoment 0 X + (rallisGram X).det, fun X ↦ jrMoment 1 X + 2 * (rallisGram X).det⟩
/-- Closed rank-`3` invariant orbital-integral pair from higher moments and Gram determinants. -/
def pairMomentThree : OrbitalPair 3 ℚ ℚ :=
  ⟨fun X ↦ jrMoment 1 X + 2 * jrMoment 0 X, fun X ↦ (rallisGram X).det - jrMoment 2 X⟩
/-- Closed order-two Weil phase `(-1, 1)` over the Gaussian rationals `ℚ(i)`. -/
def weilNegOne : WeilPhase (QuadraticAlgebra ℚ (-1) 0) := ⟨-1, 1⟩
/-- Closed fourth-root Weil phase `(i, -1)` over the Gaussian rationals `ℚ(i)`. -/
def weilGaussImag : WeilPhase (QuadraticAlgebra ℚ (-1) 0) :=
  ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, QuadraticAlgebra.ext (by simp) (by simp),
    QuadraticAlgebra.ext (by simp) (by simp)⟩, -1⟩
/-- Nontrivial unramified quadratic norm-sign character on `(QuadraticAlgebra ℚ 2 0)ˣ`. -/
def quadNormSign : (QuadraticAlgebra ℚ 2 0)ˣ →* ℤˣ :=
  (archQuadChar ℚ).comp (Units.map QuadraticAlgebra.norm)
/-- Closed invertible `2 × 2` rational matrix unit with determinant `-1`. -/
def matFlipTwo : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨Matrix.of ![![1, 2], ![2, 3]], Matrix.of ![![-3, 2], ![2, -1]],
    Matrix.ext fun i j ↦ by
      fin_cases i
      · fin_cases j
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases j
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    Matrix.ext fun i j ↦ by
      fin_cases i
      · fin_cases j
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases j
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        · norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩
/-- Closed `η`-equivariant `GL_2(ℚ)`-orbital functional obtained by transferring `pairMomentTwo`. -/
noncomputable def negLocusOrb : RallisTriple 2 ℚ → ℚ := glTransferOrb (archQuadChar ℚ) pairMomentTwo
private theorem charpoly_fin_two_explicit (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M.charpoly = (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
      Polynomial.C (M 0 1) * Polynomial.C (M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num)),
    Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num))]
  ring
private theorem charpoly_fin_three_explicit (M : Matrix (Fin 3) (Fin 3) ℚ) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) *
          (Polynomial.X - Polynomial.C (M 2 2)) -
        (Polynomial.X - Polynomial.C (M 0 0)) * Polynomial.C (M 1 2) * Polynomial.C (M 2 1) -
        Polynomial.C (M 0 1) * Polynomial.C (M 1 0) * (Polynomial.X - Polynomial.C (M 2 2)) -
        Polynomial.C (M 0 1) * Polynomial.C (M 1 2) * Polynomial.C (M 2 0) -
        Polynomial.C (M 0 2) * Polynomial.C (M 1 0) * Polynomial.C (M 2 1) -
        Polynomial.C (M 0 2) * (Polynomial.X - Polynomial.C (M 1 1)) * Polynomial.C (M 2 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num)),
    Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num)),
    Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num)),
    Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num)),
    Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num)),
    Matrix.charmatrix_apply_ne _ _ _ (fin_ne_of_val (by norm_num))]
  ring
private theorem separable_of_int_bezout {f u₀ v₀ : Polynomial ℚ} {d : ℚ} (hd : d ≠ 0)
    (hb : u₀ * f + v₀ * f.derivative = Polynomial.C d) : f.Separable := by
  refine ⟨Polynomial.C d⁻¹ * u₀, Polynomial.C d⁻¹ * v₀, ?_⟩
  have hmul : Polynomial.C d⁻¹ * u₀ * f + Polynomial.C d⁻¹ * v₀ * f.derivative =
      Polynomial.C d⁻¹ * (u₀ * f + v₀ * f.derivative) := by ring
  rw [hmul, hb, ← map_mul, inv_mul_cancel₀ hd, map_one]
private theorem separable_quad {a b : ℚ} (hd : a ^ 2 - 4 * b ≠ 0) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b).Separable := by
  refine separable_of_int_bezout hd (u₀ := -4) (v₀ := 2 * Polynomial.X + Polynomial.C a) ?_
  have hder : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b).derivative =
      2 * Polynomial.X + Polynomial.C a := by
    rw [show (Polynomial.X : Polynomial ℚ) ^ 2 = Polynomial.X ^ (1 + 1) from rfl]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow_succ, Polynomial.derivative_X,
      Polynomial.derivative_C, Nat.cast_one, pow_one, mul_one, zero_mul, zero_add, add_zero,
      map_add, map_one]
    ring
  have hring : (-4 : Polynomial ℚ) * (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X +
        Polynomial.C b) + (2 * Polynomial.X + Polynomial.C a) * (2 * Polynomial.X + Polynomial.C a)
      = Polynomial.C a ^ 2 - Polynomial.C 4 * Polynomial.C b := by
    rw [map_ofNat Polynomial.C 4]
    ring
  rw [hder, hring, ← map_pow, ← map_mul, ← map_sub]
/-- Ground regularity, unimodularity, and lattice integrality of `tripleTwoPos`. -/
theorem isRegular_and_unimodular_tripleTwoPos :
    IsRegularTriple tripleTwoPos ∧ (rallisGram tripleTwoPos).det = 1 ∧
      IsIntegralTriple (⊥ : Subring ℚ) tripleTwoPos := by
  have hgram : (rallisGram tripleTwoPos).det = 1 := by
    rw [rallisGram_det, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [tripleTwoPos, krylovRow, krylovCol, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hcp : tripleTwoPos.endo.charpoly =
      Polynomial.X ^ 2 + Polynomial.C (-2) * Polynomial.X + Polynomial.C (-1) := by
    rw [charpoly_fin_two_explicit]
    simp [tripleTwoPos, map_ofNat, map_one, map_zero, map_neg]
    ring
  exact ⟨⟨hgram ▸ isUnit_one, hcp ▸ separable_quad (by norm_num)⟩, hgram,
    fin2_all (fin2_all (by simp [tripleTwoPos]) (by simp [tripleTwoPos]))
      (fin2_all (by simp [tripleTwoPos]) (by simp [tripleTwoPos])),
    fin2_all (by simp [tripleTwoPos]) (by simp [tripleTwoPos]),
    fin2_all (by simp [tripleTwoPos]) (by simp [tripleTwoPos])⟩
/-- `tripleTwoPos` matches the `+1` quasisplit branch, has unit Gram determinant in `⊥`, and lies
in `InUnimodOrbit ⊥`. -/
theorem matchesQuasisplit_tripleTwoPos :
    MatchesQuasisplit (archQuadChar ℚ) tripleTwoPos isRegular_and_unimodular_tripleTwoPos.1 ∧
      MemSubringUnits (⊥ : Subring ℚ)
        (gramDetUnit tripleTwoPos isRegular_and_unimodular_tripleTwoPos.1) ∧
      InUnimodOrbit (⊥ : Subring ℚ) tripleTwoPos := by
  have hreg := isRegular_and_unimodular_tripleTwoPos.1
  have hdet := isRegular_and_unimodular_tripleTwoPos.2.1
  have hqs : MatchesQuasisplit (archQuadChar ℚ) tripleTwoPos hreg := archQuadChar_pos (by
    rw [val_gramDetUnit, hdet]
    norm_num)
  have hu : gramDetUnit tripleTwoPos hreg = 1 :=
    Units.ext ((val_gramDetUnit tripleTwoPos hreg).trans hdet)
  have hmem : MemSubringUnits (⊥ : Subring ℚ) (gramDetUnit tripleTwoPos hreg) := by
    rw [hu]
    exact ⟨(⊥ : Subring ℚ).one_mem, (⊥ : Subring ℚ).one_mem⟩
  exact ⟨hqs, hmem, ⟨1, tripleTwoPos, hreg, isRegular_and_unimodular_tripleTwoPos.2.2, hmem,
    (jrConj_one tripleTwoPos).symm⟩⟩
/-- Ground regularity and pure-inner (`-1`) matching of `tripleTwoNeg` under `archQuadChar ℚ`. -/
theorem isRegular_and_pureInner_tripleTwoNeg :
    ∃ hreg : IsRegularTriple tripleTwoNeg,
      (rallisGram tripleTwoNeg).det = -4 ∧ MatchesPureInner (archQuadChar ℚ) tripleTwoNeg hreg := by
  have hgram : (rallisGram tripleTwoNeg).det = -4 := by
    rw [rallisGram_det, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [tripleTwoNeg, krylovRow, krylovCol, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hcp : tripleTwoNeg.endo.charpoly =
      Polynomial.X ^ 2 + Polynomial.C (-4) * Polynomial.X + Polynomial.C 3 := by
    rw [charpoly_fin_two_explicit]
    simp [tripleTwoNeg, map_ofNat, map_one, map_zero, map_neg]
    ring
  have hreg : IsRegularTriple tripleTwoNeg :=
    ⟨hgram ▸ IsUnit.mk0 (-4 : ℚ) (by norm_num), hcp ▸ separable_quad (by norm_num)⟩
  refine ⟨hreg, hgram, archQuadChar_neg ?_⟩
  rw [val_gramDetUnit, hgram]
  norm_num
/-- Ground regularity and determinant evaluation of the rank-`3` configuration `tripleThreeReg`. -/
theorem isRegular_tripleThreeReg :
    IsRegularTriple tripleThreeReg ∧ (rallisGram tripleThreeReg).det = -12 := by
  have hgram : (rallisGram tripleThreeReg).det = -12 := by
    rw [rallisGram_det, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [tripleThreeReg, krylovRow, krylovCol, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, pow_two, Matrix.mul_apply]
    norm_num
  have hcp : tripleThreeReg.endo.charpoly =
      Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 11 * Polynomial.X - 6 := by
    rw [charpoly_fin_three_explicit]
    simp [tripleThreeReg, map_ofNat, map_one, map_zero]
    ring
  have hsep : tripleThreeReg.endo.charpoly.Separable := by
    rw [hcp]
    refine separable_of_int_bezout (d := 2) (by norm_num)
      (u₀ := -9 * (Polynomial.X - 2)) (v₀ := 3 * (Polynomial.X - 2) ^ 2 - 2) ?_
    rw [show (Polynomial.X : Polynomial ℚ) ^ 3 = Polynomial.X ^ (2 + 1) from rfl,
      show (Polynomial.X : Polynomial ℚ) ^ 2 = Polynomial.X ^ (1 + 1) from rfl]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow_succ,
      Polynomial.derivative_X, Polynomial.derivative_ofNat, Nat.cast_ofNat, Nat.cast_one, map_ofNat,
      map_add, map_one]
    ring
  exact ⟨⟨hgram ▸ IsUnit.mk0 (-12 : ℚ) (by norm_num), hsep⟩, hgram⟩
/-- Ground Gram-adjointness of `unitaryTwoSplit` and `unitaryThreeDef`. -/
theorem isGramAdjoint_unitaryTwoSplit_and_threeDef :
    IsGramAdjoint unitaryTwoSplit ∧ IsGramAdjoint unitaryThreeDef :=
  ⟨⟨Matrix.ext (fin2_all
      (fin2_all (by simp [unitaryTwoSplit, Matrix.mul_apply, Fin.sum_univ_two])
        (by simp [unitaryTwoSplit, Matrix.mul_apply, Fin.sum_univ_two]))
      (fin2_all (by simp [unitaryTwoSplit, Matrix.mul_apply, Fin.sum_univ_two])
        (by simp [unitaryTwoSplit, Matrix.mul_apply, Fin.sum_univ_two]))),
    Matrix.diagonal_transpose ![1, -1]⟩,
   ⟨Matrix.ext (fin3_all
      (fin3_all (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three])
        (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three])
        (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three]))
      (fin3_all (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three])
        (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three])
        (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three]))
      (fin3_all (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three])
        (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three])
        (by simp [unitaryThreeDef, Matrix.mul_apply, Fin.sum_univ_three]))),
    Matrix.diagonal_transpose ![1, 2, 3]⟩⟩
/-- Ground regularity and Hasse sign `-1` for `unitaryTwoSplit`. -/
theorem gramAdjoint_and_hasse_unitaryTwoSplit :
    IsRegularTriple (toRallisTriple unitaryTwoSplit) ∧
      hasseSign (archQuadChar ℚ) unitaryTwoSplit = -1 := by
  have hdet : (rallisGram (toRallisTriple unitaryTwoSplit)).det = -36 := by
    rw [rallisGram_toRallisTriple isGramAdjoint_unitaryTwoSplit_and_threeDef.1, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two,
      show unitaryTwoSplit.gramUnit.val = Matrix.diagonal ![1, -1] from rfl, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp [unitaryTwoSplit, krylovCol, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hcp : (toRallisTriple unitaryTwoSplit).endo.charpoly =
      Polynomial.X ^ 2 + Polynomial.C (-4) * Polynomial.X + Polynomial.C 7 := by
    rw [charpoly_fin_two_explicit]
    simp [toRallisTriple, unitaryTwoSplit, map_ofNat, map_one, map_neg]
    ring
  refine ⟨⟨hdet ▸ IsUnit.mk0 (-36 : ℚ) (by norm_num), hcp ▸ separable_quad (by norm_num)⟩,
    archQuadChar_neg ?_⟩
  rw [val_detUnit, show unitaryTwoSplit.gramUnit.val = Matrix.diagonal ![1, -1] from rfl,
    Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num
/-- Ground regularity and Hasse sign `+1` for `unitaryThreeDef`. -/
theorem gramAdjoint_and_hasse_unitaryThreeDef :
    IsRegularTriple (toRallisTriple unitaryThreeDef) ∧
      hasseSign (archQuadChar ℚ) unitaryThreeDef = 1 := by
  have hdet : (rallisGram (toRallisTriple unitaryThreeDef)).det = 6144 := by
    rw [rallisGram_toRallisTriple isGramAdjoint_unitaryTwoSplit_and_threeDef.2, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_three,
      show unitaryThreeDef.gramUnit.val = Matrix.diagonal ![1, 2, 3] from rfl, Matrix.det_diagonal,
      Fin.prod_univ_three]
    simp [unitaryThreeDef, krylovCol, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
      Matrix.mul_apply]
    norm_num
  have hcp : (toRallisTriple unitaryThreeDef).endo.charpoly =
      Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 - 6 * Polynomial.X + 6 := by
    rw [charpoly_fin_three_explicit]
    simp [toRallisTriple, unitaryThreeDef, map_ofNat, map_one, map_zero]
    ring
  have hsep : (toRallisTriple unitaryThreeDef).endo.charpoly.Separable := by
    rw [hcp]
    refine separable_of_int_bezout (d := 156) (by norm_num)
      (u₀ := -9 * Polynomial.X + 12) (v₀ := 3 * Polynomial.X ^ 2 - 7 * Polynomial.X - 14) ?_
    rw [show (Polynomial.X : Polynomial ℚ) ^ 3 = Polynomial.X ^ (2 + 1) from rfl,
      show (Polynomial.X : Polynomial ℚ) ^ 2 = Polynomial.X ^ (1 + 1) from rfl]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow_succ,
      Polynomial.derivative_X, Polynomial.derivative_ofNat, Nat.cast_ofNat, Nat.cast_one, map_ofNat,
      map_add, map_one]
    ring
  refine ⟨⟨hdet ▸ IsUnit.mk0 (6144 : ℚ) (by norm_num), hsep⟩, archQuadChar_pos ?_⟩
  rw [val_detUnit, show unitaryThreeDef.gramUnit.val = Matrix.diagonal ![1, 2, 3] from rfl,
    Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num
/-- Ground invariance and distinctness of components for `pairMomentTwo` and `pairMomentThree`. -/
theorem invariant_pairMomentTwo_and_pairMomentThree :
    IsConjInvariant pairMomentTwo.posOrb ∧ IsInvariantPair pairMomentTwo ∧
      IsInvariantPair pairMomentThree ∧
      pairMomentTwo.posOrb tripleTwoPos ≠ pairMomentTwo.negOrb tripleTwoPos := by
  have hp2 : IsInvariantPair pairMomentTwo :=
    ⟨fun _ _ _ ↦ by simp [pairMomentTwo], fun _ _ _ ↦ by simp [pairMomentTwo]⟩
  refine ⟨hp2.1, hp2, ⟨fun _ _ _ ↦ by simp [pairMomentThree],
    fun _ _ _ ↦ by simp [pairMomentThree]⟩, ?_⟩
  change jrMoment 0 tripleTwoPos + (rallisGram tripleTwoPos).det ≠
    jrMoment 1 tripleTwoPos + 2 * (rallisGram tripleTwoPos).det
  rw [isRegular_and_unimodular_tripleTwoPos.2.1]
  simp [jrMoment, tripleTwoPos, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num
/-- Ground evaluation of `pairMomentThree` at `tripleThreeReg` and Landherr sign at `(3, 2)`. -/
theorem pairMomentThree_and_sigMat_ground :
    pairMomentThree.posOrb tripleThreeReg ≠ pairMomentThree.negOrb tripleThreeReg ∧
      (hermitianSigMat 3 2 ℚ).det = -1 := by
  refine ⟨?_, ?_⟩
  · change jrMoment 1 tripleThreeReg + 2 * jrMoment 0 tripleThreeReg ≠
      (rallisGram tripleThreeReg).det - jrMoment 2 tripleThreeReg
    rw [isRegular_tripleThreeReg.2]
    simp [jrMoment, tripleThreeReg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
      Matrix.mul_apply]
    norm_num
  · rw [det_hermitianSigMat (by norm_num : 2 ≤ 3) ℚ]
    norm_num
/-- Ground validity and distinct square signs of `weilNegOne` and `weilGaussImag` over `ℚ(i)`. -/
theorem isWeilPhase_weilNegOne_and_weilGaussImag :
    IsWeilPhase weilNegOne ∧ IsWeilPhase weilGaussImag ∧
      weilNegOne.sqSign ≠ weilGaussImag.sqSign :=
  ⟨by simp [IsWeilPhase, weilNegOne, signCast],
   QuadraticAlgebra.ext (by simp [weilGaussImag, signCast]) (by simp [weilGaussImag, signCast]),
   fun h ↦ neg_one_ne_one_zunits h.symm⟩
/-- `quadNormSign` is simultaneously unramified on `⊥ : Subring (QuadraticAlgebra ℚ 2 0)` and
nontrivial on `(QuadraticAlgebra ℚ 2 0)ˣ`. -/
theorem isUnramified_and_nontrivial_quadNormSign :
    IsUnramifiedQuad (⊥ : Subring (QuadraticAlgebra ℚ 2 0)) quadNormSign ∧
      IsNontrivialQuad quadNormSign := by
  refine ⟨fun u hu ↦ ?_, ⟨⟨⟨0, 1⟩, ⟨0, (2 : ℚ)⁻¹⟩, QuadraticAlgebra.ext (by simp) (by simp),
      QuadraticAlgebra.ext (by simp) (by simp)⟩, archQuadChar_neg (by
        change QuadraticAlgebra.norm (⟨0, 1⟩ : QuadraticAlgebra ℚ 2 0) < 0
        simp [QuadraticAlgebra.norm])⟩⟩
  obtain ⟨m, hm⟩ := Subring.mem_bot.mp hu.1
  obtain ⟨k, hk⟩ := Subring.mem_bot.mp hu.2
  have hprod : (m : QuadraticAlgebra ℚ 2 0) * (k : QuadraticAlgebra ℚ 2 0) = 1 := by
    rw [hm, hk, u.val_inv]
  have hm_ne : (m : ℚ) ≠ 0 := fun h0 ↦ by
    rw [Int.cast_eq_zero.mp h0] at hprod
    simp at hprod
  apply archQuadChar_pos
  change 0 < QuadraticAlgebra.norm u.val
  rw [← hm, show QuadraticAlgebra.norm (m : QuadraticAlgebra ℚ 2 0) = (m : ℚ) * m by
    simp [QuadraticAlgebra.norm]]
  exact mul_self_pos.mpr hm_ne
/-- Ground evaluation of Krylov and Hankel-Gram determinants on `tripleNonCyclic`. -/
theorem rallisGram_det_tripleNonCyclic :
    (krylovRow tripleNonCyclic.endo tripleNonCyclic.rowVec).det = 3 ∧
      (krylovCol tripleNonCyclic.endo tripleNonCyclic.colVec).det = 0 ∧
      (rallisGram tripleNonCyclic).det = 0 := by
  have hrow : (krylovRow tripleNonCyclic.endo tripleNonCyclic.rowVec).det = 3 := by
    rw [Matrix.det_fin_two]
    simp [tripleNonCyclic, krylovRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hcol : (krylovCol tripleNonCyclic.endo tripleNonCyclic.colVec).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [tripleNonCyclic, krylovCol, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hrow, hcol, by rw [rallisGram_det, hrow, hcol, mul_zero]⟩
/-- Sharpness Counterexample 1: even when `endo.charpoly` is separable and `krylovRow` is
invertible, an eigenvector `colVec = ![1, 2]` in `tripleNonCyclic` collapses `det K_col = 0` and
`det H = 0`, violating `IsRegularTriple`. -/
theorem sharpness_nonCyclic_gramDet_zero :
    tripleNonCyclic.endo.charpoly.Separable ∧
      (krylovRow tripleNonCyclic.endo tripleNonCyclic.rowVec).det = 3 ∧
      (krylovCol tripleNonCyclic.endo tripleNonCyclic.colVec).det = 0 ∧
      ¬ IsRegularTriple tripleNonCyclic := by
  have hcp : tripleNonCyclic.endo.charpoly =
      Polynomial.X ^ 2 + Polynomial.C (-4) * Polynomial.X + Polynomial.C 3 := by
    rw [charpoly_fin_two_explicit]
    simp [tripleNonCyclic, map_ofNat, map_one, map_zero, map_neg]
    ring
  exact ⟨hcp ▸ separable_quad (by norm_num), rallisGram_det_tripleNonCyclic.1,
    rallisGram_det_tripleNonCyclic.2.1, fun hreg ↦
      not_isUnit_zero (rallisGram_det_tripleNonCyclic.2.1 ▸
        isUnit_krylovCol_det_of_isRegularTriple hreg)⟩
/-- Sharpness Counterexample 2: omitting the Jacquet-Rallis transfer factor `Ω_η` breaks
`GL_n(K)`-orbit invariance of `negLocusOrb` under `matFlipTwo` (`η(det matFlipTwo) = -1`),
whereas `normalizedOrbital` remains strictly invariant. -/
theorem sharpness_unweighted_orbital_not_invariant :
    archQuadChar ℚ (detUnit matFlipTwo) = -1 ∧
      negLocusOrb (jrConj matFlipTwo tripleTwoPos) ≠ negLocusOrb tripleTwoPos ∧
      normalizedOrbital (archQuadChar ℚ) negLocusOrb (jrConj matFlipTwo tripleTwoPos)
          (isRegularTriple_jrConj matFlipTwo isRegular_and_unimodular_tripleTwoPos.1) =
        normalizedOrbital (archQuadChar ℚ) negLocusOrb tripleTwoPos
          isRegular_and_unimodular_tripleTwoPos.1 := by
  have hsign : archQuadChar ℚ (detUnit matFlipTwo) = -1 := archQuadChar_neg (by
    rw [val_detUnit, Matrix.det_fin_two]
    simp [matFlipTwo]
    norm_num)
  have hreg := isRegular_and_unimodular_tripleTwoPos.1
  have heta : IsEtaOrbital (archQuadChar ℚ) negLocusOrb :=
    isEtaOrbital_glTransferOrb (archQuadChar ℚ) invariant_pairMomentTwo_and_pairMomentThree.2.1
  have hval_ne : negLocusOrb tripleTwoPos ≠ 0 := by
    unfold negLocusOrb glTransferOrb
    simp only [hreg, ↓reduceDIte]
    have hqs : archQuadChar ℚ (gramDetUnit tripleTwoPos hreg) = 1 :=
      matchesQuasisplit_tripleTwoPos.1
    unfold evalOrbitalPair
    simp only [hqs, ↓reduceIte]
    have hpos_val : pairMomentTwo.posOrb tripleTwoPos = 30 := by
      change jrMoment 0 tripleTwoPos + (rallisGram tripleTwoPos).det = 30
      rw [isRegular_and_unimodular_tripleTwoPos.2.1]
      simp [jrMoment, tripleTwoPos, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hpos_val]
    rcases Int.units_eq_one_or (jrTransferFactor (archQuadChar ℚ) tripleTwoPos hreg) with ht | ht
    · simp [ht, signCast]
    · simp [ht, signCast]
  refine ⟨hsign, ?_, normalizedOrbital_jrConj heta matFlipTwo tripleTwoPos hreg⟩
  rw [heta matFlipTwo tripleTwoPos hreg, hsign,
    show signCast (-1 : ℤˣ) = (-1 : ℚ) by simp [signCast]]
  intro heq
  have h2 : (2 : ℚ) * negLocusOrb tripleTwoPos = 0 := by linear_combination -heq
  exact hval_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
/-- Sharpness Counterexample 3: single-inner-form transfer (`negOrb = 0` forced, omitting the
non-quasisplit pure-inner Hermitian space) cannot match the valid `η`-equivariant functional
`negLocusOrb` supported on the `η = -1` regular locus. -/
theorem sharpness_single_inner_form_insufficient :
    IsEtaOrbital (archQuadChar ℚ) negLocusOrb ∧
      IsOrbitalMatch (archQuadChar ℚ) negLocusOrb pairMomentTwo ∧
      ∀ posCandidate : RallisTriple 2 ℚ → ℚ,
        ¬ IsOrbitalMatch (archQuadChar ℚ) negLocusOrb ⟨posCandidate, fun _ ↦ 0⟩ := by
  have hm := isOrbitalMatch_glTransferOrb (archQuadChar ℚ)
    invariant_pairMomentTwo_and_pairMomentThree.2.1
  refine ⟨hm.1, hm, fun posCandidate hbad ↦ ?_⟩
  obtain ⟨hreg, hdet, hpi⟩ := isRegular_and_pureInner_tripleTwoNeg
  have heq := (hm.2.2 tripleTwoNeg hreg).symm.trans (hbad.2.2 tripleTwoNeg hreg)
  unfold evalOrbitalPair at heq
  simp only [show archQuadChar ℚ (gramDetUnit tripleTwoNeg hreg) = -1 from hpi,
    neg_one_ne_one_zunits, ↓reduceIte] at heq
  have hneg_val : pairMomentTwo.negOrb tripleTwoNeg = -10 := by
    change jrMoment 1 tripleTwoNeg + 2 * (rallisGram tripleTwoNeg).det = -10
    rw [hdet]
    simp [jrMoment, tripleTwoNeg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hneg_val] at heq
  norm_num at heq

end NumberTheory.Automorphic.JacquetRallisMatch
end
