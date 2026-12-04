module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Entrywise Frobenius Twists, Semilinear Matrix Products, and Verschiebung Base-Change

Foundational characteristic-$p$ semilinear matrix algebra underlying the Hasse--Witt and
Verschiebung operators on unitary and PEL-type Barsotti--Tate groups and Dieudonn\'e modules
(Katz 1973, Springer LNM 350, Wedhorn 1999, Goldring--Koskivirta 2019, *Invent. Math.* 217):

1. **Entrywise Frobenius and iterated Frobenius twists** (`frobMatrix`, `iterFrobMatrix`,
   `frobMatrixRingHom`, `frobGL`): ring, transpose, submatrix, adjugate, trace, and determinant
   laws $\det(M^{(p)}) = (\det M)^p$ and $\det(M^{(p^k)}) = (\det M)^{p^k}$, naturality along
   characteristic-$p$ ring homomorphisms, and Fermat identity over $\mathbb{Z}/p\mathbb{Z}$.
2. **Semilinear matrix composition and iterated Hasse--Witt products** (`semilinearEval`,
   `semilinearMul`, `hasseGeomExp`, `iterHasseMatrix`): representation of $\varphi$-semilinear
   endomorphisms on $R^n$, associative monoid structure on $(M_n(R), \star_p, I_n)$, cocycle
   addition formula $A^{[m + k]} = A^{[m]} \cdot (A^{[k]})^{(p^m)}$, and exact determinant identity
   $\det(A^{[m]}) = (\det A)^{(p^m - 1)/(p - 1)}$.
3. **Verschiebung and Frobenius base-change actions** (`verschiebungConj`, `frobeniusConj`,
   `verschiebungConjAddEquiv`): contragredient Hodge/Dieudonn\'e gauge action
   $g \cdot_V A = g^{(p)} A g^{-1}$ for $g \in \mathrm{GL}_n(R)$, left group action and additive
   automorphism laws, **Katz's weight-$(p - 1)$ determinant transformation law**
   $\det(g \cdot_V A) = (\det g)^{p - 1} \det A$, weight-$(p^m - 1)$ iterated Hasse--Witt law,
   and gauge invariance of unit determinants (ordinariness).
4. **Minor-rank gauge invariance and block-diagonal multiplicativity** (`det_submatrix_mul_left`,
   `det_submatrix_mul_right`, `verschiebungConj_submatrix_det_eq_zero_iff`, `fromBlocksGL`,
   `fromBlocksUpperGL`, `finBlockDiag`, `finBlockDiagGL`): multilinear expansion of
   $(k + 1) \times (k + 1)$ minors of matrix products over arbitrary commutative rings, proving
   gauge invariance of the Ekedahl--Oort / Verschiebung minor-vanishing filtration under
   $\mathrm{GL}_r(R)$, together with block-diagonal and Levi parabolic block-triangular laws.
5. **Concrete characteristic-$3$, characteristic-$5$, and $\mathbb{F}_9$ witnesses** (`linearConj`,
   `zmod3OrdinaryWitness`, `zmod5RankOneWitness`, `fq9NonTrivialWeightUnit`,
   `fq9_verschiebungConj_det_ne_linearConj_det`, `dualZMod3_frobMatrix_det_zero_of_det_ne_zero`):
   explicit $2 \times 2$ ordinary and corank-$1$ witnesses over $\mathbb{Z}/3\mathbb{Z}$ and
   $\mathbb{Z}/5\mathbb{Z}$, plus proved sharpness theorems over $\mathbb{F}_9$ and
   $(\mathbb{Z}/3\mathbb{Z})[\varepsilon]/(\varepsilon^2)$.

## Main declarations

* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.frobMatrix`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.iterFrobMatrix`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.frobMatrixRingHom`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.frobGL`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.semilinearEval`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.semilinearMul`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.hasseGeomExp`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.iterHasseMatrix`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungConj`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungConj_det`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.iterHasseMatrix_verschiebungConj_det`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungConj_submatrix_det_eq_zero_iff`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.finBlockDiag`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.finBlockDiagGL`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.fq9_verschiebungConj_det_ne_linearConj_det`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.dualZMod3_frobMatrix_det_zero_of_det_ne_zero`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.VerschiebungRankLocus

open Finset Matrix

/-! ### Part 1: Entrywise Frobenius Twist and Iterated Twists -/

section FrobeniusMatrix
/-- Entrywise $p$-th power Frobenius twist $M^{(p)}$ of an $m \times n$ matrix $M$ over a
commutative ring $R$ of prime characteristic $p$. -/
def frobMatrix (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (M : Matrix m n R) : Matrix m n R :=
  M.map (frobenius R p)
/-- Definitional unfolding of `frobMatrix` as `Matrix.map (frobenius R p)`. -/
theorem frobMatrix_def (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (M : Matrix m n R) : frobMatrix p M = M.map (frobenius R p) := rfl
/-- Entrywise evaluation of `frobMatrix` via the Frobenius ring endomorphism. -/
@[scoped simp]
theorem frobMatrix_apply (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (M : Matrix m n R) (i : m) (j : n) : frobMatrix p M i j = frobenius R p (M i j) := rfl
/-- Explicit $p$-th power formula for entries of `frobMatrix p M`. -/
theorem frobMatrix_apply_pow (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (M : Matrix m n R) (i : m) (j : n) : frobMatrix p M i j = M i j ^ p := rfl
@[scoped simp]
theorem frobMatrix_zero (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime] :
    frobMatrix p (0 : Matrix m n R) = 0 := by
  ext i j
  exact map_zero (frobenius R p)
@[scoped simp]
theorem frobMatrix_add (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (A B : Matrix m n R) : frobMatrix p (A + B) = frobMatrix p A + frobMatrix p B := by
  ext i j
  exact map_add (frobenius R p) (A i j) (B i j)
@[scoped simp]
theorem frobMatrix_neg (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (A : Matrix m n R) : frobMatrix p (-A) = -frobMatrix p A := by
  ext i j
  exact map_neg (frobenius R p) (A i j)
@[scoped simp]
theorem frobMatrix_sub (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (A B : Matrix m n R) : frobMatrix p (A - B) = frobMatrix p A - frobMatrix p B := by
  ext i j
  exact map_sub (frobenius R p) (A i j) (B i j)
theorem frobMatrix_smul (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (c : R) (A : Matrix m n R) : frobMatrix p (c • A) = frobenius R p c • frobMatrix p A := by
  ext i j
  exact map_mul (frobenius R p) c (A i j)
@[scoped simp]
theorem frobMatrix_transpose (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (A : Matrix m n R) : frobMatrix p Aᵀ = (frobMatrix p A)ᵀ := rfl
@[scoped simp]
theorem frobMatrix_submatrix (p : ℕ) {m n m' n' R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (A : Matrix m n R) (f : m' → m) (g : n' → n) :
    frobMatrix p (A.submatrix f g) = (frobMatrix p A).submatrix f g := rfl
@[scoped simp]
theorem frobMatrix_reindex (p : ℕ) {m n m' n' R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n R) :
    frobMatrix p (Matrix.reindex e₁ e₂ A) = Matrix.reindex e₁ e₂ (frobMatrix p A) := rfl
@[scoped simp] theorem frobMatrix_diagonal (p : ℕ) {n R : Type*} [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (d : n → R) :
    frobMatrix p (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ frobenius R p (d i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij]
@[scoped simp] theorem frobMatrix_one (p : ℕ) {n R : Type*} [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] : frobMatrix p (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]
theorem frobMatrix_scalar (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (c : R) :
    frobMatrix p (Matrix.scalar n c) = Matrix.scalar n (frobenius R p c) := by
  simp only [Matrix.scalar_apply, frobMatrix_diagonal]
@[scoped simp] theorem frobMatrix_mul (p : ℕ) {l m n R : Type*} [Fintype m]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix l m R) (B : Matrix m n R) :
    frobMatrix p (A * B) = frobMatrix p A * frobMatrix p B := by
  ext i k
  simp only [frobMatrix_apply, Matrix.mul_apply, map_sum, map_mul]
@[scoped simp] theorem frobMatrix_pow (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) (k : ℕ) :
    frobMatrix p (A ^ k) = frobMatrix p A ^ k := by
  induction k with
  | zero => exact frobMatrix_one p
  | succ k ih => rw [pow_succ, frobMatrix_mul, ih, pow_succ]
theorem frobMatrix_sum (p : ℕ) {ι m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (s : Finset ι) (F : ι → Matrix m n R) :
    frobMatrix p (∑ idx ∈ s, F idx) = ∑ idx ∈ s, frobMatrix p (F idx) := by
  ext i j
  simp only [frobMatrix_apply, Matrix.sum_apply, map_sum]
/-- Trace commutes with the entrywise Frobenius endomorphism:
$\mathrm{tr}(M^{(p)}) = \mathrm{tr}(M)^p$. -/
@[scoped simp] theorem trace_frobMatrix (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (M : Matrix n n R) :
    Matrix.trace (frobMatrix p M) = M.trace ^ p := by
  simp only [Matrix.trace, Matrix.diag_apply, frobMatrix_apply]
  exact (map_sum (frobenius R p) (fun i ↦ M i i) Finset.univ).symm
/-- Determinant law for the entrywise Frobenius twist: $\det(M^{(p)}) = (\det M)^p$. -/
@[scoped simp] theorem det_frobMatrix (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (M : Matrix n n R) :
    (frobMatrix p M).det = M.det ^ p :=
  ((frobenius R p).map_det M).symm
/-- Alias of `det_frobMatrix` matching dot-notation naming `frobMatrix_det`. -/
theorem frobMatrix_det (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (M : Matrix n n R) :
    (frobMatrix p M).det = M.det ^ p :=
  det_frobMatrix p M
/-- Over any characteristic-$p$ commutative ring, $\det(M^{(p)})$ is a unit iff $\det M$ is. -/
theorem isUnit_frobMatrix_det_iff (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (M : Matrix n n R) :
    IsUnit (frobMatrix p M).det ↔ IsUnit M.det := by
  rw [det_frobMatrix]
  exact isUnit_pow_iff (Fact.out : p.Prime).ne_zero
/-- Over a reduced characteristic-$p$ commutative ring, $\det(M^{(p)}) = 0 \iff \det M = 0$. -/
theorem frobMatrix_det_eq_zero_iff (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsReduced R] [CharP R p] [Fact p.Prime] (M : Matrix n n R) :
    (frobMatrix p M).det = 0 ↔ M.det = 0 := by
  rw [det_frobMatrix]
  exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero
/-- Adjugate commutes with the entrywise Frobenius twist:
$\mathrm{adj}(M^{(p)}) = \mathrm{adj}(M)^{(p)}$. -/
theorem frobMatrix_adjugate (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (M : Matrix n n R) :
    frobMatrix p M.adjugate = (frobMatrix p M).adjugate := by
  have hM : (frobenius R p).mapMatrix M = frobMatrix p M := rfl
  have hAdj : (frobenius R p).mapMatrix M.adjugate = frobMatrix p M.adjugate := rfl
  rw [← hM, ← hAdj, RingHom.map_adjugate]
/-- Naturality of `frobMatrix` along any ring homomorphism $\varphi : R \to+* S$ between
characteristic-$p$ commutative rings. -/
theorem map_frobMatrix (p : ℕ) {m n R S : Type*}
    [CommRing R] [CharP R p] [CommRing S] [CharP S p] [Fact p.Prime]
    (φ : R →+* S) (M : Matrix m n R) : (frobMatrix p M).map φ = frobMatrix p (M.map φ) := by
  ext i j
  exact φ.map_frobenius p (M i j)
/-- Over $\mathbb{Z}/p\mathbb{Z}$, Fermat's little theorem gives `frobMatrix p M = M`. -/
@[scoped simp]
theorem frobMatrix_zmod_eq_self (p : ℕ) [Fact p.Prime] {m n : Type*} (M : Matrix m n (ZMod p)) :
    frobMatrix p M = M := by
  ext i j
  exact ZMod.pow_card (M i j)
/-- Bundled ring endomorphism $M_n(R) \to+* M_n(R)$ induced by entrywise $p$-Frobenius. -/
def frobMatrixRingHom (p : ℕ) (n R : Type*) [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] : Matrix n n R →+* Matrix n n R :=
  (frobenius R p).mapMatrix
@[scoped simp] theorem frobMatrixRingHom_apply (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (M : Matrix n n R) :
    frobMatrixRingHom p n R M = frobMatrix p M := rfl
/-- Group endomorphism $\mathrm{GL}_n(R) \to* \mathrm{GL}_n(R)$ sending $g \mapsto g^{(p)}$. -/
def frobGL (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] :
    Matrix.GeneralLinearGroup n R →* Matrix.GeneralLinearGroup n R :=
  Units.map (frobMatrixRingHom p n R).toMonoidHom
@[scoped simp] theorem frobGL_val (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (g : Matrix.GeneralLinearGroup n R) :
    (frobGL p g).val = frobMatrix p g.val := rfl
theorem frobGL_inv (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (g : Matrix.GeneralLinearGroup n R) :
    (frobGL p g).inv = frobMatrix p g.inv := rfl
theorem frobGL_det_val (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (g : Matrix.GeneralLinearGroup n R) :
    (Matrix.GeneralLinearGroup.det (frobGL p g) : R) = g.val.det ^ p :=
  det_frobMatrix p g.val
/-- $k$-fold iterated entrywise Frobenius twist $M^{(p^k)}$ with entries $M_{i,j}^{p^k}$. -/
def iterFrobMatrix (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (k : ℕ) (M : Matrix m n R) : Matrix m n R :=
  M.map (iterateFrobenius R p k)
@[scoped simp]
theorem iterFrobMatrix_apply (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (k : ℕ) (M : Matrix m n R) (i : m) (j : n) :
    iterFrobMatrix p k M i j = iterateFrobenius R p k (M i j) := rfl
theorem iterFrobMatrix_apply_pow (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (k : ℕ) (M : Matrix m n R) (i : m) (j : n) : iterFrobMatrix p k M i j = M i j ^ p ^ k := rfl
@[scoped simp]
theorem iterFrobMatrix_zero (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (M : Matrix m n R) : iterFrobMatrix p 0 M = M := by
  ext i j
  exact iterateFrobenius_zero_apply R p (M i j)
@[scoped simp]
theorem iterFrobMatrix_one (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (M : Matrix m n R) : iterFrobMatrix p 1 M = frobMatrix p M := by
  ext i j
  exact iterateFrobenius_one_apply R p (M i j)
theorem iterFrobMatrix_add_steps (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (a b : ℕ) (M : Matrix m n R) :
    iterFrobMatrix p (a + b) M = iterFrobMatrix p a (iterFrobMatrix p b M) := by
  ext i j
  exact iterateFrobenius_add_apply R p a b (M i j)
theorem iterFrobMatrix_succ (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (k : ℕ) (M : Matrix m n R) :
    iterFrobMatrix p (k + 1) M = frobMatrix p (iterFrobMatrix p k M) := by
  rw [add_comm k 1, iterFrobMatrix_add_steps, iterFrobMatrix_one]
theorem iterFrobMatrix_succ_right (p : ℕ) {m n R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (k : ℕ) (M : Matrix m n R) :
    iterFrobMatrix p (k + 1) M = iterFrobMatrix p k (frobMatrix p M) := by
  rw [iterFrobMatrix_add_steps, iterFrobMatrix_one]
@[scoped simp] theorem iterFrobMatrix_one_matrix (p : ℕ) {n R : Type*} [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (k : ℕ) :
    iterFrobMatrix p k (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]
@[scoped simp] theorem iterFrobMatrix_mul (p : ℕ) {l m n R : Type*} [Fintype m]
    [CommRing R] [CharP R p] [Fact p.Prime] (k : ℕ) (A : Matrix l m R) (B : Matrix m n R) :
    iterFrobMatrix p k (A * B) = iterFrobMatrix p k A * iterFrobMatrix p k B := by
  ext i j
  simp only [iterFrobMatrix_apply, Matrix.mul_apply, map_sum, map_mul]
@[scoped simp] theorem det_iterFrobMatrix (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (k : ℕ) (M : Matrix n n R) :
    (iterFrobMatrix p k M).det = M.det ^ p ^ k :=
  ((iterateFrobenius R p k).map_det M).symm
theorem map_iterFrobMatrix (p : ℕ) {m n R S : Type*}
    [CommRing R] [CharP R p] [CommRing S] [CharP S p] [Fact p.Prime]
    (φ : R →+* S) (k : ℕ) (M : Matrix m n R) :
    (iterFrobMatrix p k M).map φ = iterFrobMatrix p k (M.map φ) := by
  ext i j
  exact φ.map_iterateFrobenius p (M i j) k

end FrobeniusMatrix

/-! ### Part 2: Semilinear Matrix Composition and Iterated Hasse--Witt Products -/

section SemilinearComposition
/-- Evaluation of the $\varphi_p$-semilinear operator $v \mapsto A \cdot v^{(p)}$ on $R^n$
represented in standard coordinates by $A \in M_{m \times n}(R)$. -/
def semilinearEval (p : ℕ) {m n R : Type*} [Fintype n] [CommRing R] [CharP R p] [Fact p.Prime]
    (A : Matrix m n R) (v : n → R) : m → R :=
  A.mulVec (fun j ↦ frobenius R p (v j))
@[scoped simp] theorem semilinearEval_zero (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) : semilinearEval p A 0 = 0 := by
  ext i
  simp [semilinearEval, Matrix.mulVec, dotProduct]
theorem semilinearEval_add (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (v w : n → R) :
    semilinearEval p A (v + w) = semilinearEval p A v + semilinearEval p A w := by
  have htw : (fun j ↦ frobenius R p ((v + w) j)) =
      (fun j ↦ frobenius R p (v j)) + (fun j ↦ frobenius R p (w j)) := by
    ext j
    exact map_add (frobenius R p) (v j) (w j)
  rw [semilinearEval, htw, Matrix.mulVec_add]
  rfl
theorem semilinearEval_smul (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (c : R) (v : n → R) :
    semilinearEval p A (c • v) = frobenius R p c • semilinearEval p A v := by
  have htw : (fun j ↦ frobenius R p ((c • v) j)) =
      frobenius R p c • (fun j ↦ frobenius R p (v j)) := by
    ext j
    exact map_mul (frobenius R p) c (v j)
  rw [semilinearEval, htw, Matrix.mulVec_smul]
  rfl
/-- Semilinear matrix product $A \star_p B := A \cdot B^{(p)}$ modeling composition of
$\varphi_p$-semilinear endomorphisms on $R^n$. -/
def semilinearMul (p : ℕ) {n R : Type*} [Fintype n] [CommRing R] [CharP R p] [Fact p.Prime]
    (A B : Matrix n n R) : Matrix n n R :=
  A * frobMatrix p B
theorem semilinearMul_def (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix n n R) :
    semilinearMul p A B = A * frobMatrix p B := rfl
/-- Composing two $\varphi_p$-semilinear operators corresponds on matrices to `semilinearMul`
applied to the twice-iterated Frobenius twist of the input vector. -/
theorem semilinearEval_comp (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix n n R) (v : n → R) :
    semilinearEval p A (semilinearEval p B v) =
      (semilinearMul p A B).mulVec (fun j ↦ iterateFrobenius R p 2 (v j)) := by
  ext i
  simp only [semilinearEval, semilinearMul, Matrix.mulVec, dotProduct, frobMatrix_apply,
    map_sum, map_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : frobenius R p (frobenius R p (v k)) = iterateFrobenius R p 2 (v k) := by
    simpa [iterateFrobenius_one_apply] using (iterateFrobenius_add_apply R p 1 1 (v k)).symm
  rw [hpow]
/-- Graded associativity of iterated Frobenius-twisted matrix multiplication: composing a
$\varphi_p^a$-semilinear operator with a $\varphi_p^b$-semilinear operator and a
$\varphi_p^c$-semilinear operator is associative in $M_n(R)$. -/
theorem gradedSemilinear_assoc (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (a b : ℕ) (A B C : Matrix n n R) :
    (A * iterFrobMatrix p a B) * iterFrobMatrix p (a + b) C =
      A * iterFrobMatrix p a (B * iterFrobMatrix p b C) := by
  rw [iterFrobMatrix_mul, ← iterFrobMatrix_add_steps, Matrix.mul_assoc]
/-- Right-nested semilinear composition identity:
$A \star_p (B \star_p C) = (A \star_p B) \cdot C^{(p^2)}$. -/
theorem semilinearMul_assoc (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B C : Matrix n n R) :
    semilinearMul p A (semilinearMul p B C) = semilinearMul p A B * iterFrobMatrix p 2 C := by
  have htwo : frobMatrix p (frobMatrix p C) = iterFrobMatrix p 2 C := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iterFrobMatrix_succ, iterFrobMatrix_one]
  simp only [semilinearMul, frobMatrix_mul, htwo, Matrix.mul_assoc]
@[scoped simp] theorem one_semilinearMul (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    semilinearMul p 1 A = frobMatrix p A := by simp [semilinearMul]
/-- Note that $I_n$ is a right identity for `semilinearMul`: $A \star_p I_n = A$. -/
@[scoped simp] theorem semilinearMul_one (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    semilinearMul p A 1 = A := by simp [semilinearMul]
@[scoped simp] theorem zero_semilinearMul (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    semilinearMul p 0 A = 0 := by simp [semilinearMul]
@[scoped simp] theorem semilinearMul_zero (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    semilinearMul p A 0 = 0 := by simp [semilinearMul]
theorem add_semilinearMul (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B C : Matrix n n R) :
    semilinearMul p (A + B) C = semilinearMul p A C + semilinearMul p B C := by
  simp [semilinearMul, Matrix.add_mul]
theorem semilinearMul_add (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B C : Matrix n n R) :
    semilinearMul p A (B + C) = semilinearMul p A B + semilinearMul p A C := by
  simp [semilinearMul, Matrix.mul_add]
theorem frobMatrix_semilinearMul (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix n n R) :
    frobMatrix p (semilinearMul p A B) = semilinearMul p (frobMatrix p A) (frobMatrix p B) := by
  simp [semilinearMul]
/-- Determinant law for semilinear matrix composition:
$\det(A \star_p B) = \det A \cdot (\det B)^p$. -/
@[scoped simp] theorem semilinearMul_det (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix n n R) :
    (semilinearMul p A B).det = A.det * B.det ^ p := by
  rw [semilinearMul, Matrix.det_mul, det_frobMatrix]
theorem isUnit_semilinearMul_det_iff (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix n n R) :
    IsUnit (semilinearMul p A B).det ↔ IsUnit A.det ∧ IsUnit B.det := by
  rw [semilinearMul_det, IsUnit.mul_iff, isUnit_pow_iff (Fact.out : p.Prime).ne_zero]
theorem map_semilinearMul (p : ℕ) {n R S : Type*} [Fintype n]
    [CommRing R] [CharP R p] [CommRing S] [CharP S p] [Fact p.Prime]
    (φ : R →+* S) (A B : Matrix n n R) :
    (semilinearMul p A B).map φ = semilinearMul p (A.map φ) (B.map φ) := by
  rw [semilinearMul, Matrix.map_mul, map_frobMatrix, semilinearMul]
/-- Geometric series sum $\sum_{j = 0}^{m - 1} p^j = (p^m - 1)/(p - 1)$ governing the determinant
exponent of the $m$-fold Hasse--Witt product. -/
def hasseGeomExp (p m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, p ^ j
@[scoped simp] theorem hasseGeomExp_zero (p : ℕ) : hasseGeomExp p 0 = 0 := rfl
@[scoped simp] theorem hasseGeomExp_one (p : ℕ) : hasseGeomExp p 1 = 1 := by simp [hasseGeomExp]
theorem hasseGeomExp_succ (p m : ℕ) : hasseGeomExp p (m + 1) = hasseGeomExp p m + p ^ m :=
  Finset.sum_range_succ (fun j ↦ p ^ j) m
theorem hasseGeomExp_succ_mul (p m : ℕ) : hasseGeomExp p (m + 1) = 1 + p * hasseGeomExp p m := by
  induction m with
  | zero => simp [hasseGeomExp]
  | succ m ih =>
    conv_lhs => rw [hasseGeomExp_succ, ih]
    conv_rhs => rw [hasseGeomExp_succ]
    rw [pow_succ']
    ring
theorem pred_mul_hasseGeomExp {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (p - 1) * hasseGeomExp p m = p ^ m - 1 := by
  induction m with
  | zero => simp [hasseGeomExp]
  | succ m ih =>
    rw [hasseGeomExp_succ, mul_add, ih]
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (Nat.pos_of_ne_zero (by omega))
    have hmul : (p - 1) * p ^ m = p ^ (m + 1) - p ^ m := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    have hle : p ^ m ≤ p ^ (m + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left (p ^ m) (Nat.pos_of_ne_zero (by omega))
    omega
/-- Exact identity $(p^m - 1)/(p - 1) = \sum_{j = 0}^{m - 1} p^j$ for $p \ge 2$. -/
theorem hasseGeomExp_eq_div {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    hasseGeomExp p m = (p ^ m - 1) / (p - 1) := by
  have hsub : 0 < p - 1 := by omega
  rw [← pred_mul_hasseGeomExp (by omega : 1 ≤ p) m]
  exact (Nat.mul_div_right (hasseGeomExp p m) hsub).symm
/-- Exact divisibility identity $(p - 1) \cdot ((p^m - 1)/(p - 1)) = p^m - 1$ for $p \ge 2$. -/
theorem mul_div_pow_sub_one {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (p - 1) * ((p ^ m - 1) / (p - 1)) = p ^ m - 1 := by
  rw [← hasseGeomExp_eq_div hp m]
  exact pred_mul_hasseGeomExp (by omega : 1 ≤ p) m
theorem hasseGeomExp_pos {p : ℕ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m) : 0 < hasseGeomExp p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [hasseGeomExp_succ]
  have hp0 : 0 < p ^ k := Nat.pow_pos (by omega)
  omega
/-- The $m$-fold iterated Hasse--Witt matrix product
$A^{[m]} = A \cdot A^{(p)} \cdots A^{(p^{m-1})}$, defined recursively by $A^{[0]} = I_n$ and
$A^{[m + 1]} = A \cdot (A^{[m]})^{(p)}$. -/
def iterHasseMatrix (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] : ℕ → Matrix n n R → Matrix n n R
  | 0, _ => 1
  | m + 1, A => A * frobMatrix p (iterHasseMatrix p m A)
@[scoped simp] theorem iterHasseMatrix_zero (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) : iterHasseMatrix p 0 A = 1 := rfl
theorem iterHasseMatrix_succ (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    iterHasseMatrix p (m + 1) A = A * frobMatrix p (iterHasseMatrix p m A) := rfl
theorem iterHasseMatrix_succ_eq_semilinearMul (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    iterHasseMatrix p (m + 1) A = semilinearMul p A (iterHasseMatrix p m A) := rfl
@[scoped simp] theorem iterHasseMatrix_one (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) : iterHasseMatrix p 1 A = A := by
  rw [iterHasseMatrix_succ, iterHasseMatrix_zero, frobMatrix_one, Matrix.mul_one]
theorem iterHasseMatrix_two (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    iterHasseMatrix p 2 A = A * frobMatrix p A := by
  rw [iterHasseMatrix_succ, iterHasseMatrix_one]
@[scoped simp] theorem iterHasseMatrix_one_matrix (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) :
    iterHasseMatrix p m (1 : Matrix n n R) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterHasseMatrix_succ, ih, frobMatrix_one, Matrix.mul_one]
/-- Cocycle addition law for iterated Hasse--Witt products:
$A^{[m + k]} = A^{[m]} \cdot (A^{[k]})^{(p^m)}$. -/
theorem iterHasseMatrix_add (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m k : ℕ) (A : Matrix n n R) :
    iterHasseMatrix p (m + k) A =
      iterHasseMatrix p m A * iterFrobMatrix p m (iterHasseMatrix p k A) := by
  induction m with
  | zero => rw [zero_add, iterHasseMatrix_zero, iterFrobMatrix_zero, Matrix.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, iterHasseMatrix_succ, ih, frobMatrix_mul, ← iterFrobMatrix_succ,
      ← Matrix.mul_assoc, ← iterHasseMatrix_succ]
theorem iterHasseMatrix_succ_right (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    iterHasseMatrix p (m + 1) A = iterHasseMatrix p m A * iterFrobMatrix p m A := by
  rw [iterHasseMatrix_add, iterHasseMatrix_one]
theorem iterHasseMatrix_diagonal (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (d : n → R) :
    iterHasseMatrix p m (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ d i ^ ((p ^ m - 1) / (p - 1))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  simp only [← hasseGeomExp_eq_div hp2 m]
  induction m with
  | zero =>
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hasseGeomExp]
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  | succ m ih =>
    rw [iterHasseMatrix_succ, ih, frobMatrix_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    calc d i * frobenius R p (d i ^ hasseGeomExp p m)
        = d i ^ 1 * d i ^ (p * hasseGeomExp p m) := by
            rw [frobenius_def, ← pow_mul, mul_comm (hasseGeomExp p m) p, pow_one]
      _ = d i ^ hasseGeomExp p (m + 1) := by
            rw [← pow_add, hasseGeomExp_succ_mul]
/-- Naturality of `iterHasseMatrix` under characteristic-$p$ ring homomorphisms. -/
theorem map_iterHasseMatrix (p : ℕ) {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [CommRing S] [CharP S p] [Fact p.Prime]
    (φ : R →+* S) (m : ℕ) (A : Matrix n n R) :
    (iterHasseMatrix p m A).map φ = iterHasseMatrix p m (A.map φ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterHasseMatrix_succ, Matrix.map_mul, map_frobMatrix, ih, iterHasseMatrix_succ]
/-- Over $\mathbb{Z}/p\mathbb{Z}$, `iterHasseMatrix` reduces to the matrix power $A^m$. -/
theorem iterHasseMatrix_zmod_eq_pow (p : ℕ) [Fact p.Prime] {n : Type*}
    [Fintype n] [DecidableEq n] (m : ℕ) (A : Matrix n n (ZMod p)) :
    iterHasseMatrix p m A = A ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterHasseMatrix_succ, ih, frobMatrix_zmod_eq_self, pow_succ']
/-- Exact determinant formula for `iterHasseMatrix` in terms of `hasseGeomExp`. -/
theorem det_iterHasseMatrix_hasseGeomExp (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    (iterHasseMatrix p m A).det = A.det ^ hasseGeomExp p m := by
  induction m with
  | zero => simp [hasseGeomExp]
  | succ m ih =>
    calc (iterHasseMatrix p (m + 1) A).det = A.det ^ 1 * A.det ^ (p * hasseGeomExp p m) := by
            rw [iterHasseMatrix_succ, Matrix.det_mul, det_frobMatrix, ih, ← pow_mul,
              mul_comm (hasseGeomExp p m) p, pow_one]
      _ = A.det ^ hasseGeomExp p (m + 1) := by
            rw [← pow_add, hasseGeomExp_succ_mul]
/-- Exact determinant formula for the $m$-fold iterated Hasse--Witt matrix:
$\det(A^{[m]}) = (\det A)^{(p^m - 1)/(p - 1)}$. -/
@[scoped simp] theorem iterHasseMatrix_det (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    (iterHasseMatrix p m A).det = A.det ^ ((p ^ m - 1) / (p - 1)) := by
  rw [← hasseGeomExp_eq_div (Fact.out : p.Prime).two_le m]
  exact det_iterHasseMatrix_hasseGeomExp p m A
/-- For $m \ge 1$, the $m$-fold Hasse--Witt matrix has invertible determinant iff $A$ does. -/
theorem isUnit_iterHasseMatrix_det_iff (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) (A : Matrix n n R) :
    IsUnit (iterHasseMatrix p m A).det ↔ IsUnit A.det := by
  rw [det_iterHasseMatrix_hasseGeomExp]
  have hpos : 0 < hasseGeomExp p m := hasseGeomExp_pos (Fact.out : p.Prime).one_le hm
  exact isUnit_pow_iff hpos.ne'

end SemilinearComposition

/-! ### Part 3: Verschiebung Base-Change Action and Katz's Weight-$(p - 1)$ Law -/

section VerschiebungConjugation
/-- Hasse--Witt / Verschiebung contragredient Hodge basis-change action
$g \cdot_V A := g^{(p)} A g^{-1}$ of $g \in \mathrm{GL}_n(R)$ on $A \in M_n(R)$. -/
def verschiebungConj (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) : Matrix n n R :=
  frobMatrix p g.val * A * g.inv
theorem verschiebungConj_def (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    verschiebungConj p g A = frobMatrix p g.val * A * g.inv := rfl
theorem verschiebungConj_eq_mul_val_inv (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    verschiebungConj p g A = frobMatrix p g.val * A * (g⁻¹).val := rfl
@[scoped simp] theorem verschiebungConj_one (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    verschiebungConj p 1 A = A := by simp [verschiebungConj]
/-- Left group action law $(g h) \cdot_V A = g \cdot_V (h \cdot_V A)$ for Verschiebung
base-change under $\mathrm{GL}_n(R)$. -/
theorem verschiebungConj_mul (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g h : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    verschiebungConj p (g * h) A = verschiebungConj p g (verschiebungConj p h A) := by
  have hval : (g * h).val = g.val * h.val := rfl
  have hinv : (g * h).inv = h.inv * g.inv := rfl
  rw [verschiebungConj, hval, hinv, frobMatrix_mul]
  simp only [verschiebungConj, Matrix.mul_assoc]
@[scoped simp] theorem verschiebungConj_inv_left (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    verschiebungConj p g⁻¹ (verschiebungConj p g A) = A := by
  rw [← verschiebungConj_mul, inv_mul_cancel, verschiebungConj_one]
@[scoped simp] theorem verschiebungConj_inv_right (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    verschiebungConj p g (verschiebungConj p g⁻¹ A) = A := by
  rw [← verschiebungConj_mul, mul_inv_cancel, verschiebungConj_one]
@[scoped simp] theorem verschiebungConj_zero (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (g : Matrix.GeneralLinearGroup n R) :
    verschiebungConj p g 0 = 0 := by simp [verschiebungConj]
theorem verschiebungConj_add (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A B : Matrix n n R) :
    verschiebungConj p g (A + B) = verschiebungConj p g A + verschiebungConj p g B := by
  simp only [verschiebungConj, Matrix.mul_add, Matrix.add_mul]
theorem verschiebungConj_neg (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    verschiebungConj p g (-A) = -verschiebungConj p g A := by simp [verschiebungConj]
theorem verschiebungConj_sub (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A B : Matrix n n R) :
    verschiebungConj p g (A - B) = verschiebungConj p g A - verschiebungConj p g B := by
  simp only [sub_eq_add_neg, verschiebungConj_add, verschiebungConj_neg]
/-- Bundled additive automorphism of $M_n(R)$ induced by `verschiebungConj p g`. -/
def verschiebungConjAddEquiv (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) : Matrix n n R ≃+ Matrix n n R where
  toFun := verschiebungConj p g
  invFun := verschiebungConj p g⁻¹
  left_inv := verschiebungConj_inv_left p g
  right_inv := verschiebungConj_inv_right p g
  map_add' := verschiebungConj_add p g
@[scoped simp]
theorem verschiebungConjAddEquiv_apply (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    verschiebungConjAddEquiv p g A = verschiebungConj p g A := rfl
@[scoped simp]
theorem verschiebungConjAddEquiv_symm (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (g : Matrix.GeneralLinearGroup n R) :
    (verschiebungConjAddEquiv p g).symm = verschiebungConjAddEquiv p g⁻¹ := rfl
theorem verschiebungConj_injective (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (g : Matrix.GeneralLinearGroup n R) :
    Function.Injective (verschiebungConj p g : Matrix n n R → Matrix n n R) :=
  (verschiebungConjAddEquiv p g).injective
/-- Scalar $\mathrm{GL}_n(R)$ action scales every entry by $u^{p - 1}$:
$(u I_n) \cdot_V A = u^{p - 1} A$. -/
theorem verschiebungConj_scalar (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (u : Rˣ) (A : Matrix n n R) :
    verschiebungConj p (Matrix.GeneralLinearGroup.scalar n u) A = (u.val ^ (p - 1)) • A := by
  have hp : p = p - 1 + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
  have hval : (Matrix.GeneralLinearGroup.scalar n u).val = Matrix.scalar n u.val := rfl
  have hinv : (Matrix.GeneralLinearGroup.scalar n u).inv = Matrix.scalar n u.inv := rfl
  rw [verschiebungConj, hval, hinv, frobMatrix_scalar, frobenius_def]
  ext i j
  simp only [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.smul_apply, smul_eq_mul]
  calc u.val ^ p * A i j * u.inv = u.val ^ (p - 1) * (u.val * u.inv) * A i j := by
          conv_lhs => rw [hp, pow_succ]
          ring
    _ = u.val ^ (p - 1) * A i j := by rw [u.val_inv, mul_one]
/-- Naturality of `verschiebungConj` along any characteristic-$p$ ring homomorphism. -/
theorem map_verschiebungConj (p : ℕ) {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [CommRing S] [CharP S p] [Fact p.Prime]
    (φ : R →+* S) (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (verschiebungConj p g A).map φ =
      verschiebungConj p (Units.map φ.mapMatrix.toMonoidHom g) (A.map φ) := by
  simp only [verschiebungConj, Matrix.map_mul, map_frobMatrix]
  rfl
/-- **Katz's Weight-$(p - 1)$ Determinant Transformation Law** (Katz 1973, LNM 350, \S 2.1):
under a Hodge basis change $g \in \mathrm{GL}_n(R)$ over any characteristic-$p$ commutative ring,
$\det(g^{(p)} A g^{-1}) = (\det g)^{p - 1} \det A$. -/
@[scoped simp] theorem verschiebungConj_det (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (verschiebungConj p g A).det = g.val.det ^ (p - 1) * A.det := by
  have hp : p = p - 1 + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
  have hdet_inv : g.val.det * g.inv.det = 1 := by
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  calc (verschiebungConj p g A).det = (frobMatrix p g.val).det * A.det * g.inv.det := by
          rw [verschiebungConj, Matrix.det_mul, Matrix.det_mul]
    _ = g.val.det ^ p * A.det * g.inv.det := by rw [det_frobMatrix]
    _ = g.val.det ^ (p - 1) * (g.val.det * g.inv.det) * A.det := by
          conv_lhs => rw [hp, pow_succ]
          ring
    _ = g.val.det ^ (p - 1) * A.det := by rw [hdet_inv, mul_one]
/-- **Weight-$(p^m - 1)$ Iterated Hasse--Witt Determinant Law**:
$\det((g \cdot_V A)^{[m]}) = (\det g)^{p^m - 1} \det(A^{[m]})$. -/
theorem iterHasseMatrix_verschiebungConj_det (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (m : ℕ) (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (iterHasseMatrix p m (verschiebungConj p g A)).det =
      g.val.det ^ (p ^ m - 1) * (iterHasseMatrix p m A).det := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [iterHasseMatrix_det, verschiebungConj_det, mul_pow, ← pow_mul,
    mul_div_pow_sub_one hp2 m, iterHasseMatrix_det]
/-- Gauge invariance of ordinariness: $\det(g \cdot_V A)$ is a unit in $R$ iff $\det A$ is. -/
theorem isUnit_verschiebungConj_det_iff (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    IsUnit (verschiebungConj p g A).det ↔ IsUnit A.det := by
  have hgu : IsUnit (g.val.det ^ (p - 1)) :=
    IsUnit.pow (p - 1) (Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit)
  rw [verschiebungConj_det, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hgu, h⟩⟩
/-- Gauge invariance of Hasse--Witt determinant vanishing:
$\det(g \cdot_V A) = 0 \iff \det A = 0$ over any characteristic-$p$ commutative ring. -/
theorem verschiebungConj_det_eq_zero_iff (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (verschiebungConj p g A).det = 0 ↔ A.det = 0 := by
  have hgu : IsUnit (g.val.det ^ (p - 1)) :=
    IsUnit.pow (p - 1) (Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit)
  rw [verschiebungConj_det]
  exact hgu.mul_right_eq_zero
/-- Dual $\varphi_p$-semilinear basis-change action $g \cdot_F B := g B (g^{-1})^{(p)}$ modeling
change of basis for a $\varphi_p$-semilinear Frobenius endomorphism on $R^n$. -/
def frobeniusConj (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) : Matrix n n R :=
  g.val * B * frobMatrix p g.inv
@[scoped simp] theorem frobeniusConj_one (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (B : Matrix n n R) :
    frobeniusConj p 1 B = B := by simp [frobeniusConj]
theorem frobeniusConj_mul (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g h : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) :
    frobeniusConj p (g * h) B = frobeniusConj p g (frobeniusConj p h B) := by
  have hval : (g * h).val = g.val * h.val := rfl
  have hinv : (g * h).inv = h.inv * g.inv := rfl
  rw [frobeniusConj, hval, hinv, frobMatrix_mul]
  simp only [frobeniusConj, Matrix.mul_assoc]
/-- Exact matrix-level telescoping formula for the $m$-fold Hasse--Witt iterate under
$\varphi_p$-semilinear basis change:
$(g \cdot_F B)^{[m]} = g \cdot B^{[m]} \cdot (g^{-1})^{(p^m)}$. -/
theorem iterHasseMatrix_frobeniusConj (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (m : ℕ) (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) :
    iterHasseMatrix p m (frobeniusConj p g B) =
      g.val * iterHasseMatrix p m B * iterFrobMatrix p m g.inv := by
  induction m with
  | zero =>
    rw [iterHasseMatrix_zero, iterHasseMatrix_zero, iterFrobMatrix_zero, Matrix.mul_one, g.val_inv]
  | succ m ih =>
    have hcancel : frobMatrix p g.inv * frobMatrix p g.val = 1 := by
      rw [← frobMatrix_mul, g.inv_val, frobMatrix_one]
    rw [iterHasseMatrix_succ, ih, frobMatrix_mul, frobMatrix_mul, ← iterFrobMatrix_succ]
    calc (g.val * B * frobMatrix p g.inv) *
            (frobMatrix p g.val * frobMatrix p (iterHasseMatrix p m B) *
              iterFrobMatrix p (m + 1) g.inv)
        = g.val * B * (frobMatrix p g.inv * frobMatrix p g.val) *
            frobMatrix p (iterHasseMatrix p m B) * iterFrobMatrix p (m + 1) g.inv := by
            simp only [Matrix.mul_assoc]
      _ = g.val * (B * frobMatrix p (iterHasseMatrix p m B)) *
            iterFrobMatrix p (m + 1) g.inv := by
            rw [hcancel, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = g.val * iterHasseMatrix p (m + 1) B * iterFrobMatrix p (m + 1) g.inv := by
            rw [iterHasseMatrix_succ]
/-- Dual weight-$(1 - p)$ determinant identity for $\varphi_p$-semilinear basis change:
$\det(g \cdot_F B) \cdot (\det g)^{p - 1} = \det B$. -/
theorem frobeniusConj_det_mul_pow (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) :
    (frobeniusConj p g B).det * g.val.det ^ (p - 1) = B.det := by
  have hp : p = p - 1 + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
  have hdet_inv : g.inv.det * g.val.det = 1 := by
    rw [← Matrix.det_mul, g.inv_val, Matrix.det_one]
  calc (frobeniusConj p g B).det * g.val.det ^ (p - 1)
      = g.val.det * B.det * (frobMatrix p g.inv).det * g.val.det ^ (p - 1) := by
          rw [frobeniusConj, Matrix.det_mul, Matrix.det_mul]
    _ = B.det * (g.inv.det ^ p * (g.val.det ^ (p - 1) * g.val.det)) := by
          rw [det_frobMatrix]
          ring
    _ = B.det * (g.inv.det * g.val.det) ^ p := by
          rw [← pow_succ, ← hp, ← mul_pow]
    _ = B.det := by rw [hdet_inv, one_pow, mul_one]
/-- Iterated dual weight-$(1 - p^m)$ determinant identity:
$\det((g \cdot_F B)^{[m]}) \cdot (\det g)^{p^m - 1} = \det(B^{[m]})$. -/
theorem iterHasseMatrix_frobeniusConj_det_mul_pow (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (m : ℕ) (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) :
    (iterHasseMatrix p m (frobeniusConj p g B)).det * g.val.det ^ (p ^ m - 1) =
      (iterHasseMatrix p m B).det := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hgpow : g.val.det ^ (p ^ m - 1) = (g.val.det ^ (p - 1)) ^ ((p ^ m - 1) / (p - 1)) := by
    rw [← pow_mul, mul_div_pow_sub_one hp2 m]
  rw [iterHasseMatrix_det, hgpow, ← mul_pow, frobeniusConj_det_mul_pow, iterHasseMatrix_det]
/-- Pairing identity $(g \cdot_V A) \cdot (g \cdot_F B) = g^{(p)} (A B) (g^{-1})^{(p)}$. -/
theorem verschiebungConj_mul_frobeniusConj (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A B : Matrix n n R) :
    verschiebungConj p g A * frobeniusConj p g B =
      frobMatrix p g.val * (A * B) * frobMatrix p g.inv := by
  calc (frobMatrix p g.val * A * g.inv) * (g.val * B * frobMatrix p g.inv)
      = frobMatrix p g.val * A * (g.inv * g.val) * B * frobMatrix p g.inv := by
          simp only [Matrix.mul_assoc]
    _ = frobMatrix p g.val * (A * B) * frobMatrix p g.inv := by
          rw [g.inv_val, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
/-- Exact vanishing invariance of the Dieudonn\'e composite $A B = 0$ under simultaneous
Verschiebung and Frobenius basis change over any characteristic-$p$ commutative ring. -/
theorem verschiebungConj_mul_frobeniusConj_eq_zero_iff (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A B : Matrix n n R) :
    verschiebungConj p g A * frobeniusConj p g B = 0 ↔ A * B = 0 := by
  rw [verschiebungConj_mul_frobeniusConj]
  constructor
  · intro h
    have h1 : frobMatrix p g.inv *
        (frobMatrix p g.val * (A * B) * frobMatrix p g.inv) * frobMatrix p g.val = 0 := by
      rw [h, Matrix.mul_zero, Matrix.zero_mul]
    have hL : frobMatrix p g.inv * frobMatrix p g.val = 1 := by
      rw [← frobMatrix_mul, g.inv_val, frobMatrix_one]
    calc A * B = (frobMatrix p g.inv * frobMatrix p g.val) * (A * B) *
            (frobMatrix p g.inv * frobMatrix p g.val) := by
            rw [hL, Matrix.one_mul, Matrix.mul_one]
      _ = frobMatrix p g.inv *
            (frobMatrix p g.val * (A * B) * frobMatrix p g.inv) * frobMatrix p g.val := by
            simp only [Matrix.mul_assoc]
      _ = 0 := h1
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

end VerschiebungConjugation

/-! ### Part 4: Submatrix Minor Rank Preservation and Block-Diagonal Multiplicativity -/

section MinorsAndBlocks
/-- Multilinear row expansion of any $t \times t$ minor of a left matrix product $P A$ over an
arbitrary commutative ring $R$. -/
theorem det_submatrix_mul_left {l m n t R : Type*}
    [Fintype m] [Fintype t] [DecidableEq t] [CommRing R]
    (P : Matrix l m R) (A : Matrix m n R) (f : t → l) (g : t → n) : ((P * A).submatrix f g).det =
      ∑ r : t → m, (∏ i : t, P (f i) (r i)) * (A.submatrix r g).det := by
  have hsub : (P * A).submatrix f g = fun i ↦ ∑ x : m, (fun j ↦ P (f i) x * A x (g j)) := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_apply]
  change Matrix.detRowAlternating.toMultilinearMap ((P * A).submatrix f g) = _
  rw [hsub, Matrix.detRowAlternating.toMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (Matrix.of fun i j ↦ P (f i) (r i) * A (r i) (g j)).det =
    (∏ i : t, P (f i) (r i)) * (A.submatrix r g).det
  exact Matrix.det_mul_column (fun i ↦ P (f i) (r i)) (A.submatrix r g)
/-- Multilinear column expansion of any $t \times t$ minor of a right matrix product $A Q$ over an
arbitrary commutative ring $R$. -/
theorem det_submatrix_mul_right {m n q t R : Type*}
    [Fintype n] [Fintype t] [DecidableEq t] [CommRing R]
    (A : Matrix m n R) (Q : Matrix n q R) (f : t → m) (g : t → q) : ((A * Q).submatrix f g).det =
      ∑ c : t → n, (A.submatrix f c).det * (∏ j : t, Q (c j) (g j)) := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_mul,
    det_submatrix_mul_left]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose, mul_comm]
  rfl
/-- Vanishing of all $t \times t$ minors indexed by arbitrary maps $t \to m, t \to n$ is equivalent
to vanishing of all $t \times t$ minors indexed by injective embeddings $t \hookrightarrow m,
t \hookrightarrow n$. -/
theorem forall_submatrix_det_eq_zero_iff_embedding {m n t R : Type*}
    [Fintype t] [DecidableEq t] [CommRing R] (A : Matrix m n R) :
    (∀ (f : t → m) (g : t → n), (A.submatrix f g).det = 0) ↔
      (∀ (f : t ↪ m) (g : t ↪ n), (A.submatrix f g).det = 0) := by
  constructor
  · intro h f g
    exact h f g
  · intro h f g
    by_cases hf : Function.Injective f
    · by_cases hg : Function.Injective g
      · exact h ⟨f, hf⟩ ⟨g, hg⟩
      · obtain ⟨j₁, j₂, hj, hne⟩ : ∃ j₁ j₂, g j₁ = g j₂ ∧ j₁ ≠ j₂ := by
          simpa [Function.Injective] using hg
        refine Matrix.det_zero_of_column_eq hne fun i ↦ ?_
        simp [hj]
    · obtain ⟨i₁, i₂, hi, hne⟩ : ∃ i₁ i₂, f i₁ = f i₂ ∧ i₁ ≠ i₂ := by
        simpa [Function.Injective] using hf
      refine Matrix.det_zero_of_row_eq hne ?_
      ext j
      simp [hi]
/-- Left multiplication by any matrix $P$ preserves vanishing of $t \times t$ embedded minors. -/
theorem forall_submatrix_det_eq_zero_mul_left {l m n t R : Type*}
    [Fintype m] [Fintype t] [DecidableEq t] [CommRing R] (P : Matrix l m R) {A : Matrix m n R}
    (hA : ∀ (f : t ↪ m) (g : t ↪ n), (A.submatrix f g).det = 0) :
    ∀ (f : t ↪ l) (g : t ↪ n), ((P * A).submatrix f g).det = 0 := by
  have hA_map : ∀ (f : t → m) (g : t → n), (A.submatrix f g).det = 0 :=
    (forall_submatrix_det_eq_zero_iff_embedding A).mpr hA
  intro f g
  rw [det_submatrix_mul_left]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [hA_map r g, mul_zero]
/-- Right multiplication by any matrix $Q$ preserves vanishing of $t \times t$ embedded minors. -/
theorem forall_submatrix_det_eq_zero_mul_right {m n q t R : Type*}
    [Fintype n] [Fintype t] [DecidableEq t] [CommRing R] {A : Matrix m n R} (Q : Matrix n q R)
    (hA : ∀ (f : t ↪ m) (g : t ↪ n), (A.submatrix f g).det = 0) :
    ∀ (f : t ↪ m) (g : t ↪ q), ((A * Q).submatrix f g).det = 0 := by
  have hA_map : ∀ (f : t → m) (g : t → n), (A.submatrix f g).det = 0 :=
    (forall_submatrix_det_eq_zero_iff_embedding A).mpr hA
  intro f g
  rw [det_submatrix_mul_right]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [hA_map f c, zero_mul]
/-- Left multiplication by $\mathrm{GL}_m(R)$ preserves exact $t \times t$ minor vanishing. -/
theorem gl_mul_left_submatrix_det_eq_zero_iff {m n t R : Type*}
    [Fintype m] [DecidableEq m] [Fintype t] [DecidableEq t] [CommRing R]
    (U : Matrix.GeneralLinearGroup m R) (A : Matrix m n R) :
    (∀ (f : t ↪ m) (g : t ↪ n), ((U.val * A).submatrix f g).det = 0) ↔
      (∀ (f : t ↪ m) (g : t ↪ n), (A.submatrix f g).det = 0) := by
  constructor
  · intro h
    have hinv := forall_submatrix_det_eq_zero_mul_left U.inv h
    simpa [← Matrix.mul_assoc, U.inv_val] using hinv
  · exact forall_submatrix_det_eq_zero_mul_left U.val
/-- Right multiplication by $\mathrm{GL}_n(R)$ preserves exact $t \times t$ minor vanishing. -/
theorem gl_mul_right_submatrix_det_eq_zero_iff {m n t R : Type*}
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] [CommRing R]
    (A : Matrix m n R) (V : Matrix.GeneralLinearGroup n R) :
    (∀ (f : t ↪ m) (g : t ↪ n), ((A * V.val).submatrix f g).det = 0) ↔
      (∀ (f : t ↪ m) (g : t ↪ n), (A.submatrix f g).det = 0) := by
  constructor
  · intro h
    have hinv := forall_submatrix_det_eq_zero_mul_right V.inv h
    simpa [Matrix.mul_assoc, V.val_inv] using hinv
  · exact forall_submatrix_det_eq_zero_mul_right V.val
/-- General-index minor-vanishing gauge invariance under `verschiebungConj`. -/
theorem verschiebungConj_submatrix_det_eq_zero_iff_general (p : ℕ) {n t R : Type*}
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (U : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (∀ f g : t ↪ n, ((verschiebungConj p U A).submatrix f g).det = 0) ↔
      (∀ f g : t ↪ n, (A.submatrix f g).det = 0) := by
  constructor
  · intro h
    have h1 := forall_submatrix_det_eq_zero_mul_left (frobMatrix p U⁻¹.val) h
    have h2 := forall_submatrix_det_eq_zero_mul_right U⁻¹.inv h1
    intro f g
    have heq : frobMatrix p U⁻¹.val * verschiebungConj p U A * U⁻¹.inv = A := by
      simpa [verschiebungConj] using verschiebungConj_inv_left p U A
    rw [← heq]
    exact h2 f g
  · intro h
    exact forall_submatrix_det_eq_zero_mul_right U.inv
      (forall_submatrix_det_eq_zero_mul_left (frobMatrix p U.val) h)
/-- **Gauge Invariance of Determinantal Minor Rank under Verschiebung Base-Change**:
over any characteristic-$p$ commutative ring $R$, all $(k + 1) \times (k + 1)$ minors of
`verschiebungConj p U A` vanish iff all $(k + 1) \times (k + 1)$ minors of `A` vanish. -/
theorem verschiebungConj_submatrix_det_eq_zero_iff (p : ℕ) {r : ℕ} {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime]
    (U : Matrix.GeneralLinearGroup (Fin r) R) (A : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    (∀ f g : Fin (k + 1) ↪ Fin r, ((verschiebungConj p U A).submatrix f g).det = 0) ↔
      (∀ f g : Fin (k + 1) ↪ Fin r, (A.submatrix f g).det = 0) :=
  verschiebungConj_submatrix_det_eq_zero_iff_general p U A
/-- Over a reduced characteristic-$p$ commutative ring, entrywise Frobenius twist preserves the
exact $t \times t$ minor-vanishing locus. -/
theorem frobMatrix_submatrix_det_eq_zero_iff (p : ℕ) {m n t R : Type*}
    [Fintype t] [DecidableEq t] [CommRing R] [IsReduced R] [CharP R p] [Fact p.Prime]
    (A : Matrix m n R) : (∀ (f : t ↪ m) (g : t ↪ n), ((frobMatrix p A).submatrix f g).det = 0) ↔
      (∀ (f : t ↪ m) (g : t ↪ n), (A.submatrix f g).det = 0) := by
  constructor
  · intro h f g
    have hfrob : ((frobMatrix p A).submatrix f g).det = (frobMatrix p (A.submatrix f g)).det := rfl
    rw [← frobMatrix_det_eq_zero_iff p (A.submatrix f g), ← hfrob]
    exact h f g
  · intro h f g
    have hfrob : ((frobMatrix p A).submatrix f g).det = (frobMatrix p (A.submatrix f g)).det := rfl
    rw [hfrob, frobMatrix_det_eq_zero_iff p (A.submatrix f g)]
    exact h f g
/-- Entrywise Frobenius twist commutes with `Matrix.fromBlocks`. -/
@[scoped simp] theorem frobMatrix_fromBlocks (p : ℕ) {m₁ m₂ n₁ n₂ R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime]
    (A : Matrix m₁ n₁ R) (B : Matrix m₁ n₂ R) (C : Matrix m₂ n₁ R) (D : Matrix m₂ n₂ R) :
    frobMatrix p (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (frobMatrix p A) (frobMatrix p B) (frobMatrix p C) (frobMatrix p D) := by
  ext i j
  cases i with
  | inl _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl
  | inr _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl
/-- Upper-triangular parabolic $\mathrm{GL}_{m_1 \oplus m_2}(R)$ element built from Levi blocks
$g_1 \in \mathrm{GL}_{m_1}(R)$, $g_2 \in \mathrm{GL}_{m_2}(R)$ and upper-right block $N$, with
inverse upper-right block $-g_1^{-1} N g_2^{-1}$. -/
def fromBlocksUpperGL {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup m₁ R) (N : Matrix m₁ m₂ R)
    (g₂ : Matrix.GeneralLinearGroup m₂ R) : Matrix.GeneralLinearGroup (m₁ ⊕ m₂) R where
  val := Matrix.fromBlocks g₁.val N 0 g₂.val
  inv := Matrix.fromBlocks g₁.inv (-(g₁.inv * N * g₂.inv)) 0 g₂.inv
  val_inv := by
    have hmid : g₁.val * (g₁.inv * N * g₂.inv) = N * g₂.inv := by
      calc g₁.val * (g₁.inv * N * g₂.inv)
          = (g₁.val * g₁.inv) * N * g₂.inv := by simp only [Matrix.mul_assoc]
        _ = N * g₂.inv := by rw [g₁.val_inv, Matrix.one_mul]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, neg_zero, g₁.val_inv, g₂.val_inv, hmid, neg_add_cancel, Matrix.fromBlocks_one]
  inv_val := by
    have hmid : g₁.inv * N * g₂.inv * g₂.val = g₁.inv * N := by
      calc g₁.inv * N * g₂.inv * g₂.val
          = g₁.inv * N * (g₂.inv * g₂.val) := by simp only [Matrix.mul_assoc]
        _ = g₁.inv * N := by rw [g₂.inv_val, Matrix.mul_one]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.neg_mul, g₁.inv_val, g₂.inv_val, hmid, add_neg_cancel, Matrix.fromBlocks_one]
/-- Along the partial-rank locus where the lower two blocks vanish, parabolic upper-triangular
Verschiebung conjugation acts on the upper-left block purely via the Levi factor
`verschiebungConj p g₁ A₁` (Goldring--Koskivirta 2019, strata Hasse Levi law). -/
theorem verschiebungConj_fromBlocksUpperGL_toBlocks₁₁ (p : ℕ) {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g₁ : Matrix.GeneralLinearGroup m₁ R) (N : Matrix m₁ m₂ R)
    (g₂ : Matrix.GeneralLinearGroup m₂ R) (A₁ : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) :
    (verschiebungConj p (fromBlocksUpperGL g₁ N g₂)
      (Matrix.fromBlocks A₁ B (0 : Matrix m₂ m₁ R) (0 : Matrix m₂ m₂ R))).toBlocks₁₁ =
      verschiebungConj p g₁ A₁ := by
  have hstep : verschiebungConj p (fromBlocksUpperGL g₁ N g₂)
      (Matrix.fromBlocks A₁ B (0 : Matrix m₂ m₁ R) (0 : Matrix m₂ m₂ R)) =
      Matrix.fromBlocks (verschiebungConj p g₁ A₁)
        (frobMatrix p g₁.val * A₁ * (-(g₁.inv * N * g₂.inv)) + frobMatrix p g₁.val * B * g₂.inv)
        0 0 := by
    simp only [verschiebungConj, fromBlocksUpperGL, frobMatrix_fromBlocks, frobMatrix_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [hstep]
  rfl
/-- Semilinear multiplication preserves block-diagonal matrices. -/
theorem semilinearMul_fromBlocks_diag (p : ℕ) {m₁ m₂ R : Type*}
    [Fintype m₁] [Fintype m₂] [CommRing R] [CharP R p] [Fact p.Prime]
    (A₁ B₁ : Matrix m₁ m₁ R) (A₂ B₂ : Matrix m₂ m₂ R) :
    semilinearMul p (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂) =
      Matrix.fromBlocks (semilinearMul p A₁ B₁) 0 0 (semilinearMul p A₂ B₂) := by
  simp [semilinearMul, Matrix.fromBlocks_multiply]
/-- Iterated Hasse--Witt product distributes across block-diagonal direct sums. -/
theorem iterHasseMatrix_fromBlocks_diag (p : ℕ) {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A₁ : Matrix m₁ m₁ R) (A₂ : Matrix m₂ m₂ R) :
    iterHasseMatrix p m (Matrix.fromBlocks A₁ 0 0 A₂) =
      Matrix.fromBlocks (iterHasseMatrix p m A₁) 0 0 (iterHasseMatrix p m A₂) := by
  induction m with
  | zero => exact Matrix.fromBlocks_one.symm
  | succ m ih =>
    rw [iterHasseMatrix_succ, ih, frobMatrix_fromBlocks, frobMatrix_zero, frobMatrix_zero,
      Matrix.fromBlocks_multiply]
    simp [iterHasseMatrix_succ]
/-- Block-upper-triangular structure is preserved by `iterHasseMatrix`. -/
theorem iterHasseMatrix_fromBlocks_upper (p : ℕ) {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (m : ℕ) (A : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) (D : Matrix m₂ m₂ R) :
    ∃ B' : Matrix m₁ m₂ R, iterHasseMatrix p m (Matrix.fromBlocks A B 0 D) =
        Matrix.fromBlocks (iterHasseMatrix p m A) B' 0 (iterHasseMatrix p m D) := by
  induction m with
  | zero => exact ⟨0, Matrix.fromBlocks_one.symm⟩
  | succ m ih =>
    obtain ⟨B', hB'⟩ := ih
    refine ⟨A * frobMatrix p B' + B * frobMatrix p (iterHasseMatrix p m D), ?_⟩
    rw [iterHasseMatrix_succ, hB', frobMatrix_fromBlocks, frobMatrix_zero,
      Matrix.fromBlocks_multiply]
    simp [iterHasseMatrix_succ]
/-- Block-diagonal embedding $\mathrm{GL}_{m_1}(R) \times \mathrm{GL}_{m_2}(R) \to
\mathrm{GL}_{m_1 \oplus m_2}(R)$. -/
def fromBlocksGL {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup m₁ R) (g₂ : Matrix.GeneralLinearGroup m₂ R) :
    Matrix.GeneralLinearGroup (m₁ ⊕ m₂) R where
  val := Matrix.fromBlocks g₁.val 0 0 g₂.val
  inv := Matrix.fromBlocks g₁.inv 0 0 g₂.inv
  val_inv := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      g₁.val_inv, g₂.val_inv, Matrix.fromBlocks_one]
  inv_val := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      g₁.inv_val, g₂.inv_val, Matrix.fromBlocks_one]
@[scoped simp] theorem fromBlocksGL_val {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup m₁ R) (g₂ : Matrix.GeneralLinearGroup m₂ R) :
    (fromBlocksGL g₁ g₂).val = Matrix.fromBlocks g₁.val 0 0 g₂.val := rfl
theorem fromBlocksGL_inv {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup m₁ R) (g₂ : Matrix.GeneralLinearGroup m₂ R) :
    (fromBlocksGL g₁ g₂).inv = Matrix.fromBlocks g₁.inv 0 0 g₂.inv := rfl
/-- Verschiebung conjugation commutes with block-diagonal direct sums. -/
theorem verschiebungConj_fromBlocks_diag (p : ℕ) {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g₁ : Matrix.GeneralLinearGroup m₁ R) (g₂ : Matrix.GeneralLinearGroup m₂ R)
    (A₁ : Matrix m₁ m₁ R) (A₂ : Matrix m₂ m₂ R) :
    verschiebungConj p (fromBlocksGL g₁ g₂) (Matrix.fromBlocks A₁ 0 0 A₂) =
      Matrix.fromBlocks (verschiebungConj p g₁ A₁) 0 0 (verschiebungConj p g₂ A₂) := by
  simp only [verschiebungConj, fromBlocksGL_val, fromBlocksGL_inv, frobMatrix_fromBlocks,
    frobMatrix_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
/-- Block-diagonal embedding $M_{r_1}(R) \times M_{r_2}(R) \to M_{r_1 + r_2}(R)$ reindexed along
`finSumFinEquiv : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂)`. -/
def finBlockDiag {r₁ r₂ : ℕ} {R : Type*} [Zero R]
    (A₁ : Matrix (Fin r₁) (Fin r₁) R) (A₂ : Matrix (Fin r₂) (Fin r₂) R) :
    Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂)
/-- Determinant multiplicativity for `finBlockDiag`:
$\det(\mathrm{diag}(A_1, A_2)) = \det A_1 \cdot \det A_2$. -/
@[scoped simp] theorem finBlockDiag_det {r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    (A₁ : Matrix (Fin r₁) (Fin r₁) R) (A₂ : Matrix (Fin r₂) (Fin r₂) R) :
    (finBlockDiag A₁ A₂).det = A₁.det * A₂.det := by
  rw [finBlockDiag, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
theorem frobMatrix_finBlockDiag (p : ℕ) {r₁ r₂ : ℕ} {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime]
    (A₁ : Matrix (Fin r₁) (Fin r₁) R) (A₂ : Matrix (Fin r₂) (Fin r₂) R) :
    frobMatrix p (finBlockDiag A₁ A₂) = finBlockDiag (frobMatrix p A₁) (frobMatrix p A₂) := by
  simp [finBlockDiag]
theorem finBlockDiag_mul {r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    (A₁ B₁ : Matrix (Fin r₁) (Fin r₁) R) (A₂ B₂ : Matrix (Fin r₂) (Fin r₂) R) :
    finBlockDiag A₁ A₂ * finBlockDiag B₁ B₂ = finBlockDiag (A₁ * B₁) (A₂ * B₂) := by
  ext i j
  simp only [finBlockDiag, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_equiv finSumFinEquiv.symm _
    (fun s ↦ Matrix.fromBlocks A₁ 0 0 A₂ (finSumFinEquiv.symm i) s *
      Matrix.fromBlocks B₁ 0 0 B₂ s (finSumFinEquiv.symm j)) (fun _ ↦ rfl)).trans ?_
  change (Matrix.fromBlocks A₁ 0 0 A₂ * Matrix.fromBlocks B₁ 0 0 B₂)
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  rw [Matrix.fromBlocks_multiply]
  simp
theorem iterHasseMatrix_finBlockDiag (p : ℕ) {r₁ r₂ : ℕ} {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime]
    (m : ℕ) (A₁ : Matrix (Fin r₁) (Fin r₁) R) (A₂ : Matrix (Fin r₂) (Fin r₂) R) :
    iterHasseMatrix p m (finBlockDiag A₁ A₂) =
      finBlockDiag (iterHasseMatrix p m A₁) (iterHasseMatrix p m A₂) := by
  induction m with
  | zero => simp [finBlockDiag, Matrix.fromBlocks_one]
  | succ m ih =>
    rw [iterHasseMatrix_succ, ih, frobMatrix_finBlockDiag, finBlockDiag_mul,
      iterHasseMatrix_succ, iterHasseMatrix_succ]
/-- Block-diagonal $\mathrm{GL}_{r_1}(R) \times \mathrm{GL}_{r_2}(R) \to \mathrm{GL}_{r_1 + r_2}(R)$
group embedding on standard `Fin`-indexed matrices. -/
def finBlockDiagGL {r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup (Fin r₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin r₂) R) :
    Matrix.GeneralLinearGroup (Fin (r₁ + r₂)) R where
  val := finBlockDiag g₁.val g₂.val
  inv := finBlockDiag g₁.inv g₂.inv
  val_inv := by
    rw [finBlockDiag_mul, g₁.val_inv, g₂.val_inv]
    simp [finBlockDiag, Matrix.fromBlocks_one]
  inv_val := by
    rw [finBlockDiag_mul, g₁.inv_val, g₂.inv_val]
    simp [finBlockDiag, Matrix.fromBlocks_one]
@[scoped simp] theorem finBlockDiagGL_val {r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup (Fin r₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin r₂) R) :
    (finBlockDiagGL g₁ g₂).val = finBlockDiag g₁.val g₂.val := rfl
theorem finBlockDiagGL_inv {r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    (g₁ : Matrix.GeneralLinearGroup (Fin r₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin r₂) R) :
    (finBlockDiagGL g₁ g₂).inv = finBlockDiag g₁.inv g₂.inv := rfl
/-- Direct-sum compatibility of `verschiebungConj` along `finBlockDiag`. -/
theorem verschiebungConj_finBlockDiag (p : ℕ) {r₁ r₂ : ℕ} {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g₁ : Matrix.GeneralLinearGroup (Fin r₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin r₂) R)
    (A₁ : Matrix (Fin r₁) (Fin r₁) R) (A₂ : Matrix (Fin r₂) (Fin r₂) R) :
    verschiebungConj p (finBlockDiagGL g₁ g₂) (finBlockDiag A₁ A₂) =
      finBlockDiag (verschiebungConj p g₁ A₁) (verschiebungConj p g₂ A₂) := by
  simp only [verschiebungConj, finBlockDiagGL_val, finBlockDiagGL_inv,
    frobMatrix_finBlockDiag, finBlockDiag_mul]
/-- Multiplicativity of the Hasse--Witt determinant under signature direct sums and product
gauge transformations. -/
theorem verschiebungConj_finBlockDiag_det (p : ℕ) {r₁ r₂ : ℕ} {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime]
    (g₁ : Matrix.GeneralLinearGroup (Fin r₁) R) (g₂ : Matrix.GeneralLinearGroup (Fin r₂) R)
    (A₁ : Matrix (Fin r₁) (Fin r₁) R) (A₂ : Matrix (Fin r₂) (Fin r₂) R) :
    (verschiebungConj p (finBlockDiagGL g₁ g₂) (finBlockDiag A₁ A₂)).det =
      (verschiebungConj p g₁ A₁).det * (verschiebungConj p g₂ A₂).det := by
  rw [verschiebungConj_finBlockDiag, finBlockDiag_det]

end MinorsAndBlocks

/-! ### Part 5: Concrete $\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/5\mathbb{Z}$, and $\mathbb{F}_9$
Witnesses -/

section ConcreteWitnesses

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Ordinary linear matrix conjugation $g A g^{-1}$ (for comparison with Frobenius-semilinear
Verschiebung conjugation `verschiebungConj`). -/
def linearConj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) : Matrix n n R :=
  g.val * A * g.inv
/-- Linear conjugation has modular weight $0$: $\det(g A g^{-1}) = \det A$ for all
$g \in \mathrm{GL}_n(R)$. -/
@[scoped simp] theorem linearConj_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) : (linearConj g A).det = A.det := by
  have hdet_inv : g.val.det * g.inv.det = 1 := by
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  calc (linearConj g A).det
      = g.val.det * A.det * g.inv.det := by rw [linearConj, Matrix.det_mul, Matrix.det_mul]
    _ = (g.val.det * g.inv.det) * A.det := by ring
    _ = A.det := by rw [hdet_inv, one_mul]
/-- Over $\mathbb{Z}/p\mathbb{Z}$, Fermat's little theorem collapses `verschiebungConj` to
`linearConj` because $g^{(p)} = g$. -/
theorem verschiebungConj_zmod_eq_linearConj (p : ℕ) [Fact p.Prime] {n : Type*}
    [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n (ZMod p)) (A : Matrix n n (ZMod p)) :
    verschiebungConj p g A = linearConj g A := by
  rw [verschiebungConj, frobMatrix_zmod_eq_self, linearConj]
/-- Concrete $2 \times 2$ ordinary Hasse--Witt witness over $\mathbb{Z}/3\mathbb{Z}$ with
determinant $2 \in (\mathbb{Z}/3\mathbb{Z})^\times$. -/
def zmod3OrdinaryWitness : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of ![![1, 1], ![0, 2]]
/-- Concrete upper-triangular unipotent gauge transformation in
$\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$. -/
def zmod3UnipotentGL : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  val := Matrix.of ![![1, 2], ![0, 1]]
  inv := Matrix.of ![![1, 1], ![0, 1]]
  val_inv := by decide
  inv_val := by decide
/-- Verification of determinant, unit ordinariness, non-trivial gauge orbit, and $2$-step
Hasse--Witt iterate on `zmod3OrdinaryWitness`. -/
theorem zmod3OrdinaryWitness_properties : zmod3OrdinaryWitness.det = 2 ∧
      IsUnit zmod3OrdinaryWitness.det ∧
      verschiebungConj 3 zmod3UnipotentGL zmod3OrdinaryWitness ≠ zmod3OrdinaryWitness ∧
      (verschiebungConj 3 zmod3UnipotentGL zmod3OrdinaryWitness).det = 2 ∧
      (iterHasseMatrix 3 2 zmod3OrdinaryWitness).det = 1 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · exact ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  · rw [verschiebungConj_det]
    decide
  · rw [iterHasseMatrix_det]
    decide
/-- Concrete $2 \times 2$ corank-$1$ (almost-ordinary) Hasse--Witt witness over
$\mathbb{Z}/5\mathbb{Z}$ of rank $1$ and determinant $0$. -/
def zmod5RankOneWitness : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of ![![2, 1], ![4, 2]]
/-- Non-unipotent gauge element in $\mathrm{GL}_2(\mathbb{Z}/5\mathbb{Z})$ of determinant
$6 \equiv 1 \pmod 5$. -/
def zmod5GaugeGL : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) where
  val := Matrix.of ![![2, 1], ![0, 3]]
  inv := Matrix.of ![![3, 4], ![0, 2]]
  val_inv := by decide
  inv_val := by decide
/-- Verification that `zmod5RankOneWitness` is non-ordinary ($\det = 0$, all $2 \times 2$ minors
vanish) while having non-vanishing $1 \times 1$ minor, preserved under `zmod5GaugeGL`. -/
theorem zmod5RankOneWitness_properties : zmod5RankOneWitness.det = 0 ∧
      ¬ IsUnit zmod5RankOneWitness.det ∧ zmod5RankOneWitness 0 0 ≠ 0 ∧
      (∀ f g : Fin 2 ↪ Fin 2,
        ((verschiebungConj 5 zmod5GaugeGL zmod5RankOneWitness).submatrix f g).det = 0) ∧
      ∃ f g : Fin 1 ↪ Fin 2,
        ((verschiebungConj 5 zmod5GaugeGL zmod5RankOneWitness).submatrix f g).det ≠ 0 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro hu
    have hz : zmod5RankOneWitness.det = 0 := by decide
    exact (hz ▸ hu).ne_zero rfl
  · rw [verschiebungConj_submatrix_det_eq_zero_iff]
    refine (forall_submatrix_det_eq_zero_iff_embedding zmod5RankOneWitness).mp ?_
    decide
  · refine ⟨⟨fun _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩,
      ⟨fun _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩, ?_⟩
    decide

private theorem charP_quadraticAlgebra_of_charP {p : ℕ} {R : Type*} [CommRing R] [CharP R p]
    (a b : R) : CharP (QuadraticAlgebra R a b) p := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : QuadraticAlgebra R a b) = QuadraticAlgebra.C (n : R) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih, Nat.cast_succ]
      ext
      · rfl
      · exact add_zero 0
  rw [hcast, QuadraticAlgebra.C_eq_zero_iff]
  exact CharP.cast_eq_zero_iff R p n
/-- Quadratic extension ring $\mathbb{F}_9 := (\mathbb{Z}/3\mathbb{Z})[\omega]/(\omega^2 - 2)$
realized via `QuadraticAlgebra (ZMod 3) 2 0`. -/
abbrev Fq9Carrier : Type :=
  QuadraticAlgebra (ZMod 3) 2 0

local instance instCharPFq9Carrier : CharP Fq9Carrier 3 :=
  charP_quadraticAlgebra_of_charP 2 0
/-- Unit $u = 1 + \omega \in \mathbb{F}_9^\times$ with inverse $2 + \omega$ and non-trivial
weight-$2$ factor $u^{3 - 1} = u^2 = 2\omega \ne 1$. -/
def fq9NonTrivialWeightUnit : Fq9Carrierˣ where
  val := ⟨1, 1⟩
  inv := ⟨2, 1⟩
  val_inv := by
    ext
    · decide
    · decide
  inv_val := by
    ext
    · decide
    · decide
/-- Scalar gauge element $\mathrm{diag}(1 + \omega) \in \mathrm{GL}_1(\mathbb{F}_9)$. -/
def fq9ScalarGL : Matrix.GeneralLinearGroup (Fin 1) Fq9Carrier :=
  Matrix.GeneralLinearGroup.scalar (Fin 1) fq9NonTrivialWeightUnit
/-- **Sharpness Theorem 1 (Weight $(p - 1) \ne 0$ vs Linear Weight $0$ over $\mathbb{F}_9$)**:
for $A = I_1 \in M_1(\mathbb{F}_9)$ and $g = (1 + \omega) \in \mathrm{GL}_1(\mathbb{F}_9)$,
linear conjugation leaves the determinant invariant ($\det(g A g^{-1}) = 1 = \det A$), whereas
Frobenius-semilinear Verschiebung conjugation scales the determinant by $(1 + \omega)^2 = 2\omega
\ne 1$, proving $\det(g \cdot_V A) \ne \det(g A g^{-1})$. -/
theorem fq9_verschiebungConj_det_ne_linearConj_det :
    (linearConj fq9ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq9Carrier)).det = 1 ∧
      (verschiebungConj 3 fq9ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq9Carrier)).det = ⟨0, 2⟩ ∧
      (verschiebungConj 3 fq9ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq9Carrier)).det ≠
        (linearConj fq9ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq9Carrier)).det := by
  have hlin : (linearConj fq9ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq9Carrier)).det = 1 := by
    rw [linearConj_det, Matrix.det_one]
  have hvers :
      (verschiebungConj 3 fq9ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq9Carrier)).det = ⟨0, 2⟩ := by
    rw [verschiebungConj_det, Matrix.det_one, mul_one]
    have hdet : fq9ScalarGL.val.det = (⟨1, 1⟩ : Fq9Carrier) := by
      simp [fq9ScalarGL, fq9NonTrivialWeightUnit]
    rw [hdet]
    ext
    · decide
    · decide
  refine ⟨hlin, hvers, ?_⟩
  rw [hvers, hlin]
  intro heq
  have him : (⟨0, 2⟩ : Fq9Carrier).im = (1 : Fq9Carrier).im := congrArg QuadraticAlgebra.im heq
  exact absurd him (by decide)
/-- Dual-number ring $(\mathbb{Z}/3\mathbb{Z})[\varepsilon]/(\varepsilon^2)$ realized via
`QuadraticAlgebra (ZMod 3) 0 0`. -/
abbrev DualZMod3Carrier : Type :=
  QuadraticAlgebra (ZMod 3) 0 0

local instance instCharPDualZMod3Carrier : CharP DualZMod3Carrier 3 :=
  charP_quadraticAlgebra_of_charP 0 0
/-- Infinitesimal rank-$1$ matrix $A_\varepsilon = \mathrm{diag}(\varepsilon, 1)$ over
$(\mathbb{Z}/3\mathbb{Z})[\varepsilon]/(\varepsilon^2)$. -/
def dualZMod3NilpotentMatrix : Matrix (Fin 2) (Fin 2) DualZMod3Carrier :=
  Matrix.of ![![⟨0, 1⟩, 0], ![0, 1]]
/-- **Sharpness Theorem 2 (Necessity of `IsReduced R` for `frobMatrix_det_eq_zero_iff`)**:
over the non-reduced Artinian ring $(\mathbb{Z}/3\mathbb{Z})[\varepsilon]/(\varepsilon^2)$,
$A_\varepsilon = \mathrm{diag}(\varepsilon, 1)$ satisfies $\det(A_\varepsilon) = \varepsilon \ne 0$
yet $\det(A_\varepsilon^{(3)}) = \varepsilon^3 = 0$, whereas `verschiebungConj` still preserves
$\det \ne 0$ unconditionally without `IsReduced`. -/
theorem dualZMod3_frobMatrix_det_zero_of_det_ne_zero : ¬ IsReduced DualZMod3Carrier ∧
      dualZMod3NilpotentMatrix.det ≠ 0 ∧ (frobMatrix 3 dualZMod3NilpotentMatrix).det = 0 ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 2) DualZMod3Carrier,
        (verschiebungConj 3 g dualZMod3NilpotentMatrix).det ≠ 0 := by
  have hcalc : dualZMod3NilpotentMatrix.det = (⟨0, 1⟩ : DualZMod3Carrier) := by
    rw [dualZMod3NilpotentMatrix, Matrix.det_fin_two_of]
    ext
    · decide
    · decide
  have hdet_ne : dualZMod3NilpotentMatrix.det ≠ 0 := by
    rw [hcalc]
    intro hz
    have him : (⟨0, 1⟩ : DualZMod3Carrier).im = (0 : DualZMod3Carrier).im :=
      congrArg QuadraticAlgebra.im hz
    exact absurd him (by decide)
  refine ⟨?_, hdet_ne, ?_, ?_⟩
  · intro hred
    have hnil : IsNilpotent (⟨0, 1⟩ : DualZMod3Carrier) := ⟨2, by
      ext
      · decide
      · decide⟩
    have hzero : (⟨0, 1⟩ : DualZMod3Carrier) = 0 := hnil.eq_zero
    have him : (⟨0, 1⟩ : DualZMod3Carrier).im = (0 : DualZMod3Carrier).im :=
      congrArg QuadraticAlgebra.im hzero
    exact absurd him (by decide)
  · rw [det_frobMatrix, hcalc]
    ext
    · decide
    · decide
  · intro g hg
    exact hdet_ne ((verschiebungConj_det_eq_zero_iff 3 g dualZMod3NilpotentMatrix).mp hg)

end ConcreteWitnesses

end NumberTheory.UnitaryShimura.VerschiebungRankLocus
