module

public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.LegendreWitness
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.SemilinearMatrix
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Frobenius-Semilinear Verschiebung Operator, Kernel Rank, and Supersingular Stratification

Operator-theoretic foundations of the Frobenius-semilinear Hasse--Witt / Verschiebung endomorphism,
its kernel and rank invariants ($p$-rank and $a$-number), and the strict stratification separating
the ordinary, non-ordinary positive-$p$-rank, non-superspecial supersingular, and superspecial loci
in prime characteristic $p$ (Igusa 1958, *Proc. Nat. Acad. Sci. U.S.A.* 44, Katz 1973, Springer LNM
350, Goldring--Koskivirta 2019, *Invent. Math.* 217):

1. **Bundled Frobenius-semilinear Verschiebung operator and $m$-fold iterates**
   (`verschiebungAddHom`, `iterVerschiebungAddHom`, `verschiebungLinearMapZMod`):
   genuine additive homomorphism $V_A \colon R^n \to+ R^m$ sending
   $v \mapsto \bigl(\sum_j A_{i,j} v_j^p\bigr)_i$ over any characteristic-$p$ commutative ring $R$,
   $p$-semilinear scalar law $V_A(c \cdot v) = c^p \cdot V_A(v)$, faithful coordinate recovery on
   standard basis vectors, and exact $m$-fold composition formula
   $(V_A^{\circ m}(v))_i = \sum_j (A^{[m]})_{i,j} v_j^{p^m}$ matching `iterHasseMatrix p m A`.
2. **Reducedness, kernel vanishing, injectivity, and finite-field automorphism dichotomy**
   (`frobenius_pow_eq_zero_iff`, `injective_verschiebungAddHom_of_isUnit_det`,
   `injective_verschiebungAddHom_iff_det_ne_zero`, `bijective_verschiebungAddHom_iff_det_ne_zero`,
   `forall_extension_injective_verschiebungAddHom_iff_det_ne_zero`):
   over reduced characteristic-$p$ rings $x^p = 0 \iff x = 0$, yielding injectivity of $V_A$ when
   $\det A \in R^\times$, over any perfect field $K$ of characteristic $p$ (and in particular over
   any finite field, where $V_A$ is an additive automorphism iff $A$ is ordinary),
   $\mathrm{Injective}(V_A) \iff \det A \ne 0$, while over an arbitrary field $K$ of characteristic
   $p$ geometric injectivity on `PerfectClosure K p` (or all field extensions $L / K$) is equivalent
   to $\det A \ne 0$.
3. **Gauge invariance of the Verschiebung kernel and matrix rank ($p$-rank step)**
   (`verschiebungGaugeVecEquiv`, `verschiebungAddHom_verschiebungConj_eq_zero_iff`,
   `verschiebungKerEquiv`, `frobeniusKerEquiv`, `rank_verschiebungConj`,
   `rank_eq_card_iff_det_ne_zero`):
   explicit additive isomorphism of kernels under $\mathrm{GL}_n$ Verschiebung and Frobenius
   base-change, unconditional equality $\mathrm{rank}(g \cdot_V A) = \mathrm{rank}(A)$ over any
   characteristic-$p$ commutative ring, and full-rank ordinariness criterion
   $\mathrm{rank}(g \cdot_V A) = |n| \iff \det A \ne 0$ over any characteristic-$p$ field.
4. **Hasse--Witt nilpotence (formal supersingular locus) and sharpness witnesses**
   (`IsHasseNilpotent`, `not_isUnit_det_of_isHasseNilpotent`,
   `isHasseNilpotent_fin_one_iff_not_isUnit_det`, `not_isHasseNilpotent_almostOrd`,
   `nilpotentJordanTwo`, `isHasseNilpotent_nilpotentJordanTwo`, `dualNumber_eps_pow_prime`,
   `dualNumber_not_injective_verschiebung`):
   equivalence between matrix Hasse--Witt nilpotence ($\exists m \ge 1, A^{[m]} = 0$) and operator
   nilpotence ($\exists m \ge 1, V_A^{\circ m} = 0$), ascending iterated kernel filtration,
   non-invertibility of $\det A$ on the supersingular locus, exact $1 \times 1$ domain converse,
   strict rank-$2$ separation between almost-ordinary $\mathrm{diag}(1, 0)$, nilpotent Jordan block
   $\bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$, and superspecial $0$, plus
   sharpness of `[IsReduced R]` on `DualNumber (ZMod p)`.
5. **Legendre elliptic and product-surface Verschiebung operator instantiations**
   (`bijective_verschiebung_legendre_iff`,
   `isHasseNilpotent_legendreHasseMatrix_iff`, `isHasseNilpotent_legendreProductMatrix_iff`,
   `legendreSeven_verschiebungOperator_strata`):
   operator-level ordinariness and supersingular nilpotence criteria for Legendre curves and PEL
   product surfaces, with explicit characteristic-$3$, $5$, and $7$ witnesses.

## Main declarations

* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungAddHom`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungAddHom_smul`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.iterVerschiebungAddHom`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.iterVerschiebungAddHom_apply`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.frobenius_pow_eq_zero_iff`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.injective_verschiebungAddHom_iff_det_ne_zero`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.bijective_verschiebungAddHom_iff_det_ne_zero`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.injective_verschiebung_perfectClosure_iff`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungKerEquiv`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.frobeniusKerEquiv`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.rank_verschiebungConj`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.rank_eq_card_iff_det_ne_zero`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.IsHasseNilpotent`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isHasseNilpotent_fin_one_iff_not_isUnit_det`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.not_isHasseNilpotent_almostOrd`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isHasseNilpotent_nilpotentJordanTwo`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.dualNumber_not_injective_verschiebung`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.bijective_verschiebung_legendre_iff`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isHasseNilpotent_legendreProductMatrix_iff`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.legendreSeven_verschiebungOperator_strata`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.VerschiebungRankLocus

open Finset Matrix

universe u

/-! ### Part 1: Bundled Frobenius-Semilinear Verschiebung Operator and Iterated Operators -/

section VerschiebungOperator

/-- Bundled additive Frobenius-semilinear Hasse--Witt / Verschiebung operator
$V_A \colon R^n \to+ R^m$ sending $v \mapsto \bigl(\sum_{j \in n} A_{i,j} v_j^p\bigr)_{i \in m}$
over a commutative ring $R$ of prime characteristic $p$. -/
def verschiebungAddHom (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) : (n → R) →+ (m → R) where
  toFun v i := ∑ j : n, A i j * (v j) ^ p
  map_zero' := by
    funext i
    simp only [Pi.zero_apply, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero,
      Finset.sum_const_zero]
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (v j + w j) ^ p = (v j) ^ p + (w j) ^ p :=
      map_add (frobenius R p) (v j) (w j)
    rw [hpow, mul_add]

/-- Coordinate evaluation formula for `verschiebungAddHom p A`. -/
@[scoped simp] theorem verschiebungAddHom_apply (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (v : n → R) (i : m) :
    verschiebungAddHom p A v i = ∑ j : n, A i j * (v j) ^ p := rfl

/-- Vector-level agreement between `verschiebungAddHom p A` and `semilinearEval p A`. -/
theorem verschiebungAddHom_eq_semilinearEval (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (v : n → R) :
    verschiebungAddHom p A v = semilinearEval p A v := rfl

/-- Matrix-vector product representation $V_A(v) = A \cdot v^{(p)}$ of `verschiebungAddHom`. -/
theorem verschiebungAddHom_eq_mulVec (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (v : n → R) :
    verschiebungAddHom p A v = A.mulVec (fun j ↦ (v j) ^ p) := rfl

/-- Explicit `frobenius R p` form of `verschiebungAddHom_eq_mulVec`. -/
theorem verschiebungAddHom_eq_mulVec_frobenius (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (v : n → R) :
    verschiebungAddHom p A v = A.mulVec (fun j ↦ frobenius R p (v j)) := rfl

/-- **$p$-Semilinear Scaling Law**: $V_A(c \cdot v) = c^p \cdot V_A(v)$ for all $c \in R$ and
$v \in R^n$. -/
theorem verschiebungAddHom_smul (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (c : R) (v : n → R) :
    verschiebungAddHom p A (c • v) = (c ^ p) • verschiebungAddHom p A v := by
  funext i
  simp only [verschiebungAddHom_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `frobenius R p`-form of the $p$-semilinear scaling law for `verschiebungAddHom`. -/
theorem verschiebungAddHom_smul_frobenius (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (c : R) (v : n → R) :
    verschiebungAddHom p A (c • v) = frobenius R p c • verschiebungAddHom p A v :=
  verschiebungAddHom_smul p A c v

/-- The zero matrix induces the zero Verschiebung operator. -/
@[scoped simp] theorem verschiebungAddHom_zero_matrix (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] :
    verschiebungAddHom p (0 : Matrix m n R) = 0 := by
  refine AddMonoidHom.ext fun v ↦ funext fun i ↦ ?_
  simp

/-- Addition of matrices corresponds to pointwise addition of Verschiebung operators. -/
theorem verschiebungAddHom_add_matrix (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix m n R) :
    verschiebungAddHom p (A + B) = verschiebungAddHom p A + verschiebungAddHom p B := by
  refine AddMonoidHom.ext fun v ↦ funext fun i ↦ ?_
  simp only [verschiebungAddHom_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
    AddMonoidHom.add_apply, Pi.add_apply]

/-- Negation of matrices corresponds to negation of Verschiebung operators. -/
theorem verschiebungAddHom_neg_matrix (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) :
    verschiebungAddHom p (-A) = -verschiebungAddHom p A := by
  refine AddMonoidHom.ext fun v ↦ funext fun i ↦ ?_
  simp only [verschiebungAddHom_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
    AddMonoidHom.neg_apply, Pi.neg_apply]

/-- Subtraction of matrices corresponds to subtraction of Verschiebung operators. -/
theorem verschiebungAddHom_sub_matrix (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix m n R) :
    verschiebungAddHom p (A - B) = verschiebungAddHom p A - verschiebungAddHom p B := by
  rw [sub_eq_add_neg, verschiebungAddHom_add_matrix, verschiebungAddHom_neg_matrix, sub_eq_add_neg]

/-- Left scalar multiplication on the matrix scales the output of `verschiebungAddHom` linearly. -/
theorem verschiebungAddHom_smul_matrix (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (c : R) (A : Matrix m n R) (v : n → R) :
    verschiebungAddHom p (c • A) v = c • verschiebungAddHom p A v := by
  funext i
  simp only [verschiebungAddHom_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum, Pi.smul_apply]

/-- At the identity matrix $I_n$ (Tate multiplicative model), `verschiebungAddHom` acts as the
coordinatewise $p$-th power Frobenius map. -/
@[scoped simp]
theorem verschiebungAddHom_one_matrix (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (v : n → R) :
    verschiebungAddHom p (1 : Matrix n n R) v = fun i ↦ (v i) ^ p := by
  rw [verschiebungAddHom_eq_mulVec, Matrix.one_mulVec]

/-- Action of `verschiebungAddHom` on a diagonal matrix $\mathrm{diag}(d)$. -/
theorem verschiebungAddHom_diagonal (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (d : n → R) (v : n → R) (i : n) :
    verschiebungAddHom p (Matrix.diagonal d) v i = d i * (v i) ^ p := by
  rw [verschiebungAddHom_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne _ hji.symm, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Evaluating `verschiebungAddHom p A` on a scaled standard basis vector `Pi.single j c` extracts
$A_{i,j} c^p$. -/
theorem verschiebungAddHom_single (p : ℕ) {m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix m n R) (j : n) (c : R) (i : m) :
    verschiebungAddHom p A (Pi.single j c) i = A i j * c ^ p := by
  rw [verschiebungAddHom_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Faithful matrix representation: two matrices induce the same `verschiebungAddHom` operator
if and only if they are equal. -/
theorem verschiebungAddHom_inj_matrix (p : ℕ) {m n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix m n R) :
    verschiebungAddHom p A = verschiebungAddHom p B ↔ A = B := by
  classical
  constructor
  · intro h
    ext i j
    have hij := congrFun (DFunLike.congr_fun h (Pi.single j 1)) i
    rw [verschiebungAddHom_single, verschiebungAddHom_single, one_pow, mul_one, mul_one] at hij
    exact hij
  · rintro rfl
    rfl

/-- Naturality of `verschiebungAddHom` under characteristic-$p$ ring homomorphisms
$\varphi \colon R \to+* S$. -/
theorem map_verschiebungAddHom (p : ℕ) {m n R S : Type*} [Fintype n]
    [CommRing R] [CharP R p] [CommRing S] [CharP S p] [Fact p.Prime]
    (φ : R →+* S) (A : Matrix m n R) (v : n → R) (i : m) :
    φ (verschiebungAddHom p A v i) =
      verschiebungAddHom p (A.map φ) (fun j ↦ φ (v j)) i := by
  simp only [verschiebungAddHom_apply, map_sum, map_mul, map_pow, Matrix.map_apply]

/-- Composing two Verschiebung operators $V_A \circ V_B$ corresponds to `semilinearMul p A B`
applied to the $p^2$-th power vector. -/
theorem verschiebungAddHom_comp_apply (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A B : Matrix n n R) (v : n → R) (i : n) :
    verschiebungAddHom p A (verschiebungAddHom p B v) i =
      ∑ j : n, semilinearMul p A B i j * (v j) ^ (p ^ 2) := by
  have hcomp := congrFun (semilinearEval_comp p A B v) i
  rw [← verschiebungAddHom_eq_semilinearEval, ← verschiebungAddHom_eq_semilinearEval] at hcomp
  rw [hcomp]
  simp only [Matrix.mulVec, dotProduct, iterateFrobenius_def]

/-- Over $\mathbb{Z}/p\mathbb{Z}$, Fermat's little theorem collapses `verschiebungAddHom` to
ordinary linear matrix-vector multiplication `A.mulVec`. -/
theorem verschiebungAddHom_zmod_eq_mulVec (p : ℕ) [Fact p.Prime] {m n : Type*} [Fintype n]
    (A : Matrix m n (ZMod p)) (v : n → ZMod p) :
    verschiebungAddHom p A v = A.mulVec v := by
  funext i
  simp only [verschiebungAddHom_apply, ZMod.pow_card, Matrix.mulVec, dotProduct]

/-- Bundled $(\mathbb{Z}/p\mathbb{Z})$-linear Verschiebung operator over the prime field
$\mathbb{Z}/p\mathbb{Z}$. -/
def verschiebungLinearMapZMod (p : ℕ) [Fact p.Prime] {m n : Type*} [Fintype n]
    (A : Matrix m n (ZMod p)) : (n → ZMod p) →ₗ[ZMod p] (m → ZMod p) where
  toFun := verschiebungAddHom p A
  map_add' := (verschiebungAddHom p A).map_add
  map_smul' c v := by
    rw [verschiebungAddHom_smul, ZMod.pow_card, RingHom.id_apply]

@[scoped simp]
theorem verschiebungLinearMapZMod_apply (p : ℕ) [Fact p.Prime] {m n : Type*} [Fintype n]
    (A : Matrix m n (ZMod p)) (v : n → ZMod p) :
    verschiebungLinearMapZMod p A v = verschiebungAddHom p A v := rfl

/-- The $m$-fold iterated Verschiebung additive endomorphism $V_A^{\circ m} \colon R^n \to+ R^n$,
defined recursively by $V_A^{\circ 0} = \mathrm{id}$ and
$V_A^{\circ (m + 1)} = V_A \circ V_A^{\circ m}$. -/
def iterVerschiebungAddHom (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] : ℕ → Matrix n n R → ((n → R) →+ (n → R))
  | 0, _ => AddMonoidHom.id (n → R)
  | m + 1, A => (verschiebungAddHom p A).comp (iterVerschiebungAddHom p m A)

@[scoped simp] theorem iterVerschiebungAddHom_zero (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    iterVerschiebungAddHom p 0 A = AddMonoidHom.id (n → R) := rfl

theorem iterVerschiebungAddHom_succ (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    iterVerschiebungAddHom p (m + 1) A =
      (verschiebungAddHom p A).comp (iterVerschiebungAddHom p m A) := rfl

@[scoped simp] theorem iterVerschiebungAddHom_one (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    iterVerschiebungAddHom p 1 A = verschiebungAddHom p A :=
  AddMonoidHom.comp_id (verschiebungAddHom p A)

/-- Addition of iteration exponents composes `iterVerschiebungAddHom`. -/
theorem iterVerschiebungAddHom_add_steps (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (a b : ℕ) (A : Matrix n n R) :
    iterVerschiebungAddHom p (a + b) A =
      (iterVerschiebungAddHom p a A).comp (iterVerschiebungAddHom p b A) := by
  induction a with
  | zero =>
    rw [zero_add, iterVerschiebungAddHom_zero, AddMonoidHom.id_comp]
  | succ a ih =>
    rw [Nat.succ_add, iterVerschiebungAddHom_succ, ih, iterVerschiebungAddHom_succ,
      AddMonoidHom.comp_assoc]

/-- Right-hand step recursion $V_A^{\circ (m + 1)} = V_A^{\circ m} \circ V_A$. -/
theorem iterVerschiebungAddHom_succ_right (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    iterVerschiebungAddHom p (m + 1) A =
      (iterVerschiebungAddHom p m A).comp (verschiebungAddHom p A) := by
  rw [iterVerschiebungAddHom_add_steps, iterVerschiebungAddHom_one]

/-- **Exact Matrix Formula for the $m$-Fold Iterated Verschiebung Operator**:
for every $m \in \mathbb{N}$, $A \in M_n(R)$, and $v \in R^n$,
$(V_A^{\circ m}(v))_i = \sum_{j \in n} (A^{[m]})_{i,j} v_j^{p^m}$. -/
theorem iterVerschiebungAddHom_apply (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) (v : n → R) (i : n) :
    iterVerschiebungAddHom p m A v i =
      ∑ j : n, iterHasseMatrix p m A i j * (v j) ^ (p ^ m) := by
  induction m generalizing i with
  | zero =>
    simp only [iterVerschiebungAddHom_zero, AddMonoidHom.id_apply, iterHasseMatrix_zero,
      pow_zero, pow_one]
    exact (congrFun (Matrix.one_mulVec v) i).symm
  | succ m ih =>
    rw [iterVerschiebungAddHom_succ, AddMonoidHom.comp_apply, verschiebungAddHom_apply]
    have hstep : ∀ k : n, (iterVerschiebungAddHom p m A v k) ^ p =
        ∑ j : n, frobMatrix p (iterHasseMatrix p m A) k j * (v j) ^ (p ^ (m + 1)) := by
      intro k
      rw [ih k]
      change frobenius R p (∑ j : n, iterHasseMatrix p m A k j * (v j) ^ (p ^ m)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← frobMatrix_apply, frobenius_def, ← pow_mul, ← pow_succ]
    simp only [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterHasseMatrix_succ, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Vector-level matrix multiplication form of `iterVerschiebungAddHom_apply`. -/
theorem iterVerschiebungAddHom_eq_mulVec (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) (v : n → R) :
    iterVerschiebungAddHom p m A v =
      (iterHasseMatrix p m A).mulVec (fun j ↦ (v j) ^ (p ^ m)) := by
  funext i
  exact iterVerschiebungAddHom_apply p m A v i

/-- Iterated $p^m$-semilinear scaling law:
$V_A^{\circ m}(c \cdot v) = c^{p^m} \cdot V_A^{\circ m}(v)$. -/
theorem iterVerschiebungAddHom_smul (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) (c : R) (v : n → R) :
    iterVerschiebungAddHom p m A (c • v) = (c ^ (p ^ m)) • iterVerschiebungAddHom p m A v := by
  classical
  funext i
  simp only [iterVerschiebungAddHom_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Evaluating `iterVerschiebungAddHom p m A` on `Pi.single j c` recovers
$(A^{[m]})_{i,j} c^{p^m}$. -/
theorem iterVerschiebungAddHom_single (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (m : ℕ) (A : Matrix n n R) (j : n) (c : R) (i : n) :
    iterVerschiebungAddHom p m A (Pi.single j c) i =
      iterHasseMatrix p m A i j * c ^ (p ^ m) := by
  have hpm : p ^ m ≠ 0 := (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  rw [iterVerschiebungAddHom_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj, zero_pow hpm, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

end VerschiebungOperator

/-! ### Part 2: Reducedness, Kernel Vanishing, Injectivity, and Finite-Field Automorphisms -/

section KernelAndBijectivity

/-- Over any reduced commutative ring $R$ and prime $p$, $x^p = 0 \iff x = 0$. -/
theorem frobenius_pow_eq_zero_iff (p : ℕ) {R : Type*}
    [CommRing R] [IsReduced R] [Fact p.Prime] (x : R) :
    x ^ p = 0 ↔ x = 0 :=
  pow_eq_zero_iff (Fact.out : p.Prime).ne_zero

/-- Coordinatewise $p$-th power vector vanishing over any reduced commutative ring. -/
theorem frobenius_vec_eq_zero_iff (p : ℕ) {n R : Type*}
    [CommRing R] [IsReduced R] [Fact p.Prime] (v : n → R) :
    (fun j ↦ (v j) ^ p) = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext j
    exact (frobenius_pow_eq_zero_iff p (v j)).mp (congrFun h j)
  · rintro rfl
    funext j
    exact zero_pow (Fact.out : p.Prime).ne_zero

/-- Over a reduced characteristic-$p$ commutative ring, if $\det A \in R^\times$ (ordinariness),
then `verschiebungAddHom p A` has trivial kernel ($V_A(v) = 0 \iff v = 0$). -/
theorem verschiebungAddHom_eq_zero_iff_of_isUnit_det (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [IsReduced R] [Fact p.Prime]
    {A : Matrix n n R} (hA : IsUnit A.det) (v : n → R) :
    verschiebungAddHom p A v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hmul : A.mulVec (fun j ↦ (v j) ^ p) = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      exact hv
    have hvp : (fun j ↦ (v j) ^ p) = 0 := Matrix.mulVec_injective_of_isUnit hu hmul
    exact (frobenius_vec_eq_zero_iff p v).mp hvp
  · rintro rfl
    exact map_zero (verschiebungAddHom p A)

/-- Over any reduced characteristic-$p$ commutative ring, invertibility of $\det A$ implies
injectivity of the additive Verschiebung operator `verschiebungAddHom p A`. -/
theorem injective_verschiebungAddHom_of_isUnit_det (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [IsReduced R] [Fact p.Prime]
    {A : Matrix n n R} (hA : IsUnit A.det) :
    Function.Injective (verschiebungAddHom p A) := by
  rw [injective_iff_map_eq_zero]
  exact fun v hv ↦ (verschiebungAddHom_eq_zero_iff_of_isUnit_det p hA v).mp hv

/-- Over any field $K$ of characteristic $p$ (even imperfect), $A.\det \ne 0$ implies injectivity
of `verschiebungAddHom p A`. -/
theorem injective_verschiebungAddHom_of_det_ne_zero (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [Fact p.Prime]
    {A : Matrix n n K} (hA : A.det ≠ 0) :
    Function.Injective (verschiebungAddHom p A) :=
  injective_verschiebungAddHom_of_isUnit_det p (Ne.isUnit hA)

/-- Whenever `frobenius K p` is surjective on a characteristic-$p$ field $K$, injectivity of
`verschiebungAddHom p A` is equivalent to `A.det ≠ 0`. -/
theorem injective_verschiebungAddHom_iff_det_ne_zero_of_surjective (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [Fact p.Prime]
    (hfrob : Function.Surjective (frobenius K p)) (A : Matrix n n K) :
    Function.Injective (verschiebungAddHom p A) ↔ A.det ≠ 0 := by
  constructor
  · intro hinj hdet
    obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    choose v hv using fun j : n ↦ hfrob (w j)
    have hv_eq : (fun j ↦ (v j) ^ p) = w := funext fun j ↦ hv j
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hw_ne
      rw [← hv_eq, hv0]
      funext j
      exact zero_pow (Fact.out : p.Prime).ne_zero
    have hmap0 : verschiebungAddHom p A v = verschiebungAddHom p A 0 := by
      rw [map_zero, verschiebungAddHom_eq_mulVec, hv_eq, hw_zero]
    exact hv_ne (hinj hmap0)
  · exact injective_verschiebungAddHom_of_det_ne_zero p

/-- **Exact Verschiebung Kernel / Injectivity Criterion over a Perfect Field**:
over any perfect field $K$ of prime characteristic $p$ (including every finite field and every
algebraically closed field), `verschiebungAddHom p A` is injective if and only if $\det A \ne 0$. -/
theorem injective_verschiebungAddHom_iff_det_ne_zero (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [PerfectRing K p] [Fact p.Prime]
    (A : Matrix n n K) :
    Function.Injective (verschiebungAddHom p A) ↔ A.det ≠ 0 :=
  injective_verschiebungAddHom_iff_det_ne_zero_of_surjective p (surjective_frobenius K p) A

/-- Unit-determinant reformulation of `injective_verschiebungAddHom_iff_det_ne_zero`. -/
theorem injective_verschiebungAddHom_iff_isUnit_det (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [PerfectRing K p] [Fact p.Prime]
    (A : Matrix n n K) :
    Function.Injective (verschiebungAddHom p A) ↔ IsUnit A.det := by
  rw [injective_verschiebungAddHom_iff_det_ne_zero, isUnit_iff_ne_zero]

/-- Kernel-triviality reformulation: over a perfect characteristic-$p$ field,
$\ker(V_A) = \{0\}$ (`AddMonoidHom.ker = ⊥`) if and only if $\det A \ne 0$. -/
theorem ker_verschiebungAddHom_eq_bot_iff_det_ne_zero (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [PerfectRing K p] [Fact p.Prime]
    (A : Matrix n n K) :
    (verschiebungAddHom p A).ker = ⊥ ↔ A.det ≠ 0 := by
  rw [AddMonoidHom.ker_eq_bot_iff, injective_verschiebungAddHom_iff_det_ne_zero]

/-- Finite-field specialization without an explicit `[PerfectRing K p]` assumption: over any finite
field $K$ of characteristic $p$, `verschiebungAddHom p A` is injective iff $\det A \ne 0$. -/
theorem injective_verschiebungAddHom_finite_iff_det_ne_zero (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [Finite K] [Fact p.Prime]
    (A : Matrix n n K) :
    Function.Injective (verschiebungAddHom p A) ↔ A.det ≠ 0 :=
  injective_verschiebungAddHom_iff_det_ne_zero p A

/-- Over any perfect characteristic-$p$ commutative ring $R$, $\det A \in R^\times$ implies that
`verschiebungAddHom p A` is bijective (an additive automorphism of $R^n$). -/
theorem bijective_verschiebungAddHom_of_isUnit_det (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [PerfectRing R p] [Fact p.Prime]
    {A : Matrix n n R} (hA : IsUnit A.det) :
    Function.Bijective (verschiebungAddHom p A) := by
  have hred : IsReduced R := ⟨fun x ⟨m, hm⟩ ↦ by
    have hinj := (bijective_iterateFrobenius R p m).1
    have hpow : iterateFrobenius R p m x = iterateFrobenius R p m 0 := by
      rw [iterateFrobenius_def, map_zero]
      calc x ^ p ^ m = x ^ (m + (p ^ m - m)) := by
            rw [Nat.add_sub_cancel' (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le]
        _ = x ^ m * x ^ (p ^ m - m) := pow_add x m _
        _ = 0 := by rw [hm, zero_mul]
    exact hinj hpow⟩
  refine ⟨injective_verschiebungAddHom_of_isUnit_det p hA, fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  let w : n → R := u.inv.mulVec y
  refine ⟨fun j ↦ (frobeniusEquiv R p).symm (w j), ?_⟩
  have hvw : (fun j ↦ ((frobeniusEquiv R p).symm (w j)) ^ p) = w :=
    funext fun j ↦ (frobeniusEquiv R p).apply_symm_apply (w j)
  rw [verschiebungAddHom_eq_mulVec, hvw, ← hu, Matrix.mulVec_mulVec, u.val_inv, Matrix.one_mulVec]

/-- **Perfect-Field Verschiebung Automorphism Theorem**:
over any perfect field $K$ of prime characteristic $p$, `verschiebungAddHom p A` is bijective on
$K^n$ if and only if $\det A \ne 0$. -/
theorem bijective_verschiebungAddHom_iff_det_ne_zero_of_perfect (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [PerfectRing K p] [Fact p.Prime]
    (A : Matrix n n K) :
    Function.Bijective (verschiebungAddHom p A) ↔ A.det ≠ 0 := by
  constructor
  · intro hbij
    exact (injective_verschiebungAddHom_iff_det_ne_zero p A).mp hbij.1
  · intro hdet
    exact bijective_verschiebungAddHom_of_isUnit_det p (Ne.isUnit hdet)

/-- **Finite-Field Ordinary Automorphism Dichotomy** (Katz 1973, LNM 350, \S 2.1):
over any finite field $K$ of characteristic $p$, the Frobenius-semilinear Verschiebung operator
`verschiebungAddHom p A` is bijective on $K^n$ if and only if $A.\det \ne 0$. -/
theorem bijective_verschiebungAddHom_iff_det_ne_zero (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [Finite K] [Fact p.Prime]
    (A : Matrix n n K) :
    Function.Bijective (verschiebungAddHom p A) ↔ A.det ≠ 0 :=
  bijective_verschiebungAddHom_iff_det_ne_zero_of_perfect p A

/-- Bundled additive automorphism $(K^n \simeq+ K^n)$ induced by an ordinary Verschiebung matrix
over a perfect characteristic-$p$ field. -/
noncomputable def verschiebungAddEquivOfDetNeZero (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [PerfectRing K p] [Fact p.Prime]
    (A : Matrix n n K) (hA : A.det ≠ 0) : (n → K) ≃+ (n → K) :=
  AddEquiv.ofBijective (verschiebungAddHom p A)
    ((bijective_verschiebungAddHom_iff_det_ne_zero_of_perfect p A).mpr hA)

@[scoped simp] theorem verschiebungAddEquivOfDetNeZero_apply (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [PerfectRing K p] [Fact p.Prime]
    (A : Matrix n n K) (hA : A.det ≠ 0) (v : n → K) :
    verschiebungAddEquivOfDetNeZero p A hA v = verschiebungAddHom p A v := rfl

/-- **Perfection-Closure Verschiebung Criterion over an Arbitrary Field**:
over *any* (possibly imperfect) field $K$ of prime characteristic $p$, base-changing $A \in M_n(K)$
to `PerfectClosure K p` gives an injective Verschiebung operator if and only if $A.\det \ne 0$. -/
theorem injective_verschiebung_perfectClosure_iff (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [Fact p.Prime]
    (A : Matrix n n K) :
    Function.Injective (verschiebungAddHom p (A.map (PerfectClosure.of K p))) ↔ A.det ≠ 0 := by
  have hdet : (A.map (PerfectClosure.of K p)).det = PerfectClosure.of K p A.det :=
    ((PerfectClosure.of K p).map_det A).symm
  rw [injective_verschiebungAddHom_iff_det_ne_zero, hdet,
    map_ne_zero_iff _ (PerfectClosure.of K p).injective]

/-- **Geometric / Field-Extension Verschiebung Criterion over an Arbitrary Field**:
over *any* (possibly imperfect) field $K$ of prime characteristic $p$, `verschiebungAddHom` is
injective over every characteristic-$p$ field extension $L / K$ if and only if $A.\det \ne 0$. -/
theorem forall_extension_injective_verschiebungAddHom_iff_det_ne_zero (p : ℕ)
    {n : Type*} {K : Type u} [Fintype n] [DecidableEq n] [Field K] [CharP K p] [Fact p.Prime]
    (A : Matrix n n K) :
    (∀ (L : Type u) [Field L] [CharP L p] [Algebra K L],
      Function.Injective (verschiebungAddHom p (A.map (algebraMap K L)))) ↔ A.det ≠ 0 := by
  constructor
  · intro hall
    let _ : Algebra K (PerfectClosure K p) := (PerfectClosure.of K p).toAlgebra
    have halg : algebraMap K (PerfectClosure K p) = PerfectClosure.of K p := rfl
    have hperf := hall (PerfectClosure K p)
    rw [halg] at hperf
    exact (injective_verschiebung_perfectClosure_iff p A).mp hperf
  · intro hdet L _ _ _
    have hdetL : (A.map (algebraMap K L)).det ≠ 0 := by
      have hmap : (A.map (algebraMap K L)).det = algebraMap K L A.det :=
        ((algebraMap K L).map_det A).symm
      rw [hmap]
      exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hdet
    exact injective_verschiebungAddHom_of_det_ne_zero p hdetL

end KernelAndBijectivity

/-! ### Part 3: Gauge Invariance of the Verschiebung Kernel and Matrix Rank ($p$-Rank Step) -/

section GaugeInvarianceAndRank

/-- Over any characteristic-$p$ commutative ring $R$, left multiplication by the Frobenius-twisted
invertible matrix $g^{(p)}$ cancels unconditionally, reducing $\ker(V_{g \cdot_V A})$ to the
twisted equation $(A g^{-1}) v^{(p)} = 0$. -/
theorem verschiebungAddHom_verschiebungConj_eq_zero_iff_mulVec (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) (v : n → R) :
    verschiebungAddHom p (verschiebungConj p g A) v = 0 ↔
      (A * g.inv).mulVec (fun j ↦ (v j) ^ p) = 0 := by
  rw [verschiebungAddHom_eq_mulVec, verschiebungConj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have hmul := congrArg (frobMatrix p g.inv).mulVec h
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← frobMatrix_mul, g.inv_val,
      frobMatrix_one, Matrix.one_mulVec] at hmul
    exact hmul
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- Explicit $R$-linear coordinate automorphism $v \mapsto \varphi_p^{-1}(g^{-1}) \cdot v$ on $R^n$
over a perfect characteristic-$p$ commutative ring, intertwining $\ker(V_{g \cdot_V A})$ with
$\ker(V_A)$. -/
noncomputable def verschiebungGaugeVecEquiv (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [PerfectRing R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) : (n → R) ≃+ (n → R) where
  toFun v := ((frobeniusEquiv R p).symm.toRingHom.mapMatrix g.inv).mulVec v
  invFun w := ((frobeniusEquiv R p).symm.toRingHom.mapMatrix g.val).mulVec w
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← map_mul, g.val_inv, map_one, Matrix.one_mulVec]
  right_inv w := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← map_mul, g.inv_val, map_one, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add _

/-- Coordinatewise $p$-th power of `verschiebungGaugeVecEquiv p g v` equals $g^{-1} \cdot v^{(p)}$.
-/
theorem frobenius_verschiebungGaugeVecEquiv (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [PerfectRing R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (v : n → R) :
    (fun j ↦ (verschiebungGaugeVecEquiv p g v j) ^ p) = g.inv.mulVec (fun j ↦ (v j) ^ p) := by
  funext i
  have hdef : (verschiebungGaugeVecEquiv p g v i) ^ p =
      frobenius R p (∑ j : n, (frobeniusEquiv R p).symm (g.inv i j) * v j) := rfl
  rw [hdef, map_sum]
  simp only [Matrix.mulVec, dotProduct, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcancel : frobenius R p ((frobeniusEquiv R p).symm (g.inv i j)) = g.inv i j :=
    (frobeniusEquiv R p).apply_symm_apply (g.inv i j)
  rw [hcancel, frobenius_def]

/-- Intertwining identity $V_{g \cdot_V A}(v) = g^{(p)} \cdot V_A(\Phi_g(v))$ over any perfect
characteristic-$p$ commutative ring. -/
theorem verschiebungAddHom_verschiebungConj_apply (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [PerfectRing R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) (v : n → R) :
    verschiebungAddHom p (verschiebungConj p g A) v =
      (frobMatrix p g.val).mulVec (verschiebungAddHom p A (verschiebungGaugeVecEquiv p g v)) := by
  rw [verschiebungAddHom_eq_mulVec, verschiebungAddHom_eq_mulVec,
    frobenius_verschiebungGaugeVecEquiv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← verschiebungConj_def]

/-- **Exact Verschiebung Kernel Gauge Transformation Law**:
over any perfect characteristic-$p$ commutative ring (including every finite field and perfect
field), $V_{g \cdot_V A}(v) = 0 \iff V_A(\Phi_g(v)) = 0$. -/
theorem verschiebungAddHom_verschiebungConj_eq_zero_iff (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [PerfectRing R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) (v : n → R) :
    verschiebungAddHom p (verschiebungConj p g A) v = 0 ↔
      verschiebungAddHom p A (verschiebungGaugeVecEquiv p g v) = 0 := by
  rw [verschiebungAddHom_verschiebungConj_eq_zero_iff_mulVec, verschiebungAddHom_eq_mulVec,
    frobenius_verschiebungGaugeVecEquiv, Matrix.mulVec_mulVec]

/-- **Additive Group Isomorphism of Verschiebung Kernels under $\mathrm{GL}_n$ Base-Change**:
$\ker(V_{g \cdot_V A}) \simeq+ \ker(V_A)$ over any perfect characteristic-$p$ commutative ring. -/
noncomputable def verschiebungKerEquiv (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [PerfectRing R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (verschiebungAddHom p (verschiebungConj p g A)).ker ≃+ (verschiebungAddHom p A).ker where
  toFun x := ⟨verschiebungGaugeVecEquiv p g x.1, by
    rw [AddMonoidHom.mem_ker, ← verschiebungAddHom_verschiebungConj_eq_zero_iff]
    exact x.2⟩
  invFun y := ⟨(verschiebungGaugeVecEquiv p g).symm y.1, by
    rw [AddMonoidHom.mem_ker, verschiebungAddHom_verschiebungConj_eq_zero_iff,
      AddEquiv.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext ((verschiebungGaugeVecEquiv p g).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((verschiebungGaugeVecEquiv p g).apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (map_add (verschiebungGaugeVecEquiv p g) x₁.1 x₂.1)

@[scoped simp] theorem verschiebungKerEquiv_coe (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [PerfectRing R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R)
    (x : (verschiebungAddHom p (verschiebungConj p g A)).ker) :
    (verschiebungKerEquiv p g A x : n → R) = verschiebungGaugeVecEquiv p g x.1 := rfl

/-- Unconditional intertwining identity for the dual Frobenius base-change `frobeniusConj` over
*any* characteristic-$p$ commutative ring $R$ (without perfection):
$V_{g \cdot_F B}(v) = g \cdot V_B(g^{-1} v)$. -/
theorem verschiebungAddHom_frobeniusConj_apply (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) (v : n → R) :
    verschiebungAddHom p (frobeniusConj p g B) v =
      g.val.mulVec (verschiebungAddHom p B (g.inv.mulVec v)) := by
  have hfrob_conj : frobeniusConj p g B = g.val * B * frobMatrix p g.inv := by
    have h1 := iterHasseMatrix_frobeniusConj p 1 g B
    simpa [iterHasseMatrix_one, iterFrobMatrix_one] using h1
  have htw : (frobMatrix p g.inv).mulVec (fun j ↦ (v j) ^ p) =
      fun k ↦ (g.inv.mulVec v k) ^ p := by
    funext k
    change ∑ j : n, frobenius R p (g.inv k j) * frobenius R p (v j) =
      frobenius R p (∑ j : n, g.inv k j * v j)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (map_mul (frobenius R p) _ _).symm
  rw [verschiebungAddHom_eq_mulVec, verschiebungAddHom_eq_mulVec, hfrob_conj, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, htw]

/-- Unconditional kernel equivalence under `frobeniusConj` over any characteristic-$p$ commutative
ring $R$: $\ker(V_{g \cdot_F B}) \simeq+ \ker(V_B)$ via $v \mapsto g^{-1} v$. -/
def frobeniusKerEquiv (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) :
    (verschiebungAddHom p (frobeniusConj p g B)).ker ≃+ (verschiebungAddHom p B).ker where
  toFun x := ⟨g.inv.mulVec x.1, by
    rw [AddMonoidHom.mem_ker]
    have hx : g.val.mulVec (verschiebungAddHom p B (g.inv.mulVec x.1)) = 0 := by
      rw [← verschiebungAddHom_frobeniusConj_apply]
      exact x.2
    have hmul := congrArg g.inv.mulVec hx
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec] at hmul
    exact hmul⟩
  invFun y := ⟨g.val.mulVec y.1, by
    rw [AddMonoidHom.mem_ker, verschiebungAddHom_frobeniusConj_apply, Matrix.mulVec_mulVec,
      g.inv_val, Matrix.one_mulVec, y.2, Matrix.mulVec_zero]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]
  map_add' x₁ x₂ := Subtype.ext (Matrix.mulVec_add g.inv x₁.1 x₂.1)

/-- **Gauge Invariance of Verschiebung Matrix Rank ($p$-Rank Step)**:
over *any* commutative ring $R$ of prime characteristic $p$, changing basis by
$g \in \mathrm{GL}_n(R)$ preserves `Matrix.rank` identically:
$\mathrm{rank}(g \cdot_V A) = \mathrm{rank}(A)$. -/
@[scoped simp] theorem rank_verschiebungConj (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (verschiebungConj p g A).rank = A.rank := by
  have hg_val : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  have hg_frob : IsUnit (frobMatrix p g.val).det := (isUnit_frobMatrix_det_iff p g.val).mpr hg_val
  have hg_inv : IsUnit g.inv.det := by
    have h1 : g.inv.det * g.val.det = 1 := by
      rw [← Matrix.det_mul, g.inv_val, Matrix.det_one]
    exact IsUnit.of_mul_eq_one g.val.det h1
  rw [verschiebungConj_def, Matrix.rank_mul_eq_left_of_isUnit_det g.inv _ hg_inv,
    Matrix.rank_mul_eq_right_of_isUnit_det (frobMatrix p g.val) A hg_frob]

/-- Gauge invariance of `Matrix.rank` under the dual Frobenius base-change `frobeniusConj`. -/
@[scoped simp] theorem rank_frobeniusConj (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) :
    (frobeniusConj p g B).rank = B.rank := by
  have hfrob_conj : frobeniusConj p g B = g.val * B * frobMatrix p g.inv := by
    have h1 := iterHasseMatrix_frobeniusConj p 1 g B
    simpa [iterHasseMatrix_one, iterFrobMatrix_one] using h1
  have hg_val : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  have hg_inv : IsUnit g.inv.det := by
    have h1 : g.inv.det * g.val.det = 1 := by
      rw [← Matrix.det_mul, g.inv_val, Matrix.det_one]
    exact IsUnit.of_mul_eq_one g.val.det h1
  have hg_inv_frob : IsUnit (frobMatrix p g.inv).det :=
    (isUnit_frobMatrix_det_iff p g.inv).mpr hg_inv
  rw [hfrob_conj, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hg_inv_frob,
    Matrix.rank_mul_eq_right_of_isUnit_det g.val B hg_val]

/-- Over any field $K$, a square matrix $A \in M_n(K)$ has full rank $|n|$ if and only if
$A.\det \ne 0$. -/
theorem rank_eq_card_iff_det_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  constructor
  · intro hrank hdet
    have hsurj : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
    have hlin_surj : Function.Surjective A.mulVecLin := hsurj
    have hinj : Function.Injective A.mulVec :=
      LinearMap.injective_iff_surjective.mpr hlin_surj
    have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero hdet
  · exact Matrix.rank_of_det_ne_zero

/-- **Full-Rank Ordinariness Invariance under $\mathrm{GL}_n(K)$ Verschiebung Base-Change**:
over any field $K$ of prime characteristic $p$, $\mathrm{rank}(g \cdot_V A) = |n|$ holds if and
only if $A.\det \ne 0$. -/
theorem rank_verschiebungConj_eq_card_iff_det_ne_zero (p : ℕ) {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] [CharP K p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n K) (A : Matrix n n K) :
    (verschiebungConj p g A).rank = Fintype.card n ↔ A.det ≠ 0 := by
  rw [rank_verschiebungConj, rank_eq_card_iff_det_ne_zero]

/-- Standard `Fin r`-indexed specialization: $\mathrm{rank}(g \cdot_V A) = r \iff \det A \ne 0$. -/
theorem rank_verschiebungConj_fin_eq_iff_det_ne_zero (p : ℕ) {r : ℕ} {K : Type*}
    [Field K] [CharP K p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin r) K) (A : Matrix (Fin r) (Fin r) K) :
    (verschiebungConj p g A).rank = r ↔ A.det ≠ 0 := by
  simpa using rank_verschiebungConj_eq_card_iff_det_ne_zero p g A

end GaugeInvarianceAndRank

/-! ### Part 4: Hasse--Witt Nilpotence (Supersingular Locus), Stratification, and Sharpness -/

section HasseNilpotenceAndSharpness

/-- Ascending iterated Verschiebung kernel filtration:
$\ker(V_A^{\circ m}) \subseteq \ker(V_A^{\circ (m + 1)})$ for every $m \in \mathbb{N}$. -/
theorem ker_iterVerschiebungAddHom_le_succ (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (A : Matrix n n R) :
    (iterVerschiebungAddHom p m A).ker ≤ (iterVerschiebungAddHom p (m + 1) A).ker := by
  intro v hv
  rw [AddMonoidHom.mem_ker, iterVerschiebungAddHom_succ, AddMonoidHom.comp_apply, hv, map_zero]

/-- Monotonicity of the ascending Verschiebung kernel filtration: for $m_1 \le m_2$,
$\ker(V_A^{\circ m_1}) \subseteq \ker(V_A^{\circ m_2})$. -/
theorem ker_iterVerschiebungAddHom_mono (p : ℕ) {n R : Type*} [Fintype n]
    [CommRing R] [CharP R p] [Fact p.Prime] {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (A : Matrix n n R) :
    (iterVerschiebungAddHom p m₁ A).ker ≤ (iterVerschiebungAddHom p m₂ A).ker := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  intro v hv
  rw [AddMonoidHom.mem_ker, add_comm m₁ k, iterVerschiebungAddHom_add_steps,
    AddMonoidHom.comp_apply, hv, map_zero]

/-- A characteristic-$p$ square matrix $A \in M_n(R)$ is *Hasse--Witt nilpotent* (formal
supersingularity of the Verschiebung / Hasse--Witt operator) if some positive iterated Hasse--Witt
matrix $A^{[m]}$ ($m \ge 1$) vanishes. -/
def IsHasseNilpotent (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ iterHasseMatrix p m A = 0

/-- Definitional unfolding of `IsHasseNilpotent`. -/
theorem isHasseNilpotent_def (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    IsHasseNilpotent p A ↔ ∃ m : ℕ, 1 ≤ m ∧ iterHasseMatrix p m A = 0 := Iff.rfl

/-- Producer 1: The zero matrix (superspecial locus $A = 0$) is unconditionally Hasse--Witt
nilpotent at step $m = 1$. -/
@[scoped simp] theorem isHasseNilpotent_zero (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] :
    IsHasseNilpotent p (0 : Matrix n n R) :=
  ⟨1, le_rfl, iterHasseMatrix_one p 0⟩

/-- Once `iterHasseMatrix p m A = 0`, all higher iterates `iterHasseMatrix p (m + k) A` vanish. -/
theorem iterHasseMatrix_eq_zero_of_le (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {A : Matrix n n R} {m k : ℕ}
    (hm : iterHasseMatrix p m A = 0) (hmk : m ≤ k) :
    iterHasseMatrix p k A = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [iterHasseMatrix_add, hm, Matrix.zero_mul]

/-- **Operator-Matrix Equivalence for Hasse--Witt Nilpotence**:
$A$ is `IsHasseNilpotent` if and only if some positive iterate $V_A^{\circ m}$ ($m \ge 1$) of the
additive Verschiebung operator `verschiebungAddHom p A` vanishes identically on $R^n$. -/
theorem isHasseNilpotent_iff_exists_iterVerschiebungAddHom_eq_zero (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    IsHasseNilpotent p A ↔ ∃ m : ℕ, 1 ≤ m ∧ iterVerschiebungAddHom p m A = 0 := by
  constructor
  · rintro ⟨m, hm, hzero⟩
    refine ⟨m, hm, AddMonoidHom.ext fun v ↦ funext fun i ↦ ?_⟩
    rw [iterVerschiebungAddHom_apply, hzero]
    simp
  · rintro ⟨m, hm, hzero⟩
    refine ⟨m, hm, ?_⟩
    ext i j
    have hij := congrFun (DFunLike.congr_fun hzero (Pi.single j 1)) i
    simpa [iterVerschiebungAddHom_single] using hij

/-- Kernel-exhaustion reformulation: `IsHasseNilpotent p A` holds iff some positive iterated
Verschiebung kernel `(iterVerschiebungAddHom p m A).ker` ($m \ge 1$) equals the entire space
$\top$. -/
theorem isHasseNilpotent_iff_exists_ker_eq_top (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime] (A : Matrix n n R) :
    IsHasseNilpotent p A ↔ ∃ m : ℕ, 1 ≤ m ∧ (iterVerschiebungAddHom p m A).ker = ⊤ := by
  rw [isHasseNilpotent_iff_exists_iterVerschiebungAddHom_eq_zero]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hz
    rw [hz]
    ext v
    simp
  · intro htop
    refine AddMonoidHom.ext fun v ↦ ?_
    have hv : v ∈ (iterVerschiebungAddHom p m A).ker := by
      rw [htop]
      exact AddSubgroup.mem_top v
    exact hv

/-- Direct-sum characterization: a block-diagonal matrix $\mathrm{diag}(A_1, A_2)$ is Hasse--Witt
nilpotent if and only if both blocks $A_1$ and $A_2$ are Hasse--Witt nilpotent. -/
theorem isHasseNilpotent_fromBlocks_diag_iff (p : ℕ) {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [CommRing R] [CharP R p] [Fact p.Prime]
    (A₁ : Matrix m₁ m₁ R) (A₂ : Matrix m₂ m₂ R) :
    IsHasseNilpotent p (Matrix.fromBlocks A₁ 0 0 A₂) ↔
      IsHasseNilpotent p A₁ ∧ IsHasseNilpotent p A₂ := by
  constructor
  · rintro ⟨m, hm, hzero⟩
    rw [iterHasseMatrix_fromBlocks_diag] at hzero
    exact ⟨⟨m, hm, congrArg Matrix.toBlocks₁₁ hzero⟩, ⟨m, hm, congrArg Matrix.toBlocks₂₂ hzero⟩⟩
  · rintro ⟨⟨m₁_step, hm₁, hz₁⟩, ⟨m₂_step, hm₂, hz₂⟩⟩
    refine ⟨m₁_step + m₂_step, by omega, ?_⟩
    rw [iterHasseMatrix_fromBlocks_diag,
      iterHasseMatrix_eq_zero_of_le p hz₁ (Nat.le_add_right _ _),
      iterHasseMatrix_eq_zero_of_le p hz₂ (Nat.le_add_left _ _)]
    exact Matrix.fromBlocks_zero

/-- Diagonal specialization: $\mathrm{diag}(d)$ is Hasse--Witt nilpotent iff every diagonal entry
$d_i$ is nilpotent in $R$. -/
theorem isHasseNilpotent_diagonal_iff (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (d : n → R) :
    IsHasseNilpotent p (Matrix.diagonal d) ↔ ∀ i : n, IsNilpotent (d i) := by
  constructor
  · rintro ⟨m, hm, hzero⟩ i
    rw [iterHasseMatrix_diagonal] at hzero
    refine ⟨(p ^ m - 1) / (p - 1), ?_⟩
    have hii := congrFun (congrFun hzero i) i
    simpa using hii
  · intro hnil
    choose e he using hnil
    let M := (Finset.univ : Finset n).sup e + 1
    refine ⟨M, Nat.le_add_left 1 _, ?_⟩
    rw [iterHasseMatrix_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hle_M : e i ≤ (p ^ M - 1) / (p - 1) := by
        have hei : e i < M := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
        have hlt_pow : M < p ^ M := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
        rw [← hasseGeomExp_eq_div hp2 M]
        have hgeom_ge : M ≤ hasseGeomExp p M := by
          clear hei hlt_pow
          induction M with
          | zero => simp
          | succ k ih =>
            rw [hasseGeomExp_succ]
            have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
            omega
        omega
      exact pow_eq_zero_of_le hle_M (he i)
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Gauge invariance of `IsHasseNilpotent` under `frobeniusConj` over any characteristic-$p$
commutative ring. -/
theorem isHasseNilpotent_frobeniusConj_iff (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup n R) (B : Matrix n n R) :
    IsHasseNilpotent p (frobeniusConj p g B) ↔ IsHasseNilpotent p B := by
  constructor
  · rintro ⟨m, hm, hzero⟩
    rw [iterHasseMatrix_frobeniusConj] at hzero
    refine ⟨m, hm, ?_⟩
    have hcancel_R : iterFrobMatrix p m g.inv * iterFrobMatrix p m g.val = 1 := by
      rw [← iterFrobMatrix_mul, g.inv_val, iterFrobMatrix_one_matrix]
    calc iterHasseMatrix p m B
        = (g.inv * g.val) * iterHasseMatrix p m B *
            (iterFrobMatrix p m g.inv * iterFrobMatrix p m g.val) := by
              rw [g.inv_val, hcancel_R, Matrix.one_mul, Matrix.mul_one]
      _ = g.inv * (g.val * iterHasseMatrix p m B * iterFrobMatrix p m g.inv) *
            iterFrobMatrix p m g.val := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  · rintro ⟨m, hm, hzero⟩
    refine ⟨m, hm, ?_⟩
    rw [iterHasseMatrix_frobeniusConj, hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- Over $\mathbb{Z}/p\mathbb{Z}$, `verschiebungConj` preserves `IsHasseNilpotent` across the
entire $\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ orbit. -/
theorem isHasseNilpotent_verschiebungConj_zmod_iff (p : ℕ) [Fact p.Prime] {n : Type*}
    [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n (ZMod p)) (A : Matrix n n (ZMod p)) :
    IsHasseNilpotent p (verschiebungConj p g A) ↔ IsHasseNilpotent p A := by
  have heq : verschiebungConj p g A = frobeniusConj p g A := by
    have h1 := iterHasseMatrix_frobeniusConj p 1 g A
    rw [iterHasseMatrix_one, iterHasseMatrix_one, iterFrobMatrix_one, frobMatrix_zmod_eq_self] at h1
    rw [verschiebungConj_def, frobMatrix_zmod_eq_self, h1]
  rw [heq]
  exact isHasseNilpotent_frobeniusConj_iff p g A

/-- **Supersingular Implies Non-Ordinary**:
over any nontrivial characteristic-$p$ commutative ring $R$ and nonempty finite index set $n$,
`IsHasseNilpotent p A` implies `¬ IsUnit A.det`. -/
theorem not_isUnit_det_of_isHasseNilpotent (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing R] [Nontrivial R] [CharP R p] [Fact p.Prime]
    {A : Matrix n n R} (hA : IsHasseNilpotent p A) :
    ¬ IsUnit A.det := by
  obtain ⟨m, hm, hzero⟩ := hA
  intro hu
  have hu_iter : IsUnit (iterHasseMatrix p m A).det :=
    (isUnit_iterHasseMatrix_det_iff p hm A).mpr hu
  rw [hzero, Matrix.det_zero] at hu_iter
  exact not_isUnit_zero hu_iter

/-- Over any characteristic-$p$ commutative ring and nonempty index set $n$, Hasse--Witt nilpotence
forces `A.det` to be nilpotent in $R$. -/
theorem isNilpotent_det_of_isHasseNilpotent (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R] [CharP R p] [Fact p.Prime]
    {A : Matrix n n R} (hA : IsHasseNilpotent p A) :
    IsNilpotent A.det := by
  obtain ⟨m, _, hzero⟩ := hA
  refine ⟨hasseGeomExp p m, ?_⟩
  rw [← det_iterHasseMatrix_hasseGeomExp, hzero, Matrix.det_zero]

/-- Over any nontrivial characteristic-$p$ commutative ring and nonempty index set $n$, the
ordinary identity matrix $I_n$ is never Hasse--Witt nilpotent. -/
theorem not_isHasseNilpotent_one (p : ℕ) {n R : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing R] [Nontrivial R] [CharP R p] [Fact p.Prime] :
    ¬ IsHasseNilpotent p (1 : Matrix n n R) := by
  intro hnil
  apply not_isUnit_det_of_isHasseNilpotent p hnil
  rw [Matrix.det_one]
  exact isUnit_one

/-- **Exact $1 \times 1$ Integral-Domain Equivalence**:
in rank $1$ (`Fin 1`) over any characteristic-$p$ integral domain $R$, `IsHasseNilpotent p A` holds
if and only if `A.det = 0` (the non-ordinary and supersingular loci coincide in rank $1$). -/
theorem isHasseNilpotent_fin_one_iff_det_eq_zero (p : ℕ) {R : Type*}
    [CommRing R] [IsDomain R] [CharP R p] [Fact p.Prime] (A : Matrix (Fin 1) (Fin 1) R) :
    IsHasseNilpotent p A ↔ A.det = 0 := by
  constructor
  · rintro ⟨m, _, hzero⟩
    have hdet0 : (iterHasseMatrix p m A).det = 0 := by
      rw [hzero, Matrix.det_fin_one]
      rfl
    rw [det_iterHasseMatrix_hasseGeomExp] at hdet0
    exact eq_zero_of_pow_eq_zero hdet0
  · intro hdet
    have hA0 : A = 0 := by
      ext i j
      have h00 : A 0 0 = A.det := (Matrix.det_fin_one A).symm
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h00, hdet]
      rfl
    rw [hA0]
    exact isHasseNilpotent_zero p

/-- **Exact $1 \times 1$ Field Converse**:
in rank $1$ (`Fin 1`) over any field $K$ of prime characteristic $p$, non-ordinariness
(`¬ IsUnit A.det`) is equivalent to `IsHasseNilpotent p A`. -/
theorem isHasseNilpotent_fin_one_iff_not_isUnit_det (p : ℕ) {K : Type*}
    [Field K] [CharP K p] [Fact p.Prime] (A : Matrix (Fin 1) (Fin 1) K) :
    ¬ IsUnit A.det ↔ IsHasseNilpotent p A := by
  rw [isUnit_iff_ne_zero, not_not, isHasseNilpotent_fin_one_iff_det_eq_zero]

/-- Explicit diagonal form of `pelRankTwoAlmostOrdMatrix p` (`diag(1, 0)`). -/
theorem pelRankTwoAlmostOrdMatrix_eq_diagonal (p : ℕ) :
    pelRankTwoAlmostOrdMatrix p = Matrix.diagonal ![1, 0] := rfl

/-- Every positive Hasse--Witt iterate of `pelRankTwoAlmostOrdMatrix p` equals
`pelRankTwoAlmostOrdMatrix p` itself (idempotence of the almost-ordinary projector). -/
theorem iterHasseMatrix_pelRankTwoAlmostOrdMatrix (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    iterHasseMatrix p m (pelRankTwoAlmostOrdMatrix p) = pelRankTwoAlmostOrdMatrix p := by
  have hpos : ((p ^ m - 1) / (p - 1)) ≠ 0 := by
    rw [← hasseGeomExp_eq_div (Fact.out : p.Prime).two_le m]
    exact (hasseGeomExp_pos (Fact.out : p.Prime).one_le hm).ne'
  rw [pelRankTwoAlmostOrdMatrix_eq_diagonal, iterHasseMatrix_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [zero_pow hpos]

/-- **Rank-$2$ Strict Separation 1 (Non-Ordinary Yet Non-Supersingular Almost-Ordinary Witness)**:
over $\mathbb{Z}/p\mathbb{Z}$, `pelRankTwoAlmostOrdMatrix p` ($\mathrm{diag}(1, 0)$) has
first-step Verschiebung rank $1$, satisfies `¬ IsUnit A.det` (non-ordinary), yet is **not**
Hasse--Witt nilpotent (`¬ IsHasseNilpotent p A`). -/
theorem not_isHasseNilpotent_almostOrd (p : ℕ) [Fact p.Prime] :
    (pelRankTwoAlmostOrdMatrix p).rank = 1 ∧
      ¬ IsUnit (pelRankTwoAlmostOrdMatrix p).det ∧
      ¬ IsHasseNilpotent p (pelRankTwoAlmostOrdMatrix p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pelRankTwoAlmostOrdMatrix_eq_diagonal, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 2 // (![1, 0] : Fin 2 → ZMod p) i ≠ 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, one_ne_zero⟩, ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact False.elim (hi rfl)
    exact hcard
  · intro hu
    have hdet : (pelRankTwoAlmostOrdMatrix p).det = 0 := by
      rw [pelRankTwoAlmostOrdMatrix_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
    rw [hdet] at hu
    exact not_isUnit_zero hu
  · rintro ⟨m, hm, hzero⟩
    rw [iterHasseMatrix_pelRankTwoAlmostOrdMatrix p hm] at hzero
    have h00 : pelRankTwoAlmostOrdMatrix p 0 0 = 1 := rfl
    have h00_zero : pelRankTwoAlmostOrdMatrix p 0 0 = 0 := by
      rw [hzero]
      rfl
    exact one_ne_zero (h00.symm.trans h00_zero)

/-- Canonical $2 \times 2$ nilpotent Jordan block
$N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ modeling a non-superspecial supersingular
Dieudonn\'e / Hasse--Witt operator of $a$-number $1$ and $p$-rank $0$. -/
def nilpotentJordanTwo (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![0, 0]]

@[scoped simp] theorem nilpotentJordanTwo_zero_one (R : Type*) [Zero R] [One R] :
    nilpotentJordanTwo R 0 1 = 1 := rfl

@[scoped simp] theorem nilpotentJordanTwo_zero_zero (R : Type*) [Zero R] [One R] :
    nilpotentJordanTwo R 0 0 = 0 := rfl

@[scoped simp] theorem nilpotentJordanTwo_one_zero (R : Type*) [Zero R] [One R] :
    nilpotentJordanTwo R 1 0 = 0 := rfl

@[scoped simp] theorem nilpotentJordanTwo_one_one (R : Type*) [Zero R] [One R] :
    nilpotentJordanTwo R 1 1 = 0 := rfl

/-- Entrywise Frobenius leaves `nilpotentJordanTwo R` fixed because its entries lie in $\{0, 1\}$.
-/
@[scoped simp] theorem frobMatrix_nilpotentJordanTwo (p : ℕ) {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] :
    frobMatrix p (nilpotentJordanTwo R) = nilpotentJordanTwo R := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [nilpotentJordanTwo]
    · simp [nilpotentJordanTwo]
  · fin_cases j
    · simp [nilpotentJordanTwo]
    · simp [nilpotentJordanTwo]

/-- At step $m = 2$, the iterated Hasse--Witt product of `nilpotentJordanTwo R` vanishes. -/
@[scoped simp] theorem iterHasseMatrix_two_nilpotentJordanTwo (p : ℕ) {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] :
    iterHasseMatrix p 2 (nilpotentJordanTwo R) = 0 := by
  rw [iterHasseMatrix_two, frobMatrix_nilpotentJordanTwo]
  ext i j
  fin_cases i
  · fin_cases j
    · simp [nilpotentJordanTwo, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [nilpotentJordanTwo, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [nilpotentJordanTwo, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [nilpotentJordanTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- Producer 2: `nilpotentJordanTwo R` is unconditionally `IsHasseNilpotent` (witnessed at $m = 2$)
over every characteristic-$p$ commutative ring $R$. -/
theorem isHasseNilpotent_nilpotentJordanTwo (p : ℕ) {R : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] :
    IsHasseNilpotent p (nilpotentJordanTwo R) :=
  ⟨2, by decide, iterHasseMatrix_two_nilpotentJordanTwo p⟩

/-- **Rank-$2$ Strict Separation 2 (Non-Superspecial Supersingular Jordan Block)**:
over $\mathbb{Z}/p\mathbb{Z}$, `nilpotentJordanTwo (ZMod p)` satisfies
`nilpotentJordanTwo (ZMod p) ≠ 0` and `iterHasseMatrix p 1 ≠ 0` (not superspecial), yet
`iterHasseMatrix p 2 = 0` (`IsHasseNilpotent`), and has rank $1$ while lying outside the
$\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ Verschiebung orbit of `pelRankTwoAlmostOrdMatrix p`. -/
theorem nilpotentJordanTwo_strict_supersingular_separation (p : ℕ) [Fact p.Prime] :
    nilpotentJordanTwo (ZMod p) ≠ 0 ∧
      iterHasseMatrix p 1 (nilpotentJordanTwo (ZMod p)) ≠ 0 ∧
      iterHasseMatrix p 2 (nilpotentJordanTwo (ZMod p)) = 0 ∧
      IsHasseNilpotent p (nilpotentJordanTwo (ZMod p)) ∧
      (nilpotentJordanTwo (ZMod p)).rank = 1 ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
        verschiebungConj p g (nilpotentJordanTwo (ZMod p)) ≠ pelRankTwoAlmostOrdMatrix p := by
  have hne : nilpotentJordanTwo (ZMod p) ≠ 0 := by
    intro hz
    have h01 : nilpotentJordanTwo (ZMod p) 0 1 = 0 := by
      rw [hz]
      rfl
    exact one_ne_zero h01
  have hrank : (nilpotentJordanTwo (ZMod p)).rank = 1 := by
    have hlt : (nilpotentJordanTwo (ZMod p)).rank < 2 := by
      by_contra hge
      have heq2 : (nilpotentJordanTwo (ZMod p)).rank = 2 :=
        le_antisymm (Matrix.rank_le_width (nilpotentJordanTwo (ZMod p))) (Nat.le_of_not_lt hge)
      have hdet_ne : (nilpotentJordanTwo (ZMod p)).det ≠ 0 :=
        (rank_eq_card_iff_det_ne_zero (nilpotentJordanTwo (ZMod p))).mp (by simpa using heq2)
      have hdet0 : (nilpotentJordanTwo (ZMod p)).det = 0 := by
        rw [nilpotentJordanTwo, Matrix.det_fin_two_of]
        simp
      exact hdet_ne hdet0
    have hpos : 0 < (nilpotentJordanTwo (ZMod p)).rank := by
      by_contra h0
      have hr0 : (nilpotentJordanTwo (ZMod p)).rank = 0 := Nat.eq_zero_of_not_pos h0
      rw [Matrix.rank, Module.finrank_zero_iff] at hr0
      let e₁ : Fin 2 → ZMod p := ![0, 1]
      have hmem : (nilpotentJordanTwo (ZMod p)).mulVecLin e₁ ∈
          LinearMap.range (nilpotentJordanTwo (ZMod p)).mulVecLin := ⟨e₁, rfl⟩
      have hz_vec : (nilpotentJordanTwo (ZMod p)).mulVecLin e₁ = 0 :=
        congrArg Subtype.val (hr0.elim ⟨_, hmem⟩ 0)
      have hval0 : ((nilpotentJordanTwo (ZMod p)).mulVecLin e₁) 0 = 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e₁, nilpotentJordanTwo]
      rw [hz_vec] at hval0
      exact one_ne_zero hval0.symm
    omega
  refine ⟨hne, ?_, iterHasseMatrix_two_nilpotentJordanTwo p,
    isHasseNilpotent_nilpotentJordanTwo p, hrank, ?_⟩
  · rw [iterHasseMatrix_one]
    exact hne
  · intro g heq
    have hnil : IsHasseNilpotent p (verschiebungConj p g (nilpotentJordanTwo (ZMod p))) :=
      (isHasseNilpotent_verschiebungConj_zmod_iff p g (nilpotentJordanTwo (ZMod p))).mpr
        (isHasseNilpotent_nilpotentJordanTwo p)
    rw [heq] at hnil
    exact (not_isHasseNilpotent_almostOrd p).2.2 hnil

/-- Local characteristic-$p$ instance on `DualNumber R = R[ε]/(ε^2)` inherited from `CharP R p`. -/
local instance instCharPDualNumber {p : ℕ} {R : Type*} [CommRing R] [CharP R p] :
    CharP (DualNumber R) p where
  cast_eq_zero_iff n := by
    have hcast : (n : DualNumber R) = TrivSqZeroExt.inl (n : R) :=
      (TrivSqZeroExt.inl_natCast (R := R) (M := R) n).symm
    rw [hcast, TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
    simp [CharP.cast_eq_zero_iff R p n]

/-- In `DualNumber R`, raising the square-zero generator `DualNumber.eps` to any prime power
$p \ge 2$ yields $0$. -/
theorem dualNumber_eps_pow_prime (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    (DualNumber.eps : DualNumber R) ^ p = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  rw [hk, add_comm 2 k, pow_add, DualNumber.eps_pow_two, mul_zero]

/-- Nonzero infinitesimal vector $(\varepsilon, \dots, \varepsilon) \in R[\varepsilon]^n$. -/
def dualEpsVec (n R : Type*) [Zero R] [One R] : n → DualNumber R :=
  fun _ ↦ DualNumber.eps

theorem dualEpsVec_ne_zero {n R : Type*} [Nonempty n] [CommRing R] [Nontrivial R] :
    dualEpsVec n R ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  intro hz
  have hi := congrFun hz i₀
  have hsnd : (DualNumber.eps : DualNumber R).snd = (0 : DualNumber R).snd :=
    congrArg TrivSqZeroExt.snd hi
  exact one_ne_zero hsnd

/-- **Sharpness Theorem (Necessity of `[IsReduced R]` for Injectivity of `verschiebungAddHom`)**:
over the non-reduced Artinian ring $R = (\mathbb{Z}/p\mathbb{Z})[\varepsilon]/(\varepsilon^2)$,
both the identity matrix $I_{r + 1}$ and its infinitesimal deformation
$I_{r + 1} + \varepsilon I_{r + 1}$ have unit determinants in $R^\times$, yet
`verschiebungAddHom` annihilates the nonzero vector `dualEpsVec` and is therefore **not**
injective. -/
theorem dualNumber_not_injective_verschiebung (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ¬ IsReduced (DualNumber (ZMod p)) ∧
      IsUnit (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (DualNumber (ZMod p))).det ∧
      IsUnit ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (DualNumber (ZMod p))) +
        (DualNumber.eps : DualNumber (ZMod p)) • 1).det ∧
      verschiebungAddHom p (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (DualNumber (ZMod p)))
        (dualEpsVec (Fin (r + 1)) (ZMod p)) = 0 ∧
      ¬ Function.Injective (verschiebungAddHom p
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (DualNumber (ZMod p)))) ∧
      ¬ Function.Injective (verschiebungAddHom p
        ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (DualNumber (ZMod p))) +
          (DualNumber.eps : DualNumber (ZMod p)) • 1)) := by
  set I : Matrix (Fin (r + 1)) (Fin (r + 1)) (DualNumber (ZMod p)) := 1
  set Aε : Matrix (Fin (r + 1)) (Fin (r + 1)) (DualNumber (ZMod p)) :=
    (DualNumber.eps : DualNumber (ZMod p)) • 1
  have heps_ne : (DualNumber.eps : DualNumber (ZMod p)) ≠ 0 := by
    intro hz
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hz)
  have hu_one_add_eps : IsUnit (1 + (DualNumber.eps : DualNumber (ZMod p))) := by
    refine ⟨⟨1 + DualNumber.eps, 1 - DualNumber.eps, ?_, ?_⟩, rfl⟩
    · calc (1 + (DualNumber.eps : DualNumber (ZMod p))) * (1 - DualNumber.eps)
          = 1 - (DualNumber.eps : DualNumber (ZMod p)) ^ 2 := by ring
        _ = 1 := by rw [DualNumber.eps_pow_two, sub_zero]
    · calc (1 - (DualNumber.eps : DualNumber (ZMod p))) * (1 + DualNumber.eps)
          = 1 - (DualNumber.eps : DualNumber (ZMod p)) ^ 2 := by ring
        _ = 1 := by rw [DualNumber.eps_pow_two, sub_zero]
  have hdiag : I + Aε =
      Matrix.diagonal (fun _ : Fin (r + 1) ↦ (1 + (DualNumber.eps : DualNumber (ZMod p)))) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [I, Aε]
    · simp [I, Aε, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hpow0 : (DualNumber.eps : DualNumber (ZMod p)) ^ p = 0 :=
    dualNumber_eps_pow_prime p (ZMod p)
  have hkill_I : verschiebungAddHom p I (dualEpsVec (Fin (r + 1)) (ZMod p)) = 0 := by
    funext i
    rw [verschiebungAddHom_apply]
    simp [dualEpsVec, hpow0]
  have hkill_def : verschiebungAddHom p (I + Aε) (dualEpsVec (Fin (r + 1)) (ZMod p)) = 0 := by
    funext i
    rw [verschiebungAddHom_apply]
    simp [dualEpsVec, hpow0]
  have hv_ne : dualEpsVec (Fin (r + 1)) (ZMod p) ≠ 0 := dualEpsVec_ne_zero
  refine ⟨?_, ?_, ?_, hkill_I, ?_, ?_⟩
  · intro hred
    exact heps_ne (IsReduced.eq_zero DualNumber.eps ⟨2, DualNumber.eps_pow_two⟩)
  · rw [Matrix.det_one]
    exact isUnit_one
  · rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
    exact IsUnit.pow (r + 1) hu_one_add_eps
  · intro hinj
    apply hv_ne
    apply hinj
    rw [hkill_I, map_zero]
  · intro hinj
    apply hv_ne
    apply hinj
    rw [hkill_def, map_zero]

end HasseNilpotenceAndSharpness

/-! ### Part 5: Legendre Elliptic and Product-Surface Verschiebung Operator Instantiations -/

section LegendreOperatorInstantiation

/-- Over a finite field extension $K$ of $\mathbb{Z}/p\mathbb{Z}$, the Legendre $1 \times 1$
Verschiebung operator `verschiebungAddHom p (legendreHasseMatrix p lam)` is bijective if and only
if $H_p(\lambda) \ne 0$. -/
theorem bijective_verschiebung_legendre_iff (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [CharP K p] [Finite K] [Algebra (ZMod p) K] (lam : K) :
    Function.Bijective (verschiebungAddHom p (legendreHasseMatrix p lam)) ↔
      Polynomial.aeval lam (legendreHassePoly p) ≠ 0 := by
  rw [bijective_verschiebungAddHom_iff_det_ne_zero, legendreHasseMatrix_det]

/-- Over any field extension $K$ of $\mathbb{Z}/p\mathbb{Z}$, `legendreHasseMatrix p lam` is
Hasse--Witt nilpotent (supersingular) if and only if $H_p(\lambda) = 0$. -/
theorem isHasseNilpotent_legendreHasseMatrix_iff (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [CharP K p] [Algebra (ZMod p) K] (lam : K) :
    IsHasseNilpotent p (legendreHasseMatrix p lam) ↔
      Polynomial.aeval lam (legendreHassePoly p) = 0 := by
  rw [isHasseNilpotent_fin_one_iff_det_eq_zero, legendreHasseMatrix_det]

/-- Explicit diagonal expression for `legendreProductMatrix p lam₁ lam₂`. -/
theorem legendreProductMatrix_eq_diagonal (p : ℕ) {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (lam₁ lam₂ : R) :
    legendreProductMatrix p lam₁ lam₂ =
      Matrix.diagonal ![Polynomial.aeval lam₁ (legendreHassePoly p),
        Polynomial.aeval lam₂ (legendreHassePoly p)] := rfl

/-- Over a finite field extension $K$ of $\mathbb{Z}/p\mathbb{Z}$, the Verschiebung operator of
`legendreProductMatrix p lam₁ lam₂` is an additive automorphism of $K^2$ if and only if both
Legendre factors are ordinary ($H_p(\lambda_1) \ne 0$ and $H_p(\lambda_2) \ne 0$). -/
theorem bijective_verschiebungAddHom_legendreProductMatrix_iff (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [CharP K p] [Finite K] [Algebra (ZMod p) K] (lam₁ lam₂ : K) :
    Function.Bijective (verschiebungAddHom p (legendreProductMatrix p lam₁ lam₂)) ↔
      Polynomial.aeval lam₁ (legendreHassePoly p) ≠ 0 ∧
        Polynomial.aeval lam₂ (legendreHassePoly p) ≠ 0 := by
  rw [bijective_verschiebungAddHom_iff_det_ne_zero, legendreProductMatrix_det, mul_ne_zero_iff]

/-- Over any reduced characteristic-$p$ $(\mathbb{Z}/p\mathbb{Z})$-algebra $R$, the product
Legendre surface matrix `legendreProductMatrix p lam₁ lam₂` is Hasse--Witt nilpotent (formal
supersingular) if and only if *both* factors satisfy $H_p(\lambda_1) = 0$ and
$H_p(\lambda_2) = 0$. -/
theorem isHasseNilpotent_legendreProductMatrix_iff (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [IsReduced R] [CharP R p] [Algebra (ZMod p) R] (lam₁ lam₂ : R) :
    IsHasseNilpotent p (legendreProductMatrix p lam₁ lam₂) ↔
      Polynomial.aeval lam₁ (legendreHassePoly p) = 0 ∧
        Polynomial.aeval lam₂ (legendreHassePoly p) = 0 := by
  rw [legendreProductMatrix_eq_diagonal, isHasseNilpotent_diagonal_iff]
  constructor
  · intro hall
    exact ⟨IsReduced.eq_zero _ (hall 0), IsReduced.eq_zero _ (hall 1)⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · simp [h1]
    · simp [h2]

local instance instFactPrimeThreeVK : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveVK : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSevenVK : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete characteristic-$3$ and characteristic-$5$ operator dichotomy on Legendre curves:
at $p = 3$, $\lambda = 1$ gives a bijective ordinary Verschiebung operator while $\lambda = 2$
gives a Hasse--Witt nilpotent operator, at $p = 5$, every $\lambda \in \mathbb{Z}/5\mathbb{Z}$
gives a bijective Verschiebung operator over $\mathbb{F}_5$. -/
theorem legendreThreeFive_verschiebungOperator_witnesses :
    Function.Bijective (verschiebungAddHom 3 (legendreHasseMatrix 3 (1 : ZMod 3))) ∧
      IsHasseNilpotent 3 (legendreHasseMatrix 3 (2 : ZMod 3)) ∧
      ∀ x : ZMod 5,
        Function.Bijective (verschiebungAddHom 5 (legendreHasseMatrix 5 x)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bijective_verschiebung_legendre_iff]
    change (legendreHassePoly 3).eval 1 ≠ 0
    rw [legendreHassePoly_three_witnesses.2.2.2.2]
    decide
  · rw [isHasseNilpotent_legendreHasseMatrix_iff]
    exact legendreHassePoly_three_witnesses.1
  · intro x
    rw [bijective_verschiebung_legendre_iff]
    exact legendreHassePoly_five_ordinary_witnesses.1 x

/-- **Complete Characteristic-$7$ Legendre Product Surface Operator Stratification**:
at $p = 7$, smooth Legendre product surfaces realize:
1. ordinary bijective Verschiebung at $(\lambda_1, \lambda_2) = (3, 5)$ (rank $2$),
2. non-ordinary, non-supersingular almost-ordinary Verschiebung at $(3, 6)$ (rank $1$,
   `¬ Bijective`, `¬ IsHasseNilpotent`),
3. superspecial Hasse--Witt nilpotent Verschiebung at $(6, 6)$ (rank $0$, `IsHasseNilpotent`). -/
theorem legendreSeven_verschiebungOperator_strata :
    Function.Bijective (verschiebungAddHom 7 (legendreProductMatrix 7 (3 : ZMod 7) 5)) ∧
      (legendreProductMatrix 7 (3 : ZMod 7) 5).rank = 2 ∧
      ¬ Function.Bijective (verschiebungAddHom 7 (legendreProductMatrix 7 (3 : ZMod 7) 6)) ∧
      ¬ IsHasseNilpotent 7 (legendreProductMatrix 7 (3 : ZMod 7) 6) ∧
      (legendreProductMatrix 7 (3 : ZMod 7) 6).rank = 1 ∧
      IsHasseNilpotent 7 (legendreProductMatrix 7 (6 : ZMod 7) 6) ∧
      (legendreProductMatrix 7 (6 : ZMod 7) 6).rank = 0 := by
  have h3 : Polynomial.aeval (3 : ZMod 7) (legendreHassePoly 7) = 3 :=
    legendreHassePoly_seven_ordinary_witnesses.1
  have h5 : Polynomial.aeval (5 : ZMod 7) (legendreHassePoly 7) = 4 :=
    legendreHassePoly_seven_ordinary_witnesses.2.1
  have h6 : Polynomial.aeval (6 : ZMod 7) (legendreHassePoly 7) = 0 :=
    legendreHassePoly_seven_supersingular_witnesses.1
  have hbij35 :
      Function.Bijective (verschiebungAddHom 7 (legendreProductMatrix 7 (3 : ZMod 7) 5)) := by
    rw [bijective_verschiebungAddHom_legendreProductMatrix_iff, h3, h5]
    exact ⟨by decide, by decide⟩
  have hdet35 : (legendreProductMatrix 7 (3 : ZMod 7) 5).det ≠ 0 :=
    (bijective_verschiebungAddHom_iff_det_ne_zero 7 _).mp hbij35
  have hrank35 : (legendreProductMatrix 7 (3 : ZMod 7) 5).rank = 2 := by
    simpa using (rank_eq_card_iff_det_ne_zero (legendreProductMatrix 7 (3 : ZMod 7) 5)).mpr hdet35
  refine ⟨hbij35, hrank35, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bijective_verschiebungAddHom_legendreProductMatrix_iff, h6]
    exact fun h ↦ h.2 rfl
  · rw [isHasseNilpotent_legendreProductMatrix_iff, h3]
    intro h
    exact absurd h.1 (by decide)
  · rw [legendreProductMatrix_eq_diagonal, Matrix.rank_diagonal]
    rw [Fintype.card_eq_one_iff]
    have h0_ne : (![Polynomial.aeval (3 : ZMod 7) (legendreHassePoly 7),
        Polynomial.aeval (6 : ZMod 7) (legendreHassePoly 7)] : Fin 2 → ZMod 7) 0 ≠ 0 := by
      simp only [Matrix.cons_val_zero, h3]
      decide
    refine ⟨⟨0, h0_ne⟩, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · rfl
    · exact False.elim (hi (by simp [h6]))
  · rw [isHasseNilpotent_legendreProductMatrix_iff]
    exact ⟨h6, h6⟩
  · have hz66 : legendreProductMatrix 7 (6 : ZMod 7) 6 = 0 :=
      legendreSurfaceSeven_three_strata.2.2.2.2.2
    rw [hz66, Matrix.rank_zero]

end LegendreOperatorInstantiation

end NumberTheory.UnitaryShimura.VerschiebungRankLocus
