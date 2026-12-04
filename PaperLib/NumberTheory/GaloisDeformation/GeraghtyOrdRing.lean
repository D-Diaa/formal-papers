module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic

/-!
# Geraghty Ordinary Framed Lifting Rings and Borel Inertia Filtrations

Following D. Geraghty (*Automorphy lifting for $p$-adic $\mathrm{GL}_n$ in the ordinary case*,
Math. Ann. 373 (2019), 1341-1427, Section 3.1 Lemma 3.1.4 and Section 3.3 Proposition 3.3.3),
this module develops the algebraic foundations of local Borel-ordinary framed Galois lifting rings,
regular Hodge-Tate staircases, smooth relative dimension arithmetic, and congruent crystalline
versus finite-order $p$-ramified Hida-family specializations:

1. **Borel matrices, unipotent radical, and diagonal characters**: `IsUpperBorelMatrix`,
   `IsStrictlyUpperTriangular`, nilpotency $N^n = 0$, `unipotentGeomInverse`, `unipotentUnitGL`,
   `borelDiagEntry`, `borelDiagRingHom`, determinant factorization, and Borel inversion in
   $\mathrm{GL}_n(R)$.
2. **Regular staircases and Borel-ordinary framed liftings**: `IsDominantOrdWeight`,
   `ordHodgeShift`, dominance iff strict Hodge-Tate monotonicity, `OrdinaryFramedLifting`,
   `IsBorelOrdinaryLifting`, and unipotent reframing invariance `reframeUnipotentLifting`.
3. **Relative dimension formula and universal ordinary coordinate algebra**: `unipotentDim`,
   `borelDim`, `geraghtyOrdRelDim`, and the polynomial coordinate model over $\mathbb{Z}$ with
   $p$-torsion-freeness, reducedness, augmentation ideal generation, and universal evaluation.
4. **Crystalline vs. $p$-ramified Hida congruences and Krull separation**: congruences for
   `crystInertiaDiagEval`, `hidaRamifiedDiagEval`, and `hidaWeightShiftEval`, plus
   $\bigcap_{m \ge 0} (p^m) = (0)$ separating congruent ordinary components.
5. **Ground realizations in ranks $2$ and $3$ and sharpness counterexamples**.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.GeraghtyOrdRing

/-! ### 1. Upper-triangular Borel matrices, unipotent radical, and diagonal projection -/

/-- Upper-triangular Borel predicate on $n \times n$ matrices ($M_{i,j} = 0$ for $j < i$). -/
def IsUpperBorelMatrix {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0
/-- Strictly upper-triangular unipotent predicate ($N_{i,j} = 0$ for $j \le i$). -/
def IsStrictlyUpperTriangular {R : Type*} [Zero R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → N i j = 0
/-- Extraction of the $i$-th diagonal entry of an $n \times n$ matrix. -/
def borelDiagEntry {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) : R := M i i
/-- Elementary matrix $r E_{i,j}$ having entry $r$ at $(i, j)$ and $0$ elsewhere. -/
def stdUpperRootMatrix (R : Type*) [Zero R] (n : ℕ) (i j : Fin n) (r : R) :
    Matrix (Fin n) (Fin n) R := Matrix.single i j r
/-- Truncated geometric-series inverse $\sum_{k=0}^{n-1} (-N)^k$ of a unipotent matrix $1 + N$. -/
def unipotentGeomInverse {R : Type*} [Ring R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.range n, (-N) ^ k
/-- The zero $n \times n$ matrix is upper-triangular Borel. -/
@[scoped simp] theorem isUpperBorelMatrix_zero {R : Type*} [Zero R] {n : ℕ} :
    IsUpperBorelMatrix (0 : Matrix (Fin n) (Fin n) R) := fun _ _ _ => rfl
/-- The identity $n \times n$ matrix is upper-triangular Borel. -/
@[scoped simp] theorem isUpperBorelMatrix_one {R : Type*} [Zero R] [One R] {n : ℕ} :
    IsUpperBorelMatrix (1 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ hij => Matrix.one_apply_ne' (ne_of_lt hij)
/-- Every diagonal $n \times n$ matrix lies in the upper-triangular Borel subalgebra. -/
theorem isUpperBorelMatrix_diagonal {R : Type*} [Zero R] {n : ℕ} (d : Fin n → R) :
    IsUpperBorelMatrix (Matrix.diagonal d) :=
  fun _ _ hij => Matrix.diagonal_apply_ne' d (ne_of_lt hij)
/-- Upper-triangular Borel matrices are closed under addition. -/
theorem isUpperBorelMatrix_add {R : Type*} [AddZeroClass R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperBorelMatrix A) (hB : IsUpperBorelMatrix B) :
    IsUpperBorelMatrix (A + B) :=
  fun i j hij => by simp [Matrix.add_apply, hA i j hij, hB i j hij]
/-- Upper-triangular Borel matrices are closed under negation. -/
theorem isUpperBorelMatrix_neg {R : Type*} [AddGroup R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUpperBorelMatrix A) : IsUpperBorelMatrix (-A) :=
  fun i j hij => by simp [Matrix.neg_apply, hA i j hij]
/-- Upper-triangular Borel matrices are closed under matrix multiplication. -/
theorem isUpperBorelMatrix_mul {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperBorelMatrix A) (hB : IsUpperBorelMatrix B) :
    IsUpperBorelMatrix (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with hki | hik
  · rw [hA i k hki, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij hik), mul_zero]
/-- Upper-triangular Borel matrices are closed under natural-number powers. -/
theorem isUpperBorelMatrix_pow {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUpperBorelMatrix A) (k : ℕ) :
    IsUpperBorelMatrix (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isUpperBorelMatrix_one
  | succ m ih =>
    rw [pow_succ]
    exact isUpperBorelMatrix_mul ih hA
/-- The zero $n \times n$ matrix is strictly upper-triangular. -/
@[scoped simp] theorem isStrictlyUpperTriangular_zero {R : Type*} [Zero R] {n : ℕ} :
    IsStrictlyUpperTriangular (0 : Matrix (Fin n) (Fin n) R) := fun _ _ _ => rfl
/-- Every strictly upper-triangular matrix is upper-triangular Borel. -/
theorem isUpperBorel_of_strictlyUpper {R : Type*} [Zero R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyUpperTriangular N) : IsUpperBorelMatrix N :=
  fun i j hij => hN i j (le_of_lt hij)
/-- For $i < j$, the elementary root matrix $r E_{i,j}$ is strictly upper-triangular. -/
theorem isStrictlyUpper_stdUpperRoot {R : Type*} [Zero R] {n : ℕ}
    {i j : Fin n} (hij : i < j) (r : R) :
    IsStrictlyUpperTriangular (stdUpperRootMatrix R n i j r) := by
  intro a b hab
  unfold stdUpperRootMatrix
  rw [Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact False.elim (not_lt_of_ge hab hij)
  · rfl
/-- Strictly upper-triangular matrices are closed under negation and multiplication. -/
theorem isStrictlyUpper_neg_and_mul {R : Type*} [Ring R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsStrictlyUpperTriangular A) (hB : IsStrictlyUpperTriangular B) :
    IsStrictlyUpperTriangular (-A) ∧ IsStrictlyUpperTriangular (A * B) := by
  refine ⟨fun i j hij => by simp [Matrix.neg_apply, hA i j hij], fun i j hij => ?_⟩
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases le_or_gt k i with hki | hik
  · rw [hA i k hki, zero_mul]
  · rw [hB k j (le_trans hij (le_of_lt hik)), mul_zero]
private theorem strictlyUpper_pow_entry_eq_zero {R : Type*} [Semiring R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyUpperTriangular N) :
    ∀ (k : ℕ) (i j : Fin n), (j : ℕ) < (i : ℕ) + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
    rw [pow_zero]
    exact Matrix.one_apply_ne' (ne_of_lt (Fin.lt_def.mpr (by omega)))
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmi : (m : ℕ) < (i : ℕ) + k
    · rw [strictlyUpper_pow_entry_eq_zero hN k i m hmi, zero_mul]
    · rw [hN m j (Fin.le_def.mpr (by omega)), mul_zero]
/-- Every strictly upper-triangular $n \times n$ matrix satisfies $N^n = 0$ and is nilpotent. -/
theorem pow_eq_zero_of_strictlyUpper {R : Type*} [Semiring R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyUpperTriangular N) :
    N ^ n = 0 ∧ IsNilpotent N := by
  have h0 : N ^ n = 0 := by
    ext i j
    have hj : (j : ℕ) < n := j.isLt
    exact strictlyUpper_pow_entry_eq_zero hN n i j (by omega)
  exact ⟨h0, ⟨n, h0⟩⟩
private theorem one_sub_mul_geom_sum {A : Type*} [Ring A] (y : A) :
    ∀ m : ℕ, (1 - y) * (∑ k ∈ Finset.range m, y ^ k) = 1 - y ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum y m, sub_mul, one_mul, pow_succ']
    abel
private theorem geom_sum_mul_one_sub {A : Type*} [Ring A] (y : A) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, y ^ k) * (1 - y) = 1 - y ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub y m, mul_sub, mul_one, pow_succ]
    abel
/-- Two-sided inverse identities and Borel triangularity for `unipotentGeomInverse`. -/
theorem unipotentGeomInverse_spec {R : Type*} [Ring R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyUpperTriangular N) :
    (1 + N) * unipotentGeomInverse N = 1 ∧
    unipotentGeomInverse N * (1 + N) = 1 ∧
    IsUpperBorelMatrix (unipotentGeomInverse N) ∧
    IsUnit (1 + N) := by
  have hneg : IsStrictlyUpperTriangular (-N) := (isStrictlyUpper_neg_and_mul hN hN).1
  have hpow : (-N) ^ n = 0 := (pow_eq_zero_of_strictlyUpper hneg).1
  have hL := one_sub_mul_geom_sum (-N) n
  rw [sub_neg_eq_add, hpow, sub_zero] at hL
  have hR := geom_sum_mul_one_sub (-N) n
  rw [sub_neg_eq_add, hpow, sub_zero] at hR
  refine ⟨hL, hR, fun i j hij => ?_, (pow_eq_zero_of_strictlyUpper hN).2.isUnit_one_add⟩
  unfold unipotentGeomInverse
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero (fun k _ =>
    isUpperBorelMatrix_pow (isUpperBorelMatrix_neg (isUpperBorel_of_strictlyUpper hN)) k i j hij)
/-- The explicit unipotent unit $1 + N \in \mathrm{GL}_n(R)$ attached to strictly upper-triangular
$N$. -/
def unipotentUnitGL {R : Type*} [CommRing R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyUpperTriangular N) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨1 + N, unipotentGeomInverse N, (unipotentGeomInverse_spec hN).1,
    (unipotentGeomInverse_spec hN).2.1⟩
/-- The underlying matrix of `unipotentUnitGL hN` lies in the upper-triangular Borel subalgebra. -/
theorem isUpperBorel_unipotentUnitGL {R : Type*} [CommRing R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyUpperTriangular N) :
    IsUpperBorelMatrix (unipotentUnitGL hN : Matrix (Fin n) (Fin n) R) :=
  isUpperBorelMatrix_add isUpperBorelMatrix_one (isUpperBorel_of_strictlyUpper hN)
/-- Definitional evaluation of `borelDiagEntry`. -/
@[scoped simp] theorem borelDiagEntry_apply {R : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) : borelDiagEntry M i = M i i := rfl
/-- Diagonal entries of the identity matrix equal $1$. -/
@[scoped simp] theorem borelDiagEntry_one {R : Type*} [Zero R] [One R] {n : ℕ} (i : Fin n) :
    borelDiagEntry (1 : Matrix (Fin n) (Fin n) R) i = 1 := by simp [borelDiagEntry]
/-- Diagonal extraction recovers the defining tuple of `Matrix.diagonal`. -/
@[scoped simp] theorem borelDiagEntry_diagonal {R : Type*} [Zero R] {n : ℕ}
    (d : Fin n → R) (i : Fin n) : borelDiagEntry (Matrix.diagonal d) i = d i := by
  simp [borelDiagEntry]
/-- On upper-triangular Borel matrices, each diagonal coordinate is multiplicative. -/
theorem borelDiagEntry_mul_of_upperBorel {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperBorelMatrix A) (hB : IsUpperBorelMatrix B)
    (i : Fin n) : borelDiagEntry (A * B) i = borelDiagEntry A i * borelDiagEntry B i := by
  unfold borelDiagEntry
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hki
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · rw [hA i k hlt, zero_mul]
    · exact absurd rfl hki
    · rw [hB k i hgt, mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi
/-- On upper-triangular Borel matrices, diagonal extraction commutes with natural powers. -/
theorem borelDiagEntry_pow_of_upperBorel {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUpperBorelMatrix A) (k : ℕ) (i : Fin n) :
    borelDiagEntry (A ^ k) i = (borelDiagEntry A i) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, borelDiagEntry_mul_of_upperBorel (isUpperBorelMatrix_pow hA m) hA, ih]
/-- Unipotent diagonal identity and Levi decomposition $\mathfrak{b}_n(R) = \mathfrak{t}_n(R) \oplus
\mathfrak{u}_n(R)$. -/
theorem borelLevi_and_unipotent_diag {R : Type*} [Ring R] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) R} (hM : IsUpperBorelMatrix M)
    (hN : IsStrictlyUpperTriangular N) (i : Fin n) :
    borelDiagEntry (1 + N) i = 1 ∧
    IsStrictlyUpperTriangular (M - Matrix.diagonal (borelDiagEntry M)) := by
  refine ⟨by simp [borelDiagEntry, Matrix.add_apply, hN i i le_rfl], fun a b hab => ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Matrix.sub_apply, borelDiagEntry]
  · simp [Matrix.sub_apply, hM a b hlt, Matrix.diagonal_apply_ne' _ (ne_of_lt hlt)]
/-- The subring of upper-triangular Borel $n \times n$ matrices over a ring $R$. -/
def upperBorelSubring (R : Type*) [Ring R] (n : ℕ) : Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {M | IsUpperBorelMatrix M}
  mul_mem' hA hB := isUpperBorelMatrix_mul hA hB
  one_mem' := isUpperBorelMatrix_one
  add_mem' hA hB := isUpperBorelMatrix_add hA hB
  zero_mem' := isUpperBorelMatrix_zero
  neg_mem' hA := isUpperBorelMatrix_neg hA
/-- Diagonal matrices belong to `upperBorelSubring R n`. -/
theorem diagonal_mem_upperBorelSubring {R : Type*} [Ring R] {n : ℕ} (d : Fin n → R) :
    Matrix.diagonal d ∈ upperBorelSubring R n := isUpperBorelMatrix_diagonal d
/-- The $i$-th diagonal character projection as a ring homomorphism on `upperBorelSubring R n`. -/
def borelDiagRingHom (R : Type*) [Ring R] (n : ℕ) (i : Fin n) : upperBorelSubring R n →+* R where
  toFun M := borelDiagEntry M.1 i
  map_one' := borelDiagEntry_one i
  map_mul' A B := borelDiagEntry_mul_of_upperBorel A.2 B.2 i
  map_zero' := rfl
  map_add' _ _ := rfl
/-- Every coordinate ring homomorphism `borelDiagRingHom R n i` is split surjective. -/
theorem surjective_borelDiagRingHom (R : Type*) [Ring R] {n : ℕ} (i : Fin n) :
    Function.Surjective (borelDiagRingHom R n i) := fun r =>
  ⟨⟨Matrix.diagonal (fun _ => r), isUpperBorelMatrix_diagonal _⟩, by simp [borelDiagRingHom]⟩
/-- Determinant factorization $\det M = \prod_i M_{i,i}$ and unit criterion for Borel matrices. -/
theorem det_eq_prod_borelDiagEntry {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperBorelMatrix M) :
    Matrix.det M = ∏ i : Fin n, borelDiagEntry M i ∧
    (IsUnit M ↔ ∀ i : Fin n, IsUnit (borelDiagEntry M i)) := by
  have hdet : Matrix.det M = ∏ i : Fin n, borelDiagEntry M i := Matrix.det_of_isUpperTriangular hM
  refine ⟨hdet, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet, IsUnit.prod_univ_iff]
/-- Every unipotent matrix $1 + N$ with $N$ strictly upper-triangular has determinant $1$. -/
theorem det_one_add_of_strictlyUpper {R : Type*} [CommRing R] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyUpperTriangular N) :
    Matrix.det (1 + N) = 1 := by
  rw [(det_eq_prod_borelDiagEntry
    (isUpperBorelMatrix_add isUpperBorelMatrix_one (isUpperBorel_of_strictlyUpper hN))).1]
  exact Finset.prod_eq_one (fun i _ =>
    (borelLevi_and_unipotent_diag isUpperBorelMatrix_one hN i).1)
private theorem gl_coe_pow {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ∀ k : ℕ, ((g ^ k : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (g : Matrix (Fin n) (Fin n) R) ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, Matrix.GeneralLinearGroup.coe_mul, gl_coe_pow g k]
/-- If $g \in \mathrm{GL}_n(R)$ is upper-triangular Borel, then $g^{-1}$ is also upper-triangular
Borel and inverts each diagonal entry. -/
theorem isUpperBorel_inv_gl {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R)
    (hg : IsUpperBorelMatrix (g : Matrix (Fin n) (Fin n) R)) :
    IsUpperBorelMatrix ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) ∧
    ∀ i : Fin n,
      borelDiagEntry ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i *
        borelDiagEntry (g : Matrix (Fin n) (Fin n) R) i = 1 := by
  let G0 : Matrix (Fin n) (Fin n) R := g
  let Gi : Matrix (Fin n) (Fin n) R := (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R)
  have hdiag_unit : ∀ k : Fin n, IsUnit (borelDiagEntry G0 k) :=
    (det_eq_prod_borelDiagEntry hg).2.mp g.isUnit
  have h1 : Gi * G0 = 1 := Matrix.GeneralLinearGroup.coe_mul (g⁻¹) g ▸ by simp
  have hinv : IsUpperBorelMatrix Gi := by
    have haux : ∀ (m : ℕ) (i j : Fin n), (j : ℕ) = m → j < i → Gi i j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i j hjm hij
        have hmul : (Gi * G0) i j = 0 := h1 ▸ Matrix.one_apply_ne' (ne_of_lt hij)
        rw [Matrix.mul_apply] at hmul
        have hsplit : (∑ k : Fin n, Gi i k * G0 k j) = Gi i j * G0 j j := by
          apply Finset.sum_eq_single j
          · intro k _ hkj
            rcases lt_trichotomy k j with hkj_lt | rfl | hjk_lt
            · rw [ih (k : ℕ) (hjm ▸ Fin.lt_def.mp hkj_lt) i k rfl (lt_trans hkj_lt hij), zero_mul]
            · exact absurd rfl hkj
            · have hG0 : G0 k j = 0 := hg k j hjk_lt
              rw [hG0, mul_zero]
          · exact fun hj => absurd (Finset.mem_univ j) hj
        rw [hsplit] at hmul
        rcases hdiag_unit j with ⟨u, hu⟩
        have hu' : G0 j j = (u : R) := hu.symm
        rw [hu'] at hmul
        simpa [mul_assoc] using congrArg (fun x => x * (↑u⁻¹ : R)) hmul
    exact fun i j hij => haux (j : ℕ) i j rfl hij
  refine ⟨hinv, fun i => ?_⟩
  rw [← borelDiagEntry_mul_of_upperBorel hinv hg i, h1, borelDiagEntry_one]
/-- Integer powers of an upper-triangular $g \in \mathrm{GL}_n(R)$ remain upper-triangular with
diagonal $(u_i)^m$. -/
theorem borelDiagEntry_zpow_gl {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R)
    (hg : IsUpperBorelMatrix (g : Matrix (Fin n) (Fin n) R))
    (u : Rˣ) (i : Fin n) (hu : borelDiagEntry (g : Matrix (Fin n) (Fin n) R) i = (u : R))
    (m : ℤ) :
    IsUpperBorelMatrix (((g ^ m : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R)) ∧
    borelDiagEntry (((g ^ m : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R)) i = ((u ^ m : Rˣ) : R) := by
  cases m with
  | ofNat k =>
    change IsUpperBorelMatrix (((g ^ k : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R)) ∧
      borelDiagEntry (((g ^ k : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R)) i = ((u ^ k : Rˣ) : R)
    rw [gl_coe_pow]
    exact ⟨isUpperBorelMatrix_pow hg k, by
      rw [borelDiagEntry_pow_of_upperBorel hg k i, hu, Units.val_pow_eq_pow_val]⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    have hpb : IsUpperBorelMatrix (((g ^ (k + 1) : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R)) := by
      rw [gl_coe_pow]
      exact isUpperBorelMatrix_pow hg (k + 1)
    have hinv := isUpperBorel_inv_gl (g ^ (k + 1)) hpb
    refine ⟨hinv.1, ?_⟩
    have hmul := hinv.2 i
    have hpv : borelDiagEntry (((g ^ (k + 1) : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R)) i = ((u ^ (k + 1) : Rˣ) : R) := by
      rw [gl_coe_pow, borelDiagEntry_pow_of_upperBorel hg (k + 1) i, hu, Units.val_pow_eq_pow_val]
    rw [hpv] at hmul
    let w : Rˣ := u ^ (k + 1)
    change borelDiagEntry ((((g ^ (k + 1))⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R)) i * (w : R) = 1 at hmul
    have hcancel := congrArg (fun x => x * ((w⁻¹ : Rˣ) : R)) hmul
    rw [mul_assoc, Units.mul_inv, mul_one, one_mul] at hcancel
    exact hcancel
/-- Conjugating an upper-triangular Borel matrix by an upper-triangular element of $\mathrm{GL}_n$
preserves upper-triangularity and leaves every diagonal coordinate invariant. -/
theorem borelDiagEntry_conj_upperBorel {R : Type*} [CommRing R] {n : ℕ}
    (b : Matrix.GeneralLinearGroup (Fin n) R)
    (hb : IsUpperBorelMatrix (b : Matrix (Fin n) (Fin n) R))
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperBorelMatrix M) (i : Fin n) :
    IsUpperBorelMatrix ((b : Matrix (Fin n) (Fin n) R) * M *
      ((b⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) ∧
    borelDiagEntry ((b : Matrix (Fin n) (Fin n) R) * M *
      ((b⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) i =
      borelDiagEntry M i := by
  have hbinv := (isUpperBorel_inv_gl b hb).1
  have hbm := isUpperBorelMatrix_mul hb hM
  refine ⟨isUpperBorelMatrix_mul hbm hbinv, ?_⟩
  rw [borelDiagEntry_mul_of_upperBorel hbm hbinv i, borelDiagEntry_mul_of_upperBorel hb hM i]
  calc
    borelDiagEntry (b : Matrix (Fin n) (Fin n) R) i * borelDiagEntry M i *
        borelDiagEntry ((b⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i
      = borelDiagEntry M i * (borelDiagEntry ((b⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
            Matrix (Fin n) (Fin n) R) i *
          borelDiagEntry (b : Matrix (Fin n) (Fin n) R) i) := by ring
    _ = borelDiagEntry M i := by rw [(isUpperBorel_inv_gl b hb).2 i, mul_one]

/-! ### 2. Regular cohomological staircases, Hodge-Tate filtrations, and framed liftings -/
/-- Dominant cohomological weight staircase predicate $\lambda_0 \ge \dots \ge \lambda_{n-1}$ on
$\mathbb{Z}^n$ (`Geraghty`, Section 2.2 & Section 3.1). -/
def IsDominantOrdWeight {n : ℕ} (lam : Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, i ≤ j → lam j ≤ lam i
/-- Canonical dominant weight staircase $\lambda_i = b + (n - 1 - i)$ with base $b \in
\mathbb{Z}$. -/
def stdStaircaseWeight (n : ℕ) (base : ℤ) : Fin n → ℤ :=
  fun i => base + ((n : ℤ) - 1 - (i : ℤ))
/-- Regular Hodge-Tate shifted weight tuple $h_i(\lambda) = \lambda_{n-1-i} + i$ via `Fin.rev`. -/
def ordHodgeShift {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) : ℤ := lam i.rev + (i : ℤ)
private theorem fin_rev_coe_int {n : ℕ} (i : Fin n) :
    ((i.rev : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  rw [Fin.val_rev]
  omega
/-- Every canonical staircase `stdStaircaseWeight n base` is a dominant cohomological weight. -/
theorem isDominantOrdWeight_stdStaircase (n : ℕ) (base : ℤ) :
    IsDominantOrdWeight (stdStaircaseWeight n base) := by
  intro i j hij
  unfold stdStaircaseWeight
  have hij' : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
  omega
/-- If $\lambda \in \mathbb{Z}^n$ is dominant, then `ordHodgeShift lam` is strictly increasing. -/
theorem strictMono_ordHodgeShift_of_dominant {n : ℕ} {lam : Fin n → ℤ}
    (hdom : IsDominantOrdWeight lam) : StrictMono (ordHodgeShift lam) := by
  intro i j hij
  unfold ordHodgeShift
  have hlam : lam i.rev ≤ lam j.rev := hdom j.rev i.rev (Fin.rev_le_rev.mpr (le_of_lt hij))
  have hij' : (i : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr (Fin.lt_def.mp hij)
  omega
/-- Conversely, if `ordHodgeShift lam` is strictly increasing on `Fin n`, then $\lambda$ is a
dominant cohomological weight staircase. -/
theorem isDominant_of_strictMono_ordHodgeShift {n : ℕ} {lam : Fin n → ℤ}
    (hsm : StrictMono (ordHodgeShift lam)) : IsDominantOrdWeight lam := by
  have hadj : ∀ (d : ℕ) (a b : Fin n), (a : ℕ) + d = (b : ℕ) → lam b ≤ lam a := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      rw [show a = b from Fin.ext (by omega)]
    | succ k ih =>
      intro a b hab
      have hb_lt : (b : ℕ) < n := b.isLt
      let mid : Fin n := ⟨(a : ℕ) + k, by omega⟩
      have hmid_lt_b : mid < b := Fin.lt_def.mpr (by
        change (a : ℕ) + k < (b : ℕ)
        omega)
      have hstep := hsm (Fin.rev_lt_rev.mpr hmid_lt_b)
      unfold ordHodgeShift at hstep
      rw [Fin.rev_rev, Fin.rev_rev] at hstep
      have hbrev := fin_rev_coe_int b
      have hmrev := fin_rev_coe_int mid
      have hmid_val : ((mid : ℕ) : ℤ) = (a : ℤ) + (k : ℤ) := by
        change (((a : ℕ) + k : ℕ) : ℤ) = (a : ℤ) + (k : ℤ)
        omega
      exact le_trans (by omega : lam b ≤ lam mid) (ih a mid rfl)
  exact fun i j hij => hadj ((j : ℕ) - (i : ℕ)) i j (Nat.add_sub_of_le (Fin.le_def.mp hij))
/-- Exact equivalence: `ordHodgeShift lam` is strictly increasing iff $\lambda$ is dominant. -/
theorem strictMono_ordHodgeShift_iff_dominant {n : ℕ} (lam : Fin n → ℤ) :
    StrictMono (ordHodgeShift lam) ↔ IsDominantOrdWeight lam :=
  ⟨isDominant_of_strictMono_ordHodgeShift, strictMono_ordHodgeShift_of_dominant⟩
/-- The canonical staircase `stdStaircaseWeight n base` has strictly increasing Hodge-Tate
shifts. -/
theorem strictMono_ordHodgeShift_stdStaircase (n : ℕ) (base : ℤ) :
    StrictMono (ordHodgeShift (stdStaircaseWeight n base)) :=
  strictMono_ordHodgeShift_of_dominant (isDominantOrdWeight_stdStaircase n base)
/-- Dominant weights yield injective Hodge-Tate shifts with gap $h_j(\lambda) - h_i(\lambda) \ge
j - i$ for $i \le j$. -/
theorem injective_and_gap_ordHodgeShift {n : ℕ} {lam : Fin n → ℤ}
    (hdom : IsDominantOrdWeight lam) {i j : Fin n} (hij : i ≤ j) :
    Function.Injective (ordHodgeShift lam) ∧
    (j : ℤ) - (i : ℤ) ≤ ordHodgeShift lam j - ordHodgeShift lam i := by
  refine ⟨(strictMono_ordHodgeShift_of_dominant hdom).injective, ?_⟩
  unfold ordHodgeShift
  have hlam : lam i.rev ≤ lam j.rev := hdom j.rev i.rev (Fin.rev_le_rev.mpr hij)
  omega

/-- Pure-data carrier of a Borel-ordinary framed local Galois lifting of rank $n$ over a
coefficient ring $R$ with residue ring $k$. -/
structure OrdinaryFramedLifting (G : Type*) [Monoid G] (R : Type*) [CommRing R]
    (k : Type*) [CommRing k] (n : ℕ) where
  /-- Residual representation $\bar{\rho} : G \to \mathrm{GL}_n(k)$. -/
  residualRep : G →* Matrix.GeneralLinearGroup (Fin n) k
  /-- Lifted Borel-adapted representation $\rho : G \to \mathrm{GL}_n(R)$. -/
  liftedRep : G →* Matrix.GeneralLinearGroup (Fin n) R
  /-- Framing basis change $g \in \mathrm{GL}_n(R)$ relating the standard basis to the flag. -/
  framingGL : Matrix.GeneralLinearGroup (Fin n) R
  /-- Lifted diagonal character tuple $(\chi_0, \dots, \chi_{n-1})$ valued in $R^\times$. -/
  inertiaDiag : Fin n → (G →* Rˣ)
  /-- Cohomological weight staircase $\lambda \in \mathbb{Z}^n$. -/
  hodgeWeight : Fin n → ℤ
/-- Trivial inhabited structure on `OrdinaryFramedLifting` via identity homomorphisms and zero
weight. -/
scoped instance instInhabitedOrdinaryFramedLifting
    (G : Type*) [Monoid G] (R : Type*) [CommRing R] (k : Type*) [CommRing k] (n : ℕ) :
    Inhabited (OrdinaryFramedLifting G R k n) := ⟨⟨1, 1, 1, fun _ => 1, 0⟩⟩
/-- Componentwise extensionality for `OrdinaryFramedLifting`. -/
@[scoped ext] theorem ordinaryFramedLifting_ext {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} {L₁ L₂ : OrdinaryFramedLifting G R k n}
    (hres : L₁.residualRep = L₂.residualRep) (hlift : L₁.liftedRep = L₂.liftedRep)
    (hframe : L₁.framingGL = L₂.framingGL) (hdiag : L₁.inertiaDiag = L₂.inertiaDiag)
    (hwt : L₁.hodgeWeight = L₂.hodgeWeight) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr
/-- The framed representation $\sigma \mapsto g \, \rho(\sigma) \, g^{-1}$ in the standard basis. -/
def framedConjugateRep {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} (L : OrdinaryFramedLifting G R k n) :
    G →* Matrix.GeneralLinearGroup (Fin n) R :=
  (MulAut.conj L.framingGL).toMonoidHom.comp L.liftedRep
/-- Explicit matrix formula for `framedConjugateRep` on $\sigma \in G$. -/
theorem framedConjugateRep_apply {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} (L : OrdinaryFramedLifting G R k n) (σ : G) :
    framedConjugateRep L σ = L.framingGL * L.liftedRep σ * L.framingGL⁻¹ := rfl

/-- Geraghty's Borel-ordinarity condition on an `OrdinaryFramedLifting` relative to $\pi : R \to k$:
dominant weight, upper-triangular Borel image, diagonal matching `inertiaDiag`, and reduction modulo
$\pi$ matching `residualRep`. -/
def IsBorelOrdinaryLifting {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} (π : R →+* k)
    (L : OrdinaryFramedLifting G R k n) : Prop :=
  IsDominantOrdWeight L.hodgeWeight ∧
  (∀ σ : G, IsUpperBorelMatrix ((L.liftedRep σ :
    Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) ∧
  (∀ (σ : G) (i : Fin n), borelDiagEntry ((L.liftedRep σ :
    Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i =
    ((L.inertiaDiag i σ : Rˣ) : R)) ∧
  (∀ σ : G, Matrix.map ((L.liftedRep σ :
    Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) π =
    ((L.residualRep σ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k))
/-- Determinant factorization and Hodge-Tate regularity of any Borel-ordinary lifting. -/
theorem det_and_hodgeShift_of_borelOrd {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} {π : R →+* k} {L : OrdinaryFramedLifting G R k n}
    (hL : IsBorelOrdinaryLifting π L) (σ : G) :
    Matrix.det ((L.liftedRep σ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = ∏ i : Fin n, ((L.inertiaDiag i σ : Rˣ) : R) ∧
    StrictMono (ordHodgeShift L.hodgeWeight) := by
  refine ⟨?_, strictMono_ordHodgeShift_of_dominant hL.1⟩
  rw [(det_eq_prod_borelDiagEntry (hL.2.1 σ)).1]
  exact Finset.prod_congr rfl (fun i _ => hL.2.2.1 σ i)
/-- Unipotent Borel gauge change on an `OrdinaryFramedLifting`: conjugates `liftedRep` by
$u = 1 + N$ and right-multiplies `framingGL` by $u^{-1}$. -/
def reframeUnipotentLifting {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} (L : OrdinaryFramedLifting G R k n)
    (N : Matrix (Fin n) (Fin n) R) (hN : IsStrictlyUpperTriangular N) :
    OrdinaryFramedLifting G R k n where
  residualRep := L.residualRep
  liftedRep := (MulAut.conj (unipotentUnitGL hN)).toMonoidHom.comp L.liftedRep
  framingGL := L.framingGL * (unipotentUnitGL hN)⁻¹
  inertiaDiag := L.inertiaDiag
  hodgeWeight := L.hodgeWeight
/-- Unipotent Borel reframing leaves `framedConjugateRep` strictly invariant. -/
theorem framedConjugateRep_reframeUnipotent {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} (L : OrdinaryFramedLifting G R k n)
    (N : Matrix (Fin n) (Fin n) R) (hN : IsStrictlyUpperTriangular N) :
    framedConjugateRep (reframeUnipotentLifting L N hN) = framedConjugateRep L := by
  ext σ i j
  simp only [framedConjugateRep, reframeUnipotentLifting, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, mul_inv_rev, inv_inv]
  have hassoc : L.framingGL * (unipotentUnitGL hN)⁻¹ *
      (unipotentUnitGL hN * L.liftedRep σ * (unipotentUnitGL hN)⁻¹) *
      (unipotentUnitGL hN * L.framingGL⁻¹) = L.framingGL * L.liftedRep σ * L.framingGL⁻¹ := by group
  rw [hassoc]
/-- When $N$ lies in $\ker \pi$, unipotent Borel reframing preserves `IsBorelOrdinaryLifting`. -/
theorem isBorelOrdinary_reframeUnipotent {G : Type*} [Monoid G] {R : Type*} [CommRing R]
    {k : Type*} [CommRing k] {n : ℕ} {π : R →+* k} {L : OrdinaryFramedLifting G R k n}
    (hL : IsBorelOrdinaryLifting π L) {N : Matrix (Fin n) (Fin n) R}
    (hN : IsStrictlyUpperTriangular N) (hNπ : Matrix.map N π = 0) :
    IsBorelOrdinaryLifting π (reframeUnipotentLifting L N hN) := by
  have hone_map : Matrix.map (1 : Matrix (Fin n) (Fin n) R) π = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Matrix.one_apply_ne hij]
  refine ⟨hL.1, ?_, fun σ i => (borelDiagEntry_conj_upperBorel (unipotentUnitGL hN)
    (isUpperBorel_unipotentUnitGL hN) (hL.2.1 σ) i).2.trans (hL.2.2.1 σ i), ?_⟩
  · intro σ
    by_cases hn : 1 ≤ n
    · exact (borelDiagEntry_conj_upperBorel (unipotentUnitGL hN)
        (isUpperBorel_unipotentUnitGL hN) (hL.2.1 σ) ⟨0, hn⟩).1
    · exact fun i => False.elim (hn (Nat.one_le_of_lt i.isLt))
  · intro σ
    let U : Matrix (Fin n) (Fin n) R :=
      (unipotentUnitGL hN : Matrix.GeneralLinearGroup (Fin n) R)
    let Ui : Matrix (Fin n) (Fin n) R :=
      ((unipotentUnitGL hN)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R)
    let Mσ : Matrix (Fin n) (Fin n) R :=
      (L.liftedRep σ : Matrix.GeneralLinearGroup (Fin n) R)
    change Matrix.map (U * Mσ * Ui) π =
      ((L.residualRep σ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)
    have hu_map : Matrix.map U π = 1 := by
      change Matrix.map (1 + N) π = 1
      ext i j
      have hNij : π (N i j) = 0 := by simpa [Matrix.map_apply] using congrFun (congrFun hNπ i) j
      rcases eq_or_ne i j with rfl | hij
      · simp [Matrix.map_apply, hNij]
      · simp [Matrix.map_apply, Matrix.one_apply_ne hij, hNij]
    have hprod : U * Ui = 1 :=
      Matrix.GeneralLinearGroup.coe_mul (unipotentUnitGL hN) (unipotentUnitGL hN)⁻¹ ▸ by simp
    have huinv_map : Matrix.map Ui π = 1 := by
      have hm := congrArg (fun M => Matrix.map M π) hprod
      rw [Matrix.map_mul, hu_map, one_mul, hone_map] at hm
      exact hm
    rw [Matrix.map_mul, Matrix.map_mul, hu_map, huinv_map, one_mul, mul_one]
    exact hL.2.2.2 σ

/-! ### 3. Geraghty's relative dimension formula and universal ordinary coordinate algebra -/
/-- Exact root-space dimension of the unipotent radical $\mathfrak{u}_n$: cardinality of strictly
upper-triangular pairs $\{(i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n \mid i < j\}$. -/
def unipotentDim (n : ℕ) : ℕ :=
  Finset.card (Finset.filter (fun p : Fin n × Fin n => p.1 < p.2) Finset.univ)
/-- Exact root-space dimension of the upper-triangular Borel Lie algebra $\mathfrak{b}_n$:
cardinality of pairs $\{(i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n \mid i \le j\}$. -/
def borelDim (n : ℕ) : ℕ :=
  Finset.card (Finset.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) Finset.univ)

/-- Geraghty's relative dimension $n^2 + [K_v : \mathbb{Q}_p] \dim \mathfrak{u}_n$ of the local
ordinary framed lifting ring $R^{\triangle,\mathrm{ord}}_v$ over $\mathcal{O}$ (`Geraghty`,
Lemma 3.1.4 & Proposition 3.3.3). -/
def geraghtyOrdRelDim (n deg : ℕ) : ℕ := n ^ 2 + deg * unipotentDim n
/-- Decomposition $\dim \mathfrak{b}_n = n + \dim \mathfrak{u}_n$ into torus and unipotent
coordinates. -/
theorem borelDim_eq_add_unipotentDim (n : ℕ) : borelDim n = n + unipotentDim n := by
  unfold borelDim unipotentDim
  have hpart : Finset.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) Finset.univ =
      Finset.filter (fun p : Fin n × Fin n => p.1 = p.2) Finset.univ ∪
      Finset.filter (fun p : Fin n × Fin n => p.1 < p.2) Finset.univ := by
    ext p
    simp [le_iff_eq_or_lt]
  have hdisj : Disjoint
      (Finset.filter (fun p : Fin n × Fin n => p.1 = p.2) Finset.univ)
      (Finset.filter (fun p : Fin n × Fin n => p.1 < p.2) Finset.univ) :=
    Finset.disjoint_filter.mpr (fun _ _ heq hlt => ne_of_lt hlt heq)
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have himg : Finset.filter (fun p : Fin n × Fin n => p.1 = p.2) Finset.univ =
      Finset.image (fun i : Fin n => (i, i)) Finset.univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]
/-- Partition of $\mathrm{Fin}\, n \times \mathrm{Fin}\, n$ into strict upper triangle, strict
lower triangle, and main diagonal: $2 \dim \mathfrak{u}_n + n = n^2$. -/
theorem two_mul_unipotentDim_add_self (n : ℕ) : 2 * unipotentDim n + n = n ^ 2 := by
  have hlower_eq : Finset.card (Finset.filter (fun p : Fin n × Fin n => p.2 < p.1) Finset.univ) =
      unipotentDim n := by
    unfold unipotentDim
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun _ hp => by simpa using hp)
      (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => ⟨(q.2, q.1), by simpa using hq, by simp⟩)
  have huniv : Finset.card (Finset.univ : Finset (Fin n × Fin n)) = n ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
      Finset.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) Finset.univ ∪
      Finset.filter (fun p : Fin n × Fin n => p.2 < p.1) Finset.univ := by
    ext p
    simp [le_or_gt]
  have hdisj : Disjoint
      (Finset.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) Finset.univ)
      (Finset.filter (fun p : Fin n × Fin n => p.2 < p.1) Finset.univ) :=
    Finset.disjoint_filter.mpr (fun _ _ hle hlt => not_lt_of_ge hle hlt)
  rw [hpart, Finset.card_union_of_disjoint hdisj] at huniv
  change borelDim n + Finset.card (Finset.filter (fun p : Fin n × Fin n => p.2 < p.1) Finset.univ) =
      n ^ 2 at huniv
  rw [borelDim_eq_add_unipotentDim, hlower_eq] at huniv
  omega
/-- Parity and exact division-free identity for `unipotentDim`: for $1 \le n$, $n(n - 1)$ is even,
$2 \dim \mathfrak{u}_n = n(n - 1)$, and $\dim \mathfrak{u}_n = n(n - 1)/2$. -/
theorem even_and_two_mul_unipotentDim {n : ℕ} (hn : 1 ≤ n) :
    Even (n * (n - 1)) ∧ 2 * unipotentDim n = n * (n - 1) ∧
    unipotentDim n = n * (n - 1) / 2 := by
  have h2 := two_mul_unipotentDim_add_self n
  have hsub : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  exact ⟨⟨unipotentDim n, by omega⟩, by omega, by omega⟩
/-- Parity, division-free identity, and triangular formula for `borelDim`. -/
theorem borelDim_identities (n : ℕ) :
    Even (n * (n + 1)) ∧ 2 * borelDim n = n * (n + 1) ∧ borelDim n = n * (n + 1) / 2 := by
  have h2 := two_mul_unipotentDim_add_self n
  rw [borelDim_eq_add_unipotentDim]
  have hexp : n ^ 2 + n = n * (n + 1) := by ring
  exact ⟨⟨n + unipotentDim n, by omega⟩, by omega, by omega⟩
/-- Upper bound $\dim \mathfrak{b}_n \le n^2$ and flag variety dimension
$n^2 - \dim \mathfrak{b}_n = \dim \mathfrak{u}_n$. -/
theorem borelDim_le_sq_and_flagDim (n : ℕ) :
    borelDim n ≤ n ^ 2 ∧ n ^ 2 - borelDim n = unipotentDim n := by
  have h2 := two_mul_unipotentDim_add_self n
  rw [borelDim_eq_add_unipotentDim]
  exact ⟨by omega, by omega⟩
/-- Strict positivity of `unipotentDim` for $n \ge 2$ and `borelDim` for $n \ge 1$. -/
theorem unipotentDim_and_borelDim_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < unipotentDim n ∧ 0 < borelDim n := by
  have h2 := (even_and_two_mul_unipotentDim (by omega : 1 ≤ n)).2.1
  have hmul : 2 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 1 ≤ n - 1)
  rw [borelDim_eq_add_unipotentDim]
  exact ⟨by omega, by omega⟩
/-- Euler-characteristic torus balance and division-free doubling formula for
`geraghtyOrdRelDim`. -/
theorem geraghtyOrdRelDim_identities {n : ℕ} (hn : 1 ≤ n) (deg : ℕ) :
    geraghtyOrdRelDim n deg + deg * n = n ^ 2 + deg * borelDim n ∧
    2 * geraghtyOrdRelDim n deg = 2 * n ^ 2 + deg * (n * (n - 1)) ∧
    0 < geraghtyOrdRelDim n deg := by
  unfold geraghtyOrdRelDim
  have hsq : 1 ≤ n ^ 2 := by nlinarith
  refine ⟨?_, ?_, by omega⟩
  · rw [borelDim_eq_add_unipotentDim]
    ring
  · calc
      2 * (n ^ 2 + deg * unipotentDim n) = 2 * n ^ 2 + deg * (2 * unipotentDim n) := by ring
      _ = 2 * n ^ 2 + deg * (n * (n - 1)) := by rw [(even_and_two_mul_unipotentDim hn).2.1]
/-- Lower bound $5 \le \mathrm{geraghtyOrdRelDim}(n, d)$ and strict monotonicity in $d$ for
$n \ge 2$. -/
theorem five_le_and_strictMono_geraghtyOrdRelDim {n deg : ℕ} (hn : 2 ≤ n) (hdeg : 1 ≤ deg) :
    5 ≤ geraghtyOrdRelDim n deg ∧ StrictMono (geraghtyOrdRelDim n) := by
  have hu : 0 < unipotentDim n := (unipotentDim_and_borelDim_pos hn).1
  refine ⟨?_, fun d₁ d₂ hd => ?_⟩
  · unfold geraghtyOrdRelDim
    have hsq : 4 ≤ n ^ 2 := by nlinarith
    have hdu : 1 ≤ deg * unipotentDim n := Nat.mul_le_mul hdeg hu
    omega
  · unfold geraghtyOrdRelDim
    have hmul := Nat.mul_lt_mul_of_pos_right hd hu
    omega
/-- The $i$-th canonical coordinate generator $X_i$ of the formally smooth universal ordinary
framed polynomial model $\mathbb{Z}[X_0, \dots, X_{r-1}]$. -/
noncomputable def ordUniversalCoord (n deg : ℕ) (i : Fin (geraghtyOrdRelDim n deg)) :
    MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ := MvPolynomial.X i
/-- Universal specialization ring homomorphism $\mathbb{Z}[X_0, \dots, X_{r-1}] \to S$. -/
noncomputable def ordSpecializationHom {S : Type*} [CommRing S] (n deg : ℕ)
    (pt : Fin (geraghtyOrdRelDim n deg) → S) :
    MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ →+* S := (MvPolynomial.aeval pt).toRingHom
/-- The augmentation ideal $\ker(\mathrm{ev}_0 : \mathbb{Z}[X_0, \dots, X_{r-1}] \to \mathbb{Z})$
cutting out the trivial framing origin. -/
noncomputable def ordAugmentationIdeal (n deg : ℕ) :
    Ideal (MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ) :=
  RingHom.ker (ordSpecializationHom n deg (fun _ => (0 : ℤ)))
/-- Reduction homomorphism $\mathbb{Z}[X_0, \dots, X_{r-1}] \to (\mathbb{Z}/p^m\mathbb{Z})[X_0,
\dots, X_{r-1}]$ modulo a prime power $p^m$. -/
noncomputable def ordModPrimePowHom (n deg p m : ℕ) :
    MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ →+*
      MvPolynomial (Fin (geraghtyOrdRelDim n deg)) (ZMod (p ^ m)) :=
  MvPolynomial.map (Int.castRingHom (ZMod (p ^ m)))
/-- Evaluating `ordSpecializationHom` on the $i$-th universal coordinate returns `pt i`. -/
@[scoped simp] theorem ordSpecializationHom_coord {S : Type*} [CommRing S] (n deg : ℕ)
    (pt : Fin (geraghtyOrdRelDim n deg) → S) (i : Fin (geraghtyOrdRelDim n deg)) :
    ordSpecializationHom n deg pt (ordUniversalCoord n deg i) = pt i := by
  simp [ordSpecializationHom, ordUniversalCoord]
/-- Injectivity of `ordUniversalCoord`, universal uniqueness of `ordSpecializationHom`, and
surjectivity of the origin augmentation map. -/
theorem ordSpecializationHom_universal {S : Type*} [CommRing S] (n deg : ℕ)
    (pt : Fin (geraghtyOrdRelDim n deg) → S)
    (φ : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ →+* S)
    (hφ : ∀ i, φ (ordUniversalCoord n deg i) = pt i) :
    Function.Injective (ordUniversalCoord n deg) ∧
    φ = ordSpecializationHom n deg pt ∧
    Function.Surjective (ordSpecializationHom n deg (fun _ => (0 : ℤ))) := by
  refine ⟨MvPolynomial.X_injective, ?_, fun z => ⟨MvPolynomial.C z, by simp [ordSpecializationHom]⟩⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [ordSpecializationHom]
  · intro i
    exact (hφ i).trans (ordSpecializationHom_coord n deg pt i).symm
/-- Every universal coordinate variable lies in `ordAugmentationIdeal n deg`, and the coordinate
variables generate the entire augmentation ideal. -/
theorem ordAugmentationIdeal_eq_span (n deg : ℕ) :
    (∀ i, ordUniversalCoord n deg i ∈ ordAugmentationIdeal n deg) ∧
    ordAugmentationIdeal n deg = Ideal.span (Set.range (ordUniversalCoord n deg)) := by
  have hmem : ∀ i, ordUniversalCoord n deg i ∈ ordAugmentationIdeal n deg := fun i => by
    rw [ordAugmentationIdeal, RingHom.mem_ker, ordSpecializationHom_coord]
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · intro f hf
    rw [ordAugmentationIdeal, RingHom.mem_ker] at hf
    have hconst : MvPolynomial.constantCoeff f = 0 := (MvPolynomial.aeval_zero f).symm.trans hf
    rw [MvPolynomial.as_sum f]
    apply Ideal.sum_mem
    intro d _
    by_cases hd0 : d = 0
    · subst hd0
      have hc0 : f.coeff 0 = 0 := hconst
      rw [hc0, map_zero]
      exact Ideal.zero_mem _
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h
        exact hd0 (Finsupp.ext (fun j => not_ne_iff.mp (fun hne => h ⟨j, hne⟩)))
      have hle : Finsupp.single i 1 ≤ d := by
        intro j
        by_cases hij : j = i
        · subst hij
          simpa using Nat.one_le_iff_ne_zero.mpr hi
        · simp [Ne.symm hij]
      have hd_eq : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := add_tsub_cancel_of_le hle
      have hmon : MvPolynomial.monomial d (f.coeff d) = ordUniversalCoord n deg i *
            MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d) := by
        unfold ordUniversalCoord
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hd_eq]
      rw [hmon]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
/-- Characteristic-zero $\mathbb{Z}$-torsion-freeness of the universal ordinary coordinate ring. -/
theorem int_torsionFree_ordSmoothAlg {n deg : ℕ} {c : ℤ} (hc : c ≠ 0)
    {f : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ}
    (hmul : (c : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ) * f = 0) : f = 0 := by
  have hcC : (MvPolynomial.C c : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ) ≠ 0 :=
    fun h0 => hc (by simpa using congrArg MvPolynomial.constantCoeff h0)
  have hC_eq : (c : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ) = MvPolynomial.C c := by simp
  rw [hC_eq] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hcC
/-- $p$-torsion-freeness and $p^m$-torsion-freeness of the universal ordinary coordinate ring
(`Geraghty`, Lemma 3.1.4 & Proposition 3.3.3) for odd primes $p \ge 3$. -/
theorem prime_torsionFree_ordSmoothAlg {n deg p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {f g : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ}
    (hf : (p : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ) * f = 0)
    (hg : ((p : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ) ^ m) * g = 0) :
    f = 0 ∧ g = 0 :=
  ⟨int_torsionFree_ordSmoothAlg (by omega : (p : ℤ) ≠ 0) (by simpa using hf),
   int_torsionFree_ordSmoothAlg (Nat.cast_ne_zero.mpr (pow_ne_zero m hp.out.ne_zero))
     (by simpa using hg)⟩
/-- Reducedness of the universal ordinary coordinate algebra and surjectivity of modulo-$p^m$
reduction `ordModPrimePowHom`. -/
theorem reduced_and_surjective_ordModPrimePow {n deg p m k : ℕ} (hk : 1 ≤ k)
    {f : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ} (hpow : f ^ k = 0) :
    f = 0 ∧ Function.Surjective (ordModPrimePowHom n deg p m) := by
  refine ⟨?_, MvPolynomial.map_surjective _
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod (p ^ m))))⟩
  induction k with
  | zero => omega
  | succ r ih =>
    rw [pow_succ] at hpow
    rcases mul_eq_zero.mp hpow with hr | hf0
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp at hr
      · exact ih hr_pos hr
    · exact hf0

/-! ### 4. Congruent crystalline vs. $p$-ramified Hida specializations and Krull separation -/
/-- Entrywise application of a ring homomorphism $f : R \to S$ preserves Borel and strictly
upper-triangular matrices and commutes with `borelDiagEntry`. -/
theorem isUpperBorelMatrix_map_spec {R S : Type*} [Ring R] [Ring S] {n : ℕ}
    (f : R →+* S) {M N : Matrix (Fin n) (Fin n) R}
    (hM : IsUpperBorelMatrix M) (hN : IsStrictlyUpperTriangular N) (i : Fin n) :
    IsUpperBorelMatrix (Matrix.map M f) ∧
    IsStrictlyUpperTriangular (Matrix.map N f) ∧
    borelDiagEntry (Matrix.map M f) i = f (borelDiagEntry M i) :=
  ⟨fun a b hab => by simp [Matrix.map_apply, hM a b hab],
   fun a b hab => by simp [Matrix.map_apply, hN a b hab], rfl⟩
/-- Crystalline weight-$w$ diagonal inertia character evaluation $((1 + p)^{w_i})^t \in \mathbb{Z}$
on the diamond inertia generator $1 + p$. -/
def crystInertiaDiagEval {n : ℕ} (p : ℕ) (w : Fin n → ℕ) (t : ℕ) (i : Fin n) : ℤ :=
  ((1 + (p : ℤ)) ^ (w i)) ^ t
/-- Finite-order level-$p^m$ ramified Hida-family diagonal inertia evaluation
$((1 + p + k p^m)^{w_i})^t \in \mathbb{Z}$ twisted at prime-power level $p^m$. -/
def hidaRamifiedDiagEval {n : ℕ} (p m : ℕ) (k : ℤ) (w : Fin n → ℕ) (t : ℕ) (i : Fin n) : ℤ :=
  ((1 + (p : ℤ) + k * (p : ℤ) ^ m) ^ (w i)) ^ t
/-- Hida weight-space shifted diagonal inertia evaluation $((1 + p)^{w_i + s p^m})^t \in
\mathbb{Z}$ along a $p^m$-congruent weight shift (`Geraghty`, Proposition 3.3.3). -/
def hidaWeightShiftEval {n : ℕ} (p m s : ℕ) (w : Fin n → ℕ) (t : ℕ) (i : Fin n) : ℤ :=
  ((1 + (p : ℤ)) ^ (w i + s * p ^ m)) ^ t

/-- Strict positivity and multiplicative character laws for `crystInertiaDiagEval` and
`hidaRamifiedDiagEval`. -/
theorem inertiaDiagEval_pos_and_add {n : ℕ} (p m : ℕ) (k : ℤ) (w : Fin n → ℕ)
    (t₁ t₂ : ℕ) (i : Fin n) :
    0 < crystInertiaDiagEval p w t₁ i ∧
    crystInertiaDiagEval p w (t₁ + t₂) i =
      crystInertiaDiagEval p w t₁ i * crystInertiaDiagEval p w t₂ i ∧
    hidaRamifiedDiagEval p m k w (t₁ + t₂) i =
      hidaRamifiedDiagEval p m k w t₁ i * hidaRamifiedDiagEval p m k w t₂ i := by
  refine ⟨?_, pow_add _ t₁ t₂, pow_add _ t₁ t₂⟩
  unfold crystInertiaDiagEval
  positivity

/-- Modulo-$p^m$ congruence and characteristic-zero strict separation between level-$p^m$ ramified
Hida specializations and crystalline weight-$w$ inertia characters. -/
theorem hidaRamified_congruence_and_sep {n : ℕ} {p m : ℕ} {k : ℤ} {w : Fin n → ℕ} {t : ℕ}
    {i : Fin n} (hp : 1 ≤ p) (hk : 1 ≤ k) (hw : 1 ≤ w i) (ht : 1 ≤ t) :
    ((p : ℤ) ^ m) ∣ (hidaRamifiedDiagEval p m k w t i - crystInertiaDiagEval p w t i) ∧
    crystInertiaDiagEval p w t i < hidaRamifiedDiagEval p m k w t i := by
  unfold hidaRamifiedDiagEval crystInertiaDiagEval
  rw [← pow_mul, ← pow_mul]
  have hexp : 1 ≤ w i * t := Nat.mul_le_mul hw ht
  have hp_pos : (0 : ℤ) < ((p : ℤ) ^ m) := by positivity
  have hkp : 0 < k * (p : ℤ) ^ m := mul_pos (by omega) hp_pos
  exact ⟨dvd_trans ⟨k, by ring⟩ (sub_dvd_pow_sub_pow _ _ (w i * t)),
    pow_lt_pow_left₀ (by omega) (by omega) (by omega)⟩
private theorem primePow_succ_dvd_diamond_pow (p m : ℕ) :
    ((p : ℤ) ^ (m + 1)) ∣ ((1 + (p : ℤ)) ^ (p ^ m) - 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rcases ih with ⟨c, hc⟩
    have hstep : (1 + (p : ℤ)) ^ (p ^ (r + 1)) = ((1 + (p : ℤ)) ^ (p ^ r)) ^ p := by
      rw [pow_succ, pow_mul]
    rw [hstep]
    set x : ℤ := (1 + (p : ℤ)) ^ (p ^ r) - 1
    have hx_eq : (1 + (p : ℤ)) ^ (p ^ r) = 1 + x := by omega
    rw [hx_eq]
    have hgeom := geom_sum_mul_one_sub (1 + x) p
    have hsum_eq : (1 + x) ^ p - 1 = x * ∑ j ∈ Finset.range p, (1 + x) ^ j := by linarith [hgeom]
    have hp_dvd_x : (p : ℤ) ∣ ((1 + x) - 1) := ⟨(p : ℤ) ^ r * c, by simpa [hc] using by ring⟩
    have hdecomp : (∑ j ∈ Finset.range p, (1 + x) ^ j) - (p : ℤ) =
        ∑ j ∈ Finset.range p, ((1 + x) ^ j - 1) := by
      rw [Finset.sum_sub_distrib]
      simp
    have hdvd_diff : (p : ℤ) ∣ ((∑ j ∈ Finset.range p, (1 + x) ^ j) - (p : ℤ)) := by
      rw [hdecomp]
      refine Finset.dvd_sum (fun j _ => ?_)
      have hsub_pow : ((1 + x) - 1) ∣ ((1 + x) ^ j - 1) := by
        simpa using sub_dvd_pow_sub_pow (1 + x) 1 j
      exact dvd_trans hp_dvd_x hsub_pow
    rcases hdvd_diff with ⟨q, hq⟩
    have hsum_dvd : ∑ j ∈ Finset.range p, (1 + x) ^ j = (p : ℤ) * (q + 1) := by linarith
    rw [hsum_eq, hsum_dvd, hc]
    exact ⟨c * (q + 1), by ring⟩

private theorem dvd_hidaWeightShift_sub {n : ℕ} (p m s : ℕ) (w : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    ((p : ℤ) ^ (m + 1)) ∣ (hidaWeightShiftEval p m s w t i - crystInertiaDiagEval p w t i) := by
  unfold hidaWeightShiftEval crystInertiaDiagEval
  have hpow_split : ((1 + (p : ℤ)) ^ (w i + s * p ^ m)) ^ t - ((1 + (p : ℤ)) ^ (w i)) ^ t =
      ((1 + (p : ℤ)) ^ (w i)) ^ t * ((((1 + (p : ℤ)) ^ (p ^ m)) ^ (s * t)) - 1) := by
    rw [pow_add, mul_pow, ← pow_mul, ← pow_mul]
    ring
  rw [hpow_split]
  have hdvd_st : ((p : ℤ) ^ (m + 1)) ∣ ((((1 + (p : ℤ)) ^ (p ^ m)) ^ (s * t)) - 1) := by
    simpa using dvd_trans (primePow_succ_dvd_diamond_pow p m)
      (sub_dvd_pow_sub_pow ((1 + (p : ℤ)) ^ (p ^ m)) 1 (s * t))
  exact dvd_mul_of_dvd_right hdvd_st _

/-- Weight-congruence and characteristic-zero separation (`Geraghty`, Proposition 3.3.3) for
$p^m$-shifted Hida weight specializations `hidaWeightShiftEval`. -/
theorem hidaWeightShift_congruence_and_sep {n : ℕ} {p m s : ℕ} {w : Fin n → ℕ} {t : ℕ}
    {i : Fin n} (hp : 1 ≤ p) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ((p : ℤ) ^ (m + 1)) ∣ (hidaWeightShiftEval p m s w t i - crystInertiaDiagEval p w t i) ∧
    crystInertiaDiagEval p w t i < hidaWeightShiftEval p m s w t i := by
  refine ⟨dvd_hidaWeightShift_sub p m s w t i, ?_⟩
  unfold crystInertiaDiagEval hidaWeightShiftEval
  rw [← pow_mul, ← pow_mul]
  have hsp : 1 ≤ s * p ^ m := Nat.mul_le_mul hs (Nat.one_le_pow m p hp)
  have hexp : w i * t < (w i + s * p ^ m) * t := by
    calc
      w i * t < w i * t + 1 * 1 := by omega
      _ ≤ w i * t + (s * p ^ m) * t := Nat.add_le_add_left (Nat.mul_le_mul hsp ht) _
      _ = (w i + s * p ^ m) * t := by ring
  exact pow_lt_pow_right₀ (by omega : (1 : ℤ) < 1 + (p : ℤ)) hexp

/-- Reductions to `ZMod (p ^ m)` and `ZMod (p ^ (m + 1))` identify ramified and weight-shifted
Hida specializations with the crystalline weight-$w$ character. -/
theorem zmod_congruence_hida_cryst {n : ℕ} (p m s : ℕ) (k : ℤ) (w : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    (hidaRamifiedDiagEval p m k w t i : ZMod (p ^ m)) =
      (crystInertiaDiagEval p w t i : ZMod (p ^ m)) ∧
    (hidaWeightShiftEval p m s w t i : ZMod (p ^ (m + 1))) =
      (crystInertiaDiagEval p w t i : ZMod (p ^ (m + 1))) := by
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold hidaRamifiedDiagEval crystInertiaDiagEval
    rw [← pow_mul, ← pow_mul]
    simpa using dvd_trans ⟨k, by ring⟩
      (sub_dvd_pow_sub_pow (1 + (p : ℤ) + k * (p : ℤ) ^ m) (1 + (p : ℤ)) (w i * t))
  · rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using dvd_hidaWeightShift_sub p m s w t i

/-- Prime-power Krull ideal intersection over $\mathbb{Z}$: for $p \ge 2$,
$\bigcap_{m \ge 0} (p^m) = (0)$. -/
theorem iInf_span_primePow_eq_bot {p : ℕ} (hp : 2 ≤ p) :
    (⨅ m : ℕ, Ideal.span {((p : ℤ) ^ m)}) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_iInf] at hx
  rw [Ideal.mem_bot]
  by_contra hx0
  have hmem := Ideal.mem_span_singleton.mp (hx x.natAbs)
  have hdvd_nat : p ^ x.natAbs ∣ x.natAbs := by
    have h1 : (((p ^ x.natAbs : ℕ) : ℤ)).natAbs ∣ x.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (by simpa using hmem)
    simpa using h1
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd_nat
  have hgt := Nat.lt_pow_self (n := x.natAbs) (by omega : 1 < p)
  omega
private theorem eq_of_forall_zmod_primePow_eq {p : ℕ} (hp : 2 ≤ p) {a b : ℤ}
    (h : ∀ m : ℕ, (a : ZMod (p ^ m)) = (b : ZMod (p ^ m))) : a = b := by
  have hmem : a - b ∈ ⨅ m : ℕ, Ideal.span {((p : ℤ) ^ m)} := by
    rw [Ideal.mem_iInf]
    intro m
    rw [Ideal.mem_span_singleton]
    have hm : ((a - b : ℤ) : ZMod (p ^ m)) = 0 := by rw [Int.cast_sub, h m, sub_self]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) (p ^ m)).mp hm
  rw [iInf_span_primePow_eq_bot hp, Ideal.mem_bot] at hmem
  omega

/-- Prime-power reductions collectively separate both integral matrices and elements of the
universal ordinary polynomial algebra $\mathbb{Z}[X_0, \dots, X_{r-1}]$. -/
theorem krull_separation_borel_and_ordPoly {n deg p : ℕ} (hp : 2 ≤ p)
    {A B : Matrix (Fin n) (Fin n) ℤ}
    (hAB : ∀ m : ℕ, Matrix.map A (Int.castRingHom (ZMod (p ^ m))) =
      Matrix.map B (Int.castRingHom (ZMod (p ^ m))))
    {f g : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) ℤ}
    (hfg : ∀ m : ℕ, ordModPrimePowHom n deg p m f = ordModPrimePowHom n deg p m g) :
    A = B ∧ f = g := by
  refine ⟨?_, ?_⟩
  · ext i j
    exact eq_of_forall_zmod_primePow_eq hp (fun m => by
      simpa [Matrix.map_apply] using congrFun (congrFun (hAB m) i) j)
  · ext d
    exact eq_of_forall_zmod_primePow_eq hp (fun m => by
      have hm := congrArg (fun P => P.coeff d) (hfg m)
      simpa [ordModPrimePowHom, MvPolynomial.coeff_map] using hm)

/-! ### 5. Ground realizations in ranks $2$ and $3$ and sharpness counterexamples -/

/-- Closed ground values of `unipotentDim`, `borelDim`, and `geraghtyOrdRelDim` in ranks $2$ and
$3$. -/
theorem borel_unipotent_ground_dims :
    unipotentDim 2 = 1 ∧ borelDim 2 = 3 ∧ unipotentDim 3 = 3 ∧ borelDim 3 = 6 := by
  have hu2 : unipotentDim 2 = 1 := by
    have h := (even_and_two_mul_unipotentDim (by decide : 1 ≤ 2)).2.1
    omega
  have hu3 : unipotentDim 3 = 3 := by
    have h := (even_and_two_mul_unipotentDim (by decide : 1 ≤ 3)).2.1
    omega
  refine ⟨hu2, ?_, hu3, ?_⟩
  · rw [borelDim_eq_add_unipotentDim, hu2]
  · rw [borelDim_eq_add_unipotentDim, hu3]

/-- Closed ground values of Geraghty's relative dimension formula: $(n, d) = (2, 1) \mapsto 5$,
$(2, 2) \mapsto 6$, and $(3, 1) \mapsto 12$. -/
theorem geraghtyOrdRelDim_ground_values :
    geraghtyOrdRelDim 2 1 = 5 ∧ geraghtyOrdRelDim 2 2 = 6 ∧ geraghtyOrdRelDim 3 1 = 12 := by
  have hu := borel_unipotent_ground_dims
  unfold geraghtyOrdRelDim
  rw [hu.1, hu.2.2.1]
  decide
private theorem mat2_eq_of_vals {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01
    | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11
private theorem mat3_eq_of_vals {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01 | ⟨0, _⟩, ⟨2, _⟩ => h02
    | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11 | ⟨1, _⟩, ⟨2, _⟩ => h12
    | ⟨2, _⟩, ⟨0, _⟩ => h20 | ⟨2, _⟩, ⟨1, _⟩ => h21 | ⟨2, _⟩, ⟨2, _⟩ => h22

/-- Upper-triangular rank-$2$ Borel involution $\begin{pmatrix} -1 & 3 \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Z})$ congruent to $\mathrm{diag}(-1, 1)$ modulo $p = 3$. -/
def borelGenRank2Prime3 : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of ![![(-1 : ℤ), 3], ![0, 1]]
  inv := Matrix.of ![![(-1 : ℤ), 3], ![0, 1]]
  val_inv := by exact mat2_eq_of_vals (by decide) (by decide) (by decide) (by decide)
  inv_val := by exact mat2_eq_of_vals (by decide) (by decide) (by decide) (by decide)

/-- Nontrivial unipotent framing matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Z})$. -/
def framingRank2Int : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of ![![(1 : ℤ), 1], ![0, 1]]
  inv := Matrix.of ![![(1 : ℤ), -1], ![0, 1]]
  val_inv := by exact mat2_eq_of_vals (by decide) (by decide) (by decide) (by decide)
  inv_val := by exact mat2_eq_of_vals (by decide) (by decide) (by decide) (by decide)

/-- Closed ground `OrdinaryFramedLifting` in rank $n = 2$ over $\mathbb{Z}$ with residue ring
$\mathbb{Z}/3\mathbb{Z}$ at the odd prime $p = 3$. -/
noncomputable def ordRank2Prime3Int : OrdinaryFramedLifting (Multiplicative ℤ) ℤ (ZMod 3) 2 where
  residualRep := (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))).comp
    (zpowersHom (Matrix.GeneralLinearGroup (Fin 2) ℤ) borelGenRank2Prime3)
  liftedRep := zpowersHom (Matrix.GeneralLinearGroup (Fin 2) ℤ) borelGenRank2Prime3
  framingGL := framingRank2Int
  inertiaDiag := ![zpowersHom ℤˣ (-1), 1]
  hodgeWeight := stdStaircaseWeight 2 0

/-- Upper-triangular rank-$2$ rational Borel generator $\begin{pmatrix} 6 & 5 \\ 0 & 1
\end{pmatrix} \in \mathrm{GL}_2(\mathbb{Q})$ realizing eigenvalue $1 + 5 = 6$ at $p = 5$. -/
noncomputable def borelGenRank2Prime5Rat : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of ![![(6 : ℚ), 5], ![0, 1]]
  inv := Matrix.of ![![(1 / 6 : ℚ), -(5 / 6 : ℚ)], ![0, 1]]
  val_inv := by
    exact mat2_eq_of_vals
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  inv_val := by
    exact mat2_eq_of_vals
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])

/-- Closed ground `OrdinaryFramedLifting` in rank $n = 2$ over $\mathbb{Q}$ at $p = 5$ with
infinite-order rational inertia character $6^m = (1 + 5)^m$ and staircase weight $(3, 0)$. -/
noncomputable def ordRank2Prime5Rat : OrdinaryFramedLifting (Multiplicative ℤ) ℚ ℚ 2 where
  residualRep := zpowersHom (Matrix.GeneralLinearGroup (Fin 2) ℚ) borelGenRank2Prime5Rat
  liftedRep := zpowersHom (Matrix.GeneralLinearGroup (Fin 2) ℚ) borelGenRank2Prime5Rat
  framingGL := Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) framingRank2Int
  inertiaDiag := ![zpowersHom ℚˣ (Units.mk0 6 (by norm_num)), 1]
  hodgeWeight := ![3, 0]

/-- Upper-triangular rank-$3$ integral Borel generator $\begin{pmatrix} -1 & 5 & 0 \\ 0 & 1 & 5 \\
0 & 0 & -1 \end{pmatrix} \in \mathrm{GL}_3(\mathbb{Z})$ at the odd prime $p = 5$. -/
def borelGenRank3Prime5 : Matrix.GeneralLinearGroup (Fin 3) ℤ where
  val := Matrix.of ![![(-1 : ℤ), 5, 0], ![0, 1, 5], ![0, 0, -1]]
  inv := Matrix.of ![![(-1 : ℤ), 5, 25], ![0, 1, 5], ![0, 0, -1]]
  val_inv := by
    exact mat3_eq_of_vals (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  inv_val := by
    exact mat3_eq_of_vals (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Nontrivial rank-$3$ unipotent framing matrix $\begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\
0 & 0 & 1 \end{pmatrix} \in \mathrm{GL}_3(\mathbb{Z})$. -/
def framingRank3Int : Matrix.GeneralLinearGroup (Fin 3) ℤ where
  val := Matrix.of ![![(1 : ℤ), 1, 0], ![0, 1, 1], ![0, 0, 1]]
  inv := Matrix.of ![![(1 : ℤ), -1, 1], ![0, 1, -1], ![0, 0, 1]]
  val_inv := by
    exact mat3_eq_of_vals (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  inv_val := by
    exact mat3_eq_of_vals (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Closed ground `OrdinaryFramedLifting` in rank $n = 3$ over $\mathbb{Z}$ with residue ring
$\mathbb{Z}/5\mathbb{Z}$ at the odd prime $p = 5$ and regular weight $(4, 2, 0)$. -/
noncomputable def ordRank3Prime5Int : OrdinaryFramedLifting (Multiplicative ℤ) ℤ (ZMod 5) 3 where
  residualRep := (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 5))).comp
    (zpowersHom (Matrix.GeneralLinearGroup (Fin 3) ℤ) borelGenRank3Prime5)
  liftedRep := zpowersHom (Matrix.GeneralLinearGroup (Fin 3) ℤ) borelGenRank3Prime5
  framingGL := framingRank3Int
  inertiaDiag := ![zpowersHom ℤˣ (-1), 1, zpowersHom ℤˣ (-1)]
  hodgeWeight := ![4, 2, 0]
private theorem upperBorel_fin2_of_val {R : Type*} [Zero R] {M : Matrix (Fin 2) (Fin 2) R}
    (h10 : M 1 0 = 0) : IsUpperBorelMatrix M
  | ⟨0, _⟩, _, hij => False.elim (Nat.not_lt_zero _ hij)
  | ⟨1, _⟩, ⟨0, _⟩, _ => h10
  | ⟨1, _⟩, ⟨1, _⟩, hij => False.elim (lt_irrefl _ hij)
private theorem upperBorel_fin3_of_vals {R : Type*} [Zero R] {M : Matrix (Fin 3) (Fin 3) R}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) : IsUpperBorelMatrix M
  | ⟨0, _⟩, _, hij => False.elim (Nat.not_lt_zero _ hij)
  | ⟨1, _⟩, ⟨0, _⟩, _ => h10
  | ⟨1, _⟩, ⟨1, _⟩, hij => False.elim (lt_irrefl _ hij)
  | ⟨1, _⟩, ⟨2, _⟩, hij => False.elim (Nat.not_lt_of_gt (by decide : (1 : ℕ) < 2) hij)
  | ⟨2, _⟩, ⟨0, _⟩, _ => h20
  | ⟨2, _⟩, ⟨1, _⟩, _ => h21
  | ⟨2, _⟩, ⟨2, _⟩, hij => False.elim (lt_irrefl _ hij)

/-- Ground verification that `borelGenRank2Prime3`, `framingRank2Int`, and
`borelGenRank2Prime5Rat` lie in the rank-$2$ upper-triangular Borel subgroup. -/
theorem isUpperBorel_ground_rank2_gens :
    IsUpperBorelMatrix (borelGenRank2Prime3 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    IsUpperBorelMatrix (framingRank2Int : Matrix (Fin 2) (Fin 2) ℤ) ∧
    IsUpperBorelMatrix (borelGenRank2Prime5Rat : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨upperBorel_fin2_of_val rfl, upperBorel_fin2_of_val rfl, upperBorel_fin2_of_val rfl⟩

/-- Closed Borel-ordinarity and full-field verification for `ordRank2Prime3Int` at $p = 3$. -/
theorem isBorelOrdinary_ordRank2Prime3Int :
    IsBorelOrdinaryLifting (Int.castRingHom (ZMod 3)) ordRank2Prime3Int ∧
    ((ordRank2Prime3Int.framingGL : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 ∧
    ordHodgeShift ordRank2Prime3Int.hodgeWeight 0 = 0 ∧
    ordHodgeShift ordRank2Prime3Int.hodgeWeight 1 = 2 := by
  have hgen := isUpperBorel_ground_rank2_gens.1
  refine ⟨⟨isDominantOrdWeight_stdStaircase 2 0, ?_, ?_, fun _ => rfl⟩, rfl, by decide, by decide⟩
  · exact fun σ => by simpa [ordRank2Prime3Int] using
      (borelDiagEntry_zpow_gl borelGenRank2Prime3 hgen (-1) 0 rfl σ.toAdd).1
  · intro σ i
    fin_cases i
    · simpa [ordRank2Prime3Int] using
        (borelDiagEntry_zpow_gl borelGenRank2Prime3 hgen (-1) 0 rfl σ.toAdd).2
    · simpa [ordRank2Prime3Int] using
        (borelDiagEntry_zpow_gl borelGenRank2Prime3 hgen 1 1 rfl σ.toAdd).2

/-- Closed Borel-ordinarity and full-field verification for `ordRank2Prime5Rat` over $\mathbb{Q}$
at $p = 5$, exercising `residualRep`, `liftedRep`, `framingGL`, `inertiaDiag`, `hodgeWeight`, and
`framedConjugateRep`. -/
theorem isBorelOrdinary_ordRank2Prime5Rat :
    IsBorelOrdinaryLifting (RingHom.id ℚ) ordRank2Prime5Rat ∧
    (((ordRank2Prime5Rat.inertiaDiag 0 (Multiplicative.ofAdd 1)) : ℚˣ) : ℚ) = 6 ∧
    ((framedConjugateRep ordRank2Prime5Rat (Multiplicative.ofAdd 1) :
      Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 6 ∧
    ordHodgeShift ordRank2Prime5Rat.hodgeWeight 1 = 4 := by
  have hdom : IsDominantOrdWeight ordRank2Prime5Rat.hodgeWeight := by
    unfold IsDominantOrdWeight ordRank2Prime5Rat
    decide
  have hgen := isUpperBorel_ground_rank2_gens.2.2
  refine ⟨⟨hdom, ?_, ?_, ?_⟩, by simp [ordRank2Prime5Rat], ?_, by decide⟩
  · exact fun σ => by simpa [ordRank2Prime5Rat] using
      (borelDiagEntry_zpow_gl borelGenRank2Prime5Rat hgen
        (Units.mk0 6 (by norm_num)) 0 rfl σ.toAdd).1
  · intro σ i
    fin_cases i
    · simpa [ordRank2Prime5Rat] using
        (borelDiagEntry_zpow_gl borelGenRank2Prime5Rat hgen
          (Units.mk0 6 (by norm_num)) 0 rfl σ.toAdd).2
    · simpa [ordRank2Prime5Rat] using
        (borelDiagEntry_zpow_gl borelGenRank2Prime5Rat hgen 1 1 rfl σ.toAdd).2
  · intro σ
    ext a b
    simp [ordRank2Prime5Rat, Matrix.map_apply]
  · have hfb : IsUpperBorelMatrix
        ((ordRank2Prime5Rat.framingGL : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ) := by
      simpa [ordRank2Prime5Rat] using
        (isUpperBorelMatrix_map_spec (Int.castRingHom ℚ)
          isUpperBorel_ground_rank2_gens.2.1 isStrictlyUpperTriangular_zero 0).1
    have hlb : IsUpperBorelMatrix
        (((ordRank2Prime5Rat.liftedRep (Multiplicative.ofAdd 1)) :
          Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
      simpa [ordRank2Prime5Rat] using hgen
    simpa [framedConjugateRep, borelDiagEntry, ordRank2Prime5Rat, borelGenRank2Prime5Rat] using
      (borelDiagEntry_conj_upperBorel ordRank2Prime5Rat.framingGL hfb hlb 0).2

/-- Ground verification that `borelGenRank3Prime5` and `framingRank3Int` lie in the rank-$3$
upper-triangular Borel subgroup. -/
theorem isUpperBorel_ground_rank3_gens :
    IsUpperBorelMatrix (borelGenRank3Prime5 : Matrix (Fin 3) (Fin 3) ℤ) ∧
    IsUpperBorelMatrix (framingRank3Int : Matrix (Fin 3) (Fin 3) ℤ) :=
  ⟨upperBorel_fin3_of_vals rfl rfl rfl, upperBorel_fin3_of_vals rfl rfl rfl⟩

/-- Closed Borel-ordinarity and full-field verification for `ordRank3Prime5Int` in rank $n = 3$
at $p = 5$. -/
theorem isBorelOrdinary_ordRank3Prime5Int :
    IsBorelOrdinaryLifting (Int.castRingHom (ZMod 5)) ordRank3Prime5Int ∧
    ((ordRank3Prime5Int.framingGL : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) 1 2 = 1 ∧
    ordHodgeShift ordRank3Prime5Int.hodgeWeight 0 = 0 ∧
    ordHodgeShift ordRank3Prime5Int.hodgeWeight 2 = 6 := by
  have hdom : IsDominantOrdWeight ordRank3Prime5Int.hodgeWeight := by
    unfold IsDominantOrdWeight ordRank3Prime5Int
    decide
  have hgen := isUpperBorel_ground_rank3_gens.1
  refine ⟨⟨hdom, ?_, ?_, fun _ => rfl⟩, rfl, by decide, by decide⟩
  · exact fun σ => by simpa [ordRank3Prime5Int] using
      (borelDiagEntry_zpow_gl borelGenRank3Prime5 hgen (-1) 0 rfl σ.toAdd).1
  · intro σ i
    fin_cases i
    · simpa [ordRank3Prime5Int] using
        (borelDiagEntry_zpow_gl borelGenRank3Prime5 hgen (-1) 0 rfl σ.toAdd).2
    · simpa [ordRank3Prime5Int] using
        (borelDiagEntry_zpow_gl borelGenRank3Prime5 hgen 1 1 rfl σ.toAdd).2
    · simpa [ordRank3Prime5Int] using
        (borelDiagEntry_zpow_gl borelGenRank3Prime5 hgen (-1) 2 rfl σ.toAdd).2

/-- Combined ground Borel-ordinarity producer across ranks $2$ and $3$ over $\mathbb{Z}$ and
$\mathbb{Q}$. -/
theorem isBorelOrdinary_ground_liftings :
    IsBorelOrdinaryLifting (Int.castRingHom (ZMod 3)) ordRank2Prime3Int ∧
    IsBorelOrdinaryLifting (RingHom.id ℚ) ordRank2Prime5Rat ∧
    IsBorelOrdinaryLifting (Int.castRingHom (ZMod 5)) ordRank3Prime5Int :=
  ⟨isBorelOrdinary_ordRank2Prime3Int.1, isBorelOrdinary_ordRank2Prime5Rat.1,
   isBorelOrdinary_ordRank3Prime5Int.1⟩

/-- Lower-triangular unipotent rank-$2$ matrix $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
def lowerUnitRank2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(1 : ℤ), 0], ![1, 1]]

/-- Upper-triangular unipotent rank-$2$ matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
def upperUnitRank2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(1 : ℤ), 1], ![0, 1]]

/-- Weyl permutation matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in M_2(\mathbb{Z})$. -/
def swapMatrixRank2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(0 : ℤ), 1], ![1, 0]]

/-- Positive invertibility and Borel witnesses for `lowerUnitRank2`, `upperUnitRank2`, and
`swapMatrixRank2`. -/
theorem unit_and_borel_rank2_matrices :
    IsUnit lowerUnitRank2 ∧ IsUpperBorelMatrix upperUnitRank2 ∧ IsUnit swapMatrixRank2 := by
  refine ⟨?_, upperBorel_fin2_of_val rfl, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, show Matrix.det lowerUnitRank2 = 1 by decide]
    exact isUnit_one
  · rw [Matrix.isUnit_iff_isUnit_det, show Matrix.det swapMatrixRank2 = -1 by decide]
    exact Int.isUnit_iff.mpr (Or.inr rfl)

/-- Sharpness (a): without `IsUpperBorelMatrix`, diagonal extraction fails to be multiplicative and
determinant factorization into diagonal entries fails. -/
theorem nonBorel_diag_mul_and_det_failure : ¬ IsUpperBorelMatrix lowerUnitRank2 ∧
    borelDiagEntry (lowerUnitRank2 * upperUnitRank2) 1 ≠
      borelDiagEntry lowerUnitRank2 1 * borelDiagEntry upperUnitRank2 1 ∧
    Matrix.det swapMatrixRank2 ≠ ∏ i : Fin 2, borelDiagEntry swapMatrixRank2 i := by
  refine ⟨?_, by decide, by decide⟩
  intro h
  have h10 := h 1 0 (by decide : (0 : Fin 2) < 1)
  revert h10
  decide

/-- Non-dominant rank-$2$ weight $\lambda = (0, 1)$ violating $\lambda_0 \ge \lambda_1$. -/
def nonDominantWeightRank2 : Fin 2 → ℤ := ![0, 1]

/-- Positive shifted-weight evaluation witness on `nonDominantWeightRank2`. -/
theorem ordHodgeShift_le_nonDominantRank2 :
    ordHodgeShift nonDominantWeightRank2 0 ≤ ordHodgeShift nonDominantWeightRank2 1 := by decide

/-- Sharpness (b): the non-dominant weight $(0, 1)$ produces colliding shifted Hodge-Tate numbers
$h_0 = h_1 = 1$, failing Hodge-Tate regularity (`StrictMono` and `Function.Injective`). -/
theorem nonDominant_hodgeShift_collision : ¬ IsDominantOrdWeight nonDominantWeightRank2 ∧
    ordHodgeShift nonDominantWeightRank2 0 = ordHodgeShift nonDominantWeightRank2 1 ∧
    ¬ StrictMono (ordHodgeShift nonDominantWeightRank2) ∧
    ¬ Function.Injective (ordHodgeShift nonDominantWeightRank2) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · unfold IsDominantOrdWeight
    decide
  · intro hsm
    have hlt := hsm (by decide : (0 : Fin 2) < 1)
    revert hlt
    decide
  · intro hinj
    have heq : (0 : Fin 2) = 1 := hinj (by decide)
    revert heq
    decide

/-- Sharpness (c): in characteristic $p$ (`ZMod p` and the modulo-$p$ special fiber of the ordinary
coordinate algebra), nonzero elements are annihilated by $p$. -/
theorem charP_specialFiber_torsion {n deg p : ℕ} [hp : Fact p.Prime] (hn : 2 ≤ n) :
    (1 : ZMod p) ≠ 0 ∧
    p • (1 : ZMod p) = 0 ∧
    (MvPolynomial.X ⟨0, (geraghtyOrdRelDim_identities (by omega : 1 ≤ n) deg).2.2⟩ :
      MvPolynomial (Fin (geraghtyOrdRelDim n deg)) (ZMod p)) ≠ 0 ∧
    (p : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) (ZMod p)) *
      MvPolynomial.X ⟨0, (geraghtyOrdRelDim_identities (by omega : 1 ≤ n) deg).2.2⟩ = 0 := by
  let idx : Fin (geraghtyOrdRelDim n deg) :=
    ⟨0, (geraghtyOrdRelDim_identities (by omega : 1 ≤ n) deg).2.2⟩
  have hp0 : (p : MvPolynomial (Fin (geraghtyOrdRelDim n deg)) (ZMod p)) = 0 := by
    rw [← MvPolynomial.C_eq_natCast, ZMod.natCast_self p, map_zero]
  refine ⟨one_ne_zero, by simp, MvPolynomial.X_ne_zero idx, ?_⟩
  rw [hp0, zero_mul]

/-- Closed ground instance of special-fiber $3$-torsion at $p = 3$ in rank $n = 2$, $d = 1$. -/
theorem charThree_ordPoly_torsion_rank2 : (1 : ZMod 3) ≠ 0 ∧ (3 : ℕ) • (1 : ZMod 3) = 0 ∧
    (MvPolynomial.X ⟨0, (geraghtyOrdRelDim_identities (by decide : 1 ≤ 2) 1).2.2⟩ :
      MvPolynomial (Fin (geraghtyOrdRelDim 2 1)) (ZMod 3)) ≠ 0 ∧
    (3 : MvPolynomial (Fin (geraghtyOrdRelDim 2 1)) (ZMod 3)) *
      MvPolynomial.X ⟨0, (geraghtyOrdRelDim_identities (by decide : 1 ≤ 2) 1).2.2⟩ = 0 := by
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact charP_specialFiber_torsion (n := 2) (deg := 1) (p := 3) (by decide : 2 ≤ 2)

end NumberTheory.GaloisDeformation.GeraghtyOrdRing
