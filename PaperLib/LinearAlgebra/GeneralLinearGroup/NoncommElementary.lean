module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Noncommutative Elementary Matrices, Diagonal Updates, and Characteristic-Two Swaps

This module develops explicit noncommutative elementary matrix identities and invertible matrices in
$\mathrm{GL}_m(R) = (\mathrm{Mat}_{m \times m}(R))^\times$ over arbitrary (not necessarily
commutative) semirings and rings, complementing Mathlib's commutative `Matrix.transvection` API:

- over any semiring $R$, scalar-matrix multiplication formulas (`Matrix.scalar_mul_eq_smul`,
  `Matrix.scalar_mul_apply`, `Matrix.scalar_mul_single`, `Matrix.single_mul_scalar`), noncommutative
  power laws for elementary unipotent and scalar-plus-nilpotent matrices
  (`Matrix.one_add_single_pow_of_ne`, `Matrix.scalar_add_single_self_pow_of_ne`), and the
  noncommutativity witness `Matrix.not_isMulCommutative_fin_two` for nontrivial $R$;
- over any ring $R$, diagonal-update power laws (`Matrix.one_add_single_sub_one_pow`,
  `Matrix.scalar_add_single_one_sub_pow`) and explicit $\mathrm{GL}_m(R)$ constructors for
  noncommutative elementary transvections (`Matrix.GeneralLinearGroup.noncommTransvection`),
  scalar-shifted transvections (`Matrix.GeneralLinearGroup.scalarTransvection`), single-entry
  diagonal updates (`Matrix.GeneralLinearGroup.diagUpdate`,
  `Matrix.GeneralLinearGroup.scalarDiagUpdate`), involutive off-diagonal swaps
  (`Matrix.GeneralLinearGroup.offDiagSwap`), and three-index nilpotent transvections
  (`Matrix.GeneralLinearGroup.tripleTransvection`);
- over any ring $R$ of characteristic $2$, explicit order-$3$ block swaps
  (`Matrix.GeneralLinearGroup.charTwoBlockSwap`) and characteristic-$2$ inverse, square, and
  fourth-power identities for `tripleTransvection`;
- concrete non-vacuity and exact-order witnesses on `GL (Fin 2) ℤ`, `GL (Fin 2) (ZMod 2)`, and
  `GL (Fin 3) (ZMod 2)`.

## Main declarations

- `Matrix.scalar_mul_eq_smul`, `Matrix.scalar_mul_apply`, `Matrix.scalar_mul_single`,
  `Matrix.single_mul_scalar`: left and right multiplication between scalar matrices and matrix
  units over an arbitrary semiring.
- `Matrix.one_add_single_pow_of_ne`, `Matrix.scalar_add_single_self_pow_of_ne`,
  `Matrix.not_isMulCommutative_fin_two`: noncommutative semiring power identities for off-diagonal
  elementary matrices and noncommutativity of $2 \times 2$ matrix semirings.
- `Matrix.one_add_single_sub_one_pow`, `Matrix.scalar_add_single_one_sub_pow`: noncommutative ring
  power identities for single-entry diagonal perturbations.
- `Matrix.GeneralLinearGroup.noncommTransvection`: elementary transvection
  $I + a E_{ij} \in \mathrm{GL}_m(R)$ over an arbitrary ring $R$ ($i \ne j$).
- `Matrix.GeneralLinearGroup.scalarTransvection`: scalar-shifted transvection
  $u I + a E_{ij} \in \mathrm{GL}_m(R)$ with noncommutative inverse
  $u^{-1} I - u^{-1} a u^{-1} E_{ij}$.
- `Matrix.GeneralLinearGroup.diagUpdate`, `Matrix.GeneralLinearGroup.scalarDiagUpdate`: diagonal
  unit updates $I + (u - 1) E_{ii}$ and $u I + (1 - u) E_{ii}$ in $\mathrm{GL}_m(R)$.
- `Matrix.GeneralLinearGroup.offDiagSwap`: involutive off-diagonal swap
  $I - E_{ii} - E_{jj} + u E_{ij} + u^{-1} E_{ji} \in \mathrm{GL}_m(R)$.
- `Matrix.GeneralLinearGroup.tripleTransvection`: three-index elementary unit
  $I + a E_{ir} + b E_{rj} \in \mathrm{GL}_m(R)$ for pairwise distinct $i, j, r$.
- `Matrix.GeneralLinearGroup.charTwoBlockSwap`,
  `Matrix.GeneralLinearGroup.charTwoBlockSwap_pow_three`,
  `Matrix.GeneralLinearGroup.tripleTransvection_inv_val_of_charP_two`,
  `Matrix.GeneralLinearGroup.tripleTransvection_val_sq_of_charP_two`,
  `Matrix.GeneralLinearGroup.tripleTransvection_pow_four_of_charP_two`: characteristic-$2$
  order-$3$ block swaps and order-$4$ triple transvection laws.
- `Matrix.GeneralLinearGroup.orderOf_noncommTransvection_finTwo_int`,
  `Matrix.GeneralLinearGroup.orderOf_noncommTransvection_finTwo_zmodTwo`,
  `Matrix.GeneralLinearGroup.orderOf_offDiagSwap_finTwo_int`,
  `Matrix.GeneralLinearGroup.orderOf_charTwoBlockSwap_finTwo_zmodTwo`,
  `Matrix.GeneralLinearGroup.orderOf_tripleTransvection_finThree_zmodTwo`: non-vacuity and
  exact-order witnesses over $\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$.
-/

@[expose] public section

namespace Matrix

section SemiringIdentities

variable {m n R : Type*} [Semiring R]

/-- Left multiplication by the scalar matrix `Matrix.scalar m r` agrees with left scalar
multiplication `r • A` over an arbitrary semiring $R$. -/
theorem scalar_mul_eq_smul [Fintype m] [DecidableEq m] (r : R) (A : Matrix m n R) :
    Matrix.scalar m r * A = r • A := by
  rw [scalar_apply, ← smul_eq_diagonal_mul]

/-- Entrywise formula for left multiplication by `Matrix.scalar m r` over an arbitrary semiring
$R$. -/
theorem scalar_mul_apply [Fintype m] [DecidableEq m] (r : R) (A : Matrix m n R) (i : m) (j : n) :
    (Matrix.scalar m r * A) i j = r * A i j := by
  rw [scalar_mul_eq_smul]
  rfl

/-- Left multiplication of a matrix unit `Matrix.single i j a` by `Matrix.scalar m r` scales its
entry on the left by $r$ over an arbitrary semiring $R$. -/
theorem scalar_mul_single [Fintype m] [DecidableEq m] [DecidableEq n] (r : R) (i : m) (j : n)
    (a : R) :
    Matrix.scalar m r * Matrix.single i j a = Matrix.single i j (r * a) := by
  ext x y
  rw [scalar_mul_apply]
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [single, hx, hy]

/-- Right multiplication of a matrix unit `Matrix.single i j a` by `Matrix.scalar n r` scales its
entry on the right by $r$ over an arbitrary semiring $R$. -/
theorem single_mul_scalar [DecidableEq m] [Fintype n] [DecidableEq n] (i : m) (j : n) (a r : R) :
    Matrix.single i j a * Matrix.scalar n r = Matrix.single i j (a * r) := by
  ext x y
  rw [scalar_apply, ← op_smul_eq_mul_diagonal]
  change Matrix.single i j a x y * r = Matrix.single i j (a * r) x y
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [single, hx, hy]

/-- Power law for an off-diagonal elementary matrix $I + a E_{ij}$ over an arbitrary semiring $R$
($i \ne j$). -/
theorem one_add_single_pow_of_ne [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : R)
    (n : ℕ) :
    (1 + Matrix.single i j a) ^ n = 1 + Matrix.single i j (n * a) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one,
      single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_assoc, ← single_add]
    congr 2
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Power law for a scalar-plus-off-diagonal elementary matrix $r I + r E_{ij}$ over an arbitrary
semiring $R$ ($i \ne j$). -/
theorem scalar_add_single_self_pow_of_ne [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (r : R) (n : ℕ) :
    (Matrix.scalar m r + Matrix.single i j r) ^ n =
      Matrix.scalar m (r ^ n) + Matrix.single i j (n * r ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, ← map_mul, ← pow_succ, scalar_mul_single,
      single_mul_scalar, mul_assoc, single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, add_assoc, ← single_add]
    congr 2
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- For every nontrivial semiring $R$, the $2 \times 2$ matrix semiring `Matrix (Fin 2) (Fin 2) R`
is not multiplicatively commutative. -/
theorem not_isMulCommutative_fin_two [Nontrivial R] :
    ¬ IsMulCommutative (Matrix (Fin 2) (Fin 2) R) := by
  intro hcomm
  have hmul :
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R) *
          Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R) =
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R) *
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R) :=
    hcomm.is_comm.comm _ _
  have h00 := congrFun (congrFun hmul 0) 0
  simp at h00

end SemiringIdentities

section RingIdentities

variable {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]

/-- Power law for the single-entry diagonal perturbation $I + (a - 1) E_{ii}$ over an arbitrary
ring $R$. -/
theorem one_add_single_sub_one_pow (i : m) (a : R) (n : ℕ) :
    (1 + Matrix.single i i (a - 1)) ^ n = 1 + Matrix.single i i (a ^ n - 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same, add_assoc, ← single_add]
    congr 2
    rw [pow_succ]
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel

/-- Power law for the complementary scalar diagonal perturbation $a I + (1 - a) E_{ii}$ over an
arbitrary ring $R$. -/
theorem scalar_add_single_one_sub_pow (i : m) (a : R) (n : ℕ) :
    (Matrix.scalar m a + Matrix.single i i (1 - a)) ^ n =
      Matrix.scalar m (a ^ n) + Matrix.single i i (1 - a ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, ← map_mul, ← pow_succ, scalar_mul_single,
      single_mul_scalar, single_mul_single_same, add_assoc, ← single_add]
    congr 2
    rw [pow_succ]
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel

end RingIdentities

namespace GeneralLinearGroup

section RingUnits

variable {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]

/-- Elementary transvection $I + a E_{ij} \in \mathrm{GL}_m(R)$ for distinct indices $i \ne j$
over an arbitrary (not necessarily commutative) ring $R$. -/
def noncommTransvection {i j : m} (hij : i ≠ j) (a : R) : GL m R where
  val := 1 + Matrix.single i j a
  inv := 1 - Matrix.single i j a
  val_inv := by
    simp only [add_mul, mul_sub, one_mul, mul_one, single_mul_single_of_ne _ _ _ _ hij.symm]
    abel
  inv_val := by
    simp only [sub_mul, mul_add, one_mul, mul_one, single_mul_single_of_ne _ _ _ _ hij.symm]
    abel

@[simp]
theorem noncommTransvection_val {i j : m} (hij : i ≠ j) (a : R) :
    (noncommTransvection hij a : Matrix m m R) = 1 + Matrix.single i j a :=
  rfl

/-- Explicit underlying matrix of the inverse of `noncommTransvection hij a`. -/
theorem noncommTransvection_inv_val {i j : m} (hij : i ≠ j) (a : R) :
    (↑(noncommTransvection hij a)⁻¹ : Matrix m m R) = 1 - Matrix.single i j a :=
  rfl

@[simp]
theorem noncommTransvection_zero {i j : m} (hij : i ≠ j) :
    noncommTransvection hij (0 : R) = 1 := by
  ext a b
  simp

@[simp]
theorem noncommTransvection_inv {i j : m} (hij : i ≠ j) (a : R) :
    (noncommTransvection hij a)⁻¹ = noncommTransvection hij (-a) := by
  apply Units.ext
  rw [noncommTransvection_inv_val, noncommTransvection_val, sub_eq_add_neg, single_neg]

@[simp]
theorem noncommTransvection_mul_same {i j : m} (hij : i ≠ j) (a b : R) :
    noncommTransvection hij a * noncommTransvection hij b = noncommTransvection hij (a + b) := by
  apply Units.ext
  simp only [Units.val_mul, noncommTransvection_val, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_assoc, ← single_add]

@[simp]
theorem noncommTransvection_pow {i j : m} (hij : i ≠ j) (a : R) (n : ℕ) :
    noncommTransvection hij a ^ n = noncommTransvection hij (n * a) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, noncommTransvection_val, noncommTransvection_val,
    one_add_single_pow_of_ne hij]

/-- Scalar-shifted elementary transvection $u I + a E_{ij} \in \mathrm{GL}_m(R)$ for $i \ne j$,
$u \in R^\times$, and $a \in R$, with noncommutative inverse $u^{-1} I - u^{-1} a u^{-1} E_{ij}$. -/
def scalarTransvection {i j : m} (hij : i ≠ j) (u : Rˣ) (a : R) : GL m R where
  val := Matrix.scalar m (u : R) + Matrix.single i j a
  inv := Matrix.scalar m (↑u⁻¹ : R) - Matrix.single i j ((↑u⁻¹ : R) * a * (↑u⁻¹ : R))
  val_inv := by
    simp only [add_mul, mul_sub, ← map_mul, Units.mul_inv, map_one, scalar_mul_single,
      single_mul_scalar, single_mul_single_of_ne _ _ _ _ hij.symm, ← mul_assoc (u : R), one_mul]
    abel
  inv_val := by
    simp only [sub_mul, mul_add, ← map_mul, Units.inv_mul, map_one, scalar_mul_single,
      single_mul_scalar, single_mul_single_of_ne _ _ _ _ hij.symm, mul_assoc ((↑u⁻¹ : R) * a),
      mul_one]
    abel

@[simp]
theorem scalarTransvection_val {i j : m} (hij : i ≠ j) (u : Rˣ) (a : R) :
    (scalarTransvection hij u a : Matrix m m R) = Matrix.scalar m (u : R) + Matrix.single i j a :=
  rfl

@[simp]
theorem scalarTransvection_inv_val {i j : m} (hij : i ≠ j) (u : Rˣ) (a : R) :
    (↑(scalarTransvection hij u a)⁻¹ : Matrix m m R) =
      Matrix.scalar m (↑u⁻¹ : R) - Matrix.single i j ((↑u⁻¹ : R) * a * (↑u⁻¹ : R)) :=
  rfl

@[simp]
theorem scalarTransvection_one_eq_noncommTransvection {i j : m} (hij : i ≠ j) (a : R) :
    scalarTransvection hij (1 : Rˣ) a = noncommTransvection hij a := by
  apply Units.ext
  simp

@[simp]
theorem scalarTransvection_zero {i j : m} (hij : i ≠ j) (u : Rˣ) :
    scalarTransvection hij u (0 : R) = Matrix.GeneralLinearGroup.scalar m u := by
  apply Units.ext
  simp

/-- Single-entry diagonal update $I + (u - 1) E_{ii} \in \mathrm{GL}_m(R)$ scaling the $i$-th
coordinate by $u \in R^\times$ and fixing all other coordinates. -/
def diagUpdate (i : m) (u : Rˣ) : GL m R where
  val := 1 + Matrix.single i i ((u : R) - 1)
  inv := 1 + Matrix.single i i ((↑u⁻¹ : R) - 1)
  val_inv := by
    simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same, add_assoc, ← single_add]
    have h : ((u : R) - 1) + (((↑u⁻¹ : R) - 1) + ((u : R) - 1) * ((↑u⁻¹ : R) - 1)) = 0 := by
      simp only [mul_sub, sub_mul, Units.mul_inv, mul_one, one_mul]
      abel
    rw [h, single_zero, add_zero]
  inv_val := by
    simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same, add_assoc, ← single_add]
    have h : ((↑u⁻¹ : R) - 1) + (((u : R) - 1) + ((↑u⁻¹ : R) - 1) * ((u : R) - 1)) = 0 := by
      simp only [mul_sub, sub_mul, Units.inv_mul, mul_one, one_mul]
      abel
    rw [h, single_zero, add_zero]

@[simp]
theorem diagUpdate_val (i : m) (u : Rˣ) :
    (diagUpdate i u : Matrix m m R) = 1 + Matrix.single i i ((u : R) - 1) :=
  rfl

/-- Explicit underlying matrix of the inverse of `diagUpdate i u`. -/
theorem diagUpdate_inv_val (i : m) (u : Rˣ) :
    (↑(diagUpdate i u)⁻¹ : Matrix m m R) = 1 + Matrix.single i i ((↑u⁻¹ : R) - 1) :=
  rfl

@[simp]
theorem diagUpdate_one (i : m) : diagUpdate i (1 : Rˣ) = 1 := by
  apply Units.ext
  simp

@[simp]
theorem diagUpdate_inv (i : m) (u : Rˣ) : (diagUpdate i u)⁻¹ = diagUpdate i u⁻¹ := by
  apply Units.ext
  rfl

@[simp]
theorem diagUpdate_mul (i : m) (u v : Rˣ) :
    diagUpdate i u * diagUpdate i v = diagUpdate i (u * v) := by
  apply Units.ext
  simp only [Units.val_mul, diagUpdate_val, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_same, add_assoc, ← single_add]
  congr 2
  simp only [mul_sub, sub_mul, mul_one, one_mul]
  abel

@[simp]
theorem diagUpdate_pow (i : m) (u : Rˣ) (n : ℕ) :
    diagUpdate i u ^ n = diagUpdate i (u ^ n) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, diagUpdate_val, diagUpdate_val, one_add_single_sub_one_pow,
    Units.val_pow_eq_pow_val]

/-- Complementary scalar diagonal update $u I + (1 - u) E_{ii} \in \mathrm{GL}_m(R)$ fixing the
$i$-th coordinate and scaling all other coordinates by $u \in R^\times$. -/
def scalarDiagUpdate (i : m) (u : Rˣ) : GL m R where
  val := Matrix.scalar m (u : R) + Matrix.single i i (1 - (u : R))
  inv := Matrix.scalar m (↑u⁻¹ : R) + Matrix.single i i (1 - (↑u⁻¹ : R))
  val_inv := by
    simp only [add_mul, mul_add, ← map_mul, Units.mul_inv, map_one, scalar_mul_single,
      single_mul_scalar, single_mul_single_same, add_assoc, ← single_add]
    have h : (1 - (u : R)) * (↑u⁻¹ : R) + ((u : R) * (1 - (↑u⁻¹ : R)) +
        (1 - (u : R)) * (1 - (↑u⁻¹ : R))) = 0 := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, Units.mul_inv]
      abel
    rw [h, single_zero, add_zero]
  inv_val := by
    simp only [add_mul, mul_add, ← map_mul, Units.inv_mul, map_one, scalar_mul_single,
      single_mul_scalar, single_mul_single_same, add_assoc, ← single_add]
    have h : (1 - (↑u⁻¹ : R)) * (u : R) + ((↑u⁻¹ : R) * (1 - (u : R)) +
        (1 - (↑u⁻¹ : R)) * (1 - (u : R))) = 0 := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, Units.inv_mul]
      abel
    rw [h, single_zero, add_zero]

@[simp]
theorem scalarDiagUpdate_val (i : m) (u : Rˣ) :
    (scalarDiagUpdate i u : Matrix m m R) =
      Matrix.scalar m (u : R) + Matrix.single i i (1 - (u : R)) :=
  rfl

/-- Explicit underlying matrix of the inverse of `scalarDiagUpdate i u`. -/
theorem scalarDiagUpdate_inv_val (i : m) (u : Rˣ) :
    (↑(scalarDiagUpdate i u)⁻¹ : Matrix m m R) =
      Matrix.scalar m (↑u⁻¹ : R) + Matrix.single i i (1 - (↑u⁻¹ : R)) :=
  rfl

@[simp]
theorem scalarDiagUpdate_one (i : m) : scalarDiagUpdate i (1 : Rˣ) = 1 := by
  apply Units.ext
  simp

@[simp]
theorem scalarDiagUpdate_inv (i : m) (u : Rˣ) :
    (scalarDiagUpdate i u)⁻¹ = scalarDiagUpdate i u⁻¹ := by
  apply Units.ext
  rfl

@[simp]
theorem scalarDiagUpdate_mul (i : m) (u v : Rˣ) :
    scalarDiagUpdate i u * scalarDiagUpdate i v = scalarDiagUpdate i (u * v) := by
  apply Units.ext
  simp only [Units.val_mul, scalarDiagUpdate_val, add_mul, mul_add, ← map_mul,
    scalar_mul_single, single_mul_scalar, single_mul_single_same, add_assoc, ← single_add]
  congr 2
  simp only [mul_sub, sub_mul, mul_one, one_mul]
  abel

@[simp]
theorem scalarDiagUpdate_pow (i : m) (u : Rˣ) (n : ℕ) :
    scalarDiagUpdate i u ^ n = scalarDiagUpdate i (u ^ n) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, scalarDiagUpdate_val, scalarDiagUpdate_val,
    scalar_add_single_one_sub_pow, Units.val_pow_eq_pow_val]

/-- The involutive off-diagonal swap matrix satisfies $W_{ij}(u)^2 = 1$ over any ring $R$. -/
theorem offDiagSwap_val_mul_self {i j : m} (hij : i ≠ j) (u : Rˣ) :
    (1 - Matrix.single i i (1 : R) - Matrix.single j j 1 +
        Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R)) *
      (1 - Matrix.single i i (1 : R) - Matrix.single j j 1 +
        Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R)) = 1 := by
  set D : Matrix m m R := 1 - Matrix.single i i 1 - Matrix.single j j 1
  set E : Matrix m m R := Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R)
  have hDD : D * D = D := by
    dsimp [D]
    simp only [sub_mul, mul_sub, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm]
    abel
  have hDE : D * E = 0 := by
    dsimp [D, E]
    simp only [sub_mul, mul_add, one_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm]
    abel
  have hED : E * D = 0 := by
    dsimp [D, E]
    simp only [add_mul, mul_sub, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm]
    abel
  have hEE : E * E = Matrix.single i i 1 + Matrix.single j j 1 := by
    dsimp [E]
    simp only [add_mul, mul_add, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm,
      Units.mul_inv, Units.inv_mul, add_zero, zero_add]
    rw [add_comm]
  have hDE_sum :
      1 - Matrix.single i i (1 : R) - Matrix.single j j 1 +
          Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R) = D + E := by
    dsimp [D, E]
    abel
  have hmul : (D + E) * (D + E) = D * D + D * E + (E * D + E * E) := by
    rw [add_mul, mul_add D, mul_add E]
  rw [hDE_sum, hmul, hDD, hDE, hED, hEE]
  dsimp [D]
  abel

/-- Involutive off-diagonal swap
$I - E_{ii} - E_{jj} + u E_{ij} + u^{-1} E_{ji} \in \mathrm{GL}_m(R)$ for distinct indices
$i \ne j$ and a unit $u \in R^\times$ over an arbitrary ring $R$. -/
def offDiagSwap {i j : m} (hij : i ≠ j) (u : Rˣ) : GL m R where
  val := 1 - Matrix.single i i 1 - Matrix.single j j 1 +
    Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R)
  inv := 1 - Matrix.single i i 1 - Matrix.single j j 1 +
    Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R)
  val_inv := offDiagSwap_val_mul_self hij u
  inv_val := offDiagSwap_val_mul_self hij u

@[simp]
theorem offDiagSwap_val {i j : m} (hij : i ≠ j) (u : Rˣ) :
    (offDiagSwap hij u : Matrix m m R) =
      1 - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R) :=
  rfl

/-- Explicit underlying matrix of the inverse of `offDiagSwap hij u`. -/
theorem offDiagSwap_inv_val {i j : m} (hij : i ≠ j) (u : Rˣ) :
    (↑(offDiagSwap hij u)⁻¹ : Matrix m m R) =
      1 - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R) :=
  rfl

@[simp]
theorem offDiagSwap_inv {i j : m} (hij : i ≠ j) (u : Rˣ) :
    (offDiagSwap hij u)⁻¹ = offDiagSwap hij u := by
  apply Units.ext
  rfl

@[simp]
theorem offDiagSwap_sq {i j : m} (hij : i ≠ j) (u : Rˣ) :
    offDiagSwap hij u ^ 2 = 1 := by
  calc
    offDiagSwap hij u ^ 2 = (offDiagSwap hij u)⁻¹ * offDiagSwap hij u := by
      rw [sq, offDiagSwap_inv]
    _ = 1 := inv_mul_cancel _

/-- Three-index elementary unit $I + a E_{ir} + b E_{rj} \in \mathrm{GL}_m(R)$ for pairwise
distinct indices $i, j, r$ over an arbitrary ring $R$, with inverse
$I - a E_{ir} - b E_{rj} + (ab) E_{ij}$. -/
def tripleTransvection {i j r : m} (hij : i ≠ j) (hir : i ≠ r) (hrj : r ≠ j) (a b : R) :
    GL m R where
  val := 1 + Matrix.single i r a + Matrix.single r j b
  inv := 1 - Matrix.single i r a - Matrix.single r j b + Matrix.single i j (a * b)
  val_inv := by
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hir.symm, single_mul_single_of_ne _ _ _ _ hrj.symm,
      single_mul_single_of_ne _ _ _ _ hij.symm]
    abel
  inv_val := by
    simp only [add_mul, sub_mul, mul_add, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hir.symm, single_mul_single_of_ne _ _ _ _ hrj.symm,
      single_mul_single_of_ne _ _ _ _ hij.symm]
    abel

@[simp]
theorem tripleTransvection_val {i j r : m} (hij : i ≠ j) (hir : i ≠ r) (hrj : r ≠ j) (a b : R) :
    (tripleTransvection hij hir hrj a b : Matrix m m R) =
      1 + Matrix.single i r a + Matrix.single r j b :=
  rfl

@[simp]
theorem tripleTransvection_inv_val {i j r : m} (hij : i ≠ j) (hir : i ≠ r) (hrj : r ≠ j)
    (a b : R) :
    (↑(tripleTransvection hij hir hrj a b)⁻¹ : Matrix m m R) =
      1 - Matrix.single i r a - Matrix.single r j b + Matrix.single i j (a * b) :=
  rfl

end RingUnits

section CharTwoUnits

variable {m R : Type*} [Ring R] [CharP R 2]

private lemma two_zsmul_matrix_eq_zero (A : Matrix m m R) : (2 : ℤ) • A = 0 := by
  rw [two_zsmul]
  ext x y
  exact CharTwo.add_self_eq_zero (A x y)

variable [DecidableEq m]

private lemma neg_single_of_charP_two (i j : m) (a : R) :
    -Matrix.single i j a = Matrix.single i j a := by
  rw [single_neg, CharTwo.neg_eq]

variable [Fintype m]

/-- Characteristic-$2$ block swap
$I + E_{jj} + u E_{ij} + u^{-1} E_{ji} \in \mathrm{GL}_m(R)$ of order dividing $3$, whose inverse
is $I + E_{ii} + u E_{ij} + u^{-1} E_{ji}$. -/
def charTwoBlockSwap {i j : m} (hij : i ≠ j) (u : Rˣ) : GL m R where
  val := 1 + Matrix.single j j 1 + Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R)
  inv := 1 + Matrix.single i i 1 + Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R)
  val_inv := by
    have h2 : ∀ A : Matrix m m R, (2 : ℤ) • A = 0 := fun A ↦ by
      rw [two_zsmul]; ext x y; exact CharTwo.add_self_eq_zero (A x y)
    have h4 : ∀ A : Matrix m m R, (4 : ℤ) • A = 0 := fun A ↦ by
      rw [show (4 : ℤ) = 2 * 2 from rfl, mul_zsmul, h2]
    simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm,
      Units.mul_inv, Units.inv_mul, add_zero]
    abel_nf
    simp only [h2, h4, add_zero]
  inv_val := by
    have h2 : ∀ A : Matrix m m R, (2 : ℤ) • A = 0 := fun A ↦ by
      rw [two_zsmul]; ext x y; exact CharTwo.add_self_eq_zero (A x y)
    have h4 : ∀ A : Matrix m m R, (4 : ℤ) • A = 0 := fun A ↦ by
      rw [show (4 : ℤ) = 2 * 2 from rfl, mul_zsmul, h2]
    simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm,
      Units.mul_inv, Units.inv_mul, add_zero]
    abel_nf
    simp only [h2, h4, add_zero]

@[simp]
theorem charTwoBlockSwap_val {i j : m} (hij : i ≠ j) (u : Rˣ) :
    (charTwoBlockSwap hij u : Matrix m m R) =
      1 + Matrix.single j j 1 + Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R) :=
  rfl

@[simp]
theorem charTwoBlockSwap_inv_val {i j : m} (hij : i ≠ j) (u : Rˣ) :
    (↑(charTwoBlockSwap hij u)⁻¹ : Matrix m m R) =
      1 + Matrix.single i i 1 + Matrix.single i j (u : R) + Matrix.single j i (↑u⁻¹ : R) :=
  rfl

/-- Over a ring of characteristic $2$, the square of the underlying matrix of
`charTwoBlockSwap hij u` equals its inverse matrix. -/
theorem charTwoBlockSwap_val_sq {i j : m} (hij : i ≠ j) (u : Rˣ) :
    (charTwoBlockSwap hij u : Matrix m m R) ^ 2 = (↑(charTwoBlockSwap hij u)⁻¹ : Matrix m m R) := by
  have h4 : ∀ A : Matrix m m R, (4 : ℤ) • A = 0 := fun A ↦ by
    rw [show (4 : ℤ) = 2 * 2 from rfl, mul_zsmul, two_zsmul_matrix_eq_zero]
  have h3 : ∀ A : Matrix m m R, (3 : ℤ) • A = A := fun A ↦ by
    rw [show (3 : ℤ) = 2 + 1 from rfl, add_zsmul, two_zsmul_matrix_eq_zero, zero_add, one_zsmul]
  rw [sq, charTwoBlockSwap_val, charTwoBlockSwap_inv_val]
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm,
    Units.mul_inv, Units.inv_mul, add_zero]
  abel_nf
  simp only [h3, h4, zero_add]

@[simp]
theorem charTwoBlockSwap_sq {i j : m} (hij : i ≠ j) (u : Rˣ) :
    charTwoBlockSwap hij u ^ 2 = (charTwoBlockSwap hij u)⁻¹ := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, charTwoBlockSwap_val_sq]

@[simp]
theorem charTwoBlockSwap_pow_three {i j : m} (hij : i ≠ j) (u : Rˣ) :
    charTwoBlockSwap hij u ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, charTwoBlockSwap_sq, inv_mul_cancel]

/-- Over a ring of characteristic $2$, the inverse of `tripleTransvection hij hir hrj a b` has
all positive signs. -/
theorem tripleTransvection_inv_val_of_charP_two {i j r : m} (hij : i ≠ j) (hir : i ≠ r)
    (hrj : r ≠ j) (a b : R) :
    (↑(tripleTransvection hij hir hrj a b)⁻¹ : Matrix m m R) =
      1 + Matrix.single i r a + Matrix.single r j b + Matrix.single i j (a * b) := by
  rw [tripleTransvection_inv_val, sub_eq_add_neg, sub_eq_add_neg, neg_single_of_charP_two,
    neg_single_of_charP_two]

/-- Over a ring of characteristic $2$, the square of `tripleTransvection hij hir hrj a b` reduces
to the single-entry transvection $I + (ab) E_{ij}$. -/
theorem tripleTransvection_val_sq_of_charP_two {i j r : m} (hij : i ≠ j) (hir : i ≠ r)
    (hrj : r ≠ j) (a b : R) :
    (tripleTransvection hij hir hrj a b : Matrix m m R) ^ 2 =
      1 + Matrix.single i j (a * b) := by
  rw [sq, tripleTransvection_val]
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hir.symm, single_mul_single_of_ne _ _ _ _ hrj.symm,
    single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
  abel_nf
  simp only [two_zsmul_matrix_eq_zero, zero_add]

/-- Over a ring of characteristic $2$, every `tripleTransvection` has order dividing $4$. -/
@[simp]
theorem tripleTransvection_pow_four_of_charP_two {i j r : m} (hij : i ≠ j) (hir : i ≠ r)
    (hrj : r ≠ j) (a b : R) :
    tripleTransvection hij hir hrj a b ^ 4 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    tripleTransvection_val_sq_of_charP_two, one_add_single_pow_of_ne hij, Nat.cast_two,
    CharTwo.two_eq_zero, zero_mul, single_zero, add_zero, Units.val_one]

end CharTwoUnits

section Witnesses

/-- Non-vacuity witness: the elementary transvection $I + E_{01}$ in $\mathrm{GL}_2(\mathbb{Z})$
is nontrivial. -/
theorem noncommTransvection_finTwo_int_ne_one :
    noncommTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ) ≠ 1 := by
  intro h
  have h01 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 0 1
  simp at h01

/-- Exact-order witness: $I + E_{01}$ has infinite order (`orderOf = 0`) in
$\mathrm{GL}_2(\mathbb{Z})$. -/
theorem orderOf_noncommTransvection_finTwo_int :
    orderOf (noncommTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)) = 0 := by
  refine orderOf_eq_zero fun hfin ↦ ?_
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rw [noncommTransvection_pow, mul_one] at hpow
  have h01 : n = 0 := by
    simpa using Matrix.ext_iff.mpr (Units.ext_iff.mp hpow) 0 1
  exact hn.ne' h01

/-- Non-vacuity witness: the elementary transvection $I + E_{01}$ in
$\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$ is nontrivial. -/
theorem noncommTransvection_finTwo_zmodTwo_ne_one :
    noncommTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) ≠ 1 := by
  intro h
  have h01 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 0 1
  simp at h01

/-- Exact-order witness: $I + E_{01}$ has exact order $2$ in
$\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$. -/
theorem orderOf_noncommTransvection_finTwo_zmodTwo :
    orderOf (noncommTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2)) = 2 := by
  have h2 : noncommTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) ^ 2 = 1 := by
    rw [noncommTransvection_pow, mul_one]
    have hzero : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hzero, noncommTransvection_zero]
  exact orderOf_eq_prime h2 noncommTransvection_finTwo_zmodTwo_ne_one

/-- Non-vacuity witness: the scalar-shifted transvection $-I + E_{01}$ in
$\mathrm{GL}_2(\mathbb{Z})$ is nontrivial. -/
theorem scalarTransvection_finTwo_int_ne_one :
    scalarTransvection (by decide : (0 : Fin 2) ≠ 1) (-1 : ℤˣ) (1 : ℤ) ≠ 1 := by
  intro h
  have h01 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 0 1
  simp at h01

/-- Non-vacuity witness: the single-entry diagonal update $\mathrm{diag}(-1, 1)$ in
$\mathrm{GL}_2(\mathbb{Z})$ is nontrivial. -/
theorem diagUpdate_finTwo_int_ne_one :
    diagUpdate (0 : Fin 2) (-1 : ℤˣ) ≠ 1 := by
  intro h
  have h00 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 0 0
  simp at h00

/-- Exact-order witness: `diagUpdate 0 (-1)` has exact order $2$ in $\mathrm{GL}_2(\mathbb{Z})$. -/
theorem orderOf_diagUpdate_finTwo_int :
    orderOf (diagUpdate (0 : Fin 2) (-1 : ℤˣ)) = 2 := by
  have h2 : diagUpdate (0 : Fin 2) (-1 : ℤˣ) ^ 2 = 1 := by
    rw [diagUpdate_pow]
    simp
  exact orderOf_eq_prime h2 diagUpdate_finTwo_int_ne_one

/-- Non-vacuity witness: the complementary scalar diagonal update $\mathrm{diag}(1, -1)$ in
$\mathrm{GL}_2(\mathbb{Z})$ is nontrivial. -/
theorem scalarDiagUpdate_finTwo_int_ne_one :
    scalarDiagUpdate (0 : Fin 2) (-1 : ℤˣ) ≠ 1 := by
  intro h
  have h11 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 1 1
  simp at h11

/-- Exact-order witness: `scalarDiagUpdate 0 (-1)` has exact order $2$ in
$\mathrm{GL}_2(\mathbb{Z})$. -/
theorem orderOf_scalarDiagUpdate_finTwo_int :
    orderOf (scalarDiagUpdate (0 : Fin 2) (-1 : ℤˣ)) = 2 := by
  have h2 : scalarDiagUpdate (0 : Fin 2) (-1 : ℤˣ) ^ 2 = 1 := by
    rw [scalarDiagUpdate_pow]
    simp
  exact orderOf_eq_prime h2 scalarDiagUpdate_finTwo_int_ne_one

/-- Non-vacuity witness: the off-diagonal swap in $\mathrm{GL}_2(\mathbb{Z})$ is nontrivial. -/
theorem offDiagSwap_finTwo_int_ne_one :
    offDiagSwap (by decide : (0 : Fin 2) ≠ 1) (1 : ℤˣ) ≠ 1 := by
  intro h
  have h01 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 0 1
  simp at h01

/-- Exact-order witness: `offDiagSwap` with $u = 1$ has exact order $2$ in
$\mathrm{GL}_2(\mathbb{Z})$. -/
theorem orderOf_offDiagSwap_finTwo_int :
    orderOf (offDiagSwap (by decide : (0 : Fin 2) ≠ 1) (1 : ℤˣ)) = 2 :=
  orderOf_eq_prime (offDiagSwap_sq (by decide : (0 : Fin 2) ≠ 1) (1 : ℤˣ))
    offDiagSwap_finTwo_int_ne_one

/-- Non-vacuity witness: the characteristic-$2$ block swap in
$\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$ is nontrivial. -/
theorem charTwoBlockSwap_finTwo_zmodTwo_ne_one :
    charTwoBlockSwap (by decide : (0 : Fin 2) ≠ 1) (1 : (ZMod 2)ˣ) ≠ 1 := by
  intro h
  have h01 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 0 1
  simp at h01

/-- Exact-order witness: `charTwoBlockSwap` with $u = 1$ has exact order $3$ in
$\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$. -/
theorem orderOf_charTwoBlockSwap_finTwo_zmodTwo :
    orderOf (charTwoBlockSwap (by decide : (0 : Fin 2) ≠ 1) (1 : (ZMod 2)ˣ)) = 3 :=
  orderOf_eq_prime (charTwoBlockSwap_pow_three (by decide : (0 : Fin 2) ≠ 1) (1 : (ZMod 2)ˣ))
    charTwoBlockSwap_finTwo_zmodTwo_ne_one

/-- Non-vacuity witness: the three-index transvection $I + E_{01} + E_{12}$ in
$\mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})$ is nontrivial. -/
theorem tripleTransvection_finThree_zmodTwo_ne_one :
    tripleTransvection (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) 1 ≠ 1 := by
  intro h
  have h01 := Matrix.ext_iff.mpr (Units.ext_iff.mp h) 0 1
  simp at h01

/-- Non-vacuity witness: the square of $I + E_{01} + E_{12}$ in
$\mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})$ is still nontrivial. -/
theorem tripleTransvection_finThree_zmodTwo_sq_ne_one :
    tripleTransvection (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) 1 ^ 2 ≠ 1 := by
  intro h
  have hval :
      (tripleTransvection (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
        (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) 1 :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using Units.ext_iff.mp h
  rw [tripleTransvection_val_sq_of_charP_two] at hval
  have h02 := Matrix.ext_iff.mpr hval 0 2
  simp at h02

/-- Exact-order witness: $I + E_{01} + E_{12}$ has exact order $4$ in
$\mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})$. -/
theorem orderOf_tripleTransvection_finThree_zmodTwo :
    orderOf (tripleTransvection (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) 1) = 4 := by
  set g := tripleTransvection (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) 1
  have h4 : g ^ 4 = 1 := tripleTransvection_pow_four_of_charP_two _ _ _ 1 1
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf g :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h4⟩)
  have hne1 : orderOf g ≠ 1 := by
    intro h1
    exact tripleTransvection_finThree_zmodTwo_ne_one (orderOf_eq_one_iff.mp h1)
  have hne2 : orderOf g ≠ 2 := by
    intro h2
    exact tripleTransvection_finThree_zmodTwo_sq_ne_one
      (by simpa [g, h2] using pow_orderOf_eq_one g)
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf g
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd hdvd (by decide)
  · rfl

end Witnesses

end GeneralLinearGroup

end Matrix
