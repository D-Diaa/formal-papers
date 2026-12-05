/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.GradedIncidence
public import TauCeti.LinearAlgebra.Matrix.Triangular
import PaperLib.Order.Extension.LinearExtension

/-!
# Poset-Triangular Matrices, Incidence Representations, and Quasi-Hereditary Cartan Factorizations

Poset upper and lower (uni)triangular matrices over partially ordered index sets, faithful ring and
algebra isomorphisms identifying incidence algebras $I(P; R)$ with poset upper triangular matrices,
finite topological linear extensions, determinant-one unimodularity of poset-unitriangular matrices,
and quasi-hereditary Cartan factorizations and Ringel duality. All results are proved under standard
Lean axioms.

## Main definitions

* `PaperLib.IncidenceAlgebra.toMatrix`, `PaperLib.IncidenceAlgebra.toMatrixRingHom`,
  `PaperLib.IncidenceAlgebra.toPosetUpperTriangularRingEquiv`,
  `PaperLib.IncidenceAlgebra.toPosetUpperTriangularAlgEquiv`: matrix representation and ring/algebra
  isomorphisms of $I(P; R)$ onto poset upper triangular matrices.
* `PaperLib.Matrix.IsPosetUpperTriangular`, `PaperLib.Matrix.IsPosetLowerTriangular`,
  `PaperLib.Matrix.IsPosetUpperUnitriangular`, `PaperLib.Matrix.IsPosetLowerUnitriangular`,
  `PaperLib.Matrix.posetUpperTriangularSubsemiring`, `PaperLib.Matrix.posetUpperTriangularSubring`,
  `PaperLib.Matrix.posetUpperTriangularSubalgebra`: poset-triangular predicates and subobjects.
* `PaperLib.Matrix.IsPosetUpperUnitriangular.invMatrix`,
  `PaperLib.Matrix.IsPosetLowerUnitriangular.invMatrix`: noncommutative poset-unitriangular
  two-sided inversion.
* `PaperLib.Matrix.IsQuasiHereditaryFactorPair`, `PaperLib.Matrix.quasiHereditaryCartan`,
  `PaperLib.Matrix.AdmitsQuasiHereditaryFactorization`, `PaperLib.Matrix.IsBGGSymmetricCartan`,
  `PaperLib.Matrix.tiltingStdComp`, `PaperLib.Matrix.tiltingCostdComp`,
  `PaperLib.Matrix.ringelDualCartan`: quasi-hereditary Cartan factorizations, BGG symmetry,
  tilting compositions, and Ringel dual Cartan matrices.

## Main results

* `PaperLib.IncidenceAlgebra.toMatrix_injective`, `PaperLib.IncidenceAlgebra.range_toMatrix`,
  `PaperLib.IncidenceAlgebra.isUnitriangular_iff_toMatrix`: faithful representation of $I(P; R)$
  onto poset upper triangular matrices.
* `PaperLib.Matrix.IsPosetUpperTriangular.det_eq_prod_diag`,
  `PaperLib.Matrix.IsPosetUpperUnitriangular.det_eq_one`,
  `PaperLib.Matrix.IsPosetLowerUnitriangular.det_eq_one`: finite linear extensions and
  determinant-one unimodularity.
* `PaperLib.Matrix.IsQuasiHereditaryFactorPair.cartan_eq_iff`,
  `PaperLib.Matrix.isBGGSymmetricCartan_iff_admits_and_isSymm`,
  `PaperLib.Matrix.IsPosetUpperUnitriangular.tfae_mul_transpose_self_eq_one`,
  `PaperLib.Matrix.IsQuasiHereditaryFactorPair.euler_congruence_ringelDualCartan`,
  `PaperLib.Matrix.IsQuasiHereditaryFactorPair.reconstruct_from_ringelDualCartan`: uniqueness, BGG
  diagonal rigidity, homological Euler congruence, and Ringel dual reconstruction.

## References

* E. Cline, B. Parshall, and L. Scott, *Integral and graded quasi-hereditary algebras, I*,
  J. Algebra **131** (1990), no. 1, 126–160, `doi:10.1016/0021-8693(90)90169-o`.
* V. Dlab and C. M. Ringel, *Quasi-hereditary algebras*, Illinois J. Math. **33** (1989), no. 2,
  280–291, `doi:10.1215/ijm/1255988725`.
* C. M. Ringel, *The category of modules with good filtrations over a quasi-hereditary algebra has
  almost split sequences*, Math. Z. **208** (1991), no. 1, 209–223, `doi:10.1007/bf02571521`.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, `doi:10.1007/978-3-642-59101-3`.
* R. P. Stanley (with S. Fomin), *Enumerative Combinatorics*, Vol. 2, Cambridge University Press,
  1999, `doi:10.1017/cbo9780511609589`.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Cambridge University Press, 2006, `doi:10.1017/cbo9780511614309`.
-/

public section

open Finset OrderDual
open IncidenceAlgebra hiding zero_apply add_apply mul_apply
open scoped Matrix

namespace PaperLib

/-! ### Part 1: Incidence Matrix Representation and Poset-Triangular Matrices -/

namespace IncidenceAlgebra

section ToMatrixDefs
variable {R P : Type*} [Zero R] [LE P]
/-- Matrix representation $\mathrm{Mat}(f) \in \mathrm{Mat}_{P \times P}(R)$ of $f \in I(P; R)$. -/
def toMatrix (f : IncidenceAlgebra R P) : Matrix P P R := Matrix.of fun x y ↦ f x y

/-- Definitional expansion of `PaperLib.IncidenceAlgebra.toMatrix`. -/
lemma toMatrix_def (f : IncidenceAlgebra R P) : toMatrix f = Matrix.of fun x y ↦ f x y := by
  rw [toMatrix]

@[simp, grind =] lemma toMatrix_apply (f : IncidenceAlgebra R P) (x y : P) :
    toMatrix f x y = f x y := by rw [toMatrix, Matrix.of_apply]

/-- `PaperLib.IncidenceAlgebra.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (R := R) (P := P)) := fun f g h ↦ by
  ext x y; simpa [toMatrix_apply] using congr_fun (congr_fun h x) y

@[simp, grind =] lemma toMatrix_inj {f g : IncidenceAlgebra R P} :
    toMatrix f = toMatrix g ↔ f = g := toMatrix_injective.eq_iff

@[simp] lemma toMatrix_zero : toMatrix (0 : IncidenceAlgebra R P) = 0 := by
  ext x y; simp [_root_.IncidenceAlgebra.zero_apply]
end ToMatrixDefs

section ToMatrixAlgebraic
variable {R P : Type*}
@[simp] lemma toMatrix_add [AddZeroClass R] [LE P] (f g : IncidenceAlgebra R P) :
    toMatrix (f + g) = toMatrix f + toMatrix g := by
  ext x y; simp [_root_.IncidenceAlgebra.add_apply]

@[simp] lemma toMatrix_one [Zero R] [One R] [Preorder P] [DecidableEq P] :
    toMatrix (1 : IncidenceAlgebra R P) = 1 := by ext x y; simp [Matrix.one_apply]

/-- Over a finite locally finite partial order, `toMatrix` sends convolution to matrix product. -/
@[simp] theorem toMatrix_mul [NonUnitalNonAssocSemiring R] [PartialOrder P] [LocallyFiniteOrder P]
    [Fintype P] (f g : IncidenceAlgebra R P) :
    toMatrix (f * g) = toMatrix f * toMatrix g := by
  ext x y; simp only [toMatrix_apply, _root_.IncidenceAlgebra.mul_apply, Matrix.mul_apply]
  refine Finset.sum_subset (Finset.subset_univ (Icc x y)) fun z _ hz ↦ ?_
  rcases not_and_or.mp (mem_Icc.not.mp hz) with hxz | hzy
  · rw [apply_eq_zero_of_not_le hxz, zero_mul]
  · rw [apply_eq_zero_of_not_le hzy, mul_zero]

/-- `PaperLib.IncidenceAlgebra.toMatrix` bundled as a unital ring homomorphism. -/
def toMatrixRingHom (R P : Type*) [NonAssocSemiring R] [PartialOrder P] [LocallyFiniteOrder P]
    [Fintype P] [DecidableEq P] : IncidenceAlgebra R P →+* Matrix P P R :=
  { toFun := toMatrix, map_one' := toMatrix_one, map_mul' := toMatrix_mul,
    map_zero' := toMatrix_zero, map_add' := toMatrix_add }

@[simp, grind =] lemma toMatrixRingHom_apply [NonAssocSemiring R] [PartialOrder P]
    [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] (f : IncidenceAlgebra R P) :
    toMatrixRingHom R P f = toMatrix f := by rw [toMatrixRingHom]; rfl
end ToMatrixAlgebraic

end IncidenceAlgebra

namespace Matrix

section PosetTriangularDefs
variable {P R : Type*}
/-- $M \in \mathrm{Mat}_{P \times P}(R)$ is poset upper triangular if $M_{x, y} = 0$ for
$x \not\le y$. -/
def IsPosetUpperTriangular [LE P] [Zero R] (M : Matrix P P R) : Prop :=
  ∀ ⦃x y : P⦄, ¬ x ≤ y → M x y = 0

/-- Definitional expansion of `PaperLib.Matrix.IsPosetUpperTriangular`. -/
lemma isPosetUpperTriangular_def [LE P] [Zero R] (M : Matrix P P R) :
    IsPosetUpperTriangular M = (∀ ⦃x y : P⦄, ¬ x ≤ y → M x y = 0) := by
  rw [IsPosetUpperTriangular]

@[grind =] lemma isPosetUpperTriangular_iff [LE P] [Zero R] {M : Matrix P P R} :
    IsPosetUpperTriangular M ↔ ∀ ⦃x y : P⦄, ¬ x ≤ y → M x y = 0 := by
  rw [IsPosetUpperTriangular]

/-- $M \in \mathrm{Mat}_{P \times P}(R)$ is poset lower triangular if $M_{x, y} = 0$ for
$y \not\le x$. -/
def IsPosetLowerTriangular [LE P] [Zero R] (M : Matrix P P R) : Prop :=
  ∀ ⦃x y : P⦄, ¬ y ≤ x → M x y = 0

/-- Definitional expansion of `PaperLib.Matrix.IsPosetLowerTriangular`. -/
lemma isPosetLowerTriangular_def [LE P] [Zero R] (M : Matrix P P R) :
    IsPosetLowerTriangular M = (∀ ⦃x y : P⦄, ¬ y ≤ x → M x y = 0) := by
  rw [IsPosetLowerTriangular]

@[grind =] lemma isPosetLowerTriangular_iff [LE P] [Zero R] {M : Matrix P P R} :
    IsPosetLowerTriangular M ↔ ∀ ⦃x y : P⦄, ¬ y ≤ x → M x y = 0 := by
  rw [IsPosetLowerTriangular]

/-- $M \in \mathrm{Mat}_{P \times P}(R)$ is poset upper unitriangular if it is poset upper
triangular and $M_{x, x} = 1$ for all $x \in P$. -/
def IsPosetUpperUnitriangular [LE P] [Zero R] [One R] (M : Matrix P P R) : Prop :=
  IsPosetUpperTriangular M ∧ ∀ x : P, M x x = 1

/-- Definitional expansion of `PaperLib.Matrix.IsPosetUpperUnitriangular`. -/
lemma isPosetUpperUnitriangular_def [LE P] [Zero R] [One R] (M : Matrix P P R) :
    IsPosetUpperUnitriangular M = (IsPosetUpperTriangular M ∧ ∀ x : P, M x x = 1) := by
  rw [IsPosetUpperUnitriangular]

@[grind =] lemma isPosetUpperUnitriangular_iff [LE P] [Zero R] [One R] {M : Matrix P P R} :
    IsPosetUpperUnitriangular M ↔ IsPosetUpperTriangular M ∧ ∀ x : P, M x x = 1 := by
  rw [IsPosetUpperUnitriangular]

/-- $M \in \mathrm{Mat}_{P \times P}(R)$ is poset lower unitriangular if it is poset lower
triangular and $M_{x, x} = 1$ for all $x \in P$. -/
def IsPosetLowerUnitriangular [LE P] [Zero R] [One R] (M : Matrix P P R) : Prop :=
  IsPosetLowerTriangular M ∧ ∀ x : P, M x x = 1

/-- Definitional expansion of `PaperLib.Matrix.IsPosetLowerUnitriangular`. -/
lemma isPosetLowerUnitriangular_def [LE P] [Zero R] [One R] (M : Matrix P P R) :
    IsPosetLowerUnitriangular M = (IsPosetLowerTriangular M ∧ ∀ x : P, M x x = 1) := by
  rw [IsPosetLowerUnitriangular]

@[grind =] lemma isPosetLowerUnitriangular_iff [LE P] [Zero R] [One R] {M : Matrix P P R} :
    IsPosetLowerUnitriangular M ↔ IsPosetLowerTriangular M ∧ ∀ x : P, M x x = 1 := by
  rw [IsPosetLowerUnitriangular]
end PosetTriangularDefs

/-! ### Part 2: Linear Orders, Transpose, OrderDual, and Incidence Subalgebras -/

section LinearAndDualBridges
variable {P R : Type*}
/-- On a linear order, poset upper triangularity coincides with `Matrix.IsUpperTriangular`. -/
theorem isPosetUpperTriangular_iff_isUpperTriangular [LinearOrder P] [Zero R] {M : Matrix P P R} :
    IsPosetUpperTriangular M ↔ M.IsUpperTriangular :=
  ⟨fun h _ _ hyx ↦ h (not_le_of_gt hyx), fun h _ _ hxy ↦ h (lt_of_not_ge hxy)⟩

/-- On a linear order, poset lower triangularity coincides with `Matrix.IsLowerTriangular`. -/
theorem isPosetLowerTriangular_iff_isLowerTriangular [LinearOrder P] [Zero R] {M : Matrix P P R} :
    IsPosetLowerTriangular M ↔ M.IsLowerTriangular :=
  ⟨fun h _ _ hxy ↦ h (not_le_of_gt hxy), fun h _ _ hyx ↦ h (lt_of_not_ge hyx)⟩

/-- On a linear order, poset upper unitriangularity coincides with `Matrix.IsUpperUnitriangular`. -/
theorem isPosetUpperUnitriangular_iff_isUpperUnitriangular [LinearOrder P] [Zero R] [One R]
    {M : Matrix P P R} : IsPosetUpperUnitriangular M ↔ M.IsUpperUnitriangular := by
  rw [isPosetUpperUnitriangular_iff, Matrix.isUpperUnitriangular_def,
    isPosetUpperTriangular_iff_isUpperTriangular]

/-- Transposition exchanges poset upper triangularity and poset lower triangularity. -/
@[simp, grind =] theorem isPosetLowerTriangular_transpose_iff [LE P] [Zero R] {M : Matrix P P R} :
    IsPosetLowerTriangular Mᵀ ↔ IsPosetUpperTriangular M :=
  ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hyx ↦ h hyx⟩

/-- Transposition exchanges poset lower triangularity and poset upper triangularity. -/
@[simp, grind =] theorem isPosetUpperTriangular_transpose_iff [LE P] [Zero R] {M : Matrix P P R} :
    IsPosetUpperTriangular Mᵀ ↔ IsPosetLowerTriangular M :=
  ⟨fun h _ _ hyx ↦ h hyx, fun h _ _ hxy ↦ h hxy⟩

/-- Transposition exchanges poset upper unitriangularity and poset lower unitriangularity. -/
@[simp, grind =] theorem isPosetLowerUnitriangular_transpose_iff [LE P] [Zero R] [One R]
    {M : Matrix P P R} : IsPosetLowerUnitriangular Mᵀ ↔ IsPosetUpperUnitriangular M := by
  simp [isPosetLowerUnitriangular_iff, isPosetUpperUnitriangular_iff]

/-- Transposition exchanges poset lower unitriangularity and poset upper unitriangularity. -/
@[simp, grind =] theorem isPosetUpperUnitriangular_transpose_iff [LE P] [Zero R] [One R]
    {M : Matrix P P R} : IsPosetUpperUnitriangular Mᵀ ↔ IsPosetLowerUnitriangular M := by
  simp [isPosetUpperUnitriangular_iff, isPosetLowerUnitriangular_iff]

/-- $M$ on $P$ is poset lower triangular iff $M$ reindexed to $P^{\mathrm{op}}$ is poset upper
triangular. -/
@[grind =] theorem isPosetLowerTriangular_iff_orderDual [LE P] [Zero R] {M : Matrix P P R} :
    IsPosetLowerTriangular M ↔ IsPosetUpperTriangular (M.reindex toDual toDual) :=
  ⟨fun h _ _ hxy ↦ h hxy, fun h x y hyx ↦ h (x := toDual x) (y := toDual y) hyx⟩

/-- $M$ on $P$ is poset lower unitriangular iff $M$ reindexed to $P^{\mathrm{op}}$ is poset upper
unitriangular. -/
@[grind =] theorem isPosetLowerUnitriangular_iff_orderDual [LE P] [Zero R] [One R]
    {M : Matrix P P R} :
    IsPosetLowerUnitriangular M ↔ IsPosetUpperUnitriangular (M.reindex toDual toDual) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨isPosetLowerTriangular_iff_orderDual.mp h1, fun x ↦ h2 (ofDual x)⟩,
   fun ⟨h1, h2⟩ ↦ ⟨isPosetLowerTriangular_iff_orderDual.mpr h1, fun x ↦ h2 (toDual x)⟩⟩
end LinearAndDualBridges

section ClosureAndSubobjects
variable {P R : Type*}
private lemma isPosetUpperTriangular_one [Preorder P] [DecidableEq P] [Zero R] [One R] :
    IsPosetUpperTriangular (1 : Matrix P P R) :=
  fun _ _ hxy ↦ Matrix.one_apply_ne fun h ↦ hxy h.le

private lemma isPosetUpperTriangular_mul [Preorder P] [Fintype P] [NonUnitalNonAssocSemiring R]
    {M N : Matrix P P R} (hM : IsPosetUpperTriangular M) (hN : IsPosetUpperTriangular N) :
    IsPosetUpperTriangular (M * N) := fun x y hxy ↦ by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hxz : x ≤ z
  · rw [@hN z y fun hzy ↦ hxy (hxz.trans hzy), mul_zero]
  · rw [@hM x z hxz, zero_mul]

/-- The identity matrix is poset upper unitriangular. -/
lemma IsPosetUpperUnitriangular.one [Preorder P] [DecidableEq P] [Zero R] [One R] :
    IsPosetUpperUnitriangular (1 : Matrix P P R) :=
  ⟨isPosetUpperTriangular_one, Matrix.one_apply_eq⟩

/-- The identity matrix is poset lower unitriangular. -/
lemma IsPosetLowerUnitriangular.one [Preorder P] [DecidableEq P] [Zero R] [One R] :
    IsPosetLowerUnitriangular (1 : Matrix P P R) := by
  rw [← isPosetUpperUnitriangular_transpose_iff, Matrix.transpose_one]
  exact IsPosetUpperUnitriangular.one

/-- Poset upper unitriangular matrices over a finite partial order are closed under products. -/
theorem IsPosetUpperUnitriangular.mul [PartialOrder P] [Fintype P] [NonAssocSemiring R]
    {M N : Matrix P P R} (hM : IsPosetUpperUnitriangular M) (hN : IsPosetUpperUnitriangular N) :
    IsPosetUpperUnitriangular (M * N) := by
  refine ⟨isPosetUpperTriangular_mul hM.1 hN.1, fun x ↦ ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [hM.2 x, hN.2 x, one_mul]
  · intro z _ hzx; by_cases hxz : x ≤ z
    · rw [@hN.1 z x fun h ↦ hzx (le_antisymm h hxz), mul_zero]
    · rw [@hM.1 x z hxz, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ x)).elim

/-- Poset upper unitriangular matrices over a finite partial order are closed under powers. -/
theorem IsPosetUpperUnitriangular.pow [PartialOrder P] [Fintype P] [DecidableEq P] [Semiring R]
    {M : Matrix P P R} (hM : IsPosetUpperUnitriangular M) (k : ℕ) :
    IsPosetUpperUnitriangular (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsPosetUpperUnitriangular.one
  | succ k ih => rw [pow_succ]; exact ih.mul hM

/-- Poset lower unitriangular matrices over a finite partial order are closed under products. -/
theorem IsPosetLowerUnitriangular.mul [PartialOrder P] [Fintype P] [NonAssocSemiring R]
    {M N : Matrix P P R} (hM : IsPosetLowerUnitriangular M) (hN : IsPosetLowerUnitriangular N) :
    IsPosetLowerUnitriangular (M * N) := by
  rw [isPosetLowerUnitriangular_iff_orderDual] at hM hN ⊢
  simpa [Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using hM.mul hN

/-- Poset lower unitriangular matrices over a finite partial order are closed under powers. -/
theorem IsPosetLowerUnitriangular.pow [PartialOrder P] [Fintype P] [DecidableEq P] [Semiring R]
    {M : Matrix P P R} (hM : IsPosetLowerUnitriangular M) (k : ℕ) :
    IsPosetLowerUnitriangular (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsPosetLowerUnitriangular.one
  | succ k ih => rw [pow_succ]; exact ih.mul hM

/-- The subsemiring of poset upper triangular matrices inside $\mathrm{Mat}_{P \times P}(R)$. -/
def posetUpperTriangularSubsemiring (P R : Type*) [Preorder P] [Fintype P] [DecidableEq P]
    [NonAssocSemiring R] : Subsemiring (Matrix P P R) where
  carrier := {M | IsPosetUpperTriangular M}
  mul_mem' := isPosetUpperTriangular_mul
  one_mem' := isPosetUpperTriangular_one
  add_mem' hM hN x y h := by rw [Matrix.add_apply, hM h, hN h, add_zero]
  zero_mem' _ _ _ := rfl

@[simp, grind =] lemma mem_posetUpperTriangularSubsemiring_iff [Preorder P] [Fintype P]
    [DecidableEq P] [NonAssocSemiring R] {M : Matrix P P R} :
    M ∈ posetUpperTriangularSubsemiring P R ↔ IsPosetUpperTriangular M := by
  rw [posetUpperTriangularSubsemiring]; rfl

/-- The subring of poset upper triangular matrices inside $\mathrm{Mat}_{P \times P}(R)$. -/
def posetUpperTriangularSubring (P R : Type*) [Preorder P] [Fintype P] [DecidableEq P]
    [NonAssocRing R] : Subring (Matrix P P R) where
  __ := posetUpperTriangularSubsemiring P R
  neg_mem' hM x y h := by rw [Matrix.neg_apply, hM h, neg_zero]

@[simp, grind =] lemma mem_posetUpperTriangularSubring_iff [Preorder P] [Fintype P] [DecidableEq P]
    [NonAssocRing R] {M : Matrix P P R} :
    M ∈ posetUpperTriangularSubring P R ↔ IsPosetUpperTriangular M := by
  rw [posetUpperTriangularSubring]; rfl

/-- The $S$-subalgebra of poset upper triangular matrices inside $\mathrm{Mat}_{P \times P}(R)$. -/
def posetUpperTriangularSubalgebra (S P R : Type*) [Preorder P] [Fintype P] [DecidableEq P]
    [CommSemiring S] [Semiring R] [Algebra S R] : Subalgebra S (Matrix P P R) where
  __ := posetUpperTriangularSubsemiring P R
  algebraMap_mem' r x y h := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, isPosetUpperTriangular_one h, smul_zero]

@[simp, grind =] lemma mem_posetUpperTriangularSubalgebra_iff {S : Type*} [Preorder P] [Fintype P]
    [DecidableEq P] [CommSemiring S] [Semiring R] [Algebra S R] {M : Matrix P P R} :
    M ∈ posetUpperTriangularSubalgebra S P R ↔ IsPosetUpperTriangular M := by
  rw [posetUpperTriangularSubalgebra]; rfl
end ClosureAndSubobjects

end Matrix

namespace IncidenceAlgebra

section MatrixEquivalences
variable {S R P : Type*}
private lemma isPosetUpperTriangular_toMatrix [Zero R] [LE P] (f : IncidenceAlgebra R P) :
    Matrix.IsPosetUpperTriangular (toMatrix f) :=
  fun x y hxy ↦ by rw [toMatrix_apply, apply_eq_zero_of_not_le hxy]

/-- The image of `PaperLib.IncidenceAlgebra.toMatrix` is the set of poset upper triangular
matrices. -/
theorem range_toMatrix [Zero R] [LE P] :
    Set.range (toMatrix (R := R) (P := P)) = {M | Matrix.IsPosetUpperTriangular M} := by
  ext M; refine ⟨?_, fun hM ↦ ⟨⟨fun x y ↦ M x y, hM⟩, by ext x y; rw [toMatrix_apply]; rfl⟩⟩
  rintro ⟨f, rfl⟩; exact isPosetUpperTriangular_toMatrix f

/-- $f \in I(P; R)$ is unitriangular iff $\mathrm{Mat}(f)$ is poset upper unitriangular. -/
@[grind =] theorem isUnitriangular_iff_toMatrix [Zero R] [One R] [LE P]
    {f : IncidenceAlgebra R P} :
    IsUnitriangular f ↔ Matrix.IsPosetUpperUnitriangular (toMatrix f) := by
  rw [isUnitriangular_iff, Matrix.isPosetUpperUnitriangular_iff]
  exact ⟨fun h ↦ ⟨isPosetUpperTriangular_toMatrix f, fun x ↦ by rw [toMatrix_apply, h x]⟩,
    fun h x ↦ by simpa [toMatrix_apply] using h.2 x⟩

/-- Explicit ring isomorphism between $I(P; R)$ and poset upper triangular matrices. -/
def toPosetUpperTriangularRingEquiv (R P : Type*) [NonAssocSemiring R] [PartialOrder P]
    [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] :
    IncidenceAlgebra R P ≃+* Matrix.posetUpperTriangularSubsemiring P R where
  toFun f := ⟨toMatrix f, Matrix.mem_posetUpperTriangularSubsemiring_iff.mpr
    (isPosetUpperTriangular_toMatrix f)⟩
  invFun M := ⟨fun x y ↦ M.1 x y, Matrix.mem_posetUpperTriangularSubsemiring_iff.mp M.2⟩
  left_inv f := by ext x y; exact toMatrix_apply f x y
  right_inv M := Subtype.ext (Matrix.ext fun x y ↦ toMatrix_apply _ x y)
  map_mul' f g := Subtype.ext (toMatrix_mul f g)
  map_add' f g := Subtype.ext (toMatrix_add f g)

@[simp, grind =] lemma toPosetUpperTriangularRingEquiv_apply_coe [NonAssocSemiring R]
    [PartialOrder P] [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] (f : IncidenceAlgebra R P) :
    (toPosetUpperTriangularRingEquiv R P f : Matrix P P R) = toMatrix f := by
  rw [toPosetUpperTriangularRingEquiv]; rfl

@[simp, grind =] lemma toPosetUpperTriangularRingEquiv_symm_apply [NonAssocSemiring R]
    [PartialOrder P] [LocallyFiniteOrder P] [Fintype P] [DecidableEq P]
    (M : Matrix.posetUpperTriangularSubsemiring P R) (x y : P) :
    (toPosetUpperTriangularRingEquiv R P).symm M x y = (M : Matrix P P R) x y := by
  rw [toPosetUpperTriangularRingEquiv]; rfl

/-- Explicit $S$-algebra isomorphism between $I(P; R)$ and poset upper triangular matrices. -/
def toPosetUpperTriangularAlgEquiv (S R P : Type*) [CommSemiring S] [CommSemiring R]
    [Algebra S R] [PartialOrder P] [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] :
    IncidenceAlgebra R P ≃ₐ[S] Matrix.posetUpperTriangularSubalgebra S P R where
  __ := toPosetUpperTriangularRingEquiv R P
  toFun f := ⟨toMatrix f, Matrix.mem_posetUpperTriangularSubalgebra_iff.mpr
    (isPosetUpperTriangular_toMatrix f)⟩
  invFun M := ⟨fun x y ↦ M.1 x y, Matrix.mem_posetUpperTriangularSubalgebra_iff.mp M.2⟩
  commutes' r := by ext x y; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

@[simp, grind =] lemma toPosetUpperTriangularAlgEquiv_apply_coe [CommSemiring S] [CommSemiring R]
    [Algebra S R] [PartialOrder P] [LocallyFiniteOrder P] [Fintype P] [DecidableEq P]
    (f : IncidenceAlgebra R P) :
    (toPosetUpperTriangularAlgEquiv S R P f : Matrix P P R) = toMatrix f := by
  rw [toPosetUpperTriangularAlgEquiv]; rfl

@[simp, grind =] lemma toPosetUpperTriangularAlgEquiv_symm_apply [CommSemiring S] [CommSemiring R]
    [Algebra S R] [PartialOrder P] [LocallyFiniteOrder P] [Fintype P] [DecidableEq P]
    (M : Matrix.posetUpperTriangularSubalgebra S P R) (x y : P) :
    (toPosetUpperTriangularAlgEquiv S R P).symm M x y = (M : Matrix P P R) x y := by
  rw [toPosetUpperTriangularAlgEquiv]; rfl
end MatrixEquivalences

end IncidenceAlgebra

/-! ### Part 3: Poset-Unitriangular Inversion, Linear Extensions, and Unimodularity -/

namespace Matrix

section PosetUnitriangularInversion
variable {P R : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [Ring R]
private noncomputable def toFintypeIncidence {M : Matrix P P R}
    (hM : IsPosetUpperTriangular M) : @IncidenceAlgebra R P _ _ := ⟨fun x y ↦ M x y, hM⟩

/-- Two-sided poset upper unitriangular inverse of $M$ over a ring $R$, constructed via recursive
unitriangular inversion in $I(P; R)$. -/
noncomputable def IsPosetUpperUnitriangular.invMatrix
    {M : Matrix P P R} (hM : IsPosetUpperUnitriangular M) : Matrix P P R :=
  let _ : DecidableLE P := Classical.decRel _; let _ : DecidableLT P := Classical.decRel _
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  IncidenceAlgebra.toMatrix (IncidenceAlgebra.unitriangularInv (toFintypeIncidence hM.1))

/-- Left inverse identity $M^{-1} M = I_P$ for `IsPosetUpperUnitriangular.invMatrix`. -/
@[simp] theorem IsPosetUpperUnitriangular.invMatrix_mul
    {M : Matrix P P R} (hM : IsPosetUpperUnitriangular M) : hM.invMatrix * M = 1 := by
  let _ : DecidableLE P := Classical.decRel _; let _ : DecidableLT P := Classical.decRel _
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  let f := toFintypeIncidence hM.1
  have hf : IncidenceAlgebra.IsUnitriangular f := IncidenceAlgebra.isUnitriangular_iff.mpr hM.2
  have hM_eq : M = IncidenceAlgebra.toMatrix f := by
    ext x y; rw [IncidenceAlgebra.toMatrix_apply]; rfl
  calc
    hM.invMatrix * M = IncidenceAlgebra.toMatrix (IncidenceAlgebra.unitriangularInv f) * M := by
      rw [IsPosetUpperUnitriangular.invMatrix]
    _ = IncidenceAlgebra.toMatrix (IncidenceAlgebra.unitriangularInv f) *
        IncidenceAlgebra.toMatrix f := by rw [hM_eq]
    _ = 1 := by
      rw [← IncidenceAlgebra.toMatrix_mul, hf.unitriangularInv_mul, IncidenceAlgebra.toMatrix_one]

/-- Right inverse identity $M M^{-1} = I_P$ for `IsPosetUpperUnitriangular.invMatrix`. -/
@[simp] theorem IsPosetUpperUnitriangular.mul_invMatrix
    {M : Matrix P P R} (hM : IsPosetUpperUnitriangular M) : M * hM.invMatrix = 1 := by
  let _ : DecidableLE P := Classical.decRel _; let _ : DecidableLT P := Classical.decRel _
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  let f := toFintypeIncidence hM.1
  have hf : IncidenceAlgebra.IsUnitriangular f := IncidenceAlgebra.isUnitriangular_iff.mpr hM.2
  have hM_eq : M = IncidenceAlgebra.toMatrix f := by
    ext x y; rw [IncidenceAlgebra.toMatrix_apply]; rfl
  calc
    M * hM.invMatrix = M * IncidenceAlgebra.toMatrix (IncidenceAlgebra.unitriangularInv f) := by
      rw [IsPosetUpperUnitriangular.invMatrix]
    _ = IncidenceAlgebra.toMatrix f *
        IncidenceAlgebra.toMatrix (IncidenceAlgebra.unitriangularInv f) := by rw [hM_eq]
    _ = 1 := by
      rw [← IncidenceAlgebra.toMatrix_mul, hf.mul_unitriangularInv, IncidenceAlgebra.toMatrix_one]

/-- `hM.invMatrix` is poset upper unitriangular. -/
theorem IsPosetUpperUnitriangular.isPosetUpperUnitriangular_invMatrix
    {M : Matrix P P R} (hM : IsPosetUpperUnitriangular M) :
    IsPosetUpperUnitriangular hM.invMatrix := by
  let _ : DecidableLE P := Classical.decRel _; let _ : DecidableLT P := Classical.decRel _
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  rw [IsPosetUpperUnitriangular.invMatrix]
  exact IncidenceAlgebra.isUnitriangular_iff_toMatrix.mp
    (IncidenceAlgebra.IsUnitriangular.unitriangularInv (f := toFintypeIncidence hM.1))

/-- Left-inverse uniqueness for poset upper unitriangular matrices. -/
theorem IsPosetUpperUnitriangular.eq_invMatrix_of_mul_eq_one_left {M N : Matrix P P R}
    (hM : IsPosetUpperUnitriangular M) (hNM : N * M = 1) : N = hM.invMatrix :=
  left_inv_eq_right_inv hNM hM.mul_invMatrix

/-- Right-inverse uniqueness for poset upper unitriangular matrices. -/
theorem IsPosetUpperUnitriangular.eq_invMatrix_of_mul_eq_one_right {M N : Matrix P P R}
    (hM : IsPosetUpperUnitriangular M) (hMN : M * N = 1) : N = hM.invMatrix :=
  (left_inv_eq_right_inv hM.invMatrix_mul hMN).symm

/-- `IsPosetUpperUnitriangular.invMatrix` agrees with $\mathrm{Mat}(f^{\langle -1 \rangle})$. -/
theorem IsPosetUpperUnitriangular.invMatrix_eq_toMatrix_unitriangularInv [LocallyFiniteOrder P]
    {f : IncidenceAlgebra R P} (hf : IncidenceAlgebra.IsUnitriangular f) :
    (IncidenceAlgebra.isUnitriangular_iff_toMatrix.mp hf).invMatrix =
      IncidenceAlgebra.toMatrix (IncidenceAlgebra.unitriangularInv f) := by
  refine ((IncidenceAlgebra.isUnitriangular_iff_toMatrix.mp hf).eq_invMatrix_of_mul_eq_one_left
    ?_).symm
  rw [← IncidenceAlgebra.toMatrix_mul, hf.unitriangularInv_mul, IncidenceAlgebra.toMatrix_one]

/-- Every poset upper unitriangular matrix over a ring is a matrix unit. -/
theorem IsPosetUpperUnitriangular.isUnit {M : Matrix P P R} (hM : IsPosetUpperUnitriangular M) :
    IsUnit M := ⟨⟨M, hM.invMatrix, hM.mul_invMatrix, hM.invMatrix_mul⟩, rfl⟩

/-- Two-sided poset lower unitriangular inverse of $M$ over an associative unital ring $R$,
constructed via `OrderDual` unitriangular inversion in $I(P^{\mathrm{op}}; R)$. -/
noncomputable def IsPosetLowerUnitriangular.invMatrix
    {M : Matrix P P R} (hM : IsPosetLowerUnitriangular M) : Matrix P P R :=
  ((isPosetLowerUnitriangular_iff_orderDual.mp hM).invMatrix).reindex ofDual ofDual

/-- `hM.invMatrix` is poset lower unitriangular. -/
theorem IsPosetLowerUnitriangular.isPosetLowerUnitriangular_invMatrix
    {M : Matrix P P R} (hM : IsPosetLowerUnitriangular M) :
    IsPosetLowerUnitriangular hM.invMatrix := by
  rw [isPosetLowerUnitriangular_iff_orderDual, IsPosetLowerUnitriangular.invMatrix]
  have hEq : ((isPosetLowerUnitriangular_iff_orderDual.mp hM).invMatrix.reindex
      ofDual ofDual).reindex toDual toDual =
      (isPosetLowerUnitriangular_iff_orderDual.mp hM).invMatrix := by ext x y; rfl
  rw [hEq]
  exact (isPosetLowerUnitriangular_iff_orderDual.mp hM).isPosetUpperUnitriangular_invMatrix

/-- Left inverse identity $M^{-1} M = I_P$ for `IsPosetLowerUnitriangular.invMatrix`. -/
@[simp] theorem IsPosetLowerUnitriangular.invMatrix_mul
    {M : Matrix P P R} (hM : IsPosetLowerUnitriangular M) : hM.invMatrix * M = 1 := by
  have hre := congrArg (Matrix.reindexRingEquiv R ofDual)
    (isPosetLowerUnitriangular_iff_orderDual.mp hM).invMatrix_mul
  rw [map_mul, map_one] at hre; exact hre

/-- Right inverse identity $M M^{-1} = I_P$ for `IsPosetLowerUnitriangular.invMatrix`. -/
@[simp] theorem IsPosetLowerUnitriangular.mul_invMatrix
    {M : Matrix P P R} (hM : IsPosetLowerUnitriangular M) : M * hM.invMatrix = 1 := by
  have hre := congrArg (Matrix.reindexRingEquiv R ofDual)
    (isPosetLowerUnitriangular_iff_orderDual.mp hM).mul_invMatrix
  rw [map_mul, map_one] at hre; exact hre

/-- Left-inverse uniqueness for poset lower unitriangular matrices. -/
theorem IsPosetLowerUnitriangular.eq_invMatrix_of_mul_eq_one_left {M N : Matrix P P R}
    (hM : IsPosetLowerUnitriangular M) (hNM : N * M = 1) : N = hM.invMatrix :=
  left_inv_eq_right_inv hNM hM.mul_invMatrix

/-- Right-inverse uniqueness for poset lower unitriangular matrices. -/
theorem IsPosetLowerUnitriangular.eq_invMatrix_of_mul_eq_one_right {M N : Matrix P P R}
    (hM : IsPosetLowerUnitriangular M) (hMN : M * N = 1) : N = hM.invMatrix :=
  (left_inv_eq_right_inv hM.invMatrix_mul hMN).symm

/-- Every poset lower unitriangular matrix over a ring is a matrix unit. -/
theorem IsPosetLowerUnitriangular.isUnit {M : Matrix P P R} (hM : IsPosetLowerUnitriangular M) :
    IsUnit M := ⟨⟨M, hM.invMatrix, hM.mul_invMatrix, hM.invMatrix_mul⟩, rfl⟩
end PosetUnitriangularInversion

section Unimodularity
variable {P R : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [CommRing R]
/-- Over a commutative ring, $\det(M) = \prod_{x \in P} M_{x, x}$ for poset upper triangular $M$. -/
theorem IsPosetUpperTriangular.det_eq_prod_diag {M : Matrix P P R}
    (hM : IsPosetUpperTriangular M) : M.det = ∏ x : P, M x x := by
  obtain ⟨σ, hσ⟩ := Equiv.exists_isLinearExtension P
  have htri : (M.reindex σ.symm σ.symm).IsUpperTriangular := fun i j hji ↦ by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact hM fun hij ↦ not_le_of_gt hji (hσ.le_of_le hij)
  rw [← Matrix.det_reindex_self σ.symm M, Matrix.det_of_isUpperTriangular htri]
  exact σ.prod_comp (fun x ↦ M x x)

/-- Over a commutative ring, $\det(M) = \prod_{x \in P} M_{x, x}$ for poset lower triangular $M$. -/
theorem IsPosetLowerTriangular.det_eq_prod_diag {M : Matrix P P R}
    (hM : IsPosetLowerTriangular M) : M.det = ∏ x : P, M x x := by
  rw [← Matrix.det_transpose]; exact (isPosetUpperTriangular_transpose_iff.mpr hM).det_eq_prod_diag

/-- Every poset upper unitriangular matrix over a commutative ring has determinant $1$. -/
@[simp] theorem IsPosetUpperUnitriangular.det_eq_one {M : Matrix P P R}
    (hM : IsPosetUpperUnitriangular M) : M.det = 1 := by
  rw [hM.1.det_eq_prod_diag]; exact Finset.prod_eq_one fun x _ ↦ hM.2 x

/-- Every poset lower unitriangular matrix over a commutative ring has determinant $1$. -/
theorem IsPosetLowerUnitriangular.det_eq_one {M : Matrix P P R}
    (hM : IsPosetLowerUnitriangular M) : M.det = 1 := by
  rw [hM.1.det_eq_prod_diag]; exact Finset.prod_eq_one fun x _ ↦ hM.2 x

/-- Over a commutative ring, $M^{-1}$ equals `hM.invMatrix` for poset upper unitriangular $M$. -/
theorem IsPosetUpperUnitriangular.nonsing_inv_eq_invMatrix {M : Matrix P P R}
    (hM : IsPosetUpperUnitriangular M) : M⁻¹ = hM.invMatrix :=
  Matrix.inv_eq_left_inv hM.invMatrix_mul

/-- Over a commutative ring, $M^{-1}$ equals `hM.invMatrix` for poset lower unitriangular $M$. -/
theorem IsPosetLowerUnitriangular.nonsing_inv_eq_invMatrix {M : Matrix P P R}
    (hM : IsPosetLowerUnitriangular M) : M⁻¹ = hM.invMatrix :=
  Matrix.inv_eq_left_inv hM.invMatrix_mul
end Unimodularity

/-! ### Part 4: Quasi-Hereditary Cartan Factorizations, BGG Symmetry, and Ringel Duality -/

section CartanDefs
variable {Λ R : Type*}
/-- $(D, U)$ is an upper quasi-hereditary factor pair if both $D$ and $U$ are poset upper
unitriangular. -/
def IsQuasiHereditaryFactorPair [LE Λ] [Zero R] [One R] (D U : Matrix Λ Λ R) : Prop :=
  IsPosetUpperUnitriangular D ∧ IsPosetUpperUnitriangular U

/-- Definitional expansion of `PaperLib.Matrix.IsQuasiHereditaryFactorPair`. -/
lemma isQuasiHereditaryFactorPair_def [LE Λ] [Zero R] [One R] (D U : Matrix Λ Λ R) :
    IsQuasiHereditaryFactorPair D U =
      (IsPosetUpperUnitriangular D ∧ IsPosetUpperUnitriangular U) := by
  rw [IsQuasiHereditaryFactorPair]

@[grind =] lemma isQuasiHereditaryFactorPair_iff [LE Λ] [Zero R] [One R] {D U : Matrix Λ Λ R} :
    IsQuasiHereditaryFactorPair D U ↔
      IsPosetUpperUnitriangular D ∧ IsPosetUpperUnitriangular U := by
  rw [IsQuasiHereditaryFactorPair]

/-- First poset upper unitriangular factor of an upper quasi-hereditary factor pair. -/
lemma IsQuasiHereditaryFactorPair.left [LE Λ] [Zero R] [One R] {D U : Matrix Λ Λ R}
    (h : IsQuasiHereditaryFactorPair D U) : IsPosetUpperUnitriangular D := h.1

/-- Second poset upper unitriangular factor of an upper quasi-hereditary factor pair. -/
lemma IsQuasiHereditaryFactorPair.right [LE Λ] [Zero R] [One R] {D U : Matrix Λ Λ R}
    (h : IsQuasiHereditaryFactorPair D U) : IsPosetUpperUnitriangular U := h.2

/-- The quasi-hereditary Cartan matrix $\mathrm{Cartan}(D, U) := D U^{\mathsf{T}}$. -/
def quasiHereditaryCartan [Fintype Λ] [Mul R] [AddCommMonoid R]
    (D U : Matrix Λ Λ R) : Matrix Λ Λ R := D * Uᵀ

/-- Definitional expansion of `PaperLib.Matrix.quasiHereditaryCartan`. -/
lemma quasiHereditaryCartan_def [Fintype Λ] [Mul R] [AddCommMonoid R]
    (D U : Matrix Λ Λ R) : quasiHereditaryCartan D U = D * Uᵀ := by rw [quasiHereditaryCartan]

@[simp, grind =] lemma quasiHereditaryCartan_apply [Fintype Λ] [Mul R] [AddCommMonoid R]
    (D U : Matrix Λ Λ R) (i j : Λ) : quasiHereditaryCartan D U i j = ∑ k : Λ, D i k * U j k := by
  rw [quasiHereditaryCartan, Matrix.mul_apply]; rfl

/-- $C$ admits an upper quasi-hereditary Cartan factorization if $C = D U^{\mathsf{T}}$ for some
upper quasi-hereditary factor pair $(D, U)$. -/
def AdmitsQuasiHereditaryFactorization [LE Λ] [Fintype Λ] [AddCommMonoid R] [One R] [Mul R]
    (C : Matrix Λ Λ R) : Prop :=
  ∃ D U : Matrix Λ Λ R, IsQuasiHereditaryFactorPair D U ∧ D * Uᵀ = C

/-- Definitional expansion of `PaperLib.Matrix.AdmitsQuasiHereditaryFactorization`. -/
lemma admitsQuasiHereditaryFactorization_def [LE Λ] [Fintype Λ] [AddCommMonoid R] [One R] [Mul R]
    (C : Matrix Λ Λ R) : AdmitsQuasiHereditaryFactorization C =
      (∃ D U : Matrix Λ Λ R, IsQuasiHereditaryFactorPair D U ∧ D * Uᵀ = C) := by
  rw [AdmitsQuasiHereditaryFactorization]

@[grind =] lemma admitsQuasiHereditaryFactorization_iff [LE Λ] [Fintype Λ] [AddCommMonoid R]
    [One R] [Mul R] {C : Matrix Λ Λ R} : AdmitsQuasiHereditaryFactorization C ↔
      ∃ D U : Matrix Λ Λ R, IsQuasiHereditaryFactorPair D U ∧ D * Uᵀ = C := by
  rw [AdmitsQuasiHereditaryFactorization]

/-- $C$ is BGG-symmetric over $(\Lambda, \le)$ if $C = D D^{\mathsf{T}}$ for some poset upper
unitriangular matrix $D$. -/
def IsBGGSymmetricCartan [LE Λ] [Fintype Λ] [AddCommMonoid R] [One R] [Mul R]
    (C : Matrix Λ Λ R) : Prop :=
  ∃ D : Matrix Λ Λ R, IsPosetUpperUnitriangular D ∧ D * Dᵀ = C

/-- Definitional expansion of `PaperLib.Matrix.IsBGGSymmetricCartan`. -/
lemma isBGGSymmetricCartan_def [LE Λ] [Fintype Λ] [AddCommMonoid R] [One R] [Mul R]
    (C : Matrix Λ Λ R) :
    IsBGGSymmetricCartan C = (∃ D : Matrix Λ Λ R, IsPosetUpperUnitriangular D ∧ D * Dᵀ = C) := by
  rw [IsBGGSymmetricCartan]

@[grind =] lemma isBGGSymmetricCartan_iff [LE Λ] [Fintype Λ] [AddCommMonoid R] [One R] [Mul R]
    {C : Matrix Λ Λ R} :
    IsBGGSymmetricCartan C ↔ ∃ D : Matrix Λ Λ R, IsPosetUpperUnitriangular D ∧ D * Dᵀ = C := by
  rw [IsBGGSymmetricCartan]

/-- Tilting standard composition matrix $T^{\Delta}(D, E) := D E$. -/
def tiltingStdComp [Fintype Λ] [Mul R] [AddCommMonoid R]
    (D E : Matrix Λ Λ R) : Matrix Λ Λ R := D * E

/-- Definitional expansion of `PaperLib.Matrix.tiltingStdComp`. -/
lemma tiltingStdComp_def [Fintype Λ] [Mul R] [AddCommMonoid R]
    (D E : Matrix Λ Λ R) : tiltingStdComp D E = D * E := by rw [tiltingStdComp]

@[simp, grind =] lemma tiltingStdComp_apply [Fintype Λ] [Mul R] [AddCommMonoid R]
    (D E : Matrix Λ Λ R) (i j : Λ) : tiltingStdComp D E i j = ∑ k : Λ, D i k * E k j := by
  rw [tiltingStdComp, Matrix.mul_apply]

/-- Tilting costandard composition matrix $T^{\nabla}(U, F) := U F$. -/
def tiltingCostdComp [Fintype Λ] [Mul R] [AddCommMonoid R]
    (U F : Matrix Λ Λ R) : Matrix Λ Λ R := U * F

/-- Definitional expansion of `PaperLib.Matrix.tiltingCostdComp`. -/
lemma tiltingCostdComp_def [Fintype Λ] [Mul R] [AddCommMonoid R]
    (U F : Matrix Λ Λ R) : tiltingCostdComp U F = U * F := by rw [tiltingCostdComp]

@[simp, grind =] lemma tiltingCostdComp_apply [Fintype Λ] [Mul R] [AddCommMonoid R]
    (U F : Matrix Λ Λ R) (i j : Λ) : tiltingCostdComp U F i j = ∑ k : Λ, U i k * F k j := by
  rw [tiltingCostdComp, Matrix.mul_apply]

/-- Ringel dual Cartan matrix $C^{\mathrm{R}}(E, F) := E^{\mathsf{T}} F$. -/
def ringelDualCartan [Fintype Λ] [Mul R] [AddCommMonoid R]
    (E F : Matrix Λ Λ R) : Matrix Λ Λ R := Eᵀ * F

/-- Definitional expansion of `PaperLib.Matrix.ringelDualCartan`. -/
lemma ringelDualCartan_def [Fintype Λ] [Mul R] [AddCommMonoid R]
    (E F : Matrix Λ Λ R) : ringelDualCartan E F = Eᵀ * F := by rw [ringelDualCartan]

@[simp, grind =] lemma ringelDualCartan_apply [Fintype Λ] [Mul R] [AddCommMonoid R]
    (E F : Matrix Λ Λ R) (i j : Λ) : ringelDualCartan E F i j = ∑ k : Λ, E k i * F k j := by
  rw [ringelDualCartan, Matrix.mul_apply]; rfl
end CartanDefs

section UniquenessAndSymmetry
variable {Λ R : Type*} [Fintype Λ] [PartialOrder Λ]
private lemma mul_transpose_apply_eq_add_sum_gt [DecidableLT Λ]
    [NonAssocSemiring R] {D U : Matrix Λ Λ R} (hU : IsPosetUpperUnitriangular U) (α μ : Λ) :
    (D * Uᵀ) α μ = D α μ + ∑ κ ∈ Finset.univ.filter (μ < ·), D α κ * U μ κ := by
  classical
  have hsub : Finset.sum (insert μ (Finset.univ.filter (μ < ·))) (fun κ ↦ D α κ * Uᵀ κ μ) =
      ∑ κ : Λ, D α κ * Uᵀ κ μ :=
    Finset.sum_subset (Finset.subset_univ _) fun κ _ hκ ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hκ
      rw [Matrix.transpose_apply,
        @hU.1 μ κ fun hle ↦ hle.eq_or_lt.elim (fun h ↦ hκ.1 h.symm) hκ.2, mul_zero]
  rw [Matrix.mul_apply, ← hsub, Finset.sum_insert (by simp), Matrix.transpose_apply, hU.2 μ,
    mul_one]
  exact congrArg (D α μ + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)

private lemma mul_transpose_row_apply_eq_add_sum_gt [DecidableLT Λ]
    [NonAssocSemiring R] {D U : Matrix Λ Λ R} (hD : IsPosetUpperUnitriangular D) (μ α : Λ) :
    (D * Uᵀ) μ α = U α μ + ∑ κ ∈ Finset.univ.filter (μ < ·), D μ κ * U α κ := by
  classical
  have hsub : Finset.sum (insert μ (Finset.univ.filter (μ < ·))) (fun κ ↦ D μ κ * Uᵀ κ α) =
      ∑ κ : Λ, D μ κ * Uᵀ κ α :=
    Finset.sum_subset (Finset.subset_univ _) fun κ _ hκ ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hκ
      rw [@hD.1 μ κ fun hle ↦ hle.eq_or_lt.elim (fun h ↦ hκ.1 h.symm) hκ.2, zero_mul]
  rw [Matrix.mul_apply, ← hsub, Finset.sum_insert (by simp), Matrix.transpose_apply, hD.2 μ,
    one_mul]
  exact congrArg (U α μ + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- *Exact downward-inductive uniqueness of quasi-hereditary factor pairs*: over any non-associative
semiring with cancellative addition, $D_1 U_1^{\mathsf{T}} = D_2 U_2^{\mathsf{T}}$ holds iff
$D_1 = D_2$ and $U_1 = U_2$. -/
theorem IsQuasiHereditaryFactorPair.cartan_eq_iff [NonAssocSemiring R] [IsCancelAdd R]
    {D₁ U₁ D₂ U₂ : Matrix Λ Λ R}
    (h₁ : IsQuasiHereditaryFactorPair D₁ U₁) (h₂ : IsQuasiHereditaryFactorPair D₂ U₂) :
    D₁ * U₁ᵀ = D₂ * U₂ᵀ ↔ D₁ = D₂ ∧ U₁ = U₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩; classical
  have hwf : WellFounded (fun a b : Λ ↦ b < a) := Finite.wellFounded_of_trans_of_irrefl _
  have hcol : ∀ μ : Λ, (∀ α, D₁ α μ = D₂ α μ) ∧ (∀ α, U₁ α μ = U₂ α μ) := fun μ ↦
    hwf.induction (C := fun μ ↦ (∀ α, D₁ α μ = D₂ α μ) ∧ (∀ α, U₁ α μ = U₂ α μ)) μ fun μ ih ↦
      ⟨fun α ↦ by
        have he := congr_fun (congr_fun hEq α) μ
        rw [mul_transpose_apply_eq_add_sum_gt h₁.right α μ,
          mul_transpose_apply_eq_add_sum_gt h₂.right α μ] at he
        have hsum : ∑ κ ∈ Finset.univ.filter (μ < ·), D₁ α κ * U₁ μ κ =
            ∑ κ ∈ Finset.univ.filter (μ < ·), D₂ α κ * U₂ μ κ :=
          Finset.sum_congr rfl fun κ hκ ↦ by
            rw [(ih κ (Finset.mem_filter.mp hκ).2).1 α, (ih κ (Finset.mem_filter.mp hκ).2).2 μ]
        exact add_right_cancel (hsum ▸ he),
       fun α ↦ by
        have he := congr_fun (congr_fun hEq μ) α
        rw [mul_transpose_row_apply_eq_add_sum_gt h₁.left μ α,
          mul_transpose_row_apply_eq_add_sum_gt h₂.left μ α] at he
        have hsum : ∑ κ ∈ Finset.univ.filter (μ < ·), D₁ μ κ * U₁ α κ =
            ∑ κ ∈ Finset.univ.filter (μ < ·), D₂ μ κ * U₂ α κ :=
          Finset.sum_congr rfl fun κ hκ ↦ by
            rw [(ih κ (Finset.mem_filter.mp hκ).2).1 μ, (ih κ (Finset.mem_filter.mp hκ).2).2 α]
        exact add_right_cancel (hsum ▸ he)⟩
  exact ⟨Matrix.ext fun α μ ↦ (hcol μ).1 α, Matrix.ext fun α μ ↦ (hcol μ).2 α⟩

/-- `quasiHereditaryCartan`-form of `IsQuasiHereditaryFactorPair.cartan_eq_iff`. -/
theorem IsQuasiHereditaryFactorPair.quasiHereditaryCartan_eq_iff
    [NonAssocSemiring R] [IsCancelAdd R] {D₁ U₁ D₂ U₂ : Matrix Λ Λ R}
    (h₁ : IsQuasiHereditaryFactorPair D₁ U₁) (h₂ : IsQuasiHereditaryFactorPair D₂ U₂) :
    quasiHereditaryCartan D₁ U₁ = quasiHereditaryCartan D₂ U₂ ↔ D₁ = D₂ ∧ U₁ = U₂ := by
  rw [quasiHereditaryCartan_def, quasiHereditaryCartan_def, h₁.cartan_eq_iff h₂]

/-- Over a commutative semiring with cancellative addition, $(D U^{\mathsf{T}})^{\mathsf{T}} =
D U^{\mathsf{T}}$ holds for an upper quasi-hereditary factor pair $(D, U)$ iff $D = U$. -/
theorem IsQuasiHereditaryFactorPair.transpose_cartan_eq_iff [CommSemiring R] [IsCancelAdd R]
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) : (D * Uᵀ)ᵀ = D * Uᵀ ↔ D = U := by
  have hswap : IsQuasiHereditaryFactorPair U D := ⟨h.right, h.left⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hswap.cartan_eq_iff h]
  exact ⟨fun ⟨hUD, _⟩ ↦ hUD.symm, fun hDU ↦ ⟨hDU.symm, hDU⟩⟩

/-- Over a commutative semiring with cancellative addition, $C$ is BGG-symmetric iff $C$ admits an
upper quasi-hereditary Cartan factorization and $C^{\mathsf{T}} = C$. -/
theorem isBGGSymmetricCartan_iff_admits_and_isSymm [CommSemiring R] [IsCancelAdd R]
    {C : Matrix Λ Λ R} :
    IsBGGSymmetricCartan C ↔ AdmitsQuasiHereditaryFactorization C ∧ C.IsSymm := by
  refine ⟨fun ⟨D, hD, hEq⟩ ↦ ⟨⟨D, D, ⟨hD, hD⟩, hEq⟩, ?_⟩, fun ⟨⟨D, U, hDU, hEq⟩, hsymm⟩ ↦ ?_⟩
  · subst hEq; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · subst hEq; obtain rfl : D = U := hDU.transpose_cartan_eq_iff.mp hsymm; exact ⟨D, hDU.left, rfl⟩

/-- At any maximal element $m \in \Lambda$, $(D U^{\mathsf{T}})_{m, m} = 1$. -/
theorem IsQuasiHereditaryFactorPair.cartan_apply_of_isMax [NonAssocSemiring R]
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) {m : Λ} (hm : IsMax m) :
    (D * Uᵀ) m m = 1 := by
  classical
  rw [mul_transpose_apply_eq_add_sum_gt h.right m m, h.left.2 m,
    Finset.filter_eq_empty_iff.mpr fun _ _ hlt ↦ hlt.not_ge (hm hlt.le), Finset.sum_empty, add_zero]
end UniquenessAndSymmetry

section EulerInverseAndBGGRigidity
variable {Λ : Type*} [Fintype Λ] [PartialOrder Λ]
/-- Left Euler inverse identity $((U^{\mathsf{T}})^{-1} D^{-1}) (D U^{\mathsf{T}}) = I_\Lambda$
over any associative unital ring. -/
theorem IsQuasiHereditaryFactorPair.inv_mul_cartan {R : Type*} [DecidableEq Λ] [Ring R]
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) :
    ((isPosetLowerUnitriangular_transpose_iff.mpr h.right).invMatrix * h.left.invMatrix) *
        (D * Uᵀ) = 1 := by
  let L := (isPosetLowerUnitriangular_transpose_iff.mpr h.right).invMatrix
  change (L * h.left.invMatrix) * (D * Uᵀ) = 1
  rw [Matrix.mul_assoc L, ← Matrix.mul_assoc h.left.invMatrix, h.left.invMatrix_mul, Matrix.one_mul]
  exact (isPosetLowerUnitriangular_transpose_iff.mpr h.right).invMatrix_mul

/-- Right Euler inverse identity $(D U^{\mathsf{T}}) ((U^{\mathsf{T}})^{-1} D^{-1}) = I_\Lambda$
over any associative unital ring. -/
theorem IsQuasiHereditaryFactorPair.cartan_mul_inv {R : Type*} [DecidableEq Λ] [Ring R]
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) :
    (D * Uᵀ) *
        ((isPosetLowerUnitriangular_transpose_iff.mpr h.right).invMatrix * h.left.invMatrix) =
      1 := by
  let L := (isPosetLowerUnitriangular_transpose_iff.mpr h.right).invMatrix
  change (D * Uᵀ) * (L * h.left.invMatrix) = 1
  rw [Matrix.mul_assoc D, ← Matrix.mul_assoc Uᵀ,
    (isPosetLowerUnitriangular_transpose_iff.mpr h.right).mul_invMatrix, Matrix.one_mul,
    h.left.mul_invMatrix]

/-- Over any associative unital ring, $D U^{\mathsf{T}}$ is a two-sided unit in
$\mathrm{Mat}_{\Lambda \times \Lambda}(R)$. -/
theorem IsQuasiHereditaryFactorPair.isUnit_cartan {R : Type*} [DecidableEq Λ] [Ring R]
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) : IsUnit (D * Uᵀ) :=
  ⟨⟨D * Uᵀ, (isPosetLowerUnitriangular_transpose_iff.mpr h.right).invMatrix * h.left.invMatrix,
    h.cartan_mul_inv, h.inv_mul_cartan⟩, rfl⟩

/-- Over a commutative unital ring, $\det(D U^{\mathsf{T}}) = 1$. -/
theorem IsQuasiHereditaryFactorPair.det_cartan_eq_one {R : Type*} [DecidableEq Λ] [CommRing R]
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) : (D * Uᵀ).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_transpose, h.left.det_eq_one, h.right.det_eq_one, one_mul]

/-- Over a commutative unital ring, $(D U^{\mathsf{T}})^{-1} = (U^{-1})^{\mathsf{T}} D^{-1}$. -/
theorem IsQuasiHereditaryFactorPair.nonsing_inv_cartan {R : Type*} [DecidableEq Λ] [CommRing R]
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) : (D * Uᵀ)⁻¹ = U⁻¹ᵀ * D⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.transpose_nonsing_inv,
    (isPosetLowerUnitriangular_transpose_iff.mpr h.right).nonsing_inv_eq_invMatrix,
    h.left.nonsing_inv_eq_invMatrix]
  exact h.inv_mul_cartan

/-- Diagonal decomposition $(D D^{\mathsf{T}})_{i, i} = 1 + \sum_{j > i} D_{i, j}^2$ for poset
upper unitriangular $D$. -/
theorem IsPosetUpperUnitriangular.mul_transpose_self_diag_eq {R : Type*} [DecidableLT Λ]
    [Semiring R] {D : Matrix Λ Λ R} (hD : IsPosetUpperUnitriangular D) (i : Λ) :
    (D * Dᵀ) i i = 1 + ∑ j ∈ Finset.univ.filter (i < ·), D i j ^ 2 := by
  classical
  rw [mul_transpose_apply_eq_add_sum_gt hD i i, hD.2 i]
  exact congrArg (1 + ·) (Finset.sum_congr (by ext; simp) fun _ _ ↦ by rw [sq])

/-- Over a linearly ordered commutative ring, $1 \le (D D^{\mathsf{T}})_{i, i}$. -/
theorem IsPosetUpperUnitriangular.one_le_mul_transpose_self_diag {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {D : Matrix Λ Λ R} (hD : IsPosetUpperUnitriangular D) (i : Λ) : 1 ≤ (D * Dᵀ) i i := by
  classical
  rw [hD.mul_transpose_self_diag_eq i]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- *BGG diagonal rigidity*: over a linearly ordered commutative ring, for poset upper unitriangular
$D$, $D = I_\Lambda$, $D D^{\mathsf{T}} = I_\Lambda$, $\forall i,\, (D D^{\mathsf{T}})_{i, i} = 1$,
and $\mathrm{tr}(D D^{\mathsf{T}}) = |\Lambda|$ are equivalent. -/
theorem IsPosetUpperUnitriangular.tfae_mul_transpose_self_eq_one {R : Type*} [DecidableEq Λ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {D : Matrix Λ Λ R} (hD : IsPosetUpperUnitriangular D) :
    List.TFAE [D = 1, D * Dᵀ = 1, ∀ i : Λ, (D * Dᵀ) i i = 1, (D * Dᵀ).trace = Fintype.card Λ] := by
  classical
  tfae_have 1 → 2 := fun h ↦ by rw [h, Matrix.transpose_one, one_mul]
  tfae_have 2 → 3 := fun h i ↦ by rw [h, Matrix.one_apply_eq]
  tfae_have 3 → 4 := fun h ↦ by
    rw [Matrix.trace, Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, h i]]; simp
  tfae_have 4 → 1 := fun htr ↦ by
    have hsum_zero : ∑ i : Λ, ∑ j ∈ Finset.univ.filter (i < ·), D i j ^ 2 = 0 := by
      have h1 : (D * Dᵀ).trace = (Fintype.card Λ : R) +
          ∑ i : Λ, ∑ j ∈ Finset.univ.filter (i < ·), D i j ^ 2 := by
        rw [Matrix.trace, Finset.sum_congr rfl fun i _ ↦ by
          rw [Matrix.diag_apply, hD.mul_transpose_self_diag_eq i], Finset.sum_add_distrib]; simp
      linarith
    have hrow_zero : ∀ i : Λ, ∑ j ∈ Finset.univ.filter (i < ·), D i j ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)
    ext i j; by_cases hij : i ≤ j
    · obtain rfl | hlt := hij.eq_or_lt
      · rw [hD.2 i, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hlt.ne]
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          (hrow_zero i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
    · rw [@hD.1 i j hij, Matrix.one_apply_ne fun h ↦ hij h.le]
  tfae_finish
end EulerInverseAndBGGRigidity

section RingelDualityTranspose
variable {Λ R : Type*}
/-- Transposing poset lower unitriangular $(E, F)$ yields an upper quasi-hereditary factor pair
$(E^{\mathsf{T}}, F^{\mathsf{T}})$. -/
theorem isQuasiHereditaryFactorPair_transpose_of_lower [LE Λ] [Zero R] [One R]
    {E F : Matrix Λ Λ R}
    (hE : IsPosetLowerUnitriangular E) (hF : IsPosetLowerUnitriangular F) :
    IsQuasiHereditaryFactorPair Eᵀ Fᵀ :=
  ⟨isPosetUpperUnitriangular_transpose_iff.mpr hE, isPosetUpperUnitriangular_transpose_iff.mpr hF⟩

/-- $\mathrm{Cartan}(E^{\mathsf{T}}, F^{\mathsf{T}}) = C^{\mathrm{R}}(E, F)$. -/
@[simp] theorem quasiHereditaryCartan_transpose_eq_ringelDualCartan [Fintype Λ] [Mul R]
    [AddCommMonoid R] (E F : Matrix Λ Λ R) :
    quasiHereditaryCartan Eᵀ Fᵀ = ringelDualCartan E F := by
  rw [quasiHereditaryCartan_def, Matrix.transpose_transpose, ringelDualCartan_def]
end RingelDualityTranspose

section RingelDuality
variable {Λ R : Type*} [Fintype Λ] [DecidableEq Λ] [PartialOrder Λ] [CommRing R]
/-- For poset lower unitriangular $(E, F)$, $\det(C^{\mathrm{R}}(E, F)) = 1$. -/
theorem det_ringelDualCartan_eq_one {E F : Matrix Λ Λ R}
    (hE : IsPosetLowerUnitriangular E) (hF : IsPosetLowerUnitriangular F) :
    (ringelDualCartan E F).det = 1 := by
  rw [← quasiHereditaryCartan_transpose_eq_ringelDualCartan, quasiHereditaryCartan_def]
  exact (isQuasiHereditaryFactorPair_transpose_of_lower hE hF).det_cartan_eq_one

/-- Over a commutative ring, $((D U^{\mathsf{T}})^{\mathsf{T}})^{-1} = (D^{\mathsf{T}})^{-1}
U^{-1}$. -/
theorem IsQuasiHereditaryFactorPair.nonsing_inv_transpose_cartan
    {D U : Matrix Λ Λ R} (h : IsQuasiHereditaryFactorPair D U) :
    (quasiHereditaryCartan D U)ᵀ⁻¹ = Dᵀ⁻¹ * U⁻¹ := by
  have hUD : IsQuasiHereditaryFactorPair U D := ⟨h.right, h.left⟩
  rw [quasiHereditaryCartan_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    hUD.nonsing_inv_cartan, Matrix.transpose_nonsing_inv]

/-- *Homological Euler congruence*:
$(T^{\Delta})^{\mathsf{T}} (C^{\mathsf{T}})^{-1} T^{\nabla} = C^{\mathrm{R}}(E, F)$. -/
theorem IsQuasiHereditaryFactorPair.euler_congruence_ringelDualCartan
    {D U E F : Matrix Λ Λ R} (hDU : IsQuasiHereditaryFactorPair D U) :
    (tiltingStdComp D E)ᵀ * (quasiHereditaryCartan D U)ᵀ⁻¹ * tiltingCostdComp U F =
      ringelDualCartan E F := by
  have hDt : IsUnit Dᵀ.det := by rw [Matrix.det_transpose, hDU.left.det_eq_one]; exact isUnit_one
  have hU : IsUnit U.det := by rw [hDU.right.det_eq_one]; exact isUnit_one
  rw [tiltingStdComp_def, tiltingCostdComp_def, ringelDualCartan_def, Matrix.transpose_mul,
    hDU.nonsing_inv_transpose_cartan]
  calc
    Eᵀ * Dᵀ * (Dᵀ⁻¹ * U⁻¹) * (U * F) = Eᵀ * (Dᵀ * Dᵀ⁻¹) * (U⁻¹ * U) * F := by
      simp only [Matrix.mul_assoc]
    _ = Eᵀ * F := by
      rw [Matrix.mul_nonsing_inv Dᵀ hDt, Matrix.nonsing_inv_mul U hU, Matrix.mul_one,
        Matrix.mul_one]

/-- *Ringel dual Cartan reconstruction*:
$T^{\Delta} ((C^{\mathrm{R}}(E, F))^{\mathsf{T}})^{-1} (T^{\nabla})^{\mathsf{T}} = C$. -/
theorem IsQuasiHereditaryFactorPair.reconstruct_from_ringelDualCartan
    {D U E F : Matrix Λ Λ R}
    (hE : IsPosetLowerUnitriangular E) (hF : IsPosetLowerUnitriangular F) :
    tiltingStdComp D E * (ringelDualCartan E F)ᵀ⁻¹ * (tiltingCostdComp U F)ᵀ =
      quasiHereditaryCartan D U := by
  have hEdet : IsUnit E.det := by rw [hE.det_eq_one]; exact isUnit_one
  have hFtdet : IsUnit Fᵀ.det := by rw [Matrix.det_transpose, hF.det_eq_one]; exact isUnit_one
  rw [tiltingStdComp_def, tiltingCostdComp_def, quasiHereditaryCartan_def, Matrix.transpose_mul,
    ← quasiHereditaryCartan_transpose_eq_ringelDualCartan,
    (isQuasiHereditaryFactorPair_transpose_of_lower hE hF).nonsing_inv_transpose_cartan,
    Matrix.transpose_transpose]
  calc
    D * E * (E⁻¹ * Fᵀ⁻¹) * (Fᵀ * Uᵀ) = D * (E * E⁻¹) * (Fᵀ⁻¹ * Fᵀ) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    _ = D * Uᵀ := by
      rw [Matrix.mul_nonsing_inv E hEdet, Matrix.nonsing_inv_mul Fᵀ hFtdet, Matrix.mul_one,
        Matrix.mul_one]
end RingelDuality

/-! ### Part 5: Nontrivial Separation Witnesses -/

section SeparationWitnesses
private def upperShearFinTwo : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

private lemma isPosetUpperUnitriangular_upperShearFinTwo :
    IsPosetUpperUnitriangular upperShearFinTwo :=
  ⟨fun _ _ hij ↦ by simp [upperShearFinTwo, hij], fun _ ↦ by simp [upperShearFinTwo]⟩

/-- On $\mathrm{Fin}\, 2$ over $\mathbb{Z}$, there exists an upper quasi-hereditary Cartan matrix
that is not BGG-symmetric. -/
theorem exists_admitsQuasiHereditaryFactorization_and_not_isBGGSymmetricCartan_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℤ,
      AdmitsQuasiHereditaryFactorization C ∧ ¬ IsBGGSymmetricCartan C := by
  refine ⟨upperShearFinTwo, ⟨upperShearFinTwo, 1,
    ⟨isPosetUpperUnitriangular_upperShearFinTwo, IsPosetUpperUnitriangular.one⟩,
    by rw [Matrix.transpose_one, Matrix.mul_one]⟩, ?_⟩
  rw [isBGGSymmetricCartan_iff_admits_and_isSymm]; rintro ⟨_, hsymm⟩
  have h01 : upperShearFinTwoᵀ 1 0 = upperShearFinTwo 1 0 := congr_fun (congr_fun hsymm 1) 0
  simp [upperShearFinTwo] at h01

/-- On $\mathrm{Fin}\, 2$ over $\mathbb{Z}$, there exists a BGG-symmetric Cartan matrix $C_2 \ne
I_2$. -/
theorem exists_isBGGSymmetricCartan_and_ne_one_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℤ, IsBGGSymmetricCartan C ∧ C ≠ 1 := by
  refine ⟨upperShearFinTwo * upperShearFinTwoᵀ,
    ⟨upperShearFinTwo, isPosetUpperUnitriangular_upperShearFinTwo, rfl⟩, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00; simp [upperShearFinTwo] at h00

/-- On $\mathrm{Fin}\, 2$ over $\mathbb{Z}$, there exists $C_3$ with $\det C_3 = 1$ admitting no
upper quasi-hereditary Cartan factorization. -/
theorem exists_det_eq_one_and_not_admitsQuasiHereditaryFactorization_fin_two :
    ∃ C₃ : Matrix (Fin 2) (Fin 2) ℤ,
      C₃.det = 1 ∧ ¬ AdmitsQuasiHereditaryFactorization C₃ := by
  let C₃ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨C₃, by rw [Matrix.det_fin_two]; simp [C₃], fun ⟨D, U, hDU, hEq⟩ ↦ ?_⟩
  have h11 := hDU.cartan_apply_of_isMax (m := (1 : Fin 2)) fun x _ ↦ Fin.le_last x
  rw [hEq] at h11; simp [C₃] at h11

/-- On $\mathrm{Bool} \times \mathrm{Bool}$ over $\mathbb{Z}$, there exists a matrix vanishing for
$y < x$ and lexicographically upper unitriangular that is not poset upper triangular. -/
theorem exists_isUpperUnitriangular_lex_and_not_isPosetUpperTriangular_bool_prod :
    ∃ M : Matrix (Bool × Bool) (Bool × Bool) ℤ,
      (∀ x y : Bool × Bool, y < x → M x y = 0) ∧
      (M.reindex toLex toLex).IsUpperUnitriangular ∧ ¬ IsPosetUpperTriangular M := by
  let M : Matrix (Bool × Bool) (Bool × Bool) ℤ :=
    Matrix.of fun x y ↦
      if x = y then 1 else if x = (false, true) ∧ y = (true, false) then 1 else 0
  refine ⟨M, fun x y hyx ↦ ?_, ?_, fun hposet ↦ ?_⟩
  · have hnot : ¬ (x = (false, true) ∧ y = (true, false)) := by
      rintro ⟨rfl, rfl⟩; exact absurd hyx.le (by decide)
    simp [M, hyx.ne', hnot]
  · rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp [M]⟩
    change M (ofLex i) (ofLex j) = 0
    have hne : ofLex i ≠ ofLex j := fun h ↦ hji.ne' (toLex.injective (by simpa using h))
    have hnot : ¬ (ofLex i = (false, true) ∧ ofLex j = (true, false)) := fun ⟨hi, hj⟩ ↦
      not_lt_of_gt hji (by rw [← toLex_ofLex i, ← toLex_ofLex j, hi, hj]; decide)
    simp [M, hne, hnot]
  · have h0 := @hposet (false, true) (true, false) (by decide); simp [M] at h0
end SeparationWitnesses

end Matrix

end PaperLib
