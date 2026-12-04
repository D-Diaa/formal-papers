module

public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Generalized Upper-Triangular Matrix Rings

Given a natural number `n`, a family of semirings or rings `(R i)_{i : Fin n}`, and a family of
`(R i, R j)`-bimodules `(M i j)_{i, j : Fin n}` equipped with associative, middle-balanced
multiplication pairings `M i j →+ M j k →+ M i k` for `i < j < k`, this module constructs the
generalized (or formal) `n × n` upper-triangular matrix ring `PaperLib.GeneralizedTriangular R M`,
develops its coordinate calculus and `Semiring`, `Ring`, `Module k`, and `Algebra k` structures,
and establishes an explicit ring isomorphism with `FormalTriangular A B M₀` when `n = 2`.

## Main definitions

- `PaperLib.TriangularMul`: associative `(R i, R k)`-bilinear, `R j`-balanced off-diagonal
  multiplication pairings `tmul : M i j →+ M j k →+ M i k` for `i < j < k`, with constructors
  `PaperLib.TriangularMul.ofBalancedTensorHom` (from `TauCeti.BalancedTensorProduct`),
  `PaperLib.TriangularMul.ofTwo` and `PaperLib.TriangularMul.instUniqueTwo` (vacuous `n = 2`
  instance and uniqueness), and `PaperLib.TriangularMul.ofRing` (uniform ring specialization).
- `PaperLib.GeneralizedTriangular`: upper-triangular matrix carrier with diagonal entries
  `diag i : R i` and strictly upper-triangular entries `off h : M i j` (`h : i < j`), equipped
  with `AddCommMonoid`, `AddCommGroup`, `Semiring`, `Ring`, `Module k`, and `Algebra k` instances.
- `PaperLib.GeneralizedTriangular.TwoBlockDiag` and
  `PaperLib.GeneralizedTriangular.TwoBlockModule`: diamond-free reducible two-block families on
  `Fin 2`.

## Main results

- `PaperLib.GeneralizedTriangular.instSemiring`, `PaperLib.GeneralizedTriangular.instRing`, and
  `PaperLib.GeneralizedTriangular.instAlgebra`: associative unital semiring, ring, and
  `k`-algebra structures on `PaperLib.GeneralizedTriangular R M` with full `@[simp, grind =]`
  coordinate API.
- `PaperLib.GeneralizedTriangular.formalTriangularRingEquiv`: explicit `RingEquiv` between
  `FormalTriangular A B M₀` and the `n = 2` specialization
  `PaperLib.GeneralizedTriangular (TwoBlockDiag A B) (TwoBlockModule M₀)`.

## References

- T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, New York, 2001.
  DOI: 10.1007/978-1-4419-8616-0.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, New York, 1999.
  DOI: 10.1007/978-1-4612-0525-8.
- J.-H. Zhang and W.-Y. Yu, *Jordan derivations of triangular algebras*, Linear Algebra and its
  Applications (2006). DOI: 10.1016/j.laa.2006.04.015.
- A. Jabeen, *Lie (Jordan) centralizers on generalized matrix algebras*, Communications in
  Algebra (2020). DOI: 10.1080/00927872.2020.1797759.
-/

public section

namespace PaperLib

open MulOpposite

universe u v w

/-! ### 1. Associative bimodule multiplication data -/

/-- Associative, balanced bimodule multiplication maps
`M i j →+ M j k →+ M i k` for `i < j < k` defining multiplication in a generalized
upper-triangular matrix ring. -/
@[ext]
class TriangularMul {n : ℕ} (R : Fin n → Type u) (M : Fin n → Fin n → Type v)
    [∀ i, Semiring (R i)] [∀ i j, AddCommMonoid (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] where
  /-- Bi-additive pairing `M i j →+ M j k →+ M i k` for `i < j < k`. -/
  tmul : ∀ {i j k : Fin n}, i < j → j < k → M i j →+ M j k →+ M i k
  /-- Left `R i`-linearity in the first factor. -/
  smul_tmul : ∀ {i j k : Fin n} (hij : i < j) (hjk : j < k) (r : R i) (m : M i j)
      (p : M j k), tmul hij hjk (r • m) p = r • tmul hij hjk m p
  /-- `R j`-balancedness across the middle index `j`. -/
  tmul_balanced : ∀ {i j k : Fin n} (hij : i < j) (hjk : j < k) (m : M i j) (r : R j)
      (p : M j k), tmul hij hjk (op r • m) p = tmul hij hjk m (r • p)
  /-- Right `R k`-linearity in the second factor. -/
  tmul_op_smul : ∀ {i j k : Fin n} (hij : i < j) (hjk : j < k) (m : M i j) (p : M j k)
      (r : R k), tmul hij hjk m (op r • p) = op r • tmul hij hjk m p
  /-- Associativity `(m_{ij} m_{jk}) m_{kl} = m_{ij} (m_{jk} m_{kl})` for `i < j < k < l`. -/
  tmul_assoc : ∀ {i j k l : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l)
      (m : M i j) (p : M j k) (q : M k l),
      tmul (hij.trans hjk) hkl (tmul hij hjk m p) q =
        tmul hij (hjk.trans hkl) m (tmul hjk hkl p q)

namespace TriangularMul

/-- Construct a `TriangularMul` instance from explicit `(R i, R k)`-bimodule homomorphisms out of
the balanced tensor products `TauCeti.BalancedTensorProduct ℤ (R j) (M i j) (M j k)`. -/
@[expose, instance_reducible]
def ofBalancedTensorHom {n : ℕ} (R : Fin n → Type u) (M : Fin n → Fin n → Type v)
    [∀ i, Ring (R i)] [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
    (φ : ∀ {i j k : Fin n}, i < j → j < k →
      TauCeti.BalancedTensorProduct ℤ (R j) (M i j) (M j k) →+ M i k)
    (hleft : ∀ {i j k : Fin n} (hij : i < j) (hjk : j < k) (r : R i) (m : M i j) (p : M j k),
      φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) (r • m) p) =
        r • φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) m p))
    (hright : ∀ {i j k : Fin n} (hij : i < j) (hjk : j < k) (m : M i j) (p : M j k) (r : R k),
      φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) m (op r • p)) =
        op r • φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) m p))
    (hassoc : ∀ {i j k l : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l)
      (m : M i j) (p : M j k) (q : M k l),
      φ (hij.trans hjk) hkl
          (TauCeti.BalancedTensorProduct.tmul ℤ (R k)
            (φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) m p)) q) =
        φ hij (hjk.trans hkl)
          (TauCeti.BalancedTensorProduct.tmul ℤ (R j) m
            (φ hjk hkl (TauCeti.BalancedTensorProduct.tmul ℤ (R k) p q)))) :
    TriangularMul R M where
  tmul {i j k} hij hjk :=
    { toFun := fun m ↦
        { toFun := fun p ↦ φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) m p)
          map_zero' := by
            rw [TauCeti.BalancedTensorProduct.tmul_zero, map_zero]
          map_add' := fun p₁ p₂ ↦ by
            rw [TauCeti.BalancedTensorProduct.tmul_add, map_add] }
      map_zero' := by
        ext p
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
        rw [TauCeti.BalancedTensorProduct.zero_tmul, map_zero]
      map_add' := fun m₁ m₂ ↦ by
        ext p
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]
        rw [TauCeti.BalancedTensorProduct.add_tmul, map_add] }
  smul_tmul {i j k} hij hjk r m p := hleft hij hjk r m p
  tmul_balanced {i j k} hij hjk m r p := by
    change φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) (op r • m) p) =
      φ hij hjk (TauCeti.BalancedTensorProduct.tmul ℤ (R j) m (r • p))
    rw [TauCeti.BalancedTensorProduct.balance]
  tmul_op_smul {i j k} hij hjk m p r := hright hij hjk m p r
  tmul_assoc {i j k l} hij hjk hkl m p q := hassoc hij hjk hkl m p q

/-- Vacuous `TriangularMul` instance when `n = 2`, since no `i < j < k` exist in `Fin 2`. -/
@[expose, instance_reducible]
def ofTwo (R : Fin 2 → Type u) (M : Fin 2 → Fin 2 → Type v)
    [∀ i, Semiring (R i)] [∀ i j, AddCommMonoid (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] :
    TriangularMul R M where
  tmul _ _ := False.elim (by omega)
  smul_tmul _ _ _ _ _ := False.elim (by omega)
  tmul_balanced _ _ _ _ _ := False.elim (by omega)
  tmul_op_smul _ _ _ _ _ := False.elim (by omega)
  tmul_assoc _ _ _ _ _ _ := False.elim (by omega)

/-- Uniqueness of the vacuous `TriangularMul` structure when `n = 2`. -/
instance instUniqueTwo (R : Fin 2 → Type u) (M : Fin 2 → Fin 2 → Type v)
    [∀ i, Semiring (R i)] [∀ i j, AddCommMonoid (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] :
    Unique (TriangularMul R M) where
  default := ofTwo R M
  uniq x := by
    ext i j k hij hjk
    exact False.elim (by omega)

/-- Uniform `TriangularMul` instance on `R i = S` and `M i j = S` via multiplication in `S`. -/
@[expose, instance_reducible]
def ofRing {n : ℕ} (S : Type u) [Ring S] :
    TriangularMul (fun _ : Fin n ↦ S) (fun _ _ ↦ S) where
  tmul _ _ := AddMonoidHom.mul (R := S)
  smul_tmul _ _ r m p := mul_assoc r m p
  tmul_balanced _ _ m r p := mul_assoc m r p
  tmul_op_smul _ _ m p r := (mul_assoc m p r).symm
  tmul_assoc _ _ _ m p q := mul_assoc m p q

end TriangularMul

/-! ### 2. Carrier and coordinate instances -/

/-- Generalized (or formal) upper-triangular matrix ring consisting of upper-triangular
`Fin n × Fin n` arrays with diagonal entries `diag i : R i` and strictly upper-triangular entries
`off h : M i j` for `h : i < j`. -/
@[ext]
structure GeneralizedTriangular {n : ℕ} (R : Fin n → Type u) (M : Fin n → Fin n → Type v) where
  /-- Diagonal `(i, i)` entry in `R i`. -/
  diag : ∀ i : Fin n, R i
  /-- Strictly upper-triangular `(i, j)` entry in `M i j` for `i < j`. -/
  off : ∀ {i j : Fin n}, i < j → M i j

namespace GeneralizedTriangular

section Coordinates

variable {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}

/-- Zero matrix in `GeneralizedTriangular R M`. -/
instance instZero [∀ i, Zero (R i)] [∀ i j, Zero (M i j)] :
    Zero (GeneralizedTriangular R M) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0⟩⟩

/-- Default inhabitant `0` of `GeneralizedTriangular R M`. -/
instance instInhabited [∀ i, Zero (R i)] [∀ i j, Zero (M i j)] :
    Inhabited (GeneralizedTriangular R M) :=
  ⟨0⟩

/-- Multiplicative identity matrix in `GeneralizedTriangular R M`. -/
instance instOne [∀ i, One (R i)] [∀ i j, Zero (M i j)] :
    One (GeneralizedTriangular R M) :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ 0⟩⟩

/-- Entrywise addition on `GeneralizedTriangular R M`. -/
instance instAdd [∀ i, Add (R i)] [∀ i j, Add (M i j)] :
    Add (GeneralizedTriangular R M) :=
  ⟨fun A B ↦ ⟨fun i ↦ A.diag i + B.diag i, fun h ↦ A.off h + B.off h⟩⟩

/-- Entrywise negation on `GeneralizedTriangular R M`. -/
instance instNeg [∀ i, Neg (R i)] [∀ i j, Neg (M i j)] :
    Neg (GeneralizedTriangular R M) :=
  ⟨fun A ↦ ⟨fun i ↦ -A.diag i, fun h ↦ -A.off h⟩⟩

/-- Entrywise subtraction on `GeneralizedTriangular R M`. -/
instance instSub [∀ i, Sub (R i)] [∀ i j, Sub (M i j)] :
    Sub (GeneralizedTriangular R M) :=
  ⟨fun A B ↦ ⟨fun i ↦ A.diag i - B.diag i, fun h ↦ A.off h - B.off h⟩⟩

/-- Diagonal natural-number cast into `GeneralizedTriangular R M`. -/
instance instNatCast [∀ i, NatCast (R i)] [∀ i j, Zero (M i j)] :
    NatCast (GeneralizedTriangular R M) :=
  ⟨fun k ↦ ⟨fun _ ↦ k, fun _ ↦ 0⟩⟩

/-- Diagonal integer cast into `GeneralizedTriangular R M`. -/
instance instIntCast [∀ i, IntCast (R i)] [∀ i j, Zero (M i j)] :
    IntCast (GeneralizedTriangular R M) :=
  ⟨fun k ↦ ⟨fun _ ↦ k, fun _ ↦ 0⟩⟩

/-- Entrywise scalar multiplication on `GeneralizedTriangular R M`. -/
instance instSMul {k : Type w} [∀ i, SMul k (R i)] [∀ i j, SMul k (M i j)] :
    SMul k (GeneralizedTriangular R M) :=
  ⟨fun r A ↦ ⟨fun i ↦ r • A.diag i, fun h ↦ r • A.off h⟩⟩

/-- Diagonal `(i, i)` entry of `0`. -/
@[simp, grind =] theorem zero_diag [∀ i, Zero (R i)] [∀ i j, Zero (M i j)] (i : Fin n) :
    (0 : GeneralizedTriangular R M).diag i = 0 := rfl

/-- Off-diagonal `(i, j)` entry of `0`. -/
@[simp, grind =] theorem zero_off [∀ i, Zero (R i)] [∀ i j, Zero (M i j)]
    {i j : Fin n} (h : i < j) : (0 : GeneralizedTriangular R M).off h = 0 := rfl

/-- Diagonal `(i, i)` entry of `1`. -/
@[simp, grind =] theorem one_diag [∀ i, One (R i)] [∀ i j, Zero (M i j)] (i : Fin n) :
    (1 : GeneralizedTriangular R M).diag i = 1 := rfl

/-- Off-diagonal `(i, j)` entry of `1`. -/
@[simp, grind =] theorem one_off [∀ i, One (R i)] [∀ i j, Zero (M i j)]
    {i j : Fin n} (h : i < j) : (1 : GeneralizedTriangular R M).off h = 0 := rfl

/-- Diagonal `(i, i)` entry of `A + B`. -/
@[simp, grind =] theorem add_diag [∀ i, Add (R i)] [∀ i j, Add (M i j)]
    (A B : GeneralizedTriangular R M) (i : Fin n) :
    (A + B).diag i = A.diag i + B.diag i := rfl

/-- Off-diagonal `(i, j)` entry of `A + B`. -/
@[simp, grind =] theorem add_off [∀ i, Add (R i)] [∀ i j, Add (M i j)]
    (A B : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    (A + B).off h = A.off h + B.off h := rfl

/-- Diagonal `(i, i)` entry of `-A`. -/
@[simp, grind =] theorem neg_diag [∀ i, Neg (R i)] [∀ i j, Neg (M i j)]
    (A : GeneralizedTriangular R M) (i : Fin n) : (-A).diag i = -A.diag i := rfl

/-- Off-diagonal `(i, j)` entry of `-A`. -/
@[simp, grind =] theorem neg_off [∀ i, Neg (R i)] [∀ i j, Neg (M i j)]
    (A : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) : (-A).off h = -A.off h := rfl

/-- Diagonal `(i, i)` entry of `A - B`. -/
@[simp, grind =] theorem sub_diag [∀ i, Sub (R i)] [∀ i j, Sub (M i j)]
    (A B : GeneralizedTriangular R M) (i : Fin n) :
    (A - B).diag i = A.diag i - B.diag i := rfl

/-- Off-diagonal `(i, j)` entry of `A - B`. -/
@[simp, grind =] theorem sub_off [∀ i, Sub (R i)] [∀ i j, Sub (M i j)]
    (A B : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    (A - B).off h = A.off h - B.off h := rfl

/-- Diagonal `(i, i)` entry of a natural-number cast. -/
@[simp, grind =] theorem natCast_diag [∀ i, NatCast (R i)] [∀ i j, Zero (M i j)]
    (k : ℕ) (i : Fin n) : (k : GeneralizedTriangular R M).diag i = k := rfl

/-- Off-diagonal `(i, j)` entry of a natural-number cast. -/
@[simp, grind =] theorem natCast_off [∀ i, NatCast (R i)] [∀ i j, Zero (M i j)]
    (k : ℕ) {i j : Fin n} (h : i < j) : (k : GeneralizedTriangular R M).off h = 0 := rfl

/-- Diagonal `(i, i)` entry of an integer cast. -/
@[simp, grind =] theorem intCast_diag [∀ i, IntCast (R i)] [∀ i j, Zero (M i j)]
    (k : ℤ) (i : Fin n) : (k : GeneralizedTriangular R M).diag i = k := rfl

/-- Off-diagonal `(i, j)` entry of an integer cast. -/
@[simp, grind =] theorem intCast_off [∀ i, IntCast (R i)] [∀ i j, Zero (M i j)]
    (k : ℤ) {i j : Fin n} (h : i < j) : (k : GeneralizedTriangular R M).off h = 0 := rfl

/-- Diagonal `(i, i)` entry of `r • A`. -/
@[simp, grind =] theorem smul_diag {k : Type w} [∀ i, SMul k (R i)] [∀ i j, SMul k (M i j)]
    (r : k) (A : GeneralizedTriangular R M) (i : Fin n) :
    (r • A).diag i = r • A.diag i := rfl

/-- Off-diagonal `(i, j)` entry of `r • A`. -/
@[simp, grind =] theorem smul_off {k : Type w} [∀ i, SMul k (R i)] [∀ i j, SMul k (M i j)]
    (r : k) (A : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    (r • A).off h = r • A.off h := rfl

/-- Componentwise `AddCommMonoid` structure on `GeneralizedTriangular R M`. -/
instance instAddCommMonoid [∀ i, AddCommMonoid (R i)] [∀ i j, AddCommMonoid (M i j)] :
    AddCommMonoid (GeneralizedTriangular R M) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul k A := ⟨fun i ↦ k • A.diag i, fun h ↦ k • A.off h⟩
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ k _ := by ext <;> exact succ_nsmul _ k
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Diagonal `(i, i)` entry of `k • A` (`k : ℕ`). -/
@[simp, grind =] theorem nsmul_diag [∀ i, AddCommMonoid (R i)] [∀ i j, AddCommMonoid (M i j)]
    (k : ℕ) (A : GeneralizedTriangular R M) (i : Fin n) :
    (k • A).diag i = k • A.diag i := rfl

/-- Off-diagonal `(i, j)` entry of `k • A` (`k : ℕ`). -/
@[simp, grind =] theorem nsmul_off [∀ i, AddCommMonoid (R i)] [∀ i j, AddCommMonoid (M i j)]
    (k : ℕ) (A : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    (k • A).off h = k • A.off h := rfl

/-- Componentwise `AddCommGroup` structure on `GeneralizedTriangular R M`. -/
instance instAddCommGroup [∀ i, AddCommGroup (R i)] [∀ i j, AddCommGroup (M i j)] :
    AddCommGroup (GeneralizedTriangular R M) where
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul k A := ⟨fun i ↦ k • A.diag i, fun h ↦ k • A.off h⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' k _ := by ext <;> exact SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k _ := by ext <;> exact SubNegMonoid.zsmul_neg' k _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Diagonal `(i, i)` entry of `k • A` (`k : ℤ`). -/
@[simp, grind =] theorem zsmul_diag [∀ i, AddCommGroup (R i)] [∀ i j, AddCommGroup (M i j)]
    (k : ℤ) (A : GeneralizedTriangular R M) (i : Fin n) :
    (k • A).diag i = k • A.diag i := rfl

/-- Off-diagonal `(i, j)` entry of `k • A` (`k : ℤ`). -/
@[simp, grind =] theorem zsmul_off [∀ i, AddCommGroup (R i)] [∀ i j, AddCommGroup (M i j)]
    (k : ℤ) (A : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    (k • A).off h = k • A.off h := rfl

/-- Diagonal `(i, i)` entry of a finite sum in `GeneralizedTriangular R M`. -/
@[simp, grind =] theorem sum_diag {ι : Type*} [∀ i, AddCommMonoid (R i)]
    [∀ i j, AddCommMonoid (M i j)] (s : Finset ι) (f : ι → GeneralizedTriangular R M)
    (i : Fin n) : (∑ x ∈ s, f x).diag i = ∑ x ∈ s, (f x).diag i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Off-diagonal `(i, j)` entry of a finite sum in `GeneralizedTriangular R M`. -/
@[simp, grind =] theorem sum_off {ι : Type*} [∀ i, AddCommMonoid (R i)]
    [∀ i j, AddCommMonoid (M i j)] (s : Finset ι) (f : ι → GeneralizedTriangular R M)
    {i j : Fin n} (h : i < j) : (∑ x ∈ s, f x).off h = ∑ x ∈ s, (f x).off h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Coordinates

/-! ### 3. Multiplication, Semiring, Ring, and Algebra structures -/

section MulDef

variable {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [∀ i, Semiring (R i)] [∀ i j, AddCommMonoid (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [TriangularMul R M]

/-- Upper-triangular matrix multiplication on `GeneralizedTriangular R M`. -/
instance instMul : Mul (GeneralizedTriangular R M) where
  mul A B :=
    { diag := fun i ↦ A.diag i * B.diag i
      off := fun {i j} h ↦
        A.diag i • B.off h +
          (∑ k : Fin n,
            if hik : i < k then
              if hkj : k < j then
                TriangularMul.tmul (R := R) (M := M) hik hkj (A.off hik) (B.off hkj)
              else 0
            else 0) +
          op (B.diag j) • A.off h }

/-- Diagonal `(i, i)` entry of `A * B`. -/
@[simp, grind =] theorem mul_diag (A B : GeneralizedTriangular R M) (i : Fin n) :
    (A * B).diag i = A.diag i * B.diag i := rfl

/-- Off-diagonal `(i, j)` entry of `A * B` for `i < j`. -/
@[simp, grind =] theorem mul_off (A B : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    (A * B).off h =
      A.diag i • B.off h +
        (∑ k : Fin n,
          if hik : i < k then
            if hkj : k < j then
              TriangularMul.tmul (R := R) (M := M) hik hkj (A.off hik) (B.off hkj)
            else 0
          else 0) +
        op (B.diag j) • A.off h := rfl

end MulDef

section Semiring

private lemma sum_dite_lt_add {n : ℕ} {M : Fin n → Fin n → Type v}
    [∀ i j, AddCommMonoid (M i j)] (i j : Fin n)
    (f g : ∀ k : Fin n, i < k → k < j → M i j) :
    (∑ k : Fin n,
      if hik : i < k then if hkj : k < j then f k hik hkj + g k hik hkj else 0 else 0) =
    (∑ k : Fin n, if hik : i < k then if hkj : k < j then f k hik hkj else 0 else 0) +
    (∑ k : Fin n, if hik : i < k then if hkj : k < j then g k hik hkj else 0 else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

variable {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [∀ i, Semiring (R i)] [∀ i j, AddCommMonoid (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] [TriangularMul R M]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
private lemma mulOff_left_distrib (A B C : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    (A * (B + C)).off h = (A * B + A * C).off h := by
  simp only [mul_off, add_diag, add_off, smul_add, op_add, add_smul, map_add]
  rw [sum_dite_lt_add i j
    (fun k hik hkj ↦ TriangularMul.tmul (R := R) (M := M) hik hkj (A.off hik) (B.off hkj))
    (fun k hik hkj ↦ TriangularMul.tmul (R := R) (M := M) hik hkj (A.off hik) (C.off hkj))]
  abel_nf

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
private lemma mulOff_right_distrib (A B C : GeneralizedTriangular R M) {i j : Fin n} (h : i < j) :
    ((A + B) * C).off h = (A * C + B * C).off h := by
  simp only [mul_off, add_diag, add_off, add_smul, smul_add, map_add, AddMonoidHom.add_apply]
  rw [sum_dite_lt_add i j
    (fun k hik hkj ↦ TriangularMul.tmul (R := R) (M := M) hik hkj (A.off hik) (C.off hkj))
    (fun k hik hkj ↦ TriangularMul.tmul (R := R) (M := M) hik hkj (B.off hik) (C.off hkj))]
  abel_nf

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
private lemma mulOff_assoc_lhs (A B C : GeneralizedTriangular R M) (i l : Fin n) :
    (∑ k : Fin n,
      if hik : i < k then
        if hkl : k < l then
          TriangularMul.tmul (R := R) (M := M) hik hkl ((A * B).off hik) (C.off hkl)
        else 0
      else 0) =
    (A.diag i • ∑ k : Fin n,
      if hik : i < k then
        if hkl : k < l then
          TriangularMul.tmul (R := R) (M := M) hik hkl (B.off hik) (C.off hkl)
        else 0
      else 0) +
    (∑ k : Fin n, ∑ j : Fin n,
      if _ : i < k then
        if hkl : k < l then
          if hij : i < j then
            if hjk : j < k then
              TriangularMul.tmul (R := R) (M := M) (hij.trans hjk) hkl
                (TriangularMul.tmul (R := R) (M := M) hij hjk (A.off hij) (B.off hjk)) (C.off hkl)
            else 0
          else 0
        else 0
      else 0) +
    (∑ k : Fin n,
      if hik : i < k then
        if hkl : k < l then
          TriangularMul.tmul (R := R) (M := M) hik hkl (A.off hik) (B.diag k • C.off hkl)
        else 0
      else 0) := by
  simp only [mul_off]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hik hkl
  · simp only [map_add, AddMonoidHom.add_apply, TriangularMul.smul_tmul,
      TriangularMul.tmul_balanced]
    set f : Fin n → M k l →+ M i l := fun j ↦
      TriangularMul.tmul (R := R) (M := M) hik hkl
        (if hij : i < j then
          if hjk : j < k then
            TriangularMul.tmul (R := R) (M := M) hij hjk (A.off hij) (B.off hjk)
          else 0
        else 0)
    have hsum : ∀ s : Finset (Fin n),
        (∑ j ∈ s, f j) (C.off hkl) = ∑ j ∈ s, f j (C.off hkl) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, AddMonoidHom.add_apply, ih, Finset.sum_insert hj]
    rw [map_sum, hsum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    split_ifs <;> simp
  · simp
  · simp

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
private lemma mulOff_assoc_rhs (A B C : GeneralizedTriangular R M) (i l : Fin n) :
    (∑ j : Fin n,
      if hij : i < j then
        if hjl : j < l then
          TriangularMul.tmul (R := R) (M := M) hij hjl (A.off hij) ((B * C).off hjl)
        else 0
      else 0) =
    (∑ j : Fin n,
      if hij : i < j then
        if hjl : j < l then
          TriangularMul.tmul (R := R) (M := M) hij hjl (A.off hij) (B.diag j • C.off hjl)
        else 0
      else 0) +
    (∑ j : Fin n, ∑ k : Fin n,
      if hij : i < j then
        if _ : j < l then
          if hjk : j < k then
            if hkl : k < l then
              TriangularMul.tmul (R := R) (M := M) hij (hjk.trans hkl) (A.off hij)
                (TriangularMul.tmul (R := R) (M := M) hjk hkl (B.off hjk) (C.off hkl))
            else 0
          else 0
        else 0
      else 0) +
    (op (C.diag l) • ∑ j : Fin n,
      if hij : i < j then
        if hjl : j < l then
          TriangularMul.tmul (R := R) (M := M) hij hjl (A.off hij) (B.off hjl)
        else 0
      else 0) := by
  simp only [mul_off]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij hjl
  · simp only [map_add, TriangularMul.tmul_op_smul]
    have hmid :
        TriangularMul.tmul (R := R) (M := M) hij hjl (A.off hij) (∑ k : Fin n,
          if hjk : j < k then
            if hkl : k < l then
              TriangularMul.tmul (R := R) (M := M) hjk hkl (B.off hjk) (C.off hkl)
            else 0
          else 0) =
        ∑ k : Fin n,
          if hjk : j < k then
            if hkl : k < l then
              TriangularMul.tmul (R := R) (M := M) hij (hjk.trans hkl) (A.off hij)
                (TriangularMul.tmul (R := R) (M := M) hjk hkl (B.off hjk) (C.off hkl))
            else 0
          else 0 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hmid]
  · simp
  · simp

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
private lemma mulOff_assoc_sum_comm (A B C : GeneralizedTriangular R M) (i l : Fin n) :
    (∑ k : Fin n, ∑ j : Fin n,
      if _ : i < k then
        if hkl : k < l then
          if hij : i < j then
            if hjk : j < k then
              TriangularMul.tmul (R := R) (M := M) (hij.trans hjk) hkl
                (TriangularMul.tmul (R := R) (M := M) hij hjk (A.off hij) (B.off hjk)) (C.off hkl)
            else 0
          else 0
        else 0
      else 0) =
    ∑ j : Fin n, ∑ k : Fin n,
      if hij : i < j then
        if _ : j < l then
          if hjk : j < k then
            if hkl : k < l then
              TriangularMul.tmul (R := R) (M := M) hij (hjk.trans hkl) (A.off hij)
                (TriangularMul.tmul (R := R) (M := M) hjk hkl (B.off hjk) (C.off hkl))
            else 0
          else 0
        else 0
      else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hij : i < j <;> by_cases hjk : j < k <;> by_cases hkl : k < l
  · have hik : i < k := hij.trans hjk
    have hjl : j < l := hjk.trans hkl
    simp only [hik, hkl, hij, hjk, hjl, dite_true]
    exact TriangularMul.tmul_assoc hij hjk hkl (A.off hij) (B.off hjk) (C.off hkl)
  all_goals split_ifs <;> rfl

private lemma mulOff_assoc (A B C : GeneralizedTriangular R M) {i l : Fin n} (hil : i < l) :
    ((A * B) * C).off hil = (A * (B * C)).off hil := by
  conv_lhs => rw [mul_off]
  conv_rhs => rw [mul_off]
  rw [mulOff_assoc_lhs A B C i l, mulOff_assoc_rhs A B C i l, mulOff_assoc_sum_comm A B C i l]
  simp only [mul_off, mul_diag, mul_smul, smul_add, op_mul]
  have hcomm1 : op (C.diag l) • (A.diag i • B.off hil) =
      A.diag i • (op (C.diag l) • B.off hil) :=
    (smul_comm (A.diag i) (op (C.diag l)) (B.off hil)).symm
  rw [hcomm1]
  abel

/-- Associative unital semiring structure on `GeneralizedTriangular R M`. -/
instance instSemiring : Semiring (GeneralizedTriangular R M) where
  left_distrib A B C := by
    ext i
    · exact mul_add (A.diag i) (B.diag i) (C.diag i)
    · exact mulOff_left_distrib A B C _
  right_distrib A B C := by
    ext i
    · exact add_mul (A.diag i) (B.diag i) (C.diag i)
    · exact mulOff_right_distrib A B C _
  zero_mul _ := by ext <;> simp [mul_off]
  mul_zero _ := by ext <;> simp [mul_off]
  mul_assoc A B C := by
    ext i
    · exact mul_assoc (A.diag i) (B.diag i) (C.diag i)
    · exact mulOff_assoc A B C _
  one_mul _ := by ext <;> simp [mul_off]
  mul_one _ := by ext <;> simp [mul_off]
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp

end Semiring

section Ring

variable {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [∀ i, Ring (R i)] [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] [TriangularMul R M]

/-- Associative unital ring structure on `GeneralizedTriangular R M`. -/
instance instRing : Ring (GeneralizedTriangular R M) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast := Int.cast
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp

end Ring

section Module

variable {k : Type w} {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [Semiring k] [∀ i, AddCommMonoid (R i)] [∀ i, Module k (R i)]
  [∀ i j, AddCommMonoid (M i j)] [∀ i j, Module k (M i j)]

/-- `Module k` structure on `GeneralizedTriangular R M`. -/
instance instModule : Module k (GeneralizedTriangular R M) where
  one_smul _ := by ext <;> exact one_smul k _
  mul_smul r s _ := by ext <;> exact mul_smul r s _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add r _ _ := by ext <;> exact smul_add r _ _
  add_smul r s _ := by ext <;> exact add_smul r s _
  zero_smul _ := by ext <;> exact zero_smul k _

end Module

section Algebra

variable {k : Type w} {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [CommRing k] [∀ i, Ring (R i)] [∀ i, Algebra k (R i)]
  [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
  [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, Module k (M i j)] [∀ i j, IsScalarTower k (R i) (M i j)]
  [∀ i j, IsScalarTower k (R j)ᵐᵒᵖ (M i j)] [TriangularMul R M]

/-- Unital `k`-algebra structure on `GeneralizedTriangular R M` via diagonal `algebraMap`. -/
instance instAlgebra : Algebra k (GeneralizedTriangular R M) where
  algebraMap :=
    { toFun := fun r ↦ ⟨fun i ↦ algebraMap k (R i) r, fun _ ↦ 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp [mul_off]
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' r A := by
    ext i
    · exact Algebra.commutes r (A.diag i)
    · rename_i j hij
      have hsum1 :
          (∑ x : Fin n,
            if hik : i < x then
              if hxj : x < j then
                TriangularMul.tmul (R := R) (M := M) hik hxj (0 : M i x) (A.off hxj)
              else 0
            else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp
      have hsum2 :
          (∑ x : Fin n,
            if hik : i < x then
              if hxj : x < j then
                TriangularMul.tmul (R := R) (M := M) hik hxj (A.off hik) (0 : M x j)
              else 0
            else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp
      simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_off, smul_zero, hsum1, hsum2,
        add_zero, zero_add]
      have hl : algebraMap k (R i) r • A.off hij = r • A.off hij := by
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      have hr : op (algebraMap k (R j) r) • A.off hij = r • A.off hij := by
        rw [Algebra.algebraMap_eq_smul_one, op_smul, smul_assoc, op_one, one_smul]
      rw [hl, hr]
  smul_def' r A := by
    ext i
    · simp [Algebra.smul_def]
    · rename_i j hij
      have hsum :
          (∑ x : Fin n,
            if hik : i < x then
              if hxj : x < j then
                TriangularMul.tmul (R := R) (M := M) hik hxj (0 : M i x) (A.off hxj)
              else 0
            else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp
      simp only [smul_off, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_off, smul_zero,
        hsum, add_zero]
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- Diagonal `(i, i)` entry of `algebraMap k (GeneralizedTriangular R M) r`. -/
@[simp, grind =] theorem algebraMap_diag (r : k) (i : Fin n) :
    (algebraMap k (GeneralizedTriangular R M) r).diag i = algebraMap k (R i) r := rfl

/-- Off-diagonal `(i, j)` entry of `algebraMap k (GeneralizedTriangular R M) r`. -/
@[simp, grind =] theorem algebraMap_off (r : k) {i j : Fin n} (h : i < j) :
    (algebraMap k (GeneralizedTriangular R M) r).off h = 0 := rfl

end Algebra

/-! ### 4. Equivalence with `FormalTriangular` for `n = 2` -/

section FormalTriangularEquiv

/-- Diagonal ring family on `Fin 2` placing `A` at index `0` and `B` at index `1`. -/
@[expose, reducible] def TwoBlockDiag (A B : Type u) (i : Fin 2) : Type u :=
  match i with
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

namespace TwoBlockDiag

/-- `Zero` instance on `TwoBlockDiag A B i`. -/
instance instZero (A B : Type u) [Zero A] [Zero B] (i : Fin 2) :
    Zero (TwoBlockDiag A B i) where
  zero := match i with
    | ⟨0, _⟩ => (0 : A)
    | ⟨1, _⟩ => (0 : B)

/-- `Inhabited` instance on `TwoBlockDiag A B i`. -/
instance instInhabited (A B : Type u) [Inhabited A] [Inhabited B] (i : Fin 2) :
    Inhabited (TwoBlockDiag A B i) where
  default := match i with
    | ⟨0, _⟩ => (default : A)
    | ⟨1, _⟩ => (default : B)

/-- `One` instance on `TwoBlockDiag A B i`. -/
instance instOne (A B : Type u) [One A] [One B] (i : Fin 2) :
    One (TwoBlockDiag A B i) where
  one := match i with
    | ⟨0, _⟩ => (1 : A)
    | ⟨1, _⟩ => (1 : B)

/-- `Add` instance on `TwoBlockDiag A B i`. -/
instance instAdd (A B : Type u) [Add A] [Add B] (i : Fin 2) :
    Add (TwoBlockDiag A B i) where
  add := match i with
    | ⟨0, _⟩ => ((· + ·) : A → A → A)
    | ⟨1, _⟩ => ((· + ·) : B → B → B)

/-- `Neg` instance on `TwoBlockDiag A B i`. -/
instance instNeg (A B : Type u) [Neg A] [Neg B] (i : Fin 2) :
    Neg (TwoBlockDiag A B i) where
  neg := match i with
    | ⟨0, _⟩ => (- · : A → A)
    | ⟨1, _⟩ => (- · : B → B)

/-- `Sub` instance on `TwoBlockDiag A B i`. -/
instance instSub (A B : Type u) [Sub A] [Sub B] (i : Fin 2) :
    Sub (TwoBlockDiag A B i) where
  sub := match i with
    | ⟨0, _⟩ => ((· - ·) : A → A → A)
    | ⟨1, _⟩ => ((· - ·) : B → B → B)

/-- `NatCast` instance on `TwoBlockDiag A B i`. -/
instance instNatCast (A B : Type u) [NatCast A] [NatCast B] (i : Fin 2) :
    NatCast (TwoBlockDiag A B i) where
  natCast n := match i with
    | ⟨0, _⟩ => (n : A)
    | ⟨1, _⟩ => (n : B)

/-- `IntCast` instance on `TwoBlockDiag A B i`. -/
instance instIntCast (A B : Type u) [IntCast A] [IntCast B] (i : Fin 2) :
    IntCast (TwoBlockDiag A B i) where
  intCast n := match i with
    | ⟨0, _⟩ => (n : A)
    | ⟨1, _⟩ => (n : B)

/-- `SMul k` instance on `TwoBlockDiag A B i`. -/
instance instSMul (k : Type w) (A B : Type u) [SMul k A] [SMul k B] (i : Fin 2) :
    SMul k (TwoBlockDiag A B i) where
  smul := match i with
    | ⟨0, _⟩ => ((· • ·) : k → A → A)
    | ⟨1, _⟩ => ((· • ·) : k → B → B)

/-- `AddCommMonoid` instance on `TwoBlockDiag A B i`. -/
instance instAddCommMonoid (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] (i : Fin 2) :
    AddCommMonoid (TwoBlockDiag A B i) where
  __ := instZero A B i
  __ := instAdd A B i
  nsmul := (· • ·)
  add_assoc := by fin_cases i <;> exact add_assoc
  zero_add := by fin_cases i <;> exact zero_add
  add_zero := by fin_cases i <;> exact add_zero
  nsmul_zero := by fin_cases i <;> exact zero_smul ℕ
  nsmul_succ := by fin_cases i <;> exact fun n x ↦ succ_nsmul x n
  add_comm := by fin_cases i <;> exact add_comm

/-- `AddCommGroup` instance on `TwoBlockDiag A B i`. -/
instance instAddCommGroup (A B : Type u) [AddCommGroup A] [AddCommGroup B] (i : Fin 2) :
    AddCommGroup (TwoBlockDiag A B i) where
  __ := instAddCommMonoid A B i
  __ := instNeg A B i
  __ := instSub A B i
  zsmul := (· • ·)
  sub_eq_add_neg := by fin_cases i <;> exact sub_eq_add_neg
  zsmul_zero' := by fin_cases i <;> exact zero_zsmul
  zsmul_succ' := by fin_cases i <;> exact SubNegMonoid.zsmul_succ'
  zsmul_neg' := by fin_cases i <;> exact SubNegMonoid.zsmul_neg'
  neg_add_cancel := by fin_cases i <;> exact neg_add_cancel
  add_comm := by fin_cases i <;> exact add_comm

/-- `Semiring` instance on `TwoBlockDiag A B i`. -/
instance instSemiring (A B : Type u) [Semiring A] [Semiring B] (i : Fin 2) :
    Semiring (TwoBlockDiag A B i) where
  __ := instAddCommMonoid A B i
  __ := instOne A B i
  __ := instNatCast A B i
  mul := match i with
    | ⟨0, _⟩ => ((· * ·) : A → A → A)
    | ⟨1, _⟩ => ((· * ·) : B → B → B)
  npow := match i with
    | ⟨0, _⟩ => fun n (a : A) ↦ a ^ n
    | ⟨1, _⟩ => fun n (b : B) ↦ b ^ n
  mul_assoc := by fin_cases i <;> exact mul_assoc
  one_mul := by fin_cases i <;> exact one_mul
  mul_one := by fin_cases i <;> exact mul_one
  npow_zero := by fin_cases i <;> exact pow_zero
  npow_succ := by fin_cases i <;> exact fun n x ↦ pow_succ x n
  zero_mul := by fin_cases i <;> exact zero_mul
  mul_zero := by fin_cases i <;> exact mul_zero
  left_distrib := by fin_cases i <;> exact left_distrib
  right_distrib := by fin_cases i <;> exact right_distrib
  natCast_zero := by fin_cases i <;> exact Nat.cast_zero
  natCast_succ := by fin_cases i <;> exact Nat.cast_succ

/-- `Ring` instance on `TwoBlockDiag A B i`. -/
instance instRing (A B : Type u) [Ring A] [Ring B] (i : Fin 2) :
    Ring (TwoBlockDiag A B i) where
  __ := instSemiring A B i
  __ := instAddCommGroup A B i
  __ := instIntCast A B i
  intCast_ofNat := by fin_cases i <;> exact Int.cast_natCast
  intCast_negSucc := by fin_cases i <;> exact Int.cast_negSucc

/-- `Module k` instance on `TwoBlockDiag A B i`. -/
instance instModule (k : Type w) (A B : Type u) [Semiring k] [AddCommMonoid A] [AddCommMonoid B]
    [Module k A] [Module k B] (i : Fin 2) :
    Module k (TwoBlockDiag A B i) where
  __ := instSMul k A B i
  one_smul := by fin_cases i <;> exact one_smul k
  mul_smul := by fin_cases i <;> exact mul_smul
  smul_zero := by fin_cases i <;> exact smul_zero
  smul_add := by fin_cases i <;> exact smul_add
  add_smul := by fin_cases i <;> exact add_smul
  zero_smul := by fin_cases i <;> exact zero_smul k

/-- `Algebra k` instance on `TwoBlockDiag A B i`. -/
instance instAlgebra (k : Type w) (A B : Type u) [CommSemiring k] [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] (i : Fin 2) :
    Algebra k (TwoBlockDiag A B i) where
  __ := instSMul k A B i
  algebraMap :=
    { toFun := fun r ↦ match i with
        | ⟨0, _⟩ => algebraMap k A r
        | ⟨1, _⟩ => algebraMap k B r
      map_one' := by fin_cases i <;> exact map_one _
      map_mul' := fun r s ↦ by fin_cases i <;> exact map_mul _ r s
      map_zero' := by fin_cases i <;> exact map_zero _
      map_add' := fun r s ↦ by fin_cases i <;> exact map_add _ r s }
  commutes' r x := by fin_cases i <;> exact Algebra.commutes r x
  smul_def' r x := by fin_cases i <;> exact Algebra.smul_def r x

end TwoBlockDiag

/-- Off-diagonal bimodule family on `Fin 2 × Fin 2` placing `M₀` in the `(0, 1)` slot and `PUnit`
elsewhere. -/
@[expose, reducible] def TwoBlockModule (M₀ : Type v) (i j : Fin 2) : Type v :=
  if i = 0 ∧ j = 1 then M₀ else PUnit

namespace TwoBlockModule

/-- `Zero` instance on `TwoBlockModule M₀ i j`. -/
instance instZero (M₀ : Type v) [Zero M₀] (i j : Fin 2) :
    Zero (TwoBlockModule M₀ i j) where
  zero := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => (0 : M₀)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => PUnit.unit

/-- `Inhabited` instance on `TwoBlockModule M₀ i j`. -/
instance instInhabited (M₀ : Type v) [Inhabited M₀] (i j : Fin 2) :
    Inhabited (TwoBlockModule M₀ i j) where
  default := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => (default : M₀)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => PUnit.unit

/-- `Add` instance on `TwoBlockModule M₀ i j`. -/
instance instAdd (M₀ : Type v) [Add M₀] (i j : Fin 2) :
    Add (TwoBlockModule M₀ i j) where
  add := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => ((· + ·) : M₀ → M₀ → M₀)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ PUnit.unit

/-- `Neg` instance on `TwoBlockModule M₀ i j`. -/
instance instNeg (M₀ : Type v) [Neg M₀] (i j : Fin 2) :
    Neg (TwoBlockModule M₀ i j) where
  neg := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => (- · : M₀ → M₀)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ PUnit.unit

/-- `Sub` instance on `TwoBlockModule M₀ i j`. -/
instance instSub (M₀ : Type v) [Sub M₀] (i j : Fin 2) :
    Sub (TwoBlockModule M₀ i j) where
  sub := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => ((· - ·) : M₀ → M₀ → M₀)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ PUnit.unit

/-- Base scalar action `SMul k (TwoBlockModule M₀ i j)`. -/
instance instSMul (k : Type w) (M₀ : Type v) [SMul k M₀] (i j : Fin 2) :
    SMul k (TwoBlockModule M₀ i j) where
  smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => ((· • ·) : k → M₀ → M₀)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ PUnit.unit

/-- `AddCommMonoid` instance on `TwoBlockModule M₀ i j`. -/
instance instAddCommMonoid (M₀ : Type v) [AddCommMonoid M₀] (i j : Fin 2) :
    AddCommMonoid (TwoBlockModule M₀ i j) where
  __ := instZero M₀ i j
  __ := instAdd M₀ i j
  nsmul := (· • ·)
  add_assoc := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @add_assoc M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  zero_add := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @zero_add M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  add_zero := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @add_zero M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  nsmul_zero := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @zero_smul ℕ M₀ _ _ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  nsmul_succ := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun n (x : M₀) ↦ succ_nsmul x n
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ rfl
  add_comm := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @add_comm M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ rfl

/-- `AddCommGroup` instance on `TwoBlockModule M₀ i j`. -/
instance instAddCommGroup (M₀ : Type v) [AddCommGroup M₀] (i j : Fin 2) :
    AddCommGroup (TwoBlockModule M₀ i j) where
  __ := instAddCommMonoid M₀ i j
  __ := instNeg M₀ i j
  __ := instSub M₀ i j
  zsmul := (· • ·)
  sub_eq_add_neg := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @sub_eq_add_neg M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ rfl
  zsmul_zero' := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @zero_zsmul M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  zsmul_succ' := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @SubNegMonoid.zsmul_succ' M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ rfl
  zsmul_neg' := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @SubNegMonoid.zsmul_neg' M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ rfl
  neg_add_cancel := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @neg_add_cancel M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  add_comm := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @add_comm M₀ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ ↦ rfl

/-- Base scalar module `Module k (TwoBlockModule M₀ i j)`. -/
instance instModule (k : Type w) (M₀ : Type v) [Semiring k] [AddCommMonoid M₀] [Module k M₀]
    (i j : Fin 2) :
    Module k (TwoBlockModule M₀ i j) where
  __ := instSMul k M₀ i j
  one_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @one_smul k M₀ _ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  mul_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @mul_smul k M₀ _ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  smul_zero := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (a : k) ↦ (smul_zero a : a • (0 : M₀) = 0)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  smul_add := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (a : k) (x y : M₀) ↦ (smul_add a x y : a • (x + y) = a • x + a • y)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  add_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (r s : k) (x : M₀) ↦ (add_smul r s x : (r + s) • x = r • x + s • x)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  zero_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @zero_smul k M₀ _ _ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl

/-- Left `TwoBlockDiag A B i`-module instance on `TwoBlockModule M₀ i j`. -/
instance instModuleLeft (A B : Type u) (M₀ : Type v) [Semiring A] [Semiring B]
    [AddCommMonoid M₀] [Module A M₀] (i j : Fin 2) :
    Module (TwoBlockDiag A B i) (TwoBlockModule M₀ i j) where
  smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => ((· • ·) : A → M₀ → M₀)
    | ⟨0, _⟩, ⟨0, _⟩ => fun (_ : A) (_ : PUnit) ↦ PUnit.unit
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun (_ : B) (_ : PUnit) ↦ PUnit.unit
  one_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @one_smul A M₀ _ _
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  mul_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @mul_smul A M₀ _ _
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ _ _ ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  smul_zero := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (a : A) ↦ (smul_zero a : a • (0 : M₀) = 0)
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  smul_add := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (a : A) (x y : M₀) ↦ (smul_add a x y : a • (x + y) = a • x + a • y)
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ _ _ ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  add_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (r s : A) (x : M₀) ↦ (add_smul r s x : (r + s) • x = r • x + s • x)
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ _ _ ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  zero_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @zero_smul A M₀ _ _ _
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl

/-- Right `TwoBlockDiag A B j`-module (`Module (TwoBlockDiag A B j)ᵐᵒᵖ`) instance on
`TwoBlockModule M₀ i j`. -/
instance instModuleRight (A B : Type u) (M₀ : Type v) [Semiring A] [Semiring B]
    [AddCommMonoid M₀] [Module Bᵐᵒᵖ M₀] (i j : Fin 2) :
    Module (TwoBlockDiag A B j)ᵐᵒᵖ (TwoBlockModule M₀ i j) where
  smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => ((· • ·) : Bᵐᵒᵖ → M₀ → M₀)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun (_ : Aᵐᵒᵖ) (_ : PUnit) ↦ PUnit.unit
    | ⟨1, _⟩, ⟨1, _⟩ => fun (_ : Bᵐᵒᵖ) (_ : PUnit) ↦ PUnit.unit
  one_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @one_smul Bᵐᵒᵖ M₀ _ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun _ ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  mul_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @mul_smul Bᵐᵒᵖ M₀ _ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun _ _ _ ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  smul_zero := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (b : Bᵐᵒᵖ) ↦ (smul_zero b : b • (0 : M₀) = 0)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun _ ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl
  smul_add := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (b : Bᵐᵒᵖ) (x y : M₀) ↦ (smul_add b x y : b • (x + y) = b • x + b • y)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun _ _ _ ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  add_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (r s : Bᵐᵒᵖ) (x : M₀) ↦ (add_smul r s x : (r + s) • x = r • x + s • x)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun _ _ _ ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ ↦ rfl
  zero_smul := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @zero_smul Bᵐᵒᵖ M₀ _ _ _
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun _ ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun _ ↦ rfl

/-- Compatibility of left and right scalar actions on `TwoBlockModule M₀ i j`. -/
instance instSMulCommClass (A B : Type u) (M₀ : Type v) [Semiring A] [Semiring B]
    [AddCommMonoid M₀] [Module A M₀] [Module Bᵐᵒᵖ M₀] [SMulCommClass A Bᵐᵒᵖ M₀] (i j : Fin 2) :
    SMulCommClass (TwoBlockDiag A B i) (TwoBlockDiag A B j)ᵐᵒᵖ (TwoBlockModule M₀ i j) where
  smul_comm := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => @smul_comm A Bᵐᵒᵖ M₀ _ _ _
    | ⟨0, _⟩, ⟨0, _⟩ => fun (_ : A) (_ : Aᵐᵒᵖ) (_ : PUnit) ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ => fun (_ : B) (_ : Aᵐᵒᵖ) (_ : PUnit) ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun (_ : B) (_ : Bᵐᵒᵖ) (_ : PUnit) ↦ rfl

/-- Scalar tower compatibility `IsScalarTower k (TwoBlockDiag A B i) (TwoBlockModule M₀ i j)`. -/
instance instIsScalarTowerLeft (k : Type w) (A B : Type u) (M₀ : Type v)
    [Semiring A] [Semiring B] [AddCommMonoid M₀] [Module A M₀]
    [SMul k A] [SMul k B] [SMul k M₀] [IsScalarTower k A M₀] (i j : Fin 2) :
    IsScalarTower k (TwoBlockDiag A B i) (TwoBlockModule M₀ i j) where
  smul_assoc := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (r : k) (a : A) (m : M₀) ↦ (smul_assoc r a m : (r • a) • m = r • a • m)
    | ⟨0, _⟩, ⟨0, _⟩ => fun _ (_ : A) (_ : PUnit) ↦ rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => fun _ (_ : B) (_ : PUnit) ↦ rfl

/-- Scalar tower compatibility
`IsScalarTower k (TwoBlockDiag A B j)ᵐᵒᵖ (TwoBlockModule M₀ i j)`. -/
instance instIsScalarTowerRight (k : Type w) (A B : Type u) (M₀ : Type v)
    [Semiring A] [Semiring B] [AddCommMonoid M₀] [Module Bᵐᵒᵖ M₀]
    [SMul k A] [SMul k B] [SMul k M₀] [IsScalarTower k Bᵐᵒᵖ M₀] (i j : Fin 2) :
    IsScalarTower k (TwoBlockDiag A B j)ᵐᵒᵖ (TwoBlockModule M₀ i j) where
  smul_assoc := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => fun (r : k) (b : Bᵐᵒᵖ) (m : M₀) ↦
        (smul_assoc r b m : (r • b) • m = r • b • m)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => fun _ (_ : Aᵐᵒᵖ) (_ : PUnit) ↦ rfl
    | ⟨1, _⟩, ⟨1, _⟩ => fun _ (_ : Bᵐᵒᵖ) (_ : PUnit) ↦ rfl

end TwoBlockModule

/-- Vacuous `TriangularMul` instance for `TwoBlockDiag A B` and `TwoBlockModule M₀`. -/
instance instTriangularMulTwoBlock (A B : Type u) (M₀ : Type v) [Semiring A] [Semiring B]
    [AddCommMonoid M₀] [Module A M₀] [Module Bᵐᵒᵖ M₀] :
    TriangularMul (TwoBlockDiag A B) (TwoBlockModule M₀) :=
  TriangularMul.ofTwo (TwoBlockDiag A B) (TwoBlockModule M₀)

section Equiv

variable (A B : Type u) (M₀ : Type v) [Ring A] [Ring B] [AddCommGroup M₀]
  [Module A M₀] [Module Bᵐᵒᵖ M₀] [SMulCommClass A Bᵐᵒᵖ M₀]

/-- Explicit ring isomorphism between `FormalTriangular A B M₀` and the `n = 2`
generalized triangular matrix ring
`GeneralizedTriangular (TwoBlockDiag A B) (TwoBlockModule M₀)`. -/
@[expose] def formalTriangularRingEquiv :
    FormalTriangular A B M₀ ≃+*
      GeneralizedTriangular (TwoBlockDiag A B) (TwoBlockModule M₀) where
  toFun x :=
    { diag := fun i : Fin 2 ↦ match i with
        | 0 => x.fst
        | 1 => x.snd
      off := fun {i j} h ↦
        match i, j, h with
        | ⟨0, _⟩, ⟨0, _⟩, h => False.elim (Nat.lt_irrefl 0 h)
        | ⟨0, _⟩, ⟨1, _⟩, _ => x.offDiag
        | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 1 h)
        | ⟨1, _⟩, ⟨1, _⟩, h => False.elim (Nat.lt_irrefl 1 h) }
  invFun X := ⟨X.diag 0, X.off (by decide : (0 : Fin 2) < 1), X.diag 1⟩
  left_inv _ := rfl
  right_inv X := by
    ext i
    · fin_cases i <;> rfl
    · rename_i j h
      rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
      all_goals first | omega | rfl
  map_mul' x y := by
    ext i
    · fin_cases i <;> rfl
    · rename_i j h
      rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
      all_goals first | omega |
        (simp only [GeneralizedTriangular.mul_off, Fin.sum_univ_two]; simp; rfl)
  map_add' x y := by
    ext i
    · fin_cases i <;> rfl
    · rename_i j h
      rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
      all_goals first | omega | rfl

omit [SMulCommClass A Bᵐᵒᵖ M₀] in
/-- Diagonal entry of `formalTriangularRingEquiv A B M₀ x` at index `0`. -/
@[simp, grind =] theorem formalTriangularRingEquiv_diag_zero (x : FormalTriangular A B M₀) :
    (formalTriangularRingEquiv A B M₀ x).diag 0 = x.fst := rfl

omit [SMulCommClass A Bᵐᵒᵖ M₀] in
/-- Diagonal entry of `formalTriangularRingEquiv A B M₀ x` at index `1`. -/
@[simp, grind =] theorem formalTriangularRingEquiv_diag_one (x : FormalTriangular A B M₀) :
    (formalTriangularRingEquiv A B M₀ x).diag 1 = x.snd := rfl

omit [SMulCommClass A Bᵐᵒᵖ M₀] in
/-- Off-diagonal `(0, 1)` entry of `formalTriangularRingEquiv A B M₀ x`. -/
@[simp, grind =] theorem formalTriangularRingEquiv_off (x : FormalTriangular A B M₀) :
    (formalTriangularRingEquiv A B M₀ x).off (by decide : (0 : Fin 2) < 1) = x.offDiag := rfl

omit [SMulCommClass A Bᵐᵒᵖ M₀] in
/-- Evaluation of `(formalTriangularRingEquiv A B M₀).symm`. -/
@[simp, grind =] theorem formalTriangularRingEquiv_symm_apply
    (X : GeneralizedTriangular (TwoBlockDiag A B) (TwoBlockModule M₀)) :
    (formalTriangularRingEquiv A B M₀).symm X =
      ⟨X.diag 0, X.off (by decide : (0 : Fin 2) < 1), X.diag 1⟩ := rfl

end Equiv

end FormalTriangularEquiv

end GeneralizedTriangular

end PaperLib
